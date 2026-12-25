import importlib.util
import json
import math
import tempfile
import unittest
from pathlib import Path

from cost_regret_ranker import (
    CostChild, CostFrontier, aggregate_metrics, conformity_hash, group_metrics,
    load_cost_groups, pairs_from_children, regret_loss,
)


def write_jsonl(path, rows):
    path.write_text("".join(json.dumps(r)+"\n" for r in rows),encoding="utf-8")


def fixture(tmp):
    """Two distinct train groups, one all-positive, one mixed incomplete, plus heldout."""
    frontiers=[];states=[];pairs=[]
    data=[
        ("a","equational-order-boolean","order","train",[(1,5),(1,11),(1,5)],True),
        ("b","equational-order-boolean","order","train",[(0,13),(1,4),(1,8)],False),
        ("c","equational-word-monoid","composition","validation",[(0,9),(1,3)],True),
        ("d","equational-commutative-semiring","semiring","test",[(1,2),(1,7)],True),
    ]
    for name,family,broad,split,values,complete in data:
        gid="frontier-"+name;pid="presentation-"+name
        children=[]
        for i,(h,c) in enumerate(values):
            key=name+"-"+str(i)
            states.append({"id":key,"presentation":pid,"family":family,"splits":{"original":split},"h":h,"c":c,
                           "survivesLocalFilter":True,"survivorExpansions":c,"childFilterCalls":0,
                           "firstWitnessCost":c if h else None,"failedExhaustCost":None if h else c})
            children.append({"id":key,"candidate":i,"label":h,"survivesLocalFilter":True})
        pos=sum(h for h,c in values);neg=len(values)-pos
        row={"id":gid,"presentation":pid,"family":family,"broadGroup":broad,"splits":{"original":split},"children":children,
             "observedPositiveSurvivors":pos,"observedNegativeSurvivors":neg,"positiveNegativePairs":pos*neg,
             "completeSurvivorObserved":complete,"soundSurvivorDomain":list(range(len(values)+(not complete)))}
        frontiers.append(row)
        if split=="train":
            ccs=tuple(CostChild(name+"-"+str(i),i,h,c) for i,(h,c) in enumerate(values))
            for p in pairs_from_children(ccs):
                left=next(q for q in ccs if q.id==p.left);right=next(q for q in ccs if q.id==p.right)
                pairs.append({"frontierId":gid,"presentation":pid,"family":family,"broadGroup":broad,
                              "leftId":left.id,"rightId":right.id,"leftCandidate":left.candidate,"rightCandidate":right.candidate,
                              "leftH":left.h,"rightH":right.h,"leftC":left.c,"rightC":right.c,
                              "delta":p.delta,"preferred":"right" if p.delta>0 else "left","weight":abs(p.delta),
                              "completeSurvivorObserved":complete})
    files=tuple(Path(tmp)/n for n in ("frontiers.jsonl","costs.jsonl","pairs.jsonl"))
    for path,rows in zip(files,(frontiers,states,pairs)):write_jsonl(path,rows)
    return files,frontiers,states,pairs


class CostRegretTests(unittest.TestCase):
    def test_pair_sign_and_positive_positive(self):
        children=(CostChild("fail",0,0,13),CostChild("fast",1,1,4),CostChild("slow",2,1,8))
        prefs=pairs_from_children(children)
        self.assertEqual(len(prefs),3)
        table={(p.left,p.right):(p.delta,p.preferred,p.kind) for p in prefs}
        self.assertEqual(table["fail","fast"],(13,"fast","positive_negative"))
        self.assertEqual(table["fast","slow"],(-4,"fast","positive_positive"))
        self.assertFalse(pairs_from_children((CostChild("a",0,0,100),CostChild("b",1,0,3))))
        self.assertFalse(pairs_from_children((CostChild("a",0,1,3),CostChild("b",1,1,3))))

    def test_exact_train_sidecar_and_complete_only(self):
        with tempfile.TemporaryDirectory() as tmp:
            files,frontiers,states,pairs=fixture(tmp)
            groups,ids,count,audit=load_cost_groups(*files)
            self.assertEqual([len(groups[s]) for s in ("train","validation","test")],[2,1,1])
            self.assertEqual(audit["train_export_pairs"],len(pairs))
            self.assertTrue(audit["train_pair_sidecar_exact_and_complete"])
            self.assertEqual(len(groups["train"][0].pairs),2) # all-positive group retained
            self.assertEqual(len(groups["test"][0].pairs),1) # all-positive heldout
            self.assertEqual(len(ids),10)
            self.assertEqual(conformity_hash(groups),conformity_hash(load_cost_groups(*files)[0]))
            complete=load_cost_groups(*files,require_complete=True)[0]
            self.assertEqual(len(complete["train"]),1)
            self.assertTrue(complete["train"][0].complete)

    def test_missing_and_heldout_train_pair_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            files,frontiers,states,pairs=fixture(tmp)
            write_jsonl(files[2],pairs[:-1])
            with self.assertRaisesRegex(ValueError,"incomplete train-policy"):
                load_cost_groups(*files)
            bad=dict(pairs[0],frontierId="frontier-c",leftId="c-0",rightId="c-1")
            write_jsonl(files[2],pairs+[bad])
            with self.assertRaisesRegex(ValueError,"unexpected train pair"):
                load_cost_groups(*files)
            bad=dict(pairs[0],delta=pairs[0]["delta"]+1)
            write_jsonl(files[2],[bad]+pairs[1:])
            with self.assertRaisesRegex(ValueError,"delta mismatch"):
                load_cost_groups(*files)

    def test_cost_metrics_separate_types_and_work(self):
        children=(CostChild("fail",0,0,20),CostChild("slow",1,1,10),CostChild("fast",2,1,2))
        g=CostFrontier("g","p","f","b","test",True,children,pairs_from_children(children))
        order=group_metrics(g)
        self.assertEqual(order["first_witness_work"],30)
        better=group_metrics(g,{"fail":-2,"slow":0,"fast":1})
        self.assertEqual(better["first_witness_work"],2)
        self.assertEqual(better["types"]["positive_negative"]["concordance"],1)
        self.assertEqual(better["types"]["positive_positive"]["concordance"],1)
        self.assertEqual(better["types"]["all"]["regret_fraction"],0)
        tied=group_metrics(g,{c.id:0 for c in children})
        self.assertEqual(tied["types"]["all"]["concordance"],.5)
        self.assertEqual(tied["types"]["all"]["regret_fraction"],.5)
        report=aggregate_metrics([g],{"fail":-2,"slow":0,"fast":1})
        self.assertEqual(report["types"]["positive_negative"]["pairs"],2)
        self.assertEqual(report["types"]["positive_positive"]["pairs"],1)

    @unittest.skipUnless(importlib.util.find_spec("torch"),"Torch not installed")
    def test_weighted_loss_equal_group_mean_and_gradients(self):
        import torch
        from torch.nn import functional as F
        a=(CostChild("x",0,0,10),CostChild("y",1,1,2),CostChild("z",2,1,6))
        b=(CostChild("u",0,1,9),CostChild("v",1,1,3))
        ga=CostFrontier("a","pa","f","b","train",True,a,pairs_from_children(a))
        gb=CostFrontier("b","pb","f","b","train",True,b,pairs_from_children(b))
        idx={k:i for i,k in enumerate("xyzuv")}
        logits=torch.tensor([-1.,2.,.2,-.4,1.],requires_grad=True)
        for objective in ("unweighted","log-regret"):
            manual=[]
            for g in (ga,gb):
                terms=[];weights=[]
                for p in g.pairs:
                    terms.append(F.softplus(logits[idx[p.other]]-logits[idx[p.preferred]]))
                    weights.append(1. if objective=="unweighted" else math.log1p(abs(p.delta)))
                manual.append(sum(t*w for t,w in zip(terms,weights))/sum(weights))
            expected=sum(manual)/2
            actual=regret_loss(logits,idx,[ga,gb],objective)
            self.assertTrue(torch.allclose(actual,expected))
            self.assertLess(float(actual),float(regret_loss(-logits,idx,[ga,gb],objective)))
            actual.backward(retain_graph=True)
            self.assertTrue(torch.isfinite(logits.grad).all())
            logits.grad.zero_()
        held=CostFrontier("c","pc","f","b","test",True,b,pairs_from_children(b))
        with self.assertRaisesRegex(ValueError,"held-out"):
            regret_loss(logits,idx,[held],"log-regret")


if __name__=="__main__":
    unittest.main()
