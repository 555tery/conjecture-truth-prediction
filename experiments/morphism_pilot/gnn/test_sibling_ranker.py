import gzip
import importlib.util
import json
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

from sibling_ranker import (Child,Frontier,aggregate_metrics,frontier_batches,
                            group_loss,group_scores,load_frontiers,load_symbolic_scores)


def row(k,family,broad,split):
    return {"id":"frontier-"+k,"presentation":"pres-"+k,"family":family,"broadGroup":broad,
            "splits":{"original":split},"children":[
                {"id":k+"-a","candidate":0,"label":0,"survivesLocalFilter":True},
                {"id":k+"-b","candidate":1,"label":1,"survivesLocalFilter":True},
                {"id":k+"-c","candidate":2,"label":0,"survivesLocalFilter":False}],
            "soundSurvivorDomain":[0,1],"completeSurvivorObserved":True,
            "observedPositiveSurvivors":1,"observedNegativeSurvivors":1,"positiveNegativePairs":1}


class SiblingTests(unittest.TestCase):
    def test_metrics_and_ties(self):
        a=Frontier("a","p","f","g","test",True,(Child("x",0,0),Child("y",1,1)))
        self.assertEqual(group_scores(a)["first_rank"],2)
        self.assertEqual(group_scores(a,{"x":0.1,"y":0.9})["first_rank"],1)
        self.assertEqual(group_scores(a,{"x":0.5,"y":0.5})["pair_auc"],.5)
        self.assertEqual(aggregate_metrics([a])["rr"],.5)

    def test_manifest_and_live_filter_policy(self):
        rows=[row("a","equational-order-boolean","order","train"),
              row("b","equational-word-monoid","word","validation"),
              row("c","equational-commutative-semiring","semi","test")]
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)/"frontiers.jsonl.gz"
            def write():
                with gzip.open(p,"wt",encoding="utf-8") as f:
                    for r in rows:f.write(json.dumps(r)+"\n")
            write()
            groups,ids,counts,audit=load_frontiers(p)
            self.assertEqual(counts["selected"],3)
            self.assertEqual(len(ids),6)
            self.assertTrue(audit["state_disjoint"])
            self.assertEqual(len(groups["test"][0].children),2)
            self.assertNotIn("a-c",ids)
            scores=Path(tmp)/"scores.jsonl"
            scores.write_text("".join(json.dumps({"id":k,"priority":0.})+"\n" for k in ids),encoding="utf-8")
            self.assertEqual(set(load_symbolic_scores(scores,ids)),set(ids))
            rows[0]["children"][1]["survivesLocalFilter"]=False
            write()
            with self.assertRaisesRegex(ValueError,"positive removed"):
                load_frontiers(p)

    def test_family_leak_and_batch_dedup(self):
        a=Frontier("a","p","f","g","train",True,(Child("x",0,0),Child("y",1,1)))
        b=Frontier("b","p","f","g","train",True,(Child("y",0,1),Child("z",1,0)))
        graphs={k:SimpleNamespace(x=SimpleNamespace(shape=[4,32])) for k in "xyz"}
        batches=list(frontier_batches([a,b],graphs,3,12))
        self.assertEqual(batches,[[a,b]])
        rows=[row("a","equational-order-boolean","order","train"),
              row("b","equational-word-monoid","word","validation"),
              row("c","equational-order-boolean","order","test")]
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)/"f.jsonl"
            p.write_text("".join(json.dumps(r)+"\n" for r in rows),encoding="utf-8")
            with self.assertRaisesRegex(ValueError,"family leakage"):
                load_frontiers(p)

    @unittest.skipUnless(importlib.util.find_spec("torch"),"Torch not installed")
    def test_losses(self):
        import torch
        good=torch.tensor([-2.,2.,-1.,1.],requires_grad=True)
        bad=-good
        groups=[[0,1],[2,3]];labels=[[0,1],[0,1]]
        for objective in ("pairwise","listwise","bce"):
            loss=group_loss(good,groups,labels,objective)
            self.assertLess(float(loss),float(group_loss(bad,groups,labels,objective)))
            loss.backward(retain_graph=True)
            self.assertTrue(torch.isfinite(good.grad).all())
            good.grad.zero_()


if __name__=="__main__":
    unittest.main()
