"""Cost-sensitive sibling ranking, separate from the frozen binary sibling trainer."""
import argparse
import hashlib
import itertools
import json
import math
import random
import statistics
import time
from dataclasses import dataclass
from pathlib import Path

from sibling_ranker import (
    ALLOWED_FAMILIES, SPLITS, frontier_batches, jsonlines, load_selected_graphs,
    load_symbolic_scores, predict_scores, sha, tensor_bytes, unique_graphs, weight_hash,
)

POLICIES = ("original", "augmented-original", "fresh-expanded-strict", "fresh-composition-heldout")
OBJECTIVES = ("unweighted", "log-regret")


@dataclass(frozen=True)
class CostChild:
    id: str
    candidate: int
    h: int
    c: int

    @property
    def label(self):
        return self.h


@dataclass(frozen=True)
class RegretPair:
    left: str
    right: str
    delta: int
    kind: str

    @property
    def preferred(self):
        return self.right if self.delta > 0 else self.left

    @property
    def other(self):
        return self.left if self.delta > 0 else self.right


@dataclass(frozen=True)
class CostFrontier:
    id: str
    presentation: str
    family: str
    broad_group: str
    split: str
    complete: bool
    children: tuple[CostChild, ...]
    pairs: tuple[RegretPair, ...]


def pairs_from_children(children):
    pairs = []
    for a, b in itertools.combinations(sorted(children, key=lambda x: x.candidate), 2):
        delta = b.h * a.c - a.h * b.c
        if not delta:
            continue
        kind = "positive_negative" if a.h != b.h else "positive_positive"
        if kind == "positive_positive" and not a.h:
            raise ValueError("two failed branches cannot have nonzero regret")
        pairs.append(RegretPair(a.id, b.id, delta, kind))
    return tuple(pairs)


def load_state_costs(path):
    costs = {}
    for row in jsonlines(path):
        i = str(row["id"])
        if i in costs or row["family"] not in ALLOWED_FAMILIES:
            raise ValueError("duplicate or forbidden state cost row")
        h, c, ok = row["h"], row["c"], row["survivesLocalFilter"]
        if type(h) is not int or h not in (0, 1) or type(c) is not int or c < 0:
            raise ValueError("invalid exact cost")
        if type(ok) is not bool or h and not ok or (ok and c <= 0) or (not ok and c != 0):
            raise ValueError("inconsistent sound-filter and cost")
        if c != row["survivorExpansions"] + row["childFilterCalls"]:
            raise ValueError("work cost disagrees with work components")
        expected = (c, None) if h else (None, c)
        if expected != (row["firstWitnessCost"], row["failedExhaustCost"]):
            raise ValueError("inconsistent first-witness/exhaust cost")
        costs[i] = row
    if not costs:
        raise ValueError("empty state cost sidecar")
    return costs


def _check_train_pair(row, group, expected):
    if (row["frontierId"], row["presentation"], row["family"], row["broadGroup"]) != (
        group.id, group.presentation, group.family, group.broad_group
    ):
        raise ValueError("train-pair group identity mismatch")
    if row["completeSurvivorObserved"] != group.complete:
        raise ValueError("train-pair coverage mismatch")
    if (row["leftId"], row["rightId"]) != (expected.left, expected.right):
        raise ValueError("train-pair candidate identity mismatch")
    children = {c.id: c for c in group.children}
    l, r = children[expected.left], children[expected.right]
    if (row["leftCandidate"], row["rightCandidate"], row["leftH"], row["rightH"], row["leftC"], row["rightC"]) != (
        l.candidate, r.candidate, l.h, r.h, l.c, r.c
    ):
        raise ValueError("train-pair cost or candidate mismatch")
    if (row["delta"], row["weight"], row["preferred"]) != (
        expected.delta, abs(expected.delta), "right" if expected.delta > 0 else "left"
    ):
        raise ValueError("train-pair delta mismatch")
    return RegretPair(str(row["leftId"]), str(row["rightId"]), int(row["delta"]), expected.kind)


def load_cost_groups(frontiers_path, state_cost_path, train_pair_path, policy="original", require_complete=False):
    if policy not in POLICIES:
        raise ValueError("unknown frozen split policy")
    costs = load_state_costs(state_cost_path)
    groups = {s: [] for s in SPLITS}
    all_train = {}
    seen_groups = set()
    ids = {}
    pres_splits, family_splits, broad_splits = {}, {}, {}
    counters = dict(all=0, inactive=0, no_nonzero_regret=0, incomplete=0, selected=0)
    for row in jsonlines(frontiers_path):
        counters["all"] += 1
        gid = str(row["id"])
        if gid in seen_groups or row["family"] not in ALLOWED_FAMILIES:
            raise ValueError("duplicate frontier or forbidden corpus family")
        seen_groups.add(gid)
        split = row["splits"][policy]
        if split not in SPLITS:
            counters["inactive"] += 1
            continue
        seen_candidates = set()
        seen_children = set()
        children = []
        for c in row["children"]:
            i = str(c["id"])
            index = c["candidate"]
            if i in seen_children or type(index) is not int or index in seen_candidates:
                raise ValueError("duplicate observed child/candidate")
            seen_children.add(i); seen_candidates.add(index)
            s = costs.get(i)
            if s is None:
                raise ValueError("frontier child missing exact state cost")
            if (s["presentation"], s["family"], s["splits"][policy], s["h"], s["survivesLocalFilter"]) != (
                row["presentation"], row["family"], split, c["label"], c["survivesLocalFilter"]
            ):
                raise ValueError("frontier and cost sidecars disagree")
            if s["survivesLocalFilter"]:
                children.append(CostChild(i, index, s["h"], s["c"]))
        npos = sum(c.h for c in children)
        nneg = len(children) - npos
        if (row["observedPositiveSurvivors"], row["observedNegativeSurvivors"], row["positiveNegativePairs"]) != (npos, nneg, npos*nneg):
            raise ValueError("survivor count mismatch")
        domain = set(row["soundSurvivorDomain"])
        cs = {c.candidate for c in children}
        if not cs <= domain or bool(row["completeSurvivorObserved"]) != (cs == domain):
            raise ValueError("sound-survivor coverage mismatch")
        complete = bool(row["completeSurvivorObserved"])
        children = tuple(sorted(children, key=lambda c: c.candidate))
        pairs = pairs_from_children(children)
        if not pairs:
            counters["no_nonzero_regret"] += 1
            continue
        g = CostFrontier(gid, str(row["presentation"]), str(row["family"]), str(row["broadGroup"]), split, complete, children, pairs)
        # Expected entirety of the train export validated independently, even if complete-only selection is requested.
        if split == "train":
            all_train[gid] = g
        if require_complete and not complete:
            counters["incomplete"] += 1
            continue
        groups[split].append(g)
        counters["selected"] += 1
        for key, table in ((g.presentation, pres_splits), (g.family, family_splits), (g.broad_group, broad_splits)):
            table.setdefault(key, set()).add(split)
        for c in children:
            desc = (split, c.h, g.family)
            if c.id in ids and ids[c.id] != desc:
                raise ValueError("state leakage")
            ids[c.id] = desc
    if not all(groups.values()):
        raise ValueError("informative cost groups required in all splits")
    for title, table in (("presentation", pres_splits), ("family", family_splits)):
        if any(len(s) != 1 for s in table.values()):
            raise ValueError(title+" leakage")
    broad_overlap = sorted(g for g,s in broad_splits.items() if len(s)!=1)
    if broad_overlap and policy != "augmented-original":
        raise ValueError("broad group leakage")

    expected = {(g.id, p.left, p.right): (g,p) for g in all_train.values() for p in g.pairs}
    seen = set(); authoritative = {}
    for row in jsonlines(train_pair_path):
        key = (str(row["frontierId"]), str(row["leftId"]), str(row["rightId"]))
        if key in seen:
            raise ValueError("duplicate train pair")
        if key not in expected:
            raise ValueError("unexpected train pair: held-out, tie, or unknown graph")
        seen.add(key)
        group, pref = expected[key]
        authoritative[key] = _check_train_pair(row, group, pref)
    if seen != set(expected):
        raise ValueError("incomplete train-policy regret sidecar")

    # Actual train pairs originate only in train-policy sidecar, not reconstructed held-out targets.
    groups["train"] = [CostFrontier(g.id,g.presentation,g.family,g.broad_group,g.split,g.complete,g.children,
                                    tuple(authoritative[(g.id,p.left,p.right)] for p in g.pairs))
                       for g in groups["train"]]
    report = {"policy":policy,"presentation_disjoint":True,"family_disjoint":True,"state_disjoint":True,
              "broad_group_overlaps":broad_overlap,"weaker_named_family_only":policy=="augmented-original",
              "train_pair_sidecar_exact_and_complete":True,"train_export_pairs":len(seen),
              "coverage":"complete survivor domain" if require_complete else "observed survivor siblings"}
    return groups,ids,counters,report


def regret_loss(logits,index,groups,objective):
    import torch
    from torch.nn import functional as F
    if objective not in OBJECTIVES:
        raise ValueError("unknown cost comparison objective")
    terms=[]
    for g in groups:
        if g.split != "train":
            raise ValueError("held-out regret target forbidden in loss")
        if not g.pairs:
            raise ValueError("nonzero preferences required")
        p = torch.tensor([index[x.preferred] for x in g.pairs],dtype=torch.long,device=logits.device)
        n = torch.tensor([index[x.other] for x in g.pairs],dtype=torch.long,device=logits.device)
        losses=F.softplus(logits[n]-logits[p])
        if objective=="log-regret":
            w=torch.tensor([math.log1p(abs(x.delta)) for x in g.pairs],dtype=logits.dtype,device=logits.device)
            terms.append((losses*w).sum()/w.sum())
        else:
            terms.append(losses.mean())
    if not terms:
        raise ValueError("empty group loss")
    return torch.stack(terms).mean()


def conformity_hash(groups):
    h=hashlib.sha256()
    for s in SPLITS:
        for g in groups[s]:
            h.update(json.dumps([s,g.id,[(c.id,c.candidate,c.h,c.c) for c in g.children],
                                 [(p.left,p.right,p.delta) for p in g.pairs]],separators=(",",":")).encode())
            h.update(b"\n")
    return h.hexdigest()


def group_metrics(group,scores=None):
    if scores is None:
        values={c.id:-float(c.candidate) for c in group.children}
    else:
        values=scores
    order=sorted(group.children,key=lambda c:(-values[c.id],c.candidate))
    work=0; failed_work=0;first=None
    for rank,c in enumerate(order,1):
        work+=c.c
        if c.h:
            first=rank;break
        failed_work+=c.c
    if first is None:
        raise ValueError("informative regret group must contain a reachable witness")
    types={}
    for kind in ("all","positive_negative","positive_positive"):
        pairs=[p for p in group.pairs if kind=="all" or p.kind==kind]
        if not pairs:
            types[kind]=None;continue
        quality=[float(values[p.preferred]>values[p.other])+.5*float(values[p.preferred]==values[p.other]) for p in pairs]
        weights=[abs(p.delta) for p in pairs]
        raw=sum(w*(1-q) for w,q in zip(weights,quality))
        # Raw regret is ordering penalty over pair comparisons, not global path cost.
        types[kind]={"pairs":len(pairs),"concordance":statistics.mean(quality),
                     "regret_fraction":raw/sum(weights),"raw_pair_regret":raw,
                     "possible_pair_regret":sum(weights)}
    return {"first_rank":first,"first_witness_work":work,"failed_work_before_witness":failed_work,
            "rr":1/first,"hit_1":int(first==1),"types":types}


def aggregate_metrics(groups,scores=None):
    if not groups:
        return None
    data=[group_metrics(g,scores) for g in groups]
    out={"groups":len(groups),"memberships":sum(len(g.children) for g in groups),
         "unique_states":len({c.id for g in groups for c in g.children})}
    for key in ("first_rank","first_witness_work","failed_work_before_witness","rr","hit_1"):
        out[key]=statistics.mean(d[key] for d in data)
    out["types"]={}
    for kind in ("all","positive_negative","positive_positive"):
        rows=[d["types"][kind] for d in data if d["types"][kind] is not None]
        if not rows:
            out["types"][kind]=None;continue
        out["types"][kind]={"groups":len(rows),"pairs":sum(d["pairs"] for d in rows),
                             "macro_concordance":statistics.mean(d["concordance"] for d in rows),
                             "macro_regret_fraction":statistics.mean(d["regret_fraction"] for d in rows),
                             "micro_regret_fraction":sum(d["raw_pair_regret"] for d in rows)/sum(d["possible_pair_regret"] for d in rows)}
    return out


def ranking_report(groups,scores=None):
    return {"all_observed_informative":aggregate_metrics(groups,scores),
            "complete_survivor_informative":aggregate_metrics([g for g in groups if g.complete],scores),
            "families":{f:aggregate_metrics([g for g in groups if g.family==f],scores) for f in sorted({g.family for g in groups})}}


def train_fixed(train_groups,graphs,objective,layers,hidden,dropout,seed,epochs,batch_size,max_nodes,lr):
    import torch
    from torch import nn
    from graph_model import GraphModel,collate,train_normalization
    torch.manual_seed(seed);random.seed(seed);torch.use_deterministic_algorithms(True)
    model=GraphModel(hidden,layers,dropout)
    initial_hash=weight_hash(model)
    train_graphs=unique_graphs(train_groups,graphs)
    model.set_normalization(*train_normalization(train_graphs))
    norm_hash=hashlib.sha256(tensor_bytes(model.feature_mean)+tensor_bytes(model.feature_std)).hexdigest()
    opt=torch.optim.AdamW(model.parameters(),lr=lr,weight_decay=1e-4)
    history=[];started=time.perf_counter()
    for epoch in range(1,epochs+1):
        model.train();sum_loss=0.;group_count=0;batch_digest=hashlib.sha256()
        for gs in frontier_batches(train_groups,graphs,batch_size,max_nodes,seed+epoch):
            keys=list(dict.fromkeys(c.id for g in gs for c in g.children));index={i:k for k,i in enumerate(keys)}
            batch_digest.update(json.dumps([g.id for g in gs],separators=(",",":")).encode()+b"\n")
            opt.zero_grad(set_to_none=True)
            logits=model(collate([graphs[k] for k in keys]))
            loss=regret_loss(logits,index,gs,objective)
            loss.backward();nn.utils.clip_grad_norm_(model.parameters(),5.);opt.step()
            sum_loss+=float(loss.detach())*len(gs);group_count+=len(gs)
        history.append({"epoch":epoch,"train_group_loss":sum_loss/group_count,"batch_order_sha256":batch_digest.hexdigest()})
    return model,{"objective":objective,"seed":seed,"initial_weights_sha256":initial_hash,"normalization_sha256":norm_hash,
                  "train_unique_graphs":len(train_graphs),"train_groups":len(train_groups),
                  "train_pairs":sum(len(g.pairs) for g in train_groups),"normalization":"unique eligible training graphs only",
                  "group_weighting":"equal groups; within-group pair mean" if objective=="unweighted" else "equal groups; within-group normalized log1p(abs(delta)) weights",
                  "selection":"fixed epoch count, no validation/test checkpoint selection","epochs":epochs,
                  "training_wall_ms":(time.perf_counter()-started)*1000,"history":history}


def main():
    parser=argparse.ArgumentParser(description="Cost-regret sibling ranker: fixed paired objectives, no heldout tuning")
    parser.add_argument("--frontiers",required=True)
    parser.add_argument("--state-costs",required=True)
    parser.add_argument("--train-regret",required=True)
    parser.add_argument("--graphs",action="append")
    parser.add_argument("--policy",choices=POLICIES,default="original")
    parser.add_argument("--symbolic-scores")
    parser.add_argument("--require-complete",action="store_true")
    parser.add_argument("--objective",choices=("both",*OBJECTIVES),default="both")
    parser.add_argument("--layers",type=int,default=3)
    parser.add_argument("--hidden",type=int,default=32)
    parser.add_argument("--dropout",type=float,default=.10)
    parser.add_argument("--epochs",type=int,default=16)
    parser.add_argument("--batch-size",type=int,default=32)
    parser.add_argument("--max-nodes",type=int,default=16000)
    parser.add_argument("--lr",type=float,default=1e-3)
    parser.add_argument("--seed",type=int,default=17)
    parser.add_argument("--threads",type=int,default=2)
    parser.add_argument("--output",required=True)
    parser.add_argument("--audit-only",action="store_true")
    args=parser.parse_args()
    groups,ids,counters,leakage=load_cost_groups(args.frontiers,args.state_costs,args.train_regret,args.policy,args.require_complete)
    symbolic=load_symbolic_scores(args.symbolic_scores,ids)
    out=Path(args.output);out.mkdir(parents=True,exist_ok=True)
    report={"scope":"continuous sigmoid priority, not calibrated posterior or prune; fixed deterministic branch cost proxy, not measured wall time",
            "policy":args.policy,"leakage_audit":leakage,"frontier_counts":counters,"eligible_groups_sha256":conformity_hash(groups),
            "source_hashes":{"frontiers":sha(args.frontiers),"state_costs":sha(args.state_costs),"train_regret":sha(args.train_regret)},
            "grammar_order":{s:ranking_report(gs) for s,gs in groups.items()},
            "comparison":"identical eligible nonzero regret pairs, including positive-positive cost order; same graph states/groups and batching; no checkpoint selection from heldout",
            "config":vars(args)}
    if symbolic is not None:
        report["strong_symbolic"]={s:ranking_report(gs,symbolic) for s,gs in groups.items()}
        report["source_hashes"]["symbolic_scores"]=sha(args.symbolic_scores)
    if not args.audit_only:
        if not args.graphs or min(args.epochs,args.batch_size,args.max_nodes,args.hidden,args.threads)<1 or args.layers<0 or args.lr<=0:
            raise ValueError("graph inputs and positive training bounds required")
        import torch
        from graph_model import save_model
        torch.set_num_threads(args.threads);torch.set_num_interop_threads(1);torch.use_deterministic_algorithms(True)
        graphs=load_selected_graphs(args.graphs,ids)
        report["source_hashes"]["graphs"]={str(Path(p).name):sha(p) for p in args.graphs}
        objectives=OBJECTIVES if args.objective=="both" else (args.objective,)
        report["models"]={}
        trained={}
        for objective in objectives:
            model,history=train_fixed(groups["train"],graphs,objective,args.layers,args.hidden,args.dropout,args.seed,args.epochs,args.batch_size,args.max_nodes,args.lr)
            trained[objective]=(model,history)
        if len(trained)==2:
            a,b=(trained[k][1] for k in OBJECTIVES)
            assert a["initial_weights_sha256"]==b["initial_weights_sha256"]
            assert a["normalization_sha256"]==b["normalization_sha256"]
            assert [x["batch_order_sha256"] for x in a["history"]]==[x["batch_order_sha256"] for x in b["history"]]
            report["paired_controls"]="initial weights, training normalization and every epoch batch order hashes match"
        # All fitting is finished before any model held-out inference.
        for objective,(model,history) in trained.items():
            dest=out/objective;dest.mkdir(exist_ok=True)
            save_model(model,dest/"checkpoint.pt")
            info={"training":history,"checkpoint_sha256":sha(dest/"checkpoint.pt"),"architecture":model.config,"splits":{}}
            with (dest/"frontier-predictions.jsonl").open("w",encoding="utf-8") as f:
                for split,gs in groups.items():
                    scores,timing=predict_scores(model,gs,graphs,args.batch_size,args.max_nodes)
                    info["splits"][split]={**ranking_report(gs,scores),"inference":timing}
                    for g in gs:
                        row={"frontier_id":g.id,"split":split,"family":g.family,"complete":g.complete,
                             "children":[{"id":c.id,"candidate":c.candidate,"h":c.h,"c":c.c,"score":scores[c.id]} for c in g.children]}
                        f.write(json.dumps(row,allow_nan=False)+"\n")
            report["models"][objective]=info
    (out/"report.json").write_text(json.dumps(report,indent=2,allow_nan=False)+"\n",encoding="utf-8")
    print(json.dumps({"selected_groups":{s:len(gs) for s,gs in groups.items()},"out":str(out)}))


if __name__=="__main__":
    main()
