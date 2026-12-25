import argparse
import copy
import gzip
import hashlib
import json
import math
import random
import statistics
import time
from dataclasses import dataclass
from pathlib import Path

ALLOWED_FAMILIES = {
    "equational-order-boolean", "equational-word-monoid", "equational-commutative-semiring",
    "equational-acyclic-category", "equational-free-constructor-products"
}
SPLITS = ("train", "validation", "test")


@dataclass(frozen=True)
class Child:
    id: str
    candidate: int
    label: int


@dataclass(frozen=True)
class Frontier:
    id: str
    presentation: str
    family: str
    broad_group: str
    split: str
    complete: bool
    children: tuple[Child, ...]


def jsonlines(path):
    path = Path(path)
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt", encoding="utf-8") as f:
        for line in f:
            if line.strip():
                yield json.loads(line)


def load_frontiers(path, policy="original", require_complete=False):
    selected = {s: [] for s in SPLITS}
    seen_groups = set()
    ids = {}
    presentations = {}
    families = {}
    broad = {}
    counters = {"all": 0, "inactive": 0, "not_mixed": 0, "incomplete": 0, "selected": 0}
    for r in jsonlines(path):
        counters["all"] += 1
        if r["id"] in seen_groups:
            raise ValueError("duplicate frontier id")
        seen_groups.add(r["id"])
        if r["family"] not in ALLOWED_FAMILIES:
            raise ValueError("unexpected corpus family; no coupled/gold data permitted")
        split = r["splits"][policy]
        if split not in SPLITS:
            counters["inactive"] += 1
            continue
        if any(c["label"] not in (0, 1) or (c["label"] == 1 and not c["survivesLocalFilter"])
               for c in r["children"]):
            raise ValueError("unknown label or positive removed by common necessary filter")
        surviving = tuple(Child(str(c["id"]), int(c["candidate"]), int(c["label"]))
                          for c in r["children"] if c["survivesLocalFilter"])
        if len({c.id for c in surviving}) != len(surviving) or len({c.candidate for c in surviving}) != len(surviving):
            raise ValueError("duplicate observed child within frontier")
        positives = sum(c.label for c in surviving)
        negatives = len(surviving) - positives
        counts = (r["observedPositiveSurvivors"], r["observedNegativeSurvivors"], r["positiveNegativePairs"])
        if counts != (positives, negatives, positives * negatives):
            raise ValueError("inconsistent frontier survivor counts")
        if not positives or not negatives:
            counters["not_mixed"] += 1
            continue
        complete = bool(r["completeSurvivorObserved"])
        if complete and {c.candidate for c in surviving} != set(r["soundSurvivorDomain"]):
            raise ValueError("complete survivor domain does not match observed children")
        if require_complete and not complete:
            counters["incomplete"] += 1
            continue
        f = Frontier(str(r["id"]), str(r["presentation"]), str(r["family"]),
                     str(r["broadGroup"]), split, complete, surviving)
        for key, table in ((f.presentation, presentations), (f.family, families), (f.broad_group, broad)):
            table.setdefault(key, set()).add(split)
        for c in surviving:
            desc = (split, c.label, f.family)
            if c.id in ids and ids[c.id] != desc:
                raise ValueError("graph state label/family/split collision")
            ids[c.id] = desc
        selected[split].append(f)
        counters["selected"] += 1
    if not all(selected.values()):
        raise ValueError("mixed eligible groups required in all splits")
    for title, table in (("presentation", presentations), ("family", families)):
        if any(len(s) != 1 for s in table.values()):
            raise ValueError(title+" leakage")
    broad_overlaps = sorted(k for k, s in broad.items() if len(s) != 1)
    if broad_overlaps and policy != "augmented-original":
        raise ValueError("broad-group split leakage")
    leakage = {"policy": policy, "family_disjoint": True, "presentation_disjoint": True,
               "state_disjoint": True, "broad_group_overlaps": broad_overlaps,
               "weaker_named_family_only": policy == "augmented-original",
               "coverage": "complete survivors only" if require_complete else "observed mixed survivors"}
    return selected, ids, counters, leakage


def load_selected_graphs(paths, ids):
    from graph_model import graph_from_record
    graphs = {}
    for path in paths:
        for row in jsonlines(path):
            key = row["id"]
            if key not in ids:
                continue
            if key in graphs:
                raise ValueError("selected graph id occurs in multiple sources: "+key)
            _, label, family = ids[key]
            if row["label"] != label or row["family"] != family:
                raise ValueError("graph manifest disagrees with independently verified sidecar")
            graphs[key] = graph_from_record(row)
    if set(graphs) != set(ids):
        missing = sorted(set(ids) - set(graphs))
        raise ValueError(f"{len(missing)} selected graphs missing: {missing[:5]}")
    return graphs


def load_symbolic_scores(path, ids):
    if path is None:
        return None
    scores = {}
    for row in jsonlines(path):
        key = row["id"]
        if key not in ids:
            continue
        value = float(row["priority"])
        if key in scores or not math.isfinite(value):
            raise ValueError("invalid or duplicate symbolic score")
        scores[key] = value
    if set(scores) != set(ids):
        raise ValueError("incomplete strong symbolic scores for eligible graph ids")
    return scores


def group_scores(frontier, scores=None):
    if scores is None:
        order = sorted(frontier.children, key=lambda c: c.candidate)
        values = {c.id: -float(c.candidate) for c in order}
    else:
        values = scores
        order = sorted(frontier.children, key=lambda c: (-values[c.id], c.candidate))
    ranked = [c.label for c in order]
    first = ranked.index(1)+1
    positives = [c for c in frontier.children if c.label]
    negatives = [c for c in frontier.children if not c.label]
    pair_auc = sum((values[p.id] > values[n.id]) + .5*(values[p.id] == values[n.id])
                   for p in positives for n in negatives)/(len(positives)*len(negatives))
    ap = sum(sum(ranked[:i+1])/(i+1) for i,y in enumerate(ranked) if y)/sum(ranked)
    return {"first_rank": first, "rr": 1/first, "ap": ap, "pair_auc": pair_auc,
            "hit_1": int(first<=1), "hit_2": int(first<=2), "hit_4": int(first<=4),
            "hit_8": int(first<=8), "failed_checks_before_first_positive": first-1}


def aggregate_metrics(frontiers, scores=None):
    if not frontiers:
        return None
    rows = [group_scores(g, scores) for g in frontiers]
    means = {k: statistics.mean(r[k] for r in rows) for k in rows[0]}
    return {"groups": len(rows), "candidate_memberships": sum(len(g.children) for g in frontiers),
            "unique_states": len({c.id for g in frontiers for c in g.children}), **means}


def ranking_report(frontiers, scores=None):
    complete = [g for g in frontiers if g.complete]
    families = sorted({g.family for g in frontiers})
    return {"all_observed_mixed": aggregate_metrics(frontiers, scores),
            "complete_survivor_mixed": aggregate_metrics(complete, scores),
            "families": {f: aggregate_metrics([g for g in frontiers if g.family == f], scores) for f in families}}


def frontier_batches(frontiers, graphs, max_graphs, max_nodes, seed=None):
    order = list(frontiers)
    if seed is not None:
        random.Random(seed).shuffle(order)
    batch, seen, size = [], set(), 0
    for g in order:
        add = {c.id for c in g.children} - seen
        n = sum(graphs[k].x.shape[0] for k in add)
        if batch and (len(seen)+len(add)>max_graphs or size+n>max_nodes):
            yield batch
            batch, seen, size = [], set(), 0
            add = {c.id for c in g.children}
            n = sum(graphs[k].x.shape[0] for k in add)
        batch.append(g)
        seen.update(add)
        size += n
    if batch:
        yield batch


def make_batch(groups, graphs, collate):
    keys = list(dict.fromkeys(c.id for g in groups for c in g.children))
    index = {k: i for i, k in enumerate(keys)}
    members = [[index[c.id] for c in g.children] for g in groups]
    labels = [[c.label for c in g.children] for g in groups]
    return keys, collate([graphs[k] for k in keys]), members, labels


def group_loss(logits, members, labels, objective, pos_weight=1.):
    import torch
    from torch.nn import functional as F
    terms = []
    for ids, y in zip(members, labels):
        z = logits[ids]
        positive = torch.tensor(y, dtype=torch.bool, device=z.device)
        if not positive.any() or positive.all():
            raise ValueError("mixed groups mandatory for all objectives")
        if objective == "pairwise":
            terms.append(F.softplus(z[~positive][:, None]-z[positive][None, :]).mean())
        elif objective == "listwise":
            terms.append(torch.logsumexp(z, dim=0)-torch.logsumexp(z[positive], dim=0))
        elif objective == "bce":
            weight = torch.as_tensor(pos_weight, dtype=z.dtype, device=z.device)
            terms.append(F.binary_cross_entropy_with_logits(z, positive.to(z.dtype), pos_weight=weight))
        else:
            raise ValueError("unknown objective")
    return torch.stack(terms).mean()


def tensor_bytes(tensor):
    import torch
    return bytes(tensor.detach().cpu().contiguous().view(torch.uint8).reshape(-1).tolist())


def weight_hash(model):
    h = hashlib.sha256()
    for name, value in model.state_dict().items():
        h.update(name.encode())
        h.update(tensor_bytes(value))
    return h.hexdigest()


def unique_graphs(frontiers, graphs):
    return [graphs[k] for k in dict.fromkeys(c.id for g in frontiers for c in g.children)]


def predict_scores(model, frontiers, graphs, batch_size, max_nodes):
    import torch
    from graph_model import FrontierRanker
    model.eval()
    selected = unique_graphs(frontiers, graphs)
    with torch.inference_mode():
        values, timing = FrontierRanker(model, batch_size, max_nodes).score_frontier(selected)
    return dict(zip((g.id for g in selected), values)), timing


def train(groups, graphs, objective, layers, hidden, dropout, seed, epochs, batch_size, max_nodes, lr, patience):
    import torch
    from torch import nn
    from graph_model import GraphModel, collate, train_normalization
    torch.manual_seed(seed)
    random.seed(seed)
    torch.use_deterministic_algorithms(True)
    model = GraphModel(hidden, layers, dropout)
    initial_hash = weight_hash(model)
    train_graphs = unique_graphs(groups["train"], graphs)
    model.set_normalization(*train_normalization(train_graphs))
    normalization_hash = hashlib.sha256(tensor_bytes(model.feature_mean)+tensor_bytes(model.feature_std)).hexdigest()
    memberships = [c for g in groups["train"] for c in g.children]
    positives = sum(c.label for c in memberships)
    class_weight = (len(memberships)-positives)/positives
    opt = torch.optim.AdamW(model.parameters(), lr=lr, weight_decay=1e-4)
    best = None
    best_state = None
    history = []
    started = time.perf_counter()
    for epoch in range(1, epochs+1):
        model.train()
        train_loss, total_groups = 0., 0
        for batch_groups in frontier_batches(groups["train"], graphs, batch_size, max_nodes, seed+epoch):
            _, b, member_indices, labels = make_batch(batch_groups, graphs, collate)
            opt.zero_grad(set_to_none=True)
            logits = model(b)
            loss = group_loss(logits, member_indices, labels, objective, class_weight)
            loss.backward()
            nn.utils.clip_grad_norm_(model.parameters(), 5.)
            opt.step()
            train_loss += float(loss.detach())*len(batch_groups)
            total_groups += len(batch_groups)
        scores, timing = predict_scores(model, groups["validation"], graphs, batch_size, max_nodes)
        validation = ranking_report(groups["validation"], scores)
        val = validation["all_observed_mixed"]
        history.append({"epoch":epoch, "training_group_loss":train_loss/total_groups,
                        "validation":validation, "validation_inference":timing})
        criterion = (val["rr"], val["pair_auc"])
        if best is None or criterion > best:
            best, best_state, best_epoch = criterion, copy.deepcopy(model.state_dict()), epoch
        if epoch-best_epoch >= patience:
            break
    model.load_state_dict(best_state)
    return model, {"objective":objective,"seed":seed,"initial_weights_sha256":initial_hash,
                   "normalization_sha256":normalization_hash,"normalization":"unique eligible training graphs only",
                   "train_memberships":len(memberships),"train_unique_graphs":len(train_graphs),
                   "train_positive_memberships":positives,"bce_positive_weight":class_weight,
                   "group_weighting":"equal weight per observed mixed sibling group, same eligible rows and batches for all objectives",
                   "selection":"validation macro MRR then pairwise AUC","best_epoch":best_epoch,
                   "training_wall_ms":(time.perf_counter()-started)*1000,"history":history}


def split_summary(groups):
    return {s: ranking_report(gs) for s,gs in groups.items()}


def sha(path):
    h=hashlib.sha256()
    with Path(path).open("rb") as f:
        for c in iter(lambda:f.read(1024*1024),b""):h.update(c)
    return h.hexdigest()


def main():
    parser=argparse.ArgumentParser(description="Grouped sibling ranker training; exact common filter, frozen family splits")
    parser.add_argument("--frontiers",required=True)
    parser.add_argument("--graphs",action="append")
    parser.add_argument("--policy",default="original",
                        choices=["original","augmented-original","fresh-expanded-strict","fresh-composition-heldout"])
    parser.add_argument("--symbolic-scores")
    parser.add_argument("--require-complete",action="store_true")
    parser.add_argument("--objective",choices=["bce","pairwise","listwise"],default="pairwise")
    parser.add_argument("--layers",type=int,choices=[0,3,4],default=3)
    parser.add_argument("--hidden",type=int,default=32)
    parser.add_argument("--dropout",type=float,default=.10)
    parser.add_argument("--epochs",type=int,default=16)
    parser.add_argument("--batch-size",type=int,default=32)
    parser.add_argument("--max-nodes",type=int,default=16000)
    parser.add_argument("--lr",type=float,default=1e-3)
    parser.add_argument("--patience",type=int,default=6)
    parser.add_argument("--seed",type=int,default=17)
    parser.add_argument("--threads",type=int,default=2)
    parser.add_argument("--output",required=True)
    parser.add_argument("--audit-only",action="store_true")
    parser.add_argument("--full-original-test")
    args=parser.parse_args()
    groups,ids,counters,leakage=load_frontiers(args.frontiers,args.policy,args.require_complete)
    symbolic=load_symbolic_scores(args.symbolic_scores,ids)
    out=Path(args.output);out.mkdir(parents=True,exist_ok=True)
    report={"scope":"only verified labels on mixed observed siblings after common exact local filter; model emits scalar priority, not calibrated posterior or prune",
            "policy":args.policy,"leakage_audit":leakage,"frontier_counts":counters,
            "manifest_sha256":sha(args.frontiers),"unranked":split_summary(groups)}
    if symbolic is not None:
        report["strong_symbolic"]={s:ranking_report(gs,symbolic) for s,gs in groups.items()}
        report["symbolic_scores_sha256"]=sha(args.symbolic_scores)
    else:
        report["strong_symbolic"]=None
        report["strong_symbolic_unmeasured_reason"]="no independent preverification priority sidecar supplied; common-filter grammar order is not a strong symbolic ranker"
    if not args.audit_only:
        if not args.graphs or args.epochs<1 or args.batch_size<1 or args.patience<1:
            raise ValueError("graph files and positive training bounds required")
        import torch
        from graph_model import save_model
        torch.set_num_threads(args.threads)
        torch.set_num_interop_threads(1)
        graphs=load_selected_graphs(args.graphs,ids)
        report["graph_sha256"]={str(Path(p).name):sha(p) for p in args.graphs}
        model,history=train(groups,graphs,args.objective,args.layers,args.hidden,args.dropout,args.seed,
                            args.epochs,args.batch_size,args.max_nodes,args.lr,args.patience)
        save_model(model,out/"checkpoint.pt")
        report["checkpoint_sha256"]=sha(out/"checkpoint.pt")
        report["architecture"]=model.config
        report["training"]=history
        report["learned"]={}
        with (out/"frontier-predictions.jsonl").open("w",encoding="utf-8") as f:
            for split,fs in groups.items():
                scores,timing=predict_scores(model,fs,graphs,args.batch_size,args.max_nodes)
                report["learned"][split]={**ranking_report(fs,scores),"inference":timing}
                for g in fs:
                    row={"frontier_id":g.id,"split":split,"family":g.family,"complete":g.complete,
                         "children":[{"id":c.id,"candidate":c.candidate,"label":c.label,"score":scores[c.id]}
                                     for c in g.children]}
                    f.write(json.dumps(row,allow_nan=False)+"\n")
        if args.full_original_test:
            if args.policy not in ("original","augmented-original","fresh-expanded-strict"):
                raise ValueError("original test is only admissible for policies with original holdout")
            from graph_model import graph_from_record,evaluate
            test=[graph_from_record(r) for r in jsonlines(args.full_original_test) if r["split"]=="test"]
            if any(g.family not in {f.family for f in groups["test"]} for g in test):
                raise ValueError("full original test family mismatch")
            report["full_original_test_sha256"]=sha(args.full_original_test)
            report["full_original_test"]=evaluate(model,test,args.batch_size,args.max_nodes)[0]
    (out/"report.json").write_text(json.dumps(report,indent=2,allow_nan=False)+"\n",encoding="utf-8")
    print(json.dumps({"selected_groups":{s:len(gs) for s,gs in groups.items()},"out":str(out)},allow_nan=False))


if __name__=="__main__":
    main()
