import argparse
import hashlib
import json
import math
from pathlib import Path

import numpy as np
from geometric_dual import digest, fit_pca, embed_pairs, expected_rank_metrics

SEED = 73215
WIDTH = 256
ROUNDS = 2
HIDDEN = 32
SHUFFLES = 99


def structure(g, mode):
    assert g["schema"] == "lean-proof-expr-dag-v1" and g["proofValues"] is True
    assert set(g) == {"schema", "proofValues", "maxDepth", "roots", "symbols", "nodes"}
    assert g["maxDepth"] == 1 and len(g["roots"]) == 1
    n = len(g["nodes"])
    syms = g["symbols"]
    root = n + g["roots"][0]
    assert n <= root < n + len(syms)
    adj = [[] for _ in range(n + len(syms))]
    labels = []

    def edge(i, j, role):
        assert 0 <= j < len(adj)
        adj[i].append((role, j))

    for i, row in enumerate(g["nodes"]):
        tag, *a = row
        base = ["expr", tag]
        def e(j, role):
            assert 0 <= j < n
            edge(i, j, role)
        if tag in ("levelParam", "bvar"): base.append(a[0])
        elif tag == "nat": base.append(str(a[0]))
        elif tag in ("levelZero", "string"): pass
        elif tag in ("levelSucc", "sort"): e(a[0], "child")
        elif tag in ("levelMax", "levelIMax", "app"):
            e(a[0], "left")
            e(a[1], "right")
        elif tag in ("lam", "forall"):
            base.append(a[0])
            e(a[1], "type")
            e(a[2], "body")
        elif tag == "let":
            base.append(a[0])
            e(a[1], "type")
            e(a[2], "value")
            e(a[3], "body")
        elif tag == "const":
            assert 0 <= a[0] < len(syms)
            edge(i, n+a[0], "constant")
            for j, l in enumerate(a[1]): e(l, f"universe{j}")
        elif tag == "proj":
            assert 0 <= a[0] < len(syms)
            edge(i, n+a[0], "projection")
            base.append(a[1])
            e(a[2], "subject")
        else:
            raise ValueError(f"unsupported {tag}")
        labels.append(digest(base))
    for j, s in enumerate(syms):
        i = n+j
        assert set(s) == {"type", "value", "depth", "kind", "universeArity"}
        if i == root:
            assert s["kind"] == "theorem" and s["type"] is not None and s["value"] is not None
            assert 0 <= s["value"] < n
            if mode != "statement":
                edge(i, s["value"], "root-proof")
        else:
            assert s["value"] is None, "dependency body leakage"
        if s["type"] is not None and (i != root or mode != "proof"):
            assert 0 <= s["type"] < n
            edge(i, s["type"], "declaration-type")
        labels.append(digest(["symbol", i == root, s["kind"], s["universeArity"]]))
    reachable = set([root])
    queue = [root]
    while queue:
        i = queue.pop()
        for _, j in adj[i]:
            if j not in reachable:
                reachable.add(j)
                queue.append(j)
    order = sorted(reachable)
    remap = {i: k for k, i in enumerate(order)}
    out = [[] for _ in order]
    for i in order:
        for role, j in adj[i]:
            out[remap[i]].append(("out:"+role, remap[j]))
            out[remap[j]].append(("in:"+role, remap[i]))
    return [labels[i] for i in order], out


def normalized(v):
    return v / max(np.linalg.norm(v), 1e-15)


def wl(labels, adj):
    result = []
    for step in range(ROUNDS+1):
        h = np.zeros(WIDTH)
        for x in labels:
            h[int(x[:16], 16) % WIDTH] += 1
        result.append(normalized(np.sqrt(h)))
        if step < ROUNDS:
            labels = [digest([v, sorted((r, labels[j]) for r, j in adj[i])]) for i, v in enumerate(labels)]
    return np.concatenate(result) / math.sqrt(ROUNDS+1)


def random_array(key, shape):
    h = int(digest([SEED, key])[:16], 16)
    rng = np.random.default_rng(h)
    return rng.standard_normal(shape) / math.sqrt(shape[-1])


def frozen_gnn(labels, adj):
    x = np.vstack([random_array(["label", x], (HIDDEN,)) for x in labels])
    grouped = {}
    for i, neighbors in enumerate(adj):
        for role, j in neighbors:
            grouped.setdefault(role, []).append((i, j))
    groups = {}
    for role, edges in grouped.items():
        a = np.array(edges, dtype=int)
        groups[role] = (a[:,0], a[:,1])
    degree = np.maximum(1, np.array([len(a) for a in adj]))[:,None]
    result = []
    for step in range(ROUNDS+1):
        result.extend([normalized(x.mean(0)), normalized(x.std(0))])
        if step < ROUNDS:
            acc = np.zeros_like(x)
            for role in sorted(groups):
                i, j = groups[role]
                W = random_array([step, role], (HIDDEN, HIDDEN))
                np.add.at(acc, i, x[j] @ W)
            x = np.tanh(x @ random_array([step, "self"], (HIDDEN,HIDDEN)) + acc / degree)
    return normalized(np.concatenate(result))


def fit_map(X, Y):
    mx, my = X.mean(0), Y.mean(0)
    A, B = X-mx, Y-my
    U, s, Vt = np.linalg.svd(A.T @ B, full_matrices=False)
    R = U @ Vt
    sc = max(1e-12, float(s.sum()/max(1e-12, (A*A).sum())))
    return mx, my, R, sc


def models(X, Y, A, B):
    mx, my, R, sc = fit_map(X, Y)
    P = (A-mx) @ R
    Q = (B-my) @ R.T
    return {
        "identity": (A,B),
        "translation": (A-mx+my,B-my+mx),
        "orthogonal": (P+my,Q+mx),
        "orthogonal_scale": (sc*P+my,Q/sc+mx),
    }, sc


def measure(F, G, B, A, pairs):
    return {
        "a_to_b": {"mse": float(np.mean(np.sum((F-B)**2, axis=1))),
                   "global": expected_rank_metrics(F,B,pairs,"global"),
                   "family": expected_rank_metrics(F,B,pairs,"family"),
                   "module": expected_rank_metrics(F,B,pairs,"module")},
        "b_to_a": {"mse": float(np.mean(np.sum((G-A)**2, axis=1))),
                   "global": expected_rank_metrics(G,A,pairs,"global"),
                   "family": expected_rank_metrics(G,A,pairs,"family"),
                   "module": expected_rank_metrics(G,A,pairs,"module")},
    }


def average_mrr(F,G,B,A,pairs):
    return (expected_rank_metrics(F,B,pairs,"global")["mrr"] +
            expected_rank_metrics(G,A,pairs,"global")["mrr"])/2


def evaluate(records, pairs, split):
    train = [p for p in pairs if p["split"] == "train"]
    test = [p for p in pairs if p["split"] == split]
    if len(train) < 4 or len(test) < 4:
        return {"status": "insufficient_pairs", "anchor_pairs": len(train), "eval_pairs": len(test)}
    X0,Y0 = embed_pairs(records, train)
    A0,B0 = embed_pairs(records, test)
    train_set = {tuple(z) for z in np.vstack((X0,Y0))}
    raw = measure(A0,B0,B0,A0,test)
    info = {"anchor_pairs":len(train), "eval_pairs":len(test),
            "raw_identical":int(np.sum(np.linalg.norm(A0-B0, axis=1)<1e-12)),
            "raw_identity":raw,
            "cross_split_equal_embeddings":sum(tuple(z) in train_set for z in np.vstack((A0,B0)))}
    try:
        mu,V,rank = fit_pca(X0,Y0)
    except ValueError:
        return dict(info, status="zero_anchor_rank")
    X,Y,A,B = [(z-mu)@V for z in (X0,Y0,A0,B0)]
    mapping, scale = models(X,Y,A,B)
    info.update(status="ok", train_rank=rank, pca_dim=V.shape[1], scale=scale,
        transformed={k:measure(F,G,B,A,test) for k,(F,G) in mapping.items()})
    rng = np.random.default_rng(SEED)
    null = {"orthogonal":[], "orthogonal_scale":[]}
    for _ in range(SHUFFLES):
        perm = rng.permutation(len(train))
        shuffled, _ = models(X,Y[perm],A,B)
        for k in null:
            F,G = shuffled[k]
            null[k].append(average_mrr(F,G,B,A,test))
    info["shuffled_anchor_global_mrr"] = {}
    for k,scores in null.items():
        F,G = mapping[k]
        obs = average_mrr(F,G,B,A,test)
        info["shuffled_anchor_global_mrr"][k] = {
            "mean":float(np.mean(scores)), "p95": float(np.quantile(scores,.95)),
            "p_ge_plus_one":(1+sum(v>=obs-1e-12 for v in scores))/(SHUFFLES+1)
        }
    return info


def main():
    p=argparse.ArgumentParser()
    p.add_argument("root", type=Path)
    p.add_argument("--split", choices=["validation","test"], default="validation")
    p.add_argument("--gnn", action="store_true")
    p.add_argument("--cohort", choices=["all","registry","same_type"], default="all")
    args=p.parse_args()
    report = {"split": args.split, "gnn_seed": SEED, "cohorts": {}}
    cohorts = ("registry", "same_type") if args.cohort == "all" else (args.cohort,)
    for cohort in cohorts:
        base=args.root/cohort
        pairs=json.loads((base/"pairs.json").read_text())
        names=json.loads((base/"evaluator-names.json").read_text())
        ids=[p[k] for p in pairs for k in ("sourceId","targetId")]
        assert len(ids)==len(set(ids)) and len(names)==len(pairs)
        assert {r["pairId"] for r in names}=={p["pairId"] for p in pairs}
        if cohort=="same_type":
            assert all(not r["sameRawProof"] and not r["directReference"] for r in names)
        needed={p[k] for p in pairs if p["split"] in ("train",args.split) for k in ("sourceId","targetId")}
        result={"pairs":len(pairs), "split_counts":{s:sum(p["split"]==s for p in pairs) for s in ("train","validation","test")},
                "raw_proof_equal": sum(r["sameRawProof"] for r in names),
                "direct_cross_reference": sum(r["directReference"] for r in names),
                "both_constant_head": sum(r["bothConstHeadProof"] for r in names),
                "graphs_sha256": hashlib.sha256((base/"graphs.jsonl").read_bytes()).hexdigest()}
        records={}
        equality={}
        seen=set()
        for line in (base/"graphs.jsonl").read_text().splitlines():
            if not line.strip(): continue
            r=json.loads(line)
            i,g=r["id"],r["graph"]
            assert set(r)=={"id","graph"} and i not in seen
            seen.add(i)
            equality[i]=digest(g)
            for mode in ("statement","proof","full"):
                labels,adj=structure(g,mode)
                if i in needed:
                    records.setdefault(f"wl_{mode}",{})[i]=wl(labels,adj)
                    if args.gnn:
                        records.setdefault(f"frozen_gnn_{mode}",{})[i]=frozen_gnn(labels,adj)
        assert seen==set(ids)
        result["exact_anonymous_full_graph_pairs"] = sum(equality[p["sourceId"]]==equality[p["targetId"]] for p in pairs)
        result["geometry"]={k:evaluate(v,pairs,args.split) for k,v in records.items()}
        report["cohorts"][cohort]=result
    print(json.dumps(report,indent=2,sort_keys=True,allow_nan=False))


if __name__=="__main__":
    main()
