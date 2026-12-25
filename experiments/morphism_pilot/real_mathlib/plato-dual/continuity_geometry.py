import argparse
import collections
import hashlib
import itertools
import json
from pathlib import Path

import numpy as np
import torch

from fixed_geometry import load_rows, features, SEEDS


def jsonl(path):
    return [json.loads(s) for s in Path(path).read_text().splitlines() if s.strip()]


def raw_hash(g):
    return hashlib.sha256(json.dumps(g,sort_keys=True,separators=(",",":"),ensure_ascii=False).encode()).hexdigest()


def contiguous(a,b):
    return (a["accepted"] and b["accepted"] and a["blockId"] is not None
            and a["module"]==b["module"] and a["theorem"]==b["theorem"]
            and a["blockId"]==b["blockId"]
            and b["eventOrdinal"]==a["eventOrdinal"]+1
            and a["sourceEnd"] is not None and b["sourceStart"] is not None
            and a["sourceEnd"]<=b["sourceStart"]
            and a["afterGoalIds"]==b["beforeGoalIds"]
            and a["afterGraphHash"]==b["beforeGraphHash"])


def chains(raw,split):
    md=jsonl(Path(raw)/("evaluator-events-"+split+".jsonl"))
    graphrows=jsonl(Path(raw)/("trace-"+split+".jsonl"))
    states={r["id"]:r for r in graphrows}
    assert len(states)==len(graphrows)
    groups=collections.defaultdict(list)
    accepted=set()
    for r in md:
        assert r["split"]==split
        if r["kind"]=="block":
            continue
        assert r["kind"]=="event"
        if r["accepted"]:
            s=states[r["id"]]
            assert r["id"] not in accepted
            accepted.add(r["id"])
            for k in ("before","after"):
                assert raw_hash(s[k])==r[k+"GraphHash"]
                assert len(s[k]["rootRecords"])==len(r[k+"GoalIds"])
        groups[r["module"],r["theorem"],r["blockId"]].append(r)
    assert accepted==set(states)
    paths=[]
    for group in groups.values():
        path=[]
        for e in sorted(group,key=lambda r:r["eventOrdinal"]):
            if not e["accepted"] or path and not contiguous(path[-1],e):
                if path:
                    paths.append(path)
                path=[]
            if e["accepted"]:
                path.append(e)
        if path:
            paths.append(path)
    assert sum(map(len,paths))==len(states)
    return paths


def turning(paths,rows,seed):
    X,Y=features(rows,seed)
    pos={r[0]:i for i,r in enumerate(rows)}
    first=[]
    second=[]
    entries=[]
    for p in paths:
        if len(p)<2:
            continue
        for a,b in zip(p,p[1:]):
            i,j=pos[a["id"]],pos[b["id"]]
            mismatch=float(np.linalg.norm(Y[i]-X[j]))
            assert mismatch<=1e-6, f"encoded continuity violation {mismatch}"
            u,v=Y[i]-X[i],Y[j]-X[j]
            nu,nv=np.linalg.norm(u),np.linalg.norm(v)
            chord=np.linalg.norm(u+v)
            if nu>1e-12 and nv>1e-12:
                first.append(u/nu)
                second.append(v/nv)
                cos=float(np.clip(np.dot(u,v)/nu/nv,-1,1))
            else:
                cos=None
            entries.append({"first":a["id"],"second":b["id"],"first_norm":float(nu),
                            "second_norm":float(nv),"join_embedding_mismatch":mismatch,
                            "turning_cosine":cos,"turning_degrees":None if cos is None else float(np.degrees(np.arccos(cos))),
                            "path_over_chord":float((nu+nv)/chord) if chord>1e-12 else None,
                            "terminal":not b["afterGoalIds"]})
    report={"adjacent_step_pairs":len(entries),"nonzero_angle_count":len(first),"pairs":entries,
            "mean_cosine":None,"mean_angle_degrees":None,"permuted_successor_cosine":None}
    if first:
        A=np.stack(first);B=np.stack(second)
        cos=np.clip(np.sum(A*B,axis=1),-1,1)
        report["mean_cosine"]=float(cos.mean())
        report["mean_angle_degrees"]=float(np.degrees(np.arccos(cos)).mean())
        if len(first)<=8:
            vals=[float(np.sum(A*B[list(p)],axis=1).mean()) for p in itertools.permutations(range(len(first)))]
            report["permuted_successor_cosine"]={"permutations":len(vals),"mean":float(np.mean(vals)),
                 "q05":float(np.quantile(vals,.05)),"q95":float(np.quantile(vals,.95)),
                 "fraction_ge_observed":float(np.mean(np.array(vals)>=cos.mean()-1e-12))}
    return report


def main():
    p=argparse.ArgumentParser()
    p.add_argument("raw")
    p.add_argument("encoded")
    a=p.parse_args()
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    report={"experiment":"local turning along exact provenance-contiguous focused tactic states; no training or full-theorem path claim",
            "reserved_test_read":False,"splits":{}}
    for split,n,expected in (("train",105,{1:93,2:6}),("validation",33,{1:21,2:6})):
        paths=chains(a.raw,split)
        histogram=dict(collections.Counter(map(len,paths)))
        assert histogram==expected,histogram
        rows,digest=load_rows(a.encoded,"trace-"+split,n)
        r={"path_length_histogram":histogram,"encoded_digest":digest,"variants":{}}
        for name,seed in [("wl",None)]+[(f"frozen_gnn_{s}",s) for s in SEEDS]:
            r["variants"][name]=turning(paths,rows,seed)
        report["splits"][split]=r
    print(json.dumps(report,indent=2,allow_nan=False))


if __name__=="__main__":
    main()
