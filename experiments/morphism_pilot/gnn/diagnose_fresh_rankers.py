import argparse
import collections
import gzip
import hashlib
import json
import math
import re
import statistics
import time
import zipfile
from pathlib import Path

import numpy as np
from threadpoolctl import threadpool_limits

from audit_sibling_complete import evaluate_group,jsonlines
from evaluate_fresh_complete import Graph,NumpyFrontierRanker,check_model_artifact,load_complete,load_graphs


def mean(x):return statistics.mean(x) if len(x) else None

def quantiles(xs):
    a=sorted(xs)
    return {"count":len(a),"mean":mean(a),"p50":statistics.median(a),
            "p95":a[math.ceil(.95*len(a))-1],"max":a[-1]}


def signature(g,layers):
    if layers:
        colors=[hashlib.blake2b(row.tobytes(),digest_size=16).digest() for row in g.x]
        neighbor=[[] for _ in colors]
        for s,t,r in g.edges:
            neighbor[t].append((int(r),int(s)))
            neighbor[s].append((int(r)+16,int(t)))
        for _ in range(layers):
            updated=[]
            for i,adj in enumerate(neighbor):
                tokens=sorted(bytes([r])+colors[j] for r,j in adj)
                updated.append(hashlib.blake2b(colors[i]+b"".join(tokens),digest_size=16).digest())
            colors=updated
    else:colors=[row.tobytes() for row in g.x]
    role=g.x[:,16:19].argmax(1)
    co=tuple(tuple(sorted(collections.Counter(colors[i] for i,r in enumerate(role) if r==j).items())) for j in range(3))
    hist=tuple(np.bincount(g.edges[:,2],minlength=16))
    return co,hist


def collision(groups,sigs):
    out={}
    for subset,gs in (("all",groups),("mixed",[g for g in groups if 0<g["positive"]<g["size"]]),
                      ("multi_all_positive",[g for g in groups if g["size"]>=2 and g["positive"]==g["size"]])):
        eligible=[g for g in gs if g["size"]>=2]
        same=sum(len({sigs[c["id"]] for c in g["children"]})==1 for g in eligible)
        pn=pn_same=pp=pp_same=0
        for g in eligible:
            cs=g["children"]
            for i,a in enumerate(cs):
                for b in cs[i+1:]:
                    if a["h"]!=b["h"]:
                        pn+=1;pn_same+=sigs[a["id"]]==sigs[b["id"]]
                    elif a["h"]==1 and a["c"]!=b["c"]:
                        pp+=1;pp_same+=sigs[a["id"]]==sigs[b["id"]]
        out[subset]={"multi_groups":len(eligible),"all_children_same_signature":same,
                     "positive_negative_pairs":pn,"pn_collision_pairs":pn_same,
                     "unequal_cost_positive_pairs":pp,"unequal_cost_positive_collision_pairs":pp_same}
    return out


def pair_and_tie_stats(groups,scores,tol=1e-6):
    pn=collections.Counter();cost=collections.Counter();near_groups=exact_groups=0
    mixed=0;badfirst=0
    ranges=[]
    for g in groups:
        cs=g["children"]
        if len(cs)<2:continue
        vs=[scores[c["id"]] for c in cs];spread=max(vs)-min(vs);ranges.append(spread)
        if 0<g["positive"]<len(cs):
            mixed+=1
            near_groups+=spread<=tol
            exact_groups+=spread==0
            first=min(cs,key=lambda c:(-scores[c["id"]],c["candidate"]))
            badfirst+=not first["h"]
        for i,a in enumerate(cs):
            for b in cs[i+1:]:
                if a["h"]!=b["h"]:
                    p,n=(a,b) if a["h"] else (b,a)
                    d=scores[p["id"]]-scores[n["id"]]
                    pn["near_tie" if abs(d)<=tol else "correct" if d>0 else "wrong"]+=1
                elif a["h"]==b["h"]==1 and a["c"]!=b["c"]:
                    cheap,expensive=(a,b)if a["c"]<b["c"] else(b,a)
                    d=scores[cheap["id"]]-scores[expensive["id"]]
                    cost["near_tie" if abs(d)<=tol else "correct" if d>0 else "wrong"]+=1
    return {"mixed_groups":mixed,"all_scores_exact_tie_mixed":exact_groups,"all_scores_near_tie_mixed":near_groups,
            "wrong_first_mixed":badfirst,"pn_pairs":dict(pn),"unequal_cost_positive_pairs":dict(cost),
            "score_spread_quantiles":quantiles(ranges)}


def train_sizes(frontiers,graph_paths):
    policies=("fresh-expanded-strict","fresh-composition-heldout")
    ids={p:set() for p in policies}
    for r in jsonlines(frontiers):
        if not(r["observedPositiveSurvivors"] and r["observedNegativeSurvivors"]):continue
        for p in policies:
            if r["splits"][p]=="train":
                ids[p].update(c["id"] for c in r["children"] if c["survivesLocalFilter"])
    want=set.union(*ids.values());sizes={}
    for path in graph_paths:
        with gzip.open(path,"rb")as f:
            for line in f:
                m=re.match(rb'\{"id":"([^"]+)"',line)
                if m is None:continue
                key=m.group(1).decode()
                if key in want:
                    r=json.loads(line);sizes[key]=(len(r["nodes"]),len(r["edges"]))
    if set(sizes)!=want:raise ValueError("missing exact selected train graph sizes")
    return {p:{"nodes":quantiles([sizes[k][0]for k in ks]),"edges":quantiles([sizes[k][1]for k in ks])}for p,ks in ids.items()}


def model_scores(model,groups,graphs):
    ranker=NumpyFrontierRanker(model,32,8192,True)
    result={};started=time.perf_counter()
    for g in groups:
        cs=g["children"]
        if len(cs)<2:
            result.update({c["id"]:0. for c in cs});continue
        vals,_=ranker.score_frontier([graphs[c["id"]]for c in cs])
        result.update(zip((c["id"]for c in cs),vals))
    return result,(time.perf_counter()-started)*1000


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--fresh-dir",required=True);p.add_argument("--artifacts",required=True)
    p.add_argument("--old-frontiers",required=True);p.add_argument("--old-graphs",action="append",required=True)
    p.add_argument("--output",required=True);args=p.parse_args()
    base=Path(args.fresh_dir)
    protocol=json.loads((base/"FRESH_LIST_MANIFEST.json").read_text())
    groups,ids=load_complete(base/"fresh-list-frontiers.jsonl.gz",set(protocol["families"]),"finite-relational-structures")
    graphs=load_graphs(base/"fresh-list-graphs.jsonl.gz",ids)
    raw={r["id"]:r for r in jsonlines(base/"fresh-list-frontiers.jsonl.gz")}
    symbolic={r["id"]:r["priority"] for r in jsonlines(base/"fresh-list-symbolic.jsonl.gz")}
    unranked={c["id"]:-float(c["candidate"])for g in groups for c in g["children"]}
    meta={r["id"]:r for r in protocol["presentations"]}
    fresh_sizes={"nodes":quantiles([len(g.x)for g in graphs.values()]),"edges":quantiles([len(g.edges)for g in graphs.values()])}
    old_sizes=train_sizes(args.old_frontiers,args.old_graphs)
    node_total=sum(len(g.x)for g in graphs.values())
    feature_count=sum((g.x!=0).sum(axis=0) for g in graphs.values())
    sig0={k:signature(g,0)for k,g in graphs.items()}
    sig3={k:signature(g,3)for k,g in graphs.items()}
    report={"scope":"descriptive frozen fresh diagnosis; no fitting or score reversal",
            "fresh_graph_sizes":fresh_sizes,"training_graph_sizes":old_sizes,"fresh_nodes":node_total,
            "fresh_feature_nonzero_counts":feature_count.tolist(),
            "pooled_mlp_exact_input_collisions":collision(groups,sig0),
            "three_round_relational_wl_sufficient_collisions":collision(groups,sig3),
            "symbolic_pair_stats":pair_and_tie_stats(groups,symbolic),
            "unranked_pair_stats":pair_and_tie_stats(groups,unranked),"models":[]}
    allscores={}
    with threadpool_limits(1):
        for path in sorted(Path(args.artifacts).glob("*.zip")):
            r,model,digest,_=check_model_artifact(path,set(protocol["families"]),"finite-relational-structures")
            scores,elapsed=model_scores(model,groups,graphs)
            key=r["policy"]+"/"+str(r["architecture"]["layers"])+"/"+r["training"]["objective"]
            allscores[key]=scores
            unseen=np.flatnonzero((model.w["feature_mean"]==0)&(model.w["feature_std"]==1)&(feature_count>0))
            active=sum(int(np.any(g.x[:,unseen]!=0,axis=1).sum())for g in graphs.values()) if len(unseen) else 0
            deltas=collections.Counter();wins=losses=ties=0
            for g in groups:
                cs=g["children"]
                diff=evaluate_group(cs,scores)["cost"]-evaluate_group(cs,symbolic)["cost"]
                deltas[g["presentation"]]+=diff
                wins+=diff<0;losses+=diff>0;ties+=diff==0
            ranked=sorted(deltas.items(),key=lambda x:-x[1])
            report["models"].append({"key":key,"checkpoint_sha256":digest,"unseen_active_dims":unseen.tolist(),
                  "nodes_with_unseen_active_features":active,"fraction_fresh_nodes_unseen":active/node_total,
                  "pair_and_tie_stats":pair_and_tie_stats(groups,scores),"total_node_delta":sum(deltas.values()),
                  "presentation_wins":sum(v<0 for v in deltas.values()),"presentation_losses":sum(v>0 for v in deltas.values()),
                  "presentation_ties":sum(v==0 for v in deltas.values()),"top_positive_cost_deltas":ranked[:5],
                  "cost_after_excluding_largest_harm_descriptive":sum(deltas.values())-ranked[0][1],
                  "frontier_cost_wins":wins,"frontier_cost_losses":losses,"frontier_cost_ties":ties,
                  "diagnostic_scoring_wall_ms":elapsed})
            print(key,report["models"][-1]["pair_and_tie_stats"]["pn_pairs"],flush=True)
    examples=[]
    for g in groups:
        if g["size"]!=2 or g["positive"]!=1:continue
        cs=g["children"];sym=evaluate_group(cs,symbolic);bad=[k for k,v in allscores.items()if evaluate_group(cs,v)["cost"]>sym["cost"]]
        if not bad:continue
        rr=raw[g["id"]];p0=meta[g["presentation"]]
        child=[]
        for c,rc in zip(cs,rr["children"]):
            child.append({**c,"symbolic_priority":symbolic[c["id"]],
                          "propagated_domain_sizes":[int(d).bit_count()for d in rc["propagatedDomains"]],
                          "assignments":rc["assignments"],"model_scores":{k:v[c["id"]]for k,v in allscores.items()}})
        examples.append({"id":g["id"],"presentation":g["presentation"],"gadget":p0["gadget"],
                         "source_variables":len(p0["sourceLists"]),"source_lists":p0["sourceLists"],
                         "binary_disjoint":p0["sourceBinaryDisjoint"],"triple_nae":p0["sourceTripleNAE"],
                         "parent_assignments":rr["parentAssignments"],"next_symbol":rr["nextSymbol"],
                         "children":child,"models_worse_than_symbolic":bad})
    examples.sort(key=lambda e:(e["source_variables"],len(e["parent_assignments"]),-len(e["models_worse_than_symbolic"]),e["id"]))
    report["small_posthoc_counterexamples"]=examples[:5]
    Path(args.output).write_text(json.dumps(report,indent=2,allow_nan=False)+"\n")


if __name__=="__main__":main()
