import argparse
import collections
import gzip
import json
import math
import random
import statistics
import zipfile
from pathlib import Path


def jsonlines(path):
    path=Path(path)
    opener=gzip.open if path.suffix==".gz" else open
    with opener(path,"rt",encoding="utf-8") as f:
        for line in f:
            if line.strip():yield json.loads(line)


def mean(xs):
    return statistics.mean(xs) if xs else None


def median(xs):
    return statistics.median(xs) if xs else None


def tie_expected(children, scores):
    order=sorted(children,key=lambda c:(-scores[c["id"]],c["candidate"]))
    cost=rank=0
    i=0
    while i<len(order):
        j=i+1
        while j<len(order) and scores[order[j]["id"]]==scores[order[i]["id"]]:j+=1
        block=order[i:j]
        pos=[c for c in block if c["h"]];neg=[c for c in block if not c["h"]]
        if pos:
            p,n=len(pos),len(neg);m=p+n
            expected_cost=cost+sum(c["c"] for c in neg)/(p+1)+mean([c["c"] for c in pos])
            denom=math.comb(m,p)
            rr=sum(math.comb(m-k,p-1)/denom/(rank+k) for k in range(1,n+2))
            return {"cost":expected_cost,"rr":rr,"first_rank":rank+(m+1)/(p+1),
                    "mixed_boundary_tie":bool(neg),"boundary_tie_size":m}
        cost+=sum(c["c"] for c in neg);rank+=len(block);i=j
    return {"cost":cost,"rr":None,"first_rank":None,"mixed_boundary_tie":False,"boundary_tie_size":0}


def evaluate_group(children,scores):
    if any(c["h"] not in (0,1) or c["c"]<0 for c in children):
        raise ValueError("invalid verified cost record")
    order=sorted(children,key=lambda c:(-scores[c["id"]],c["candidate"]))
    cost=0;first=None
    for i,c in enumerate(order,1):
        cost+=c["c"]
        if c["h"]:
            first=i;break
    positives=[c for c in children if c["h"]]
    oracle=min((c["c"] for c in positives),default=sum(c["c"] for c in children))
    t=tie_expected(children,scores)
    return {"cost":cost,"oracle":oracle,"regret":cost-oracle,"first_rank":first,
            "rr":1/first if first else None,"hit1":int(first==1),
            "tie_cost":t["cost"],"tie_rr":t["rr"],"mixed_boundary_tie":t["mixed_boundary_tie"]}


def selection_strata(rows):
    by=collections.defaultdict(list)
    for r in rows:by[(r["complete"],r["size"])].append(r)
    return {f"{'complete' if c else 'incomplete'}-observed-size-{n}":brief(rs)
            for (c,n),rs in sorted(by.items())}


def brief(rows):
    if not rows:return None
    return {"frontiers":len(rows),"presentations":len({r["presentation"] for r in rows}),
            "mean_observed_children":mean([r["size"] for r in rows]),
            "mean_domain_survivors":mean([r["domain"] for r in rows]),
            "observed_positive_fraction":sum(r["positive"] for r in rows)/sum(r["size"] for r in rows),
            "mean_positives_per_frontier":mean([r["positive"] for r in rows]),
            "oracle_mean_cost":mean([r["methods"]["unranked"]["oracle"] for r in rows])}


def summary(rows,method):
    if not rows:return None
    vals=[r["methods"][method] for r in rows]
    solved=[v for v in vals if v["rr"] is not None]
    costs=[v["cost"] for v in vals]
    oracle=sum(v["oracle"] for v in vals)
    by=collections.defaultdict(list)
    for r in rows:by[r["presentation"]].append(r["methods"][method])
    macro_cost=mean([mean([v["cost"] for v in vs]) for vs in by.values()])
    macro_rr=mean([mean([v["rr"] for v in vs if v["rr"] is not None])
                   for vs in by.values() if any(v["rr"] is not None for v in vs)])
    return {"frontiers":len(rows),"presentations":len(by),"solved_frontiers":len(solved),
            "total_exact_solver_cost":sum(costs),"mean_exact_solver_cost":mean(costs),
            "median_exact_solver_cost":median(costs),"cost_over_oracle":sum(costs)/oracle if oracle else None,
            "mean_solver_regret":mean([v["regret"] for v in vals]),
            "macro_presentation_mean_cost":macro_cost,
            "mean_mrr":mean([v["rr"] for v in solved]),"macro_presentation_mrr":macro_rr,
            "hit1":mean([v["hit1"] for v in solved]),
            "tie_randomized_mean_cost":mean([v["tie_cost"] for v in vals]),
            "tie_randomized_mrr":mean([v["tie_rr"] for v in solved]),
            "mixed_boundary_ties":sum(v["mixed_boundary_tie"] for v in vals),
            "largest_presentation_share":max(len(vs) for vs in by.values())/len(rows)}


def clustered_delta(rows,a,b,seed=20261225,replicates=2000):
    by=collections.defaultdict(list)
    for r in rows:by[r["presentation"]].append(r["methods"][a]["cost"]-r["methods"][b]["cost"])
    means=[mean(v) for v in by.values()]
    if not means:return None
    rng=random.Random(seed)
    draws=sorted(mean([means[rng.randrange(len(means))] for _ in means]) for _ in range(replicates))
    delta=[r["methods"][a]["cost"]-r["methods"][b]["cost"] for r in rows]
    return {"presentation_macro_delta":mean(means),
            "cluster_bootstrap_percentile_95":[draws[int(.025*replicates)],draws[min(replicates-1,int(.975*replicates))]],
            "mean_group_delta":mean(delta),"wins":sum(v<0 for v in delta),
            "losses":sum(v>0 for v in delta),"ties":sum(v==0 for v in delta),
            "clusters":len(means),"warning":"descriptive, not a significance claim; correlated models and small clusters"}


def analyze(groups,methods):
    complete=[r for r in groups if r["complete"]]
    incomplete=[r for r in groups if not r["complete"]]
    subsets={"all_observed_mixed":groups,"complete_mixed_only":complete,
             "incomplete_observed_mixed":incomplete}
    report={"selection":{k:brief(v) for k,v in subsets.items()},
            "selection_by_size":selection_strata(groups),"subsets":{},
            "families":{}}
    for k,rs in subsets.items():
        report["subsets"][k]={m:summary(rs,m) for m in methods}
        report["subsets"][k]["learned_minus_symbolic_exact_cost"]=clustered_delta(rs,"learned","symbolic")
    for f in sorted({r["family"] for r in groups}):
        frows=[r for r in groups if r["family"]==f]
        report["families"][f]={k:{m:summary(rs,m) for m in methods}
                                for k,rs in (("all",frows),("complete",[r for r in frows if r["complete"]]))}
    size_groups=collections.defaultdict(list)
    for r in groups:size_groups[r["size"]].append(r)
    report["matched_observed_size"]={str(n):{
        "complete":{m:summary([r for r in rs if r["complete"]],m) for m in methods},
        "incomplete":{m:summary([r for r in rs if not r["complete"]],m) for m in methods}}
        for n,rs in sorted(size_groups.items())}
    return report


def load_support(frontier_file,cost_file,symbolic_file):
    frontiers={}
    for r in jsonlines(frontier_file):
        if r["observedPositiveSurvivors"] and r["observedNegativeSurvivors"]:
            frontiers[r["id"]]=r
    cost={}
    for r in jsonlines(cost_file):
        if r["id"] in frontiers:cost[r["id"]]=r
    if set(cost)!=set(frontiers):raise ValueError("missing exact child baseline costs")
    needed={c["id"] for r in cost.values() for c in r["children"]}
    symbolic={r["id"]:float(r["priority"]) for r in jsonlines(symbolic_file) if r["id"] in needed}
    if set(symbolic)!=needed:raise ValueError("missing symbolic comparator priorities")
    return frontiers,cost,symbolic


def analyze_artifact(path,frontiers,cost,symbolic):
    with zipfile.ZipFile(path) as z:
        report=json.loads(z.read("report.json"))
        policy=report["policy"];groups=[];seen=set()
        for line in z.read("frontier-predictions.jsonl").splitlines():
            p=json.loads(line)
            if p["split"]!="test":continue
            key=p["frontier_id"]
            if key in seen:raise ValueError("duplicate frontier predictions")
            seen.add(key)
            f=frontiers[key];c=cost[key]
            if f["splits"][policy]!="test" or p["family"]!=f["family"] or p["complete"]!=f["completeSurvivorObserved"]:
                raise ValueError("prediction split/manifest mismatch")
            observed={x["id"]:(x["candidate"],x["label"]) for x in p["children"]}
            verified={x["id"]:(x["candidate"],x["h"]) for x in c["children"]}
            if observed!=verified:raise ValueError("prediction labels/candidates disagree with exact solver")
            children=c["children"]
            if c["completeSurvivorObserved"] and len(children)!=c["soundSurvivorDomainSize"]:
                raise ValueError("complete domain coverage mismatch")
            learned={x["id"]:float(x["score"]) for x in p["children"]}
            if not all(math.isfinite(x) and 0<=x<=1 for x in learned.values()):
                raise ValueError("invalid continuous priority")
            scores={"learned":learned,"symbolic":symbolic,"unranked":{x["id"]:-float(x["candidate"]) for x in children}}
            methods={m:evaluate_group(children,v) for m,v in scores.items()}
            groups.append({"id":key,"presentation":f["presentation"],"family":f["family"],
                           "complete":f["completeSurvivorObserved"],"size":len(children),
                           "domain":len(f["soundSurvivorDomain"]),"positive":sum(x["h"] for x in children),
                           "methods":methods})
        expected={k for k,f in frontiers.items() if f["splits"][policy]=="test"}
        if seen!=expected:raise ValueError("artifact misses some frozen test mixed groups")
    result={"artifact":Path(path).name,"policy":policy,"architecture":report["architecture"],
            "objective":report["training"]["objective"],"seed":report["training"]["seed"],
            "checkpoint_sha256":report["checkpoint_sha256"],**analyze(groups,("learned","symbolic","unranked"))}
    return result


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--artifacts",required=True)
    p.add_argument("--frontiers",required=True)
    p.add_argument("--costs",required=True)
    p.add_argument("--symbolic",required=True)
    p.add_argument("--output",required=True)
    a=p.parse_args()
    frontiers,cost,symbolic=load_support(a.frontiers,a.costs,a.symbolic)
    paths=sorted(Path(a.artifacts).glob("*.zip"))
    if not paths:raise ValueError("no artifact zips")
    models=[analyze_artifact(path,frontiers,cost,symbolic) for path in paths]
    output={"scope":"frozen archive test diagnostic, all models reported without test-based selection",
            "cost_definition":"sum of independently measured child deterministic eager-filter DFS marginal work until first verified hit; no cross-child memoization; does not measure learned recursive search or wall time",
            "selection_limitation":"incomplete groups are outcome-conditioned observed samples; complete observed subset is also selected by sample inclusion and cannot represent full frontier population",
            "models":models}
    Path(a.output).write_text(json.dumps(output,indent=2,allow_nan=False)+"\n")
    for m in models:
        a=m["subsets"]["all_observed_mixed"];c=m["subsets"]["complete_mixed_only"]
        print(m["policy"],m["architecture"]["layers"],m["objective"],
            "all",*[round(a[k]["total_exact_solver_cost"]) for k in ("learned","symbolic","unranked")],
            "complete",c["learned"]["frontiers"],"presentations",c["learned"]["presentations"],
            *[round(c[k]["total_exact_solver_cost"]) for k in ("learned","symbolic","unranked")])


if __name__=="__main__":main()
