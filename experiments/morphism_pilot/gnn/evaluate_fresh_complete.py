import argparse
import collections
import hashlib
import json
import math
import statistics
import sys
import time
import zipfile
from pathlib import Path

from audit_sibling_complete import jsonlines, evaluate_group, summary, clustered_delta

try:
    from frozen_numpy_inference import Graph, FrozenModel, NumpyFrontierRanker, load_checkpoint
except ModuleNotFoundError:
    sys.path.insert(0, str(Path(__file__).parent/"inference-bench"))
    from frozen_numpy_inference import Graph, FrozenModel, NumpyFrontierRanker, load_checkpoint
from threadpoolctl import threadpool_limits

METHODS=("learned","symbolic","unranked")


def sha(path):
    h=hashlib.sha256()
    with Path(path).open("rb") as f:
        for chunk in iter(lambda:f.read(1024*1024),b""):h.update(chunk)
    return h.hexdigest()


def read_protocol(path):
    value=json.loads(Path(path).read_text())
    if not isinstance(value,dict):raise ValueError("protocol must identify selection and exact solver")
    return value


def load_complete(path,fresh_families,fresh_broad_group):
    groups=[];ids={};seen=set()
    for r in jsonlines(path):
        if r["id"] in seen:raise ValueError("duplicate frontier")
        seen.add(r["id"])
        if r["family"] not in fresh_families or r.get("broadGroup",fresh_broad_group)!=fresh_broad_group:
            raise ValueError("foreign family in fresh complete evaluation")
        if r.get("completeSurvivorObserved",r.get("complete")) is not True:
            raise ValueError("fresh evaluation refuses sampled/incomplete survivor groups")
        domain=r.get("soundSurvivorDomain")
        if not isinstance(domain,list) or len(domain)!=len(set(domain)):
            raise ValueError("exact explicit survivor domain required")
        cs=[]
        for c in r["children"]:
            if c.get("survivesLocalFilter",True) is not True:
                raise ValueError("children must be surviving exact local necessary filter")
            h=c["h"] if "h" in c else c["label"]
            if h not in (0,1) or type(c["c"]) is not int or c["c"]<1:
                raise ValueError("verified binary outcome and deterministic positive child cost required")
            if "label" in c and c["label"]!=h:raise ValueError("label/cost outcome mismatch")
            child={"id":str(c["id"]),"candidate":int(c["candidate"]),"h":int(h),"c":c["c"]}
            if "priority" in c:child["priority"]=float(c["priority"])
            if child["id"] in ids:
                old=ids[child["id"]]
                if (old["h"],old["c"])!=(child["h"],child["c"]):
                    raise ValueError("same graph state's exact outcome/cost inconsistent")
            ids[child["id"]]=child
            cs.append(child)
        if set(domain)!={c["candidate"] for c in cs} or len(domain)!=len(cs):
            raise ValueError("complete survivor domain is not exactly emitted children")
        groups.append({"id":r["id"],"presentation":r["presentation"],"family":r["family"],
                       "children":cs,"complete":True,"domain":len(domain),"size":len(cs),
                       "positive":sum(c["h"] for c in cs),"terminal_witness":bool(r.get("terminalWitness",False)),
                       "common_filter_cost":r.get("commonFilterCost")})
    if not groups:raise ValueError("no complete fresh groups")
    return groups,ids


def load_graphs(path,ids):
    result={}
    for row in jsonlines(path):
        k=row["id"]
        if k not in ids:continue
        if k in result:raise ValueError("duplicate graph")
        # No model sees evaluator labels, costs, or metadata other than the anonymous tensor.
        result[k]=Graph.from_record({"id":k,"nodes":row["nodes"],"edges":row["edges"]})
    needed=set(ids)
    if set(result)!=needed:raise ValueError("missing graph rows for complete survivor domain")
    return result


def symbolic_priorities(path,ids):
    if path:
        scores={}
        for r in jsonlines(path):
            if r["id"] not in ids:continue
            if r["id"] in scores:raise ValueError("duplicate independent symbolic priority")
            scores[r["id"]]=float(r["priority"])
    else:
        scores={k:c["priority"] for k,c in ids.items() if "priority" in c}
    if set(scores)!=set(ids) or not all(math.isfinite(v) for v in scores.values()):
        raise ValueError("independent local symbolic priorities required for all survivor states")
    return scores


def crosscheck_costs(path,ids):
    seen=set()
    for r in jsonlines(path):
        key=r["id"]
        if key not in ids:continue
        if key in seen:raise ValueError("duplicate exact child cost row")
        seen.add(key)
        c=ids[key]
        if (r["h"],r["c"])!=(c["h"],c["c"]):raise ValueError("frontier and child cost sidecar disagree")
        if r.get("expansions") is not None and r.get("childGacCalls") is not None and r["c"]!=r["expansions"]+r["childGacCalls"]:
            raise ValueError("exact GAC cost accounting mismatch")
    if seen!=set(ids):raise ValueError("missing exact independent child cost rows")


def check_model_artifact(path,families,broad_group):
    with zipfile.ZipFile(path) as z:
        report=json.loads(z.read("report.json"))
    seen=set()
    if "unranked" in report:
        for s in ("train","validation","test"):
            seen.update(report["unranked"][s]["families"])
    elif "splits" in report:
        for s in ("train","validation","test"):
            seen.update(report["splits"][s]["families"])
    else:raise ValueError("training split report required")
    if set(families)&seen:raise ValueError("fresh family previously exposed in frozen model report")
    if report.get("leakage_audit",{}).get("broad_group_overlaps") and not report["leakage_audit"].get("weaker_named_family_only"):
        raise ValueError("unexpected prior broad-family leakage")
    cfg,w,digest=load_checkpoint(path)
    if report.get("checkpoint_sha256")!=digest:
        raise ValueError("frozen checkpoint hash disagrees with training report")
    return report,FrozenModel(cfg,w),digest,sorted(seen)


def group_subsets(groups):
    return {"all_complete":groups,
            "mixed": [r for r in groups if 0<r["positive"]<r["size"]],
            "all_positive_multi":[r for r in groups if r["size"]>=2 and r["positive"]==r["size"]],
            "all_fail_multi":[r for r in groups if r["size"]>=2 and r["positive"]==0],
            "singleton":[r for r in groups if r["size"]==1],
            "terminal_witness":[r for r in groups if r.get("terminal_witness")],
            "empty_nonterminal":[r for r in groups if not r["size"] and not r.get("terminal_witness")]}


def evaluate_model(model,groups,graphs,symbolic,batch_size,cache_capacity):
    ranker=NumpyFrontierRanker(model,batch_size,cache_capacity,True)
    timing=[];rows=[];scored=0;hits=0;duplicates=0
    start=time.perf_counter()
    for r in groups:
        children=r["children"]
        if len(children)>=2:
            scores,t=ranker.score_frontier([graphs[c["id"]] for c in children])
            learned=dict(zip((c["id"] for c in children),scores))
            scored+=t["model_scored"];hits+=t["cache_hits"];duplicates+=t["duplicate_hits"]
            timing.append(t["total_ms"])
        else:
            learned={c["id"]:0. for c in children}
        methods={"learned":evaluate_group(children,learned),
                 "symbolic":evaluate_group(children,symbolic),
                 "unranked":evaluate_group(children,{c["id"]:-float(c["candidate"]) for c in children})}
        rows.append({**r,"methods":methods})
    wall=(time.perf_counter()-start)*1000
    srt=sorted(timing)
    latency={"frontiers_scored":len(timing),"model_scored_states":scored,"score_cache_hits":hits,"duplicate_hits":duplicates,
             "scoring_ms_sum":sum(timing),"all_evaluation_wall_ms":wall,
             "p50_ms_frontier":statistics.median(srt) if srt else None,
             "p95_ms_frontier":srt[math.ceil(.95*len(srt))-1] if srt else None}
    subsets=group_subsets(rows)
    report={k:{m:summary(rs,m) for m in METHODS} for k,rs in subsets.items()}
    for k,rs in subsets.items():
        report[k]["learned_minus_symbolic_exact_cost"]=clustered_delta(rs,"learned","symbolic")
    by_size=collections.defaultdict(list)
    for r in rows:by_size[r["size"]].append(r)
    report["exact_size_strata"]={str(k):{m:summary(rs,m) for m in METHODS} for k,rs in sorted(by_size.items())}
    return report,latency


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--frontiers",required=True);p.add_argument("--graphs",required=True);p.add_argument("--costs",required=True)
    p.add_argument("--symbolic");p.add_argument("--protocol",required=True)
    p.add_argument("--fresh-family",action="append",required=True);p.add_argument("--fresh-broad-group",required=True)
    p.add_argument("--artifacts",required=True);p.add_argument("--output",required=True)
    p.add_argument("--batch-size",type=int,default=32);p.add_argument("--cache-capacity",type=int,default=8192)
    a=p.parse_args()
    protocol=read_protocol(a.protocol)
    file_hashes=protocol.get("files",{})
    for path in (a.frontiers,a.graphs,a.costs,*([a.symbolic] if a.symbolic else [])):
        if file_hashes.get(Path(path).name)!=sha(path):raise ValueError("fresh protocol hash mismatch: "+str(path))
    groups,ids=load_complete(a.frontiers,a.fresh_family,a.fresh_broad_group)
    if protocol.get("counts",{}).get("completeMultiGroups") is not None and sum(r["size"]>=2 for r in groups)!=protocol["counts"]["completeMultiGroups"]:
        raise ValueError("fresh multi-survivor group population differs from protocol")
    if protocol.get("counts",{}).get("completeFrontiers") is not None and len(groups)!=protocol["counts"]["completeFrontiers"]:
        raise ValueError("complete frontier count differs from protocol")
    if protocol.get("counts",{}).get("graphs") is not None and len(ids)!=protocol["counts"]["graphs"]:
        raise ValueError("fresh graph count differs from protocol")
    crosscheck_costs(a.costs,ids)
    graphs=load_graphs(a.graphs,ids)
    symbolic=symbolic_priorities(a.symbolic,ids)
    artifacts=sorted(Path(a.artifacts).glob("*.zip"))
    if not artifacts:raise ValueError("no frozen model archives")
    models=[]
    with threadpool_limits(limits=1):
        for path in artifacts:
            report,model,digest,seen=check_model_artifact(path,a.fresh_family,a.fresh_broad_group)
            metrics,latency=evaluate_model(model,groups,graphs,symbolic,a.batch_size,a.cache_capacity)
            models.append({"artifact":path.name,"checkpoint_sha256":digest,"policy":report.get("policy"),
                           "architecture":report["architecture"],"objective":report.get("training",{}).get("objective"),
                           "seed":report.get("training",{}).get("seed"),"previous_families":seen,
                           "metrics":metrics,"inference":latency})
            s=metrics["all_complete"]
            print(path.name,s["learned"]["total_exact_solver_cost"],s["symbolic"]["total_exact_solver_cost"],
                  s["unranked"]["total_exact_solver_cost"],flush=True)
    out={"scope":"preregistered fresh complete surviving frontier rank evaluation; all frozen artifacts evaluated, no retraining or model selection, no label-conditioned group removal in evaluator",
         "cost_definition":"exact child fixed deterministic solver marginal work summed until first hit, or every child on failure; one-level ordering only, not recursive learned DFS or wall-clock proof speed",
         "protocol":protocol,"protocol_sha256":sha(a.protocol),"frontiers_sha256":sha(a.frontiers),"graphs_sha256":sha(a.graphs),
         "costs_sha256":sha(a.costs),"symbolic_sha256":sha(a.symbolic) if a.symbolic else None,"fresh_families":a.fresh_family,"fresh_broad_group":a.fresh_broad_group,
         "threads":1,"gpu":"unmeasured","frontiers":len(groups),"presentations":len({r["presentation"] for r in groups}),
         "unique_survivor_states":len(ids),"subsets":{k:len(v) for k,v in group_subsets(groups).items()},
         "models":models}
    Path(a.output).write_text(json.dumps(out,indent=2,allow_nan=False)+"\n",encoding="utf-8")


if __name__=="__main__":main()
