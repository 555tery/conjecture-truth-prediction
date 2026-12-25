import argparse
import hashlib
import importlib.util
import json
import math
import statistics
import time
from pathlib import Path

from evaluate_fresh_complete import Graph, NumpyFrontierRanker, check_model_artifact, sha
from threadpoolctl import threadpool_limits


def import_generator(path):
    spec=importlib.util.spec_from_file_location("fresh_relational_generator",path)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    return mod


def make_problem(mod,p):
    L=tuple(tuple(x) for x in p["sourceLists"])
    E=tuple(tuple(x) for x in p["sourceBinaryDisjoint"])
    H=tuple(tuple(x) for x in p["sourceTripleNAE"])
    R=tuple(tuple(tuple(t) for t in rel) for rel in p["targetRelations"])
    tables,checked=mod.constraints(L,E,H,p["colors"],R)
    if checked!=p["stats"]["localTuplesAudited"]:raise ValueError("independent local semantics audit count mismatch")
    return {"metadata":p,"tables":tables,"count":p["fullSolutions"],"L":L,"E":E,"H":H,"R":R}


def solve(mod,problem,mode,model=None,batch_size=32,cache_capacity=8192):
    p=problem["metadata"];M=p["colors"];nvars=len(problem["L"])
    dom0,gac,baseline,literal,symbolic=mod.gac_solver(problem["tables"],nvars,M)
    bits=mod.bits
    ranker=NumpyFrontierRanker(model,batch_size,cache_capacity,True) if model is not None else None
    count={"expansions":0,"child_gac_calls":0,"local_table_probes":0,"score_frontiers":0,
           "score_model_states":0,"score_cache_hits":0,"score_stale":0,"graph_build_ms":0.,
           "inference_ms":0.,"gac_ms":0.,"symbolic_rank_ms":0.}
    t0=time.perf_counter()
    def apply_gac(d):
        t=time.perf_counter();q,probes=gac(d);count["gac_ms"]+=(time.perf_counter()-t)*1000
        return q,probes
    root,initial_probes=apply_gac(dom0)
    def visit(d,assignments):
        count["expansions"]+=1
        i=next((i for i,q in enumerate(d) if q.bit_count()>1),None)
        if i is None:return tuple(q.bit_length()-1 for q in d)
        children=[]
        for value in bits(d[i]):
            t=d[:i]+(1<<value,)+d[i+1:]
            q,probes=apply_gac(t)
            count["child_gac_calls"]+=1;count["local_table_probes"]+=probes
            if q is not None:children.append((value,q,assignments+[(i,value)]))
        if mode=="symbolic":
            t=time.perf_counter()
            children.sort(key=lambda c:(-symbolic(c[1]),c[0]))
            count["symbolic_rank_ms"]+=(time.perf_counter()-t)*1000
        if ranker is not None and len(children)>1:
            t=time.perf_counter()
            graphs=[]
            for value,q,a in children:
                r=mod.graph_record(p["arity"],p["domain"],p["colors"],problem["R"],problem["L"],problem["E"],problem["H"],sorted(a))
                graphs.append(Graph.from_record({"id":p["id"]+":"+str(a),**r}))
            count["graph_build_ms"]+=(time.perf_counter()-t)*1000
            values,timing=ranker.score_frontier(graphs)
            count["score_frontiers"]+=1;count["score_model_states"]+=timing["model_scored"]
            count["score_cache_hits"]+=timing["cache_hits"]
            count["inference_ms"]+=timing["total_ms"]
            children=[c for _,c in sorted(zip(values,children),key=lambda x:(-x[0],x[1][0]))]
        for _,q,a in children:
            result=visit(q,a)
            if result is not None:return result
        return None
    result=visit(root,[]) if root is not None else None
    wall=(time.perf_counter()-t0)*1000
    if (result is not None)!=(problem["count"]>0):raise RuntimeError("search completeness or exact semantics failure")
    if result is not None:
        for ids,tab,allowed in problem["tables"]:
            if not tab[tuple(result[i] for i in ids)]:raise RuntimeError("invalid returned witness")
    work=count["expansions"]+count["child_gac_calls"]
    if mode=="unranked" and root is not None:
        expected=baseline(root)
        if expected!=literal(root):raise RuntimeError("memoized and uncached exact baseline mismatch")
        if (result is not None,count["expansions"],count["child_gac_calls"],count["local_table_probes"])!=(
                bool(expected[0]),expected[1],expected[2],expected[3]):
            raise RuntimeError("unranked replay differs from generator's exact baseline work")
    return {"presentation":p["id"],"family":p["family"],"mode":mode,"found":result is not None,
            "root_filtered":root is None,"witness":result,"work":work,"initial_gac_probes":initial_probes,
            "wall_ms":wall,**count}


def summarize(rows):
    by={}
    for family in sorted({r["family"] for r in rows}):
        rr=[r for r in rows if r["family"]==family]
        by[family]={"presentations":len(rr),"solved":sum(r["found"] for r in rr),"root_filtered":sum(r["root_filtered"] for r in rr),
                    "work":sum(r["work"] for r in rr),"wall_ms":sum(r["wall_ms"] for r in rr)}
    return {"presentations":len(rows),"solved":sum(r["found"] for r in rows),
            "root_filtered":sum(r["root_filtered"] for r in rows),"work":sum(r["work"] for r in rows),
            "expansions":sum(r["expansions"] for r in rows),"child_gac_calls":sum(r["child_gac_calls"] for r in rows),
            "wall_ms":sum(r["wall_ms"] for r in rows),"gac_ms":sum(r["gac_ms"] for r in rows),
            "graph_build_ms":sum(r["graph_build_ms"] for r in rows),"inference_ms":sum(r["inference_ms"] for r in rows),
            "symbolic_rank_ms":sum(r["symbolic_rank_ms"] for r in rows),
            "score_frontiers":sum(r["score_frontiers"] for r in rows),"score_model_states":sum(r["score_model_states"] for r in rows),
            "families":by}


def paired(rows,baseline):
    other={r["presentation"]:r for r in baseline}
    delta=[r["work"]-other[r["presentation"]]["work"] for r in rows]
    return {"work_delta":sum(delta),"wins":sum(d<0 for d in delta),"losses":sum(d>0 for d in delta),
            "ties":sum(d==0 for d in delta),"mean_delta":statistics.mean(delta),
            "median_delta":statistics.median(delta)}


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--generator",required=True);p.add_argument("--protocol",required=True)
    p.add_argument("--artifacts",required=True);p.add_argument("--output",required=True)
    p.add_argument("--batch-size",type=int,default=32);p.add_argument("--cache-capacity",type=int,default=8192)
    a=p.parse_args()
    protocol=json.loads(Path(a.protocol).read_text());metadata=protocol["presentations"]
    if not metadata:raise ValueError("no preregistered presentations")
    families={p["family"] for p in metadata}
    if any(p["broadGroup"]!="finite-relational-structures" for p in metadata):raise ValueError("unexpected broad family")
    mod=import_generator(a.generator)
    paths=sorted(Path(a.artifacts).glob("*.zip"))
    if not paths:raise ValueError("no frozen model archives")
    with threadpool_limits(1):
        prep=time.perf_counter()
        problems=[make_problem(mod,p) for p in metadata]
        prep_ms=(time.perf_counter()-prep)*1000
        baselines={mode:[solve(mod,p,mode) for p in problems] for mode in ("unranked","symbolic")}
        result=[]
        for path in paths:
            report,model,digest,seen=check_model_artifact(path,families,"finite-relational-structures")
            rows=[]
            for problem in problems:
                model.clear_cache()
                rows.append(solve(mod,problem,"learned",model,a.batch_size,a.cache_capacity))
            result.append({"artifact":path.name,"policy":report.get("policy"),"objective":report["training"]["objective"],
                           "architecture":report["architecture"],"checkpoint_sha256":digest,"summary":summarize(rows),
                           "paired_against":{k:paired(rows,v) for k,v in baselines.items()},"per_presentation":rows})
            print(path.name,result[-1]["summary"]["work"],result[-1]["summary"]["solved"],flush=True)
    out={"scope":"actual recursive exact GAC DFS from every preregistered fresh presentation root; all surviving siblings scored at each branching state; no label-conditioned sampling, no training or selection",
         "protocol_sha256":sha(a.protocol),"generator_sha256":sha(a.generator),"preparation_ms":prep_ms,
         "cost_definition":"expansions + child GAC calls, eager exact GAC filter in all modes; initial root GAC excluded identically and its probes separately recorded",
         "symbolic":"same predeclared additive independent log support priority in propagated GAC domains, higher preferred; ties candidate order",
         "hardware":"CPU single BLAS thread, no GPU measurement","families":sorted(families),
         "baselines":{k:{"summary":summarize(v),"per_presentation":v} for k,v in baselines.items()},"models":result}
    Path(a.output).write_text(json.dumps(out,indent=2,allow_nan=False)+"\n")


if __name__=="__main__":main()
