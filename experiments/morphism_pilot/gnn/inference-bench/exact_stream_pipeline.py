import argparse
import collections
import concurrent.futures as cf
import gzip
import io
import itertools
import json
import multiprocessing as mp
import os
import random
import resource
import time
import zipfile
from pathlib import Path

from frozen_numpy_inference import Graph,FrozenModel,NumpyFrontierRanker,load_checkpoint
from threadpoolctl import threadpool_limits

ZERO=(0,0,0,0)
FRESH=tuple(tuple(int(i==j) for i in range(4)) for j in range(4))
WORK={}
PROBLEMS={}


def addp(a,b):
    d=dict(a)
    for k,v in b:d[k]=d.get(k,0)+v
    return tuple(sorted(d.items()))


def mulp(a,b):
    d={}
    for ka,va in a:
        for kb,vb in b:
            k=tuple(x+y for x,y in zip(ka,kb))
            d[k]=d.get(k,0)+va*vb
    return tuple(sorted(d.items()))


def ev_target(t,p,env):
    if t[0]=="v":return env[t[1]]
    xs=[ev_target(c,p,env) for c in t[2:]]
    k=t[1]
    if p["monoid"]:
        return ZERO if k==1 else tuple(a+b for a,b in zip(*xs))
    if k==0:return addp(*xs)
    if k==1:return mulp(*xs)
    if k==2:return ()
    if k==3:return ((ZERO,1),)
    raise ValueError("unexpected target op")


def ev_source(t,p,m,env):
    if t[0]=="v":return env[t[1]]
    return ev_target(p["candidates"][m[t[1]]],p,[ev_source(c,p,m,env) for c in t[2:]])


def refs(t):
    return set() if t[0]=="v" else {t[1]}.union(*(refs(c) for c in t[2:]))


def equal_ax(ax,p,m):
    return ev_source(ax[0],p,m,p["fresh"])==ev_source(ax[1],p,m,p["fresh"])


def worker_init(problems,work,barrier=None):
    global WORK,PROBLEMS
    WORK,PROBLEMS=work,problems
    for p in PROBLEMS.values():
        p["monoid"]=p["target"]=="commutative-monoid"
        p["fresh"]=FRESH if p["monoid"] else tuple(((x,1),) for x in FRESH)
        p["refs"]=[refs(a)|refs(b) for a,b in p["axioms"]]
        x,y,z,_=p["fresh"]
        p["both"]=[]
        for c in p["candidates"]:
            b=ev_target(c,p,[x,y])
            p["both"].append(b!=ev_target(c,p,[z,y]) and b!=ev_target(c,p,[x,z]))
    if barrier is not None:barrier.wait(timeout=60)


def warm_worker():
    return os.getpid()


def symbolic_filter(key):
    x=WORK[key];p=PROBLEMS[x["problem"]];m=x["mapping"]
    for ax,s in zip(p["axioms"],p["refs"]):
        if all(m[i] is not None for i in s) and not equal_ax(ax,p,m):return False
    return True


def exact_verify(key):
    x=WORK[key];p=PROBLEMS[x["problem"]];m=x["mapping"]
    todo=[i for i,a in enumerate(m) if a is None]
    unknown=[ax for ax,s in zip(p["axioms"],p["refs"]) if any(m[i] is None for i in s)]
    checked=0
    for vals in itertools.product(range(len(p["candidates"])),repeat=len(todo)):
        full=m[:]
        for i,k in zip(todo,vals):full[i]=k
        if not any(p["both"][j] for j in full):continue
        checked+=1
        if all(equal_ax(ax,p,full) for ax in unknown):
            return tuple(full),checked
    return None,checked


def filter_batch(keys):
    t=time.perf_counter();cpu=time.process_time()
    good=[k for k in keys if symbolic_filter(k)]
    return good,len(keys),t,time.perf_counter(),time.process_time()-cpu


def verify_one(key):
    t=time.perf_counter();cpu=time.process_time()
    witness,checked=exact_verify(key)
    return key,witness,checked,t,time.perf_counter(),time.process_time()-cpu


def combined_one(key):
    t=time.perf_counter();cpu=time.process_time()
    ok=symbolic_filter(key)
    ft=time.perf_counter()
    if not ok:return key,None,0,False,t,ft,ft,time.process_time()-cpu
    witness,checked=exact_verify(key)
    return key,witness,checked,True,t,ft,time.perf_counter(),time.process_time()-cpu


def recover_assignments(record):
    nodes=record["nodes"];adj=collections.defaultdict(list)
    for a,b,r in record["edges"]:adj[a].append((r,b))
    roots=[i for i,x in enumerate(nodes) if x[0]==1 and x[16]==1]
    targets=[i for i,x in enumerate(nodes) if x[0]==1 and x[17]==1]
    source=[b for r,b in adj[roots[0]] if r==1]
    target=[b for r,b in adj[targets[0]] if r==1]
    def term(i):
        if nodes[i][5]==1:return ["v",list(nodes[i][25:29]).index(1)]
        op=next(b for r,b in adj[i] if r==5)
        children=[b for r,b in sorted(adj[i]) if 6<=r<=9]
        return ["a",target.index(op),*(term(c) for c in children)]
    out={}
    for i,x in enumerate(nodes):
        if x[6]!=1 or x[18]!=1:continue
        s=next(b for r,b in adj[i] if r==11)
        cand=next(b for r,b in adj[i] if r==12)
        root=next(b for r,b in adj[cand] if r==6)
        out[source.index(s)]=term(root)
    return out


def load_sample(dataset,metadata,n,seed,single=False):
    meta=json.loads(Path(metadata).read_text())
    problems={}
    states={}
    for p in meta["problems"]:
        if p["split"]!="test":continue
        problems[p["id"]]={"target":p["target"],"axioms":p["sourceAxioms"],"candidates":p["candidates"]}
        for i,s in enumerate(p["states"]):
            m=[None]*3
            for j,k in s["assignments"]:m[j]=k
            if not single or sum(x is not None for x in m)==1:
                states[p["id"]+"-"+str(i).zfill(3)]={"problem":p["id"],"mapping":m}
    rng=random.Random(seed)
    selected=set(rng.sample(sorted(states),min(n,len(states))))
    graphs={}
    with zipfile.ZipFile(dataset) as z:
        raw=z.read(next(x for x in z.namelist() if x.endswith("equational-graphs.jsonl.gz")))
    with gzip.GzipFile(fileobj=io.BytesIO(raw)) as f:
        for line in f:
            rec=json.loads(line)
            key=rec["id"]
            if key not in selected:continue
            s=states[key];p=problems[s["problem"]]
            expected={j:p["candidates"][k] for j,k in enumerate(s["mapping"]) if k is not None}
            if recover_assignments(rec)!=expected:raise ValueError("graph/metadata mapping mismatch "+key)
            graphs[key]=Graph.from_record(rec)
    if set(graphs)!=selected:raise ValueError("missing graph")
    work={k:states[k] for k in selected}
    problems={k:p for k,p in problems.items() if k in {v["problem"] for v in work.values()}}
    return graphs,problems,work


def childcpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime+r.ru_stime


def score_job(ranker,keys,graphs):
    t=time.perf_counter()
    s,info=ranker.score_frontier([graphs[k] for k in keys])
    return keys,s,info,t,time.perf_counter()


def overlap(intervals):
    events=[]
    for kind,a,b in intervals:events.extend(((a,kind,1),(b,kind,-1)))
    active=collections.Counter();last=None;triple=double=0.
    for t,k,sgn in sorted(events):
        if last is not None:
            n=sum(v>0 for v in active.values())
            if n==3:triple+=t-last
            if n>=2:double+=t-last
        active[k]+=sgn;last=t
    return {"triple_stage_overlap_ms":triple*1000,"two_or_more_stage_overlap_ms":double*1000}


def run(mode,keys,graphs,problems,work,model,batch,max_claims=None,warm=False):
    ctx=mp.get_context("spawn")
    t0=time.perf_counter();cpu0=time.process_time();ch0=childcpu()
    truth={};claimed=set();filtered=verified=completion_checks=score_applied=score_stale=fifo=0
    work_cpu=0.;steady_t=t0;steady_cpu=cpu0;steady_wall=0.;steady_parent_cpu=0.
    intervals=[];first=None;dispatch=0;stop=False
    def add_result(k,w,c,a,b):
        nonlocal verified,completion_checks,first,stop
        verified+=1;completion_checks+=c;truth[k]=w
        intervals.append(("verify",a,b))
        if w is not None:
            claimed.add(work[k]["problem"])
            if first is None:first=(b-steady_t)*1000
            if max_claims and len(claimed)>=max_claims:stop=True
    if mode=="direct-3":
        with cf.ProcessPoolExecutor(3,mp_context=ctx,initializer=worker_init,initargs=(problems,work,ctx.Barrier(3) if warm else None)) as pool:
            if warm:
                ready=[pool.submit(warm_worker) for _ in range(3)]
                for f in ready:f.result()
            steady_t=time.perf_counter();steady_cpu=time.process_time()
            q=iter(keys);active={}
            while True:
                while len(active)<3 and not stop:
                    k=next(q,None)
                    if k is None:break
                    active[pool.submit(combined_one,k)]=k
                if not active:break
                done,_=cf.wait(active,return_when=cf.FIRST_COMPLETED)
                for f in done:
                    active.pop(f)
                    k,w,c,ok,a,b,e,tcpu=f.result();work_cpu+=tcpu;filtered+=1;intervals.append(("filter",a,b))
                    if ok:add_result(k,w,c,b,e)
                    else:truth[k]=None
            steady_wall=(time.perf_counter()-steady_t)*1000;steady_parent_cpu=time.process_time()-steady_cpu
    else:
        verify_workers=2 if mode=="stream-exact" else 1
        ranker=NumpyFrontierRanker(model,batch,8192,True) if mode!="stream-exact" else None
        pending={};unscored=collections.deque();order=collections.deque();scores={}
        chunks=iter([keys[i:i+batch] for i in range(0,len(keys),batch)])
        filter_done=False;ff=None;sf=None;vf={}
        with cf.ProcessPoolExecutor(1,mp_context=ctx,initializer=worker_init,initargs=(problems,work,ctx.Barrier(1) if warm else None)) as fs, \
             cf.ProcessPoolExecutor(verify_workers,mp_context=ctx,initializer=worker_init,initargs=(problems,work,ctx.Barrier(verify_workers) if warm else None)) as vs, \
             cf.ThreadPoolExecutor(1) as ss:
            if warm:
                ready=[fs.submit(warm_worker)]+[vs.submit(warm_worker) for _ in range(verify_workers)]
                for f in ready:f.result()
            steady_t=time.perf_counter();steady_cpu=time.process_time()
            while True:
                if ff and ff.done():
                    good,n,a,b,tcpu=ff.result();work_cpu+=tcpu;intervals.append(("filter",a,b));filtered+=n
                    for k in ff.keys:
                        if k not in good:truth[k]=None
                    for k in good:pending[k]=True;order.append(k);unscored.append(k)
                    ff=None
                if sf and sf.done():
                    ks,ps,_,a,b=sf.result();intervals.append(("score",a,b))
                    for k,p in zip(ks,ps):
                        if k in pending:scores[k]=p;score_applied+=1
                        else:score_stale+=1
                    sf=None
                for f in list(vf):
                    if f.done():
                        vf.pop(f);k,w,c,a,b,tcpu=f.result();work_cpu+=tcpu;add_result(k,w,c,a,b)
                if not stop:
                    if ff is None and not filter_done:
                        chunk=next(chunks,None)
                        if chunk is None:filter_done=True
                        else:ff=fs.submit(filter_batch,chunk);ff.keys=chunk
                    while pending and len(vf)<verify_workers:
                        dispatch+=1
                        if dispatch%8==0 or not scores:
                            while order and order[0] not in pending:order.popleft()
                            k=order.popleft();fifo+=1
                        else:k=max(scores,key=scores.get)
                        scores.pop(k,None);pending.pop(k)
                        vf[vs.submit(verify_one,k)]=k
                    if ranker and sf is None and len(pending)>=2:
                        ks=[]
                        while unscored and len(ks)<batch:
                            k=unscored.popleft()
                            if k in pending:ks.append(k)
                        if ks:sf=ss.submit(score_job,ranker,ks,graphs)
                active=[f for f in [ff,sf,*vf] if f is not None]
                if not active:
                    if stop or (filter_done and not pending):break
                    raise RuntimeError("pipeline stalled")
                cf.wait(active,return_when=cf.FIRST_COMPLETED)
            steady_wall=(time.perf_counter()-steady_t)*1000;steady_parent_cpu=time.process_time()-steady_cpu
    wall=(time.perf_counter()-t0)*1000
    cpu=(time.process_time()-cpu0+childcpu()-ch0)*1000
    return {"mode":mode,"wall_ms":wall,"cpu_ms":cpu,"steady_wall_ms":steady_wall,"steady_task_cpu_ms":(work_cpu+steady_parent_cpu)*1000,"warm_workers":warm,"filtered":filtered,"verified":verified,
            "exact_completion_checks":completion_checks,"positive_states":sum(v is not None for v in truth.values()),
            "distinct_problem_claims":len(claimed),"first_certificate_ms":first,"score_applied":score_applied,
            "score_stale":score_stale,"fifo_dispatches":fifo,"completed":len(truth),
            "complete":len(truth)==len(keys),**overlap(intervals)},truth


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--dataset",required=True);p.add_argument("--metadata",required=True)
    p.add_argument("--checkpoint",required=True);p.add_argument("--count",type=int,default=128)
    p.add_argument("--seed",type=int,default=41);p.add_argument("--batch",type=int,default=16)
    p.add_argument("--repeats",type=int,default=2);p.add_argument("--max-claims",type=int,default=None)
    p.add_argument("--warm-pools",action="store_true");p.add_argument("--single-assignment",action="store_true")
    p.add_argument("--output",required=True);a=p.parse_args()
    old=os.sched_getaffinity(0);cores=set(sorted(old)[:3])
    if len(cores)!=3:raise RuntimeError("3 CPU cores required")
    os.sched_setaffinity(0,cores)
    try:
        g,p,w=load_sample(a.dataset,a.metadata,a.count,a.seed,a.single_assignment)
        cfg,weights,digest=load_checkpoint(a.checkpoint)
        model=FrozenModel(cfg,weights)
        results=[]
        with threadpool_limits(1):
            for rep in range(a.repeats):
                keys=sorted(g);random.Random(a.seed+rep).shuffle(keys)
                modes=["direct-3","stream-exact","stream-learned"]
                modes=modes[rep%3:]+modes[:rep%3]
                reference=None
                for mode in modes:
                    model.clear_cache()
                    r,truth=run(mode,keys,g,p,w,model,a.batch,a.max_claims,a.warm_pools)
                    r["repeat"]=rep;results.append(r)
                    if not a.max_claims:
                        if reference is None:reference=truth
                        elif truth!=reference:raise RuntimeError("exact outcome parity failure")
                    print(json.dumps(r),flush=True)
        report={"scope":"actual exact bounded synthetic heldout normal-form verification; no labels consulted, no Lean or GPU; startup included",
                "checkpoint_sha256":digest,"config":cfg,"cpu_affinity":sorted(cores),"states":len(g),
                "seed":a.seed,"batch":a.batch,"max_claims":a.max_claims,"runs":results}
        Path(a.output).write_text(json.dumps(report,indent=2)+"\n")
    finally:os.sched_setaffinity(0,old)


if __name__=="__main__":main()
