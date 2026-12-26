import argparse
import heapq
import itertools
import json
import subprocess
import time
from collections import deque
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

PIN = "e63be5c60c9150753d843d4ca6cfeda494f7f90f"
SOURCE = ("x", ("y", ("z", ("x", ("y", "z")))))

@lru_cache(maxsize=200000)
def size(t):
    return 0 if isinstance(t,str) else 1+size(t[0])+size(t[1])

def variables(t):
    return {t} if isinstance(t,str) else variables(t[0])|variables(t[1])

def ordered_vars(t):
    if isinstance(t,str):
        yield t
    else:
        yield from ordered_vars(t[0])
        yield from ordered_vars(t[1])

def key(t):
    return t if isinstance(t,str) else "("+key(t[0])+","+key(t[1])+")"

def order(t):
    return size(t),key(t)

def sub(t,s):
    if isinstance(t,str):
        return s.get(t,t)
    return sub(t[0],s),sub(t[1],s)

def deref(t,s):
    while isinstance(t,str) and t in s:
        nt=s[t]
        if nt==t:
            break
        t=nt
    return t

def deep(t,s):
    t=deref(t,s)
    if isinstance(t,str):
        return t
    return deep(t[0],s),deep(t[1],s)

def unify(a,b):
    s={}
    pending=[(a,b)]
    while pending:
        a,b=pending.pop()
        a,b=deref(a,s),deref(b,s)
        if a==b:
            continue
        if isinstance(a,str):
            if a in variables(deep(b,s)):
                return None
            s[a]=b
        elif isinstance(b,str):
            if b in variables(deep(a,s)):
                return None
            s[b]=a
        else:
            pending.extend(zip(a,b))
    return s

def match(a,b,s):
    if isinstance(a,str):
        if a in s:
            return s[a]==b
        s[a]=b
        return True
    return isinstance(b,tuple) and match(a[0],b[0],s) and match(a[1],b[1],s)

def positions(t,p=()):
    yield p,t
    if isinstance(t,tuple):
        yield from positions(t[0],p+(0,))
        yield from positions(t[1],p+(1,))

def replace(t,p,u):
    if not p:
        return u
    i,*rest=p
    return tuple(replace(x,rest,u) if j==i else x for j,x in enumerate(t))

def at(t,p):
    for i in p:
        t=t[i]
    return t

def fresh_name(t,prefix):
    return {v:f"{prefix}{i}" for i,v in enumerate(dict.fromkeys(ordered_vars(t)))}

@dataclass
class Step:
    src: object
    dst: object
    rid: int
    reverse: bool
    pos: tuple
    args: tuple

    def flipped(self):
        return Step(self.dst,self.src,self.rid,not self.reverse,self.pos,self.args)

    def renamed(self,s):
        return Step(sub(self.src,s),sub(self.dst,s),self.rid,self.reverse,self.pos,tuple(sub(v,s) for v in self.args))

@dataclass
class Rule:
    lhs: object
    rhs: object
    params: tuple
    proof: list
    overlaps: int=0

def canonical(a,b,proof):
    def orient(a,b,proof):
        vs=list(dict.fromkeys(itertools.chain(ordered_vars(a),ordered_vars(b),
                 *(itertools.chain(ordered_vars(s.src),ordered_vars(s.dst),
                     *(ordered_vars(v) for v in s.args)) for s in proof))))
        d={v:f"v{i}" for i,v in enumerate(vs)}
        return Rule(sub(a,d),sub(b,d),tuple(d.values()),[s.renamed(d) for s in proof])
    a1=orient(a,b,proof)
    b1=orient(b,a,[s.flipped() for s in reversed(proof)])
    return max((a1,b1),key=lambda q:(order(q.lhs),order(q.rhs)))

def orientation(rule):
    for rev,a,b in ((False,rule.lhs,rule.rhs),(True,rule.rhs,rule.lhs)):
        if not isinstance(a,str) and variables(b)<=variables(a):
            yield rev,a,b

class Engine:
    def __init__(self,max_ops,max_steps,max_rules,max_pairs):
        self.max_ops=max_ops
        self.max_steps=max_steps
        self.max_rules=max_rules
        self.max_pairs=max_pairs
        source=canonical(SOURCE[1],SOURCE[0],[])
        self.rules=[source]
        self.seen={(source.lhs,source.rhs)}
        self.pairs=0
        self.steps=0
        self.dropped=0
        self.truncated_normalizations=0
        self.serial=itertools.count()
        self.pending=[]

    def instances(self,t,reducing=True):
        for p,a in positions(t):
            for i,r in enumerate(self.rules):
                for rev,pat,repl in orientation(r):
                    d={}
                    if match(pat,a,d):
                        args=tuple(d.get(v,a) for v in r.params)
                        out=replace(t,p,sub(repl,d))
                        if out!=t and size(out)<=self.max_ops and (not reducing or order(out)<order(t)):
                            yield Step(t,out,i,rev,p,args)

    def normal(self,t):
        trace=[]
        for _ in range(self.max_steps):
            st=next(self.instances(t),None)
            if st is None:
                return t,trace
            trace.append(st)
            self.steps+=1
            t=st.dst
        self.truncated_normalizations+=1
        return t,trace

    def critical(self,i,j):
        ri,rj=self.rules[i],self.rules[j]
        si={v:f"a{k}" for k,v in enumerate(ri.params)}
        sj={v:f"b{k}" for k,v in enumerate(rj.params)}
        for rev_i,lhs_i,rhs_i in orientation(ri):
            li,ri2=sub(lhs_i,si),sub(rhs_i,si)
            for rev_j,lhs_j,rhs_j in orientation(rj):
                lj,rj2=sub(lhs_j,sj),sub(rhs_j,sj)
                for pos,inner in positions(li):
                    if isinstance(inner,str):
                        continue
                    d=unify(inner,lj)
                    if d is None:
                        continue
                    common=deep(li,d)
                    if size(common)>self.max_ops:
                        self.dropped+=1
                        continue
                    a=deep(ri2,d)
                    b=replace(common,pos,deep(rj2,d))
                    if a==b or max(size(a),size(b))>self.max_ops:
                        continue
                    ia=tuple(deep(si[v],d) for v in ri.params)
                    ja=tuple(deep(sj[v],d) for v in rj.params)
                    p1=Step(common,a,i,rev_i,(),ia)
                    p2=Step(common,b,j,rev_j,pos,ja)
                    yield a,b,[p1.flipped(),p2]

    def enqueue(self,i,j):
        if self.pairs>=self.max_pairs:
            return
        self.pairs+=1
        for a,b,trace in self.critical(i,j):
            heapq.heappush(self.pending,(size(a)+size(b),next(self.serial),a,b,trace))

    def complete(self):
        self.enqueue(0,0)
        while self.pending and len(self.rules)<self.max_rules:
            _,_,x,y,p=self.pending.pop(0) if len(self.pending)==1 else heapq.heappop(self.pending)
            a,pa=self.normal(x)
            b,pb=self.normal(y)
            if a==b:
                continue
            r=canonical(a,b,[s.flipped() for s in reversed(pa)]+p+pb)
            if (r.lhs,r.rhs) in self.seen:
                continue
            self.seen.add((r.lhs,r.rhs))
            i=len(self.rules)
            self.rules.append(r)
            for j in range(i+1):
                self.enqueue(i,j)
                if i!=j:
                    self.enqueue(j,i)
        return self

    def verify_step(self,st):
        r=self.rules[st.rid]
        s=dict(zip(r.params,st.args))
        a,b=(r.rhs,r.lhs) if st.reverse else (r.lhs,r.rhs)
        return at(st.src,st.pos)==sub(a,s) and replace(st.src,st.pos,sub(b,s))==st.dst

    def verify_trace(self,a,b,tr):
        cur=a
        for s in tr:
            assert s.src==cur and self.verify_step(s),(cur,s)
            cur=s.dst
        assert cur==b,(cur,b)

    def direct_goal(self,a,b):
        for i,r in enumerate(self.rules):
            for rev,lhs,rhs in ((False,r.lhs,r.rhs),(True,r.rhs,r.lhs)):
                d={}
                if match(lhs,a,d) and match(rhs,b,d):
                    return [Step(a,b,i,rev,(),tuple(d.get(v,a) for v in r.params))]
        return None

    def prove(self,a,b,max_states,max_expand=False,direct_match=False):
        if direct_match:
            tr=self.direct_goal(a,b)
            if tr is not None:
                self.verify_trace(a,b,tr)
                return tr,0,"direct_goal_match"
        x,pa=self.normal(a)
        y,pb=self.normal(b)
        if x==y:
            trace=pa+[s.flipped() for s in reversed(pb)]
            self.verify_trace(a,b,trace)
            return trace,0,"normal_form"
        if direct_match:
            tr=self.direct_goal(x,y)
            if tr is not None:
                trace=pa+tr+[s.flipped() for s in reversed(pb)]
                self.verify_trace(a,b,trace)
                return trace,0,"normal_and_goal_match"
        q=deque([x])
        prev={x:None}
        visited=0
        while q and visited<max_states:
            cur=q.popleft()
            visited+=1
            if cur==y:
                steps=[]
                while prev[cur] is not None:
                    st=prev[cur]
                    steps.append(st)
                    cur=st.src
                tr=pa+list(reversed(steps))+[s.flipped() for s in reversed(pb)]
                self.verify_trace(a,b,tr)
                return tr,visited,"bounded_bfs"
            for step in self.instances(cur,reducing=not max_expand):
                if step.dst not in prev:
                    prev[step.dst]=step
                    q.append(step.dst)
                    if len(prev)>=max_states:
                        break
            if len(prev)>=max_states:
                break
        return None,visited,"unknown"

def from_json(t):
    if isinstance(t,str):
        return t
    if len(t)==3 and t[0]=="op":
        return from_json(t[1]),from_json(t[2])
    if len(t)==2:
        return from_json(t[0]),from_json(t[1])
    raise ValueError(t)

def obligations(c):
    zero=from_json(c["zero"])
    neg=from_json(c["neg"])
    add=from_json(c["add"])
    def z(a): return sub(zero,{"a":a,"x":a})
    def n(x,a): return sub(neg,{"x":x,"a":a})
    def p(x,y,a): return sub(add,{"x":x,"y":y,"a":a})
    return {
      "zero_independent":(z("a"),z("b")),
      "neg_independent":(n("x","a"),n("x","b")),
      "add_independent":(p("x","y","a"),p("x","y","b")),
      "addition_commutative":(p("x","y","a"),p("y","x","a")),
      "addition_associative":(p(p("x","y","a"),"z","a"),p("x",p("y","z","a"),"a")),
      "left_identity":(p(z("a"),"x","a"),"x"),
      "right_identity":(p("x",z("a"),"a"),"x"),
      "left_inverse":(p(n("x","a"),"x","a"),z("a")),
      "right_inverse":(p("x",n("x","a"),"a"),z("a")),
      "recover_source":(p("x",n("y","a"),"a"),("x","y"))
    }

def lean_term(t):
    if isinstance(t,str):
        return t
    return f"(op {lean_term(t[0])} {lean_term(t[1])})"

def lean_step(st):
    arg=" ".join(lean_term(t) for t in st.args)
    pp=f"(rule_{st.rid} op h {arg})"
    if st.rid==0:
        pp=f"(rule_0 op h {arg})"
    if st.reverse:
        pp+=".symm"
    if st.pos:
        pp=f"congrArg (fun hole => {lean_term(replace(st.src,st.pos,'hole'))}) ({pp})"
    return f"    {lean_term(st.src)} = {lean_term(st.dst)} := {pp}"

def lean_lemma(name,a,b,tr,params):
    params=" ".join(params)
    head=[f"theorem {name} {{A : Type u}} (op : A → A → A)",
          f"    (h : ∀ x y z : A, {lean_term(SOURCE[0])} = {lean_term(SOURCE[1])})",
          f"    ({params} : A) : {lean_term(a)} = {lean_term(b)} := by"]
    if not tr:
        return "\n".join(head+["  rfl"])
    return "\n".join(head+["  calc"]+[lean_step(s) for s in tr])

def emit(engine,proofs,out):
    need=set()
    def mark(i):
        if i in need: return
        need.add(i)
        for s in engine.rules[i].proof:
            mark(s.rid)
    for _,_,_,tr in proofs:
        for s in tr:
            mark(s.rid)
    source=engine.rules[0]
    src_args=list(source.params)
    # Derive the source rule through the original axiom, with the canonical parameter order.
    ren={}
    assert match(SOURCE[1], source.lhs,ren)
    assert sub(SOURCE[0],ren)==source.rhs
    pp=f"(h {' '.join(lean_term(ren[v]) for v in ('x','y','z'))}).symm"
    lines=["set_option autoImplicit false","universe u",
           f"theorem rule_0 {{A : Type u}} (op : A → A → A)\n"
           f"    (h : ∀ x y z : A, {lean_term(SOURCE[0])} = {lean_term(SOURCE[1])})\n"
           f"    ({' '.join(src_args)} : A) : {lean_term(source.lhs)} = {lean_term(source.rhs)} := {pp}",
           "#print axioms rule_0"]
    for i in sorted(need-{0}):
        rr=engine.rules[i]
        engine.verify_trace(rr.lhs,rr.rhs,rr.proof)
        lines.append(lean_lemma(f"rule_{i}",rr.lhs,rr.rhs,rr.proof,rr.params))
    for name,lhs,rhs,tr in proofs:
        params=list(dict.fromkeys(itertools.chain(ordered_vars(lhs),ordered_vars(rhs),
                    *(itertools.chain(ordered_vars(s.src),ordered_vars(s.dst),
                        *(ordered_vars(v) for v in s.args)) for s in tr))))
        lines.extend([lean_lemma(name,lhs,rhs,tr,params),f"#print axioms {name}"])
    (out/"positive.lean").write_text("\n\n".join(lines)+"\n")

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--candidates",type=Path,required=True)
    parser.add_argument("--max-candidates",type=int,default=5)
    parser.add_argument("--max-ops",type=int,default=12)
    parser.add_argument("--max-rules",type=int,default=100)
    parser.add_argument("--max-pairs",type=int,default=10000)
    parser.add_argument("--max-rewrite-steps",type=int,default=100)
    parser.add_argument("--max-states",type=int,default=1000)
    parser.add_argument("--expand",action="store_true")
    parser.add_argument("--direct-goal-match",action="store_true")
    parser.add_argument("--out",type=Path,default=Path(__file__).parent/"out")
    parser.add_argument("--lean")
    a=parser.parse_args()
    a.out.mkdir(parents=True,exist_ok=True)
    data=json.loads(a.candidates.read_text())
    if isinstance(data,dict):
        data=data["candidates"]
    selected=data[:a.max_candidates]
    baseline=Engine(a.max_ops,a.max_rewrite_steps,1,0)
    engine=Engine(a.max_ops,a.max_rewrite_steps,a.max_rules,a.max_pairs)
    start=time.perf_counter()
    engine.complete()
    comp_seconds=time.perf_counter()-start
    print("completion",len(engine.rules),engine.pairs,"seconds",comp_seconds,flush=True)
    report={"source_pin":PIN,"candidates":len(selected),"parameters":{
        "max_ops":a.max_ops,"max_rules":a.max_rules,"max_pairs":a.max_pairs,
        "max_rewrite_steps":a.max_rewrite_steps,"max_states":a.max_states,"expand":a.expand,"direct_goal_match":a.direct_goal_match},
        "completion":{"rules":len(engine.rules),"pairs":engine.pairs,"pending":len(engine.pending),
                      "dropped_large_overlaps":engine.dropped,"seconds":comp_seconds},
        "cases":[]}
    proofs=[]
    for i,c in enumerate(selected):
        stats={"id":c.get("id",i),"obligations":{}}
        for name,(lhs,rhs) in obligations(c).items():
            st={}
            for mode,e in [("source_only",baseline),("completion",engine)]:
                t0=time.perf_counter()
                tr,states,method=e.prove(lhs,rhs,a.max_states,a.expand,a.direct_goal_match)
                st[mode]={"status":"trace" if tr is not None else "unknown","method":method,
                          "steps":len(tr) if tr is not None else None,"states":states,
                          "seconds":time.perf_counter()-t0}
                if tr is not None and mode=="completion":
                    proofs.append((f"candidate_{i}_{name}",lhs,rhs,tr))
            stats["obligations"][name]=st
        report["cases"].append(stats)
        print("candidate",i,{mode:sum(v[mode]["status"]=="trace" for v in stats["obligations"].values())
              for mode in ("source_only","completion")},flush=True)
    for r in engine.rules[1:]:
        engine.verify_trace(r.lhs,r.rhs,r.proof)
    emit(engine,proofs,a.out)
    report["lemma_traces"]=[{"id":i,"lhs":key(r.lhs),"rhs":key(r.rhs),"steps":len(r.proof)}
                            for i,r in enumerate(engine.rules)]
    if a.lean:
        res=subprocess.run([a.lean,str(a.out/"positive.lean")],capture_output=True,text=True)
        report["lean"]={"exit":res.returncode,"stdout":res.stdout,"stderr":res.stderr}
    (a.out/"report.json").write_text(json.dumps(report,indent=2)+"\n")
    if a.lean:
        assert res.returncode==0,res.stdout+res.stderr
        assert "sorryAx" not in res.stdout+res.stderr

if __name__=="__main__":
    main()
