import argparse
import itertools
import json
import subprocess
import time
from collections import deque
from functools import lru_cache
from pathlib import Path

LAWS = {
    4293: "x ◇ (x ◇ y) = y ◇ (y ◇ x)",
    4321: "x ◇ (y ◇ x) = y ◇ (x ◇ y)",
    4343: "x ◇ (y ◇ y) = y ◇ (x ◇ x)",
}
TARGET = "x ◇ y = y ◇ x"
SOURCE_PIN = "e63be5c60c9150753d843d4ca6cfeda494f7f90f"

def parse(text):
    ts = text.replace("(", " ( ").replace(")", " ) ").split()
    def atom(i):
        if ts[i] == "(":
            t, j = expr(i+1)
            assert ts[j] == ")"
            return t, j+1
        assert ts[i] in ("x", "y")
        return ts[i], i+1
    def expr(i):
        t, i = atom(i)
        if i < len(ts) and ts[i] == "◇":
            u, i = atom(i+1)
            return (t, u), i
        return t, i
    t, end = expr(0)
    assert end == len(ts)
    return t

def equation(text):
    return tuple(parse(s.strip()) for s in text.split("="))

@lru_cache(None)
def terms(n):
    if n == 0:
        return ("x", "y")
    return tuple((a,b) for k in range(n) for a in terms(k) for b in terms(n-1-k))

def vars_of(t):
    return {t} if isinstance(t, str) else vars_of(t[0]) | vars_of(t[1])

def subst(t, s):
    if isinstance(t, str):
        return s[t]
    return (subst(t[0], s), subst(t[1], s))

def swap(t):
    return subst(t, {"x": "y", "y": "x"})

def term_text(t):
    if isinstance(t,str):
        return t
    return f"({term_text(t[0])} ◇ {term_text(t[1])})"

def lean_term(t):
    if isinstance(t,str):
        return t
    return f"(op {lean_term(t[0])} {lean_term(t[1])})"

def eval_term(t, tab, n, x, y):
    if t == "x":
        return x
    if t == "y":
        return y
    return tab[n*eval_term(t[0],tab,n,x,y)+eval_term(t[1],tab,n,x,y)]

def commuting(tab,n):
    return all(tab[n*x+y] == tab[n*y+x] for x in range(n) for y in range(x))

def essential(tab,n):
    dep_x = any(tab[n*x+y] != tab[y] for x in range(n) for y in range(n))
    dep_y = any(tab[n*x+y] != tab[n*x] for x in range(n) for y in range(n))
    return dep_x and dep_y

def models(lhs,rhs,max_n):
    out=[]
    for n in range(2,max_n+1):
        for tab in itertools.product(range(n),repeat=n*n):
            if all(eval_term(lhs,tab,n,x,y)==eval_term(rhs,tab,n,x,y) for x in range(n) for y in range(n)):
                out.append((n,tab,not commuting(tab,n)))
    return out

def eval_table(t,n,tab):
    return tuple(eval_term(t,tab,n,x,y) for x in range(n) for y in range(n))

def eligible(t,mods):
    return any(noncomm and essential(eval_table(t,n,tab),n)
               for n,tab,noncomm in mods)

def observations(t,mods):
    signature=[]
    for n,tab,_ in mods:
        out=eval_table(t,n,tab)
        if not commuting(out,n):
            return False,None
        signature.append(bytes(out))
    return True,b"".join(signature)

def size(t):
    return 0 if isinstance(t,str) else 1+size(t[0])+size(t[1])

def match(pattern,t,s):
    if isinstance(pattern,str):
        if pattern in s:
            return s[pattern] == t
        s[pattern] = t
        return True
    return isinstance(t,tuple) and match(pattern[0],t[0],s) and match(pattern[1],t[1],s)

def positions(t,path=()):
    yield path,t
    if isinstance(t,tuple):
        yield from positions(t[0],path+(0,))
        yield from positions(t[1],path+(1,))

def replace(t,path,value):
    if not path:
        return value
    i,*rest=path
    parts=list(t)
    parts[i]=replace(parts[i],rest,value)
    return tuple(parts)

def rewrites(t,lhs,rhs):
    for path,subterm in positions(t):
        for direction,(a,b) in enumerate(((lhs,rhs),(rhs,lhs))):
            s={}
            if match(a,subterm,s) and vars_of(b) <= s.keys():
                out=replace(t,path,subst(b,s))
                if out!=t:
                    yield out,(path,direction,s)

def prove(t,target,lhs,rhs,max_states,max_size):
    q=deque([t])
    prev={t:None}
    visited=0
    while q and visited<max_states:
        cur=q.popleft()
        visited+=1
        if cur==target:
            steps=[]
            while prev[cur] is not None:
                before,detail=prev[cur]
                steps.append((before,cur,detail))
                cur=before
            return list(reversed(steps)),visited
        for out,detail in rewrites(cur,lhs,rhs):
            if size(out)<=max_size and out not in prev:
                prev[out]=(cur,detail)
                q.append(out)
    return None,visited

def lean_proof(identifier,t,lhs,rhs,steps):
    assert steps
    cname=identifier.replace("certificate_","candidate_")
    lines=[f"def {cname} {{A : Type u}} (op : A → A → A) (x y : A) : A := {lean_term(t)}",
           f"theorem {identifier} {{A : Type u}} (op : A → A → A)",
           f"    (h : ∀ x y : A, {lean_term(lhs)} = {lean_term(rhs)}) (x y : A) :",
           f"    {cname} op x y = {cname} op y x := by",
           f"  unfold {cname}",
           "  calc"]
    for first,last,(path,direction,s) in steps:
        prf=f"(h {lean_term(s['x'])} {lean_term(s['y'])})"
        if direction:
            prf=f"{prf}.symm"
        if path:
            prf=f"congrArg (fun w => {lean_term(replace(first,path,'w'))}) ({prf})"
        lines.append(f"    {lean_term(first)} = {lean_term(last)} := {prf}")
    return "\n".join(lines)

def run_case(law_id,grammar,max_n,max_states,max_size):
    lhs,rhs=equation(LAWS[law_id])
    ts=time.perf_counter()
    mods=models(lhs,rhs,max_n)
    model_time=time.perf_counter()-ts
    ts=time.perf_counter()
    candidates=[t for t in grammar if eligible(t,mods)]
    eligibility_time=time.perf_counter()-ts
    ts=time.perf_counter()
    finite=[]
    for t in candidates:
        valid,sig=observations(t,mods)
        if valid:
            finite.append((t,sig))
    observation_time=time.perf_counter()-ts
    ts=time.perf_counter()
    seen=set()
    distinct=[]
    for t,sig in finite:
        if sig not in seen:
            distinct.append(t)
            seen.add(sig)
    dedup_time=time.perf_counter()-ts
    outputs={}
    winning=None
    for method,choices in (
        ("baseline",candidates),
        ("finite_filter",[t for t,_ in finite]),
        ("finite_filter_semantic_dedup",distinct),
    ):
        ts=time.perf_counter()
        attempts=nodes=proved=0
        first=None
        for t in choices:
            steps,count=prove(t,swap(t),lhs,rhs,max_states,max_size)
            attempts+=1
            nodes+=count
            if steps is not None:
                proved+=1
                if first is None:
                    first={"candidate":term_text(t),"attempt":attempts,"rewrite_nodes":nodes,"proof_steps":len(steps)}
                    if method=="finite_filter_semantic_dedup":
                        winning=(t,steps)
        seconds=time.perf_counter()-ts
        outputs[method]={"attempts":attempts,"rewrite_nodes":nodes,"rewrite_trace_successes":proved,
                         "first":first,"proof_seconds":seconds,
                         "inclusive_seconds":model_time+eligibility_time+seconds+
                             (observation_time if method!="baseline" else 0)+
                             (dedup_time if method=="finite_filter_semantic_dedup" else 0)}
    ts=time.perf_counter()
    direct=None
    if lhs in grammar and swap(lhs)==rhs and eligible(lhs,mods):
        steps,count=prove(lhs,rhs,lhs,rhs,max_states,max_size)
        if steps is not None:
            direct={"candidate":term_text(lhs),"attempt":1,"rewrite_nodes":count,"proof_steps":len(steps)}
    direct_seconds=time.perf_counter()-ts
    outputs["direct_swap_pattern"]={"attempts":int(direct is not None),
                                    "rewrite_nodes":0 if direct is None else direct["rewrite_nodes"],
                                    "rewrite_trace_successes":int(direct is not None),
                                    "first":direct,"proof_and_eligibility_seconds":direct_seconds,
                                    "inclusive_seconds":model_time+direct_seconds}
    out={"equation": LAWS[law_id], "target":TARGET, "models":len(mods),
         "noncommutative_models":sum(nc for _,_,nc in mods),
         "grammar_both_variables":len(grammar),"eligible_terms":len(candidates),
         "finite_filter_survivors":len(finite),"finite_signature_classes":len(distinct),
         "model_seconds":model_time,"eligibility_seconds":eligibility_time,"observation_seconds":observation_time,"dedup_seconds":dedup_time,"methods":outputs}
    return out,winning,next((n,tab) for n,tab,nc in mods if nc)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--max-ops",type=int,default=4,choices=range(1,6))
    p.add_argument("--max-carrier",type=int,default=3,choices=(2,3))
    p.add_argument("--max-proof-ops",type=int,default=5,choices=range(1,9))
    p.add_argument("--max-states",type=int,default=20000)
    p.add_argument("--out",type=Path,default=Path(__file__).parent/"out")
    p.add_argument("--lean",type=str,default=None)
    args=p.parse_args()
    if args.max_proof_ops<args.max_ops or args.max_states<1:
        p.error("proof size bound must cover the grammar; states must be positive")
    args.out.mkdir(parents=True,exist_ok=True)
    full_grammar=tuple(t for n in range(args.max_ops+1) for t in terms(n))
    grammar=[t for t in full_grammar if vars_of(t)=={"x","y"}]
    report={"scope":"bounded binary term synthesis; no gold or ETP proofs imported",
            "source_pin":SOURCE_PIN,"max_ops":args.max_ops,"max_carrier":args.max_carrier,
            "max_states_per_proof":args.max_states,"max_proof_ops":args.max_proof_ops,"grammar_size":len(full_grammar),"cases":{}}
    positive=["set_option autoImplicit false","universe u"]
    corrupt=None
    for law_id in sorted(LAWS):
        out,win,countermodel=run_case(law_id,grammar,args.max_carrier,args.max_states,args.max_proof_ops)
        report["cases"][str(law_id)]=out
        if win is not None:
            t,steps=win
            lhs,rhs=equation(LAWS[law_id])
            name=f"certificate_{law_id}"
            proof=lean_proof(name,t,lhs,rhs,steps)
            positive.append(proof)
            positive.append(f"#print axioms {name}")
            if corrupt is None:
                n,table=countermodel
                assert n==2
                arr=list(table)
                op=f"def counterOp (x y : Fin 2) : Fin 2 := if x = 0 then (if y = 0 then {arr[0]} else {arr[1]}) else (if y = 0 then {arr[2]} else {arr[3]})"
                src=f"theorem counter_source : ∀ x y : Fin 2, {lean_term(lhs).replace('op ','counterOp ')} = {lean_term(rhs).replace('op ','counterOp ')} := by decide"
                not_comm="theorem counter_not_comm : counterOp 0 1 ≠ counterOp 1 0 := by decide"
                positive.extend([op,src,not_comm,"#print axioms counter_source","#print axioms counter_not_comm"])
                corrupt="\n\n".join([op,src,not_comm,"theorem corrupt_map : counterOp 0 1 = counterOp 1 0 := by decide"])
        print(law_id,out["methods"])
    (args.out/"positive.lean").write_text("\n\n".join(positive)+"\n")
    if corrupt is not None:
        (args.out/"corrupt.lean").write_text("set_option autoImplicit false\n\n"+corrupt+"\n")
    if args.lean:
        pos=subprocess.run([args.lean,str(args.out/"positive.lean")],capture_output=True,text=True)
        neg=subprocess.run([args.lean,str(args.out/"corrupt.lean")],capture_output=True,text=True)
        report["lean"]={"positive_exit":pos.returncode,"positive_stdout":pos.stdout,
                        "positive_stderr":pos.stderr,"corrupt_exit":neg.returncode,
                        "corrupt_stdout":neg.stdout,"corrupt_stderr":neg.stderr}
        assert pos.returncode==0, pos.stdout+pos.stderr
        assert "sorryAx" not in pos.stdout+pos.stderr
        assert neg.returncode!=0 and "is false" in neg.stdout, "Corrupt control did not fail as expected"
    (args.out/"report.json").write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
    if args.max_ops>=2 and args.max_carrier==3:
        assert all(c["methods"]["finite_filter_semantic_dedup"]["first"] is not None
                   for c in report["cases"].values()), "Missing automatic certificate"

if __name__=="__main__":
    main()
