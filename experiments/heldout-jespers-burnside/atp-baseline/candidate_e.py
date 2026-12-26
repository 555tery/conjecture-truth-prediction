import hashlib
import importlib.util
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time

AXIOMS = """fof(assoc,axiom,![X,Y,Z]:m(m(X,Y),Z)=m(X,m(Y,Z))).
fof(left_id,axiom,![X]:m(e,X)=X).
fof(right_id,axiom,![X]:m(X,e)=X).
fof(left_inv,axiom,![X]:m(i(X),X)=e).
fof(right_inv,axiom,![X]:m(X,i(X))=e).
"""
def mul(a,b):return f"m({a},{b})"
def inv(a):return f"i({a})"
def term(w,args):
    s=None
    for a in w:
        t=args[abs(a)-1]
        if a<0:t=inv(t)
        s=t if s is None else mul(s,t)
    return 'e' if s is None else s
def eq(x,y):
    assert len(x)==len(y)
    return "("+"&".join(f"{a}={b}" for a,b in zip(x,y))+")"
def obligations(w):
    f,c,obs=w['f'],w['c'],w['obs']
    d=len(f)
    assert d==2
    x,y,z=('A','B'),('C','D'),('E','F')
    g,h='G','H'
    def sec(g):return tuple(g if j==c else 'e' for j in range(d))
    def at(x,y):return tuple(term(t,x+y) for t in f)
    def r(x,y):return y,at(x,y)
    def rr(x,y):return at(y,sec(inv(x[c]))),x
    def forall(v,p):return f"![{','.join(v)}]:({p})"
    def trip(a,b,c):return a+b+c
    gobs=next((j,o[0]) for j,o in enumerate(obs) if o in ((3,),(-3,)))
    idx,sign=gobs
    a,b=r(x,y)
    c1,d1=r(b,z)
    e1,f1=r(a,c1)
    q,t=r(y,z)
    u,v=r(x,q)
    j,k=r(v,t)
    xy=x+y
    xyz=x+y+z
    return {
      'rack':forall(xyz,eq(at(at(x,y),z),at(at(x,z),at(y,z)))),
      'unit':forall(x,eq(at(x,sec('e')),x)),
      'label':forall(xy,eq(at(x,y),at(x,sec(y[c])))),
      'sec_label':forall((g,),eq((sec(g)[c],),(g,))),
      'action':forall(x+(g,h),eq(at(at(x,sec(g)),sec(h)),at(x,sec(mul(g,h))))),
      'witness_observation':forall((g,),eq((at(('e','e'),sec(g))[idx],),(g if sign>0 else inv(g),))),
      'inverse_action':forall(x+(g,),eq(at(at(x,sec(g)),sec(inv(g))),x)),
      'right_translation_inverse_both':forall(xy,eq(at(at(x,y),sec(inv(y[c]))),x)+"&"+eq(at(at(x,sec(inv(y[c]))),y),x)),
      'joint_inverse_both':forall(xy,eq(sum(rr(*r(x,y)),()),xy)+"&"+eq(sum(r(*rr(x,y)),()),xy)),
      'faithful_action':forall((g,h),"("+forall(x,eq(at(x,sec(g)),at(x,sec(h))))+"=>"+g+"="+h+")"),
      'ybe':forall(xyz,eq(trip(e1,f1,d1),trip(u,j,k))),
    }

def direct_check(formula, m):
    if "=>" in formula:
        return None
    def parse(pos):
        c=formula[pos]
        if c=="m":
            a,j=parse(pos+2)
            b,k=parse(j+1)
            assert formula[j]=="," and formula[k]==")"
            return m.reduce(a+b),k+1
        if c=="i":
            a,j=parse(pos+2)
            assert formula[j]==")"
            return m.inv(a),j+1
        if c=="e":
            return (),pos+1
        assert c.isupper(), (formula,pos)
        return (ord(c)-ord('A')+1,),pos+1
    for p in (j for j,c in enumerate(formula) if c=="="):
        start=p-1
        if formula[start]==")":
            depth=1
            start-=1
            while depth:
                depth += int(formula[start]==")")-int(formula[start]=="(")
                start-=1
            assert formula[start] in "mi"
        a,j=parse(start)
        assert j==p,(formula,start,j,p)
        b,k=parse(p+1)
        if a!=b:
            return False
    return True

def run(args, timeout):
    t=time.monotonic()
    try:
        p=subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,text=True,timeout=timeout)
        s=p.stdout
        return dict(exit=p.returncode, seconds=time.monotonic()-t,output=s,szs=(re.search(r"SZS status\s+(\w+)",s) or [None,"NO_STATUS"])[1])
    except subprocess.TimeoutExpired as e:
        s=e.stdout or ''
        if isinstance(s,bytes):s=s.decode(errors='replace')
        return dict(exit=124,seconds=time.monotonic()-t,output=s,szs="WALL_LIMIT")

def main():
    here=pathlib.Path(__file__).resolve().parent
    synth=pathlib.Path(sys.argv[1]) if len(sys.argv)>1 else here.parent/"blind-synth"/"run.py"
    spec=importlib.util.spec_from_file_location("frozen",synth)
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    t=time.monotonic()
    stats=[m.synth(d) for d in (1,2)]
    synth_time=time.monotonic()-t
    candidates=[w for s in stats for w in s["winners"]]
    exe=shutil.which("eprover")
    if exe is None:raise RuntimeError("eprover missing")
    result=dict(status="UNKNOWN",full_target_closed=False,scope="candidate-conditioned verification only; no search for witnesses",
                frozen_synth_commit="a58126101688102cb3be0d2c8584fbc5684e8c1f",
                synth_sha256=hashlib.sha256(synth.read_bytes()).hexdigest(),
                synth_stats=stats,synth_seconds=synth_time,
                e_version=run([exe,"--version"],10),cpu_limit_seconds=5,
                obligations=[])
    with tempfile.TemporaryDirectory() as td:
        temp=pathlib.Path(td)
        for index,w in enumerate(candidates):
            for name,formula in obligations(w).items():
                p=temp/(str(index)+"_"+name+".p")
                p.write_text(AXIOMS+"fof(goal,conjecture,"+formula+").\n")
                t0=time.monotonic()
                direct=direct_check(formula,m)
                direct_time=time.monotonic()-t0
                r=run([exe,"--auto","--cpu-limit=5","--tstp-format","--proof-object",str(p)],8)
                print(index,name,r["szs"],round(r["seconds"],5),flush=True)
                result["obligations"].append(dict(candidate=index,name=name,formula=formula,normalization=direct,normalization_seconds=direct_time,**r))
    counts={}
    for r in result["obligations"]:counts[r["szs"]]=counts.get(r["szs"],0)+1
    result["counts"]=counts
    result["total_e_seconds"]=sum(r["seconds"] for r in result["obligations"])
    result["matched_equality_comparison"]={"normalization_count":sum(r["normalization"] is True for r in result["obligations"]),"normalization_seconds":sum(r["normalization_seconds"] for r in result["obligations"] if r["normalization"] is not None),"e_count":sum(r["normalization"] is not None and r["szs"]=="Theorem" for r in result["obligations"]),"e_seconds":sum(r["seconds"] for r in result["obligations"] if r["normalization"] is not None)}
    result["status"]="PARTIAL" if counts.get("Theorem",0)>0 else "UNKNOWN"
    (here/"candidate-e-report.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({"status":result["status"],"counts":counts,"synth_seconds":synth_time,"total_e_seconds":result["total_e_seconds"]}))
if __name__=='__main__':main()
