import itertools
import json

from run import at, perm_group, sub, words

def control(d, n):
    x=tuple((i+1,) for i in range(d))
    y=tuple((i+d+1,) for i in range(d))
    z=tuple((i+2*d+1,) for i in range(d))
    zero=((),)*d
    W=words(2*d,3)
    pools=[[w for w in W if sub(w,x+zero)==t] for t in x]
    M,I=perm_group(n)
    X=list(itertools.product(range(len(M)),repeat=d))
    idx={a:i for i,a in enumerate(X)}
    def val(w,args):
        p=0
        for a in w:
            p=M[p][args[a-1] if a>0 else I[args[-a-1]]]
        return p
    tables={w: [[val(w,a+b) for a in X] for b in X] for w in set(sum(pools,[]))}
    sample=list(dict.fromkeys((i*7)%len(X) for i in range(min(8,len(X)))))
    triples=list(itertools.product(sample,repeat=3))
    rejected=exact_fail=0
    first=None
    for f in itertools.product(*pools):
        if at(f,at(f,x,y),z)==at(f,at(f,x,z),at(f,y,z)):
            continue
        exact_fail+=1
        def F(a,b):
            return idx[tuple(tables[w][b][a] for w in f)]
        for a,b,c in triples:
            l,r=F(F(a,b),c),F(F(a,c),F(b,c))
            if l!=r:
                rejected+=1
                if first is None:
                    first=dict(ast=f,x=X[a],y=X[b],z=X[c],lhs=X[l],rhs=X[r])
                break
    return dict(d=d,n=n,sample_triples=len(triples),exact_rack_failures=exact_fail,
                finite_counterexamples=rejected,first=first)

if __name__=='__main__':
    print(json.dumps([control(d,n) for d in (1,2) for n in (2,3)],indent=2))
