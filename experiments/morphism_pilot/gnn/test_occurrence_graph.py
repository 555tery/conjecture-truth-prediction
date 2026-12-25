from occurrence_graph import graph,bits
from collections import Counter
import hashlib,json,random,math,itertools
from fractions import Fraction

def gac(ds,tables,dom):
    d=list(dom);changed=True
    while changed:
        changed=False
        for sc,rows in tables:
            good=[r for r in rows if all(d[i]>>v&1 for i,v in zip(sc,r))]
            if not good:return None
            for j,i in enumerate(sc):
                support=0
                for r in good:support|=1<<r[j]
                q=d[i]&support
                if not q:return None
                if q!=d[i]:d[i]=q;changed=True
    return tuple(d)
def fractions(d,tables):
    out=[]
    for sc,rows in tables:
        num=sum(all(d[i]>>v&1 for i,v in zip(sc,r)) for r in rows)
        den=math.prod(d[i].bit_count() for i in sc)
        out.append(float(Fraction(num,den)))
    return tuple(out)
def alias(ds,tables,partial,d,seed):
    rng=random.Random(seed)
    order=list(range(len(ds)));rng.shuffle(order);pi={old:new for new,old in enumerate(order)}
    sigma=[]
    for size in ds:
        p=list(range(size));rng.shuffle(p);sigma.append(p)
    factor_order=list(range(len(tables)));rng.shuffle(factor_order);phi={old:new for new,old in enumerate(factor_order)}
    nt=[]
    for f in factor_order:
        scope,rows=tables[f];perm=list(range(len(scope)));rng.shuffle(perm)
        new_scope=tuple(pi[scope[j]] for j in perm)
        new_rows=[tuple(sigma[scope[j]][row[j]] for j in perm) for row in rows];rng.shuffle(new_rows)
        nt.append((new_scope,tuple(new_rows)))
    nd=tuple(sum(1<<sigma[i][v] for v in bits(d[i])) for i in order)
    npart=tuple(sorted((pi[i],sigma[i][v]) for i,v in partial))
    return tuple(ds[i] for i in order),tuple(nt),npart,nd,pi,sigma,phi
def map_key(key,pi,sigma,phi):
    tag=key[0]
    if tag in ('source','target','sort'):return key
    if tag=='var':return tag,pi[key[1]]
    if tag in ('value','assigned','option'):
        i,v=key[1:];return tag,pi[i],sigma[i][v]
    if tag in ('relation','factor','support'):return tag,phi[key[1]]
    if tag=='tuple':
        f,coords=key[1:];return tag,phi[f],tuple(sorted((pi[i],sigma[i][v]) for i,v in coords))
    raise ValueError(key)
def exact_iso(g,h,pi,sigma,phi):
    new_index={key:i for i,key in enumerate(h['debugKeys'])}
    image=[new_index[map_key(key,pi,sigma,phi)] for key in g['debugKeys']]
    return (len(image)==len(set(image))==len(h['nodes']) and all(g['nodes'][i]==h['nodes'][v] for i,v in enumerate(image)) and Counter((image[a],image[b],r) for a,b,r in g['edges'])==Counter(map(tuple,h['edges'])))
def fp(g):
    adj=[[] for _ in g['nodes']]
    for a,b,r in g['edges']:adj[a].append((0,r,b));adj[b].append((1,r,a))
    H=lambda x:hashlib.sha256(json.dumps(x,separators=(',',':')).encode()).hexdigest()
    col=[H(x) for x in g['nodes']]
    for _ in range(8):col=[H([col[i],sorted((d,r,col[k]) for d,r,k in adj[i])]) for i in range(len(adj))]
    return H(sorted(col))
def pure_reindex(g,seed):
    rng=random.Random(seed);order=list(range(len(g['nodes'])));rng.shuffle(order)
    inv={old:new for new,old in enumerate(order)}
    edges=[[inv[a],inv[b],r] for a,b,r in g['edges']];rng.shuffle(edges)
    return {'nodes':[g['nodes'][i] for i in order],'edges':edges}
def fixture(seed):
    rng=random.Random(7411+seed)
    ds=(2,3,2,4,3) if seed%2 else (2,2,2,2)
    patterns=[(0,1,2),(1,2,3),(0,3)] if seed%2==0 else [(0,1),(1,2,3),(3,4),(0,3,4),(4,)]
    tables=[]
    for scope in patterns:
        rows=list(itertools.product(*(range(ds[i]) for i in scope)))
        allowed=tuple(sorted(rng.sample(rows,max(1,math.ceil(.65*len(rows))))))
        tables.append((scope,allowed))
    if seed%3==0:tables.append(tables[0])
    return ds,tuple(tables)
def main():
    stats=Counter()
    for seed in range(12):
        ds,tables=fixture(seed);root=gac(ds,tables,tuple((1<<d)-1 for d in ds))
        if root is None:stats['inconsistentRoots']+=1;continue
        states=[((),root)]
        for i,mask in enumerate(root):
            if mask.bit_count()<=1:continue
            for v in bits(mask):
                d=gac(ds,tables,root[:i]+(1<<v,)+root[i+1:])
                if d is not None:states.append((((i,v),),d))
            break
        for partial,d in states:
            f=fractions(d,tables);g=graph(ds,tables,partial,d,f,True);ref=fp(g)
            stats['states']+=1
            assert set(graph(ds,tables,partial,d,f))=={'nodes','edges'}
            for t in range(40):
                ns,nt,np,nd,pi,sigma,phi=alias(ds,tables,partial,d,seed*1000+t)
                rr=gac(ns,nt,tuple((1<<x)-1 for x in ns))
                for i,v in np:rr=gac(ns,nt,rr[:i]+(1<<v,)+rr[i+1:])
                assert rr==nd
                nf=fractions(nd,nt);h=graph(ns,nt,np,nd,nf,True)
                assert exact_iso(g,h,pi,sigma,phi)
                assert fp(h)==ref
                assert fp(pure_reindex(g,t))==ref
                stats['aliasExactIsomorphisms']+=1;stats['aliasWLMatches']+=1;stats['pureNodeReindexMatches']+=1
    assert stats['states']==36 and stats['aliasExactIsomorphisms']==1440
    print(json.dumps(dict(stats),indent=2))
if __name__=='__main__':main()
