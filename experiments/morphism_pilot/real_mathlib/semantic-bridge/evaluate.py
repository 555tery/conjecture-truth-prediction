import json, sys, pathlib, hashlib, collections
import numpy as np

d = pathlib.Path(sys.argv[1])
pairs = json.loads(pathlib.Path(sys.argv[2]).read_text())

def signature(g):
    # Ordered Expr children, symbol kind/type unary labels only. No names, bodies or ID features.
    C = collections.Counter()
    memo = {}
    def visit(i):
        if i in memo:
            return memo[i]
        tag, *a = g['nodes'][i]
        def h(x): return visit(x)
        if tag in ('app','levelMax','levelIMax'): v=[tag,h(a[0]),h(a[1])]
        elif tag in ('sort','levelSucc'): v=[tag,h(a[0])]
        elif tag in ('forall','lam'): v=[tag,a[0],h(a[1]),h(a[2])]
        elif tag=='let': v=[tag,a[0],h(a[1]),h(a[2]),h(a[3])]
        elif tag=='const': v=[tag,g['symbols'][a[0]]['kind'],[h(k) for k in a[1]]]
        elif tag=='proj': v=[tag,g['symbols'][a[0]]['kind'],a[1],h(a[2])]
        elif tag=='string': v=[tag]
        else: v=[tag,*a]
        code=hashlib.sha256(json.dumps(v,separators=(',',':')).encode()).hexdigest()
        memo[i]=code
        C['tag:'+tag]+=1
        C['motif:'+code]+=1
        return code
    root=g['symbols'][g['roots'][0]]
    visit(root['type'])
    for sym in g['symbols']:
        if sym['type'] is not None:
            visit(sym['type'])
    vec=np.zeros(2048)
    for k,n in C.items():
        i=int(hashlib.sha256(k.encode()).hexdigest()[:8],16)%2048
        vec[i]+=n
    return vec/max(np.linalg.norm(vec),1e-15)

A=np.stack([signature(json.loads((d/('source_'+p['id']+'.json')).read_text())) for p in pairs])
B=np.stack([signature(json.loads((d/('target_'+p['id']+'.json')).read_text())) for p in pairs])
tr=np.array([p['split']=='train' for p in pairs]);te=~tr
a=A[tr].mean(0);b=B[tr].mean(0)
_,_,vt=np.linalg.svd(np.concatenate([A[tr]-a,B[tr]-b]),full_matrices=False)
P=vt[:3].T
X=(A[tr]-a)@P;Y=(B[tr]-b)@P
u,s,v=np.linalg.svd(X.T@Y)
R=u@v
def scores(q,c):
    return np.linalg.norm(q[:,None,:]-c[None,:,:],axis=-1)
def rank_result(M):
    ranks=[]
    for i in range(len(M)):
        less=np.count_nonzero(M[i]<M[i,i]-1e-10)
        tied=np.count_nonzero(np.abs(M[i]-M[i,i])<=1e-10)
        ranks.append((int(less+1),int(less+tied)))
    return {'expectedMRR':float(np.mean([np.mean(1/np.arange(a,b+1)) for a,b in ranks])),
            'expectedTop1':float(np.mean([1/b if a==1 else 0 for a,b in ranks])),
            'rankIntervals':ranks}
# Retrieve heldout SOURCE lemmas from TARGET query; the common anchor map is fitted source -> target.
results={}
for k,mat in [('raw',scores(B[te],A[te])),('translation',scores(B[te],A[te]-a+b)),('pca_identity',scores((B[te]-b)@P,(A[te]-a)@P)),('shared_rotation',scores((B[te]-b)@P,(A[te]-a)@P@R))]:
    results[k]=rank_result(mat)
# Signature arity is a strong simple control; ties must not benefit from fixed candidate order.
ar=np.array([p['arity'] for p in pairs])[te]
results['arity']=rank_result(abs(ar[:,None]-ar[None,:]))
results['random']={'expectedTop1':1/len(ar),'expectedMRR':float(np.mean(1/np.arange(1,len(ar)+1)))}
rng=np.random.default_rng(0)
null=[]
for _ in range(100):
    u,_,v=np.linalg.svd(X.T@Y[rng.permutation(len(Y))])
    null.append(rank_result(scores((B[te]-b)@P,(A[te]-a)@P@u@v))['expectedMRR'])
results['shuffled_anchor_rotation']={'meanMRR':float(np.mean(null)),'minMRR':min(null),'maxMRR':max(null)}
print(json.dumps({'anchorFamilies':int(tr.sum()),'heldoutFamilies':int(te.sum()),'heldoutIds':[p['id'] for p in pairs if p['split']=='test'],'dimension':3,'crossCovRank':int(np.linalg.matrix_rank(X.T@Y)),'results':results},indent=2))
