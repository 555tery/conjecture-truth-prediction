import sys,json,collections,numpy as np
anchor,source,target,*files=sys.argv[1:]
rows={}
for f in files:
 for line in open(f):
  if not line.strip():continue
  r=json.loads(line);k=(r['pair'],r['side'],int(r['step']))
  assert k not in rows and r['side'] in (source,target)
  pre=np.asarray(r['before'],dtype=float);post=np.asarray(r['after'],dtype=float)
  assert pre.shape==post.shape==(8,) and np.all(np.isfinite(pre)) and np.all(np.isfinite(post)) and np.all(pre>=0) and np.all(post>=0)
  rows[k]=post-pre
keys=sorted({(p,k) for p,s,k in rows})
assert all((p,s,k) in rows for p,k in keys for s in (source,target))
X=np.array([rows[p,source,k] for p,k in keys]);Y=np.array([rows[p,target,k] for p,k in keys]);train=np.array([p==anchor for p,k in keys]);test=~train
assert train.any() and test.any()
scale=np.maximum(1,np.sqrt(np.mean(np.concatenate([X[train],Y[train]],axis=0)**2,axis=0)))
X=X/scale;Y=Y/scale;A=X[train];B=Y[train];I=np.eye(X.shape[1])
def mapfit(b):return I+A.T@np.linalg.solve(A@A.T+np.eye(len(A)),b-A)
def report(W,strict=False):
 mask=test.copy()
 if strict:mask &= np.array([p!='congr_right' for p,k in keys])
 P=X[mask]@W;Q=Y[mask];err=np.linalg.norm(P-Q,axis=1); pn=np.linalg.norm(P,axis=1);qn=np.linalg.norm(Q,axis=1);valid=(pn>1e-12)&(qn>1e-12)
 by=collections.defaultdict(list); kk=[key for key,t in zip(keys,mask) if t]
 for i,(pair,step) in enumerate(kk):by[pair].append(i)
 ranks=[];tie_cases=0
 for ids in by.values():
  for i in ids:
   q=Q[i];allq=Q[ids]; truth=np.all(np.isclose(allq,q,atol=1e-10,rtol=0),axis=1)
   if truth.sum()==len(ids):continue
   d=np.linalg.norm(allq-P[i],axis=1);best=d[truth].min();n_less=int((d<best-1e-10).sum());n_equal=int((abs(d-best)<=1e-10).sum());n_pos_equal=int((truth & (abs(d-best)<=1e-10)).sum());tie_cases+=n_equal>1
   ranks.append(1/(n_less+n_equal-n_pos_equal+1))
 return dict(n=len(Q),rmse=float(np.sqrt(np.mean(err**2))),exact=int((err<1e-10).sum()),cosine_nonzero=float(np.mean((P[valid]*Q[valid]).sum(1)/(pn[valid]*qn[valid]))) if valid.any() else None,nonzero_pairs=int(valid.sum()),within_pair_mrr_lower=float(np.mean(ranks)) if ranks else None,within_pair_informative=len(ranks),ties=tie_cases)
rng=np.random.default_rng(1701)
random=[report(I[:,rng.permutation(len(I))]*rng.choice([-1,1],len(I))) for _ in range(64)]
shuffled=[report(mapfit(B[rng.permutation(len(A))])) for _ in range(64)] if len(A)>1 else []
def summary(r):
 return {k:float(np.mean([x[k] for x in r if x[k] is not None])) for k in ('rmse','exact','cosine_nonzero','within_pair_mrr_lower') if any(x[k] is not None for x in r)} if r else None
print(json.dumps(dict(anchor=anchor,train_pairs=int(train.sum()),heldout_pairs=int(test.sum()),features=len(I),anchor_effective_rank=int(np.linalg.matrix_rank(A)),heldout_source_zeros=int((np.linalg.norm(X[test],axis=1)<1e-12).sum()),heldout_target_zeros=int((np.linalg.norm(Y[test],axis=1)<1e-12).sum()),identity=report(I),ridge_identity=report(mapfit(B)),independent_families_identity=report(I,True),independent_families_ridge=report(mapfit(B),True),random_64_mean=summary(random),shuffled_train_64_mean=summary(shuffled),note='paired prescribed transitions, not candidate search; scale and fit anchor only; congr_right shares anchor family and is excluded in independent_families metrics; no root-proof performance inference'),indent=2))
