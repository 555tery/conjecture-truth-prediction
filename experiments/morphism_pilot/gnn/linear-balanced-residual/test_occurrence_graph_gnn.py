import itertools,math,random,json
from fractions import Fraction
import torch
from occurrence_graph import graph,bits
from graph_model import GraphModel,graph_from_record,collate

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
 return tuple(float(Fraction(sum(all(d[i]>>v&1 for i,v in zip(sc,r))for r in rows),math.prod(d[i].bit_count()for i in sc)))for sc,rows in tables)
def alias(ds,tables,partial,d,seed):
 rng=random.Random(seed);order=list(range(len(ds)));rng.shuffle(order);pi={x:i for i,x in enumerate(order)}
 sigma=[]
 for size in ds:
  p=list(range(size));rng.shuffle(p);sigma.append(p)
 fo=list(range(len(tables)));rng.shuffle(fo);nt=[]
 for f in fo:
  sc,rows=tables[f];perm=list(range(len(sc)));rng.shuffle(perm)
  rr=[tuple(sigma[sc[j]][r[j]]for j in perm)for r in rows];rng.shuffle(rr)
  nt.append((tuple(pi[sc[j]]for j in perm),tuple(rr)))
 nd=tuple(sum(1<<sigma[i][v]for v in bits(d[i]))for i in order)
 npart=tuple(sorted((pi[i],sigma[i][v])for i,v in partial))
 return tuple(ds[i]for i in order),tuple(nt),npart,nd
def reindex(g,seed):
 r=random.Random(seed);o=list(range(len(g['nodes'])));r.shuffle(o);inv={x:i for i,x in enumerate(o)}
 e=[[inv[a],inv[b],k]for a,b,k in g['edges']];r.shuffle(e)
 return {'nodes':[g['nodes'][i]for i in o],'edges':e}
def fixture(seed):
 r=random.Random(7411+seed)
 ds=(2,2,2,2) if seed%2==0 else (2,3,2,4,3)
 scopes=[(0,1,2),(1,2,3),(0,3)] if seed%2==0 else [(0,1),(1,2,3),(3,4),(0,3,4),(4,)]
 tables=[]
 for sc in scopes:
  rows=list(itertools.product(*(range(ds[i])for i in sc)))
  tables.append((sc,tuple(sorted(r.sample(rows,math.ceil(.65*len(rows)))))))
 if seed%3==0:tables.append(tables[0])
 return ds,tuple(tables)
def main():
 torch.set_num_threads(1);torch.manual_seed(1701);torch.use_deterministic_algorithms(True)
 model=GraphModel(hidden=32,layers=3,dropout=.1).eval()
 max_alias=max_reindex=0.;states=0
 for seed in range(4):
  ds,T=fixture(seed);root=gac(ds,T,tuple((1<<d)-1 for d in ds));assert root
  i=next(i for i,d in enumerate(root)if d.bit_count()>1)
  for v in bits(root[i]):
   dom=gac(ds,T,root[:i]+(1<<v,)+root[i+1:])
   if dom is None:continue
   pp=((i,v),);g=graph(ds,T,pp,dom,fractions(dom,T));gg=[g];ng=[]
   for t in range(20):
    ns,nt,np,nd=alias(ds,T,pp,dom,seed*100+t)
    rr=gac(ns,nt,tuple((1<<x)-1 for x in ns))
    for j,w in np:rr=gac(ns,nt,rr[:j]+(1<<w,)+rr[j+1:])
    assert rr==nd
    gg.append(graph(ns,nt,np,nd,fractions(nd,nt)));ng.append(reindex(g,t))
   allg=[graph_from_record({'id':str(k),'family':'synthetic-unlabeled','split':'inference',**z},allow_unlabeled=True)for k,z in enumerate(gg+ng)]
   assert all(x.label is None for x in allg)
   with torch.no_grad():s=model(collate(allg)).numpy()
   max_alias=max(max_alias,float(abs(s[1:21]-s[0]).max()));max_reindex=max(max_reindex,float(abs(s[21:]-s[0]).max()));states+=1
 assert states>0 and max_alias<1e-5 and max_reindex<1e-5
 print(json.dumps({'states':states,'aliasScores':20*states,'nodeReindexScores':20*states,'maxAliasLogitDifference':max_alias,'maxNodeLogitDifference':max_reindex,'trained':False,'labelsRead':False}))
if __name__=='__main__':main()
