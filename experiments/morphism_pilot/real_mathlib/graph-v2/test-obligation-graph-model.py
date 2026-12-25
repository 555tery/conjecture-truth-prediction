import json,random,sys
from pathlib import Path
import torch
from obligation_graph_model import tensorize,batch,ObligationRanker,NODE_DIM,EDGES

def alias(d,rng):
 order=list(range(len(d['nodes'])));rng.shuffle(order);inv={old:new for new,old in enumerate(order)}
 e=[dict(z,a=inv[z['a']],b=inv[z['b']])for z in d['edges']];rng.shuffle(e)
 return dict(d,nodes=[d['nodes'][i]for i in order],edges=e,root=inv[d['root']],symbols=[inv[i]for i in d['symbols']],rootIds=[inv[i]for i in d['rootIds']])
def main():
 torch.set_num_threads(1);torch.manual_seed(1701);torch.use_deterministic_algorithms(True);rng=random.Random(58291)
 records=[];groups=[]
 for name in sys.argv[1:]:
  q=[json.loads(line)for line in Path(name).read_text().splitlines()if line.strip()];assert q
  groups.append(list(range(len(records),len(records)+len(q))));records.extend(q)
 assert len(records)==16 and list(map(len,groups))==[8,8]
 graphs=[tensorize(r)for r in records];anchor=torch.linspace(-1,1,len(records));rejected=0
 try:tensorize(dict(records[0],label=True))
 except ValueError:rejected+=1
 bad=dict(records[0],nodes=[dict(records[0]['nodes'][0],proof='forbidden')]+records[0]['nodes'][1:])
 try:tensorize(bad)
 except ValueError:rejected+=1
 assert rejected==2
 result=[]
 for ctx in (False,True):
  model=ObligationRanker(width=32,layers=4,with_context=ctx).eval()
  with torch.no_grad():ref=model(batch(graphs),groups,anchor)
  maxerr=0.
  for _ in range(10):
   order=list(range(len(records)));rng.shuffle(order);inv={old:new for new,old in enumerate(order)}
   new=[tensorize(alias(records[i],rng))for i in order]
   ng=[[inv[i]for i in g]for g in groups]
   for g in ng:rng.shuffle(g)
   rng.shuffle(ng)
   with torch.no_grad():scores=model(batch(new),ng,anchor[order])
   maxerr=max(maxerr,float((scores-ref[order]).abs().max()))
  assert torch.isfinite(ref).all() and maxerr<1e-5
  result.append({'withContext':ctx,'permutations':10,'maxScoreDifference':maxerr,'parameters':sum(p.numel()for p in model.parameters())})
 print(json.dumps({'actualGraphs':len(records),'groups':list(map(len,groups)),'nodeDim':NODE_DIM,'edgeKinds':len(EDGES),'labelFree':True,'trained':False,'rejected':rejected,'runs':result}))
if __name__=='__main__':main()
