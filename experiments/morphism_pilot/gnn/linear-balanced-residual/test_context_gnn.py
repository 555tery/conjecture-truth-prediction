import random,torch,json
from test_occurrence_graph_gnn import fixture,gac,bits,fractions,alias
from occurrence_pair_graph import graph
from graph_model import graph_from_record,collate
from diverse_gnn_adapter import ContextGraph

def record(g,k):
    return graph_from_record({'id':str(k),'family':'synthetic-unlabeled','split':'inference',**g},allow_unlabeled=True)

torch.set_num_threads(1)
torch.manual_seed(1701)
torch.use_deterministic_algorithms(True)
m=ContextGraph().eval()
states=[];members=[]
for seed in range(4):
    ds,T=fixture(seed);root=gac(ds,T,tuple((1<<d)-1 for d in ds))
    i=next(i for i,d in enumerate(root)if d.bit_count()>1);group=[]
    for v in bits(root[i]):
        d=gac(ds,T,root[:i]+(1<<v,)+root[i+1:])
        if d is not None:
            group.append(len(states));states.append((ds,T,((i,v),),d))
    if group:members.append(group)
with torch.no_grad():
    gs=[record(graph(ds,T,p,d,fractions(d,T)),k)for k,(ds,T,p,d)in enumerate(states)]
    x=m(collate(gs),members)
    r=random.Random(1701);err=0.
    for t in range(20):
        aliased=[]
        for k,(ds,T,p,d)in enumerate(states):
            ds,T,p,d=alias(ds,T,p,d,t*100+k)
            aliased.append(record(graph(ds,T,p,d,fractions(d,T)),k))
        order=list(range(len(gs)));r.shuffle(order);inv={old:new for new,old in enumerate(order)}
        groups=[[inv[i] for i in g]for g in members];r.shuffle(groups)
        for g in groups:r.shuffle(g)
        y=m(collate([aliased[i] for i in order]),groups)
        err=max(err,float(max(abs(x[k]-y[inv[k]])for k in inv)))
assert len(states)>=4 and len(members)>=2 and err<1e-5
print(json.dumps({'states':len(states),'siblingGroups':len(members),'permutations':20,'maxDifference':err,'labelsRead':False}))
