import math
from dataclasses import dataclass
import torch
from torch import nn
from torch.nn import functional as F

TAGS=('obligationState','declaration','universeParameter','expressionRoot','binder','bvar','levelParam','sort','const','app','lam','forall','let','proj','levelSucc','levelMax','levelIMax','levelZero','nat','string','anonymousString')
ROLES=('shared','goal','candidate')
KINDS=('axiom','definition','theorem','opaque','quotient','inductive','constructor','recursor','external')
BINDERS=('explicit','implicit','strictImplicit','instanceImplicit','let')
EDGES=('declUniverse','binderRef','universeRef','sortLevel','constantRef','constUniverse','function','argument','bind','binderType','body','letValue','projectionDecl','projectionObject','universeArgument','literalRef','declarationType','rootUniverse','goalRoot','candidateRoot','rootExpr')
NUMERIC=('depth','universeArity','position','index','localBinderCount')
ALLOWED_NODE_KEYS={'tag','role','kind','binderInfo','orientation','value','nondep','redacted',*NUMERIC}

def one(v,choices):
 if v is not None and v not in choices:raise ValueError('unrecognized categorical value')
 return [float(v==k)for k in choices]
def lognat(v):
 if v is None:return [0.,0.]
 if not isinstance(v,str) or not v.isdecimal():raise ValueError('bad natural literal')
 v=v.lstrip('0')or'0'
 if len(v)<16:return [math.log1p(int(v)),1.]
 return [math.log(int(v[:15]))+(len(v)-15)*math.log(10),1.]
def vector(n):
 if set(n)-ALLOWED_NODE_KEYS:raise ValueError('unsupported node attrs')
 if n['tag']not in TAGS or n['role']not in ROLES:raise ValueError('unknown graph tag/role')
 v=one(n['tag'],TAGS)+one(n['role'],ROLES)+one(n.get('kind'),KINDS)+one(n.get('binderInfo'),BINDERS)+one(n.get('orientation'),(0,1,2))
 for k in NUMERIC:
  x=n.get(k)
  if x is not None and (type(x)is not int or x<0):raise ValueError('bad structural count')
  v.extend([math.log1p(x)if x is not None else 0.,float(x is not None)])
 v.extend(lognat(n.get('value')));v.extend([float(bool(n.get('nondep'))),float(bool(n.get('redacted')))])
 return v
NODE_DIM=len(vector({'tag':'obligationState','role':'shared'}))
@dataclass
class Graph:
 x:torch.Tensor
 edges:torch.Tensor
 pos:torch.Tensor
 roles:torch.Tensor
def tensorize(d):
 if d.get('schema')!='lean-obligation-initial-state-v2':raise ValueError('wrong graph schema')
 if set(d)-{'schema','nodes','edges','root','symbols','rootIds'}:raise ValueError('unexpected record metadata')
 x=torch.tensor([vector(n)for n in d['nodes']],dtype=torch.float32)
 if not len(x):raise ValueError('empty graph')
 roles=torch.tensor([ROLES.index(n['role'])for n in d['nodes']],dtype=torch.long)
 e=[];p=[]
 for q in d['edges']:
  if set(q)-{'a','b','kind','index'} or q['kind']not in EDGES:raise ValueError('unknown edge')
  a,b=q['a'],q['b'];i=q.get('index')
  if type(a)is not int or type(b)is not int or not(0<=a<len(x)and 0<=b<len(x)):raise ValueError('bad vertex')
  if i is not None and (type(i)is not int or i<0):raise ValueError('bad edge position')
  e.append([a,b,EDGES.index(q['kind'])]);p.append([math.log1p(i)if i is not None else 0.,float(i is not None)])
 return Graph(x,torch.tensor(e,dtype=torch.long).reshape(-1,3),torch.tensor(p,dtype=torch.float32).reshape(-1,2),roles)
def batch(gs):
 off=0;xx=[];ee=[];pp=[];rr=[];gg=[]
 for j,g in enumerate(gs):
  n=len(g.x);xx.append(g.x);e=g.edges.clone();e[:,:2]+=off;ee.append(e);pp.append(g.pos);rr.append(g.roles);gg.append(torch.full((n,),j,dtype=torch.long));off+=n
 e=torch.cat(ee);a,b,r=e.T;p=torch.cat(pp)
 return torch.cat(xx),torch.cat((a,b)),torch.cat((b,a)),torch.cat((r,r+len(EDGES))),torch.cat((p,p)),torch.cat(rr),torch.cat(gg),len(gs)
def pool(h,ids,n):
 sz=h.new_zeros(n).index_add_(0,ids,h.new_ones(len(ids)))
 mean=h.new_zeros((n,h.shape[1])).index_add_(0,ids,h)/sz.clamp_min(1).unsqueeze(1)
 mx=h.new_full((n,h.shape[1]),-torch.inf)
 mx.scatter_reduce_(0,ids[:,None].expand_as(h),h,reduce='amax',include_self=True)
 return torch.cat((mean,torch.where(torch.isfinite(mx),mx,torch.zeros_like(mx))),1),sz
class Layer(nn.Module):
 def __init__(self,width):
  super().__init__();self.linear=nn.Linear(width,width,bias=False);self.rel=nn.Embedding(2*len(EDGES),width)
  self.pos=nn.Linear(2,width,bias=False);self.up=nn.Linear(2*width,width);self.norm=nn.LayerNorm(width)
 def forward(self,h,a,b,r,p):
  msg=self.linear(h)[a]+self.rel(r)+self.pos(p)
  deg=h.new_zeros(len(h)).index_add_(0,b,h.new_ones(len(b))).clamp_min(1)
  agg=h.new_zeros(h.shape).index_add_(0,b,msg)/deg[:,None]
  return self.norm(h+F.gelu(self.up(torch.cat((h,agg),1))))
class ObligationRanker(nn.Module):
 def __init__(self,width=48,layers=4,with_context=True):
  super().__init__();self.with_context=with_context;self.proj=nn.Sequential(nn.Linear(NODE_DIM,width),nn.GELU(),nn.LayerNorm(width))
  self.layers=nn.ModuleList(Layer(width)for _ in range(layers));dim=8*width+4
  self.head=nn.Sequential(nn.Linear(dim*(3 if with_context else 1),2*width),nn.GELU(),nn.Linear(2*width,1))
  self.alphaRaw=nn.Parameter(torch.tensor(math.log(math.expm1(1.))))
 def embedding(self,b):
  x,a,c,r,p,roles,ids,n=b;h=self.proj(x)
  for layer in self.layers:h=layer(h,a,c,r,p)
  rp,rs=pool(h,ids*len(ROLES)+roles,n*len(ROLES));rp=rp.reshape(n,-1);rs=rs.reshape(n,-1)
  gp,gs=pool(h,ids,n)
  return torch.cat((rp,gp,torch.log1p(rs),torch.log1p(gs).unsqueeze(1)),1)
 def forward(self,b,members,anchor=None):
  x=self.embedding(b);assert sorted(i for g in members for i in g)==list(range(len(x)))
  if self.with_context:
   out=x.new_zeros(len(x))
   for g in members:
    i=torch.tensor(g,dtype=torch.long,device=x.device);h=x.index_select(0,i)
    h=torch.cat((h,h.mean(0).expand_as(h),h.max(0).values.expand_as(h)),1)
    out=out.index_copy(0,i,self.head(h).squeeze(1))
  else:out=self.head(x).squeeze(1)
  if anchor is not None:out=out+F.softplus(self.alphaRaw)*anchor
  return out
