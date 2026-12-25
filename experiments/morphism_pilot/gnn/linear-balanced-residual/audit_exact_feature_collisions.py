"""Post-freeze heldout representation audit: integer/rational equality, not approximate feature ties."""
import argparse,collections,itertools,json,math,gzip
from fractions import Fraction as Q
from pathlib import Path

def signature(dom,tables,parent,assigned):
 n=len(dom);size=[x.bit_count()for x in dom];par=[x.bit_count()for x in parent];active=[x>1 for x in size];deg=[0]*n;actdeg=[0]*n;logs=[];alllogs=[];arity=[];rowsizes=[];overlap=[];var=[];lo=[];hi=[];mins=[Q(1)]*n
 for scope,T in tables:
  good=[w for w in T if all(dom[i]>>v&1 for i,v in zip(scope,w))];num=len(good);den=math.prod(size[i]for i in scope);assert num
  p=Q(num,den);alllogs.append(p)
  for i in scope:deg[i]+=1
  if len(scope)<2:continue
  logs.append(p);arity.append(len(scope));rowsizes.append(num)
  if sum(active[i]for i in scope)>1:
   for i in scope:actdeg[i]+=1
  for j,k in itertools.combinations(range(len(scope)),2):overlap.append(Q(len({(r[j],r[k])for r in good}),size[scope[j]]*size[scope[k]]))
  for j,i in enumerate(scope):
   vals=[Q(x*size[i],num)for x in collections.Counter(r[j]for r in good).values()];assert len(vals)==size[i];assert sum(vals)==size[i]
   var.append(sum((v-1)**2 for v in vals)/len(vals));a,b=min(vals),max(vals);lo.append(a);hi.append(b);mins[i]=min(mins[i],a)
 # This tuple fixes all 131 features exactly: log/roots apply deterministically to equal rational multisets.
 vs=[size,[s for s,a in zip(size,active)if a],par,[Q(y,x)for x,y in zip(size,par)],deg,actdeg,[v for v,a in zip(actdeg,active)if a],logs,arity,rowsizes,overlap,var,lo,hi,mins,[v for v,a in zip(mins,active)if a],alllogs]
 return (n,len(tables),sum(active),len(set(assigned)),sum(a*d for a,d in zip(active,actdeg)),sum(a*d for a,d in zip(active,deg)),*[tuple(sorted(x))for x in vs])

def main():
 p=argparse.ArgumentParser();p.add_argument('manifest',type=Path);p.add_argument('frontiers',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
 specs={s['id']:[(tuple(t['scope']),tuple(map(tuple,t['allowedRows'])))for t in s['tables']]for s in json.loads(a.manifest.read_text())['presentations']};counts=collections.Counter();cases=[]
 with gzip.open(a.frontiers,'rt')as f:
  for ln in f:
   g=json.loads(ln);T=specs[g['presentation']];sig={c['id']:signature(c['propagatedDomains'],T,g['parentDomains'],[i for i,*_ in c['assignments']])for c in g['children']}
   for x,y in itertools.combinations(g['children'],2):
    if y['h']*x['c']==x['h']*y['c']:continue
    counts['regretPairs']+=1;pn=x['h']!=y['h'];suffix='PN'if pn else 'PP';counts[suffix]+=1
    p0=math.prod(sig[x['id']][-1]);p1=math.prod(sig[y['id']][-1]);tie=p0==p1
    if tie:counts['scalarTie']+=1;counts['scalarTie'+suffix]+=1
    if sig[x['id']]==sig[y['id']]:counts['exactSignatureCollision']+=1;counts['exactSignatureCollision'+suffix]+=1;cases.append(dict(group=g['id'],ids=[x['id'],y['id']],scalarEqual=tie,costs=[x['c'],y['c']],labels=[x['h'],y['h']]))
    if tie and sig[x['id']]!=sig[y['id']]:counts['distinguishableScalarTie']+=1
 out=dict(scope='post-lock explanatory audit, no feature/model change or test tuning; signature comprises exact integer/rational multisets fixing all 131 aggregate features, including variance before square root and support counts before logs',counts=dict(counts),collisions=cases);print(json.dumps({k:v for k,v in out.items()if k!='collisions'},indent=2));a.out.write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
