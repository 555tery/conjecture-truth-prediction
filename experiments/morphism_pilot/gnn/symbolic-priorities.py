import argparse,collections,gzip,hashlib,importlib.util,itertools,json,math,sys
from pathlib import Path
path=Path(__file__).with_name('sibling-frontiers.py')
spec=importlib.util.spec_from_file_location('sibling_frontiers',path)
sf=importlib.util.module_from_spec(spec);spec.loader.exec_module(sf)

def counts_table(l,r,cands,evalsource,env):
 ids=sorted(sf.deps(l)|sf.deps(r));E=env(l,r);projs=[collections.Counter() for _ in range(1<<len(ids))]
 for tup in itertools.product(*(range(len(cands[i])) for i in ids)):
  m=dict(zip(ids,tup))
  if evalsource(l,m,E)!=evalsource(r,m,E):continue
  for mask in range(1<<len(ids)):
   projs[mask][tuple(tup[i] for i in range(len(ids)) if mask&(1<<i))]+=1
 return ids,projs

def fraction(tab,m,sizes):
 ids,projs=tab;mask=0;values=[];denom=1
 for j,i in enumerate(ids):
  if i in m:mask|=1<<j;values.append(m[i])
  else:denom*=sizes[i]
 return projs[mask][tuple(values)]/denom

def main(base,out):
 filter_file=out/'state-local-filter.jsonl.gz'
 known={}
 with gzip.open(filter_file,'rt') as f:
  for line in f:
   d=json.loads(line);known[d['id']]=d['survivesLocalFilter']
 scores=out/'symbolic-priorities.jsonl.gz';eqcache={};totals=collections.defaultdict(collections.Counter)
 with open(scores,'wb') as raw,gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0) as writer:
  for source,file in sf.FILES.items():
   meta=json.loads((base/file).read_text())
   for p in meta['problems']:
    fam=p['family'];pid=p['id'];cands,nondeg,axioms,ev,env=sf.build(p,source);sizes=list(map(len,cands));tables=[]
    for l,r in axioms:
     h=(p.get('target'),sf.immutable(l),sf.immutable(r))
     if source=='equational' and h in eqcache:tab=eqcache[h]
     else:
      tab=counts_table(l,r,cands,ev,env)
      if source=='equational':eqcache[h]=tab
     tables.append(tab)
    for idx,st in enumerate(p['states']):
     rowid=pid+'-'+(f'{idx:03d}' if source=='equational' else str(idx));m=dict(st['assignments'])
     f=[fraction(tab,m,sizes) for tab in tables]
     nd=any(nondeg[i][m[i]] if i in m else any(nondeg[i]) for i in range(len(nondeg)))
     passes=bool(nd and all(x>0 for x in f));assert passes==known.pop(rowid)
     totals[fam]['states']+=1
     if not passes:continue
     # Count fractions are computed using individual axioms only, never joint satisfiability or labels.
     score=sum(math.log(x) for x in f)
     assert math.isfinite(score)
     writer.write((json.dumps({'id':rowid,'priority':score},separators=(',',':'))+'\n').encode())
     totals[fam]['survivors']+=1
   print(source,'scored',flush=True)
 assert not known
 report={'score':'sum over each source-axiom scope of log(number of locally satisfying completions / number of possible local completions under this partial state). Fully assigned satisfied axioms contribute 0. Higher preferred. Independent constraint scopes; not joint completion count or probability. Only sound-filter survivors emitted. No state labels read for score.','file':scores.name,'sha256':hashlib.sha256(scores.read_bytes()).hexdigest(),'counts':{f:dict(v) for f,v in totals.items()}}
 (out/'SYMBOLIC_PRIORITY_MANIFEST.json').write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps(report,indent=2))
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('base',type=Path);a.add_argument('output',type=Path);v=a.parse_args();main(v.base,v.output)
