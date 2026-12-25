"""Adapter of independently generated switch suite, no test examples while preparing train."""
import argparse,gzip,json,collections,hashlib
from pathlib import Path
import numpy as np
from post_gac_residual import post_gac_features

def main():
 p=argparse.ArgumentParser();p.add_argument('suite',type=Path);p.add_argument('out',type=Path);p.add_argument('--frozen-test',action='store_true');a=p.parse_args();allowed=('test',)if a.frozen_test else ('train','validation')
 specs={s['id']:s for s in json.loads((a.suite/'cases.json').read_text())if s['split']in allowed};inputs={}
 with (a.suite/'inputs.jsonl').open()as f:
  for line in f:
   x=json.loads(line)
   if x['split']in allowed:inputs[x['id']]=x
 counts=collections.Counter();maxerr=0.
 with (a.suite/'frontiers.jsonl').open()as src,open(a.out,'wb')as raw,gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0)as out:
  for line in src:
   g=json.loads(line)
   if g['split']not in allowed:continue
   pid=g['id'].split(':')[0];spec=specs[pid];assert spec['split']==g['split'] and spec['family']==g['family']
   cs=[]
   for pos,c in enumerate(g['children']):
    row=inputs[c['id']];assert row['presentation']==pid
    tables=[(tuple(sc),np.asarray(rows,dtype=np.int64))for sc,rows in zip(spec['scopes'],spec['gateTables'][row['gate']])]
    d=tuple(row['domains']);par=((1<<row['q'])-1,)*len(d)
    x,score=post_gac_features(d,tables,par,() if g['depth']==0 else [0]);err=abs(score-c['local']);maxerr=max(err,maxerr);assert err<1e-8
    # Root source contains the gate assignment; within a gate, depth=1 one additional variable.
    cs.append(dict(id=c['id'],candidate=pos,h=c['h'],c=c['cost'],priority=score,features=list(map(float,x)),survivesLocalFilter=True));counts[g['split']+'Rows']+=1
   g.update(presentation=pid,completeSurvivorObserved=True,soundSurvivorDomain=list(range(len(cs))),children=cs);counts[g['split']+'Groups']+=1
   out.write((json.dumps(g,separators=(',',':'))+'\n').encode())
 print(json.dumps(dict(counts=counts,sourceBaselineMaxDifference=maxerr,sha256=hashlib.sha256(a.out.read_bytes()).hexdigest()),indent=2))
if __name__=='__main__':main()
