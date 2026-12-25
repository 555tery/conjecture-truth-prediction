"""Convert exact tabular GAC train/validation frontiers into independently derived features.
Refuses all held-out test families, no heldout processing for training.
"""
import argparse,hashlib,gzip,json,collections
from pathlib import Path
import numpy as np
from post_gac_residual import post_gac_features

def main():
 p=argparse.ArgumentParser();p.add_argument('manifest',type=Path);p.add_argument('frontiers',type=Path);p.add_argument('out',type=Path);p.add_argument('--symbolic',type=Path);p.add_argument('--frozen-test',action='store_true');p.add_argument('--compiled',action='store_true');a=p.parse_args();allowed=('test',) if a.frozen_test else ('train','validation')
 manifest=json.loads(a.manifest.read_text()); specs={v['id']:v for v in manifest['presentations'] if v['split']in allowed}
 tab={k:[(tuple(t['scope']),np.asarray(t['allowedRows'],dtype=np.int64))for t in v['tables']]for k,v in specs.items()}
 if a.compiled:
  from compiled_post_gac import CompiledFeatures
  comp={k:CompiledFeatures(t)for k,t in tab.items()}
 sym={}
 if a.symbolic:
  with gzip.open(a.symbolic,'rt')as f:
   for line in f:
    r=json.loads(line);sym[r['id']]=r['priority']
 counts=collections.Counter();maxerr=0.
 with gzip.open(a.frontiers,'rt')as f,open(a.out,'wb')as raw,gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0)as out:
  for line in f:
   g=json.loads(line)
   if g['split'] not in allowed:continue
   pid=g['presentation'];spec=specs[pid];assert spec['split']==g['split'] and spec['family']==g['family']
   assert g['completeSurvivorObserved']
   for c in g['children']:
    d=c['propagatedDomains'];parent=g.get('parentDomains',d)
    assigned=[i for i,*_ in c['assignments']];x,score=comp[pid](d,parent,assigned) if a.compiled else post_gac_features(d,tab[pid],parent,assigned);c['features']=list(map(float,x));c['priority']=score
    if sym:
     err=abs(sym[c['id']]-score);maxerr=max(err,maxerr);assert err<1e-8
    counts[g['split']+'Rows']+=1
   counts[g['split']+'Groups']+=1
   out.write((json.dumps(g,separators=(',',':'))+'\n').encode())
 print(json.dumps(dict(counts=counts,sourceBaselineMaxDifference=maxerr,sha256=hashlib.sha256(a.out.read_bytes()).hexdigest()),indent=2))
if __name__=='__main__':main()
