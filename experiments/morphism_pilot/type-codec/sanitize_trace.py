import argparse,json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('paths',nargs='+',type=Path);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
rows=[];metadata=[]
for path in a.paths:
    for line in path.read_text().splitlines():
        if 'TRACE_ROW ' not in line: continue
        r=json.loads(line.split('TRACE_ROW ',1)[1]); assert r['split'] in {'train','val'}
        assert len(r['features'])==14 and all(type(x)==int and x>=0 for x in r['features'])
        assert r['status']!='certified' or (r['kernelChecked'] and set(r['axioms'])<={'propext','Classical.choice','Quot.sound'})
        rows.append({'features':r['features']});metadata.append({'position':len(rows)-1,**r})
a.out.mkdir(parents=True,exist_ok=True)
for name,records in [('model_features.jsonl',rows),('evaluator_only.jsonl',metadata)]:
    with (a.out/name).open('w') as f:
        for r in records:f.write(json.dumps(r,separators=(',',':'))+'\n')
