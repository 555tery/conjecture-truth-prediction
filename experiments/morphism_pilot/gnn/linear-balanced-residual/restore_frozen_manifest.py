import hashlib,json,sys
from pathlib import Path

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
d=Path(sys.argv[1]); name=d.name
if name not in ('train','validation'):
    raise ValueError('only original train or validation manifests')
p=d/'LINEAR_PRELABEL.json'
h=d/'PRELABEL_HASHES.json'
audit=json.loads((d.parent/'PRELABEL_GLOBAL_AUDIT.json').read_text())['cohorts'][name]
x=json.loads(p.read_text())
assert x.pop('cohort')==name and x.pop('externalAliasesRejected')==0
if name=='train':
    x['selection']=x['selection'].split('; validation pin added')[0]
p.write_text(json.dumps(x,indent=2)+'\n')
y=json.loads(h.read_text())
assert y.pop('cohort')==name
y['prelabelSha256']=sha(p)
h.write_text(json.dumps(y,indent=2)+'\n')
assert sha(p)==audit['prelabelSha256'] and sha(h)==audit['hashManifestSha256']
print(name,'original frozen manifest hashes verified',sha(p),sha(h))
