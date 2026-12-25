import argparse,hashlib,json,math,random
from pathlib import Path
import occurrence_graph
def sha(p):
 h=hashlib.sha256()
 with open(p,"rb")as f:
  for b in iter(lambda:f.read(1<<20),b""):h.update(b)
 return h.hexdigest()
def main(root):
 old=json.loads((root/"PRELABEL_GLOBAL_AUDIT.json").read_text());assert old["total"]==1288
 out=root/"validation-extra-48";p=out/"LINEAR_PRELABEL.json";q=out/"PRELABEL_HASHES.json"
 M=json.loads(p.read_text());F=json.loads(q.read_text());assert sha(p)==F["prelabelSha256"]and len(M["presentations"])==len(F["fingerprints"])==48
 prior=set()
 for name,c in old["cohorts"].items():
  pp=root/name/"LINEAR_PRELABEL.json";qq=root/name/"PRELABEL_HASHES.json";ff=json.loads(qq.read_text())
  assert sha(pp)==c["prelabelSha256"]and sha(qq)==c["hashManifestSha256"]
  prior.update(ff["fingerprints"])
 assert not prior.intersection(F["fingerprints"])
 r=random.Random(3812178)
 for v in M["presentations"]:
  assert set(v)=={"id","family","broadGroup","split","domainSizes","tables","prelabelFingerprint"}
  assert v["split"]=="validation"
  ds=v["domainSizes"];tables=[(tuple(q["scope"]),tuple(map(tuple,q["allowedRows"])))for q in v["tables"]]
  fractions=[len(R)/math.prod(ds[i]for i in s)for s,R in tables]
  assert occurrence_graph.alias_check(ds,tables,[],[(1<<d)-1 for d in ds],fractions,r)
  for s,R in tables:
   if len(s)>1:assert any(len({(t[i],t[j])for t in R})<len(R)for i in range(3)for j in range(i+1,3))
 encoding=sha(Path(occurrence_graph.__file__));assert encoding==old["graphEncodingSha256"]
 report={"cohort":"validation-extra-48","count":48,"prelabelSha256":sha(p),"hashManifestSha256":sha(q),"oldGlobalAuditSha256":sha(root/"PRELABEL_GLOBAL_AUDIT.json"),"graphEncodingSha256":encoding,"newFingerprintsUniqueAndDisjointFrom1288":True,"graphAliasChecks":48,"scope":"Separate prospectively declared validation feasibility extension; old val40 and all existing folds immutable, test unlabeled."}
 (root/"VALIDATION_EXTENSION_PRELABEL_AUDIT.json").write_text(json.dumps(report,indent=2)+"\n")
 print(json.dumps(report,indent=2))
if __name__=="__main__":
 a=argparse.ArgumentParser();a.add_argument("root",type=Path);q=a.parse_args();main(q.root)
