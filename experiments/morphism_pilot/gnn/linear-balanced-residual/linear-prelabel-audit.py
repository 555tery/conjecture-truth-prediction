"""Hash-only cross-fold freeze and exact occurrence-graph alias audit, before any labels."""
import argparse,collections,hashlib,json,math,random
from pathlib import Path
import occurrence_graph
EXPECTED={"train":120,"train-extra-360":360,"train-extra-720":720,"validation":40,"test":48}
def sha(p):
 h=hashlib.sha256()
 with open(p,"rb")as f:
  for b in iter(lambda:f.read(1<<20),b""):h.update(b)
 return h.hexdigest()
def run(root):
 seen=set();ids=set();cohorts={};family_splits={};signature_splits={};r=random.Random(381002)
 for cohort,count in EXPECTED.items():
  p=root/cohort/"LINEAR_PRELABEL.json";q=root/cohort/"PRELABEL_HASHES.json"
  M=json.loads(p.read_text());F=json.loads(q.read_text());assert F["prelabelSha256"]==sha(p)
  assert len(M["presentations"])==len(F["fingerprints"])==count
  split="train"if cohort.startswith("train")else cohort
  assert M["split"]==F["split"]==split
  assert not (set(F["fingerprints"])&seen);seen.update(F["fingerprints"])
  family_splits.setdefault(F["family"],set()).add(split)
  signature_splits.setdefault(tuple(F["signature"]),set()).add(split)
  for v in M["presentations"]:
   assert set(v)=={"id","family","broadGroup","split","domainSizes","tables","prelabelFingerprint"}
   assert v["id"]not in ids;ids.add(v["id"])
   assert v["prelabelFingerprint"]in F["fingerprints"]and v["split"]==split
   ds=v["domainSizes"];tables=[(tuple(q["scope"]),tuple(map(tuple,q["allowedRows"])))for q in v["tables"]]
   fractions=[len(R)/math.prod(ds[i]for i in s)for s,R in tables]
   propagated=[(1<<d)-1 for d in ds]
   # Label-free attributed graph alias equivalence, all variable/value/scope/row reorderings.
   assert occurrence_graph.alias_check(ds,tables,[],propagated,fractions,r)
  cohorts[cohort]={"split":split,"count":count,"prelabelSha256":sha(p),"hashManifestSha256":sha(q),"graphAliasChecks":count}
  print(cohort,count,"hash/graph alias freeze pass",flush=True)
 assert all(len(s)==1 for s in family_splits.values())and all(len(s)==1 for s in signature_splits.values())
 report={"cohorts":cohorts,"total":len(ids),"uniqueFingerprints":len(seen),"familySplitDisjoint":True,"constraintSignatureSplitDisjoint":True,
         "graphEncoding":"occurrence-local-v2","graphEncodingSha256":sha(Path(occurrence_graph.__file__)),
         "scope":"Before labels, physically separate manifests verified; no labels/costs read, aliases conservatively rejected by invariant fingerprint, exact attributed graph isomorphism replay for every prelabel instance."}
 (root/"PRELABEL_GLOBAL_AUDIT.json").write_text(json.dumps(report,indent=2)+"\n")
 print(json.dumps(report,indent=2))
if __name__=="__main__":
 a=argparse.ArgumentParser();a.add_argument("root",type=Path);q=a.parse_args();run(q.root)
