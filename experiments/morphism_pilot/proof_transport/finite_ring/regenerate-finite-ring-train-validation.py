
import argparse,hashlib,importlib.util,json
from pathlib import Path
GENERATOR_SHA="07ec5775bb1d64fcfc67f57f78a2751af944710b6a468600a88120e73331b79e"
PRELABEL={"train":"de9e9f9ab65fa64e37ec996f3c800e694ce0cfa41d76ea528b27cf110be801cf","validation":"673a9c62e2d8a62c05f567fdeec42a93ddc996cc41272b680bc0c2f3702262a6"}
SEMANTIC={"train":"675006dadfa7cd591e30da8d5b89c7145551eee7bea8f6be0f5252cccfcd2b57","validation":"38d533f2d8ca0b78ad08ab7ef082aec0bcbf8d37b36104e57ab8000711a57edd"}
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def semantic(p):
 M=json.loads(Path(p).read_text());M["cases"]=[{k:v for k,v in c.items()if k!="algorithmMs"}for c in M["cases"]]
 return hashlib.sha256(json.dumps(M,sort_keys=True,separators=(",",":")).encode()).hexdigest()
def main(root):
 p=Path(__file__).with_name("finite-ring-matrix-interpretations.py");assert sha(p)==GENERATOR_SHA
 s=importlib.util.spec_from_file_location("ring_rep",p);m=importlib.util.module_from_spec(s);s.loader.exec_module(m)
 # Do not generate any test prelabel or candidate labels in this CI workflow.
 m.CATALOG={k:m.CATALOG[k]for k in PRELABEL}
 m.make_prelabel(root)
 for split,expected in PRELABEL.items():
  assert sha(root/split/"PRELABEL.json")==expected
  m.run_labels(root,split)
  assert semantic(root/split/"LABEL_MANIFEST.json")==SEMANTIC[split]
 assert not (root/"test").exists()
 f=root/"TRAIN_VALIDATION_REGENERATION_LOCK.json"
 f.write_text(json.dumps({"originalPrelabelFreezeCommit":"f4a52df07d50887cf0fe95dd61a2c01c1137d0bb","generatorSha256":GENERATOR_SHA,"prelabel":PRELABEL,"timingIndependentSemanticLabelSha256":SEMANTIC,"scope":"Training and validation only; physically no test directory. Exact candidate data, counts, witnesses and checks identical, timing excluded from semantic digest."},indent=2)+"\n")
 print("PASS",sha(f))
if __name__=="__main__":
 a=argparse.ArgumentParser();a.add_argument("root",type=Path);q=a.parse_args();main(q.root)

