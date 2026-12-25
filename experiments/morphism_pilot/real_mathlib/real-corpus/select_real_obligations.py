
import argparse,collections,hashlib,json,re
from pathlib import Path

SEED="real-lean-proof-corpus-v1:284693117"
MODULES_PER_FAMILY=8
QUERIES_PER_MODULE=4
CANDIDATE_LIMIT=24
CANDIDATE_CAP_USER_HB=5000
FAMILIES=(
 ("train","containers",("Mathlib.Data.List","Mathlib.Data.Finset","Mathlib.Data.Multiset","Mathlib.Data.Fintype")),
 ("train","arithmetic",("Mathlib.Data.Nat","Mathlib.Data.Int","Mathlib.Data.Rat")),
 ("train","order",("Mathlib.Order",)),
 ("train","ring_module_polynomial",("Mathlib.Algebra.Ring","Mathlib.Algebra.Module","Mathlib.Algebra.BigOperators","Mathlib.Algebra.Polynomial","Mathlib.RingTheory.Polynomial")),
 ("train","linear_algebra",("Mathlib.LinearAlgebra",)),
 ("train","topology",("Mathlib.Topology",)),
 ("train","analysis",("Mathlib.Analysis",)),
 ("train","combinatorics",("Mathlib.Combinatorics",)),
 ("validation","category",("Mathlib.CategoryTheory",)),
 ("validation","measure",("Mathlib.MeasureTheory",)),
 ("reserve","number_theory",("Mathlib.NumberTheory",)),
 ("reserve","geometry",("Mathlib.Geometry",)),
)
BANNED=("Burnside","burnside","Jespers","jespers","Quandle","quandle","SkewBrace","skewBrace","YangBaxter","yangBaxter","YBE","Rack","GroupAction","groupAction","MulAction","mulAction","_private")
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def digest(x):return hashlib.sha256(json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(",",":")).encode()).hexdigest()
def key(kind,family,name):return hashlib.sha256((SEED+"\0"+kind+"\0"+family+"\0"+name).encode()).hexdigest()
def family_of(module):
 found=[(split,family)for split,family,prefixes in FAMILIES if any(module==p or module.startswith(p+".")for p in prefixes)]
 assert len(found)<=1,(module,found)
 return found[0]if found else None
def size_bin(n):return 0 if n<=64 else 1 if n<=128 else 2 if n<=256 else 3
def read_inventory(path):
 rows=[];total=None;seen=set()
 for line in Path(path).read_text().splitlines():
  if "CORPUS_ELIGIBLE "in line:
   x=json.loads(line.split("CORPUS_ELIGIBLE ",1)[1])
   assert set(x)=={"query","module","moduleIdx","typeNodes","arity","shapeHash"}
   assert x["query"]not in seen and family_of(x["module"]) is not None
   seen.add(x["query"]);assert isinstance(x["moduleIdx"],int) and x["moduleIdx"]>=0
   assert 8<=x["typeNodes"]<=600 and 1<=x["arity"]<=24 and x["shapeHash"].isdigit()
   assert not any(b in x["query"] or b in x["module"]for b in BANNED)
   rows.append(x)
  if "CORPUS_INVENTORY_TOTAL "in line:
   assert total is None;total=int(line.split("CORPUS_INVENTORY_TOTAL ",1)[1].strip())
 assert total is not None and total==len(rows)>0
 return sorted(rows,key=lambda x:(x["module"],x["query"]))
def select(rows):
 buckets=collections.defaultdict(list)
 for r in rows:
  split,family=family_of(r["module"])
  if "«" in r["query"] or "»" in r["query"] or any(not p for p in r["query"].split(".")):continue
  buckets[(family,r["module"])].append(r)
 seen_shapes=set();seen_names=set();queries=[];summary=[]
 for split,family,prefixes in FAMILIES:
  mods=sorted((m for f,m in buckets if f==family),key=lambda m:(key("module",family,m),m))
  family_rows=0;selected_modules=0
  for module in mods:
   if selected_modules>=MODULES_PER_FAMILY:break
   ordered=sorted(buckets[(family,module)],key=lambda x:(key("query",family,x["query"]),x["query"]))
   chosen=[];local=set()
   for b in range(4):
    q=next((x for x in ordered if size_bin(x["typeNodes"])==b and x["shapeHash"]not in seen_shapes|local),None)
    if q is not None:chosen.append(q);local.add(q["shapeHash"])
   for q in ordered:
    if len(chosen)>=QUERIES_PER_MODULE:break
    if q["shapeHash"]in seen_shapes|local:continue
    chosen.append(q);local.add(q["shapeHash"])
   if not chosen:continue
   for j,q in enumerate(chosen):
    assert q["query"]not in seen_names and q["shapeHash"]not in seen_shapes
    seen_names.add(q["query"]);seen_shapes.add(q["shapeHash"])
    queries.append({**q,"split":split,"family":family,"moduleRank":selected_modules,"queryRank":j,
                    "pilot":selected_modules<2 and j<2})
    family_rows+=1
   selected_modules+=1
  summary.append({"split":split,"family":family,"prefixes":prefixes,"eligibleModules":len(mods),
    "eligibleQueries":sum(len(buckets[(family,m)])for m in mods),"selectedModules":selected_modules,"selectedQueries":family_rows})
 assert len(seen_names)==len(seen_shapes)==len(queries)
 return queries,summary
def freeze(args):
 rows=read_inventory(args.log);queries,summary=select(rows)
 assert len(args.mathlib_commit)==40 and all(c in "0123456789abcdef"for c in args.mathlib_commit)
 assert args.lean_toolchain
 manifest={"schema":"real-lean-obligation-query-lock-v1","selectionSeed":SEED,"mathlibCommit":args.mathlib_commit,"leanToolchain":args.lean_toolchain,
  "inventorySourceSha256":sha(args.inventory_source),"selectorSha256":sha(Path(__file__)),"inventoryLogSha256":sha(args.log),"eligibleRowsSha256":digest(rows),
  "rules":{"modulesPerFamily":MODULES_PER_FAMILY,"queriesPerModule":QUERIES_PER_MODULE,"candidateLimit":CANDIDATE_LIMIT,"candidateCapUserHeartbeats":CANDIDATE_CAP_USER_HB,
    "candidateOrder":"same strict symbolic shortlist: full type constant overlap goal weight2 + context weight1, missing ascending, arity ascending, original library ordinal; earlier-module eligible only",
    "querySelection":"SHA256 module and query ranking, first structural AST-size bins then fill, conservative alpha-shape hash collisions rejected across splits; no candidate slates or outcomes used",
    "pilot":"fixed prefixes of same inventory: first2 selected modules, first2 selected queries/module",
    "reserve":"prelabel inventory only, no candidate label or graph generation"},
  "eligibleRows":len(rows),"summary":summary,"queries":queries}
 assert not args.out.exists();args.out.write_text(json.dumps(manifest,ensure_ascii=False,indent=2)+"\n")
 print("FROZEN INVENTORY",sha(args.out),"queries",collections.Counter(q["split"]for q in queries))
 for x in summary:print(x)
def wrapper(args):
 assert sha(args.lock)==args.expected_sha
 M=json.loads(args.lock.read_text());assert M["schema"]=="real-lean-obligation-query-lock-v1"
 assert M["rules"]["candidateLimit"]==CANDIDATE_LIMIT and M["rules"]["candidateCapUserHeartbeats"]==CANDIDATE_CAP_USER_HB
 targets=[q for q in M["queries"]if q["split"]==args.split and q["family"]==args.family and (args.tranche=="full"or q["pilot"])]
 assert targets and args.split in ("train","validation")
 assert len(targets)<=MODULES_PER_FAMILY*QUERIES_PER_MODULE
 assert all(family_of(q["module"])==(args.split,args.family)for q in targets)
 assert not args.out.exists()
 # Names delivered as quoted strings, never interpolated into arbitrary Lean expressions.
 import_name="RealObligationTraceCore"
 lines=["import "+import_name,"","set_option maxHeartbeats 5000000","set_option maxRecDepth 2000",""]
 for q in targets:
  lines.append("#trace_obligation_name "+json.dumps(args.split)+" "+json.dumps(args.family)+" "+json.dumps(q["query"],ensure_ascii=False)+f" limit {CANDIDATE_LIMIT} cap {CANDIDATE_CAP_USER_HB}")
 args.out.write_text("\n".join(lines)+"\n")
 side=args.out.with_suffix(".queries.json");assert not side.exists()
 side.write_text(json.dumps({"queryLockSha256":args.expected_sha,"split":args.split,"family":args.family,"tranche":args.tranche,"targets":targets,
  "candidateLimit":CANDIDATE_LIMIT,"capUserHeartbeats":CANDIDATE_CAP_USER_HB,"wrapperSha256":sha(args.out)},ensure_ascii=False,indent=2)+"\n")
 print("WRAPPER",args.out,len(targets),sha(args.out))
if __name__=="__main__":
 a=argparse.ArgumentParser();sub=a.add_subparsers(dest="cmd",required=True)
 f=sub.add_parser("freeze");f.add_argument("--log",type=Path,required=True);f.add_argument("--inventory-source",type=Path,required=True);f.add_argument("--mathlib-commit",required=True);f.add_argument("--lean-toolchain",required=True);f.add_argument("--out",type=Path,required=True)
 w=sub.add_parser("wrapper");w.add_argument("--lock",type=Path,required=True);w.add_argument("--expected-sha",required=True);w.add_argument("--split",choices=("train","validation"),required=True);w.add_argument("--family",required=True);w.add_argument("--tranche",choices=("pilot","full"),required=True);w.add_argument("--out",type=Path,required=True)
 q=a.parse_args();(freeze if q.cmd=="freeze"else wrapper)(q)

