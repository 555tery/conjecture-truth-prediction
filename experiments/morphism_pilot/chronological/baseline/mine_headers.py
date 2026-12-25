"""Prospective chronological Mathlib header-only candidate preselection.

Run against a verified local mathlib4 git checkout. Does NOT build Lean,
inspect proof bodies for selection, generate labels, or train. Lexical
screen requires independent parser/elaboration/origin checks in exact
historical parent environment before any task is eligible.
"""
import argparse,collections,hashlib,json,re,subprocess
from pathlib import Path
SEED='temporal-morphism-v1-2026-12-25'
WINDOWS={
 'train':('2026-01-01','2026-06-30',{'Algebra','LinearAlgebra','GroupTheory','RingTheory'},256,16),
 'val':('2026-07-01','2026-09-30',{'Order','FieldTheory','NumberTheory','Combinatorics'},64,8),
 'hidden':('2026-10-01','2026-12-24',{'Topology','Analysis','CategoryTheory','AlgebraicTopology','Geometry'},128,8),
}
SYMS=('MonoidHom','RingHom','MulEquiv','RingEquiv','LinearMap','LinearEquiv','AlgHom','AlgEquiv','OrderIso','OrderHom','Homeomorph','ContinuousMap','HomotopyEquiv','NaturalTransformation','NatIso','≃*','≃+','≃ₜ','≃ₗ','≃ₐ','≃o','≃+*','→*','→+','→ₗ','→ₐ','→o','→+*','⥤','≌')
START=re.compile(r'^\s*(?:@\[[^\n]*?\]\s*)?(?:(?:public|protected|private|noncomputable|unsafe|local|scoped)\s+)*(def|abbrev|theorem|lemma)\s+([^\s({\[:]+)')
HUNK=re.compile(r'^@@ -\d+(?:,\d+)? \+(\d+)(?:,\d+)? @@')
def dig(s):return hashlib.sha256(s.encode()).hexdigest()
def git(repo,*args):
 return subprocess.check_output(['git','-C',str(repo),*args],text=True,encoding='utf-8',errors='strict')
def header_end(s):
 # Lexical approximation only. Top-level delimiter outside brackets/strings.
 # Reject elaborate unbalanced headers rather than including any proof text.
 depth=0;quote=False;unicode_pairs={'(':')','{':'}','[':']','⟨':'⟩'};stack=[]
 for i,c in enumerate(s):
  if c=='"' and (i==0 or s[i-1]!='\\'):quote=not quote
  if quote:continue
  if c in unicode_pairs:stack.append(unicode_pairs[c])
  elif stack and c==stack[-1]:stack.pop()
  elif not stack and (s.startswith(':=',i)or re.match(r'\bwhere\b',s[i:])if c in ':w' else False):
   return i
 return None
def added_blocks(diff):
 block=[];line=0
 for s in diff.splitlines():
  m=HUNK.match(s)
  if m:
   if block:yield block;block=[]
   line=int(m.group(1));continue
  if s.startswith('+++')or s.startswith('---') or s.startswith('diff --git'):continue
  if s.startswith('+'):
   block.append((line,s[1:]));line+=1
  elif s.startswith(' '):
   if block:yield block;block=[]
   line+=1
  elif s.startswith('-'):
   if block:yield block;block=[]
 if block:yield block
def headers(diff):
 for block in added_blocks(diff):
  i=0
  while i<len(block):
   ln,s=block[i];m=START.match(s)
   if not m:i+=1;continue
   text=s;k=i+1
   while header_end(text) is None and k<len(block) and k-i<32:
    if START.match(block[k][1]):break
    text+='\n'+block[k][1];k+=1
   e=header_end(text)
   if e is not None:
    h=text[:e].strip()
    if any(t in h[m.end():] for t in SYMS):yield ln,m.group(1),m.group(2),h
   i=max(i+1,k if e is not None else i+1)
def run(repo,out):
 # Earliest commit identity is lexical only; check full declaration name in old Lean env later.
 feasibility=json.loads((Path(__file__).parent/'feasibility.json').read_text())
 banned_commits={r['added_commit_sha']for r in feasibility}
 banned_files={r['target_module'].replace('.','/')+'.lean'for r in feasibility}
 result=[];tally=collections.Counter()
 for split,(start,end,areas,cap,familycap)in WINDOWS.items():
  pool=[]
  log=git(repo,'log','--first-parent','--reverse',f'--since={start}T00:00:00Z',f'--until={end}T23:59:59Z','--format=%H%x09%P%x09%cI','--','Mathlib/')
  for row in log.splitlines():
   sha,parents,utc=row.split('\t');parent=parents.split()[0]
   if sha in banned_commits:continue
   files=git(repo,'diff','--name-only',parent,sha,'--','Mathlib/').splitlines()
   for path in files:
    pp=path.split('/')
    if len(pp)<3 or pp[1]not in areas or not path.endswith('.lean')or path in banned_files:continue
    for line,kind,name,header in headers(git(repo,'diff','--unified=0','--no-ext-diff',parent,sha,'--',path)):
     # Do not evaluate old equivalence or theorem bodies at selection.
     fam='/'.join(pp[1:3]);key=dig(SEED+'|'+sha+'|'+path+'|'+str(line)+'|'+header)
     pool.append({'task_id':key[:24],'split':split,'family':fam,'mathlib_A_sha':parent,'mathlib_B_sha':sha,
       'target_module':path[:-5].replace('/','.'),'target_decl_lexical':name,'added_line':line,'kind':kind,
       'added_commit_sha':sha,'added_commit_utc':utc,'statement_source_header_only':header,
       'statement_hash':dig(header),'selection':'deterministic-sample','statement_elaborates_in_A':None,
       'old_equivalent_statement':None,'required_decl_names':None,'source_decl_audit':[],
       'source_dependency_audited':False,'solver_statement':None})
  tally[split+'_lexical_pool']=len(pool);count=collections.Counter();chosen=[]
  for x in sorted(pool,key=lambda r:r['task_id']):
   if count[x['family']]>=familycap:continue
   # Only one unknown header per commit/family in the first sample.
   if any(y['added_commit_sha']==x['added_commit_sha'] and y['family']==x['family']for y in chosen):continue
   count[x['family']]+=1;chosen.append(x)
   if len(chosen)>=cap:break
  for x in chosen:
   for label,ref in [('A',x['mathlib_A_sha']),('B',x['mathlib_B_sha'])]:
    x['lean_toolchain_'+label]=git(repo,'show',ref+':lean-toolchain').strip()
  tally[split+'_selected']=len(chosen);tally[split+'_families']=len(count);result+=chosen
 # Family-disjoint and chronological by construction; lexical headers not a semantic duplicate audit.
 groups={k:{x['family']for x in result if x['split']==k}for k in WINDOWS}
 assert all(not a&b for a,b in __import__('itertools').combinations(groups.values(),2))
 manifest={'seed':SEED,'windows':{k:[a,b,sorted(c),d,e]for k,(a,b,c,d,e)in WINDOWS.items()},
   'selection_audit':dict(tally),'warning':'Evaluator-only lexical manifest; no labels. De-duplicate/namespace resolve with Lean before evaluation, log every invalid/alias/candidate-empty task. Never drop based on result. Original names/paths are not model input.',
   'records':result}
 out.write_text(json.dumps(manifest,ensure_ascii=False,indent=2)+'\n')
def selftest():
 d='''@@ -1,0 +2,5 @@
+@[simp] theorem foo (f : A ≃ₜ B) :
+    IsConnected A ↔ IsConnected B := by
+  simp
+def bar : RingEquiv A B where
+  toFun := x
'''
 a=list(headers(d));assert len(a)==2 and a[0][3].endswith('IsConnected B') and a[1][3].endswith('RingEquiv A B')
 assert 'by' not in a[0][3] and 'toFun' not in a[1][3]
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('repo',type=Path,nargs='?');p.add_argument('--output',type=Path,default=Path('temporal-lexical.json'));p.add_argument('--selftest',action='store_true');a=p.parse_args()
 selftest()
 if a.repo:run(a.repo,a.output)
 elif not a.selftest:p.error('repo required, or --selftest')
