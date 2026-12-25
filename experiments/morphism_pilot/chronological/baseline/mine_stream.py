"""Equivalent fast chronological header-only scanner. No hidden proof/label output.
Freeze actual git history HEAD, exact parent refs and full historical imports.
"""
import argparse,collections,hashlib,importlib.util,json,re,subprocess
from pathlib import Path
base=Path(__file__).parent
sp=importlib.util.spec_from_file_location('headers',base/'mine_headers.py');M=importlib.util.module_from_spec(sp);sp.loader.exec_module(M)
# Additional development-only diff inspections that occurred before prospective selection.
EXTRA_INSPECTED={
 '4b28110ac604ac185c5287d9b51b25a6b26af94b':['Mathlib/RingTheory/Localization/AtPrime/Basic.lean','Mathlib/RingTheory/Localization/AtPrime/Extension.lean','Mathlib/RingTheory/Trace/Quotient.lean'],
 'bf620d19e9426227ad155d1a2624ef3ba161cd14':['Mathlib/RingTheory/ClassGroup/Basic.lean','Mathlib/RingTheory/ClassGroup/ExtendedHom.lean'],
 '7948ce3dedd771cc9ff44b1452f35bdcbc238a22':['Mathlib/AlgebraicTopology/ModelCategory/Transport.lean','Mathlib/CategoryTheory/MorphismProperty/Factorization.lean','Mathlib/CategoryTheory/MorphismProperty/LiftingProperty.lean'],
}
def parent(repo,sha):
 s=M.git(repo,'cat-file','-p',sha)
 return next(l.split()[1]for l in s.splitlines()if l.startswith('parent '))
def commits(repo,head,start,end,areas):
 # One git process per time window. Actual diff is first-parent, not a proof-label source.
 cmd=['git','-C',str(repo),'log',head,'--full-history','--first-parent','--reverse',
      '--diff-merges=first-parent','--patch','--unified=0','--no-ext-diff','--no-color',
      f'--since={start}T00:00:00Z',f'--until={end}T23:59:59Z',
      '--format=%x1e%H%x09%P%x09%cI','--',*['Mathlib/'+x for x in sorted(areas)]]
 p=subprocess.Popen(cmd,stdout=subprocess.PIPE,text=True,encoding='utf-8',errors='strict')
 meta=None;path=None;buf=[]
 def flush():
  return (meta,path,'\n'.join(buf)) if meta and path and buf else None
 for line in p.stdout:
  if line.startswith('\x1e'):
   z=flush()
   if z:yield z
   sha,parents,utc=line[1:].rstrip('\n').split('\t');meta=(sha,parents.split()[0],utc)
   path=None;buf=[]
  elif line.startswith('diff --git '):
   z=flush()
   if z:yield z
   # Known Mathlib input paths are ordinary ASCII; quoted paths deliberately unselected.
   b=re.search(r' b/(.+)\n$',line);path=b.group(1) if b else None;buf=[]
  elif path:buf.append(line.rstrip('\n'))
 z=flush()
 if z:yield z
 assert p.wait()==0
def run(repo,out):
 head=M.git(repo,'rev-parse','HEAD').strip()
 feasible=json.loads((base/'feasibility.json').read_text())
 banned_commits={r['added_commit_sha']for r in feasible}|set(EXTRA_INSPECTED)
 banned_files={r['target_module'].replace('.','/')+'.lean'for r in feasible}|set().union(*(set(x)for x in EXTRA_INSPECTED.values()))
 selected=[];tally=collections.Counter();windows={}
 for split,(start,end,areas,cap,familycap)in M.WINDOWS.items():
  pool=[];seen=set();scanned=set();windows[split]=[start,end,sorted(areas),cap,familycap]
  for (sha,reported_parent,utc),path,diff in commits(repo,head,start,end,areas):
   scanned.add(sha)
   if sha in banned_commits or path in banned_files or not path.endswith('.lean'):continue
   pp=path.split('/')
   if len(pp)<3 or pp[1]not in areas:continue
   for line,kind,name,header in M.headers(diff):
    key=M.dig(M.SEED+'|'+sha+'|'+path+'|'+str(line)+'|'+header)
    if key in seen:continue
    seen.add(key)
    pool.append({'task_id':key[:24],'split':split,'family':'/'.join(pp[1:3]),
     'mathlib_B_sha':sha,'reported_parent_sha':reported_parent,
     'target_module':path[:-5].replace('/','.'),'target_decl_lexical':name,'added_line':line,'kind':kind,
     'added_commit_sha':sha,'added_commit_utc':utc,'statement_source_header_only':header,
     'statement_hash':M.dig(header),'selection':'deterministic-sample','statement_elaborates_in_A':None,
     'old_equivalent_statement':None,'required_decl_names':None,'source_decl_audit':[],
     'source_dependency_audited':False,'solver_statement':None,
     'frozen_imports_A':['Mathlib'],'proof_labels':'UNOBSERVED'})
  count=collections.Counter();chosen=[];used=set()
  for x in sorted(pool,key=lambda r:r['task_id']):
   k=(x['added_commit_sha'],x['family'])
   if count[x['family']]>=familycap or k in used:continue
   used.add(k);count[x['family']]+=1;chosen.append(x)
   if len(chosen)>=cap:break
  for x in chosen:
   x['mathlib_A_sha']=parent(repo,x['mathlib_B_sha'])
   tally['parent_report_mismatch']+=x['mathlib_A_sha']!=x.pop('reported_parent_sha')
   for label,ref in [('A',x['mathlib_A_sha']),('B',x['mathlib_B_sha'])]:
    x['lean_toolchain_'+label]=M.git(repo,'show',ref+':lean-toolchain').strip()
   # Date window checked on commit date from git log, actual parent is explicit object.
  tally[split+'_commits_scanned']=len(scanned);tally[split+'_lexical_pool']=len(pool)
  tally[split+'_selected']=len(chosen);tally[split+'_families']=len(count)
  selected+=chosen
  print(split, 'commits',len(scanned),'headers',len(pool),'selected',len(chosen),'families',len(count),flush=True)
 fam={k:{x['family']for x in selected if x['split']==k}for k in windows}
 assert not any(a&b for a,b in __import__('itertools').combinations(fam.values(),2))
 assert len({r['task_id']for r in selected})==len(selected)
 p={'version':'temporal-header-v1','history_HEAD':head,'seed':M.SEED,'windows':windows,
  'excluded_inspected_commits':sorted(banned_commits),'excluded_inspected_files':sorted(banned_files),
  'frozen_import_policy':'import Mathlib at exact actual first parent A, same old full env for all methods; includes same-module definitions already existing in A; no B imports.',
  'selection_audit':dict(tally),'warning':'Evaluator-only lexical header manifest. No target-body, proof labels, proof execution, semantic alias or Lean elaboration performed. Names and headers require old-A parser audit; retain invalid/ineligible counts. Never drop based on outcome. Do not feed B names/path/header comments as model features.',
  'records':selected}
 out.write_text(json.dumps(p,ensure_ascii=False,indent=2)+'\n')
 print('manifest_sha256',hashlib.sha256(out.read_bytes()).hexdigest(),flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('repo',type=Path);p.add_argument('--output',type=Path,required=True);a=p.parse_args();M.selftest();run(a.repo,a.output)
