import argparse
import hashlib
import json
from pathlib import Path
import subprocess

ROOT=Path(__file__).resolve().parent
FIXED_TASKS=['006c0a5a7c3b3b05f5dd680f','0b79bbe9414190b4cc840b28']
EXPECTED='e20779639b7a00cebe97a8e6ad8d12e4f823a1f52c435e0a4a321905324b99d2'

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def literal(s): return json.dumps(s,ensure_ascii=False)
def git_exists(repo,rev,path):
    return subprocess.run(['git','-C',str(repo),'cat-file','-e',f'{rev}:{path}'],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0

def main():
    p=argparse.ArgumentParser(); p.add_argument('--manifest',type=Path); p.add_argument('--history',type=Path); p.add_argument('--out',type=Path,required=True); p.add_argument('--all-train-val',action='store_true'); a=p.parse_args()
    if a.manifest:
        assert a.history and sha(a.manifest)==EXPECTED
        j=json.loads(a.manifest.read_text()); rs=[r for r in j['records'] if r['split'] in ('train','val')]; assert len(rs)==286
        if not a.all_train_val:
            for split,expected in zip(('train','val'),FIXED_TASKS):
                ordered=sorted((r for r in rs if r['split']==split and r['kind'] in ('theorem','lemma') and r['lean_toolchain_A']==r['lean_toolchain_B']),key=lambda r:r['task_id'])
                elig=next(r for r in ordered if git_exists(a.history,r['mathlib_A_sha'],r['target_module'].replace('.','/')+'.lean')); assert elig['task_id']==expected
            rs=[r for r in rs if r['task_id'] in FIXED_TASKS]
    else:
        assert not a.all_train_val
        rs=json.loads((ROOT/'frozen_smoke.json').read_text())
    matrix=[]
    for r in rs:
        folder=a.out/r['task_id']; folder.mkdir(parents=True,exist_ok=True)
        q=r['target_decl_lexical'].removeprefix('_root_.'); mod=r['target_module']; path=mod.replace('.','/')+'.lean'
        A=git_exists(a.history,r['mathlib_A_sha'],path) if a.history else r['A_target_module_source_exists']
        if a.history: assert git_exists(a.history,r['mathlib_B_sha'],path)
        meta={k:r[k] for k in ('task_id','split','family','mathlib_A_sha','mathlib_B_sha','lean_toolchain_A','lean_toolchain_B','kind','target_module','target_decl_lexical')}
        meta.update({'A_import_policy':'import Mathlib at exact historical A','B_import_policy':'import target module only at exact B, type evaluator only','A_target_module_source_exists':A,'A_import_verified':False,'B_import_verified':False,'proof_labels':'UNOBSERVED'})
        (folder/'evaluator.json').write_text(json.dumps(meta,indent=2,ensure_ascii=False)+'\n')
        (folder/'Export.lean').write_text(f'import {mod}\nimport TemporalTypeCodec\n\nset_option maxHeartbeats 0 in\n#export_type_only {literal(mod)} {literal(q)} "packet.json"\n')
        for scope,imp in [('full','Mathlib'),('module',mod)]:
            if scope=='module' and not A: continue
            (folder/f'Replay-{scope}.lean').write_text(f'import {imp}\nimport TemporalTypeCodec\n\n#check_type_only "packet.json" cap 200000\n')
            if r['kind'] in ('theorem','lemma'):
                (folder/f'Trace-{scope}.lean').write_text(f'import {imp}\nimport TemporalTrace\n\nset_option maxHeartbeats 800000 in\n#trace_type_only {literal(r["split"])} {literal(r["family"])} {literal(r["task_id"])} "packet.json" limit 24 cap 20000\n')
        matrix.append({'id':r['task_id'],'split':r['split'],'a':r['mathlib_A_sha'],'b':r['mathlib_B_sha'],'toolchain_a':r['lean_toolchain_A'],'toolchain_b':r['lean_toolchain_B'],'target_module':mod})
    (a.out/'evaluator_matrix.json').write_text(json.dumps(matrix,indent=2,ensure_ascii=False)+'\n')
    print('prepared',len(matrix),'train/validation records; no hidden targets')

if __name__=='__main__': main()
