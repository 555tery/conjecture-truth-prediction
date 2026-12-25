import json,sys
from pathlib import Path
if len(sys.argv)!=4:raise SystemExit('usage: linear-postlock-test-audit.py <root> <checkpoint-lock-commit> <prelabel-freeze-commit>')
root=Path(sys.argv[1]);lock=sys.argv[2];freeze=sys.argv[3]
assert len(lock)==len(freeze)==40
s=Path(__file__).with_name('linear-labeled-audit.py').read_text()
s=s.replace("assert M['split'] in ('train','validation')","assert M['split'] == 'test'")
ns={'__name__':'audit_postlock'};exec(s,ns)
result=ns['check'](root,'test');print(result)
(root/'TEST_POSTLOCK_LABELED_AUDIT.json').write_text(json.dumps({'checkpointLock':lock,'prelabelFreeze':freeze,'scope':'test only, after lock; independent set GAC, eager DFS, complete observed frontier reconstruction and exact graph record/file hash comparison','counts':result},indent=2)+'\n')
