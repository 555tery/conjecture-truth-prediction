import itertools, json, pathlib, re, subprocess, sys, tempfile, time
root = pathlib.Path('heldout_burnside/strict_inputs')
methods = {'exact':'exact?', 'apply':'apply?', 'aesop':'aesop', 'grind':'grind', 'elim':'solve_by_elim'}
pre = {'raw':'  classical\n', 'expanded':'''  unfold StrictBenchmark.Goal
  intro G Q iG iQ s
  classical
  rcases s with ⟨mark, generates, exponentLaw, freeMarked, infiniteG, quotient, surj, finiteQ, qexp, factor⟩
  letI : Infinite G := infiniteG
  letI : Finite Q := finiteQ
  unfold JespersInput.ArbitraryEquationalSubvarietyCounterexample
'''}
header = '''import StrictBenchmark
import Lean
import Lean.Util.Heartbeats
open Lean Elab Tactic
universe u
elab "measure_stock" t:tacticSeq : tactic => do
  let (ok, hb) ← Lean.withHeartbeats do
    try
      withoutRecover (evalTactic t)
      let goals ← getUnsolvedGoals
      logInfo m!"STOCK_RESIDUAL={goals.length}"
      pure goals.isEmpty
    catch e =>
      logInfo e.toMessageData
      pure false
  logInfo m!"STOCK_OK={ok}; RAW_HB={hb}"
  unless ok do throwError "STOCK_UNRESOLVED"
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 2000 in
theorem StrictBenchmark.stockTest : StrictBenchmark.Goal.{u} := by
'''
keys = [sys.argv[1]] if len(sys.argv)>1 else list(methods)
for key, mode in itertools.product(keys,pre):
    f = root / ('StrictStockGenerated_'+key+'_'+mode+'.lean')
    f.write_text(header + pre[mode] + '  measure_stock '+methods[key]+'\n#print axioms StrictBenchmark.stockTest\n')
    t=time.monotonic()
    try:
        try:
            p=subprocess.run(['lake','env','lean','--root='+str(root),str(f)],capture_output=True,timeout=180)
            rc=p.returncode
            log=(p.stdout+p.stderr).decode(errors='replace')
        except subprocess.TimeoutExpired as e:
            rc=124
            log=((e.stdout or b'')+(e.stderr or b'')).decode(errors='replace')
    finally:
        f.unlink(missing_ok=True)
    ax=re.search(r'depends on axioms:\s*\[([^\]]*)\]',log,re.S)
    allowed={'propext','Classical.choice','Quot.sound'}
    clean=(('does not depend on any axioms' in log) or (ax and set(x.strip() for x in ax.group(1).split(','))<=allowed)) and not re.search(r'sorryAx|Lean\.trustCompiler|declaration uses .sorry.',log)
    hb=re.search(r'RAW_HB=(\d+)',log)
    status='kernel-certified' if rc==0 and clean and 'STOCK_OK=true' in log else 'unknown-partial-admitted' if key=='apply' and rc==0 and re.search(r'sorryAx|declaration uses .sorry.',log) else 'unknown-timeout' if rc==124 else 'unknown-resource' if 'maximum number of heartbeats' in log or 'maximum recursion depth' in log else 'unknown-unresolved' if 'STOCK_UNRESOLVED' in log else 'engine-error'
    row={'method':key,'mode':mode,'status':status,'exitCode':rc,'coldElapsedMs':1000*(time.monotonic()-t),'rawHeartbeats':int(hb.group(1)) if hb else None,'axioms':ax.group(1) if ax else None}
    path=pathlib.Path('/tmp/strict-stock-'+key+'-'+mode)
    path.with_suffix('.log').write_text(log)
    path.with_suffix('.json').write_text(json.dumps(row)+'\n')
    print(json.dumps(row),flush=True)
    if status == 'engine-error':
        print(log,flush=True)
        raise SystemExit(1)
