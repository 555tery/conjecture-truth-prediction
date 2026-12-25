#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
cohort="real_mathlib/trace-corpus-v4/cohort.json"
expected="$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["mathlibCommit"])' "$cohort")"
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$expected"
work="$(mktemp -d)"
out="$(realpath -m "${1:-/tmp/actual-trace-corpus-v4}")"
trap 'rm -rf "$work"' EXIT
python3 - "$work/TraceCorpus.lean" <<'PY'
from pathlib import Path
import sys
s = Path('real_mathlib/ExtractGraph.lean').read_text()
marker = '\ndef main (args : List String) : IO UInt32 := do'
assert s.count(marker) == 1 and s.startswith('import Lean\n')
tail = Path('real_mathlib/trace-corpus-v4/ExtractTrace.tail.lean').read_text()
Path(sys.argv[1]).write_text('import Lean\nimport Lean.Elab.Frontend\nimport Lean.Util.Sorry\nimport Lean.Util.CollectLevelParams\n' + s.split(marker)[0][len('import Lean\n'):] + '\n' + tail)
PY
python3 - "$cohort" > "$work/modules.txt" <<'PY'
import json,sys
c=json.load(open(sys.argv[1]))
assert not set(c['reserveNotExecuted']+c['priorExcludedModules']) & {m['module'] for m in c['modules']}
for m in c['modules']:
    print(m['module'],m['split'],m['blob'])
PY
while read -r module split blob; do
  path=".lake/packages/mathlib/${module//.//}.lean"
  test "$(git hash-object "$path")" = "$blob"
  lake env lean --run "$work/TraceCorpus.lean" "$path" "$module" "$split" "$work/$module.jsonl"
done < "$work/modules.txt"
python3 real_mathlib/trace-corpus-v4/pack_traces.py "$out" "$work"/*.jsonl
