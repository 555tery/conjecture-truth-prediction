#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
test "$(git -C .lake/packages/mathlib rev-parse HEAD | cut -c1-8)" = b19a33db
work="$(mktemp -d)"
out="$(realpath -m "${1:-/tmp/actual-trace-corpus}")"
trap 'rm -rf "$work"' EXIT
python3 - "$work/TraceCorpus.lean" <<'PY'
from pathlib import Path
import sys
s = Path('real_mathlib/ExtractGraph.lean').read_text()
marker = '\ndef main (args : List String) : IO UInt32 := do'
assert s.count(marker) == 1 and s.startswith('import Lean\n')
tail = Path('real_mathlib/trace-corpus/ExtractTrace.tail.lean').read_text()
Path(sys.argv[1]).write_text('import Lean\nimport Lean.Elab.Frontend\nimport Lean.Util.Sorry\nimport Lean.Util.CollectLevelParams\n' + s.split(marker)[0][len('import Lean\n'):] + '\n' + tail)
PY
while read -r module split; do
  path=".lake/packages/mathlib/${module//.//}.lean"
  lake env lean --run "$work/TraceCorpus.lean" "$path" "$module" "$split" "$work/$module.jsonl"
done <<'MODULES'
Mathlib.Data.Option.Basic train
Mathlib.Data.List.Rotate train
Mathlib.Data.Finset.Powerset validation
Mathlib.Order.Interval.Set.Basic test
MODULES
python3 real_mathlib/trace-corpus/pack_traces.py "$out" "$work"/*.jsonl
