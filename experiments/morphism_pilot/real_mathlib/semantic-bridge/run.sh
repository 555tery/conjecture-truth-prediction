#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
D="${1:-/tmp/semantic-bridge}"
mkdir -p "$D"
D="$(realpath "$D")"
P=real_mathlib/semantic-bridge
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = b19a33db3379b26e9dd8e640ee93c4f0548fca0a
lake env lean -o "$D/SemanticBridgeFixture.olean" "$P/SemanticBridgeFixture.lean" | tee "$D/axioms.txt"
test "$(grep -c "target_.*depends on axioms" "$D/axioms.txt")" -le 10
! grep -q 'sorryAx' "$D/axioms.txt"
export D P
lake env bash -c 'export LEAN_PATH="$D:$LEAN_PATH"; while read -r id; do
 for role in source target; do
  lean --run real_mathlib/ExtractGraph.lean "$D/${role}_${id}.json" "$D/${role}_${id}.metadata.json" 1 SemanticBridgeFixture SemanticBridgeFixture.${role}_${id}
 done
done < <(python3 -c "import json; print(chr(10).join(x[\"id\"] for x in json.load(open(\"$P/manifest.json\"))))")'
python3 "$P/evaluate.py" "$D" "$P/manifest.json" | tee "$D/results.json"
python3 "$P/verify_candidates.py" "$D" "$P/manifest.json"
lake env bash -c 'export LEAN_PATH="$D:$LEAN_PATH"; lean "$D/VerifyCandidates.lean"'
