#!/usr/bin/env bash
# Independent small replay of the open-rectangle theorem in the current sources.
# The original checkout, configuration, dependencies and build products stay in place.
set -euo pipefail
cd "$(dirname "$0")/.."
. scripts/environment.sh
start=$SECONDS
python3 -Bu scripts/audit.py sources
python3 -Bu scripts/audit.py dependencies
dir=$(python3 -B scripts/islands.py)
echo "Island input $dir"
cp -a --reflink=auto .lake/packages "$dir/.lake/"
cd "$dir"
. scripts/environment.sh
export TMPDIR="$PWD/.lake"
sha256sum --quiet -c SHA256SUMS
python3 -Bu scripts/measure.py build lake build Solution Challenge 2>&1 | tee .lake/build.log
if grep -E '^(error|warning):|^.* (error|warning): ' .lake/build.log; then exit 1; fi
lake env lean -j1 -DautoImplicit=false Axioms.lean | tee .lake/axioms.log
python3 -B - <<'PY'
import json
from pathlib import Path
import re

cfg = json.loads(Path("comparator.json").read_text())
log = Path(".lake/axioms.log").read_text()
assert "warning:" not in log and "error:" not in log
assert re.findall(r"^(Thermal\.\w+) ", log, re.M) == cfg["theorem_names"]
lines = re.findall(r"^'(Thermal\.\w+)' depends on axioms: \[(.*?)\]$", log, re.M)
assert [name for name, _ in lines] == cfg["theorem_names"]
assert all(set(used.split(", ")) <= set(cfg["permitted_axioms"]) for _, used in lines)
print("Island types and axioms checked", len(lines))
PY
python3 -Bu scripts/measure.py comparator bash scripts/compare.sh 2>&1 | tee .lake/comparator.log
for result in "con-ron kernel accepts the solution" "Lean default kernel accepts the solution" \
              "Your solution is okay!"; do
  grep -Fxq "$result" .lake/comparator.log || { echo "Missing $result" >&2; exit 1; }
done
sha256sum --quiet -c SHA256SUMS
echo "Island verification passed $(date -u +%FT%TZ) total_seconds=$((SECONDS-start))"
