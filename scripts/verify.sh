#!/usr/bin/env bash
# Run from any directory. Logs go under the ignored .lake directory.
set -euo pipefail
cd "$(dirname "$0")/.."
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"

if [[ $# -gt 1 || ( $# -eq 1 && "$1" != "--inadvisably-no-sandbox" ) ]]; then
  echo "Usage: scripts/verify.sh [--inadvisably-no-sandbox]" >&2
  exit 2
fi
if [[ $# -eq 1 ]]; then
  echo "Local diagnostic run only. Comparator sandbox disabled by explicit request." >&2
fi

logs=.lake/verification
mkdir -p "$logs"
python3 scripts/check.py
lean --version
lake build Challenge Solution NIPOrders AxiomAudit 2>&1 | tee "$logs/build.txt"
lake env lean AxiomAudit.lean 2>&1 | tee "$logs/axioms.txt"
python3 scripts/check.py --axioms "$logs/axioms.txt"
lake comparator --paranoid "$@" 2>&1 | tee "$logs/comparator.txt"
python3 scripts/check.py --axioms "$logs/axioms.txt" --comparator "$logs/comparator.txt"
