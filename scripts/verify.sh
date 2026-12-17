#!/usr/bin/env bash
# Full verification: build, check the theorem statements and axioms, and replay the proofs in the kernel.
# Run from anywhere:  scripts/verify.sh [--skip-cache-download]
set -euo pipefail
cd "$(dirname "$0")/.."

if (( $# > 1 )) || [[ $# == 1 && "${1:-}" != --skip-cache-download ]]; then
  echo "Usage: scripts/verify.sh [--skip-cache-download]" >&2
  exit 2
fi

step() { echo; echo "== $*"; }

step "1/4 no sorry, new axioms or native_decide in the sources"
PAT='\bsorry\b|^[[:space:]]*admit\b|^[[:space:]]*((private|protected|noncomputable)[[:space:]]+)*axiom[[:space:]]|native_decide|implemented_by|@\[extern|ofReduceBool|ofReduceNat|^[[:space:]]*set_option[[:space:]]+debug'
if grep -rnE --include='*.lean' "$PAT" TransportConeEndpoint TransportConeEndpoint.lean; then
  echo "FAIL: forbidden construct"; exit 1
else
  status=$?
  if (( status != 1 )); then exit "$status"; fi
fi
echo "none found"

step "2/4 build all modules"
if (( $# == 0 )); then
  lake exe cache get
fi
lake build

step "3/4 theorem statements and axioms"
lake env lean scripts/CheckTheorems.lean

step "4/4 kernel replay from an empty environment"
lake env lean scripts/KernelReplay.lean

echo
echo "VERIFICATION PASSED"
