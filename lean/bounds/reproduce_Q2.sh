#!/usr/bin/env bash
# Reproduce Q2's kernel results; use --full to additionally check the g(16) certificate.
set -euo pipefail
cd -- "$(dirname -- "$0")"
case ${1:-} in
  '') audit=Q2/CoreAxioms.lean ;;
  --full) audit=Q2/Axioms.lean ;;
  *) printf 'usage: %s [--full]\n' "$0" >&2; exit 2 ;;
esac
jobs=${JOBS:-4}
[[ $jobs =~ ^[1-9][0-9]*$ ]] || { echo 'JOBS must be a positive integer' >&2; exit 2; }
if [[ $audit == Q2/Axioms.lean ]]; then
  dir=certs/q2/g16h
  for f in "$dir/info.txt" "$dir"/part{0..23}.pos; do
    [[ -s $f ]] || { printf 'Missing %s; see THEOREMS_Q2.md for certificate setup.\n' "$f" >&2; exit 2; }
  done
fi
lake exe cache get
lake build Q2
if [[ $audit == Q2/Axioms.lean ]]; then
  targets=()
  for i in {0..23}; do targets+=("Q2.Data.g16h.Part$i"); done
  for ((i=0; i<${#targets[@]}; i+=jobs)); do lake build "${targets[@]:i:jobs}"; done
  lake build Q2.Data.g16h.Main
fi
axlog=$(mktemp)
trap 'rm -f -- "$axlog"' EXIT
lake env lean "$audit" | tee "$axlog"
if [[ $audit == Q2/Axioms.lean ]]; then
  diff -u axioms_Q2.txt "$axlog"
else
  diff -u <(awk '/^\047NoisyTournament\.LB\.GCert\.g16h_ge\047 / {exit} {print}' axioms_Q2.txt) "$axlog"
fi
