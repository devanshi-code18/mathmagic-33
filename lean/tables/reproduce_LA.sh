#!/usr/bin/env bash
# Reproduce the foundational theorems, tables and explicit strategies.
set -euo pipefail
cd -- "$(dirname -- "$0")"
lake exe cache get
lake build
lake build NoisyKernel:shared
# The audit's imports are the complete list (including the extended tables and
# explicit strategies). Build them one by one to bound peak memory.
while read -r module; do
  printf '== %s\n' "$module"
  lake build "$module"
done < <(awk '$1 == "import" { print $2 }' scripts/Axioms.lean)
axlog=$(mktemp)
trap 'rm -f -- "$axlog"' EXIT
lake env lean --load-dynlib=.lake/build/lib/libNoisyTournaments_NoisyKernel.so scripts/Axioms.lean | tee "$axlog"
diff -u axioms_LA.txt "$axlog"
