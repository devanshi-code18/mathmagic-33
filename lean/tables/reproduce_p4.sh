#!/usr/bin/env bash
# Rebuild the P4 results without rerunning the earlier table suite. Needs Lean
# v4.36.0 and Mathlib's cache. Run heavy native certificate targets sequentially.
set -euo pipefail
cd -- "$(dirname -- "$0")"
lake exe cache get
lake build NoisyKernel:shared P4Kernel:shared P4CKernel:shared P4BKernel:shared P4UKernel:shared P4PKernel:shared \
  P4HKernel:shared P4H2Kernel:shared P4C2Kernel:shared
# Read the audit imports rather than globbing obsolete directories or letting a
# failed build get hidden by a logging pipeline.
while read -r module; do
  printf '== %s\n' "$module"
  /usr/bin/time -f 'wall=%e s max_rss=%M KiB' lake build "$module"
done < <(awk '$1 == "import" {print $2}' scripts/AxiomsP4.lean)
axlog=$(mktemp)
trap 'rm -f -- "$axlog"' EXIT
lake env lean --load-dynlib=.lake/build/lib/libNoisyTournaments_NoisyKernel.so \
  --load-dynlib=.lake/build/lib/libNoisyTournaments_P4Kernel.so \
  --load-dynlib=.lake/build/lib/libNoisyTournaments_P4CKernel.so \
  --load-dynlib=.lake/build/lib/libNoisyTournaments_P4BKernel.so \
  --load-dynlib=.lake/build/lib/libNoisyTournaments_P4UKernel.so \
  --load-dynlib=.lake/build/lib/libNoisyTournaments_P4PKernel.so \
  --load-dynlib=.lake/build/lib/libNoisyTournaments_P4HKernel.so \
  --load-dynlib=.lake/build/lib/libNoisyTournaments_P4H2Kernel.so \
  --load-dynlib=.lake/build/lib/libNoisyTournaments_P4C2Kernel.so scripts/AxiomsP4.lean | tee "$axlog"
diff -u axioms_p4.txt "$axlog"
