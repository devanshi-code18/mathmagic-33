#!/usr/bin/env bash
# Reproduce agent P4's results on top of LA's project. Needs elan with Lean v4.36.0 and the Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
lake build                                    # LA's library (kernel proofs)
lake build NoisyTournaments.P4.VBStrat NoisyTournaments.P4.CChecker
for f in NoisyTournaments/Tables/Ext/R3_1*.lean NoisyTournaments/P4/VB/*.lean NoisyTournaments/P4/CTab/*.lean; do
  m=$(echo "${f%.lean}" | tr / .); echo "== $m"; /usr/bin/time -v lake build "$m" 2>&1 | grep -E "error|Maximum resident|Elapsed" || true
done
lake env lean --load-dynlib=.lake/build/lib/libNoisyTournaments_NoisyKernel.so \
  --load-dynlib=.lake/build/lib/libNoisyTournaments_P4Kernel.so \
  --load-dynlib=.lake/build/lib/libNoisyTournaments_P4CKernel.so scripts/AxiomsP4.lean > axioms_p4.txt
