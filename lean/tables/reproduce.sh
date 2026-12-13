#!/usr/bin/env bash
# Reproduce agent P1's results (Math Magic #33, phase 2, four or more players).
# Needs elan with Lean v4.36.0 and network (or a Mathlib cache) for `lake exe cache get`.
# LA's original reproduction script is reproduce_LA.sh.
# Memory (174-core node): UniformK5N17 16.2 GB / 4 min; LexK5A / LexK5B / UniformK5N15 ~9.3-9.8 GB / 1-2 min each;
# the other native modules <= 8.3 GB and < 1 min each. Build modules one at a time (a 32 GB container).
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
lake build NoisyKernel:shared NoisyKernelP1:shared NoisyKernelP1V:shared NoisyKernelP1T:shared
for m in NoisyTournaments.P1.GenP NoisyTournaments.P1.Lex NoisyTournaments.P1.LexChecker \
         NoisyTournaments.P1.Count \
         NoisyTournaments.Tables.Ext.R4_8_20 NoisyTournaments.P1.PDepK4 \
         NoisyTournaments.P1.LexK5A NoisyTournaments.P1.LexK5B NoisyTournaments.Tables.Ext.R5_15_16 \
         NoisyTournaments.P1.PDepK5 NoisyTournaments.P1.VChecker NoisyTournaments.P1.Uniform \
         NoisyTournaments.P1.UniformK4 NoisyTournaments.P1.UniformK5 NoisyTournaments.P1.MinMargin NoisyTournaments.P1.Locality \
         NoisyTournaments.P1.TCount NoisyTournaments.P1.TChecker NoisyTournaments.P1.UniformK4N19 \
         NoisyTournaments.P1.UniformK4N21 NoisyTournaments.P1.UniformK5N15 NoisyTournaments.P1.UniformK5N17 \
         NoisyTournaments.P1.LexK4N22 NoisyTournaments.P1.LexK4N23 NoisyTournaments.P1.LexK4N24 \
         NoisyTournaments.P1.LexK4N25 NoisyTournaments.P1.LexK4N26 NoisyTournaments.Tables.Ext.R4_21_26 \
         NoisyTournaments.P1.PDepK4Ext; do
  echo "== $m"; lake build "$m"
done
axlog=$(mktemp)
trap 'rm -f -- "$axlog"' EXIT
lake env lean scripts/P1Axioms.lean | tee "$axlog"
diff -u axioms.txt "$axlog"
bash reproduce_LA.sh
