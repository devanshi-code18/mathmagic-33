#!/usr/bin/env bash
# Reproduce agent P1's results (Math Magic #33, phase 2, four or more players).
# Needs elan with Lean v4.36.0 and network (or a Mathlib cache) for `lake exe cache get`.
# LA's original reproduction script is reproduce_LA.sh.
# Memory: LexK5A / LexK5B each ~9.3 GB RSS, ~2 min; PDepK4 ~20 s; everything else < 4 GB.
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
lake build NoisyKernel:shared NoisyKernelP1:shared NoisyKernelP1V:shared
for m in NoisyTournaments.P1.GenP NoisyTournaments.P1.Lex NoisyTournaments.P1.LexChecker \
         NoisyTournaments.P1.Count \
         NoisyTournaments.Tables.Ext.R4_8_20 NoisyTournaments.P1.PDepK4 \
         NoisyTournaments.P1.LexK5A NoisyTournaments.P1.LexK5B NoisyTournaments.Tables.Ext.R5_15_16 \
         NoisyTournaments.P1.PDepK5 NoisyTournaments.P1.VChecker NoisyTournaments.P1.Uniform \
         NoisyTournaments.P1.UniformK4 NoisyTournaments.P1.UniformK5 NoisyTournaments.P1.MinMargin NoisyTournaments.P1.Locality; do
  echo "== $m"; lake build "$m"
done
lake env lean scripts/P1Axioms.lean > axioms.txt
cat axioms.txt
