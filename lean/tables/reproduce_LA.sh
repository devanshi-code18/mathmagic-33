#!/usr/bin/env bash
# Reproduce agent LA's results. Needs elan with Lean v4.36.0 and network (or a Mathlib cache) for `lake exe cache get`.
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
# Library: model, Bellman/DP theorems, VB, checker, last-game lemma, fast evaluators (kernel proofs)
lake build
# Tables (native_decide = compiled evaluation): every module under NoisyTournaments/Tables
for f in NoisyTournaments/Tables/*.lean; do
  m=$(echo "${f%.lean}" | tr / .)
  echo "== $m"; lake build "$m"
done
# Axioms of every exported theorem
lake env lean --load-dynlib=.lake/build/lib/libNoisyTournaments_NoisyKernel.so scripts/Axioms.lean
