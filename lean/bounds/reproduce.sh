#!/usr/bin/env bash
# Reproduce agent P3's Lean results (and LB's, which this repo extends).
# Needs elan with leanprover/lean4:v4.36.0, g++, python3, ~16 GB free disk, network for the Mathlib cache
# (Mathlib v4.36.0, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
# Memory: each heavy certificate module peaks at 2-4.5 GB; JOBS of them run at once (default 8, ~25 GB).
set -euo pipefail
cd "$(dirname "$0")"
JOBS=${JOBS:-8}
lake exe cache get
# 1. Certificates (not committed): regenerate with T4's search (any certificate the checker accepts suffices).
g++ -O2 -std=c++17 -o /tmp/gsearch certs/t4src/gsearch.cpp
[ -f certs/g13.neg ] || { /tmp/gsearch 13 26 -1 /tmp/g13 && mv /tmp/g13.neg certs/g13.neg; }      # 3 min, sha256 e307c0fa...
[ -f certs/g14.neg ] || { /tmp/gsearch 14 25 -1 /tmp/g14 && mv /tmp/g14.pos /tmp/g14.neg certs/; } # 2 min, 695fa430... / 8daeada2...
[ -f certs/g15.neg ] || { /tmp/gsearch 15 25 -1 /tmp/g15 && mv /tmp/g15.pos /tmp/g15.neg certs/; } # 3 min, 83c1dfda... / e9ad26e3...
if [ ! -f certs/split/g16.info ]; then                                                          # 11 min, 5.5 GB
  /tmp/gsearch 16 25 44 /tmp/g16                                                                 # g16.neg sha256 1369ac77...
  python3 tools/mksplit.py /tmp/g16.neg 40 certs/split/g16 "$(cat tools/g16_parts.txt)"
  rm -f /tmp/g16.neg
fi
sha256sum -c certs/SOURCE_P3.sha256 || echo "note: regenerated certificates differ from the recorded ones (still fine if the checks pass)"
# 2. Light modules first, then the certificate checks in batches of $JOBS (one native_decide each).
lake build LBCore P3Core MM33P3.Poset.Bounds MM33P3.Poset.OsumCard MM33P3.GCert.Split MM33P3.Data.G11SNeg \
  MM33P3.Data.G14Pos MM33P3.Data.G15Pos MM33LB.GCert.Data.G13Pos MM33P3.Data.G14NegData \
  MM33P3.Data.G15NegData MM33LB.GCert.Data.G13NegData MM33P3.Data.G16S.Info
heavy=()
for j in $(seq 0 39); do heavy+=("MM33P3.Data.G16S.Part$j"); done
for r in $(seq 0 7); do heavy+=("MM33P3.Data.G14NegChunk$r"); done
for r in $(seq 0 3); do heavy+=("MM33P3.Data.G15NegChunk$r"); done
for r in $(seq 0 5); do heavy+=("MM33LB.GCert.Data.G13NegChunk$r"); done
for ((i = 0; i < ${#heavy[@]}; i += JOBS)); do
  lake build "${heavy[@]:i:JOBS}"     # g16 parts ~30-40 min CPU each; g14 chunks ~15 min; g13 ~20 min
done
lake build                            # everything else (LB's modules, MM33P3.GValues)
lake env lean MM33P3/Axioms.lean      # axiom report (axioms.txt)
lake env lean MM33LB/Axioms.lean      # LB's axiom report
