#!/usr/bin/env bash
# Reproduce agent LB's Lean results. Needs elan with leanprover/lean4:v4.36.0, g++, and network
# access for the Mathlib cache (Mathlib v4.36.0, commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
set -euo pipefail
cd "$(dirname "$0")"
lake exe cache get
# K = 13 refutation certificate (1.6 GB, not committed): regenerate with T4's search (3 min, 3 GB)
if [ ! -f certs/g13.neg ]; then
  g++ -O2 -std=c++17 -o /tmp/gsearch certs/t4src/gsearch.cpp
  /tmp/gsearch 13 26 -1 /tmp/g13 && mv /tmp/g13.neg certs/g13.neg
  # any certificate accepted by the checker suffices; ours had sha256 e307c0fa...
fi
lake build                        # all proofs + certificate runs (native_decide); K=13 chunks ~25 min each
lake env lean MM33LB/Axioms.lean  # axiom report
lake build checkcert negstream    # standalone runners of the same verified checker functions
