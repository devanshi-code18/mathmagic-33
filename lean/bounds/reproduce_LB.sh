#!/usr/bin/env bash
# Reproduce the LB-only subset without requiring the P3 certificate inputs.
set -euo pipefail
cd -- "$(dirname -- "$0")"
lake exe cache get
bash prepare.sh --lb-only
for r in {0..5}; do lake build "MM33LB.GCert.Data.G13NegChunk$r"; done
lake build MM33LB
axlog=$(mktemp)
trap 'rm -f -- "$axlog"' EXIT
lake env lean MM33LB/Axioms.lean | tee "$axlog"
diff -u AXIOMS_LB.txt "$axlog"
lake build checkcert negstream
