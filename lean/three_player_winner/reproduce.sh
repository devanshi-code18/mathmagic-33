#!/usr/bin/env bash
# Reproduce LP2: Lean 4.36.0 + Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (pinned in lean-toolchain / lake-manifest.json)
set -euo pipefail
cd "$(dirname "$0")"
command -v lake >/dev/null || { curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | bash -s -- -y --default-toolchain none; export PATH=$HOME/.elan/bin:$PATH; }
lake exe cache get
lake build MM33P2
axlog=$(mktemp)
trap 'rm -f -- "$axlog"' EXIT
lake env lean Axioms.lean | tee "$axlog"
diff -u axioms.txt "$axlog"
# optional: P2(e) for N = 37..62 (about 2 h 15 min, up to 16 GB per Lean process)
if [ "${WITH_EXT:-0}" = 1 ]; then
  lake build MM33P2.BreakAll62
  extlog=$(mktemp)
  lake env lean AxiomsExt.lean | tee "$extlog"
  diff -u axioms_ext.txt "$extlog"
  rm -f -- "$extlog"
fi
