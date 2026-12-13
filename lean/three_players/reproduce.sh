#!/usr/bin/env bash
# Reproduce: Lean 4.36.0 + Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (pinned in lean-toolchain / lake-manifest.json)
set -euo pipefail
command -v lake >/dev/null || { curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | bash -s -- -y --default-toolchain none; export PATH=$HOME/.elan/bin:$PATH; }
lake exe cache get
lake build
lake env lean Audit.lean
