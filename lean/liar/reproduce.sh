#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
lake exe cache get
bash prepare.sh
lake build
axlog=$(mktemp)
trap 'rm -f -- "$axlog"' EXIT
lake env lean Axioms.lean | tee "$axlog"
diff -u AXIOMS.txt "$axlog"
