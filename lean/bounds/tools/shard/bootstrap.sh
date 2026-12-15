#!/usr/bin/env bash
# Per-box bootstrap for the g(17) run: Lean 4.36.0 (elan), this repository at REF, the Mathlib cache.
# Usage: bash bootstrap.sh [REF] [BUNDLE]
#   REF     branch or commit to check out (default: main)
#   BUNDLE  optional git bundle file to fetch the branch REF from (when REF is not on the remote yet)
# Needs curl, git, tar with zstd, and network access to github.com and the Mathlib cache. REPO overrides the remote.
set -euo pipefail
REF=${1:-main}; BUNDLE=${2:-}
REPO=${REPO:-https://github.com/devanshi-code18/mathmagic-33}
[ -z "$BUNDLE" ] || BUNDLE=$(cd "$(dirname "$BUNDLE")" && pwd)/$(basename "$BUNDLE")
cat > ~/env.sh <<'EOF'
export PATH=$HOME/.elan/bin:$PATH
EOF
source ~/env.sh
mkdir -p ~/toolchains && cd ~/toolchains
[ -x ~/.elan/bin/elan ] || { curl -sSL --retry 8 --retry-delay 5 -o elan.tar.gz https://github.com/leanprover/elan/releases/download/v4.1.2/elan-x86_64-unknown-linux-gnu.tar.gz && tar xzf elan.tar.gz && ./elan-init -y --default-toolchain none > /dev/null 2>&1; }
[ -d lean-4.36.0-linux ] || { curl -sSL --retry 8 --retry-delay 5 -o lean.tar.zst https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst && tar --zstd -xf lean.tar.zst && rm -f lean.tar.zst; }
~/.elan/bin/elan toolchain link leanprover/lean4:v4.36.0 ~/toolchains/lean-4.36.0-linux > /dev/null 2>&1 || true
~/.elan/bin/elan default leanprover/lean4:v4.36.0 > /dev/null 2>&1
cd ~ && for i in 1 2 3 4 5; do [ -d mm33 ] && break; git clone -q "$REPO" mm33 || { rm -rf mm33; sleep 10; }; done
cd ~/mm33
if [ -n "$BUNDLE" ]; then git fetch -q "$BUNDLE" "$REF" && git checkout -q -B "$REF" FETCH_HEAD; else git checkout -q "$REF"; fi
cd ~/mm33/lean/bounds && for i in 1 2 3 4 5; do lake exe cache get > /dev/null 2>&1 && break; sleep 15; done
echo "bootstrap ok $(git -C ~/mm33 rev-parse --short HEAD)"
