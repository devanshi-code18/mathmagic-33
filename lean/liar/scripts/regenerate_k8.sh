#!/usr/bin/env bash
# Regenerate the large expanded certificate, independently of the Lean build.
set -euo pipefail
usage='usage: scripts/regenerate_k8.sh /path/to/T3/certificates/K8_fast.json'
[[ $# == 1 ]] || { echo "$usage" >&2; exit 2; }
source=$(realpath -- "$1")
cd -- "$(dirname -- "$0")/.."
printf '%s  %s\n' 2ab6a3d2f9f242ddca71add5be55c178ae0074c7617ceca59a77e7bd042a00a1 "$source" | sha256sum -c
bin=$(mktemp)
trap 'rm -f -- "$bin"' EXIT
"${CXX:-c++}" -std=c++17 -O3 scripts/gen_mask_large.cpp -o "$bin"
"$bin" 8 16 "$source" MM33LC/masks/K8.packed
sha256sum -c MM33LC/masks/K8.sha256
