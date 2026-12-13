#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
input=MM33LC/masks/K8.packed
if [[ ! -f $input ]]; then
  tmp=$(mktemp "${input}.XXXXXXXX")
  trap 'rm -f -- "$tmp"' EXIT
  zstd --quiet --decompress --stdout "$input.zst" > "$tmp"
  mv -- "$tmp" "$input"
fi
sha256sum -c MM33LC/masks/K8.sha256
