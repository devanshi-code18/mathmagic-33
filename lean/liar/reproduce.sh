#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
if [[ -f MM33LC/masks/K8.packed.zst ]]; then
  if [[ ! -f MM33LC/masks/K8.packed ]]; then
    zstd --quiet --decompress --keep MM33LC/masks/K8.packed.zst
  fi
  sha256sum -c MM33LC/masks/K8.sha256
fi
lake build
lake env lean Axioms.lean
