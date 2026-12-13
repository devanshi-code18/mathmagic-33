#!/usr/bin/env bash
# Builds only the Q1 module and its dependencies (no K8 certificate needed).
set -euo pipefail
cd -- "$(dirname -- "$0")"
lake exe cache get
lake build MM33LC.General
lake env lean AxGeneral.lean
