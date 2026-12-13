#!/usr/bin/env bash
# Reproduce both phases in a clean clone of a repository or bundle.
set -euo pipefail
if [[ $# != 2 ]]; then
  printf 'usage: %s <git repository or bundle> <new checkout directory>\n' "$0" >&2
  exit 2
fi
source=$1; dest=$2
if [[ -e $dest ]]; then
  printf 'destination already exists: %s\n' "$dest" >&2
  exit 2
fi
git clone -- "$source" "$dest"
bash "$dest/lean/tables/reproduce.sh"
