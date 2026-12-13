#!/usr/bin/env bash
# Materialize the large local certificate inputs that are not tracked by Git.
set -euo pipefail
cd -- "$(dirname -- "$0")"
case ${1:-} in
  '') scope=all ;;
  --lb-only) scope=lb ;;
  *) echo "usage: $0 [--lb-only]" >&2; exit 2 ;;
esac

mkdir -p certs/split
split_ready() {
  [[ -s certs/split/g16.info ]] || return 1
  local i
  for ((i=0; i<40; ++i)); do
    [[ -s certs/split/g16.part$i.neg ]] || return 1
  done
}
if [[ -s certs/g13.neg ]]; then
  if [[ $scope == lb ]] ||
     { [[ -s certs/g14.pos && -s certs/g14.neg && -s certs/g15.pos && -s certs/g15.neg ]] && split_ready; }; then
    exit 0
  fi
fi

# Each invocation gets its own scratch space on the certificate filesystem. Move
# completed outputs into place only after the generator succeeds.
tmp=$(mktemp -d certs/.prepare.XXXXXXXX)
trap 'rm -rf -- "$tmp"' EXIT
"${CXX:-g++}" -O2 -std=c++17 -o "$tmp/gsearch" certs/t4src/gsearch.cpp
if [[ ! -s certs/g13.neg ]]; then
  "$tmp/gsearch" 13 26 -1 "$tmp/g13"
  mv -- "$tmp/g13.neg" certs/g13.neg
fi
[[ $scope == all ]] || exit 0
for k in 14 15; do
  if [[ ! -s certs/g$k.pos || ! -s certs/g$k.neg ]]; then
    "$tmp/gsearch" "$k" 25 -1 "$tmp/g$k"
    mv -- "$tmp/g$k.pos" "$tmp/g$k.neg" certs/
  fi
done
if ! split_ready; then
  "$tmp/gsearch" 16 25 44 "$tmp/g16"
  python3 tools/mksplit.py "$tmp/g16.neg" 40 "$tmp/g16-split" "$(< tools/g16_parts.txt)"
  for ((i=0; i<40; ++i)); do
    mv -- "$tmp/g16-split.part$i.neg" "certs/split/g16.part$i.neg"
  done
  mv -- "$tmp/g16-split.info" certs/split/g16.info
fi
sha256sum -c certs/SOURCE_P3.sha256 ||
  echo 'note: regenerated certificates differ from the recorded ones; the verified Lean checkers still decide whether they pass' >&2
