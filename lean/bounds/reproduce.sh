#!/usr/bin/env bash
# Reproduce the P3 poset results and the LB results they build on.
set -euo pipefail
cd -- "$(dirname -- "$0")"
case ${1:-} in
  '') scope=all ;;
  --core-only) scope=core ;;
  *) echo "usage: $0 [--core-only]" >&2; exit 2 ;;
esac
JOBS=${JOBS:-4}
if [[ ! $JOBS =~ ^[1-9][0-9]*$ ]]; then
  printf 'JOBS must be a positive integer\n' >&2
  exit 2
fi
lake exe cache get
if [[ $scope == core ]]; then
  lake build LBCore P3Core MM33P3.Poset.Bounds MM33P3.Poset.OsumCard MM33P3.GCert.Split MM33P3.Data.G11SNeg
  axlog=$(mktemp)
  trap 'rm -f -- "$axlog"' EXIT
  lake env lean MM33P3/PosetAxioms.lean | tee "$axlog"
  python3 tools/compare_axioms.py --core-only axioms.txt "$axlog"
  exit 0
fi
bash prepare.sh
# Build heavy certificate files explicitly in bounded batches before requesting
# the aggregate target; plain `lake build` can load all checks at once.
lake build LBCore P3Core MM33P3.Poset.Bounds MM33P3.Poset.OsumCard MM33P3.GCert.Split MM33P3.Data.G11SNeg \
  MM33P3.Data.G14Pos MM33P3.Data.G15Pos MM33LB.GCert.Data.G13Pos MM33P3.Data.G14NegData \
  MM33P3.Data.G15NegData MM33LB.GCert.Data.G13NegData MM33P3.Data.G16S.Info
heavy=()
for j in {0..39}; do heavy+=("MM33P3.Data.G16S.Part$j"); done
for r in {0..7}; do heavy+=("MM33P3.Data.G14NegChunk$r"); done
for r in {0..3}; do heavy+=("MM33P3.Data.G15NegChunk$r"); done
for r in {0..5}; do heavy+=("MM33LB.GCert.Data.G13NegChunk$r"); done
for ((i=0; i<${#heavy[@]}; i+=JOBS)); do
  lake build "${heavy[@]:i:JOBS}"
done
lake build
p3log=$(mktemp)
lblog=$(mktemp)
trap 'rm -f -- "$p3log" "$lblog"' EXIT
lake env lean MM33P3/Axioms.lean | tee "$p3log"
# Compare the recorded P3 entries without dropping the additional diagnostics
# for the split g(16) certificate and its consequences.
python3 tools/compare_axioms.py axioms.txt "$p3log"
lake env lean MM33LB/Axioms.lean | tee "$lblog"
diff -u AXIOMS_LB.txt "$lblog"
