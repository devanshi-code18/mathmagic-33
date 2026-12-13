#!/usr/bin/env bash
# Mutation tests of the split checker on the K = 11 split certificate (expects: original accepted, all mutants rejected).
set -u
cd "$(dirname "$0")/.."
lake build splitcheck >/dev/null
S=certs/split; B=.lake/build/bin/splitcheck; M=$(mktemp -d)
run() { echo "== $1"; shift; "$B" "$@"; }
run "original (accept)" 11 25 3096 $S/g11.info $S/g11.part1.neg 1032 1032
run "wrong offset" 11 25 3096 $S/g11.info $S/g11.part1.neg 1031 1032
run "wrong length" 11 25 3096 $S/g11.info $S/g11.part1.neg 1032 1031
sed '1040s/,0,/,1,/' $S/g11.info > $M/i1; run "info poset bit changed (entry 1039)" 11 25 3096 $M/i1 $S/g11.part1.neg 1032 1032
awk 'NR==10 {$3=$3+1} {print}' $S/g11.part1.neg > $M/p1; run "part claim raised (entry 1041)" 11 25 3096 $S/g11.info $M/p1 1032 1032
python3 - "$S" "$M" <<'PY'
import sys
S, M = sys.argv[1], sys.argv[2]
info = open(f'{S}/g11.info').read().split('\n'); part = open(f'{S}/g11.part1.neg').read().split('\n')
w = info[1032].split(); w[0] = str(int(w[0]) - 1); info[1032] = ' '.join(w)
w = part[0].split(); w[2] = str(int(w[2]) - 1); part[0] = ' '.join(w)
open(f'{M}/i2', 'w').write('\n'.join(info)); open(f'{M}/p2', 'w').write('\n'.join(part))
PY
run "claim lowered consistently in info and part (entry 1032)" 11 25 3096 $M/i2 $M/p2 1032 1032
awk 'NR==1 {$1=24} {print}' $S/g11.info > $M/i3; awk 'NR==1 {$3=24} {print}' $S/g11.part0.neg > $M/p3
run "root claim lowered to g(11) < 24 (false)" 11 24 3096 $M/i3 $M/p3 0 1032
