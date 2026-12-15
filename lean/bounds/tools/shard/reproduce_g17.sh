#!/usr/bin/env bash
# Reproduce NoisyTournament.LB.G17.g17_eq : gNR 17 = 47 (G17_RUN.md, section Reproduction).
# Run on a box prepared with tools/shard/bootstrap.sh.
#   tools/shard/reproduce_g17.sh assemble     (b) assembly only: rebuild g17_eq from the 66 public-olean archives
#                                             named with their sha256 in certs/g17sh/pub_archives.sha256 (~15 min)
#   tools/shard/reproduce_g17.sh worker A B   (a) full regeneration, one box's share: regenerate and check shard
#                                             modules M<A> .. M<B-1> (all 3,045 modules: ~1,500 core-hours)
# Hooks defined by the reader (G17_RUN.md): `fetch_archive <file>` (assemble) and `publish_archive <file>` (worker).
set -euo pipefail
cd "$(dirname "$0")/../.."
ROOT=$(pwd)
source ~/env.sh
MODE=${1:-assemble}
if [ "$MODE" = worker ]; then OUT=/tmp/g17shpub_$2_$3 tools/shard/worker.sh "$2" "$3" 12; exit; fi
(cd tools/shard && g++ -O2 -std=c++17 -o gshard gshard.cpp && xz -dc ../../certs/g17sh/plan.json.xz > /tmp/plan17.json \
  && python3 genshardm.py 17 48 /tmp/plan17.json ../.. g17sh --xgroups 100 > /tmp/g17_gen.log)
g++ -O2 -std=c++17 -o /tmp/gsearch certs/t4src/gsearch.cpp && /tmp/gsearch 15 25 -1 /tmp/g15 > /dev/null && mv /tmp/g15.pos certs/
lake build G17M.Data.G17Lower G17M.Data.G17sh.T $(for h in $(seq 0 30); do echo G17M.Data.G17sh.X$h; done)
BL=$ROOT/.lake/build/lib/lean/G17M/Data/G17sh
mkdir -p /tmp/g17pub && cd /tmp/g17pub
while read -r sha f; do
  [ -s "$f" ] && echo "$sha  $f" | sha256sum -c --quiet - 2> /dev/null || { rm -f "$f"; fetch_archive "$f"; }
  echo "$sha  $f" | sha256sum -c --quiet -
  rm -rf "x_$f" && mkdir "x_$f" && tar xzf "$f" -C "x_$f"
  cp "x_$f"/M*.olean "x_$f"/M*.olean.server "x_$f"/M*.ilean "$BL/"
done < "$ROOT/certs/g17sh/pub_archives.sha256"
cd "$ROOT"
n=$(ls "$BL" | grep -cE '^M[0-9]+\.olean$'); [ "$n" = 3045 ] || { echo "only $n of 3045 shard modules"; exit 1; }
python3 tools/shard/assemble.py g17sh 3045 final NoisyTournament.LB.G17.g17_eq     # never `lake build` Main/Final here
L=.lake/build/ir/G17M/Data/G17sh/AxFinal.assemble.log
xz -dc certs/g17sh/axioms_final.txt.xz | cmp - "$L" && echo "g17_eq: axioms identical to certs/g17sh/axioms_final.txt.xz"
