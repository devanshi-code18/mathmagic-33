#!/usr/bin/env bash
# Worker for the sharded g(17) run: check shard modules M<A> .. M<B-1> on this box, J at a time, keep only their
# public build outputs (olean, olean.server, ilean), pack them into one archive, and delete each module's
# certificate data and private build outputs as soon as it is checked.
#   tools/shard/worker.sh A B [J]          (from anywhere; run tools/shard/bootstrap.sh first)
# Env (defaults = the g(17) run): NAME=g17sh K=17 T=48 PLAN=/tmp/plan17.json XG=100 GENOPTS="" W=24 BS=4 UPLOAD=1
# Steps: regenerate the deterministic sources (genshardm.py), build the top table T, the index modules X<h> and
# the import templates D<h> with lake; then, largest module first, a dumper writes each module's shard
# certificates (C, W threads, at most J modules ahead) and J builders run `lean --setup` directly with D<h>'s
# setup file (no lake process per module).
# Output: $OUT/M<g>.{olean,olean.server,ilean}, $OUT/logs/{summary.txt,M<g>.log}, $OUT.tgz and the line
# "ARCHIVE <name> <sha256>"; with UPLOAD=1 the tgz is passed to the reader-defined hook `publish_archive <file>`
# (G17_RUN.md). Modules that fail are listed on the line "FAILED <g> ..." (rerun them).
set -uo pipefail
cd "$(dirname "$0")/../.."
A=$1; B=$2; J=${3:-12}
NAME=${NAME:-g17sh}; K=${K:-17}; T=${T:-48}; XG=${XG:-100}; GENOPTS="${GENOPTS:-} --xgroups $XG"
PLAN=${PLAN:-/tmp/plan17.json}; W=${W:-24}; UPLOAD=${UPLOAD:-1}; BS=${BS:-4}
Name="$(echo "${NAME:0:1}" | tr a-z A-Z)${NAME:1}"
OUT=${OUT:-/tmp/${NAME}pub_${A}_${B}}
D=G17M/Data/$Name; BL=.lake/build/lib/lean/$D; IR=.lake/build/ir/$D
mkdir -p "$OUT/logs"
source ~/env.sh
set -e
(cd tools/shard && g++ -O2 -std=c++17 -o gshard gshard.cpp)
[ -s "$PLAN" ] || xz -dc certs/g17sh/plan.json.xz > "$PLAN"
(cd tools/shard && python3 genshardm.py "$K" "$T" "$PLAN" ../.. "$NAME" $GENOPTS > "$OUT/logs/gen.log")
HS=$(python3 -c "print(' '.join(sorted({str(g // $XG) for g in range($A, $B)}, key=int)))")
lake build "G17M.Data.$Name.T" $(for h in $HS; do echo "G17M.Data.$Name.X$h G17M.Data.$Name.D$h"; done) > "$OUT/logs/deps.log" 2>&1
LP=$(lake env printenv LEAN_PATH)
t0=$(date +%s)
set +e
ORDER=$(python3 -c "
import json; e = json.load(open('certs/$NAME/modules.json'))['entries']
print(' '.join(str(g) for g in sorted(range($A, $B), key=lambda g: -e[g])))")
# dumper: dump the shard data of the modules in ORDER in batches of BS, at most J modules dumped but not yet
# started (bounds the data on disk to ~2J modules, ~13 GB)
READY="$OUT/ready"; mkdir -p "$READY"
(
  set -- $ORDER
  while [ $# -gt 0 ]; do
    batch=""; for _ in $(seq 1 "$BS"); do [ $# -gt 0 ] && { batch="$batch,$1"; shift; }; done
    while [ $(( $(ls "$READY" | wc -l) + BS )) -gt "$J" ]; do sleep 5; done
    s=$(date +%s)
    (cd tools/shard && W=$W python3 genshardm.py "$K" "$T" "$PLAN" ../.. "$NAME" $GENOPTS --dump --modules "${batch#,}") >> "$OUT/logs/dump.log" 2>&1 \
      || echo "dump FAILED${batch}" >> "$OUT/logs/summary.txt"
    echo "dump${batch} $(( $(date +%s) - s ))s" >> "$OUT/logs/dump_times.txt"
    for g in ${batch//,/ }; do touch "$READY/M$g"; done
  done
) &
build_one() {
  g=$1; h=$((g / XG))
  while [ ! -e "$READY/M$g" ]; do sleep 3; done
  rm -f "$READY/M$g"
  python3 -c "
import json; d = json.load(open('$IR/D$h.setup.json')); d['name'] = 'G17M.Data.$Name.M$g'
json.dump(d, open('$IR/M$g.setup.json', 'w'))"
  s=$(date +%s)
  if LEAN_PATH=$LP /usr/bin/time -v lean --setup "$IR/M$g.setup.json" "$D/M$g.lean" -o "$BL/M$g.olean" -i "$BL/M$g.ilean" \
       > "$OUT/logs/M$g.log" 2>&1 && [ -s "$BL/M$g.olean" ] && [ -s "$BL/M$g.olean.server" ]; then
    cp "$BL/M$g.olean" "$BL/M$g.olean.server" "$BL/M$g.ilean" "$OUT/"
    echo "M$g ok $(( $(date +%s) - s ))s $(grep 'Maximum resident' "$OUT/logs/M$g.log" | awk '{print $NF}')KB" >> "$OUT/logs/summary.txt"
  else
    echo "M$g FAILED $(( $(date +%s) - s ))s" >> "$OUT/logs/summary.txt"
  fi
  python3 -c "
import json, os; d = json.load(open('certs/$NAME/modules.json'))
for k in d['modules'][$g]:
    for e in ('info', 'neg'):
        f = 'certs/$NAME/s%d.%s' % (k, e)
        if os.path.exists(f): os.remove(f)"
  rm -f "$BL/M$g.olean.private" "$BL/M$g.ir" "$BL/M$g.ir.sig"
}
export -f build_one
export OUT BL IR D Name NAME LP XG READY
echo $ORDER | tr ' ' '\n' | xargs -P "$J" -I{} bash -c 'build_one {}'
wait
OK=$(grep -c " ok " "$OUT/logs/summary.txt")
FAILED=$(grep " FAILED" "$OUT/logs/summary.txt" | awk '{print substr($1, 2)}' | tr '\n' ' ')
echo "modules $A..$((B - 1)): $OK ok; total $(( $(date +%s) - t0 ))s"
[ -n "$FAILED" ] && echo "FAILED $FAILED"
tar czf "$OUT.tgz" -C "$OUT" .
echo "ARCHIVE $(basename "$OUT.tgz") $(sha256sum "$OUT.tgz" | cut -d' ' -f1)"
if [ "$UPLOAD" = 1 ]; then publish_archive "$OUT.tgz"; fi
