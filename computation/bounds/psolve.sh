#!/bin/bash
# parallel BB: solve all depth-k canonical states in parallel (resumable), then assemble from the root with the memo preloaded.
# usage: psolve.sh "R 8 19" k jobs outprefix vmem_kb   (env such as FASCUT, BEAMDIRTY passed through)
args="$1"; k=$2; P=$3; out=$4; vm=${5:-1200000}
cd ~/mm33/M5
[ -f $out.states ] || ENUM=$k ./mm2 $args bb > $out.states
touch $out.vals
python3 - "$out" <<'PY'
import sys
out = sys.argv[1]
done = set(' '.join(l.split()[:-1]) for l in open(out + '.vals') if l.strip())
todo = [l.strip() for l in open(out + '.states') if l.strip() and l.strip() not in done]
open(out + '.todo', 'w').write('\n'.join(todo) + ('\n' if todo else ''))
print(len(todo), 'todo', file=sys.stderr)
PY
cat $out.todo | xargs -P $P -I{} sh -c "ulimit -v $vm; SUB='{}' ./mm2 $args bb" >> $out.vals
PRELOAD=$out.vals ./mm2 $args bb
