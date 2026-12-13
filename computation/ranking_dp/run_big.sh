#!/bin/bash
cd "$(dirname "$0")"
TH=${TH:-48}
while read K N S; do
  [ -z "$K" ] && continue
  echo "=== K=$K Nmax=$N start $(date -u +%FT%TZ)"
  /usr/bin/time -v ./rsolve $K $N $TH results $S > logs/run_K${K}.out 2> logs/run_K${K}.err
  echo "=== K=$K exit $? end $(date -u +%FT%TZ)"
  tail -1 logs/run_K${K}.out
done <<LIST
6 19 16
7 16 16
LIST
