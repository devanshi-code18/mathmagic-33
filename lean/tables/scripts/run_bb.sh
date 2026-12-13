#!/usr/bin/env bash
# Build compact-checker table modules sequentially; log time and max RSS.
cd "$(dirname "$0")/.."
export PATH=$HOME/.elan/bin:$PATH
for n in "$@"; do
  start=$(date +%s)
  /usr/bin/time -v lake build "NoisyTournaments.P4.BB.$n" > "logs/bb_$n.log" 2>&1
  rc=$?
  end=$(date +%s)
  mem=$(grep "Maximum resident" "logs/bb_$n.log" | awk '{print $NF}')
  if [ $rc -eq 0 ]; then st=OK; else st=FAIL; fi
  echo "$n $st $((end-start))s maxrss_kb=$mem" | tee -a logs/bb_summary.txt
done
