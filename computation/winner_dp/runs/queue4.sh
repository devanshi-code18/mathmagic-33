#!/bin/bash
# low-K extensions, single value slot (no strategies), niced below the K=9/K=10 runs
cd ~/mm33/M3
B=./bin/wsolve_lm_q4
W=/tmp/mm33_lm_work4
run() {
  K=$1; N=$2
  rm -rf $W/q
  /usr/bin/time -v nice -n 19 $B $K $N 96 results $W/q 1 0 > logs/lm_K${K}_N${N}.out 2> logs/lm_K${K}_N${N}.err
  echo "K=$K N=$N exit=$? $(grep -h -E 'solved' logs/lm_K${K}_N${N}.err) $(grep -h 'Maximum resident' logs/lm_K${K}_N${N}.err)"
}
run 3 61
run 3 62
run 4 60
run 4 61
run 5 33
run 5 34
rm -rf $W/q
