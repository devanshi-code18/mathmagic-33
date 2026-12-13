#!/bin/bash
# after queue3/queue4: frontier extensions
cd ~/mm33/M3
B=./bin/wsolve_lm_q3
W=/tmp/mm33_lm_work5
run() {
  K=$1; N=$2; SLO=$3; SHI=$4
  rm -rf $W/q
  /usr/bin/time -v $B $K $N 160 results $W/q $SLO $SHI 0 > logs/lm_K${K}_N${N}.out 2> logs/lm_K${K}_N${N}.err
  echo "K=$K N=$N exit=$? $(grep -h -E 'solved' logs/lm_K${K}_N${N}.err) $(grep -h 'Maximum resident' logs/lm_K${K}_N${N}.err)"
}
run 10 14 14 14
run 7 19 19 19
run 6 22 22 22
run 10 15 15 15
run 9 16 16 16
rm -rf $W/q
