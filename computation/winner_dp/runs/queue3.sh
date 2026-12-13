#!/bin/bash
# K=10 and K=9 (coordinator priority), run concurrently with queue2
cd ~/mm33/M3
B=./bin/wsolve_lm_q2
W=/tmp/mm33_lm_work3
run() {
  K=$1; N=$2; SLO=$3; SHI=$4; ST2=${5:-0}
  rm -rf $W/q
  /usr/bin/time -v $B $K $N 96 results $W/q $SLO $SHI $ST2 > logs/lm_K${K}_N${N}.out 2> logs/lm_K${K}_N${N}.err
  echo "K=$K N=$N exit=$? $(grep -h -E 'solved' logs/lm_K${K}_N${N}.err) $(grep -h 'Maximum resident' logs/lm_K${K}_N${N}.err)"
}
run 10 12 1 12
run 10 13 1 13
run 9 14 1 14
run 9 15 1 15
rm -rf $W/q
