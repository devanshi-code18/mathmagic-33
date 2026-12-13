#!/bin/bash
# sequential extension runs with the low-memory solver (F3 route)
cd ~/mm33/M3
B=./bin/wsolve_lm_q
W=/tmp/mm33_lm_work
run() {
  K=$1; N=$2; SLO=$3; SHI=$4; ST2=${5:-0}
  rm -rf $W/q
  /usr/bin/time -v $B $K $N 160 results $W/q $SLO $SHI $ST2 > logs/lm_K${K}_N${N}.out 2> logs/lm_K${K}_N${N}.err
  echo "K=$K N=$N exit=$? $(grep -h -E 'solved' logs/lm_K${K}_N${N}.err) $(grep -h 'Maximum resident' logs/lm_K${K}_N${N}.err)"
}
run 8 15 15 15
run 7 16 16 16
run 7 17 17 17
run 7 18 18 18
run 6 18 18 18
run 6 19 19 19
run 6 20 20 20
run 6 21 21 21
run 5 32 24 26
run 5 33 23 25
run 4 60 1 0
run 4 61 1 0
run 3 61 1 0
run 3 62 1 0
rm -rf $W/q
