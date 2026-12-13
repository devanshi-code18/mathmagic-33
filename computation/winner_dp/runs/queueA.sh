#!/bin/bash
cd ~/mm33/M3
B=./bin/wsolve_lm
run() {
  K=$1; N=$2; T=$3; SLO=$4; SHI=$5
  W=/tmp/mm33_w_K${K}_N${N}; rm -rf $W
  /usr/bin/time -v $B $K $N $T results $W $SLO $SHI 0 > logs/lm_K${K}_N${N}.out 2> logs/lm_K${K}_N${N}.err
  echo "K=$K N=$N exit=$? $(grep -h -E 'solved' logs/lm_K${K}_N${N}.err) $(grep -h 'Maximum resident' logs/lm_K${K}_N${N}.err)"
  rm -rf $W
}
run 6 22 160 22 22; ./runs/save.sh K6N22
run 9 16 100 16 16 &
run 10 15 70 15 15 &
wait
./runs/save.sh K9N16-K10N15
