#!/bin/bash
# export optimal trees for Friedman entries and verify each with the independent evaluator
# usage: ./export_all.sh PROCS "OBJ K N" ...
PROCS=$1; shift
for spec in "$@"; do
  set -- $spec
  f=strategies/M2_$1_K$2_N$3.json
  [ -s $f ] || python3 fexport.py $1 $2 $3 $f --letters --procs $PROCS > /dev/null
  python3 evaluate.py $f >> out/evaluations.jsonl
done
