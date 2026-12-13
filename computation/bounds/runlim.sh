#!/bin/bash
# usage: runlim.sh jobsfile outfile parallelism timeout_s vmem_kb
cd ~/mm33/M5
cat "$1" | xargs -P "$3" -I{} sh -c "ulimit -v $5; timeout $4 /usr/bin/time -f '  [%es %MKB] {}' ./mm {} 2>&1 | python3 frac.py >> $2; echo '  done: {}' >> $2"
