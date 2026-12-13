#!/bin/bash
# usage: runbb.sh jobsfile outfile parallelism timeout_s
cd ~/mm33/M5
cat "$1" | xargs -P "$3" -I{} sh -c "timeout $4 /usr/bin/time -f '  [%es %MKB] {}' ./mm {} 2>&1 | python3 frac.py >> $2; echo '  done: {}' >> $2"
