#!/bin/bash
# usage: runjobs.sh jobsfile outfile parallelism ; each job line = args to ./mm
cd ~/mm33/M5
cat "$1" | xargs -P "$3" -I{} sh -c '/usr/bin/time -f "  [%es %MKB] {}" ./mm {} 2>&1' | python3 frac.py >> "$2"
