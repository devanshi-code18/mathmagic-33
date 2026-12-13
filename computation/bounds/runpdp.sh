#!/bin/bash
# sequential pdp runs; usage runpdp.sh jobs out
cd ~/mm33/M5
while read -r line; do
  [ -z "$line" ] && continue
  log=res/pdp_$(echo $line | tr ' /' '__').log
  ( /usr/bin/time -f "  [%es %MKB] pdp $line" ./pdp $line ) 2>"$log" | python3 frac.py >> "$2"
  grep "\[" "$log" >> "$2"
done < "$1"
