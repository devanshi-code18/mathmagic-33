#!/bin/bash
for n in 100 150 200; do ./w3hex 2 1 $n; done > hexcheck_2_1.txt
for n in 100 150 200; do a=$(grep "^$n " hexcheck_2_1.txt | cut -d' ' -f2); b=$(grep "^$n " fast_2_1_300.txt | cut -d' ' -f2); [ "$a" = "$b" ] && echo "N=$n equal" || echo "N=$n DIFFER"; done
