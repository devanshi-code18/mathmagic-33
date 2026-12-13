#!/bin/bash
# args: U V N
L2CHECK=1 ./w3fast16 $1 $2 $3 2>&1 >/dev/null | python3 -c "
import sys, re
sys.path.insert(0, '.')
from w3 import canon
fam = {canon((k+1, 1-k, k)) for k in range(0, 400)}
summ = []; bad = 0; n = 0
for line in sys.stdin:
    if line.startswith('L2CHECK'): summ.append(line.strip()); continue
    m = re.match(r'r=(\d+) d=\((-?\d+),(-?\d+),(-?\d+)\)', line)
    if m:
        r = int(m.group(1)); d = tuple(int(m.group(i)) for i in (2,3,4)); n += 1
        if r != 3 or canon(d) not in fam: bad += 1; print('NONFAMILY', r, d)
print('$1/$2 N=$3', ' | '.join(summ), '| exceptions outside near-cycle family:', bad)
"
