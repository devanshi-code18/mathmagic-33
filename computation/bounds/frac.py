import sys, re
from fractions import Fraction
for line in sys.stdin:
    m = re.search(r'num=(\d+) den=(\d+)', line)
    if m:
        f = Fraction(int(m.group(1)), int(m.group(2)))
        print(line.strip(), '=>', f, '=', float(f))
    else: print(line.strip())
