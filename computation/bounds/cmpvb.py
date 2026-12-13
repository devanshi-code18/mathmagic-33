import re, sys
from fractions import Fraction as F
from vbound import vbR, vbW
from math import factorial
for line in open(sys.argv[1]):
    m = re.match(r'(R|W) K=(\d+) N=(\d+) mode=(\w+) param=(\d+).*num=(\d+) den=(\d+) states=(\d+)', line)
    if not m: continue
    o, K, N, mode, par, num, den, st = m.groups(); K, N = int(K), int(N)
    v = F(int(num), int(den)); b = vbR(K, N) if o == 'R' else vbW(K, N)
    triv = F(4**N, factorial(K) * 3**N)
    print(o, K, N, mode, par, v, '%.10g' % float(v), 'VB-TIGHT' if v == b else 'below VB by %.3g%%' % (100*float((b - v)/b)), 'TRIVIAL' if v == triv else '', 'states', st)
