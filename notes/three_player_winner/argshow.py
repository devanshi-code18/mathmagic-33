import sys, pickle
from pw import Alg
from pwio import parsepoly
from w3 import PN
R = int(sys.argv[1])
D = pickle.load(open(f'w3pw_R{R}.pkl','rb'))
def fmt(t):
    if t is None: return '.'
    a = Alg(parsepoly(t[0]), t[1]); return f"{float(a):.6g}" + (f"[{t[0]}]" if True else '')
for spec in sys.argv[2:]:
    d, r = spec.split(':'); d = tuple(int(v) for v in d.split(',')); r = int(r)
    arg = D['ARG'][(d, r)]
    print(d, r, ' | '.join(f"({fmt(lo)},{fmt(hi)}):{'/'.join(PN[e] for e in S)}" for lo, hi, S in arg))
