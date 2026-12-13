# export the exact optimal-game atlas: every canonical state d with M + r <= R, r >= 1:
#   d r : (lo,hi):games | ...   breakpoints as [minpoly]#rootindex~decimal; "." = 1 (left end) or infinity (right end)
import sys
from pwio import load, alg
from w3 import PN
R = int(sys.argv[1]); D = load(R)
def fmt(t):
    if t is None: return '.'
    a = alg(t); return f"[{t[0]}]#{t[1]}~{float(a):.10g}"
with open(f'atlas_R{R}.txt', 'w') as f:
    f.write(f"# K=3 W optimal games for every canonical state d=(dAB,dAC,dBC) with M+r<={R}, x = p/q. Games: AB, AC, BC.\n")
    f.write("# Each interval is open; at a breakpoint the optimal set contains the union of the two neighbouring sets (continuity).\n")
    for (d, r) in sorted(D['ARG'], key=lambda k: (k[1], sum(map(abs, k[0])), k[0])):
        if r == 0: continue
        arg = D['ARG'][(d, r)]
        f.write(f"{d[0]},{d[1]},{d[2]} r={r}: " + ' | '.join(f"({fmt(lo)},{fmt(hi)}):{'/'.join(PN[e] for e in S)}" for lo, hi, S in arg) + '\n')
print('written')
