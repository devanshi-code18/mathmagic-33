# check P_W(3,N+1) > P_W(3,N) for all p in (1/2,1), N <= R-1: G = F(0,N+1) - (1+x) F(0,N) > 0 on (1,inf)
import sys
from pwio import load, toPW
from pw import PW, pw_add, roots_in, rational_between, peval
R = int(sys.argv[1]); D = load(R)
neg = lambda f: PW(list(f.bps), [-p for p in f.polys])
allok = True
for N in range(0, R):
    f0 = toPW(D['F'][((0,0,0), N)]); f1 = toPW(D['F'][((0,0,0), N+1)])
    g = pw_add(f1, neg(pw_add(f0, f0.shift())))
    ends = [None] + g.bps + [None]; ok = True; zero = False
    for i, p in enumerate(g.polys):
        a, b = ends[i], ends[i+1]
        if p.is_zero(): ok = False; zero = True; continue
        if roots_in(p, a, b): ok = False
        if peval(p, rational_between(a, b)) <= 0: ok = False
    allok &= ok
    print(N, '->', N+1, 'strictly increasing on all of (1/2,1)' if ok else ('EQUAL on a piece' if zero else 'NOT strictly'))
print('all:', allok)
