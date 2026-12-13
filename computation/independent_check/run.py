"""Compute exact optimum table for one objective and K, N range; compare with Friedman.
usage: python3 run.py R 4 0 7 [vec_levels]"""
import json
import math
import sys
import time

from core import Game
from friedman import FRIEDMAN

obj, K, N0, N1 = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
vl = int(sys.argv[5]) if len(sys.argv) > 5 else 2
g = Game(K, obj, vec_levels=vl)
for N in range(N0, N1 + 1):
    t = time.time()
    num, fr = g.solve(N)
    f = FRIEDMAN[obj].get((K, N))
    if f is None:
        cmp = "n/a"
    elif f == fr:
        cmp = "equal"
    elif f < fr:
        cmp = "BETTER_than_Friedman"
    else:
        cmp = "FRIEDMAN_IMPOSSIBLE"
    rec = dict(obj=obj, K=K, N=N, num=num, den=math.factorial(K) * 3 ** N,
               value=f"{fr.numerator}/{fr.denominator}", dec=f"{float(fr):.10f}",
               friedman=(f"{f.numerator}/{f.denominator}" if f is not None else None), cmp=cmp,
               states=len(g.memo), canon_calls=g.ncanon, secs=round(time.time() - t, 2))
    print(json.dumps(rec), flush=True)
