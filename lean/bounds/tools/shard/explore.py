import subprocess, sys
from concurrent.futures import ThreadPoolExecutor
K, T, D = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
def children(P, t):
    out = subprocess.run(['./gshard', 'children', str(K), str(t), P], capture_output=True, text=True).stdout.split('\n')
    e = int(out[1].split()[1]); res = []
    for l in out[2:]:
        w = l.split()
        if not w: continue
        if w[3] == 'C': continue
        x, y = int(w[4]) if False else int(w[3]), int(w[4])
        res.append(w[5] if x <= y else w[7])
    return e, res
level = {('0,' * (K - 1) + '0', T)}
pool = ThreadPoolExecutor(100)
import time
for d in range(D):
    t0=time.time()
    items = sorted(level)
    rs = list(pool.map(lambda it: children(it[0], it[1]), items))
    nxt = set(); E = 0
    for (P, t), (e, ch) in zip(items, rs):
        if e < 2 ** t: E += 1; continue
        for c in ch: nxt.add((c, t - 1))
    print(f"depth {d}: {len(items)} nodes ({E} count-refuted) -> depth {d+1}: {len(nxt)} distinct children ({time.time()-t0:.1f}s)", flush=True)
    level = nxt
