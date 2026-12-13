import pickle, sys
from w3 import PN
N = int(sys.argv[1]); rmin = int(sys.argv[2]) if len(sys.argv)>2 else 2
grid, res = pickle.load(open(f'scan_N{N}.pkl','rb'))
keys = sorted(res[grid[0]].keys(), key=lambda k: (-k[1], sum(map(abs,k[0])), k[0]))
from collections import Counter
cnt = Counter()
for k in keys:
    d, r = k
    if r < rmin: continue
    seq = []
    for rho in grid:
        s = res[rho][k]
        if not seq or seq[-1][1] != s: seq.append((rho, s))
    cnt[len(seq)] += 1
    if len(seq) > 1:
        print(d, r, ' | '.join(f"{float(rho):.2f}:{'/'.join(PN[e] for e in s)}" for rho, s in seq))
print(cnt)
