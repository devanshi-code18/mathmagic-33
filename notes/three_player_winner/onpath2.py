import sys, pickle
from fractions import Fraction
from collections import Counter, defaultdict
from w3 import PN, PAIRS, ORDERS, S, canon
N = int(sys.argv[1])
grid, res = pickle.load(open(f'scan_N{N}.pkl','rb'))
def sig(k, rho): return rho**k/(1+rho**k)
def rewards(d, rho):
    D = {(0,1):d[0],(0,2):d[1],(1,2):d[2]}
    dd = lambda i,j: D[(i,j)] if i<j else -D[(j,i)]
    return [sig(dd(x,y),rho)*sig(dd(x,z),rho) for x,y,z in [(0,1,2),(1,0,2),(2,0,1)]]
cnt = Counter(); ex = defaultdict(list)
for rho in grid:
    OPT = res[rho]
    front = {(0,0,0)}
    for t in range(N):
        r = N - t
        nf = set()
        for d in front:
            s = OPT[(d, r)]
            if len(s) < 3:
                R = rewards(d, rho)
                o = sorted(range(3), key=lambda x:-R[x]); a,b,c = o
                typ = {}
                for e,(i,j) in enumerate(PAIRS):
                    st = {i,j}
                    typ[e] = 'L2' if st=={a,b} else ('L3' if st=={a,c} else 'NL')
                tie12 = R[a]==R[b]; tie23 = R[b]==R[c]
                cat = '+'.join(sorted(typ[e] for e in s)) + ('[t12]' if tie12 else '') + ('[t23]' if tie23 else '')
                cnt[cat] += 1
                if 'L2' not in cat or 't' in cat: ex[cat].append((d, r, float(rho)))
            if len(s) == 3 and t > 0: continue
            for e in s:
                for sg in (1,-1):
                    d1 = list(d); d1[e] += sg; nf.add(canon(tuple(d1)))
        front = nf
print(cnt)
for c in ex:
    seen = {}
    for d,r,rho in ex[c]: seen.setdefault((d,r), []).append(rho)
    print(c, [(k, min(v), max(v)) for k,v in list(seen.items())[:12]])
