"""Assemble every exact optimum from the solver outputs; cross-check overlaps; write exact.json.
No value is typed by hand: all come from the M1/M2/M3/M4/M5 files or from formulas evaluated here."""
import csv, json, re, math, glob, os
from fractions import Fraction as F
B = '/tmp/mm'
p = F(2, 3); q = 1 - p
R, W = {}, {}          # (K,N) -> {'v': Fraction, 'src': set}
def put(T, K, N, v, src):
    v = F(v); key = (K, N)
    if key in T:
        if T[key]['v'] != v:
            raise SystemExit(f'MISMATCH {src} {K} {N}: {v} vs {T[key]["v"]} from {T[key]["src"]}')
        T[key]['src'].add(src)
    else:
        T[key] = {'v': v, 'src': {src}}
def tsv(path):
    with open(path) as f:
        rows = list(csv.reader(f, delimiter='\t'))
    h = rows[0]; return [dict(zip(h, r)) for r in rows[1:] if r]
# M1 ranking
for path in sorted(glob.glob(f'{B}/m1/results/R_K*.tsv')):
    for r in tsv(path):
        put(R, int(r['K']), int(r['N']), F(r['prob']), 'M1')
# M2 (independent implementation): raw table, both objectives, plus extra W file
sec = None
for line in open(f'{B}/m3/data/m2_table_raw.md'):
    if line.startswith('## '): sec = line.split()[1]
    m = re.match(r'\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*([\d/]+)\s*\|', line)
    if m and sec in ('R', 'W'):
        put(R if sec == 'R' else W, int(m[1]), int(m[2]), F(m[3]), 'M2')
for line in open(f'{B}/m3/data/m2_W.txt'):
    if line.startswith('#') or not line.strip(): continue
    K, N, v = line.split(); put(W, int(K), int(N), F(v), 'M2')
for line in open(f'{B}/m1/results/m2_values.txt'):
    if line.startswith('#') or not line.strip(): continue
    K, N, v = line.split(); put(R, int(K), int(N), F(v), 'M2')
# M3 winner
for path in sorted(glob.glob(f'{B}/m3/results/values_W_K*.tsv')):
    for r in tsv(path):
        put(W, int(r['K']), int(r['N']), F(int(r['num']), int(r['den'])), 'M3')
# M4: K=3 ranking via the c_N(j) coefficient table (independent recursion)
c = json.load(open(f'{B}/m4/k3R_coef_240.json'))
for N, cj in enumerate(c):
    v = sum(F(cnt) * p**(N - int(j)) * q**int(j) for j, cnt in cj.items()) / 6
    put(R, 3, N, v, 'M4')
# M5 results (exact rows)
sec = None; WBR = {}
for line in open(f'{B}/m5/RESULTS.md'):
    if line.startswith('## '): sec = line.split()[1]
    cells = [x.strip() for x in line.strip().strip('|').split('|')]
    if len(cells) < 4 or not cells[0].isdigit(): continue
    K, N = int(cells[0]), int(cells[1])
    if sec == 'R':
        put(R, K, N, F(cells[2]), 'M5')
    elif sec == 'W':
        lb = F(cells[2].split('=')[0].strip()); ub = F(cells[3].split('=')[0].strip())
        if lb == ub:
            put(W, K, N, lb, 'M5')
        else:
            WBR[(K, N)] = (lb, ub)
# Theorem 1 (K = 2, closed form) evaluated here
def p2(N):
    s = sum(F(math.comb(N, k)) * p**k * q**(N - k) for k in range(N // 2 + 1, N + 1))
    if N % 2 == 0: s += F(1, 2) * math.comb(N, N // 2) * (p * q)**(N // 2)
    return s
for N in range(0, 80):
    put(R, 2, N, p2(N), 'thm1')
for (K, N), e in list(W.items()):
    if K == 2: put(W, 2, N, p2(N), 'thm1')
# Theorem 2 tight region: P_R = (2p)^N/K! exactly for N <= g(K); find g from the data and check
bound = lambda K, N: (2 * p)**N / math.factorial(K)
g = {}
for K in range(2, 11):
    Ns = sorted(N for (k, N) in R if k == K)
    eq = [N for N in Ns if R[(K, N)]['v'] == bound(K, N)]
    # all entries must satisfy v <= bound; tight set must be an initial segment
    assert all(R[(K, N)]['v'] <= bound(K, N) for N in Ns), K
    gk = max(eq)
    assert eq == list(range(0, gk + 1)) if Ns[0] == 0 else True, (K, eq)
    g[K] = gk
# K >= 8 tables in M5 start at N = 12+ ; fill N <= g(K) from Theorem 2 (proved), mark 'thm2'
for K in range(2, 11):
    for N in range(0, g[K] + 1):
        put(R, K, N, bound(K, N), 'thm2')
expected_g = [1, 2, 4, 6, 9, 11, 14, 18, 21]
assert [g[K] for K in range(2, 11)] == expected_g, g
# the first non-tight N must exist in the data for each K (so g is really determined)
for K in range(2, 11):
    assert (K, g[K] + 1) in R and R[(K, g[K] + 1)]['v'] < bound(K, g[K] + 1), K
# Friedman's original entries
def readf(path):
    out = {}
    for line in open(path):
        if line.startswith('#') or not line.strip(): continue
        K, N, v = line.split(); out[(int(K), int(N))] = F(v)
    return out
FR = readf(f'{B}/m1/src/friedman_R.txt'); FW = readf(f'{B}/m3/data/friedman_W.txt')
assert len(FR) + len(FW) == 118
for (k, T, FT) in (('R', R, FR), ('W', W, FW)):
    for key, v in FT.items():
        assert T[key]['v'] == v, (k, key)   # every Friedman entry equals the exact optimum
SOLVERS = {'M1', 'M2', 'M3', 'M4', 'M5'}
def rec(T, key):
    d = T[key]; s = sorted(d['src'])
    return {'K': key[0], 'N': key[1], 'num': d['v'].numerator, 'den': d['v'].denominator,
            'value': float(d['v']), 'sources': s, 'n_solvers': len(SOLVERS & d['src'])}
out = {'p': '2/3', 'g': g,
       'R': [rec(R, k) for k in sorted(R)], 'W': [rec(W, k) for k in sorted(W)],
       'W_brackets': [{'K': k[0], 'N': k[1], 'lb': [v[0].numerator, v[0].denominator], 'ub': [v[1].numerator, v[1].denominator]}
                      for k, v in sorted(WBR.items()) if k not in W],
       'friedman_R': sorted(FR), 'friedman_W': sorted(FW)}
json.dump(out, open('/tmp/mm/viz/out/exact.json', 'w'))
# CSV for the writer
with open('/tmp/mm/viz/out/exact_values.csv', 'w') as f:
    f.write('objective,K,N,value,decimal,in_friedman_table,independent_solvers,sources\n')
    for obj, T, FT in (('ranking', R, FR), ('winner', W, FW)):
        for key in sorted(T):
            r = rec(T, key)
            f.write(f"{obj},{key[0]},{key[1]},{r['num']}/{r['den']},{r['value']:.12f},{int(key in FT)},{r['n_solvers']},{'+'.join(r['sources'])}\n")
# summary
for name, T in (('R', R), ('W', W)):
    for K in range(2, 11):
        Ns = sorted(N for (k, N) in T if k == K)
        if not Ns: continue
        two = [N for N in Ns if len(SOLVERS & T[(K, N)]['src']) >= 2]
        print(name, K, f'N {Ns[0]}..{Ns[-1]} ({len(Ns)})', 'two-solver:', len(two), (two[0], two[-1]) if two else '')
print('g', g); print('W brackets', [(b['K'], b['N']) for b in out['W_brackets']])
