"""Compare all M2 R values (any engine) with M1's values; per-K coverage and disagreements."""
import glob, json
m1 = {tuple(map(int, k.split(','))): v for k, v in json.load(open('m1_R_values.json')).items()}
mine = {}
src = {}
for f in sorted(glob.glob('out/*.jsonl')):
    for l in open(f):
        try:
            r = json.loads(l)
        except Exception:
            continue
        if r.get('obj') != 'R':
            continue
        k = (r['K'], r['N'])
        if k in mine and mine[k] != r['value']:
            print('INTERNAL MISMATCH', k, mine[k], r['value'], f)
        mine[k] = r['value']
        src.setdefault(k, set()).add(r.get('engine', 'core'))
agree = sorted(k for k in mine if k in m1 and m1[k] == mine[k])
dis = sorted(k for k in mine if k in m1 and m1[k] != mine[k])
print('overlap', len(agree) + len(dis), 'agree', len(agree), 'disagree', dis)
for K in range(2, 8):
    ks = sorted(N for (k, N) in agree if k == K)
    if ks:
        print(f'K={K}: agree N={ks[0]}..{ks[-1]} ({len(ks)} values), M1 max N={max(N for (k, N) in m1 if k == K)}')
