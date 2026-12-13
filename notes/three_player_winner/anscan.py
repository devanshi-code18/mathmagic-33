import glob, re
from fractions import Fraction
data = {}
for fn in glob.glob('scan120/rho_*.txt'):
    u, v = map(int, re.findall(r'rho_(\d+)_(\d+)', fn)[0]); rho = Fraction(u, v)
    for line in open(fn):
        parts = line.split()
        r = int(parts[0])
        for p in parts[2:]:
            st, g = p.split(':'); data.setdefault((st, r), {})[rho] = g
rhos = sorted({rho for k in data for rho in data[k]})
for st in ['(1,1,0)', '(1,0,0)', '(1,0,1)', '(2,0,1)']:
    print(st)
    line = []
    for r in range(1, 119):
        if (st, r) not in data: continue
        seq = [(float(rho), data[(st, r)][rho]) for rho in rhos]
        # compress
        comp = []
        for x, g in seq:
            if not comp or comp[-1][1] != g: comp.append((x, g))
        line.append(f"r={r}: " + ' '.join(f"{x:g}:{g}" for x, g in comp))
    print('\n'.join(line[:8] + ['...'] + line[-12:]))
