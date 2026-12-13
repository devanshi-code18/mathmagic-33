import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sty import load, save, F, math
from theme import *
from matplotlib.patches import Rectangle
setup(10)
d, R, W = load()
def checks(r):   # independent exact computations: solver programs plus closed forms (K = 2 formula; ceiling for N <= g(K))
    return r['n_solvers'] + (1 if any(s in ('thm1', 'thm2') for s in r['sources']) else 0)
nsol = {('R', r['K'], r['N']): checks(r) for r in d['R']}
nsol.update({('W', r['K'], r['N']): checks(r) for r in d['W']})
FRs = {tuple(x) for x in d['friedman_R']}; FWs = {tuple(x) for x in d['friedman_W']}
BR = {(b['K'], b['N']): b for b in d['W_brackets']}
Ks = list(range(2, 11)); NROW = d['ranges'].get('table_rows', 20)
rg = d['ranges']
def restrict(T, key):
    lim = rg.get(key)
    return T if lim is None else {k: v for k, v in T.items() if str(k[0]) in lim and k[1] <= lim[str(k[0])]}
R = restrict(R, 'table_R'); W = restrict(W, 'table_W')
if 'table_W' in rg: BR = {}
VER = 'table_R' in rg
DG = rg.get('table_dagger', {'R': {}, 'W': {}})
def dag(obj, K, N):
    v = DG.get(obj, {}).get(str(K))
    if v is None: return False
    return (v[0] <= N <= v[1]) if isinstance(v, list) else N <= v
def pct(x):   # Friedman's format: 3 significant digits, no leading zero below 1%
    v = 100 * float(x)
    if v >= 99.95: s = f'{v:.2f}'
    elif v >= 10: s = f'{v:.1f}'
    elif v >= 1: s = f'{v:.2f}'
    else:
        dd = 2 - math.floor(math.log10(v)); s = f'{v:.{dd}f}'
        s = s[1:] if s.startswith('0.') else s
    return s + '%'
CW, HW = 0.37, 0.46
RH = min(0.205, 7.2 / (NROW + 4)); FS_ = RH / 0.205     # row height shrinks for long tables
def table(fig, x0, y0, T, FS, obj, title):
    # coordinates in inches from the figure's lower-left corner
    def rect(x, y, w, h, fc, lw=0.6):
        fig.add_artist(Rectangle((x / fig.get_figwidth(), y / fig.get_figheight()), w / fig.get_figwidth(), h / fig.get_figheight(),
                                 transform=fig.transFigure, fc=fc, ec=INK, lw=lw))
    def txt(x, y, s, **kw):
        fig.text(x / fig.get_figwidth(), y / fig.get_figheight(), s, ha='center', va='center', **kw)
    top = y0
    txt(x0 + (HW * 2 + CW * len(Ks)) / 2, top + 0.22, title, fontsize=11.5)
    # header rows
    rect(x0, top - 2 * RH, 2 * HW * 0.5 + HW * 0.5, 2 * RH, CELL['head'])
    rect(x0 + HW, top - RH, CW * len(Ks), RH, CELL['head']); txt(x0 + HW + CW * len(Ks) / 2, top - RH / 2, 'Players', fontsize=9, fontweight='bold')
    for j, K in enumerate(Ks):
        rect(x0 + HW + j * CW, top - 2 * RH, CW, RH, CELL['head']); txt(x0 + HW + (j + 0.5) * CW, top - 1.5 * RH, str(K), fontsize=9, fontweight='bold')
    y = top - 2 * RH
    rect(x0, y - (NROW + 1) * RH, HW * 0.5, (NROW + 1) * RH, CELL['head'])
    txt(x0 + HW * 0.25, y - (NROW + 1) * RH / 2, '\n'.join('Games'), fontsize=9, fontweight='bold', linespacing=1.1)
    for N in range(NROW + 1):
        yy = y - (N + 1) * RH
        rect(x0 + HW * 0.5, yy, HW * 0.5, RH, CELL['head']); txt(x0 + HW * 0.75, yy + RH / 2, str(N), fontsize=8 * max(FS_, 0.8), fontweight='bold')
        for j, K in enumerate(Ks):
            xx = x0 + HW + j * CW
            if (K, N) in T:
                if (K, N) in FS: fc = 'white'
                elif VER or nsol[(obj, K, N)] >= 2: fc = CELL['cyan']     # verified render: status is carried by the dagger rule
                else: fc = CELL['blue']
                st = pct(T[(K, N)]) + ('\u2020' if dag(obj, K, N) else ''); rect(xx, yy, CW, RH, fc, lw=0.4); txt(xx + CW / 2, yy + RH / 2, st, fontsize=min(6.6, 6.6 * 7.2 / len(st)) * max(FS_, 0.8), color=RED)
            elif obj == 'W' and (K, N) in BR:
                rect(xx, yy, CW, RH, CELL['grey'], lw=0.4); txt(xx + CW / 2, yy + RH / 2, 'bounds', fontsize=6, color=MUTED)
            else:
                rect(xx, yy, CW, RH, 'white', lw=0.4)
    return y - (NROW + 1) * RH
TW = HW + CW * len(Ks)
FW_, FH_ = 2 * TW + 0.3, 2 * RH + (NROW + 1) * RH + 1.05
fig = plt.figure(figsize=(FW_, FH_))
yb = table(fig, 0.0, FH_ - 0.42, R, FRs, 'R', 'Ranking All the Players')
table(fig, TW + 0.3, FH_ - 0.42, W, FWs, 'W', 'Guessing Only the Winner')
# legend in his words-and-colour style
lx = 0.0; ly = yb - 0.25
present = set()
for obj, T, FS in (('R', R, FRs), ('W', W, FWs)):
    for (K, N) in T:
        present.add('white' if (K, N) in FS else (CELL['cyan'] if (VER or nsol[(obj, K, N)] >= 2) else CELL['blue']))
if BR: present.add(CELL['grey'])
items = [x for x in [('white', "Friedman's 2020 table"), (CELL['cyan'], "new (beyond Friedman's table)" if VER else 'new, checked two independent ways'), (CELL['blue'], 'new, one computation'),
         (CELL['grey'], 'only bounds known')] if x[0] in present]
for fc, lab in items:
    fig.add_artist(Rectangle((lx / FW_, (ly - 0.07) / FH_), 0.22 / FW_, 0.14 / FH_, transform=fig.transFigure, fc=fc, ec=INK, lw=0.6))
    fig.text((lx + 0.28) / FW_, ly / FH_, lab, fontsize=8.5, va='center')
    lx += 0.4 + 0.062 * len(lab)
if any(dag(o, K, N) for o, T in (('R', R), ('W', W)) for (K, N) in T):
    fig.text((lx + 0.1) / FW_, ly / FH_, '\u2020 verified optimal in Lean (compiled evaluation)' + ('; unmarked values kernel-checked' if 'table_R' in rg else ''), fontsize=8.5, va='center', color=RED)
longer = []
for obj, T in (('ranking', R), ('winner', W)):
    for K in Ks:
        Ns = [N for (k, N) in T if k == K]
        if Ns and max(Ns) > NROW: longer.append(f'{obj} K={K} to N={max(Ns)}')
if longer:
    import textwrap
    fig.text(0.0, (ly - 0.25) / FH_, '\n'.join(textwrap.wrap('Values continue beyond the table: ' + ', '.join(longer) + ' (full table in the HTML and CSV).', 150)),
             fontsize=7.5, color=MUTED, va='top', linespacing=1.3)
save(fig, 'fig3_heatmap')
