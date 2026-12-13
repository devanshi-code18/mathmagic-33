"""Extended results tables as an HTML snippet in the style of Math Magic 0220.html (same markup conventions)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sty import load, F, math, BASE
d, R, W = load()
def checks(r): return r['n_solvers'] + (1 if any(s in ('thm1', 'thm2') for s in r['sources']) else 0)
nsol = {('R', r['K'], r['N']): checks(r) for r in d['R']}; nsol.update({('W', r['K'], r['N']): checks(r) for r in d['W']})
FRs = {tuple(x) for x in d['friedman_R']}; FWs = {tuple(x) for x in d['friedman_W']}
BR = {(b['K'], b['N']): b for b in d['W_brackets']}
NROWS = d['ranges'].get('html_rows', 30); Ks = list(range(2, 11))
rg = d['ranges']
def restrict(T, key):
    lim = rg.get(key)
    return T if lim is None else {k: v for k, v in T.items() if str(k[0]) in lim and k[1] <= lim[str(k[0])]}
R = restrict(R, 'table_R'); W = restrict(W, 'table_W')
if 'table_W' in rg: BR = {}
DG = rg.get('table_dagger', {'R': {}, 'W': {}})
def dag(obj, K, N):
    v = DG.get(obj, {}).get(str(K))
    if v is None: return ''
    return '&dagger;' if ((v[0] <= N <= v[1]) if isinstance(v, list) else N <= v) else ''
def pct(x):
    v = 100 * float(x)
    if v >= 99.95: s = f'{v:.2f}'
    elif v >= 10: s = f'{v:.1f}'
    elif v >= 1: s = f'{v:.2f}'
    else:
        dd = 2 - math.floor(math.log10(v)); s = f'{v:.{dd}f}'
    if '.' in s: s = s.rstrip('0').rstrip('.')
    if s.startswith('0.'): s = s[1:]
    return s + '%'
def frac(x):
    x = F(x)
    return (f'{x.numerator}/{x.denominator} = ' if x.denominator < 10 ** 8 else '') + pct(x)
def table(T, FS, obj, title):
    rows = [n for n in range(NROWS + 1) if any((K, n) in T or (obj == 'W' and (K, n) in BR) for K in Ks)]
    if not rows: return ''
    Kc = [K for K in Ks if any((K, n) in T for n in rows)]
    out = [f'<CENTER><FONT SIZE=+2>{title}</FONT></CENTER>', '<TABLE border=1 align=center cellpadding=4>',
           f'<TR align=center bgcolor=FFFFDD><th rowspan=2 colspan=2><th colspan={len(Kc)}>Players',
           '<TR align=center bgcolor=FFFFDD>' + ''.join(f'<th>{K}' for K in Kc)]
    for i, n in enumerate(rows):
        head = (f'<TR align=center><th rowspan={len(rows)} bgcolor=FFFFDD>G<br>a<br>m<br>e<br>s<th bgcolor=FFFFDD width=20>{n}' if i == 0
                else f'<TR align=center><th bgcolor=FFFFDD>{n}')
        out.append(head)
        for K in Kc:
            if (K, n) in T:
                v = T[(K, n)]
                if (K, n) in FS: out.append(f'<td><font color=red>{frac(v)}{dag(obj, K, n)}')
                else:
                    bg = 'DDFFFF' if (VER or nsol[(obj, K, n)] >= 2) else 'DDDDFF'
                    strat = 'chase the runner-up<br>' if (obj == 'R' and K == 3) else ''
                    out.append(f'<td bgcolor={bg}>{strat}<font color=red>{frac(v)}{dag(obj, K, n)}')
            elif obj == 'W' and (K, n) in BR:
                b = BR[(K, n)]; lo = F(*b['lb']); hi = F(*b['ub'])
                out.append(f'<td bgcolor=DDDDDD>between<br><font color=red>{pct(lo)} and {pct(hi)}')
            else:
                out.append('<td>')
    out.append('</TABLE><p>')
    return '\n'.join(out)
new = any((k not in FRs) for k in R) or any((k not in FWs) for k in W)
intro = ''
VER = 'table_R' in rg
if new and VER:
    intro += ('The light blue results below are new (beyond the 2020 table). '
              '"Chase the runner-up" means: before each game, find the two most likely orders given the results so far, and play the '
              'game that separates them; then guess the most likely order. ')
elif new:
    intro += ('The light blue results below are new exact values, each computed two independent ways (two programs, or a program '
              'and a formula). The lavender results were computed one way. Gray cells give the best bounds known. '
              '"Chase the runner-up" means: before each game, find the two most likely orders given the results so far, and play the '
              'game that separates them; then guess the most likely order. ')
if any(dag('R', *k) for k in R) or any(dag('W', *k) for k in W):
    intro += 'Values marked &dagger; are verified optimal by a computer proof in the Lean proof assistant (compiled evaluation)' + ('; the unmarked values are verified in Lean by the kernel.' if 'table_R' in rg else '.')
intro += '<p>'
html = '\n'.join([intro, table(R, FRs, 'R', 'Ranking All the Players in the Tournament'), table(W, FWs, 'W', 'Guessing Only Winner of Tournament')])
os.makedirs(os.path.join(BASE, 'out'), exist_ok=True)
open(os.path.join(BASE, 'out', 'mm33_tables_snippet.html'), 'w').write(html + '\n')
page = ('<!doctype html public "-//IETF//DTD HTML//EN"><HTML><HEAD><TITLE>Math Magic</TITLE></HEAD>'
        '<BODY background="formulas.gif"><font size=+1>\n' + html + '\n</BODY></HTML>\n')
open(os.path.join(BASE, 'out', 'mm33_tables_preview.html'), 'w').write(page)
print('html ok', len(html))
