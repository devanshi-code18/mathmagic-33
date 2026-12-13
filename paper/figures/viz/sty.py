import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np, json, math, os
BASE = os.path.dirname(os.path.abspath(__file__))
from fractions import Fraction as F
ACC = '#1f5aa6'        # the one accent colour
INK = '#222222'; GRAY = '#666666'; LGRAY = '#b8b8b8'; VLGRAY = '#e6e6e6'
def mix(c, t):          # t=0 white, t=1 full colour
    c = np.array(matplotlib.colors.to_rgb(c)); return tuple(1 - t * (1 - c))
def setup(base=11):
    plt.rcParams.update({
        'font.family': 'DejaVu Sans', 'font.size': base, 'axes.labelsize': base + 1,
        'axes.titlesize': base + 1, 'axes.titleweight': 'bold', 'xtick.labelsize': base - 1, 'ytick.labelsize': base - 1,
        'legend.fontsize': base - 1, 'axes.spines.top': False, 'axes.spines.right': False,
        'axes.edgecolor': INK, 'axes.labelcolor': INK, 'xtick.color': INK, 'ytick.color': INK, 'text.color': INK,
        'axes.linewidth': 0.8, 'figure.facecolor': 'white', 'axes.facecolor': 'white', 'savefig.facecolor': 'white',
        'pdf.fonttype': 42, 'ps.fonttype': 42, 'mathtext.fontset': 'dejavusans', 'legend.frameon': False,
        'axes.titlelocation': 'left'})
def save(fig, name, out=None):
    out = out or os.path.join(BASE, 'out'); os.makedirs(out, exist_ok=True)
    fig.savefig(f'{out}/{name}.pdf', bbox_inches='tight', pad_inches=0.04)
    fig.savefig(f'{out}/{name}.png', dpi=250, bbox_inches='tight', pad_inches=0.04)
    plt.close(fig)
def ranges():
    return json.load(open(os.path.join(BASE, 'ranges.json')))
def load():
    d = json.load(open(os.path.join(BASE, 'data', 'exact.json')))
    rg = ranges()
    for obj in ('R', 'W'):
        d[obj] = [r for r in d[obj] if str(r['K']) in rg[obj] and r['N'] <= rg[obj][str(r['K'])]]
    if not rg.get('W_brackets', True): d['W_brackets'] = []
    d['ranges'] = rg
    R = {(r['K'], r['N']): F(r['num'], r['den']) for r in d['R']}
    W = {(r['K'], r['N']): F(r['num'], r['den']) for r in d['W']}
    return d, R, W
def flog(x):            # natural log of a positive Fraction, exact-input
    x = F(x); return math.log(x.numerator) - math.log(x.denominator)
def ffmt(x):
    x = F(x); return f'{x.numerator}/{x.denominator}' if x.denominator != 1 else str(x.numerator)

# ---------- K = 3 hexagon model ----------
ORD = ['ABC', 'ACB', 'CAB', 'CBA', 'BCA', 'BAC']   # neighbours differ by one adjacent swap
def above(o, x, y): return o.index(x) < o.index(y)
def lab(o): return ' > '.join(o)
def upsets(o, results):  # results: list of (winner, loser)
    return sum(1 for w, l in results if not above(o, w, l))
def posterior(results, p=F(2, 3)):
    q = 1 - p; N = len(results)
    w = [p ** (N - upsets(o, results)) * q ** upsets(o, results) for o in ORD]
    s = sum(w); return [x / s for x in w]
PAIRS = [('A', 'B'), ('A', 'C'), ('B', 'C')]
def margin(results, pair):
    u = [upsets(o, results) for o in ORD]; um = min(u)
    Z = [o for o, x in zip(ORD, u) if x == um]
    x, y = pair
    sides = {above(o, x, y) for o in Z}
    if len(sides) == 2: return 0
    zs = sides.pop()
    return min(ui - um for o, ui in zip(ORD, u) if above(o, x, y) != zs)
def best_player_post(results):
    po = posterior(results); return {pl: sum(v for o, v in zip(ORD, po) if o[0] == pl) for pl in 'ABC'}
def rule_game(results):
    """min-margin game; ties: prefer a game involving the player most likely to be best, then the pair of the
    most recent game, then pair order"""
    m = {pr: margin(results, pr) for pr in PAIRS}; mm = min(m.values())
    cands = [pr for pr in PAIRS if m[pr] == mm]
    bp = best_player_post(results)
    top = max(bp.values())
    tops = [pl for pl in 'ABC' if bp[pl] == top]
    c2 = [pr for pr in cands if any(t in pr for t in tops)] or cands
    if results:
        last = tuple(sorted(results[-1]))
        if last in c2: return last, m
    return c2[0], m
# hexagon geometry: pointy top, clockwise from ABC at the top
def vpos(i, r=1.0, c=(0, 0)):
    a = math.radians(90 - 60 * i); return (c[0] + r * math.cos(a), c[1] + r * math.sin(a))
def edge_swap(i):
    a, b = ORD[i], ORD[(i + 1) % 6]
    return frozenset(x for k, x in enumerate(a) if b[k] != x)
def cut_points(pair, r=1.0, c=(0, 0), ext=1.0):
    es = [i for i in range(6) if edge_swap(i) == frozenset(pair)]
    pts = []
    for i in es:
        a = math.radians(60 - 60 * i); rm = r * math.cos(math.radians(30)) * ext
        pts.append((c[0] + rm * math.cos(a), c[1] + rm * math.sin(a)))
    return pts
