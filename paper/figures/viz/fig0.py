import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sty import load, save, F, math, ORD, above, upsets, posterior, rule_game, vpos, ffmt
from theme import *
from tour import TRUTH, RESULTS
setup(10)
d, R, W = load()
NG = len(RESULTS)
for t in range(NG):   # the example is played by the rule
    g, m = rule_game(RESULTS[:t]); assert set(g) == set(RESULTS[t]), t
post = [posterior(RESULTS[:t]) if t else [F(1, 6)] * 6 for t in range(NG + 1)]
fig = plt.figure(figsize=(7.2, 3.9))
ax = fig.add_axes([0.03, 0.15, 0.74, 0.60])
xs = np.linspace(0, NG + 0.6, 1200)
def val(x, i):
    t = int(np.clip(np.floor(x - 0.3), -1, NG - 1))     # game t+1 happens around x = t + 1
    if x < 0.7: return float(post[0][i])
    k = int(min(NG, np.floor(x - 0.7) + 1)); fr = (x - 0.7) - (k - 1)
    if k >= NG and fr >= 0.6: return float(post[NG][i])
    s = fr / 0.6; s = 0 if s < 0 else (1 if s > 1 else s * s * (3 - 2 * s))
    return float(post[k - 1][i]) + (float(post[k][i]) - float(post[k - 1][i])) * s
Y = np.array([[val(x, i) for x in xs] for i in range(6)])
base = -0.5 * np.ones_like(xs); cum = base.copy()
for i, o in enumerate(ORD):
    lo = cum.copy(); hi = cum + Y[i]
    ax.fill_between(xs, lo, hi, color=ORDER_COL[o], lw=0)
    ax.plot(xs, hi, color=INK, lw=0.7)
    cum = hi
ax.plot(xs, base, color=INK, lw=0.7)
# truth stream glow outline
cum = base.copy()
for i, o in enumerate(ORD):
    if o == TRUTH:
        lo = cum; hi = cum + Y[i]
        for y in (lo, hi): ax.plot(xs, y, color=INK, lw=1.8, zorder=5)
    cum = cum + Y[i]
# game markers and chips
for t, (w, l) in enumerate(RESULTS):
    x = t + 1.0
    ax.axvline(x, color=INK, lw=0.5, alpha=0.25, zorder=6, ls=(0, (2, 3)))
    up = not above(TRUTH, w, l)
    ax.text(x, 0.56, f'{w}>{l}', ha='center', va='bottom', fontsize=9.5, color=RED if up else INK,
            bbox=dict(boxstyle='square,pad=0.25', fc=CELL['peach'] if up else CELL['head'], ec=INK, lw=0.7))
    if up: ax.text(x, 0.74, 'upset', ha='center', va='bottom', fontsize=8, color=RED)
ax.text(0.02, 0.56, 'games', ha='left', va='bottom', fontsize=9, color=MUTED)
# right-end labels (spread so they never overlap)
mids = []; cum = -0.5
for i, o in enumerate(ORD):
    v = float(post[NG][i]); mids.append([cum + v / 2, i]); cum += v
mids.sort(); GAP = 0.105
for k in range(1, 6):
    if mids[k][0] - mids[k - 1][0] < GAP: mids[k][0] = mids[k - 1][0] + GAP
over = mids[-1][0] - 0.5
if over > 0:
    for k in range(6): mids[k][0] -= over
    for k in range(4, -1, -1):
        if mids[k + 1][0] - mids[k][0] < GAP: mids[k][0] = mids[k + 1][0] - GAP
for y, i in mids:
    o = ORD[i]; v = float(post[NG][i])
    if o == TRUTH: ax.text(NG + 2.55, y, 'true order', ha='left', va='center', fontsize=9.5, color=INK)
    ax.text(NG + 0.75, y, f"{'>'.join(o)}  {100 * v:.0f}%", ha='left', va='center',
            fontsize=9.5, color=INK, bbox=dict(boxstyle='square,pad=0.15', fc=ORDER_COL[o], ec=INK, lw=0.6))
ax.set_xlim(0, NG + 0.6); ax.set_ylim(-0.53, 0.86); ax.axis('off')
# hexagon key
axk = fig.add_axes([0.0, 0.70, 0.17, 0.30]); axk.set_aspect('equal'); axk.axis('off')
P = [vpos(i, 1.0) for i in range(6)]
for i in range(6):
    j = (i + 1) % 6
    axk.plot([P[i][0], P[j][0]], [P[i][1], P[j][1]], color=INK, lw=0.9, zorder=1)
    axk.scatter([P[i][0]], [P[i][1]], s=40, color=ORDER_COL[ORD[i]], zorder=3, edgecolor=INK, lw=0.6)
axk.text(0, 0, 'six\norders', ha='center', va='center', fontsize=6.5, color=MUTED)
axk.set_xlim(-1.6, 1.6); axk.set_ylim(-1.35, 1.35)
OPT = d['ranges'].get('claims', {}).get('k3_rule_optimal', False)
fig.text(0.17, 0.95, 'A 3-player tournament played with the optimal rule' if OPT else 'A 3-player tournament played with the chase-the-runner-up rule', fontsize=13.5, fontweight='bold', color=INK, va='top')
fig.text(0.17, 0.875, 'The better player wins each game with probability 2/3. Each game separates the two most likely orders. Band width = probability of each order.',
         fontsize=9, color=MUTED, va='top')
P9 = R.get((3, NG))
if P9 is not None:
    fig.text(0.03, 0.035, f'Two upsets push the wrong order ahead; the rule\u2019s next games recover the truth.\nWith {NG} games this '
             f'strategy names the right order {100 * float(P9):.1f}% of the time ({ffmt(P9)})' + ('; no strategy does better.' if d['ranges'].get('claims', {}).get('k3_rule_optimal') else '.'), fontsize=9, color=MUTED, va='bottom', linespacing=1.3)
save(fig, 'fig0_signature_river')
