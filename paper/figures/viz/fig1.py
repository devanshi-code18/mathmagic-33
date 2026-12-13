import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sty import load, ffmt, ORD, PAIRS, above, upsets, posterior, rule_game, margin, vpos, edge_swap, cut_points, save, F, math
from theme import *
from matplotlib.patches import Polygon
setup(10.5)
d, R, W = load()
OC = ORDER_COL
def chip(ax, x, y, o, fs=9.5, z=8, pad=0.25, lw=0.7):
    ax.text(x, y, '>'.join(o), ha='center', va='center', fontsize=fs, color=CHIPTEXT, zorder=z,
            bbox=dict(boxstyle=f'square,pad={pad}', fc=OC[o], ec=INK, lw=lw))
def ring(ax, c=(0, 0), r=1.0, lw=1.0, color=INK):
    P = [vpos(i, r, c) for i in range(6)]
    ax.add_patch(Polygon(P, closed=True, fill=False, ec=color, lw=lw, zorder=2))
    return P
def discs(ax, P, post, smax=900, z=5):
    for i, (x, y) in enumerate(P):
        ax.scatter([x], [y], s=smax * float(post[i]), color=OC[ORD[i]], edgecolor=INK, lw=0.7, zorder=z, clip_on=False)
def cut(ax, pair, c=(0, 0), r=1.0, ext=1.3, color=INK, lw=2.0, ls='-', z=7):
    (x1, y1), (x2, y2) = cut_points(pair, r, c, ext)
    ax.plot([x1, x2], [y1, y2], color=color, lw=lw, ls=ls, zorder=z, solid_capstyle='butt')
    return (x1, y1), (x2, y2)
def arc_poly(pair, c=(0, 0), r=1.0, side=1):
    x, y = pair
    idx = [i for i in range(6) if above(ORD[i], x, y)]
    st = [i for i in idx if (i - 1) % 6 not in idx][0]
    if side == 2: st = (st + 3) % 6
    def mid(e):
        a = math.radians(60 - 60 * (e % 6)); rm = r * math.cos(math.radians(30))
        return (c[0] + rm * math.cos(a), c[1] + rm * math.sin(a))
    return [c] + [mid(st - 1)] + [vpos((st + k) % 6, r, c) for k in range(3)] + [mid(st + 2)]

# ================= Figure 1a =================
fig = plt.figure(figsize=(7.2, 3.45))
axa = fig.add_axes([0.0, 0.0, 0.33, 0.79]); axb = fig.add_axes([0.335, 0.0, 0.2, 0.79]); axc = fig.add_axes([0.575, 0.0, 0.425, 0.79])
for ax in (axa, axb, axc): ax.set_aspect('equal'); ax.axis('off')
def ptitle(x, letter, text):
    fig.text(x, 0.985, f'({letter})', fontweight='bold', fontsize=12, va='top')
    fig.text(x + 0.032, 0.978, text, fontsize=10, va='top', linespacing=1.15)
P = ring(axa, lw=1.2)
for i, (x, y) in enumerate(P):
    axa.scatter([x], [y], s=26, color=OC[ORD[i]], edgecolor=INK, lw=0.7, zorder=5)
    a = math.radians(90 - 60 * i)
    off = (0, 0.25 * np.sign(math.sin(a))) if abs(math.cos(a)) < 0.1 else (0.55 * np.sign(math.cos(a)), 0.0)
    chip(axa, x + off[0], y + off[1], ORD[i])
    a2 = math.radians(60 - 60 * i); rr = math.cos(math.radians(30)) - 0.2
    sw = sorted(edge_swap(i))
    axa.text(rr * math.cos(a2), rr * math.sin(a2), f'{sw[0]}\u2194{sw[1]}', ha='center', va='center', fontsize=8.5, color=MUTED)
axa.set_xlim(-1.62, 1.62); axa.set_ylim(-1.45, 1.4)
ptitle(0.0, 'a', 'Six orders, best first.\nNeighbours differ by\none swap.')
cs = [(0, 2.6), (0, 0), (0, -2.6)]
for pair, c in zip(PAIRS, cs):
    axb.add_patch(Polygon(arc_poly(pair, c, 1.0, 1), closed=True, fc=CELL['head'], ec='none', zorder=1))
    Pm = ring(axb, c, 1.0, lw=1.0)
    for i, (x, y) in enumerate(Pm): axb.scatter([x], [y], s=30, color=OC[ORD[i]], edgecolor=INK, lw=0.6, zorder=5)
    cut(axb, pair, c, 1.0, ext=1.3, lw=1.6)
    x, y = pair
    axb.text(c[0] + 1.35, c[1] + 0.22, f'{x} vs {y}', ha='left', va='center', fontsize=10.5, fontweight='bold')
    axb.text(c[0] + 1.35, c[1] - 0.38, f'shaded side:\n{x} above {y}', ha='left', va='center', fontsize=8, color=MUTED, linespacing=1.05)
axb.set_xlim(-1.3, 3.9); axb.set_ylim(-3.8, 3.8)
ptitle(0.335, 'b', 'A game cuts it into\ntwo arcs; the losing\narc gains an upset.')
res = [('A', 'B'), ('A', 'B'), ('A', 'C'), ('B', 'C')]
po = posterior(res); u = [upsets(o, res) for o in ORD]
game, m = rule_game(res); mm = min(m.values())
for pr in PAIRS:
    if m[pr] != mm: cut(axc, pr, (0, 0), 1.0, ext=1.12, color=DIM, lw=1.0, ls=(0, (3, 2)))
P = ring(axc, lw=1.1)
cut(axc, game, (0, 0), 1.0, ext=1.2, color=RED, lw=2.4)
discs(axc, P, po, smax=1100)
for i, (x, y) in enumerate(P):
    a = math.radians(90 - 60 * i)
    txt = f'{ffmt(po[i])}, {u[i]} upset' + ('s' if u[i] != 1 else '')
    if abs(math.cos(a)) < 0.1:
        sg = np.sign(math.sin(a)); chip(axc, x, y + 0.3 * sg, ORD[i], fs=9)
        axc.text(x, y + 0.56 * sg, txt, ha='center', va='center', fontsize=8, color=MUTED)
    else:
        sg = np.sign(math.cos(a)); chip(axc, x + 0.62 * sg, y + 0.06, ORD[i], fs=9)
        axc.text(x + 0.62 * sg, y - 0.23, txt, ha='center', va='center', fontsize=8, color=MUTED)
for pr in PAIRS:
    (x1, y1), (x2, y2) = cut_points(pr, 1.0, (0, 0), 1.2 if pr == game else 1.12)
    if abs(y1 - y2) < 1e-9: ex, ey = max((x1, y1), (x2, y2)); kw = dict(ha='left', va='center'); ex += 0.05
    else:
        (ex, ey) = (x1, y1) if x1 < x2 else (x2, y2); kw = dict(ha='right', va='bottom' if ey > 0 else 'top'); ex -= 0.04
    axc.text(ex, ey, f'{pr[0]} vs {pr[1]}', fontsize=8.5, color=RED if pr == game else MUTED, fontweight='bold' if pr == game else 'normal', **kw)
for k, pr in enumerate(sorted(PAIRS, key=lambda pr: (m[pr], pr))):
    hi = m[pr] == mm
    axc.text(-2.05, -1.8 - 0.28 * k, f'{pr[0]} vs {pr[1]}: margin {m[pr]}' + ('  \u2192 play it' if hi else ''), fontsize=9,
             color=RED if hi else MUTED, fontweight='bold' if hi else 'normal', ha='left', va='center')
lead = ORD[int(np.argmax([float(x) for x in po]))]
run = sorted(range(6), key=lambda i: -po[i])[1]
axc.text(0.95, -1.8, 'leader', fontsize=9, color=MUTED, ha='left', va='center'); chip(axc, 2.32, -1.8, lead, fs=8.5)
axc.text(0.95, -2.14, 'runner-up', fontsize=9, color=MUTED, ha='left', va='center'); chip(axc, 2.32, -2.14, ORD[run], fs=8.5)
axc.set_xlim(-2.1, 2.6); axc.set_ylim(-2.45, 1.6)
ptitle(0.575, 'c', 'After A beats B twice, A beats C, B beats C.\nDisc area = probability of each order. ' + ('Optimal rule' if d['ranges'].get('claims', {}).get('k3_rule_optimal') else 'Rule') + ': play\nthe game that separates the two most likely orders.')
save(fig, 'fig1a_hexagon')

# ================= Figure 1b: the rule's game tree =================
NT = d['ranges'].get('fig1_tree_N', 3)
p_ = F(2, 3); q_ = 1 - p_
Y0, Y1 = -2.75, 8.75
fig = plt.figure(figsize=(7.2, 7.2 * (Y1 - Y0) / 16))
ax = fig.add_axes([0, 0, 1, 1]); ax.set_xlim(0, 16); ax.set_ylim(Y0, Y1); ax.axis('off'); ax.set_aspect('equal')
rr = 0.5; DY = 2.15; YR = 6.9
leaves = []
def mini(c, res, game=None):
    po = posterior(res) if res else [F(1, 6)] * 6
    Pm = ring(ax, c, rr, lw=0.9)
    if game: cut(ax, game, c, rr, ext=1.35, color=RED, lw=1.6)
    discs(ax, Pm, po, smax=260)
def node(res, depth, x0, x1):
    cx = (x0 + x1) / 2; cy = YR - DY * depth
    if depth == NT:
        mini((cx, cy), res)
        u = [upsets(o, res) for o in ORD]; um = min(u)
        best = [o for o, x in zip(ORD, u) if x == um]
        val = p_ ** (NT - um) * q_ ** um / 6; leaves.append(val)
        chip(ax, cx, cy - 0.95, best[0], fs=10, pad=0.3)
        ax.text(cx, cy - 1.5, ffmt(val), ha='center', va='center', fontsize=11, color=RED)
        if len(best) > 1: ax.text(cx, cy - 1.9, f'(tie of {len(best)})', ha='center', va='center', fontsize=8, color=MUTED)
        return
    game = rule_game(res)[0] if res else ('A', 'B')
    mini((cx, cy), res, game)
    ax.text(cx + 0.78, cy + 0.25, f'{game[0]} vs {game[1]}', ha='left', va='center', fontsize=10, fontweight='bold')
    xm = (x0 + x1) / 2
    for k, (w, l) in enumerate([(game[0], game[1]), (game[1], game[0])]):
        a0, a1 = (x0, xm) if k == 0 else (xm, x1)
        ccx = (a0 + a1) / 2; ccy = YR - DY * (depth + 1)
        ax.plot([cx, ccx], [cy - rr - 0.12, ccy + rr + 0.18], color=INK, lw=0.8, zorder=1)
        mx, my = (cx + ccx) / 2, (cy + ccy) / 2
        ax.text(mx + (-0.12 if k == 0 else 0.12), my + 0.1, f'{w} wins', ha='right' if k == 0 else 'left', va='center', fontsize=9, color=MUTED)
        node(res + [(w, l)], depth + 1, a0, a1)
node([], 0, 0, 16)
total = sum(leaves)
assert (3, NT) not in R or total == R[(3, NT)], (total, R.get((3, NT)))
bound = (2 * p_) ** NT / 6
OPT = d['ranges'].get('claims', {}).get('k3_rule_optimal', False)
ax.text(0.15, 8.65, (f'The optimal {NT}-game strategy for 3 players' if OPT else f'The chase-the-runner-up rule as a {NT}-game strategy for 3 players'), fontsize=12.5, fontweight='bold', va='top')
ax.text(0.15, 8.12, f'The better player wins each game with probability {ffmt(p_)}. Disc area = probability of each order; red cut = next game.',
        fontsize=9.5, color=MUTED, va='top')
ax.text(8, -2.05, 'Leaf: the guess, and the chance that the games go this way and the guess is right.', ha='center', va='center', fontsize=9.5, color=MUTED)
show_ceiling = d['ranges'].get('claims', {}).get('ceiling', True)
ax.text(8, -2.5, f'P(correct order) = {ffmt(total)} = {100 * float(total):.1f}%' + (f'    (ceiling (4/3)$^{NT}$/3! = {ffmt(bound)})' if show_ceiling else ''),
        ha='center', va='center', fontsize=12, color=RED)
save(fig, 'fig1b_tree_N3')
print('fig1 ok', ffmt(total))
