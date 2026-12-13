import sys, os, textwrap
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sty import load, ORD, PAIRS, above, upsets, posterior, rule_game, vpos, cut_points, edge_swap, F, math, ffmt
from theme import *
from tour import TRUTH, RESULTS
from matplotlib.patches import Polygon, FancyBboxPatch, Rectangle
matplotlib.use('Agg')
setup(12)
d, R, W = load()
FPS = 30; Wd, Ht = 1920, 1080
NG = len(RESULTS)
GAMES = []
for t in range(NG):
    g, m = rule_game(RESULTS[:t]); assert set(g) == set(RESULTS[t]), t
    GAMES.append((g, min(m.values())))
POST = [posterior(RESULTS[:t]) if t else [F(1, 6)] * 6 for t in range(NG + 1)]
P9 = R[(3, NG)]; FRIED = len(d['friedman_R']) + len(d['friedman_W'])
assert FRIED == 118
import json
HERE = os.path.dirname(os.path.abspath(__file__))
CFG = json.load(open(os.environ.get('MM33_CARDS', os.path.join(HERE, 'video_cards.json'))))
FILL = {'NG': NG, 'P9': f'{100 * float(P9):.1f}', 'P9F': f'{P9.numerator}/{P9.denominator}', 'FRIED': FRIED}
CARDS = [(c['heading'], c['text'].format(**FILL), c.get('formula')) for c in CFG['cards'] if c['enabled']]
TITLE_END = CFG.get('title_end', 'Noisy tournaments')
segs = []
def seg(name, dur, **kw): segs.append((name, dur, kw))
seg('title', 4.5); seg('hex', 5.5); seg('split', 6.5); seg('rule', 4.5); seg('truth', 3.5)
for t in range(NG): seg('game', 4.4 if t < 3 else 3.0, t=t)
seg('reveal', 5.5)
_rest = sum(x[1] for x in segs) + 3.5   # reveal already added; + end
_card = max(3.4, min(4.3, (89.0 - _rest) / max(1, len(CARDS))))
for i in range(len(CARDS)): seg('card', _card, i=i)
seg('end', 3.5)
T0 = []; acc = 0
for s_ in segs: T0.append(acc); acc += s_[1]
TOTAL = acc
assert 60 <= TOTAL <= 90, TOTAL
def ease(x): x = min(1, max(0, x)); return x * x * (3 - 2 * x)
def fade(lt, dur, fin=0.4, fout=0.4): return min(ease(lt / fin), ease((dur - lt) / fout))
HC = (590, 520); HR = 262
def vp(i): return vpos(i, HR, HC)
PT = 72 / 100   # points per pixel at dpi 100
def setup_fig():
    fig = plt.figure(figsize=(19.2, 10.8), dpi=100, facecolor='white')
    ax = fig.add_axes([0, 0, 1, 1]); ax.set_xlim(0, Wd); ax.set_ylim(0, Ht); ax.axis('off'); ax.set_facecolor(BG)
    return fig, ax
def caption(ax, text, a=1.0):
    if text and a > 0: ax.text(Wd / 2, 58, text, ha='center', va='center', fontsize=26, color=FG, alpha=a)
def grad_edge(ax, p1, p2, c1, c2, lw=3, n=0, alpha=1.0):
    ax.plot([p1[0], p2[0]], [p1[1], p2[1]], color=INK, lw=2.6, alpha=alpha, solid_capstyle='round', zorder=2)
def node(ax, x, y, col, dpx, a=1.0, z=5):
    ax.scatter([x], [y], s=(dpx * PT) ** 2, color=col, alpha=a, edgecolor=INK, lw=2.0, zorder=z + 1)
def chip(ax, x, y, o, fs=24, a=1.0, z=8, edge=False):
    ax.text(x, y, ' > '.join(o), ha='center', va='center', fontsize=fs, color=CHIPTEXT, alpha=a, zorder=z,
            bbox=dict(boxstyle='square,pad=0.3', fc=ORDER_COL[o], ec=RED if edge else INK, lw=4.5 if edge else 1.6, alpha=a))
def hexagon(ax, post=None, a=1.0, show=None, u=None, lead=None, game=None, game_a=0.0, flash_side=None, flash=0.0, labels_a=1.0, others=None, chips=True):
    show = show if show is not None else [1.0] * 6
    P = [vp(i) for i in range(6)]
    for i in range(6):
        j = (i + 1) % 6; s = min(show[i], show[j]) * a
        if s > 0: grad_edge(ax, P[i], P[j], ORDER_COL[ORD[i]], ORDER_COL[ORD[j]], lw=5, alpha=s)
    if game is not None and game_a > 0:
        x, y = game
        idx = [k for k in range(6) if above(ORD[k], x, y)]
        st = [k for k in idx if (k - 1) % 6 not in idx][0]
        def mid(e):
            ang = math.radians(60 - 60 * (e % 6)); rm = HR * math.cos(math.radians(30))
            return (HC[0] + rm * math.cos(ang), HC[1] + rm * math.sin(ang))
        sides = {1: [HC, mid(st - 1)] + [vp((st + k) % 6) for k in range(3)] + [mid(st + 2)],
                 2: [HC, mid(st + 2)] + [vp((st + 3 + k) % 6) for k in range(3)] + [mid(st - 1)]}
        ax.add_patch(Polygon(sides[1], closed=True, fc=CELL['head'], alpha=game_a, ec='none', zorder=1))
        if flash_side is not None and flash > 0:
            ax.add_patch(Polygon(sides[flash_side], closed=True, fc=CELL['peach'], alpha=flash, ec='none', zorder=1))
        (x1, y1), (x2, y2) = cut_points(game, HR, HC, 1.28)
        ax.plot([x1, x2], [y1, y2], color=RED, lw=6, alpha=game_a, zorder=3, solid_capstyle='butt')
        c1 = np.mean(np.array([vp((st + k) % 6) for k in range(3)]), axis=0); c2 = np.mean(np.array([vp((st + 3 + k) % 6) for k in range(3)]), axis=0)
        for cc, txt in ((c1, f'{x} above {y}'), (c2, f'{y} above {x}')):
            dv = (cc - np.array(HC)); dv = dv / np.linalg.norm(dv); pos = np.array(HC) + dv * HR * 0.42
            ax.text(pos[0], pos[1], txt, ha='center', va='center', fontsize=19, color=MUTED, alpha=game_a, zorder=4)
    for i in range(6):
        if show[i] <= 0: continue
        x, y = P[i]; o = ORD[i]
        dpx = 30 + 120 * float(post[i]) if post is not None else 34
        node(ax, x, y, ORDER_COL[o], dpx, a=show[i] * a)
        ang = math.radians(90 - 60 * i)
        if abs(math.cos(ang)) < 0.1: cx, cy = x, y + (88 if y > HC[1] else -88)
        else: cx, cy = x + (160 if math.cos(ang) > 0 else -160), y
        if chips: chip(ax, cx, cy, o, fs=22, a=show[i] * a, edge=lead is not None and i in lead)
        if post is not None and labels_a > 0:
            txt = f'{100 * float(post[i]):.0f}%'
            if u is not None: txt += f' \u00b7 {u[i]} upset' + ('' if u[i] == 1 else 's')
            ty = cy + (40 if (abs(math.cos(ang)) < 0.1 and y > HC[1]) else -42)
            ax.text(cx, ty, txt, ha='center', va='center', fontsize=17, color=MUTED, alpha=labels_a * a * show[i], zorder=8)
# ---- river (right panel)
RX0, RX1, RY0, RY1 = 1160, 1730, 360, 720
def rval(x, i):
    if x < 0.7: return float(POST[0][i])
    k = int(min(NG, np.floor(x - 0.7) + 1)); fr = (x - 0.7) - (k - 1)
    if k >= NG and fr >= 0.6: return float(POST[NG][i])
    s = ease(fr / 0.6)
    return float(POST[k - 1][i]) + (float(POST[k][i]) - float(POST[k - 1][i])) * s
XS = np.linspace(0, NG + 0.6, 700); YV = np.array([[rval(x, i) for x in XS] for i in range(6)])
def river(ax, upto, a=1.0, labels=True):
    m = XS <= upto
    if m.sum() < 2: m[:2] = True
    X = RX0 + (RX1 - RX0) * XS[m] / (NG + 0.6)
    cum = np.zeros(m.sum())
    for i, o in enumerate(ORD):
        lo = cum.copy(); hi = cum + YV[i][m]
        ax.fill_between(X, RY0 + (RY1 - RY0) * lo, RY0 + (RY1 - RY0) * hi, color=ORDER_COL[o], lw=0, alpha=a, zorder=2)
        ax.plot(X, RY0 + (RY1 - RY0) * hi, color=INK, lw=1.2, alpha=a, zorder=3)
        cum = hi
    ax.text(RX0, RY1 + 22, 'Chance of each order, game by game', fontsize=18, color=MUTED, alpha=a, va='bottom')
    for t in range(NG):
        xg = RX0 + (RX1 - RX0) * (t + 1.0) / (NG + 0.6)
        if t + 1.0 <= upto + 1e-9:
            ax.plot([xg, xg], [RY0, RY1], color=INK, lw=1, alpha=0.3 * a, zorder=4, ls=(0, (3, 4)))
    if labels:
        cum = 0; xe = RX0 + (RX1 - RX0) * min(upto, NG + 0.6) / (NG + 0.6)
        ys = []
        for i, o in enumerate(ORD):
            v = YV[i][m][-1]; ys.append([RY0 + (RY1 - RY0) * (cum + v / 2), i]); cum += v
        ys.sort()
        for k in range(1, 6):
            if ys[k][0] - ys[k - 1][0] < 34: ys[k][0] = ys[k - 1][0] + 34
        over = ys[-1][0] - (RY1 + 10)
        if over > 0:
            for k in range(6): ys[k][0] -= over
        for y, i in ys:
            v = YV[i][m][-1]
            ax.text(xe + 14, y, f"{100 * v:.0f}%", fontsize=17, color=INK, va='center', ha='left', alpha=a, bbox=dict(boxstyle='square,pad=0.12', fc=ORDER_COL[ORD[i]], ec=INK, lw=0.8))
def results_row(ax, res, a=1.0, x0=1160, y0=255):
    ax.text(x0, y0 + 45, 'Results so far', fontsize=18, color=MUTED, alpha=a)
    for k, (w, l) in enumerate(res):
        x = x0 + k * 78; up = not above(TRUTH, w, l)
        ax.add_patch(Rectangle((x, y0 - 28), 68, 44, fc=CELL['peach'] if up else CELL['head'], ec=INK, lw=1.4, alpha=a, zorder=5))
        ax.text(x + 34, y0 - 6, f'{w}>{l}', ha='center', va='center', fontsize=20, color=RED if up else INK, alpha=a, zorder=6)
        if up: ax.text(x + 34, y0 - 52, 'upset', ha='center', va='center', fontsize=16, color=RED, alpha=a)
def state(t):
    res = RESULTS[:t]; po = POST[t]
    u = [upsets(o, res) for o in ORD]; um = min(u)
    lead = [i for i in range(6) if u[i] == um] if res else None
    return res, po, u, lead
def frame(n):
    tt = n / FPS
    k = max(i for i in range(len(segs)) if T0[i] <= tt); name, dur, kw = segs[k]; lt = tt - T0[k]
    fig, ax = setup_fig()
    if name == 'title':
        a = fade(lt, dur, 0.6, 0.6)
        hexagon(ax, a=0.25 * a, labels_a=0, chips=False)
        ax.text(1350, 640, 'Who is the best player?', ha='center', va='center', fontsize=62, fontweight='bold', color=FG, alpha=a)
        ax.text(1350, 525, 'A noisy tournament with three players', ha='center', va='center', fontsize=34, color=RED, alpha=a)
        ax.text(1350, 430, 'In every game the better player\nwins with probability 2/3.', ha='center', va='center', fontsize=26,
                color=MUTED, alpha=ease((lt - 1.2) / 0.6) * a)
    elif name == 'hex':
        show = [ease((lt - 0.3 - 0.35 * i) / 0.5) for i in range(6)]
        hexagon(ax, show=show)
        a = ease((lt - 2.8) / 0.6)
        ax.text(1500, 600, 'Six possible orders', ha='center', va='center', fontsize=40, fontweight='bold', color=FG, alpha=a)
        ax.text(1500, 500, 'Each order has its own colour.\nNeighbours differ by one swap.', ha='center', va='center', fontsize=28, color=MUTED, alpha=a, linespacing=1.4)
        caption(ax, 'The best player is listed first.', ease((lt - 0.5) / 0.5))
    elif name == 'split':
        ga = ease((lt - 0.4) / 0.7); fl = ease((lt - 3.3) / 0.5) * (1 - ease((lt - 5.9) / 0.5))
        hexagon(ax, game=('A', 'B'), game_a=ga, flash_side=2, flash=fl)
        ax.text(1500, 620, 'A vs B', ha='center', va='center', fontsize=44, fontweight='bold', color=WHITE, alpha=ga)
        if fl > 0.02:
            ax.text(1500, 470, 'If A wins, every order\nwith B above A gains an upset\nand becomes less likely.', ha='center', va='center', fontsize=28, color=FG, alpha=fl, linespacing=1.4)
        caption(ax, 'A game cuts the orders into two halves.' if lt < 3.2 else 'The losing half fades.', 1.0)
    elif name == 'rule':
        hexagon(ax, post=[F(1, 6)] * 6, labels_a=0)
        a = ease((lt - 0.3) / 0.6)
        ax.text(1500, 620, 'Chase the runner-up', ha='center', va='center', fontsize=44, fontweight='bold', color=RED, alpha=a)
        ax.text(1500, 490, 'Always play the game\nthat separates the two\nmost likely orders.', ha='center', va='center', fontsize=34, color=FG, alpha=a, linespacing=1.35)
        caption(ax, 'Disc size shows how likely each order is.', ease((lt - 1.5) / 0.6))
    elif name == 'truth':
        hexagon(ax, post=[F(1, 6)] * 6, labels_a=0)
        a = ease((lt - 0.2) / 0.5)
        ax.text(1500, 600, 'Hidden true order', ha='center', va='center', fontsize=30, color=MUTED, alpha=a)
        chip(ax, 1500, 500, TRUTH, fs=44, a=a)
        caption(ax, 'We know it. The strategy does not.', a)
    elif name == 'game':
        t = kw['t']; g, mm = GAMES[t]
        res0, po0, u0, l0 = state(t); res1, po1, u1, l1 = state(t + 1)
        w, l = RESULTS[t]; sp = dur / 4.4
        a_game = ease(lt / (0.5 * sp)); a_res = ease((lt - 1.3 * sp) / (0.35 * sp)); mix_t = ease((lt - 1.75 * sp) / (0.9 * sp))
        po = [float(p0) + (float(p1) - float(p0)) * mix_t for p0, p1 in zip(po0, po1)]
        u = u0 if mix_t < 0.5 else u1; lead = l0 if mix_t < 0.5 else l1
        lose_side = 1 if w == g[1] else 2
        fl = ease((lt - 1.5 * sp) / (0.3 * sp)) * (1 - ease((lt - 2.7 * sp) / (0.5 * sp)))
        hexagon(ax, post=po, u=u, lead=lead, game=g, game_a=a_game * (1 - 0.6 * ease((lt - 3.2 * sp) / (0.6 * sp))), flash_side=lose_side, flash=fl)
        ax.text(1160, 960, f'Game {t + 1} of {NG}', fontsize=24, color=MUTED, va='center')
        ax.text(1160, 885, f'{g[0]} vs {g[1]}', fontsize=50, fontweight='bold', color=WHITE, va='center', alpha=a_game)
        if a_res > 0: ax.text(1490, 885, f'{w} wins', fontsize=50, fontweight='bold', color=RED, va='center', alpha=a_res)
        why = 'It splits the orders tied for most likely.' if mm == 0 else 'It separates the leader from the runner-up.'
        ax.text(1160, 815, why, fontsize=22, color=MUTED, va='center', alpha=a_game)
        river(ax, t + 0.7 + 0.6 * mix_t if t + 1 < NG or mix_t < 1 else NG + 0.6)
        shown = RESULTS[:t] + ([RESULTS[t]] if a_res > 0.5 else [])
        results_row(ax, shown)
        cap = {0: 'The first game can be any pair.', 1: 'Three orders are now tied, so the rule splits them.',
               4: 'An upset: the weaker player won. The strategy cannot tell.', 5: 'Another upset. The wrong order now leads.',
               6: 'The rule keeps testing the leader against the runner-up.', 8: 'The evidence swings back.'}
        caption(ax, cap.get(t, ''), min(1, ease(lt / 0.4)))
    elif name == 'reveal':
        res, po, u, lead = state(NG)
        hexagon(ax, post=po, u=u, lead=lead); river(ax, NG + 0.6); results_row(ax, RESULTS)
        best = ORD[max(range(6), key=lambda i: po[i])]; assert best == TRUTH
        a1 = ease(lt / 0.5); a2 = ease((lt - 1.6) / 0.5)
        ax.text(1160, 940, 'Best guess', fontsize=26, color=MUTED, va='center', alpha=a1); chip(ax, 1530, 940, best, fs=34, a=a1)
        ax.text(1160, 850, 'True order', fontsize=26, color=MUTED, va='center', alpha=a2); chip(ax, 1530, 850, TRUTH, fs=34, a=a2)
        ax.text(1710, 850, '\u2713', fontsize=46, color=RED, va='center', alpha=a2, fontweight='bold', fontfamily='DejaVu Sans')
        caption(ax, 'Two upsets put the wrong order in front. The next games set it right.', ease((lt - 2.6) / 0.5))
    elif name == 'card':
        i = kw['i']; a = fade(lt, dur, 0.45, 0.45)
        ax.text(Wd / 2, 880, CARDS[i][0], ha='center', va='center', fontsize=30, color=RED, alpha=a, fontweight='bold')
        if CARDS[i][2]: ax.text(Wd / 2, 340, CARDS[i][2], ha='center', va='center', fontsize=40, color=RED, alpha=a)
        ax.text(Wd / 2, 600 if CARDS[i][2] else 545, '\n'.join(textwrap.wrap(CARDS[i][1], 44)), ha='center', va='center', fontsize=42, color=FG, alpha=a, linespacing=1.35, fontweight='bold')
        for j in range(len(CARDS)):
            ax.scatter([Wd / 2 - 45 * (len(CARDS) - 1) / 2 + 45 * j], [200], s=(18 * PT) ** 2, color=RED if j == i else '#cccccc', alpha=a, lw=0)
    elif name == 'end':
        a = fade(lt, dur, 0.6, 0.9)
        hexagon(ax, post=POST[NG], labels_a=0, a=0.3 * a, chips=False)
        ax.text(1350, 580, TITLE_END, ha='center', va='center', fontsize=54, fontweight='bold', color=FG, alpha=a)
        ax.text(1350, 480, 'A problem from Math Magic, February 2020', ha='center', va='center', fontsize=30, color=MUTED, alpha=a)
    return fig
def render(n):
    fig = frame(n); fig.savefig(os.path.join(HERE, 'video_frames', f'{n:05d}.png'), dpi=100, facecolor='white'); plt.close(fig); return n
if __name__ == '__main__':
    os.makedirs(os.path.join(HERE, 'video_frames'), exist_ok=True)
    nf = int(round(TOTAL * FPS))
    if len(sys.argv) > 1 and sys.argv[1] == 'probe':
        for tt in [float(x) for x in sys.argv[2].split(',')]:
            fig = frame(int(tt * FPS)); fig.savefig(os.path.join(HERE, f'probe_{tt:05.1f}.png'), dpi=50, facecolor='white'); plt.close(fig)
        print('total', TOTAL, 'frames', nf)
    else:
        from multiprocessing import Pool
        with Pool(int(sys.argv[2]) if len(sys.argv) > 2 else 24) as pool:
            for _ in pool.imap_unordered(render, range(nf), chunksize=6): pass
        print('rendered', nf)
