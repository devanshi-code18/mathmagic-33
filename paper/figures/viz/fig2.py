import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sty import load, save, F, math
from theme import *
setup(10)
d, R, W = load()
g = {int(k): v for k, v in d['g'].items()}
XMAX = 40; Ks = list(range(2, 9))
fig, (a1, a2) = plt.subplots(1, 2, figsize=(7.2, 3.5), gridspec_kw=dict(wspace=0.27))
p = F(2, 3)
CL = d['ranges'].get('claims', {})
show_ceiling = CL.get('ceiling', True); show_g = CL.get('g_markers', True)
GDAG = '\u2020' if d['ranges'].get('g_compiled') else ''; GK = set(d['ranges'].get('g_verified_K', range(2, 11)))
for K in Ks:
    col = K_COL[K]
    Ns = sorted(N for (k, N) in R if k == K and N <= XMAX)
    if show_ceiling:
        bN = [N for N in range(0, XMAX + 1) if (2 * p) ** N / math.factorial(K) <= 1.0]
        a1.plot(bN, [float((2 * p) ** N / math.factorial(K)) for N in bN], color=col, lw=1.0, ls=(0, (1.5, 1.8)), zorder=2)
    if Ns:
        ys = [float(R[(K, N)]) for N in Ns]
        a1.plot(Ns, ys, '-', color=col, lw=1.6, zorder=3); a1.scatter(Ns, ys, s=6, color=col, zorder=3, lw=0)
        gk = g[K]
        if show_g and K in GK and (K, gk) in R:
            assert R[(K, gk)] == (2 * p) ** gk / math.factorial(K)
            if (K, gk + 1) in R: assert R[(K, gk + 1)] < (2 * p) ** (gk + 1) / math.factorial(K)
            a1.scatter([gk], [float(R[(K, gk)])], s=34, color=col, edgecolor=INK, lw=1.0, zorder=8)
            a1.annotate(f'g={gk}{GDAG}', (gk, float(R[(K, gk)])), xytext=((-7, 6) if K == 2 else (7, -4)), textcoords='offset points', ha=('right' if K == 2 else 'left'), va=('bottom' if K == 2 else 'top'),
                        fontsize=9, color=INK, path_effects=text_halo(BG, 3), zorder=9)
    if Ns or show_ceiling:
        a1.text(-1.3, float(R[(K, 0)]) if (K, 0) in R else 1 / math.factorial(K), f'K={K}', fontsize=9.5, color=col, va='center', ha='right', fontweight='bold')
    Ns = sorted(N for (k, N) in W if k == K and N <= XMAX)
    if Ns:
        ys = [float(W[(K, N)]) for N in Ns]
        a2.plot(Ns, ys, '-', color=col, lw=1.6, zorder=3); a2.scatter(Ns, ys, s=6, color=col, zorder=3, lw=0)
        a2.text(Ns[-1] + 1.0, ys[-1], f'K={K}', fontsize=9.5, color=col, va='center', ha='left', fontweight='bold')
a1.set_yscale('log'); a1.set_ylim(1.5e-5, 1.4); a1.set_xlim(-7.5, XMAX + 1)
a1.set_xlabel('games N'); a1.set_ylabel('P(correct full order)'); a1.set_title('a  Ranking', fontsize=11.5)
from matplotlib.lines import Line2D
h = ([Line2D([], [], color=MUTED, lw=1.0, ls=(0, (1.5, 2.0)), label='ceiling $(4/3)^N/K!$')] if show_ceiling else []) + \
    ([Line2D([], [], ls='none', marker='o', ms=6, mfc=MUTED, mec=INK, label='g(K): last N on the ceiling')] if show_g else [])
if show_g and GDAG: fig.text(0.07, -0.085, '\u2020 g(K) verified by compiled evaluation', fontsize=9, color=MUTED)
if h: a1.legend(handles=h, loc='lower right', bbox_to_anchor=(1.0, 0.02), fontsize=8, handlelength=1.8, labelcolor=FG)
a2.set_ylim(0, 1.02); a2.set_xlim(-1, XMAX + 6.5)
a2.set_xlabel('games N'); a2.set_ylabel('P(correct winner)'); a2.set_title('b  Winner', fontsize=11.5)
for a in (a1, a2):
    a.grid(axis='y', color=GRID, lw=0.7, zorder=0); a.set_axisbelow(True)
save(fig, 'fig2_success_vs_N')
