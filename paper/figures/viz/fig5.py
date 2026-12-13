import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sty import load, save, F, math, flog
from theme import *
setup(10)
d, R, W = load()
rg = d['ranges']; CL = rg.get('claims', {})
p = 2 / 3; q = 1 - p; LR = math.log(p / q)
def C(K): a = 1 / K; return -math.log(p ** a * q ** (1 - a) + p ** (1 - a) * q ** a)
# Lean statements (coordinator, 2026-12-13), natural logs:
#  LE.shared_winner_error_lower / LE.shared_ranking_error_lower:  1-P >= exp(-N C - log(p/q)(1 + K sqrt(N+1))) / K!
#  LE.Forest.winner_error_upper:  1-P_forest <= (N+1) 4^L (p/q)^((K-2)/K) exp(-N C),  L = K(K-1)/2
def lnLower(K, N): return -N * C(K) - LR * (1 + K * math.sqrt(N + 1)) - math.log(math.factorial(K))
def lnUpper(K, N): return math.log(N + 1) + (K * (K - 1) / 2) * math.log(4) + ((K - 2) / K) * LR - N * C(K)
#  LE.Ranking.ranking_error_upper (minimum-adjacent-margin rule):  1-P_R <= [1 + L(N+1)^2]^L exp(log(p/q)(L-1)/K) exp(-N C)
def lnUpperR(K, N):
    L = K * (K - 1) / 2
    return L * math.log(1 + L * (N + 1) ** 2) + LR * (L - 1) / K - N * C(K)
SHOW_RU = CL.get('ranking_error_upper_bound', False)
Ks = rg.get('fig5_K', [3, 4, 5]); K0 = rg.get('fig5_K_main', 3); NMAX = rg.get('fig5_NMAX', 600); NMAXR = rg.get('fig5_NMAX_ranking', 2000)
L10 = math.log(10)
fig, axs = plt.subplots(2, 2, figsize=(7.2, 6.0), gridspec_kw=dict(wspace=0.55, hspace=0.55))
(a1, a2), (a3, a4) = axs
def band(ax, Nmax, lnlo, lnup, label_up):
    Ns = np.arange(0, Nmax + 1)
    lo = np.array([lnlo(n) for n in Ns]) / L10
    ax.plot(Ns, lo, color=INK, lw=1.5)
    ax.text(0.34 * Nmax, lnlo(0.34 * Nmax) / L10 - 2.5, 'any strategy\n(lower bound)', fontsize=8.5, ha='right', va='top')
    if lnup is not None:
        up = np.minimum(np.array([lnup(n) for n in Ns]) / L10, 0.0)
        ax.fill_between(Ns, lo, up, color=FR['orange'], alpha=0.45, lw=0)
        ax.plot(Ns, up, color=INK, lw=1.5, ls=(0, (4, 2)))
        xl = 0.74 * Nmax
        ax.text(xl, min(lnup(xl) / L10, 0) + 1.0, label_up, fontsize=8.5, ha='left', va='bottom')
        xm = 0.36 * Nmax
        ax.text(xm, (lnlo(xm) / L10 + min(lnup(xm) / L10, 0)) / 2 + 3, 'best\npossible\nerror', fontsize=8.5, ha='center', va='center', color=MUTED)
band(a1, NMAX, lambda n: lnLower(K0, n), lambda n: lnUpper(K0, n), 'forest strategy\n(upper bound)')
band(a2, NMAXR, lambda n: lnLower(K0, n), (lambda n: lnUpperR(K0, n)) if SHOW_RU else None, 'margin rule\n(upper bound)')
def rates(ax, lnup):
    for K in Ks:
        col = K_COL[K]
        xs = np.unique(np.round(np.logspace(2, 7, 300)).astype(int))
        ru = np.array([-lnLower(K, n) / n for n in xs]); ax.plot(xs, ru, color=col, lw=1.4)
        if lnup is not None:
            rl = np.array([-lnup(K, n) / n for n in xs])
            ax.fill_between(xs, np.maximum(rl, 0), ru, color=col, alpha=0.22, lw=0)
            ax.plot(xs, np.maximum(rl, 0), color=col, lw=1.4, ls=(0, (4, 2)))
        ax.axhline(C(K), color=col, lw=0.9, ls=':')
        ax.text(1.4e7, C(K), f'K={K}: {C(K):.4f}', color=col, fontsize=8.5, va='center', fontweight='bold')
    ax.set_xscale('log'); ax.set_xlabel('games N'); ax.set_ylabel('\u2212ln(error) / N'); ax.set_ylim(0, 0.1); ax.set_xlim(100, 1e7)
rates(a3, lnUpper)
rates(a4, lnUpperR if SHOW_RU else None)
# preview only: computed errors (not Lean-verified), drawn only if present in the active ranges; checked against the bounds
for T, ax, up in ((W, a1, lnUpper), (R, a2, lnUpperR if SHOW_RU else None)):
    for K in Ks:
        pts = sorted(n for (k, n) in T if k == K)
        for n in pts:
            le = flog(1 - T[(K, n)])
            assert lnLower(K, n) <= le + 1e-12, ('lower bound violated', K, n)
            if up is not None: assert le <= up(K, n) + 1e-12, ('upper bound violated', K, n)
        pts = [n for n in pts if K == K0]
        if pts:
            ax.scatter(pts, [flog(1 - T[(K, n)]) / L10 for n in pts], s=6, color=FR['red'], edgecolor=INK, lw=0.3, zorder=5,
                       label='computed optimum (preview only)')
for ax, curve, Nm in ((a1, lambda n: lnUpper(K0, n), NMAX), (a2, lambda n: lnLower(K0, n), NMAXR)):
    x0, x1 = 0.55 * Nm, 0.75 * Nm; y0 = (curve(x0) / L10 - 7.0) if ax is a1 else (curve(x0) / L10 + 9.0)
    ax.plot([x0, x1, x1], [y0, y0, y0 - C(K0) * (x1 - x0) / L10], color=RED, lw=1.0)
    ax.text(x1 + 0.02 * Nm, y0 - C(K0) * (x1 - x0) / L10 / 2, f'slope\n$-C_{{1/{K0}}}$', ha='left', va='center', fontsize=8.5, color=RED)
for ax, t in ((a1, f'(a) Winner, K = {K0}'), (a2, f'(b) Ranking, K = {K0}'), (a3, '(c) Winner: error rate'), (a4, '(d) Ranking: error rate')):
    ax.set_title(t, fontsize=10.5)
for ax, Nm, ylo in ((a1, NMAX, -42), (a2, NMAXR, -100)):
    ax.set_xlabel('games N'); ax.set_xlim(0, Nm * 1.12)
    ax.yaxis.set_major_formatter(matplotlib.ticker.FuncFormatter(lambda v, _: f'$10^{{{int(v)}}}$'))
    ax.grid(axis='y', color=GRID, lw=0.6); ax.set_axisbelow(True); ax.set_ylim(ylo, 0.5)
    ax.set_ylabel('error, 1 \u2212 P')
for ax in (a1, a2):
    if ax.get_legend_handles_labels()[0]: ax.legend(loc='lower right', fontsize=7.5, handletextpad=0.2, borderaxespad=0.2)
from matplotlib.lines import Line2D
h = [Line2D([], [], color=INK, lw=1.5, label='lower bound (any strategy)'), Line2D([], [], color=INK, lw=1.5, ls=(0, (4, 2)), label='upper bound (explicit strategy)'),
     Line2D([], [], color=INK, lw=0.9, ls=':', label='shared rate $C_{1/K}(2/3)$')]
fig.legend(handles=h, loc='upper center', ncol=3, bbox_to_anchor=(0.5, 0.985), fontsize=9)
save(fig, 'fig5_exponent')
print('fig5 ok', {K: round(C(K), 5) for K in Ks})
