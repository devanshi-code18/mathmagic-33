import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sty import ranges, save, math, BASE
from theme import *
import json
from matplotlib.patches import Rectangle
setup(10.5)
rg = ranges()
L = json.load(open(os.path.join(BASE, 'data', 'liar.json')))
ex = {tuple(int(x) for x in k.split(',')): v for k, v in L['exhaustive_search'].items()}
def S(K):   # minimum comparisons to sort K items = ceil(log2 K!) for K <= 11 (classical)
    assert K <= 11
    return math.ceil(math.log2(math.factorial(K)) - 1e-12)
assert [S(K) for K in range(2, 12)] == [1, 3, 5, 7, 10, 13, 16, 19, 22, 26]
Ks = sorted(rg['liar_K']); E = rg['liar_e_max']
claim_cfg = rg.get('liar_claim', 'lower_bound')    # 'lower_bound' | 'exact', or per K: {"3": "exact", "4": "lower_bound"}
def claim(K): return claim_cfg.get(str(K), 'lower_bound') if isinstance(claim_cfg, dict) else claim_cfg
DAG = set(rg.get('S_compiled', []))                # S(K) values verified by compiled evaluation get a dagger
EXC = set(rg.get('exact_compiled', []))            # exact staircases verified by compiled evaluation get a dagger
UP = {3: FR['orange'], 4: FR['lime'], 5: FR['orchid'], 6: FR['yellow'], 7: FR['green'], 8: FR['amber']}
ncol = min(3, len(Ks)); nrow = math.ceil(len(Ks) / ncol)
fig, axs = plt.subplots(nrow, ncol, figsize=(7.2, 3.1 * nrow + 0.2), squeeze=False, gridspec_kw=dict(wspace=0.22 if ncol > 2 else 0.12, hspace=0.42))
for idx, K in enumerate(Ks):
    ax = axs[idx // ncol][idx % ncol]
    Ymax = (K * E + S(K)) * 1.14
    for e in range(E + 1):
        N = K * e + S(K)
        if (K, e) in ex: assert ex[(K, e)] == N, (K, e)
        ax.add_patch(Rectangle((e - 0.36, 0), 0.72, S(K), fc=FR['sky'], ec=INK, lw=0.8))
        for j in range(e):
            ax.add_patch(Rectangle((e - 0.36, S(K) + K * j), 0.72, K, fc=UP.get(K, FR['orange']), ec=INK, lw=0.8))
            ax.text(e, S(K) + K * j + K / 2, f'+{K}', ha='center', va='center', fontsize=8 if len(Ks) <= 2 else 6.5)
        ax.text(e, N + 0.012 * Ymax * 1.5, ('\u2265' if claim(K) == 'lower_bound' else '') + str(N), ha='center', va='bottom', fontsize=10.5 if len(Ks) <= 2 else 8.5, color=RED)
    ax.text(0, S(K) / 2, f'S={S(K)}' + ('\u2020' if K in DAG else ''), ha='center', va='center', fontsize=8 if len(Ks) <= 2 else 6.5, rotation=0 if S(K) >= 5 or len(Ks) <= 2 else 90)
    ax.set_title(f'K = {K}: ' + ('at least ' if claim(K) == 'lower_bound' else 'exactly ') + f'{K}e + {S(K)}' + ('\u2020' if (K in EXC and claim(K) == 'exact') else '') + (' games' if len(Ks) <= 2 else ''), fontsize=11.5 if len(Ks) <= 2 else 10.5)
    ax.set_xlim(-0.6, E + 0.6); ax.set_ylim(0, Ymax); ax.set_xticks(range(E + 1))
    if idx // ncol == nrow - 1 or len(Ks) <= ncol: ax.set_xlabel('upsets allowed, e')
    ax.grid(axis='y', color=GRID, lw=0.6); ax.set_axisbelow(True)
    if idx % ncol == 0: ax.set_ylabel('games needed, $N_K(e)$')
for j in range(len(Ks), nrow * ncol): axs[j // ncol][j % ncol].axis('off')
from matplotlib.patches import Patch
fig.legend(handles=[Patch(fc=FR['sky'], ec=INK, label='S(K): sorting with no upsets'), Patch(fc=UP[Ks[0]], ec=INK, label='+K games for each upset allowed')],
           loc='upper right', bbox_to_anchor=(0.99, 1.0 + 0.03 / nrow), ncol=2, fontsize=9.5)
if (DAG | EXC) & set(Ks): fig.text(0.065, 0.005, '\u2020 checked by compiled evaluation', fontsize=9, color=MUTED)
fig.suptitle('Staircase of upsets', x=0.065, ha='left', y=1.0 + 0.02 / nrow, fontsize=12.5, fontweight='bold')
save(fig, 'fig4_liar_sorting')
