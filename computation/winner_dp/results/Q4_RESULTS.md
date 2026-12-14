# Q4 (phase 3): exact W(10,15), W(10,16); upper-bound mode; below-VB proof sets

## Values (p = 2/3)
| cell | value | decimal | status | run |
|---|---|---|---|---|
| W(10,15) | 895888/2657205 | 0.337154265478 | CHECKED | `wsolve_q4 10 15 40`, 44-thread Linux server, 1 h 40 min, 3.9 GB |
| W(10,16) | 23567898224/67798585575 | 0.347616370225 | CHECKED | `wsolve_q4 10 16 170`, 174-thread AMD EPYC, 1 h 59 min, 18.3 GB |

- Upper side: exact DP (this solver). Lower side: the same value is attained by M5's explicit top-m strategies
  (`computation/bounds`, mode `pdprestr`; W(10,15) also by the replayed tree `strat/W_10_15_m3.json`). Both close M5's
  brackets at the bottom: [.337154, .344210] and [.347616, .365057].
- The same runs reproduce W(10,12) = 4014031/13286025, W(10,13) = 92912/295245, W(10,14) = 817660418/2511058725
  (M3, M5). Full outputs: `values_q4_W_K10_N15.txt`, `values_q4_W_K10_N16.txt`.
- HYPOTHESIS: M5's top-m strategies are optimal at W(10,17), W(9,17), W(9,18), W(10,18) as well (they are at
  W(10,14..16), W(9,14..15)).

## Solver: `src/wsolve_q4.cpp` (+ `q4prune.hpp`, `q4stats.hpp`), from M3's `wsolve_lm.cpp`
Same recursion, canonical form, layers and exact integer values. Changes:
1. Top stored layer (r = 3) filled lazily on first lookup from the r = 4 pass (atomic 64-bit slots; a stored upper
   bound carries the top bit). Only reachable children are evaluated.
2. F(.,3) by `F3pruned`: moves ordered by VB(c1,2) + VB(c2,2) from the state's own statistics and cut once the bound
   cannot beat the best (exact); optional Frechet second-tier bound `F3moveFrechet`.
3. r = 4 pass: moves ordered by VB(.,3) of the children from the parent's statistics, tier-2 child bounds.
4. Candidate lanes for statistics (K >= 9): only players that can still become top contribute.
Build: `g++ -O3 -march=native -std=c++17 -pthread -o wsolve_q4 src/wsolve_q4.cpp`.
Usage as `wsolve_lm`: `wsolve_q4 K N threads outdir workdir`. Env: `Q4_LAZY`, `Q4_PRUNE4`, `Q4_FRECHET`, `Q4_LANES`.
Checked identical to `wsolve_lm` on W(8,13), W(9,13), W(10,12).

### Upper-bound modes
An upper bound on W(K,N) from exact DP above a frontier, with the frontier states bounded instead of solved. Only the
horizon-N value is a bound; smaller horizons in the same run stay exact. All bounds are valid because VB(.,r) is
excessive and coordinatewise nondecreasing, and the Frechet bound brackets the unknown pair-pair statistics.
- `Q4_UBLAZY=1` (recommended, with `Q4_UBFR=1`): layers to G_{N-3} as in the exact run; each top-layer state (r = 3)
  stores an upper bound on F(.,3), computed lazily on first lookup: max over moves of VB(c1,2) + VB(c2,2) from the
  state's own statistics (`F3bounds`); with `Q4_UBFR=1` each move's term is min(that, `F3moveFrechet`)
  (`F3boundTight`). Shrinking children of the r = 4 pass keep their exact stored values. Same memory as the exact
  run, a fraction of its time (no per-move child statistics).
- `Q4_UBTOP=k`: layers only to G_{N-4}, top layer (r = 4) bounded without memo: 1 = Frechet from the state alone;
  2/3 = children bounded by their exact statistics (3: one statistics computation per move, the sibling by
  3(Z0,A0) - (Z1,A1)); 4 = mode 3 with `F3boundTight`; 5 = mode 4 for the growing child, exact stored value for the
  shrinking child. Lower memory (top layer one level down), higher time.

Validation against exact values (K = 10):
| N | exact | UBTOP=3 | UBTOP=4 | UBTOP=5 | UBLAZY | UBLAZY+UBFR |
|---|---|---|---|---|---|---|
| 12 | 4014031/13286025 = 0.3021243 | 0.3028004 | 0.3021256 | exact | 0.3027801 | exact |
| 13 | 92912/295245 | exact | | | | |
| 14 | 817660418/2511058725 = 0.3256238 | | | | 0.3256395 | exact |
| 15 | 895888/2657205 | exact (mode 2) | | | | |

## Final status (phase 3)
CHECKED: W(10,15), W(10,16) (table above). Open, not resumed (the runs below were lost when the machines were
reclaimed; they feed only the notes): M5 brackets W(9,17) [.391708, .406026], W(10,17) [.358217, .385492],
W(9,18) [.402466, .436669], W(10,18) [.368332, .406060]. An upper bound equal to M5's lower bound (explicit top-m
strategy, `computation/bounds` mode `pdprestr`) makes a cell exact: W(9,17) LB 143409095299/366112362105,
W(10,17) LB 218579542336/610187270175, W(9,18) LB 12629815592/31381059609.

Resume (build as above; `T` = threads; `out`, `work` = output and scratch directories; keys go to `work`):
| cell | command | top layer | RAM | disk | est. time (44 threads) |
|---|---|---|---|---|---|
| W(9,17) | `Q4_UBLAZY=1 Q4_UBFR=1 wsolve_q4 9 17 T out work` | G_14 = 3,928,941,686 | ~50 GB | ~75 GB | ~5 h |
| W(10,17) | `Q4_UBLAZY=1 Q4_UBFR=1 wsolve_q4 10 17 T out work` | G_14 ~ 9e9 | ~80 GB | ~150 GB | ~11 h |
| W(10,17), <= 32 GB | `Q4_UBTOP=5 wsolve_q4 10 17 T out work` | G_13 = 1,494,156,692 (r = 4) | ~20 GB | ~30 GB | ~30 h on 174 threads |
| W(9,18) | `Q4_UBLAZY=1 Q4_UBFR=1 wsolve_q4 9 18 T out work` | G_15 ~ 2.4e10 | ~200 GB | ~400 GB | ~20 h |
The solver keeps no checkpoints: run on a machine whose allocation outlasts the estimate. Exact runs (no `Q4_UB*`)
cost several times more (the exact W(9,17) run had not finished its last pass after 8 h on 44 threads).

R tightness (does R(K,N) attain VB?). All R cells for K <= 10 are settled (Theorem C in `lean/liar`, the P4 tables
and below-VB certificates, M5's VB-attaining trees) except these three:
| cell | root slack K!(N+1)/2^N | status |
|---|---|---|
| R(10,26) | 1.46 | NOT VB-attainable: CHECKED (one program, exhaustive refutation; see below); Lean open |
| R(9,22) | 1.99 | open |
| R(10,25) | 2.81 | open |

Chip-game reading of VB attainment: a strategy attains VB iff every leaf has an order within distance 1 and no leaf has
two orders at distance 0. With r games left, an order at distance 0 covers r+1 leaves, one at distance 1 covers one
leaf; the weight w = (r+1)|A0| + |A1| is conserved by every game, and VB is additive at a node iff both children keep
w >= 2^(r-1). `VBT_H=1` orders the games by the smaller child weight (largest first).

R(10,26) refutation: the limited-discrepancy search with `VBT_H=1 VBT_SEED=s VBT_NOISE=350 VBT_LDS=60` searched the
root completely for s = 43 and s = 55 (all additive games refuted at every expanded node; 288,161 states for s = 43,
about 1 h each on one core). Commands:
`VBT_H=1 VBT_SEED=43 VBT_NOISE=350 VBT_LDS=60 VBT_XDUMP=P.txt mmr R 10 26 vbt` (writes the refuted proof set),
then `VBT_MINPROOF=P.txt VBT_XDUMP=Pmin.txt mmr R 10 26 vbt` (re-extracts a smaller proof set).
Proof set: `computation/bounds/q4/proofs/R_10_26.refuted.txt.gz` (170,267 refuted states, lines `r d_0 .. d_44`, M5
canonical form and pair order; sha256 of the uncompressed file starts 11e67d2124b8d84b). Every state in it has, for every
game that keeps VB additive, a child in the set, and the root is in it, so with the state volume bound outside the set
the root value is below VB (the P4 `verifyU_sound` route). The seed-43 run gives an independent set of 170,272 states.
Lean: the P4 checker (`scripts/gen_ubd.py 10 26 0 6 <par> <set>`) is too slow at K = 10 for a proof set of this size:
a 2-state certificate at N = 26 did not finish in 16 min (single thread); at K = 9 a 169-state certificate (R(9,23))
builds in 4.6 min.

R(9,22), R(10,25): no VB-attaining strategy and no complete refutation in about 3.5 h on two 174-thread machines
(limited-discrepancy search to discrepancy 20 / 9 for the longest runs, exhaustive DFS with and without the weight
heuristic, randomized restarts with node limits; before that 4.3M / 1.6M exhaustive states in 5 h). Extending the
R(9,21) VB tree by one game per leaf leaves 1,423,360 of 2,097,152 leaves uncovered, and in the tested part of its tree
11 of 16 depth-12 nodes cannot be completed (exhaustive), so a VB tree for R(9,22), if one exists, starts differently.

`computation/bounds/q4/mmr.c` options: `VBT_LDS=D` (limited discrepancy; tree to argv[7] if found; proof set to
`VBT_XDUMP` if the root is refuted completely), `VBT_XDUMP` (exhaustive DFS: proof set after a refutation),
`VBT_MINPROOF=in` (smaller proof set from a refuted set), `VBT_H`, `VBT_SEED`/`VBT_NOISE` (move order),
`VBT_LIMIT` (node limit for restarts), `VBT_EXT=tree.dat` (one-game extension of a VB tree),
`VBT_LNS=tree.dat VBT_LNSD=D` (keep the top D levels, re-solve below). `json2dat.py K tree.json out.dat` converts a
found tree to the P4 VB-route format (`lean/tables/data/vb/R_K_N.dat`, `scripts/gen_vb.py K N`).

## Below-VB proof sets for the Lean checker (P4)
`computation/bounds/q4/mmr.c` = M5's `mm.c` plus `VBT_DUMP=file` (every state the tightness search expands,
`r d_0 .. d_(NP-1)`, canonical, M5 pair order) and `VBT_XDUMP=file` (after a refutation: refuted states only, one
refuted child per additive game), `VBT_LDS=D` (limited-discrepancy search for a VB-attaining strategy, tree written to
the 7th argument). Build: `gcc -O3 -march=native -o mmr mmr.c` (needs `../cbs.h`); `../creplay.c` replays a tree.
| cell | expanded | proof set | Lean |
|---|---|---|---|
| R(7,20) | 8 | 8 | P4.UBD.belowVB_R_7_20 |
| R(9,23) | 229 | 214 | P4.UBD.belowVB_R_9_23 |
| R(8,19) | 470,765 | 87,463 | P4.UBD.belowVB_R_8_19 |
