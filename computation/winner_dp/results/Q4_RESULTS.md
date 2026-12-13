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

### Upper-bound mode (`Q4_UBTOP`)
Stores layers only to G_{N-4}; the top layer (r = 4, horizon N only) gets an upper bound instead of the exact value;
all layers above are exact DP. Smaller horizons in the same run stay exact.
- `Q4_UBTOP=1`: Frechet bound from the state's statistics alone (loose: W(10,13) UB 0.3298 vs 0.3147).
- `Q4_UBTOP=2`/`3`: each child c (r = 3) bounded by max_q VB(c_q1,2) + VB(c_q2,2) from c's exact statistics
  (mode 3: one statistics computation per move, the sibling's by 3(Z0,A0) - (Z1,A1)). Valid because VB is excessive.
  UB = exact value at W(10,13) and W(10,15); UB 108621382/358722675 > exact at W(10,12).
- Running: W(10,17) in mode 3 (174 threads, about 18 h). An upper bound equal to M5's lower bound
  218579542336/610187270175 would make W(10,17) exact.

## Below-VB proof sets for the Lean checker (P4)
`computation/bounds/q4/mmr.c` = M5's `mm.c` plus `VBT_DUMP=file` (every state the tightness search expands,
`r d_0 .. d_(NP-1)`, canonical, M5 pair order) and `VBT_XDUMP=file` (after a refutation: refuted states only, one
refuted child per additive game). Build: `gcc -O3 -march=native -o mmr mmr.c` (needs `../cbs.h`).
| cell | expanded | proof set | Lean |
|---|---|---|---|
| R(7,20) | 8 | 8 | P4.UBD.belowVB_R_7_20 |
| R(9,23) | 229 | 214 | P4.UBD.belowVB_R_9_23 |
| R(8,19) | 470,765 | 87,463 | sent to P4 |
