# Q4 additions (agent Q4, Math Magic #33 phase 3): four or more players

All statements use the shared model (LA's `NoisyTournaments/Defs.lean`). `NoisyTournaments/VolumeBound.lean`
is LA's file from `lean/tables`, copied verbatim (volume bound `vb_R`, `topSum`, path-counting lemmas).
Library `MM33Q4` (`lakefile.toml`). Backend: kernel only (no `native_decide`); audit `axioms_q4.txt`
(`lake env lean AxQ4.lean`): every theorem below depends on `[propext, Classical.choice, Quot.sound]`.

## Theorem C (volume-bound obstruction)
- `NoisyTournament.Q4.vb_R_strict` (`MM33LC/VBObstruction.lean`): for `1/2 < p < 1`, `2 ≤ K`,
  if `K! * Σ_{i ∈ range (e+1)} C(N,i) ≤ 2^N` and `¬ LiarSorts e t`, then
  `successR p t < (K!)⁻¹ * topSum p K! N (2^N)` (the volume bound of `vb_R`, strictly).
- `vb_R_obstruction`: same with `N < liarNumber K e` for every horizon-`N` strategy `t`.
- `vb_R_obstruction'`: same with `N < K * e + sortingNumber K` (via `liar_lower`).
- `vb_R_obstruction_large`: if `r ≥ 1`, `(r+1)^K ≤ 2^K r^(K-1)`, `K! ((r+1)^K)^q0 ≤ (2^K r^(K-1))^q0`
  and `K ≤ sortingNumber K`, then the strict bound holds for every `N ≥ K * q0` (with `e = ⌊N/K⌋`; uses
  `binom_tail_le`: `r^(N-m) Σ_{i ≤ m} C(N,i) ≤ (r+1)^N`).
- `vb_R_strict_K3` … `vb_R_strict_K10` (`MM33LC/VBObstructionCells.lean`): for every `1/2 < p < 1`, every
  `N ≥ W_K + 1` and every horizon-`N` ranking strategy `t`, `successR p t` is strictly below the volume
  bound, with `W_3..W_10 = 12, 13, 13, 16, 20, 19, 23, 26`. (Finitely many horizons by explicit `e` and
  `decide`, the rest by `vb_R_obstruction_large`; sorting-number lower bounds from `2^d < K!`.)
- `vb_R_strict_K3_inner` … `vb_R_strict_K7_inner`: the strict bound also at the obstructed horizons inside
  the window: K=3: N=8, 11; K=4: 8, 11, 12; K=5: 11; K=6: 14, 15; K=7: 17, 18, 19 (K=8,9,10: none).
  So for K ≤ 10 the volume bound can only be attained at the free horizons
  K=3: 1–7, 9, 10, 12; K=4: 1–7, 9, 10, 13; K=5: 1–10, 12, 13; K=6: 1–13, 16; K=7: 1–16, 20;
  K=8: 1–19; K=9: 1–23; K=10: 1–26.
- Proof: the success is `(K!)⁻¹ Σ_j a_j p^(N-j)(1-p)^j` with `a_j` the correctly named (order, path) pairs at
  `j` upsets; LA's prefix inequality `Σ_{j<k} a_j ≤ min(2^N, K! Σ_{i<k} C(N,i))` is strict at `k = e+1`
  for a strategy that misnames a pair at `≤ e` upsets, and Abel summation (`abel_range`,
  `sum_mul_lt_of_prefix`) with strictly decreasing weights gives the strict inequality.

## Theorem A (high p: order of contact)
- `NoisyTournament.Q4.one_sub_successR_le_of_liarSorts` (`MM33LC/HighP.lean`): if `LiarSorts e t`, then
  `1 - successR p t ≤ Σ_{j ≤ N} [e < j] C(N,j) p^(N-j) (1-p)^j` (`0 ≤ p ≤ 1`).
- `one_sub_successR_ge_of_not_liarSorts`: if `¬ LiarSorts e t` and `e ≤ N`, then
  `(K!)⁻¹ p^(N-e) (1-p)^e ≤ 1 - successR p t` (`1/2 ≤ p ≤ 1`).
- `successR_lt_of_not_liarSorts`: if `LiarSorts e t'`, `¬ LiarSorts e t`, `e ≤ N` and
  `K! 2^N (1-p) < p`, then `successR p t < successR p t'` (so every optimal strategy at such `p` corrects
  `e` lies).
- `highP_order`: if `LiarSortable K e N`, `N < liarNumber K (e+1)` and `e + 1 ≤ N`, then for
  `1/2 ≤ p ≤ 1` some strategy errs with probability at most the tail `P(Bin(N,1-p) > e)` and every strategy
  errs with probability at least `(K!)⁻¹ p^(N-e-1) (1-p)^(e+1)`; i.e. `1 - P*_R = Θ((1-p)^(e+1))` as
  `p → 1`, `e = max {e : N_K(e) ≤ N}` (`= ⌊(N - S(K))/K⌋` for `K ≤ 8` and `e ≤ 1` for `K = 9, 10` by
  the liar project).

## Theorem B (p near 1/2: first-order expansion)
- `NoisyTournament.Q4.success_first_order` (`MM33LC/NearHalf.lean`): for any objective `correct`, any
  horizon-`N` strategy `t` and `1/2 ≤ p ≤ 1`,
  `|success correct p t - c0 t - (2p-1) c1 t| ≤ 4^N (2p-1)^2`, where
  `c0 t = (K!)⁻¹ Σ_{(σ,ω) correct} 2^(-N)` and `c1 t = (K!)⁻¹ Σ_{(σ,ω) correct} 2^(-N) (N - 2·upsets σ ω)`.
- `c0_rank`: `c0 = (K!)⁻¹` for every ranking strategy; `c0_winner` (`0 < K`): `c0 = K⁻¹` for every winner
  strategy.
- `success_lt_of_c1_lt`: if `c0 t = c0 t'` and `2·4^N (2p-1) < c1 t' - c1 t` (`1/2 < p ≤ 1`), then
  `success p t < success p t'`. So for `p` close enough to `1/2` every optimal strategy maximizes `c1`.
- Supporting lemmas: `pow_first_order` (`|(1+ε)^a (1-ε)^b - (1 + (a-b)ε)| ≤ 4^(a+b) ε²`, `0 ≤ ε ≤ 1`),
  `pathProb_first_order`.
- Interpretation (hand, referee-checked, not in Lean): with the Bayes guess,
  `c1 = (1/K!) E[max_s S_s(d)] = (1/K!)(N - 2E[u_min])` for ranking and `c1 = (1/K) E[max_x net_x]` for the
  winner, where `E` is over fair-coin results. The winner identity uses
  `Σ_{s: top x} (2 a_s - N) = (K-1)! net_x`.
