# LP2 (Lean phase 2, target P2): three-player winner, remaining T2 items

Pin: Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Model: the shared
`NoisyTournaments/Defs.lean` (LA, artifact 1193356093368443, byte-identical, SHA-256 `a48f5d05…a89e`).
Reused: LA's Bellman DP (`NoisyTournaments/Bellman.lean`: `dp`, `stratVal`, `isOptimal_dp`) and LD's
K = 3 winner files (`MM33LD/W*.lean`: `postW`, `IsOptGame`, `w3_thm4`, `w3_oneGame`), copied verbatim
from their bundles (LA 1490939085704539, LD 1738533881198211). New files: `MM33P2/*.lean`.

Axioms: every theorem below prints `[propext, Classical.choice, Quot.sound]` (kernel proof, no
`native_decide`, no `sorry`): `lake env lean Axioms.lean` (output in `axioms.txt`).

Notation: players `A = 0, B = 1, C = 2`; `q = 1 - p`; `x = p/q` (odds). `postW p t ω y` =
`Σ_{σ : y on top} P(ω|σ)` (LD), exactly the leaf contribution to `successW`.

| id | English statement (as formalized) | Lean name | file |
|---|---|---|---|
| P2(a) Lemma 1 | For every horizon-`N` strategy, path `ω`, `p ∈ (0,1)` (any ordered field) and distinct players `y, z, v`: `P(y best | ω) = postW y / Σ_σ P(ω|σ) = π_yz π_yv / (1 - (π_AB π_BC π_CA + π_BA π_CB π_AC))`, where `π_ij = L(i,j)/(L(i,j)+L(j,i))`, `L(i,j) = p^(wins of i over j on ω) q^(wins of j over i)` | `MM33P2.lemma1` | MM33P2/Duel.lean |
| P2(a) | `π_ij = σ(d_ij)`, `σ(k) = x^k/(1+x^k)`, `x = p/q`, `d_ij` = net wins of `i` over `j` (integer power) | `MM33P2.piW_eq_sig` | MM33P2/Duel.lean |
| P2(a) duel model | Duel model (`Cfg` = 8 orientations of the duels AB, AC, BC, uniform prior; a game `i–j` is won by the player the duel favours with probability `p`; guess `y` correct iff `y` is favoured in both of its duels, so cyclic configurations lose): the posterior of each duel is `π_ij`, and the posterior that `y` is favoured in both duels is `π_yz π_yv` (independent duels) | `MM33P2.duel_posterior` | MM33P2/Duel.lean |
| P2(a) Cor 1 | For every strategy and every `p ∈ (0,1)`: `successW p t = (4/3)·successD p t` (shared model vs duel model) | `MM33P2.successW_eq_duel` | MM33P2/Duel.lean |
| P2(a) Cor 1 | `P_W(3,N) = (4/3) max E[max of products]`: for every `p ∈ (0,1)`, `N`, `v`: `IsOptimalW p 3 N v ↔ (∀ t, (4/3)·duelVal p t ≤ v) ∧ ∃ t, (4/3)·duelVal p t = v`, `duelVal p t = Σ_ω PD(ω) · max_y π_yz π_yv`, `PD` = duel-model probability of the result sequence | `MM33P2.w3_duel_reduction` | MM33P2/Duel.lean |
| P2(b) | For `k ≥ 3`, `θ_k ∈ (1,2)` is a root of `x^(k-1) = x^(k-2) + … + x + 1` and of `h_k(x) = x^k − 2x^(k−1) + 1`, and is the only root of the first equation in `(1, ∞)` | `MM33P2.theta_kbonacci` | MM33P2/Theta.lean |
| P2(b) | For `x > 1`, `k ≥ 3`: `h_k(x) ≤ 0 ↔ x ≤ θ_k` (and strict) | `MM33P2.hk_nonpos_iff` | MM33P2/Theta.lean |
| P2(b) | `θ_k` is strictly increasing in `k ≥ 3` (referee's fix, via `φ_{k} = φ_{k-1} + x^(-k)`) and `θ_k → 2` (via `2 − θ_k = θ_k^(1−k)`) | `MM33P2.theta_strictMonoOn`, `MM33P2.theta_tendsto` | MM33P2/Theta.lean |
| P2(b) accumulation | With `p_k = θ_k/(1+θ_k)`: `1/2 < p_k < 2/3`, `p_k` strictly increasing, `p_k → 2/3`, and after `A` beat `B` in each of the first `k ≥ 3` games (LD's `allAB k`), with one game left, for every `p ∈ (1/2,1)`: if `p ≤ p_k` every game is an optimal last game, if `p > p_k` exactly `A–C` is (LD's `IsOptGame`; uses LD's `w3_thm4`). So the switch points of the optimal last game accumulate at `p = 2/3` | `MM33P2.w3_switch_points_accumulate` | MM33P2/Theta.lean |
| P2(b) | For `k = 1, 2`: `A–C` is the unique optimal last game for every `p ∈ (1/2,1)` (no switch) | `MM33P2.w3_no_switch_small` | MM33P2/Theta.lean |
| P2(c) Thm 9 | K = 3 winner. At every win-count state `w`, with `r + 1` games left, the set of optimal first games (`optFirst`: games `e` whose value `dp r (w+e) + dp r (w−e)` equals `dp (r+1) w`) is the same for all `p, p' ∈ (0,1)` with `p/q, p'/q' > 2^(r+2)`; i.e. with `r` games left the set is the same for all `p/q > 2^(r+1)` | `MM33P2.w3_thm9` | MM33P2/Thm9.lean |
| P2(c) Thm 9, r = 0 | The set of optimal final guesses at every state is the same for all `p/q > 2` | `MM33P2.w3_thm9_guess` | MM33P2/Thm9.lean |
| P2(c) semantics | `e ∈ optFirst p r w` iff some `(r+1)`-game continuation from `w` that starts with `e` attains `dp (r+1) w`, the maximum over all continuations (`stratVal_le_dp`) | `MM33P2.mem_optFirst_iff` | MM33P2/Thm9.lean |
| P2(c) general | Any `K ≥ 2`, any objective with at most `C ≥ 1` correct orders per guess: optimal first-game sets constant for `p/q > C·2^(r+1)` (`r+1` left), guesses for `p/q > C`; the value is a fixed polynomial in `p/q` with natural coefficients summing to `≤ C·2^r` on `p/q > C·2^r` | `MM33P2.thm9_optFirst`, `MM33P2.thm9_optGuess`, `MM33P2.dp_poly` | MM33P2/Thm9.lean |
| P2(c) corollary | `P_W(3,N)` is one polynomial for `p/q > 2^(N+1)`: one fixed strategy `t` is optimal for all such `p`, with `successW p t = (1/6) q^N M(p/q)` for one polynomial `M` (general K: `optimal_high_odds`) | `MM33P2.w3_high_odds` | MM33P2/Thm9.lean |
| P2(c) lemma | Two polynomials with natural coefficients summing to `≤ c` (`c ≥ 1`) are equal or one is strictly smaller at every `x > c` | `MM33P2.cmp_const` | MM33P2/Thm9.lean |
| P2(d) liar | Picking the best of 3 against `e` lies needs exactly `3e + 2` games: for all `e, N`, some horizon-`N` strategy guesses the best player of `σ` on every path with at most `e` upsets of `σ`, for every `σ`, iff `3e + 2 ≤ N`; `liarPickNumber 3 e = 3e + 2` | `MM33P2.liarPickable_three_iff`, `MM33P2.liarPickNumber_three` | MM33P2/LiarWin.lean |
| P2(d) liar (parts) | Upper bound: the loss-counting strategy `ub` (play two players with `≤ e` losses) works for `N ≥ 3e+2`. Lower bound (adversary, `key_step`): every strategy with `N ≤ 3e+1` games fails | `MM33P2.ub_picks`, `MM33P2.not_picks_of_le` | MM33P2/LiarWin.lean, MM33P2/LiarKey.lean |
| P2(d) Prop 6 | For `N ≥ 2`, `e = ⌊(N−2)/3⌋`: some strategy `t` is optimal for every `p ∈ (0,1)` with `p/q > 2^(N+1)`; `successW p t = (1/6) Σ_{j≤N} a_j p^(N−j) q^j` with `a_j` = #(order, path) pairs with `j` upsets whose guess is that order's winner; every strategy optimal for all `p` beyond some odds has the same `a_j`; and `a_j = 6·C(N,j)` for `j ≤ e`, `a_(e+1) < 6·C(N,e+1)` | `MM33P2.w3_prop6` | MM33P2/Prop6.lean |
| P2(d) aux | `#{ω : σ has j upsets on ω} = C(N,j)` for every strategy and order; `a_j ≤ 6·C(N,j)`; `LiarPicks e t ↔ ∀ j ≤ e, a_j(t) = 6·C(N,j)`; success polynomial | `MM33P2.card_upsets_eq`, `MM33P2.acoef_le`, `MM33P2.liarPicks_iff_acoef`, `MM33P2.successW_eq_acoef` | MM33P2/Prop6.lean |

Not yet in this bundle: P2(e) (p = 2/3 is a breakpoint of P_W(3,N) for N = 9..36), in progress.
