# LP2 (Lean phase 2, target P2): three-player winner, remaining T2 items

Pin: Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Model: the shared
`NoisyTournaments/Defs.lean` (LA, artifact 1193356093368443, byte-identical, SHA-256 `a48f5d05…a89e`).
Reused: LA's Bellman DP (`NoisyTournaments/Bellman.lean`: `dp`, `stratVal`, `isOptimal_dp`) and LD's
K = 3 winner files (`MM33LD/W*.lean`: `postW`, `IsOptGame`, `w3_thm4`, `w3_oneGame`), copied verbatim
from their bundles (LA 1490939085704539, LD 1738533881198211). New files: `MM33P2/*.lean`.

Axioms (`lake env lean Axioms.lean`, output in `axioms.txt`): every theorem prints
`[propext, Classical.choice, Quot.sound]` (kernel proof, no `native_decide`, no `sorry`) except the P2(e)
breakpoint instances `w3_breakpoint_N` and their summary `w3_breakpoint_two_thirds`, which add their own
compiled-evaluation axiom `w3_breakpoint_N._native.native_decide.ax_1_1` (our table check) and LA's
`NoisyTournament.Tables[.Ext].hDP_W3_*._native.native_decide.ax_1_1` (LA's verified optimum at 2/3).
The checker soundness and the analytic reduction (`checkT_sound`, `breakpoint_of_check`) are kernel.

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

| P2(e) | For every `N` with `9 ≤ N ≤ 36`: the optimal winner probability `P_W(3,N)` as a function of `p` (`Vfun N p = (1/3!)·dp N 0`, the optimum by LA's Bellman theorem) is not differentiable at `p = 2/3`, and there is no polynomial `R` and `ε > 0` with `IsOptimalW p 3 N (R(p))` for all `|p − 2/3| < ε`: `p = 2/3` is a breakpoint of `P_W(3,N)`. **native_decide** (per N) | `MM33P2.w3_breakpoint_two_thirds`, `MM33P2.w3_breakpoint_9` … `MM33P2.w3_breakpoint_36` | MM33P2/BreakAll.lean, MM33P2/BreakA..D.lean |
| P2(e) reduction (kernel) | If `hDP N 0 = hval` and `fullCheck N hval T₁ T₂ = true` then the breakpoint statement holds. `fullCheck`: both tables pass `checkT`, both policy strategies (games read from the tables) have success `hval/(6·3^N)` at `p = 2/3` (the optimum, by LA's `isOptimal_hDP`), and the derivatives of their success polynomials at `2/3` differ | `MM33P2.breakpoint_of_check` | MM33P2/Break.lean |
| P2(e) criterion (kernel) | If `V ≥ f₁, f₂` everywhere, `f₁(p₀) = f₂(p₀) = V(p₀)` and `f₁'(p₀) ≠ f₂'(p₀)` then `V` is not differentiable at `p₀`; a function not differentiable at `p₀` is not `IsOptimalW`-equal to a polynomial near `p₀` | `MM33P2.not_differentiable_of_two`, `MM33P2.not_poly_of_not_diff` | MM33P2/Break.lean |
| P2(e) checker (kernel) | Soundness of the profile-table checker: every entry of an accepted table is the count vector of the exponents of the policy strategy read from the table; `a_j` of a policy strategy = count of exponent `N − j` | `MM33P2.checkT_sound`, `MM33P2.acoef_polStrat` | MM33P2/Check.lean, MM33P2/Policy.lean |
| OQ2 | No finite threshold description of the optimal K = 3 winner policy below `p = 2/3`: for every `p₀ < 2/3`, the set of `p ∈ (p₀, 2/3)` that are switch points of the optimal last game (`LastGameSwitch p`: at some leaf of some strategy, whether a fixed game is an optimal last game changes in every neighbourhood of `p` inside `(1/2,1)`) is infinite; equivalently no finite set contains them all | `MM33P2.w3_no_finite_threshold`, `MM33P2.w3_no_finite_threshold'` | MM33P2/Switch.lean |
| OQ2 | Each `p_k = θ_k/(1+θ_k)`, `k ≥ 3`, is a last-game switch point (state "A beat B k times", game B–C); there is no last-game switch point in `(2/3, 1)` (LD's Thm 8(b)) | `MM33P2.pk_switch`, `MM33P2.w3_no_switch_above` | MM33P2/Switch.lean |

| P2(e) extended | The same for every `N` with `9 ≤ N ≤ 62` (LA's verified W3 tables reach 62). **native_decide** (per N). Separate target: `lake build MM33P2.BreakAll62` (about 2 h 15 min, up to 16 GB for N = 61, 62); axioms in `axioms_ext.txt` | `MM33P2.w3_breakpoint_two_thirds_62`, `MM33P2.w3_breakpoint_37` … `MM33P2.w3_breakpoint_62` | MM33P2/BreakAll62.lean, MM33P2/BreakE..L.lean |

How P2(e) is computed: for each N, `buildT N 1` and `buildT N 2` (unverified builder, `MM33P2/Build.lean`)
run a lexicographic DP at `x = p/q = 2` in dual numbers (value, slope) over net states and keep, among
the value-optimal games/guesses, the largest (mode 1) or smallest (mode 2) slope; they store the policy and
the exponent count vectors. The kernel-proved checker re-verifies every table entry; the value check
compares with LA's verified `hDP N 0`; the slope check is an exact rational inequality. Resources: all 28
instances build in about 9 minutes, at most 7.5 GB per Lean process (N = 36: about 70 s).
