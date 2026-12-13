# LD: K = 3 ranking, verified theorems

Pin: Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Model: the shared
`NoisyTournaments/Defs.lean` (LA, artifact 1193356093368443), copied verbatim. All values over any
linearly ordered field `F` (`ℚ`, `ℝ`). No `sorry`, no new axioms, no `native_decide`. All audited
declarations use only `[propext, Classical.choice, Quot.sound]` or a subset (`lake env lean Audit.lean`, snapshot `axioms.txt`).
All finite case checks are kernel `decide` or `omega`.

Players `A = 0, B = 1, C = 2`. For an order `σ` and a state (net wins `d`), `S_σ` = (games
consistent with `σ`) - (games inconsistent with `σ`) = `t - 2·upsets(σ)`, so
`P(results | σ) = p^((t+S_σ)/2) q^((t-S_σ)/2)`. Margin of game `{i,j}` (`marginO`, in S-units =
2 × upsets): `|max{S_σ : i above j in σ} - max{S_σ : j above i in σ}|`; it is 0 iff two
maximum-likelihood orders disagree on the game, else twice the upset gap between the leading order
and the best order across the game (NOT the smallest `|d_ij|`).

| id | English statement (as formalized) | Lean name | file | axioms |
|---|---|---|---|---|
| k3 | Thm 6. For every `p ∈ (1/2,1)` and every `N`, every horizon-`N` strategy that plays a minimum-margin game at every node (any tie-breaking) and guesses a maximum-likelihood order at every leaf attains the optimum over all horizon-`N` strategies (exactly `N` games, the shared `Strategy`); `IsOptimalR p 3 N (successR p t)` | `MM33K3.k3_minMargin_optimal` | MM33LD/Thm6.lean | std 3 |
| k3 | Such a strategy exists (`mmTree N 0`: first min-margin game in the order A–C, A–B, B–C; MLE leaf guess); the tree does not depend on `p` | `MM33K3.k3_minMargin_exists` | MM33LD/Thm6.lean | std 3 |
| k3 | `IsOptimalR p 3 N (optR3 p N)`, `optR3 p N = (1/6)·V_N(0)` with the Bellman value `VT` | `MM33K3.k3_isOptimalR` | MM33LD/Thm6.lean | std 3 |
| k3 | Thm 6, state version. At every state (any net-win vector `d = (d_AB, d_AC, d_BC)`, reachable or not), for every number `r+1` of games left and every nondecreasing leaf payoff `ψ` of `S* = max_σ S_σ` (e.g. `max_σ P(results|σ)`, or the indicator "decoded within `e` upsets"), playing any minimum-margin game and then the min-margin strategy is at least as good as every strategy with `r+1` games | `MM33K3.k3_minMargin_optimal_state` | MM33LD/Thm6.lean | std 3 |
| k3 (aux) | Thm 6' (relaxed 4-split model, coordinates `w = (S_ABC, S_ACB, S_BAC)`): every minimum-margin split is optimal, every `r`, every state of equal parity, every nondecreasing `ψ` | `MM33K3.relaxed_opt` | MM33LD/Relaxed.lean | std 3 |
| k3exact | Exact-value recursion (D-process). For every nondecreasing payoff `ψ` of `S*` and every sorted state `s = (x ≥ y ≥ z ≥ 0)` of equal parity, the optimal value with `r` games left equals the sum of `ψ(top)` over the leaves of the D-process tree: from `(x,y,z)` the two children are `sort|·|(x+1, y-1, z-1)` and `sort|·|(x-1, y+1, z+1)` (split the top two, third moving with the second); i.e. `F_{r+1}(s) = F_r(child₁) + F_r(child₂)`, `F_0(s) = ψ(x)` | `MM33K3.VR_Dsum` | MM33LD/DProcess.lean | std 3 |
| k3exact | `optR3 p N = (1/6) Σ_{leaves l of the N-step D-process from 0} ψN(top l)` for `p ∈ (1/2,1)` | `MM33K3.optR3_eq_Dsum` | MM33LD/DProcess.lean | std 3 |
| k3exact | The K = 3 optimum is one polynomial in `p`: for every `N` and every `p ∈ (1/2,1)`, `P*_R(3,N) = (1/6) Σ_{j=0}^{N} c_N(j) p^(N-j) (1-p)^j` where `c_N(j) = cK N j` = number of D-process leaves whose leading order has `j` upsets (integers, independent of `p`); `optR3 p N` is the optimum by `k3_isOptimalR` | `MM33K3.optR3_poly` | MM33LD/DProcess.lean | std 3 |
| k3exact | At `p = 2/3`: `optR3 (2/3) N = numer N / (6·3^N)` for every `N`, `numer` computed by the compressed layer recursion (`layer`, `stepW`), proved equal to the D-process sum | `MM33K3.optR3_two_thirds`, `MM33K3.k3_value_two_thirds` | MM33LD/DProcess.lean, MM33LD/Table.lean | std 3 |
| k3table | Exact values `IsOptimalR (2/3 : ℚ) 3 N (tblR[N] / (6·3^N))` for every `N ≤ 40`; the 41 numerators are kernel-evaluated (`decide +kernel`, no `native_decide`); reduced fractions for `N = 0..20` as separate theorems (e.g. `N = 7: 2992/6561`, `N = 12: 909184/1594323`, `N = 20: 7305656320/10460353203`) | `MM33K3.k3_table`, `MM33K3.numer_table`, `MM33K3.k3R_0` … `MM33K3.k3R_20` | MM33LD/Table.lean | std 3 (`numer_table`: `[propext]`) |
| k3zero | `c_N(j) ≤ 6·C(N,j)` for all `N, j` (`6·C(N,j)` = number of (order, result sequence) pairs with exactly `j` upsets of that order, `Dsum_exact`) | `MM33K3.cK_le` | MM33LD/Threshold.lean | std 3 |
| k3zero | Zero-loss threshold: for `j ≤ N`, `c_N(j) = 6·C(N,j)` iff `3j + 3 ≤ N` (i.e. `j ≤ (N-3)/3`), `c_N` the coefficients of `optR3_poly` | `MM33K3.k3_zero_loss_iff` | MM33LD/Threshold.lean | std 3 |
| k3zero (aux) | every leaf of the `N`-step D-process has `3·mid ≤ N + 4` (potential `x + 2y - 4 + 2[y=z] + 2[y=0]`) | `MM33K3.mid_bound` | MM33LD/Threshold.lean | std 3 |
| liarK3 | Thm 4 (upper bound, direct). If `N ≥ 3e + 3`, the min-margin strategy with MLE guesses (`mmTree N 0`) satisfies `LiarSorts e`: its leaf guess equals `σ` for every `σ` and every path with at most `e` upsets of `σ` | `MM33K3.k3_liar_upper` | MM33LD/Liar.lean | std 3 |
| liarK3 | Thm 4' (lower bound). If `N ≤ 3e + 2`, no horizon-`N` strategy satisfies `LiarSorts e` | `MM33K3.k3_liar_lower` | MM33LD/Liar.lean | std 3 |
| liarK3 | `LiarSortable 3 e N ↔ 3e + 3 ≤ N`, hence `liarNumber 3 e = 3e + 3` for every `e` (shared `liarNumber`) | `MM33K3.k3_liarSortable_iff`, `MM33K3.k3_liarNumber` | MM33LD/Liar.lean | std 3 |
| k3mono | Strict monotonicity: for every `p ∈ (1/2,1)` and every `N`, `optR3 p N < optR3 p (N+1)`; against the shared model: if `IsOptimalR p 3 N v` and `IsOptimalR p 3 (N+1) v'` then `v < v'` | `MM33K3.optR3_strictMono`, `MM33K3.k3_optimum_strictMono` | MM33LD/Mono.lean | std 3 |
| w3guess | W Thm 8(a). For every `p ∈ [2/3,1)`, every strategy, path `ω` and players `y, z`: `postW z < postW y` iff the upset key of `y` (fewest upsets among its two orders, then the other order's upsets) is lexicographically smaller than that of `z`; `postW y = Σ_{σ: y best} P(ω|σ)` exactly as in `successW` | `MM33K3.w3_postW_lt_iff` | MM33LD/W3.lean | std 3 |
| w3guess | Strategy form: for every `p ∈ [2/3,1)` and every horizon-`N` winner strategy, replacing the leaf guesses by the p-independent lexicographic rule does not lower `successW`; hence for every `p ≥ 2/3` some optimal strategy uses that guess rule | `MM33K3.w3_lexGuess_better`, `MM33K3.w3_lexGuess_optimal` | MM33LD/W3.lean | std 3 |
| w3mono | W Thm 7. For every `p ∈ (1/2,1)` and every `N`: if `IsOptimalW p 3 N v` and `IsOptimalW p 3 (N+1) v'` then `v < v'` (every extra game strictly helps for K = 3 winner) | `MM33K3.w3_strictMono` | MM33LD/W7.lean | std 3 |
| w3one | W Thm 2 (one game left). For every `p ∈ (1/2,1)`, at the leaf of every path of every strategy, with one more game `{i,j}` and best guesses (`oneVal`, built from `extVal`, the leaf's exact contribution to `successW`): `{i,j}` is optimal iff `p·M2 ≤ Wmax` (then all games are optimal) or `W_i + W_j = M2` (`W_y = postW y`, `Wmax = max W`, `M2 = max over pairs of W_y + W_z`) | `MM33K3.w3_oneGame` | MM33LD/W2.lean | std 3 |
| w3guess | W Thm 8(b). With one game left, the set of optimal games at every leaf of every strategy is the same for all `p, p' ∈ [2/3,1)`; explicit p-free characterization by upset keys `OptGameKey` | `MM33K3.w3_lastGame_indep`, `MM33K3.w3_optGame_key` | MM33LD/W2.lean | std 3 |
| w3thm4 | W Thm 4. After `A` beat `B` in each of the first `k ≥ 1` games (strategy `allAB k`, path all-`A`-wins), with one game left: if `p(p^k + q^k) ≤ 2qp^k` every game is optimal, otherwise exactly `A–C`; for `k = 3` the condition is `p² + p − 1 ≤ 0` (golden-ratio threshold) | `MM33K3.w3_thm4`, `MM33K3.w3_thm4_k3` | MM33LD/W4.lean | std 3 |
| k3 (aux) | true-model value = relaxed-model value; every min-margin game optimal in coordinates | `MM33K3.VT_eq_VR`, `MM33K3.true_opt` | MM33LD/True.lean | std 3 |

Proof structure: interchange induction on games left (two splits commute: same four
grandchildren) with the key lemma "a min-margin split stays min-margin in both children of any
other split, unless a symmetry fixing the state maps one to the other" (Lemmas A and B). The key
lemma is proved on sorted states `x ≥ y ≥ z ≥ 0` (`MM33LD/KeyArith.lean`, 12 split pairs, 27
regions each, `omega`) and transported to all states by the symmetry group (transpositions and
sign changes = player relabellings composed with reversal, `MM33LD/Sym.lean`). The real model has 3
of the 4 splits; at every state some real game is a min-margin split (`exists_goodR_game`), so the
real and relaxed values agree.

Definitions used in the statements (all in the files named): `Sv σ w` is the `S`-value of order `σ`
at state `w`; `Sv_finalW` proves `S_σ(leaf) = N - 2·upsets σ t ω` with the shared `Strategy.upsets`.
`sideTop w i j` is the best `S`-value among orders ranking `i` above `j` (`sideTop_spec`: every such
order has `S ≤ sideTop` and one attains it), `marginO w i j = |sideTop w i j - sideTop w j i|`.
`IsMM w t`: every game of `t` (from state `w`) has minimum `marginO` among the three games;
`IsMLE w t`: every leaf guess maximizes `S` (= maximizes `P(results | σ)`).
`cK N j` = number of leaves of the `N`-step D-process (from `0`) whose top coordinate is `N - 2j`.

Proof of the threshold and of `N_3(e)`: (i) in every strategy tree, and in the D-process, each
order's `S`-value performs a `±1` walk over the result sequences, so the number of (order,
sequence) pairs with `S ≥ N - 2e` (or `= N - 2j`) is the same (`sum_nGood`, `Dsum_sv6`); (ii) by
Theorem 6 with payoff `[S* ≥ N - 2e]` the min-margin tree, the Bellman value and the D-process
agree; (iii) "if"/upper bound: the potential bound `3·mid ≤ N + 4` shows no non-leading order
reaches `N - 2e`; (iv) "only if"/lower bound: an explicit D-process path reaches
`mid = N - 2⌊N/3⌋` and `mid` can then be lowered one step at a time, so some leaf has a second
order within `e` upsets when `N ≤ 3e + 2`.
