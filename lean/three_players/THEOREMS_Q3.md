# Q3: polynomial prefactor of the K = 3 ranking error (Lean)

Pin: Lean 4.36.0, Mathlib fc4f59e5. Library `MM33Q3` in this project, on top of LD's `MM33LD`
(model: shared `NoisyTournaments/Defs.lean`). All theorems: `[propext, Classical.choice, Quot.sound]`
(`lake env lean AuditQ3.lean`, output in `axioms_q3.txt`). Kernel proofs, no `native_decide`.

Notation: `t = (p/(1-p))^{1/3}` (`tOf p`), `F = p^{2/3}(1-p)^{1/3} + p^{1/3}(1-p)^{2/3}` (`Fexp p`,
equal to `e^{-C_{1/3}(p)}`), `W₁(t) = F₀/t + 1/t + F₀/t²`, `F₀ = 3t/(t-1) + t` (`W111`).

| id | English statement (as formalized) | Lean name | file |
|---|---|---|---|
| sandwich | For `1/2 < p < 1` and every `N`: `E_y/6 ≤ 1 − optR3 p N ≤ 5E_y/6`, `E_y = Σ_{leaves l of the N-step D-process} ψ_N(l.b)` (runner-up likelihood) | `MM33Q3.error_sandwich` | MM33Q3/Sandwich.lean |
| conservation | `Σ_{leaves} Σ_{six orders} ψ_N(S) = 6` | `MM33Q3.sv6R_total` | MM33Q3/Sandwich.lean |
| pathsum | `E_y = A N 0`, `A` = sum over D-paths of Π(p if mid rises, 1−p if it falls) | `MM33Q3.Ey_eq_A` | MM33Q3/PathSum.lean |
| lyapunov | For `t > 1`, `p = t³/(1+t³)`, every reachable state (`Reach`): `K̃W ≤ W` and `K̃V ≤ V + (t−1)W`, `V = t^{(a−2b+c)/2}`, `W = F_δ t^{−b} + G_δ t^{(a−3b)/2} + F₀ t^{−2b}` (6 state types) | `MM33Q3.stepOK` | MM33Q3/Upper.lean |
| backward | `A n s ≤ F^n (t V(s) + t(t−1) n W(s))` for every reachable `s` | `MM33Q3.A_bound` | MM33Q3/Main.lean |
| **Theorem U** | For `1/2 < p < 1` and every `N`: `1 − optR3 p (N+1) ≤ (5/6)·2p·F^N·(t + t(t−1)·N·W₁(t))` | `MM33Q3.k3_error_upper` | MM33Q3/Main.lean |
| **Theorem U (O-form)** | `∃ C, ∀ N ≥ 1, ∀ v, IsOptimalR p 3 N v → 1 − v ≤ C·N·F^N` | `MM33Q3.k3_error_O` | MM33Q3/Main.lean |

| fwd | Forward functionals `Mu` (path measure / F^n) and `Nu` (Doob transform by `U = t^{(a−3b)/2}`): monotone, linear, telescoping; Chapman–Kolmogorov `Mu_A`; comparison `Nu g ≤ Mu (U·g)` | `MM33Q3.Mu_tel`, `Nu_tel`, `Mu_A`, `Mu_ge_Nu` | MM33Q3/Lower1.lean |
| facts | One-step facts at every reachable state (7 types incl. root): `K̃U ≥ U`; drifts of `Ψ = t^{−H}`, `Φ = t^{−k}`, `y` under the Doob kernel; `K̃V ≥ V + (t−1)U·1_bottom`; Foster–Lyapunov `K̃(VΛ) ≤ (γΛ + b₀)K̃V`, `Λ = θ^k ζ_δ` | `MM33Q3.facts_all` | MM33Q3/Lower2.lean |
| lemmaA | `Σ_{s<T} Nu_s(1_bottom) ≥ ((t−1)/2t)·T − 3` (top visits ≤ 4t/(t−1) via `Φ`, `Ψ`) | `MM33Q3.sum_bot` | MM33Q3/Lower3.lean |
| Vgrowth | `Mu_T(V) ≥ 1 + (t−1)(((t−1)/2t)T − 3)` | `MM33Q3.Mu_V_lower` | MM33Q3/Lower4.lean |
| backL | `F^n·t^{−M}V(s)(1 − (γ^nΛ(s) + B_n)/θ^M) ≤ A n s` | `MM33Q3.back_lower` | MM33Q3/Lower4.lean |
| core | for `T ≤ N` with `γ^{N−T}ζθ^T ≤ θ^M/4`, `b₀/(1−γ) ≤ θ^M/4`: `E_y(N)/F^N ≥ (1/2t^M)(1 + (t−1)(((t−1)/2t)T − 3))` | `MM33Q3.lower_core` | MM33Q3/Lower4.lean |
| **Theorem L** | For `1/2 < p < 1`: `∃ c > 0, ∃ N₀, ∀ N ≥ N₀, c·N·F^N ≤ 1 − optR3 p N` | `MM33Q3.k3_error_lower` | MM33Q3/Theta.lean |
| **Θ** | For `1/2 < p < 1`: `∃ c C, 0 < c, ∃ N₀, ∀ N ≥ N₀, ∀ v, IsOptimalR p 3 N v → c·N·F^N ≤ 1 − v ∧ 1 − v ≤ C·N·F^N` | `MM33Q3.k3_error_Theta` | MM33Q3/Theta.lean |

Explicit parameters (`thOf`, `gaOf`, `zeOf`): `θ = (t + max(1, t−1))/2`, `γ = (t/θ + θ)/(1+t)`, `ζ = θ²(1+t)/(t − 1 + 2θ²)`, `b₀ = θ + ζ`.
Previous best (LE, `LE.Ranking.ranking_error_upper` + optimality): prefactor of degree 2L = 6 in N.
The exact constant `1 − P* ~ ((t−1)(t³−1)/(9t²))·N·F^N` is CHECKED (numerics), not Lean.

## LE's minimum-adjacent-margin rule is optimal (K = 3)

| id | statement | Lean name | file |
|---|---|---|---|
| port | LE's rule (`LE.Ranking.tree`, `lean/exponents/LE/Ranking.lean`) ported to the shared model: state = order + pair scores, play an adjacent pair of minimum `|score|`, swap at score 0 when the lower player wins, guess the order. `leTree sel` for any valid choice `sel`; `leRanking` uses LE's `Classical.choose` | `MM33Q3.leTree`, `leRanking`, `ValidSel` | MM33Q3/LERule.lean |
| inv | every pair's score agrees in sign with the order (LE's `Consistent`) and is preserved | `MM33Q3.consistent_next` | MM33Q3/LERule.lean |
| mle | a consistent order is a maximum-likelihood order | `MM33Q3.mle_of_consistent` | MM33Q3/LERule.lean |
| mm | in a consistent state an adjacent pair of minimum `|score|` is a minimum-margin game (LD's `marginO`) | `MM33Q3.mm_of_consistent` | MM33Q3/LERule.lean |
| **opt** | for `1/2 < p < 1`, every `N`, every valid tie-breaking: `successR p (leTree sel N initial) = optR3 p N`; LE's own choice: `IsOptimalR p 3 N (successR p (leRanking N))` | `MM33Q3.leTree_optimal`, `leRanking_optimal` | MM33Q3/LERule.lean |
| **Θ** | `∃ c C, 0 < c, ∃ N₀, ∀ N ≥ N₀: c·N·F^N ≤ 1 − successR p (leRanking N) ≤ C·N·F^N` | `MM33Q3.leRanking_error_Theta` | MM33Q3/LERule.lean |

## LE's minimum-adjacent-margin rule, any K: the guess is maximum-likelihood

| id | statement | Lean name | file |
|---|---|---|---|
| port | LE's rule (`LE.Ranking`) for general `K ≥ 2` in the shared model, any valid choice `sel` of the minimum adjacent pair; `leRankingK` uses LE's `Classical.choose` | `MM33Q3.LK.tree`, `leRankingK` | MM33Q3/LERuleK.lean |
| inv | every pair's score agrees in sign with the order (LE's `Consistent`), preserved | `MM33Q3.LK.consistent_next` | MM33Q3/LERuleK.lean |
| upsets | along every path: `n − 2·upsets_σ = S_σ(final) − S_σ(start)`, `S_σ = Σ_e ±score(e)` | `MM33Q3.LK.upsets_Sstat` | MM33Q3/LERuleK.lean |
| **mle** | for `1/2 ≤ p ≤ 1`, every `N`, path `ω`, order `σ`: `P(ω | σ) ≤ P(ω | guess at ω)` | `MM33Q3.LK.tree_mle`, `leRankingK_mle` | MM33Q3/LERuleK.lean |
| **decode** | replacing LE's guesses by any function of the path does not increase `successR` (its only loss against the optimum is in the choice of games) | `MM33Q3.LK.leRankingK_decoding_optimal` | MM33Q3/LERuleK.lean |

