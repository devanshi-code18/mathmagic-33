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

Previous best (LE, `LE.Ranking.ranking_error_upper` + optimality): prefactor of degree 2L = 6 in N.
The matching lower bound `1 − P* ≥ c·N·F^N` (N ≥ N₀) is PROVED by hand and refereed (Theorem L); Lean in progress.
