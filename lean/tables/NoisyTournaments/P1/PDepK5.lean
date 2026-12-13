import NoisyTournaments.P1.LexK5A
import NoisyTournaments.P1.LexK5B
import NoisyTournaments.P1.PDepK4
import NoisyTournaments.Tables.Ext.R5_15_16

/-!
# P1(b): p-dependence for K = 5, N = 16 (ranking)

No horizon-16 strategy for 5 players is optimal at both `p = 2/3` and `p = 9/10` (T5: one
breakpoint, at `p = 5/6`). Native evaluation of the verified lexicographic checker.
-/

namespace NoisyTournament.P1.Results

open NoisyTournament NoisyTournament.Impl NoisyTournament.ImplP1 NoisyTournament.P1

/-- **P1(b), K = 5, N = 16.** No horizon-16 ranking strategy for 5 players is optimal at both
`p = 2/3` and `p = 9/10`. -/
theorem K5_N16_no_common_optimal :
    ¬ ∃ t : Strategy 5 (Equiv.Perm (Fin 5)) 16, OptimalAtR (2 / 3 : ℚ) t ∧ OptimalAtR (9 / 10 : ℚ) t := by
  have h := lex_pdep (K := 5) (F := ℚ) (9, 1) (2, 1) (by norm_num) (by norm_num) (by norm_num) 16
    lexDP_K5_N16_910_23 (vB := 83310592 / 645700815) (by rw [ratio_23]; exact Tables.Ext.optR_5_16)
    (by norm_num [Nat.factorial])
  rw [ratio_910, ratio_23] at h
  rintro ⟨t, h23, h910⟩
  exact h ⟨t, h910, h23⟩

/-- **P1(b), K = 5, N = 16, exact values.** The optimum at `p = 9/10` is
`1046466454217614848/(5!·10^16)`; some strategy optimal at `9/10` has success
`666386432/(5!·3^16)` at `p = 2/3`, and every strategy optimal at `9/10` has success at most
that at `p = 2/3`, strictly below the optimum `666484736/(5!·3^16)` at `2/3` (LA's
`optR_5_16`). -/
theorem K5_N16_best_23_among_910_optimal :
    IsOptimalR (9 / 10 : ℚ) 5 16 (1046466454217614848 / (120 * 10 ^ 16)) ∧
    (∃ t : Strategy 5 (Equiv.Perm (Fin 5)) 16, OptimalAtR (9 / 10 : ℚ) t ∧
      successR (2 / 3 : ℚ) t = 666386432 / (120 * 3 ^ 16)) ∧
    (∀ t : Strategy 5 (Equiv.Perm (Fin 5)) 16, OptimalAtR (9 / 10 : ℚ) t →
      successR (2 / 3 : ℚ) t ≤ 666386432 / (120 * 3 ^ 16)) ∧
    (666386432 / (120 * 3 ^ 16) : ℚ) < 666484736 / (120 * 3 ^ 16) ∧
    IsOptimalR (2 / 3 : ℚ) 5 16 (666484736 / (120 * 3 ^ 16)) := by
  have h := lex_best (K := 5) (F := ℚ) (9, 1) (2, 1) (by norm_num) (by norm_num) (by norm_num) 16
    lexDP_K5_N16_910_23
  rw [ratio_910, ratio_23] at h
  have e1 : ((1046466454217614848 : ℕ) : ℚ) / ((Nat.factorial 5 : ℕ) * (((9, 1) : ℕ × ℕ).1 + ((9, 1) : ℕ × ℕ).2 : ℚ) ^ 16)
      = 1046466454217614848 / (120 * 10 ^ 16) := by norm_num [Nat.factorial]
  have e2 : ((666386432 : ℕ) : ℚ) / ((Nat.factorial 5 : ℕ) * (((2, 1) : ℕ × ℕ).1 + ((2, 1) : ℕ × ℕ).2 : ℚ) ^ 16)
      = 666386432 / (120 * 3 ^ 16) := by norm_num [Nat.factorial]
  rw [e1, e2] at h
  refine ⟨h.1, h.2.1, h.2.2, by norm_num, ?_⟩
  have := Tables.Ext.optR_5_16
  convert this using 1
  norm_num

/-- **P1(b), K = 5, N = 16, reverse direction.** Every strategy optimal at `p = 2/3` has success
at most `1046394152256275712/(5!·10^16)` at `p = 9/10`, strictly below the optimum there;
the bound is attained by a strategy optimal at `2/3`. -/
theorem K5_N16_best_910_among_23_optimal :
    (∃ t : Strategy 5 (Equiv.Perm (Fin 5)) 16, OptimalAtR (2 / 3 : ℚ) t ∧
      successR (9 / 10 : ℚ) t = 1046394152256275712 / (120 * 10 ^ 16)) ∧
    (∀ t : Strategy 5 (Equiv.Perm (Fin 5)) 16, OptimalAtR (2 / 3 : ℚ) t →
      successR (9 / 10 : ℚ) t ≤ 1046394152256275712 / (120 * 10 ^ 16)) ∧
    (1046394152256275712 / (120 * 10 ^ 16) : ℚ) < 1046466454217614848 / (120 * 10 ^ 16) := by
  have h := lex_best (K := 5) (F := ℚ) (2, 1) (9, 1) (by norm_num) (by norm_num) (by norm_num) 16
    lexDP_K5_N16_23_910
  rw [ratio_910, ratio_23] at h
  have e2 : ((1046394152256275712 : ℕ) : ℚ) / ((Nat.factorial 5 : ℕ) * (((9, 1) : ℕ × ℕ).1 + ((9, 1) : ℕ × ℕ).2 : ℚ) ^ 16)
      = 1046394152256275712 / (120 * 10 ^ 16) := by norm_num [Nat.factorial]
  rw [e2] at h
  exact ⟨h.2.1, h.2.2, by norm_num⟩

end NoisyTournament.P1.Results
