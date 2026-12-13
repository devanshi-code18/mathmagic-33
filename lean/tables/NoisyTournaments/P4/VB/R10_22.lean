import NoisyTournaments.P4.VBStrat

/-! Ranking, K = 10, N = 22: the volume bound is attained (explicit strategy, native evaluation). -/

namespace NoisyTournament.P4.VB

open NoisyTournament NoisyTournament.Impl

/-- Preorder game codes of the strategy (M5 tree, `data/vb/R_10_22.dat`). -/
def dataR10_22 : String := include_str "../../../data/vb/R_10_22.dat"

/-- The explicit strategy: full depth-22 tree decoded from `dataR10_22`, leaf guesses by `guessR`. -/
def stratR10_22 : Strategy 10 (Equiv.Perm (Fin 10)) 22 :=
  decodeR 10 (by norm_num) dataR10_22.toUTF8 16 22 0 (zeroSt 10)

/-- Native evaluation of the strategy's exact integer value (units `1/(10! 3^22)`). -/
theorem valR10_22 : hStratValAPar (leafRgFast 10) 16 stratR10_22 (zeroSt 10) = 16406238199808 := by
  native_decide

/-- The volume bound `(1/10!) topSum(2/3, 10!, 22, 2^22)` equals `16406238199808/(10! 3^22)` (kernel). -/
theorem vbR10_22 : (((Nat.factorial 10) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 10) 22 (2 ^ 22)
    = (64086867968 / 444826519957575 : ℚ) := by
  rw [vbR_value (n := 16406238199808) (by decide)]
  norm_num [Nat.factorial]

/-- The strategy attains the volume bound. -/
theorem successR10_22 : successR (2 / 3 : ℚ) stratR10_22 = (64086867968 / 444826519957575 : ℚ) := by
  rw [stratR10_22, successR_decodeR _ _ _ _ _ valR10_22]
  norm_num [Nat.factorial]

/-- **R(10,22) = 64086867968/444826519957575 ≈ 0.000144072**, the optimum over all adaptive horizon-22 strategies,
and it equals the volume bound. -/
theorem optR_10_22 : IsOptimalR (2 / 3 : ℚ) 10 22 (64086867968 / 444826519957575 : ℚ) :=
  isOptimalR_of_vb stratR10_22 _ successR10_22 vbR10_22

/-- VB attained at R(10,22): the optimum equals the volume bound. -/
theorem vbAttainedR_10_22 : IsOptimalR (2 / 3 : ℚ) 10 22
    ((((Nat.factorial 10) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 10) 22 (2 ^ 22)) := by
  rw [vbR10_22]; exact optR_10_22

end NoisyTournament.P4.VB
