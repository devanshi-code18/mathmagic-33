import NoisyTournaments.P4.VBStrat

/-! Ranking, K = 10, N = 24: the volume bound is attained (explicit strategy, native evaluation). -/

namespace NoisyTournament.P4.VB

open NoisyTournament NoisyTournament.Impl

/-- Preorder game codes of the strategy (M5 tree, `data/vb/R_10_24.dat`). -/
def dataR10_24 : String := include_str "../../../data/vb/R_10_24.dat"

/-- The explicit strategy: full depth-24 tree decoded from `dataR10_24`, leaf guesses by `guessR`. -/
def stratR10_24 : Strategy 10 (Equiv.Perm (Fin 10)) 24 :=
  decodeR 10 (by norm_num) dataR10_24.toUTF8 18 24 0 (zeroSt 10)

/-- Native evaluation of the strategy's exact integer value (units `1/(10! 3^24)`). -/
theorem valR10_24 : hStratValAPar (leafRgFast 10) 18 stratR10_24 (zeroSt 10) = 171178069065728 := by
  native_decide

/-- The volume bound `(1/10!) topSum(2/3, 10!, 24, 2^24)` equals `171178069065728/(10! 3^24)` (kernel). -/
theorem vbR10_24 : (((Nat.factorial 10) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 10) 24 (2 ^ 24)
    = (668664332288 / 4003438679618175 : ℚ) := by
  rw [vbR_value (n := 171178069065728) (by decide)]
  norm_num [Nat.factorial]

/-- The strategy attains the volume bound. -/
theorem successR10_24 : successR (2 / 3 : ℚ) stratR10_24 = (668664332288 / 4003438679618175 : ℚ) := by
  rw [stratR10_24, successR_decodeR _ _ _ _ _ valR10_24]
  norm_num [Nat.factorial]

/-- **R(10,24) = 668664332288/4003438679618175 ≈ 0.000167022**, the optimum over all adaptive horizon-24 strategies,
and it equals the volume bound. -/
theorem optR_10_24 : IsOptimalR (2 / 3 : ℚ) 10 24 (668664332288 / 4003438679618175 : ℚ) :=
  isOptimalR_of_vb stratR10_24 _ successR10_24 vbR10_24

/-- VB attained at R(10,24): the optimum equals the volume bound. -/
theorem vbAttainedR_10_24 : IsOptimalR (2 / 3 : ℚ) 10 24
    ((((Nat.factorial 10) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 10) 24 (2 ^ 24)) := by
  rw [vbR10_24]; exact optR_10_24

end NoisyTournament.P4.VB
