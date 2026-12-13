import NoisyTournaments.P4.VBStrat

/-! Ranking, K = 8, N = 18: the volume bound is attained (explicit strategy, native evaluation). -/

namespace NoisyTournament.P4.VB

open NoisyTournament NoisyTournament.Impl

/-- Preorder game codes of the strategy (M5 tree, `data/vb/R_8_18.dat`). -/
def dataR8_18 : String := include_str "../../../data/vb/R_8_18.dat"

/-- The explicit strategy: full depth-18 tree decoded from `dataR8_18`, leaf guesses by `guessR`. -/
def stratR8_18 : Strategy 8 (Equiv.Perm (Fin 8)) 18 :=
  decodeR 8 (by norm_num) dataR8_18.toUTF8 12 18 0 (zeroSt 8)

/-- Native evaluation of the strategy's exact integer value (units `1/(8! 3^18)`). -/
theorem valR8_18 : hStratValAPar (leafRgFast 8) 12 stratR8_18 (zeroSt 8) = 39644561408 := by
  native_decide

/-- The volume bound `(1/8!) topSum(2/3, 8!, 18, 2^18)` equals `39644561408/(8! 3^18)` (kernel). -/
theorem vbR8_18 : (((Nat.factorial 8) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 8) 18 (2 ^ 18)
    = (309723136 / 122037454035 : ℚ) := by
  rw [vbR_value (n := 39644561408) (by decide)]
  norm_num [Nat.factorial]

/-- The strategy attains the volume bound. -/
theorem successR8_18 : successR (2 / 3 : ℚ) stratR8_18 = (309723136 / 122037454035 : ℚ) := by
  rw [stratR8_18, successR_decodeR _ _ _ _ _ valR8_18]
  norm_num [Nat.factorial]

/-- **R(8,18) = 309723136/122037454035 ≈ 0.002537935**, the optimum over all adaptive horizon-18 strategies,
and it equals the volume bound. -/
theorem optR_8_18 : IsOptimalR (2 / 3 : ℚ) 8 18 (309723136 / 122037454035 : ℚ) :=
  isOptimalR_of_vb stratR8_18 _ successR8_18 vbR8_18

/-- VB attained at R(8,18): the optimum equals the volume bound. -/
theorem vbAttainedR_8_18 : IsOptimalR (2 / 3 : ℚ) 8 18
    ((((Nat.factorial 8) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 8) 18 (2 ^ 18)) := by
  rw [vbR8_18]; exact optR_8_18

end NoisyTournament.P4.VB
