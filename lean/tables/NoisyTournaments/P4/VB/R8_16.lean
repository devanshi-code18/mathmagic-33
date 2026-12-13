import NoisyTournaments.P4.VBStrat

/-! Ranking, K = 8, N = 16: the volume bound is attained (explicit strategy, native evaluation). -/

namespace NoisyTournament.P4.VB

open NoisyTournament NoisyTournament.Impl

/-- Preorder game codes of the strategy (M5 tree, `data/vb/R_8_16.dat`). -/
def dataR8_16 : String := include_str "../../../data/vb/R_8_16.dat"

/-- The explicit strategy: full depth-16 tree decoded from `dataR8_16`, leaf guesses by `guessR`. -/
def stratR8_16 : Strategy 8 (Equiv.Perm (Fin 8)) 16 :=
  decodeR 8 (by norm_num) dataR8_16.toUTF8 10 16 0 (zeroSt 8)

/-- Native evaluation of the strategy's exact integer value (units `1/(8! 3^16)`). -/
theorem valR8_16 : hStratValAPar (leafRgFast 8) 10 stratR8_16 (zeroSt 8) = 3468689408 := by
  native_decide

/-- The volume bound `(1/8!) topSum(2/3, 8!, 16, 2^16)` equals `3468689408/(8! 3^16)` (kernel). -/
theorem vbR8_16 : (((Nat.factorial 8) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 8) 16 (2 ^ 16)
    = (27099136 / 13559717115 : ℚ) := by
  rw [vbR_value (n := 3468689408) (by decide)]
  norm_num [Nat.factorial]

/-- The strategy attains the volume bound. -/
theorem successR8_16 : successR (2 / 3 : ℚ) stratR8_16 = (27099136 / 13559717115 : ℚ) := by
  rw [stratR8_16, successR_decodeR _ _ _ _ _ valR8_16]
  norm_num [Nat.factorial]

/-- **R(8,16) = 27099136/13559717115 ≈ 0.001998503**, the optimum over all adaptive horizon-16 strategies,
and it equals the volume bound. -/
theorem optR_8_16 : IsOptimalR (2 / 3 : ℚ) 8 16 (27099136 / 13559717115 : ℚ) :=
  isOptimalR_of_vb stratR8_16 _ successR8_16 vbR8_16

/-- VB attained at R(8,16): the optimum equals the volume bound. -/
theorem vbAttainedR_8_16 : IsOptimalR (2 / 3 : ℚ) 8 16
    ((((Nat.factorial 8) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 8) 16 (2 ^ 16)) := by
  rw [vbR8_16]; exact optR_8_16

end NoisyTournament.P4.VB
