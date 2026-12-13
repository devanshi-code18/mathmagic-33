import NoisyTournaments.P4.VBStrat

/-! Ranking, K = 7, N = 14: the volume bound is attained (explicit strategy, native evaluation). -/

namespace NoisyTournament.P4.VB

open NoisyTournament NoisyTournament.Impl

/-- Preorder game codes of the strategy (M5 tree, `data/vb/R_7_14.dat`). -/
def dataR7_14 : String := include_str "../../../data/vb/R_7_14.dat"

/-- The explicit strategy: full depth-14 tree decoded from `dataR7_14`, leaf guesses by `guessR`. -/
def stratR7_14 : Strategy 7 (Equiv.Perm (Fin 7)) 14 :=
  decodeR 7 (by norm_num) dataR7_14.toUTF8 8 14 0 (zeroSt 7)

/-- Native evaluation of the strategy's exact integer value (units `1/(7! 3^14)`). -/
theorem valR7_14 : hStratValAPar (leafRgFast 7) 8 stratR7_14 (zeroSt 7) = 175505408 := by
  native_decide

/-- The volume bound `(1/7!) topSum(2/3, 7!, 14, 2^14)` equals `175505408/(7! 3^14)` (kernel). -/
theorem vbR7_14 : (((Nat.factorial 7) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 7) 14 (2 ^ 14)
    = (10969088 / 1506635235 : ℚ) := by
  rw [vbR_value (n := 175505408) (by decide)]
  norm_num [Nat.factorial]

/-- The strategy attains the volume bound. -/
theorem successR7_14 : successR (2 / 3 : ℚ) stratR7_14 = (10969088 / 1506635235 : ℚ) := by
  rw [stratR7_14, successR_decodeR _ _ _ _ _ valR7_14]
  norm_num [Nat.factorial]

/-- **R(7,14) = 10969088/1506635235 ≈ 0.007280520**, the optimum over all adaptive horizon-14 strategies,
and it equals the volume bound. -/
theorem optR_7_14 : IsOptimalR (2 / 3 : ℚ) 7 14 (10969088 / 1506635235 : ℚ) :=
  isOptimalR_of_vb stratR7_14 _ successR7_14 vbR7_14

/-- VB attained at R(7,14): the optimum equals the volume bound. -/
theorem vbAttainedR_7_14 : IsOptimalR (2 / 3 : ℚ) 7 14
    ((((Nat.factorial 7) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 7) 14 (2 ^ 14)) := by
  rw [vbR7_14]; exact optR_7_14

end NoisyTournament.P4.VB
