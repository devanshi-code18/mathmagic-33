import NoisyTournaments.P4.VBStrat

/-! Ranking, K = 9, N = 19: the volume bound is attained (explicit strategy, native evaluation). -/

namespace NoisyTournament.P4.VB

open NoisyTournament NoisyTournament.Impl

/-- Preorder game codes of the strategy (M5 tree, `data/vb/R_9_19.dat`). -/
def dataR9_19 : String := include_str "../../../data/vb/R_9_19.dat"

/-- The explicit strategy: full depth-19 tree decoded from `dataR9_19`, leaf guesses by `guessR`. -/
def stratR9_19 : Strategy 9 (Equiv.Perm (Fin 9)) 19 :=
  decodeR 9 (by norm_num) dataR9_19.toUTF8 13 19 0 (zeroSt 9)

/-- Native evaluation of the strategy's exact integer value (units `1/(9! 3^19)`). -/
theorem valR9_19 : hStratValAPar (leafRgFast 9) 13 stratR9_19 (zeroSt 9) = 232565768192 := by
  native_decide

/-- The volume bound `(1/9!) topSum(2/3, 9!, 19, 2^19)` equals `232565768192/(9! 3^19)` (kernel). -/
theorem vbR9_19 : (((Nat.factorial 9) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 9) 19 (2 ^ 19)
    = (1816920064 / 3295011258945 : ℚ) := by
  rw [vbR_value (n := 232565768192) (by decide)]
  norm_num [Nat.factorial]

/-- The strategy attains the volume bound. -/
theorem successR9_19 : successR (2 / 3 : ℚ) stratR9_19 = (1816920064 / 3295011258945 : ℚ) := by
  rw [stratR9_19, successR_decodeR _ _ _ _ _ valR9_19]
  norm_num [Nat.factorial]

/-- **R(9,19) = 1816920064/3295011258945 ≈ 0.000551415**, the optimum over all adaptive horizon-19 strategies,
and it equals the volume bound. -/
theorem optR_9_19 : IsOptimalR (2 / 3 : ℚ) 9 19 (1816920064 / 3295011258945 : ℚ) :=
  isOptimalR_of_vb stratR9_19 _ successR9_19 vbR9_19

/-- VB attained at R(9,19): the optimum equals the volume bound. -/
theorem vbAttainedR_9_19 : IsOptimalR (2 / 3 : ℚ) 9 19
    ((((Nat.factorial 9) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 9) 19 (2 ^ 19)) := by
  rw [vbR9_19]; exact optR_9_19

end NoisyTournament.P4.VB
