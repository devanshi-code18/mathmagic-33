import NoisyTournaments.P4.VBStrat

/-! Ranking, K = 7, N = 15: the volume bound is attained (explicit strategy, native evaluation). -/

namespace NoisyTournament.P4.VB

open NoisyTournament NoisyTournament.Impl

/-- Preorder game codes of the strategy (M5 tree, `data/vb/R_7_15.dat`). -/
def dataR7_15 : String := include_str "../../../data/vb/R_7_15.dat"

/-- The explicit strategy: full depth-15 tree decoded from `dataR7_15`, leaf guesses by `guessR`. -/
def stratR7_15 : Strategy 7 (Equiv.Perm (Fin 7)) 15 :=
  decodeR 7 (by norm_num) dataR7_15.toUTF8 9 15 0 (zeroSt 7)

/-- Native evaluation of the strategy's exact integer value (units `1/(7! 3^15)`). -/
theorem valR7_15 : hStratValAPar (leafRgFast 7) 9 stratR7_15 (zeroSt 7) = 619446272 := by
  native_decide

/-- The volume bound `(1/7!) topSum(2/3, 7!, 15, 2^15)` equals `619446272/(7! 3^15)` (kernel). -/
theorem vbR7_15 : (((Nat.factorial 7) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 7) 15 (2 ^ 15)
    = (38715392 / 4519905705 : ℚ) := by
  rw [vbR_value (n := 619446272) (by decide)]
  norm_num [Nat.factorial]

/-- The strategy attains the volume bound. -/
theorem successR7_15 : successR (2 / 3 : ℚ) stratR7_15 = (38715392 / 4519905705 : ℚ) := by
  rw [stratR7_15, successR_decodeR _ _ _ _ _ valR7_15]
  norm_num [Nat.factorial]

/-- **R(7,15) = 38715392/4519905705 ≈ 0.008565531**, the optimum over all adaptive horizon-15 strategies,
and it equals the volume bound. -/
theorem optR_7_15 : IsOptimalR (2 / 3 : ℚ) 7 15 (38715392 / 4519905705 : ℚ) :=
  isOptimalR_of_vb stratR7_15 _ successR7_15 vbR7_15

/-- VB attained at R(7,15): the optimum equals the volume bound. -/
theorem vbAttainedR_7_15 : IsOptimalR (2 / 3 : ℚ) 7 15
    ((((Nat.factorial 7) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 7) 15 (2 ^ 15)) := by
  rw [vbR7_15]; exact optR_7_15

end NoisyTournament.P4.VB
