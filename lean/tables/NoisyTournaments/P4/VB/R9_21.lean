import NoisyTournaments.P4.VBStrat

/-! Ranking, K = 9, N = 21: the volume bound is attained (explicit strategy, native evaluation). -/

namespace NoisyTournament.P4.VB

open NoisyTournament NoisyTournament.Impl

/-- Preorder game codes of the strategy (M5 tree, `data/vb/R_9_21.dat`). -/
def dataR9_21 : String := include_str "../../../data/vb/R_9_21.dat"

/-- The explicit strategy: full depth-21 tree decoded from `dataR9_21`, leaf guesses by `guessR`. -/
def stratR9_21 : Strategy 9 (Equiv.Perm (Fin 9)) 21 :=
  decodeR 9 (by norm_num) dataR9_21.toUTF8 15 21 0 (zeroSt 9)

/-- Native evaluation of the strategy's exact integer value (units `1/(9! 3^21)`). -/
theorem valR9_21 : hStratValAPar (leafRgFast 9) 15 stratR9_21 (zeroSt 9) = 2579530514432 := by
  native_decide

/-- The volume bound `(1/9!) topSum(2/3, 9!, 21, 2^21)` equals `2579530514432/(9! 3^21)` (kernel). -/
theorem vbR9_21 : (((Nat.factorial 9) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 9) 21 (2 ^ 21)
    = (20152582144 / 29655101330505 : ℚ) := by
  rw [vbR_value (n := 2579530514432) (by decide)]
  norm_num [Nat.factorial]

/-- The strategy attains the volume bound. -/
theorem successR9_21 : successR (2 / 3 : ℚ) stratR9_21 = (20152582144 / 29655101330505 : ℚ) := by
  rw [stratR9_21, successR_decodeR _ _ _ _ _ valR9_21]
  norm_num [Nat.factorial]

/-- **R(9,21) = 20152582144/29655101330505 ≈ 0.000679565**, the optimum over all adaptive horizon-21 strategies,
and it equals the volume bound. -/
theorem optR_9_21 : IsOptimalR (2 / 3 : ℚ) 9 21 (20152582144 / 29655101330505 : ℚ) :=
  isOptimalR_of_vb stratR9_21 _ successR9_21 vbR9_21

/-- VB attained at R(9,21): the optimum equals the volume bound. -/
theorem vbAttainedR_9_21 : IsOptimalR (2 / 3 : ℚ) 9 21
    ((((Nat.factorial 9) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 9) 21 (2 ^ 21)) := by
  rw [vbR9_21]; exact optR_9_21

end NoisyTournament.P4.VB
