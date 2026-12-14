import NoisyTournaments.P4.UB.R6_13
import NoisyTournaments.P4.UB.R6_14
import NoisyTournaments.P4.UB.R6_15
import NoisyTournaments.P4.UB.R6_16
import NoisyTournaments.P4.UB.R6_17
import NoisyTournaments.P4.UB.R6_18
import NoisyTournaments.P4.UB.R7_12
import NoisyTournaments.P4.UB.R7_16
import NoisyTournaments.P4.UB.R7_17
import NoisyTournaments.P4.UB.R8_15

/-! Exact ranking optima strictly below the volume bound (corollaries of `P4.UB.optR_K_N`; VB values kernel). -/

namespace NoisyTournament.P4.UB

open NoisyTournament NoisyTournament.Impl

/-- R(6,13) = 26624/885735 < VB = 2281472/71744535. -/
theorem belowVB_R_6_13 : IsOptimalR (2 / 3 : ℚ) 6 13 (26624 / 885735 : ℚ) ∧
    (26624 / 885735 : ℚ)
      < (((Nat.factorial 6) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 6) 13 (2 ^ 13) := by
  refine ⟨optR_6_13, ?_⟩
  rw [vbR_value (n := 36503552) (by decide)]
  norm_num [Nat.factorial]

/-- R(6,14) = 1396736/43046721 < VB = 7327744/215233605. -/
theorem belowVB_R_6_14 : IsOptimalR (2 / 3 : ℚ) 6 14 (1396736 / 43046721 : ℚ) ∧
    (1396736 / 43046721 : ℚ)
      < (((Nat.factorial 6) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 6) 14 (2 ^ 14) := by
  refine ⟨optR_6_14, ?_⟩
  rw [vbR_value (n := 117243904) (by decide)]
  norm_num [Nat.factorial]

/-- R(6,15) = 23140352/645700815 < VB = 23412736/645700815. -/
theorem belowVB_R_6_15 : IsOptimalR (2 / 3 : ℚ) 6 15 (23140352 / 645700815 : ℚ) ∧
    (23140352 / 645700815 : ℚ)
      < (((Nat.factorial 6) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 6) 15 (2 ^ 15) := by
  refine ⟨optR_6_15, ?_⟩
  rw [vbR_value (n := 374603776) (by decide)]
  norm_num [Nat.factorial]

/-- R(6,16) = 25726976/645700815 < VB = 81117184/1937102445. -/
theorem belowVB_R_6_16 : IsOptimalR (2 / 3 : ℚ) 6 16 (25726976 / 645700815 : ℚ) ∧
    (25726976 / 645700815 : ℚ)
      < (((Nat.factorial 6) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 6) 16 (2 ^ 16) := by
  refine ⟨optR_6_16, ?_⟩
  rw [vbR_value (n := 1297874944) (by decide)]
  norm_num [Nat.factorial]

/-- R(6,17) = 251408384/5811307335 < VB = 277250048/5811307335. -/
theorem belowVB_R_6_17 : IsOptimalR (2 / 3 : ℚ) 6 17 (251408384 / 5811307335 : ℚ) ∧
    (251408384 / 5811307335 : ℚ)
      < (((Nat.factorial 6) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 6) 17 (2 ^ 17) := by
  refine ⟨optR_6_17, ?_⟩
  rw [vbR_value (n := 4436000768) (by decide)]
  norm_num [Nat.factorial]

/-- R(6,18) = 274161664/5811307335 < VB = 852426752/17433922005. -/
theorem belowVB_R_6_18 : IsOptimalR (2 / 3 : ℚ) 6 18 (274161664 / 5811307335 : ℚ) ∧
    (274161664 / 5811307335 : ℚ)
      < (((Nat.factorial 6) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 6) 18 (2 ^ 18) := by
  refine ⟨optR_6_18, ?_⟩
  rw [vbR_value (n := 13638828032) (by decide)]
  norm_num [Nat.factorial]

/-- R(7,12) = 1042432/167403915 < VB = 1048576/167403915. -/
theorem belowVB_R_7_12 : IsOptimalR (2 / 3 : ℚ) 7 12 (1042432 / 167403915 : ℚ) ∧
    (1042432 / 167403915 : ℚ)
      < (((Nat.factorial 7) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 7) 12 (2 ^ 12) := by
  refine ⟨optR_7_12, ?_⟩
  rw [vbR_value (n := 16777216) (by decide)]
  norm_num [Nat.factorial]

/-- R(7,16) = 27508736/2711943423 < VB = 144539648/13559717115. -/
theorem belowVB_R_7_16 : IsOptimalR (2 / 3 : ℚ) 7 16 (27508736 / 2711943423 : ℚ) ∧
    (27508736 / 2711943423 : ℚ)
      < (((Nat.factorial 7) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 7) 16 (2 ^ 16) := by
  refine ⟨optR_7_16, ?_⟩
  rw [vbR_value (n := 2312634368) (by decide)]
  norm_num [Nat.factorial]

/-- R(7,17) = 29622272/2711943423 < VB = 474873856/40679151345. -/
theorem belowVB_R_7_17 : IsOptimalR (2 / 3 : ℚ) 7 17 (29622272 / 2711943423 : ℚ) ∧
    (29622272 / 2711943423 : ℚ)
      < (((Nat.factorial 7) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 7) 17 (2 ^ 17) := by
  refine ⟨optR_7_17, ?_⟩
  rw [vbR_value (n := 7597981696) (by decide)]
  norm_num [Nat.factorial]

/-- R(8,15) = 557056/301327047 < VB = 8388608/4519905705. -/
theorem belowVB_R_8_15 : IsOptimalR (2 / 3 : ℚ) 8 15 (557056 / 301327047 : ℚ) ∧
    (557056 / 301327047 : ℚ)
      < (((Nat.factorial 8) : ℕ) : ℚ)⁻¹ * topSum (2 / 3 : ℚ) (Nat.factorial 8) 15 (2 ^ 15) := by
  refine ⟨optR_8_15, ?_⟩
  rw [vbR_value (n := 1073741824) (by decide)]
  norm_num [Nat.factorial]

end NoisyTournament.P4.UB
