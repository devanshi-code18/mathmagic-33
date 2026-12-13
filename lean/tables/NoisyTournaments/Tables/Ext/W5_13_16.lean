import NoisyTournaments.Fast

/-! Verified table: objective W, K = 5, N = 13..16 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW5_13_16 : List (ℕ × ℕ) := [(13, 105432064), (14, 324608256), (15, 997314048), (16, 3062481664)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W5_13_16 : ∀ nv ∈ valsW5_13_16,
    hDP (α := Fin 5) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 5) (base := 1) _ (by norm_num) (canonFn_spec 5) hDP_relabel_W (phiFast_spec 5 (by norm_num))
    (T := buildTablesPar 5 1 (phiFast 5 (groupsW 5)) [13, 14, 15, 16]) (by native_decide)

/-- W(5,13) = 13179008/23914845 ≈ 0.551081. -/
theorem optW_5_13 : IsOptimalW (2 / 3 : ℚ) 5 13 (13179008 / 23914845 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 13
  rw [hDP_W5_13_16 (13, 105432064) (by simp [valsW5_13_16])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(5,14) = 1502816/2657205 ≈ 0.565563. -/
theorem optW_5_14 : IsOptimalW (2 / 3 : ℚ) 5 14 (1502816 / 2657205 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 14
  rw [hDP_W5_13_16 (14, 324608256) (by simp [valsW5_13_16])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(5,15) = 13851584/23914845 ≈ 0.579204. -/
theorem optW_5_15 : IsOptimalW (2 / 3 : ℚ) 5 15 (13851584 / 23914845 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 15
  rw [hDP_W5_13_16 (15, 997314048) (by simp [valsW5_13_16])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(5,16) = 382810208/645700815 ≈ 0.592860. -/
theorem optW_5_16 : IsOptimalW (2 / 3 : ℚ) 5 16 (382810208 / 645700815 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 16
  rw [hDP_W5_13_16 (16, 3062481664) (by simp [valsW5_13_16])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
