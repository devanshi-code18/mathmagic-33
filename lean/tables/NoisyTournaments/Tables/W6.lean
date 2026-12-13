import NoisyTournaments.Fast

/-! Verified table: objective W, K = 6, N = 1..12 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW6_1_12 : List (ℕ × ℕ) := [(1, 480), (2, 1680), (3, 5760), (4, 18720), (5, 60480), (6, 192960), (7, 609920), (8, 1918080), (9, 5987328), (10, 18632896), (11, 57862144), (12, 179115904)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W6_1_12 : ∀ nv ∈ valsW6_1_12,
    hDP (α := Fin 6) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 6) (base := 1) _ (by norm_num) (canonFn_spec 6) hDP_relabel_W (phiFast_spec 6 (by norm_num))
    (T := buildTablesPar 6 1 (phiFast 6 (groupsW 6)) [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]) (by native_decide)

/-- W(6,1) = 2/9 ≈ 0.222222. -/
theorem optW_6_1 : IsOptimalW (2 / 3 : ℚ) 6 1 (2 / 9 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 6) WinnerCorrect (by norm_num) 1
  rw [hDP_W6_1_12 (1, 480) (by simp [valsW6_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(6,2) = 7/27 ≈ 0.259259. -/
theorem optW_6_2 : IsOptimalW (2 / 3 : ℚ) 6 2 (7 / 27 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 6) WinnerCorrect (by norm_num) 2
  rw [hDP_W6_1_12 (2, 1680) (by simp [valsW6_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(6,3) = 8/27 ≈ 0.296296. -/
theorem optW_6_3 : IsOptimalW (2 / 3 : ℚ) 6 3 (8 / 27 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 6) WinnerCorrect (by norm_num) 3
  rw [hDP_W6_1_12 (3, 5760) (by simp [valsW6_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(6,4) = 26/81 ≈ 0.320988. -/
theorem optW_6_4 : IsOptimalW (2 / 3 : ℚ) 6 4 (26 / 81 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 6) WinnerCorrect (by norm_num) 4
  rw [hDP_W6_1_12 (4, 18720) (by simp [valsW6_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(6,5) = 28/81 ≈ 0.345679. -/
theorem optW_6_5 : IsOptimalW (2 / 3 : ℚ) 6 5 (28 / 81 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 6) WinnerCorrect (by norm_num) 5
  rw [hDP_W6_1_12 (5, 60480) (by simp [valsW6_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(6,6) = 268/729 ≈ 0.367627. -/
theorem optW_6_6 : IsOptimalW (2 / 3 : ℚ) 6 6 (268 / 729 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 6) WinnerCorrect (by norm_num) 6
  rw [hDP_W6_1_12 (6, 192960) (by simp [valsW6_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(6,7) = 7624/19683 ≈ 0.387339. -/
theorem optW_6_7 : IsOptimalW (2 / 3 : ℚ) 6 7 (7624 / 19683 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 6) WinnerCorrect (by norm_num) 7
  rw [hDP_W6_1_12 (7, 609920) (by simp [valsW6_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(6,8) = 296/729 ≈ 0.406036. -/
theorem optW_6_8 : IsOptimalW (2 / 3 : ℚ) 6 8 (296 / 729 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 6) WinnerCorrect (by norm_num) 8
  rw [hDP_W6_1_12 (8, 1918080) (by simp [valsW6_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(6,9) = 124736/295245 ≈ 0.422483. -/
theorem optW_6_9 : IsOptimalW (2 / 3 : ℚ) 6 9 (124736 / 295245 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 6) WinnerCorrect (by norm_num) 9
  rw [hDP_W6_1_12 (9, 5987328) (by simp [valsW6_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(6,10) = 1164556/2657205 ≈ 0.438264. -/
theorem optW_6_10 : IsOptimalW (2 / 3 : ℚ) 6 10 (1164556 / 2657205 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 6) WinnerCorrect (by norm_num) 10
  rw [hDP_W6_1_12 (10, 18632896) (by simp [valsW6_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(6,11) = 3616384/7971615 ≈ 0.453658. -/
theorem optW_6_11 : IsOptimalW (2 / 3 : ℚ) 6 11 (3616384 / 7971615 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 6) WinnerCorrect (by norm_num) 11
  rw [hDP_W6_1_12 (11, 57862144) (by simp [valsW6_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(6,12) = 11194744/23914845 ≈ 0.468109. -/
theorem optW_6_12 : IsOptimalW (2 / 3 : ℚ) 6 12 (11194744 / 23914845 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 6) WinnerCorrect (by norm_num) 12
  rw [hDP_W6_1_12 (12, 179115904) (by simp [valsW6_1_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables
