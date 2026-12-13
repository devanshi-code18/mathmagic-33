import NoisyTournaments.RLastGame

/-! Verified table: objective W, K = 5, N = 17..18 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW5_17_18 : List (ℕ × ℕ) := [(17, 9384144896), (18, 28742425344)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W5_17_18 : ∀ nv ∈ valsW5_17_18,
    hDP (α := Fin 5) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 5) (base := 1) _ (by norm_num) (canonFn_spec 5) hDP_relabel_W (phiFast_spec 5 (by norm_num))
    (T := buildTablesPar 5 1 (phiFast 5 (groupsW 5)) [17, 18]) (by native_decide)

/-- W(5,17) = 1173018112/1937102445 ≈ 0.605553. -/
theorem optW_5_17 : IsOptimalW (2 / 3 : ℚ) 5 17 (1173018112 / 1937102445 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 17
  rw [hDP_W5_17_18 (17, 9384144896) (by simp [valsW5_17_18])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(5,18) = 133066784/215233605 ≈ 0.618244. -/
theorem optW_5_18 : IsOptimalW (2 / 3 : ℚ) 5 18 (133066784 / 215233605 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 18
  rw [hDP_W5_17_18 (18, 28742425344) (by simp [valsW5_17_18])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
