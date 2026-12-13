import NoisyTournaments.Fast

/-! Verified table: objective W, K = 6, N = 13..14 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW6_13_14 : List (ℕ × ℕ) := [(13, 554036736), (14, 1708241600)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W6_13_14 : ∀ nv ∈ valsW6_13_14,
    hDP (α := Fin 6) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 6) (base := 1) _ (by norm_num) (canonFn_spec 6) hDP_relabel_W (phiFast_spec 6 (by norm_num))
    (T := buildTablesPar 6 1 (phiFast 6 (groupsW 6)) [13, 14]) (by native_decide)

/-- W(6,13) = 11542432/23914845 ≈ 0.482647. -/
theorem optW_6_13 : IsOptimalW (2 / 3 : ℚ) 6 13 (11542432 / 23914845 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 6) WinnerCorrect (by norm_num) 13
  rw [hDP_W6_13_14 (13, 554036736) (by simp [valsW6_13_14])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(6,14) = 21353020/43046721 ≈ 0.496043. -/
theorem optW_6_14 : IsOptimalW (2 / 3 : ℚ) 6 14 (21353020 / 43046721 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 6) WinnerCorrect (by norm_num) 14
  rw [hDP_W6_13_14 (14, 1708241600) (by simp [valsW6_13_14])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
