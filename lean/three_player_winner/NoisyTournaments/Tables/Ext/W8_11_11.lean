import NoisyTournaments.RLastGame

/-! Verified table: objective W, K = 8, N = 11..11 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW8_11_11 : List (ℕ × ℕ) := [(11, 2560481280)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W8_11_11 : ∀ nv ∈ valsW8_11_11,
    hDP (α := Fin 8) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 8) (base := 1) _ (by norm_num) (canonFn_spec 8) hDP_relabel_W (phiFast_spec 8 (by norm_num))
    (T := buildTablesPar 8 1 (phiFast 8 (groupsW 8)) [11]) (by native_decide)

/-- W(8,11) = 784/2187 ≈ 0.358482. -/
theorem optW_8_11 : IsOptimalW (2 / 3 : ℚ) 8 11 (784 / 2187 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 8) WinnerCorrect (by norm_num) 11
  rw [hDP_W8_11_11 (11, 2560481280) (by simp [valsW8_11_11])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
