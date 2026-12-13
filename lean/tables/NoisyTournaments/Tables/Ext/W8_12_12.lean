import NoisyTournaments.RLastGame

/-! Verified table: objective W, K = 8, N = 12..12 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW8_12_12 : List (ℕ × ℕ) := [(12, 7946016768)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W8_12_12 : ∀ nv ∈ valsW8_12_12,
    hDP (α := Fin 8) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 8) (base := 1) _ (by norm_num) (canonFn_spec 8) hDP_relabel_W (phiFast_spec 8 (by norm_num))
    (T := buildTablesPar 8 1 (phiFast 8 (groupsW 8)) [12]) (by native_decide)

/-- W(8,12) = 6897584/18600435 ≈ 0.370829. -/
theorem optW_8_12 : IsOptimalW (2 / 3 : ℚ) 8 12 (6897584 / 18600435 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 8) WinnerCorrect (by norm_num) 12
  rw [hDP_W8_12_12 (12, 7946016768) (by simp [valsW8_12_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
