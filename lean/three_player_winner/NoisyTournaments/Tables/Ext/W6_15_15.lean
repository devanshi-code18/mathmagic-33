import NoisyTournaments.RLastGame

/-! Verified table: objective W, K = 6, N = 15..15 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW6_15_15 : List (ℕ × ℕ) := [(15, 5265070848)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W6_15_15 : ∀ nv ∈ valsW6_15_15,
    hDP (α := Fin 6) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 6) (base := 1) _ (by norm_num) (canonFn_spec 6) hDP_relabel_W (phiFast_spec 6 (by norm_num))
    (T := buildTablesPar 6 1 (phiFast 6 (groupsW 6)) [15]) (by native_decide)

/-- W(6,15) = 12187664/23914845 ≈ 0.509628. -/
theorem optW_6_15 : IsOptimalW (2 / 3 : ℚ) 6 15 (12187664 / 23914845 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 6) WinnerCorrect (by norm_num) 15
  rw [hDP_W6_15_15 (15, 5265070848) (by simp [valsW6_15_15])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
