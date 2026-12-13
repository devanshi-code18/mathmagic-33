import NoisyTournaments.RLastGame

/-! Verified table: objective R, K = 7, N = 11..12 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR7_11_12 : List (ℕ × ℕ) := [(11, 4194304), (12, 16678912)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R7_11_12 : ∀ nv ∈ valsR7_11_12,
    hDP (α := Equiv.Perm (Fin 7)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 7) (base := 1) _ (by norm_num) (canonFn_spec 7) hDP_relabel_R (phiRFast_spec 7 (by norm_num))
    (T := buildTablesPar 7 1 (phiRFast 7 (aboveTable 7)) [11, 12]) (by native_decide)

/-- R(7,11) = 262144/55801305 ≈ 0.004698. -/
theorem optR_7_11 : IsOptimalR (2 / 3 : ℚ) 7 11 (262144 / 55801305 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 7)) RankCorrect (by norm_num) 11
  rw [hDP_R7_11_12 (11, 4194304) (by simp [valsR7_11_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(7,12) = 1042432/167403915 ≈ 0.006227. -/
theorem optR_7_12 : IsOptimalR (2 / 3 : ℚ) 7 12 (1042432 / 167403915 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 7)) RankCorrect (by norm_num) 12
  rw [hDP_R7_11_12 (12, 16678912) (by simp [valsR7_11_12])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
