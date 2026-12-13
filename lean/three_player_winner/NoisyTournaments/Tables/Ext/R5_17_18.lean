import NoisyTournaments.RLastGame

/-! Verified table: objective R, K = 5, N = 17..18 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR5_17_18 : List (ℕ × ℕ) := [(17, 2142339072), (18, 6835896320)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R5_17_18 : ∀ nv ∈ valsR5_17_18,
    hDP (α := Equiv.Perm (Fin 5)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 5) (base := 1) _ (by norm_num) (canonFn_spec 5) hDP_relabel_R (phiRFast_spec 5 (by norm_num))
    (T := buildTablesPar 5 1 (phiRFast 5 (aboveTable 5)) [17, 18]) (by native_decide)

/-- R(5,17) = 89264128/645700815 ≈ 0.138244. -/
theorem optR_5_17 : IsOptimalR (2 / 3 : ℚ) 5 17 (89264128 / 645700815 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 5)) RankCorrect (by norm_num) 17
  rw [hDP_R5_17_18 (17, 2142339072) (by simp [valsR5_17_18])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(5,18) = 170897408/1162261467 ≈ 0.147039. -/
theorem optR_5_18 : IsOptimalR (2 / 3 : ℚ) 5 18 (170897408 / 1162261467 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 5)) RankCorrect (by norm_num) 18
  rw [hDP_R5_17_18 (18, 6835896320) (by simp [valsR5_17_18])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
