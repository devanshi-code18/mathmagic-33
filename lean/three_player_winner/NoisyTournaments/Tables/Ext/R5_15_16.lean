import NoisyTournaments.RLastGame

/-! Verified table: objective R, K = 5, N = 15..16 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR5_15_16 : List (ℕ × ℕ) := [(15, 206487552), (16, 666484736)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R5_15_16 : ∀ nv ∈ valsR5_15_16,
    hDP (α := Equiv.Perm (Fin 5)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 5) (base := 1) _ (by norm_num) (canonFn_spec 5) hDP_relabel_R (phiRFast_spec 5 (by norm_num))
    (T := buildTablesPar 5 1 (phiRFast 5 (aboveTable 5)) [15, 16]) (by native_decide)

/-- R(5,15) = 8603648/71744535 ≈ 0.119921. -/
theorem optR_5_15 : IsOptimalR (2 / 3 : ℚ) 5 15 (8603648 / 71744535 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 5)) RankCorrect (by norm_num) 15
  rw [hDP_R5_15_16 (15, 206487552) (by simp [valsR5_15_16])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- R(5,16) = 83310592/645700815 ≈ 0.129024. -/
theorem optR_5_16 : IsOptimalR (2 / 3 : ℚ) 5 16 (83310592 / 645700815 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 5)) RankCorrect (by norm_num) 16
  rw [hDP_R5_15_16 (16, 666484736) (by simp [valsR5_15_16])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
