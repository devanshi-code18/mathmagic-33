import NoisyTournaments.RLastGame

/-! Verified table: objective R, K = 6, N = 14..14 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsR6_14_14 : List (ℕ × ℕ) := [(14, 111738880)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_R6_14_14 : ∀ nv ∈ valsR6_14_14,
    hDP (α := Equiv.Perm (Fin 6)) RankCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 6) (base := 1) _ (by norm_num) (canonFn_spec 6) hDP_relabel_R (phiRFast_spec 6 (by norm_num))
    (T := buildTablesPar 6 1 (phiRFast 6 (aboveTable 6)) [14]) (by native_decide)

/-- R(6,14) = 1396736/43046721 ≈ 0.032447. -/
theorem optR_6_14 : IsOptimalR (2 / 3 : ℚ) 6 14 (1396736 / 43046721 : ℚ) := by
  unfold IsOptimalR
  have h := isOptimal_hDP (F := ℚ) (α := Equiv.Perm (Fin 6)) RankCorrect (by norm_num) 14
  rw [hDP_R6_14_14 (14, 111738880) (by simp [valsR6_14_14])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
