import NoisyTournaments.RLastGame

/-! Verified table: objective W, K = 3, N = 61..62 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW3_61_62 : List (ℕ × ℕ) := [(61, 747176165840067009807160180736), (62, 2243821090933529112672869548032)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W3_61_62 : ∀ nv ∈ valsW3_61_62,
    hDP (α := Fin 3) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 3) (base := 1) _ (by norm_num) (canonFn_spec 3) hDP_relabel_W (phiFast_spec 3 (by norm_num))
    (T := buildTablesPar 3 1 (phiFast 3 (groupsW 3)) [61, 62]) (by native_decide)

/-- W(3,61) = 373588082920033504903580090368/381520424476945831628649898809 ≈ 0.979209. -/
theorem optW_3_61 : IsOptimalW (2 / 3 : ℚ) 3 61 (373588082920033504903580090368 / 381520424476945831628649898809 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 61
  rw [hDP_W3_61_62 (61, 747176165840067009807160180736) (by simp [valsW3_61_62])] at h
  convert h using 1
  norm_num [Nat.factorial]

/-- W(3,62) = 124656727274084950704048308224/127173474825648610542883299603 ≈ 0.980210. -/
theorem optW_3_62 : IsOptimalW (2 / 3 : ℚ) 3 62 (124656727274084950704048308224 / 127173474825648610542883299603 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 3) WinnerCorrect (by norm_num) 62
  rw [hDP_W3_61_62 (62, 2243821090933529112672869548032) (by simp [valsW3_61_62])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
