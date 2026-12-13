import NoisyTournaments.RLastGame

/-! Verified table: objective W, K = 7, N = 13..13 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW7_13_13 : List (ℕ × ℕ) := [(13, 3437904688)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W7_13_13 : ∀ nv ∈ valsW7_13_13,
    hDP (α := Fin 7) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 7) (base := 1) _ (by norm_num) (canonFn_spec 7) hDP_relabel_W (phiFast_spec 7 (by norm_num))
    (T := buildTablesPar 7 1 (phiFast 7 (groupsW 7)) [13]) (by native_decide)

/-- W(7,13) = 214869043/502211745 ≈ 0.427846. -/
theorem optW_7_13 : IsOptimalW (2 / 3 : ℚ) 7 13 (214869043 / 502211745 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 7) WinnerCorrect (by norm_num) 13
  rw [hDP_W7_13_13 (13, 3437904688) (by simp [valsW7_13_13])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
