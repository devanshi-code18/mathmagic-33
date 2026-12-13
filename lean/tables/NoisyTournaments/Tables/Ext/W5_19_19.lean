import NoisyTournaments.RLastGame

/-! Verified table: objective W, K = 5, N = 19..19 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW5_19_19 : List (ℕ × ℕ) := [(19, 87890179840)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W5_19_19 : ∀ nv ∈ valsW5_19_19,
    hDP (α := Fin 5) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 5) (base := 1) _ (by norm_num) (canonFn_spec 5) hDP_relabel_W (phiFast_spec 5 (by norm_num))
    (T := buildTablesPar 5 1 (phiFast 5 (groupsW 5)) [19]) (by native_decide)

/-- W(5,19) = 2197254496/3486784401 ≈ 0.630166. -/
theorem optW_5_19 : IsOptimalW (2 / 3 : ℚ) 5 19 (2197254496 / 3486784401 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 19
  rw [hDP_W5_19_19 (19, 87890179840) (by simp [valsW5_19_19])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
