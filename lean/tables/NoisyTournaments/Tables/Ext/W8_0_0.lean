import NoisyTournaments.RLastGame

/-! Verified table: objective W, K = 8, N = 0..0 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables.Ext

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW8_0_0 : List (ℕ × ℕ) := [(0, 5040)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W8_0_0 : ∀ nv ∈ valsW8_0_0,
    hDP (α := Fin 8) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 8) (base := 0) _ (by norm_num) (canonFn_spec 8) hDP_relabel_W (baseW0_spec 8)
    (T := buildTablesPar 8 0 (fun a => some (leafW 8 (rankTable 8) a)) [0]) (by native_decide)

/-- W(8,0) = 1/8 ≈ 0.125000. -/
theorem optW_8_0 : IsOptimalW (2 / 3 : ℚ) 8 0 (1 / 8 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 8) WinnerCorrect (by norm_num) 0
  rw [hDP_W8_0_0 (0, 5040) (by simp [valsW8_0_0])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables.Ext
