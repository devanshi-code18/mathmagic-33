import NoisyTournaments.Fast

/-! Verified table: objective W, K = 5, N = 0..0 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW5_0_0 : List (ℕ × ℕ) := [(0, 24)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W5_0_0 : ∀ nv ∈ valsW5_0_0,
    hDP (α := Fin 5) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 5) (base := 0) _ (by norm_num) (canonFn_spec 5) hDP_relabel_W (baseW0_spec 5)
    (T := buildTablesPar 5 0 (fun a => some (leafW 5 (rankTable 5) a)) [0]) (by native_decide)

/-- W(5,0) = 1/5 ≈ 0.200000. -/
theorem optW_5_0 : IsOptimalW (2 / 3 : ℚ) 5 0 (1 / 5 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 5) WinnerCorrect (by norm_num) 0
  rw [hDP_W5_0_0 (0, 24) (by simp [valsW5_0_0])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables
