import NoisyTournaments.Fast

/-! Verified table: objective W, K = 7, N = 0..0 (p = 2/3, native evaluation). -/

namespace NoisyTournament.Tables

open NoisyTournament NoisyTournament.Impl

/-- Root values `(N, hDP N 0)`. -/
def valsW7_0_0 : List (ℕ × ℕ) := [(0, 720)]

/-- Table check (native evaluation): every listed `hDP` value is exact. -/
theorem hDP_W7_0_0 : ∀ nv ∈ valsW7_0_0,
    hDP (α := Fin 7) WinnerCorrect nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRootsPar_sound (K := 7) (base := 0) _ (by norm_num) (canonFn_spec 7) hDP_relabel_W (baseW0_spec 7)
    (T := buildTablesPar 7 0 (fun a => some (leafW 7 (rankTable 7) a)) [0]) (by native_decide)

/-- W(7,0) = 1/7 ≈ 0.142857. -/
theorem optW_7_0 : IsOptimalW (2 / 3 : ℚ) 7 0 (1 / 7 : ℚ) := by
  unfold IsOptimalW
  have h := isOptimal_hDP (F := ℚ) (α := Fin 7) WinnerCorrect (by norm_num) 0
  rw [hDP_W7_0_0 (0, 720) (by simp [valsW7_0_0])] at h
  convert h using 1
  norm_num [Nat.factorial]

end NoisyTournament.Tables
