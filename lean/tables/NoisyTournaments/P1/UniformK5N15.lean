import NoisyTournaments.P1.TChecker

/-!
# Uniformity in p: K = 5, N = 15 (native, t basis)

One horizon-15 ranking strategy for 5 players dominates every coefficient of the profile
polynomial in the basis `t = p/(1-p) - 1`; hence it is optimal at every `p ∈ [1/2, 1]`.
-/

namespace NoisyTournament.P1.Results

open NoisyTournament NoisyTournament.Impl NoisyTournament.ImplP1 NoisyTournament.ImplP1T NoisyTournament.P1

/-- Native check: the root `N = 15` (K = 5) is simultaneously dominated in the `t` basis
(coefficients `k < 16`). -/
theorem tsdDP_K5_N15 : ∀ rs ∈ [(15, zeroSt 5)], rs.2.size = 5 * 5 → tsdDP 16 rs.1 (toNet 5 rs.2) :=
  ImplP1T.vverifySD_sound (E := 16) (K := 5) (canonFn_spec 5) (roots := [(15, zeroSt 5)])
    (T := ImplP1T.vbuild 16 5 (aboveTable 5) [(15, zeroSt 5)]) (by native_decide)

/-- **Uniformity, K = 5, N = 15.** One horizon-15 ranking strategy for 5 players is optimal at
every `p ∈ [1/2, 1]`. -/
theorem K5_N15_uniform :
    ∃ t : Strategy 5 (Equiv.Perm (Fin 5)) 15, ∀ p : ℝ, 1 / 2 ≤ p → p ≤ 1 → OptimalAtR p t := by
  have h := tsdDP_K5_N15 (15, zeroSt 5) (List.mem_singleton_self _) (by simp [zeroSt])
  rw [toNet_zeroSt] at h
  exact uniform_of_tsdDP (by norm_num) 15 16 (by norm_num) h

end NoisyTournament.P1.Results
