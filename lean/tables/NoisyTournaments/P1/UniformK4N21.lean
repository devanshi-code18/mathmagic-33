import NoisyTournaments.P1.TChecker

/-!
# Uniformity in p: K = 4, N = 21 (native, t basis)

One horizon-21 ranking strategy for 4 players dominates every coefficient of the profile
polynomial in the basis `t = p/(1-p) - 1`; hence it is optimal at every `p ∈ [1/2, 1]`.
-/

namespace NoisyTournament.P1.Results

open NoisyTournament NoisyTournament.Impl NoisyTournament.ImplP1 NoisyTournament.ImplP1T NoisyTournament.P1

/-- Native check: the root `N = 21` (K = 4) is simultaneously dominated in the `t` basis
(coefficients `k < 22`). -/
theorem tsdDP_K4_N21 : ∀ rs ∈ [(21, zeroSt 4)], rs.2.size = 4 * 4 → tsdDP 22 rs.1 (toNet 4 rs.2) :=
  ImplP1T.vverifySD_sound (E := 22) (K := 4) (canonFn_spec 4) (roots := [(21, zeroSt 4)])
    (T := ImplP1T.vbuild 22 4 (aboveTable 4) [(21, zeroSt 4)]) (by native_decide)

/-- **Uniformity, K = 4, N = 21.** One horizon-21 ranking strategy for 4 players is optimal at
every `p ∈ [1/2, 1]`. -/
theorem K4_N21_uniform :
    ∃ t : Strategy 4 (Equiv.Perm (Fin 4)) 21, ∀ p : ℝ, 1 / 2 ≤ p → p ≤ 1 → OptimalAtR p t := by
  have h := tsdDP_K4_N21 (21, zeroSt 4) (List.mem_singleton_self _) (by simp [zeroSt])
  rw [toNet_zeroSt] at h
  exact uniform_of_tsdDP (by norm_num) 21 22 (by norm_num) h

end NoisyTournament.P1.Results
