import NoisyTournaments.P1.TChecker
import NoisyTournaments.P1.UniformK4

/-!
# P1(b) uniformity: K = 4, N = 19 (native)

At N = 19 no strategy dominates the cumulative upset profile simultaneously (T5: uniform, not
SD), but one strategy dominates every coefficient of the profile polynomial in the basis
`t = p/(1-p) - 1`; hence it is optimal at every `p ∈ [1/2, 1]`. Together with `K4_uniform`
(N ≤ 18): uniform optimality for every N ≤ 19.
-/

namespace NoisyTournament.P1.Results

open NoisyTournament NoisyTournament.Impl NoisyTournament.ImplP1 NoisyTournament.ImplP1T NoisyTournament.P1

/-- Native check: the root `N = 19` (K = 4) is simultaneously dominated in the `t` basis
(coefficients `k < 20`). -/
theorem tsdDP_K4_N19 : ∀ rs ∈ [(19, zeroSt 4)], rs.2.size = 4 * 4 → tsdDP 20 rs.1 (toNet 4 rs.2) :=
  ImplP1T.vverifySD_sound (E := 20) (K := 4) (canonFn_spec 4) (roots := [(19, zeroSt 4)])
    (T := ImplP1T.vbuild 20 4 (aboveTable 4) [(19, zeroSt 4)]) (by native_decide)

/-- **P1(b) uniformity, K = 4, N = 19.** One horizon-19 ranking strategy for 4 players is optimal at
every `p ∈ [1/2, 1]`. -/
theorem K4_N19_uniform :
    ∃ t : Strategy 4 (Equiv.Perm (Fin 4)) 19, ∀ p : ℝ, 1 / 2 ≤ p → p ≤ 1 → OptimalAtR p t := by
  have h := tsdDP_K4_N19 (19, zeroSt 4) (List.mem_singleton_self _) (by simp [zeroSt])
  rw [toNet_zeroSt] at h
  exact uniform_of_tsdDP (by norm_num) 19 20 (by norm_num) h

/-- **P1(b) uniformity, K = 4, all N ≤ 19.** -/
theorem K4_uniform_le19 (N : ℕ) (hN : N ≤ 19) :
    ∃ t : Strategy 4 (Equiv.Perm (Fin 4)) N, ∀ p : ℝ, 1 / 2 ≤ p → p ≤ 1 → OptimalAtR p t := by
  rcases Nat.lt_or_ge N 19 with h | h
  · exact K4_uniform N (by omega)
  · obtain rfl : N = 19 := by omega
    exact K4_N19_uniform

end NoisyTournament.P1.Results
