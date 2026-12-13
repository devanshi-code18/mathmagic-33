import NoisyTournaments.P1.Uniform

/-!
# P1(b) uniformity: K = 5, N ≤ 14 (native)

For every `N ≤ 14` a single horizon-`N` ranking strategy for 5 players is optimal at every
`p ∈ [1/2, 1]` (simultaneous domination of the upset profile, verified by `vverifySD_sound`).
-/

namespace NoisyTournament.P1.Results

open NoisyTournament NoisyTournament.Impl NoisyTournament.ImplP1 NoisyTournament.ImplP1V NoisyTournament.P1

/-- Roots `(N, empty state)`, `N = 0..14`. -/
def rootsK5 : List (ℕ × St) := (List.range 15).map (fun N => (N, zeroSt 5))

/-- Native check: every root `N ≤ 14` (K = 5) is simultaneously dominated for budgets `e < 14`. -/
theorem sdDP_K5 : ∀ rs ∈ rootsK5, rs.2.size = 5 * 5 → sdDP 14 rs.1 (toNet 5 rs.2) :=
  vverifySD_sound (E := 14) (K := 5) (canonFn_spec 5) (roots := rootsK5)
    (T := vbuild 14 5 (naTable 5) rootsK5) (by native_decide)

/-- **P1(b) uniformity, K = 5.** For every `N ≤ 14` there is one horizon-`N` ranking strategy
for 5 players that is optimal at every `p ∈ [1/2, 1]`. -/
theorem K5_uniform (N : ℕ) (hN : N ≤ 14) :
    ∃ t : Strategy 5 (Equiv.Perm (Fin 5)) N, ∀ p : ℝ, 1 / 2 ≤ p → p ≤ 1 → OptimalAtR p t := by
  have h := sdDP_K5 (N, zeroSt 5) (List.mem_map.2 ⟨N, List.mem_range.2 (by omega), rfl⟩)
    (by simp [zeroSt])
  rw [toNet_zeroSt] at h
  exact uniform_of_sdDP (by norm_num) N 14 hN h

end NoisyTournament.P1.Results
