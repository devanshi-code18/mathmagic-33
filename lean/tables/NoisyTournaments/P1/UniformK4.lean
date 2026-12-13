import NoisyTournaments.P1.Uniform

/-!
# P1(b) uniformity: K = 4, N ≤ 18 (native)

For every `N ≤ 18` a single horizon-`N` ranking strategy for 4 players is optimal at every
`p ∈ [1/2, 1]` (simultaneous domination of the upset profile, verified by `vverifySD_sound`).
-/

namespace NoisyTournament.P1.Results

open NoisyTournament NoisyTournament.Impl NoisyTournament.ImplP1 NoisyTournament.ImplP1V NoisyTournament.P1

/-- Roots `(N, empty state)`, `N = 0..18`. -/
def rootsK4 : List (ℕ × St) := (List.range 19).map (fun N => (N, zeroSt 4))

/-- Native check: every root `N ≤ 18` (K = 4) is simultaneously dominated for budgets `e < 18`. -/
theorem sdDP_K4 : ∀ rs ∈ rootsK4, rs.2.size = 4 * 4 → sdDP 18 rs.1 (toNet 4 rs.2) :=
  vverifySD_sound (E := 18) (K := 4) (canonFn_spec 4) (roots := rootsK4)
    (T := vbuild 18 4 (naTable 4) rootsK4) (by native_decide)

/-- **P1(b) uniformity, K = 4.** For every `N ≤ 18` there is one horizon-`N` ranking strategy
for 4 players that is optimal at every `p ∈ [1/2, 1]`. -/
theorem K4_uniform (N : ℕ) (hN : N ≤ 18) :
    ∃ t : Strategy 4 (Equiv.Perm (Fin 4)) N, ∀ p : ℝ, 1 / 2 ≤ p → p ≤ 1 → OptimalAtR p t := by
  have h := sdDP_K4 (N, zeroSt 4) (List.mem_map.2 ⟨N, List.mem_range.2 (by omega), rfl⟩)
    (by simp [zeroSt])
  rw [toNet_zeroSt] at h
  exact uniform_of_sdDP (by norm_num) N 18 hN h

end NoisyTournament.P1.Results
