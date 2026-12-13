import MM33P2.BreakA
import MM33P2.BreakB
import MM33P2.BreakC
import MM33P2.BreakD

/-! P2(e) summary: `p = 2/3` is a breakpoint of `P_W(3,N)` for every `N = 9..36`. -/

namespace MM33P2

open NoisyTournament

/-- **P2(e).** For every `N` with `9 ≤ N ≤ 36`, the optimal three-player winner probability
`P_W(3,N)` (as a function of `p`, `Vfun N`) is not differentiable at `p = 2/3`; hence no polynomial `R`
and `ε > 0` satisfy `IsOptimalW p 3 N (R(p))` for all `|p - 2/3| < ε`: `p = 2/3` is a breakpoint. -/
theorem w3_breakpoint_two_thirds (N : ℕ) (h9 : 9 ≤ N) (h36 : N ≤ 36) :
    ¬ DifferentiableAt ℝ (Vfun N) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 N (R.eval p) := by
  interval_cases N
  · exact w3_breakpoint_9
  · exact w3_breakpoint_10
  · exact w3_breakpoint_11
  · exact w3_breakpoint_12
  · exact w3_breakpoint_13
  · exact w3_breakpoint_14
  · exact w3_breakpoint_15
  · exact w3_breakpoint_16
  · exact w3_breakpoint_17
  · exact w3_breakpoint_18
  · exact w3_breakpoint_19
  · exact w3_breakpoint_20
  · exact w3_breakpoint_21
  · exact w3_breakpoint_22
  · exact w3_breakpoint_23
  · exact w3_breakpoint_24
  · exact w3_breakpoint_25
  · exact w3_breakpoint_26
  · exact w3_breakpoint_27
  · exact w3_breakpoint_28
  · exact w3_breakpoint_29
  · exact w3_breakpoint_30
  · exact w3_breakpoint_31
  · exact w3_breakpoint_32
  · exact w3_breakpoint_33
  · exact w3_breakpoint_34
  · exact w3_breakpoint_35
  · exact w3_breakpoint_36

end MM33P2
