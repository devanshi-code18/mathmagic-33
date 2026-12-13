import MM33P2.BreakAll
import MM33P2.BreakE
import MM33P2.BreakF
import MM33P2.BreakG
import MM33P2.BreakH
import MM33P2.BreakI
import MM33P2.BreakJ
import MM33P2.BreakK
import MM33P2.BreakL

/-! P2(e) extended: `p = 2/3` is a breakpoint of `P_W(3,N)` for every `N = 9..62` (LA's verified W3 tables reach 62). -/

namespace MM33P2

open NoisyTournament

/-- **P2(e), extended range.** For every `N` with `9 ≤ N ≤ 62`, `P_W(3,N)` is not differentiable at
`p = 2/3` and is not a polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_two_thirds_62 (N : ℕ) (h9 : 9 ≤ N) (h62 : N ≤ 62) :
    ¬ DifferentiableAt ℝ (Vfun N) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 N (R.eval p) := by
  by_cases h : N ≤ 36
  · exact w3_breakpoint_two_thirds N h9 h
  interval_cases N
  · exact w3_breakpoint_37
  · exact w3_breakpoint_38
  · exact w3_breakpoint_39
  · exact w3_breakpoint_40
  · exact w3_breakpoint_41
  · exact w3_breakpoint_42
  · exact w3_breakpoint_43
  · exact w3_breakpoint_44
  · exact w3_breakpoint_45
  · exact w3_breakpoint_46
  · exact w3_breakpoint_47
  · exact w3_breakpoint_48
  · exact w3_breakpoint_49
  · exact w3_breakpoint_50
  · exact w3_breakpoint_51
  · exact w3_breakpoint_52
  · exact w3_breakpoint_53
  · exact w3_breakpoint_54
  · exact w3_breakpoint_55
  · exact w3_breakpoint_56
  · exact w3_breakpoint_57
  · exact w3_breakpoint_58
  · exact w3_breakpoint_59
  · exact w3_breakpoint_60
  · exact w3_breakpoint_61
  · exact w3_breakpoint_62

end MM33P2
