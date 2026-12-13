import MM33P2.Break
import NoisyTournaments.Tables.Ext.W3_41_60

/-! P2(e) extension: breakpoint certificates for N = 55..57 (native evaluation of `fullCheck`). -/

namespace MM33P2

open NoisyTournament

set_option maxRecDepth 100000

/-- `p = 2/3` is a breakpoint of `P_W(3,55)`. -/
theorem w3_breakpoint_55 : ¬ DifferentiableAt ℝ (Vfun 55) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 55 (R.eval p) :=
  breakpoint_of_check 55 1017306298169177536199655424 (Tables.Ext.hDP_W3_41_60 (55, 1017306298169177536199655424) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 55 1) (buildT 55 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,56)`. -/
theorem w3_breakpoint_56 : ¬ DifferentiableAt ℝ (Vfun 56) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 56 (R.eval p) :=
  breakpoint_of_check 56 3056120266365108656367730688 (Tables.Ext.hDP_W3_41_60 (56, 3056120266365108656367730688) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 56 1) (buildT 56 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,57)`. -/
theorem w3_breakpoint_57 : ¬ DifferentiableAt ℝ (Vfun 57) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 57 (R.eval p) :=
  breakpoint_of_check 57 9180966032261243250843582464 (Tables.Ext.hDP_W3_41_60 (57, 9180966032261243250843582464) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 57 1) (buildT 57 2) (by native_decide)

end MM33P2
