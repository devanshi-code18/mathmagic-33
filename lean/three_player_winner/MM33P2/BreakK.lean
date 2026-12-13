import MM33P2.Break
import NoisyTournaments.Tables.Ext.W3_41_60

/-! P2(e) extension: breakpoint certificates for N = 58..60 (native evaluation of `fullCheck`). -/

namespace MM33P2

open NoisyTournament

set_option maxRecDepth 100000

/-- `p = 2/3` is a breakpoint of `P_W(3,58)`. -/
theorem w3_breakpoint_58 : ¬ DifferentiableAt ℝ (Vfun 58) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 58 (R.eval p) :=
  breakpoint_of_check 58 27577235761587514147224944640 (Tables.Ext.hDP_W3_41_60 (58, 27577235761587514147224944640) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 58 1) (buildT 58 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,59)`. -/
theorem w3_breakpoint_59 : ¬ DifferentiableAt ℝ (Vfun 59) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 59 (R.eval p) :=
  breakpoint_of_check 59 82833916951564068291809902592 (Tables.Ext.hDP_W3_41_60 (59, 82833916951564068291809902592) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 59 1) (buildT 59 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,60)`. -/
theorem w3_breakpoint_60 : ¬ DifferentiableAt ℝ (Vfun 60) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 60 (R.eval p) :=
  breakpoint_of_check 60 248782360395817041937087594496 (Tables.Ext.hDP_W3_41_60 (60, 248782360395817041937087594496) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 60 1) (buildT 60 2) (by native_decide)

end MM33P2
