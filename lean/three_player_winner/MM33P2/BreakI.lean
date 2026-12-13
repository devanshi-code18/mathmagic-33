import MM33P2.Break
import NoisyTournaments.Tables.Ext.W3_41_60

/-! P2(e) extension: breakpoint certificates for N = 52..54 (native evaluation of `fullCheck`). -/

namespace MM33P2

open NoisyTournament

set_option maxRecDepth 100000

/-- `p = 2/3` is a breakpoint of `P_W(3,52)`. -/
theorem w3_breakpoint_52 : ¬ DifferentiableAt ℝ (Vfun 52) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 52 (R.eval p) :=
  breakpoint_of_check 52 37499343465930365401563136 (Tables.Ext.hDP_W3_41_60 (52, 37499343465930365401563136) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 52 1) (buildT 52 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,53)`. -/
theorem w3_breakpoint_53 : ¬ DifferentiableAt ℝ (Vfun 53) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 53 (R.eval p) :=
  breakpoint_of_check 53 112689884183876555986960384 (Tables.Ext.hDP_W3_41_60 (53, 112689884183876555986960384) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 53 1) (buildT 53 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,54)`. -/
theorem w3_breakpoint_54 : ¬ DifferentiableAt ℝ (Vfun 54) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 54 (R.eval p) :=
  breakpoint_of_check 54 338583761605926910061182976 (Tables.Ext.hDP_W3_41_60 (54, 338583761605926910061182976) (by simp [Tables.Ext.valsW3_41_60]))
    (buildT 54 1) (buildT 54 2) (by native_decide)

end MM33P2
