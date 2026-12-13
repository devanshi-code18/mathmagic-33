import MM33P2.Break

/-! P2(e): breakpoint certificates for N = 31..34 (native evaluation of `fullCheck`). -/

namespace MM33P2

open NoisyTournament

set_option maxRecDepth 100000

/-- `p = 2/3` is a breakpoint of `P_W(3,31)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_31 : ¬ DifferentiableAt ℝ (Vfun 31) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 31 (R.eval p) :=
  breakpoint_of_check 31 3355837132107776 (Tables.Ext.hDP_W3_31_40 (31, 3355837132107776) (by simp [Tables.Ext.valsW3_31_40]))
    (buildT 31 1) (buildT 31 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,32)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_32 : ¬ DifferentiableAt ℝ (Vfun 32) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 32 (R.eval p) :=
  breakpoint_of_check 32 10121579292192768 (Tables.Ext.hDP_W3_31_40 (32, 10121579292192768) (by simp [Tables.Ext.valsW3_31_40]))
    (buildT 32 1) (buildT 32 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,33)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_33 : ¬ DifferentiableAt ℝ (Vfun 33) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 33 (R.eval p) :=
  breakpoint_of_check 33 30509552872456192 (Tables.Ext.hDP_W3_31_40 (33, 30509552872456192) (by simp [Tables.Ext.valsW3_31_40]))
    (buildT 33 1) (buildT 33 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,34)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_34 : ¬ DifferentiableAt ℝ (Vfun 34) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 34 (R.eval p) :=
  breakpoint_of_check 34 91960036572135424 (Tables.Ext.hDP_W3_31_40 (34, 91960036572135424) (by simp [Tables.Ext.valsW3_31_40]))
    (buildT 34 1) (buildT 34 2) (by native_decide)

end MM33P2
