import MM33P2.Break

/-! P2(e): breakpoint certificates for N = 35..36 (native evaluation of `fullCheck`). -/

namespace MM33P2

open NoisyTournament

set_option maxRecDepth 100000

/-- `p = 2/3` is a breakpoint of `P_W(3,35)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_35 : ¬ DifferentiableAt ℝ (Vfun 35) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 35 (R.eval p) :=
  breakpoint_of_check 35 277073124264665088 (Tables.Ext.hDP_W3_31_40 (35, 277073124264665088) (by simp [Tables.Ext.valsW3_31_40]))
    (buildT 35 1) (buildT 35 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,36)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_36 : ¬ DifferentiableAt ℝ (Vfun 36) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 36 (R.eval p) :=
  breakpoint_of_check 36 834664128868761600 (Tables.Ext.hDP_W3_31_40 (36, 834664128868761600) (by simp [Tables.Ext.valsW3_31_40]))
    (buildT 36 1) (buildT 36 2) (by native_decide)

end MM33P2
