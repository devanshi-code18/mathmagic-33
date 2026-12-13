import MM33P2.Break

/-! P2(e): breakpoint certificates for N = 23..30 (native evaluation of `fullCheck`). -/

namespace MM33P2

open NoisyTournament

set_option maxRecDepth 100000

/-- `p = 2/3` is a breakpoint of `P_W(3,23)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_23 : ¬ DifferentiableAt ℝ (Vfun 23) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 23 (R.eval p) :=
  breakpoint_of_check 23 484136851968 (Tables.Ext.hDP_W3_13_30 (23, 484136851968) (by simp [Tables.Ext.valsW3_13_30]))
    (buildT 23 1) (buildT 23 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,24)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_24 : ¬ DifferentiableAt ℝ (Vfun 24) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 24 (R.eval p) :=
  breakpoint_of_check 24 1465623595008 (Tables.Ext.hDP_W3_13_30 (24, 1465623595008) (by simp [Tables.Ext.valsW3_13_30]))
    (buildT 24 1) (buildT 24 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,25)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_25 : ¬ DifferentiableAt ℝ (Vfun 25) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 25 (R.eval p) :=
  breakpoint_of_check 25 4429001567232 (Tables.Ext.hDP_W3_13_30 (25, 4429001567232) (by simp [Tables.Ext.valsW3_13_30]))
    (buildT 25 1) (buildT 25 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,26)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_26 : ¬ DifferentiableAt ℝ (Vfun 26) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 26 (R.eval p) :=
  breakpoint_of_check 26 13393259953152 (Tables.Ext.hDP_W3_13_30 (26, 13393259953152) (by simp [Tables.Ext.valsW3_13_30]))
    (buildT 26 1) (buildT 26 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,27)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_27 : ¬ DifferentiableAt ℝ (Vfun 27) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 27 (R.eval p) :=
  breakpoint_of_check 27 40440960090112 (Tables.Ext.hDP_W3_13_30 (27, 40440960090112) (by simp [Tables.Ext.valsW3_13_30]))
    (buildT 27 1) (buildT 27 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,28)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_28 : ¬ DifferentiableAt ℝ (Vfun 28) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 28 (R.eval p) :=
  breakpoint_of_check 28 122172592570368 (Tables.Ext.hDP_W3_13_30 (28, 122172592570368) (by simp [Tables.Ext.valsW3_13_30]))
    (buildT 28 1) (buildT 28 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,29)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_29 : ¬ DifferentiableAt ℝ (Vfun 29) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 29 (R.eval p) :=
  breakpoint_of_check 29 368656987549696 (Tables.Ext.hDP_W3_13_30 (29, 368656987549696) (by simp [Tables.Ext.valsW3_13_30]))
    (buildT 29 1) (buildT 29 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,30)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_30 : ¬ DifferentiableAt ℝ (Vfun 30) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 30 (R.eval p) :=
  breakpoint_of_check 30 1112750375186432 (Tables.Ext.hDP_W3_13_30 (30, 1112750375186432) (by simp [Tables.Ext.valsW3_13_30]))
    (buildT 30 1) (buildT 30 2) (by native_decide)

end MM33P2
