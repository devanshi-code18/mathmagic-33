import MM33P2.Break

/-! P2(e): breakpoint certificates for N = 9..22 (native evaluation of `fullCheck`). -/

namespace MM33P2

open NoisyTournament

set_option maxRecDepth 100000

/-- `p = 2/3` is a breakpoint of `P_W(3,9)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_9 : ¬ DifferentiableAt ℝ (Vfun 9) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 9 (R.eval p) :=
  breakpoint_of_check 9 81984 (Tables.hDP_W3_1_12 (9, 81984) (by simp [Tables.valsW3_1_12]))
    (buildT 9 1) (buildT 9 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,10)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_10 : ¬ DifferentiableAt ℝ (Vfun 10) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 10 (R.eval p) :=
  breakpoint_of_check 10 251616 (Tables.hDP_W3_1_12 (10, 251616) (by simp [Tables.valsW3_1_12]))
    (buildT 10 1) (buildT 10 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,11)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_11 : ¬ DifferentiableAt ℝ (Vfun 11) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 11 (R.eval p) :=
  breakpoint_of_check 11 773088 (Tables.hDP_W3_1_12 (11, 773088) (by simp [Tables.valsW3_1_12]))
    (buildT 11 1) (buildT 11 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,12)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_12 : ¬ DifferentiableAt ℝ (Vfun 12) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 12 (R.eval p) :=
  breakpoint_of_check 12 2364224 (Tables.hDP_W3_1_12 (12, 2364224) (by simp [Tables.valsW3_1_12]))
    (buildT 12 1) (buildT 12 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,13)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_13 : ¬ DifferentiableAt ℝ (Vfun 13) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 13 (R.eval p) :=
  breakpoint_of_check 13 7234176 (Tables.Ext.hDP_W3_13_30 (13, 7234176) (by simp [Tables.Ext.valsW3_13_30]))
    (buildT 13 1) (buildT 13 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,14)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_14 : ¬ DifferentiableAt ℝ (Vfun 14) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 14 (R.eval p) :=
  breakpoint_of_check 14 22065664 (Tables.Ext.hDP_W3_13_30 (14, 22065664) (by simp [Tables.Ext.valsW3_13_30]))
    (buildT 14 1) (buildT 14 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,15)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_15 : ¬ DifferentiableAt ℝ (Vfun 15) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 15 (R.eval p) :=
  breakpoint_of_check 15 67288320 (Tables.Ext.hDP_W3_13_30 (15, 67288320) (by simp [Tables.Ext.valsW3_13_30]))
    (buildT 15 1) (buildT 15 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,16)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_16 : ¬ DifferentiableAt ℝ (Vfun 16) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 16 (R.eval p) :=
  breakpoint_of_check 16 204839040 (Tables.Ext.hDP_W3_13_30 (16, 204839040) (by simp [Tables.Ext.valsW3_13_30]))
    (buildT 16 1) (buildT 16 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,17)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_17 : ¬ DifferentiableAt ℝ (Vfun 17) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 17 (R.eval p) :=
  breakpoint_of_check 17 622906240 (Tables.Ext.hDP_W3_13_30 (17, 622906240) (by simp [Tables.Ext.valsW3_13_30]))
    (buildT 17 1) (buildT 17 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,18)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_18 : ¬ DifferentiableAt ℝ (Vfun 18) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 18 (R.eval p) :=
  breakpoint_of_check 18 1893142528 (Tables.Ext.hDP_W3_13_30 (18, 1893142528) (by simp [Tables.Ext.valsW3_13_30]))
    (buildT 18 1) (buildT 18 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,19)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_19 : ¬ DifferentiableAt ℝ (Vfun 19) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 19 (R.eval p) :=
  breakpoint_of_check 19 5744277504 (Tables.Ext.hDP_W3_13_30 (19, 5744277504) (by simp [Tables.Ext.valsW3_13_30]))
    (buildT 19 1) (buildT 19 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,20)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_20 : ¬ DifferentiableAt ℝ (Vfun 20) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 20 (R.eval p) :=
  breakpoint_of_check 20 17432839680 (Tables.Ext.hDP_W3_13_30 (20, 17432839680) (by simp [Tables.Ext.valsW3_13_30]))
    (buildT 20 1) (buildT 20 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,21)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_21 : ¬ DifferentiableAt ℝ (Vfun 21) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 21 (R.eval p) :=
  breakpoint_of_check 21 52804851712 (Tables.Ext.hDP_W3_13_30 (21, 52804851712) (by simp [Tables.Ext.valsW3_13_30]))
    (buildT 21 1) (buildT 21 2) (by native_decide)

/-- `p = 2/3` is a breakpoint of `P_W(3,22)`: the optimum is not differentiable at `2/3` and is not a
polynomial on any neighbourhood of `2/3`. -/
theorem w3_breakpoint_22 : ¬ DifferentiableAt ℝ (Vfun 22) (2 / 3) ∧
    ¬ ∃ (R : Polynomial ℝ) (ε : ℝ), 0 < ε ∧ ∀ p : ℝ, |p - 2 / 3| < ε → IsOptimalW p 3 22 (R.eval p) :=
  breakpoint_of_check 22 160044907520 (Tables.Ext.hDP_W3_13_30 (22, 160044907520) (by simp [Tables.Ext.valsW3_13_30]))
    (buildT 22 1) (buildT 22 2) (by native_decide)

end MM33P2
