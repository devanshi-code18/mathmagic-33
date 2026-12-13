import MM33Q3.PathSum

/-!
# Q3 Part 3: two Lyapunov functions and the upper bound `1 - P* ≤ C·N·F^N`

Parameter `t = (p/q)^{1/3} > 1`; `p = t³/(1+t³)`, `F = t(1+t)/(1+t³) = p^{2/3}q^{1/3} + p^{1/3}q^{2/3}`.
For a sorted state `s = (x,y,z)`: `u = t^{(x-y)/2}`, `α = t^{-y}`, `δ = [y ≠ z]`.
`V = u·t^{-δ}`, `W = F_δ α + G_δ u α + F₀ α²` with `F₁ = 3t/(t-1)`, `F₀ = F₁ + t`, `G₀ = 1`, `G₁ = 2`.
-/

set_option linter.unnecessarySeqFocus false
set_option linter.deprecated false
set_option linter.unusedTactic false

namespace MM33Q3

open MM33K3

noncomputable def pt (t : ℝ) : ℝ := t ^ 3 / (1 + t ^ 3)
noncomputable def Fv (t : ℝ) : ℝ := t * (1 + t) / (1 + t ^ 3)
noncomputable def F1 (t : ℝ) : ℝ := 3 * t / (t - 1)
noncomputable def F0 (t : ℝ) : ℝ := F1 t + t

noncomputable def VQ (t : ℝ) (s : V3) : ℝ := t ^ ((s.a - 2 * s.b + s.c) / 2)

noncomputable def WQ (t : ℝ) (s : V3) : ℝ :=
  (if s.b = s.c then F0 t else F1 t) * t ^ (-s.b) +
    (if s.b = s.c then 1 else 2) * t ^ ((s.a - 3 * s.b) / 2) + F0 t * t ^ (-2 * s.b)

section alg
variable {t : ℝ} (ht : 1 < t)
include ht

lemma t_pos : 0 < t := by linarith
lemma t_ne : t ≠ 0 := (t_pos ht).ne'
lemma den_pos : 0 < 1 + t ^ 3 := by have := t_pos ht; positivity
lemma F1_pos : 0 < F1 t := by unfold F1; have := t_pos ht; apply div_pos <;> linarith
lemma F0_pos : 0 < F0 t := by unfold F0; have := F1_pos ht; linarith
lemma Fv_pos : 0 < Fv t := by unfold Fv; have := t_pos ht; have := den_pos ht; positivity
lemma one_sub_pt : 1 - pt t = 1 / (1 + t ^ 3) := by
  unfold pt; have := den_pos ht; field_simp; ring
lemma W_pos (s : V3) : 0 < WQ t s := by
  have h0 := t_pos ht; have := F1_pos ht; have := F0_pos ht
  unfold WQ
  have a1 : 0 < t ^ (-s.b) := zpow_pos h0 _
  have a2 : 0 < t ^ ((s.a - 3 * s.b) / 2) := zpow_pos h0 _
  have a3 : 0 < t ^ (-2 * s.b) := zpow_pos h0 _
  split_ifs <;> positivity
lemma V_pos (s : V3) : 0 < VQ t s := zpow_pos (t_pos ht) _

end alg

/-! ### the six state types -/

lemma ch_bulk (x y z : ℤ) (h1 : x ≥ y + 2) (h2 : y ≥ z) (h3 : z ≥ 1) :
    c1 ⟨x, y, z⟩ = ⟨x + 1, y - 1, z - 1⟩ ∧ c2 ⟨x, y, z⟩ = ⟨x - 1, y + 1, z + 1⟩ := by
  constructor <;>
  · simp only [c1, c2, cn, top, mid, low, iabs, max3, min3, sD, Sg.v, sgn, V3.add_a, V3.add_b,
      V3.add_c, V3.sub_a, V3.sub_b, V3.sub_c, ite_true, ite_false, Bool.false_eq_true, V3.mk.injEq]
    omega

lemma ch_reset (x : ℤ) (h1 : x ≥ 4) :
    c1 ⟨x, 2, 0⟩ = ⟨x + 1, 1, 1⟩ ∧ c2 ⟨x, 2, 0⟩ = ⟨x - 1, 3, 1⟩ := by
  constructor <;>
  · simp only [c1, c2, cn, top, mid, low, iabs, max3, min3, sD, Sg.v, sgn, V3.add_a, V3.add_b,
      V3.add_c, V3.sub_a, V3.sub_b, V3.sub_c, ite_true, ite_false, Bool.false_eq_true, V3.mk.injEq]
    omega

lemma ch_bottom (x : ℤ) (h1 : x ≥ 2) :
    c1 ⟨x, 0, 0⟩ = ⟨x + 1, 1, 1⟩ ∧ c2 ⟨x, 0, 0⟩ = ⟨x - 1, 1, 1⟩ := by
  constructor <;>
  · simp only [c1, c2, cn, top, mid, low, iabs, max3, min3, sD, Sg.v, sgn, V3.add_a, V3.add_b,
      V3.add_c, V3.sub_a, V3.sub_b, V3.sub_c, ite_true, ite_false, Bool.false_eq_true, V3.mk.injEq]
    omega

lemma ch_triple (x : ℤ) (h1 : x ≥ 1) :
    c1 ⟨x, x, x⟩ = ⟨x + 1, x - 1, x - 1⟩ ∧ c2 ⟨x, x, x⟩ = ⟨x + 1, x + 1, x - 1⟩ := by
  constructor <;>
  · simp only [c1, c2, cn, top, mid, low, iabs, max3, min3, sD, Sg.v, sgn, V3.add_a, V3.add_b,
      V3.add_c, V3.sub_a, V3.sub_b, V3.sub_c, ite_true, ite_false, Bool.false_eq_true, V3.mk.injEq]
    omega

lemma ch_dtop (x : ℤ) (h1 : x ≥ 3) :
    c1 ⟨x, x, x - 2⟩ = ⟨x + 1, x - 1, x - 3⟩ ∧ c2 ⟨x, x, x - 2⟩ = ⟨x + 1, x - 1, x - 1⟩ := by
  constructor <;>
  · simp only [c1, c2, cn, top, mid, low, iabs, max3, min3, sD, Sg.v, sgn, V3.add_a, V3.add_b,
      V3.add_c, V3.sub_a, V3.sub_b, V3.sub_c, ite_true, ite_false, Bool.false_eq_true, V3.mk.injEq]
    omega

lemma ch_220 : c1 ⟨2, 2, 0⟩ = ⟨3, 1, 1⟩ ∧ c2 ⟨2, 2, 0⟩ = ⟨3, 1, 1⟩ := by
  constructor <;> decide

/-- every reachable state is of one of the six types -/
lemma types (s : V3) (hs : Reach s) :
    (∃ x y z, s = ⟨x, y, z⟩ ∧ x ≥ y + 2 ∧ y ≥ z ∧ z ≥ 1 ∧ y - z ≤ 2 ∧ (x - y) % 2 = 0 ∧
        (y - z) % 2 = 0) ∨
    (∃ x, s = ⟨x, 2, 0⟩ ∧ x ≥ 4 ∧ x % 2 = 0) ∨
    (∃ x, s = ⟨x, 0, 0⟩ ∧ x ≥ 2 ∧ x % 2 = 0) ∨
    (∃ x, s = ⟨x, x, x⟩ ∧ x ≥ 1) ∨
    (∃ x, s = ⟨x, x, x - 2⟩ ∧ x ≥ 3) ∨
    s = ⟨2, 2, 0⟩ := by
  obtain ⟨⟨h1, h2, h3, hp⟩, hd, ha⟩ := hs
  obtain ⟨x, y, z⟩ := s
  dsimp only [Par] at hp h1 h2 h3 hd ha
  rcases (by omega : x ≥ y + 2 ∨ x = y) with hx | hx
  · rcases (by omega : z ≥ 1 ∨ (z = 0 ∧ y = 2) ∨ (z = 0 ∧ y = 0)) with hz | hz | hz
    · left; exact ⟨x, y, z, rfl, hx, h2, hz, hd, by omega, by omega⟩
    · right; left; obtain ⟨rfl, rfl⟩ := hz; exact ⟨x, rfl, by omega, by omega⟩
    · right; right; left; obtain ⟨rfl, rfl⟩ := hz; exact ⟨x, rfl, by omega, by omega⟩
  · subst hx
    rcases (by omega : z = x ∨ (z = x - 2 ∧ x ≥ 3) ∨ (x = 2 ∧ z = 0)) with hz | hz | hz
    · right; right; right; left; exact ⟨x, by rw [hz], by omega⟩
    · right; right; right; right; left; obtain ⟨rfl, h⟩ := hz; exact ⟨x, rfl, h⟩
    · right; right; right; right; right; obtain ⟨rfl, rfl⟩ := hz; rfl


/-! ### combining the two children -/

lemma comb_qp {t : ℝ} (ht : 1 < t) (X1 X2 R : ℝ) (h : X1 + t ^ 3 * X2 ≤ t * (1 + t) * R) :
    (1 - pt t) * X1 + pt t * X2 ≤ Fv t * R := by
  have hd := den_pos ht
  rw [one_sub_pt ht]; unfold pt Fv
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    div_le_div_iff_of_pos_right hd]
  linarith

lemma comb_qq {t : ℝ} (ht : 1 < t) (X1 X2 R : ℝ) (h : X1 + X2 ≤ t * (1 + t) * R) :
    (1 - pt t) * X1 + (1 - pt t) * X2 ≤ Fv t * R := by
  have hd := den_pos ht
  rw [one_sub_pt ht]; unfold Fv
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    div_le_div_iff_of_pos_right hd]
  linarith

lemma comb_pp {t : ℝ} (ht : 1 < t) (X1 X2 R : ℝ) (h : t ^ 3 * X1 + t ^ 3 * X2 ≤ t * (1 + t) * R) :
    pt t * X1 + pt t * X2 ≤ Fv t * R := by
  have hd := den_pos ht
  unfold pt Fv
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    div_le_div_iff_of_pos_right hd]
  linarith

lemma zk {t : ℝ} (ht : 1 < t) (b : ℤ) (k : ℕ) : t ^ (b + (k : ℤ)) = t ^ b * t ^ k := by
  rw [zpow_add₀ (t_ne ht), zpow_natCast]

/-! ### evaluating `VQ`, `WQ`, `wgt` in shifted form -/

lemma VQ_of {t : ℝ} (ht : 1 < t) (s : V3) (b : ℤ) (k : ℕ) (h : (s.a - 2 * s.b + s.c) / 2 = b + k) :
    VQ t s = t ^ b * t ^ k := by
  rw [VQ, h, zk ht]

lemma WQ_of0 {t : ℝ} (ht : 1 < t) (s : V3) (hd : s.b = s.c) (b1 b2 b3 : ℤ) (k1 k2 k3 : ℕ)
    (h1 : -s.b = b1 + k1) (h2 : (s.a - 3 * s.b) / 2 = b2 + k2) (h3 : -2 * s.b = b3 + k3) :
    WQ t s = F0 t * (t ^ b1 * t ^ k1) + 1 * (t ^ b2 * t ^ k2) + F0 t * (t ^ b3 * t ^ k3) := by
  rw [WQ, if_pos hd, if_pos hd, h1, h2, h3, zk ht, zk ht, zk ht]

lemma WQ_of1 {t : ℝ} (ht : 1 < t) (s : V3) (hd : s.b ≠ s.c) (b1 b2 b3 : ℤ) (k1 k2 k3 : ℕ)
    (h1 : -s.b = b1 + k1) (h2 : (s.a - 3 * s.b) / 2 = b2 + k2) (h3 : -2 * s.b = b3 + k3) :
    WQ t s = F1 t * (t ^ b1 * t ^ k1) + 2 * (t ^ b2 * t ^ k2) + F0 t * (t ^ b3 * t ^ k3) := by
  rw [WQ, if_neg hd, if_neg hd, h1, h2, h3, zk ht, zk ht, zk ht]

lemma wgt_up (p : ℝ) (s c : V3) (h : c.b = s.b + 1) : wgt p s c = p := by rw [wgt, if_pos h]
lemma wgt_dn (p : ℝ) (s c : V3) (h : c.b ≠ s.b + 1) : wgt p s c = 1 - p := by rw [wgt, if_neg h]

/-- the statement of the one-step inequalities at a state -/
def StepOK (t : ℝ) (s : V3) : Prop :=
  wgt (pt t) s (c1 s) * VQ t (c1 s) + wgt (pt t) s (c2 s) * VQ t (c2 s) ≤
      Fv t * (VQ t s + (t - 1) * WQ t s) ∧
    wgt (pt t) s (c1 s) * WQ t (c1 s) + wgt (pt t) s (c2 s) * WQ t (c2 s) ≤ Fv t * WQ t s

lemma F0_eq (t : ℝ) : F0 t = F1 t + t := rfl
lemma F1_mul {t : ℝ} (ht : 1 < t) : F1 t * (t - 1) = 3 * t := by
  unfold F1; have : t - 1 ≠ 0 := by linarith
  field_simp

/-! ### type 1: bulk -/

lemma step_bulk {t : ℝ} (ht : 1 < t) (x y z : ℤ) (h1 : x ≥ y + 2) (h2 : y ≥ z) (h3 : z ≥ 1) :
    StepOK t ⟨x, y, z⟩ := by
  obtain ⟨e1, e2⟩ := ch_bulk x y z h1 h2 h3
  unfold StepOK
  rw [e1, e2]
  have h0 := t_pos ht
  rw [wgt_dn _ ⟨x, y, z⟩ ⟨x + 1, y - 1, z - 1⟩ (by dsimp only <;> omega),
    wgt_up _ ⟨x, y, z⟩ ⟨x - 1, y + 1, z + 1⟩ (by dsimp only)]
  rw [VQ_of ht ⟨x, y, z⟩ ((x - 2 * y + z) / 2 - 1) 1 (by dsimp only <;> push_cast <;> omega),
    VQ_of ht ⟨x + 1, y - 1, z - 1⟩ ((x - 2 * y + z) / 2 - 1) 2 (by dsimp only <;> push_cast <;> omega),
    VQ_of ht ⟨x - 1, y + 1, z + 1⟩ ((x - 2 * y + z) / 2 - 1) 0 (by dsimp only <;> push_cast <;> omega)]
  have hWp := W_pos ht ⟨x, y, z⟩
  by_cases hd : y = z
  · rw [WQ_of0 ht ⟨x, y, z⟩ hd (-y - 1) ((x - 3 * y) / 2 - 2) (-2 * y - 2) 1 2 2
        (by dsimp only <;> push_cast <;> omega) (by dsimp only <;> push_cast <;> omega)
        (by dsimp only <;> push_cast <;> omega)] at hWp ⊢
    rw [WQ_of0 ht ⟨x + 1, y - 1, z - 1⟩ (by dsimp only <;> omega) (-y - 1) ((x - 3 * y) / 2 - 2)
        (-2 * y - 2) 2 4 4 (by dsimp only <;> push_cast <;> omega) (by dsimp only <;> push_cast <;> omega)
        (by dsimp only <;> push_cast <;> omega),
      WQ_of0 ht ⟨x - 1, y + 1, z + 1⟩ (by dsimp only <;> omega) (-y - 1) ((x - 3 * y) / 2 - 2)
        (-2 * y - 2) 0 0 0 (by dsimp only <;> push_cast <;> omega) (by dsimp only <;> push_cast <;> omega)
        (by dsimp only <;> push_cast <;> omega)]
    generalize t ^ ((x - 2 * y + z) / 2 - 1) = vB at *
    generalize t ^ (-y - 1) = a at *
    generalize t ^ ((x - 3 * y) / 2 - 2) = g at *
    generalize t ^ (-2 * y - 2) = h at *
    constructor
    · apply comb_qp ht
      have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ t - 1)
        (by positivity : (0:ℝ) ≤ t * (1 + t))) hWp.le
      nlinarith [this]
    · apply comb_qp ht; ring_nf; exact le_refl _
  · rw [WQ_of1 ht ⟨x, y, z⟩ hd (-y - 1) ((x - 3 * y) / 2 - 2) (-2 * y - 2) 1 2 2
        (by dsimp only <;> push_cast <;> omega) (by dsimp only <;> push_cast <;> omega)
        (by dsimp only <;> push_cast <;> omega)] at hWp ⊢
    rw [WQ_of1 ht ⟨x + 1, y - 1, z - 1⟩ (by dsimp only <;> omega) (-y - 1) ((x - 3 * y) / 2 - 2)
        (-2 * y - 2) 2 4 4 (by dsimp only <;> push_cast <;> omega) (by dsimp only <;> push_cast <;> omega)
        (by dsimp only <;> push_cast <;> omega),
      WQ_of1 ht ⟨x - 1, y + 1, z + 1⟩ (by dsimp only <;> omega) (-y - 1) ((x - 3 * y) / 2 - 2)
        (-2 * y - 2) 0 0 0 (by dsimp only <;> push_cast <;> omega) (by dsimp only <;> push_cast <;> omega)
        (by dsimp only <;> push_cast <;> omega)]
    generalize t ^ ((x - 2 * y + z) / 2 - 1) = vB at *
    generalize t ^ (-y - 1) = a at *
    generalize t ^ ((x - 3 * y) / 2 - 2) = g at *
    generalize t ^ (-2 * y - 2) = h at *
    constructor
    · apply comb_qp ht
      have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ t - 1)
        (by positivity : (0:ℝ) ≤ t * (1 + t))) hWp.le
      nlinarith [this]
    · apply comb_qp ht; ring_nf; exact le_refl _

lemma zle {t : ℝ} (ht : 1 < t) {m n : ℤ} (h : m ≤ n) : t ^ m ≤ t ^ n :=
  zpow_le_zpow_right₀ ht.le h

/-! ### type 2: reset `(x,2,0)` -/

lemma step_reset {t : ℝ} (ht : 1 < t) (x : ℤ) (hx : x ≥ 4) (hpx : x % 2 = 0) :
    StepOK t ⟨x, 2, 0⟩ := by
  obtain ⟨e1, e2⟩ := ch_reset x hx
  unfold StepOK
  rw [e1, e2]
  have h0 := t_pos ht
  rw [wgt_dn _ ⟨x, 2, 0⟩ ⟨x + 1, 1, 1⟩ (by dsimp only <;> omega),
    wgt_up _ ⟨x, 2, 0⟩ ⟨x - 1, 3, 1⟩ (by dsimp only <;> omega)]
  rw [VQ_of ht ⟨x, 2, 0⟩ ((x - 6) / 2) 1 (by dsimp only <;> push_cast <;> omega),
    VQ_of ht ⟨x + 1, 1, 1⟩ ((x - 6) / 2) 3 (by dsimp only <;> push_cast <;> omega),
    VQ_of ht ⟨x - 1, 3, 1⟩ ((x - 6) / 2) 0 (by dsimp only <;> push_cast <;> omega)]
  rw [WQ_of1 ht ⟨x, 2, 0⟩ (by dsimp only <;> omega) (-3) ((x - 10) / 2) (-6) 1 2 2
      (by dsimp only <;> push_cast <;> omega) (by dsimp only <;> push_cast <;> omega)
      (by dsimp only <;> push_cast <;> omega),
    WQ_of0 ht ⟨x + 1, 1, 1⟩ (by dsimp only) (-3) ((x - 10) / 2) (-6) 2 4 4
      (by dsimp only <;> push_cast <;> omega) (by dsimp only <;> push_cast <;> omega)
      (by dsimp only <;> push_cast <;> omega),
    WQ_of1 ht ⟨x - 1, 3, 1⟩ (by dsimp only <;> omega) (-3) ((x - 10) / 2) (-6) 0 0 0
      (by dsimp only <;> push_cast <;> omega) (by dsimp only <;> push_cast <;> omega)
      (by dsimp only <;> push_cast <;> omega)]
  have hBg : t ^ ((x - 6) / 2) = t ^ ((x - 10) / 2) * t ^ 2 := by
    rw [← zk ht]; congr 1; push_cast; omega
  have hcg : t ^ (-3 : ℤ) ≤ t ^ ((x - 10) / 2) := zle ht (by omega)
  have hc0 : 0 < t ^ (-3 : ℤ) := zpow_pos h0 _
  have hh0 : 0 < t ^ (-6 : ℤ) := zpow_pos h0 _
  rw [hBg]
  generalize t ^ ((x - 10) / 2) = g at *
  generalize t ^ (-3 : ℤ) = c at *
  generalize t ^ (-6 : ℤ) = h at *
  have hg0 : 0 < g := lt_of_lt_of_le hc0 hcg
  have hF1 := F1_pos ht
  have hF0 := F0_eq t
  have hF0p := F0_pos ht
  constructor
  · apply comb_qp ht
    have k1 : 0 ≤ g * t ^ 3 * ((t - 1) * (t + 2)) := by
      apply mul_nonneg (by positivity); nlinarith
    have k2 : 0 ≤ (t - 1) * (t * (1 + t)) * (F1 t * (c * t ^ 1) + F0 t * (h * t ^ 2)) := by
      apply mul_nonneg (mul_nonneg (by linarith) (by positivity)); positivity
    nlinarith [k1, k2]
  · apply comb_qp ht
    have k1 : 0 ≤ t ^ 3 * (g * t - c) := by
      apply mul_nonneg (by positivity); nlinarith
    rw [hF0]; nlinarith [k1]

/-! ### type 3: bottom `(x,0,0)` -/

lemma step_bottom {t : ℝ} (ht : 1 < t) (x : ℤ) (hx : x ≥ 2) (hpx : x % 2 = 0) :
    StepOK t ⟨x, 0, 0⟩ := by
  obtain ⟨e1, e2⟩ := ch_bottom x hx
  unfold StepOK
  rw [e1, e2]
  have h0 := t_pos ht
  rw [wgt_up _ ⟨x, 0, 0⟩ ⟨x + 1, 1, 1⟩ (by dsimp only <;> omega),
    wgt_up _ ⟨x, 0, 0⟩ ⟨x - 1, 1, 1⟩ (by dsimp only <;> omega)]
  rw [VQ_of ht ⟨x, 0, 0⟩ ((x - 2) / 2) 1 (by dsimp only <;> push_cast <;> omega),
    VQ_of ht ⟨x + 1, 1, 1⟩ ((x - 2) / 2) 1 (by dsimp only <;> push_cast <;> omega),
    VQ_of ht ⟨x - 1, 1, 1⟩ ((x - 2) / 2) 0 (by dsimp only <;> push_cast <;> omega)]
  rw [WQ_of0 ht ⟨x, 0, 0⟩ (by dsimp only) (-1) ((x - 4) / 2) (-2) 1 2 2
      (by dsimp only <;> push_cast <;> omega) (by dsimp only <;> push_cast <;> omega)
      (by dsimp only <;> push_cast <;> omega),
    WQ_of0 ht ⟨x + 1, 1, 1⟩ (by dsimp only) (-1) ((x - 4) / 2) (-2) 0 1 0
      (by dsimp only <;> push_cast <;> omega) (by dsimp only <;> push_cast <;> omega)
      (by dsimp only <;> push_cast <;> omega),
    WQ_of0 ht ⟨x - 1, 1, 1⟩ (by dsimp only) (-1) ((x - 4) / 2) (-2) 0 0 0
      (by dsimp only <;> push_cast <;> omega) (by dsimp only <;> push_cast <;> omega)
      (by dsimp only <;> push_cast <;> omega)]
  have hBg : t ^ ((x - 2) / 2) = t ^ ((x - 4) / 2) * t ^ 1 := by
    rw [← zk ht]; congr 1; push_cast; omega
  have hcd : t ^ (-1 : ℤ) = t ^ (-2 : ℤ) * t ^ 1 := by rw [← zk ht]; norm_num
  have hg0 : 0 < t ^ ((x - 4) / 2) := zpow_pos h0 _
  have hd0 : 0 < t ^ (-2 : ℤ) := zpow_pos h0 _
  rw [hBg, hcd]
  generalize t ^ ((x - 4) / 2) = g at *
  generalize t ^ (-2 : ℤ) = d at *
  have hF0p := F0_pos ht
  constructor
  · apply comb_pp ht
    have k2 : 0 ≤ (t - 1) * (t * (1 + t)) * (F0 t * (d * t ^ 1 * t ^ 1) + F0 t * (d * t ^ 2)) := by
      apply mul_nonneg (mul_nonneg (by linarith) (by positivity)); positivity
    nlinarith [k2]
  · apply comb_pp ht; ring_nf; exact le_refl _

/-! ### type 4: triple tie `(x,x,x)` -/

lemma step_triple {t : ℝ} (ht : 1 < t) (x : ℤ) (hx : x ≥ 1) : StepOK t ⟨x, x, x⟩ := by
  obtain ⟨e1, e2⟩ := ch_triple x hx
  unfold StepOK
  rw [e1, e2]
  have h0 := t_pos ht
  rw [wgt_dn _ ⟨x, x, x⟩ ⟨x + 1, x - 1, x - 1⟩ (by dsimp only <;> omega),
    wgt_up _ ⟨x, x, x⟩ ⟨x + 1, x + 1, x - 1⟩ (by dsimp only)]
  rw [VQ_of ht ⟨x, x, x⟩ (-1) 1 (by dsimp only <;> push_cast <;> omega),
    VQ_of ht ⟨x + 1, x - 1, x - 1⟩ (-1) 2 (by dsimp only <;> push_cast <;> omega),
    VQ_of ht ⟨x + 1, x + 1, x - 1⟩ (-1) 0 (by dsimp only <;> push_cast <;> omega)]
  have hWp := W_pos ht ⟨x, x, x⟩
  rw [WQ_of0 ht ⟨x, x, x⟩ (by dsimp only) (-x - 1) (-x - 1) (-2 * x - 2) 1 1 2
      (by dsimp only <;> push_cast <;> omega) (by dsimp only <;> push_cast <;> omega)
      (by dsimp only <;> push_cast <;> omega)] at hWp ⊢
  rw [WQ_of0 ht ⟨x + 1, x - 1, x - 1⟩ (by dsimp only) (-x - 1) (-x - 1) (-2 * x - 2) 2 3 4
      (by dsimp only <;> push_cast <;> omega) (by dsimp only <;> push_cast <;> omega)
      (by dsimp only <;> push_cast <;> omega),
    WQ_of1 ht ⟨x + 1, x + 1, x - 1⟩ (by dsimp only <;> omega) (-x - 1) (-x - 1) (-2 * x - 2) 0 0 0
      (by dsimp only <;> push_cast <;> omega) (by dsimp only <;> push_cast <;> omega)
      (by dsimp only <;> push_cast <;> omega)]
  have ha0 : 0 < t ^ (-x - 1) := zpow_pos h0 _
  have hv0 : 0 < t ^ (-1 : ℤ) := zpow_pos h0 _
  generalize t ^ (-x - 1) = a at *
  generalize t ^ (-2 * x - 2) = h at *
  generalize t ^ (-1 : ℤ) = v at *
  have hF0 := F0_eq t
  constructor
  · apply comb_qp ht
    have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ t - 1)
      (by positivity : (0:ℝ) ≤ t * (1 + t))) hWp.le
    nlinarith [this]
  · apply comb_qp ht
    have k : 0 ≤ a * t ^ 2 * (t - 1) ^ 2 := by positivity
    rw [hF0]; nlinarith [k]

/-! ### type 5: `(x,x,x-2)` -/

lemma F1_bound {t : ℝ} (ht : 1 < t) : F1 t + t ≤ (F1 t - 2) * t ^ 3 := by
  have hm := F1_mul ht
  have e : (F1 t - 2) * t ^ 3 - (F1 t + t) = F1 t * (t - 1) * (t ^ 2 + t + 1) - 2 * t ^ 3 - t := by
    ring
  rw [hm] at e
  have h0 := t_pos ht
  nlinarith [e]

lemma F1_gt2 {t : ℝ} (ht : 1 < t) : 2 ≤ F1 t := by
  have hm := F1_mul ht; nlinarith

lemma step_dtop {t : ℝ} (ht : 1 < t) (x : ℤ) (hx : x ≥ 3) : StepOK t ⟨x, x, x - 2⟩ := by
  obtain ⟨e1, e2⟩ := ch_dtop x hx
  unfold StepOK
  rw [e1, e2]
  have h0 := t_pos ht
  rw [wgt_dn _ ⟨x, x, x - 2⟩ ⟨x + 1, x - 1, x - 3⟩ (by dsimp only <;> omega),
    wgt_dn _ ⟨x, x, x - 2⟩ ⟨x + 1, x - 1, x - 1⟩ (by dsimp only <;> omega)]
  rw [VQ_of ht ⟨x, x, x - 2⟩ (-1) 0 (by dsimp only <;> push_cast <;> omega),
    VQ_of ht ⟨x + 1, x - 1, x - 3⟩ (-1) 1 (by dsimp only <;> push_cast <;> omega),
    VQ_of ht ⟨x + 1, x - 1, x - 1⟩ (-1) 2 (by dsimp only <;> push_cast <;> omega)]
  have hWp := W_pos ht ⟨x, x, x - 2⟩
  rw [WQ_of1 ht ⟨x, x, x - 2⟩ (by dsimp only <;> omega) (-x) (-x) (-2 * x) 0 0 0
      (by dsimp only <;> push_cast <;> omega) (by dsimp only <;> push_cast <;> omega)
      (by dsimp only <;> push_cast <;> omega)] at hWp ⊢
  rw [WQ_of1 ht ⟨x + 1, x - 1, x - 3⟩ (by dsimp only <;> omega) (-x) (-x) (-2 * x) 1 2 2
      (by dsimp only <;> push_cast <;> omega) (by dsimp only <;> push_cast <;> omega)
      (by dsimp only <;> push_cast <;> omega),
    WQ_of0 ht ⟨x + 1, x - 1, x - 1⟩ (by dsimp only) (-x) (-x) (-2 * x) 1 2 2
      (by dsimp only <;> push_cast <;> omega) (by dsimp only <;> push_cast <;> omega)
      (by dsimp only <;> push_cast <;> omega)]
  have hha : t ^ (-2 * x) = t ^ (-x) * t ^ (-x) := by
    rw [← zpow_add₀ (t_ne ht)]; congr 1; ring
  have ha3 : t ^ (-x) * t ^ 3 ≤ 1 := by
    rw [← zk ht]; rw [show (1 : ℝ) = t ^ (0 : ℤ) by simp]; exact zle ht (by push_cast; omega)
  have ha0 : 0 < t ^ (-x) := zpow_pos h0 _
  have hv0 : 0 < t ^ (-1 : ℤ) := zpow_pos h0 _
  rw [hha] at hWp ⊢
  generalize t ^ (-x) = a at *
  generalize t ^ (-1 : ℤ) = v at *
  have hF0 := F0_eq t
  have hb := F1_bound ht
  have hg2 := F1_gt2 ht
  constructor
  · apply comb_qq ht
    have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ t - 1)
      (by positivity : (0:ℝ) ≤ t * (1 + t))) hWp.le
    nlinarith [this]
  · apply comb_qq ht
    have k1 : (F1 t + t) * a ≤ F1 t - 2 := by
      have : (F1 t + t) * a ≤ (F1 t - 2) * (a * t ^ 3) := by nlinarith
      nlinarith
    have k2 : 0 ≤ t * (t - 1) * a * (F1 t - 2 - (F1 t + t) * a) := by
      apply mul_nonneg (mul_nonneg (mul_nonneg h0.le (by linarith)) ha0.le); linarith
    rw [hF0]; nlinarith [k2]

/-! ### type 6: `(2,2,0)` -/

lemma step_220 {t : ℝ} (ht : 1 < t) : StepOK t ⟨2, 2, 0⟩ := by
  obtain ⟨e1, e2⟩ := ch_220
  unfold StepOK
  rw [e1, e2]
  have h0 := t_pos ht
  rw [wgt_dn _ ⟨2, 2, 0⟩ ⟨3, 1, 1⟩ (by decide)]
  rw [VQ_of ht ⟨2, 2, 0⟩ (-4) 3 (by decide), VQ_of ht ⟨3, 1, 1⟩ (-4) 5 (by decide)]
  rw [WQ_of1 ht ⟨2, 2, 0⟩ (by decide) (-4) (-4) (-4) 2 2 0 (by decide) (by decide) (by decide),
    WQ_of0 ht ⟨3, 1, 1⟩ (by decide) (-4) (-4) (-4) 3 4 2 (by decide) (by decide) (by decide)]
  have ha0 : 0 < t ^ (-4 : ℤ) := zpow_pos h0 _
  generalize t ^ (-4 : ℤ) = a at *
  have hF0 := F0_eq t
  have hm := F1_mul ht
  have hF1 := F1_pos ht
  constructor
  · apply comb_qq ht
    have k1 : 0 ≤ a * t ^ 3 * ((t - 1) * (t + 2)) := by
      apply mul_nonneg (by positivity); nlinarith
    have k2 : 0 ≤ (t - 1) * (t * (1 + t)) * (F1 t * (a * t ^ 2) + F0 t * (a * t ^ 0)) := by
      apply mul_nonneg (mul_nonneg (by linarith) (by positivity)); have := F0_pos ht; positivity
    nlinarith [k1, k2]
  · apply comb_qq ht
    have k : 0 ≤ a * t * (t - 1) * (t ^ 2 + 2 * t) := by
      apply mul_nonneg (mul_nonneg (by positivity) (by linarith)); positivity
    have e : t * (1 + t) * (F1 t * (a * t ^ 2) + 2 * (a * t ^ 2) + F0 t * (a * t ^ 0)) -
        (F0 t * (a * t ^ 3) + 1 * (a * t ^ 4) + F0 t * (a * t ^ 2) +
          (F0 t * (a * t ^ 3) + 1 * (a * t ^ 4) + F0 t * (a * t ^ 2))) =
        a * t * (F1 t * (t - 1) * (t + 1) * (t - 1) - t * (2 * t + 1) * (t - 1)) := by
      rw [hF0]; ring
    rw [hm] at e
    nlinarith [k, e]

/-- **One-step inequalities** at every reachable state. -/
theorem stepOK {t : ℝ} (ht : 1 < t) (s : V3) (hs : Reach s) : StepOK t s := by
  rcases types s hs with ⟨x, y, z, rfl, h1, h2, h3, -, -, -⟩ | ⟨x, rfl, hx, hp⟩ | ⟨x, rfl, hx, hp⟩ |
    ⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩ | rfl
  · exact step_bulk ht x y z h1 h2 h3
  · exact step_reset ht x hx hp
  · exact step_bottom ht x hx hp
  · exact step_triple ht x hx
  · exact step_dtop ht x hx
  · exact step_220 ht

end MM33Q3
