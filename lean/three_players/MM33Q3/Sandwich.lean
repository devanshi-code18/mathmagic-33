import MM33LD.Threshold
import MM33LD.Mono

/-!
# Q3: the polynomial prefactor of `1 - P*` for K = 3 ranking

Part 1. Conservation along the D-process and the error sandwich
`E_y / 6 ≤ 1 - P* ≤ 5 E_y / 6`, `E_y = Σ_{leaves} ψ_N(mid)`.
-/

namespace MM33Q3

open MM33K3

/-- `f` summed over the six signed coordinates, real valued -/
def sv6R (w : V3) (f : ℤ → ℝ) : ℝ := f w.a + f w.b + f w.c + f (-w.a) + f (-w.b) + f (-w.c)

lemma sv6R_act (g : Gen) (w : V3) (f : ℤ → ℝ) : sv6R (act g w) f = sv6R w f := by
  cases g <;> simp only [sv6R, act, neg_neg] <;> ring

lemma sv6R_cn (w : V3) (f : ℤ → ℝ) : sv6R (cn w) f = sv6R w f := by
  refine reduce_sorted (fun w => sv6R (cn w) f = sv6R w f) ?_ ?_ w
  · intro g w h; rwa [cn_act, sv6R_act] at h
  · intro x y z h1 h2 h3; rw [cn_sorted x y z h1 h2 h3]

lemma ψN_up (p : ℝ) (N : ℕ) (T : ℤ) : ψN p (N + 1) (T + 1) = p * ψN p N T := by
  simp only [ψN]
  rw [show ((N + 1 : ℕ) : ℤ) - (T + 1) = (N : ℤ) - T by push_cast; ring, pow_succ]; ring

lemma ψN_down (p : ℝ) (hp : p ≠ 0) (N : ℕ) (T : ℤ) (hT : T ≤ N) :
    ψN p (N + 1) (T - 1) = (1 - p) * ψN p N T := by
  simp only [ψN]
  have h1 : (((N + 1 : ℕ) : ℤ) - (T - 1)) / 2 = ((N : ℤ) - T) / 2 + 1 := by push_cast; omega
  have h2 : (((N : ℤ) - T) / 2 + 1).toNat = (((N : ℤ) - T) / 2).toNat + 1 := by omega
  rw [h1, h2, pow_succ, pow_succ]
  field_simp

lemma ψN_pair (p : ℝ) (hp : p ≠ 0) (N : ℕ) (T : ℤ) (hT : T ≤ N) :
    ψN p (N + 1) (T + 1) + ψN p (N + 1) (T - 1) = ψN p N T := by
  rw [ψN_up, ψN_down p hp N T hT]; ring

/-- one D-step at a leaf preserves the six-order total -/
lemma sv6R_step (p : ℝ) (hp : p ≠ 0) (N : ℕ) (l : V3) (ha : l.a ≤ N) (ha' : -l.a ≤ N)
    (hb : l.b ≤ N) (hb' : -l.b ≤ N) (hc : l.c ≤ N) (hc' : -l.c ≤ N) :
    sv6R (l + sD.v) (ψN p (N + 1)) + sv6R (l - sD.v) (ψN p (N + 1)) = sv6R l (ψN p N) := by
  simp only [sv6R, sD, Sg.v, sgn, V3.add_a, V3.add_b, V3.add_c, V3.sub_a, V3.sub_b, V3.sub_c,
    ite_true, ite_false, Bool.false_eq_true]
  have e1 := ψN_pair p hp N l.a ha
  have e2 := ψN_pair p hp N l.b hb
  have e3 := ψN_pair p hp N l.c hc
  have e4 := ψN_pair p hp N (-l.a) ha'
  have e5 := ψN_pair p hp N (-l.b) hb'
  have e6 := ψN_pair p hp N (-l.c) hc'
  rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6]
  ring_nf

/-- **Conservation.** The six orders' likelihoods summed over the D-process leaves equal `6`. -/
theorem sv6R_total (p : ℝ) (hp : p ≠ 0) :
    ∀ N : ℕ, ((DLeaves N 0).map (fun l => sv6R l (ψN p N))).sum = 6 := by
  intro N
  induction N with
  | zero => simp [DLeaves, sv6R, ψN]; norm_num
  | succ N ih =>
    rw [DLeaves_succ', sum_flatMap_pair, ← ih]
    congr 1
    apply List.map_congr_left
    intro l hl
    obtain ⟨⟨h1, h2, h3, -⟩, h4, -⟩ := DLeaves_inv N 0 srtV_zero l hl
    simp only [V3.zero_a, zero_add] at h4
    rw [sv6R_cn, sv6R_cn]
    exact sv6R_step p hp N l h4 (by omega) (by omega) (by omega) (by omega) (by omega)

lemma sum_map_sub' {β : Type*} (L : List β) (f g : β → ℝ) :
    (L.map (fun x => f x - g x)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma sum_map_const_mul {β : Type*} (L : List β) (f : β → ℝ) (c : ℝ) :
    (L.map (fun x => c * f x)).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- the runner-up path sum `E_y = Σ_{leaves} ψ_N(mid)` -/
noncomputable def Ey (p : ℝ) (N : ℕ) : ℝ := ((DLeaves N 0).map (fun l => ψN p N l.b)).sum

lemma one_sub_opt (p : ℝ) (hp : 1 / 2 < p) (hp1 : p < 1) (N : ℕ) :
    1 - optR3 p N = (6 : ℝ)⁻¹ * ((DLeaves N 0).map (fun l => sv6R l (ψN p N) - ψN p N l.a)).sum := by
  have hp0 : p ≠ 0 := by intro h; rw [h] at hp; norm_num at hp
  rw [optR3_eq_Dsum p hp hp1 N, sum_map_sub', sv6R_total p hp0 N]
  ring

/-- **Error sandwich.** `E_y / 6 ≤ 1 - P*_R(3,N) ≤ 5 E_y / 6`. -/
theorem error_sandwich (p : ℝ) (hp : 1 / 2 < p) (hp1 : p < 1) (N : ℕ) :
    (6 : ℝ)⁻¹ * Ey p N ≤ 1 - optR3 p N ∧ 1 - optR3 p N ≤ 5 / 6 * Ey p N := by
  rw [one_sub_opt p hp hp1 N]
  have hmono := ψN_mono p hp hp1.le N
  have key : ∀ l ∈ DLeaves N 0, ψN p N l.b ≤ sv6R l (ψN p N) - ψN p N l.a ∧
      sv6R l (ψN p N) - ψN p N l.a ≤ 5 * ψN p N l.b := by
    intro l hl
    obtain ⟨⟨h1, h2, h3, -⟩, -⟩ := DLeaves_inv N 0 srtV_zero l hl
    have q1 := hmono (show l.c ≤ l.b by omega)
    have q2 := hmono (show -l.a ≤ l.b by omega)
    have q3 := hmono (show -l.b ≤ l.b by omega)
    have q4 := hmono (show -l.c ≤ l.b by omega)
    have p1 := ψN_pos p hp hp1 N l.c
    have p2 := ψN_pos p hp hp1 N (-l.a)
    have p3 := ψN_pos p hp hp1 N (-l.b)
    have p4 := ψN_pos p hp hp1 N (-l.c)
    simp only [sv6R]
    constructor <;> linarith
  constructor
  · unfold Ey
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact List.sum_le_sum (fun l hl => (key l hl).1)
  · unfold Ey
    have h5 : ((DLeaves N 0).map (fun l => sv6R l (ψN p N) - ψN p N l.a)).sum ≤
        ((DLeaves N 0).map (fun l => 5 * ψN p N l.b)).sum :=
      List.sum_le_sum (fun l hl => (key l hl).2)
    rw [sum_map_const_mul] at h5
    linarith

end MM33Q3
