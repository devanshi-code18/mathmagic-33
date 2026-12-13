module

public import LE.Split

@[expose] public section

open scoped BigOperators
noncomputable section

namespace LE

/-- Truthful-result probability after exponential tilting by `a`. -/
def tiltBias (p a : ℝ) : ℝ := p * Real.exp (-logOdds p * a) / coefficient p a

private lemma exp_logOdds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    Real.exp (logOdds p) = p / (1-p) := by
  rw [logOdds, Real.exp_sub, Real.exp_log hp, Real.exp_log (by linarith : 0 < 1-p)]

private lemma exp_neg_logOdds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    Real.exp (-logOdds p) = (1-p) / p := by
  rw [logOdds, neg_sub, Real.exp_sub, Real.exp_log hp, Real.exp_log (by linarith : 0 < 1-p)]

private lemma tilt_cross {p : ℝ} (hp : 0 < p) (hp' : p < 1) (a : ℝ) :
    p * Real.exp (-logOdds p * (1-a)) = (1-p) * Real.exp (logOdds p * a) := by
  rw [show -logOdds p * (1-a) = -logOdds p + logOdds p * a by ring,
    Real.exp_add, exp_neg_logOdds hp hp']
  field_simp

private lemma tilt_compl {p : ℝ} (hp : 0 < p) (hp' : p < 1) (a : ℝ) :
    1 - tiltBias p a = (1-p) * Real.exp (logOdds p * a) / coefficient p a := by
  unfold tiltBias
  rw [sub_eq_iff_eq_add, ← add_div, add_comm ((1-p)*_), tilt_pair_identity hp hp',
    div_self (coefficient_pos hp hp' a).ne']

private lemma tilt_symm {p : ℝ} (hp : 0 < p) (hp' : p < 1) (a : ℝ) :
    tiltBias p (1-a) = 1 - tiltBias p a := by
  rw [tilt_compl hp hp', tiltBias, coefficient_symm, tilt_cross hp hp']

private lemma tilt_range {p : ℝ} (hp : 0 < p) (hp' : p < 1) (a : ℝ) :
    0 < tiltBias p a ∧ tiltBias p a < 1 := by
  have hF := coefficient_pos hp hp' a
  have hq : 0 < 1-p := by linarith
  constructor
  · unfold tiltBias; positivity
  · have h := tilt_compl hp hp' a
    have hpos : 0 < (1-p) * Real.exp (logOdds p*a) / coefficient p a := by positivity
    linarith

private lemma tilt_ge_half {p a : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1) (ha : a ≤ 1/2) :
    1/2 ≤ tiltBias p a := by
  have hp0 : 0 < p := by linarith
  have hq : 0 ≤ 1-p := by linarith
  have hRate := logOdds_nonneg hp hp'
  have h := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (show a ≤ (1-a) by linarith) hRate)) hq
  rw [← tilt_cross hp0 hp' (1-a), show 1 - (1-a) = a by ring] at h
  have hd := div_le_div_of_nonneg_right h (coefficient_pos hp0 hp' a).le
  rw [← tilt_compl hp0 hp' a] at hd
  change 1 - tiltBias p a ≤ tiltBias p a at hd
  linarith

lemma tiltBias_drift_range {p a : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1) (ha : a ≤ 1/2) :
    0 ≤ 2*tiltBias p a-1 ∧ 2*tiltBias p a-1 ≤ 1 := by
  constructor
  · linarith only [tilt_ge_half hp hp' ha]
  · linarith only [(tilt_range (by linarith : 0 < p) hp' a).2]

private lemma bias_untwist {p : ℝ} (hp : 0 < p) (hp' : p < 1) (a : ℝ) :
    p = tiltBias p a * Real.exp (Real.log (coefficient p a) + logOdds p*a) := by
  have hF := coefficient_pos hp hp' a
  rw [tiltBias, Real.exp_add, Real.exp_log hF]
  calc
    _ = p * (Real.exp (-logOdds p * a) * Real.exp (logOdds p*a)) := by
      rw [← Real.exp_add]; simp [neg_mul]
    _ = _ := by field_simp

private lemma bias_compl_untwist {p : ℝ} (hp : 0 < p) (hp' : p < 1) (a : ℝ) :
    1-p = (1 - tiltBias p a) * Real.exp (Real.log (coefficient p a) - logOdds p*a) := by
  have hF := coefficient_pos hp hp' a
  rw [tilt_compl hp hp', Real.exp_sub, Real.exp_log hF]
  field_simp

private lemma tilt_log_drift_nonpos {p : ℝ} (hp : 0 < p) (hp' : p < 1) (a : ℝ) :
    Real.log (coefficient p a) + (logOdds p*a)*(2*tiltBias p a - 1) ≤ 0 := by
  let r := tiltBias p a
  let F := Real.log (coefficient p a)
  let c := logOdds p*a
  let t : Tree Unit Unit 1 := Tree.node () (.leaf ()) (.leaf ())
  let f : Path 1 → ℝ := fun z => if z 0 then F+c else F-c
  have hr := tilt_range hp hp' a
  have h := Tree.exp_expect_le (fun _ => r) (fun _ => ⟨hr.1.le, hr.2.le⟩) t f
  have hL : t.expect (fun _ => r) f = F+c*(2*r-1) := by
    simp [t, f, Tree.expect_node, Tree.expect_leaf]
    ring
  have hR : t.expect (fun _ => r) (fun z => Real.exp (f z)) = 1 := by
    simp [t, f, Tree.expect_node, Tree.expect_leaf]
    change (1-tiltBias p a)*Real.exp (Real.log (coefficient p a)-logOdds p*a) +
      tiltBias p a*Real.exp (Real.log (coefficient p a)+logOdds p*a) = 1
    rw [← bias_untwist hp hp', ← bias_compl_untwist hp hp']
    ring
  rw [hL, hR] at h
  have h0 : Real.exp (F+c*(2*r-1)) ≤ Real.exp 0 := by simpa using h
  exact Real.exp_le_exp.mp h0

private def resultSign (o : Bool) : ℝ := if o then 1 else -1

private def classFlag {Q ι : Type*} [DecidableEq ι] (idx : Q → ι) (i : ι) (e : Q) : ℝ :=
  if idx e = i then 1 else 0

private def count {Q A ι : Type*} [DecidableEq ι] {n : ℕ} (t : Tree Q A n)
    (idx : Q → ι) (i : ι) (z : Path n) : ℝ := t.score (fun _ e _ => classFlag idx i e) z

private def walk {Q A ι : Type*} [DecidableEq ι] {n : ℕ} (t : Tree Q A n)
    (idx : Q → ι) (i : ι) (z : Path n) : ℝ := t.score (fun _ e o => classFlag idx i e * resultSign o) z

private lemma count_le {Q A ι : Type*} [DecidableEq ι] {n : ℕ} (t : Tree Q A n)
    (idx : Q → ι) (i : ι) (z : Path n) : count t idx i z ≤ (n:ℝ) := by
  unfold count
  simpa [Tree.score_const] using
    t.score_mono _ (fun _ _ _ => 1) (fun _ e _ => by unfold classFlag; split <;> norm_num) z

private lemma exists_small_count {Q A ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n m : ℕ} (t : Tree Q A n) (idx : Q → ι) (z : Path n) (hn : n ≤ Fintype.card ι * m) :
    ∃ i, count t idx i z ≤ (m:ℝ) := by
  have hsum : (∑ i : ι, count t idx i z) = (n:ℝ) := by
    unfold count
    rw [← Tree.score_sum]
    have h : (fun (_ : Fin n) (e : Q) (_ : Bool) => ∑ i : ι, classFlag idx i e) = fun _ _ _ => 1 := by
      funext j e o
      simp [classFlag]
    rw [h, Tree.score_const, mul_one]
  by_contra! bad
  have hs := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => bad i)
  simp [hsum] at hs
  exact (not_lt_of_ge (by exact_mod_cast hn)) hs

private lemma centered_coin {Q A : Type*} {n : ℕ} (t : Tree Q A n) (θ : Q → ℝ)
    (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (r : ℝ) (flag : Q → ℝ)
    (hflag : ∀ e, flag e = 0 ∨ (flag e = 1 ∧ θ e = r)) :
    let f z := t.score (fun _ e o => flag e * (resultSign o - (2*r-1))) z
    t.expect θ f = 0 ∧ t.expect θ (fun z => |f z|) ≤ Real.sqrt ((n:ℝ)+1) := by
  dsimp
  let g : Fin n → Q → Bool → ℝ := fun _ e o => flag e * (resultSign o - (2*r-1))
  have h₁ (j : Fin n) (e : Q) : (1-θ e)*g j e false + θ e*g j e true = 0 := by
    rcases hflag e with he|⟨he, he'⟩
    · simp [g, he]
    · simp [g, he, he', resultSign]; ring
  have h₂ (j : Fin n) (e : Q) : (1-θ e)*(g j e false)^2 + θ e*(g j e true)^2 ≤ 1 := by
    rcases hflag e with h|⟨h, h'⟩
    · norm_num [g, h]
    · simp [g, h, h', resultSign]
      nlinarith only [sq_nonneg (2*r-1)]
  exact ⟨Tree.centered_score_expect θ t g h₁,
    Tree.abs_expect_le_sqrt θ hθ t (t.score g) (Tree.centered_score_secondMoment θ hθ t g h₁ h₂)⟩

private lemma centered_walk {Q A ι : Type*} [DecidableEq ι] {n : ℕ} (t : Tree Q A n)
    (θ : Q → ℝ) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (r : ℝ)
    (idx : Q → ι) (i : ι) (hri : ∀ e, idx e = i → θ e = r) :
    let f z := walk t idx i z - (2*r-1)*count t idx i z
    t.expect θ f = 0 ∧ t.expect θ (fun z => |f z|) ≤ Real.sqrt ((n:ℝ)+1) := by
  have hf (z : Path n) : walk t idx i z - (2*r-1)*count t idx i z =
      t.score (fun _ e o => classFlag idx i e * (resultSign o - (2*r-1))) z := by
    unfold count walk
    rw [← Tree.score_mul, ← Tree.score_sub]
    congr 1
    funext j e o
    ring
  dsimp
  simp_rw [hf]
  exact centered_coin t θ hθ r (classFlag idx i) (fun e => by
    by_cases h : idx e = i
    · exact Or.inr ⟨by simp [classFlag, h], hri e h⟩
    · exact Or.inl (by simp [classFlag, h]))

def flipped {Q ι : Type*} [DecidableEq ι] (p : ℝ) (idx : Q → ι) (i : ι) (e : Q) : ℝ :=
  if idx e = i then 1-p else p

private lemma flipped_likelihood {Q A ι : Type*} [DecidableEq ι] {n : ℕ} (t : Tree Q A n)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (idx : Q → ι) (i : ι) (z : Path n) :
    t.weight (flipped p idx i) z = t.weight (fun _ => p) z *
      Real.exp (-logOdds p * walk t idx i z) := by
  unfold walk
  rw [← Tree.score_mul]
  apply Tree.weight_change
  · intro e
    by_cases h : idx e = i
    · simp [flipped, classFlag, h, resultSign, exp_logOdds hp hp']
      field_simp
    · simp [flipped, classFlag, h]
  · intro e
    by_cases h : idx e = i
    · simp [flipped, classFlag, h, resultSign, exp_neg_logOdds hp hp']
      field_simp
    · simp [flipped, classFlag, h]

private def totalWalk {Q A : Type*} {n : ℕ} (t : Tree Q A n) (z : Path n) : ℝ :=
  t.score (fun _ _ o => resultSign o) z

private lemma totalWalk_mean {Q A : Type*} {n : ℕ} (t : Tree Q A n) {r : ℝ}
    (hr : 0 ≤ r ∧ r ≤ 1) :
    t.expect (fun _ => r) (totalWalk t) = (n:ℝ)*(2*r-1) := by
  have h := (centered_coin t (fun _ => r) (fun _ => hr) r (fun _ => 1)
    (fun _ => Or.inr ⟨rfl,rfl⟩)).1
  have hd : (fun z => t.score (fun _ _ o => (1:ℝ)*(resultSign o-(2*r-1))) z) =
      (fun z => -((n:ℝ)*(2*r-1)) + t.score (fun _ _ o => resultSign o) z) := by
    funext z
    simp only [one_mul]
    rw [Tree.score_sub, Tree.score_const]
    ring
  change t.expect (fun _ => r) (fun z => t.score (fun _ _ o => (1:ℝ)*(resultSign o-(2*r-1))) z) = 0 at h
  rw [hd, Tree.expect_add, Tree.expect_const] at h
  unfold totalWalk
  linarith only [h]

private lemma prefix_change {Q A : Type*} {n : ℕ} (t : Tree Q A n)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (a : ℝ) (z : Path n) :
    t.weight (fun _ => p) z = t.weight (fun _ => tiltBias p a) z *
      Real.exp ((n:ℝ)*Real.log (coefficient p a) + (logOdds p*a)*totalWalk t z) := by
  unfold totalWalk
  rw [← Tree.score_const t _ z, ← Tree.score_mul, ← Tree.score_add]
  apply Tree.weight_change
  · intro e
    simpa [resultSign, sub_eq_add_neg] using bias_compl_untwist hp hp' a
  · intro e
    simpa [resultSign] using bias_untwist hp hp' a

private def postBias {Q ι : Type*} [DecidableEq ι] (p a : ℝ) (idx : Q → ι) (i : ι) (e : Q) : ℝ :=
  if idx e = i then 1-tiltBias p a else p

private lemma post_change {Q A ι : Type*} [DecidableEq ι] {m : ℕ} (t : Tree Q A m)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (a : ℝ) (idx : Q → ι) (i : ι) (z : Path m) :
    t.weight (fun _ => p) z = t.weight (postBias p a idx i) z *
      Real.exp (Real.log (coefficient p a)*count t idx i z + (logOdds p*(1-a))*walk t idx i z) := by
  unfold count walk
  rw [← Tree.score_mul, ← Tree.score_mul, ← Tree.score_add]
  apply Tree.weight_change
  · intro e
    by_cases h : idx e = i
    · have haux := bias_compl_untwist hp hp' (1-a)
      rw [coefficient_symm, tilt_symm hp hp'] at haux
      simpa [postBias, classFlag, h, resultSign, sub_eq_add_neg] using haux
    · simp [postBias, classFlag, h]
  · intro e
    by_cases h : idx e = i
    · simpa [postBias, classFlag, h, resultSign, coefficient_symm, tilt_symm hp hp'] using
        bias_untwist hp hp' (1-a)
    · simp [postBias, classFlag, h]

private lemma suffix_bound {Q A ι : Type*} [DecidableEq ι] {m : ℕ} (t : Tree Q A m)
    {p a : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1) (ha : a ≤ 1/2) (idx : Q → ι) (i : ι)
    (X u : ℝ) (hu : u ≤ (m:ℝ)) :
    let mu := 2*tiltBias p a-1
    let r := logOdds p
    ∑ y, min (t.weight (fun _ => p) y)
        (Real.exp (-r*X) * t.weight (flipped p idx i) y) ≥
      Real.exp ((m:ℝ)*Real.log (coefficient p a) - (r*(1-a))*mu*m -
        r*|X - mu*u| - r*Real.sqrt ((m:ℝ)+1)) := by
  dsimp only
  let r := logOdds p
  let F := Real.log (coefficient p a)
  let mu := 2*tiltBias p a-1
  let b := 1-a
  let θ := postBias p a idx i
  let D y := walk t idx i y + mu*count t idx i y
  let f y := F*count t idx i y + (r*b)*walk t idx i y - r*max (X + walk t idx i y) 0
  have hp0 : 0 < p := by linarith
  have hr : 0 ≤ r := logOdds_nonneg hp hp'
  have hmu : 0 ≤ mu := by dsimp [mu]; linarith only [tilt_ge_half hp hp' ha]
  have hF : F + (r*a)*mu ≤ 0 := tilt_log_drift_nonpos hp0 hp' a
  have hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1 := by
    intro e
    have ht := tilt_range hp0 hp' a
    dsimp [θ, postBias]
    split <;> constructor <;> linarith
  have hd := centered_walk t θ hθ (1-tiltBias p a) idx i (fun e heq => by simp [θ, postBias, heq])
  have hd' : (fun y => walk t idx i y - (2*(1-tiltBias p a)-1)*count t idx i y) = D := by
    funext y; dsimp [D, mu]; ring
  have hd'' := congrArg (fun H : Path m → ℝ => fun y => |H y|) hd'
  dsimp only at hd hd''
  rw [hd', hd''] at hd
  have hpt (y : Path m) :
      (m:ℝ)*F - (r*b)*mu*m - r*|X-mu*u| + (r*b)*D y - r*|D y| ≤ f y := by
    let c := count t idx i y
    let T := walk t idx i y
    have hc : c ≤ (m:ℝ) := count_le t idx i y
    have hL : max (X+T) 0 ≤ mu*((m:ℝ)-c) + |X-mu*u| + |D y| := by
      apply max_le
      · have h₀ := mul_nonneg hmu (sub_nonneg.mpr hu)
        have h₁ := le_abs_self (X-mu*u)
        have h₂ := le_abs_self (D y)
        dsimp [D, c, T] at *
        linarith only [h₀, h₁, h₂]
      · positivity [sub_nonneg.mpr hc]
    have h₁ := mul_le_mul_of_nonneg_left hL hr
    have h₂ := mul_nonneg (neg_nonneg.mpr hF) (sub_nonneg.mpr hc)
    dsimp [f, D, c, T, b] at *
    linarith only [h₁, h₂]
  have hEf := Tree.expect_le θ hθ t hpt
  have hform : (fun y => (m:ℝ)*F - (r*b)*mu*m - r*|X-mu*u| + (r*b)*D y - r*|D y|) =
      (fun y => ((m:ℝ)*F-(r*b)*mu*m-r*|X-mu*u|) + ((r*b)*D y + (-r)*|D y|)) := by
    funext y; ring
  rw [hform, Tree.expect_add, Tree.expect_const, Tree.expect_add, Tree.expect_mul, Tree.expect_mul, hd.1] at hEf
  have hab := mul_le_mul_of_nonneg_left hd.2 hr
  have hLe : (m:ℝ)*F - (r*b)*mu*m - r*|X-mu*u| - r*Real.sqrt ((m:ℝ)+1) ≤ t.expect θ f := by
    linarith only [hEf, hab]
  calc
    _ ≤ Real.exp (t.expect θ f) := Real.exp_le_exp.mpr hLe
    _ ≤ t.expect θ (fun y => Real.exp (f y)) := Tree.exp_expect_le θ hθ t f
    _ ≤ _ := by
      unfold Tree.expect
      apply Finset.sum_le_sum
      intro y _
      rw [flipped_likelihood t hp0 hp' idx i y, post_change t hp0 hp' a idx i y]
      have hmass := Tree.weight_nonneg θ hθ t y
      have h₁ := le_max_left (X + walk t idx i y) (0:ℝ)
      have h₂ := le_max_right (X + walk t idx i y) (0:ℝ)
      have hX := mul_le_mul_of_nonneg_left h₁ hr
      have hZ := mul_nonneg hr h₂
      apply le_min
      · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp [f, F, r, b]; linarith only [hZ])) hmass
      · let g := F*count t idx i y + (r*b)*walk t idx i y
        have hEq : Real.exp (-r*X)*(t.weight θ y*Real.exp g*Real.exp (-r*walk t idx i y)) =
            t.weight θ y*Real.exp (g-r*(X+walk t idx i y)) := by
          rw [show g-r*(X+walk t idx i y) = (-r*X+g) + (-r*walk t idx i y) by ring]
          simp only [Real.exp_add]
          ring
        change t.weight θ y*Real.exp (f y) ≤ Real.exp (-r*X)*(t.weight θ y*Real.exp g*Real.exp (-r*walk t idx i y))
        rw [hEq]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp [f, g]; linarith only [hX])) hmass

/-- Sharp finite converse for queries partitioned into disjoint flip classes.
`loss z` may be any pointwise loss mass that dominates the smaller of the reference
likelihood and each class-flipped likelihood. -/
theorem lossMass_lower_of_class_flips {Q A ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {m n : ℕ} (t : Tree Q A (m+n)) (idx : Q → ι) (hn : n ≤ Fintype.card ι * m)
    {p a : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1) (ha : a ≤ 1/2)
    (loss : Path (m+n) → ℝ)
    (hLoss : ∀ z i, min (t.weight (fun _ => p) z) (t.weight (flipped p idx i) z) ≤ loss z) :
    Real.exp (-((m:ℝ)+(n:ℝ))*cher p a - logOdds p *
      ((2*tiltBias p a-1)*((m:ℝ)-a*((m:ℝ)+(n:ℝ))) +
        (Fintype.card ι:ℝ)*Real.sqrt ((n:ℝ)+1)+Real.sqrt ((m:ℝ)+1))) ≤ ∑ z, loss z := by
  classical
  let tr := t.cut m
  let r := logOdds p
  let F := Real.log (coefficient p a)
  let v := tiltBias p a
  let mu := 2*v-1
  let b := 1-a
  let Ip := fun x => Classical.choose (exists_small_count tr idx x hn)
  let H (i : ι) (x : Path n) := |walk tr idx i x - mu*count tr idx i x|
  let f (x : Path n) := (((m:ℝ)+(n:ℝ))*F-(r*b)*mu*m-r*Real.sqrt ((m:ℝ)+1)) +
    ((r*a)*totalWalk tr x + (-r)*(∑ i, H i x))
  have hp0 : 0 < p := by linarith
  have hv := tilt_range hp0 hp' a
  have hθ : ∀ (_ : Q), 0 ≤ v ∧ v ≤ 1 := fun _ => ⟨hv.1.le, hv.2.le⟩
  have hr : 0 ≤ r := logOdds_nonneg hp hp'
  have hH (i : ι) : tr.expect (fun _ => v) (H i) ≤ Real.sqrt ((n:ℝ)+1) :=
    (centered_walk tr (fun _ => v) hθ v idx i (fun _ _ => rfl)).2
  have hsum : tr.expect (fun _ => v) (fun x => ∑ i, H i x) ≤
      (Fintype.card ι:ℝ)*Real.sqrt ((n:ℝ)+1) := by
    unfold Tree.expect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i : ι, Real.sqrt ((n:ℝ)+1) := Finset.sum_le_sum (fun i _ => hH i)
      _ = _ := by simp
  have hEff : -((m:ℝ)+(n:ℝ))*cher p a - r *
      (mu*((m:ℝ)-a*((m:ℝ)+(n:ℝ))) + (Fintype.card ι:ℝ)*Real.sqrt ((n:ℝ)+1)+Real.sqrt ((m:ℝ)+1)) ≤
      tr.expect (fun _ => v) f := by
    have hsumr := mul_le_mul_of_nonneg_left hsum hr
    dsimp only [f]
    rw [Tree.expect_add, Tree.expect_const, Tree.expect_add, Tree.expect_mul, Tree.expect_mul,
      totalWalk_mean tr ⟨hv.1.le,hv.2.le⟩]
    change -((m:ℝ)+(n:ℝ))*cher p a - r * _ ≤ _
    unfold cher
    change _ ≤ (((m:ℝ)+(n:ℝ))*F-(r*b)*mu*m-r*Real.sqrt ((m:ℝ)+1)) +
      ((r*a)*((n:ℝ)*mu)+(-r)*tr.expect (fun _ => v) (fun x => ∑ i, H i x))
    dsimp [b, F] at *
    linarith only [hsumr]
  have hPoint (x : Path n) : tr.weight (fun _ => v) x * Real.exp (f x) ≤
      ∑ y, loss (appendPath m x y) := by
    let i := Ip x
    let X := walk tr idx i x
    let u := count tr idx i x
    have hu : u ≤ (m:ℝ) := Classical.choose_spec (exists_small_count tr idx x hn)
    have hHi : H i x ≤ ∑ j, H j x := Finset.single_le_sum
      (f := fun j : ι => H j x) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    let pre := tr.weight (fun _ => p) x
    let post := tr.guess x
    let fs := (m:ℝ)*F - (r*b)*mu*m-r*H i x-r*Real.sqrt ((m:ℝ)+1)
    have hpre : 0 ≤ pre := Tree.weight_nonneg _ (fun _ => ⟨hp0.le, hp'.le⟩) tr x
    have hw := Tree.weight_nonneg (fun _ => v) hθ tr x
    calc
      _ ≤ pre * Real.exp fs := by
        rw [show pre = _ from prefix_change tr hp0 hp' a x, mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hw
        have hrH := mul_le_mul_of_nonneg_left hHi hr
        dsimp [f, fs, v, r, b, F] at *
        linarith only [hrH]
      _ ≤ pre * (∑ y, min (post.weight (fun _ => p) y)
          (Real.exp (-r*X)*post.weight (flipped p idx i) y)) :=
        mul_le_mul_of_nonneg_left (suffix_bound post hp hp' ha idx i X u hu) hpre
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro y _
        have h₀ := hLoss (appendPath m x y) i
        rw [Tree.weight_append (fun _ => p), Tree.weight_append (flipped p idx i),
          flipped_likelihood tr hp0 hp' idx i x] at h₀
        have hA : ∀ v w : ℝ, pre * min v w = min (pre*v) (pre*w) := by
          intro v w
          rcases le_total v w with h|h
          · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h hpre)]
          · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h hpre)]
        rw [hA]
        simpa only [mul_assoc] using h₀
  calc
    _ ≤ Real.exp (tr.expect (fun _ => v) f) := Real.exp_le_exp.mpr hEff
    _ ≤ tr.expect (fun _ => v) (fun x => Real.exp (f x)) := Tree.exp_expect_le _ hθ tr f
    _ ≤ _ := by
      rw [sum_path_append]
      exact Finset.sum_le_sum (fun x _ => hPoint x)

end LE
