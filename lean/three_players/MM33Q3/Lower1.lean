import MM33Q3.Main

/-!
# Q3 Part 5 (Theorem L, I): forward functionals

`Mu n f` = `F^{-n}` × (sum over the `2^n` D-paths from `0` of the path weight times `f(end)`);
`Nu n f` = the same for the Doob-transformed (by `U = t^{H - 2y}`) stochastic kernel `Phat`.
-/

set_option linter.deprecated false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace MM33Q3

open MM33K3 NoisyTournament

/-- the normalised one-step operator `K̃ f (x) = Σ_c (w/F) f(c)` -/
noncomputable def Kt (t : ℝ) (f : V3 → ℝ) (x : V3) : ℝ :=
  wgt (pt t) x (c1 x) / Fv t * f (c1 x) + wgt (pt t) x (c2 x) / Fv t * f (c2 x)

/-- forward functional -/
noncomputable def Mu (t : ℝ) : ℕ → (V3 → ℝ) → ℝ
  | 0, f => f 0
  | n + 1, f => Mu t n (Kt t f)

/-- states reachable from the root (root included) -/
def RZ (s : V3) : Prop := s = 0 ∨ Reach s

lemma rz_c (s : V3) (hs : RZ s) : Reach (c1 s) ∧ Reach (c2 s) := by
  rcases hs with rfl | hs
  · rw [c_zero.1, c_zero.2]; exact ⟨reach_111, reach_111⟩
  · exact reach_c s hs

lemma rz_top (s : V3) (hs : RZ s) : (c1 s).a ≤ s.a + 1 ∧ (c2 s).a ≤ s.a + 1 := by
  rcases hs with rfl | hs
  · rw [c_zero.1, c_zero.2]; decide
  · exact top_c s hs.1

lemma wF_nonneg {t : ℝ} (ht : 1 < t) (x c : V3) : 0 ≤ wgt (pt t) x c / Fv t :=
  div_nonneg (wgt_nonneg ht x c) (Fv_pos ht).le

lemma Kt_mono {t : ℝ} (ht : 1 < t) (f g : V3 → ℝ) (x : V3) (h1 : f (c1 x) ≤ g (c1 x))
    (h2 : f (c2 x) ≤ g (c2 x)) : Kt t f x ≤ Kt t g x := by
  unfold Kt
  have := wF_nonneg ht x (c1 x); have := wF_nonneg ht x (c2 x)
  gcongr

/-- monotonicity, using only the values at states reachable by time `n` -/
theorem Mu_mono {t : ℝ} (ht : 1 < t) :
    ∀ (n : ℕ) (f g : V3 → ℝ), (∀ s, RZ s → s.a ≤ n → f s ≤ g s) → Mu t n f ≤ Mu t n g := by
  intro n
  induction n with
  | zero => intro f g h; exact h 0 (Or.inl rfl) (by simp)
  | succ n ih =>
    intro f g h
    apply ih
    intro s hs ha
    obtain ⟨r1, r2⟩ := rz_c s hs
    obtain ⟨a1, a2⟩ := rz_top s hs
    exact Kt_mono ht f g s (h _ (Or.inr r1) (by push_cast; omega)) (h _ (Or.inr r2) (by push_cast; omega))

lemma Kt_add (t : ℝ) (f g : V3 → ℝ) : Kt t (fun s => f s + g s) = fun x => Kt t f x + Kt t g x := by
  funext x; unfold Kt; ring

lemma Kt_smul (t c : ℝ) (f : V3 → ℝ) : Kt t (fun s => c * f s) = fun x => c * Kt t f x := by
  funext x; unfold Kt; ring

theorem Mu_add (t : ℝ) : ∀ (n : ℕ) (f g : V3 → ℝ),
    Mu t n (fun s => f s + g s) = Mu t n f + Mu t n g := by
  intro n
  induction n with
  | zero => intro f g; rfl
  | succ n ih => intro f g; simp only [Mu]; rw [Kt_add, ih]

theorem Mu_smul (t : ℝ) : ∀ (n : ℕ) (c : ℝ) (f : V3 → ℝ),
    Mu t n (fun s => c * f s) = c * Mu t n f := by
  intro n
  induction n with
  | zero => intro c f; rfl
  | succ n ih => intro c f; simp only [Mu]; rw [Kt_smul, ih]

lemma Mu_sub (t : ℝ) (n : ℕ) (f g : V3 → ℝ) :
    Mu t n (fun s => f s - g s) = Mu t n f - Mu t n g := by
  have h := Mu_add t n (fun s => f s - g s) g
  simp only [sub_add_cancel] at h
  linarith

/-- telescoping: `Mu T f = f 0 + Σ_{s<T} Mu s (K̃f - f)` -/
theorem Mu_tel (t : ℝ) (f : V3 → ℝ) :
    ∀ T : ℕ, Mu t T f = f 0 + ∑ s ∈ Finset.range T, Mu t s (fun x => Kt t f x - f x) := by
  intro T
  induction T with
  | zero => simp [Mu]
  | succ T ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, Mu_sub]
    have : Mu t (T + 1) f = Mu t T (Kt t f) := rfl
    rw [this]; ring

/-- Chapman–Kolmogorov with the path sums -/
theorem Mu_A {t : ℝ} (ht : 1 < t) : ∀ (T n : ℕ),
    Mu t T (fun s => A (pt t) n s / Fv t ^ n) = A (pt t) (T + n) 0 / Fv t ^ (T + n) := by
  have hF := (Fv_pos ht).ne'
  have key : ∀ n, Kt t (fun s => A (pt t) n s / Fv t ^ n) =
      fun s => A (pt t) (n + 1) s / Fv t ^ (n + 1) := by
    intro n; funext x; unfold Kt; simp only [A]; field_simp; ring
  intro T
  induction T with
  | zero => intro n; simp [Mu]
  | succ T ih =>
    intro n
    simp only [Mu]; rw [key, ih (n + 1)]
    rw [show T + (n + 1) = T + 1 + n by ring]

lemma Ey_Mu {t : ℝ} (ht : 1 < t) (N : ℕ) :
    Ey (pt t) N / Fv t ^ N = Mu t N (fun _ => 1) := by
  have hp0 : pt t ≠ 0 := by unfold pt; have := t_pos ht; have := den_pos ht; positivity
  have h := Mu_A ht N 0
  simp only [A, pow_zero, div_one, add_zero] at h
  rw [h, Ey_eq_A _ hp0]

/-! ### the Doob transform by `U = t^{H - 2y}` -/

/-- `U = t^{(a - 3b)/2}` -/
noncomputable def UQ (t : ℝ) (s : V3) : ℝ := t ^ ((s.a - 3 * s.b) / 2)

lemma UQ_pos {t : ℝ} (ht : 1 < t) (s : V3) : 0 < UQ t s := zpow_pos (t_pos ht) _

lemma KtU_pos {t : ℝ} (ht : 1 < t) (x : V3) : 0 < Kt t (UQ t) x := by
  unfold Kt
  have := UQ_pos ht (c1 x); have := UQ_pos ht (c2 x)
  have w1 : 0 < wgt (pt t) x (c1 x) / Fv t := by
    apply div_pos _ (Fv_pos ht); unfold wgt; split_ifs
    · unfold pt; have := t_pos ht; have := den_pos ht; positivity
    · rw [one_sub_pt ht]; have := den_pos ht; positivity
  have := wF_nonneg ht x (c2 x)
  positivity

/-- the stochastic kernel `P̂` -/
noncomputable def Phat (t : ℝ) (f : V3 → ℝ) (x : V3) : ℝ :=
  Kt t (fun s => UQ t s * f s) x / Kt t (UQ t) x

noncomputable def Nu (t : ℝ) : ℕ → (V3 → ℝ) → ℝ
  | 0, f => f 0
  | n + 1, f => Nu t n (Phat t f)

lemma Phat_one {t : ℝ} (ht : 1 < t) (x : V3) : Phat t (fun _ => 1) x = 1 := by
  unfold Phat; simp only [mul_one]; exact div_self (KtU_pos ht x).ne'

lemma Phat_mono {t : ℝ} (ht : 1 < t) (f g : V3 → ℝ) (x : V3) (h1 : f (c1 x) ≤ g (c1 x))
    (h2 : f (c2 x) ≤ g (c2 x)) : Phat t f x ≤ Phat t g x := by
  unfold Phat
  apply div_le_div_of_nonneg_right _ (KtU_pos ht x).le
  apply Kt_mono ht
  · exact mul_le_mul_of_nonneg_left h1 (UQ_pos ht _).le
  · exact mul_le_mul_of_nonneg_left h2 (UQ_pos ht _).le

lemma Phat_add {t : ℝ} (f g : V3 → ℝ) :
    Phat t (fun s => f s + g s) = fun x => Phat t f x + Phat t g x := by
  funext x; unfold Phat Kt; ring

lemma Phat_smul {t : ℝ} (c : ℝ) (f : V3 → ℝ) :
    Phat t (fun s => c * f s) = fun x => c * Phat t f x := by
  funext x; unfold Phat Kt; ring

theorem Nu_mono {t : ℝ} (ht : 1 < t) :
    ∀ (n : ℕ) (f g : V3 → ℝ), (∀ s, RZ s → f s ≤ g s) → Nu t n f ≤ Nu t n g := by
  intro n
  induction n with
  | zero => intro f g h; exact h 0 (Or.inl rfl)
  | succ n ih =>
    intro f g h
    apply ih
    intro s hs
    obtain ⟨r1, r2⟩ := rz_c s hs
    exact Phat_mono ht f g s (h _ (Or.inr r1)) (h _ (Or.inr r2))

theorem Nu_add (t : ℝ) : ∀ (n : ℕ) (f g : V3 → ℝ),
    Nu t n (fun s => f s + g s) = Nu t n f + Nu t n g := by
  intro n
  induction n with
  | zero => intro f g; rfl
  | succ n ih => intro f g; simp only [Nu]; rw [Phat_add, ih]

theorem Nu_smul (t : ℝ) : ∀ (n : ℕ) (c : ℝ) (f : V3 → ℝ),
    Nu t n (fun s => c * f s) = c * Nu t n f := by
  intro n
  induction n with
  | zero => intro c f; rfl
  | succ n ih => intro c f; simp only [Nu]; rw [Phat_smul, ih]

lemma Nu_sub (t : ℝ) (n : ℕ) (f g : V3 → ℝ) :
    Nu t n (fun s => f s - g s) = Nu t n f - Nu t n g := by
  have h := Nu_add t n (fun s => f s - g s) g
  simp only [sub_add_cancel] at h
  linarith

theorem Nu_one {t : ℝ} (ht : 1 < t) : ∀ n : ℕ, Nu t n (fun _ => 1) = 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Nu]
    have : Phat t (fun _ => 1) = fun _ => 1 := by funext x; exact Phat_one ht x
    rw [this, ih]

lemma Nu_const {t : ℝ} (ht : 1 < t) (n : ℕ) (c : ℝ) : Nu t n (fun _ => c) = c := by
  have := Nu_smul t n c (fun _ => 1)
  simp only [mul_one] at this
  rw [this, Nu_one ht, mul_one]

theorem Nu_tel (t : ℝ) (f : V3 → ℝ) :
    ∀ T : ℕ, Nu t T f = f 0 + ∑ s ∈ Finset.range T, Nu t s (fun x => Phat t f x - f x) := by
  intro T
  induction T with
  | zero => simp [Nu]
  | succ T ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, Nu_sub]
    have : Nu t (T + 1) f = Nu t T (Phat t f) := rfl
    rw [this]; ring

/-- `K̃U ≥ U` on reachable states (proved type by type in `Lower2`) is the only input of the
comparison `Mu (U g) ≥ Nu g`. -/
theorem Mu_ge_Nu {t : ℝ} (ht : 1 < t) (hU : ∀ x, RZ x → UQ t x ≤ Kt t (UQ t) x) :
    ∀ (n : ℕ) (g : V3 → ℝ), (∀ s, RZ s → 0 ≤ g s) →
      Nu t n g ≤ Mu t n (fun s => UQ t s * g s) := by
  intro n
  induction n with
  | zero => intro g _; simp [Nu, Mu, UQ]
  | succ n ih =>
    intro g hg
    simp only [Nu, Mu]
    have hpg : ∀ s, RZ s → 0 ≤ Phat t g s := by
      intro s hs
      obtain ⟨r1, r2⟩ := rz_c s hs
      have := Phat_mono ht (fun _ => 0) g s (hg _ (Or.inr r1)) (hg _ (Or.inr r2))
      simpa [Phat, Kt] using this
    calc Nu t n (Phat t g) ≤ Mu t n (fun s => UQ t s * Phat t g s) := ih _ hpg
      _ ≤ Mu t n (Kt t (fun s => UQ t s * g s)) := by
        apply Mu_mono ht
        intro s hs _
        have hk := KtU_pos ht s
        have e : Kt t (fun s => UQ t s * g s) s = Kt t (UQ t) s * Phat t g s := by
          unfold Phat; field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right (hU s hs) (hpg s hs)

end MM33Q3
