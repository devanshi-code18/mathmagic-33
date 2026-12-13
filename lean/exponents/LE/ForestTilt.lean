module

public import LE.Shared

@[expose] public section

open scoped BigOperators
noncomputable section

namespace LE

def cheapest (a x : ℝ) : ℝ := min (a*x) ((1-a)*x)

private lemma cheapest_split (a x y : ℝ) : cheapest a x + cheapest a y ≤ cheapest a (x+y) := by
  unfold cheapest
  apply le_min
  · linarith only [min_le_left (a*x) ((1-a)*x), min_le_left (a*y) ((1-a)*y)]
  · linarith only [min_le_right (a*x) ((1-a)*x), min_le_right (a*y) ((1-a)*y)]

private lemma cheapest_le_pos (a x M : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ 1-a) (h : x ≤ M+1) :
    cheapest a x ≤ (if 0 < x then a*(M+1) else 0) := by
  by_cases hx : 0 < x
  · simp only [ite_eq_left hx]
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left h ha)
  · simp only [ite_eq_right hx]
    exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos hb (le_of_not_gt hx))

private lemma cheapest_witness (a v y M : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hy : y ≤ 0) (hv : M ≤ |v|) :
    cheapest a v + cheapest a (y-v) ≤ -((1-a)-a)*M := by
  have hab : 0 ≤ (1-a)-a := by linarith
  have hb : 0 ≤ 1-a := by linarith
  by_cases hs : 0 ≤ v
  · rw [abs_of_nonneg hs] at hv
    have h₁ := mul_le_mul_of_nonneg_left hv hab
    have h₂ := mul_nonpos_of_nonneg_of_nonpos hb hy
    unfold cheapest
    linarith only [h₁, h₂, min_le_left (a*v) ((1-a)*v), min_le_right (a*(y-v)) ((1-a)*(y-v))]
  · rw [abs_of_neg (lt_of_not_ge hs)] at hv
    have h₁ := mul_le_mul_of_nonneg_left hv hab
    have h₂ := mul_nonpos_of_nonneg_of_nonpos ha hy
    unfold cheapest
    linarith only [h₁, h₂, min_le_right (a*v) ((1-a)*v), min_le_left (a*(y-v)) ((1-a)*(y-v))]

/-- T3's deterministic two-block inequality, for each path satisfying the forest
record invariants. The case `M=0` needs no witness edge. -/
theorem forest_two_block_score {E : Type*} [Fintype E] (K : ℕ) (hK : 2 ≤ K)
    (x y : E → ℝ) (M : ℝ) (_hM : 0 ≤ M) (hbound : ∀ e, y e ≤ M+1)
    (hcard : (Finset.univ.filter (fun e => 0 < y e)).card ≤ K-2)
    (hWitness : M = 0 ∨ ∃ e, y e ≤ 0 ∧ M ≤ |x e|) :
    let a := 1/(K:ℝ)
    ∑ e, (cheapest a (x e) + cheapest a (y e - x e)) ≤ a * (K-2 : ℕ) := by
  classical
  dsimp only
  let a := 1/(K:ℝ)
  have hK0 : (0:ℝ) < K := by positivity
  have hK2 : (2:ℝ) ≤ K := by exact_mod_cast hK
  have ha : 0 ≤ a := by positivity
  have ha' : a ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hK2
  have hb : 0 ≤ 1-a := by linarith
  let C := a*(M+1)
  let pos (e : E) := if 0 < y e then C else 0
  have hs (e : E) : cheapest a (x e) + cheapest a (y e - x e) ≤ pos e := by
    refine (cheapest_split a (x e) (y e-x e)).trans ?_
    rw [show x e + (y e - x e) = y e by ring]
    exact cheapest_le_pos a (y e) M ha hb (hbound e)
  have hnm : (↑(K-2 : ℕ):ℝ) = (K:ℝ)-2 := Nat.cast_sub hK
  have hbal : ((1-a)-a) = a * (K-2 : ℕ) := by
    rw [hnm]
    dsimp [a]
    field_simp
    ring
  have hPos : (∑ e, pos e) ≤ (↑(K-2 : ℕ):ℝ)*C := by
    unfold pos
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity [C])
  rcases hWitness with hzero|⟨w, hy, hx⟩
  · have h := (Finset.sum_le_sum (fun e _ => hs e)).trans hPos
    simpa [C, hzero, a, mul_comm] using h
  · let d := ((1-a)-a)*M
    have hpw : pos w = 0 := by simp [pos, not_lt_of_ge hy]
    have hW : ∀ e, cheapest a (x e) + cheapest a (y e-x e) ≤ pos e - (if e=w then d else 0) := by
      intro e
      by_cases he : e = w
      · subst e
        have hh := cheapest_witness a (x w) (y w) M ha ha' hy hx
        simp [hpw, d]
        linarith only [hh]
      · simpa [he] using hs e
    calc
      _ ≤ ∑ e, (pos e - (if e=w then d else 0)) := Finset.sum_le_sum (fun e _ => hW e)
      _ = (∑ e, pos e) - d := by simp [Finset.sum_sub_distrib]
      _ ≤ (↑(K-2 : ℕ):ℝ)*C-d := sub_le_sub_right hPos d
      _ = _ := by dsimp [C, d]; rw [hbal]; ring

private def idealSide (x : ℝ) : Bool := decide (0 ≤ x)

private def sideWeight (a : ℝ) (x : Bool) : ℝ := if x then a else 1-a

private lemma sideWeight_mul_eq_cheapest (a x : ℝ) (ha : a ≤ 1/2) :
    sideWeight a (idealSide x)*x = cheapest a x := by
  unfold sideWeight idealSide cheapest
  have hab : a ≤ 1-a := by linarith
  by_cases hx : 0 ≤ x
  · simp [hx, min_eq_left (mul_le_mul_of_nonneg_right hab hx)]
  · simp [hx, min_eq_right (mul_le_mul_of_nonpos_right hab (le_of_not_ge hx))]

/-- Signed net record in reference order after `u` games. -/
def recordAt {K N : ℕ} {A : Type*} (t : Strategy K N A) (s : Order K) (z : Path N)
    (u : ℕ) (e : Pair K) : ℝ :=
  ∑ j : Fin N, if j.val < u ∧ t.play z j = e then sign (honest s e) (z j) else 0

lemma score_eq_sum {Q A : Type*} {N : ℕ} (t : Tree Q A N) (g : Fin N → Q → Bool → ℝ)
    (z : Path N) : t.score g z = ∑ j : Fin N, g j (t.play z j) (z j) := by
  induction t with
  | leaf => simp [Tree.score]
  | node e l r ihl ihr =>
    rw [Fin.sum_univ_succ]
    cases hz : z 0 <;> simp [Tree.play, Tree.score, hz, ihl, ihr, Fin.tail]

abbrev TwoBlock (K N : ℕ) := Fin (N+1) × (Pair K → Bool × Bool)

private def schedule {K N : ℕ} (a : ℝ) (w : TwoBlock K N) (j : Fin N) (e : Pair K) : ℝ :=
  if j.val < w.1.val then sideWeight a (w.2 e).1 else sideWeight a (w.2 e).2

private lemma schedule_score {K N : ℕ} {A : Type*} (t : Strategy K N A) (s : Order K)
    (z : Path N) (a : ℝ) (w : TwoBlock K N) :
    t.score (signScore s (schedule a w)) z = ∑ e, (
      sideWeight a (w.2 e).1 * recordAt t s z w.1.val e +
      sideWeight a (w.2 e).2 * (recordAt t s z N e - recordAt t s z w.1.val e)) := by
  classical
  rw [score_eq_sum]
  unfold recordAt
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hJ : j.val < N := j.isLt
  have hExpand (e : Pair K) : sideWeight a (w.2 e).1 *
        (if j.val < w.1.val ∧ t.play z j = e then sign (honest s e) (z j) else 0) +
      sideWeight a (w.2 e).2 * ((if j.val < N ∧ t.play z j = e then sign (honest s e) (z j) else 0) -
        (if j.val < w.1.val ∧ t.play z j = e then sign (honest s e) (z j) else 0)) =
      (if t.play z j = e then signScore s (schedule a w) j e (z j) else 0) := by
    by_cases he : t.play z j = e <;> by_cases ht : j.val < w.1.val <;>
      simp [he, ht, hJ, signScore, schedule]
  simp_rw [hExpand]
  simp [Finset.sum_ite_eq]

/-- Finite union bound with the winner forest prefactor. Hypotheses expose the
pathwise obligations: a bound on final records, the final positive-edge count,
and an earlier edge with sufficiently large magnitude and nonpositive final record. -/
theorem conditionalError_le_of_forest_records {K N : ℕ} {A : Type*} [DecidableEq A]
    (hK : 2 ≤ K) {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1)
    (s : Order K) (t : Strategy K N A) (correct : Order K → A)
    (hRecord : ∀ z, t.guess z ≠ correct s → ∃ (u : Fin (N+1)) (M : ℝ),
      0 ≤ M ∧ (∀ e, recordAt t s z N e ≤ M+1) ∧
      (Finset.univ.filter (fun e => 0 < recordAt t s z N e)).card ≤ K-2 ∧
      (M = 0 ∨ ∃ e, recordAt t s z N e ≤ 0 ∧ M ≤ |recordAt t s z u.val e|)) :
    conditionalError p s t correct ≤ ((N+1)*4^(Fintype.card (Pair K)) : ℕ) *
      Real.exp (logOdds p * (1/(K:ℝ)*(K-2 : ℕ))) *
      Real.exp (-(N:ℝ)*cher p (1/(K:ℝ))) := by
  let a : ℝ := 1/(K:ℝ)
  have ha : a ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hK)
  have h := conditionalError_le_of_tilt_cover hp hp' a (a*(K-2 : ℕ)) s t correct
      (schedule (K := K) (N := N) a) ?_ ?_
  · simpa [TwoBlock, Fintype.card_prod, Fintype.card_fun, a] using h
  · intro w j e
    unfold schedule sideWeight
    split <;> split <;> simp
  · intro z hz
    obtain ⟨u,M,hM,hB,hC,hW⟩ := hRecord z hz
    let x := recordAt t s z u.val
    let y := recordAt t s z N
    let w : TwoBlock K N := (u, fun e => (idealSide (x e), idealSide (y e-x e)))
    refine ⟨w, ?_⟩
    rw [schedule_score]
    simp only [w]
    change ∑ e, (sideWeight a (idealSide (x e))*x e + sideWeight a (idealSide (y e-x e))*(y e-x e)) ≤ _
    simp only [sideWeight_mul_eq_cheapest _ _ ha]
    exact forest_two_block_score K hK x y M hM hB hC hW

end LE
