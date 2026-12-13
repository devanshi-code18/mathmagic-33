module

public import LE.ConverseCore
public import Mathlib.Tactic.SplitIfs

@[expose] public section

open scoped BigOperators
noncomputable section

namespace LE

private def promotedRank {K : ℕ} (i x : Fin K) : Fin K :=
  if x = i then ⟨0, Nat.zero_lt_of_lt i.isLt⟩ else
    if h : x < i then ⟨x.val+1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) i.isLt⟩ else x

private lemma promotedRank_inj {K : ℕ} (i : Fin K) : Function.Injective (promotedRank i) := by
  intro x y h
  unfold promotedRank at h
  simp only [Fin.ext_iff, Fin.lt_def] at *
  split_ifs at h <;> (try dsimp at *) <;> omega

private def promote {K : ℕ} (i : Fin K) : Order K :=
  Equiv.ofBijective (promotedRank i) ⟨promotedRank_inj i, Finite.surjective_of_injective (promotedRank_inj i)⟩

private lemma promote_lt {K : ℕ} {i x y : Fin K} (h : x < y) :
    promote i x < promote i y ↔ y ≠ i := by
  change promotedRank i x < promotedRank i y ↔ _
  constructor
  · intro hl hy
    subst y
    have hz : promotedRank i i = ⟨0, Nat.zero_lt_of_lt i.isLt⟩ := by simp [promotedRank]
    rw [hz] at hl
    exact Nat.not_lt_zero _ hl
  · intro hy
    unfold promotedRank
    simp only [ite_eq_right hy, Fin.lt_def]
    split_ifs <;> simp_all only [Fin.lt_def, Fin.ext_iff] <;> omega

private lemma first_promote {K : ℕ} (hK : 0 < K) (i : Fin K) : first hK (promote i) = i := by
  apply (promote i).injective
  change promote i ((promote i).symm ⟨0,hK⟩) = _
  rw [Equiv.apply_symm_apply]
  change _ = promotedRank i i
  simp [promotedRank]

private def queryClass {K : ℕ} (e : Pair K) : Fin (K-1) :=
  ⟨e.val.2.val-1, by have h := e.prop; omega⟩

private def promotedPlayer {K : ℕ} (i : Fin (K-1)) : Fin K := ⟨i.val+1, by omega⟩

private lemma class_eq_iff {K : ℕ} (e : Pair K) (i : Fin (K-1)) :
    queryClass e = i ↔ e.val.2 = promotedPlayer i := by
  have h := e.prop
  simp only [queryClass, promotedPlayer, Fin.ext_iff]
  omega

private lemma truthRef {K : ℕ} (p : ℝ) : truthBias p (Equiv.refl (Fin K)) = fun _ => p := by
  funext e
  simp [truthBias, honest, e.prop]

private lemma truthPromoted {K : ℕ} (p : ℝ) (i : Fin (K-1)) :
    truthBias p (promote (promotedPlayer i)) = flipped p queryClass i := by
  funext e
  have h := promote_lt (i := promotedPlayer i) e.prop
  unfold truthBias honest flipped
  simp only [decide_eq_true_eq, h]
  by_cases he : queryClass e = i
  · have he' := (class_eq_iff e i).mp he
    simp [he, he']
  · have he' := mt (class_eq_iff e i).mpr he
    simp [he, he']

private lemma winner_separates {K : ℕ} (hK : 0 < K) (i : Fin (K-1)) :
    first hK (Equiv.refl (Fin K)) ≠ first hK (promote (promotedPlayer i)) := by
  rw [first_promote]
  simp [first, promotedPlayer, Fin.ext_iff]

private theorem error_lower_split {K m n : ℕ} {A : Type*} [DecidableEq A]
    (hK : 2 ≤ K) (hn : n ≤ (K-1)*m) (hround : (m:ℝ) - (1/(K:ℝ))*((m:ℝ)+(n:ℝ)) ≤ 1)
    {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1) (t : Strategy K (m+n) A) (correct : Order K → A)
    (hSep : ∀ i : Fin (K-1), correct (Equiv.refl (Fin K)) ≠ correct (promote (promotedPlayer i))) :
    Real.exp (-((m:ℝ)+(n:ℝ))*cher p (1/(K:ℝ)) - logOdds p *
      (1+(K:ℝ)*Real.sqrt ((m:ℝ)+(n:ℝ)+1))) / (K.factorial:ℝ) ≤ error p t correct := by
  classical
  let a : ℝ := 1/(K:ℝ)
  have hk : (2:ℝ) ≤ K := by exact_mod_cast hK
  have ha : a ≤ 1/2 := by dsimp [a]; exact one_div_le_one_div_of_le (by norm_num) hk
  let loss (z : Path (m+n)) := ∑ s : Order K,
    if t.guess z = correct s then 0 else likelihood p s t z
  have hLoss (z : Path (m+n)) (i : Fin (K-1)) :
      min (t.weight (fun _ => p) z) (t.weight (flipped p queryClass i) z) ≤ loss z := by
    let ref := Equiv.refl (Fin K)
    let alt := promote (promotedPlayer i)
    have hp0 : 0 ≤ p := by linarith
    have hnonneg (s : Order K) : 0 ≤ (if t.guess z = correct s then 0 else likelihood p s t z) := by
      split
      · exact le_rfl
      · exact Tree.weight_nonneg _ (truthBias_range hp0 hp'.le s) t z
    have hone (s : Order K) : (if t.guess z = correct s then 0 else likelihood p s t z) ≤ loss z :=
      Finset.single_le_sum (f := fun s => if t.guess z = correct s then 0 else likelihood p s t z)
        (fun s _ => hnonneg s) (Finset.mem_univ s)
    by_cases hz : t.guess z = correct ref
    · have hza : t.guess z ≠ correct alt := hz.trans_ne (hSep i)
      have h := hone alt
      rw [ite_eq_right hza] at h
      have ht : likelihood p alt t z = t.weight (flipped p queryClass i) z := by
        unfold likelihood alt
        rw [truthPromoted]
      rw [ht] at h
      exact (min_le_right _ _).trans h
    · have h := hone ref
      rw [ite_eq_right hz] at h
      have ht : likelihood p ref t z = t.weight (fun _ => p) z := by
        unfold likelihood ref
        rw [truthRef]
      rw [ht] at h
      exact (min_le_left _ _).trans h
  let _ : Nonempty (Fin (K-1)) := ⟨⟨0, by omega⟩⟩
  have hCore := lossMass_lower_of_class_flips t queryClass (by simpa using hn) hp hp' ha loss hLoss
  simp only [Fintype.card_fin] at hCore
  have hd := tiltBias_drift_range hp hp' ha
  have hround' : (2*tiltBias p a-1)*((m:ℝ)-a*((m:ℝ)+(n:ℝ))) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hround hd.1).trans (by simpa using hd.2)
  have hsum : (↑(K-1 : ℕ):ℝ) * Real.sqrt ((n:ℝ)+1) + Real.sqrt ((m:ℝ)+1) ≤
      (K:ℝ)*Real.sqrt ((m:ℝ)+(n:ℝ)+1) := by
    have hn0 : (0:ℝ) ≤ n := by positivity
    have hm0 : (0:ℝ) ≤ m := by positivity
    have h₁ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show (n:ℝ)+1 ≤ (m:ℝ)+(n:ℝ)+1 by linarith))
      (show (0:ℝ) ≤ (↑(K-1 : ℕ):ℝ) by positivity)
    have h₂ := Real.sqrt_le_sqrt (show (m:ℝ)+1 ≤ (m:ℝ)+(n:ℝ)+1 by linarith)
    have hK1 : (↑(K-1 : ℕ):ℝ) + 1 = (K:ℝ) := by exact_mod_cast (show K-1+1=K by omega)
    rw [← hK1]
    linarith only [h₁,h₂]
  have hrew : error p t correct = (∑ z, loss z)/(K.factorial:ℝ) := by
    unfold error conditionalError loss
    rw [Finset.sum_comm]
  rw [hrew]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (Real.exp_le_exp.mpr ?_) hCore
  have hh := mul_le_mul_of_nonneg_left (add_le_add hround' hsum) (logOdds_nonneg hp hp')
  change _ ≤ -((m:ℝ)+(n:ℝ))*cher p a - logOdds p * _
  linarith only [hh]

private lemma split_horizon (K N : ℕ) (hK : 2 ≤ K) :
    ∃ m n : ℕ, m+n = N ∧ n ≤ (K-1)*m ∧ (m:ℝ)-(1/(K:ℝ))*((m:ℝ)+(n:ℝ)) ≤ 1 := by
  let m := N/K + if N%K = 0 then 0 else 1
  let n := N-m
  have hdiv := Nat.div_add_mod N K
  have hrem := Nat.mod_lt N (by omega : 0 < K)
  have hprod : K*(N/K) ≥ N/K := Nat.le_mul_of_pos_left _ (by omega)
  have hm : m ≤ N := by
    unfold m
    split <;> omega
  have hmul : N ≤ K*m ∧ K*m ≤ N+K := by
    unfold m
    split <;> simp only [Nat.mul_add, Nat.mul_one, Nat.add_zero] <;> omega
  have hn : n ≤ (K-1)*m := by
    have heq : K*m = (K-1)*m+m := by
      rw [← Nat.succ_mul, show (K-1).succ = K by omega]
    unfold n
    omega
  have hsum : m+n = N := by unfold n; omega
  have hK0 : (0:ℝ) < K := by positivity
  have hmr : (m:ℝ)*K ≤ (N:ℝ)+K := by exact_mod_cast (by simpa [Nat.mul_comm] using hmul.2 : m*K ≤ N+K)
  have hNr : (m:ℝ)+(n:ℝ) = N := by exact_mod_cast hsum
  refine ⟨m,n,hsum,hn,?_⟩
  rw [hNr]
  field_simp
  linarith only [hmr]

private theorem error_lower_separated {K N : ℕ} {A : Type*} [DecidableEq A]
    (hK : 2 ≤ K) {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1)
    (t : Strategy K N A) (correct : Order K → A)
    (hSep : ∀ i : Fin (K-1), correct (Equiv.refl (Fin K)) ≠ correct (promote (promotedPlayer i))) :
    Real.exp (-(N:ℝ)*cher p (1/(K:ℝ)) - logOdds p*(1+(K:ℝ)*Real.sqrt ((N:ℝ)+1))) /
      (K.factorial:ℝ) ≤ error p t correct := by
  obtain ⟨m,n,hN,hn,hround⟩ := split_horizon K N hK
  subst N
  simpa only [Nat.cast_add, neg_mul] using error_lower_split hK hn hround hp hp' t correct hSep

/-- Sharp finite error lower bound for every winner strategy of exact horizon `N`. -/
theorem winner_error_lower {K N : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1)
    (t : Strategy K N (Fin K)) :
    Real.exp (-(N:ℝ)*cher p (1/(K:ℝ)) - logOdds p*(1+(K:ℝ)*Real.sqrt ((N:ℝ)+1))) /
      (K.factorial:ℝ) ≤ error p t (first (by omega)) :=
  error_lower_separated hK hp hp' t (first (by omega)) (winner_separates (by omega))

/-- Sharp finite error lower bound for every ranking strategy of exact horizon `N`. -/
theorem ranking_error_lower {K N : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 1/2 ≤ p) (hp' : p < 1)
    (t : Strategy K N (Order K)) :
    Real.exp (-(N:ℝ)*cher p (1/(K:ℝ)) - logOdds p*(1+(K:ℝ)*Real.sqrt ((N:ℝ)+1))) /
      (K.factorial:ℝ) ≤ error p t id := by
  apply error_lower_separated hK hp hp'
  intro i h
  exact winner_separates (by omega) i (congrArg (first (by omega)) h)

end LE
