import NoisyTournaments.StratEval
import NoisyTournaments.Invariance

/-!
# Agent P1: integer strategy values at a rational win probability `p = a/(a+b)` (ranking)

`gStratVal a b t d` is the integer value of a fixed ranking strategy `t` started at net state
`d`: leaf weight `a^{agree} b^{disagree}`, gain `a*b` when a win reduces `|d i j|`, else `1`.
`success_eq_gStratVal`: `successR (a/(a+b)) t = gStratVal a b t 0 / (K! (a+b)^N)`.
-/

namespace NoisyTournament.P1

open Finset NoisyTournament

variable {K : ℕ}

/-- `Σ_{(x,y) : x not better than y in σ} max(d x y, 0)`: exponent of `q` in the net likelihood
(the diagonal contributes `0` for antisymmetric states). -/
def disagree (σ : Equiv.Perm (Fin K)) (d : Net K) : ℕ :=
  ∑ x, ∑ y, if Better σ x y then 0 else (d x y).toNat

lemma agree_add_disagree (σ : Equiv.Perm (Fin K)) (d : Net K) :
    agree σ d + disagree σ d = posPart d := by
  simp only [agree, disagree, posPart, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  split_ifs <;> simp

lemma disagree_relabel (π σ : Equiv.Perm (Fin K)) (d : Net K) :
    disagree σ (relabel π d) = disagree (π.symm.trans σ) d := by
  let H : Fin K → Fin K → ℕ := fun a' b' =>
    if Better (π.symm.trans σ) a' b' then 0 else (d a' b').toNat
  have hG : ∀ a b, (if Better σ a b then 0 else (relabel π d a b).toNat) = H (π a) (π b) := by
    intro a b
    exact if_congr (by simp [Better, Equiv.trans_apply]) rfl rfl
  simp only [disagree, hG]
  rw [Equiv.sum_comp π (fun a' => ∑ b, H a' (π b))]
  exact Finset.sum_congr rfl (fun a' _ => Equiv.sum_comp π (fun b' => H a' b'))

/-- Integer weight of order `σ` at state `d` for `p = a/(a+b)`: `a^{agree} b^{disagree}`. -/
def wt (a b : ℕ) (σ : Equiv.Perm (Fin K)) (d : Net K) : ℕ := a ^ agree σ d * b ^ disagree σ d

lemma wt_relabel (a b : ℕ) (π σ : Equiv.Perm (Fin K)) (d : Net K) :
    wt a b σ (relabel π d) = wt a b (π.symm.trans σ) d := by
  simp only [wt, agree_relabel, disagree_relabel]

/-- Integer gain at `p = a/(a+b)`: `a*b` if the win of `i` over `j` reduces `|d i j|`, else 1. -/
def gGain (a b : ℕ) (d : Net K) (i j : Fin K) : ℕ := if d i j < 0 then a * b else 1

lemma gGain_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (d : Net K) (i j : Fin K) :
    0 < gGain a b d i j := by
  unfold gGain; split_ifs <;> positivity

/-- Integer value of a fixed ranking strategy started at net state `d`, `p = a/(a+b)`. -/
def gStratVal (a b : ℕ) : {n : ℕ} → Strategy K (Equiv.Perm (Fin K)) n → Net K → ℕ
  | _, .leaf g, d => wt a b g d
  | _, .game i j _ s t, d =>
      gGain a b d i j * gStratVal a b s (addNet d i j) + gGain a b d j i * gStratVal a b t (addNet d j i)

section Field

variable {F : Type*} [Field F]

lemma netLik_ratio (a b : ℕ) (hab : (a : F) + b ≠ 0) (σ : Equiv.Perm (Fin K)) (d : Net K) :
    netLik ((a : F) / (a + b)) σ d = (wt a b σ d : F) / ((a : F) + b) ^ posPart d := by
  have h : ∀ x y, winProb ((a : F) / (a + b)) σ x y ^ (d x y).toNat
      = ((a : F) ^ (if Better σ x y then (d x y).toNat else 0)
          * (b : F) ^ (if Better σ x y then 0 else (d x y).toNat)) / ((a : F) + b) ^ (d x y).toNat := by
    intro x y
    simp only [winProb]
    split_ifs
    · rw [div_pow, pow_zero, mul_one]
    · rw [show (1 : F) - a / (a + b) = b / (a + b) by field_simp; ring, div_pow, pow_zero, one_mul]
  simp only [netLik, h, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [wt, agree, disagree, posPart]
  push_cast
  rfl

lemma netStratVal_leaf_R (p : F) (g : Equiv.Perm (Fin K)) (d : Net K) :
    netStratVal RankCorrect p (Strategy.leaf (K := K) g) d = netLik p g d := by
  simp only [netStratVal]
  rw [Finset.sum_eq_single g]
  · rw [if_pos (show RankCorrect g g from rfl)]
  · intro b _ hb; exact if_neg (show ¬ RankCorrect g b from Ne.symm hb)
  · simp

theorem netStratVal_ratio (a b : ℕ) (hab : (a : F) + b ≠ 0) {n : ℕ}
    (t : Strategy K (Equiv.Perm (Fin K)) n) (d : Net K) (hd : Antisymm d) :
    netStratVal RankCorrect ((a : F) / (a + b)) t d * ((a : F) + b) ^ (posPart d + n)
      = (gStratVal a b t d : F) := by
  induction t generalizing d with
  | leaf g =>
    rw [netStratVal_leaf_R, netLik_ratio a b hab, add_zero]
    simp only [gStratVal]
    field_simp
  | @game n i j hij s t ihs iht =>
    simp only [netStratVal, gStratVal]
    have h1 := ihs _ (antisymm_addNet hd hij)
    have h2 := iht _ (antisymm_addNet hd (Ne.symm hij))
    have p1 := posPart_addNet hd hij
    have p2 := posPart_addNet hd (Ne.symm hij)
    have hji := hd i j
    have hg : (a : F) / (a + b) * (1 - a / (a + b)) * ((a : F) + b) ^ 2 = a * b := by
      field_simp; ring
    push_cast
    rw [← h1, ← h2]
    simp only [gGain]
    set N1 := netStratVal RankCorrect ((a : F) / (a + b)) s (addNet d i j)
    set N2 := netStratVal RankCorrect ((a : F) / (a + b)) t (addNet d j i)
    by_cases hneg : d i j < 0
    · have hpos : ¬ d j i < 0 := by omega
      simp only [hneg, hpos, if_true, if_false] at p1 p2 ⊢
      have e1 : ((a : F) + b) ^ (posPart d + (n + 1))
          = ((a : F) + b) ^ (posPart (addNet d i j) + n) * ((a : F) + b) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      have e2 : ((a : F) + b) ^ (posPart d + (n + 1)) = ((a : F) + b) ^ (posPart (addNet d j i) + n) := by
        congr 1; omega
      push_cast
      linear_combination ((a : F) / (a + b) * (1 - a / (a + b)) * N1) * e1
        + (N1 * ((a : F) + b) ^ (posPart (addNet d i j) + n)) * hg + N2 * e2
    · by_cases hz : d j i < 0
      · simp only [hneg, hz, if_true, if_false] at p1 p2 ⊢
        have e1 : ((a : F) + b) ^ (posPart d + (n + 1)) = ((a : F) + b) ^ (posPart (addNet d i j) + n) := by
          congr 1; omega
        have e2 : ((a : F) + b) ^ (posPart d + (n + 1))
            = ((a : F) + b) ^ (posPart (addNet d j i) + n) * ((a : F) + b) ^ 2 := by
          rw [← pow_add]; congr 1; omega
        push_cast
        linear_combination N1 * e1 + ((a : F) / (a + b) * (1 - a / (a + b)) * N2) * e2
          + (N2 * ((a : F) + b) ^ (posPart (addNet d j i) + n)) * hg
      · simp only [hneg, hz, if_false] at p1 p2 ⊢
        have e1 : ((a : F) + b) ^ (posPart d + (n + 1)) = ((a : F) + b) ^ (posPart (addNet d i j) + n) := by
          congr 1; omega
        have e2 : ((a : F) + b) ^ (posPart d + (n + 1)) = ((a : F) + b) ^ (posPart (addNet d j i) + n) := by
          congr 1; omega
        push_cast
        linear_combination N1 * e1 + N2 * e2

variable [CharZero F] in
/-- **Exact value of any fixed ranking strategy at `p = a/(a+b)`**:
`successR (a/(a+b)) t = gStratVal a b t 0 / (K! · (a+b)^N)`. -/
theorem success_eq_gStratVal (a b : ℕ) (hab : (a : F) + b ≠ 0) {N : ℕ}
    (t : Strategy K (Equiv.Perm (Fin K)) N) :
    successR ((a : F) / (a + b)) t
      = (gStratVal a b t (fun _ _ => 0) : F) / ((K.factorial : ℕ) * ((a : F) + b) ^ N) := by
  unfold successR
  rw [success_eq_stratVal, stratVal_eq_netStratVal _ _ t _ (fun _ => rfl), minCount_zero,
    netOf_zero, pow_zero, one_mul]
  have h2 := netStratVal_ratio (F := F) a b hab t (fun _ _ => 0) (fun x y => by simp)
  have hp : posPart (fun _ _ => (0 : ℤ) : Net K) = 0 := by simp [posPart]
  rw [hp, zero_add] at h2
  rw [← h2]
  have : ((a : F) + b) ^ N ≠ 0 := pow_ne_zero _ hab
  field_simp

end Field

/-! ## Optimality of a fixed strategy -/

section Opt

variable {F : Type*} [Field F] [LinearOrder F]

/-- `t` is optimal at `p` among all ranking strategies of the same horizon. -/
def OptimalAtR (p : F) {N : ℕ} (t : Strategy K (Equiv.Perm (Fin K)) N) : Prop :=
  ∀ t' : Strategy K (Equiv.Perm (Fin K)) N, successR p t' ≤ successR p t

/-- Bridge to the shared model: `t` is optimal iff its value is the optimum `IsOptimalR`. -/
lemma optimalAtR_iff (p : F) {N : ℕ} (t : Strategy K (Equiv.Perm (Fin K)) N) :
    OptimalAtR p t ↔ IsOptimalR p K N (successR p t) :=
  ⟨fun h => ⟨h, t, rfl⟩, fun h => h.1⟩

lemma optimalAtR_of_isOptimalR {p : F} {N : ℕ} {v : F} (hv : IsOptimalR p K N v)
    {t : Strategy K (Equiv.Perm (Fin K)) N} (ht : successR p t = v) : OptimalAtR p t :=
  fun t' => ht ▸ hv.1 t'

lemma eq_of_optimalAtR {p : F} {N : ℕ} {v : F} (hv : IsOptimalR p K N v)
    {t : Strategy K (Equiv.Perm (Fin K)) N} (ht : OptimalAtR p t) : successR p t = v := by
  obtain ⟨t', ht'⟩ := hv.2
  exact le_antisymm (hv.1 t) (ht' ▸ ht t')

end Opt

end NoisyTournament.P1
