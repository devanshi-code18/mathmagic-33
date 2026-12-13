import NoisyTournaments.Bellman

/-!
# Net-result DP

The win-count likelihood factors as `(p q)^{minCount w} · Λ_σ(net w)`, so the optimum is a DP
over net-result states `d i j = #(i beat j) - #(j beat i)` (general `p`), and at `p = 2/3` an
integer DP (`hDP`) with leaf `max_g Σ_{σ correct} 2^{agree σ d}` and gains `1` / `2`.
-/

namespace NoisyTournament

open Finset

variable {K : ℕ} {α : Type}

/-- Net-result state. -/
abbrev Net (K : ℕ) := Fin K → Fin K → ℤ

/-- Record a win of `i` over `j` in a net-result state. -/
def addNet (d : Net K) (i j : Fin K) : Net K :=
  fun a b => if a = i ∧ b = j then d a b + 1 else if a = j ∧ b = i then d a b - 1 else d a b

/-- Net results of a win-count state. -/
def netOf (w : Wins K) : Net K := fun a b => (w a b : ℤ) - w b a

/-- Antisymmetric net state. -/
def Antisymm (d : Net K) : Prop := ∀ a b, d b a = - d a b

lemma netOf_zero : netOf (fun _ _ => 0 : Wins K) = fun _ _ => 0 := by
  funext a b; simp [netOf]

lemma netOf_addWin (w : Wins K) {i j : Fin K} (hij : i ≠ j) :
    netOf (addWin w i j) = addNet (netOf w) i j := by
  funext a b
  simp only [netOf, addWin, addNet]
  by_cases ha : a = i <;> by_cases hb : b = j <;> by_cases ha' : a = j <;> by_cases hb' : b = i <;>
    subst_vars <;> simp_all <;> omega

lemma antisymm_netOf (w : Wins K) : Antisymm (netOf w) := by
  intro a b; simp only [netOf]; ring

lemma antisymm_addNet {d : Net K} (hd : Antisymm d) {i j : Fin K} (hij : i ≠ j) :
    Antisymm (addNet d i j) := by
  intro a b
  have h1 : d b a + d a b = 0 := by rw [hd a b]; ring
  clear hd
  simp only [addNet]
  by_cases ha : a = i <;> by_cases hb : b = j <;> by_cases ha' : a = j <;> by_cases hb' : b = i <;>
    subst_vars <;> simp_all <;> omega

lemma addWin_diag {w : Wins K} (hw : ∀ a, w a a = 0) {i j : Fin K} (hij : i ≠ j) :
    ∀ a, addWin w i j a a = 0 := by
  intro a
  simp only [addWin]
  split_ifs with h
  · exact absurd (h.1.symm.trans h.2) hij
  · exact hw a

/-- Number of "cancelled" game pairs: `Σ_{a<b} min(w a b, w b a)`. -/
def minCount (w : Wins K) : ℕ := ∑ a, ∑ b, if a < b then min (w a b) (w b a) else 0

lemma minCount_zero : minCount (fun _ _ => 0 : Wins K) = 0 := by simp [minCount]

lemma minCount_addWin (w : Wins K) {i j : Fin K} (hij : i ≠ j) :
    minCount (addWin w i j) = minCount w + (if netOf w i j < 0 then 1 else 0) := by
  have key : ∀ a b, (if a < b then min (addWin w i j a b) (addWin w i j b a) else 0)
      = (if a < b then min (w a b) (w b a) else 0)
        + ((if a = i then (if b = j then (if i < j ∧ netOf w i j < 0 then 1 else 0) else 0) else 0)
        + (if a = j then (if b = i then (if j < i ∧ netOf w i j < 0 then 1 else 0) else 0) else 0)) := by
    intro a b
    simp only [addWin, netOf]
    by_cases ha : a = i <;> by_cases hb : b = j <;> by_cases ha' : a = j <;> by_cases hb' : b = i <;>
      subst_vars <;> simp_all <;> split_ifs <;> omega
  simp only [minCount, key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rcases lt_or_gt_of_ne hij with h | h
  · simp [h, not_lt.2 h.le]
  · simp [h, not_lt.2 h.le]

section General

variable {F : Type*} [Field F]

/-- Net likelihood `Λ_σ(d) = Π_{a,b} winProb(a beats b)^{max(d a b, 0)}`. -/
def netLik (p : F) (σ : Equiv.Perm (Fin K)) (d : Net K) : F :=
  ∏ a, ∏ b, winProb p σ a b ^ (d a b).toNat

lemma winProb_mul_swap (p : F) (σ : Equiv.Perm (Fin K)) {a b : Fin K} (hab : a ≠ b) :
    winProb p σ a b * winProb p σ b a = p * (1 - p) := by
  have hσ : σ a ≠ σ b := fun h => hab (σ.injective h)
  simp only [winProb, Better]
  rcases lt_or_gt_of_ne hσ with h | h
  · simp [h, not_lt.2 h.le]
  · simp [h, not_lt.2 h.le, mul_comm]

lemma prod_sym (f : Fin K → Fin K → F) (m : Fin K → Fin K → ℕ) (hm : ∀ a b, m a b = m b a)
    (hd : ∀ a, m a a = 0) :
    ∏ a, ∏ b, f a b ^ m a b = ∏ a, ∏ b, (if a < b then (f a b * f b a) ^ m a b else 1) := by
  rw [← Fintype.prod_prod_type' (fun a b => f a b ^ m a b),
    ← Fintype.prod_prod_type' (fun a b => if a < b then (f a b * f b a) ^ m a b else 1)]
  rw [← Finset.prod_filter_mul_prod_filter_not (s := univ) (p := fun x : Fin K × Fin K => x.1 < x.2)]
  rw [← Finset.prod_filter_mul_prod_filter_not (s := univ.filter (fun x : Fin K × Fin K => ¬ x.1 < x.2))
    (p := fun x : Fin K × Fin K => x.2 < x.1)]
  have hdiag : ∏ x ∈ (univ.filter (fun x : Fin K × Fin K => ¬ x.1 < x.2)).filter
      (fun x => ¬ x.2 < x.1), f x.1 x.2 ^ m x.1 x.2 = 1 := by
    apply Finset.prod_eq_one
    intro x hx
    simp only [mem_filter, mem_univ, true_and, not_lt] at hx
    have : x.1 = x.2 := le_antisymm hx.2 hx.1
    rw [this, hd]; simp
  have hswap : ∏ x ∈ (univ.filter (fun x : Fin K × Fin K => ¬ x.1 < x.2)).filter
      (fun x => x.2 < x.1), f x.1 x.2 ^ m x.1 x.2
      = ∏ x ∈ univ.filter (fun x : Fin K × Fin K => x.1 < x.2), f x.2 x.1 ^ m x.1 x.2 := by
    refine Finset.prod_bij' (fun x _ => x.swap) (fun x _ => x.swap) ?_ ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2
    · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨not_lt.2 hx.le, hx⟩
    · intro x _; simp
    · intro x _; simp
    · intro x _; simp [hm x.2 x.1]
  rw [hdiag, mul_one, hswap, ← Finset.prod_mul_distrib]
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl (fun x _ => ?_)
  split_ifs <;> simp [mul_pow]

lemma lik_eq_netLik (p : F) (σ : Equiv.Perm (Fin K)) (w : Wins K) (hw : ∀ a, w a a = 0) :
    lik p σ w = (p * (1 - p)) ^ minCount w * netLik p σ (netOf w) := by
  have hsplit : ∀ a b, w a b = min (w a b) (w b a) + (netOf w a b).toNat := by
    intro a b; simp only [netOf]; omega
  have h1 : lik p σ w = (∏ a, ∏ b, winProb p σ a b ^ min (w a b) (w b a)) * netLik p σ (netOf w) := by
    simp only [lik, netLik, ← Finset.prod_mul_distrib, ← pow_add]
    refine Finset.prod_congr rfl (fun a _ => Finset.prod_congr rfl (fun b _ => ?_))
    rw [← hsplit]
  rw [h1, prod_sym _ _ (fun a b => min_comm _ _) (fun a => by simp [hw a])]
  congr 1
  rw [minCount, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl (fun a _ => ?_)
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl (fun b _ => ?_)
  split_ifs with h
  · rw [winProb_mul_swap p σ (ne_of_lt h)]
  · simp

end General

section DP

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
variable (correct : α → Equiv.Perm (Fin K) → Prop) [∀ g σ, Decidable (correct g σ)]
variable [Fintype α] [Nonempty α]

/-- Gain factor of a win of `i` over `j` at net state `d`. -/
def gainF (p : F) (d : Net K) (i j : Fin K) : F := if d i j < 0 then p * (1 - p) else 1

/-- Net-result leaf value. -/
def netLeaf (p : F) (d : Net K) : F :=
  univ.sup' univ_nonempty (fun g : α => ∑ σ, if correct g σ then netLik p σ d else 0)

/-- The net-result dynamic program (general `p`). -/
def netDP (p : F) : ℕ → Net K → F
  | 0, d => netLeaf correct p d
  | r + 1, d =>
      if h : (pairs K).Nonempty then
        (pairs K).sup' h (fun x => gainF p d x.1 x.2 * netDP p r (addNet d x.1 x.2)
          + gainF p d x.2 x.1 * netDP p r (addNet d x.2 x.1))
      else 0

lemma mul_sup'_of_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → F) {c : F}
    (hc : 0 ≤ c) : c * s.sup' hs f = s.sup' hs (fun i => c * f i) := by
  rw [Finset.apply_sup'_eq_sup'_comp hs (fun x => c * x) (fun x y => mul_max_of_nonneg x y hc)]
  rfl

theorem dp_eq_netDP {p : F} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) (w : Wins K)
    (hw : ∀ a, w a a = 0) :
    dp correct p r w = (p * (1 - p)) ^ minCount w * netDP correct p r (netOf w) := by
  have hc : 0 ≤ (p * (1 - p)) ^ minCount w := pow_nonneg (mul_nonneg hp0 (by linarith)) _
  induction r generalizing w with
  | zero =>
    simp only [dp, netDP, leafVal, netLeaf]
    rw [mul_sup'_of_nonneg _ _ hc]
    refine Finset.sup'_congr _ rfl (fun g _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    split_ifs
    · exact lik_eq_netLik p σ w hw
    · simp
  | succ r ih =>
    simp only [dp, netDP]
    split_ifs with hne
    · rw [mul_sup'_of_nonneg _ _ hc]
      refine Finset.sup'_congr _ rfl (fun x hx => ?_)
      have hx' : x.1 ≠ x.2 := mem_pairs.1 hx
      have hc1 : 0 ≤ (p * (1 - p)) ^ minCount (addWin w x.1 x.2) :=
        pow_nonneg (mul_nonneg hp0 (by linarith)) _
      have hc2 : 0 ≤ (p * (1 - p)) ^ minCount (addWin w x.2 x.1) :=
        pow_nonneg (mul_nonneg hp0 (by linarith)) _
      rw [ih _ (addWin_diag hw hx') hc1, ih _ (addWin_diag hw hx'.symm) hc2,
        minCount_addWin w hx', minCount_addWin w hx'.symm, netOf_addWin w hx',
        netOf_addWin w hx'.symm]
      simp only [gainF, pow_add, mul_add]
      split_ifs <;> ring
    · simp

/-- **Net-result DP theorem** (general `p ∈ [0,1]`): the optimum over all horizon-`N` adaptive
strategies is `(1/K!) · netDP N 0`. -/
theorem isOptimal_netDP (hK : 2 ≤ K) {p : F} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) :
    IsOptimal correct p N (((K.factorial : ℕ) : F)⁻¹ * netDP correct p N (fun _ _ => 0)) := by
  have h := isOptimal_dp correct hK p N
  rwa [dp_eq_netDP correct hp0 hp1 N _ (fun _ => rfl), minCount_zero, netOf_zero, pow_zero,
    one_mul] at h

end DP

/-! ## Integer DP at `p = 2/3` -/

section Int23

variable (correct : α → Equiv.Perm (Fin K) → Prop) [∀ g σ, Decidable (correct g σ)]
variable [Fintype α] [Nonempty α]

/-- `Σ_{a,b} max(d a b, 0)`. -/
def posPart (d : Net K) : ℕ := ∑ a, ∑ b, (d a b).toNat

/-- `Σ_{a better than b in σ} max(d a b, 0)`: exponent of 2 in the leaf weight. -/
def agree (σ : Equiv.Perm (Fin K)) (d : Net K) : ℕ :=
  ∑ a, ∑ b, if Better σ a b then (d a b).toNat else 0

/-- Integer leaf value at `p = 2/3`. -/
def hLeaf (d : Net K) : ℕ :=
  univ.sup' univ_nonempty (fun g : α => ∑ σ, if correct g σ then 2 ^ agree σ d else 0)

/-- Integer gain at `p = 2/3`: `2` if the win reduces `|d i j|`, else `1`. -/
def hGain (d : Net K) (i j : Fin K) : ℕ := if d i j < 0 then 2 else 1

/-- Integer net-result DP at `p = 2/3`. -/
def hDP : ℕ → Net K → ℕ
  | 0, d => hLeaf correct d
  | r + 1, d =>
      if h : (pairs K).Nonempty then
        (pairs K).sup' h (fun x => hGain d x.1 x.2 * hDP r (addNet d x.1 x.2)
          + hGain d x.2 x.1 * hDP r (addNet d x.2 x.1))
      else 0

lemma posPart_addNet {d : Net K} (hd : Antisymm d) {i j : Fin K} (hij : i ≠ j) :
    posPart (addNet d i j) + (if d i j < 0 then 1 else 0)
      = posPart d + (if d i j < 0 then 0 else 1) := by
  have key : ∀ a b, (addNet d i j a b).toNat
      + (if a = j then (if b = i then (if d i j < 0 then 1 else 0) else 0) else 0)
      = (d a b).toNat + (if a = i then (if b = j then (if d i j < 0 then 0 else 1) else 0) else 0) := by
    intro a b
    have := hd i j
    simp only [addNet]
    by_cases ha : a = i <;> by_cases hb : b = j <;> by_cases ha' : a = j <;> by_cases hb' : b = i <;>
      subst_vars <;> simp_all <;> split_ifs <;> omega
  have := congrArg (fun f : Fin K → Fin K → ℕ => ∑ a, ∑ b, f a b) (funext₂ key)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  simpa [posPart] using this

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

lemma netLik_two_thirds (σ : Equiv.Perm (Fin K)) (d : Net K) :
    netLik (2 / 3 : F) σ d = (2 : F) ^ agree σ d / 3 ^ posPart d := by
  have h : ∀ a b, winProb (2 / 3 : F) σ a b ^ (d a b).toNat
      = (2 : F) ^ (if Better σ a b then (d a b).toNat else 0) / 3 ^ (d a b).toNat := by
    intro a b
    simp only [winProb]
    split_ifs
    · rw [div_pow]
    · rw [show (1 : F) - 2 / 3 = 1 / 3 by norm_num, div_pow, one_pow, pow_zero]
  simp only [netLik, h, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, agree, posPart]

lemma natCast_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℕ) :
    ((s.sup' hs f : ℕ) : F) = s.sup' hs (fun i => (f i : F)) := by
  rw [Finset.apply_sup'_eq_sup'_comp hs (fun x : ℕ => (x : F)) (fun x y => Nat.cast_max x y)]
  rfl

lemma sup'_mul_of_nonneg {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → F) {c : F}
    (hc : 0 ≤ c) : s.sup' hs f * c = s.sup' hs (fun i => f i * c) := by
  rw [mul_comm, mul_sup'_of_nonneg hs f hc]
  simp only [mul_comm]

theorem netDP_two_thirds (r : ℕ) (d : Net K) (hd : Antisymm d) :
    netDP correct (2 / 3 : F) r d * 3 ^ (posPart d + r) = (hDP correct r d : F) := by
  induction r generalizing d with
  | zero =>
    simp only [netDP, hDP, netLeaf, hLeaf, add_zero]
    rw [sup'_mul_of_nonneg _ _ (by positivity), natCast_sup']
    refine Finset.sup'_congr _ rfl (fun g _ => ?_)
    rw [Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    split_ifs
    · rw [netLik_two_thirds]; field_simp
    · simp
  | succ r ih =>
    simp only [netDP, hDP]
    split_ifs with hne
    · rw [sup'_mul_of_nonneg _ _ (by positivity), natCast_sup']
      refine Finset.sup'_congr _ rfl (fun x hx => ?_)
      have hx' : x.1 ≠ x.2 := mem_pairs.1 hx
      have h1 := ih _ (antisymm_addNet hd hx')
      have h2 := ih _ (antisymm_addNet hd hx'.symm)
      have p1 := posPart_addNet hd hx'
      have p2 := posPart_addNet hd hx'.symm
      have hji := hd x.1 x.2
      push_cast
      rw [← h1, ← h2]
      simp only [gainF, hGain]
      by_cases hneg : d x.1 x.2 < 0
      · have hpos : ¬ d x.2 x.1 < 0 := by omega
        simp only [hneg, hpos, if_true, if_false] at p1 p2 ⊢
        have e1 : (3 : F) ^ (posPart d + (r + 1)) = 3 ^ (posPart (addNet d x.1 x.2) + r) * 9 := by
          rw [show posPart d + (r + 1) = posPart (addNet d x.1 x.2) + r + 2 by omega]; ring
        have e2 : (3 : F) ^ (posPart d + (r + 1)) = 3 ^ (posPart (addNet d x.2 x.1) + r) := by
          rw [show posPart d + (r + 1) = posPart (addNet d x.2 x.1) + r by omega]
        simp only [Nat.cast_ofNat, Nat.cast_one]
        linear_combination (2 / 3 * (1 - 2 / 3) * netDP correct (2 / 3 : F) r (addNet d x.1 x.2)) * e1
          + netDP correct (2 / 3 : F) r (addNet d x.2 x.1) * e2
      · by_cases hz : d x.2 x.1 < 0
        · simp only [hneg, hz, if_true, if_false] at p1 p2 ⊢
          have e1 : (3 : F) ^ (posPart d + (r + 1)) = 3 ^ (posPart (addNet d x.1 x.2) + r) := by
            rw [show posPart d + (r + 1) = posPart (addNet d x.1 x.2) + r by omega]
          have e2 : (3 : F) ^ (posPart d + (r + 1)) = 3 ^ (posPart (addNet d x.2 x.1) + r) * 9 := by
            rw [show posPart d + (r + 1) = posPart (addNet d x.2 x.1) + r + 2 by omega]; ring
          simp only [Nat.cast_ofNat, Nat.cast_one]
          linear_combination (netDP correct (2 / 3 : F) r (addNet d x.1 x.2)) * e1
            + (2 / 3 * (1 - 2 / 3) * netDP correct (2 / 3 : F) r (addNet d x.2 x.1)) * e2
        · simp only [hneg, hz, if_false] at p1 p2 ⊢
          have e1 : (3 : F) ^ (posPart d + (r + 1)) = 3 ^ (posPart (addNet d x.1 x.2) + r) := by
            rw [show posPart d + (r + 1) = posPart (addNet d x.1 x.2) + r by omega]
          have e2 : (3 : F) ^ (posPart d + (r + 1)) = 3 ^ (posPart (addNet d x.2 x.1) + r) := by
            rw [show posPart d + (r + 1) = posPart (addNet d x.2 x.1) + r by omega]
          simp only [Nat.cast_one]
          linear_combination (netDP correct (2 / 3 : F) r (addNet d x.1 x.2)) * e1
            + (netDP correct (2 / 3 : F) r (addNet d x.2 x.1)) * e2
    · simp

/-- **Integer DP theorem at `p = 2/3`**: the optimum over all horizon-`N` adaptive strategies is
`hDP N 0 / (K! · 3^N)`. -/
theorem isOptimal_hDP (hK : 2 ≤ K) (N : ℕ) :
    IsOptimal correct (2 / 3 : F) N
      ((hDP correct N (fun _ _ => 0) : F) / ((K.factorial : ℕ) * 3 ^ N : F)) := by
  have h := isOptimal_netDP correct hK (p := (2 / 3 : F)) (by norm_num) (by norm_num) N
  have h2 := netDP_two_thirds correct (F := F) N (fun _ _ => 0) (fun a b => by simp)
  have hp : posPart (fun _ _ => (0 : ℤ) : Net K) = 0 := by simp [posPart]
  rw [hp, zero_add] at h2
  have : ((K.factorial : ℕ) : F)⁻¹ * netDP correct (2 / 3 : F) N (fun _ _ => 0)
      = (hDP correct N (fun _ _ => 0) : F) / ((K.factorial : ℕ) * 3 ^ N : F) := by
    rw [← h2]; field_simp
  rwa [this] at h

end Int23

end NoisyTournament
