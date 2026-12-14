import NoisyTournaments.P4.BBChecker
import P4HKernel

/-!
# Histogram volume bound: soundness (agent P4)

`vbHist_eq`: `vbHist K bt r a = vbNat (aboveTable K) bt r a`, so `vbHist_ge` gives the state volume
bound `hDP r (toNet a) ≤ vbHist K (binomTable R) r a` without the `K!`-order table. The core is
`sum_agree_eq_hsum`: `Σ_σ f (agree σ d) = Σ_e (histOf K a)[e] · f e`, proved through orders as
lists (`agrL`), their head decomposition (`sum_permsF`), and the subset DP over bit masks.
-/

namespace NoisyTournament.Impl

open Finset NoisyTournament

/-! ## Histogram sums -/

/-- `Σ_e H[e] · f e`. -/
def hsum (H : Array ℕ) (f : ℕ → ℕ) : ℕ := ∑ e ∈ range H.size, H[e]?.getD 0 * f e

lemma hsum_range (H : Array ℕ) (f : ℕ → ℕ) {n : ℕ} (hn : H.size ≤ n) :
    ∑ e ∈ range n, H[e]?.getD 0 * f e = hsum H f := by
  unfold hsum
  symm
  apply Finset.sum_subset (Finset.range_mono hn)
  intro e _ he
  simp only [Finset.mem_range, not_lt] at he
  simp [Array.getElem?_eq_none he]

lemma hsum_empty (f : ℕ → ℕ) : hsum #[] f = 0 := by simp [hsum]

lemma hsum_one (f : ℕ → ℕ) : hsum #[1] f = f 0 := by simp [hsum]

lemma addShift_get (acc h : Array ℕ) (c e : ℕ) :
    (addShift acc h c)[e]?.getD 0 = acc[e]?.getD 0 + (if c ≤ e then h[e - c]?.getD 0 else 0) := by
  by_cases he : e < max acc.size (h.size + c)
  · simp [addShift, he]
  · have h1 : acc.size ≤ e := by omega
    rw [show (addShift acc h c)[e]? = none from Array.getElem?_eq_none (by simp [addShift]; omega),
      Array.getElem?_eq_none h1]
    split_ifs with hc
    · rw [Array.getElem?_eq_none (by omega)]; simp
    · simp

lemma hsum_addShift (acc h : Array ℕ) (c : ℕ) (f : ℕ → ℕ) :
    hsum (addShift acc h c) f = hsum acc f + hsum h (fun e => f (e + c)) := by
  set n := max acc.size (h.size + c) with hn
  have hsz : (addShift acc h c).size = n := by simp [addShift, hn]
  unfold hsum
  rw [hsz]
  simp only [addShift_get, add_mul, Finset.sum_add_distrib]
  congr 1
  · exact hsum_range acc f (by omega)
  · rw [← Finset.sum_range_add_sum_Ico _ (show c ≤ n by omega)]
    rw [Finset.sum_eq_zero (fun e he => by
      simp only [Finset.mem_range] at he; simp [show ¬ c ≤ e by omega]), zero_add,
      Finset.sum_Ico_eq_sum_range]
    have := hsum_range h (fun e => f (e + c)) (n := n - c) (by omega)
    unfold hsum at this
    rw [← this]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [add_comm c k, if_pos (by omega), Nat.add_sub_cancel]

/-! ## Tables built by `push` -/

lemma buildT_succ (g : Array (Array ℕ) → ℕ → Array ℕ) (n : ℕ) :
    buildT g (n + 1) = (buildT g n).push (g (buildT g n) n) := by
  simp [buildT, List.range_succ, List.foldl_append]

lemma buildT_size (g : Array (Array ℕ) → ℕ → Array ℕ) : ∀ n, (buildT g n).size = n
  | 0 => by simp [buildT]
  | n + 1 => by rw [buildT_succ, Array.size_push, buildT_size g n]

lemma buildT_get (g : Array (Array ℕ) → ℕ → Array ℕ) :
    ∀ n m, m < n → (buildT g n)[m]? = some (g (buildT g m) m)
  | 0, m, h => absurd h (by omega)
  | n + 1, m, h => by
    rw [buildT_succ, Array.getElem?_push]
    split_ifs with e
    · subst e; rw [buildT_size]
    · rw [buildT_size] at e; exact buildT_get g n m (by omega)

/-! ## Folds -/

lemma list_range_sum (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ y ∈ range n, f y := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

lemma foldl_cOf (K : ℕ) (pos : Array ℕ) (m x : ℕ) :
    cOf K pos m x = ∑ y ∈ range K, if m.testBit y then pos[x * K + y]! else 0 := by
  unfold cOf
  suffices ∀ (l : List ℕ) s, l.foldl (fun s y => if m.testBit y then s + pos[x * K + y]! else s) s
      = s + (l.map (fun y => if m.testBit y then pos[x * K + y]! else 0)).sum by
    rw [this, zero_add, list_range_sum]
  intro l
  induction l with
  | nil => simp
  | cons y l ih => intro s; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; split_ifs <;> omega

/-! ## Orders as lists -/

section Lists

variable {K : ℕ} (d : Net K)

/-- Agreement exponent of an order given as a list, best first. -/
def agrL : List (Fin K) → ℕ
  | [] => 0
  | x :: l => (l.map (fun y => (d x y).toNat)).sum + agrL l

/-- The orders of a player set `S`, as lists. -/
noncomputable def permsF (S : Finset (Fin K)) : Finset (List (Fin K)) := S.toList.permutations.toFinset

lemma mem_permsF {S : Finset (Fin K)} {l : List (Fin K)} :
    l ∈ permsF S ↔ l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ S := by
  simp only [permsF, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.2 (Finset.nodup_toList S), fun x => by rw [h.mem_iff, Finset.mem_toList]⟩
  · rintro ⟨hn, hm⟩
    exact (List.perm_ext_iff_of_nodup hn (Finset.nodup_toList S)).2
      (fun x => by rw [hm, Finset.mem_toList])

lemma permsF_empty : permsF (∅ : Finset (Fin K)) = {[]} := by
  ext l
  rw [mem_permsF, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    exact List.eq_nil_iff_forall_not_mem.2 (fun x hx => by simpa using (h x).1 hx)
  · rintro rfl; simp

lemma permsF_eq {S : Finset (Fin K)} (hS : S.Nonempty) :
    permsF S = S.biUnion (fun x => (permsF (S.erase x)).image (List.cons x)) := by
  ext l
  simp only [Finset.mem_biUnion, Finset.mem_image, mem_permsF]
  constructor
  · rintro ⟨hn, hm⟩
    cases l with
    | nil => obtain ⟨x, hx⟩ := hS; exact absurd ((hm x).2 hx) (by simp)
    | cons x l' =>
      have hn' := List.nodup_cons.1 hn
      refine ⟨x, (hm x).1 (by simp), l', ⟨hn'.2, fun y => ?_⟩, rfl⟩
      rw [Finset.mem_erase]
      constructor
      · intro hy
        exact ⟨fun e => hn'.1 (e ▸ hy), (hm y).1 (by simp [hy])⟩
      · rintro ⟨hne, hyS⟩
        have := (hm y).2 hyS
        simp only [List.mem_cons] at this
        rcases this with h | h
        · exact absurd h hne
        · exact h
  · rintro ⟨x, hx, l', ⟨hn', hm'⟩, rfl⟩
    refine ⟨List.nodup_cons.2 ⟨fun h => ?_, hn'⟩, fun y => ?_⟩
    · have := (hm' x).1 h; simp at this
    · simp only [List.mem_cons]
      rw [hm', Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨_, h⟩)
        · exact hx
        · exact h
      · intro hy
        by_cases e : y = x
        · left; exact e
        · right; exact ⟨e, hy⟩

/-- `Σ_{y ∈ T} max(d x y, 0)`. -/
def cS (x : Fin K) (T : Finset (Fin K)) : ℕ := ∑ y ∈ T, (d x y).toNat

lemma agrL_cons_of_mem {S : Finset (Fin K)} {x : Fin K} {l' : List (Fin K)} (h : l' ∈ permsF S) :
    agrL d (x :: l') = cS d x S + agrL d l' := by
  rw [agrL]
  congr 1
  obtain ⟨hn, hm⟩ := mem_permsF.1 h
  rw [cS, ← List.sum_toFinset _ hn]
  congr 1
  ext y
  simp [hm]

/-- Head decomposition of the orders of a nonempty set. -/
theorem sum_permsF {S : Finset (Fin K)} (hS : S.Nonempty) (f : ℕ → ℕ) :
    ∑ l ∈ permsF S, f (agrL d l)
      = ∑ x ∈ S, ∑ l ∈ permsF (S.erase x), f (cS d x (S.erase x) + agrL d l) := by
  rw [permsF_eq hS, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_image (fun a _ b _ h => List.cons_injective h)]
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [agrL_cons_of_mem d hl]
  · intro x _ y _ hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨l1, -, rfl⟩ := h1
    obtain ⟨l2, -, e⟩ := h2
    exact hxy (List.cons.inj e).1.symm

/-- `max(d a b, 0)` on optional players. -/
def po : Option (Fin K) → Option (Fin K) → ℕ
  | some a, some b => (d a b).toNat
  | _, _ => 0

lemma list_sum_eq_range (g : Fin K → ℕ) : ∀ l : List (Fin K),
    (l.map g).sum = ∑ q ∈ range l.length, (l[q]?.map g).getD 0
  | [] => by simp
  | x :: l => by
    rw [List.map_cons, List.sum_cons, list_sum_eq_range g l, List.length_cons,
      Finset.sum_range_succ', add_comm]
    simp

lemma po_some (x : Fin K) (o : Option (Fin K)) :
    po d (some x) o = (o.map (fun y => (d x y).toNat)).getD 0 := by
  cases o <;> rfl

lemma agrL_eq_pos : ∀ l : List (Fin K), agrL d l
    = ∑ p ∈ range l.length, ∑ q ∈ range l.length, if p < q then po d l[p]? l[q]? else 0
  | [] => by simp [agrL]
  | x :: l => by
    rw [agrL, agrL_eq_pos l, List.length_cons, Finset.sum_range_succ', add_comm]
    congr 1
    · refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.sum_range_succ']
      simp
    · rw [Finset.sum_range_succ', list_sum_eq_range]
      simp [po_some]

/-- The order `σ` as a list, best first. -/
def ordL (σ : Equiv.Perm (Fin K)) : List (Fin K) := (List.finRange K).map σ.symm

lemma ordL_length (σ : Equiv.Perm (Fin K)) : (ordL σ).length = K := by simp [ordL]

lemma agree_eq_agrL (σ : Equiv.Perm (Fin K)) : agree σ d = agrL d (ordL σ) := by
  have h1 : agree σ d = ∑ p : Fin K, ∑ q : Fin K,
      if p < q then (d (σ.symm p) (σ.symm q)).toNat else 0 := by
    rw [agree, ← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    simp [Better]
  rw [h1, agrL_eq_pos, ordL_length, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  simp [ordL, po]

lemma ordL_mem (σ : Equiv.Perm (Fin K)) : ordL σ ∈ permsF (univ : Finset (Fin K)) := by
  rw [mem_permsF]
  refine ⟨(List.nodup_finRange K).map σ.symm.injective, fun x => ?_⟩
  simp only [ordL, List.mem_map, List.mem_finRange, true_and, Finset.mem_univ, iff_true]
  exact ⟨σ x, by simp⟩

lemma ordL_inj : Function.Injective (ordL (K := K)) := by
  intro σ τ h
  have h' : ∀ a ∈ List.finRange K, σ.symm a = τ.symm a := List.map_inj_left.1 h
  have hs : σ.symm = τ.symm := Equiv.ext (fun a => h' a (List.mem_finRange a))
  simpa using congrArg Equiv.symm hs

lemma ordL_surj {l : List (Fin K)} (hl : l ∈ permsF (univ : Finset (Fin K))) :
    ∃ σ, ordL σ = l := by
  obtain ⟨hn, hm⟩ := mem_permsF.1 hl
  have hlen : l.length = K := by
    have h := List.toFinset_card_of_nodup hn
    rw [show l.toFinset = univ from Finset.eq_univ_of_forall (fun x => by simp [hm])] at h
    simpa using h.symm
  let g : Fin K → Fin K := fun p => l[p.val]'(by omega)
  have hg : Function.Injective g := fun p q h => Fin.ext ((List.Nodup.getElem_inj_iff hn).1 h)
  have hb : Function.Bijective g := Finite.injective_iff_bijective.1 hg
  refine ⟨(Equiv.ofBijective g hb).symm, ?_⟩
  apply List.ext_getElem
  · simp [ordL, hlen]
  · intro n h1 h2
    simp [ordL, g]

/-- Sums over orders as permutations = sums over orders as lists. -/
theorem sum_agree_eq (f : ℕ → ℕ) :
    ∑ σ : Equiv.Perm (Fin K), f (agree σ d) = ∑ l ∈ permsF univ, f (agrL d l) := by
  refine Finset.sum_bij (fun σ _ => ordL σ) (fun σ _ => ordL_mem σ)
    (fun σ _ τ _ h => ordL_inj h) (fun l hl => ?_) (fun σ _ => by rw [agree_eq_agrL])
  obtain ⟨σ, hσ⟩ := ordL_surj hl
  exact ⟨σ, Finset.mem_univ _, hσ⟩

end Lists

/-! ## The subset DP -/

section DP

variable {K : ℕ}

/-- Players in the bit mask `m`. -/
def maskSet (K m : ℕ) : Finset (Fin K) := univ.filter (fun i => m.testBit i.val)

lemma maskSet_zero : maskSet K 0 = ∅ := by ext i; simp [maskSet]

lemma maskSet_full : maskSet K (2 ^ K - 1) = univ := by ext i; simp [maskSet, i.isLt]

lemma maskSet_xor {m x : ℕ} (hx : x < K) (hb : m.testBit x = true) :
    maskSet K (m ^^^ 2 ^ x) = (maskSet K m).erase ⟨x, hx⟩ := by
  ext i
  simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    Nat.testBit_xor, Nat.testBit_two_pow, ne_eq, Fin.ext_iff]
  by_cases h : (i : ℕ) = x
  · simp [h, hb]
  · have h' : ¬ x = (i : ℕ) := fun e => h e.symm
    simp [h, h']

lemma xor_lt {m x : ℕ} (hb : m.testBit x = true) : m ^^^ 2 ^ x < m :=
  Nat.lt_of_testBit x (by simp [Nat.testBit_two_pow, hb]) hb
    (fun j hj => by simp [Nat.testBit_two_pow, show x ≠ j by omega])

lemma maskSet_nonempty {m : ℕ} (hm : m ≠ 0) (hlt : m < 2 ^ K) : (maskSet K m).Nonempty := by
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hm
  have hiK : i < K := by
    by_contra h
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (n := 2) (by norm_num) (show K ≤ i by omega)))
    rw [this] at hi; exact absurd hi (by simp)
  exact ⟨⟨i, hiK⟩, by simp [maskSet, hi]⟩

lemma sum_maskSet (m : ℕ) (G : Fin K → ℕ) :
    ∑ x ∈ maskSet K m, G x = ∑ x, if m.testBit x.val then G x else 0 := Finset.sum_filter _ _

variable {a : St}

lemma cOf_eq (ha : a.size = K * K) (m : ℕ) (x : Fin K) :
    cOf K (a.map Int.toNat) m x.val = cS (toNet K a) x (maskSet K m) := by
  rw [foldl_cOf, cS, maskSet, Finset.sum_filter,
    ← Fin.sum_univ_eq_sum_range (fun y => if m.testBit y then (a.map Int.toNat)[x.val * K + y]! else 0)]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  split_ifs
  · exact pos_get ha x y
  · rfl

lemma hsum_foldl_step (K : ℕ) (pos : Array ℕ) (F : Array (Array ℕ)) (m : ℕ) (f : ℕ → ℕ) :
    ∀ (l : List ℕ) (acc : Array ℕ),
    hsum (l.foldl (fun acc x =>
      if m.testBit x then addShift acc (F[m ^^^ 2 ^ x]?.getD #[]) (cOf K pos (m ^^^ 2 ^ x) x)
      else acc) acc) f
    = hsum acc f + (l.map (fun x => if m.testBit x then
        hsum (F[m ^^^ 2 ^ x]?.getD #[]) (fun e => f (e + cOf K pos (m ^^^ 2 ^ x) x)) else 0)).sum := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x l ih =>
    intro acc
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    split_ifs
    · rw [hsum_addShift]; ring
    · simp

lemma hsum_histStep (K : ℕ) (pos : Array ℕ) (F : Array (Array ℕ)) (m : ℕ) (f : ℕ → ℕ) :
    hsum (histStep K pos F m) f = ∑ x ∈ range K, if m.testBit x then
        hsum (F[m ^^^ 2 ^ x]?.getD #[]) (fun e => f (e + cOf K pos (m ^^^ 2 ^ x) x)) else 0 := by
  rw [histStep, hsum_foldl_step, hsum_empty, zero_add, list_range_sum]

/-- The subset DP: entry `m` is the agreement histogram of the orders of `maskSet K m`. -/
theorem hsum_entry (ha : a.size = K * K) :
    ∀ m, m < 2 ^ K → ∀ f : ℕ → ℕ,
      hsum (histEntry K (a.map Int.toNat) (buildT (histEntry K (a.map Int.toNat)) m) m) f
        = ∑ l ∈ permsF (maskSet K m), f (agrL (toNet K a) l) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm f
    by_cases h0 : m = 0
    · subst h0
      simp [histEntry, hsum_one, maskSet_zero, permsF_empty, agrL]
    · rw [histEntry, if_neg h0, hsum_histStep,
        sum_permsF (toNet K a) (maskSet_nonempty h0 hm),
        ← Fin.sum_univ_eq_sum_range (fun x => if m.testBit x then
          hsum ((buildT (histEntry K (a.map Int.toNat)) m)[m ^^^ 2 ^ x]?.getD #[])
            (fun e => f (e + cOf K (a.map Int.toNat) (m ^^^ 2 ^ x) x)) else 0),
        sum_maskSet]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      split_ifs with hb
      · have hlt := xor_lt hb
        rw [buildT_get _ m _ hlt, Option.getD_some, ih _ hlt (by omega),
          ← maskSet_xor x.isLt hb, cOf_eq ha]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [add_comm]
      · rfl

/-- **Histogram identity**: `Σ_σ f (agree σ d) = Σ_e (histOf K a)[e] · f e`. -/
theorem sum_agree_eq_hsum (ha : a.size = K * K) (f : ℕ → ℕ) :
    ∑ σ : Equiv.Perm (Fin K), f (agree σ (toNet K a)) = hsum (histOf K a) f := by
  rw [sum_agree_eq]
  show _ = hsum ((buildT (histEntry K (a.map Int.toNat)) (2 ^ K))[2 ^ K - 1]?.getD #[]) f
  rw [buildT_get _ _ _ (by have := Nat.one_le_two_pow (n := K); omega), Option.getD_some,
    hsum_entry ha _ (by have := Nat.one_le_two_pow (n := K); omega), maskSet_full]

end DP

/-! ## The volume bound from the histogram -/

section VB

variable {K : ℕ} {a : St}

lemma exps_sum (ha : a.size = K * K) (g : ℕ → ℕ) :
    ((expsOf (aboveTable K) a).map g).sum = hsum (histOf K a) g := by
  rw [expsOf_eq ha, List.map_map, ← sum_agree_eq_hsum ha g, sum_perm_eq_list]
  rfl

lemma levelH_eq (ha : a.size = K * K) (bt : Array (Array ℕ)) (r E j : ℕ) :
    levelH (histOf K a) bt r E j = levelNat (expsOf (aboveTable K) a) bt r E j := by
  rw [levelH, foldl_add_eq, zero_add, list_range_sum, levelNat, foldl_add_eq, zero_add, exps_sum ha]
  rfl

lemma greedyGoH_eq (H : Array ℕ) (exps : List ℕ) (bt : Array (Array ℕ)) (r E : ℕ)
    (hl : ∀ j, levelH H bt r E j = levelNat exps bt r E j) :
    ∀ fuel j rem, greedyGoH H bt r E fuel j rem = greedyGo exps bt r E fuel j rem
  | 0, _, _ => by simp [greedyGoH, greedyGo]
  | fuel + 1, j, rem => by
    simp only [greedyGoH, greedyGo, hl j, greedyGoH_eq H exps bt r E hl fuel]

lemma foldr_max_eq (l : List ℕ) : l.foldr max 0 = l.toFinset.sup id := by
  have := listMax_eq_sup l id
  simpa [listMax] using this

lemma mem_iff_sum_pos (l : List ℕ) (e : ℕ) :
    e ∈ l ↔ 0 < (l.map (fun x => if x = e then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.mem_cons, List.map_cons, List.sum_cons, ih]
    by_cases h : x = e
    · simp [h]
    · simp [h, Ne.symm h]

lemma topH_eq (ha : a.size = K * K) :
    topH (histOf K a) = (expsOf (aboveTable K) a).foldr max 0 := by
  rw [topH, foldr_max_eq, foldr_max_eq]
  congr 1
  ext e
  rw [List.mem_toFinset, List.mem_toFinset, mem_iff_sum_pos (expsOf (aboveTable K) a) e, exps_sum ha]
  simp only [hsum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range,
    List.mem_filter, List.mem_range, decide_eq_true_eq]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- The histogram volume bound equals the order-table volume bound. -/
theorem vbHist_eq (ha : a.size = K * K) (bt : Array (Array ℕ)) (r : ℕ) :
    vbHist K bt r a = vbNat (aboveTable K) bt r a := by
  show greedyGoH (histOf K a) bt r (topH (histOf K a) + r) (topH (histOf K a) + r + 1) 0 (2 ^ r)
    = greedyGo (expsOf (aboveTable K) a) bt r ((expsOf (aboveTable K) a).foldr max 0 + r)
      ((expsOf (aboveTable K) a).foldr max 0 + r + 1) 0 (2 ^ r)
  rw [topH_eq ha]
  exact greedyGoH_eq _ _ _ _ _ (levelH_eq ha bt r _) _ _ _

/-- **State volume bound, histogram form**: `hDP r (toNet a) ≤ vbHist K (binomTable R) r a`. -/
theorem vbHist_ge {K : ℕ} (hK : 2 ≤ K) (R r : ℕ) (a : St) (ha : a.size = K * K)
    (hd : Antisymm (toNet K a)) :
    hDP (α := Equiv.Perm (Fin K)) RankCorrect r (toNet K a) ≤ vbHist K (binomTable R) r a := by
  rw [vbHist_eq ha]
  exact vbNat_ge hK R r a ha hd

end VB

end NoisyTournament.Impl
