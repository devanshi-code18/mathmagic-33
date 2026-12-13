import NoisyTournaments.Invariance
import NoisyKernel

/-!
# A verified table checker for the integer DP `hDP`

Implementation states are flat row-major `K × K` arrays of integers (`toNet` decodes them).
An untrusted builder fills one hash table per number of remaining games `r`; the checker
re-verifies every entry against the DP recursion (children looked up after an arbitrary
relabelling `canon`, whose output is checked at run time to be a relabelling), and against a
base-level evaluator at `r = base`. `checkTables_sound` proves that every entry of an accepted
table is the exact DP value.
-/

namespace NoisyTournament.Impl

open Finset NoisyTournament

/-- Decode an implementation state. -/
def toNet (K : ℕ) (a : St) : Net K := fun i j => ent K a i.val j.val

lemma idx_lt {K : ℕ} (i j : Fin K) : i.val * K + j.val < K * K := by
  have hi := i.isLt; have hj := j.isLt
  calc i.val * K + j.val < i.val * K + K := by omega
    _ = (i.val + 1) * K := by ring
    _ ≤ K * K := Nat.mul_le_mul_right _ hi

lemma idx_div {K : ℕ} (i j : Fin K) : (i.val * K + j.val) / K = i.val := by
  have hK : 0 < K := Fin.pos i
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt j.isLt, zero_add]

lemma idx_mod {K : ℕ} (i j : Fin K) : (i.val * K + j.val) % K = j.val := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

lemma idx_eq_iff {K : ℕ} {i j x y : Fin K} :
    i.val * K + j.val = x.val * K + y.val ↔ i = x ∧ j = y := by
  constructor
  · intro h
    have h1 := idx_div i j; have h2 := idx_div x y
    have h3 := idx_mod i j; have h4 := idx_mod x y
    rw [h] at h1 h3
    exact ⟨Fin.ext (h1.symm.trans h2), Fin.ext (h3.symm.trans h4)⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma getElem?_idx {K : ℕ} {a : St} (ha : a.size = K * K) (i j : Fin K) :
    a[i.val * K + j.val]? = some (toNet K a i j) := by
  have hlt : i.val * K + j.val < a.size := ha ▸ idx_lt i j
  simp [toNet, ent, Array.getElem?_eq_getElem hlt]

lemma size_addNetA (K : ℕ) (a : St) (i j : Fin K) : (addNetA K a i j).size = a.size := by
  simp [addNetA]

lemma toNet_addNetA {K : ℕ} {a : St} (ha : a.size = K * K) {i j : Fin K} (hij : i ≠ j) :
    toNet K (addNetA K a i j) = addNet (toNet K a) i j := by
  funext x y
  have hv := getElem?_idx ha x y
  show ((addNetA K a i j)[x.val * K + y.val]?).getD 0 = _
  simp only [addNetA, addNet, Array.getElem?_modify, idx_eq_iff, hv]
  by_cases hA : i = x ∧ j = y
  · obtain ⟨rfl, rfl⟩ := hA
    have : ¬ (j = i ∧ i = j) := fun h => hij h.2
    simp [this]
  · by_cases hB : j = x ∧ i = y
    · obtain ⟨rfl, rfl⟩ := hB
      have : ¬ (i = j ∧ j = i) := fun h => hij h.1
      simp [this, hij]
    · have hA' : ¬ (x = i ∧ y = j) := fun h => hA ⟨h.1.symm, h.2.symm⟩
      have hB' : ¬ (x = j ∧ y = i) := fun h => hB ⟨h.1.symm, h.2.symm⟩
      simp [hA, hB, hA', hB']

lemma toNet_relabelA {K : ℕ} (f : Array ℕ) (a : St) (g : Fin K → Fin K)
    (hf : ∀ i : Fin K, f[i.val]! = (g i).val) :
    toNet K (relabelA K f a) = fun i j => toNet K a (g i) (g j) := by
  funext i j
  simp only [toNet, ent, relabelA, Array.getElem?_ofFn, idx_lt i j, dite_true, Option.getD_some,
    idx_div, idx_mod, hf]

lemma exists_perm_of_isPermArr {K : ℕ} {f : Array ℕ} (h : isPermArr K f = true) :
    ∃ π : Equiv.Perm (Fin K), ∀ i : Fin K, f[i.val]! = (π i).val := by
  simp only [isPermArr, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨hlt, hinj⟩ := h
  let g : Fin K → Fin K := fun i => ⟨f[i.val]!, hlt i.val i.isLt⟩
  have ginj : Function.Injective g := by
    intro i j hij
    have := hinj i.val i.isLt j.val j.isLt
    simp only [g, Fin.mk.injEq] at hij
    rcases this with h | h
    · exact Fin.ext h
    · exact absurd hij h
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp ginj), fun i => ?_⟩
  simp [g]

lemma canonSafe_spec (K : ℕ) (heur : St → Array ℕ) (a : St) (ha : a.size = K * K) :
    (canonSafe K heur a).size = K * K ∧
      ∃ π : Equiv.Perm (Fin K), toNet K (canonSafe K heur a) = relabel π (toNet K a) := by
  simp only [canonSafe]
  split_ifs with h
  · obtain ⟨π, hπ⟩ := exists_perm_of_isPermArr h
    refine ⟨by simp [relabelA], π, ?_⟩
    rw [toNet_relabelA _ _ (fun i => π i) hπ]
    rfl
  · exact ⟨ha, 1, by funext i j; rfl⟩

/-! ## Max over a list, and the half-pairs list -/

lemma listMax_eq_sup {β : Type} [DecidableEq β] (l : List β) (f : β → ℕ) :
    listMax l f = l.toFinset.sup f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [listMax, List.foldr_cons, List.toFinset_cons, Finset.sup_insert] at ih ⊢
    rw [ih]

lemma mem_pairsLTList {K : ℕ} {x : Fin K × Fin K} : x ∈ pairsLTList K ↔ x.1 < x.2 := by
  obtain ⟨i, j⟩ := x
  simp [pairsLTList]

lemma toFinset_pairsLTList (K : ℕ) : (pairsLTList K).toFinset = pairsLT K := by
  ext x; simp [mem_pairsLTList, pairsLT]

/-! ## The checker -/

/-- Max over the pair list; `none` if a child is missing. -/
lemma maxPairs_cons (K : ℕ) (canon : St → St) (x : Fin K × Fin K) (pl : List (Fin K × Fin K))
    (T : Std.HashMap St ℕ) (a : St) :
    maxPairs K canon (x :: pl) T a = maxStep (pairTerm K canon T a x) (maxPairs K canon pl T a) :=
  rfl

lemma maxPairs_eq {K : ℕ} {canon : St → St} {T : Std.HashMap St ℕ} {a : St}
    (g : Fin K × Fin K → ℕ) :
    ∀ (pl : List (Fin K × Fin K)) (m : ℕ),
      (∀ x ∈ pl, ∀ t, pairTerm K canon T a x = some t → t = g x) →
      maxPairs K canon pl T a = some m → m = listMax pl g := by
  intro pl
  induction pl with
  | nil => intro m _ h; simp [maxPairs] at h; simp [listMax, h]
  | cons x pl ih =>
    intro m hg h
    rw [maxPairs_cons] at h
    cases ht : pairTerm K canon T a x with
    | none => simp [ht, maxStep] at h
    | some t =>
      cases hm : maxPairs K canon pl T a with
      | none => simp [ht, hm, maxStep] at h
      | some m' =>
        simp only [ht, hm, maxStep, Option.some.injEq] at h
        have h1 : t = g x := hg x (by simp) t ht
        have h2 : m' = listMax pl g := ih m' (fun y hy => hg y (by simp [hy])) hm
        simp only [listMax, List.foldr_cons] at h2 ⊢
        rw [← h, h1, h2]

section Sound

variable {K : ℕ}

variable {α : Type} (correct : α → Equiv.Perm (Fin K) → Prop) [∀ g σ, Decidable (correct g σ)]
variable [Fintype α] [Nonempty α]

lemma hDP_succ_eq_listMax (hK : 2 ≤ K) (r : ℕ) (d : Net K) :
    hDP correct (r + 1) d = listMax (pairsLTList K) (fun x => hGain d x.1 x.2 *
      hDP correct r (addNet d x.1 x.2) + hGain d x.2 x.1 * hDP correct r (addNet d x.2 x.1)) := by
  have hne := pairs_nonempty hK
  have hne' : (pairsLT K).Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [pairsLT]⟩
  simp only [hDP, hne, dite_true]
  rw [sup'_pairs_eq_pairsLT _ (fun i j => by simp only; ring) hne hne', Finset.sup'_eq_sup,
    listMax_eq_sup, toFinset_pairsLTList]

theorem checkTables_sound (hK : 2 ≤ K) {base : ℕ} {baseVal : St → Option ℕ} {canon : St → St}
    {T : Tables}
    (hcanon : ∀ a : St, a.size = K * K → (canon a).size = K * K ∧
      ∃ π : Equiv.Perm (Fin K), toNet K (canon a) = relabel π (toNet K a))
    (hinv : ∀ (π : Equiv.Perm (Fin K)) r d, hDP correct r (relabel π d) = hDP correct r d)
    (hbase : ∀ a : St, a.size = K * K → ∀ v, baseVal a = some v → v = hDP correct base (toNet K a))
    (hT : checkTables K base baseVal canon (pairsLTList K) T = true) :
    ∀ r (hr : r < T.size) key v, (T[r])[key]? = some v → hDP correct r (toNet K key) = v := by
  simp only [checkTables, List.all_eq_true, List.mem_range] at hT
  have hentry : ∀ r (hr : r < T.size) key v, (T[r])[key]? = some v →
      entryOK K base baseVal canon (pairsLTList K) T r key v = true := by
    intro r hr key v hkv
    have := hT r hr
    rw [Array.getElem?_eq_getElem hr, Option.getD_some] at this
    exact this (key, v) (Std.HashMap.mem_toList_iff_getElem?_eq_some.2 hkv)
  intro r
  induction r with
  | zero =>
    intro hr key v hkv
    have h := hentry 0 hr key v hkv
    simp only [entryOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hsz, h⟩ := h
    split_ifs at h with h0
    · subst h0; rw [hbase key hsz v (beq_iff_eq.1 h)]
    · omega
  | succ r ih =>
    intro hr key v hkv
    have h := hentry (r + 1) hr key v hkv
    simp only [entryOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hsz, h⟩ := h
    split_ifs at h with h0 h1
    · rw [hbase key hsz v (beq_iff_eq.1 h), h0]
    · have hr' : r < T.size := by omega
      simp only [Nat.add_sub_cancel, Array.getElem?_eq_getElem hr'] at h
      have hm := beq_iff_eq.1 h
      rw [hDP_succ_eq_listMax correct hK]
      refine (maxPairs_eq _ (pairsLTList K) v (fun x hx t ht => ?_) hm).symm
      have hx' : x.1 < x.2 := mem_pairsLTList.1 hx
      simp only [pairTerm, Option.bind_eq_bind, Option.pure_def] at ht
      cases h1 : (T[r])[canon (addNetA K key x.1 x.2)]? with
      | none => simp [h1] at ht
      | some v1 =>
        cases h2 : (T[r])[canon (addNetA K key x.2 x.1)]? with
        | none => simp [h1, h2] at ht
        | some v2 =>
          simp only [h1, h2, Option.bind_some, Option.some.injEq] at ht
          have hs1 : (addNetA K key x.1 x.2).size = K * K := by rw [size_addNetA, hsz]
          have hs2 : (addNetA K key x.2 x.1).size = K * K := by rw [size_addNetA, hsz]
          obtain ⟨hc1, π1, hπ1⟩ := hcanon _ hs1
          obtain ⟨hc2, π2, hπ2⟩ := hcanon _ hs2
          have e1 := ih hr' _ _ h1
          have e2 := ih hr' _ _ h2
          rw [hπ1, hinv, toNet_addNetA hsz (ne_of_lt hx')] at e1
          rw [hπ2, hinv, toNet_addNetA hsz (ne_of_lt hx').symm] at e2
          rw [← ht, ← e1, ← e2]
          rfl

lemma toNet_zeroSt (K : ℕ) : toNet K (zeroSt K) = fun _ _ => 0 := by
  funext i j
  simp [toNet, ent, zeroSt, Array.getElem?_replicate, idx_lt i j]

theorem verifyRoots_sound (hK : 2 ≤ K) {base : ℕ} {baseVal : St → Option ℕ} {canon : St → St}
    {T : Tables} {vals : List (ℕ × ℕ)}
    (hcanon : ∀ a : St, a.size = K * K → (canon a).size = K * K ∧
      ∃ π : Equiv.Perm (Fin K), toNet K (canon a) = relabel π (toNet K a))
    (hinv : ∀ (π : Equiv.Perm (Fin K)) r d, hDP correct r (relabel π d) = hDP correct r d)
    (hbase : ∀ a : St, a.size = K * K → ∀ v, baseVal a = some v → v = hDP correct base (toNet K a))
    (h : verifyRoots K base baseVal canon T vals = true) :
    ∀ nv ∈ vals, hDP correct nv.1 (fun _ _ => 0) = nv.2 := by
  simp only [verifyRoots, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨hT, hv⟩ := h
  intro nv hnv
  have h1 := hv nv hnv
  have hsz : nv.1 < T.size := by
    by_contra hc
    rw [Array.getElem?_eq_none (by omega)] at h1
    simp at h1
  rw [Array.getElem?_eq_getElem hsz, Option.getD_some] at h1
  have := checkTables_sound correct hK hcanon hinv hbase hT nv.1 hsz _ _ h1
  obtain ⟨-, π, hπ⟩ := hcanon (zeroSt K) (by simp [zeroSt])
  rw [hπ, hinv, toNet_zeroSt] at this
  exact this

end Sound

end NoisyTournament.Impl
