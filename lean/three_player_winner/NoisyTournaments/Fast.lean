import NoisyTournaments.LastGame

/-!
# Fast evaluators and the parallel checker: proofs

* `allPar`, `checkTablesPar`, `verifyRootsPar` equal their sequential versions (`Task.spawn` /
  `Task.get` are definitionally pure), so `verifyRootsPar_sound` follows from
  `verifyRoots_sound`.
* `phiFast` with the grouped above-index tables computes the last-game value.
-/

namespace NoisyTournament.Impl

open Finset NoisyTournament

lemma chunksAux_flatten {α : Type} (n : ℕ) (hn : 0 < n) :
    ∀ (fuel : ℕ) (l : List α), l.length ≤ fuel * n → (chunksAux n fuel l).flatten = l := by
  intro fuel
  induction fuel with
  | zero => intro l _; simp [chunksAux]
  | succ fuel ih =>
    intro l hl
    simp only [chunksAux]
    split_ifs with he
    · simp [List.isEmpty_iff.1 he]
    · simp only [List.flatten_cons]
      rw [Nat.succ_mul] at hl
      rw [ih (l.drop n) (by simp only [List.length_drop]; omega)]
      exact List.take_append_drop n l

lemma allPar_eq {α : Type} (n : ℕ) (l : List α) (p : α → Bool) (hn : 0 < n) :
    allPar n l p = l.all p := by
  simp only [allPar, List.all_map, Function.comp_def]
  have : (chunksOf n l).flatten = l :=
    chunksAux_flatten n hn l.length l (Nat.le_mul_of_pos_right _ hn)
  conv_rhs => rw [← this]
  rw [List.all_flatten]
  rfl

lemma checkTablesPar_eq (K base : ℕ) (baseVal : St → Option ℕ) (canon : St → St)
    (pl : List (Fin K × Fin K)) (T : Tables) :
    checkTablesPar K base baseVal canon pl T = checkTables K base baseVal canon pl T := by
  simp only [checkTablesPar, checkTables, allPar_eq _ _ _ (by norm_num : 0 < 2048)]

lemma verifyRootsPar_eq (K base : ℕ) (baseVal : St → Option ℕ) (canon : St → St) (T : Tables)
    (vals : List (ℕ × ℕ)) :
    verifyRootsPar K base baseVal canon T vals = verifyRoots K base baseVal canon T vals := by
  simp only [verifyRootsPar, verifyRoots, checkTablesPar_eq]

section Sound

variable {K : ℕ} {α : Type} (correct : α → Equiv.Perm (Fin K) → Prop)
  [∀ g σ, Decidable (correct g σ)] [Fintype α] [Nonempty α]

theorem verifyRootsPar_sound (hK : 2 ≤ K) {base : ℕ} {baseVal : St → Option ℕ}
    {canon : St → St} {T : Tables} {vals : List (ℕ × ℕ)}
    (hcanon : ∀ a : St, a.size = K * K → (canon a).size = K * K ∧
      ∃ π : Equiv.Perm (Fin K), toNet K (canon a) = relabel π (toNet K a))
    (hinv : ∀ (π : Equiv.Perm (Fin K)) r d, hDP correct r (relabel π d) = hDP correct r d)
    (hbase : ∀ a : St, a.size = K * K → ∀ v, baseVal a = some v → v = hDP correct base (toNet K a))
    (h : verifyRootsPar K base baseVal canon T vals = true) :
    ∀ nv ∈ vals, hDP correct nv.1 (fun _ _ => 0) = nv.2 :=
  verifyRoots_sound correct hK hcanon hinv hbase (by rwa [← verifyRootsPar_eq])

end Sound

/-! ## Above-index tables -/

/-- Flat indices `i*K+j` of the pairs with `i` above `j` in `σ`. -/
def aboveList {K : ℕ} (σ : Equiv.Perm (Fin K)) : List ℕ :=
  (List.finRange K).flatMap (fun i => (List.finRange K).filterMap
    (fun j => if σ i < σ j then some (i.val * K + j.val) else none))

/-- Grouped by top player: `groupsW K [y]` = above-index arrays of the orders with `y` on top. -/
def groupsW (K : ℕ) : Array (List (Array ℕ)) :=
  Array.ofFn (fun y : Fin K =>
    ((permList K).filter (fun σ => decide (((σ y : Fin K) : ℕ) = 0))).map (fun σ => (aboveList σ).toArray))

lemma foldl_add_eq {β : Type} (f : β → ℕ) :
    ∀ (l : List β) (acc : ℕ), l.foldl (fun acc x => acc + f x) acc = acc + (l.map f).sum := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x l ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

lemma sum_map_flatMap {β γ : Type} (l : List β) (f : β → List γ) (g : γ → ℕ) :
    ((l.flatMap f).map g).sum = (l.map (fun b => ((f b).map g).sum)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ih]

lemma sum_map_filterMap {β γ : Type} (l : List β) (h : β → Option γ) (g : γ → ℕ) :
    ((l.filterMap h).map g).sum = (l.map (fun b => match h b with | some c => g c | none => 0)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases hx : h x with
    | none => simp [List.filterMap_cons, hx, ih]
    | some c => simp [List.filterMap_cons, hx, ih]

lemma sum_map_filter {β : Type} (l : List β) (p : β → Bool) (g : β → ℕ) :
    ((l.filter p).map g).sum = (l.map (fun b => if p b then g b else 0)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases hx : p x <;> simp [List.filter_cons, hx, ih]

lemma pos_get {K : ℕ} {a : St} (ha : a.size = K * K) (i j : Fin K) :
    (a.map Int.toNat)[i.val * K + j.val]! = (toNet K a i j).toNat := by
  have hlt : i.val * K + j.val < (a.map Int.toNat).size := by simp [ha, idx_lt i j]
  rw [getElem!_pos (a.map Int.toNat) _ hlt, Array.getElem_map]
  have := getElem?_idx ha i j
  rw [Array.getElem?_eq_getElem (by simpa using hlt)] at this
  simp only [Option.some.injEq] at this
  rw [this]

lemma aboveSum_eq {K : ℕ} {a : St} (ha : a.size = K * K) (σ : Equiv.Perm (Fin K)) :
    (aboveList σ).toArray.foldl (fun s idx => s + (a.map Int.toNat)[idx]!) 0 = agree σ (toNet K a) := by
  rw [List.foldl_toArray, foldl_add_eq, zero_add, aboveList, sum_map_flatMap, agree,
    Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left (fun i _ => ?_)
  rw [sum_map_filterMap, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left (fun j _ => ?_)
  simp only [Better]
  by_cases h : σ i < σ j
  · simp only [h, if_true]; exact pos_get ha i j
  · simp only [h, if_false]

lemma zsumFast_eq {K : ℕ} {a : St} (ha : a.size = K * K) (y : Fin K) :
    zsumFast ((groupsW K)[y.val]!) (a.map Int.toNat)
      = ∑ σ : Equiv.Perm (Fin K), if WinnerCorrect y σ then 2 ^ agree σ (toNet K a) else 0 := by
  rw [groupsW, ofFn_get!, zsumFast, foldl_add_eq, zero_add, List.map_map, sum_map_filter,
    sum_perm_eq_list]
  congr 1
  refine List.map_congr_left (fun σ _ => ?_)
  simp only [Function.comp_apply, aboveSum_eq ha, WinnerCorrect]
  exact if_congr (by simp) rfl rfl

lemma phiFast_spec (K : ℕ) (hK : 2 ≤ K) : ∀ a : St, a.size = K * K → ∀ v,
    phiFast K (groupsW K) a = some v →
    haveI : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    v = hDP (α := Fin K) WinnerCorrect 1 (toNet K a) := by
  intro a ha v h
  simp only [phiFast] at h
  split_ifs at h with hs
  simp only [Option.some.injEq] at h
  rw [← h, hDP_W_one hK _ (antisym_of_antisymA hs)]
  simp only [phiOf, phiW, listMax_eq_sup, toFinset_pairsNeList]
  refine Finset.sup_congr rfl (fun x _ => ?_)
  rw [ofFn_get!, ofFn_get!, zsumFast_eq ha, zsumFast_eq ha]
  rfl

/-- Above-index arrays of all orders. -/
def aboveTable (K : ℕ) : List (Array ℕ) := (permList K).map (fun σ => (aboveList σ).toArray)

lemma leafRFast_spec (K : ℕ) : ∀ a : St, a.size = K * K → ∀ v, leafRFast (aboveTable K) a = some v →
    v = hDP (α := Equiv.Perm (Fin K)) RankCorrect 0 (toNet K a) := by
  intro a ha v h
  simp only [leafRFast, Option.some.injEq] at h
  rw [← h]
  show 2 ^ maxExp (aboveTable K) (a.map Int.toNat) = hLeaf RankCorrect (toNet K a)
  have hl : hLeaf (α := Equiv.Perm (Fin K)) RankCorrect (toNet K a)
      = univ.sup' univ_nonempty (fun τ : Equiv.Perm (Fin K) => 2 ^ agree τ (toNet K a)) := by
    simp only [hLeaf]
    refine Finset.sup'_congr _ rfl (fun τ _ => ?_)
    rw [Finset.sum_eq_single τ]
    · rw [if_pos (show RankCorrect τ τ from rfl)]
    · intro b _ hb; exact if_neg (show ¬ RankCorrect τ b from Ne.symm hb)
    · simp
  rw [hl, maxExp, aboveTable, listMax_map, listMax_eq_sup, toFinset_permList,
    ← Finset.sup'_eq_sup univ_nonempty]
  rw [Finset.apply_sup'_eq_sup'_comp univ_nonempty (fun t => 2 ^ t)
    (fun x y => (show Monotone (fun t : ℕ => 2 ^ t) from fun a b h => Nat.pow_le_pow_right (by norm_num) h).map_max)]
  refine Finset.sup'_congr _ rfl (fun τ _ => ?_)
  simp only [Function.comp_apply, aboveSum_eq ha]

end NoisyTournament.Impl
