import NoisyTournaments.RLastGame
import P4CKernel

/-!
# Compact checker: soundness (agent P4)

`verifyRootsC_sound`: if `verifyRootsC K b base baseVal canon par levels vals = true` then every
listed root value is the exact DP value, `hDP N 0 = v`, for ANY key levels `levels` (the forward
pass `buildKeyLevels` is untrusted). Values of a level are computed from the level below by the DP
recursion with run-time-checked lookups (`childValC` re-checks `unpackSt (packSt c) = c` and the
key it finds), so they are correct by construction (`stepC_good`); `0` marks a failure and
proves nothing.
-/

namespace NoisyTournament.Impl

open Finset NoisyTournament

lemma parMap_eq {α β : Type} (n : ℕ) (hn : 0 < n) (l : List α) (f : α → β) :
    parMap n l f = l.map f := by
  have hfl : (chunksOf n l).flatten = l :=
    chunksAux_flatten n hn l.length l (Nat.le_mul_of_pos_right _ hn)
  conv_rhs => rw [← hfl]
  simp only [parMap, List.flatMap_map, List.flatten_eq_flatMap]
  rw [List.map_flatMap]
  rfl

lemma parMapA_eq (n : ℕ) (hn : 0 < n) (arr : Array ℕ) (f : ℕ → ℕ) :
    parMapA n arr f = arr.map f := by
  rw [parMapA, parMap_eq n hn]
  apply Array.ext'
  simp

section Sound

variable {K : ℕ} {α : Type} (correct : α → Equiv.Perm (Fin K) → Prop)
  [∀ g σ, Decidable (correct g σ)] [Fintype α] [Nonempty α]

/-- Every positive entry of level `L` is the exact DP value with `r` games left. -/
def GoodC (b r : ℕ) (L : CLevel) : Prop :=
  ∀ (i k v : ℕ), L.keys[i]? = some k → L.vals[i]? = some v → 0 < v →
    hDP correct r (toNet K (unpackSt K b k)) = v

lemma lookupC_spec (L : CLevel) (k v : ℕ) (h : lookupC L k = v) (hv : 0 < v) :
    ∃ i : ℕ, L.keys[i]? = some k ∧ L.vals[i]? = some v := by
  simp only [lookupC] at h
  split at h
  · rename_i i _
    split at h
    · rename_i k' v' hk hv'
      split_ifs at h with he
      · exact ⟨i, by rw [hk, beq_iff_eq.1 he], by rw [hv', h]⟩
      · omega
    · omega
  · omega

lemma lookup_good {b r : ℕ} {L : CLevel} (hL : GoodC correct b r L) (k v : ℕ)
    (h : lookupC L k = v) (hv : 0 < v) :
    hDP correct r (toNet K (unpackSt K b k)) = v := by
  obtain ⟨i, hk, hv'⟩ := lookupC_spec L k v h hv
  exact hL i k v hk hv' hv

variable {canon : St → St}
  (hcanon : ∀ a : St, a.size = K * K → (canon a).size = K * K ∧
    ∃ π : Equiv.Perm (Fin K), toNet K (canon a) = relabel π (toNet K a))
  (hinv : ∀ (π : Equiv.Perm (Fin K)) r d, hDP correct r (relabel π d) = hDP correct r d)

include hcanon hinv in
lemma childValC_spec {b r : ℕ} {L : CLevel} (hL : GoodC correct b r L) (c : St)
    (hc : c.size = K * K) (v : ℕ) (h : childValC K b canon L c = v) (hv : 0 < v) :
    hDP correct r (toNet K c) = v := by
  simp only [childValC] at h
  split_ifs at h with he
  · have e := lookup_good correct hL _ v h hv
    rw [beq_iff_eq.1 he] at e
    obtain ⟨-, π, hπ⟩ := hcanon c hc
    rw [hπ, hinv] at e
    exact e
  · omega

include hcanon hinv in
lemma pairOptC_spec {b r : ℕ} {L : CLevel} (hL : GoodC correct b r L) (a : St)
    (ha : a.size = K * K) (x : Fin K × Fin K) (hx : x.1 < x.2) (t : ℕ)
    (h : pairOptC K b canon L a x = some t) :
    t = hGain (toNet K a) x.1 x.2 * hDP correct r (addNet (toNet K a) x.1 x.2)
      + hGain (toNet K a) x.2 x.1 * hDP correct r (addNet (toNet K a) x.2 x.1) := by
  simp only [pairOptC] at h
  split_ifs at h with hp
  simp only [Option.some.injEq] at h
  have hs1 : (addNetA K a x.1 x.2).size = K * K := by rw [size_addNetA, ha]
  have hs2 : (addNetA K a x.2 x.1).size = K * K := by rw [size_addNetA, ha]
  have e1 := childValC_spec correct hcanon hinv hL _ hs1 _ rfl hp.1
  have e2 := childValC_spec correct hcanon hinv hL _ hs2 _ rfl hp.2
  rw [toNet_addNetA ha (ne_of_lt hx)] at e1
  rw [toNet_addNetA ha (ne_of_lt hx).symm] at e2
  rw [← h, e1, e2]
  rfl

lemma maxPairsC_eq {b : ℕ} {L : CLevel} {a : St} (g : Fin K × Fin K → ℕ) :
    ∀ (pl : List (Fin K × Fin K)) (m : ℕ),
      (∀ x ∈ pl, ∀ t, pairOptC K b canon L a x = some t → t = g x) →
      maxPairsC K b canon pl L a = some m → m = listMax pl g := by
  intro pl
  induction pl with
  | nil => intro m _ h; simp [maxPairsC] at h; simp [listMax, h]
  | cons x pl ih =>
    intro m hg h
    have hc : maxPairsC K b canon (x :: pl) L a
        = maxStep (pairOptC K b canon L a x) (maxPairsC K b canon pl L a) := rfl
    rw [hc] at h
    cases ht : pairOptC K b canon L a x with
    | none => simp [ht, maxStep] at h
    | some t =>
      cases hm : maxPairsC K b canon pl L a with
      | none => simp [ht, hm, maxStep] at h
      | some m' =>
        simp only [ht, hm, maxStep, Option.some.injEq] at h
        have h1 : t = g x := hg x (by simp) t ht
        have h2 : m' = listMax pl g := ih m' (fun y hy => hg y (by simp [hy])) hm
        simp only [listMax, List.foldr_cons] at h2 ⊢
        rw [← h, h1, h2]

include hcanon hinv in
lemma entryValC_spec (hK : 2 ≤ K) {b r : ℕ} {L : CLevel} (hL : GoodC correct b r L) (k v : ℕ)
    (h : entryValC K b canon (pairsLTList K) L k = v) (hv : 0 < v) :
    hDP correct (r + 1) (toNet K (unpackSt K b k)) = v := by
  simp only [entryValC] at h
  split_ifs at h with hs
  · cases hm : maxPairsC K b canon (pairsLTList K) L (unpackSt K b k) with
    | none => rw [hm] at h; simp at h; omega
    | some m =>
      rw [hm] at h
      simp only [Option.getD_some] at h
      subst h
      rw [hDP_succ_eq_listMax correct hK]
      refine (maxPairsC_eq _ (pairsLTList K) m (fun x hx t ht => ?_) hm).symm
      exact pairOptC_spec correct hcanon hinv hL _ hs x (mem_pairsLTList.1 hx) t ht
  · omega

include hcanon hinv in
lemma stepC_good (hK : 2 ≤ K) {b r par : ℕ} (hpar : 0 < par) {L : CLevel}
    (hL : GoodC correct b r L) (kl : KeyLevel) :
    GoodC correct b (r + 1) (stepC K b canon (pairsLTList K) par L kl) := by
  intro i k v hk hv hpos
  simp only [stepC, parMapA_eq par hpar, Array.getElem?_map] at hk hv
  rw [hk] at hv
  simp only [Option.map_some, Option.some.injEq] at hv
  exact entryValC_spec correct hcanon hinv hK hL k v hv hpos

lemma baseLevelC_good {b base par : ℕ} (hpar : 0 < par) {baseVal : St → Option ℕ}
    (hbase : ∀ a : St, a.size = K * K → ∀ v, baseVal a = some v → v = hDP correct base (toNet K a))
    (kl : KeyLevel) : GoodC correct b base (baseLevelC K b baseVal par kl) := by
  intro i k v hk hv hpos
  simp only [baseLevelC, parMapA_eq par hpar, Array.getElem?_map] at hk hv
  rw [hk] at hv
  simp only [Option.map_some, Option.some.injEq, baseEntryC] at hv
  split_ifs at hv with hs
  · cases hb : baseVal (unpackSt K b k) with
    | none => rw [hb] at hv; simp at hv; omega
    | some w =>
      rw [hb] at hv
      simp only [Option.getD_some] at hv
      subst hv
      exact (hbase _ hs w hb).symm
  · omega

include hcanon hinv in
lemma runUpC_sound (hK : 2 ≤ K) {b par : ℕ} (hpar : 0 < par) (rootKey : ℕ) :
    ∀ (rest : List KeyLevel) (r : ℕ) (L : CLevel) (acc : List (ℕ × ℕ)),
      GoodC correct b r L → ∀ nv ∈ runUpC K b canon (pairsLTList K) par rootKey r L rest acc,
        nv ∈ acc ∨ (0 < nv.2 → hDP correct nv.1 (toNet K (unpackSt K b rootKey)) = nv.2) := by
  intro rest
  induction rest with
  | nil =>
    intro r L acc hL nv hnv
    simp only [runUpC, List.mem_cons] at hnv
    rcases hnv with rfl | h
    · exact Or.inr (fun hv => lookup_good correct hL rootKey _ rfl hv)
    · exact Or.inl h
  | cons kl rest ih =>
    intro r L acc hL nv hnv
    simp only [runUpC] at hnv
    rcases ih (r + 1) _ _ (stepC_good correct hcanon hinv hK hpar hL kl) nv hnv with h | h
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact Or.inr (fun hv => lookup_good correct hL rootKey _ rfl hv)
      · exact Or.inl h
    · exact Or.inr h

include hcanon hinv in
/-- **Soundness of the compact checker.** -/
theorem verifyRootsC_sound (hK : 2 ≤ K) {b base par : ℕ} (hpar : 0 < par)
    {baseVal : St → Option ℕ}
    (hbase : ∀ a : St, a.size = K * K → ∀ v, baseVal a = some v → v = hDP correct base (toNet K a))
    {levels : List KeyLevel} {vals : List (ℕ × ℕ)}
    (h : verifyRootsC K b base baseVal canon par levels vals = true) :
    ∀ nv ∈ vals, hDP correct nv.1 (fun _ _ => 0) = nv.2 := by
  cases levels with
  | nil => simp [verifyRootsC] at h
  | cons kl0 rest =>
    simp only [verifyRootsC, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq, List.contains_iff_mem] at h
    obtain ⟨hroot, hv⟩ := h
    intro nv hnv
    obtain ⟨hpos, hmem⟩ := hv nv hnv
    have hb := baseLevelC_good correct (b := b) hpar hbase kl0
    rcases runUpC_sound correct hcanon hinv hK hpar _ rest base _ [] hb nv hmem with h | h
    · simp at h
    · have e := h hpos
      rw [hroot] at e
      obtain ⟨-, π, hπ⟩ := hcanon (zeroSt K) (by simp [zeroSt])
      rw [hπ, hinv, toNet_zeroSt] at e
      exact e

end Sound

lemma canonMinT_spec (K b : ℕ) (tbl : Array (Array ℕ × Array ℕ)) (a : St) (ha : a.size = K * K) :
    (canonMinT K b tbl a).size = K * K ∧
      ∃ π : Equiv.Perm (Fin K), toNet K (canonMinT K b tbl a) = relabel π (toNet K a) :=
  canonSafe_spec K _ a ha

lemma canonSig_spec (K b cap : ℕ) (a : St) (ha : a.size = K * K) :
    (canonSig K b cap a).size = K * K ∧
      ∃ π : Equiv.Perm (Fin K), toNet K (canonSig K b cap a) = relabel π (toNet K a) :=
  canonSafe_spec K _ a ha

end NoisyTournament.Impl
