import MM33LC.Optima
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.OfFn

namespace MM33LC

namespace Tree
variable {k : ℕ} {α : Type}

/-- All leaf labels, with multiplicities. -/
def labels : Tree k α → List α
  | .leaf x => [x]
  | .ask _ y z => y.labels ++ z.labels

theorem truthfulOutput_mem_labels (t : Tree k α) (s : Order k) :
    t.truthfulOutput s ∈ t.labels := by
  induction t with
  | leaf => simp [truthfulOutput, eval, labels]
  | ask q y z hy hz =>
    cases h : q.answer s
    · apply List.mem_append_right
      change (z.eval (truthful s)).2 ∈ z.labels at hz
      simp [truthfulOutput, eval, truthful, h]
      exact hz
    · apply List.mem_append_left
      change (y.eval (truthful s)).2 ∈ y.labels at hy
      simp [truthfulOutput, eval, truthful, h]
      exact hy

theorem labels_length_le (t : Tree k α) : t.labels.length ≤ 2 ^ t.height := by
  induction t with
  | leaf => simp [labels, height]
  | ask q y z hy hz =>
    rw [labels, List.length_append, height, pow_succ]
    have dy : 2 ^ y.height ≤ 2 ^ (max y.height z.height) := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
    have dz : 2 ^ z.height ≤ 2 ^ (max y.height z.height) := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    omega
end Tree

/-- The information bound: a tree of noiseless depth `d` has at most `2^d` distinguishable orders. -/
theorem sorting_information_bound (k : ℕ) : k.factorial ≤ 2 ^ S k := by
  obtain ⟨t, ht, hs⟩ := S_attained k
  have hsub : Finset.univ ⊆ t.labels.toFinset := by
    intro σ _
    rw [List.mem_toFinset, ← hs σ]
    exact t.truthfulOutput_mem_labels σ
  have hc : Fintype.card (Order k) ≤ t.labels.toFinset.card := Finset.card_le_card hsub
  rw [Fintype.card_perm, Fintype.card_fin] at hc
  exact hc.trans ((List.toFinset_card_le _).trans
    (t.labels_length_le.trans (Nat.pow_le_pow_right (by decide) ht)))

/-- If a depth `d` has fewer binary leaves than orders, then `d < S k`. -/
theorem depth_lt_S_of_factorial (k d : ℕ) (h : 2 ^ d < k.factorial) : d < S k := by
  by_contra! hS
  have hb := sorting_information_bound k
  have hm : 2 ^ S k ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hS
  omega

namespace SortCert

variable {k : ℕ}

/-- An order is encoded by the ranks of player labels 0, 1, ..., k-1. -/
def rankCode (s : Order k) : List ℕ := List.ofFn fun p : Fin k => (s.symm p).val

def allRanks (k : ℕ) : List (List ℕ) := (List.range k).permutations'

private theorem rankCode_injective : Function.Injective (@rankCode k) := by
  intro s u h
  have hh : s.symm = u.symm := by
    apply Equiv.ext
    intro p
    apply Fin.ext
    have hp := congrArg (fun r : List ℕ => r[p.val]?) h
    simpa [rankCode, p.isLt] using hp
  exact congrArg Equiv.symm hh

private theorem rankCode_mem (s : Order k) : rankCode s ∈ allRanks k := by
  rw [allRanks, List.mem_permutations']
  apply (List.perm_ext_iff_of_nodup _ (List.nodup_range)).mpr
  · intro a
    simp only [rankCode, List.mem_ofFn, List.mem_range]
    constructor
    · rintro ⟨p, rfl⟩
      exact (s.symm p).isLt
    · intro h
      exact ⟨s ⟨a,h⟩, by simp⟩
  · rw [rankCode, List.nodup_ofFn]
    exact fun a b h => s.symm.injective (Fin.ext h)

/-- Comparison of the same players but against an executable rank vector. -/
def value (q : Query k) (r : List ℕ) : Bool :=
  decide (r.getD q.val.1.val k < r.getD q.val.2.val k)

private theorem value_rankCode (q : Query k) (s : Order k) : value q (rankCode s) = q.answer s := by
  unfold value rankCode Query.answer
  have ha := q.val.1.isLt
  have hb := q.val.2.isLt
  simp [List.getD, Fin.lt_def, ha, hb, -Fin.val_fin_lt]

/-- Check that each explicit terminal branch receives at most one rank vector. -/
def checkTree : Tree k Unit → List (List ℕ) → Bool
  | .leaf _, cs => decide (cs.length ≤ 1)
  | .ask q y z, cs =>
    checkTree y (cs.filter (value q)) && checkTree z (cs.filter fun r => !(value q r))

/-- Fill tree leaves with their unique feasible order (arbitrary when unreachable). -/
noncomputable def fill : Tree k Unit → List (List ℕ) → SortTree k
  | .leaf _, cs => .leaf (pickOrder fun s => rankCode s ∈ cs)
  | .ask q y z, cs =>
    .ask q (fill y (cs.filter (value q))) (fill z (cs.filter fun r => !(value q r)))

private theorem fill_height (t : Tree k Unit) (cs : List (List ℕ)) : (fill t cs).height = t.height := by
  induction t generalizing cs <;> simp [fill, Tree.height, *]

private theorem single_eq {β : Type} {xs : List β} (h : xs.length ≤ 1) {a b : β}
    (ha : a ∈ xs) (hb : b ∈ xs) : a = b := by
  cases xs with
  | nil => simp at ha
  | cons x xs =>
    cases xs with
    | nil => simpa using (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm
    | cons y ys => simp at h

/-- Soundness of the sorting-tree checker on any supplied list of rank vectors. -/
theorem checkTree_sound {t : Tree k Unit} {cs : List (List ℕ)} (hc : checkTree t cs = true)
    {s : Order k} (hs : rankCode s ∈ cs) : (fill t cs).truthfulOutput s = s := by
  induction t generalizing cs with
  | leaf _ =>
    have hu := pickOrder_mem (c := fun u => rankCode u ∈ cs) ⟨s, hs⟩
    exact rankCode_injective (single_eq (of_decide_eq_true hc) hu hs)
  | ask q y z hy hz =>
    have hh : checkTree y (cs.filter (value q)) = true ∧
        checkTree z (cs.filter fun r => !(value q r)) = true := by
      simpa only [checkTree, Bool.and_eq_true] using hc
    unfold fill Tree.truthfulOutput Tree.eval
    cases h : q.answer s
    · have hmem : rankCode s ∈ cs.filter fun r => !(value q r) := by simp [hs, value_rankCode, h]
      simp only [Tree.truthful, h, Bool.false_eq_true, ite_false]
      exact hz hh.2 hmem
    · have hmem : rankCode s ∈ cs.filter (value q) := by simp [hs, value_rankCode, h]
      simp only [Tree.truthful, h, ite_true]
      exact hy hh.1 hmem

/-- A preorder byte encodes a leaf as 33 or a question as `34 + lo*k + hi`.
    A question is rejected unless it names two distinct in-range players. -/
def decode (k : ℕ) (data : ByteArray) : ℕ → ℕ → Option (Tree k Unit × ℕ)
  | fuel, i => do
    let b ← data[i]?
    if b.toNat = 33 then return (.leaf (), i+1)
    else match fuel with
      | 0 => none
      | d+1 =>
        let x := b.toNat - 34
        let a := x / k
        let b' := x % k
        if h : 34 ≤ b.toNat ∧ a < b' ∧ b' < k then do
          let q : Query k := ⟨(⟨a, h.2.1.trans h.2.2⟩, ⟨b', h.2.2⟩), h.2.1⟩
          let (y,j) ← decode k data d (i+1)
          let (z,n) ← decode k data d j
          return (.ask q y z, n)
        else none

/-- Check the parse, depth, and separation of every order. -/
def check (k d : ℕ) (data : ByteArray) : Bool :=
  match decode k data d 0 with
  | none => false
  | some (t, n) => (n == data.size) && decide (t.height ≤ d) && checkTree t (allRanks k)

/-- A successful certificate provides an explicit tree of depth at most `d`. -/
theorem sound {k d : ℕ} {data : ByteArray} (h : check k d data = true) : S k ≤ d := by
  cases hd : decode k data d 0 with
  | none => simp [check, hd] at h
  | some res =>
    obtain ⟨t, n⟩ := res
    simp only [check, hd, Bool.and_eq_true, decide_eq_true_eq] at h
    apply S_le (t := fill t (allRanks k))
    · rw [fill_height]
      exact h.1.2
    · intro s
      exact checkTree_sound h.2 (rankCode_mem s)

end SortCert
end MM33LC
