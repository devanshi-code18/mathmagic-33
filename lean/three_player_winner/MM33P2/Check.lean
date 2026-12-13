import MM33P2.Policy

/-!
# P2(e), part 2: a verified checker for the coefficient profiles of a policy strategy

Profiles are count vectors (`vecOf L M`, the counts of `0, …, L-1` in `M`). A table maps
`(r, d)` (games left, net state) to `(choice, vector)`; the policy reads its game (or, at `r = 0`, its
guess) from the table (`polT`, `guessT`). `checkT` re-verifies every entry against the profile recursion
with children looked up in the table; `checkT_sound` (kernel proof): if `checkT T L = true`, every entry
is `vecOf L (prof (polT T) (guessT T) r d)`. The table itself is built by unverified code.
-/

namespace MM33P2

open Finset NoisyTournament MM33K3

/-! ## Count vectors -/

def vecOf (L : ℕ) (M : Multiset ℕ) : List ℕ := (List.range L).map (fun k => M.count k)

def vadd (u v : List ℕ) : List ℕ := List.zipWith (· + ·) u v

/-- shift by one (multiply by `x`), keeping the length -/
def vsh (v : List ℕ) : List ℕ := (0 :: v).take v.length

def vshIf (g : ℕ) (v : List ℕ) : List ℕ := if g = 0 then v else vsh v

lemma length_vecOf (L : ℕ) (M : Multiset ℕ) : (vecOf L M).length = L := by simp [vecOf]

lemma vecOf_add (L : ℕ) (M M' : Multiset ℕ) : vecOf L (M + M') = vadd (vecOf L M) (vecOf L M') := by
  simp only [vecOf, vadd, Multiset.count_add]
  rw [List.zipWith_map]
  simp [List.zipWith_self]

lemma count_map_succ (M : Multiset ℕ) (k : ℕ) :
    (M.map (· + 1)).count k = if k = 0 then 0 else M.count (k - 1) := by
  rcases k with _ | k
  · simp only [ite_true]
    rw [Multiset.count_eq_zero]
    intro h; obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h; omega
  · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    exact Multiset.count_map_eq_count' (· + 1) M (fun a b h => by simpa using h) k

lemma vecOf_shift (L : ℕ) (M : Multiset ℕ) : vecOf L (M.map (· + 1)) = vsh (vecOf L M) := by
  rcases L with _ | n
  · simp [vecOf, vsh]
  · simp only [vsh, length_vecOf]
    simp only [vecOf, List.range_succ_eq_map, List.map_cons, List.map_map, count_map_succ]
    simp only [ite_true, List.take_succ_cons]
    congr 1
    have h1 : (fun k => if k = 0 then 0 else M.count (k - 1)) ∘ Nat.succ = fun k => M.count k := by
      funext k; simp
    have h2 : (M.count 0 :: List.map ((fun k => M.count k) ∘ Nat.succ) (List.range n)) =
        (List.range (n + 1)).map (fun k => M.count k) := by
      rw [List.range_succ_eq_map]; simp
    rw [h1, h2, ← List.map_take, List.take_range, min_eq_left (by omega)]

lemma vecOf_map_add (L : ℕ) (M : Multiset ℕ) (g : ℕ) (hg : g ≤ 1) :
    vecOf L (M.map (· + g)) = vshIf g (vecOf L M) := by
  rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl
  · simp [vshIf]
  · simp only [vshIf, one_ne_zero, ite_false]; exact vecOf_shift L M

lemma gainN_le (d : NS) (i j : Fin 3) : gainN d i j ≤ 1 := by unfold gainN; split_ifs <;> omega

lemma getD_vecOf (L : ℕ) (M : Multiset ℕ) (k : ℕ) (hk : k < L) : (vecOf L M).getD k 0 = M.count k := by
  simp [vecOf, List.getD_eq_getElem?_getD, hk]

/-! ## Leaf vectors -/

lemma filter_winner (g : Fin 3) :
    (univ.filter (fun σ : Ord3 => WinnerCorrect g σ)) = {top1 g, top2 g} := by
  revert g; decide

def leafVec (L : ℕ) (g : Fin 3) (d : NS) : List ℕ :=
  (List.range L).map (fun k =>
    (if k = agrN (top2 g) d then 1 else 0) + (if k = agrN (top1 g) d then 1 else 0))

lemma vecOf_leafMN (L : ℕ) (g : Fin 3) (d : NS) : vecOf L (leafMN g d) = leafVec L g d := by
  have hne : top1 g ∉ ({top2 g} : Finset Ord3) := by
    simp only [Finset.mem_singleton]; exact top12_ne g
  simp only [vecOf, leafVec, leafMN, filter_winner, Finset.insert_val_of_notMem hne,
    Finset.singleton_val, Multiset.map_cons, Multiset.map_singleton]
  congr 1; funext k
  rw [Multiset.count_cons, Multiset.count_singleton]

/-! ## Tables and the checker -/

abbrev Table := Std.HashMap (ℕ × NS) (Fin 3 × List ℕ)

/-- the policy read from the table (game with `r ≥ 1` games left, guess at `r = 0`) -/
def polT (T : Table) (r : ℕ) (d : NS) : Fin 3 :=
  match T[(r, d)]? with
  | some e => e.1
  | none => 0

def guessT (T : Table) (d : NS) : Fin 3 := polT T 0 d

def entryOK (T : Table) (L : ℕ) (r : ℕ) (d : NS) (e : Fin 3 × List ℕ) : Bool :=
  match r with
  | 0 => e.2 == leafVec L e.1 d
  | r + 1 =>
    match T[(r, addN d (gA e.1) (gB e.1))]?, T[(r, addN d (gB e.1) (gA e.1))]? with
    | some a, some b =>
        e.2 == vadd (vshIf (gainN d (gA e.1) (gB e.1)) a.2) (vshIf (gainN d (gB e.1) (gA e.1)) b.2)
    | _, _ => false

def checkT (T : Table) (L : ℕ) : Bool := T.toList.all (fun kv => entryOK T L kv.1.1 kv.1.2 kv.2)

lemma entryOK_of_check {T : Table} {L : ℕ} (h : checkT T L = true) {r : ℕ} {d : NS}
    {e : Fin 3 × List ℕ} (he : T[(r, d)]? = some e) : entryOK T L r d e = true := by
  have hm : ((r, d), e) ∈ T.toList := Std.HashMap.mem_toList_iff_getElem?_eq_some.2 he
  exact List.all_eq_true.1 h _ hm

/-- **Soundness of the profile checker** (kernel proof): every entry of an accepted table is the
count vector of the exponent multiset of the policy strategy read from the table. -/
theorem checkT_sound (T : Table) (L : ℕ) (h : checkT T L = true) :
    ∀ (r : ℕ) (d : NS) (e : Fin 3 × List ℕ), T[(r, d)]? = some e →
      e.2 = vecOf L (prof (polT T) (guessT T) r d) := by
  intro r
  induction r with
  | zero =>
    intro d e he
    have hok := entryOK_of_check h he
    simp only [entryOK, beq_iff_eq] at hok
    have hg : guessT T d = e.1 := by simp [guessT, polT, he]
    simp only [prof, hg, vecOf_leafMN, hok]
  | succ r ih =>
    intro d e he
    have hok := entryOK_of_check h he
    have hp : polT T (r + 1) d = e.1 := by simp [polT, he]
    simp only [entryOK] at hok
    split at hok
    · rename_i a b ha hb
      simp only [beq_iff_eq] at hok
      simp only [prof, hp, vecOf_add, vecOf_map_add L _ _ (gainN_le _ _ _), hok,
        ih _ a ha, ih _ b hb]
    · exact absurd hok (by simp)

end MM33P2
