import NoisyTournaments.P4.HistVB
import NoisyTournaments.RLastGame
import P4H2Kernel

/-!
# Histogram last-game value: soundness (agent P4)

`phiRHist_eq`: `phiRHist K a = phiRFast K (aboveTable K) a`, hence `phiRHist_spec`. `top2` depends
only on the multiset of its list (`top2_perm`), and the order weights `2^agree σ` and the histogram
list have equal counts (`sum_agree_eq_hsum`).
-/

namespace NoisyTournament.Impl

open Finset NoisyTournament

lemma top2_cons_isEmpty (x : ℕ) (l : List ℕ) :
    top2 (x :: l) = (if l.isEmpty then 0 else max (top2 l).1 (x + (top2 l).2), max x (top2 l).2) := rfl

lemma top2_nil_snd : top2 [] = (0, 0) := rfl

/-- `top2` is invariant under permutation of its list. -/
theorem top2_perm {l1 l2 : List ℕ} (h : l1.Perm l2) : top2 l1 = top2 l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
    rename_i l1 l2 hp
    rw [top2_cons_isEmpty, top2_cons_isEmpty, ih]
    have : l1.isEmpty = l2.isEmpty := by
      cases l1 <;> cases l2 <;> simp_all
    rw [this]
  | swap x y l =>
    rw [top2_cons_isEmpty y (x :: l), top2_cons_isEmpty x (y :: l), top2_cons_isEmpty x l,
      top2_cons_isEmpty y l]
    simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
    by_cases hl : l.isEmpty
    · simp only [hl, if_true]
      rw [show l = [] from List.isEmpty_iff.1 hl]
      simp only [top2_nil_snd]
      ext <;> simp <;> omega
    · simp only [hl, Bool.false_eq_true, if_false]
      ext <;> simp <;> omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma count_eq_sum (l : List ℕ) (v : ℕ) : l.count v = (l.map (fun x => if x = v then 1 else 0)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.count_cons, ih, List.map_cons, List.sum_cons]
    by_cases h : x = v <;> simp [h, add_comm]

lemma count_histList (H : Array ℕ) (v : ℕ) :
    (histList H).count v = hsum H (fun e => if 2 ^ e = v then 1 else 0) := by
  rw [histList, List.count_flatMap, hsum, ← list_range_sum]
  congr 1
  refine List.map_congr_left (fun e _ => ?_)
  simp only [Function.comp_apply, List.count_replicate, beq_iff_eq]
  split_ifs <;> simp

variable {K : ℕ} {a : St}

lemma weights_perm (ha : a.size = K * K) :
    ((permList K).map (fun τ => 2 ^ agree τ (toNet K a))).Perm (histList (histOf K a)) := by
  rw [List.perm_iff_count]
  intro v
  rw [count_histList, ← sum_agree_eq_hsum ha, count_eq_sum, List.map_map, sum_perm_eq_list]
  rfl

/-- The histogram last-game value equals the order-table one. -/
theorem phiRHist_eq (ha : a.size = K * K) : phiRHist K a = phiRFast K (aboveTable K) a := by
  unfold phiRHist phiRFast
  split_ifs with hs
  · have hl : (aboveTable K).map (fun ab => 2 ^ (ab.foldl (fun s idx => s + (a.map Int.toNat)[idx]!) 0))
        = (permList K).map (fun τ => 2 ^ agree τ (toNet K a)) := by
      rw [aboveTable, List.map_map]
      refine List.map_congr_left (fun τ _ => ?_)
      simp only [Function.comp_apply, aboveSum_eq ha]
    simp only [hl, top2_perm (weights_perm ha)]
  · rfl

lemma phiRHist_spec (K : ℕ) (hK : 2 ≤ K) : ∀ a : St, a.size = K * K → ∀ v,
    phiRHist K a = some v → v = hDP (α := Equiv.Perm (Fin K)) RankCorrect 1 (toNet K a) := by
  intro a ha v h
  rw [phiRHist_eq ha] at h
  exact phiRFast_spec K hK a ha v h

end NoisyTournament.Impl
