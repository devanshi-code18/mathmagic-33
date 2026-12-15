module

public import G17M.Split
public import G17MCore.Shard

/-! Module copy (namespace `...G17`) of `MM33P3/GCert/Shard.lean` for the sharded g(17) certificate. -/

/-!
# Soundness of sharded refutation certificates

* `split_sound_ext`: an entry table `look` (claims and posets of entries `0 … N - 1`) in which
  every index either carries an external fact (`xs`, proved elsewhere) or an entry passing LB's
  per-entry refutation check: then **every** entry's claim holds,
  `¬ canReach (extA K (look i).2) (look i).1`. (LB's `nEnt_sound`, by strong induction on claims.)
* `shard_sound`: a shard (split certificate whose entry 0 is its root `(t, Q)`) proves
  `¬ canReach (extA K Q) t`.
* `gNR_lt_of_top`: the top certificate, whose `X` lines are shard roots, with the shard theorems as
  external facts, proves `g(K) < T`.
-/

@[expose] public section

namespace NoisyTournament.LB.G17

open Finset

/-- The dummy entry carrying only a claim and a poset. -/
def infoEnt (x : ℕ × Array ℕ) : NEnt := ⟨false, x.1, x.2, []⟩

theorem infoEnt_info (x : ℕ × Array ℕ) : (infoEnt x).info = x := rfl

/-- **Entry tables with external facts are sound.** -/
theorem split_sound_ext {K N : ℕ} {look : ℕ → ℕ × Array ℕ} {xs : List (ℕ × ℕ × Array ℕ)}
    (hxs : ∀ x ∈ xs, ¬ canReach (extA K x.2.2) x.2.1)
    (hall : ∀ i < N, (∃ x ∈ xs, x.1 = i ∧ (x.2.1, x.2.2) = look i) ∨
      ∃ e : NEnt, e.info = look i ∧ nEntOKL K look N e = true) :
    ∀ i < N, ¬ canReach (extA K (look i).2) (look i).1 := by
  classical
  let ent : ℕ → NEnt := fun i =>
    if h : ∃ e : NEnt, e.info = look i ∧ nEntOKL K look N e = true then Classical.choose h
    else infoEnt (look i)
  have hent : ∀ i, (ent i).info = look i := by
    intro i
    simp only [ent]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · rfl
  set mt : Array (ℕ × Array ℕ) := Array.ofFn fun i : Fin N => look i with hmt
  set cert : Array NEnt := Array.ofFn fun i : Fin N => ent i with hcert
  have hmap : cert.map NEnt.info = mt := by
    rw [hcert, hmt, Array.map_ofFn]
    congr 1
    funext i
    exact hent i
  have hsize : cert.size = N := by simp [hcert]
  have hget : ∀ j < N, cert.getD j default = ent j := by
    intro j hj
    simp [hcert, Array.getD_eq_getD_getElem?, hj]
  have P : ∀ n, ∀ i < N, (look i).1 = n → ¬ canReach (extA K (look i).2) (look i).1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi hn
      rcases hall i hi with ⟨x, hx, hxi, hxl⟩ | ⟨e, he, hok⟩
      · have := hxs x hx
        rw [← hxl]
        exact this
      · have hex : ∃ e : NEnt, e.info = look i ∧ nEntOKL K look N e = true := ⟨e, he, hok⟩
        have hei : ent i = Classical.choose hex := by simp only [ent]; rw [dif_pos hex]
        have hspec := Classical.choose_spec hex
        have hok' : nEntOK K cert (ent i) = true := by
          rw [← nEntOK'_eq, hmap, hmt, ← nEntOKL_eq, hei]
          exact hspec.2
        have hsound := nEnt_sound hok' (fun j hj hlt => by
          have hj' : j < N := hsize ▸ hj
          rw [hget j hj'] at hlt ⊢
          rw [info_t (hent j), info_t (hent i)] at hlt
          rw [info_t (hent j), info_up (hent j)]
          exact ih _ (hn ▸ hlt) j hj' rfl)
        rw [info_t (hent i), info_up (hent i)] at hsound
        exact hsound
  exact fun i hi => P _ i hi rfl

theorem partOKP_spec {K : ℕ} {look : ℕ → ℕ × Array ℕ} {N : ℕ} {parse : String → Option NEnt}
    {s : String} {off len : ℕ} (h : partOKP K look N parse s off len = true) :
    ∀ k < len, ∃ e : NEnt, e.info = look (off + k) ∧ nEntOKL K look N e = true := by
  intro k hk
  simp only [partOKP, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hk' : k < (partLines s).length := by omega
  have hmem : ((partLines s)[k], k) ∈ (partLines s).zipIdx :=
    List.mem_zipIdx_iff_getElem?.2 (by simp [hk'])
  have hl := hall _ hmem
  simp only [partLineOKP] at hl
  split at hl
  · rename_i e _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    exact ⟨e, hl.1, hl.2⟩
  · exact absurd hl (by simp)

theorem topPartOK_spec {K : ℕ} {look : ℕ → ℕ × Array ℕ} {N : ℕ} {xs : List (ℕ × ℕ × Array ℕ)}
    {s : String} {off len : ℕ} (h : topPartOK K look N xs s off len = true) :
    ∀ k < len, (∃ x ∈ xs, x.1 = off + k ∧ (x.2.1, x.2.2) = look (off + k)) ∨
      ∃ e : NEnt, e.info = look (off + k) ∧ nEntOKL K look N e = true := by
  intro k hk
  simp only [topPartOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hk' : k < (partLines s).length := by omega
  have hmem : ((partLines s)[k], k) ∈ (partLines s).zipIdx :=
    List.mem_zipIdx_iff_getElem?.2 (by simp [hk'])
  have hl := hall _ hmem
  simp only [topLineOK] at hl
  split at hl
  · rename_i x _
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hl
    exact Or.inl ⟨_, hl.2, rfl, hl.1⟩
  · simp only [partLineOKP] at hl
    split at hl
    · rename_i e _
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
      exact Or.inr ⟨e, hl.1, hl.2⟩
    · exact absurd hl (by simp)

/-- **A shard proves its root claim.** -/
theorem shard_sound {K t N : ℕ} {Q : Array ℕ} {look : ℕ → ℕ × Array ℕ}
    {parse : String → Option NEnt} (hhead : shardHeadOK t Q look N = true)
    (ps : List (ℕ × ℕ)) (hchain : chainOK ps 0 N = true)
    (hparts : ∀ p ∈ ps, ∃ s, partOKP K look N parse s p.1 p.2 = true) :
    ¬ canReach (extA K Q) t := by
  simp only [shardHeadOK, Bool.and_eq_true, decide_eq_true_eq] at hhead
  obtain ⟨hN, h0⟩ := hhead
  have := split_sound_ext (K := K) (N := N) (look := look) (xs := []) (by simp) (by
    intro i hi
    right
    obtain ⟨p, hp, h1, h2⟩ := chainOK_cover ps 0 N hchain i (Nat.zero_le _) hi
    obtain ⟨s, hs⟩ := hparts p hp
    obtain ⟨e, he1, he2⟩ := partOKP_spec hs (i - p.1) (by omega)
    exact ⟨e, by rw [he1]; congr 1; omega, he2⟩) 0 hN
  rw [h0] at this
  exact this

/-- **The top certificate with shard roots as external facts proves `g(K) < T`.** -/
theorem gNR_lt_of_top {K T N : ℕ} {look : ℕ → ℕ × Array ℕ} {xs : List (ℕ × ℕ × Array ℕ)}
    (hhead : splitHeadOK K T look N = true) (hxs : ∀ x ∈ xs, ¬ canReach (extA K x.2.2) x.2.1)
    (ps : List (ℕ × ℕ)) (hchain : chainOK ps 0 N = true)
    (hparts : ∀ p ∈ ps, ∃ s, topPartOK K look N xs s p.1 p.2 = true) : gNR K < T := by
  simp only [splitHeadOK, Bool.and_eq_true, decide_eq_true_eq] at hhead
  obtain ⟨⟨hN, hT⟩, hroot⟩ := hhead
  have := split_sound_ext (K := K) (N := N) (look := look) (xs := xs) hxs (by
    intro i hi
    obtain ⟨p, hp, h1, h2⟩ := chainOK_cover ps 0 N hchain i (Nat.zero_le _) hi
    obtain ⟨s, hs⟩ := hparts p hp
    have := topPartOK_spec hs (i - p.1) (by omega)
    rwa [show p.1 + (i - p.1) = i by omega] at this) 0 hN
  rw [extA_root hroot, hT] at this
  by_contra hc
  exact this (canReach_univ_iff.2 (not_lt.1 hc))

end NoisyTournament.LB.G17

end
