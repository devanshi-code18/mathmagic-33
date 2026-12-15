module

public import G17M.Check
public import G17MCore.Split

/-! Module copy (namespace `...G17`) of `MM33P3/GCert/Split.lean` for the sharded g(17) certificate. -/

/-!
# Soundness of split negative certificates

`gNR_lt_of_split`: if the head check passes, the `(offset, length)` pairs tile `0 … N - 1`, and
every pair is accepted by `partOK` for some part text, then `g(K) < T`. The lookup function
`look` (here: a compact info table parsed from an untrusted file) is arbitrary: each part checks
that its entries carry exactly the claims and posets that `look` returns, so the entries form a
negative certificate in LB's sense (`checkNeg K T cert = true`, `checkNeg_sound`).
-/

@[expose] public section

namespace NoisyTournament.LB.G17

open Finset

theorem ofFn_getD_lt {N : ℕ} (look : ℕ → ℕ × Array ℕ) {c : ℕ} (hc : c < N) :
    (Array.ofFn fun i : Fin N => look i).getD c default = look c := by
  simp [Array.getD_eq_getD_getElem?, hc]

theorem nItemOKL_eq (K : ℕ) (look : ℕ → ℕ × Array ℕ) (N t : ℕ) (up : Array ℕ) (e : ℕ)
    (it : NItem) :
    nItemOKL K look N t up e it = nItemOK' K (Array.ofFn fun i : Fin N => look i) t up e it := by
  cases it with
  | cnt a b => rfl
  | ref a b d c perm =>
    simp only [nItemOKL, nItemOK', Array.size_ofFn]
    by_cases hc : c < N
    · rw [ofFn_getD_lt look hc]
    · simp [hc]

theorem nEntOKL_eq (K : ℕ) (look : ℕ → ℕ × Array ℕ) (N : ℕ) (en : NEnt) :
    nEntOKL K look N en = nEntOK' K (Array.ofFn fun i : Fin N => look i) en := by
  have : nItemOKL K look N = fun t up e => nItemOK' K (Array.ofFn fun i : Fin N => look i) t up e :=
    funext fun t => funext fun up => funext fun e => funext fun it => nItemOKL_eq K look N t up e it
  simp only [nEntOKL, nEntOK', this]

theorem info_t {e : NEnt} {x : ℕ × Array ℕ} (h : e.info = x) : e.t = x.1 := by
  rw [← h]; rfl

theorem info_up {e : NEnt} {x : ℕ × Array ℕ} (h : e.info = x) : e.up = x.2 := by
  rw [← h]; rfl

/-- Entry-wise form: every index `i < N` has an entry with info `look i` passing the check. -/
theorem split_sound {K T N : ℕ} {look : ℕ → ℕ × Array ℕ} (hhead : splitHeadOK K T look N = true)
    (hall : ∀ i < N, ∃ e : NEnt, e.info = look i ∧ nEntOKL K look N e = true) :
    ¬ canReach (univ : Finset (Equiv.Perm (Fin K))) T := by
  choose f hf using hall
  set mt : Array (ℕ × Array ℕ) := Array.ofFn fun i : Fin N => look i with hmt
  set cert : Array NEnt := Array.ofFn fun i : Fin N => f i i.2 with hcert
  have hmap : cert.map NEnt.info = mt := by
    rw [hcert, hmt, Array.map_ofFn]
    congr 1
    funext i
    exact (hf i i.2).1
  simp only [splitHeadOK, Bool.and_eq_true, decide_eq_true_eq] at hhead
  obtain ⟨⟨hN, hT⟩, hroot⟩ := hhead
  have hc0 : cert.getD 0 default = f 0 hN := by
    simp [hcert, Array.getD_eq_getD_getElem?, hN]
  apply checkNeg_sound (cert := cert)
  unfold checkNeg
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨by simpa [hcert] using hN, ?_⟩, ?_⟩, ?_⟩
  · rw [hc0, info_t (hf 0 hN).1, hT]
  · rw [hc0, info_up (hf 0 hN).1]; exact hroot
  · rw [Array.all_eq_true]
    intro i hi
    have hi' : i < N := by simpa [hcert] using hi
    have : cert[i] = f i hi' := by simp [hcert]
    rw [this, ← nEntOK'_eq, hmap, hmt, ← nEntOKL_eq]
    exact (hf i hi').2

/-- The `(offset, length)` pairs of a passing chain cover `o … N - 1`. -/
theorem chainOK_cover : ∀ (ps : List (ℕ × ℕ)) (o N : ℕ), chainOK ps o N = true →
    ∀ i, o ≤ i → i < N → ∃ p ∈ ps, p.1 ≤ i ∧ i < p.1 + p.2
  | [], o, N, h, i, hoi, hiN => by
      simp only [chainOK, beq_iff_eq] at h
      omega
  | p :: ps, o, N, h, i, hoi, hiN => by
      simp only [chainOK, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hp, hrest⟩ := h
      by_cases hlt : i < o + p.2
      · exact ⟨p, List.mem_cons_self .., by omega, by omega⟩
      · obtain ⟨q, hq, h1, h2⟩ := chainOK_cover ps (o + p.2) N hrest i (by omega) hiN
        exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩

/-- What a passing part gives: entries for the global indices `off … off + len - 1`. -/
theorem partOK_spec {K : ℕ} {look : ℕ → ℕ × Array ℕ} {N : ℕ} {s : String} {off len : ℕ}
    (h : partOK K look N s off len = true) :
    ∀ k < len, ∃ e : NEnt, e.info = look (off + k) ∧ nEntOKL K look N e = true := by
  intro k hk
  simp only [partOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hk' : k < (partLines s).length := by omega
  have hmem : ((partLines s)[k], k) ∈ (partLines s).zipIdx :=
    List.mem_zipIdx_iff_getElem?.2 (by simp [hk'])
  have hl := hall _ hmem
  simp only [partLineOK] at hl
  split at hl
  · rename_i e _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    exact ⟨e, hl.1, hl.2⟩
  · exact absurd hl (by simp)

/-- **Split negative certificates are sound.** -/
theorem split_parts_sound {K T N : ℕ} {look : ℕ → ℕ × Array ℕ}
    (hhead : splitHeadOK K T look N = true) (ps : List (ℕ × ℕ)) (hchain : chainOK ps 0 N = true)
    (hparts : ∀ p ∈ ps, ∃ s, partOK K look N s p.1 p.2 = true) :
    ¬ canReach (univ : Finset (Equiv.Perm (Fin K))) T := by
  apply split_sound hhead
  intro i hi
  obtain ⟨p, hp, h1, h2⟩ := chainOK_cover ps 0 N hchain i (Nat.zero_le _) hi
  obtain ⟨s, hs⟩ := hparts p hp
  obtain ⟨e, he1, he2⟩ := partOK_spec hs (i - p.1) (by omega)
  exact ⟨e, by rw [he1]; congr 1; omega, he2⟩

theorem gNR_lt_of_split {K T N : ℕ} {look : ℕ → ℕ × Array ℕ}
    (hhead : splitHeadOK K T look N = true) (ps : List (ℕ × ℕ)) (hchain : chainOK ps 0 N = true)
    (hparts : ∀ p ∈ ps, ∃ s, partOK K look N s p.1 p.2 = true) : gNR K < T := by
  by_contra hc
  exact split_parts_sound hhead ps hchain hparts (canReach_univ_iff.2 (not_lt.1 hc))

end NoisyTournament.LB.G17

end
