import MM33LC.Policy
import MM33LC.SharedSmallSort

namespace MM33LC

namespace Query
variable {k : ℕ}

/-- A comparison by position in the current estimated order, queried by player label. -/
def relative (π : Order k) {i j : Fin k} (h : i < j) : Query k :=
  mkPair (π i) (π j) (fun e => (ne_of_lt h) (π.injective e))

theorem relative_agrees (π σ : Order k) {i j : Fin k} (h : i < j) :
    (relative π h).answer σ = (relative π h).answer π ↔ σ.symm (π i) < σ.symm (π j) := by
  by_cases hp : π i < π j
  · simp [relative, mkPair, answer, hp, h]
  · have hj := not_lt_of_gt h
    have hne : σ.symm (π i) ≠ σ.symm (π j) :=
      fun e => (ne_of_lt h) (π.injective (σ.symm.injective e))
    have hrev : σ.symm (π j) < σ.symm (π i) ↔ ¬ σ.symm (π i) < σ.symm (π j) :=
      ⟨not_lt_of_gt, fun hn => lt_of_le_of_ne (le_of_not_gt hn) hne.symm⟩
    by_cases hs : σ.symm (π i) < σ.symm (π j) <;>
      simp [relative, mkPair, answer, hp, hj, hrev, hs]

end Query

namespace Three

private def left (π : Order 3) : Query 3 := Query.relative π (i := 0) (j := 1) (by decide)
private def right (π : Order 3) : Query 3 := Query.relative π (i := 1) (j := 2) (by decide)

private def swapL (π : Order 3) : Order 3 := (Equiv.swap (0 : Fin 3) 1).trans π
private def swapR (π : Order 3) : Order 3 := (Equiv.swap (1 : Fin 3) 2).trans π

private theorem swapL_0 (π : Order 3) : swapL π 0 = π 1 := by simp [swapL]
private theorem swapL_1 (π : Order 3) : swapL π 1 = π 0 := by simp [swapL]
private theorem swapL_2 (π : Order 3) : swapL π 2 = π 2 := by
  simp only [swapL, Equiv.trans_apply]; congr 1
private theorem swapR_0 (π : Order 3) : swapR π 0 = π 0 := by
  simp only [swapR, Equiv.trans_apply]; congr 1
private theorem swapR_1 (π : Order 3) : swapR π 1 = π 2 := by simp [swapR]
private theorem swapR_2 (π : Order 3) : swapR π 2 = π 1 := by simp [swapR]

structure State where
  order : Order 3
  x : ℕ -- margin from positions 0 to 1
  y : ℕ -- margin from positions 1 to 2
  z : ℕ -- margin from positions 0 to 2
  l : ℕ -- number of lies against the currently best order

private def initial : State := ⟨Equiv.refl _, 0, 0, 0, 0⟩

private def query (s : State) : Query 3 :=
  if s.x ≤ s.y then left s.order else right s.order

private def move (s : State) (confirms : Bool) : State :=
  if s.x ≤ s.y then
    if confirms then { s with x := s.x + 1 }
    else if s.x = 0 then ⟨swapL s.order, 1, s.z, s.y, s.l⟩
    else { s with x := s.x - 1, l := s.l + 1 }
  else
    if confirms then { s with y := s.y + 1 }
    else if s.y = 0 then ⟨swapR s.order, s.z, 1, s.x, s.l⟩
    else { s with y := s.y - 1, l := s.l + 1 }

private def next (s : State) (b : Bool) : State :=
  move s (b == (query s).answer s.order)

private def fee (σ π : Order 3) (i j : Fin 3) : ℕ :=
  if σ.symm (π i) < σ.symm (π j) then 0 else 1

private theorem fee_reverse (σ π : Order 3) {i j : Fin 3} (h : i ≠ j) :
    fee σ π j i = 1 - fee σ π i j := by
  have he : σ.symm (π i) ≠ σ.symm (π j) := fun he => h (π.injective (σ.symm.injective he))
  rcases lt_or_gt_of_ne he with hh | hh
  · have hn := not_lt_of_gt hh
    simp [fee, hh, hn]
  · have hn := not_lt_of_gt hh
    simp [fee, hh, hn]

private theorem lie_fee (π σ : Order 3) {i j : Fin 3} (h : i < j) (b : Bool) :
    let q := Query.relative π h
    (if b = q.answer σ then 0 else 1) =
      if b == q.answer π then fee σ π i j else 1 - fee σ π i j := by
  let q := Query.relative π h
  change (if b = q.answer σ then 0 else 1) =
    (if b == q.answer π then fee σ π i j else 1 - fee σ π i j)
  have he : q.answer σ = q.answer π ↔ σ.symm (π i) < σ.symm (π j) := Query.relative_agrees π σ h
  by_cases hc : σ.symm (π i) < σ.symm (π j)
  · have hq := he.mpr hc
    rw [hq]
    by_cases hb : b = q.answer π <;> simp [hb, fee, hc]
  · have hn := mt he.mp hc
    cases hb : b <;> cases hp : q.answer π <;> cases hs : q.answer σ <;>
      simp [hp, hs, fee, hc] at hn ⊢

private def score (s : State) (u : Order 3) : ℕ :=
  s.l + fee u s.order 0 1 * s.x + fee u s.order 1 2 * s.y + fee u s.order 0 2 * s.z

private theorem swapL_fees (σ π : Order 3) :
    fee σ (swapL π) 0 1 = 1 - fee σ π 0 1 ∧
    fee σ (swapL π) 1 2 = fee σ π 0 2 ∧ fee σ (swapL π) 0 2 = fee σ π 1 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [fee, swapL_0, swapL_1] using fee_reverse σ π (i := 0) (j := 1) (by decide)
  · simp [fee, swapL_1, swapL_2]
  · simp [fee, swapL_0, swapL_2]

private theorem swapR_fees (σ π : Order 3) :
    fee σ (swapR π) 1 2 = 1 - fee σ π 1 2 ∧
    fee σ (swapR π) 0 1 = fee σ π 0 2 ∧ fee σ (swapR π) 0 2 = fee σ π 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [fee, swapR_1, swapR_2] using fee_reverse σ π (i := 1) (j := 2) (by decide)
  · simp [fee, swapR_0, swapR_1]
  · simp [fee, swapR_0, swapR_2]

private theorem move_score_left (s : State) (hx : s.x ≤ s.y) (u : Order 3) (b : Bool) :
    score (move s b) u = score s u + (if b then fee u s.order 0 1 else 1 - fee u s.order 0 1) := by
  obtain ⟨π,x,y,z,l⟩ := s
  change x ≤ y at hx
  cases b
  · by_cases hz : x = 0
    · obtain ⟨h₁,h₂,h₃⟩ := swapL_fees u π
      simp [move, score, hz, h₁, h₂, h₃]
      omega
    · by_cases hc : u.symm (π (0 : Fin 3)) < u.symm (π (1 : Fin 3))
      <;> simp [move, score, hx, hz, fee, hc] <;> omega
  · simp [move, score, hx, Nat.mul_add]
    omega

private theorem move_score_right (s : State) (hx : ¬s.x ≤ s.y) (u : Order 3) (b : Bool) :
    score (move s b) u = score s u + (if b then fee u s.order 1 2 else 1 - fee u s.order 1 2) := by
  obtain ⟨π,x,y,z,l⟩ := s
  change ¬x ≤ y at hx
  cases b
  · by_cases hz : y = 0
    · obtain ⟨h₁,h₂,h₃⟩ := swapR_fees u π
      have hpos : x ≠ 0 := by omega
      simp [move, score, hz, hpos, h₁, h₂, h₃]
      omega
    · by_cases hc : u.symm (π (1 : Fin 3)) < u.symm (π (2 : Fin 3))
      <;> simp [move, score, hx, hz, fee, hc] <;> omega
  · simp [move, score, hx, Nat.mul_add]
    omega

private theorem update_score (s : State) (b : Bool) (u : Order 3) :
    score (next s b) u = score s u + (if b = (query s).answer u then 0 else 1) := by
  by_cases hx : s.x ≤ s.y
  · simp only [next, query, ite_eq_left hx]
    rw [move_score_left _ hx]
    have he := lie_fee s.order u (i := 0) (j := 1) (by decide) b
    rw [show left s.order = Query.relative s.order (i := 0) (j := 1) (by decide) from rfl]
    exact congrArg (score s u + ·) he.symm
  · simp only [next, query, ite_eq_right hx]
    rw [move_score_right _ hx]
    have he := lie_fee s.order u (i := 1) (j := 2) (by decide) b
    rw [show right s.order = Query.relative s.order (i := 1) (j := 2) (by decide) from rfl]
    exact congrArg (score s u + ·) he.symm

private def strategy : ScoredPolicy 3 State := ⟨query, next, State.order, score, update_score⟩

private def time (s : State) : ℕ := s.x + s.y + s.z + 2*s.l

/-- Integer potential for the two adjacent margins and the long edge. -/
private def potential (s : State) : ℤ :=
  3 * ((max s.x s.y : ℕ) + (s.z : ℤ)) - (min s.x s.y : ℕ) - 4 +
    (if s.x = s.y then 2 else 0) + (if s.z = 0 then 2 else 0)

private theorem time_step (s : State) (b : Bool) : time (move s b) = time s + 1 := by
  obtain ⟨π,x,y,z,l⟩ := s
  by_cases hxy : x ≤ y <;> cases b <;> simp [move, time, hxy] <;> (try split) <;> (try simp) <;> omega

private theorem potential_step (s : State) (b : Bool) : potential (move s b) ≤ potential s + 1 := by
  obtain ⟨π,x,y,z,l⟩ := s
  by_cases hxy : x ≤ y <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> cases b <;>
    simp [move, potential, hxy, hx, hy, max_def, min_def] <;> omega

private theorem state_invariant (n : ℕ) (a : Oracle 3) :
    let s := strategy.final n initial a
    time s = n ∧ potential s ≤ n := by
  let P := fun (t : ℕ) (s : State) => time s = t ∧ potential s ≤ t
  have hstep : ∀ t s b, P t s → P (t+1) (strategy.next s b) := by
    intro t s b ⟨ht,hp⟩
    change time (next s b) = t+1 ∧ potential (next s b) ≤ (t+1 : ℕ)
    have h₁ := time_step s (b == (query s).answer s.order)
    have h₂ := potential_step s (b == (query s).answer s.order)
    change time (next s b) = time s + 1 at h₁
    change potential (next s b) ≤ potential s + 1 at h₂
    constructor <;> omega
  have hinit : P 0 initial := by decide
  simpa [P] using strategy.final_invariant P hstep n 0 initial a hinit

private theorem eq_of_adjacent (σ π : Order 3)
    (hx : σ.symm (π (0 : Fin 3)) < σ.symm (π (1 : Fin 3)))
    (hy : σ.symm (π (1 : Fin 3)) < σ.symm (π (2 : Fin 3))) : σ = π := by
  have h0 := (σ.symm (π (0 : Fin 3))).isLt
  have h1 := (σ.symm (π (1 : Fin 3))).isLt
  have h2 := (σ.symm (π (2 : Fin 3))).isLt
  change (σ.symm (π 0)).val < (σ.symm (π 1)).val at hx
  change (σ.symm (π 1)).val < (σ.symm (π 2)).val at hy
  have h (i : Fin 3) : σ.symm (π i) = i := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl
    · apply Fin.ext
      change (σ.symm (π 0)).val = 0
      omega
    · apply Fin.ext
      change (σ.symm (π 1)).val = 1
      omega
    · apply Fin.ext
      change (σ.symm (π 2)).val = 2
      omega
  apply Equiv.ext
  intro i
  simpa using (congrArg σ (h i)).symm

private theorem score_lower (s : State) (u : Order 3) (h : u ≠ s.order) :
    s.l + min s.x s.y ≤ score s u := by
  by_cases hx : u.symm (s.order (0 : Fin 3)) < u.symm (s.order (1 : Fin 3))
  · have hy : ¬u.symm (s.order (1 : Fin 3)) < u.symm (s.order (2 : Fin 3)) :=
      fun hy => h (eq_of_adjacent u s.order hx hy)
    unfold score
    simp [fee, hx, hy]
    omega
  · unfold score
    simp [fee, hx]
    omega

private theorem horizon_bound (s : State) (n : ℕ) (ht : time s = n) (hp : potential s ≤ n) :
    n ≤ 3 * (s.l + min s.x s.y) + 2 := by
  unfold time at ht
  unfold potential at hp
  split at hp <;> split at hp <;> omega

/-- A three-player strategy of horizon `3e+3` guarantees exact ranking against `e` lies. -/
theorem upper (e : ℕ) : N 3 e ≤ 3*e+3 := by
  apply N_le (t := strategy.tree (3*e+3) initial) (strategy.tree_height _ _).le
  apply strategy.guarantee_of_separation
  · intro u
    change score initial u = 0
    simp [initial, score]
  · intro a u h
    let s := strategy.final (3*e+3) initial a
    change u ≠ s.order at h
    change e < score s u
    have hi := state_invariant (3*e+3) a
    change time s = 3*e+3 ∧ potential s ≤ ((3*e+3 : ℕ) : ℤ) at hi
    have htime := horizon_bound s _ hi.1 hi.2
    have hscore := score_lower s u h
    omega

end Three

/-- Exact liar-sorting horizon for three players in the shared model, uniformly in the lie budget. -/
theorem liar_three (e : ℕ) : NoisyTournament.liarNumber 3 e = 3 * e + 3 := by
  have h := Bridge.liar_lower 3 e (by decide)
  rw [shared_S3] at h
  exact Nat.le_antisymm (by rw [Bridge.shared_liarNumber_eq (by decide)]; exact Three.upper e) h

end MM33LC
