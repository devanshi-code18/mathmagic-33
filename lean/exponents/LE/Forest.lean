module

public import LE.ForestTilt

@[expose] public section

open scoped BigOperators
noncomputable section

namespace LE.Forest

/-- Each child has at most one incoming edge, carrying its positive margin.
The depth certificate rules out directed cycles. -/
structure State (K : ℕ) where
  edge : Fin K → Option (Fin K × ℕ)
  depth : Fin K → ℕ
  valid : ∀ {v u m}, edge v = some (u,m) → depth u < depth v ∧ 0 < m

variable {K : ℕ}

def init (K : ℕ) : State K := ⟨fun _ => none, fun _ => 0, by simp⟩

def hasRoot (s : State K) (v : Fin K) : Prop := s.edge v = none

lemma exists_root (hK : 0 < K) (s : State K) : ∃ v, s.edge v = none := by
  obtain ⟨v, _, hv⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin K)) s.depth
    ⟨⟨0,hK⟩, Finset.mem_univ _⟩
  cases he : s.edge v with
  | none => exact ⟨v,he⟩
  | some e => exact False.elim ((not_lt_of_ge (hv e.1 (Finset.mem_univ _))) (s.valid he).1)

def root (hK : 0 < K) (s : State K) : Fin K := Classical.choose (exists_root hK s)

private lemma root_is_root (hK : 0 < K) (s : State K) : s.edge (root hK s) = none :=
  Classical.choose_spec (exists_root hK s)

/-- Insert into the losing root, preserving acyclicity by moving the winning root
before every other vertex in the depth certificate. -/
def link (s : State K) (u v : Fin K) (h : u ≠ v)
    (hu : s.edge u = none) : State K where
  edge x := if x=v then some (u,1) else s.edge x
  depth x := if x=u then 0 else s.depth x + 1
  valid := by
    intro x y m hx
    by_cases hv : x = v
    · subst x
      simp [h.symm] at hx ⊢
      rcases hx with ⟨rfl,rfl⟩
      simp
    · have hx' : s.edge x = some (y,m) := by simpa [hv] using hx
      have hnx : x ≠ u := by intro he; subst x; simp [hu] at hx'
      obtain ⟨hd,hm⟩ := s.valid hx'
      by_cases hy : y = u
      · simp [hy, hnx, hm]
      · simp [hy, hnx, hm, hd]

def replayEdge (s : State K) (v u : Fin K) (m : ℕ)
    (h : s.edge v = some (u,m)) (confirm : Bool) : State K where
  edge x := if x=v then (if confirm then some (u,m+1) else
      if m=1 then none else some (u,m-1)) else s.edge x
  depth := s.depth
  valid := by
    intro x y m' hx
    by_cases hv : x=v
    · subst x
      have hh := s.valid h
      cases confirm
      · by_cases hs : m=1
        · simp [hs] at hx
        · simp [hs] at hx
          rcases hx with ⟨rfl,rfl⟩
          exact ⟨hh.1, by omega⟩
      · simp at hx
        rcases hx with ⟨rfl,rfl⟩
        exact ⟨hh.1, by omega⟩
    · exact s.valid (by simpa [hv] using hx)

/-- An admissible action is either a match of distinct roots or a minimum-margin
edge of the connected forest. -/
inductive Move (s : State K) where
  | merge (u v : Fin K) (h : u ≠ v) (hu : s.edge u = none) (hv : s.edge v = none) : Move s
  | play (u v : Fin K) (m : ℕ) (h : s.edge v = some (u,m))
      (hun : ∀ x y, s.edge x = none → s.edge y = none → x=y)
      (hmin : ∀ {x y w}, s.edge x = some (y,w) → m ≤ w) : Move s

def margin (s : State K) (x : Fin K) : ℕ := (s.edge x).elim 0 Prod.snd

lemma exists_move (hK : 2 ≤ K) (s : State K) : Nonempty (Move s) := by
  classical
  by_cases hh : ∃ u v, u ≠ v ∧ s.edge u = none ∧ s.edge v = none
  · obtain ⟨u,v,h,hu,hv⟩ := hh
    exact ⟨.merge u v h hu hv⟩
  have hun x y (hx : s.edge x = none) (hy : s.edge y = none) : x=y := by
    by_contra h
    exact hh ⟨x,y,h,hx,hy⟩
  let active := Finset.univ.filter (fun x => s.edge x ≠ none)
  have hactive : active.Nonempty := by
    by_contra! h
    have he (x : Fin K) : s.edge x = none := by
      have hx : x ∉ active := by simp [h]
      simpa [active] using hx
    have h₀ := hun ⟨0, by omega⟩ ⟨1, by omega⟩ (he _) (he _)
    exact (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val h₀)
  obtain ⟨v,hv,hm⟩ := Finset.exists_min_image active (margin s) hactive
  have hv' : s.edge v ≠ none := by simpa [active] using hv
  cases he : s.edge v with
  | none => contradiction
  | some e =>
      obtain ⟨u,m⟩ := e
      refine ⟨.play u v m he hun ?_⟩
      intro x y w hx
      have h : x ∈ active := by simp [active, hx]
      simpa [margin, he, hx] using hm x h

def move (hK : 2 ≤ K) (s : State K) : Move s := (exists_move hK s).some

def mkPair (u v : Fin K) (h : u ≠ v) : Pair K :=
  if hv : u < v then ⟨(u,v),hv⟩ else ⟨(v,u),lt_of_le_of_ne (le_of_not_gt hv) h.symm⟩

def uWins (u v : Fin K) (o : Bool) : Bool := if u<v then o else !o

def Move.query {s : State K} : Move s → Pair K
  | .merge u v h .. => mkPair u v h
  | .play u v _ h .. => mkPair u v (ne_of_apply_ne s.depth (s.valid h).1.ne)

def Move.next {s : State K} (p : Move s) (o : Bool) : State K :=
  match p with
  | .merge u v h hu hv => if uWins u v o then link s u v h hu else link s v u h.symm hv
  | .play u v m h .. => replayEdge s v u m h (uWins u v o)

/-- Horizon-free policy: at the horizon, report a root. -/
def strategy (hK : 2 ≤ K) : (N : ℕ) → State K → Strategy K N (Fin K)
  | 0, s => .leaf (root (by omega) s)
  | N+1, s =>
    let p := move hK s
    .node p.query (strategy hK N (p.next false)) (strategy hK N (p.next true))

def winner (hK : 2 ≤ K) (N : ℕ) : NoisyTournament.Strategy K (Fin K) N :=
  toShared (strategy hK N (init K))

end LE.Forest
