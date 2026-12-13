import NoisyKernelP1

/-!
# Executable kernel for agent P1: upset-count profiles (core Lean + Std only, native code)

Entries are `(v, f)`: `v[e]` = max over strategies of the number of paths with at most `e`
upsets (`e < E`), `f` = "some single strategy attains `v[e]` for every `e < E`" (claimed; the
checker verifies a witness game whose children are flagged). Proofs: `NoisyTournaments.P1.VChecker`.
-/

namespace NoisyTournament.ImplP1V

open NoisyTournament.Impl NoisyTournament.ImplP1

abbrev VVal := List Nat × Bool

abbrev VTables := Array (Std.HashMap St VVal)

/-- Component `e` (0 out of range). -/
@[inline] def vat (l : List Nat) (e : Nat) : Nat := l.getD e 0

/-- Shift by `c` upsets. -/
@[inline] def vsh (c : Nat) (l : List Nat) (e : Nat) : Nat := if c ≤ e then vat l (e - c) else 0

/-- 1 if a win of `i` over `j` reduces `|a i j|`. -/
@[inline] def cncA (K : Nat) (a : St) (i j : Fin K) : Nat := if ent K a i.val j.val < 0 then 1 else 0

/-- Profile of game `x` from the children's profiles. -/
def vterm (E K : Nat) (a : St) (x : Fin K × Fin K) (v1 v2 : List Nat) : List Nat :=
  (List.range E).map (fun e => vsh (cncA K a x.1 x.2) v1 e + vsh (cncA K a x.2 x.1) v2 e)

/-- Profiles (and child flags) of all games in `pl`; `none` if a child is missing. -/
def vterms (E K : Nat) (canon : St → St) (T : Std.HashMap St VVal) (a : St) :
    List (Fin K × Fin K) → Option (List (List Nat × Bool))
  | [] => some []
  | x :: pl => do
    let c1 ← T[canon (addNetA K a x.1 x.2)]?
    let c2 ← T[canon (addNetA K a x.2 x.1)]?
    let rest ← vterms E K canon T a pl
    pure ((vterm E K a x c1.1 c2.1, c1.2 && c2.2) :: rest)

/-- Componentwise max of the profiles. -/
def vmaxOf (E : Nat) (ts : List (List Nat × Bool)) : List Nat :=
  (List.range E).map (fun e => listMax ts (fun tm => vat tm.1 e))

/-- Leaf profile: `[min_τ dis τ ≤ e]`, from the not-above index arrays of all orders. -/
def vleaf (E : Nat) (tbl : List (Array Nat)) (a : St) : List Nat :=
  let pos := a.map Int.toNat
  let ds := tbl.map (fun nb => idxSum nb pos)
  (List.range E).map (fun e => listMax ds (fun dv => if dv ≤ e then 1 else 0))

def ventryOK (E K : Nat) (tbl : List (Array Nat)) (canon : St → St) (pl : List (Fin K × Fin K))
    (T : VTables) (r : Nat) (key : St) (v : VVal) : Bool :=
  key.size == K * K &&
    (if r = 0 then v.1 == vleaf E tbl key
     else match T[r - 1]? with
       | some Tm =>
         match vterms E K canon Tm key pl with
         | some ts =>
           let vm := vmaxOf E ts
           v.1 == vm && (!v.2 || ts.any (fun tm => tm.2 && tm.1 == vm))
         | none => false
       | none => false)

def vcheckTables (E K : Nat) (tbl : List (Array Nat)) (canon : St → St) (pl : List (Fin K × Fin K))
    (T : VTables) : Bool :=
  (List.range T.size).all (fun r =>
    allPar 2048 (T[r]?.getD {}).toList (fun kv => ventryOK E K tbl canon pl T r kv.1 kv.2))

/-- Check the tables, then that every listed root `(r, state)` is flagged. -/
def vverifySD (E K : Nat) (tbl : List (Array Nat)) (canon : St → St) (T : VTables)
    (roots : List (Nat × St)) : Bool :=
  vcheckTables E K tbl canon (pairsLTList K) T &&
    roots.all (fun rs => match (T[rs.1]?.getD {})[canon rs.2]? with
      | some v => v.2
      | none => false)

/-- Profile comparison: `u ≤ w` below `M`, strictly somewhere below `M`. -/
def vdom (M : Nat) (u w : List Nat) : Bool :=
  (List.range M).all (fun e => vat u e ≤ vat w e) && (List.range M).any (fun e => vat u e < vat w e)

/-- Forced first game at state `s0` with `r + 1` games left: every game `x ∉ S` is strictly
dominated (below `M`) by some game `y ∈ S` whose children are flagged. -/
def vforced (E K : Nat) (tbl : List (Array Nat)) (canon : St → St) (T : VTables) (s0 : St)
    (r M : Nat) (S : List (Fin K × Fin K)) : Bool :=
  vcheckTables E K tbl canon (pairsLTList K) T && s0.size == K * K && M ≤ E &&
    (match T[r]? with
     | some Tm =>
       match vterms E K canon Tm s0 (pairsLTList K) with
       | some ts =>
         let xs := (pairsLTList K).zip ts
         xs.all (fun xt => S.contains xt.1 ||
           xs.any (fun yt => S.contains yt.1 && yt.2.2 && vdom M xt.2.1 yt.2.1))
       | none => false
     | none => false)

/-! ## Untrusted parallel builder -/

def vvalueFrom (E K : Nat) (canon : St → St) (pl : List (Fin K × Fin K))
    (Tm : Std.HashMap St VVal) (a : St) : VVal :=
  let ts := pl.map (fun x =>
    let c1 := (Tm[canon (addNetA K a x.1 x.2)]?).getD ([], false)
    let c2 := (Tm[canon (addNetA K a x.2 x.1)]?).getD ([], false)
    (vterm E K a x c1.1 c2.1, c1.2 && c2.2))
  let vm := vmaxOf E ts
  (vm, ts.any (fun tm => tm.2 && tm.1 == vm))

def vbuild (E K : Nat) (tbl : List (Array Nat)) (roots : List (Nat × St)) : VTables := Id.run do
  let canon := canonFn K
  let pl := pairsLTList K
  let Nmax := roots.foldr (fun x m => max x.1 m) 0
  let mut levels : Array (Std.HashSet St) := Array.replicate (Nmax + 1) {}
  for (r, s) in roots do
    levels := levels.modify r (fun st => st.insert (canon s))
  let mut r := Nmax
  while r > 0 do
    let cur := (levels[r]?.getD {}).toList
    let mut nxt := levels[r - 1]?.getD {}
    for batch in chunksOf 32768 cur do
      let sets := parMap 128 batch (childrenOf K canon pl)
      for ks in sets do
        for c in ks do
          nxt := nxt.insert c
    levels := levels.set! (r - 1) nxt
    r := r - 1
  let mut T : VTables := Array.replicate (Nmax + 1) {}
  let baseList := (levels[0]?.getD {}).toList
  let bvals := parMap 512 baseList (fun k => (k, (vleaf E tbl k, true)))
  let mut m : Std.HashMap St VVal := {}
  for (k, v) in bvals do
    m := m.insert k v
  T := T.set! 0 m
  let mut rr := 1
  while rr ≤ Nmax do
    let prev := T[rr - 1]?.getD {}
    let cur := (levels[rr]?.getD {}).toList
    let vals := parMap 256 cur (fun k => (k, vvalueFrom E K canon pl prev k))
    let mut mm : Std.HashMap St VVal := {}
    for (k, v) in vals do
      mm := mm.insert k v
    T := T.set! rr mm
    rr := rr + 1
  return T

/-- Root entry (for exploration). -/
def vrootVal (K : Nat) (T : VTables) (r : Nat) (s : St) : VVal :=
  ((T[r]?.getD {})[canonFn K s]?).getD ([], false)

/-- Per-game profiles at a state (for exploration). -/
def vtermsAt (E K : Nat) (T : VTables) (s0 : St) (r : Nat) : List ((Nat × Nat) × (List Nat × Bool)) :=
  match T[r]? with
  | some Tm => match vterms E K (canonFn K) Tm s0 (pairsLTList K) with
    | some ts => ((pairsLTList K).map (fun x => (x.1.val, x.2.val))).zip ts
    | none => []
  | none => []

end NoisyTournament.ImplP1V
