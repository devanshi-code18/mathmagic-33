import NoisyKernel

/-!
# Executable kernel for agent P1 (core Lean + Std only, compiled to native code)

Lexicographic two-ratio DP: values are pairs `(V_A, V_B)` of integer values at two win
probabilities `p_A = a_A/(a_A+b_A)`, `p_B = a_B/(a_B+b_B)`, compared lexicographically
(maximise `V_A`, then `V_B`). Proofs live in `NoisyTournaments.P1.*`.
-/

namespace NoisyTournament.ImplP1

open NoisyTournament.Impl

/-- Lexicographic strict order on pairs. -/
@[inline] def lexLt (x y : Nat × Nat) : Bool := x.1 < y.1 || (x.1 == y.1 && x.2 < y.2)

/-- Lexicographic maximum. -/
@[inline] def lmax (x y : Nat × Nat) : Nat × Nat := if lexLt x y then y else x

/-- Lexicographic maximum of `f` over a list (`(0,0)` for the empty list). -/
def lmaxList {β : Type} (l : List β) (f : β → Nat × Nat) : Nat × Nat :=
  l.foldr (fun x acc => lmax (f x) acc) (0, 0)

/-- Lexicographic tables: one hash table per number of remaining games. -/
abbrev LTables := Array (Std.HashMap St (Nat × Nat))

/-- Gain factor `g` if the win of `i` over `j` reduces `|d i j|`, else 1. -/
@[inline] def gainG (g K : Nat) (a : St) (i j : Fin K) : Nat :=
  if ent K a i.val j.val < 0 then g else 1

/-- Value of game `x` from the next-level table. -/
def lpairTerm (K gA gB : Nat) (canon : St → St) (T : Std.HashMap St (Nat × Nat)) (a : St)
    (x : Fin K × Fin K) : Option (Nat × Nat) := do
  let v1 ← T[canon (addNetA K a x.1 x.2)]?
  let v2 ← T[canon (addNetA K a x.2 x.1)]?
  pure (gainG gA K a x.1 x.2 * v1.1 + gainG gA K a x.2 x.1 * v2.1,
        gainG gB K a x.1 x.2 * v1.2 + gainG gB K a x.2 x.1 * v2.2)

def lmaxStep : Option (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat)
  | some t, some m => some (lmax t m)
  | _, _ => none

/-- Lexicographic max over the pair list; `none` if a child is missing. -/
def lmaxPairs (K gA gB : Nat) (canon : St → St) (pl : List (Fin K × Fin K))
    (T : Std.HashMap St (Nat × Nat)) (a : St) : Option (Nat × Nat) :=
  pl.foldr (fun x acc => lmaxStep (lpairTerm K gA gB canon T a x) acc) (some (0, 0))

/-- Check one entry. -/
def lentryOK (K gA gB base : Nat) (baseVal : St → Option (Nat × Nat)) (canon : St → St)
    (pl : List (Fin K × Fin K)) (T : LTables) (r : Nat) (key : St) (v : Nat × Nat) : Bool :=
  key.size == K * K &&
    (if r = base then baseVal key == some v
     else if base < r then
       (match T[r - 1]? with
        | some Tm => lmaxPairs K gA gB canon pl Tm key == some v
        | none => false)
     else false)

def lcheckTables (K gA gB base : Nat) (baseVal : St → Option (Nat × Nat)) (canon : St → St)
    (pl : List (Fin K × Fin K)) (T : LTables) : Bool :=
  (List.range T.size).all (fun r =>
    allPar 2048 (T[r]?.getD {}).toList (fun kv => lentryOK K gA gB base baseVal canon pl T r kv.1 kv.2))

/-- Check the tables and look up the claimed values `(r, state, value)`. -/
def lverify (K gA gB base : Nat) (baseVal : St → Option (Nat × Nat)) (canon : St → St)
    (T : LTables) (vals : List (Nat × St × (Nat × Nat))) : Bool :=
  lcheckTables K gA gB base baseVal canon (pairsLTList K) T &&
    vals.all (fun v => (T[v.1]?.getD {})[canon v.2.1]? == some v.2.2)

/-! ## Leaf evaluator: lexicographic best guess -/

/-- `Σ_{idx ∈ l} pos[idx]`. -/
@[inline] def idxSum (l : Array Nat) (pos : Array Nat) : Nat := l.foldl (fun s idx => s + pos[idx]!) 0

/-- Leaf: lexicographic max over orders `τ` of `(aA^{ag} bA^{dis}, aB^{ag} bB^{dis})`, where
`ag`/`dis` are the sums of the positive net results over the index lists of the order. -/
def lleaf (aA bA aB bB : Nat) (tbl : List (Array Nat × Array Nat)) (a : St) : Option (Nat × Nat) :=
  let pos := a.map Int.toNat
  some (lmaxList tbl (fun ab =>
    let ag := idxSum ab.1 pos
    let dis := idxSum ab.2 pos
    (aA ^ ag * bA ^ dis, aB ^ ag * bB ^ dis)))

/-! ## Untrusted parallel builder (level-synchronous, from arbitrary roots) -/

def lvalueFrom (K gA gB : Nat) (canon : St → St) (pl : List (Fin K × Fin K))
    (Tm : Std.HashMap St (Nat × Nat)) (a : St) : Nat × Nat :=
  pl.foldl (fun best x =>
    let v1 := (Tm[canon (addNetA K a x.1 x.2)]?).getD (0, 0)
    let v2 := (Tm[canon (addNetA K a x.2 x.1)]?).getD (0, 0)
    lmax best (gainG gA K a x.1 x.2 * v1.1 + gainG gA K a x.2 x.1 * v2.1,
               gainG gB K a x.1 x.2 * v1.2 + gainG gB K a x.2 x.1 * v2.2)) (0, 0)

/-- Build lexicographic tables for the roots `(r, state)`. -/
def lbuild (K gA gB base : Nat) (baseVal : St → Option (Nat × Nat)) (roots : List (Nat × St)) :
    LTables := Id.run do
  let canon := canonFn K
  let pl := pairsLTList K
  let Nmax := roots.foldr (fun x m => max x.1 m) 0
  let mut levels : Array (Std.HashSet St) := Array.replicate (Nmax + 1) {}
  for (r, s) in roots do
    levels := levels.modify r (fun st => st.insert (canon s))
  let mut r := Nmax
  while r > base do
    let cur := (levels[r]?.getD {}).toList
    let mut nxt := levels[r - 1]?.getD {}
    for batch in chunksOf 32768 cur do
      let sets := parMap 128 batch (childrenOf K canon pl)
      for ks in sets do
        for c in ks do
          nxt := nxt.insert c
    levels := levels.set! (r - 1) nxt
    r := r - 1
  let mut T : LTables := Array.replicate (Nmax + 1) {}
  let baseList := (levels[base]?.getD {}).toList
  let bvals := parMap 512 baseList (fun k => (k, (baseVal k).getD (0, 0)))
  let mut m : Std.HashMap St (Nat × Nat) := {}
  for (k, v) in bvals do
    m := m.insert k v
  T := T.set! base m
  let mut rr := base + 1
  while rr ≤ Nmax do
    let prev := T[rr - 1]?.getD {}
    let cur := (levels[rr]?.getD {}).toList
    let vals := parMap 256 cur (fun k => (k, lvalueFrom K gA gB canon pl prev k))
    let mut mm : Std.HashMap St (Nat × Nat) := {}
    for (k, v) in vals do
      mm := mm.insert k v
    T := T.set! rr mm
    rr := rr + 1
  return T

/-- Value looked up for a root. -/
def lrootVal (K : Nat) (T : LTables) (r : Nat) (s : St) : Nat × Nat :=
  ((T[r]?.getD {})[canonFn K s]?).getD (0, 0)

/-- State from a list of results `(winner, loser)`. -/
def stOfResults (K : Nat) (l : List (Nat × Nat)) : St :=
  l.foldl (fun a wl => (a.modify (wl.1 * K + wl.2) (· + 1)).modify (wl.2 * K + wl.1) (· - 1))
    (zeroSt K)

end NoisyTournament.ImplP1
