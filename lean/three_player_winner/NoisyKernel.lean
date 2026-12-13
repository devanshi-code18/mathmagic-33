import Std.Data.HashMap

/-!
# Executable kernel (core Lean + Std only, compiled to native code)

All run-time code of the table verification: state operations, the checker, leaf evaluators,
the canonical relabelling heuristic, and the (untrusted) builder. Proofs about these
definitions live in `NoisyTournaments.Checker` and `NoisyTournaments.Compute`.
-/

namespace NoisyTournament.Impl

/-- Implementation state: row-major `K × K` net-result matrix. -/
abbrev St := Array Int

/-- One hash table per number of remaining games. -/
abbrev Tables := Array (Std.HashMap St Nat)

/-- Entry `(i, j)` of a state (0 out of range). -/
@[inline] def ent (K : Nat) (a : St) (i j : Nat) : Int := (a[i * K + j]?).getD 0

/-- Record a win of `i` over `j`. -/
def addNetA (K : Nat) (a : St) (i j : Fin K) : St :=
  (a.modify (i.val * K + j.val) (· + 1)).modify (j.val * K + i.val) (· - 1)

/-- Relabel by an index array `f` (new player `i` is old player `f[i]`). -/
def relabelA (K : Nat) (f : Array Nat) (a : St) : St :=
  Array.ofFn (n := K * K) fun idx => ent K a f[idx.val / K]! f[idx.val % K]!

/-- Run-time check that `f` is a permutation of `0..K-1`. -/
def isPermArr (K : Nat) (f : Array Nat) : Bool :=
  (List.range K).all (fun i => decide (f[i]! < K)) &&
    (List.range K).all (fun i => (List.range K).all (fun j => i == j || f[i]! != f[j]!))

/-- Safe canonicalisation: apply the heuristic relabelling only if it is a permutation. -/
def canonSafe (K : Nat) (heur : St → Array Nat) (a : St) : St :=
  let f := heur a
  if isPermArr K f then relabelA K f a else a

/-- `max` of `f` over a list (0 for the empty list). -/
def listMax {β : Type} (l : List β) (f : β → Nat) : Nat := l.foldr (fun x acc => max (f x) acc) 0

/-- All pairs `(i, j)` with `i < j`. -/
def pairsLTList (K : Nat) : List (Fin K × Fin K) :=
  (List.finRange K).flatMap (fun i => (List.finRange K).filterMap
    (fun j => if i < j then some (i, j) else none))

/-- Gain factor: 2 if the win of `i` over `j` reduces `|d i j|`, else 1. -/
def gainA (K : Nat) (a : St) (i j : Fin K) : Nat := if ent K a i.val j.val < 0 then 2 else 1

/-- Value of game `x` at state `a` from the next-level table. -/
def pairTerm (K : Nat) (canon : St → St) (T : Std.HashMap St Nat) (a : St) (x : Fin K × Fin K) :
    Option Nat := do
  let v1 ← T[canon (addNetA K a x.1 x.2)]?
  let v2 ← T[canon (addNetA K a x.2 x.1)]?
  pure (gainA K a x.1 x.2 * v1 + gainA K a x.2 x.1 * v2)

def maxStep : Option Nat → Option Nat → Option Nat
  | some t, some m => some (max t m)
  | _, _ => none

/-- Max over the pair list; `none` if a child is missing. -/
def maxPairs (K : Nat) (canon : St → St) (pl : List (Fin K × Fin K)) (T : Std.HashMap St Nat)
    (a : St) : Option Nat :=
  pl.foldr (fun x acc => maxStep (pairTerm K canon T a x) acc) (some 0)

/-- Check one table entry. -/
def entryOK (K base : Nat) (baseVal : St → Option Nat) (canon : St → St) (pl : List (Fin K × Fin K))
    (T : Tables) (r : Nat) (key : St) (v : Nat) : Bool :=
  key.size == K * K &&
    (if r = base then baseVal key == some v
     else if base < r then
       (match T[r - 1]? with
        | some Tm => maxPairs K canon pl Tm key == some v
        | none => false)
     else false)

/-- Check every entry of every table. -/
def checkTables (K base : Nat) (baseVal : St → Option Nat) (canon : St → St) (pl : List (Fin K × Fin K))
    (T : Tables) : Bool :=
  (List.range T.size).all (fun r =>
    (T[r]?.getD {}).toList.all (fun kv => entryOK K base baseVal canon pl T r kv.1 kv.2))

/-- Zero state. -/
def zeroSt (K : Nat) : St := Array.replicate (K * K) 0

/-- Full verification of a list of root values `(N, v)`. -/
def verifyRoots (K base : Nat) (baseVal : St → Option Nat) (canon : St → St) (T : Tables)
    (vals : List (Nat × Nat)) : Bool :=
  checkTables K base baseVal canon (pairsLTList K) T &&
    vals.all (fun nv => (T[nv.1]?.getD {})[canon (zeroSt K)]? == some nv.2)

/-! ## Leaf evaluators -/

/-- `Σ_{i < n} f i`. -/
def sumUpTo (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => sumUpTo n f + f n

/-- `agree` in implementation terms (`r` = rank array). -/
def agreeA (K : Nat) (r : Array Nat) (a : St) : Nat :=
  sumUpTo K (fun i => sumUpTo K (fun j => if r[i]! < r[j]! then (ent K a i j).toNat else 0))

/-- Ranking leaf value: `max_σ 2^{agree σ d}`. -/
def leafR (K : Nat) (tbl : List (Array Nat)) (a : St) : Nat := listMax tbl (fun r => 2 ^ agreeA K r a)

/-- `Z_x = Σ_{σ : x on top} 2^{agree σ d}`. -/
def zsumA (K : Nat) (tbl : List (Array Nat)) (a : St) (x : Fin K) : Nat :=
  (tbl.map (fun r => if r[x.val]! = 0 then 2 ^ agreeA K r a else 0)).sum

/-- All ordered pairs `(i, j)` with `i ≠ j`. -/
def pairsNeList (K : Nat) : List (Fin K × Fin K) :=
  (List.finRange K).flatMap (fun i => (List.finRange K).filterMap
    (fun j => if i ≠ j then some (i, j) else none))

/-- Run-time antisymmetry check. -/
def antisymA (K : Nat) (a : St) : Bool :=
  (List.finRange K).all (fun i => (List.finRange K).all (fun j => ent K a j.val i.val == - ent K a i.val j.val))

/-- Last-game value from the winner masses: `max_{y ≠ y'} 2 Z_y + max(Z_y, 2 Z_y')`. -/
def phiOf (K : Nat) (Z : Fin K → Nat) : Nat :=
  listMax (pairsNeList K) (fun x => 2 * Z x.1 + max (Z x.1) (2 * Z x.2))

/-- Winner value with one game left (last-game lemma), for antisymmetric states. -/
def phiA (K : Nat) (tbl : List (Array Nat)) (a : St) : Option Nat :=
  if antisymA K a then
    let Z := Array.ofFn (fun y : Fin K => zsumA K tbl a y)
    some (phiOf K (fun y => Z[y.val]!))
  else none

/-- Winner leaf value: `max_x Z_x`. -/
def leafW (K : Nat) (tbl : List (Array Nat)) (a : St) : Nat :=
  listMax (List.finRange K) (zsumA K tbl a)

/-! ## Untrusted canonical relabelling heuristic -/

def lexLt : List Int → List Int → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x < y then true else if y < x then false else lexLt xs ys

def lexLe (x y : List Int) : Bool := !(lexLt y x)

def colorsOf (sig : Array (List Int)) : Array Nat :=
  let sorted := (sig.toList.mergeSort (fun x y => lexLe x y)).eraseDups
  sig.map (fun s => sorted.idxOf s)

def insertAll (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)

def permsL : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (permsL xs).flatMap (fun p => insertAll x p)

def candOrders : List (List Nat) → List (List Nat)
  | [] => [[]]
  | g :: gs => (permsL g).flatMap (fun p => (candOrders gs).map (fun rest => p ++ rest))

def groupRuns (col : Array Nat) : List Nat → List (List Nat)
  | [] => []
  | x :: xs =>
    match groupRuns col xs with
    | [] => [[x]]
    | (g :: gs) => if col[x]! == col[g.headD 0]! then (x :: g) :: gs else [x] :: g :: gs

def arrLt (a b : St) : Bool := lexLt a.toList b.toList

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

def refineSig (K : Nat) (a : St) (col : Array Nat) : Array (List Int) :=
  (Array.range K).map fun i =>
    (Int.ofNat col[i]!) :: ((((List.range K).filter (· ≠ i)).map
      (fun j => ent K a i j * 64 + Int.ofNat col[j]!)).mergeSort (fun x y => x ≤ y))

/-- Heuristic canonical relabelling: colour refinement, then lexicographic minimum over the
orderings consistent with the colour classes when there are at most 720 of them. -/
def heur (K : Nat) (a : St) : Array Nat :=
  let col0 := colorsOf (refineSig K a (Array.replicate K 0))
  let col1 := colorsOf (refineSig K a col0)
  let col2 := colorsOf (refineSig K a col1)
  let order := (List.range K).mergeSort (fun i j => col2[i]! ≤ col2[j]!)
  let groups := groupRuns col2 order
  let count := groups.foldl (fun acc g => acc * factorial g.length) 1
  if count == 1 then order.toArray
  else if count ≤ 720 then
    match candOrders groups with
    | [] => order.toArray
    | c :: cs =>
      let best := cs.foldl (fun (b : List Nat × St) c =>
        let rc := relabelA K c.toArray a
        if arrLt rc b.2 then (c, rc) else b) (c, relabelA K c.toArray a)
      best.1.toArray
  else order.toArray

/-- The canonicalisation used by builder and checker. -/
def canonFn (K : Nat) : St → St := canonSafe K (heur K)

/-! ## Untrusted memoised builder -/

partial def buildRec (K base : Nat) (baseVal : St → Option Nat) (canon : St → St)
    (pl : List (Fin K × Fin K)) (a : St) (r : Nat) : StateM Tables Nat := do
  let key := canon a
  match ((← get)[r]?.getD {})[key]? with
  | some v => return v
  | none =>
    let v ← if r ≤ base then pure ((baseVal key).getD 0) else do
      let mut best := 0
      for x in pl do
        let v1 ← buildRec K base baseVal canon pl (addNetA K key x.1 x.2) (r - 1)
        let v2 ← buildRec K base baseVal canon pl (addNetA K key x.2 x.1) (r - 1)
        let t := gainA K key x.1 x.2 * v1 + gainA K key x.2 x.1 * v2
        if t > best then best := t
      pure best
    modify fun T => T.modify r (fun m => m.insert key v)
    return v

/-- Build tables for the roots `(zero state, N)` for all `N ∈ Ns`. -/
def buildTables (K base : Nat) (baseVal : St → Option Nat) (Ns : List Nat) : Tables :=
  let pl := pairsLTList K
  let Nmax := Ns.foldr max 0
  let init : Tables := Array.replicate (Nmax + 1) {}
  let act : StateM Tables Unit := Ns.forM (fun N => do
    let _ ← buildRec K base baseVal (canonFn K) pl (zeroSt K) N
    pure ())
  (act.run init).2

/-- Root values read from the tables. -/
def rootVals (K : Nat) (T : Tables) (Ns : List Nat) : List (Nat × Nat) :=
  Ns.map (fun N => (N, ((T[N]?.getD {})[canonFn K (zeroSt K)]?).getD 0))

def tableSizes (T : Tables) : List Nat := T.toList.map (·.size)


/-! ## Fast winner masses: above-index lists grouped by top player -/

/-- `Σ_{σ in group} 2^{Σ_{idx ∈ above(σ)} pos[idx]}`. -/
def zsumFast (grp : List (Array Nat)) (pos : Array Nat) : Nat :=
  grp.foldl (fun acc ab => acc + 2 ^ (ab.foldl (fun s idx => s + pos[idx]!) 0)) 0

/-- Winner value with one game left from grouped above-index tables. -/
def phiFast (K : Nat) (groups : Array (List (Array Nat))) (a : St) : Option Nat :=
  if antisymA K a then
    let pos := a.map Int.toNat
    let Z := Array.ofFn (fun y : Fin K => zsumFast (groups[y.val]!) pos)
    some (phiOf K (fun y => Z[y.val]!))
  else none

/-! ## Parallel evaluation helpers (`Task.spawn`/`Task.get` are definitionally pure) -/

def chunksAux {α : Type} (n : Nat) : Nat → List α → List (List α)
  | 0, l => [l]
  | fuel + 1, l => if l.isEmpty then [] else l.take n :: chunksAux n fuel (l.drop n)

def chunksOf {α : Type} (n : Nat) (l : List α) : List (List α) := chunksAux n l.length l

/-- `l.all p`, evaluated on chunks in parallel. -/
def allPar {α : Type} (n : Nat) (l : List α) (p : α → Bool) : Bool :=
  ((chunksOf n l).map (fun c => Task.spawn (fun _ => c.all p))).all (fun t => t.get)

/-- Parallel version of `checkTables`. -/
def checkTablesPar (K base : Nat) (baseVal : St → Option Nat) (canon : St → St)
    (pl : List (Fin K × Fin K)) (T : Tables) : Bool :=
  (List.range T.size).all (fun r =>
    allPar 2048 (T[r]?.getD {}).toList (fun kv => entryOK K base baseVal canon pl T r kv.1 kv.2))

/-- Parallel version of `verifyRoots`. -/
def verifyRootsPar (K base : Nat) (baseVal : St → Option Nat) (canon : St → St) (T : Tables)
    (vals : List (Nat × Nat)) : Bool :=
  checkTablesPar K base baseVal canon (pairsLTList K) T &&
    vals.all (fun nv => (T[nv.1]?.getD {})[canon (zeroSt K)]? == some nv.2)

/-! ## Untrusted parallel level-synchronous builder -/

def parMap {α β : Type} (n : Nat) (l : List α) (f : α → β) : List β :=
  let ts := (chunksOf n l).map (fun c => Task.spawn (fun _ => c.map f))
  ts.flatMap (fun t => t.get)

/-- Canonical children of a state. -/
def childrenOf (K : Nat) (canon : St → St) (pl : List (Fin K × Fin K)) (a : St) : List St :=
  pl.flatMap (fun x => [canon (addNetA K a x.1 x.2), canon (addNetA K a x.2 x.1)])

/-- Value of a state from the next-level table (0 if a child is missing). -/
def valueFrom (K : Nat) (canon : St → St) (pl : List (Fin K × Fin K)) (Tm : Std.HashMap St Nat)
    (a : St) : Nat :=
  pl.foldl (fun best x =>
    let v1 := (Tm[canon (addNetA K a x.1 x.2)]?).getD 0
    let v2 := (Tm[canon (addNetA K a x.2 x.1)]?).getD 0
    max best (gainA K a x.1 x.2 * v1 + gainA K a x.2 x.1 * v2)) 0

def buildTablesPar (K base : Nat) (baseVal : St → Option Nat) (Ns : List Nat) : Tables := Id.run do
  let canon := canonFn K
  let pl := pairsLTList K
  let Nmax := Ns.foldr max 0
  let root := canon (zeroSt K)
  -- forward: level sets
  let mut levels : Array (Std.HashSet St) := Array.replicate (Nmax + 1) {}
  for N in Ns do
    levels := levels.modify N (fun s => s.insert root)
  let mut r := Nmax
  while r > base do
    let cur := (levels[r]?.getD {}).toList
    let mut nxt := levels[r - 1]?.getD {}
    -- batches of 32768 states, children deduplicated per chunk, merged per batch
    for batch in chunksOf 32768 cur do
      let sets := parMap 128 batch (childrenOf K canon pl)
      for ks in sets do
        for c in ks do
          nxt := nxt.insert c
    levels := levels.set! (r - 1) nxt
    r := r - 1
  -- backward: values
  let mut T : Tables := Array.replicate (Nmax + 1) {}
  let baseList := (levels[base]?.getD {}).toList
  let bvals := parMap 512 baseList (fun k => (k, (baseVal k).getD 0))
  let mut m : Std.HashMap St Nat := {}
  for (k, v) in bvals do
    m := m.insert k v
  T := T.set! base m
  let mut rr := base + 1
  while rr ≤ Nmax do
    let prev := T[rr - 1]?.getD {}
    let cur := (levels[rr]?.getD {}).toList
    let vals := parMap 256 cur (fun k => (k, valueFrom K canon pl prev k))
    let mut mm : Std.HashMap St Nat := {}
    for (k, v) in vals do
      mm := mm.insert k v
    T := T.set! rr mm
    rr := rr + 1
  return T

/-! ## Fast ranking leaf -/

/-- `max_σ Σ_{idx ∈ above(σ)} pos[idx]`. -/
def maxExp (tbl : List (Array Nat)) (pos : Array Nat) : Nat :=
  listMax tbl (fun ab => ab.foldl (fun s idx => s + pos[idx]!) 0)

/-- Ranking leaf value `max_σ 2^{agree σ d}` from above-index tables. -/
def leafRFast (tbl : List (Array Nat)) (a : St) : Option Nat :=
  some (2 ^ maxExp tbl (a.map Int.toNat))

/-! ## Ranking value with one game left (ranking last-game lemma) -/

/-- `(T2, max)` of a list: `T2` = max over pairs of distinct positions of the sum. -/
def top2 : List Nat → Nat × Nat
  | [] => (0, 0)
  | x :: l =>
    let r := top2 l
    (if l.isEmpty then 0 else max r.1 (x + r.2), max x r.2)

/-- Ranking value with one game left: `max(3 m1, 2 T2)` over the order weights. -/
def phiRFast (K : Nat) (tbl : List (Array Nat)) (a : St) : Option Nat :=
  if antisymA K a then
    let pos := a.map Int.toNat
    let r := top2 (tbl.map (fun ab => 2 ^ (ab.foldl (fun s idx => s + pos[idx]!) 0)))
    some (max (3 * r.2) (2 * r.1))
  else none

end NoisyTournament.Impl
