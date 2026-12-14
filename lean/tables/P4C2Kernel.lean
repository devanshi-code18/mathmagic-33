import P4CKernel

/-!
# Colour-refined canonical relabelling with twin classes (untrusted heuristic; agent P4)

`heurC`: colour refinement to a fixed point (`refineSig`/`colorsOf`), players sorted by colour;
a colour class whose members are pairwise twins (no game between them, identical results
against everyone else) is fully symmetric, so its internal order does not change the relabelled
state and it is not enumerated; the least packed key is taken over the orderings of the other
classes when there are at most `cap` of them. Only `canonSafe` is trusted (any output is checked
to be a permutation), so soundness never depends on this heuristic.
-/

namespace NoisyTournament.Impl

/-- Colour refinement until stable (at most `K` rounds). -/
def refineAll (K : Nat) (a : St) : Array Nat := Id.run do
  let mut col := colorsOf (refineSig K a (Array.replicate K 0))
  for _ in [0:K] do
    let c2 := colorsOf (refineSig K a col)
    if c2 == col then break
    col := c2
  return col

/-- Players `i ≠ j` are twins: no game between them, identical results against all others. -/
def twins (K : Nat) (a : St) (i j : Nat) : Bool :=
  a[i * K + j]! == 0 && (List.range K).all (fun k => k == i || k == j || a[i * K + k]! == a[j * K + k]!)

/-- A class of pairwise twins. -/
def symClass (K : Nat) (a : St) (g : List Nat) : Bool :=
  g.all (fun i => g.all (fun j => i == j || twins K a i j))

/-- Candidate orderings: symmetric classes keep one order. -/
def candOrdersC : List (List Nat × Bool) → List (List Nat)
  | [] => [[]]
  | (g, s) :: gs =>
    (if s then [g] else permsL g).flatMap (fun p => (candOrdersC gs).map (fun rest => p ++ rest))

/-- Colour-refined canonical ordering heuristic. -/
def heurC (K b cap : Nat) (a : St) : Array Nat :=
  let col := refineAll K a
  let order := (List.range K).mergeSort (fun i j => col[i]! ≤ col[j]!)
  let groups := (groupRuns col order).map (fun g => (g, symClass K a g))
  let count := groups.foldl (fun acc g => if g.2 then acc else acc * factorial g.1.length) 1
  if count == 1 || count > cap then order.toArray
  else
    let m := 2 ^ b
    let off : Int := 2 ^ (b - 1)
    match candOrdersC groups with
    | [] => order.toArray
    | c :: cs =>
      let c0 := c.toArray
      (cs.foldl (fun (best : Array Nat × Nat) c =>
        let f := c.toArray
        let k := packIdx m off (relIdx K f) a
        if k < best.2 then (f, k) else best) (c0, packIdx m off (relIdx K c0) a)).1

/-- Canonicalisation by `heurC` (checked relabelling). -/
def canonC (K b cap : Nat) (a : St) : St := canonSafe K (heurC K b cap) a

/-- Packed key of `canonC` (forward pass). -/
def canonKeyC (K b cap : Nat) (a : St) : Nat := packSt K b (canonC K b cap a)

/-! ## Individualisation-refinement -/

/-- Colour refinement of a given colouring until stable (at most `K` rounds). -/
def refineFrom (K : Nat) (a : St) (col0 : Array Nat) : Array Nat := Id.run do
  let mut col := colorsOf (refineSig K a col0)
  for _ in [0:K] do
    let c2 := colorsOf (refineSig K a col)
    if c2 == col then break
    col := c2
  return col

/-- Give player `v` its own colour just below its class. -/
def individualize (col : Array Nat) (v : Nat) : Array Nat :=
  (Array.range col.size).map (fun p => 2 * col[p]! + (if p == v then 0 else 1))

/-- Search: refine; if a non-symmetric class of size > 1 remains, branch on its members. Returns
the best (ordering, key) and the remaining leaf budget. -/
def irGo (K : Nat) (a : St) (m : Nat) (off : Int) :
    Nat → Array Nat → Nat → (Array Nat × Nat) × Nat
  | 0, col, bud =>
    let order := ((List.range K).mergeSort (fun i j => col[i]! ≤ col[j]!)).toArray
    ((order, packIdx m off (relIdx K order) a), bud)
  | fuel + 1, col0, bud =>
    let col := refineFrom K a col0
    let orderL := (List.range K).mergeSort (fun i j => col[i]! ≤ col[j]!)
    let order := orderL.toArray
    let leaf := ((order, packIdx m off (relIdx K order) a), bud - 1)
    if bud ≤ 1 then leaf else
    match (groupRuns col orderL).find? (fun g => 1 < g.length && !symClass K a g) with
    | none => leaf
    | some [] => leaf
    | some (v0 :: vs) =>
      let first := irGo K a m off fuel (individualize col v0) bud
      vs.foldl (fun (acc : (Array Nat × Nat) × Nat) v =>
        if acc.2 ≤ 1 then acc else
        let r := irGo K a m off fuel (individualize col v) acc.2
        (if r.1.2 < acc.1.2 then r.1 else acc.1, r.2)) first

/-- Individualisation-refinement canonical ordering (leaf budget `bud`). -/
def heurIR (K b bud : Nat) (a : St) : Array Nat :=
  (irGo K a (2 ^ b) (2 ^ (b - 1)) K (Array.replicate K 0) bud).1.1

/-- Canonicalisation by `heurIR` (checked relabelling). -/
def canonIR (K b bud : Nat) (a : St) : St := canonSafe K (heurIR K b bud) a

/-- Packed key of `canonIR` (forward pass). -/
def canonKeyIR (K b bud : Nat) (a : St) : Nat := packSt K b (canonIR K b bud a)

end NoisyTournament.Impl
