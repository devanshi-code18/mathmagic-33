import MM33P2.Check

/-!
# P2(e), part 3: building the tables (unverified code)

`buildT N mode`: a lexicographic DP at `x = p/q = 2` (`p = 2/3`) over net states, in dual numbers
(value `F(2)`, scaled slope `2F'(2)`): `mode = 1` keeps, among the value-optimal choices, the one with
the largest slope, `mode = 2` the smallest. The table stores, for every state `(r, d)` with
`|d| + r ≤ N` of the right parity, the chosen game (guess at `r = 0`) and the count vector of the
exponents of the resulting policy strategy. Nothing here is trusted: `checkT` re-verifies every
entry, and optimality / the derivatives are checked separately.
-/

namespace MM33P2

open NoisyTournament MM33K3

def rngZ (k : ℕ) : List ℤ := (List.range (2 * k + 1)).map (fun i => (i : ℤ) - k)

/-- net states with `|a| + |b| + |c| ≤ m` and `a + b + c ≡ m (mod 2)` -/
def statesL (m : ℕ) : List NS :=
  (rngZ m).flatMap fun (a : ℤ) =>
    (rngZ (m - a.natAbs)).flatMap fun (b : ℤ) =>
      ((rngZ (m - a.natAbs - b.natAbs)).filter (fun (c : ℤ) => (a + b + c - (m : ℤ)) % 2 == 0)).map
        fun (c : ℤ) => ((a, b, c) : NS)

/-- lexicographic comparison of `(value, slope)`: `mode = 1` larger slope first, else smaller -/
def better (mode : ℕ) (x y : ℕ × ℤ) : Bool :=
  x.1 > y.1 || (x.1 == y.1 && (if mode == 1 then x.2 > y.2 else x.2 < y.2))

def gainDual (g : ℕ) (x : ℕ × ℤ) : ℕ × ℤ := if g = 0 then x else (2 * x.1, 2 * (x.1 : ℤ) + 2 * x.2)

def addDual (x y : ℕ × ℤ) : ℕ × ℤ := (x.1 + y.1, x.2 + y.2)

def leafDual (g : Fin 3) (d : NS) : ℕ × ℤ :=
  let a1 := agrN (top1 g) d
  let a2 := agrN (top2 g) d
  (2 ^ a1 + 2 ^ a2, (a1 : ℤ) * 2 ^ a1 + (a2 : ℤ) * 2 ^ a2)

def pickBest (mode : ℕ) (c : List (Fin 3 × (ℕ × ℤ))) : Fin 3 × (ℕ × ℤ) :=
  c.foldl (fun acc x => if better mode x.2 acc.2 then x else acc) (c.headD (0, (0, 0)))

abbrev Layer := Std.HashMap NS ((ℕ × ℤ) × (Fin 3 × List ℕ))

def buildLeaf (L mode m : ℕ) : Layer :=
  (statesL m).foldl (fun acc d =>
    let best := pickBest mode [(0, leafDual 0 d), (1, leafDual 1 d), (2, leafDual 2 d)]
    acc.insert d (best.2, (best.1, leafVec L best.1 d))) {}

def nodeCand (prev : Layer) (d : NS) (g : Fin 3) : (ℕ × ℤ) × List ℕ :=
  let i := gA g
  let j := gB g
  let c1 := prev.getD (addN d i j) ((0, 0), (0, []))
  let c2 := prev.getD (addN d j i) ((0, 0), (0, []))
  let g1 := gainN d i j
  let g2 := gainN d j i
  (addDual (gainDual g1 c1.1) (gainDual g2 c2.1), vadd (vshIf g1 c1.2.2) (vshIf g2 c2.2.2))

def buildNode (mode m : ℕ) (prev : Layer) : Layer :=
  (statesL m).foldl (fun acc d =>
    let cs := [(0 : Fin 3), 1, 2].map (fun g => (g, nodeCand prev d g))
    let best := pickBest mode (cs.map (fun x => (x.1, x.2.1)))
    let vec := ((cs.find? (fun x => x.1 == best.1)).map (fun x => x.2.2)).getD []
    acc.insert d (best.2, (best.1, vec))) {}

/-- all layers `r = 0..N` (layer `r` holds states with `|d| ≤ N - r`) -/
def buildLayers (N mode : ℕ) : List (ℕ × Layer) :=
  let l0 := buildLeaf (N + 1) mode N
  (List.range N).foldl (fun acc r =>
    match acc.head? with
    | some (_, prev) => (r + 1, buildNode mode (N - (r + 1)) prev) :: acc
    | none => acc) [(0, l0)]

def buildT (N mode : ℕ) : Table :=
  (buildLayers N mode).foldl (fun T rl =>
    rl.2.fold (fun T d e => T.insert (rl.1, d) e.2) T) {}

end MM33P2
