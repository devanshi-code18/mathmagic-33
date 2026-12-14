import P4BKernel

/-!
# Histogram volume bound, executable part (core Lean + Std; agent P4)

The state volume bound needs only the histogram `H[e] = #{σ : agree σ d = e}` of agreement
exponents over all `K!` orders. `histOf` computes it by a subset DP (`2^K · K` histogram shifts):
the orders of a player set `S` are "best player `x ∈ S` first, then an order of `S \ x`", and
putting `x` first adds `Σ_{y ∈ S \ x} max(d x y, 0)` to the exponent. `vbHist` is the volume
bound computed from the histogram; it equals `vbNat (aboveTable K)` (`P4/HistVB.lean`) without
enumerating the `K!` orders. Soundness: `NoisyTournaments.P4.HistVB`.
-/

namespace NoisyTournament.Impl

/-- `Σ_{y < K, bit y of m} pos[x*K+y]`. -/
def cOf (K : Nat) (pos : Array Nat) (m x : Nat) : Nat :=
  (List.range K).foldl (fun s y => if m.testBit y then s + pos[x * K + y]! else s) 0

/-- Histogram sum: entry `e` is `acc[e] + h[e - c]`. -/
def addShift (acc h : Array Nat) (c : Nat) : Array Nat :=
  Array.ofFn (n := max acc.size (h.size + c))
    (fun e => acc[e.val]?.getD 0 + (if c ≤ e.val then h[e.val - c]?.getD 0 else 0))

/-- Histogram of the player set `m` (bit mask) from the table `F` of smaller masks. -/
def histStep (K : Nat) (pos : Array Nat) (F : Array (Array Nat)) (m : Nat) : Array Nat :=
  (List.range K).foldl (fun acc x =>
    if m.testBit x then addShift acc (F[m ^^^ 2 ^ x]?.getD #[]) (cOf K pos (m ^^^ 2 ^ x) x)
    else acc) #[]

/-- Table entry for mask `m`. -/
def histEntry (K : Nat) (pos : Array Nat) (F : Array (Array Nat)) (m : Nat) : Array Nat :=
  if m = 0 then #[1] else histStep K pos F m

/-- Table of the first `n` entries. -/
def buildT (g : Array (Array Nat) → Nat → Array Nat) (n : Nat) : Array (Array Nat) :=
  (List.range n).foldl (fun F m => F.push (g F m)) #[]

/-- Agreement-exponent histogram of state `a` over all orders. -/
def histOf (K : Nat) (a : St) : Array Nat :=
  let pos := a.map Int.toNat
  (buildT (histEntry K pos) (2 ^ K))[2 ^ K - 1]?.getD #[]

/-- Level count from a histogram. -/
def levelH (H : Array Nat) (bt : Array (Array Nat)) (r E j : Nat) : Nat :=
  (List.range H.size).foldl
    (fun acc e => acc + H[e]?.getD 0 * (if e ≤ E - j then chooseT bt r (E - j - e) else 0)) 0

/-- Greedy top-`rem` sum from level `j` on (histogram version of `greedyGo`). -/
def greedyGoH (H : Array Nat) (bt : Array (Array Nat)) (r E : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, j, rem =>
    if rem = 0 then 0 else
    let c := min (levelH H bt r E j) rem
    c * 2 ^ (E - j) + greedyGoH H bt r E fuel (j + 1) (rem - c)

/-- Largest exponent present in the histogram (`0` if none). -/
def topH (H : Array Nat) : Nat :=
  ((List.range H.size).filter (fun e => 0 < H[e]?.getD 0)).foldr max 0

/-- State volume bound with `r` games left, from the histogram. -/
def vbHist (K : Nat) (bt : Array (Array Nat)) (r : Nat) (a : St) : Nat :=
  let H := histOf K a
  let E := topH H + r
  greedyGoH H bt r E (E + 1) 0 (2 ^ r)

end NoisyTournament.Impl
