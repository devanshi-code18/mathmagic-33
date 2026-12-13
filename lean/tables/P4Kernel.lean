import NoisyKernel

/-!
# P4 executable kernel (core Lean + Std only, compiled to native code)

Untrusted helpers for agent P4. Nothing here is trusted: every result produced by these
functions is either re-checked at run time or only used to choose an object (a strategy, a guess)
whose exact value is then computed by verified code.
-/

namespace NoisyTournament.Impl

/-- Bit test. -/
@[inline] def bitIn (S v : Nat) : Bool := (S >>> v) % 2 == 1

/-- Most likely order at a leaf (exact subset DP over top segments, untrusted): returns a rank
array `rank[i]` (0 = best) maximising `Σ_{rank u < rank v} max(a[u*K+v], 0)`. -/
def bestRank (K : Nat) (a : Array Int) : Array Nat := Id.run do
  let full := 2 ^ K
  let pos : Array Nat := a.map Int.toNat
  let mut best : Array Nat := Array.replicate full 0
  let mut choice : Array Nat := Array.replicate full 0
  for S in [1:full] do
    let mut b := 0
    let mut c := 0
    let mut first := true
    for v in [0:K] do
      if bitIn S v then
        let S' := S - 2 ^ v
        -- `v` placed directly below the top segment `S'`
        let mut w := best[S']!
        for u in [0:K] do
          if bitIn S' u then w := w + pos[u * K + v]!
        if first || w > b then
          b := w; c := v; first := false
    best := best.set! S b
    choice := choice.set! S c
  let mut rank : Array Nat := Array.replicate K 0
  let mut S := full - 1
  for k in [0:K] do
    let v := choice[S]!
    rank := rank.set! v (K - 1 - k)
    S := S - 2 ^ v
  return rank

/-- Inverse of a rank array (untrusted; checked by the caller). -/
def invRank (K : Nat) (f : Array Nat) : Array Nat := Id.run do
  let mut g : Array Nat := Array.replicate K 0
  for i in [0:K] do
    g := g.set! f[i]! i
  return g

/-- Fast ranking leaf weight for a rank array: `2 ^ Σ_{rank i < rank j} max(a[i*K+j], 0)`. -/
def leafRankA (K : Nat) (rank : Array Nat) (a : St) : Nat :=
  2 ^ agreeA K rank a

end NoisyTournament.Impl
