import P4HKernel

/-!
# Histogram last-game value, executable part (core Lean + Std; agent P4)

`phiRHist K a`: the ranking value with one game left, `max(3·m1, 2·T2)` over the order weights
`2^agree`, computed from the agreement histogram (`histOf`) instead of the `K!`-order table.
Equal to `phiRFast K (aboveTable K)` (`P4/HistPhi.lean`).
-/

namespace NoisyTournament.Impl

/-- The weights `2^e`, each with multiplicity `H[e]`. -/
def histList (H : Array Nat) : List Nat :=
  (List.range H.size).flatMap (fun e => List.replicate (H[e]?.getD 0) (2 ^ e))

/-- Ranking value with one game left, from the histogram. -/
def phiRHist (K : Nat) (a : St) : Option Nat :=
  if antisymA K a then
    let r := top2 (histList (histOf K a))
    some (max (3 * r.2) (2 * r.1))
  else none

end NoisyTournament.Impl
