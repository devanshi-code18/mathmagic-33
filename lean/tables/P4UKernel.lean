import P4BKernel

/-!
# Upper-bound certificate checker, executable part (core Lean + Std; agent P4)

Ranking objective. Certificate = a set of states for `r = 2..N`. Each entry's value is an UPPER
BOUND: the max over all games of `gain·u(child) + gain·u(child')`, where `u` is the entry value of the
child if it is in the certificate, the exact last-game value if one game is left, and the state volume
bound otherwise. With an explicit strategy attaining the root bound this gives the exact optimum.
Soundness: `NoisyTournaments.P4.UBChecker`.
-/

namespace NoisyTournament.Impl

/-- Child upper bound with `r1` games left (`none` = failure). -/
def childU (K b : Nat) (canon : St → St) (base1 : St → Option Nat) (vb : Nat → St → Nat)
    (L : CLevel) (r1 : Nat) (c : St) : Option Nat :=
  if r1 = 1 then base1 c
  else
    let cc := canon c
    let k := packSt K b cc
    let v := if unpackSt K b k == cc then lookupC L k else 0
    if 0 < v then some v
    else if antisymA K c then some (vb r1 c) else none

/-- Game upper bound at state `a` whose children have `r1` games left. -/
def pairU (K b : Nat) (canon : St → St) (base1 : St → Option Nat) (vb : Nat → St → Nat)
    (L : CLevel) (r1 : Nat) (a : St) (x : Fin K × Fin K) : Option Nat := do
  let t1 ← childU K b canon base1 vb L r1 (addNetA K a x.1 x.2)
  let t2 ← childU K b canon base1 vb L r1 (addNetA K a x.2 x.1)
  pure (gainA K a x.1 x.2 * t1 + gainA K a x.2 x.1 * t2)

/-- Entry upper bound (`0` = failure). -/
def entryU (K b : Nat) (canon : St → St) (base1 : St → Option Nat) (vb : Nat → St → Nat)
    (pl : List (Fin K × Fin K)) (L : CLevel) (r1 : Nat) (k : Nat) : Nat :=
  let a := unpackSt K b k
  if a.size = K * K then (maxPairsU K b canon base1 vb pl L r1 a).getD 0 else 0
where
  maxPairsU (K b : Nat) (canon : St → St) (base1 : St → Option Nat) (vb : Nat → St → Nat)
      (pl : List (Fin K × Fin K)) (L : CLevel) (r1 : Nat) (a : St) : Option Nat :=
    pl.foldr (fun x acc => maxStep (pairU K b canon base1 vb L r1 a x) acc) (some 0)

/-- Level with `r1 + 1` games left. -/
def stepU (K b : Nat) (canon : St → St) (base1 : St → Option Nat) (vb : Nat → St → Nat)
    (pl : List (Fin K × Fin K)) (par : Nat) (r1 : Nat) (L : CLevel) (kl : KeyLevel) : CLevel :=
  { keys := kl.keys, vals := parMapA par kl.keys (entryU K b canon base1 vb pl L r1),
    offs := kl.offs, sb := kl.sb }

/-- Walk up, recording the root bound at every level. -/
def runUpU (K b : Nat) (canon : St → St) (base1 : St → Option Nat) (vb : Nat → St → Nat)
    (pl : List (Fin K × Fin K)) (par rootKey : Nat) :
    Nat → CLevel → List KeyLevel → List (Nat × Nat) → List (Nat × Nat)
  | r, L, [], acc => (r, lookupC L rootKey) :: acc
  | r, L, kl :: rest, acc =>
    runUpU K b canon base1 vb pl par rootKey (r + 1) (stepU K b canon base1 vb pl par r L kl) rest
      ((r, lookupC L rootKey) :: acc)

/-- Upper-bound certificate check: every listed `(N, v)` has root bound `≤ v`. -/
def verifyU (K b : Nat) (canon : St → St) (base1 : St → Option Nat) (vb : Nat → St → Nat)
    (par : Nat) (levels : List KeyLevel) (vals : List (Nat × Nat)) : Bool :=
  match levels with
  | [] => false
  | kl0 :: rest =>
    let rootSt := canon (zeroSt K)
    let rootKey := packSt K b rootSt
    let pl := pairsLTList K
    let res := runUpU K b canon base1 vb pl par rootKey 2
      (stepU K b canon base1 vb pl par 1 emptyLevel kl0) rest []
    unpackSt K b rootKey == rootSt &&
      vals.all (fun nv => res.any (fun rv => rv.1 == nv.1 && 0 < rv.2 && decide (rv.2 ≤ nv.2)))

end NoisyTournament.Impl
