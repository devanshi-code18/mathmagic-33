import P4CKernel

/-!
# Branch-and-bound certificate checker, executable part (core Lean + Std; agent P4)

Ranking objective. A certificate is a set of states (any labelling) for `r = 2..N`; values are
recomputed level by level (`stepBB`): a game whose two children are known exactly (table entry, or
the last-game evaluator when one game is left) contributes its exact value, any other game an upper
bound through the state volume bound `vbNat`; the entry value is the best exact game, accepted only
if no bounded game exceeds it. Soundness: `NoisyTournaments.P4.BBChecker`.
-/

namespace NoisyTournament.Impl

/-! ## Native state volume bound -/

/-- Binomial coefficients (Pascal recursion; proved equal to `Nat.choose`). -/
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

/-- Binomial table, rows `0..R`. -/
def binomTable (R : Nat) : Array (Array Nat) :=
  Array.ofFn (n := R + 1) (fun r => Array.ofFn (n := r.val + 1) (fun t => chooseNat r.val t.val))

/-- `C(r, t)` from the table (`0` for `t > r`). -/
def chooseT (bt : Array (Array Nat)) (r t : Nat) : Nat :=
  if t ≤ r then (bt[r]?.getD #[])[t]?.getD (chooseNat r t) else 0

/-- Level count from the exponent list. -/
def levelNat (exps : List Nat) (bt : Array (Array Nat)) (r E j : Nat) : Nat :=
  exps.foldl (fun acc e => acc + if e ≤ E - j then chooseT bt r (E - j - e) else 0) 0

/-- Greedy top-`rem` sum from level `j` on (`fuel` levels left). -/
def greedyGo (exps : List Nat) (bt : Array (Array Nat)) (r E : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, j, rem =>
    if rem = 0 then 0 else
    let c := min (levelNat exps bt r E j) rem
    c * 2 ^ (E - j) + greedyGo exps bt r E fuel (j + 1) (rem - c)

/-- Exponents `agree σ d` of all orders (above-index table `tbl`). -/
def expsOf (tbl : List (Array Nat)) (a : St) : List Nat :=
  let pos := a.map Int.toNat
  tbl.map (fun ab => ab.foldl (fun s idx => s + pos[idx]!) 0)

/-- Native state volume bound with `r` games left. -/
def vbNat (tbl : List (Array Nat)) (bt : Array (Array Nat)) (r : Nat) (a : St) : Nat :=
  let exps := expsOf tbl a
  let E := exps.foldr max 0 + r
  greedyGo exps bt r E (E + 1) 0 (2 ^ r)

/-! ## Certificate levels -/

/-- Child value with `r1` games left: `(value, exact?)`, `none` = failure. -/
def childBB (K b : Nat) (canon : St → St) (base1 : St → Option Nat)
    (vb : Nat → St → Nat) (L : CLevel) (r1 : Nat) (c : St) : Option (Nat × Bool) :=
  if r1 = 1 then (base1 c).map (fun v => (v, true))
  else
    let cc := canon c
    let k := packSt K b cc
    let v := if unpackSt K b k == cc then lookupC L k else 0
    if 0 < v then some (v, true)
    else if antisymA K c then some (vb r1 c, false) else none

/-- Game value `(value, exact?)` at state `a` whose children have `r1` games left. -/
def pairBB (K b : Nat) (canon : St → St) (base1 : St → Option Nat) (vb : Nat → St → Nat)
    (L : CLevel) (r1 : Nat) (a : St) (x : Fin K × Fin K) : Option (Nat × Bool) := do
  let t1 ← childBB K b canon base1 vb L r1 (addNetA K a x.1 x.2)
  let t2 ← childBB K b canon base1 vb L r1 (addNetA K a x.2 x.1)
  pure (gainA K a x.1 x.2 * t1.1 + gainA K a x.2 x.1 * t2.1, t1.2 && t2.2)

/-- Exact part of a game result (`0` if bounded or failed). -/
def exPart : Option (Nat × Bool) → Nat
  | some (t, true) => t
  | _ => 0

/-- Bounded part of a game result (`0` if exact or failed). -/
def ubPart : Option (Nat × Bool) → Nat
  | some (t, false) => t
  | _ => 0

/-- Entry value at a state with `r1 + 1` games left (`0` = failure). -/
def nodeBB (K b : Nat) (canon : St → St) (base1 : St → Option Nat) (vb : Nat → St → Nat)
    (pl : List (Fin K × Fin K)) (L : CLevel) (r1 : Nat) (a : St) : Nat :=
  let res := pl.map (fun x => pairBB K b canon base1 vb L r1 a x)
  let ex := listMax res exPart
  let ub := listMax res ubPart
  if res.all (fun o => o.isSome) && decide (ub ≤ ex) then ex else 0

/-- Entry value for key `k` (`0` = failure). -/
def entryBB (K b : Nat) (canon : St → St) (base1 : St → Option Nat) (vb : Nat → St → Nat)
    (pl : List (Fin K × Fin K)) (L : CLevel) (r1 : Nat) (k : Nat) : Nat :=
  let a := unpackSt K b k
  if a.size = K * K then nodeBB K b canon base1 vb pl L r1 a else 0

/-- Level with `r1 + 1` games left from the level below (`r1` games left). -/
def stepBB (K b : Nat) (canon : St → St) (base1 : St → Option Nat) (vb : Nat → St → Nat)
    (pl : List (Fin K × Fin K)) (par : Nat) (r1 : Nat) (L : CLevel) (kl : KeyLevel) : CLevel :=
  { keys := kl.keys, vals := parMapA par kl.keys (entryBB K b canon base1 vb pl L r1),
    offs := kl.offs, sb := kl.sb }

/-- Walk up from `r` (the level `L` has `r` games left), recording root lookups. -/
def runUpBB (K b : Nat) (canon : St → St) (base1 : St → Option Nat) (vb : Nat → St → Nat)
    (pl : List (Fin K × Fin K)) (par rootKey : Nat) :
    Nat → CLevel → List KeyLevel → List (Nat × Nat) → List (Nat × Nat)
  | r, L, [], acc => (r, lookupC L rootKey) :: acc
  | r, L, kl :: rest, acc =>
    runUpBB K b canon base1 vb pl par rootKey (r + 1) (stepBB K b canon base1 vb pl par r L kl) rest
      ((r, lookupC L rootKey) :: acc)

/-- The empty level. -/
def emptyLevel : CLevel := { keys := #[], vals := #[], offs := #[], sb := 0 }

/-- Full verification of a certificate: `levels` = key levels for `r = 2, 3, ...`. -/
def verifyBB (K b : Nat) (canon : St → St) (base1 : St → Option Nat) (vb : Nat → St → Nat)
    (par : Nat) (levels : List KeyLevel) (vals : List (Nat × Nat)) : Bool :=
  match levels with
  | [] => false
  | kl0 :: rest =>
    let rootSt := canon (zeroSt K)
    let rootKey := packSt K b rootSt
    let pl := pairsLTList K
    let res := runUpBB K b canon base1 vb pl par rootKey 2
      (stepBB K b canon base1 vb pl par 1 emptyLevel kl0) rest []
    unpackSt K b rootKey == rootSt && vals.all (fun nv => 0 < nv.2 && res.contains nv)

/-! ## Untrusted: certificate levels from data -/

/-- Parse lines `r d_0 .. d_{NP-1}` (pairs `i < j` in order, `d_p` = net wins of `i` over `j`). -/
def parseCert (K : Nat) (s : String) : List (Nat × St) :=
  (s.splitOn "\n").filterMap (fun line =>
    match (line.splitOn " ").filter (· ≠ "") with
    | [] => none
    | rs :: ds =>
      let r := rs.toNat!
      let vs := ds.map String.toInt!
      let a := Id.run do
        let mut a : St := Array.replicate (K * K) 0
        let mut p := 0
        for i in [0:K] do
          for j in [i+1:K] do
            let v := vs[p]?.getD 0
            a := (a.set! (i * K + j) v).set! (j * K + i) (-v)
            p := p + 1
        return a
      some (r, a))

/-- Key levels `r = 2..N` of a certificate (canonical keys, shard-sorted). -/
def certLevels (K N sb : Nat) (ckey : St → Nat) (cert : List (Nat × St)) : List KeyLevel :=
  (List.range (N - 1)).map (fun i =>
    let r := i + 2
    let ks := (cert.filter (fun e => e.1 == r)).map (fun e => ckey e.2)
    let ks := if r == N then ckey (zeroSt K) :: ks else ks
    let keys := sortDedup sb ks.toArray
    { keys := keys, offs := mkOffs sb keys, sb := sb })

end NoisyTournament.Impl
