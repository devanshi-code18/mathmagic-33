import NoisyKernel
import Std.Data.HashSet

/-!
# Compact level tables (core Lean + Std only, compiled to native code; agent P4)

Executable part of the compact checker `NoisyTournaments.P4.CChecker`.

* A state is stored as one natural number (`packSt`: the upper-triangle net results with `b`
  bits each); `unpackSt` decodes it. Nothing about packing is proved: every lookup re-checks
  `unpackSt (packSt c) == c` at run time.
* A level is a key array, a value array, and shard offsets (keys grouped by a hash, sorted inside
  each shard, so lookup is a short binary search). Lookups re-check the key they return, so the
  ordering is untrusted too.
* Values of a level are computed from the level below by `entryValC` (the DP recursion) and are
  correct by construction (`CChecker.stepC_good`); `0` marks a failed entry (true values are
  positive).
* The forward pass that enumerates the keys of each level (`buildKeyLevels`) is untrusted: any key
  set is sound, a missing child only makes the check fail.
-/

namespace NoisyTournament.Impl

/-! ## Packing -/

/-- Pack the upper triangle of a state (pairs `i < j` in lexicographic order, first pair most
significant), `b` bits per entry, offset `2^(b-1)`. -/
def packSt (K b : Nat) (a : St) : Nat := Id.run do
  let off : Int := 2 ^ (b - 1)
  let m := 2 ^ b
  let mut acc := 0
  for i in [0:K] do
    for j in [i+1:K] do
      acc := acc * m + (a[i * K + j]! + off).toNat
  return acc

/-- Decode a packed key into a full antisymmetric `K × K` state. -/
def unpackSt (K b : Nat) (k : Nat) : St := Id.run do
  let off : Int := 2 ^ (b - 1)
  let m := 2 ^ b
  let mut a : St := Array.replicate (K * K) 0
  let mut x := k
  for ii in [0:K] do
    let i := K - 1 - ii
    for jj in [0:K - 1 - i] do
      let j := K - 1 - jj
      let v : Int := Int.ofNat (x % m) - off
      a := (a.set! (i * K + j) v).set! (j * K + i) (-v)
      x := x / m
  return a

/-- All permutations of `0..K-1` as arrays. -/
def permArrs (K : Nat) : List (Array Nat) := (permsL (List.range K)).map List.toArray

/-- Upper-triangle source indices `f[i]*K + f[j]` (`i < j`) of a relabelling `f`. -/
def relIdx (K : Nat) (f : Array Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for i in [0:K] do
    for j in [i+1:K] do
      out := out.push (f[i]! * K + f[j]!)
  return out

/-- Packed key of the relabelled state from its index array (manual loop). -/
def packIdxGo (m : Nat) (off : Int) (idx : Array Nat) (a : St) (i acc : Nat) : Nat :=
  if h : i < idx.size then
    packIdxGo m off idx a (i + 1) (acc * m + (a[idx[i]]! + off).toNat)
  else acc
termination_by idx.size - i

@[inline] def packIdx (m : Nat) (off : Int) (idx : Array Nat) (a : St) : Nat :=
  packIdxGo m off idx a 0 0

/-- Least packed key over the table, with its permutation (manual loop). -/
def minKeyGo (m : Nat) (off : Int) (tbl : Array (Array Nat × Array Nat)) (a : St) (i : Nat)
    (best : Array Nat) (bk : Nat) : Array Nat × Nat :=
  if h : i < tbl.size then
    let k := packIdx m off tbl[i].2 a
    if k < bk then minKeyGo m off tbl a (i + 1) tbl[i].1 k
    else minKeyGo m off tbl a (i + 1) best bk
  else (best, bk)
termination_by tbl.size - i

/-- Exhaustive canonical relabelling (small `K`): the permutation with the least packed key.
`tbl` = all permutations with their index arrays. -/
def heurMinT (K b : Nat) (tbl : Array (Array Nat × Array Nat)) (a : St) : Array Nat :=
  if h : 0 < tbl.size then
    let m := 2 ^ b
    let off : Int := 2 ^ (b - 1)
    (minKeyGo m off tbl a 1 tbl[0].1 (packIdx m off tbl[0].2 a)).1
  else (List.range K).toArray

/-- Canonical packed key (forward pass only; equals `packSt (canonMinT ...)` when the table is a
full permutation table, but nothing depends on that). -/
def canonKeyMin (b : Nat) (tbl : Array (Array Nat × Array Nat)) (a : St) : Nat :=
  if h : 0 < tbl.size then
    let m := 2 ^ b
    let off : Int := 2 ^ (b - 1)
    (minKeyGo m off tbl a 1 tbl[0].1 (packIdx m off tbl[0].2 a)).2
  else 0

/-- Relabelling-invariant signature of player `i`: (row sum, row |.| sum, row square sum). -/
def sigOf (K : Nat) (a : St) (i : Nat) : Nat := Id.run do
  let mut s1 : Int := 0
  let mut s2 : Nat := 0
  let mut s3 : Nat := 0
  for j in [0:K] do
    let v := a[i * K + j]!
    s1 := s1 + v
    s2 := s2 + v.natAbs
    s3 := s3 + v.natAbs * v.natAbs
  return ((s1 + 4096).toNat * 8192 + s2) * 16777216 + s3

/-- Signature-refined canonical relabelling: players sorted by signature, then the least packed
key over all orderings inside tie classes (up to `cap` candidates; beyond that one fixed
ordering, which is still a valid relabelling). -/
def heurSig (K b cap : Nat) (a : St) : Array Nat :=
  let sig : Array Nat := (Array.range K).map (sigOf K a)
  let order := (List.range K).mergeSort (fun i j => sig[i]! ≤ sig[j]!)
  let groups := groupRuns sig order
  let count := groups.foldl (fun acc g => acc * factorial g.length) 1
  if count == 1 || count > cap then order.toArray
  else
    let m := 2 ^ b
    let off : Int := 2 ^ (b - 1)
    match candOrders groups with
    | [] => order.toArray
    | c :: cs =>
      let c0 := c.toArray
      (cs.foldl (fun (best : Array Nat × Nat) c =>
        let f := c.toArray
        let k := packIdx m off (relIdx K f) a
        if k < best.2 then (f, k) else best) (c0, packIdx m off (relIdx K c0) a)).1

/-- Canonicalisation by `heurSig` (checked relabelling). -/
def canonSig (K b cap : Nat) (a : St) : St := canonSafe K (heurSig K b cap) a

/-- Packed key of `canonSig` (forward pass). -/
def canonKeySig (K b cap : Nat) (a : St) : Nat := packSt K b (canonSig K b cap a)

/-- Table of all permutations with their index arrays. -/
def permTable (K : Nat) : Array (Array Nat × Array Nat) :=
  ((permArrs K).map (fun f => (f, relIdx K f))).toArray

/-- Canonicalisation by the exhaustive heuristic, table passed explicitly (so it is built once). -/
def canonMinT (K b : Nat) (tbl : Array (Array Nat × Array Nat)) (a : St) : St :=
  canonSafe K (heurMinT K b tbl) a

/-! ## Levels and lookup -/

/-- Keys of one level, grouped by shard and sorted inside each shard. -/
structure KeyLevel where
  keys : Array Nat
  offs : Array Nat
  sb : Nat

/-- A level with values (`vals[i]` belongs to `keys[i]`). -/
structure CLevel where
  keys : Array Nat
  vals : Array Nat
  offs : Array Nat
  sb : Nat

/-- Shard of a key: top `sb` bits of a multiplicative hash of its low 64 bits. -/
@[inline] def shardOf (sb : Nat) (k : Nat) : Nat :=
  if sb = 0 then 0 else
  ((UInt64.ofNat k * 0x9E3779B97F4A7C15) >>> (UInt64.ofNat (64 - sb))).toNat

/-- Binary search for `k` in `keys[lo, hi)` (fuel-bounded). -/
def bsearch (keys : Array Nat) (k : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      let km := keys[mid]!
      if km == k then some mid
      else if km < k then bsearch keys k fuel (mid + 1) hi
      else bsearch keys k fuel lo mid
    else none

/-- Value stored for key `k` (`0` if absent). The returned index is re-checked. -/
def lookupC (L : CLevel) (k : Nat) : Nat :=
  let s := shardOf L.sb k
  match bsearch L.keys k 64 (L.offs[s]?.getD 0) (L.offs[s + 1]?.getD 0) with
  | some i =>
    match L.keys[i]?, L.vals[i]? with
    | some k', some v => if k' == k then v else 0
    | _, _ => 0
  | none => 0

/-! ## Values (the DP recursion on packed levels) -/

/-- Value of a child state from the level below (`0` = failure). -/
def childValC (K b : Nat) (canon : St → St) (L : CLevel) (c : St) : Nat :=
  let cc := canon c
  let k := packSt K b cc
  if unpackSt K b k == cc then lookupC L k else 0

/-- Value of game `x` at state `a` (`none` if a child failed). -/
def pairOptC (K b : Nat) (canon : St → St) (L : CLevel) (a : St) (x : Fin K × Fin K) :
    Option Nat :=
  let v1 := childValC K b canon L (addNetA K a x.1 x.2)
  let v2 := childValC K b canon L (addNetA K a x.2 x.1)
  if 0 < v1 ∧ 0 < v2 then some (gainA K a x.1 x.2 * v1 + gainA K a x.2 x.1 * v2) else none

/-- Max over the games (`none` if any child failed). -/
def maxPairsC (K b : Nat) (canon : St → St) (pl : List (Fin K × Fin K)) (L : CLevel) (a : St) :
    Option Nat :=
  pl.foldr (fun x acc => maxStep (pairOptC K b canon L a x) acc) (some 0)

/-- Entry value at the level above `L` (`0` = failure). -/
def entryValC (K b : Nat) (canon : St → St) (pl : List (Fin K × Fin K)) (L : CLevel) (k : Nat) :
    Nat :=
  let a := unpackSt K b k
  if a.size = K * K then (maxPairsC K b canon pl L a).getD 0 else 0

/-- Base entry value (`0` = failure). -/
def baseEntryC (K b : Nat) (baseVal : St → Option Nat) (k : Nat) : Nat :=
  let a := unpackSt K b k
  if a.size = K * K then (baseVal a).getD 0 else 0

/-- Parallel `Array.map` (through `parMap` on lists). -/
def parMapA (n : Nat) (arr : Array Nat) (f : Nat → Nat) : Array Nat :=
  (parMap n arr.toList f).toArray

/-- Base level. -/
def baseLevelC (K b : Nat) (baseVal : St → Option Nat) (par : Nat) (kl : KeyLevel) : CLevel :=
  { keys := kl.keys, vals := parMapA par kl.keys (baseEntryC K b baseVal), offs := kl.offs, sb := kl.sb }

/-- Next level up. -/
def stepC (K b : Nat) (canon : St → St) (pl : List (Fin K × Fin K)) (par : Nat) (L : CLevel)
    (kl : KeyLevel) : CLevel :=
  { keys := kl.keys, vals := parMapA par kl.keys (entryValC K b canon pl L), offs := kl.offs,
    sb := kl.sb }

/-- Walk up the levels, recording the root lookup `(r, value)` at every level. -/
def runUpC (K b : Nat) (canon : St → St) (pl : List (Fin K × Fin K)) (par rootKey : Nat) :
    Nat → CLevel → List KeyLevel → List (Nat × Nat) → List (Nat × Nat)
  | r, L, [], acc => (r, lookupC L rootKey) :: acc
  | r, L, kl :: rest, acc =>
    runUpC K b canon pl par rootKey (r + 1) (stepC K b canon pl par L kl) rest
      ((r, lookupC L rootKey) :: acc)

/-- Full verification: base level, walk up, check the listed root values. -/
def verifyRootsC (K b base : Nat) (baseVal : St → Option Nat) (canon : St → St) (par : Nat)
    (levels : List KeyLevel) (vals : List (Nat × Nat)) : Bool :=
  match levels with
  | [] => false
  | kl0 :: rest =>
    let rootSt := canon (zeroSt K)
    let rootKey := packSt K b rootSt
    let res := runUpC K b canon (pairsLTList K) par rootKey base (baseLevelC K b baseVal par kl0)
      rest []
    unpackSt K b rootKey == rootSt && vals.all (fun nv => 0 < nv.2 && res.contains nv)

/-! ## Untrusted forward pass: key sets of every level -/

/-- Remove duplicates (hash set), then sort by `(shard, key)`. -/
def sortDedup (sb : Nat) (arr : Array Nat) : Array Nat :=
  let hs : Std.HashSet Nat := arr.foldl (fun s x => s.insert x) (Std.HashSet.emptyWithCapacity arr.size)
  hs.toArray.qsort (fun x y =>
    let sx := shardOf sb x
    let sy := shardOf sb y
    sx < sy || (sx == sy && x < y))

/-- Remove duplicates (hash set), unsorted. -/
def dedup (arr : Array Nat) : Array Nat :=
  let hs : Std.HashSet Nat := arr.foldl (fun s x => s.insert x) (Std.HashSet.emptyWithCapacity arr.size)
  hs.toArray

/-- Shard offsets of a `(shard, key)`-sorted array. -/
def mkOffs (sb : Nat) (keys : Array Nat) : Array Nat := Id.run do
  let S := 2 ^ sb
  let mut cnt : Array Nat := Array.replicate (S + 1) 0
  for k in keys do
    let s := shardOf sb k
    cnt := cnt.modify (s + 1) (· + 1)
  for s in [0:S] do
    cnt := cnt.set! (s + 1) (cnt[s + 1]! + cnt[s]!)
  return cnt

/-- Children keys of one chunk, split into `G` contiguous shard groups, each sorted/deduplicated. -/
def chunkChildren (K b sb G : Nat) (ckey : St → Nat) (pl : List (Fin K × Fin K))
    (chunk : List Nat) : Array (Array Nat) := Id.run do
  let gshift := sb - Nat.log2 G
  let mut out : Array (Array Nat) := Array.replicate G #[]
  for k in chunk do
    let a := unpackSt K b k
    for x in pl do
      for c in [addNetA K a x.1 x.2, addNetA K a x.2 x.1] do
        let ck := ckey c
        let g := shardOf sb ck >>> gshift
        out := out.modify g (·.push ck)
  return out.map dedup

/-- Next level's keys from the current level's keys. -/
def nextKeys (K b sb G : Nat) (ckey : St → Nat) (pl : List (Fin K × Fin K)) (chunkSize : Nat)
    (cur : Array Nat) (extra : List Nat) : KeyLevel :=
  let parts := parMap 1 (chunksOf chunkSize cur.toList) (chunkChildren K b sb G ckey pl)
  let groups := parMap 1 (List.range G) (fun g =>
    let all := parts.foldl (fun (acc : Array Nat) p => acc ++ (p[g]?.getD #[])) #[]
    let all := extra.foldl (fun (acc : Array Nat) e =>
      if shardOf sb e >>> (sb - Nat.log2 G) == g then acc.push e else acc) all
    sortDedup sb all)
  let keys := groups.foldl (· ++ ·) #[]
  { keys := keys, offs := mkOffs sb keys, sb := sb }

/-- Key levels `base, base+1, ..., Nmax` for the roots `Ns` (packed with `b` bits per entry).
`sbOf r` gives the shard bits of level `r`; `ckey` = packed canonical key of a state. -/
def buildKeyLevels (K b base G chunkSize : Nat) (sbOf : Nat → Nat) (ckey : St → Nat)
    (Ns : List Nat) : List KeyLevel := Id.run do
  let pl := pairsLTList K
  let Nmax := Ns.foldr max 0
  let rootKey := ckey (zeroSt K)
  let sbTop := sbOf Nmax
  let topKeys := #[rootKey]
  let mut cur : KeyLevel := { keys := topKeys, offs := mkOffs sbTop topKeys, sb := sbTop }
  let mut acc : List KeyLevel := [cur]
  let mut r := Nmax
  while r > base do
    let extra := if Ns.contains (r - 1) then [rootKey] else []
    let nxt := nextKeys K b (sbOf (r - 1)) (min G (2 ^ sbOf (r - 1))) ckey pl chunkSize cur.keys extra
    acc := nxt :: acc
    cur := nxt
    r := r - 1
  return acc

/-- Level sizes (diagnostics). -/
def levelSizes (ls : List KeyLevel) : List Nat := ls.map (·.keys.size)

end NoisyTournament.Impl
