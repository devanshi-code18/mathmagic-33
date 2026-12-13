import MM33LC.LiarOne
import Std.Data.HashMap

/-! Executable one-lie strategy (untrusted; only `LiarOne.check` is evaluated). -/
namespace MM33LC.LiarOne.Exec

variable (n : ℕ)

def mkQ (x y : ℕ) : Query (n+2) :=
  if h : x < y ∧ y < n+2 then ⟨(⟨x, by omega⟩, ⟨y, h.2⟩), by rw [Fin.lt_def]; exact h.1⟩
  else if h' : y < x ∧ x < n+2 then ⟨(⟨y, by omega⟩, ⟨x, h'.2⟩), by rw [Fin.lt_def]; exact h'.1⟩
  else ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by rw [Fin.lt_def]; simp⟩

abbrev Log := List (ℕ × ℕ)

/-- Ask whether `x` beats `y` (a `true` answer means the smaller label wins). -/
def cmp (x y : ℕ) (log : Log) (k : Bool → Log → LTree (n+2)) : LTree (n+2) :=
  .ask (mkQ n x y) (fun _ => k (decide (x < y)) ((x, y) :: log))
    (fun _ => k (!decide (x < y)) ((x, y) :: log))

/-- Binary insertion of `x` into the best-first `chain` at an index in `[lo, hi]`. -/
def binIns (x : ℕ) : ℕ → List ℕ → ℕ → ℕ → Log → (List ℕ → Log → LTree (n+2)) → LTree (n+2)
  | 0, chain, lo, _, log, k => k (chain.insertIdx lo x) log
  | fuel+1, chain, lo, hi, log, k =>
    if lo < hi then
      let mid := (lo + hi) / 2
      cmp n x (chain.getD mid 0) log fun xb log' =>
        if xb then binIns x fuel chain lo mid log' k else binIns x fuel chain (mid+1) hi log' k
    else k (chain.insertIdx lo x) log

def pairUp : List ℕ → Log → (List (ℕ × ℕ) → Log → LTree (n+2)) → LTree (n+2)
  | a :: b :: rest, log, k => cmp n a b log fun ab log' =>
      pairUp rest log' fun prs log'' => k ((if ab then (a, b) else (b, a)) :: prs) log''
  | _, log, k => k [] log

/-- Ford-Johnson insertion order of pending indices 2..m (1-indexed). -/
def jacobOrder (m : ℕ) : List ℕ :=
  go [3, 5, 11, 21, 43, 85, 171, 341] 1
where
  go : List ℕ → ℕ → List ℕ
    | [], _ => []
    | t :: rest, prev =>
      if m ≤ prev then [] else
        let hi := min t m
        (List.range (hi - prev)).map (fun i => hi - i) ++ go rest hi

def insertAll (pend : List ℕ) (bounds : List (Option ℕ)) (fuel : ℕ) :
    List ℕ → List ℕ → Log → (List ℕ → Log → LTree (n+2)) → LTree (n+2)
  | [], chain, log, k => k chain log
  | i :: rest, chain, log, k =>
    let x := pend.getD (i-1) 0
    let lo := match bounds.getD (i-1) none with
      | some b => chain.idxOf b + 1
      | none => 0
    binIns n x fuel chain lo chain.length log fun chain' log' =>
      insertAll pend bounds fuel rest chain' log' k

/-- Ford-Johnson merge insertion, best first. -/
def fj : ℕ → List ℕ → Log → (List ℕ → Log → LTree (n+2)) → LTree (n+2)
  | 0, xs, log, k => k xs log
  | fuel+1, xs, log, k =>
    if xs.length ≤ 1 then k xs log else
    pairUp n xs log fun prs log1 =>
      let strag : List ℕ := if xs.length % 2 = 1 then [xs.getLastD 0] else []
      fj fuel (prs.map Prod.fst) log1 fun sb log2 =>
        let asc := sb.reverse
        let partner (b : ℕ) : ℕ := ((prs.find? (fun pr => pr.1 == b)).map Prod.snd).getD 0
        let pend := asc.map partner ++ strag
        let bounds := asc.map some ++ strag.map (fun _ => none)
        insertAll n pend bounds (n+2) (jacobOrder pend.length) (sb ++ [pend.headD 0]) log2 k

/-! Ferrers-board decision trees. -/

inductive ZTree where
  | leaf : List ℕ → ZTree
  | ask : ℕ → ℕ → ZTree → ZTree → ZTree

def ZTree.depth : ZTree → ℕ
  | .leaf _ => 0
  | .ask _ _ y z => max y.depth z.depth + 1

def parseNums (xs : List String) : List ℕ := xs.filterMap String.toNat?

def parseTree : ℕ → List String → Option (ZTree × List String)
  | 0, _ => none
  | _, [] => none
  | f+1, tok :: rest =>
    match tok.splitOn "," with
    | "L" :: ms => some (.leaf (parseNums ms), rest)
    | ["Q", i, j] => do
      let i ← i.toNat?
      let j ← j.toNat?
      let (y, r1) ← parseTree f rest
      let (z, r2) ← parseTree f r1
      some (.ask i j y z, r2)
    | _ => none

abbrev Table := Std.HashMap (List ℕ) (ZTree × ℕ)

def buildTable (data : String) : Table :=
  (data.splitOn "\n").foldl (fun m line =>
    match line.splitOn ":" with
    | [sh, tr] =>
      match parseTree 100000 ((tr.splitOn ";").filter (· ≠ "")) with
      | some (t, _) => m.insert (parseNums (sh.splitOn ",")) (t, t.depth)
      | none => m
    | _ => m) {}

/-- Board rows at cut `c` (between best-first positions `c-1` and `c`). -/
def shape (pos : Array ℕ) (log : Log) (c : ℕ) : List ℕ :=
  let K := n + 2
  let init : Array ℕ := Array.replicate c (K - c)
  let best := log.foldl (fun (acc : Array ℕ) (pr : ℕ × ℕ) =>
    let px := pos.getD pr.1 0
    let py := pos.getD pr.2 0
    let a := min px py
    let b := max px py
    if a < c ∧ c ≤ b ∧ ¬ (a + 1 = c ∧ b = c) then
      let ii := c - 1 - a
      acc.modify ii (fun r => min r (b - c))
    else acc) init
  let rows := (List.range c).foldl (fun (st : List ℕ × ℕ) i =>
    let r := min st.2 (best.getD i 0)
    (st.1 ++ [r], r)) ([], K - c)
  rows.1.takeWhile (· > 0)

def ranksOf (pos : Array ℕ) : List ℕ := (List.range (n+2)).map fun x => pos.getD x 0

def posOf (π : List ℕ) : Array ℕ :=
  (π.zipIdx).foldl (fun (acc : Array ℕ) (pr : ℕ × ℕ) => acc.set! pr.1 pr.2)
    (Array.replicate (n+2) 0)

/-- Interleave according to the reversed sub-board `μ` (row `i` = upper element `c-1-i`). -/
def merge (π : List ℕ) (c : ℕ) (μ : List ℕ) : List ℕ :=
  let U := π.take c
  let D := π.drop c
  let st := (List.range c).foldl (fun (acc : List ℕ × ℕ) t =>
    let m := max acc.2 (μ.getD (c - 1 - t) 0)
    (acc.1 ++ (D.drop acc.2).take (m - acc.2) ++ [U.getD t 0], m)) ([], 0)
  st.1 ++ D.drop st.2

def playZ (π : List ℕ) (c : ℕ) : ZTree → Log → LTree (n+2)
  | .leaf μ, _ => .leaf (ranksOf n (posOf n (merge π c μ)))
  | .ask i j y z, log => cmp n (π.getD (c-1-i) 0) (π.getD (c+j) 0) log fun ub log' =>
      if ub then playZ π c z log' else playZ π c y log'

def verify (tbl : Table) (π : List ℕ) (pos : Array ℕ) (log0 : Log) :
    List ℕ → Log → LTree (n+2)
  | [], _ => .leaf (ranksOf n pos)
  | c :: rest, log => cmp n (π.getD (c-1) 0) (π.getD c 0) log fun ok log' =>
      if ok then verify tbl π pos log0 rest log' else
        match tbl.get? (shape n pos log0 c) with
        | some (t, _) => playZ n π c t log'
        | none => .leaf []

def afterSort (tbl : Table) (π : List ℕ) (log : Log) : LTree (n+2) :=
  let pos := posOf n π
  let cuts := (List.range (n+1)).map (· + 1)
  let scored := cuts.map fun c => (c, ((tbl.get? (shape n pos log c)).map Prod.snd).getD 0)
  let order := (scored.mergeSort fun a b => decide (b.2 < a.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1))).map Prod.fst
  verify n tbl π pos log order log

/-- The full one-lie strategy for `n+2` players. -/
def strategy (tbl : Table) : LTree (n+2) :=
  fj n (n+2) (List.range (n+2)) [] (afterSort n tbl)

end MM33LC.LiarOne.Exec
