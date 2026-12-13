import MM33LCEval.LiarOneExec

/-! Executable all-e board policy (untrusted; only the checks are evaluated).

Ford–Johnson, then: while every adjacent net margin of the current order is positive, re-play an
adjacent pair of least margin (ties by hard-first priority: larger board depth first, then the
earlier cut); when a margin reaches zero, identify the Ferrers board at that cut with the table's
optimal decision tree (its cells have zero margin), merge, and continue. After the horizon, output
the current order. -/
namespace MM33LC.LiarOne.Exec

variable (n : ℕ)

/-- Net margin of `x` over `y` (wins minus losses). -/
def orientM (mg : Array Int) (x y : ℕ) : Int :=
  if x < y then mg.getD (x * (n+2) + y) 0 else -(mg.getD (y * (n+2) + x) 0)

def bumpM (mg : Array Int) (x y : ℕ) (xw : Bool) : Array Int :=
  let d : Int := if xw then 1 else -1
  if x < y then mg.modify (x * (n+2) + y) (· + d) else mg.modify (y * (n+2) + x) (· - d)

/-- Board rows at cut `c` of the best-first order `π`, from the nonzero margins. -/
def shapeM (π : List ℕ) (mg : Array Int) (c : ℕ) : List ℕ :=
  let K := n + 2
  let rows := (List.range c).foldl (fun (st : List ℕ × ℕ) i =>
    let a := c - 1 - i
    let r := (List.range (K - c)).foldl (fun r jj =>
      let b := c + jj
      if (a + 1 = c ∧ b = c) then r
      else if orientM n mg (π.getD a 0) (π.getD b 0) ≠ 0 then min r jj else r) st.2
    (st.1 ++ [r], r)) ([], K - c)
  rows.1.takeWhile (· > 0)

def prioM (tbl : Table) (π : List ℕ) (mg : Array Int) : List ℕ :=
  let cuts := (List.range (n+1)).map (· + 1)
  let scored := cuts.map fun c => (c, ((tbl.get? (shapeM n π mg c)).map Prod.snd).getD 0)
  (scored.mergeSort fun a b => decide (b.2 < a.2 ∨ (a.2 = b.2 ∧ a.1 ≤ b.1))).map Prod.fst

/-- First cut (in priority order) of least adjacent margin. -/
def chooseCut (π : List ℕ) (mg : Array Int) (prio : List ℕ) : ℕ :=
  (prio.foldl (fun (best : Option (ℕ × Int)) c =>
    let v := orientM n mg (π.getD (c-1) 0) (π.getD c 0)
    match best with
    | none => some (c, v)
    | some (c0, v0) => if v < v0 then some (c, v) else some (c0, v0)) none).elim 1 Prod.fst

def leafOf (π : List ℕ) : LTree (n+2) := .leaf (ranksOf n (posOf n π))

/-- One game per call; `pend` is the remaining board tree of a zero phase at cut `c`. -/
def stepB (tbl : Table) : ℕ → List ℕ → Array Int → Option (ℕ × ZTree) → List ℕ → LTree (n+2)
  | 0, π, _, pend, _ =>
    match pend with
    | some (c, .leaf μ) => leafOf n (merge π c μ)
    | _ => leafOf n π
  | f+1, π, mg, pend, prio =>
    match pend with
    | some (c, .leaf μ) =>
      let π' := merge π c μ
      let prio' := prioM n tbl π' mg
      let c' := chooseCut n π' mg prio'
      let x := π'.getD (c'-1) 0
      let y := π'.getD c' 0
      cmp n x y [] fun xw _ =>
        let mg' := bumpM n mg x y xw
        if orientM n mg' x y > 0 then stepB tbl f π' mg' none prio'
        else match tbl.get? (shapeM n π' mg' c') with
          | some (z, _) => stepB tbl f π' mg' (some (c', z)) prio'
          | none => .leaf []
    | some (c, .ask i j yes no) =>
      let u := π.getD (c-1-i) 0
      let v := π.getD (c+j) 0
      cmp n u v [] fun uw _ =>
        stepB tbl f π (bumpM n mg u v uw) (some (c, if uw then no else yes)) prio
    | none =>
      let c' := chooseCut n π mg prio
      let x := π.getD (c'-1) 0
      let y := π.getD c' 0
      cmp n x y [] fun xw _ =>
        let mg' := bumpM n mg x y xw
        if orientM n mg' x y > 0 then stepB tbl f π mg' none prio
        else match tbl.get? (shapeM n π mg' c') with
          | some (z, _) => stepB tbl f π mg' (some (c', z)) prio
          | none => .leaf []

/-- Margins after the noiseless phase: each logged pair counts once for the better of the two in `π`. -/
def marginsOf (π : List ℕ) (log : Log) : Array Int :=
  let pos := posOf n π
  log.foldl (fun mg pr =>
    let x := pr.1
    let y := pr.2
    bumpM n mg x y (decide (pos.getD x 0 < pos.getD y 0))) (Array.replicate ((n+2)*(n+2)) 0)

/-- The board policy with horizon `N`. -/
def boardStrategy (tbl : Table) (N : ℕ) : LTree (n+2) :=
  fj n (n+2) (List.range (n+2)) [] fun π log =>
    let mg := marginsOf n π log
    stepB n tbl (N - log.length) π mg none (prioM n tbl π mg)

end MM33LC.LiarOne.Exec
