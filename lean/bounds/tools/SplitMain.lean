import P3Core.Split
open NoisyTournament.LB.GCert

/-- Standalone runner of the split checker (same functions as the Lean theorems).
Usage: splitcheck K T N info part off len -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [k, t, n, fi, fp, o, l] =>
    let K := k.toNat!; let T := t.toNat!; let N := n.toNat!
    let tab := parseInfoTab K (← IO.FS.readFile fi)
    let head := splitHeadOK K T tab.look N
    let ok := partOK K tab.look N (← IO.FS.readFile fp) o.toNat! l.toNat!
    IO.println s!"head {head} part {ok} (table size {tab.size})"
    return (if head && ok then 0 else 1)
  | _ => IO.println "usage: splitcheck K T N info part off len"; return 2
