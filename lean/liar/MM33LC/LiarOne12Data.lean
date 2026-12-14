import MM33LCEval.LiarOneExec

/-! Board decision-tree table for the twelve-player one-lie check (untrusted input). -/
namespace MM33LC.LiarOne
open Exec

def table12 : Table := buildTable (include_str "liarone/zl12.txt")

end MM33LC.LiarOne
