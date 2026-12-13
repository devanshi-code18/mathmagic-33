import MM33LCEval.LiarOneExec

/-! Board decision-tree table for the ten-player one-lie check (untrusted input). -/
namespace MM33LC.LiarOne
open Exec

def table10 : Table := buildTable (include_str "liarone/zl10.txt")

end MM33LC.LiarOne
