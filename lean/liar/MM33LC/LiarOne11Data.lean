import MM33LCEval.LiarOneExec

/-! Board decision-tree table for the eleven-player one-lie check (untrusted input). -/
namespace MM33LC.LiarOne
open Exec

def table11 : Table := buildTable (include_str "liarone/zl11.txt")

end MM33LC.LiarOne
