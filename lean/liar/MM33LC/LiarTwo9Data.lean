import MM33LCEval.BoardExec

/-! Ferrers-board decision trees for every board shape on nine players (untrusted input). -/
namespace MM33LC.LiarOne
open Exec

def table9all : Table := buildTable (include_str "liarone/zl9all.txt")

end MM33LC.LiarOne
