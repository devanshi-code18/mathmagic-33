import MM33LCEval.BoardExec

/-! Ferrers-board decision trees for every board shape on ten players (untrusted input). -/
namespace MM33LC.LiarOne
open Exec

def table10all : Table := buildTable (include_str "liarone/zl10all.txt")

end MM33LC.LiarOne
