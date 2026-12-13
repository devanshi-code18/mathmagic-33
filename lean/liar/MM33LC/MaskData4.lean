import MM33LC.MaskCert

namespace MM33LC.MaskCert.Data4

-- Generated from T3; all rows are checked by Lean.
def rows : Rows 3 := [
  (maskOf 3 0, ⟨(0), .zero ⟨(0,1), by decide⟩ (permOf ![1,0,2,3] ![1,0,2,3] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2, ⟨(1), .zero ⟨(0,2), by decide⟩ (permOf ![2,0,1,3] ![1,2,0,3] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 6, ⟨(2), .zero ⟨(1,2), by decide⟩ (permOf ![0,2,1,3] ![0,2,1,3] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 66, ⟨(2), .zero ⟨(1,3), by decide⟩ (permOf ![0,3,1,2] ![0,2,3,1] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 70, ⟨(3), .zero ⟨(1,3), by decide⟩ (permOf ![0,3,1,2] ![0,2,3,1] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 74, ⟨(2), .zero ⟨(1,3), by decide⟩ (permOf ![0,3,1,2] ![0,2,3,1] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 78, ⟨(3), .zero ⟨(1,3), by decide⟩ (permOf ![0,3,1,2] ![0,2,3,1] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 194, ⟨(3), .zero ⟨(2,3), by decide⟩ (permOf ![0,1,3,2] ![0,1,3,2] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 198, ⟨(4), .zero ⟨(2,3), by decide⟩ (permOf ![0,1,3,2] ![0,1,3,2] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 202, ⟨(4), .zero ⟨(2,3), by decide⟩ (permOf ![0,1,3,2] ![0,1,3,2] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 206, ⟨(4), .zero ⟨(2,3), by decide⟩ (permOf ![0,1,3,2] ![0,1,3,2] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2054, ⟨(1), .zero ⟨(1,2), by decide⟩ (permOf ![0,2,1,3] ![0,2,1,3] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2058, ⟨(0), .zero ⟨(0,2), by decide⟩ (permOf ![2,0,1,3] ![1,2,0,3] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2062, ⟨(2), .zero ⟨(1,2), by decide⟩ (permOf ![0,2,1,3] ![0,2,1,3] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2116, ⟨(3), .zero ⟨(0,1), by decide⟩ (permOf ![1,0,2,3] ![1,0,2,3] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2118, ⟨(4), .positive (permOf ![2,0,1] ![1,2,0] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2120, ⟨(1), .zero ⟨(0,1), by decide⟩ (permOf ![1,0,2,3] ![1,0,2,3] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2122, ⟨(3), .positive (permOf ![1,0,2] ![1,0,2] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2124, ⟨(4), .zero ⟨(0,1), by decide⟩ (permOf ![1,0,2,3] ![1,0,2,3] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2126, ⟨(5), .positive (permOf ![2,0,1] ![1,2,0] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2178, ⟨(2), .zero ⟨(0,2), by decide⟩ (permOf ![2,0,1,3] ![1,2,0,3] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2182, ⟨(3), .zero ⟨(1,2), by decide⟩ (permOf ![0,2,1,3] ![0,2,1,3] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2186, ⟨(3), .zero ⟨(0,2), by decide⟩ (permOf ![2,0,1,3] ![1,2,0,3] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2190, ⟨(4), .zero ⟨(1,2), by decide⟩ (permOf ![0,2,1,3] ![0,2,1,3] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2240, ⟨(1), .zero ⟨(0,2), by decide⟩ (permOf ![1,2,0,3] ![2,0,1,3] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2242, ⟨(4), .positive (permOf ![0,1,2] ![0,1,2] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2244, ⟨(2), .zero ⟨(0,1), by decide⟩ (permOf ![1,0,2,3] ![1,0,2,3] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2246, ⟨(5), .positive (permOf ![0,1,2] ![0,1,2] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2248, ⟨(2), .zero ⟨(0,1), by decide⟩ (permOf ![1,0,2,3] ![1,0,2,3] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2250, ⟨(5), .positive (permOf ![0,1,2] ![0,1,2] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2252, ⟨(2), .zero ⟨(0,1), by decide⟩ (permOf ![1,0,2,3] ![1,0,2,3] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩),
  (maskOf 3 2254, ⟨(5), .positive (permOf ![0,1,2] ![0,1,2] (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide))⟩)
]

end MM33LC.MaskCert.Data4
