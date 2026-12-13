import MM33LC.SortCert

namespace MM33LC

private def c2 := (include_str "trees/S2.tree").toUTF8
private def c3 := (include_str "trees/S3.tree").toUTF8
private def c4 := (include_str "trees/S4.tree").toUTF8
private def c5 := (include_str "trees/S5.tree").toUTF8
private def c6 := (include_str "trees/S6.tree").toUTF8
private def c7 := (include_str "trees/S7.tree").toUTF8
private def c8 := (include_str "trees/S8.tree").toUTF8

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem v2 : SortCert.check 2 1 c2 = true := by decide
private theorem v3 : SortCert.check 3 3 c3 = true := by decide
private theorem v4 : SortCert.check 4 5 c4 = true := by decide
private theorem v5 : SortCert.check 5 7 c5 = true := by decide
private theorem v6 : SortCert.check 6 10 c6 = true := by native_decide
private theorem v7 : SortCert.check 7 13 c7 = true := by native_decide
private theorem v8 : SortCert.check 8 16 c8 = true := by native_decide

theorem S2 : S 2 = 1 := Nat.le_antisymm (SortCert.sound v2) (depth_lt_S_of_factorial 2 0 (by decide))
theorem S3 : S 3 = 3 := Nat.le_antisymm (SortCert.sound v3) (depth_lt_S_of_factorial 3 2 (by decide))
theorem S4 : S 4 = 5 := Nat.le_antisymm (SortCert.sound v4) (depth_lt_S_of_factorial 4 4 (by decide))
theorem S5 : S 5 = 7 := Nat.le_antisymm (SortCert.sound v5) (depth_lt_S_of_factorial 5 6 (by decide))
theorem S6 : S 6 = 10 := Nat.le_antisymm (SortCert.sound v6) (depth_lt_S_of_factorial 6 9 (by decide))
theorem S7 : S 7 = 13 := Nat.le_antisymm (SortCert.sound v7) (depth_lt_S_of_factorial 7 12 (by decide))
theorem S8 : S 8 = 16 := Nat.le_antisymm (SortCert.sound v8) (depth_lt_S_of_factorial 8 15 (by decide))

end MM33LC
