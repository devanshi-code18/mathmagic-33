module

public import G17M.Data.G11m.T
public import G17M.Data.G11m.X1
meta import G17MCore.AllPairs
meta import G17M.Data.G11m.T

/-! Shards 66..105 of the sharded refutation `g11m` (data: certs/g11m/s<k>.info, .neg; private). -/

namespace NoisyTournament.LB.G17

/-- Shard 66: top entry 96 (claim `f < 16`), 109 entries. -/
def g11mS66info : String := include_str "../../../certs/g11m/s66.info"
def g11mS66tab : InfoTab3 := parseInfoTab3 11 g11mS66info
def g11mS66cert : String := include_str "../../../certs/g11m/s66.neg"
theorem g11mS66_head :
    shardHeadOK (g11mTtab.look 96).1 (g11mTtab.look 96).2 g11mS66tab.look 109 = true := by
  native_decide
theorem g11mS66_part :
    partOKPA 11 g11mS66tab.look 109 parseNLine32 g11mS66cert 0 109 = true := by native_decide
public theorem g11mS66 : ¬ canReach (extA 11 (g11mTtab.look 96).2) (g11mTtab.look 96).1 :=
  shard_soundA (by norm_num) g11mS66_head [(0, 109)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS66_part⟩
    nomatch hp)

/-- Shard 67: top entry 97 (claim `f < 16`), 61 entries. -/
def g11mS67info : String := include_str "../../../certs/g11m/s67.info"
def g11mS67tab : InfoTab3 := parseInfoTab3 11 g11mS67info
def g11mS67cert : String := include_str "../../../certs/g11m/s67.neg"
theorem g11mS67_head :
    shardHeadOK (g11mTtab.look 97).1 (g11mTtab.look 97).2 g11mS67tab.look 61 = true := by
  native_decide
theorem g11mS67_part :
    partOKPA 11 g11mS67tab.look 61 parseNLine32 g11mS67cert 0 61 = true := by native_decide
public theorem g11mS67 : ¬ canReach (extA 11 (g11mTtab.look 97).2) (g11mTtab.look 97).1 :=
  shard_soundA (by norm_num) g11mS67_head [(0, 61)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS67_part⟩
    nomatch hp)

/-- Shard 68: top entry 98 (claim `f < 16`), 15 entries. -/
def g11mS68info : String := include_str "../../../certs/g11m/s68.info"
def g11mS68tab : InfoTab3 := parseInfoTab3 11 g11mS68info
def g11mS68cert : String := include_str "../../../certs/g11m/s68.neg"
theorem g11mS68_head :
    shardHeadOK (g11mTtab.look 98).1 (g11mTtab.look 98).2 g11mS68tab.look 15 = true := by
  native_decide
theorem g11mS68_part :
    partOKPA 11 g11mS68tab.look 15 parseNLine32 g11mS68cert 0 15 = true := by native_decide
public theorem g11mS68 : ¬ canReach (extA 11 (g11mTtab.look 98).2) (g11mTtab.look 98).1 :=
  shard_soundA (by norm_num) g11mS68_head [(0, 15)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS68_part⟩
    nomatch hp)

/-- Shard 69: top entry 99 (claim `f < 16`), 20 entries. -/
def g11mS69info : String := include_str "../../../certs/g11m/s69.info"
def g11mS69tab : InfoTab3 := parseInfoTab3 11 g11mS69info
def g11mS69cert : String := include_str "../../../certs/g11m/s69.neg"
theorem g11mS69_head :
    shardHeadOK (g11mTtab.look 99).1 (g11mTtab.look 99).2 g11mS69tab.look 20 = true := by
  native_decide
theorem g11mS69_part :
    partOKPA 11 g11mS69tab.look 20 parseNLine32 g11mS69cert 0 20 = true := by native_decide
public theorem g11mS69 : ¬ canReach (extA 11 (g11mTtab.look 99).2) (g11mTtab.look 99).1 :=
  shard_soundA (by norm_num) g11mS69_head [(0, 20)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS69_part⟩
    nomatch hp)

/-- Shard 70: top entry 100 (claim `f < 16`), 1 entries. -/
def g11mS70info : String := include_str "../../../certs/g11m/s70.info"
def g11mS70tab : InfoTab3 := parseInfoTab3 11 g11mS70info
def g11mS70cert : String := include_str "../../../certs/g11m/s70.neg"
theorem g11mS70_head :
    shardHeadOK (g11mTtab.look 100).1 (g11mTtab.look 100).2 g11mS70tab.look 1 = true := by
  native_decide
theorem g11mS70_part :
    partOKPA 11 g11mS70tab.look 1 parseNLine32 g11mS70cert 0 1 = true := by native_decide
public theorem g11mS70 : ¬ canReach (extA 11 (g11mTtab.look 100).2) (g11mTtab.look 100).1 :=
  shard_soundA (by norm_num) g11mS70_head [(0, 1)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS70_part⟩
    nomatch hp)

/-- Shard 71: top entry 101 (claim `f < 16`), 1 entries. -/
def g11mS71info : String := include_str "../../../certs/g11m/s71.info"
def g11mS71tab : InfoTab3 := parseInfoTab3 11 g11mS71info
def g11mS71cert : String := include_str "../../../certs/g11m/s71.neg"
theorem g11mS71_head :
    shardHeadOK (g11mTtab.look 101).1 (g11mTtab.look 101).2 g11mS71tab.look 1 = true := by
  native_decide
theorem g11mS71_part :
    partOKPA 11 g11mS71tab.look 1 parseNLine32 g11mS71cert 0 1 = true := by native_decide
public theorem g11mS71 : ¬ canReach (extA 11 (g11mTtab.look 101).2) (g11mTtab.look 101).1 :=
  shard_soundA (by norm_num) g11mS71_head [(0, 1)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS71_part⟩
    nomatch hp)

/-- Shard 72: top entry 102 (claim `f < 16`), 1 entries. -/
def g11mS72info : String := include_str "../../../certs/g11m/s72.info"
def g11mS72tab : InfoTab3 := parseInfoTab3 11 g11mS72info
def g11mS72cert : String := include_str "../../../certs/g11m/s72.neg"
theorem g11mS72_head :
    shardHeadOK (g11mTtab.look 102).1 (g11mTtab.look 102).2 g11mS72tab.look 1 = true := by
  native_decide
theorem g11mS72_part :
    partOKPA 11 g11mS72tab.look 1 parseNLine32 g11mS72cert 0 1 = true := by native_decide
public theorem g11mS72 : ¬ canReach (extA 11 (g11mTtab.look 102).2) (g11mTtab.look 102).1 :=
  shard_soundA (by norm_num) g11mS72_head [(0, 1)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS72_part⟩
    nomatch hp)

/-- Shard 73: top entry 103 (claim `f < 16`), 152 entries. -/
def g11mS73info : String := include_str "../../../certs/g11m/s73.info"
def g11mS73tab : InfoTab3 := parseInfoTab3 11 g11mS73info
def g11mS73cert : String := include_str "../../../certs/g11m/s73.neg"
theorem g11mS73_head :
    shardHeadOK (g11mTtab.look 103).1 (g11mTtab.look 103).2 g11mS73tab.look 152 = true := by
  native_decide
theorem g11mS73_part :
    partOKPA 11 g11mS73tab.look 152 parseNLine32 g11mS73cert 0 152 = true := by native_decide
public theorem g11mS73 : ¬ canReach (extA 11 (g11mTtab.look 103).2) (g11mTtab.look 103).1 :=
  shard_soundA (by norm_num) g11mS73_head [(0, 152)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS73_part⟩
    nomatch hp)

/-- Shard 74: top entry 104 (claim `f < 16`), 2 entries. -/
def g11mS74info : String := include_str "../../../certs/g11m/s74.info"
def g11mS74tab : InfoTab3 := parseInfoTab3 11 g11mS74info
def g11mS74cert : String := include_str "../../../certs/g11m/s74.neg"
theorem g11mS74_head :
    shardHeadOK (g11mTtab.look 104).1 (g11mTtab.look 104).2 g11mS74tab.look 2 = true := by
  native_decide
theorem g11mS74_part :
    partOKPA 11 g11mS74tab.look 2 parseNLine32 g11mS74cert 0 2 = true := by native_decide
public theorem g11mS74 : ¬ canReach (extA 11 (g11mTtab.look 104).2) (g11mTtab.look 104).1 :=
  shard_soundA (by norm_num) g11mS74_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS74_part⟩
    nomatch hp)

/-- Shard 75: top entry 105 (claim `f < 16`), 44 entries. -/
def g11mS75info : String := include_str "../../../certs/g11m/s75.info"
def g11mS75tab : InfoTab3 := parseInfoTab3 11 g11mS75info
def g11mS75cert : String := include_str "../../../certs/g11m/s75.neg"
theorem g11mS75_head :
    shardHeadOK (g11mTtab.look 105).1 (g11mTtab.look 105).2 g11mS75tab.look 44 = true := by
  native_decide
theorem g11mS75_part :
    partOKPA 11 g11mS75tab.look 44 parseNLine32 g11mS75cert 0 44 = true := by native_decide
public theorem g11mS75 : ¬ canReach (extA 11 (g11mTtab.look 105).2) (g11mTtab.look 105).1 :=
  shard_soundA (by norm_num) g11mS75_head [(0, 44)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS75_part⟩
    nomatch hp)

/-- Shard 76: top entry 106 (claim `f < 16`), 12 entries. -/
def g11mS76info : String := include_str "../../../certs/g11m/s76.info"
def g11mS76tab : InfoTab3 := parseInfoTab3 11 g11mS76info
def g11mS76cert : String := include_str "../../../certs/g11m/s76.neg"
theorem g11mS76_head :
    shardHeadOK (g11mTtab.look 106).1 (g11mTtab.look 106).2 g11mS76tab.look 12 = true := by
  native_decide
theorem g11mS76_part :
    partOKPA 11 g11mS76tab.look 12 parseNLine32 g11mS76cert 0 12 = true := by native_decide
public theorem g11mS76 : ¬ canReach (extA 11 (g11mTtab.look 106).2) (g11mTtab.look 106).1 :=
  shard_soundA (by norm_num) g11mS76_head [(0, 12)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS76_part⟩
    nomatch hp)

/-- Shard 77: top entry 108 (claim `f < 16`), 21 entries. -/
def g11mS77info : String := include_str "../../../certs/g11m/s77.info"
def g11mS77tab : InfoTab3 := parseInfoTab3 11 g11mS77info
def g11mS77cert : String := include_str "../../../certs/g11m/s77.neg"
theorem g11mS77_head :
    shardHeadOK (g11mTtab.look 108).1 (g11mTtab.look 108).2 g11mS77tab.look 21 = true := by
  native_decide
theorem g11mS77_part :
    partOKPA 11 g11mS77tab.look 21 parseNLine32 g11mS77cert 0 21 = true := by native_decide
public theorem g11mS77 : ¬ canReach (extA 11 (g11mTtab.look 108).2) (g11mTtab.look 108).1 :=
  shard_soundA (by norm_num) g11mS77_head [(0, 21)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS77_part⟩
    nomatch hp)

/-- Shard 78: top entry 109 (claim `f < 16`), 10 entries. -/
def g11mS78info : String := include_str "../../../certs/g11m/s78.info"
def g11mS78tab : InfoTab3 := parseInfoTab3 11 g11mS78info
def g11mS78cert : String := include_str "../../../certs/g11m/s78.neg"
theorem g11mS78_head :
    shardHeadOK (g11mTtab.look 109).1 (g11mTtab.look 109).2 g11mS78tab.look 10 = true := by
  native_decide
theorem g11mS78_part :
    partOKPA 11 g11mS78tab.look 10 parseNLine32 g11mS78cert 0 10 = true := by native_decide
public theorem g11mS78 : ¬ canReach (extA 11 (g11mTtab.look 109).2) (g11mTtab.look 109).1 :=
  shard_soundA (by norm_num) g11mS78_head [(0, 10)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS78_part⟩
    nomatch hp)

/-- Shard 79: top entry 110 (claim `f < 16`), 1 entries. -/
def g11mS79info : String := include_str "../../../certs/g11m/s79.info"
def g11mS79tab : InfoTab3 := parseInfoTab3 11 g11mS79info
def g11mS79cert : String := include_str "../../../certs/g11m/s79.neg"
theorem g11mS79_head :
    shardHeadOK (g11mTtab.look 110).1 (g11mTtab.look 110).2 g11mS79tab.look 1 = true := by
  native_decide
theorem g11mS79_part :
    partOKPA 11 g11mS79tab.look 1 parseNLine32 g11mS79cert 0 1 = true := by native_decide
public theorem g11mS79 : ¬ canReach (extA 11 (g11mTtab.look 110).2) (g11mTtab.look 110).1 :=
  shard_soundA (by norm_num) g11mS79_head [(0, 1)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS79_part⟩
    nomatch hp)

/-- Shard 80: top entry 111 (claim `f < 16`), 2 entries. -/
def g11mS80info : String := include_str "../../../certs/g11m/s80.info"
def g11mS80tab : InfoTab3 := parseInfoTab3 11 g11mS80info
def g11mS80cert : String := include_str "../../../certs/g11m/s80.neg"
theorem g11mS80_head :
    shardHeadOK (g11mTtab.look 111).1 (g11mTtab.look 111).2 g11mS80tab.look 2 = true := by
  native_decide
theorem g11mS80_part :
    partOKPA 11 g11mS80tab.look 2 parseNLine32 g11mS80cert 0 2 = true := by native_decide
public theorem g11mS80 : ¬ canReach (extA 11 (g11mTtab.look 111).2) (g11mTtab.look 111).1 :=
  shard_soundA (by norm_num) g11mS80_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS80_part⟩
    nomatch hp)

/-- Shard 81: top entry 112 (claim `f < 16`), 44 entries. -/
def g11mS81info : String := include_str "../../../certs/g11m/s81.info"
def g11mS81tab : InfoTab3 := parseInfoTab3 11 g11mS81info
def g11mS81cert : String := include_str "../../../certs/g11m/s81.neg"
theorem g11mS81_head :
    shardHeadOK (g11mTtab.look 112).1 (g11mTtab.look 112).2 g11mS81tab.look 44 = true := by
  native_decide
theorem g11mS81_part :
    partOKPA 11 g11mS81tab.look 44 parseNLine32 g11mS81cert 0 44 = true := by native_decide
public theorem g11mS81 : ¬ canReach (extA 11 (g11mTtab.look 112).2) (g11mTtab.look 112).1 :=
  shard_soundA (by norm_num) g11mS81_head [(0, 44)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS81_part⟩
    nomatch hp)

/-- Shard 82: top entry 113 (claim `f < 16`), 166 entries. -/
def g11mS82info : String := include_str "../../../certs/g11m/s82.info"
def g11mS82tab : InfoTab3 := parseInfoTab3 11 g11mS82info
def g11mS82cert : String := include_str "../../../certs/g11m/s82.neg"
theorem g11mS82_head :
    shardHeadOK (g11mTtab.look 113).1 (g11mTtab.look 113).2 g11mS82tab.look 166 = true := by
  native_decide
theorem g11mS82_part :
    partOKPA 11 g11mS82tab.look 166 parseNLine32 g11mS82cert 0 166 = true := by native_decide
public theorem g11mS82 : ¬ canReach (extA 11 (g11mTtab.look 113).2) (g11mTtab.look 113).1 :=
  shard_soundA (by norm_num) g11mS82_head [(0, 166)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS82_part⟩
    nomatch hp)

/-- Shard 83: top entry 114 (claim `f < 16`), 12 entries. -/
def g11mS83info : String := include_str "../../../certs/g11m/s83.info"
def g11mS83tab : InfoTab3 := parseInfoTab3 11 g11mS83info
def g11mS83cert : String := include_str "../../../certs/g11m/s83.neg"
theorem g11mS83_head :
    shardHeadOK (g11mTtab.look 114).1 (g11mTtab.look 114).2 g11mS83tab.look 12 = true := by
  native_decide
theorem g11mS83_part :
    partOKPA 11 g11mS83tab.look 12 parseNLine32 g11mS83cert 0 12 = true := by native_decide
public theorem g11mS83 : ¬ canReach (extA 11 (g11mTtab.look 114).2) (g11mTtab.look 114).1 :=
  shard_soundA (by norm_num) g11mS83_head [(0, 12)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS83_part⟩
    nomatch hp)

/-- Shard 84: top entry 116 (claim `f < 16`), 21 entries. -/
def g11mS84info : String := include_str "../../../certs/g11m/s84.info"
def g11mS84tab : InfoTab3 := parseInfoTab3 11 g11mS84info
def g11mS84cert : String := include_str "../../../certs/g11m/s84.neg"
theorem g11mS84_head :
    shardHeadOK (g11mTtab.look 116).1 (g11mTtab.look 116).2 g11mS84tab.look 21 = true := by
  native_decide
theorem g11mS84_part :
    partOKPA 11 g11mS84tab.look 21 parseNLine32 g11mS84cert 0 21 = true := by native_decide
public theorem g11mS84 : ¬ canReach (extA 11 (g11mTtab.look 116).2) (g11mTtab.look 116).1 :=
  shard_soundA (by norm_num) g11mS84_head [(0, 21)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS84_part⟩
    nomatch hp)

/-- Shard 85: top entry 117 (claim `f < 16`), 11 entries. -/
def g11mS85info : String := include_str "../../../certs/g11m/s85.info"
def g11mS85tab : InfoTab3 := parseInfoTab3 11 g11mS85info
def g11mS85cert : String := include_str "../../../certs/g11m/s85.neg"
theorem g11mS85_head :
    shardHeadOK (g11mTtab.look 117).1 (g11mTtab.look 117).2 g11mS85tab.look 11 = true := by
  native_decide
theorem g11mS85_part :
    partOKPA 11 g11mS85tab.look 11 parseNLine32 g11mS85cert 0 11 = true := by native_decide
public theorem g11mS85 : ¬ canReach (extA 11 (g11mTtab.look 117).2) (g11mTtab.look 117).1 :=
  shard_soundA (by norm_num) g11mS85_head [(0, 11)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS85_part⟩
    nomatch hp)

/-- Shard 86: top entry 118 (claim `f < 16`), 41 entries. -/
def g11mS86info : String := include_str "../../../certs/g11m/s86.info"
def g11mS86tab : InfoTab3 := parseInfoTab3 11 g11mS86info
def g11mS86cert : String := include_str "../../../certs/g11m/s86.neg"
theorem g11mS86_head :
    shardHeadOK (g11mTtab.look 118).1 (g11mTtab.look 118).2 g11mS86tab.look 41 = true := by
  native_decide
theorem g11mS86_part :
    partOKPA 11 g11mS86tab.look 41 parseNLine32 g11mS86cert 0 41 = true := by native_decide
public theorem g11mS86 : ¬ canReach (extA 11 (g11mTtab.look 118).2) (g11mTtab.look 118).1 :=
  shard_soundA (by norm_num) g11mS86_head [(0, 41)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS86_part⟩
    nomatch hp)

/-- Shard 87: top entry 119 (claim `f < 16`), 136 entries. -/
def g11mS87info : String := include_str "../../../certs/g11m/s87.info"
def g11mS87tab : InfoTab3 := parseInfoTab3 11 g11mS87info
def g11mS87cert : String := include_str "../../../certs/g11m/s87.neg"
theorem g11mS87_head :
    shardHeadOK (g11mTtab.look 119).1 (g11mTtab.look 119).2 g11mS87tab.look 136 = true := by
  native_decide
theorem g11mS87_part :
    partOKPA 11 g11mS87tab.look 136 parseNLine32 g11mS87cert 0 136 = true := by native_decide
public theorem g11mS87 : ¬ canReach (extA 11 (g11mTtab.look 119).2) (g11mTtab.look 119).1 :=
  shard_soundA (by norm_num) g11mS87_head [(0, 136)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS87_part⟩
    nomatch hp)

/-- Shard 88: top entry 120 (claim `f < 16`), 62 entries. -/
def g11mS88info : String := include_str "../../../certs/g11m/s88.info"
def g11mS88tab : InfoTab3 := parseInfoTab3 11 g11mS88info
def g11mS88cert : String := include_str "../../../certs/g11m/s88.neg"
theorem g11mS88_head :
    shardHeadOK (g11mTtab.look 120).1 (g11mTtab.look 120).2 g11mS88tab.look 62 = true := by
  native_decide
theorem g11mS88_part :
    partOKPA 11 g11mS88tab.look 62 parseNLine32 g11mS88cert 0 62 = true := by native_decide
public theorem g11mS88 : ¬ canReach (extA 11 (g11mTtab.look 120).2) (g11mTtab.look 120).1 :=
  shard_soundA (by norm_num) g11mS88_head [(0, 62)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS88_part⟩
    nomatch hp)

/-- Shard 89: top entry 121 (claim `f < 16`), 25 entries. -/
def g11mS89info : String := include_str "../../../certs/g11m/s89.info"
def g11mS89tab : InfoTab3 := parseInfoTab3 11 g11mS89info
def g11mS89cert : String := include_str "../../../certs/g11m/s89.neg"
theorem g11mS89_head :
    shardHeadOK (g11mTtab.look 121).1 (g11mTtab.look 121).2 g11mS89tab.look 25 = true := by
  native_decide
theorem g11mS89_part :
    partOKPA 11 g11mS89tab.look 25 parseNLine32 g11mS89cert 0 25 = true := by native_decide
public theorem g11mS89 : ¬ canReach (extA 11 (g11mTtab.look 121).2) (g11mTtab.look 121).1 :=
  shard_soundA (by norm_num) g11mS89_head [(0, 25)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS89_part⟩
    nomatch hp)

/-- Shard 90: top entry 122 (claim `f < 16`), 74 entries. -/
def g11mS90info : String := include_str "../../../certs/g11m/s90.info"
def g11mS90tab : InfoTab3 := parseInfoTab3 11 g11mS90info
def g11mS90cert : String := include_str "../../../certs/g11m/s90.neg"
theorem g11mS90_head :
    shardHeadOK (g11mTtab.look 122).1 (g11mTtab.look 122).2 g11mS90tab.look 74 = true := by
  native_decide
theorem g11mS90_part :
    partOKPA 11 g11mS90tab.look 74 parseNLine32 g11mS90cert 0 74 = true := by native_decide
public theorem g11mS90 : ¬ canReach (extA 11 (g11mTtab.look 122).2) (g11mTtab.look 122).1 :=
  shard_soundA (by norm_num) g11mS90_head [(0, 74)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS90_part⟩
    nomatch hp)

/-- Shard 91: top entry 123 (claim `f < 16`), 20 entries. -/
def g11mS91info : String := include_str "../../../certs/g11m/s91.info"
def g11mS91tab : InfoTab3 := parseInfoTab3 11 g11mS91info
def g11mS91cert : String := include_str "../../../certs/g11m/s91.neg"
theorem g11mS91_head :
    shardHeadOK (g11mTtab.look 123).1 (g11mTtab.look 123).2 g11mS91tab.look 20 = true := by
  native_decide
theorem g11mS91_part :
    partOKPA 11 g11mS91tab.look 20 parseNLine32 g11mS91cert 0 20 = true := by native_decide
public theorem g11mS91 : ¬ canReach (extA 11 (g11mTtab.look 123).2) (g11mTtab.look 123).1 :=
  shard_soundA (by norm_num) g11mS91_head [(0, 20)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS91_part⟩
    nomatch hp)

/-- Shard 92: top entry 124 (claim `f < 16`), 1 entries. -/
def g11mS92info : String := include_str "../../../certs/g11m/s92.info"
def g11mS92tab : InfoTab3 := parseInfoTab3 11 g11mS92info
def g11mS92cert : String := include_str "../../../certs/g11m/s92.neg"
theorem g11mS92_head :
    shardHeadOK (g11mTtab.look 124).1 (g11mTtab.look 124).2 g11mS92tab.look 1 = true := by
  native_decide
theorem g11mS92_part :
    partOKPA 11 g11mS92tab.look 1 parseNLine32 g11mS92cert 0 1 = true := by native_decide
public theorem g11mS92 : ¬ canReach (extA 11 (g11mTtab.look 124).2) (g11mTtab.look 124).1 :=
  shard_soundA (by norm_num) g11mS92_head [(0, 1)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS92_part⟩
    nomatch hp)

/-- Shard 93: top entry 125 (claim `f < 16`), 1 entries. -/
def g11mS93info : String := include_str "../../../certs/g11m/s93.info"
def g11mS93tab : InfoTab3 := parseInfoTab3 11 g11mS93info
def g11mS93cert : String := include_str "../../../certs/g11m/s93.neg"
theorem g11mS93_head :
    shardHeadOK (g11mTtab.look 125).1 (g11mTtab.look 125).2 g11mS93tab.look 1 = true := by
  native_decide
theorem g11mS93_part :
    partOKPA 11 g11mS93tab.look 1 parseNLine32 g11mS93cert 0 1 = true := by native_decide
public theorem g11mS93 : ¬ canReach (extA 11 (g11mTtab.look 125).2) (g11mTtab.look 125).1 :=
  shard_soundA (by norm_num) g11mS93_head [(0, 1)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS93_part⟩
    nomatch hp)

/-- Shard 94: top entry 126 (claim `f < 16`), 39 entries. -/
def g11mS94info : String := include_str "../../../certs/g11m/s94.info"
def g11mS94tab : InfoTab3 := parseInfoTab3 11 g11mS94info
def g11mS94cert : String := include_str "../../../certs/g11m/s94.neg"
theorem g11mS94_head :
    shardHeadOK (g11mTtab.look 126).1 (g11mTtab.look 126).2 g11mS94tab.look 39 = true := by
  native_decide
theorem g11mS94_part :
    partOKPA 11 g11mS94tab.look 39 parseNLine32 g11mS94cert 0 39 = true := by native_decide
public theorem g11mS94 : ¬ canReach (extA 11 (g11mTtab.look 126).2) (g11mTtab.look 126).1 :=
  shard_soundA (by norm_num) g11mS94_head [(0, 39)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS94_part⟩
    nomatch hp)

/-- Shard 95: top entry 127 (claim `f < 16`), 8 entries. -/
def g11mS95info : String := include_str "../../../certs/g11m/s95.info"
def g11mS95tab : InfoTab3 := parseInfoTab3 11 g11mS95info
def g11mS95cert : String := include_str "../../../certs/g11m/s95.neg"
theorem g11mS95_head :
    shardHeadOK (g11mTtab.look 127).1 (g11mTtab.look 127).2 g11mS95tab.look 8 = true := by
  native_decide
theorem g11mS95_part :
    partOKPA 11 g11mS95tab.look 8 parseNLine32 g11mS95cert 0 8 = true := by native_decide
public theorem g11mS95 : ¬ canReach (extA 11 (g11mTtab.look 127).2) (g11mTtab.look 127).1 :=
  shard_soundA (by norm_num) g11mS95_head [(0, 8)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS95_part⟩
    nomatch hp)

/-- Shard 96: top entry 128 (claim `f < 16`), 242 entries. -/
def g11mS96info : String := include_str "../../../certs/g11m/s96.info"
def g11mS96tab : InfoTab3 := parseInfoTab3 11 g11mS96info
def g11mS96cert : String := include_str "../../../certs/g11m/s96.neg"
theorem g11mS96_head :
    shardHeadOK (g11mTtab.look 128).1 (g11mTtab.look 128).2 g11mS96tab.look 242 = true := by
  native_decide
theorem g11mS96_part :
    partOKPA 11 g11mS96tab.look 242 parseNLine32 g11mS96cert 0 242 = true := by native_decide
public theorem g11mS96 : ¬ canReach (extA 11 (g11mTtab.look 128).2) (g11mTtab.look 128).1 :=
  shard_soundA (by norm_num) g11mS96_head [(0, 242)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS96_part⟩
    nomatch hp)

/-- Shard 97: top entry 129 (claim `f < 16`), 39 entries. -/
def g11mS97info : String := include_str "../../../certs/g11m/s97.info"
def g11mS97tab : InfoTab3 := parseInfoTab3 11 g11mS97info
def g11mS97cert : String := include_str "../../../certs/g11m/s97.neg"
theorem g11mS97_head :
    shardHeadOK (g11mTtab.look 129).1 (g11mTtab.look 129).2 g11mS97tab.look 39 = true := by
  native_decide
theorem g11mS97_part :
    partOKPA 11 g11mS97tab.look 39 parseNLine32 g11mS97cert 0 39 = true := by native_decide
public theorem g11mS97 : ¬ canReach (extA 11 (g11mTtab.look 129).2) (g11mTtab.look 129).1 :=
  shard_soundA (by norm_num) g11mS97_head [(0, 39)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS97_part⟩
    nomatch hp)

/-- Shard 98: top entry 130 (claim `f < 16`), 8 entries. -/
def g11mS98info : String := include_str "../../../certs/g11m/s98.info"
def g11mS98tab : InfoTab3 := parseInfoTab3 11 g11mS98info
def g11mS98cert : String := include_str "../../../certs/g11m/s98.neg"
theorem g11mS98_head :
    shardHeadOK (g11mTtab.look 130).1 (g11mTtab.look 130).2 g11mS98tab.look 8 = true := by
  native_decide
theorem g11mS98_part :
    partOKPA 11 g11mS98tab.look 8 parseNLine32 g11mS98cert 0 8 = true := by native_decide
public theorem g11mS98 : ¬ canReach (extA 11 (g11mTtab.look 130).2) (g11mTtab.look 130).1 :=
  shard_soundA (by norm_num) g11mS98_head [(0, 8)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS98_part⟩
    nomatch hp)

/-- Shard 99: top entry 132 (claim `f < 15`), 22 entries. -/
def g11mS99info : String := include_str "../../../certs/g11m/s99.info"
def g11mS99tab : InfoTab3 := parseInfoTab3 11 g11mS99info
def g11mS99cert : String := include_str "../../../certs/g11m/s99.neg"
theorem g11mS99_head :
    shardHeadOK (g11mTtab.look 132).1 (g11mTtab.look 132).2 g11mS99tab.look 22 = true := by
  native_decide
theorem g11mS99_part :
    partOKPA 11 g11mS99tab.look 22 parseNLine32 g11mS99cert 0 22 = true := by native_decide
public theorem g11mS99 : ¬ canReach (extA 11 (g11mTtab.look 132).2) (g11mTtab.look 132).1 :=
  shard_soundA (by norm_num) g11mS99_head [(0, 22)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS99_part⟩
    nomatch hp)

/-- Shard 100: top entry 134 (claim `f < 15`), 12 entries. -/
def g11mS100info : String := include_str "../../../certs/g11m/s100.info"
def g11mS100tab : InfoTab3 := parseInfoTab3 11 g11mS100info
def g11mS100cert : String := include_str "../../../certs/g11m/s100.neg"
theorem g11mS100_head :
    shardHeadOK (g11mTtab.look 134).1 (g11mTtab.look 134).2 g11mS100tab.look 12 = true := by
  native_decide
theorem g11mS100_part :
    partOKPA 11 g11mS100tab.look 12 parseNLine32 g11mS100cert 0 12 = true := by native_decide
public theorem g11mS100 : ¬ canReach (extA 11 (g11mTtab.look 134).2) (g11mTtab.look 134).1 :=
  shard_soundA (by norm_num) g11mS100_head [(0, 12)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS100_part⟩
    nomatch hp)

/-- Shard 101: top entry 135 (claim `f < 15`), 4 entries. -/
def g11mS101info : String := include_str "../../../certs/g11m/s101.info"
def g11mS101tab : InfoTab3 := parseInfoTab3 11 g11mS101info
def g11mS101cert : String := include_str "../../../certs/g11m/s101.neg"
theorem g11mS101_head :
    shardHeadOK (g11mTtab.look 135).1 (g11mTtab.look 135).2 g11mS101tab.look 4 = true := by
  native_decide
theorem g11mS101_part :
    partOKPA 11 g11mS101tab.look 4 parseNLine32 g11mS101cert 0 4 = true := by native_decide
public theorem g11mS101 : ¬ canReach (extA 11 (g11mTtab.look 135).2) (g11mTtab.look 135).1 :=
  shard_soundA (by norm_num) g11mS101_head [(0, 4)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS101_part⟩
    nomatch hp)

/-- Shard 102: top entry 136 (claim `f < 15`), 218 entries. -/
def g11mS102info : String := include_str "../../../certs/g11m/s102.info"
def g11mS102tab : InfoTab3 := parseInfoTab3 11 g11mS102info
def g11mS102cert : String := include_str "../../../certs/g11m/s102.neg"
theorem g11mS102_head :
    shardHeadOK (g11mTtab.look 136).1 (g11mTtab.look 136).2 g11mS102tab.look 218 = true := by
  native_decide
theorem g11mS102_part :
    partOKPA 11 g11mS102tab.look 218 parseNLine32 g11mS102cert 0 218 = true := by native_decide
public theorem g11mS102 : ¬ canReach (extA 11 (g11mTtab.look 136).2) (g11mTtab.look 136).1 :=
  shard_soundA (by norm_num) g11mS102_head [(0, 218)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS102_part⟩
    nomatch hp)

/-- Shard 103: top entry 137 (claim `f < 15`), 22 entries. -/
def g11mS103info : String := include_str "../../../certs/g11m/s103.info"
def g11mS103tab : InfoTab3 := parseInfoTab3 11 g11mS103info
def g11mS103cert : String := include_str "../../../certs/g11m/s103.neg"
theorem g11mS103_head :
    shardHeadOK (g11mTtab.look 137).1 (g11mTtab.look 137).2 g11mS103tab.look 22 = true := by
  native_decide
theorem g11mS103_part :
    partOKPA 11 g11mS103tab.look 22 parseNLine32 g11mS103cert 0 22 = true := by native_decide
public theorem g11mS103 : ¬ canReach (extA 11 (g11mTtab.look 137).2) (g11mTtab.look 137).1 :=
  shard_soundA (by norm_num) g11mS103_head [(0, 22)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS103_part⟩
    nomatch hp)

/-- Shard 104: top entry 138 (claim `f < 15`), 12 entries. -/
def g11mS104info : String := include_str "../../../certs/g11m/s104.info"
def g11mS104tab : InfoTab3 := parseInfoTab3 11 g11mS104info
def g11mS104cert : String := include_str "../../../certs/g11m/s104.neg"
theorem g11mS104_head :
    shardHeadOK (g11mTtab.look 138).1 (g11mTtab.look 138).2 g11mS104tab.look 12 = true := by
  native_decide
theorem g11mS104_part :
    partOKPA 11 g11mS104tab.look 12 parseNLine32 g11mS104cert 0 12 = true := by native_decide
public theorem g11mS104 : ¬ canReach (extA 11 (g11mTtab.look 138).2) (g11mTtab.look 138).1 :=
  shard_soundA (by norm_num) g11mS104_head [(0, 12)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS104_part⟩
    nomatch hp)

/-- Shard 105: top entry 140 (claim `f < 15`), 4 entries. -/
def g11mS105info : String := include_str "../../../certs/g11m/s105.info"
def g11mS105tab : InfoTab3 := parseInfoTab3 11 g11mS105info
def g11mS105cert : String := include_str "../../../certs/g11m/s105.neg"
theorem g11mS105_head :
    shardHeadOK (g11mTtab.look 140).1 (g11mTtab.look 140).2 g11mS105tab.look 4 = true := by
  native_decide
theorem g11mS105_part :
    partOKPA 11 g11mS105tab.look 4 parseNLine32 g11mS105cert 0 4 = true := by native_decide
public theorem g11mS105 : ¬ canReach (extA 11 (g11mTtab.look 140).2) (g11mTtab.look 140).1 :=
  shard_soundA (by norm_num) g11mS105_head [(0, 4)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS105_part⟩
    nomatch hp)

set_option maxRecDepth 100000 in
/-- Module 2: all its shard roots are refuted. -/
public theorem g11mM2_ok : ∀ i ∈ g11mI2, ¬ canReach (extA 11 (g11mTtab.look i).2) (g11mTtab.look i).1 := by
  unfold g11mI2
  exact List.forall_mem_cons.2 ⟨g11mS66, List.forall_mem_cons.2 ⟨g11mS67, List.forall_mem_cons.2 ⟨g11mS68, List.forall_mem_cons.2 ⟨g11mS69, List.forall_mem_cons.2 ⟨g11mS70, List.forall_mem_cons.2 ⟨g11mS71, List.forall_mem_cons.2 ⟨g11mS72, List.forall_mem_cons.2 ⟨g11mS73, List.forall_mem_cons.2 ⟨g11mS74, List.forall_mem_cons.2 ⟨g11mS75, List.forall_mem_cons.2 ⟨g11mS76, List.forall_mem_cons.2 ⟨g11mS77, List.forall_mem_cons.2 ⟨g11mS78, List.forall_mem_cons.2 ⟨g11mS79, List.forall_mem_cons.2 ⟨g11mS80, List.forall_mem_cons.2 ⟨g11mS81, List.forall_mem_cons.2 ⟨g11mS82, List.forall_mem_cons.2 ⟨g11mS83, List.forall_mem_cons.2 ⟨g11mS84, List.forall_mem_cons.2 ⟨g11mS85, List.forall_mem_cons.2 ⟨g11mS86, List.forall_mem_cons.2 ⟨g11mS87, List.forall_mem_cons.2 ⟨g11mS88, List.forall_mem_cons.2 ⟨g11mS89, List.forall_mem_cons.2 ⟨g11mS90, List.forall_mem_cons.2 ⟨g11mS91, List.forall_mem_cons.2 ⟨g11mS92, List.forall_mem_cons.2 ⟨g11mS93, List.forall_mem_cons.2 ⟨g11mS94, List.forall_mem_cons.2 ⟨g11mS95, List.forall_mem_cons.2 ⟨g11mS96, List.forall_mem_cons.2 ⟨g11mS97, List.forall_mem_cons.2 ⟨g11mS98, List.forall_mem_cons.2 ⟨g11mS99, List.forall_mem_cons.2 ⟨g11mS100, List.forall_mem_cons.2 ⟨g11mS101, List.forall_mem_cons.2 ⟨g11mS102, List.forall_mem_cons.2 ⟨g11mS103, List.forall_mem_cons.2 ⟨g11mS104, List.forall_mem_cons.2 ⟨g11mS105, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end NoisyTournament.LB.G17
