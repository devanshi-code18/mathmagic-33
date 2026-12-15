module

public import G17M.Data.G11m.T
public import G17M.Data.G11m.X0
meta import G17MCore.AllPairs
meta import G17M.Data.G11m.T

/-! Shards 28..65 of the sharded refutation `g11m` (data: certs/g11m/s<k>.info, .neg; private). -/

namespace NoisyTournament.LB.G17

/-- Shard 28: top entry 54 (claim `f < 17`), 256 entries. -/
def g11mS28info : String := include_str "../../../certs/g11m/s28.info"
def g11mS28tab : InfoTab3 := parseInfoTab3 11 g11mS28info
def g11mS28cert : String := include_str "../../../certs/g11m/s28.neg"
theorem g11mS28_head :
    shardHeadOK (g11mTtab.look 54).1 (g11mTtab.look 54).2 g11mS28tab.look 256 = true := by
  native_decide
theorem g11mS28_part :
    partOKPA 11 g11mS28tab.look 256 parseNLine32 g11mS28cert 0 256 = true := by native_decide
public theorem g11mS28 : ¬ canReach (extA 11 (g11mTtab.look 54).2) (g11mTtab.look 54).1 :=
  shard_soundA (by norm_num) g11mS28_head [(0, 256)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS28_part⟩
    nomatch hp)

/-- Shard 29: top entry 55 (claim `f < 17`), 224 entries. -/
def g11mS29info : String := include_str "../../../certs/g11m/s29.info"
def g11mS29tab : InfoTab3 := parseInfoTab3 11 g11mS29info
def g11mS29cert : String := include_str "../../../certs/g11m/s29.neg"
theorem g11mS29_head :
    shardHeadOK (g11mTtab.look 55).1 (g11mTtab.look 55).2 g11mS29tab.look 224 = true := by
  native_decide
theorem g11mS29_part :
    partOKPA 11 g11mS29tab.look 224 parseNLine32 g11mS29cert 0 224 = true := by native_decide
public theorem g11mS29 : ¬ canReach (extA 11 (g11mTtab.look 55).2) (g11mTtab.look 55).1 :=
  shard_soundA (by norm_num) g11mS29_head [(0, 224)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS29_part⟩
    nomatch hp)

/-- Shard 30: top entry 58 (claim `f < 17`), 77 entries. -/
def g11mS30info : String := include_str "../../../certs/g11m/s30.info"
def g11mS30tab : InfoTab3 := parseInfoTab3 11 g11mS30info
def g11mS30cert : String := include_str "../../../certs/g11m/s30.neg"
theorem g11mS30_head :
    shardHeadOK (g11mTtab.look 58).1 (g11mTtab.look 58).2 g11mS30tab.look 77 = true := by
  native_decide
theorem g11mS30_part :
    partOKPA 11 g11mS30tab.look 77 parseNLine32 g11mS30cert 0 77 = true := by native_decide
public theorem g11mS30 : ¬ canReach (extA 11 (g11mTtab.look 58).2) (g11mTtab.look 58).1 :=
  shard_soundA (by norm_num) g11mS30_head [(0, 77)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS30_part⟩
    nomatch hp)

/-- Shard 31: top entry 59 (claim `f < 17`), 213 entries. -/
def g11mS31info : String := include_str "../../../certs/g11m/s31.info"
def g11mS31tab : InfoTab3 := parseInfoTab3 11 g11mS31info
def g11mS31cert : String := include_str "../../../certs/g11m/s31.neg"
theorem g11mS31_head :
    shardHeadOK (g11mTtab.look 59).1 (g11mTtab.look 59).2 g11mS31tab.look 213 = true := by
  native_decide
theorem g11mS31_part :
    partOKPA 11 g11mS31tab.look 213 parseNLine32 g11mS31cert 0 213 = true := by native_decide
public theorem g11mS31 : ¬ canReach (extA 11 (g11mTtab.look 59).2) (g11mTtab.look 59).1 :=
  shard_soundA (by norm_num) g11mS31_head [(0, 213)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS31_part⟩
    nomatch hp)

/-- Shard 32: top entry 60 (claim `f < 17`), 21 entries. -/
def g11mS32info : String := include_str "../../../certs/g11m/s32.info"
def g11mS32tab : InfoTab3 := parseInfoTab3 11 g11mS32info
def g11mS32cert : String := include_str "../../../certs/g11m/s32.neg"
theorem g11mS32_head :
    shardHeadOK (g11mTtab.look 60).1 (g11mTtab.look 60).2 g11mS32tab.look 21 = true := by
  native_decide
theorem g11mS32_part :
    partOKPA 11 g11mS32tab.look 21 parseNLine32 g11mS32cert 0 21 = true := by native_decide
public theorem g11mS32 : ¬ canReach (extA 11 (g11mTtab.look 60).2) (g11mTtab.look 60).1 :=
  shard_soundA (by norm_num) g11mS32_head [(0, 21)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS32_part⟩
    nomatch hp)

/-- Shard 33: top entry 61 (claim `f < 17`), 2 entries. -/
def g11mS33info : String := include_str "../../../certs/g11m/s33.info"
def g11mS33tab : InfoTab3 := parseInfoTab3 11 g11mS33info
def g11mS33cert : String := include_str "../../../certs/g11m/s33.neg"
theorem g11mS33_head :
    shardHeadOK (g11mTtab.look 61).1 (g11mTtab.look 61).2 g11mS33tab.look 2 = true := by
  native_decide
theorem g11mS33_part :
    partOKPA 11 g11mS33tab.look 2 parseNLine32 g11mS33cert 0 2 = true := by native_decide
public theorem g11mS33 : ¬ canReach (extA 11 (g11mTtab.look 61).2) (g11mTtab.look 61).1 :=
  shard_soundA (by norm_num) g11mS33_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS33_part⟩
    nomatch hp)

/-- Shard 34: top entry 62 (claim `f < 17`), 2 entries. -/
def g11mS34info : String := include_str "../../../certs/g11m/s34.info"
def g11mS34tab : InfoTab3 := parseInfoTab3 11 g11mS34info
def g11mS34cert : String := include_str "../../../certs/g11m/s34.neg"
theorem g11mS34_head :
    shardHeadOK (g11mTtab.look 62).1 (g11mTtab.look 62).2 g11mS34tab.look 2 = true := by
  native_decide
theorem g11mS34_part :
    partOKPA 11 g11mS34tab.look 2 parseNLine32 g11mS34cert 0 2 = true := by native_decide
public theorem g11mS34 : ¬ canReach (extA 11 (g11mTtab.look 62).2) (g11mTtab.look 62).1 :=
  shard_soundA (by norm_num) g11mS34_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS34_part⟩
    nomatch hp)

/-- Shard 35: top entry 63 (claim `f < 17`), 21 entries. -/
def g11mS35info : String := include_str "../../../certs/g11m/s35.info"
def g11mS35tab : InfoTab3 := parseInfoTab3 11 g11mS35info
def g11mS35cert : String := include_str "../../../certs/g11m/s35.neg"
theorem g11mS35_head :
    shardHeadOK (g11mTtab.look 63).1 (g11mTtab.look 63).2 g11mS35tab.look 21 = true := by
  native_decide
theorem g11mS35_part :
    partOKPA 11 g11mS35tab.look 21 parseNLine32 g11mS35cert 0 21 = true := by native_decide
public theorem g11mS35 : ¬ canReach (extA 11 (g11mTtab.look 63).2) (g11mTtab.look 63).1 :=
  shard_soundA (by norm_num) g11mS35_head [(0, 21)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS35_part⟩
    nomatch hp)

/-- Shard 36: top entry 64 (claim `f < 17`), 40 entries. -/
def g11mS36info : String := include_str "../../../certs/g11m/s36.info"
def g11mS36tab : InfoTab3 := parseInfoTab3 11 g11mS36info
def g11mS36cert : String := include_str "../../../certs/g11m/s36.neg"
theorem g11mS36_head :
    shardHeadOK (g11mTtab.look 64).1 (g11mTtab.look 64).2 g11mS36tab.look 40 = true := by
  native_decide
theorem g11mS36_part :
    partOKPA 11 g11mS36tab.look 40 parseNLine32 g11mS36cert 0 40 = true := by native_decide
public theorem g11mS36 : ¬ canReach (extA 11 (g11mTtab.look 64).2) (g11mTtab.look 64).1 :=
  shard_soundA (by norm_num) g11mS36_head [(0, 40)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS36_part⟩
    nomatch hp)

/-- Shard 37: top entry 65 (claim `f < 17`), 116 entries. -/
def g11mS37info : String := include_str "../../../certs/g11m/s37.info"
def g11mS37tab : InfoTab3 := parseInfoTab3 11 g11mS37info
def g11mS37cert : String := include_str "../../../certs/g11m/s37.neg"
theorem g11mS37_head :
    shardHeadOK (g11mTtab.look 65).1 (g11mTtab.look 65).2 g11mS37tab.look 116 = true := by
  native_decide
theorem g11mS37_part :
    partOKPA 11 g11mS37tab.look 116 parseNLine32 g11mS37cert 0 116 = true := by native_decide
public theorem g11mS37 : ¬ canReach (extA 11 (g11mTtab.look 65).2) (g11mTtab.look 65).1 :=
  shard_soundA (by norm_num) g11mS37_head [(0, 116)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS37_part⟩
    nomatch hp)

/-- Shard 38: top entry 66 (claim `f < 17`), 97 entries. -/
def g11mS38info : String := include_str "../../../certs/g11m/s38.info"
def g11mS38tab : InfoTab3 := parseInfoTab3 11 g11mS38info
def g11mS38cert : String := include_str "../../../certs/g11m/s38.neg"
theorem g11mS38_head :
    shardHeadOK (g11mTtab.look 66).1 (g11mTtab.look 66).2 g11mS38tab.look 97 = true := by
  native_decide
theorem g11mS38_part :
    partOKPA 11 g11mS38tab.look 97 parseNLine32 g11mS38cert 0 97 = true := by native_decide
public theorem g11mS38 : ¬ canReach (extA 11 (g11mTtab.look 66).2) (g11mTtab.look 66).1 :=
  shard_soundA (by norm_num) g11mS38_head [(0, 97)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS38_part⟩
    nomatch hp)

/-- Shard 39: top entry 67 (claim `f < 17`), 16 entries. -/
def g11mS39info : String := include_str "../../../certs/g11m/s39.info"
def g11mS39tab : InfoTab3 := parseInfoTab3 11 g11mS39info
def g11mS39cert : String := include_str "../../../certs/g11m/s39.neg"
theorem g11mS39_head :
    shardHeadOK (g11mTtab.look 67).1 (g11mTtab.look 67).2 g11mS39tab.look 16 = true := by
  native_decide
theorem g11mS39_part :
    partOKPA 11 g11mS39tab.look 16 parseNLine32 g11mS39cert 0 16 = true := by native_decide
public theorem g11mS39 : ¬ canReach (extA 11 (g11mTtab.look 67).2) (g11mTtab.look 67).1 :=
  shard_soundA (by norm_num) g11mS39_head [(0, 16)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS39_part⟩
    nomatch hp)

/-- Shard 40: top entry 68 (claim `f < 17`), 14 entries. -/
def g11mS40info : String := include_str "../../../certs/g11m/s40.info"
def g11mS40tab : InfoTab3 := parseInfoTab3 11 g11mS40info
def g11mS40cert : String := include_str "../../../certs/g11m/s40.neg"
theorem g11mS40_head :
    shardHeadOK (g11mTtab.look 68).1 (g11mTtab.look 68).2 g11mS40tab.look 14 = true := by
  native_decide
theorem g11mS40_part :
    partOKPA 11 g11mS40tab.look 14 parseNLine32 g11mS40cert 0 14 = true := by native_decide
public theorem g11mS40 : ¬ canReach (extA 11 (g11mTtab.look 68).2) (g11mTtab.look 68).1 :=
  shard_soundA (by norm_num) g11mS40_head [(0, 14)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS40_part⟩
    nomatch hp)

/-- Shard 41: top entry 69 (claim `f < 17`), 29 entries. -/
def g11mS41info : String := include_str "../../../certs/g11m/s41.info"
def g11mS41tab : InfoTab3 := parseInfoTab3 11 g11mS41info
def g11mS41cert : String := include_str "../../../certs/g11m/s41.neg"
theorem g11mS41_head :
    shardHeadOK (g11mTtab.look 69).1 (g11mTtab.look 69).2 g11mS41tab.look 29 = true := by
  native_decide
theorem g11mS41_part :
    partOKPA 11 g11mS41tab.look 29 parseNLine32 g11mS41cert 0 29 = true := by native_decide
public theorem g11mS41 : ¬ canReach (extA 11 (g11mTtab.look 69).2) (g11mTtab.look 69).1 :=
  shard_soundA (by norm_num) g11mS41_head [(0, 29)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS41_part⟩
    nomatch hp)

/-- Shard 42: top entry 70 (claim `f < 17`), 34 entries. -/
def g11mS42info : String := include_str "../../../certs/g11m/s42.info"
def g11mS42tab : InfoTab3 := parseInfoTab3 11 g11mS42info
def g11mS42cert : String := include_str "../../../certs/g11m/s42.neg"
theorem g11mS42_head :
    shardHeadOK (g11mTtab.look 70).1 (g11mTtab.look 70).2 g11mS42tab.look 34 = true := by
  native_decide
theorem g11mS42_part :
    partOKPA 11 g11mS42tab.look 34 parseNLine32 g11mS42cert 0 34 = true := by native_decide
public theorem g11mS42 : ¬ canReach (extA 11 (g11mTtab.look 70).2) (g11mTtab.look 70).1 :=
  shard_soundA (by norm_num) g11mS42_head [(0, 34)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS42_part⟩
    nomatch hp)

/-- Shard 43: top entry 71 (claim `f < 17`), 138 entries. -/
def g11mS43info : String := include_str "../../../certs/g11m/s43.info"
def g11mS43tab : InfoTab3 := parseInfoTab3 11 g11mS43info
def g11mS43cert : String := include_str "../../../certs/g11m/s43.neg"
theorem g11mS43_head :
    shardHeadOK (g11mTtab.look 71).1 (g11mTtab.look 71).2 g11mS43tab.look 138 = true := by
  native_decide
theorem g11mS43_part :
    partOKPA 11 g11mS43tab.look 138 parseNLine32 g11mS43cert 0 138 = true := by native_decide
public theorem g11mS43 : ¬ canReach (extA 11 (g11mTtab.look 71).2) (g11mTtab.look 71).1 :=
  shard_soundA (by norm_num) g11mS43_head [(0, 138)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS43_part⟩
    nomatch hp)

/-- Shard 44: top entry 72 (claim `f < 17`), 2 entries. -/
def g11mS44info : String := include_str "../../../certs/g11m/s44.info"
def g11mS44tab : InfoTab3 := parseInfoTab3 11 g11mS44info
def g11mS44cert : String := include_str "../../../certs/g11m/s44.neg"
theorem g11mS44_head :
    shardHeadOK (g11mTtab.look 72).1 (g11mTtab.look 72).2 g11mS44tab.look 2 = true := by
  native_decide
theorem g11mS44_part :
    partOKPA 11 g11mS44tab.look 2 parseNLine32 g11mS44cert 0 2 = true := by native_decide
public theorem g11mS44 : ¬ canReach (extA 11 (g11mTtab.look 72).2) (g11mTtab.look 72).1 :=
  shard_soundA (by norm_num) g11mS44_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS44_part⟩
    nomatch hp)

/-- Shard 45: top entry 74 (claim `f < 17`), 27 entries. -/
def g11mS45info : String := include_str "../../../certs/g11m/s45.info"
def g11mS45tab : InfoTab3 := parseInfoTab3 11 g11mS45info
def g11mS45cert : String := include_str "../../../certs/g11m/s45.neg"
theorem g11mS45_head :
    shardHeadOK (g11mTtab.look 74).1 (g11mTtab.look 74).2 g11mS45tab.look 27 = true := by
  native_decide
theorem g11mS45_part :
    partOKPA 11 g11mS45tab.look 27 parseNLine32 g11mS45cert 0 27 = true := by native_decide
public theorem g11mS45 : ¬ canReach (extA 11 (g11mTtab.look 74).2) (g11mTtab.look 74).1 :=
  shard_soundA (by norm_num) g11mS45_head [(0, 27)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS45_part⟩
    nomatch hp)

/-- Shard 46: top entry 75 (claim `f < 17`), 11 entries. -/
def g11mS46info : String := include_str "../../../certs/g11m/s46.info"
def g11mS46tab : InfoTab3 := parseInfoTab3 11 g11mS46info
def g11mS46cert : String := include_str "../../../certs/g11m/s46.neg"
theorem g11mS46_head :
    shardHeadOK (g11mTtab.look 75).1 (g11mTtab.look 75).2 g11mS46tab.look 11 = true := by
  native_decide
theorem g11mS46_part :
    partOKPA 11 g11mS46tab.look 11 parseNLine32 g11mS46cert 0 11 = true := by native_decide
public theorem g11mS46 : ¬ canReach (extA 11 (g11mTtab.look 75).2) (g11mTtab.look 75).1 :=
  shard_soundA (by norm_num) g11mS46_head [(0, 11)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS46_part⟩
    nomatch hp)

/-- Shard 47: top entry 76 (claim `f < 17`), 20 entries. -/
def g11mS47info : String := include_str "../../../certs/g11m/s47.info"
def g11mS47tab : InfoTab3 := parseInfoTab3 11 g11mS47info
def g11mS47cert : String := include_str "../../../certs/g11m/s47.neg"
theorem g11mS47_head :
    shardHeadOK (g11mTtab.look 76).1 (g11mTtab.look 76).2 g11mS47tab.look 20 = true := by
  native_decide
theorem g11mS47_part :
    partOKPA 11 g11mS47tab.look 20 parseNLine32 g11mS47cert 0 20 = true := by native_decide
public theorem g11mS47 : ¬ canReach (extA 11 (g11mTtab.look 76).2) (g11mTtab.look 76).1 :=
  shard_soundA (by norm_num) g11mS47_head [(0, 20)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS47_part⟩
    nomatch hp)

/-- Shard 48: top entry 77 (claim `f < 17`), 40 entries. -/
def g11mS48info : String := include_str "../../../certs/g11m/s48.info"
def g11mS48tab : InfoTab3 := parseInfoTab3 11 g11mS48info
def g11mS48cert : String := include_str "../../../certs/g11m/s48.neg"
theorem g11mS48_head :
    shardHeadOK (g11mTtab.look 77).1 (g11mTtab.look 77).2 g11mS48tab.look 40 = true := by
  native_decide
theorem g11mS48_part :
    partOKPA 11 g11mS48tab.look 40 parseNLine32 g11mS48cert 0 40 = true := by native_decide
public theorem g11mS48 : ¬ canReach (extA 11 (g11mTtab.look 77).2) (g11mTtab.look 77).1 :=
  shard_soundA (by norm_num) g11mS48_head [(0, 40)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS48_part⟩
    nomatch hp)

/-- Shard 49: top entry 78 (claim `f < 17`), 116 entries. -/
def g11mS49info : String := include_str "../../../certs/g11m/s49.info"
def g11mS49tab : InfoTab3 := parseInfoTab3 11 g11mS49info
def g11mS49cert : String := include_str "../../../certs/g11m/s49.neg"
theorem g11mS49_head :
    shardHeadOK (g11mTtab.look 78).1 (g11mTtab.look 78).2 g11mS49tab.look 116 = true := by
  native_decide
theorem g11mS49_part :
    partOKPA 11 g11mS49tab.look 116 parseNLine32 g11mS49cert 0 116 = true := by native_decide
public theorem g11mS49 : ¬ canReach (extA 11 (g11mTtab.look 78).2) (g11mTtab.look 78).1 :=
  shard_soundA (by norm_num) g11mS49_head [(0, 116)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS49_part⟩
    nomatch hp)

/-- Shard 50: top entry 79 (claim `f < 17`), 29 entries. -/
def g11mS50info : String := include_str "../../../certs/g11m/s50.info"
def g11mS50tab : InfoTab3 := parseInfoTab3 11 g11mS50info
def g11mS50cert : String := include_str "../../../certs/g11m/s50.neg"
theorem g11mS50_head :
    shardHeadOK (g11mTtab.look 79).1 (g11mTtab.look 79).2 g11mS50tab.look 29 = true := by
  native_decide
theorem g11mS50_part :
    partOKPA 11 g11mS50tab.look 29 parseNLine32 g11mS50cert 0 29 = true := by native_decide
public theorem g11mS50 : ¬ canReach (extA 11 (g11mTtab.look 79).2) (g11mTtab.look 79).1 :=
  shard_soundA (by norm_num) g11mS50_head [(0, 29)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS50_part⟩
    nomatch hp)

/-- Shard 51: top entry 80 (claim `f < 17`), 34 entries. -/
def g11mS51info : String := include_str "../../../certs/g11m/s51.info"
def g11mS51tab : InfoTab3 := parseInfoTab3 11 g11mS51info
def g11mS51cert : String := include_str "../../../certs/g11m/s51.neg"
theorem g11mS51_head :
    shardHeadOK (g11mTtab.look 80).1 (g11mTtab.look 80).2 g11mS51tab.look 34 = true := by
  native_decide
theorem g11mS51_part :
    partOKPA 11 g11mS51tab.look 34 parseNLine32 g11mS51cert 0 34 = true := by native_decide
public theorem g11mS51 : ¬ canReach (extA 11 (g11mTtab.look 80).2) (g11mTtab.look 80).1 :=
  shard_soundA (by norm_num) g11mS51_head [(0, 34)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS51_part⟩
    nomatch hp)

/-- Shard 52: top entry 81 (claim `f < 17`), 128 entries. -/
def g11mS52info : String := include_str "../../../certs/g11m/s52.info"
def g11mS52tab : InfoTab3 := parseInfoTab3 11 g11mS52info
def g11mS52cert : String := include_str "../../../certs/g11m/s52.neg"
theorem g11mS52_head :
    shardHeadOK (g11mTtab.look 81).1 (g11mTtab.look 81).2 g11mS52tab.look 128 = true := by
  native_decide
theorem g11mS52_part :
    partOKPA 11 g11mS52tab.look 128 parseNLine32 g11mS52cert 0 128 = true := by native_decide
public theorem g11mS52 : ¬ canReach (extA 11 (g11mTtab.look 81).2) (g11mTtab.look 81).1 :=
  shard_soundA (by norm_num) g11mS52_head [(0, 128)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS52_part⟩
    nomatch hp)

/-- Shard 53: top entry 82 (claim `f < 17`), 96 entries. -/
def g11mS53info : String := include_str "../../../certs/g11m/s53.info"
def g11mS53tab : InfoTab3 := parseInfoTab3 11 g11mS53info
def g11mS53cert : String := include_str "../../../certs/g11m/s53.neg"
theorem g11mS53_head :
    shardHeadOK (g11mTtab.look 82).1 (g11mTtab.look 82).2 g11mS53tab.look 96 = true := by
  native_decide
theorem g11mS53_part :
    partOKPA 11 g11mS53tab.look 96 parseNLine32 g11mS53cert 0 96 = true := by native_decide
public theorem g11mS53 : ¬ canReach (extA 11 (g11mTtab.look 82).2) (g11mTtab.look 82).1 :=
  shard_soundA (by norm_num) g11mS53_head [(0, 96)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS53_part⟩
    nomatch hp)

/-- Shard 54: top entry 83 (claim `f < 17`), 16 entries. -/
def g11mS54info : String := include_str "../../../certs/g11m/s54.info"
def g11mS54tab : InfoTab3 := parseInfoTab3 11 g11mS54info
def g11mS54cert : String := include_str "../../../certs/g11m/s54.neg"
theorem g11mS54_head :
    shardHeadOK (g11mTtab.look 83).1 (g11mTtab.look 83).2 g11mS54tab.look 16 = true := by
  native_decide
theorem g11mS54_part :
    partOKPA 11 g11mS54tab.look 16 parseNLine32 g11mS54cert 0 16 = true := by native_decide
public theorem g11mS54 : ¬ canReach (extA 11 (g11mTtab.look 83).2) (g11mTtab.look 83).1 :=
  shard_soundA (by norm_num) g11mS54_head [(0, 16)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS54_part⟩
    nomatch hp)

/-- Shard 55: top entry 84 (claim `f < 17`), 14 entries. -/
def g11mS55info : String := include_str "../../../certs/g11m/s55.info"
def g11mS55tab : InfoTab3 := parseInfoTab3 11 g11mS55info
def g11mS55cert : String := include_str "../../../certs/g11m/s55.neg"
theorem g11mS55_head :
    shardHeadOK (g11mTtab.look 84).1 (g11mTtab.look 84).2 g11mS55tab.look 14 = true := by
  native_decide
theorem g11mS55_part :
    partOKPA 11 g11mS55tab.look 14 parseNLine32 g11mS55cert 0 14 = true := by native_decide
public theorem g11mS55 : ¬ canReach (extA 11 (g11mTtab.look 84).2) (g11mTtab.look 84).1 :=
  shard_soundA (by norm_num) g11mS55_head [(0, 14)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS55_part⟩
    nomatch hp)

/-- Shard 56: top entry 85 (claim `f < 17`), 2 entries. -/
def g11mS56info : String := include_str "../../../certs/g11m/s56.info"
def g11mS56tab : InfoTab3 := parseInfoTab3 11 g11mS56info
def g11mS56cert : String := include_str "../../../certs/g11m/s56.neg"
theorem g11mS56_head :
    shardHeadOK (g11mTtab.look 85).1 (g11mTtab.look 85).2 g11mS56tab.look 2 = true := by
  native_decide
theorem g11mS56_part :
    partOKPA 11 g11mS56tab.look 2 parseNLine32 g11mS56cert 0 2 = true := by native_decide
public theorem g11mS56 : ¬ canReach (extA 11 (g11mTtab.look 85).2) (g11mTtab.look 85).1 :=
  shard_soundA (by norm_num) g11mS56_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS56_part⟩
    nomatch hp)

/-- Shard 57: top entry 87 (claim `f < 17`), 27 entries. -/
def g11mS57info : String := include_str "../../../certs/g11m/s57.info"
def g11mS57tab : InfoTab3 := parseInfoTab3 11 g11mS57info
def g11mS57cert : String := include_str "../../../certs/g11m/s57.neg"
theorem g11mS57_head :
    shardHeadOK (g11mTtab.look 87).1 (g11mTtab.look 87).2 g11mS57tab.look 27 = true := by
  native_decide
theorem g11mS57_part :
    partOKPA 11 g11mS57tab.look 27 parseNLine32 g11mS57cert 0 27 = true := by native_decide
public theorem g11mS57 : ¬ canReach (extA 11 (g11mTtab.look 87).2) (g11mTtab.look 87).1 :=
  shard_soundA (by norm_num) g11mS57_head [(0, 27)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS57_part⟩
    nomatch hp)

/-- Shard 58: top entry 88 (claim `f < 17`), 12 entries. -/
def g11mS58info : String := include_str "../../../certs/g11m/s58.info"
def g11mS58tab : InfoTab3 := parseInfoTab3 11 g11mS58info
def g11mS58cert : String := include_str "../../../certs/g11m/s58.neg"
theorem g11mS58_head :
    shardHeadOK (g11mTtab.look 88).1 (g11mTtab.look 88).2 g11mS58tab.look 12 = true := by
  native_decide
theorem g11mS58_part :
    partOKPA 11 g11mS58tab.look 12 parseNLine32 g11mS58cert 0 12 = true := by native_decide
public theorem g11mS58 : ¬ canReach (extA 11 (g11mTtab.look 88).2) (g11mTtab.look 88).1 :=
  shard_soundA (by norm_num) g11mS58_head [(0, 12)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS58_part⟩
    nomatch hp)

/-- Shard 59: top entry 89 (claim `f < 17`), 77 entries. -/
def g11mS59info : String := include_str "../../../certs/g11m/s59.info"
def g11mS59tab : InfoTab3 := parseInfoTab3 11 g11mS59info
def g11mS59cert : String := include_str "../../../certs/g11m/s59.neg"
theorem g11mS59_head :
    shardHeadOK (g11mTtab.look 89).1 (g11mTtab.look 89).2 g11mS59tab.look 77 = true := by
  native_decide
theorem g11mS59_part :
    partOKPA 11 g11mS59tab.look 77 parseNLine32 g11mS59cert 0 77 = true := by native_decide
public theorem g11mS59 : ¬ canReach (extA 11 (g11mTtab.look 89).2) (g11mTtab.look 89).1 :=
  shard_soundA (by norm_num) g11mS59_head [(0, 77)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS59_part⟩
    nomatch hp)

/-- Shard 60: top entry 90 (claim `f < 17`), 262 entries. -/
def g11mS60info : String := include_str "../../../certs/g11m/s60.info"
def g11mS60tab : InfoTab3 := parseInfoTab3 11 g11mS60info
def g11mS60cert : String := include_str "../../../certs/g11m/s60.neg"
theorem g11mS60_head :
    shardHeadOK (g11mTtab.look 90).1 (g11mTtab.look 90).2 g11mS60tab.look 262 = true := by
  native_decide
theorem g11mS60_part :
    partOKPA 11 g11mS60tab.look 262 parseNLine32 g11mS60cert 0 262 = true := by native_decide
public theorem g11mS60 : ¬ canReach (extA 11 (g11mTtab.look 90).2) (g11mTtab.look 90).1 :=
  shard_soundA (by norm_num) g11mS60_head [(0, 262)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS60_part⟩
    nomatch hp)

/-- Shard 61: top entry 91 (claim `f < 17`), 21 entries. -/
def g11mS61info : String := include_str "../../../certs/g11m/s61.info"
def g11mS61tab : InfoTab3 := parseInfoTab3 11 g11mS61info
def g11mS61cert : String := include_str "../../../certs/g11m/s61.neg"
theorem g11mS61_head :
    shardHeadOK (g11mTtab.look 91).1 (g11mTtab.look 91).2 g11mS61tab.look 21 = true := by
  native_decide
theorem g11mS61_part :
    partOKPA 11 g11mS61tab.look 21 parseNLine32 g11mS61cert 0 21 = true := by native_decide
public theorem g11mS61 : ¬ canReach (extA 11 (g11mTtab.look 91).2) (g11mTtab.look 91).1 :=
  shard_soundA (by norm_num) g11mS61_head [(0, 21)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS61_part⟩
    nomatch hp)

/-- Shard 62: top entry 92 (claim `f < 17`), 2 entries. -/
def g11mS62info : String := include_str "../../../certs/g11m/s62.info"
def g11mS62tab : InfoTab3 := parseInfoTab3 11 g11mS62info
def g11mS62cert : String := include_str "../../../certs/g11m/s62.neg"
theorem g11mS62_head :
    shardHeadOK (g11mTtab.look 92).1 (g11mTtab.look 92).2 g11mS62tab.look 2 = true := by
  native_decide
theorem g11mS62_part :
    partOKPA 11 g11mS62tab.look 2 parseNLine32 g11mS62cert 0 2 = true := by native_decide
public theorem g11mS62 : ¬ canReach (extA 11 (g11mTtab.look 92).2) (g11mTtab.look 92).1 :=
  shard_soundA (by norm_num) g11mS62_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS62_part⟩
    nomatch hp)

/-- Shard 63: top entry 93 (claim `f < 17`), 2 entries. -/
def g11mS63info : String := include_str "../../../certs/g11m/s63.info"
def g11mS63tab : InfoTab3 := parseInfoTab3 11 g11mS63info
def g11mS63cert : String := include_str "../../../certs/g11m/s63.neg"
theorem g11mS63_head :
    shardHeadOK (g11mTtab.look 93).1 (g11mTtab.look 93).2 g11mS63tab.look 2 = true := by
  native_decide
theorem g11mS63_part :
    partOKPA 11 g11mS63tab.look 2 parseNLine32 g11mS63cert 0 2 = true := by native_decide
public theorem g11mS63 : ¬ canReach (extA 11 (g11mTtab.look 93).2) (g11mTtab.look 93).1 :=
  shard_soundA (by norm_num) g11mS63_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS63_part⟩
    nomatch hp)

/-- Shard 64: top entry 94 (claim `f < 16`), 41 entries. -/
def g11mS64info : String := include_str "../../../certs/g11m/s64.info"
def g11mS64tab : InfoTab3 := parseInfoTab3 11 g11mS64info
def g11mS64cert : String := include_str "../../../certs/g11m/s64.neg"
theorem g11mS64_head :
    shardHeadOK (g11mTtab.look 94).1 (g11mTtab.look 94).2 g11mS64tab.look 41 = true := by
  native_decide
theorem g11mS64_part :
    partOKPA 11 g11mS64tab.look 41 parseNLine32 g11mS64cert 0 41 = true := by native_decide
public theorem g11mS64 : ¬ canReach (extA 11 (g11mTtab.look 94).2) (g11mTtab.look 94).1 :=
  shard_soundA (by norm_num) g11mS64_head [(0, 41)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS64_part⟩
    nomatch hp)

/-- Shard 65: top entry 95 (claim `f < 16`), 120 entries. -/
def g11mS65info : String := include_str "../../../certs/g11m/s65.info"
def g11mS65tab : InfoTab3 := parseInfoTab3 11 g11mS65info
def g11mS65cert : String := include_str "../../../certs/g11m/s65.neg"
theorem g11mS65_head :
    shardHeadOK (g11mTtab.look 95).1 (g11mTtab.look 95).2 g11mS65tab.look 120 = true := by
  native_decide
theorem g11mS65_part :
    partOKPA 11 g11mS65tab.look 120 parseNLine32 g11mS65cert 0 120 = true := by native_decide
public theorem g11mS65 : ¬ canReach (extA 11 (g11mTtab.look 95).2) (g11mTtab.look 95).1 :=
  shard_soundA (by norm_num) g11mS65_head [(0, 120)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS65_part⟩
    nomatch hp)

set_option maxRecDepth 100000 in
/-- Module 1: all its shard roots are refuted. -/
public theorem g11mM1_ok : ∀ i ∈ g11mI1, ¬ canReach (extA 11 (g11mTtab.look i).2) (g11mTtab.look i).1 := by
  unfold g11mI1
  exact List.forall_mem_cons.2 ⟨g11mS28, List.forall_mem_cons.2 ⟨g11mS29, List.forall_mem_cons.2 ⟨g11mS30, List.forall_mem_cons.2 ⟨g11mS31, List.forall_mem_cons.2 ⟨g11mS32, List.forall_mem_cons.2 ⟨g11mS33, List.forall_mem_cons.2 ⟨g11mS34, List.forall_mem_cons.2 ⟨g11mS35, List.forall_mem_cons.2 ⟨g11mS36, List.forall_mem_cons.2 ⟨g11mS37, List.forall_mem_cons.2 ⟨g11mS38, List.forall_mem_cons.2 ⟨g11mS39, List.forall_mem_cons.2 ⟨g11mS40, List.forall_mem_cons.2 ⟨g11mS41, List.forall_mem_cons.2 ⟨g11mS42, List.forall_mem_cons.2 ⟨g11mS43, List.forall_mem_cons.2 ⟨g11mS44, List.forall_mem_cons.2 ⟨g11mS45, List.forall_mem_cons.2 ⟨g11mS46, List.forall_mem_cons.2 ⟨g11mS47, List.forall_mem_cons.2 ⟨g11mS48, List.forall_mem_cons.2 ⟨g11mS49, List.forall_mem_cons.2 ⟨g11mS50, List.forall_mem_cons.2 ⟨g11mS51, List.forall_mem_cons.2 ⟨g11mS52, List.forall_mem_cons.2 ⟨g11mS53, List.forall_mem_cons.2 ⟨g11mS54, List.forall_mem_cons.2 ⟨g11mS55, List.forall_mem_cons.2 ⟨g11mS56, List.forall_mem_cons.2 ⟨g11mS57, List.forall_mem_cons.2 ⟨g11mS58, List.forall_mem_cons.2 ⟨g11mS59, List.forall_mem_cons.2 ⟨g11mS60, List.forall_mem_cons.2 ⟨g11mS61, List.forall_mem_cons.2 ⟨g11mS62, List.forall_mem_cons.2 ⟨g11mS63, List.forall_mem_cons.2 ⟨g11mS64, List.forall_mem_cons.2 ⟨g11mS65, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end NoisyTournament.LB.G17
