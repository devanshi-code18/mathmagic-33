module

public import G17M.Data.G11m.T
public import G17M.Data.G11m.X0
meta import G17MCore.AllPairs
meta import G17M.Data.G11m.T

/-! Shards 0..27 of the sharded refutation `g11m` (data: certs/g11m/s<k>.info, .neg; private). -/

namespace NoisyTournament.LB.G17

/-- Shard 0: top entry 9 (claim `f < 21`), 161 entries. -/
def g11mS0info : String := include_str "../../../certs/g11m/s0.info"
def g11mS0tab : InfoTab3 := parseInfoTab3 11 g11mS0info
def g11mS0cert : String := include_str "../../../certs/g11m/s0.neg"
theorem g11mS0_head :
    shardHeadOK (g11mTtab.look 9).1 (g11mTtab.look 9).2 g11mS0tab.look 161 = true := by
  native_decide
theorem g11mS0_part :
    partOKPA 11 g11mS0tab.look 161 parseNLine32 g11mS0cert 0 161 = true := by native_decide
public theorem g11mS0 : ¬ canReach (extA 11 (g11mTtab.look 9).2) (g11mTtab.look 9).1 :=
  shard_soundA (by norm_num) g11mS0_head [(0, 161)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS0_part⟩
    nomatch hp)

/-- Shard 1: top entry 10 (claim `f < 21`), 116 entries. -/
def g11mS1info : String := include_str "../../../certs/g11m/s1.info"
def g11mS1tab : InfoTab3 := parseInfoTab3 11 g11mS1info
def g11mS1cert : String := include_str "../../../certs/g11m/s1.neg"
theorem g11mS1_head :
    shardHeadOK (g11mTtab.look 10).1 (g11mTtab.look 10).2 g11mS1tab.look 116 = true := by
  native_decide
theorem g11mS1_part :
    partOKPA 11 g11mS1tab.look 116 parseNLine32 g11mS1cert 0 116 = true := by native_decide
public theorem g11mS1 : ¬ canReach (extA 11 (g11mTtab.look 10).2) (g11mTtab.look 10).1 :=
  shard_soundA (by norm_num) g11mS1_head [(0, 116)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS1_part⟩
    nomatch hp)

/-- Shard 2: top entry 14 (claim `f < 20`), 160 entries. -/
def g11mS2info : String := include_str "../../../certs/g11m/s2.info"
def g11mS2tab : InfoTab3 := parseInfoTab3 11 g11mS2info
def g11mS2cert : String := include_str "../../../certs/g11m/s2.neg"
theorem g11mS2_head :
    shardHeadOK (g11mTtab.look 14).1 (g11mTtab.look 14).2 g11mS2tab.look 160 = true := by
  native_decide
theorem g11mS2_part :
    partOKPA 11 g11mS2tab.look 160 parseNLine32 g11mS2cert 0 160 = true := by native_decide
public theorem g11mS2 : ¬ canReach (extA 11 (g11mTtab.look 14).2) (g11mTtab.look 14).1 :=
  shard_soundA (by norm_num) g11mS2_head [(0, 160)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS2_part⟩
    nomatch hp)

/-- Shard 3: top entry 15 (claim `f < 20`), 5 entries. -/
def g11mS3info : String := include_str "../../../certs/g11m/s3.info"
def g11mS3tab : InfoTab3 := parseInfoTab3 11 g11mS3info
def g11mS3cert : String := include_str "../../../certs/g11m/s3.neg"
theorem g11mS3_head :
    shardHeadOK (g11mTtab.look 15).1 (g11mTtab.look 15).2 g11mS3tab.look 5 = true := by
  native_decide
theorem g11mS3_part :
    partOKPA 11 g11mS3tab.look 5 parseNLine32 g11mS3cert 0 5 = true := by native_decide
public theorem g11mS3 : ¬ canReach (extA 11 (g11mTtab.look 15).2) (g11mTtab.look 15).1 :=
  shard_soundA (by norm_num) g11mS3_head [(0, 5)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS3_part⟩
    nomatch hp)

/-- Shard 4: top entry 16 (claim `f < 20`), 7 entries. -/
def g11mS4info : String := include_str "../../../certs/g11m/s4.info"
def g11mS4tab : InfoTab3 := parseInfoTab3 11 g11mS4info
def g11mS4cert : String := include_str "../../../certs/g11m/s4.neg"
theorem g11mS4_head :
    shardHeadOK (g11mTtab.look 16).1 (g11mTtab.look 16).2 g11mS4tab.look 7 = true := by
  native_decide
theorem g11mS4_part :
    partOKPA 11 g11mS4tab.look 7 parseNLine32 g11mS4cert 0 7 = true := by native_decide
public theorem g11mS4 : ¬ canReach (extA 11 (g11mTtab.look 16).2) (g11mTtab.look 16).1 :=
  shard_soundA (by norm_num) g11mS4_head [(0, 7)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS4_part⟩
    nomatch hp)

/-- Shard 5: top entry 17 (claim `f < 20`), 115 entries. -/
def g11mS5info : String := include_str "../../../certs/g11m/s5.info"
def g11mS5tab : InfoTab3 := parseInfoTab3 11 g11mS5info
def g11mS5cert : String := include_str "../../../certs/g11m/s5.neg"
theorem g11mS5_head :
    shardHeadOK (g11mTtab.look 17).1 (g11mTtab.look 17).2 g11mS5tab.look 115 = true := by
  native_decide
theorem g11mS5_part :
    partOKPA 11 g11mS5tab.look 115 parseNLine32 g11mS5cert 0 115 = true := by native_decide
public theorem g11mS5 : ¬ canReach (extA 11 (g11mTtab.look 17).2) (g11mTtab.look 17).1 :=
  shard_soundA (by norm_num) g11mS5_head [(0, 115)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS5_part⟩
    nomatch hp)

/-- Shard 6: top entry 20 (claim `f < 19`), 159 entries. -/
def g11mS6info : String := include_str "../../../certs/g11m/s6.info"
def g11mS6tab : InfoTab3 := parseInfoTab3 11 g11mS6info
def g11mS6cert : String := include_str "../../../certs/g11m/s6.neg"
theorem g11mS6_head :
    shardHeadOK (g11mTtab.look 20).1 (g11mTtab.look 20).2 g11mS6tab.look 159 = true := by
  native_decide
theorem g11mS6_part :
    partOKPA 11 g11mS6tab.look 159 parseNLine32 g11mS6cert 0 159 = true := by native_decide
public theorem g11mS6 : ¬ canReach (extA 11 (g11mTtab.look 20).2) (g11mTtab.look 20).1 :=
  shard_soundA (by norm_num) g11mS6_head [(0, 159)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS6_part⟩
    nomatch hp)

/-- Shard 7: top entry 22 (claim `f < 19`), 158 entries. -/
def g11mS7info : String := include_str "../../../certs/g11m/s7.info"
def g11mS7tab : InfoTab3 := parseInfoTab3 11 g11mS7info
def g11mS7cert : String := include_str "../../../certs/g11m/s7.neg"
theorem g11mS7_head :
    shardHeadOK (g11mTtab.look 22).1 (g11mTtab.look 22).2 g11mS7tab.look 158 = true := by
  native_decide
theorem g11mS7_part :
    partOKPA 11 g11mS7tab.look 158 parseNLine32 g11mS7cert 0 158 = true := by native_decide
public theorem g11mS7 : ¬ canReach (extA 11 (g11mTtab.look 22).2) (g11mTtab.look 22).1 :=
  shard_soundA (by norm_num) g11mS7_head [(0, 158)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS7_part⟩
    nomatch hp)

/-- Shard 8: top entry 23 (claim `f < 19`), 4 entries. -/
def g11mS8info : String := include_str "../../../certs/g11m/s8.info"
def g11mS8tab : InfoTab3 := parseInfoTab3 11 g11mS8info
def g11mS8cert : String := include_str "../../../certs/g11m/s8.neg"
theorem g11mS8_head :
    shardHeadOK (g11mTtab.look 23).1 (g11mTtab.look 23).2 g11mS8tab.look 4 = true := by
  native_decide
theorem g11mS8_part :
    partOKPA 11 g11mS8tab.look 4 parseNLine32 g11mS8cert 0 4 = true := by native_decide
public theorem g11mS8 : ¬ canReach (extA 11 (g11mTtab.look 23).2) (g11mTtab.look 23).1 :=
  shard_soundA (by norm_num) g11mS8_head [(0, 4)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS8_part⟩
    nomatch hp)

/-- Shard 9: top entry 24 (claim `f < 19`), 6 entries. -/
def g11mS9info : String := include_str "../../../certs/g11m/s9.info"
def g11mS9tab : InfoTab3 := parseInfoTab3 11 g11mS9info
def g11mS9cert : String := include_str "../../../certs/g11m/s9.neg"
theorem g11mS9_head :
    shardHeadOK (g11mTtab.look 24).1 (g11mTtab.look 24).2 g11mS9tab.look 6 = true := by
  native_decide
theorem g11mS9_part :
    partOKPA 11 g11mS9tab.look 6 parseNLine32 g11mS9cert 0 6 = true := by native_decide
public theorem g11mS9 : ¬ canReach (extA 11 (g11mTtab.look 24).2) (g11mTtab.look 24).1 :=
  shard_soundA (by norm_num) g11mS9_head [(0, 6)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS9_part⟩
    nomatch hp)

/-- Shard 10: top entry 25 (claim `f < 19`), 114 entries. -/
def g11mS10info : String := include_str "../../../certs/g11m/s10.info"
def g11mS10tab : InfoTab3 := parseInfoTab3 11 g11mS10info
def g11mS10cert : String := include_str "../../../certs/g11m/s10.neg"
theorem g11mS10_head :
    shardHeadOK (g11mTtab.look 25).1 (g11mTtab.look 25).2 g11mS10tab.look 114 = true := by
  native_decide
theorem g11mS10_part :
    partOKPA 11 g11mS10tab.look 114 parseNLine32 g11mS10cert 0 114 = true := by native_decide
public theorem g11mS10 : ¬ canReach (extA 11 (g11mTtab.look 25).2) (g11mTtab.look 25).1 :=
  shard_soundA (by norm_num) g11mS10_head [(0, 114)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS10_part⟩
    nomatch hp)

/-- Shard 11: top entry 27 (claim `f < 18`), 78 entries. -/
def g11mS11info : String := include_str "../../../certs/g11m/s11.info"
def g11mS11tab : InfoTab3 := parseInfoTab3 11 g11mS11info
def g11mS11cert : String := include_str "../../../certs/g11m/s11.neg"
theorem g11mS11_head :
    shardHeadOK (g11mTtab.look 27).1 (g11mTtab.look 27).2 g11mS11tab.look 78 = true := by
  native_decide
theorem g11mS11_part :
    partOKPA 11 g11mS11tab.look 78 parseNLine32 g11mS11cert 0 78 = true := by native_decide
public theorem g11mS11 : ¬ canReach (extA 11 (g11mTtab.look 27).2) (g11mTtab.look 27).1 :=
  shard_soundA (by norm_num) g11mS11_head [(0, 78)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS11_part⟩
    nomatch hp)

/-- Shard 12: top entry 29 (claim `f < 18`), 92 entries. -/
def g11mS12info : String := include_str "../../../certs/g11m/s12.info"
def g11mS12tab : InfoTab3 := parseInfoTab3 11 g11mS12info
def g11mS12cert : String := include_str "../../../certs/g11m/s12.neg"
theorem g11mS12_head :
    shardHeadOK (g11mTtab.look 29).1 (g11mTtab.look 29).2 g11mS12tab.look 92 = true := by
  native_decide
theorem g11mS12_part :
    partOKPA 11 g11mS12tab.look 92 parseNLine32 g11mS12cert 0 92 = true := by native_decide
public theorem g11mS12 : ¬ canReach (extA 11 (g11mTtab.look 29).2) (g11mTtab.look 29).1 :=
  shard_soundA (by norm_num) g11mS12_head [(0, 92)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS12_part⟩
    nomatch hp)

/-- Shard 13: top entry 30 (claim `f < 18`), 3 entries. -/
def g11mS13info : String := include_str "../../../certs/g11m/s13.info"
def g11mS13tab : InfoTab3 := parseInfoTab3 11 g11mS13info
def g11mS13cert : String := include_str "../../../certs/g11m/s13.neg"
theorem g11mS13_head :
    shardHeadOK (g11mTtab.look 30).1 (g11mTtab.look 30).2 g11mS13tab.look 3 = true := by
  native_decide
theorem g11mS13_part :
    partOKPA 11 g11mS13tab.look 3 parseNLine32 g11mS13cert 0 3 = true := by native_decide
public theorem g11mS13 : ¬ canReach (extA 11 (g11mTtab.look 30).2) (g11mTtab.look 30).1 :=
  shard_soundA (by norm_num) g11mS13_head [(0, 3)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS13_part⟩
    nomatch hp)

/-- Shard 14: top entry 31 (claim `f < 18`), 5 entries. -/
def g11mS14info : String := include_str "../../../certs/g11m/s14.info"
def g11mS14tab : InfoTab3 := parseInfoTab3 11 g11mS14info
def g11mS14cert : String := include_str "../../../certs/g11m/s14.neg"
theorem g11mS14_head :
    shardHeadOK (g11mTtab.look 31).1 (g11mTtab.look 31).2 g11mS14tab.look 5 = true := by
  native_decide
theorem g11mS14_part :
    partOKPA 11 g11mS14tab.look 5 parseNLine32 g11mS14cert 0 5 = true := by native_decide
public theorem g11mS14 : ¬ canReach (extA 11 (g11mTtab.look 31).2) (g11mTtab.look 31).1 :=
  shard_soundA (by norm_num) g11mS14_head [(0, 5)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS14_part⟩
    nomatch hp)

/-- Shard 15: top entry 32 (claim `f < 18`), 57 entries. -/
def g11mS15info : String := include_str "../../../certs/g11m/s15.info"
def g11mS15tab : InfoTab3 := parseInfoTab3 11 g11mS15info
def g11mS15cert : String := include_str "../../../certs/g11m/s15.neg"
theorem g11mS15_head :
    shardHeadOK (g11mTtab.look 32).1 (g11mTtab.look 32).2 g11mS15tab.look 57 = true := by
  native_decide
theorem g11mS15_part :
    partOKPA 11 g11mS15tab.look 57 parseNLine32 g11mS15cert 0 57 = true := by native_decide
public theorem g11mS15 : ¬ canReach (extA 11 (g11mTtab.look 32).2) (g11mTtab.look 32).1 :=
  shard_soundA (by norm_num) g11mS15_head [(0, 57)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS15_part⟩
    nomatch hp)

/-- Shard 16: top entry 34 (claim `f < 18`), 59 entries. -/
def g11mS16info : String := include_str "../../../certs/g11m/s16.info"
def g11mS16tab : InfoTab3 := parseInfoTab3 11 g11mS16info
def g11mS16cert : String := include_str "../../../certs/g11m/s16.neg"
theorem g11mS16_head :
    shardHeadOK (g11mTtab.look 34).1 (g11mTtab.look 34).2 g11mS16tab.look 59 = true := by
  native_decide
theorem g11mS16_part :
    partOKPA 11 g11mS16tab.look 59 parseNLine32 g11mS16cert 0 59 = true := by native_decide
public theorem g11mS16 : ¬ canReach (extA 11 (g11mTtab.look 34).2) (g11mTtab.look 34).1 :=
  shard_soundA (by norm_num) g11mS16_head [(0, 59)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS16_part⟩
    nomatch hp)

/-- Shard 17: top entry 38 (claim `f < 18`), 281 entries. -/
def g11mS17info : String := include_str "../../../certs/g11m/s17.info"
def g11mS17tab : InfoTab3 := parseInfoTab3 11 g11mS17info
def g11mS17cert : String := include_str "../../../certs/g11m/s17.neg"
theorem g11mS17_head :
    shardHeadOK (g11mTtab.look 38).1 (g11mTtab.look 38).2 g11mS17tab.look 281 = true := by
  native_decide
theorem g11mS17_part :
    partOKPA 11 g11mS17tab.look 281 parseNLine32 g11mS17cert 0 281 = true := by native_decide
public theorem g11mS17 : ¬ canReach (extA 11 (g11mTtab.look 38).2) (g11mTtab.look 38).1 :=
  shard_soundA (by norm_num) g11mS17_head [(0, 281)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS17_part⟩
    nomatch hp)

/-- Shard 18: top entry 39 (claim `f < 18`), 59 entries. -/
def g11mS18info : String := include_str "../../../certs/g11m/s18.info"
def g11mS18tab : InfoTab3 := parseInfoTab3 11 g11mS18info
def g11mS18cert : String := include_str "../../../certs/g11m/s18.neg"
theorem g11mS18_head :
    shardHeadOK (g11mTtab.look 39).1 (g11mTtab.look 39).2 g11mS18tab.look 59 = true := by
  native_decide
theorem g11mS18_part :
    partOKPA 11 g11mS18tab.look 59 parseNLine32 g11mS18cert 0 59 = true := by native_decide
public theorem g11mS18 : ¬ canReach (extA 11 (g11mTtab.look 39).2) (g11mTtab.look 39).1 :=
  shard_soundA (by norm_num) g11mS18_head [(0, 59)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS18_part⟩
    nomatch hp)

/-- Shard 19: top entry 41 (claim `f < 18`), 281 entries. -/
def g11mS19info : String := include_str "../../../certs/g11m/s19.info"
def g11mS19tab : InfoTab3 := parseInfoTab3 11 g11mS19info
def g11mS19cert : String := include_str "../../../certs/g11m/s19.neg"
theorem g11mS19_head :
    shardHeadOK (g11mTtab.look 41).1 (g11mTtab.look 41).2 g11mS19tab.look 281 = true := by
  native_decide
theorem g11mS19_part :
    partOKPA 11 g11mS19tab.look 281 parseNLine32 g11mS19cert 0 281 = true := by native_decide
public theorem g11mS19 : ¬ canReach (extA 11 (g11mTtab.look 41).2) (g11mTtab.look 41).1 :=
  shard_soundA (by norm_num) g11mS19_head [(0, 281)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS19_part⟩
    nomatch hp)

/-- Shard 20: top entry 44 (claim `f < 17`), 24 entries. -/
def g11mS20info : String := include_str "../../../certs/g11m/s20.info"
def g11mS20tab : InfoTab3 := parseInfoTab3 11 g11mS20info
def g11mS20cert : String := include_str "../../../certs/g11m/s20.neg"
theorem g11mS20_head :
    shardHeadOK (g11mTtab.look 44).1 (g11mTtab.look 44).2 g11mS20tab.look 24 = true := by
  native_decide
theorem g11mS20_part :
    partOKPA 11 g11mS20tab.look 24 parseNLine32 g11mS20cert 0 24 = true := by native_decide
public theorem g11mS20 : ¬ canReach (extA 11 (g11mTtab.look 44).2) (g11mTtab.look 44).1 :=
  shard_soundA (by norm_num) g11mS20_head [(0, 24)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS20_part⟩
    nomatch hp)

/-- Shard 21: top entry 45 (claim `f < 17`), 1 entries. -/
def g11mS21info : String := include_str "../../../certs/g11m/s21.info"
def g11mS21tab : InfoTab3 := parseInfoTab3 11 g11mS21info
def g11mS21cert : String := include_str "../../../certs/g11m/s21.neg"
theorem g11mS21_head :
    shardHeadOK (g11mTtab.look 45).1 (g11mTtab.look 45).2 g11mS21tab.look 1 = true := by
  native_decide
theorem g11mS21_part :
    partOKPA 11 g11mS21tab.look 1 parseNLine32 g11mS21cert 0 1 = true := by native_decide
public theorem g11mS21 : ¬ canReach (extA 11 (g11mTtab.look 45).2) (g11mTtab.look 45).1 :=
  shard_soundA (by norm_num) g11mS21_head [(0, 1)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS21_part⟩
    nomatch hp)

/-- Shard 22: top entry 46 (claim `f < 17`), 2 entries. -/
def g11mS22info : String := include_str "../../../certs/g11m/s22.info"
def g11mS22tab : InfoTab3 := parseInfoTab3 11 g11mS22info
def g11mS22cert : String := include_str "../../../certs/g11m/s22.neg"
theorem g11mS22_head :
    shardHeadOK (g11mTtab.look 46).1 (g11mTtab.look 46).2 g11mS22tab.look 2 = true := by
  native_decide
theorem g11mS22_part :
    partOKPA 11 g11mS22tab.look 2 parseNLine32 g11mS22cert 0 2 = true := by native_decide
public theorem g11mS22 : ¬ canReach (extA 11 (g11mTtab.look 46).2) (g11mTtab.look 46).1 :=
  shard_soundA (by norm_num) g11mS22_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS22_part⟩
    nomatch hp)

/-- Shard 23: top entry 48 (claim `f < 17`), 257 entries. -/
def g11mS23info : String := include_str "../../../certs/g11m/s23.info"
def g11mS23tab : InfoTab3 := parseInfoTab3 11 g11mS23info
def g11mS23cert : String := include_str "../../../certs/g11m/s23.neg"
theorem g11mS23_head :
    shardHeadOK (g11mTtab.look 48).1 (g11mTtab.look 48).2 g11mS23tab.look 257 = true := by
  native_decide
theorem g11mS23_part :
    partOKPA 11 g11mS23tab.look 257 parseNLine32 g11mS23cert 0 257 = true := by native_decide
public theorem g11mS23 : ¬ canReach (extA 11 (g11mTtab.look 48).2) (g11mTtab.look 48).1 :=
  shard_soundA (by norm_num) g11mS23_head [(0, 257)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS23_part⟩
    nomatch hp)

/-- Shard 24: top entry 50 (claim `f < 17`), 224 entries. -/
def g11mS24info : String := include_str "../../../certs/g11m/s24.info"
def g11mS24tab : InfoTab3 := parseInfoTab3 11 g11mS24info
def g11mS24cert : String := include_str "../../../certs/g11m/s24.neg"
theorem g11mS24_head :
    shardHeadOK (g11mTtab.look 50).1 (g11mTtab.look 50).2 g11mS24tab.look 224 = true := by
  native_decide
theorem g11mS24_part :
    partOKPA 11 g11mS24tab.look 224 parseNLine32 g11mS24cert 0 224 = true := by native_decide
public theorem g11mS24 : ¬ canReach (extA 11 (g11mTtab.look 50).2) (g11mTtab.look 50).1 :=
  shard_soundA (by norm_num) g11mS24_head [(0, 224)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS24_part⟩
    nomatch hp)

/-- Shard 25: top entry 51 (claim `f < 17`), 24 entries. -/
def g11mS25info : String := include_str "../../../certs/g11m/s25.info"
def g11mS25tab : InfoTab3 := parseInfoTab3 11 g11mS25info
def g11mS25cert : String := include_str "../../../certs/g11m/s25.neg"
theorem g11mS25_head :
    shardHeadOK (g11mTtab.look 51).1 (g11mTtab.look 51).2 g11mS25tab.look 24 = true := by
  native_decide
theorem g11mS25_part :
    partOKPA 11 g11mS25tab.look 24 parseNLine32 g11mS25cert 0 24 = true := by native_decide
public theorem g11mS25 : ¬ canReach (extA 11 (g11mTtab.look 51).2) (g11mTtab.look 51).1 :=
  shard_soundA (by norm_num) g11mS25_head [(0, 24)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS25_part⟩
    nomatch hp)

/-- Shard 26: top entry 52 (claim `f < 17`), 1 entries. -/
def g11mS26info : String := include_str "../../../certs/g11m/s26.info"
def g11mS26tab : InfoTab3 := parseInfoTab3 11 g11mS26info
def g11mS26cert : String := include_str "../../../certs/g11m/s26.neg"
theorem g11mS26_head :
    shardHeadOK (g11mTtab.look 52).1 (g11mTtab.look 52).2 g11mS26tab.look 1 = true := by
  native_decide
theorem g11mS26_part :
    partOKPA 11 g11mS26tab.look 1 parseNLine32 g11mS26cert 0 1 = true := by native_decide
public theorem g11mS26 : ¬ canReach (extA 11 (g11mTtab.look 52).2) (g11mTtab.look 52).1 :=
  shard_soundA (by norm_num) g11mS26_head [(0, 1)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS26_part⟩
    nomatch hp)

/-- Shard 27: top entry 53 (claim `f < 17`), 2 entries. -/
def g11mS27info : String := include_str "../../../certs/g11m/s27.info"
def g11mS27tab : InfoTab3 := parseInfoTab3 11 g11mS27info
def g11mS27cert : String := include_str "../../../certs/g11m/s27.neg"
theorem g11mS27_head :
    shardHeadOK (g11mTtab.look 53).1 (g11mTtab.look 53).2 g11mS27tab.look 2 = true := by
  native_decide
theorem g11mS27_part :
    partOKPA 11 g11mS27tab.look 2 parseNLine32 g11mS27cert 0 2 = true := by native_decide
public theorem g11mS27 : ¬ canReach (extA 11 (g11mTtab.look 53).2) (g11mTtab.look 53).1 :=
  shard_soundA (by norm_num) g11mS27_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS27_part⟩
    nomatch hp)

set_option maxRecDepth 100000 in
/-- Module 0: all its shard roots are refuted. -/
public theorem g11mM0_ok : ∀ i ∈ g11mI0, ¬ canReach (extA 11 (g11mTtab.look i).2) (g11mTtab.look i).1 := by
  unfold g11mI0
  exact List.forall_mem_cons.2 ⟨g11mS0, List.forall_mem_cons.2 ⟨g11mS1, List.forall_mem_cons.2 ⟨g11mS2, List.forall_mem_cons.2 ⟨g11mS3, List.forall_mem_cons.2 ⟨g11mS4, List.forall_mem_cons.2 ⟨g11mS5, List.forall_mem_cons.2 ⟨g11mS6, List.forall_mem_cons.2 ⟨g11mS7, List.forall_mem_cons.2 ⟨g11mS8, List.forall_mem_cons.2 ⟨g11mS9, List.forall_mem_cons.2 ⟨g11mS10, List.forall_mem_cons.2 ⟨g11mS11, List.forall_mem_cons.2 ⟨g11mS12, List.forall_mem_cons.2 ⟨g11mS13, List.forall_mem_cons.2 ⟨g11mS14, List.forall_mem_cons.2 ⟨g11mS15, List.forall_mem_cons.2 ⟨g11mS16, List.forall_mem_cons.2 ⟨g11mS17, List.forall_mem_cons.2 ⟨g11mS18, List.forall_mem_cons.2 ⟨g11mS19, List.forall_mem_cons.2 ⟨g11mS20, List.forall_mem_cons.2 ⟨g11mS21, List.forall_mem_cons.2 ⟨g11mS22, List.forall_mem_cons.2 ⟨g11mS23, List.forall_mem_cons.2 ⟨g11mS24, List.forall_mem_cons.2 ⟨g11mS25, List.forall_mem_cons.2 ⟨g11mS26, List.forall_mem_cons.2 ⟨g11mS27, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end NoisyTournament.LB.G17
