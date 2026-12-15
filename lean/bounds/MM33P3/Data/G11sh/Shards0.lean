import MM33P3.GCert.Shard

/-! Shards 0..39 of the sharded refutation `g11sh` (data: certs/g11sh/shard<k>.info, .neg). -/

namespace NoisyTournament.LB.GCert

/-- Shard 0: root claim `f < 21` (top entry 9), 161 entries. -/
def g11shS0info : String := include_str "../../../certs/g11sh/shard0.info"
def g11shS0tab : InfoTab3 := parseInfoTab3 11 g11shS0info
def g11shS0cert : String := include_str "../../../certs/g11sh/shard0.neg"
def g11shS0root : Array Nat := #[0, 0, 0, 0, 0, 0, 1536, 1792, 0, 1024, 0]

theorem g11shS0_head : shardHeadOK 21 g11shS0root g11shS0tab.look 161 = true := by native_decide
theorem g11shS0_part :
    partOKP 11 g11shS0tab.look 161 parseNLine32 g11shS0cert 0 161 = true := by native_decide

theorem g11shS0 : ¬ canReach (extA 11 g11shS0root) 21 :=
  shard_sound g11shS0_head [(0, 161)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS0_part⟩
    nomatch hp)

/-- Shard 1: root claim `f < 21` (top entry 10), 116 entries. -/
def g11shS1info : String := include_str "../../../certs/g11sh/shard1.info"
def g11shS1tab : InfoTab3 := parseInfoTab3 11 g11shS1info
def g11shS1cert : String := include_str "../../../certs/g11sh/shard1.neg"
def g11shS1root : Array Nat := #[0, 0, 0, 0, 0, 0, 1024, 1792, 1536, 0, 0]

theorem g11shS1_head : shardHeadOK 21 g11shS1root g11shS1tab.look 116 = true := by native_decide
theorem g11shS1_part :
    partOKP 11 g11shS1tab.look 116 parseNLine32 g11shS1cert 0 116 = true := by native_decide

theorem g11shS1 : ¬ canReach (extA 11 g11shS1root) 21 :=
  shard_sound g11shS1_head [(0, 116)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS1_part⟩
    nomatch hp)

/-- Shard 2: root claim `f < 20` (top entry 14), 160 entries. -/
def g11shS2info : String := include_str "../../../certs/g11sh/shard2.info"
def g11shS2tab : InfoTab3 := parseInfoTab3 11 g11shS2info
def g11shS2cert : String := include_str "../../../certs/g11sh/shard2.neg"
def g11shS2root : Array Nat := #[0, 0, 0, 0, 32, 0, 1536, 1792, 0, 1024, 0]

theorem g11shS2_head : shardHeadOK 20 g11shS2root g11shS2tab.look 160 = true := by native_decide
theorem g11shS2_part :
    partOKP 11 g11shS2tab.look 160 parseNLine32 g11shS2cert 0 160 = true := by native_decide

theorem g11shS2 : ¬ canReach (extA 11 g11shS2root) 20 :=
  shard_sound g11shS2_head [(0, 160)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS2_part⟩
    nomatch hp)

/-- Shard 3: root claim `f < 20` (top entry 15), 5 entries. -/
def g11shS3info : String := include_str "../../../certs/g11sh/shard3.info"
def g11shS3tab : InfoTab3 := parseInfoTab3 11 g11shS3info
def g11shS3cert : String := include_str "../../../certs/g11sh/shard3.neg"
def g11shS3root : Array Nat := #[0, 0, 0, 0, 0, 1152, 1792, 1024, 512, 0, 0]

theorem g11shS3_head : shardHeadOK 20 g11shS3root g11shS3tab.look 5 = true := by native_decide
theorem g11shS3_part :
    partOKP 11 g11shS3tab.look 5 parseNLine32 g11shS3cert 0 5 = true := by native_decide

theorem g11shS3 : ¬ canReach (extA 11 g11shS3root) 20 :=
  shard_sound g11shS3_head [(0, 5)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS3_part⟩
    nomatch hp)

/-- Shard 4: root claim `f < 20` (top entry 16), 7 entries. -/
def g11shS4info : String := include_str "../../../certs/g11sh/shard4.info"
def g11shS4tab : InfoTab3 := parseInfoTab3 11 g11shS4info
def g11shS4cert : String := include_str "../../../certs/g11sh/shard4.neg"
def g11shS4root : Array Nat := #[0, 0, 0, 0, 0, 1024, 1920, 0, 1536, 1024, 0]

theorem g11shS4_head : shardHeadOK 20 g11shS4root g11shS4tab.look 7 = true := by native_decide
theorem g11shS4_part :
    partOKP 11 g11shS4tab.look 7 parseNLine32 g11shS4cert 0 7 = true := by native_decide

theorem g11shS4 : ¬ canReach (extA 11 g11shS4root) 20 :=
  shard_sound g11shS4_head [(0, 7)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS4_part⟩
    nomatch hp)

/-- Shard 5: root claim `f < 20` (top entry 17), 115 entries. -/
def g11shS5info : String := include_str "../../../certs/g11sh/shard5.info"
def g11shS5tab : InfoTab3 := parseInfoTab3 11 g11shS5info
def g11shS5cert : String := include_str "../../../certs/g11sh/shard5.neg"
def g11shS5root : Array Nat := #[0, 0, 0, 0, 32, 0, 1024, 1792, 1536, 0, 0]

theorem g11shS5_head : shardHeadOK 20 g11shS5root g11shS5tab.look 115 = true := by native_decide
theorem g11shS5_part :
    partOKP 11 g11shS5tab.look 115 parseNLine32 g11shS5cert 0 115 = true := by native_decide

theorem g11shS5 : ¬ canReach (extA 11 g11shS5root) 20 :=
  shard_sound g11shS5_head [(0, 115)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS5_part⟩
    nomatch hp)

/-- Shard 6: root claim `f < 19` (top entry 20), 159 entries. -/
def g11shS6info : String := include_str "../../../certs/g11sh/shard6.info"
def g11shS6tab : InfoTab3 := parseInfoTab3 11 g11shS6info
def g11shS6cert : String := include_str "../../../certs/g11sh/shard6.neg"
def g11shS6root : Array Nat := #[0, 0, 8, 0, 32, 0, 1536, 1792, 0, 1024, 0]

theorem g11shS6_head : shardHeadOK 19 g11shS6root g11shS6tab.look 159 = true := by native_decide
theorem g11shS6_part :
    partOKP 11 g11shS6tab.look 159 parseNLine32 g11shS6cert 0 159 = true := by native_decide

theorem g11shS6 : ¬ canReach (extA 11 g11shS6root) 19 :=
  shard_sound g11shS6_head [(0, 159)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS6_part⟩
    nomatch hp)

/-- Shard 7: root claim `f < 19` (top entry 22), 158 entries. -/
def g11shS7info : String := include_str "../../../certs/g11sh/shard7.info"
def g11shS7tab : InfoTab3 := parseInfoTab3 11 g11shS7info
def g11shS7cert : String := include_str "../../../certs/g11sh/shard7.neg"
def g11shS7root : Array Nat := #[0, 0, 0, 112, 0, 64, 0, 1024, 1536, 1024, 0]

theorem g11shS7_head : shardHeadOK 19 g11shS7root g11shS7tab.look 158 = true := by native_decide
theorem g11shS7_part :
    partOKP 11 g11shS7tab.look 158 parseNLine32 g11shS7cert 0 158 = true := by native_decide

theorem g11shS7 : ¬ canReach (extA 11 g11shS7root) 19 :=
  shard_sound g11shS7_head [(0, 158)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS7_part⟩
    nomatch hp)

/-- Shard 8: root claim `f < 19` (top entry 23), 4 entries. -/
def g11shS8info : String := include_str "../../../certs/g11sh/shard8.info"
def g11shS8tab : InfoTab3 := parseInfoTab3 11 g11shS8info
def g11shS8cert : String := include_str "../../../certs/g11sh/shard8.neg"
def g11shS8root : Array Nat := #[0, 0, 0, 16, 0, 1152, 1792, 1024, 512, 0, 0]

theorem g11shS8_head : shardHeadOK 19 g11shS8root g11shS8tab.look 4 = true := by native_decide
theorem g11shS8_part :
    partOKP 11 g11shS8tab.look 4 parseNLine32 g11shS8cert 0 4 = true := by native_decide

theorem g11shS8 : ¬ canReach (extA 11 g11shS8root) 19 :=
  shard_sound g11shS8_head [(0, 4)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS8_part⟩
    nomatch hp)

/-- Shard 9: root claim `f < 19` (top entry 24), 6 entries. -/
def g11shS9info : String := include_str "../../../certs/g11sh/shard9.info"
def g11shS9tab : InfoTab3 := parseInfoTab3 11 g11shS9info
def g11shS9cert : String := include_str "../../../certs/g11sh/shard9.neg"
def g11shS9root : Array Nat := #[0, 0, 0, 16, 0, 1024, 1920, 0, 1536, 1024, 0]

theorem g11shS9_head : shardHeadOK 19 g11shS9root g11shS9tab.look 6 = true := by native_decide
theorem g11shS9_part :
    partOKP 11 g11shS9tab.look 6 parseNLine32 g11shS9cert 0 6 = true := by native_decide

theorem g11shS9 : ¬ canReach (extA 11 g11shS9root) 19 :=
  shard_sound g11shS9_head [(0, 6)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS9_part⟩
    nomatch hp)

/-- Shard 10: root claim `f < 19` (top entry 25), 114 entries. -/
def g11shS10info : String := include_str "../../../certs/g11sh/shard10.info"
def g11shS10tab : InfoTab3 := parseInfoTab3 11 g11shS10info
def g11shS10cert : String := include_str "../../../certs/g11sh/shard10.neg"
def g11shS10root : Array Nat := #[0, 0, 8, 0, 32, 0, 1024, 1792, 1536, 0, 0]

theorem g11shS10_head : shardHeadOK 19 g11shS10root g11shS10tab.look 114 = true := by native_decide
theorem g11shS10_part :
    partOKP 11 g11shS10tab.look 114 parseNLine32 g11shS10cert 0 114 = true := by native_decide

theorem g11shS10 : ¬ canReach (extA 11 g11shS10root) 19 :=
  shard_sound g11shS10_head [(0, 114)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS10_part⟩
    nomatch hp)

/-- Shard 11: root claim `f < 18` (top entry 27), 78 entries. -/
def g11shS11info : String := include_str "../../../certs/g11sh/shard11.info"
def g11shS11tab : InfoTab3 := parseInfoTab3 11 g11shS11info
def g11shS11cert : String := include_str "../../../certs/g11sh/shard11.neg"
def g11shS11root : Array Nat := #[2, 0, 8, 0, 32, 0, 1536, 1792, 0, 1024, 0]

theorem g11shS11_head : shardHeadOK 18 g11shS11root g11shS11tab.look 78 = true := by native_decide
theorem g11shS11_part :
    partOKP 11 g11shS11tab.look 78 parseNLine32 g11shS11cert 0 78 = true := by native_decide

theorem g11shS11 : ¬ canReach (extA 11 g11shS11root) 18 :=
  shard_sound g11shS11_head [(0, 78)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS11_part⟩
    nomatch hp)

/-- Shard 12: root claim `f < 18` (top entry 29), 92 entries. -/
def g11shS12info : String := include_str "../../../certs/g11sh/shard12.info"
def g11shS12tab : InfoTab3 := parseInfoTab3 11 g11shS12info
def g11shS12cert : String := include_str "../../../certs/g11sh/shard12.neg"
def g11shS12root : Array Nat := #[0, 4, 0, 112, 0, 64, 0, 1024, 1536, 1024, 0]

theorem g11shS12_head : shardHeadOK 18 g11shS12root g11shS12tab.look 92 = true := by native_decide
theorem g11shS12_part :
    partOKP 11 g11shS12tab.look 92 parseNLine32 g11shS12cert 0 92 = true := by native_decide

theorem g11shS12 : ¬ canReach (extA 11 g11shS12root) 18 :=
  shard_sound g11shS12_head [(0, 92)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS12_part⟩
    nomatch hp)

/-- Shard 13: root claim `f < 18` (top entry 30), 3 entries. -/
def g11shS13info : String := include_str "../../../certs/g11sh/shard13.info"
def g11shS13tab : InfoTab3 := parseInfoTab3 11 g11shS13info
def g11shS13cert : String := include_str "../../../certs/g11sh/shard13.neg"
def g11shS13root : Array Nat := #[0, 4, 0, 16, 0, 1152, 1792, 1024, 512, 0, 0]

theorem g11shS13_head : shardHeadOK 18 g11shS13root g11shS13tab.look 3 = true := by native_decide
theorem g11shS13_part :
    partOKP 11 g11shS13tab.look 3 parseNLine32 g11shS13cert 0 3 = true := by native_decide

theorem g11shS13 : ¬ canReach (extA 11 g11shS13root) 18 :=
  shard_sound g11shS13_head [(0, 3)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS13_part⟩
    nomatch hp)

/-- Shard 14: root claim `f < 18` (top entry 31), 5 entries. -/
def g11shS14info : String := include_str "../../../certs/g11sh/shard14.info"
def g11shS14tab : InfoTab3 := parseInfoTab3 11 g11shS14info
def g11shS14cert : String := include_str "../../../certs/g11sh/shard14.neg"
def g11shS14root : Array Nat := #[0, 4, 0, 16, 0, 1024, 1920, 0, 1536, 1024, 0]

theorem g11shS14_head : shardHeadOK 18 g11shS14root g11shS14tab.look 5 = true := by native_decide
theorem g11shS14_part :
    partOKP 11 g11shS14tab.look 5 parseNLine32 g11shS14cert 0 5 = true := by native_decide

theorem g11shS14 : ¬ canReach (extA 11 g11shS14root) 18 :=
  shard_sound g11shS14_head [(0, 5)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS14_part⟩
    nomatch hp)

/-- Shard 15: root claim `f < 18` (top entry 32), 57 entries. -/
def g11shS15info : String := include_str "../../../certs/g11sh/shard15.info"
def g11shS15tab : InfoTab3 := parseInfoTab3 11 g11shS15info
def g11shS15cert : String := include_str "../../../certs/g11sh/shard15.neg"
def g11shS15root : Array Nat := #[2, 0, 8, 0, 32, 0, 1024, 1792, 1536, 0, 0]

theorem g11shS15_head : shardHeadOK 18 g11shS15root g11shS15tab.look 57 = true := by native_decide
theorem g11shS15_part :
    partOKP 11 g11shS15tab.look 57 parseNLine32 g11shS15cert 0 57 = true := by native_decide

theorem g11shS15 : ¬ canReach (extA 11 g11shS15root) 18 :=
  shard_sound g11shS15_head [(0, 57)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS15_part⟩
    nomatch hp)

/-- Shard 16: root claim `f < 18` (top entry 34), 59 entries. -/
def g11shS16info : String := include_str "../../../certs/g11sh/shard16.info"
def g11shS16tab : InfoTab3 := parseInfoTab3 11 g11shS16info
def g11shS16cert : String := include_str "../../../certs/g11sh/shard16.neg"
def g11shS16root : Array Nat := #[0, 0, 56, 0, 32, 0, 1536, 1792, 0, 1024, 0]

theorem g11shS16_head : shardHeadOK 18 g11shS16root g11shS16tab.look 59 = true := by native_decide
theorem g11shS16_part :
    partOKP 11 g11shS16tab.look 59 parseNLine32 g11shS16cert 0 59 = true := by native_decide

theorem g11shS16 : ¬ canReach (extA 11 g11shS16root) 18 :=
  shard_sound g11shS16_head [(0, 59)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS16_part⟩
    nomatch hp)

/-- Shard 17: root claim `f < 18` (top entry 38), 281 entries. -/
def g11shS17info : String := include_str "../../../certs/g11sh/shard17.info"
def g11shS17tab : InfoTab3 := parseInfoTab3 11 g11shS17info
def g11shS17cert : String := include_str "../../../certs/g11sh/shard17.neg"
def g11shS17root : Array Nat := #[0, 0, 0, 1216, 1824, 0, 0, 1024, 1536, 1024, 0]

theorem g11shS17_head : shardHeadOK 18 g11shS17root g11shS17tab.look 281 = true := by native_decide
theorem g11shS17_part :
    partOKP 11 g11shS17tab.look 281 parseNLine32 g11shS17cert 0 281 = true := by native_decide

theorem g11shS17 : ¬ canReach (extA 11 g11shS17root) 18 :=
  shard_sound g11shS17_head [(0, 281)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS17_part⟩
    nomatch hp)

/-- Shard 18: root claim `f < 18` (top entry 39), 59 entries. -/
def g11shS18info : String := include_str "../../../certs/g11sh/shard18.info"
def g11shS18tab : InfoTab3 := parseInfoTab3 11 g11shS18info
def g11shS18cert : String := include_str "../../../certs/g11sh/shard18.neg"
def g11shS18root : Array Nat := #[0, 0, 32, 48, 32, 0, 1024, 1792, 1536, 0, 0]

theorem g11shS18_head : shardHeadOK 18 g11shS18root g11shS18tab.look 59 = true := by native_decide
theorem g11shS18_part :
    partOKP 11 g11shS18tab.look 59 parseNLine32 g11shS18cert 0 59 = true := by native_decide

theorem g11shS18 : ¬ canReach (extA 11 g11shS18root) 18 :=
  shard_sound g11shS18_head [(0, 59)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS18_part⟩
    nomatch hp)

/-- Shard 19: root claim `f < 18` (top entry 41), 281 entries. -/
def g11shS19info : String := include_str "../../../certs/g11sh/shard19.info"
def g11shS19tab : InfoTab3 := parseInfoTab3 11 g11shS19info
def g11shS19cert : String := include_str "../../../certs/g11sh/shard19.neg"
def g11shS19root : Array Nat := #[0, 0, 0, 1024, 512, 1984, 512, 1280, 1024, 0, 0]

theorem g11shS19_head : shardHeadOK 18 g11shS19root g11shS19tab.look 281 = true := by native_decide
theorem g11shS19_part :
    partOKP 11 g11shS19tab.look 281 parseNLine32 g11shS19cert 0 281 = true := by native_decide

theorem g11shS19 : ¬ canReach (extA 11 g11shS19root) 18 :=
  shard_sound g11shS19_head [(0, 281)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS19_part⟩
    nomatch hp)

/-- Shard 20: root claim `f < 17` (top entry 44), 24 entries. -/
def g11shS20info : String := include_str "../../../certs/g11sh/shard20.info"
def g11shS20tab : InfoTab3 := parseInfoTab3 11 g11shS20info
def g11shS20cert : String := include_str "../../../certs/g11sh/shard20.neg"
def g11shS20root : Array Nat := #[2, 0, 56, 0, 32, 0, 1536, 1792, 0, 1024, 0]

theorem g11shS20_head : shardHeadOK 17 g11shS20root g11shS20tab.look 24 = true := by native_decide
theorem g11shS20_part :
    partOKP 11 g11shS20tab.look 24 parseNLine32 g11shS20cert 0 24 = true := by native_decide

theorem g11shS20 : ¬ canReach (extA 11 g11shS20root) 17 :=
  shard_sound g11shS20_head [(0, 24)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS20_part⟩
    nomatch hp)

/-- Shard 21: root claim `f < 17` (top entry 45), 1 entries. -/
def g11shS21info : String := include_str "../../../certs/g11sh/shard21.info"
def g11shS21tab : InfoTab3 := parseInfoTab3 11 g11shS21info
def g11shS21cert : String := include_str "../../../certs/g11sh/shard21.neg"
def g11shS21root : Array Nat := #[0, 28, 0, 16, 0, 1152, 1792, 1024, 512, 0, 0]

theorem g11shS21_head : shardHeadOK 17 g11shS21root g11shS21tab.look 1 = true := by native_decide
theorem g11shS21_part :
    partOKP 11 g11shS21tab.look 1 parseNLine32 g11shS21cert 0 1 = true := by native_decide

theorem g11shS21 : ¬ canReach (extA 11 g11shS21root) 17 :=
  shard_sound g11shS21_head [(0, 1)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS21_part⟩
    nomatch hp)

/-- Shard 22: root claim `f < 17` (top entry 46), 2 entries. -/
def g11shS22info : String := include_str "../../../certs/g11sh/shard22.info"
def g11shS22tab : InfoTab3 := parseInfoTab3 11 g11shS22info
def g11shS22cert : String := include_str "../../../certs/g11sh/shard22.neg"
def g11shS22root : Array Nat := #[0, 28, 0, 16, 0, 1024, 1920, 0, 1536, 1024, 0]

theorem g11shS22_head : shardHeadOK 17 g11shS22root g11shS22tab.look 2 = true := by native_decide
theorem g11shS22_part :
    partOKP 11 g11shS22tab.look 2 parseNLine32 g11shS22cert 0 2 = true := by native_decide

theorem g11shS22 : ¬ canReach (extA 11 g11shS22root) 17 :=
  shard_sound g11shS22_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS22_part⟩
    nomatch hp)

/-- Shard 23: root claim `f < 17` (top entry 48), 257 entries. -/
def g11shS23info : String := include_str "../../../certs/g11sh/shard23.info"
def g11shS23tab : InfoTab3 := parseInfoTab3 11 g11shS23info
def g11shS23cert : String := include_str "../../../certs/g11sh/shard23.neg"
def g11shS23root : Array Nat := #[0, 4, 0, 1664, 1376, 1024, 256, 512, 0, 0, 0]

theorem g11shS23_head : shardHeadOK 17 g11shS23root g11shS23tab.look 257 = true := by native_decide
theorem g11shS23_part :
    partOKP 11 g11shS23tab.look 257 parseNLine32 g11shS23cert 0 257 = true := by native_decide

theorem g11shS23 : ¬ canReach (extA 11 g11shS23root) 17 :=
  shard_sound g11shS23_head [(0, 257)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS23_part⟩
    nomatch hp)

/-- Shard 24: root claim `f < 17` (top entry 50), 224 entries. -/
def g11shS24info : String := include_str "../../../certs/g11sh/shard24.info"
def g11shS24tab : InfoTab3 := parseInfoTab3 11 g11shS24info
def g11shS24cert : String := include_str "../../../certs/g11sh/shard24.neg"
def g11shS24root : Array Nat := #[0, 4, 0, 1216, 1824, 0, 0, 1024, 1536, 1024, 0]

theorem g11shS24_head : shardHeadOK 17 g11shS24root g11shS24tab.look 224 = true := by native_decide
theorem g11shS24_part :
    partOKP 11 g11shS24tab.look 224 parseNLine32 g11shS24cert 0 224 = true := by native_decide

theorem g11shS24 : ¬ canReach (extA 11 g11shS24root) 17 :=
  shard_sound g11shS24_head [(0, 224)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS24_part⟩
    nomatch hp)

/-- Shard 25: root claim `f < 17` (top entry 51), 24 entries. -/
def g11shS25info : String := include_str "../../../certs/g11sh/shard25.info"
def g11shS25tab : InfoTab3 := parseInfoTab3 11 g11shS25info
def g11shS25cert : String := include_str "../../../certs/g11sh/shard25.neg"
def g11shS25root : Array Nat := #[2, 0, 32, 48, 32, 0, 1024, 1792, 1536, 0, 0]

theorem g11shS25_head : shardHeadOK 17 g11shS25root g11shS25tab.look 24 = true := by native_decide
theorem g11shS25_part :
    partOKP 11 g11shS25tab.look 24 parseNLine32 g11shS25cert 0 24 = true := by native_decide

theorem g11shS25 : ¬ canReach (extA 11 g11shS25root) 17 :=
  shard_sound g11shS25_head [(0, 24)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS25_part⟩
    nomatch hp)

/-- Shard 26: root claim `f < 17` (top entry 52), 1 entries. -/
def g11shS26info : String := include_str "../../../certs/g11sh/shard26.info"
def g11shS26tab : InfoTab3 := parseInfoTab3 11 g11shS26info
def g11shS26cert : String := include_str "../../../certs/g11sh/shard26.neg"
def g11shS26root : Array Nat := #[0, 16, 24, 16, 0, 1152, 1792, 1024, 512, 0, 0]

theorem g11shS26_head : shardHeadOK 17 g11shS26root g11shS26tab.look 1 = true := by native_decide
theorem g11shS26_part :
    partOKP 11 g11shS26tab.look 1 parseNLine32 g11shS26cert 0 1 = true := by native_decide

theorem g11shS26 : ¬ canReach (extA 11 g11shS26root) 17 :=
  shard_sound g11shS26_head [(0, 1)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS26_part⟩
    nomatch hp)

/-- Shard 27: root claim `f < 17` (top entry 53), 2 entries. -/
def g11shS27info : String := include_str "../../../certs/g11sh/shard27.info"
def g11shS27tab : InfoTab3 := parseInfoTab3 11 g11shS27info
def g11shS27cert : String := include_str "../../../certs/g11sh/shard27.neg"
def g11shS27root : Array Nat := #[0, 16, 24, 16, 0, 1024, 1920, 0, 1536, 1024, 0]

theorem g11shS27_head : shardHeadOK 17 g11shS27root g11shS27tab.look 2 = true := by native_decide
theorem g11shS27_part :
    partOKP 11 g11shS27tab.look 2 parseNLine32 g11shS27cert 0 2 = true := by native_decide

theorem g11shS27 : ¬ canReach (extA 11 g11shS27root) 17 :=
  shard_sound g11shS27_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS27_part⟩
    nomatch hp)

/-- Shard 28: root claim `f < 17` (top entry 54), 256 entries. -/
def g11shS28info : String := include_str "../../../certs/g11sh/shard28.info"
def g11shS28tab : InfoTab3 := parseInfoTab3 11 g11shS28info
def g11shS28cert : String := include_str "../../../certs/g11sh/shard28.neg"
def g11shS28root : Array Nat := #[0, 4, 0, 1152, 768, 1600, 1024, 1024, 512, 0, 0]

theorem g11shS28_head : shardHeadOK 17 g11shS28root g11shS28tab.look 256 = true := by native_decide
theorem g11shS28_part :
    partOKP 11 g11shS28tab.look 256 parseNLine32 g11shS28cert 0 256 = true := by native_decide

theorem g11shS28 : ¬ canReach (extA 11 g11shS28root) 17 :=
  shard_sound g11shS28_head [(0, 256)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS28_part⟩
    nomatch hp)

/-- Shard 29: root claim `f < 17` (top entry 55), 224 entries. -/
def g11shS29info : String := include_str "../../../certs/g11sh/shard29.info"
def g11shS29tab : InfoTab3 := parseInfoTab3 11 g11shS29info
def g11shS29cert : String := include_str "../../../certs/g11sh/shard29.neg"
def g11shS29root : Array Nat := #[0, 4, 0, 1024, 512, 1984, 512, 1280, 1024, 0, 0]

theorem g11shS29_head : shardHeadOK 17 g11shS29root g11shS29tab.look 224 = true := by native_decide
theorem g11shS29_part :
    partOKP 11 g11shS29tab.look 224 parseNLine32 g11shS29cert 0 224 = true := by native_decide

theorem g11shS29 : ¬ canReach (extA 11 g11shS29root) 17 :=
  shard_sound g11shS29_head [(0, 224)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS29_part⟩
    nomatch hp)

/-- Shard 30: root claim `f < 17` (top entry 58), 77 entries. -/
def g11shS30info : String := include_str "../../../certs/g11sh/shard30.info"
def g11shS30tab : InfoTab3 := parseInfoTab3 11 g11shS30info
def g11shS30cert : String := include_str "../../../certs/g11sh/shard30.neg"
def g11shS30root : Array Nat := #[0, 0, 2040, 256, 128, 1600, 0, 0, 0, 1024, 0]

theorem g11shS30_head : shardHeadOK 17 g11shS30root g11shS30tab.look 77 = true := by native_decide
theorem g11shS30_part :
    partOKP 11 g11shS30tab.look 77 parseNLine32 g11shS30cert 0 77 = true := by native_decide

theorem g11shS30 : ¬ canReach (extA 11 g11shS30root) 17 :=
  shard_sound g11shS30_head [(0, 77)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS30_part⟩
    nomatch hp)

/-- Shard 31: root claim `f < 17` (top entry 59), 213 entries. -/
def g11shS31info : String := include_str "../../../certs/g11sh/shard31.info"
def g11shS31tab : InfoTab3 := parseInfoTab3 11 g11shS31info
def g11shS31cert : String := include_str "../../../certs/g11sh/shard31.neg"
def g11shS31root : Array Nat := #[0, 0, 2040, 0, 128, 1856, 0, 0, 1536, 0, 0]

theorem g11shS31_head : shardHeadOK 17 g11shS31root g11shS31tab.look 213 = true := by native_decide
theorem g11shS31_part :
    partOKP 11 g11shS31tab.look 213 parseNLine32 g11shS31cert 0 213 = true := by native_decide

theorem g11shS31 : ¬ canReach (extA 11 g11shS31root) 17 :=
  shard_sound g11shS31_head [(0, 213)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS31_part⟩
    nomatch hp)

/-- Shard 32: root claim `f < 17` (top entry 60), 21 entries. -/
def g11shS32info : String := include_str "../../../certs/g11sh/shard32.info"
def g11shS32tab : InfoTab3 := parseInfoTab3 11 g11shS32info
def g11shS32cert : String := include_str "../../../certs/g11sh/shard32.neg"
def g11shS32root : Array Nat := #[0, 0, 0, 2032, 256, 1536, 1664, 0, 0, 1024, 0]

theorem g11shS32_head : shardHeadOK 17 g11shS32root g11shS32tab.look 21 = true := by native_decide
theorem g11shS32_part :
    partOKP 11 g11shS32tab.look 21 parseNLine32 g11shS32cert 0 21 = true := by native_decide

theorem g11shS32 : ¬ canReach (extA 11 g11shS32root) 17 :=
  shard_sound g11shS32_head [(0, 21)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS32_part⟩
    nomatch hp)

/-- Shard 33: root claim `f < 17` (top entry 61), 2 entries. -/
def g11shS33info : String := include_str "../../../certs/g11sh/shard33.info"
def g11shS33tab : InfoTab3 := parseInfoTab3 11 g11shS33info
def g11shS33cert : String := include_str "../../../certs/g11sh/shard33.neg"
def g11shS33root : Array Nat := #[0, 0, 0, 2032, 0, 1152, 1792, 1024, 512, 0, 0]

theorem g11shS33_head : shardHeadOK 17 g11shS33root g11shS33tab.look 2 = true := by native_decide
theorem g11shS33_part :
    partOKP 11 g11shS33tab.look 2 parseNLine32 g11shS33cert 0 2 = true := by native_decide

theorem g11shS33 : ¬ canReach (extA 11 g11shS33root) 17 :=
  shard_sound g11shS33_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS33_part⟩
    nomatch hp)

/-- Shard 34: root claim `f < 17` (top entry 62), 2 entries. -/
def g11shS34info : String := include_str "../../../certs/g11sh/shard34.info"
def g11shS34tab : InfoTab3 := parseInfoTab3 11 g11shS34info
def g11shS34cert : String := include_str "../../../certs/g11sh/shard34.neg"
def g11shS34root : Array Nat := #[0, 0, 0, 2032, 0, 1024, 1920, 0, 1536, 1024, 0]

theorem g11shS34_head : shardHeadOK 17 g11shS34root g11shS34tab.look 2 = true := by native_decide
theorem g11shS34_part :
    partOKP 11 g11shS34tab.look 2 parseNLine32 g11shS34cert 0 2 = true := by native_decide

theorem g11shS34 : ¬ canReach (extA 11 g11shS34root) 17 :=
  shard_sound g11shS34_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS34_part⟩
    nomatch hp)

/-- Shard 35: root claim `f < 17` (top entry 63), 21 entries. -/
def g11shS35info : String := include_str "../../../certs/g11sh/shard35.info"
def g11shS35tab : InfoTab3 := parseInfoTab3 11 g11shS35info
def g11shS35cert : String := include_str "../../../certs/g11sh/shard35.neg"
def g11shS35root : Array Nat := #[0, 0, 1536, 1344, 1696, 128, 256, 0, 0, 1024, 0]

theorem g11shS35_head : shardHeadOK 17 g11shS35root g11shS35tab.look 21 = true := by native_decide
theorem g11shS35_part :
    partOKP 11 g11shS35tab.look 21 parseNLine32 g11shS35cert 0 21 = true := by native_decide

theorem g11shS35 : ¬ canReach (extA 11 g11shS35root) 17 :=
  shard_sound g11shS35_head [(0, 21)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS35_part⟩
    nomatch hp)

/-- Shard 36: root claim `f < 17` (top entry 64), 40 entries. -/
def g11shS36info : String := include_str "../../../certs/g11sh/shard36.info"
def g11shS36tab : InfoTab3 := parseInfoTab3 11 g11shS36info
def g11shS36cert : String := include_str "../../../certs/g11sh/shard36.neg"
def g11shS36root : Array Nat := #[0, 0, 1280, 704, 1824, 512, 128, 0, 1024, 0, 0]

theorem g11shS36_head : shardHeadOK 17 g11shS36root g11shS36tab.look 40 = true := by native_decide
theorem g11shS36_part :
    partOKP 11 g11shS36tab.look 40 parseNLine32 g11shS36cert 0 40 = true := by native_decide

theorem g11shS36 : ¬ canReach (extA 11 g11shS36root) 17 :=
  shard_sound g11shS36_head [(0, 40)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS36_part⟩
    nomatch hp)

/-- Shard 37: root claim `f < 17` (top entry 65), 116 entries. -/
def g11shS37info : String := include_str "../../../certs/g11sh/shard37.info"
def g11shS37tab : InfoTab3 := parseInfoTab3 11 g11shS37info
def g11shS37cert : String := include_str "../../../certs/g11sh/shard37.neg"
def g11shS37root : Array Nat := #[0, 0, 1280, 1792, 736, 512, 128, 0, 1024, 0, 0]

theorem g11shS37_head : shardHeadOK 17 g11shS37root g11shS37tab.look 116 = true := by native_decide
theorem g11shS37_part :
    partOKP 11 g11shS37tab.look 116 parseNLine32 g11shS37cert 0 116 = true := by native_decide

theorem g11shS37 : ¬ canReach (extA 11 g11shS37root) 17 :=
  shard_sound g11shS37_head [(0, 116)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS37_part⟩
    nomatch hp)

/-- Shard 38: root claim `f < 17` (top entry 66), 97 entries. -/
def g11shS38info : String := include_str "../../../certs/g11sh/shard38.info"
def g11shS38tab : InfoTab3 := parseInfoTab3 11 g11shS38info
def g11shS38cert : String := include_str "../../../certs/g11sh/shard38.neg"
def g11shS38root : Array Nat := #[0, 0, 0, 1184, 1856, 128, 1792, 0, 512, 0, 0]

theorem g11shS38_head : shardHeadOK 17 g11shS38root g11shS38tab.look 97 = true := by native_decide
theorem g11shS38_part :
    partOKP 11 g11shS38tab.look 97 parseNLine32 g11shS38cert 0 97 = true := by native_decide

theorem g11shS38 : ¬ canReach (extA 11 g11shS38root) 17 :=
  shard_sound g11shS38_head [(0, 97)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS38_part⟩
    nomatch hp)

/-- Shard 39: root claim `f < 17` (top entry 67), 16 entries. -/
def g11shS39info : String := include_str "../../../certs/g11sh/shard39.info"
def g11shS39tab : InfoTab3 := parseInfoTab3 11 g11shS39info
def g11shS39cert : String := include_str "../../../certs/g11sh/shard39.neg"
def g11shS39root : Array Nat := #[0, 0, 0, 1728, 1824, 256, 1664, 0, 0, 1024, 0]

theorem g11shS39_head : shardHeadOK 17 g11shS39root g11shS39tab.look 16 = true := by native_decide
theorem g11shS39_part :
    partOKP 11 g11shS39tab.look 16 parseNLine32 g11shS39cert 0 16 = true := by native_decide

theorem g11shS39 : ¬ canReach (extA 11 g11shS39root) 17 :=
  shard_sound g11shS39_head [(0, 16)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS39_part⟩
    nomatch hp)

end NoisyTournament.LB.GCert
