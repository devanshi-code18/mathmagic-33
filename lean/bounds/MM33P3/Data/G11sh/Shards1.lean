import MM33P3.GCert.Shard

/-! Shards 40..79 of the sharded refutation `g11sh` (data: certs/g11sh/shard<k>.info, .neg). -/

namespace NoisyTournament.LB.GCert

/-- Shard 40: root claim `f < 17` (top entry 68), 14 entries. -/
def g11shS40info : String := include_str "../../../certs/g11sh/shard40.info"
def g11shS40tab : InfoTab3 := parseInfoTab3 11 g11shS40info
def g11shS40cert : String := include_str "../../../certs/g11sh/shard40.neg"
def g11shS40root : Array Nat := #[0, 0, 0, 1824, 1984, 256, 1664, 0, 0, 1024, 0]

theorem g11shS40_head : shardHeadOK 17 g11shS40root g11shS40tab.look 14 = true := by native_decide
theorem g11shS40_part :
    partOKP 11 g11shS40tab.look 14 parseNLine32 g11shS40cert 0 14 = true := by native_decide

theorem g11shS40 : ¬ canReach (extA 11 g11shS40root) 17 :=
  shard_sound g11shS40_head [(0, 14)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS40_part⟩
    nomatch hp)

/-- Shard 41: root claim `f < 17` (top entry 69), 29 entries. -/
def g11shS41info : String := include_str "../../../certs/g11sh/shard41.info"
def g11shS41tab : InfoTab3 := parseInfoTab3 11 g11shS41info
def g11shS41cert : String := include_str "../../../certs/g11sh/shard41.neg"
def g11shS41root : Array Nat := #[0, 0, 0, 1920, 1632, 1024, 512, 1280, 1024, 0, 0]

theorem g11shS41_head : shardHeadOK 17 g11shS41root g11shS41tab.look 29 = true := by native_decide
theorem g11shS41_part :
    partOKP 11 g11shS41tab.look 29 parseNLine32 g11shS41cert 0 29 = true := by native_decide

theorem g11shS41 : ¬ canReach (extA 11 g11shS41root) 17 :=
  shard_sound g11shS41_head [(0, 29)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS41_part⟩
    nomatch hp)

/-- Shard 42: root claim `f < 17` (top entry 70), 34 entries. -/
def g11shS42info : String := include_str "../../../certs/g11sh/shard42.info"
def g11shS42tab : InfoTab3 := parseInfoTab3 11 g11shS42info
def g11shS42cert : String := include_str "../../../certs/g11sh/shard42.neg"
def g11shS42root : Array Nat := #[0, 0, 0, 1856, 1696, 1024, 256, 1536, 0, 1024, 0]

theorem g11shS42_head : shardHeadOK 17 g11shS42root g11shS42tab.look 34 = true := by native_decide
theorem g11shS42_part :
    partOKP 11 g11shS42tab.look 34 parseNLine32 g11shS42cert 0 34 = true := by native_decide

theorem g11shS42 : ¬ canReach (extA 11 g11shS42root) 17 :=
  shard_sound g11shS42_head [(0, 34)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS42_part⟩
    nomatch hp)

/-- Shard 43: root claim `f < 17` (top entry 71), 138 entries. -/
def g11shS43info : String := include_str "../../../certs/g11sh/shard43.info"
def g11shS43tab : InfoTab3 := parseInfoTab3 11 g11shS43info
def g11shS43cert : String := include_str "../../../certs/g11sh/shard43.neg"
def g11shS43root : Array Nat := #[0, 0, 0, 1664, 1376, 1024, 256, 1536, 0, 1024, 0]

theorem g11shS43_head : shardHeadOK 17 g11shS43root g11shS43tab.look 138 = true := by native_decide
theorem g11shS43_part :
    partOKP 11 g11shS43tab.look 138 parseNLine32 g11shS43cert 0 138 = true := by native_decide

theorem g11shS43 : ¬ canReach (extA 11 g11shS43root) 17 :=
  shard_sound g11shS43_head [(0, 138)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS43_part⟩
    nomatch hp)

/-- Shard 44: root claim `f < 17` (top entry 72), 2 entries. -/
def g11shS44info : String := include_str "../../../certs/g11sh/shard44.info"
def g11shS44tab : InfoTab3 := parseInfoTab3 11 g11shS44info
def g11shS44cert : String := include_str "../../../certs/g11sh/shard44.neg"
def g11shS44root : Array Nat := #[0, 0, 1552, 2016, 0, 256, 1664, 0, 0, 1024, 0]

theorem g11shS44_head : shardHeadOK 17 g11shS44root g11shS44tab.look 2 = true := by native_decide
theorem g11shS44_part :
    partOKP 11 g11shS44tab.look 2 parseNLine32 g11shS44cert 0 2 = true := by native_decide

theorem g11shS44 : ¬ canReach (extA 11 g11shS44root) 17 :=
  shard_sound g11shS44_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS44_part⟩
    nomatch hp)

/-- Shard 45: root claim `f < 17` (top entry 74), 27 entries. -/
def g11shS45info : String := include_str "../../../certs/g11sh/shard45.info"
def g11shS45tab : InfoTab3 := parseInfoTab3 11 g11shS45info
def g11shS45cert : String := include_str "../../../certs/g11sh/shard45.neg"
def g11shS45root : Array Nat := #[0, 0, 0, 1792, 2016, 0, 1920, 1024, 512, 0, 0]

theorem g11shS45_head : shardHeadOK 17 g11shS45root g11shS45tab.look 27 = true := by native_decide
theorem g11shS45_part :
    partOKP 11 g11shS45tab.look 27 parseNLine32 g11shS45cert 0 27 = true := by native_decide

theorem g11shS45 : ¬ canReach (extA 11 g11shS45root) 17 :=
  shard_sound g11shS45_head [(0, 27)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS45_part⟩
    nomatch hp)

/-- Shard 46: root claim `f < 17` (top entry 75), 11 entries. -/
def g11shS46info : String := include_str "../../../certs/g11sh/shard46.info"
def g11shS46tab : InfoTab3 := parseInfoTab3 11 g11shS46info
def g11shS46cert : String := include_str "../../../certs/g11sh/shard46.neg"
def g11shS46root : Array Nat := #[0, 0, 0, 1600, 1952, 0, 1536, 1792, 0, 1024, 0]

theorem g11shS46_head : shardHeadOK 17 g11shS46root g11shS46tab.look 11 = true := by native_decide
theorem g11shS46_part :
    partOKP 11 g11shS46tab.look 11 parseNLine32 g11shS46cert 0 11 = true := by native_decide

theorem g11shS46 : ¬ canReach (extA 11 g11shS46root) 17 :=
  shard_sound g11shS46_head [(0, 11)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS46_part⟩
    nomatch hp)

/-- Shard 47: root claim `f < 17` (top entry 76), 20 entries. -/
def g11shS47info : String := include_str "../../../certs/g11sh/shard47.info"
def g11shS47tab : InfoTab3 := parseInfoTab3 11 g11shS47info
def g11shS47cert : String := include_str "../../../certs/g11sh/shard47.neg"
def g11shS47root : Array Nat := #[0, 0, 1056, 576, 1920, 1024, 512, 1280, 0, 0, 0]

theorem g11shS47_head : shardHeadOK 17 g11shS47root g11shS47tab.look 20 = true := by native_decide
theorem g11shS47_part :
    partOKP 11 g11shS47tab.look 20 parseNLine32 g11shS47cert 0 20 = true := by native_decide

theorem g11shS47 : ¬ canReach (extA 11 g11shS47root) 17 :=
  shard_sound g11shS47_head [(0, 20)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS47_part⟩
    nomatch hp)

/-- Shard 48: root claim `f < 17` (top entry 77), 40 entries. -/
def g11shS48info : String := include_str "../../../certs/g11sh/shard48.info"
def g11shS48tab : InfoTab3 := parseInfoTab3 11 g11shS48info
def g11shS48cert : String := include_str "../../../certs/g11sh/shard48.neg"
def g11shS48root : Array Nat := #[0, 0, 576, 1408, 1568, 1024, 512, 1280, 0, 0, 0]

theorem g11shS48_head : shardHeadOK 17 g11shS48root g11shS48tab.look 40 = true := by native_decide
theorem g11shS48_part :
    partOKP 11 g11shS48tab.look 40 parseNLine32 g11shS48cert 0 40 = true := by native_decide

theorem g11shS48 : ¬ canReach (extA 11 g11shS48root) 17 :=
  shard_sound g11shS48_head [(0, 40)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS48_part⟩
    nomatch hp)

/-- Shard 49: root claim `f < 17` (top entry 78), 116 entries. -/
def g11shS49info : String := include_str "../../../certs/g11sh/shard49.info"
def g11shS49tab : InfoTab3 := parseInfoTab3 11 g11shS49info
def g11shS49cert : String := include_str "../../../certs/g11sh/shard49.neg"
def g11shS49root : Array Nat := #[0, 0, 1088, 896, 1568, 1024, 1024, 768, 0, 0, 0]

theorem g11shS49_head : shardHeadOK 17 g11shS49root g11shS49tab.look 116 = true := by native_decide
theorem g11shS49_part :
    partOKP 11 g11shS49tab.look 116 parseNLine32 g11shS49cert 0 116 = true := by native_decide

theorem g11shS49 : ¬ canReach (extA 11 g11shS49root) 17 :=
  shard_sound g11shS49_head [(0, 116)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS49_part⟩
    nomatch hp)

/-- Shard 50: root claim `f < 17` (top entry 79), 29 entries. -/
def g11shS50info : String := include_str "../../../certs/g11sh/shard50.info"
def g11shS50tab : InfoTab3 := parseInfoTab3 11 g11shS50info
def g11shS50cert : String := include_str "../../../certs/g11sh/shard50.neg"
def g11shS50root : Array Nat := #[0, 0, 0, 1600, 1952, 1024, 1024, 768, 512, 0, 0]

theorem g11shS50_head : shardHeadOK 17 g11shS50root g11shS50tab.look 29 = true := by native_decide
theorem g11shS50_part :
    partOKP 11 g11shS50tab.look 29 parseNLine32 g11shS50cert 0 29 = true := by native_decide

theorem g11shS50 : ¬ canReach (extA 11 g11shS50root) 17 :=
  shard_sound g11shS50_head [(0, 29)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS50_part⟩
    nomatch hp)

/-- Shard 51: root claim `f < 17` (top entry 80), 34 entries. -/
def g11shS51info : String := include_str "../../../certs/g11sh/shard51.info"
def g11shS51tab : InfoTab3 := parseInfoTab3 11 g11shS51info
def g11shS51cert : String := include_str "../../../certs/g11sh/shard51.neg"
def g11shS51root : Array Nat := #[0, 0, 0, 1088, 1952, 512, 1024, 1792, 512, 0, 0]

theorem g11shS51_head : shardHeadOK 17 g11shS51root g11shS51tab.look 34 = true := by native_decide
theorem g11shS51_part :
    partOKP 11 g11shS51tab.look 34 parseNLine32 g11shS51cert 0 34 = true := by native_decide

theorem g11shS51 : ¬ canReach (extA 11 g11shS51root) 17 :=
  shard_sound g11shS51_head [(0, 34)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS51_part⟩
    nomatch hp)

/-- Shard 52: root claim `f < 17` (top entry 81), 128 entries. -/
def g11shS52info : String := include_str "../../../certs/g11sh/shard52.info"
def g11shS52tab : InfoTab3 := parseInfoTab3 11 g11shS52info
def g11shS52cert : String := include_str "../../../certs/g11sh/shard52.neg"
def g11shS52root : Array Nat := #[0, 0, 0, 1088, 1952, 1024, 1024, 768, 512, 0, 0]

theorem g11shS52_head : shardHeadOK 17 g11shS52root g11shS52tab.look 128 = true := by native_decide
theorem g11shS52_part :
    partOKP 11 g11shS52tab.look 128 parseNLine32 g11shS52cert 0 128 = true := by native_decide

theorem g11shS52 : ¬ canReach (extA 11 g11shS52root) 17 :=
  shard_sound g11shS52_head [(0, 128)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS52_part⟩
    nomatch hp)

/-- Shard 53: root claim `f < 17` (top entry 82), 96 entries. -/
def g11shS53info : String := include_str "../../../certs/g11sh/shard53.info"
def g11shS53tab : InfoTab3 := parseInfoTab3 11 g11shS53info
def g11shS53cert : String := include_str "../../../certs/g11sh/shard53.neg"
def g11shS53root : Array Nat := #[0, 0, 0, 320, 1792, 1664, 256, 1536, 0, 1024, 0]

theorem g11shS53_head : shardHeadOK 17 g11shS53root g11shS53tab.look 96 = true := by native_decide
theorem g11shS53_part :
    partOKP 11 g11shS53tab.look 96 parseNLine32 g11shS53cert 0 96 = true := by native_decide

theorem g11shS53 : ¬ canReach (extA 11 g11shS53root) 17 :=
  shard_sound g11shS53_head [(0, 96)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS53_part⟩
    nomatch hp)

/-- Shard 54: root claim `f < 17` (top entry 83), 16 entries. -/
def g11shS54info : String := include_str "../../../certs/g11sh/shard54.info"
def g11shS54tab : InfoTab3 := parseInfoTab3 11 g11shS54info
def g11shS54cert : String := include_str "../../../certs/g11sh/shard54.neg"
def g11shS54root : Array Nat := #[0, 0, 0, 768, 1088, 1920, 1024, 1792, 512, 0, 0]

theorem g11shS54_head : shardHeadOK 17 g11shS54root g11shS54tab.look 16 = true := by native_decide
theorem g11shS54_part :
    partOKP 11 g11shS54tab.look 16 parseNLine32 g11shS54cert 0 16 = true := by native_decide

theorem g11shS54 : ¬ canReach (extA 11 g11shS54root) 17 :=
  shard_sound g11shS54_head [(0, 16)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS54_part⟩
    nomatch hp)

/-- Shard 55: root claim `f < 17` (top entry 84), 14 entries. -/
def g11shS55info : String := include_str "../../../certs/g11sh/shard55.info"
def g11shS55tab : InfoTab3 := parseInfoTab3 11 g11shS55info
def g11shS55cert : String := include_str "../../../certs/g11sh/shard55.neg"
def g11shS55root : Array Nat := #[0, 0, 0, 1280, 1600, 1920, 512, 1792, 1024, 0, 0]

theorem g11shS55_head : shardHeadOK 17 g11shS55root g11shS55tab.look 14 = true := by native_decide
theorem g11shS55_part :
    partOKP 11 g11shS55tab.look 14 parseNLine32 g11shS55cert 0 14 = true := by native_decide

theorem g11shS55 : ¬ canReach (extA 11 g11shS55root) 17 :=
  shard_sound g11shS55_head [(0, 14)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS55_part⟩
    nomatch hp)

/-- Shard 56: root claim `f < 17` (top entry 85), 2 entries. -/
def g11shS56info : String := include_str "../../../certs/g11sh/shard56.info"
def g11shS56tab : InfoTab3 := parseInfoTab3 11 g11shS56info
def g11shS56cert : String := include_str "../../../certs/g11sh/shard56.neg"
def g11shS56root : Array Nat := #[0, 0, 256, 1536, 1088, 1920, 1024, 1792, 0, 1024, 0]

theorem g11shS56_head : shardHeadOK 17 g11shS56root g11shS56tab.look 2 = true := by native_decide
theorem g11shS56_part :
    partOKP 11 g11shS56tab.look 2 parseNLine32 g11shS56cert 0 2 = true := by native_decide

theorem g11shS56 : ¬ canReach (extA 11 g11shS56root) 17 :=
  shard_sound g11shS56_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS56_part⟩
    nomatch hp)

/-- Shard 57: root claim `f < 17` (top entry 87), 27 entries. -/
def g11shS57info : String := include_str "../../../certs/g11sh/shard57.info"
def g11shS57tab : InfoTab3 := parseInfoTab3 11 g11shS57info
def g11shS57cert : String := include_str "../../../certs/g11sh/shard57.neg"
def g11shS57root : Array Nat := #[0, 0, 0, 1024, 1920, 1856, 1536, 1792, 0, 1024, 0]

theorem g11shS57_head : shardHeadOK 17 g11shS57root g11shS57tab.look 27 = true := by native_decide
theorem g11shS57_part :
    partOKP 11 g11shS57tab.look 27 parseNLine32 g11shS57cert 0 27 = true := by native_decide

theorem g11shS57 : ¬ canReach (extA 11 g11shS57root) 17 :=
  shard_sound g11shS57_head [(0, 27)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS57_part⟩
    nomatch hp)

/-- Shard 58: root claim `f < 17` (top entry 88), 12 entries. -/
def g11shS58info : String := include_str "../../../certs/g11sh/shard58.info"
def g11shS58tab : InfoTab3 := parseInfoTab3 11 g11shS58info
def g11shS58cert : String := include_str "../../../certs/g11sh/shard58.neg"
def g11shS58root : Array Nat := #[0, 0, 0, 1024, 1536, 1984, 1920, 256, 0, 1024, 0]

theorem g11shS58_head : shardHeadOK 17 g11shS58root g11shS58tab.look 12 = true := by native_decide
theorem g11shS58_part :
    partOKP 11 g11shS58tab.look 12 parseNLine32 g11shS58cert 0 12 = true := by native_decide

theorem g11shS58 : ¬ canReach (extA 11 g11shS58root) 17 :=
  shard_sound g11shS58_head [(0, 12)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS58_part⟩
    nomatch hp)

/-- Shard 59: root claim `f < 17` (top entry 89), 77 entries. -/
def g11shS59info : String := include_str "../../../certs/g11sh/shard59.info"
def g11shS59tab : InfoTab3 := parseInfoTab3 11 g11shS59info
def g11shS59cert : String := include_str "../../../certs/g11sh/shard59.neg"
def g11shS59root : Array Nat := #[0, 0, 1536, 1152, 1088, 1792, 1024, 1024, 1536, 1024, 0]

theorem g11shS59_head : shardHeadOK 17 g11shS59root g11shS59tab.look 77 = true := by native_decide
theorem g11shS59_part :
    partOKP 11 g11shS59tab.look 77 parseNLine32 g11shS59cert 0 77 = true := by native_decide

theorem g11shS59 : ¬ canReach (extA 11 g11shS59root) 17 :=
  shard_sound g11shS59_head [(0, 77)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS59_part⟩
    nomatch hp)

/-- Shard 60: root claim `f < 17` (top entry 90), 262 entries. -/
def g11shS60info : String := include_str "../../../certs/g11sh/shard60.info"
def g11shS60tab : InfoTab3 := parseInfoTab3 11 g11shS60info
def g11shS60cert : String := include_str "../../../certs/g11sh/shard60.neg"
def g11shS60root : Array Nat := #[0, 0, 1024, 1536, 1152, 1792, 1792, 1024, 1536, 1024, 0]

theorem g11shS60_head : shardHeadOK 17 g11shS60root g11shS60tab.look 262 = true := by native_decide
theorem g11shS60_part :
    partOKP 11 g11shS60tab.look 262 parseNLine32 g11shS60cert 0 262 = true := by native_decide

theorem g11shS60 : ¬ canReach (extA 11 g11shS60root) 17 :=
  shard_sound g11shS60_head [(0, 262)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS60_part⟩
    nomatch hp)

/-- Shard 61: root claim `f < 17` (top entry 91), 21 entries. -/
def g11shS61info : String := include_str "../../../certs/g11sh/shard61.info"
def g11shS61tab : InfoTab3 := parseInfoTab3 11 g11shS61info
def g11shS61cert : String := include_str "../../../certs/g11sh/shard61.neg"
def g11shS61root : Array Nat := #[0, 0, 0, 1536, 1088, 1920, 1024, 1792, 1024, 1024, 0]

theorem g11shS61_head : shardHeadOK 17 g11shS61root g11shS61tab.look 21 = true := by native_decide
theorem g11shS61_part :
    partOKP 11 g11shS61tab.look 21 parseNLine32 g11shS61cert 0 21 = true := by native_decide

theorem g11shS61 : ¬ canReach (extA 11 g11shS61root) 17 :=
  shard_sound g11shS61_head [(0, 21)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS61_part⟩
    nomatch hp)

/-- Shard 62: root claim `f < 17` (top entry 92), 2 entries. -/
def g11shS62info : String := include_str "../../../certs/g11sh/shard62.info"
def g11shS62tab : InfoTab3 := parseInfoTab3 11 g11shS62info
def g11shS62cert : String := include_str "../../../certs/g11sh/shard62.neg"
def g11shS62root : Array Nat := #[0, 0, 0, 1024, 1600, 1920, 1536, 1280, 1024, 1024, 0]

theorem g11shS62_head : shardHeadOK 17 g11shS62root g11shS62tab.look 2 = true := by native_decide
theorem g11shS62_part :
    partOKP 11 g11shS62tab.look 2 parseNLine32 g11shS62cert 0 2 = true := by native_decide

theorem g11shS62 : ¬ canReach (extA 11 g11shS62root) 17 :=
  shard_sound g11shS62_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS62_part⟩
    nomatch hp)

/-- Shard 63: root claim `f < 17` (top entry 93), 2 entries. -/
def g11shS63info : String := include_str "../../../certs/g11sh/shard63.info"
def g11shS63tab : InfoTab3 := parseInfoTab3 11 g11shS63info
def g11shS63cert : String := include_str "../../../certs/g11sh/shard63.neg"
def g11shS63root : Array Nat := #[0, 0, 0, 1024, 1536, 1984, 1024, 1792, 1536, 1024, 0]

theorem g11shS63_head : shardHeadOK 17 g11shS63root g11shS63tab.look 2 = true := by native_decide
theorem g11shS63_part :
    partOKP 11 g11shS63tab.look 2 parseNLine32 g11shS63cert 0 2 = true := by native_decide

theorem g11shS63 : ¬ canReach (extA 11 g11shS63root) 17 :=
  shard_sound g11shS63_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS63_part⟩
    nomatch hp)

/-- Shard 64: root claim `f < 16` (top entry 94), 41 entries. -/
def g11shS64info : String := include_str "../../../certs/g11sh/shard64.info"
def g11shS64tab : InfoTab3 := parseInfoTab3 11 g11shS64info
def g11shS64cert : String := include_str "../../../certs/g11sh/shard64.neg"
def g11shS64root : Array Nat := #[2, 0, 2040, 256, 128, 1600, 0, 0, 0, 1024, 0]

theorem g11shS64_head : shardHeadOK 16 g11shS64root g11shS64tab.look 41 = true := by native_decide
theorem g11shS64_part :
    partOKP 11 g11shS64tab.look 41 parseNLine32 g11shS64cert 0 41 = true := by native_decide

theorem g11shS64 : ¬ canReach (extA 11 g11shS64root) 16 :=
  shard_sound g11shS64_head [(0, 41)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS64_part⟩
    nomatch hp)

/-- Shard 65: root claim `f < 16` (top entry 95), 120 entries. -/
def g11shS65info : String := include_str "../../../certs/g11sh/shard65.info"
def g11shS65tab : InfoTab3 := parseInfoTab3 11 g11shS65info
def g11shS65cert : String := include_str "../../../certs/g11sh/shard65.neg"
def g11shS65root : Array Nat := #[2, 0, 2040, 0, 128, 1856, 0, 0, 1536, 0, 0]

theorem g11shS65_head : shardHeadOK 16 g11shS65root g11shS65tab.look 120 = true := by native_decide
theorem g11shS65_part :
    partOKP 11 g11shS65tab.look 120 parseNLine32 g11shS65cert 0 120 = true := by native_decide

theorem g11shS65 : ¬ canReach (extA 11 g11shS65root) 16 :=
  shard_sound g11shS65_head [(0, 120)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS65_part⟩
    nomatch hp)

/-- Shard 66: root claim `f < 16` (top entry 96), 109 entries. -/
def g11shS66info : String := include_str "../../../certs/g11sh/shard66.info"
def g11shS66tab : InfoTab3 := parseInfoTab3 11 g11shS66info
def g11shS66cert : String := include_str "../../../certs/g11sh/shard66.neg"
def g11shS66root : Array Nat := #[0, 1936, 2024, 0, 0, 64, 0, 1792, 0, 1024, 0]

theorem g11shS66_head : shardHeadOK 16 g11shS66root g11shS66tab.look 109 = true := by native_decide
theorem g11shS66_part :
    partOKP 11 g11shS66tab.look 109 parseNLine32 g11shS66cert 0 109 = true := by native_decide

theorem g11shS66 : ¬ canReach (extA 11 g11shS66root) 16 :=
  shard_sound g11shS66_head [(0, 109)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS66_part⟩
    nomatch hp)

/-- Shard 67: root claim `f < 16` (top entry 97), 61 entries. -/
def g11shS67info : String := include_str "../../../certs/g11sh/shard67.info"
def g11shS67tab : InfoTab3 := parseInfoTab3 11 g11shS67info
def g11shS67cert : String := include_str "../../../certs/g11sh/shard67.neg"
def g11shS67root : Array Nat := #[0, 1040, 2024, 0, 1024, 128, 1792, 0, 512, 0, 0]

theorem g11shS67_head : shardHeadOK 16 g11shS67root g11shS67tab.look 61 = true := by native_decide
theorem g11shS67_part :
    partOKP 11 g11shS67tab.look 61 parseNLine32 g11shS67cert 0 61 = true := by native_decide

theorem g11shS67 : ¬ canReach (extA 11 g11shS67root) 16 :=
  shard_sound g11shS67_head [(0, 61)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS67_part⟩
    nomatch hp)

/-- Shard 68: root claim `f < 16` (top entry 98), 15 entries. -/
def g11shS68info : String := include_str "../../../certs/g11sh/shard68.info"
def g11shS68tab : InfoTab3 := parseInfoTab3 11 g11shS68info
def g11shS68cert : String := include_str "../../../certs/g11sh/shard68.neg"
def g11shS68root : Array Nat := #[0, 1024, 2040, 0, 1152, 832, 0, 1024, 512, 0, 0]

theorem g11shS68_head : shardHeadOK 16 g11shS68root g11shS68tab.look 15 = true := by native_decide
theorem g11shS68_part :
    partOKP 11 g11shS68tab.look 15 parseNLine32 g11shS68cert 0 15 = true := by native_decide

theorem g11shS68 : ¬ canReach (extA 11 g11shS68root) 16 :=
  shard_sound g11shS68_head [(0, 15)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS68_part⟩
    nomatch hp)

/-- Shard 69: root claim `f < 16` (top entry 99), 20 entries. -/
def g11shS69info : String := include_str "../../../certs/g11sh/shard69.info"
def g11shS69tab : InfoTab3 := parseInfoTab3 11 g11shS69info
def g11shS69cert : String := include_str "../../../certs/g11sh/shard69.neg"
def g11shS69root : Array Nat := #[0, 4, 0, 2032, 256, 1536, 1664, 0, 0, 1024, 0]

theorem g11shS69_head : shardHeadOK 16 g11shS69root g11shS69tab.look 20 = true := by native_decide
theorem g11shS69_part :
    partOKP 11 g11shS69tab.look 20 parseNLine32 g11shS69cert 0 20 = true := by native_decide

theorem g11shS69 : ¬ canReach (extA 11 g11shS69root) 16 :=
  shard_sound g11shS69_head [(0, 20)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS69_part⟩
    nomatch hp)

/-- Shard 70: root claim `f < 16` (top entry 100), 1 entries. -/
def g11shS70info : String := include_str "../../../certs/g11sh/shard70.info"
def g11shS70tab : InfoTab3 := parseInfoTab3 11 g11shS70info
def g11shS70cert : String := include_str "../../../certs/g11sh/shard70.neg"
def g11shS70root : Array Nat := #[0, 4, 0, 2032, 0, 1152, 1792, 1024, 512, 0, 0]

theorem g11shS70_head : shardHeadOK 16 g11shS70root g11shS70tab.look 1 = true := by native_decide
theorem g11shS70_part :
    partOKP 11 g11shS70tab.look 1 parseNLine32 g11shS70cert 0 1 = true := by native_decide

theorem g11shS70 : ¬ canReach (extA 11 g11shS70root) 16 :=
  shard_sound g11shS70_head [(0, 1)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS70_part⟩
    nomatch hp)

/-- Shard 71: root claim `f < 16` (top entry 101), 1 entries. -/
def g11shS71info : String := include_str "../../../certs/g11sh/shard71.info"
def g11shS71tab : InfoTab3 := parseInfoTab3 11 g11shS71info
def g11shS71cert : String := include_str "../../../certs/g11sh/shard71.neg"
def g11shS71root : Array Nat := #[0, 4, 0, 2032, 0, 1024, 1920, 0, 1536, 1024, 0]

theorem g11shS71_head : shardHeadOK 16 g11shS71root g11shS71tab.look 1 = true := by native_decide
theorem g11shS71_part :
    partOKP 11 g11shS71tab.look 1 parseNLine32 g11shS71cert 0 1 = true := by native_decide

theorem g11shS71 : ¬ canReach (extA 11 g11shS71root) 16 :=
  shard_sound g11shS71_head [(0, 1)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS71_part⟩
    nomatch hp)

/-- Shard 72: root claim `f < 16` (top entry 102), 1 entries. -/
def g11shS72info : String := include_str "../../../certs/g11sh/shard72.info"
def g11shS72tab : InfoTab3 := parseInfoTab3 11 g11shS72info
def g11shS72cert : String := include_str "../../../certs/g11sh/shard72.neg"
def g11shS72root : Array Nat := #[2, 0, 1552, 2016, 0, 256, 1664, 0, 0, 1024, 0]

theorem g11shS72_head : shardHeadOK 16 g11shS72root g11shS72tab.look 1 = true := by native_decide
theorem g11shS72_part :
    partOKP 11 g11shS72tab.look 1 parseNLine32 g11shS72cert 0 1 = true := by native_decide

theorem g11shS72 : ¬ canReach (extA 11 g11shS72root) 16 :=
  shard_sound g11shS72_head [(0, 1)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS72_part⟩
    nomatch hp)

/-- Shard 73: root claim `f < 16` (top entry 103), 152 entries. -/
def g11shS73info : String := include_str "../../../certs/g11sh/shard73.info"
def g11shS73tab : InfoTab3 := parseInfoTab3 11 g11shS73info
def g11shS73cert : String := include_str "../../../certs/g11sh/shard73.neg"
def g11shS73root : Array Nat := #[0, 1552, 2024, 0, 0, 1984, 0, 256, 0, 1024, 0]

theorem g11shS73_head : shardHeadOK 16 g11shS73root g11shS73tab.look 152 = true := by native_decide
theorem g11shS73_part :
    partOKP 11 g11shS73tab.look 152 parseNLine32 g11shS73cert 0 152 = true := by native_decide

theorem g11shS73 : ¬ canReach (extA 11 g11shS73root) 16 :=
  shard_sound g11shS73_head [(0, 152)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS73_part⟩
    nomatch hp)

/-- Shard 74: root claim `f < 16` (top entry 104), 2 entries. -/
def g11shS74info : String := include_str "../../../certs/g11sh/shard74.info"
def g11shS74tab : InfoTab3 := parseInfoTab3 11 g11shS74info
def g11shS74cert : String := include_str "../../../certs/g11sh/shard74.neg"
def g11shS74root : Array Nat := #[0, 288, 1792, 1744, 0, 256, 1664, 0, 0, 1024, 0]

theorem g11shS74_head : shardHeadOK 16 g11shS74root g11shS74tab.look 2 = true := by native_decide
theorem g11shS74_part :
    partOKP 11 g11shS74tab.look 2 parseNLine32 g11shS74cert 0 2 = true := by native_decide

theorem g11shS74 : ¬ canReach (extA 11 g11shS74root) 16 :=
  shard_sound g11shS74_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS74_part⟩
    nomatch hp)

/-- Shard 75: root claim `f < 16` (top entry 105), 44 entries. -/
def g11shS75info : String := include_str "../../../certs/g11sh/shard75.info"
def g11shS75tab : InfoTab3 := parseInfoTab3 11 g11shS75info
def g11shS75cert : String := include_str "../../../certs/g11sh/shard75.neg"
def g11shS75root : Array Nat := #[0, 1088, 800, 1936, 0, 0, 1024, 1792, 512, 0, 0]

theorem g11shS75_head : shardHeadOK 16 g11shS75root g11shS75tab.look 44 = true := by native_decide
theorem g11shS75_part :
    partOKP 11 g11shS75tab.look 44 parseNLine32 g11shS75cert 0 44 = true := by native_decide

theorem g11shS75 : ¬ canReach (extA 11 g11shS75root) 16 :=
  shard_sound g11shS75_head [(0, 44)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS75_part⟩
    nomatch hp)

/-- Shard 76: root claim `f < 16` (top entry 106), 12 entries. -/
def g11shS76info : String := include_str "../../../certs/g11sh/shard76.info"
def g11shS76tab : InfoTab3 := parseInfoTab3 11 g11shS76info
def g11shS76cert : String := include_str "../../../certs/g11sh/shard76.neg"
def g11shS76root : Array Nat := #[0, 4, 0, 1824, 1984, 256, 1664, 0, 0, 1024, 0]

theorem g11shS76_head : shardHeadOK 16 g11shS76root g11shS76tab.look 12 = true := by native_decide
theorem g11shS76_part :
    partOKP 11 g11shS76tab.look 12 parseNLine32 g11shS76cert 0 12 = true := by native_decide

theorem g11shS76 : ¬ canReach (extA 11 g11shS76root) 16 :=
  shard_sound g11shS76_head [(0, 12)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS76_part⟩
    nomatch hp)

/-- Shard 77: root claim `f < 16` (top entry 108), 21 entries. -/
def g11shS77info : String := include_str "../../../certs/g11sh/shard77.info"
def g11shS77tab : InfoTab3 := parseInfoTab3 11 g11shS77info
def g11shS77cert : String := include_str "../../../certs/g11sh/shard77.neg"
def g11shS77root : Array Nat := #[0, 4, 0, 1792, 2016, 0, 1920, 1024, 512, 0, 0]

theorem g11shS77_head : shardHeadOK 16 g11shS77root g11shS77tab.look 21 = true := by native_decide
theorem g11shS77_part :
    partOKP 11 g11shS77tab.look 21 parseNLine32 g11shS77cert 0 21 = true := by native_decide

theorem g11shS77 : ¬ canReach (extA 11 g11shS77root) 16 :=
  shard_sound g11shS77_head [(0, 21)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS77_part⟩
    nomatch hp)

/-- Shard 78: root claim `f < 16` (top entry 109), 10 entries. -/
def g11shS78info : String := include_str "../../../certs/g11sh/shard78.info"
def g11shS78tab : InfoTab3 := parseInfoTab3 11 g11shS78info
def g11shS78cert : String := include_str "../../../certs/g11sh/shard78.neg"
def g11shS78root : Array Nat := #[0, 4, 0, 1600, 1952, 0, 1536, 1792, 0, 1024, 0]

theorem g11shS78_head : shardHeadOK 16 g11shS78root g11shS78tab.look 10 = true := by native_decide
theorem g11shS78_part :
    partOKP 11 g11shS78tab.look 10 parseNLine32 g11shS78cert 0 10 = true := by native_decide

theorem g11shS78 : ¬ canReach (extA 11 g11shS78root) 16 :=
  shard_sound g11shS78_head [(0, 10)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS78_part⟩
    nomatch hp)

/-- Shard 79: root claim `f < 16` (top entry 110), 1 entries. -/
def g11shS79info : String := include_str "../../../certs/g11sh/shard79.info"
def g11shS79tab : InfoTab3 := parseInfoTab3 11 g11shS79info
def g11shS79cert : String := include_str "../../../certs/g11sh/shard79.neg"
def g11shS79root : Array Nat := #[2, 0, 256, 1536, 1088, 1920, 1024, 1792, 0, 1024, 0]

theorem g11shS79_head : shardHeadOK 16 g11shS79root g11shS79tab.look 1 = true := by native_decide
theorem g11shS79_part :
    partOKP 11 g11shS79tab.look 1 parseNLine32 g11shS79cert 0 1 = true := by native_decide

theorem g11shS79 : ¬ canReach (extA 11 g11shS79root) 16 :=
  shard_sound g11shS79_head [(0, 1)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS79_part⟩
    nomatch hp)

end NoisyTournament.LB.GCert
