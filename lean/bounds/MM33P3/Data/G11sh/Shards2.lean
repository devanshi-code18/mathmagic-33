import MM33P3.GCert.Shard

/-! Shards 80..119 of the sharded refutation `g11sh` (data: certs/g11sh/shard<k>.info, .neg). -/

namespace NoisyTournament.LB.GCert

/-- Shard 80: root claim `f < 16` (top entry 111), 2 entries. -/
def g11shS80info : String := include_str "../../../certs/g11sh/shard80.info"
def g11shS80tab : InfoTab3 := parseInfoTab3 11 g11shS80info
def g11shS80cert : String := include_str "../../../certs/g11sh/shard80.neg"
def g11shS80root : Array Nat := #[0, 1024, 1536, 416, 1856, 128, 1792, 0, 0, 1024, 0]

theorem g11shS80_head : shardHeadOK 16 g11shS80root g11shS80tab.look 2 = true := by native_decide
theorem g11shS80_part :
    partOKP 11 g11shS80tab.look 2 parseNLine32 g11shS80cert 0 2 = true := by native_decide

theorem g11shS80 : ¬ canReach (extA 11 g11shS80root) 16 :=
  shard_sound g11shS80_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS80_part⟩
    nomatch hp)

/-- Shard 81: root claim `f < 16` (top entry 112), 44 entries. -/
def g11shS81info : String := include_str "../../../certs/g11sh/shard81.info"
def g11shS81tab : InfoTab3 := parseInfoTab3 11 g11shS81info
def g11shS81cert : String := include_str "../../../certs/g11sh/shard81.neg"
def g11shS81root : Array Nat := #[0, 1024, 256, 1856, 1696, 128, 1792, 0, 0, 1024, 0]

theorem g11shS81_head : shardHeadOK 16 g11shS81root g11shS81tab.look 44 = true := by native_decide
theorem g11shS81_part :
    partOKP 11 g11shS81tab.look 44 parseNLine32 g11shS81cert 0 44 = true := by native_decide

theorem g11shS81 : ¬ canReach (extA 11 g11shS81root) 16 :=
  shard_sound g11shS81_head [(0, 44)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS81_part⟩
    nomatch hp)

/-- Shard 82: root claim `f < 16` (top entry 113), 166 entries. -/
def g11shS82info : String := include_str "../../../certs/g11sh/shard82.info"
def g11shS82tab : InfoTab3 := parseInfoTab3 11 g11shS82info
def g11shS82cert : String := include_str "../../../certs/g11sh/shard82.neg"
def g11shS82root : Array Nat := #[0, 1024, 256, 1536, 1600, 1920, 1536, 1792, 0, 1024, 0]

theorem g11shS82_head : shardHeadOK 16 g11shS82root g11shS82tab.look 166 = true := by native_decide
theorem g11shS82_part :
    partOKP 11 g11shS82tab.look 166 parseNLine32 g11shS82cert 0 166 = true := by native_decide

theorem g11shS82 : ¬ canReach (extA 11 g11shS82root) 16 :=
  shard_sound g11shS82_head [(0, 166)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS82_part⟩
    nomatch hp)

/-- Shard 83: root claim `f < 16` (top entry 114), 12 entries. -/
def g11shS83info : String := include_str "../../../certs/g11sh/shard83.info"
def g11shS83tab : InfoTab3 := parseInfoTab3 11 g11shS83info
def g11shS83cert : String := include_str "../../../certs/g11sh/shard83.neg"
def g11shS83root : Array Nat := #[0, 4, 0, 1280, 1600, 1920, 512, 1792, 1024, 0, 0]

theorem g11shS83_head : shardHeadOK 16 g11shS83root g11shS83tab.look 12 = true := by native_decide
theorem g11shS83_part :
    partOKP 11 g11shS83tab.look 12 parseNLine32 g11shS83cert 0 12 = true := by native_decide

theorem g11shS83 : ¬ canReach (extA 11 g11shS83root) 16 :=
  shard_sound g11shS83_head [(0, 12)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS83_part⟩
    nomatch hp)

/-- Shard 84: root claim `f < 16` (top entry 116), 21 entries. -/
def g11shS84info : String := include_str "../../../certs/g11sh/shard84.info"
def g11shS84tab : InfoTab3 := parseInfoTab3 11 g11shS84info
def g11shS84cert : String := include_str "../../../certs/g11sh/shard84.neg"
def g11shS84root : Array Nat := #[0, 4, 0, 1024, 1920, 1856, 1536, 1792, 0, 1024, 0]

theorem g11shS84_head : shardHeadOK 16 g11shS84root g11shS84tab.look 21 = true := by native_decide
theorem g11shS84_part :
    partOKP 11 g11shS84tab.look 21 parseNLine32 g11shS84cert 0 21 = true := by native_decide

theorem g11shS84 : ¬ canReach (extA 11 g11shS84root) 16 :=
  shard_sound g11shS84_head [(0, 21)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS84_part⟩
    nomatch hp)

/-- Shard 85: root claim `f < 16` (top entry 117), 11 entries. -/
def g11shS85info : String := include_str "../../../certs/g11sh/shard85.info"
def g11shS85tab : InfoTab3 := parseInfoTab3 11 g11shS85info
def g11shS85cert : String := include_str "../../../certs/g11sh/shard85.neg"
def g11shS85root : Array Nat := #[0, 4, 0, 1024, 1536, 1984, 1920, 256, 0, 1024, 0]

theorem g11shS85_head : shardHeadOK 16 g11shS85root g11shS85tab.look 11 = true := by native_decide
theorem g11shS85_part :
    partOKP 11 g11shS85tab.look 11 parseNLine32 g11shS85cert 0 11 = true := by native_decide

theorem g11shS85 : ¬ canReach (extA 11 g11shS85root) 16 :=
  shard_sound g11shS85_head [(0, 11)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS85_part⟩
    nomatch hp)

/-- Shard 86: root claim `f < 16` (top entry 118), 41 entries. -/
def g11shS86info : String := include_str "../../../certs/g11sh/shard86.info"
def g11shS86tab : InfoTab3 := parseInfoTab3 11 g11shS86info
def g11shS86cert : String := include_str "../../../certs/g11sh/shard86.neg"
def g11shS86root : Array Nat := #[2, 0, 1536, 1152, 1088, 1792, 1024, 1024, 1536, 1024, 0]

theorem g11shS86_head : shardHeadOK 16 g11shS86root g11shS86tab.look 41 = true := by native_decide
theorem g11shS86_part :
    partOKP 11 g11shS86tab.look 41 parseNLine32 g11shS86cert 0 41 = true := by native_decide

theorem g11shS86 : ¬ canReach (extA 11 g11shS86root) 16 :=
  shard_sound g11shS86_head [(0, 41)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS86_part⟩
    nomatch hp)

/-- Shard 87: root claim `f < 16` (top entry 119), 136 entries. -/
def g11shS87info : String := include_str "../../../certs/g11sh/shard87.info"
def g11shS87tab : InfoTab3 := parseInfoTab3 11 g11shS87info
def g11shS87cert : String := include_str "../../../certs/g11sh/shard87.neg"
def g11shS87root : Array Nat := #[2, 0, 1024, 1536, 1152, 1792, 1792, 1024, 1536, 1024, 0]

theorem g11shS87_head : shardHeadOK 16 g11shS87root g11shS87tab.look 136 = true := by native_decide
theorem g11shS87_part :
    partOKP 11 g11shS87tab.look 136 parseNLine32 g11shS87cert 0 136 = true := by native_decide

theorem g11shS87 : ¬ canReach (extA 11 g11shS87root) 16 :=
  shard_sound g11shS87_head [(0, 136)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS87_part⟩
    nomatch hp)

/-- Shard 88: root claim `f < 16` (top entry 120), 62 entries. -/
def g11shS88info : String := include_str "../../../certs/g11sh/shard88.info"
def g11shS88tab : InfoTab3 := parseInfoTab3 11 g11shS88info
def g11shS88cert : String := include_str "../../../certs/g11sh/shard88.neg"
def g11shS88root : Array Nat := #[0, 1024, 1056, 1664, 1856, 1024, 256, 1536, 0, 1024, 0]

theorem g11shS88_head : shardHeadOK 16 g11shS88root g11shS88tab.look 62 = true := by native_decide
theorem g11shS88_part :
    partOKP 11 g11shS88tab.look 62 parseNLine32 g11shS88cert 0 62 = true := by native_decide

theorem g11shS88 : ¬ canReach (extA 11 g11shS88root) 16 :=
  shard_sound g11shS88_head [(0, 62)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS88_part⟩
    nomatch hp)

/-- Shard 89: root claim `f < 16` (top entry 121), 25 entries. -/
def g11shS89info : String := include_str "../../../certs/g11sh/shard89.info"
def g11shS89tab : InfoTab3 := parseInfoTab3 11 g11shS89info
def g11shS89cert : String := include_str "../../../certs/g11sh/shard89.neg"
def g11shS89root : Array Nat := #[0, 1024, 1536, 1600, 1440, 0, 1536, 1280, 1024, 1024, 0]

theorem g11shS89_head : shardHeadOK 16 g11shS89root g11shS89tab.look 25 = true := by native_decide
theorem g11shS89_part :
    partOKP 11 g11shS89tab.look 25 parseNLine32 g11shS89cert 0 25 = true := by native_decide

theorem g11shS89 : ¬ canReach (extA 11 g11shS89root) 16 :=
  shard_sound g11shS89_head [(0, 25)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS89_part⟩
    nomatch hp)

/-- Shard 90: root claim `f < 16` (top entry 122), 74 entries. -/
def g11shS90info : String := include_str "../../../certs/g11sh/shard90.info"
def g11shS90tab : InfoTab3 := parseInfoTab3 11 g11shS90info
def g11shS90cert : String := include_str "../../../certs/g11sh/shard90.neg"
def g11shS90root : Array Nat := #[0, 1024, 512, 1088, 1792, 1920, 1024, 1792, 1536, 0, 0]

theorem g11shS90_head : shardHeadOK 16 g11shS90root g11shS90tab.look 74 = true := by native_decide
theorem g11shS90_part :
    partOKP 11 g11shS90tab.look 74 parseNLine32 g11shS90cert 0 74 = true := by native_decide

theorem g11shS90 : ¬ canReach (extA 11 g11shS90root) 16 :=
  shard_sound g11shS90_head [(0, 74)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS90_part⟩
    nomatch hp)

/-- Shard 91: root claim `f < 16` (top entry 123), 20 entries. -/
def g11shS91info : String := include_str "../../../certs/g11sh/shard91.info"
def g11shS91tab : InfoTab3 := parseInfoTab3 11 g11shS91info
def g11shS91cert : String := include_str "../../../certs/g11sh/shard91.neg"
def g11shS91root : Array Nat := #[0, 4, 0, 1536, 1088, 1920, 1024, 1792, 1024, 1024, 0]

theorem g11shS91_head : shardHeadOK 16 g11shS91root g11shS91tab.look 20 = true := by native_decide
theorem g11shS91_part :
    partOKP 11 g11shS91tab.look 20 parseNLine32 g11shS91cert 0 20 = true := by native_decide

theorem g11shS91 : ¬ canReach (extA 11 g11shS91root) 16 :=
  shard_sound g11shS91_head [(0, 20)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS91_part⟩
    nomatch hp)

/-- Shard 92: root claim `f < 16` (top entry 124), 1 entries. -/
def g11shS92info : String := include_str "../../../certs/g11sh/shard92.info"
def g11shS92tab : InfoTab3 := parseInfoTab3 11 g11shS92info
def g11shS92cert : String := include_str "../../../certs/g11sh/shard92.neg"
def g11shS92root : Array Nat := #[0, 4, 0, 1024, 1600, 1920, 1536, 1280, 1024, 1024, 0]

theorem g11shS92_head : shardHeadOK 16 g11shS92root g11shS92tab.look 1 = true := by native_decide
theorem g11shS92_part :
    partOKP 11 g11shS92tab.look 1 parseNLine32 g11shS92cert 0 1 = true := by native_decide

theorem g11shS92 : ¬ canReach (extA 11 g11shS92root) 16 :=
  shard_sound g11shS92_head [(0, 1)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS92_part⟩
    nomatch hp)

/-- Shard 93: root claim `f < 16` (top entry 125), 1 entries. -/
def g11shS93info : String := include_str "../../../certs/g11sh/shard93.info"
def g11shS93tab : InfoTab3 := parseInfoTab3 11 g11shS93info
def g11shS93cert : String := include_str "../../../certs/g11sh/shard93.neg"
def g11shS93root : Array Nat := #[0, 4, 0, 1024, 1536, 1984, 1024, 1792, 1536, 1024, 0]

theorem g11shS93_head : shardHeadOK 16 g11shS93root g11shS93tab.look 1 = true := by native_decide
theorem g11shS93_part :
    partOKP 11 g11shS93tab.look 1 parseNLine32 g11shS93cert 0 1 = true := by native_decide

theorem g11shS93 : ¬ canReach (extA 11 g11shS93root) 16 :=
  shard_sound g11shS93_head [(0, 1)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS93_part⟩
    nomatch hp)

/-- Shard 94: root claim `f < 16` (top entry 126), 39 entries. -/
def g11shS94info : String := include_str "../../../certs/g11sh/shard94.info"
def g11shS94tab : InfoTab3 := parseInfoTab3 11 g11shS94info
def g11shS94cert : String := include_str "../../../certs/g11sh/shard94.neg"
def g11shS94root : Array Nat := #[0, 0, 1936, 2016, 0, 1984, 0, 1792, 0, 0, 0]

theorem g11shS94_head : shardHeadOK 16 g11shS94root g11shS94tab.look 39 = true := by native_decide
theorem g11shS94_part :
    partOKP 11 g11shS94tab.look 39 parseNLine32 g11shS94cert 0 39 = true := by native_decide

theorem g11shS94 : ¬ canReach (extA 11 g11shS94root) 16 :=
  shard_sound g11shS94_head [(0, 39)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS94_part⟩
    nomatch hp)

/-- Shard 95: root claim `f < 16` (top entry 127), 8 entries. -/
def g11shS95info : String := include_str "../../../certs/g11sh/shard95.info"
def g11shS95tab : InfoTab3 := parseInfoTab3 11 g11shS95info
def g11shS95cert : String := include_str "../../../certs/g11sh/shard95.neg"
def g11shS95root : Array Nat := #[0, 0, 0, 1920, 2016, 1984, 1024, 768, 0, 0, 0]

theorem g11shS95_head : shardHeadOK 16 g11shS95root g11shS95tab.look 8 = true := by native_decide
theorem g11shS95_part :
    partOKP 11 g11shS95tab.look 8 parseNLine32 g11shS95cert 0 8 = true := by native_decide

theorem g11shS95 : ¬ canReach (extA 11 g11shS95root) 16 :=
  shard_sound g11shS95_head [(0, 8)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS95_part⟩
    nomatch hp)

/-- Shard 96: root claim `f < 16` (top entry 128), 242 entries. -/
def g11shS96info : String := include_str "../../../certs/g11sh/shard96.info"
def g11shS96tab : InfoTab3 := parseInfoTab3 11 g11shS96info
def g11shS96cert : String := include_str "../../../certs/g11sh/shard96.neg"
def g11shS96root : Array Nat := #[0, 0, 0, 1824, 1984, 0, 1920, 0, 1536, 1024, 0]

theorem g11shS96_head : shardHeadOK 16 g11shS96root g11shS96tab.look 242 = true := by native_decide
theorem g11shS96_part :
    partOKP 11 g11shS96tab.look 242 parseNLine32 g11shS96cert 0 242 = true := by native_decide

theorem g11shS96 : ¬ canReach (extA 11 g11shS96root) 16 :=
  shard_sound g11shS96_head [(0, 242)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS96_part⟩
    nomatch hp)

/-- Shard 97: root claim `f < 16` (top entry 129), 39 entries. -/
def g11shS97info : String := include_str "../../../certs/g11sh/shard97.info"
def g11shS97tab : InfoTab3 := parseInfoTab3 11 g11shS97info
def g11shS97cert : String := include_str "../../../certs/g11sh/shard97.neg"
def g11shS97root : Array Nat := #[0, 0, 256, 1536, 1920, 1920, 1920, 1792, 0, 1024, 0]

theorem g11shS97_head : shardHeadOK 16 g11shS97root g11shS97tab.look 39 = true := by native_decide
theorem g11shS97_part :
    partOKP 11 g11shS97tab.look 39 parseNLine32 g11shS97cert 0 39 = true := by native_decide

theorem g11shS97 : ¬ canReach (extA 11 g11shS97root) 16 :=
  shard_sound g11shS97_head [(0, 39)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS97_part⟩
    nomatch hp)

/-- Shard 98: root claim `f < 16` (top entry 130), 8 entries. -/
def g11shS98info : String := include_str "../../../certs/g11sh/shard98.info"
def g11shS98tab : InfoTab3 := parseInfoTab3 11 g11shS98info
def g11shS98cert : String := include_str "../../../certs/g11sh/shard98.neg"
def g11shS98root : Array Nat := #[0, 0, 0, 1920, 1920, 1856, 1536, 1792, 0, 1024, 0]

theorem g11shS98_head : shardHeadOK 16 g11shS98root g11shS98tab.look 8 = true := by native_decide
theorem g11shS98_part :
    partOKP 11 g11shS98tab.look 8 parseNLine32 g11shS98cert 0 8 = true := by native_decide

theorem g11shS98 : ¬ canReach (extA 11 g11shS98root) 16 :=
  shard_sound g11shS98_head [(0, 8)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS98_part⟩
    nomatch hp)

/-- Shard 99: root claim `f < 15` (top entry 132), 22 entries. -/
def g11shS99info : String := include_str "../../../certs/g11sh/shard99.info"
def g11shS99tab : InfoTab3 := parseInfoTab3 11 g11shS99info
def g11shS99cert : String := include_str "../../../certs/g11sh/shard99.neg"
def g11shS99root : Array Nat := #[2, 0, 1936, 2016, 0, 1984, 0, 1792, 0, 0, 0]

theorem g11shS99_head : shardHeadOK 15 g11shS99root g11shS99tab.look 22 = true := by native_decide
theorem g11shS99_part :
    partOKP 11 g11shS99tab.look 22 parseNLine32 g11shS99cert 0 22 = true := by native_decide

theorem g11shS99 : ¬ canReach (extA 11 g11shS99root) 15 :=
  shard_sound g11shS99_head [(0, 22)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS99_part⟩
    nomatch hp)

/-- Shard 100: root claim `f < 15` (top entry 134), 12 entries. -/
def g11shS100info : String := include_str "../../../certs/g11sh/shard100.info"
def g11shS100tab : InfoTab3 := parseInfoTab3 11 g11shS100info
def g11shS100cert : String := include_str "../../../certs/g11sh/shard100.neg"
def g11shS100root : Array Nat := #[0, 1056, 912, 1984, 0, 1024, 1920, 768, 0, 0, 0]

theorem g11shS100_head : shardHeadOK 15 g11shS100root g11shS100tab.look 12 = true := by native_decide
theorem g11shS100_part :
    partOKP 11 g11shS100tab.look 12 parseNLine32 g11shS100cert 0 12 = true := by native_decide

theorem g11shS100 : ¬ canReach (extA 11 g11shS100root) 15 :=
  shard_sound g11shS100_head [(0, 12)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS100_part⟩
    nomatch hp)

/-- Shard 101: root claim `f < 15` (top entry 135), 4 entries. -/
def g11shS101info : String := include_str "../../../certs/g11sh/shard101.info"
def g11shS101tab : InfoTab3 := parseInfoTab3 11 g11shS101info
def g11shS101cert : String := include_str "../../../certs/g11sh/shard101.neg"
def g11shS101root : Array Nat := #[0, 4, 0, 1920, 2016, 1984, 1024, 768, 0, 0, 0]

theorem g11shS101_head : shardHeadOK 15 g11shS101root g11shS101tab.look 4 = true := by native_decide
theorem g11shS101_part :
    partOKP 11 g11shS101tab.look 4 parseNLine32 g11shS101cert 0 4 = true := by native_decide

theorem g11shS101 : ¬ canReach (extA 11 g11shS101root) 15 :=
  shard_sound g11shS101_head [(0, 4)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS101_part⟩
    nomatch hp)

/-- Shard 102: root claim `f < 15` (top entry 136), 218 entries. -/
def g11shS102info : String := include_str "../../../certs/g11sh/shard102.info"
def g11shS102tab : InfoTab3 := parseInfoTab3 11 g11shS102info
def g11shS102cert : String := include_str "../../../certs/g11sh/shard102.neg"
def g11shS102root : Array Nat := #[0, 4, 0, 1824, 1984, 0, 1920, 0, 1536, 1024, 0]

theorem g11shS102_head : shardHeadOK 15 g11shS102root g11shS102tab.look 218 = true := by native_decide
theorem g11shS102_part :
    partOKP 11 g11shS102tab.look 218 parseNLine32 g11shS102cert 0 218 = true := by native_decide

theorem g11shS102 : ¬ canReach (extA 11 g11shS102root) 15 :=
  shard_sound g11shS102_head [(0, 218)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS102_part⟩
    nomatch hp)

/-- Shard 103: root claim `f < 15` (top entry 137), 22 entries. -/
def g11shS103info : String := include_str "../../../certs/g11sh/shard103.info"
def g11shS103tab : InfoTab3 := parseInfoTab3 11 g11shS103info
def g11shS103cert : String := include_str "../../../certs/g11sh/shard103.neg"
def g11shS103root : Array Nat := #[2, 0, 256, 1536, 1920, 1920, 1920, 1792, 0, 1024, 0]

theorem g11shS103_head : shardHeadOK 15 g11shS103root g11shS103tab.look 22 = true := by native_decide
theorem g11shS103_part :
    partOKP 11 g11shS103tab.look 22 parseNLine32 g11shS103cert 0 22 = true := by native_decide

theorem g11shS103 : ¬ canReach (extA 11 g11shS103root) 15 :=
  shard_sound g11shS103_head [(0, 22)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS103_part⟩
    nomatch hp)

/-- Shard 104: root claim `f < 15` (top entry 138), 12 entries. -/
def g11shS104info : String := include_str "../../../certs/g11sh/shard104.info"
def g11shS104tab : InfoTab3 := parseInfoTab3 11 g11shS104info
def g11shS104cert : String := include_str "../../../certs/g11sh/shard104.neg"
def g11shS104root : Array Nat := #[0, 256, 1920, 1920, 1632, 64, 0, 1792, 0, 1024, 0]

theorem g11shS104_head : shardHeadOK 15 g11shS104root g11shS104tab.look 12 = true := by native_decide
theorem g11shS104_part :
    partOKP 11 g11shS104tab.look 12 parseNLine32 g11shS104cert 0 12 = true := by native_decide

theorem g11shS104 : ¬ canReach (extA 11 g11shS104root) 15 :=
  shard_sound g11shS104_head [(0, 12)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS104_part⟩
    nomatch hp)

/-- Shard 105: root claim `f < 15` (top entry 140), 4 entries. -/
def g11shS105info : String := include_str "../../../certs/g11sh/shard105.info"
def g11shS105tab : InfoTab3 := parseInfoTab3 11 g11shS105info
def g11shS105cert : String := include_str "../../../certs/g11sh/shard105.neg"
def g11shS105root : Array Nat := #[0, 4, 0, 1920, 1920, 1856, 1536, 1792, 0, 1024, 0]

theorem g11shS105_head : shardHeadOK 15 g11shS105root g11shS105tab.look 4 = true := by native_decide
theorem g11shS105_part :
    partOKP 11 g11shS105tab.look 4 parseNLine32 g11shS105cert 0 4 = true := by native_decide

theorem g11shS105 : ¬ canReach (extA 11 g11shS105root) 15 :=
  shard_sound g11shS105_head [(0, 4)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS105_part⟩
    nomatch hp)

/-- Shard 106: root claim `f < 15` (top entry 142), 32 entries. -/
def g11shS106info : String := include_str "../../../certs/g11sh/shard106.info"
def g11shS106tab : InfoTab3 := parseInfoTab3 11 g11shS106info
def g11shS106cert : String := include_str "../../../certs/g11sh/shard106.neg"
def g11shS106root : Array Nat := #[0, 0, 256, 1536, 1920, 1984, 1920, 1792, 0, 1024, 0]

theorem g11shS106_head : shardHeadOK 15 g11shS106root g11shS106tab.look 32 = true := by native_decide
theorem g11shS106_part :
    partOKP 11 g11shS106tab.look 32 parseNLine32 g11shS106cert 0 32 = true := by native_decide

theorem g11shS106 : ¬ canReach (extA 11 g11shS106root) 15 :=
  shard_sound g11shS106_head [(0, 32)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS106_part⟩
    nomatch hp)

/-- Shard 107: root claim `f < 15` (top entry 143), 4 entries. -/
def g11shS107info : String := include_str "../../../certs/g11sh/shard107.info"
def g11shS107tab : InfoTab3 := parseInfoTab3 11 g11shS107info
def g11shS107cert : String := include_str "../../../certs/g11sh/shard107.neg"
def g11shS107root : Array Nat := #[0, 0, 0, 1824, 1984, 1536, 1920, 1792, 0, 1024, 0]

theorem g11shS107_head : shardHeadOK 15 g11shS107root g11shS107tab.look 4 = true := by native_decide
theorem g11shS107_part :
    partOKP 11 g11shS107tab.look 4 parseNLine32 g11shS107cert 0 4 = true := by native_decide

theorem g11shS107 : ¬ canReach (extA 11 g11shS107root) 15 :=
  shard_sound g11shS107_head [(0, 4)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS107_part⟩
    nomatch hp)

/-- Shard 108: root claim `f < 15` (top entry 144), 90 entries. -/
def g11shS108info : String := include_str "../../../certs/g11sh/shard108.info"
def g11shS108tab : InfoTab3 := parseInfoTab3 11 g11shS108info
def g11shS108cert : String := include_str "../../../certs/g11sh/shard108.neg"
def g11shS108root : Array Nat := #[0, 0, 0, 1024, 1984, 1984, 1920, 1792, 512, 0, 0]

theorem g11shS108_head : shardHeadOK 15 g11shS108root g11shS108tab.look 90 = true := by native_decide
theorem g11shS108_part :
    partOKP 11 g11shS108tab.look 90 parseNLine32 g11shS108cert 0 90 = true := by native_decide

theorem g11shS108 : ¬ canReach (extA 11 g11shS108root) 15 :=
  shard_sound g11shS108_head [(0, 90)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS108_part⟩
    nomatch hp)

/-- Shard 109: root claim `f < 14` (top entry 145), 110 entries. -/
def g11shS109info : String := include_str "../../../certs/g11sh/shard109.info"
def g11shS109tab : InfoTab3 := parseInfoTab3 11 g11shS109info
def g11shS109cert : String := include_str "../../../certs/g11sh/shard109.neg"
def g11shS109root : Array Nat := #[1088, 904, 2032, 0, 2016, 0, 1024, 768, 0, 0, 0]

theorem g11shS109_head : shardHeadOK 14 g11shS109root g11shS109tab.look 110 = true := by native_decide
theorem g11shS109_part :
    partOKP 11 g11shS109tab.look 110 parseNLine32 g11shS109cert 0 110 = true := by native_decide

theorem g11shS109 : ¬ canReach (extA 11 g11shS109root) 14 :=
  shard_sound g11shS109_head [(0, 110)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS109_part⟩
    nomatch hp)

/-- Shard 110: root claim `f < 14` (top entry 146), 33 entries. -/
def g11shS110info : String := include_str "../../../certs/g11sh/shard110.info"
def g11shS110tab : InfoTab3 := parseInfoTab3 11 g11shS110info
def g11shS110cert : String := include_str "../../../certs/g11sh/shard110.neg"
def g11shS110root : Array Nat := #[1792, 1800, 2032, 0, 2016, 0, 128, 0, 1536, 0, 0]

theorem g11shS110_head : shardHeadOK 14 g11shS110root g11shS110tab.look 33 = true := by native_decide
theorem g11shS110_part :
    partOKP 11 g11shS110tab.look 33 parseNLine32 g11shS110cert 0 33 = true := by native_decide

theorem g11shS110 : ¬ canReach (extA 11 g11shS110root) 14 :=
  shard_sound g11shS110_head [(0, 33)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS110_part⟩
    nomatch hp)

/-- Shard 111: root claim `f < 14` (top entry 147), 114 entries. -/
def g11shS111info : String := include_str "../../../certs/g11sh/shard111.info"
def g11shS111tab : InfoTab3 := parseInfoTab3 11 g11shS111info
def g11shS111cert : String := include_str "../../../certs/g11sh/shard111.neg"
def g11shS111root : Array Nat := #[0, 1920, 2040, 2032, 1024, 64, 0, 768, 0, 0, 0]

theorem g11shS111_head : shardHeadOK 14 g11shS111root g11shS111tab.look 114 = true := by native_decide
theorem g11shS111_part :
    partOKP 11 g11shS111tab.look 114 parseNLine32 g11shS111cert 0 114 = true := by native_decide

theorem g11shS111 : ¬ canReach (extA 11 g11shS111root) 14 :=
  shard_sound g11shS111_head [(0, 114)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS111_part⟩
    nomatch hp)

/-- Shard 112: root claim `f < 14` (top entry 148), 47 entries. -/
def g11shS112info : String := include_str "../../../certs/g11sh/shard112.info"
def g11shS112tab : InfoTab3 := parseInfoTab3 11 g11shS112info
def g11shS112cert : String := include_str "../../../certs/g11sh/shard112.neg"
def g11shS112root : Array Nat := #[0, 1800, 2032, 0, 2016, 0, 1920, 0, 1536, 0, 0]

theorem g11shS112_head : shardHeadOK 14 g11shS112root g11shS112tab.look 47 = true := by native_decide
theorem g11shS112_part :
    partOKP 11 g11shS112tab.look 47 parseNLine32 g11shS112cert 0 47 = true := by native_decide

theorem g11shS112 : ¬ canReach (extA 11 g11shS112root) 14 :=
  shard_sound g11shS112_head [(0, 47)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS112_part⟩
    nomatch hp)

/-- Shard 113: root claim `f < 14` (top entry 149), 38 entries. -/
def g11shS113info : String := include_str "../../../certs/g11sh/shard113.info"
def g11shS113tab : InfoTab3 := parseInfoTab3 11 g11shS113info
def g11shS113cert : String := include_str "../../../certs/g11sh/shard113.neg"
def g11shS113root : Array Nat := #[0, 1800, 2032, 0, 2016, 0, 1152, 1024, 1536, 0, 0]

theorem g11shS113_head : shardHeadOK 14 g11shS113root g11shS113tab.look 38 = true := by native_decide
theorem g11shS113_part :
    partOKP 11 g11shS113tab.look 38 parseNLine32 g11shS113cert 0 38 = true := by native_decide

theorem g11shS113 : ¬ canReach (extA 11 g11shS113root) 14 :=
  shard_sound g11shS113_head [(0, 38)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS113_part⟩
    nomatch hp)

/-- Shard 114: root claim `f < 14` (top entry 150), 141 entries. -/
def g11shS114info : String := include_str "../../../certs/g11sh/shard114.info"
def g11shS114tab : InfoTab3 := parseInfoTab3 11 g11shS114info
def g11shS114cert : String := include_str "../../../certs/g11sh/shard114.neg"
def g11shS114root : Array Nat := #[0, 1800, 2032, 0, 2016, 0, 128, 0, 1536, 1024, 0]

theorem g11shS114_head : shardHeadOK 14 g11shS114root g11shS114tab.look 141 = true := by native_decide
theorem g11shS114_part :
    partOKP 11 g11shS114tab.look 141 parseNLine32 g11shS114cert 0 141 = true := by native_decide

theorem g11shS114 : ¬ canReach (extA 11 g11shS114root) 14 :=
  shard_sound g11shS114_head [(0, 141)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS114_part⟩
    nomatch hp)

/-- Shard 115: root claim `f < 14` (top entry 151), 128 entries. -/
def g11shS115info : String := include_str "../../../certs/g11sh/shard115.info"
def g11shS115tab : InfoTab3 := parseInfoTab3 11 g11shS115info
def g11shS115cert : String := include_str "../../../certs/g11sh/shard115.neg"
def g11shS115root : Array Nat := #[256, 1536, 1920, 1920, 1632, 1600, 0, 1792, 0, 1024, 0]

theorem g11shS115_head : shardHeadOK 14 g11shS115root g11shS115tab.look 128 = true := by native_decide
theorem g11shS115_part :
    partOKP 11 g11shS115tab.look 128 parseNLine32 g11shS115cert 0 128 = true := by native_decide

theorem g11shS115 : ¬ canReach (extA 11 g11shS115root) 14 :=
  shard_sound g11shS115_head [(0, 128)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS115_part⟩
    nomatch hp)

/-- Shard 116: root claim `f < 14` (top entry 152), 35 entries. -/
def g11shS116info : String := include_str "../../../certs/g11sh/shard116.info"
def g11shS116tab : InfoTab3 := parseInfoTab3 11 g11shS116info
def g11shS116cert : String := include_str "../../../certs/g11sh/shard116.neg"
def g11shS116root : Array Nat := #[256, 1536, 1568, 1984, 1984, 1536, 1920, 0, 0, 1024, 0]

theorem g11shS116_head : shardHeadOK 14 g11shS116root g11shS116tab.look 35 = true := by native_decide
theorem g11shS116_part :
    partOKP 11 g11shS116tab.look 35 parseNLine32 g11shS116cert 0 35 = true := by native_decide

theorem g11shS116 : ¬ canReach (extA 11 g11shS116root) 14 :=
  shard_sound g11shS116_head [(0, 35)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS116_part⟩
    nomatch hp)

/-- Shard 117: root claim `f < 14` (top entry 153), 111 entries. -/
def g11shS117info : String := include_str "../../../certs/g11sh/shard117.info"
def g11shS117tab : InfoTab3 := parseInfoTab3 11 g11shS117info
def g11shS117cert : String := include_str "../../../certs/g11sh/shard117.neg"
def g11shS117root : Array Nat := #[0, 1600, 1920, 1920, 1824, 1536, 1536, 1792, 0, 1024, 0]

theorem g11shS117_head : shardHeadOK 14 g11shS117root g11shS117tab.look 111 = true := by native_decide
theorem g11shS117_part :
    partOKP 11 g11shS117tab.look 111 parseNLine32 g11shS117cert 0 111 = true := by native_decide

theorem g11shS117 : ¬ canReach (extA 11 g11shS117root) 14 :=
  shard_sound g11shS117_head [(0, 111)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS117_part⟩
    nomatch hp)

/-- Shard 118: root claim `f < 14` (top entry 154), 38 entries. -/
def g11shS118info : String := include_str "../../../certs/g11sh/shard118.info"
def g11shS118tab : InfoTab3 := parseInfoTab3 11 g11shS118info
def g11shS118cert : String := include_str "../../../certs/g11sh/shard118.neg"
def g11shS118root : Array Nat := #[0, 256, 1536, 1920, 2016, 1600, 1536, 1792, 0, 1024, 0]

theorem g11shS118_head : shardHeadOK 14 g11shS118root g11shS118tab.look 38 = true := by native_decide
theorem g11shS118_part :
    partOKP 11 g11shS118tab.look 38 parseNLine32 g11shS118cert 0 38 = true := by native_decide

theorem g11shS118 : ¬ canReach (extA 11 g11shS118root) 14 :=
  shard_sound g11shS118_head [(0, 38)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS118_part⟩
    nomatch hp)

/-- Shard 119: root claim `f < 14` (top entry 155), 176 entries. -/
def g11shS119info : String := include_str "../../../certs/g11sh/shard119.info"
def g11shS119tab : InfoTab3 := parseInfoTab3 11 g11shS119info
def g11shS119cert : String := include_str "../../../certs/g11sh/shard119.neg"
def g11shS119root : Array Nat := #[0, 256, 1536, 1568, 1984, 1536, 1920, 1792, 0, 1024, 0]

theorem g11shS119_head : shardHeadOK 14 g11shS119root g11shS119tab.look 176 = true := by native_decide
theorem g11shS119_part :
    partOKP 11 g11shS119tab.look 176 parseNLine32 g11shS119cert 0 176 = true := by native_decide

theorem g11shS119 : ¬ canReach (extA 11 g11shS119root) 14 :=
  shard_sound g11shS119_head [(0, 176)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS119_part⟩
    nomatch hp)

end NoisyTournament.LB.GCert
