import MM33P3.GCert.Shard

/-! Shards 120..125 of the sharded refutation `g11sh` (data: certs/g11sh/shard<k>.info, .neg). -/

namespace NoisyTournament.LB.GCert

/-- Shard 120: root claim `f < 14` (top entry 156), 51 entries. -/
def g11shS120info : String := include_str "../../../certs/g11sh/shard120.info"
def g11shS120tab : InfoTab3 := parseInfoTab3 11 g11shS120info
def g11shS120cert : String := include_str "../../../certs/g11sh/shard120.neg"
def g11shS120root : Array Nat := #[0, 128, 1536, 1792, 1984, 1984, 1920, 0, 1536, 1024, 0]

theorem g11shS120_head : shardHeadOK 14 g11shS120root g11shS120tab.look 51 = true := by native_decide
theorem g11shS120_part :
    partOKP 11 g11shS120tab.look 51 parseNLine32 g11shS120cert 0 51 = true := by native_decide

theorem g11shS120 : ¬ canReach (extA 11 g11shS120root) 14 :=
  shard_sound g11shS120_head [(0, 51)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS120_part⟩
    nomatch hp)

/-- Shard 121: root claim `f < 14` (top entry 157), 18 entries. -/
def g11shS121info : String := include_str "../../../certs/g11sh/shard121.info"
def g11shS121tab : InfoTab3 := parseInfoTab3 11 g11shS121info
def g11shS121cert : String := include_str "../../../certs/g11sh/shard121.neg"
def g11shS121root : Array Nat := #[2, 0, 256, 1536, 1920, 1984, 1920, 1792, 0, 1024, 0]

theorem g11shS121_head : shardHeadOK 14 g11shS121root g11shS121tab.look 18 = true := by native_decide
theorem g11shS121_part :
    partOKP 11 g11shS121tab.look 18 parseNLine32 g11shS121cert 0 18 = true := by native_decide

theorem g11shS121 : ¬ canReach (extA 11 g11shS121root) 14 :=
  shard_sound g11shS121_head [(0, 18)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS121_part⟩
    nomatch hp)

/-- Shard 122: root claim `f < 14` (top entry 158), 5 entries. -/
def g11shS122info : String := include_str "../../../certs/g11sh/shard122.info"
def g11shS122tab : InfoTab3 := parseInfoTab3 11 g11shS122info
def g11shS122cert : String := include_str "../../../certs/g11sh/shard122.neg"
def g11shS122root : Array Nat := #[0, 256, 1616, 1952, 64, 1920, 0, 1792, 0, 1024, 0]

theorem g11shS122_head : shardHeadOK 14 g11shS122root g11shS122tab.look 5 = true := by native_decide
theorem g11shS122_part :
    partOKP 11 g11shS122tab.look 5 parseNLine32 g11shS122cert 0 5 = true := by native_decide

theorem g11shS122 : ¬ canReach (extA 11 g11shS122root) 14 :=
  shard_sound g11shS122_head [(0, 5)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS122_part⟩
    nomatch hp)

/-- Shard 123: root claim `f < 14` (top entry 159), 37 entries. -/
def g11shS123info : String := include_str "../../../certs/g11sh/shard123.info"
def g11shS123tab : InfoTab3 := parseInfoTab3 11 g11shS123info
def g11shS123cert : String := include_str "../../../certs/g11sh/shard123.neg"
def g11shS123root : Array Nat := #[0, 256, 1536, 2032, 2016, 128, 1792, 0, 0, 1024, 0]

theorem g11shS123_head : shardHeadOK 14 g11shS123root g11shS123tab.look 37 = true := by native_decide
theorem g11shS123_part :
    partOKP 11 g11shS123tab.look 37 parseNLine32 g11shS123cert 0 37 = true := by native_decide

theorem g11shS123 : ¬ canReach (extA 11 g11shS123root) 14 :=
  shard_sound g11shS123_head [(0, 37)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS123_part⟩
    nomatch hp)

/-- Shard 124: root claim `f < 14` (top entry 160), 2 entries. -/
def g11shS124info : String := include_str "../../../certs/g11sh/shard124.info"
def g11shS124tab : InfoTab3 := parseInfoTab3 11 g11shS124info
def g11shS124cert : String := include_str "../../../certs/g11sh/shard124.neg"
def g11shS124root : Array Nat := #[0, 4, 0, 1824, 1984, 1536, 1920, 1792, 0, 1024, 0]

theorem g11shS124_head : shardHeadOK 14 g11shS124root g11shS124tab.look 2 = true := by native_decide
theorem g11shS124_part :
    partOKP 11 g11shS124tab.look 2 parseNLine32 g11shS124cert 0 2 = true := by native_decide

theorem g11shS124 : ¬ canReach (extA 11 g11shS124root) 14 :=
  shard_sound g11shS124_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS124_part⟩
    nomatch hp)

/-- Shard 125: root claim `f < 14` (top entry 161), 84 entries. -/
def g11shS125info : String := include_str "../../../certs/g11sh/shard125.info"
def g11shS125tab : InfoTab3 := parseInfoTab3 11 g11shS125info
def g11shS125cert : String := include_str "../../../certs/g11sh/shard125.neg"
def g11shS125root : Array Nat := #[0, 4, 0, 1024, 1984, 1984, 1920, 1792, 512, 0, 0]

theorem g11shS125_head : shardHeadOK 14 g11shS125root g11shS125tab.look 84 = true := by native_decide
theorem g11shS125_part :
    partOKP 11 g11shS125tab.look 84 parseNLine32 g11shS125cert 0 84 = true := by native_decide

theorem g11shS125 : ¬ canReach (extA 11 g11shS125root) 14 :=
  shard_sound g11shS125_head [(0, 84)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11shS125_part⟩
    nomatch hp)

end NoisyTournament.LB.GCert
