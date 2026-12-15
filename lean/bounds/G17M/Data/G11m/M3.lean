module

public import G17M.Data.G11m.T
public import G17M.Data.G11m.X1
meta import G17MCore.AllPairs
meta import G17M.Data.G11m.T

/-! Shards 106..125 of the sharded refutation `g11m` (data: certs/g11m/s<k>.info, .neg; private). -/

namespace NoisyTournament.LB.G17

/-- Shard 106: top entry 142 (claim `f < 15`), 32 entries. -/
def g11mS106info : String := include_str "../../../certs/g11m/s106.info"
def g11mS106tab : InfoTab3 := parseInfoTab3 11 g11mS106info
def g11mS106cert : String := include_str "../../../certs/g11m/s106.neg"
theorem g11mS106_head :
    shardHeadOK (g11mTtab.look 142).1 (g11mTtab.look 142).2 g11mS106tab.look 32 = true := by
  native_decide
theorem g11mS106_part :
    partOKPA 11 g11mS106tab.look 32 parseNLine32 g11mS106cert 0 32 = true := by native_decide
public theorem g11mS106 : ¬ canReach (extA 11 (g11mTtab.look 142).2) (g11mTtab.look 142).1 :=
  shard_soundA (by norm_num) g11mS106_head [(0, 32)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS106_part⟩
    nomatch hp)

/-- Shard 107: top entry 143 (claim `f < 15`), 4 entries. -/
def g11mS107info : String := include_str "../../../certs/g11m/s107.info"
def g11mS107tab : InfoTab3 := parseInfoTab3 11 g11mS107info
def g11mS107cert : String := include_str "../../../certs/g11m/s107.neg"
theorem g11mS107_head :
    shardHeadOK (g11mTtab.look 143).1 (g11mTtab.look 143).2 g11mS107tab.look 4 = true := by
  native_decide
theorem g11mS107_part :
    partOKPA 11 g11mS107tab.look 4 parseNLine32 g11mS107cert 0 4 = true := by native_decide
public theorem g11mS107 : ¬ canReach (extA 11 (g11mTtab.look 143).2) (g11mTtab.look 143).1 :=
  shard_soundA (by norm_num) g11mS107_head [(0, 4)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS107_part⟩
    nomatch hp)

/-- Shard 108: top entry 144 (claim `f < 15`), 90 entries. -/
def g11mS108info : String := include_str "../../../certs/g11m/s108.info"
def g11mS108tab : InfoTab3 := parseInfoTab3 11 g11mS108info
def g11mS108cert : String := include_str "../../../certs/g11m/s108.neg"
theorem g11mS108_head :
    shardHeadOK (g11mTtab.look 144).1 (g11mTtab.look 144).2 g11mS108tab.look 90 = true := by
  native_decide
theorem g11mS108_part :
    partOKPA 11 g11mS108tab.look 90 parseNLine32 g11mS108cert 0 90 = true := by native_decide
public theorem g11mS108 : ¬ canReach (extA 11 (g11mTtab.look 144).2) (g11mTtab.look 144).1 :=
  shard_soundA (by norm_num) g11mS108_head [(0, 90)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS108_part⟩
    nomatch hp)

/-- Shard 109: top entry 145 (claim `f < 14`), 110 entries. -/
def g11mS109info : String := include_str "../../../certs/g11m/s109.info"
def g11mS109tab : InfoTab3 := parseInfoTab3 11 g11mS109info
def g11mS109cert : String := include_str "../../../certs/g11m/s109.neg"
theorem g11mS109_head :
    shardHeadOK (g11mTtab.look 145).1 (g11mTtab.look 145).2 g11mS109tab.look 110 = true := by
  native_decide
theorem g11mS109_part :
    partOKPA 11 g11mS109tab.look 110 parseNLine32 g11mS109cert 0 110 = true := by native_decide
public theorem g11mS109 : ¬ canReach (extA 11 (g11mTtab.look 145).2) (g11mTtab.look 145).1 :=
  shard_soundA (by norm_num) g11mS109_head [(0, 110)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS109_part⟩
    nomatch hp)

/-- Shard 110: top entry 146 (claim `f < 14`), 33 entries. -/
def g11mS110info : String := include_str "../../../certs/g11m/s110.info"
def g11mS110tab : InfoTab3 := parseInfoTab3 11 g11mS110info
def g11mS110cert : String := include_str "../../../certs/g11m/s110.neg"
theorem g11mS110_head :
    shardHeadOK (g11mTtab.look 146).1 (g11mTtab.look 146).2 g11mS110tab.look 33 = true := by
  native_decide
theorem g11mS110_part :
    partOKPA 11 g11mS110tab.look 33 parseNLine32 g11mS110cert 0 33 = true := by native_decide
public theorem g11mS110 : ¬ canReach (extA 11 (g11mTtab.look 146).2) (g11mTtab.look 146).1 :=
  shard_soundA (by norm_num) g11mS110_head [(0, 33)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS110_part⟩
    nomatch hp)

/-- Shard 111: top entry 147 (claim `f < 14`), 114 entries. -/
def g11mS111info : String := include_str "../../../certs/g11m/s111.info"
def g11mS111tab : InfoTab3 := parseInfoTab3 11 g11mS111info
def g11mS111cert : String := include_str "../../../certs/g11m/s111.neg"
theorem g11mS111_head :
    shardHeadOK (g11mTtab.look 147).1 (g11mTtab.look 147).2 g11mS111tab.look 114 = true := by
  native_decide
theorem g11mS111_part :
    partOKPA 11 g11mS111tab.look 114 parseNLine32 g11mS111cert 0 114 = true := by native_decide
public theorem g11mS111 : ¬ canReach (extA 11 (g11mTtab.look 147).2) (g11mTtab.look 147).1 :=
  shard_soundA (by norm_num) g11mS111_head [(0, 114)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS111_part⟩
    nomatch hp)

/-- Shard 112: top entry 148 (claim `f < 14`), 47 entries. -/
def g11mS112info : String := include_str "../../../certs/g11m/s112.info"
def g11mS112tab : InfoTab3 := parseInfoTab3 11 g11mS112info
def g11mS112cert : String := include_str "../../../certs/g11m/s112.neg"
theorem g11mS112_head :
    shardHeadOK (g11mTtab.look 148).1 (g11mTtab.look 148).2 g11mS112tab.look 47 = true := by
  native_decide
theorem g11mS112_part :
    partOKPA 11 g11mS112tab.look 47 parseNLine32 g11mS112cert 0 47 = true := by native_decide
public theorem g11mS112 : ¬ canReach (extA 11 (g11mTtab.look 148).2) (g11mTtab.look 148).1 :=
  shard_soundA (by norm_num) g11mS112_head [(0, 47)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS112_part⟩
    nomatch hp)

/-- Shard 113: top entry 149 (claim `f < 14`), 38 entries. -/
def g11mS113info : String := include_str "../../../certs/g11m/s113.info"
def g11mS113tab : InfoTab3 := parseInfoTab3 11 g11mS113info
def g11mS113cert : String := include_str "../../../certs/g11m/s113.neg"
theorem g11mS113_head :
    shardHeadOK (g11mTtab.look 149).1 (g11mTtab.look 149).2 g11mS113tab.look 38 = true := by
  native_decide
theorem g11mS113_part :
    partOKPA 11 g11mS113tab.look 38 parseNLine32 g11mS113cert 0 38 = true := by native_decide
public theorem g11mS113 : ¬ canReach (extA 11 (g11mTtab.look 149).2) (g11mTtab.look 149).1 :=
  shard_soundA (by norm_num) g11mS113_head [(0, 38)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS113_part⟩
    nomatch hp)

/-- Shard 114: top entry 150 (claim `f < 14`), 141 entries. -/
def g11mS114info : String := include_str "../../../certs/g11m/s114.info"
def g11mS114tab : InfoTab3 := parseInfoTab3 11 g11mS114info
def g11mS114cert : String := include_str "../../../certs/g11m/s114.neg"
theorem g11mS114_head :
    shardHeadOK (g11mTtab.look 150).1 (g11mTtab.look 150).2 g11mS114tab.look 141 = true := by
  native_decide
theorem g11mS114_part :
    partOKPA 11 g11mS114tab.look 141 parseNLine32 g11mS114cert 0 141 = true := by native_decide
public theorem g11mS114 : ¬ canReach (extA 11 (g11mTtab.look 150).2) (g11mTtab.look 150).1 :=
  shard_soundA (by norm_num) g11mS114_head [(0, 141)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS114_part⟩
    nomatch hp)

/-- Shard 115: top entry 151 (claim `f < 14`), 128 entries. -/
def g11mS115info : String := include_str "../../../certs/g11m/s115.info"
def g11mS115tab : InfoTab3 := parseInfoTab3 11 g11mS115info
def g11mS115cert : String := include_str "../../../certs/g11m/s115.neg"
theorem g11mS115_head :
    shardHeadOK (g11mTtab.look 151).1 (g11mTtab.look 151).2 g11mS115tab.look 128 = true := by
  native_decide
theorem g11mS115_part :
    partOKPA 11 g11mS115tab.look 128 parseNLine32 g11mS115cert 0 128 = true := by native_decide
public theorem g11mS115 : ¬ canReach (extA 11 (g11mTtab.look 151).2) (g11mTtab.look 151).1 :=
  shard_soundA (by norm_num) g11mS115_head [(0, 128)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS115_part⟩
    nomatch hp)

/-- Shard 116: top entry 152 (claim `f < 14`), 35 entries. -/
def g11mS116info : String := include_str "../../../certs/g11m/s116.info"
def g11mS116tab : InfoTab3 := parseInfoTab3 11 g11mS116info
def g11mS116cert : String := include_str "../../../certs/g11m/s116.neg"
theorem g11mS116_head :
    shardHeadOK (g11mTtab.look 152).1 (g11mTtab.look 152).2 g11mS116tab.look 35 = true := by
  native_decide
theorem g11mS116_part :
    partOKPA 11 g11mS116tab.look 35 parseNLine32 g11mS116cert 0 35 = true := by native_decide
public theorem g11mS116 : ¬ canReach (extA 11 (g11mTtab.look 152).2) (g11mTtab.look 152).1 :=
  shard_soundA (by norm_num) g11mS116_head [(0, 35)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS116_part⟩
    nomatch hp)

/-- Shard 117: top entry 153 (claim `f < 14`), 111 entries. -/
def g11mS117info : String := include_str "../../../certs/g11m/s117.info"
def g11mS117tab : InfoTab3 := parseInfoTab3 11 g11mS117info
def g11mS117cert : String := include_str "../../../certs/g11m/s117.neg"
theorem g11mS117_head :
    shardHeadOK (g11mTtab.look 153).1 (g11mTtab.look 153).2 g11mS117tab.look 111 = true := by
  native_decide
theorem g11mS117_part :
    partOKPA 11 g11mS117tab.look 111 parseNLine32 g11mS117cert 0 111 = true := by native_decide
public theorem g11mS117 : ¬ canReach (extA 11 (g11mTtab.look 153).2) (g11mTtab.look 153).1 :=
  shard_soundA (by norm_num) g11mS117_head [(0, 111)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS117_part⟩
    nomatch hp)

/-- Shard 118: top entry 154 (claim `f < 14`), 38 entries. -/
def g11mS118info : String := include_str "../../../certs/g11m/s118.info"
def g11mS118tab : InfoTab3 := parseInfoTab3 11 g11mS118info
def g11mS118cert : String := include_str "../../../certs/g11m/s118.neg"
theorem g11mS118_head :
    shardHeadOK (g11mTtab.look 154).1 (g11mTtab.look 154).2 g11mS118tab.look 38 = true := by
  native_decide
theorem g11mS118_part :
    partOKPA 11 g11mS118tab.look 38 parseNLine32 g11mS118cert 0 38 = true := by native_decide
public theorem g11mS118 : ¬ canReach (extA 11 (g11mTtab.look 154).2) (g11mTtab.look 154).1 :=
  shard_soundA (by norm_num) g11mS118_head [(0, 38)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS118_part⟩
    nomatch hp)

/-- Shard 119: top entry 155 (claim `f < 14`), 176 entries. -/
def g11mS119info : String := include_str "../../../certs/g11m/s119.info"
def g11mS119tab : InfoTab3 := parseInfoTab3 11 g11mS119info
def g11mS119cert : String := include_str "../../../certs/g11m/s119.neg"
theorem g11mS119_head :
    shardHeadOK (g11mTtab.look 155).1 (g11mTtab.look 155).2 g11mS119tab.look 176 = true := by
  native_decide
theorem g11mS119_part :
    partOKPA 11 g11mS119tab.look 176 parseNLine32 g11mS119cert 0 176 = true := by native_decide
public theorem g11mS119 : ¬ canReach (extA 11 (g11mTtab.look 155).2) (g11mTtab.look 155).1 :=
  shard_soundA (by norm_num) g11mS119_head [(0, 176)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS119_part⟩
    nomatch hp)

/-- Shard 120: top entry 156 (claim `f < 14`), 51 entries. -/
def g11mS120info : String := include_str "../../../certs/g11m/s120.info"
def g11mS120tab : InfoTab3 := parseInfoTab3 11 g11mS120info
def g11mS120cert : String := include_str "../../../certs/g11m/s120.neg"
theorem g11mS120_head :
    shardHeadOK (g11mTtab.look 156).1 (g11mTtab.look 156).2 g11mS120tab.look 51 = true := by
  native_decide
theorem g11mS120_part :
    partOKPA 11 g11mS120tab.look 51 parseNLine32 g11mS120cert 0 51 = true := by native_decide
public theorem g11mS120 : ¬ canReach (extA 11 (g11mTtab.look 156).2) (g11mTtab.look 156).1 :=
  shard_soundA (by norm_num) g11mS120_head [(0, 51)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS120_part⟩
    nomatch hp)

/-- Shard 121: top entry 157 (claim `f < 14`), 18 entries. -/
def g11mS121info : String := include_str "../../../certs/g11m/s121.info"
def g11mS121tab : InfoTab3 := parseInfoTab3 11 g11mS121info
def g11mS121cert : String := include_str "../../../certs/g11m/s121.neg"
theorem g11mS121_head :
    shardHeadOK (g11mTtab.look 157).1 (g11mTtab.look 157).2 g11mS121tab.look 18 = true := by
  native_decide
theorem g11mS121_part :
    partOKPA 11 g11mS121tab.look 18 parseNLine32 g11mS121cert 0 18 = true := by native_decide
public theorem g11mS121 : ¬ canReach (extA 11 (g11mTtab.look 157).2) (g11mTtab.look 157).1 :=
  shard_soundA (by norm_num) g11mS121_head [(0, 18)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS121_part⟩
    nomatch hp)

/-- Shard 122: top entry 158 (claim `f < 14`), 5 entries. -/
def g11mS122info : String := include_str "../../../certs/g11m/s122.info"
def g11mS122tab : InfoTab3 := parseInfoTab3 11 g11mS122info
def g11mS122cert : String := include_str "../../../certs/g11m/s122.neg"
theorem g11mS122_head :
    shardHeadOK (g11mTtab.look 158).1 (g11mTtab.look 158).2 g11mS122tab.look 5 = true := by
  native_decide
theorem g11mS122_part :
    partOKPA 11 g11mS122tab.look 5 parseNLine32 g11mS122cert 0 5 = true := by native_decide
public theorem g11mS122 : ¬ canReach (extA 11 (g11mTtab.look 158).2) (g11mTtab.look 158).1 :=
  shard_soundA (by norm_num) g11mS122_head [(0, 5)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS122_part⟩
    nomatch hp)

/-- Shard 123: top entry 159 (claim `f < 14`), 37 entries. -/
def g11mS123info : String := include_str "../../../certs/g11m/s123.info"
def g11mS123tab : InfoTab3 := parseInfoTab3 11 g11mS123info
def g11mS123cert : String := include_str "../../../certs/g11m/s123.neg"
theorem g11mS123_head :
    shardHeadOK (g11mTtab.look 159).1 (g11mTtab.look 159).2 g11mS123tab.look 37 = true := by
  native_decide
theorem g11mS123_part :
    partOKPA 11 g11mS123tab.look 37 parseNLine32 g11mS123cert 0 37 = true := by native_decide
public theorem g11mS123 : ¬ canReach (extA 11 (g11mTtab.look 159).2) (g11mTtab.look 159).1 :=
  shard_soundA (by norm_num) g11mS123_head [(0, 37)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS123_part⟩
    nomatch hp)

/-- Shard 124: top entry 160 (claim `f < 14`), 2 entries. -/
def g11mS124info : String := include_str "../../../certs/g11m/s124.info"
def g11mS124tab : InfoTab3 := parseInfoTab3 11 g11mS124info
def g11mS124cert : String := include_str "../../../certs/g11m/s124.neg"
theorem g11mS124_head :
    shardHeadOK (g11mTtab.look 160).1 (g11mTtab.look 160).2 g11mS124tab.look 2 = true := by
  native_decide
theorem g11mS124_part :
    partOKPA 11 g11mS124tab.look 2 parseNLine32 g11mS124cert 0 2 = true := by native_decide
public theorem g11mS124 : ¬ canReach (extA 11 (g11mTtab.look 160).2) (g11mTtab.look 160).1 :=
  shard_soundA (by norm_num) g11mS124_head [(0, 2)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS124_part⟩
    nomatch hp)

/-- Shard 125: top entry 161 (claim `f < 14`), 84 entries. -/
def g11mS125info : String := include_str "../../../certs/g11m/s125.info"
def g11mS125tab : InfoTab3 := parseInfoTab3 11 g11mS125info
def g11mS125cert : String := include_str "../../../certs/g11m/s125.neg"
theorem g11mS125_head :
    shardHeadOK (g11mTtab.look 161).1 (g11mTtab.look 161).2 g11mS125tab.look 84 = true := by
  native_decide
theorem g11mS125_part :
    partOKPA 11 g11mS125tab.look 84 parseNLine32 g11mS125cert 0 84 = true := by native_decide
public theorem g11mS125 : ¬ canReach (extA 11 (g11mTtab.look 161).2) (g11mTtab.look 161).1 :=
  shard_soundA (by norm_num) g11mS125_head [(0, 84)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11mS125_part⟩
    nomatch hp)

set_option maxRecDepth 100000 in
/-- Module 3: all its shard roots are refuted. -/
public theorem g11mM3_ok : ∀ i ∈ g11mI3, ¬ canReach (extA 11 (g11mTtab.look i).2) (g11mTtab.look i).1 := by
  unfold g11mI3
  exact List.forall_mem_cons.2 ⟨g11mS106, List.forall_mem_cons.2 ⟨g11mS107, List.forall_mem_cons.2 ⟨g11mS108, List.forall_mem_cons.2 ⟨g11mS109, List.forall_mem_cons.2 ⟨g11mS110, List.forall_mem_cons.2 ⟨g11mS111, List.forall_mem_cons.2 ⟨g11mS112, List.forall_mem_cons.2 ⟨g11mS113, List.forall_mem_cons.2 ⟨g11mS114, List.forall_mem_cons.2 ⟨g11mS115, List.forall_mem_cons.2 ⟨g11mS116, List.forall_mem_cons.2 ⟨g11mS117, List.forall_mem_cons.2 ⟨g11mS118, List.forall_mem_cons.2 ⟨g11mS119, List.forall_mem_cons.2 ⟨g11mS120, List.forall_mem_cons.2 ⟨g11mS121, List.forall_mem_cons.2 ⟨g11mS122, List.forall_mem_cons.2 ⟨g11mS123, List.forall_mem_cons.2 ⟨g11mS124, List.forall_mem_cons.2 ⟨g11mS125, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end NoisyTournament.LB.G17
