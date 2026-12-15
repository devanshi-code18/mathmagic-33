import MM33P3.GCert.Shard
import MM33P3.Data.G11sh.Shards0
import MM33P3.Data.G11sh.Shards1
import MM33P3.Data.G11sh.Shards2
import MM33P3.Data.G11sh.Shards3

/-! Top certificate of the sharded refutation `g11sh` (162 entries, 126 shard roots) and the
assembly theorem. -/

namespace NoisyTournament.LB.GCert

def g11shTinfo : String := include_str "../../../certs/g11sh/top.info"
def g11shTtab : InfoTab3 := parseInfoTab3 11 g11shTinfo
def g11shTcert : String := include_str "../../../certs/g11sh/top.neg"
def g11shXs : List (Nat × Nat × Array Nat) := [
    (9, 21, g11shS0root),
    (10, 21, g11shS1root),
    (14, 20, g11shS2root),
    (15, 20, g11shS3root),
    (16, 20, g11shS4root),
    (17, 20, g11shS5root),
    (20, 19, g11shS6root),
    (22, 19, g11shS7root),
    (23, 19, g11shS8root),
    (24, 19, g11shS9root),
    (25, 19, g11shS10root),
    (27, 18, g11shS11root),
    (29, 18, g11shS12root),
    (30, 18, g11shS13root),
    (31, 18, g11shS14root),
    (32, 18, g11shS15root),
    (34, 18, g11shS16root),
    (38, 18, g11shS17root),
    (39, 18, g11shS18root),
    (41, 18, g11shS19root),
    (44, 17, g11shS20root),
    (45, 17, g11shS21root),
    (46, 17, g11shS22root),
    (48, 17, g11shS23root),
    (50, 17, g11shS24root),
    (51, 17, g11shS25root),
    (52, 17, g11shS26root),
    (53, 17, g11shS27root),
    (54, 17, g11shS28root),
    (55, 17, g11shS29root),
    (58, 17, g11shS30root),
    (59, 17, g11shS31root),
    (60, 17, g11shS32root),
    (61, 17, g11shS33root),
    (62, 17, g11shS34root),
    (63, 17, g11shS35root),
    (64, 17, g11shS36root),
    (65, 17, g11shS37root),
    (66, 17, g11shS38root),
    (67, 17, g11shS39root),
    (68, 17, g11shS40root),
    (69, 17, g11shS41root),
    (70, 17, g11shS42root),
    (71, 17, g11shS43root),
    (72, 17, g11shS44root),
    (74, 17, g11shS45root),
    (75, 17, g11shS46root),
    (76, 17, g11shS47root),
    (77, 17, g11shS48root),
    (78, 17, g11shS49root),
    (79, 17, g11shS50root),
    (80, 17, g11shS51root),
    (81, 17, g11shS52root),
    (82, 17, g11shS53root),
    (83, 17, g11shS54root),
    (84, 17, g11shS55root),
    (85, 17, g11shS56root),
    (87, 17, g11shS57root),
    (88, 17, g11shS58root),
    (89, 17, g11shS59root),
    (90, 17, g11shS60root),
    (91, 17, g11shS61root),
    (92, 17, g11shS62root),
    (93, 17, g11shS63root),
    (94, 16, g11shS64root),
    (95, 16, g11shS65root),
    (96, 16, g11shS66root),
    (97, 16, g11shS67root),
    (98, 16, g11shS68root),
    (99, 16, g11shS69root),
    (100, 16, g11shS70root),
    (101, 16, g11shS71root),
    (102, 16, g11shS72root),
    (103, 16, g11shS73root),
    (104, 16, g11shS74root),
    (105, 16, g11shS75root),
    (106, 16, g11shS76root),
    (108, 16, g11shS77root),
    (109, 16, g11shS78root),
    (110, 16, g11shS79root),
    (111, 16, g11shS80root),
    (112, 16, g11shS81root),
    (113, 16, g11shS82root),
    (114, 16, g11shS83root),
    (116, 16, g11shS84root),
    (117, 16, g11shS85root),
    (118, 16, g11shS86root),
    (119, 16, g11shS87root),
    (120, 16, g11shS88root),
    (121, 16, g11shS89root),
    (122, 16, g11shS90root),
    (123, 16, g11shS91root),
    (124, 16, g11shS92root),
    (125, 16, g11shS93root),
    (126, 16, g11shS94root),
    (127, 16, g11shS95root),
    (128, 16, g11shS96root),
    (129, 16, g11shS97root),
    (130, 16, g11shS98root),
    (132, 15, g11shS99root),
    (134, 15, g11shS100root),
    (135, 15, g11shS101root),
    (136, 15, g11shS102root),
    (137, 15, g11shS103root),
    (138, 15, g11shS104root),
    (140, 15, g11shS105root),
    (142, 15, g11shS106root),
    (143, 15, g11shS107root),
    (144, 15, g11shS108root),
    (145, 14, g11shS109root),
    (146, 14, g11shS110root),
    (147, 14, g11shS111root),
    (148, 14, g11shS112root),
    (149, 14, g11shS113root),
    (150, 14, g11shS114root),
    (151, 14, g11shS115root),
    (152, 14, g11shS116root),
    (153, 14, g11shS117root),
    (154, 14, g11shS118root),
    (155, 14, g11shS119root),
    (156, 14, g11shS120root),
    (157, 14, g11shS121root),
    (158, 14, g11shS122root),
    (159, 14, g11shS123root),
    (160, 14, g11shS124root),
    (161, 14, g11shS125root)]

theorem g11sh_head : splitHeadOK 11 25 g11shTtab.look 162 = true := by native_decide
theorem g11sh_top : topPartOK 11 g11shTtab.look 162 g11shXs g11shTcert 0 162 = true := by native_decide

theorem g11sh_xs : ∀ x ∈ g11shXs, ¬ canReach (extA 11 x.2.2) x.2.1 := by
  intro x hx
  simp only [g11shXs] at hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS0
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS1
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS2
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS3
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS4
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS5
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS6
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS7
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS8
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS9
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS10
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS11
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS12
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS13
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS14
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS15
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS16
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS17
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS18
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS19
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS20
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS21
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS22
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS23
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS24
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS25
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS26
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS27
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS28
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS29
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS30
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS31
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS32
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS33
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS34
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS35
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS36
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS37
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS38
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS39
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS40
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS41
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS42
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS43
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS44
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS45
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS46
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS47
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS48
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS49
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS50
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS51
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS52
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS53
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS54
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS55
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS56
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS57
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS58
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS59
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS60
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS61
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS62
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS63
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS64
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS65
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS66
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS67
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS68
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS69
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS70
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS71
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS72
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS73
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS74
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS75
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS76
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS77
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS78
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS79
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS80
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS81
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS82
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS83
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS84
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS85
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS86
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS87
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS88
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS89
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS90
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS91
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS92
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS93
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS94
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS95
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS96
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS97
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS98
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS99
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS100
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS101
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS102
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS103
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS104
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS105
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS106
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS107
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS108
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS109
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS110
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS111
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS112
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS113
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS114
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS115
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS116
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS117
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS118
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS119
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS120
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS121
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS122
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS123
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS124
  rcases List.mem_cons.1 hx with rfl | hx
  · exact g11shS125
  nomatch hx

/-- **Assembly:** `g(11) < 25` from the top certificate and the 126 shard theorems. -/
theorem g11sh_lt : gNR 11 < 25 :=
  gNR_lt_of_top g11sh_head g11sh_xs [(0, 162)] (by decide) (fun p hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, g11sh_top⟩
    nomatch hp)

end NoisyTournament.LB.GCert
