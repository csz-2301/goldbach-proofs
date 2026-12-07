import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F4

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

-- ---------- Coarse g2..g8 (zero raw coarse chunks in Env!) ----------
def g1_0_ps : List (ℕ × ℕ) := [(1, 1), (0, 0), (1, 1), (1, 1), (0, 0), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (0, 0), (1, 1), (0, 0), (1, 1), (2, 1), (2, 1), (1, 1), (0, 0), (0, 0), (1, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (6, 1), (4, 1), (4, 1), (6, 1), (3, 1), (7, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 1), (8, 1), (6, 1), (7, 1), (8, 1), (10, 1), (5, 1), (8, 1), (12, 1), (8, 1), (12, 1), (8, 1), (11, 1), (11, 1)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def g1_0_box : PLift (checkProfileTree cachedProfileCtx.val 79 (seqVal2 cachedM24Lc.val baseData.g1_0) g1_0_ps = true) := ⟨by decide +kernel⟩
def g1_1_ps : List (ℕ × ℕ) := [(8, 1), (13, 1), (15, 1), (10, 1), (15, 1), (14, 1), (12, 1), (17, 1), (18, 1), (15, 1), (17, 1), (17, 1), (19, 1), (21, 1), (23, 1), (22, 1), (24, 1), (26, 1), (23, 1), (27, 1), (27, 1), (33, 1), (29, 1), (35, 1), (35, 1), (38, 1), (41, 1), (35, 1), (44, 1), (39, 1), (47, 1), (47, 1), (50, 1), (52, 1), (53, 1), (63, 1), (60, 1), (64, 1), (66, 1), (67, 1), (73, 1), (79, 1), (77, 1), (84, 1), (86, 1), (93, 1), (100, 1), (100, 1), (105, 1), (108, 1), (113, 1), (119, 1), (129, 1), (134, 1), (138, 1), (148, 1), (149, 1), (159, 1), (171, 1), (169, 1), (182, 1), (187, 1), (203, 1), (211, 1), (218, 1), (231, 1), (238, 1), (248, 1), (269, 1), (274, 1), (284, 1), (296, 1), (321, 1), (326, 1), (343, 1), (367, 1), (378, 1), (394, 1), (409, 1)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def g1_1_box : PLift (checkProfileTree cachedProfileCtx.val 79 (seqVal2 g1_0_box baseData.g1_1) g1_1_ps = true) := ⟨by decide +kernel⟩
def g1_2_ps : List (ℕ × ℕ) := [(427, 1), (456, 1), (472, 1), (494, 1), (515, 1), (540, 1), (568, 1), (597, 1), (614, 1), (644, 1), (681, 1), (704, 1), (741, 1), (776, 1), (806, 1), (846, 1), (894, 1), (924, 1), (971, 1), (1013, 1), (1060, 1), (1107, 1), (1157, 1), (1220, 1), (1267, 1), (1332, 1), (1392, 1), (1443, 1), (1532, 1), (1587, 1), (1665, 1), (1741, 1), (1818, 1), (1909, 1), (1996, 1), (2086, 1), (2183, 1), (2281, 1), (2390, 1), (2495, 1), (2614, 1), (2730, 1), (2866, 1), (2991, 1), (3133, 1), (3278, 1), (3429, 1), (3584, 1), (3758, 1), (3913, 1), (4104, 1), (4296, 1), (4505, 1), (4698, 1), (4916, 1), (5147, 1), (5389, 1), (5636, 1), (5896, 1), (6152, 1), (6453, 1), (6752, 1), (7063, 1), (7392, 1), (7726, 1), (8092, 1), (8448, 1), (8862, 1), (9262, 1), (9683, 1), (10144, 1), (10606, 1), (11096, 1), (11612, 1), (12163, 1), (12692, 1), (13303, 1), (13920, 1), (14552, 1)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def g1_2_box : PLift (checkProfileTree cachedProfileCtx.val 79 (seqVal2 g1_1_box baseData.g1_2) g1_2_ps = true) := ⟨by decide +kernel⟩
def psG1 : List (ℕ × ℕ) := g1_0_ps ++ g1_1_ps ++ g1_2_ps
def g2_0_ps : List (ℕ × ℕ) := [(1, 1), (0, 0), (2, 2), (2, 2), (1, 1), (4, 2), (3, 2), (4, 2), (6, 2), (6, 2), (3, 2), (6, 2), (7, 2), (8, 2), (9, 2), (10, 2), (12, 2), (13, 2), (10, 2), (15, 2), (10, 2), (18, 2), (15, 2), (20, 2), (20, 2), (18, 2), (23, 2), (20, 2), (29, 2), (27, 2), (34, 2), (34, 2), (36, 2), (27, 2), (44, 2), (44, 2), (44, 2), (46, 2), (51, 2), (56, 2), (57, 2), (52, 2), (74, 2), (62, 2), (80, 2), (69, 2), (85, 2), (76, 2), (101, 2), (95, 2), (105, 2), (106, 2), (121, 2), (125, 2), (111, 2), (144, 2), (147, 2), (161, 2), (154, 2), (168, 2), (178, 2), (189, 2), (206, 2), (205, 2), (222, 2), (235, 2), (235, 2), (267, 2), (283, 2), (297, 2), (303, 2), (311, 2), (343, 2), (360, 2), (355, 2), (413, 2), (418, 2), (433, 2), (458, 2)]
def g2_1_ps : List (ℕ × ℕ) := [(477, 2), (528, 2), (532, 2), (582, 2), (577, 2), (623, 2), (641, 2), (703, 2), (724, 2), (765, 2), (810, 2), (875, 2), (874, 4), (905, 4), (1006, 4), (1064, 4), (1067, 6), (1159, 6), (1205, 6), (1288, 6), (1348, 6), (1407, 6), (1498, 6), (1595, 6), (1655, 6), (1722, 6), (1817, 6), (1924, 6), (2063, 6), (2145, 6), (2269, 6), (2405, 6), (2459, 6), (2686, 6), (2710, 6), (2948, 6), (3048, 6), (3293, 6), (3399, 6), (3580, 6), (3799, 6), (4011, 6), (4180, 6), (4407, 6), (4712, 6), (4842, 6), (5132, 6), (5444, 6), (5742, 6), (6046, 6), (6392, 6), (6640, 6), (7071, 6), (7357, 6), (7715, 6), (8268, 6), (8620, 6), (9095, 6), (9562, 6), (10034, 6), (10638, 6), (11153, 6), (11725, 6), (12357, 6), (12956, 6), (13659, 6), (14391, 6), (15185, 6), (15941, 6), (16805, 6), (17643, 6), (18547, 6), (19523, 6), (20466, 6), (21692, 6), (22696, 6), (23851, 6), (25200, 6), (26563, 6)]
def g2_2_ps : List (ℕ × ℕ) := [(27780, 6), (29290, 6), (30768, 8), (32399, 8), (34073, 8), (35798, 8), (37689, 8), (39469, 8), (41669, 12), (43878, 8), (46156, 8), (48346, 10), (50813, 12), (53659, 10), (56082, 12), (59137, 10), (62215, 12), (65369, 10), (68642, 12), (72281, 10), (75919, 10), (79734, 12), (84110, 12), (88023, 12), (92534, 12), (97379, 12), (102278, 14), (107501, 12), (113092, 12), (118707, 14), (124679, 14), (131295, 16), (137747, 18), (144881, 16), (152156, 14), (159744, 14), (167929, 16), (176660, 16), (185419, 16), (194908, 18), (204762, 16), (214967, 16), (226003, 18), (237488, 20), (249311, 16), (262018, 22), (275457, 22), (288840, 20), (303723, 20), (319286, 20), (335413, 22), (352165, 22), (369853, 22), (388406, 24), (408112, 24), (428941, 22), (450049, 22), (473017, 22), (496766, 28), (521911, 28), (548326, 26), (575383, 26), (604467, 26), (635130, 30), (666850, 26), (700182, 28), (735493, 30), (772727, 26), (811286, 28), (852013, 34), (894735, 34), (939418, 32), (987030, 40), (1035948, 34), (1087877, 36), (1142087, 36), (1200181, 38), (1259887, 36), (1323162, 40)]
def psG2 : List (ℕ × ℕ) := g2_0_ps ++ g2_1_ps ++ g2_2_ps
def g3_0_ps : List (ℕ × ℕ) := [(1, 1), (0, 0), (3, 3), (3, 3), (3, 3), (9, 6), (6, 3), (13, 6), (18, 6), (13, 6), (21, 6), (24, 6), (36, 6), (33, 6), (48, 6), (40, 6), (69, 6), (60, 6), (84, 6), (94, 6), (75, 6), (130, 6), (105, 6), (162, 6), (147, 6), (177, 6), (178, 6), (207, 6), (243, 6), (250, 6), (279, 6), (321, 6), (351, 6), (375, 6), (421, 6), (450, 6), (486, 6), (540, 6), (603, 6), (627, 6), (688, 6), (726, 6), (868, 6), (843, 6), (1009, 6), (1032, 6), (1093, 6), (1201, 6), (1329, 6), (1377, 6), (1537, 6), (1695, 6), (1728, 6), (1929, 6), (2028, 6), (2205, 6), (2400, 6), (2451, 6), (2782, 6), (2901, 6), (3109, 6), (3315, 6), (3600, 6), (3871, 6), (4123, 6), (4374, 6), (4617, 6), (5103, 6), (5320, 6), (5740, 6), (6045, 6), (6597, 9), (6973, 6), (7440, 12), (7882, 6), (8451, 6), (8959, 12), (9579, 12), (10294, 6)]
def g3_1_ps : List (ℕ × ℕ) := [(10761, 12), (11596, 12), (12193, 12), (13194, 12), (13872, 12), (14847, 12), (15686, 12), (16659, 12), (17729, 12), (18765, 12), (20079, 12), (21306, 12), (22510, 12), (23964, 12), (25362, 12), (26913, 12), (28615, 18), (30424, 15), (32167, 21), (34105, 30), (36282, 30), (38324, 30), (40773, 36), (43152, 42), (45793, 36), (48757, 36), (51378, 36), (54583, 36), (57433, 36), (61180, 36), (65104, 36), (68644, 36), (72853, 39), (77196, 36), (81640, 36), (86532, 42), (91518, 42), (97276, 42), (102980, 42), (108667, 42), (115479, 42), (121350, 42), (129100, 42), (137224, 48), (145095, 45), (152842, 48), (162278, 42), (171843, 42), (181414, 42), (192310, 57), (203479, 54), (215347, 54), (227836, 42), (241018, 42), (255037, 54), (269476, 48), (285568, 48), (302055, 54), (319346, 48), (337182, 54), (357635, 60), (377323, 60), (399734, 60), (422535, 54), (446616, 54), (472603, 63), (500013, 54), (527314, 60), (558419, 63), (589864, 78), (624469, 78), (659596, 60), (697051, 60), (737047, 75), (778971, 78), (822574, 66), (870313, 72), (919625, 78), (971138, 84)]
def g3_2_ps : List (ℕ × ℕ) := [(1025929, 78), (1084588, 84), (1145308, 84), (1210911, 84), (1278517, 90), (1352402, 84), (1427791, 84), (1507379, 96), (1592819, 96), (1681313, 90), (1776736, 90), (1876337, 96), (1981258, 102), (2093725, 114), (2208574, 102), (2334830, 96), (2462882, 114), (2601043, 120), (2746950, 114), (2900018, 111), (3061515, 117), (3230434, 120), (3411590, 114), (3601655, 126), (3799308, 132), (4012051, 126), (4233372, 138), (4468738, 132), (4715775, 171), (4976653, 168), (5248025, 165), (5543305, 180), (5847059, 168), (6170490, 174), (6507718, 174), (6867243, 192), (7245521, 216), (7644860, 192), (8064440, 240), (8504559, 213), (8971119, 204), (9464987, 228), (9982290, 237), (10531542, 240), (11102291, 240), (11714371, 270), (12351782, 267), (13028510, 270), (13736424, 297), (14485889, 300), (15272329, 324), (16107887, 303), (16984360, 366), (17906590, 321), (18877817, 336), (19909185, 360), (20985612, 369), (22126478, 393), (23323805, 390), (24588671, 405), (25920496, 468), (27321385, 423), (28800683, 468), (30351750, 477), (32003696, 516), (33726899, 543), (35544328, 525), (37460067, 549), (39483470, 573), (41611642, 582), (43852740, 612), (46204822, 660), (48697273, 648), (51314605, 690), (54071001, 762), (56979736, 726), (60033234, 759), (63257207, 786), (66649791, 834)]
def psG3 : List (ℕ × ℕ) := g3_0_ps ++ g3_1_ps ++ g3_2_ps
def g4_0_ps : List (ℕ × ℕ) := [(1, 1), (0, 0), (4, 4), (4, 4), (6, 6), (16, 12), (10, 6), (32, 12), (40, 12), (29, 12), (62, 24), (74, 12), (113, 24), (110, 12), (166, 24), (174, 24), (238, 24), (292, 24), (328, 24), (414, 24), (403, 24), (648, 24), (570, 24), (764, 24), (826, 24), (997, 24), (1152, 24), (1256, 24), (1529, 24), (1640, 24), (1892, 24), (2142, 24), (2420, 24), (2804, 24), (3002, 24), (3495, 24), (3690, 24), (4400, 24), (4762, 24), (5273, 24), (5844, 24), (6598, 48), (7188, 24), (7926, 24), (9076, 28), (9671, 24), (10626, 24), (11902, 36), (13188, 36), (14104, 24), (15790, 24), (17120, 48), (19014, 24), (20537, 48), (22636, 36), (24452, 36), (26746, 48), (29115, 48), (32279, 48), (34268, 48), (38032, 48), (41018, 48), (44683, 48), (48079, 48), (52734, 48), (56894, 48), (61636, 48), (67119, 48), (71898, 48), (78498, 48), (84646, 48), (91614, 48), (98604, 48), (106604, 48), (115718, 48), (123984, 48), (133414, 52), (144717, 48), (155522, 60)]
def g4_1_ps : List (ℕ × ℕ) := [(167598, 72), (179957, 60), (193780, 60), (208434, 48), (223962, 72), (240951, 72), (258687, 72), (276834, 72), (298756, 72), (320126, 72), (342530, 84), (369114, 96), (394159, 96), (423047, 72), (453006, 96), (485202, 96), (519810, 72), (556479, 96), (595134, 120), (638172, 96), (681823, 96), (729010, 96), (779151, 120), (833394, 156), (890716, 120), (952495, 180), (1016054, 240), (1086780, 240), (1158313, 156), (1238593, 192), (1319450, 264), (1411790, 192), (1505326, 256), (1606470, 264), (1710485, 240), (1827797, 264), (1949068, 276), (2076109, 252), (2214261, 240), (2359048, 288), (2517108, 264), (2678052, 312), (2854938, 276), (3042437, 336), (3237804, 288), (3452140, 312), (3673086, 312), (3915536, 336), (4160141, 336), (4435589, 324), (4717837, 348), (5019826, 324), (5343573, 360), (5686722, 360), (6047813, 348), (6431463, 372), (6840624, 408), (7277528, 420), (7739163, 408), (8229690, 456), (8748939, 420), (9298128, 396), (9888339, 420), (10508480, 480), (11166651, 456), (11869833, 492), (12615826, 456), (13398909, 480), (14237535, 528), (15122415, 552), (16070728, 576), (17060874, 576), (18127987, 612), (19251264, 636), (20438774, 624), (21701614, 696), (23039735, 648), (24466939, 684), (25969643, 708)]
def g4_2_ps : List (ℕ × ℕ) := [(27572243, 828), (29269806, 924), (31052150, 780), (32957570, 840), (34984033, 888), (37112323, 924), (39381930, 972), (41783032, 948), (44334936, 1020), (47014673, 1080), (49882426, 1044), (52908925, 1152), (56120716, 1248), (59518645, 1092), (63105635, 1260), (66927444, 1344), (70962445, 1416), (75251631, 1368), (79777275, 1524), (84567298, 1452), (89661097, 1608), (95031437, 1548), (100739609, 1668), (106769886, 1740), (113130830, 1788), (119931184, 1884), (127069540, 1980), (134658945, 2040), (142674039, 2128), (151173223, 2196), (160152923, 2424), (169685653, 2460), (179731787, 2628), (190386924, 2712), (201691305, 2628), (213607782, 2940), (226208643, 2964), (239592522, 3324), (253706859, 3340), (268703585, 3432), (284496349, 3532), (301241407, 3624), (318935183, 4184), (337675332, 4136), (357471674, 4296), (378442964, 4516), (400592656, 4800), (424044323, 5316), (448823529, 5148), (475061522, 5376), (502741551, 5752), (532075139, 6024), (563115026, 6336), (595825195, 6636), (630510071, 7104), (667159709, 7296), (705848759, 7848), (746825300, 8172), (790130453, 8280), (835873684, 8532), (884264886, 9108), (935384971, 9684), (989412083, 10176), (1046540950, 10648), (1106954797, 11140), (1170705994, 12088), (1238137984, 12876), (1309424742, 12936), (1384715361, 13792), (1464310461, 14464), (1548322609, 15384), (1637231871, 15936), (1731142961, 16644), (1830228455, 17700), (1935054955, 18588), (2045802562, 19104), (2162705647, 20716), (2286299176, 22256), (2416843221, 22648)]
def psG4 : List (ℕ × ℕ) := g4_0_ps ++ g4_1_ps ++ g4_2_ps

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def ok_cb_coarse_all : PLift ((
  M847f.StreamProfile.checkBands (2 ^ 24) (3 * 79) psG1 psG1 &&
  M847f.StreamProfile.checkBands (2 ^ 24) (3 * 79) psG2 psG1 &&
  M847f.StreamProfile.checkBands (2 ^ 24) (3 * 79) psG2 psG2 &&
  M847f.StreamProfile.checkBands (2 ^ 24) (2 * 79) psG3 psG3 &&
  M847f.StreamProfile.checkBands (2 ^ 48) (2 * 79) g3_0_ps g3_2_ps &&
  M847f.StreamProfile.checkBands (2 ^ 48) (2 * 79) g3_1_ps g3_1_ps &&
  M847f.StreamProfile.checkBands (2 ^ 24) (1 * 79) psG4 psG3 &&
  M847f.StreamProfile.checkBands (2 ^ 48) (2 * 79) g4_0_ps g3_1_ps &&
  M847f.StreamProfile.checkBands (2 ^ 48) (2 * 79) g4_1_ps g3_0_ps &&
  M847f.StreamProfile.checkBands (2 ^ 24) (1 * 79) psG4 psG4 &&
  M847f.StreamProfile.checkBands (2 ^ 24) (2 * 79) g3_0_ps g3_1_ps &&
  M847f.StreamProfile.checkBands (2 ^ 24) (2 * 79) g4_0_ps g3_0_ps) = true) := ⟨by decide +kernel⟩

def computeG2 (g0 g1 g2 : ℕ) : ℕ × ℕ × ℕ :=
  let m00 := mulSplitN Lc g0 g0
  let m01 := mulSplitN Lc g0 g1
  let l02 := mulLowN Lc g0 g2
  let l11 := mulLowN Lc g1 g1
  (m00.1, m00.2 + 2 * m01.1, 2 * m01.2 + 2 * l02 + l11)

def computeG3 (g20 g21 g22 g0 g1 g2 : ℕ) : ℕ × ℕ × ℕ :=
  let m00 := mulSplitN Lc g20 g0
  let m01 := mulSplitN Lc g20 g1
  let m10 := mulSplitN Lc g21 g0
  let l02 := mulLowN Lc g20 g2
  let l11 := mulLowN Lc g21 g1
  let l20 := mulLowN Lc g22 g0
  (m00.1, m00.2 + m01.1 + m10.1, m01.2 + m10.2 + l02 + l11 + l20)

def computeG4 (g20 g21 g22 : ℕ) : ℕ × ℕ × ℕ :=
  let m00 := mulSplitN Lc g20 g20
  let m01 := mulSplitN Lc g20 g21
  let l02 := mulLowN Lc g20 g22
  let l11 := mulLowN Lc g21 g21
  (m00.1, m00.2 + 2 * m01.1, 2 * m01.2 + 2 * l02 + l11)

def checkCoarseProfsBody (pctx : M847f.ProfileCtxMod.ProfileCtx) (r2 r3 r4 : ℕ × ℕ × ℕ) : Bool :=
  checkProfileTree pctx 79 r2.1 g2_0_ps && checkProfileTree pctx 79 r2.2.1 g2_1_ps && checkProfileTree pctx 79 r2.2.2 g2_2_ps &&
  checkProfileTree pctx 79 r3.1 g3_0_ps && checkProfileTree pctx 79 r3.2.1 g3_1_ps && checkProfileTree pctx 79 r3.2.2 g3_2_ps &&
  checkProfileTree pctx 79 r4.1 g4_0_ps && checkProfileTree pctx 79 r4.2.1 g4_1_ps && checkProfileTree pctx 79 r4.2.2 g4_2_ps
def checkCoarseProfs (pctx : M847f.ProfileCtxMod.ProfileCtx) (g0 g1 g2 : ℕ) : Bool :=
  let r2 := computeG2 g0 g1 g2
  let r3 := computeG3 r2.1 r2.2.1 r2.2.2 g0 g1 g2
  let r4 := computeG4 r2.1 r2.2.1 r2.2.2
  checkCoarseProfsBody pctx r2 r3 r4
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def ok_g_pref : PLift (seqVal2 ok_cb_coarse_all (M847f.StreamProfile.checkBands (2 ^ 24) 34 g3_0_ps g3_2_ps && M847f.StreamProfile.checkBands (2 ^ 24) 26 g4_0_ps g3_1_ps && M847f.StreamProfile.checkBands (2 ^ 24) 26 g4_1_ps g3_0_ps) = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def ok_coarse_profs : PLift (seqVal2 g1_2_box (seqVal2 ok_g_pref (checkCoarseProfs cachedProfileCtx.val baseData.g1_0 baseData.g1_1 baseData.g1_2)) = true) := ⟨by decide +kernel⟩


-- ==================== Theorems ====================
theorem g1_0_c24 : Chunk24 Lc (gk 1) 0 baseData.g1_0 := coarseChunk24_to_chunk24 g1_0_v
theorem g1_0_pv : chunkProfileValid Lc 79 (gk 1) 0 g1_0_ps := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) g1_0_c24 g1_0_box.down
theorem g1_1_c24 : Chunk24 Lc (gk 1) 1 baseData.g1_1 := coarseChunk24_to_chunk24 g1_1_v
theorem g1_1_pv : chunkProfileValid Lc 79 (gk 1) 1 g1_1_ps := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) g1_1_c24 g1_1_box.down
theorem g1_2_c24 : Chunk24 Lc (gk 1) 2 baseData.g1_2 := coarseChunk24_to_chunk24 g1_2_v
theorem g1_2_pv : chunkProfileValid Lc 79 (gk 1) 2 g1_2_ps := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) g1_2_c24 g1_2_box.down
theorem psG1_valid : profileListValid (gk 1) (3 * 79) psG1 := by
  have h0 := profileListValid_of_chunk0 g1_0_pv
  have h1 := profileListValid_append_chunk (by decide) h0 g1_1_pv
  exact profileListValid_append_chunk (by decide) h1 g1_2_pv
theorem computeG2_sound {g0 g1 g2 : ℕ} (h0 : Chunk24 Lc (gk 1) 0 g0) (h1 : Chunk24 Lc (gk 1) 1 g1) (h2 : Chunk24 Lc (gk 1) 2 g2)
    (hbd : ∀ k < 3 * Lc, gk 2 k < 2 ^ 24) :
    let r := computeG2 g0 g1 g2
    Chunk24 Lc (gk 2) 0 r.1 ∧ Chunk24 Lc (gk 2) 1 r.2.1 ∧ Chunk24 Lc (gk 2) 2 r.2.2 := by
  dsimp only; generalize hreq : computeG2 g0 g1 g2 = res; unfold computeG2 at hreq; dsimp only at hreq; rw [← hreq]; try dsimp only
  have hconv_eq : ∀ k, gk 2 k = M847f.Const.conv (gk 1) (gk 1) k := fun k => by rw [show (2 : ℕ) = 1 + 1 from rfl, gk_add]
  have hm00 := mulSplitN_spec_sub h0.1 h0.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 0 k (gk 1) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hm01 := mulSplitN_spec_sub h0.1 h1.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 1 k (gk 1) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hl02 := mulLowN_spec_sub h0.1 h2.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 2 k (gk 1) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hl11 := mulLowN_spec_sub h1.1 h1.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 1 1 k (gk 1) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  refine ⟨⟨?_, fun r hr => hbd _ (by omega)⟩, ⟨?_, fun r hr => hbd _ (by omega)⟩, ⟨?_, fun r hr => hbd _ (by omega)⟩⟩
  · rw [hm00.1]; (try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]); apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 1) (gk 1) 0 hr]
    rw [if_pos rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (gk 1) (gk 1) Lc = H_sub; try ring
  · rw [hm00.2, hm01.1]; (try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]); apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 1) (gk 1) 1 hr]
    rw [if_neg (by decide : (1 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (gk 1) Lc 1 0 r]
    generalize hsub (gk 1) (gk 1) Lc = H_sub; try ring
  · rw [hm01.2, hl02, hl11]; (try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]); apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 1) (gk 1) 2 hr]
    rw [if_neg (by decide : (2 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (gk 1) Lc 2 0 r, hsub_sym (gk 1) Lc 1 0 (Lc + r)]
    generalize hsub (gk 1) (gk 1) Lc = H_sub; try ring

theorem computeG3_sound {g20 g21 g22 g0 g1 g2 : ℕ}
    (ha0 : Chunk24 Lc (gk 2) 0 g20) (ha1 : Chunk24 Lc (gk 2) 1 g21) (ha2 : Chunk24 Lc (gk 2) 2 g22)
    (hb0 : Chunk24 Lc (gk 1) 0 g0) (hb1 : Chunk24 Lc (gk 1) 1 g1) (hb2 : Chunk24 Lc (gk 1) 2 g2)
    (hbd : ∀ k < 3 * Lc, gk 3 k < 2 ^ 24) :
    let r := computeG3 g20 g21 g22 g0 g1 g2
    Chunk24 Lc (gk 3) 0 r.1 ∧ Chunk24 Lc (gk 3) 1 r.2.1 ∧ Chunk24 Lc (gk 3) 2 r.2.2 := by
  dsimp only; generalize hreq : computeG3 g20 g21 g22 g0 g1 g2 = res; unfold computeG3 at hreq; dsimp only at hreq; rw [← hreq]; try dsimp only
  have hconv_eq : ∀ k, gk 3 k = M847f.Const.conv (gk 2) (gk 1) k := fun k => by rw [show (3 : ℕ) = 2 + 1 from rfl, gk_add]
  have hm00 := mulSplitN_spec_sub ha0.1 hb0.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 0 k (gk 2) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hm01 := mulSplitN_spec_sub ha0.1 hb1.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 1 k (gk 2) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hm10 := mulSplitN_spec_sub ha1.1 hb0.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 1 0 k (gk 2) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hl02 := mulLowN_spec_sub ha0.1 hb2.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 2 k (gk 2) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hl11 := mulLowN_spec_sub ha1.1 hb1.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 1 1 k (gk 2) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hl20 := mulLowN_spec_sub ha2.1 hb0.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 2 0 k (gk 2) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  refine ⟨⟨?_, fun r hr => hbd _ (by omega)⟩, ⟨?_, fun r hr => hbd _ (by omega)⟩, ⟨?_, fun r hr => hbd _ (by omega)⟩⟩
  · rw [hm00.1]; (try simp only [M847f.Stage2.word_add]); apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 2) (gk 1) 0 hr]
    rw [if_pos rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (gk 2) (gk 1) Lc = H_sub; try ring
  · rw [hm00.2, hm01.1, hm10.1]; (try simp only [M847f.Stage2.word_add]); apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 2) (gk 1) 1 hr]
    rw [if_neg (by decide : (1 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (gk 2) (gk 1) Lc = H_sub; try ring
  · rw [hm01.2, hm10.2, hl02, hl11, hl20]; (try simp only [M847f.Stage2.word_add]); apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 2) (gk 1) 2 hr]
    rw [if_neg (by decide : (2 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (gk 2) (gk 1) Lc = H_sub; try ring

theorem computeG4_sound {g20 g21 g22 : ℕ} (h0 : Chunk24 Lc (gk 2) 0 g20) (h1 : Chunk24 Lc (gk 2) 1 g21) (h2 : Chunk24 Lc (gk 2) 2 g22)
    (hbd : ∀ k < 3 * Lc, gk 4 k < 2 ^ 24) :
    let r := computeG4 g20 g21 g22
    Chunk24 Lc (gk 4) 0 r.1 ∧ Chunk24 Lc (gk 4) 1 r.2.1 ∧ Chunk24 Lc (gk 4) 2 r.2.2 := by
  dsimp only; generalize hreq : computeG4 g20 g21 g22 = res; unfold computeG4 at hreq; dsimp only at hreq; rw [← hreq]; try dsimp only
  have hconv_eq : ∀ k, gk 4 k = M847f.Const.conv (gk 2) (gk 2) k := fun k => by rw [show (4 : ℕ) = 2 + 2 from rfl, gk_add]
  have hm00 := mulSplitN_spec_sub h0.1 h0.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 0 k (gk 2) (gk 2)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hm01 := mulSplitN_spec_sub h0.1 h1.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 1 k (gk 2) (gk 2)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hl02 := mulLowN_spec_sub h0.1 h2.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 2 k (gk 2) (gk 2)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hl11 := mulLowN_spec_sub h1.1 h1.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 1 1 k (gk 2) (gk 2)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  refine ⟨⟨?_, fun r hr => hbd _ (by omega)⟩, ⟨?_, fun r hr => hbd _ (by omega)⟩, ⟨?_, fun r hr => hbd _ (by omega)⟩⟩
  · rw [hm00.1]; (try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]); apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 2) (gk 2) 0 hr]
    rw [if_pos rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (gk 2) (gk 2) Lc = H_sub; try ring
  · rw [hm00.2, hm01.1]; (try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]); apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 2) (gk 2) 1 hr]
    rw [if_neg (by decide : (1 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (gk 2) Lc 1 0 r]
    generalize hsub (gk 2) (gk 2) Lc = H_sub; try ring
  · rw [hm01.2, hl02, hl11]; (try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]); apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 2) (gk 2) 2 hr]
    rw [if_neg (by decide : (2 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (gk 2) Lc 2 0 r, hsub_sym (gk 2) Lc 1 0 (Lc + r)]
    generalize hsub (gk 2) (gk 2) Lc = H_sub; try ring

theorem checkCoarseProfsBody_spec {pctx : M847f.ProfileCtxMod.ProfileCtx} {r2 r3 r4 : ℕ × ℕ × ℕ}
    (h : checkCoarseProfsBody pctx r2 r3 r4 = true) :
    checkProfileTree pctx 79 r2.1 g2_0_ps = true ∧ checkProfileTree pctx 79 r2.2.1 g2_1_ps = true ∧ checkProfileTree pctx 79 r2.2.2 g2_2_ps = true ∧
    checkProfileTree pctx 79 r3.1 g3_0_ps = true ∧ checkProfileTree pctx 79 r3.2.1 g3_1_ps = true ∧ checkProfileTree pctx 79 r3.2.2 g3_2_ps = true ∧
    checkProfileTree pctx 79 r4.1 g4_0_ps = true ∧ checkProfileTree pctx 79 r4.2.1 g4_1_ps = true ∧ checkProfileTree pctx 79 r4.2.2 g4_2_ps = true := by
  unfold checkCoarseProfsBody at h; simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

end M847f.Exec2
end
