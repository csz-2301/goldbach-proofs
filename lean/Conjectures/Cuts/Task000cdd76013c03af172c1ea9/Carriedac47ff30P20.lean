import Conjectures.Cuts.Task000cdd76013c03af172c1ea9.Carriedac47ff30P13

/-
Carried text. Each part below is the text of a module that is merged on the main branch,
credited to its author: the module lines are moved to the top of this file, the parts are
joined in dependency order and the final theorem is named Carriedac47ff30.main.
  Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F4a0, author hansontang, commit 9c24ce3d2e53df6c7ea79f04f8976b713a6de9f4
-/

-- part: Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F4a0, author hansontang, commit 9c24ce3d2e53
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def ok_cb_f4_24 : PLift (Mac47.StreamProfile.checkBands (2 ^ 24) 139 (coarsen8 psF2) (coarsen8 psF2) = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def ok_cb_f4_48 : PLift ((Mac47.StreamProfile.checkBands (2 ^ 48) (2 * 158) f2_4_ps f2_4_ps && Mac47.StreamProfile.checkBands (2 ^ 48) (2 * 158) f2_3_ps f2_6_ps && Mac47.StreamProfile.checkBands (2 ^ 48) (2 * 158) f2_4_ps f2_5_ps) = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def ok_cb_f4_pairs : PLift ((Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_0_ps) (coarsen8 f2_6_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_1_ps) (coarsen8 f2_5_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_2_ps) (coarsen8 f2_4_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_3_ps) (coarsen8 f2_3_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_0_ps) (coarsen8 f2_7_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_1_ps) (coarsen8 f2_6_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_2_ps) (coarsen8 f2_5_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_3_ps) (coarsen8 f2_4_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_0_ps) (coarsen8 f2_8_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_1_ps) (coarsen8 f2_7_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_2_ps) (coarsen8 f2_6_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_3_ps) (coarsen8 f2_5_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_0_ps) (coarsen8 f2_9_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_1_ps) (coarsen8 f2_8_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_2_ps) (coarsen8 f2_7_ps)) = true) := ⟨by decide +kernel⟩

def computeF4W0 (w0 w1 w2 w3 : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let m0_0 := mulSplitN L w0 w0
  let out_0 := m0_0.1
  let car_0 := m0_0.2
  let m0_1 := mulSplitN L w0 w1
  let out_1 := 2 * m0_1.1 + car_0
  let car_1 := 2 * m0_1.2
  let m0_2 := mulSplitN L w0 w2
  let m1_1 := mulSplitN L w1 w1
  let out_2 := 2 * m0_2.1 + m1_1.1 + car_1
  let car_2 := 2 * m0_2.2 + m1_1.2
  let m0_3_lo := mulLowN L w0 w3
  let m1_2_lo := mulLowN L w1 w2
  let out_3 := 2 * m0_3_lo + 2 * m1_2_lo + car_2
  (out_0, out_1, out_2, out_3)

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_w0 : {v : ℕ × ℕ × ℕ × ℕ // v = seqVal2 f2_st2_tail.val (computeF4W0 f2_0 f2_1 f2_2 f2_3)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def f4_0 : ℕ := f4_w0.val.1
noncomputable def f4_1 : ℕ := f4_w0.val.2.1
noncomputable def f4_2 : ℕ := f4_w0.val.2.2.1
noncomputable def f4_3 : ℕ := f4_w0.val.2.2.2
noncomputable def f4_0_ps : List (ℕ × ℕ) := [(1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 4), (0, 0), (0, 0), (4, 4), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6, 6), (0, 0), (4, 4), (12, 12), (0, 0), (0, 0), (6, 6), (4, 4), (0, 0), (8, 4), (0, 0), (12, 12), (12, 12), (0, 0), (12, 12), (12, 12), (16, 12), (0, 0), (4, 4), (25, 12), (0, 0), (16, 12), (22, 12), (0, 0), (24, 24), (6, 6), (24, 12), (16, 12), (28, 12), (36, 24), (28, 12), (25, 24), (24, 12), (30, 12), (16, 12), (40, 12), (24, 12), (36, 24), (50, 24), (16, 12), (64, 24), (54, 12), (24, 12), (56, 24), (40, 12), (56, 24), (24, 12), (82, 24), (76, 24), (88, 24), (48, 24), (48, 24), (108, 24), (52, 12), (76, 24), (88, 24), (112, 24), (114, 24), (62, 12), (112, 24), (126, 24), (100, 24), (96, 24), (106, 24), (101, 24), (184, 24), (92, 12), (136, 24), (236, 24), (52, 12), (180, 24), (178, 24), (160, 24), (202, 24), (118, 12), (260, 24), (184, 24), (158, 24), (244, 24), (224, 24), (200, 24), (240, 24), (244, 24), (272, 24), (241, 24), (262, 24), (328, 24), (280, 24), (282, 24), (278, 24), (248, 24), (420, 24), (310, 24), (318, 24), (433, 24), (338, 24), (440, 24), (392, 24), (390, 24), (466, 24), (392, 24), (440, 24), (474, 24), (466, 24), (512, 24), (514, 24), (548, 24), (478, 24), (602, 24), (574, 24), (572, 24), (680, 24), (594, 24), (638, 24), (708, 24), (650, 24), (808, 24), (674, 24), (650, 24), (840, 24), (838, 24), (748, 24), (869, 24), (902, 24), (976, 24), (876, 24), (796, 24), (1016, 24), (1002, 24), (1128, 24), (994, 24), (970, 24), (1308, 24), (1098, 24), (1098, 24), (1300, 24), (1266, 24), (1270, 24), (1224, 24)]
noncomputable def f4_0_pq : ℕ × ℕ := (42999, 732178861980)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_0_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 f4_0 f4_0_ps = (true, f4_0_pq)) := ⟨by decide +kernel⟩
noncomputable def f4_1_ps : List (ℕ × ℕ) := [(1304, 24), (1475, 24), (1374, 24), (1452, 24), (1518, 24), (1500, 24), (1542, 24), (1680, 24), (1696, 24), (1680, 24), (1690, 24), (1884, 24), (1824, 24), (1790, 24), (1924, 24), (1980, 24), (2036, 24), (1986, 24), (2178, 24), (2168, 24), (2278, 24), (2452, 24), (2266, 24), (2442, 24), (2396, 24), (2567, 24), (2654, 24), (2626, 24), (2624, 24), (2722, 24), (2854, 24), (3044, 24), (3002, 24), (3002, 24), (3314, 24), (3058, 24), (3346, 24), (3470, 24), (3252, 24), (3826, 24), (3582, 24), (3444, 24), (3856, 24), (3840, 24), (4040, 24), (4054, 36), (3944, 24), (4434, 24), (4336, 24), (4406, 48), (4470, 24), (4784, 24), (4848, 24), (4912, 48), (4844, 24), (4946, 24), (5585, 24), (5162, 24), (5350, 24), (5550, 24), (5614, 36), (6122, 48), (5570, 24), (6194, 24), (6508, 48), (6180, 24), (6548, 24), (6482, 24), (6794, 24), (6922, 24), (6953, 48), (7274, 24), (7416, 24), (7472, 24), (7752, 24), (8176, 48), (8046, 24), (8305, 24), (8246, 24), (8470, 24), (8890, 24), (8662, 24), (9332, 24), (9252, 24), (9560, 24), (9888, 24), (9782, 36), (10094, 24), (10304, 24), (10838, 36), (10820, 24), (11007, 48), (11158, 48), (11698, 24), (11692, 24), (11902, 24), (11990, 36), (12495, 24), (13140, 48), (12658, 36), (13174, 24), (13762, 24), (13876, 24), (13962, 48), (14154, 36), (14902, 36), (14966, 36), (15486, 24), (15274, 48), (15910, 48), (16397, 48), (16532, 48), (16858, 24), (17332, 48), (17350, 48), (17950, 48), (18400, 48), (18198, 48), (19380, 36), (19186, 48), (19916, 48), (20016, 48), (20232, 48), (21474, 48), (21130, 48), (21810, 48), (22286, 48), (22770, 48), (23146, 24), (23412, 36), (23544, 48), (25208, 36), (24746, 48), (25106, 48), (25896, 48), (26340, 36), (27692, 48), (26676, 48), (27712, 48), (29216, 48), (29046, 48), (29744, 48), (30220, 48), (30446, 48), (31164, 48), (32154, 36), (32352, 48), (33424, 48), (33674, 48), (33940, 48), (34988, 48), (35305, 48), (37384, 48), (37052, 48), (37322, 48), (39162, 48), (39156, 48), (39894, 48)]
noncomputable def f4_1_pq : ℕ × ℕ := (1956273, 29702481510468)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_1_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 f4_1 f4_1_ps = (true, f4_1_pq)) := ⟨by decide +kernel⟩
noncomputable def f4_2_ps : List (ℕ × ℕ) := [(40646, 48), (41834, 48), (42308, 48), (42798, 48), (43345, 48), (44770, 48), (45416, 48), (46414, 48), (47214, 48), (47564, 48), (49178, 48), (49824, 48), (50478, 48), (51574, 48), (52240, 48), (54142, 48), (54546, 48), (55186, 48), (55906, 48), (58348, 48), (59149, 48), (58662, 48), (61128, 48), (62012, 48), (62174, 48), (65371, 48), (64552, 48), (66590, 48), (67300, 48), (68728, 48), (70294, 48), (70512, 48), (72902, 48), (74476, 48), (74590, 48), (76788, 72), (78402, 48), (78350, 48), (81570, 48), (81804, 60), (83080, 48), (85228, 48), (86978, 48), (87220, 48), (90192, 48), (90970, 48), (92846, 48), (95130, 48), (95814, 48), (98098, 60), (98481, 48), (101766, 48), (103220, 48), (104914, 48), (107116, 60), (107797, 48), (110358, 48), (112988, 60), (113416, 48), (116244, 48), (118830, 60), (119920, 48), (122100, 52), (124352, 48), (126730, 48), (129548, 48), (130080, 52), (133452, 60), (135391, 48), (138724, 60), (140320, 72), (142020, 72), (145760, 48), (147720, 72), (149572, 60), (152106, 72), (155818, 52), (158192, 72), (161346, 120), (162816, 60), (165502, 60), (169708, 72), (172281, 72), (174332, 96), (178136, 72), (180592, 60), (183318, 120), (186940, 72), (189876, 108), (193308, 72), (196917, 84), (199074, 108), (203662, 72), (205606, 96), (210296, 132), (213782, 108), (215946, 84), (221400, 132), (225258, 84), (228160, 120), (231754, 72), (235786, 120), (240024, 108), (244931, 132), (246712, 144), (251890, 132), (258746, 216), (258694, 72), (263964, 120), (269672, 132), (274098, 108), (279010, 144), (280494, 96), (288038, 168), (292900, 132), (296929, 132), (302146, 120), (307178, 132), (310448, 192), (318797, 144), (321296, 168), (327812, 144), (332730, 132), (337636, 168), (346990, 216), (347754, 192), (356880, 132), (360166, 144), (366896, 132), (374612, 192), (377578, 156), (386240, 216), (392144, 192), (398030, 156), (404384, 240), (411864, 216), (417878, 144), (424764, 216), (431161, 144), (436706, 168), (446398, 240), (454015, 192), (460302, 192), (467082, 240), (474848, 216), (482294, 168), (491664, 192), (500286, 192), (506172, 216), (515753, 168), (522310, 216), (531874, 240), (541083, 216), (547930, 240), (558654, 240), (566510, 216), (576318, 240), (584998, 192)]
noncomputable def f4_2_pq : ℕ × ℕ := (33294055, 481386474920740)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_2_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 f4_2 f4_2_ps = (true, f4_2_pq)) := ⟨by decide +kernel⟩
noncomputable def f4_3_ps : List (ℕ × ℕ) := [(594234, 216), (603558, 240), (614190, 216), (624236, 216), (633944, 240), (644738, 216), (653032, 240), (665560, 216), (673222, 192), (686210, 264), (696994, 216), (708864, 240), (720350, 264), (728758, 240), (744126, 240), (754499, 264), (766862, 264), (776938, 240), (791164, 240), (804266, 240), (815948, 252), (826462, 264), (843626, 240), (856478, 240), (869760, 240), (882276, 240), (896708, 264), (911860, 240), (924836, 264), (939658, 240), (956206, 240), (972294, 240), (985840, 252), (1001220, 240), (1015254, 240), (1031849, 264), (1051038, 240), (1061952, 264), (1082276, 240), (1100606, 240), (1119400, 240), (1133295, 240), (1152346, 240), (1169760, 240), (1189629, 288), (1206102, 288), (1226116, 264), (1245046, 288), (1263988, 264), (1284736, 240), (1304651, 276), (1325200, 264), (1346348, 264), (1367302, 276), (1389038, 264), (1409128, 288), (1432078, 240), (1456478, 240), (1475628, 264), (1498559, 240), (1528562, 264), (1545136, 264), (1570723, 264), (1593894, 264), (1620934, 264), (1645816, 276), (1670840, 288), (1696630, 264), (1722008, 264), (1751146, 264), (1777430, 264), (1804750, 288), (1836216, 288), (1859156, 276), (1889122, 276), (1923730, 288), (1945858, 276), (1980501, 312), (2009568, 288), (2042324, 288), (2073690, 288), (2104132, 288), (2136246, 288), (2174252, 288), (2202174, 288), (2236219, 300), (2275852, 288), (2306922, 312), (2338898, 300), (2376480, 312), (2418752, 288), (2448256, 312), (2490300, 288), (2530935, 336), (2566612, 324), (2607360, 312), (2647778, 480), (2686826, 336), (2730356, 324), (2770810, 312), (2810394, 288), (2855043, 336), (2898912, 324), (2946570, 348), (2992803, 312), (3031536, 288), (3084862, 372), (3126960, 324), (3176320, 312), (3227648, 348), (3271432, 360), (3322551, 372), (3382608, 336), (3422354, 336), (3478610, 360), (3531632, 324), (3580863, 312), (3646370, 408), (3690734, 360), (3758973, 336), (3807424, 360), (3865344, 312), (3929492, 324), (3982340, 336), (4049062, 480), (4109834, 384), (4172036, 384), (4226632, 396), (4301048, 360), (4361194, 408), (4430120, 384), (4496719, 408), (4565090, 360), (4635974, 552), (4705806, 432), (4776584, 360), (4847724, 348), (4921018, 360), (4992072, 408), (5070820, 348), (5147708, 456), (5228366, 384), (5302558, 456), (5380690, 432), (5470474, 432), (5547724, 384), (5631422, 480), (5714608, 456), (5803131, 432), (5890622, 408), (5984128, 504), (6070692, 432), (6159577, 420), (6252518, 384), (6350258, 408), (6446253, 504), (6535032, 528), (6638172, 444)]
noncomputable def f4_3_pq : ℕ × ℕ := (401481355, 5686966711126780)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_3_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 f4_3 f4_3_ps = (true, f4_3_pq)) := ⟨by decide +kernel⟩

-- ---------- F4 = F2 * F2 ----------
theorem fk4_lt24_7 : ∀ k < 7 * L, fk 4 k < 2 ^ 24 := by
  have h := conv_of_checkBands_coarsen8 (2 ^ 24) psF2_valid psF2_valid (Or.inl (by decide)) (Or.inl (by decide)) ok_cb_f4_24.down
  intro k hk; rw [show (4 : ℕ) = 2 + 2 from rfl, fk_add]; exact h k (by dsimp [L, Lc, R, LP] at *; omega)
theorem computeF4W0_sound {w0 w1 w2 w3 : ℕ}
    (hw0 : Chunk24 L (fk 2) 0 w0)
    (hw1 : Chunk24 L (fk 2) 1 w1)
    (hw2 : Chunk24 L (fk 2) 2 w2)
    (hw3 : Chunk24 L (fk 2) 3 w3)
    (hbd : ∀ k < 4 * L, (fk 4) k < 2 ^ 24) :
    let r := computeF4W0 w0 w1 w2 w3
    Chunk24 L (fk 4) 0 r.1 ∧ Chunk24 L (fk 4) 1 r.2.1 ∧ Chunk24 L (fk 4) 2 r.2.2.1 ∧ Chunk24 L (fk 4) 3 r.2.2.2 := by
  dsimp only; generalize hreq : computeF4W0 w0 w1 w2 w3 = res; unfold computeF4W0 at hreq; dsimp only at hreq; rw [← hreq]; try dsimp only
  have hconv_eq : ∀ k, (fk 4) k = Mac47.Const.conv (fk 2) (fk 2) k := fun k => by rw [show (4 : ℕ) = 2 + 2 from rfl, fk_add]
  have hbd_sub : ∀ a b, a + b ≤ 3 → ∀ k < 2 * L, a + b < 3 ∨ k < L → hsub (fk 2) (fk 2) L a b k < 2 ^ 24 := by
    intro a b hab k hk hlim
    have hlt : L * (a + b) + k < 4 * L := by
      rw [Nat.mul_comm L (a + b)]
      rcases hlim with hlt1 | hlt2
      · have h1 : (a + b + 2) * L ≤ (4) * L := Nat.mul_le_mul_right L (by omega)
        rw [Nat.add_mul] at h1; omega
      · have h1 : (a + b + 1) * L ≤ (4) * L := Nat.mul_le_mul_right L (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact lt_of_le_of_lt (hsub_le_conv L a b k (fk 2) (fk 2)) (by rw [← hconv_eq]; exact hbd _ hlt)
  have hsp_0_0 := mulSplitN_spec_sub hw0.1 hw0.1 (fun k hk => hbd_sub 0 0 (by omega) k hk (Or.inl (by omega)))
  have hsp_0_1 := mulSplitN_spec_sub hw0.1 hw1.1 (fun k hk => hbd_sub 0 1 (by omega) k hk (Or.inl (by omega)))
  have hsp_0_2 := mulSplitN_spec_sub hw0.1 hw2.1 (fun k hk => hbd_sub 0 2 (by omega) k hk (Or.inl (by omega)))
  have hsp_1_1 := mulSplitN_spec_sub hw1.1 hw1.1 (fun k hk => hbd_sub 1 1 (by omega) k hk (Or.inl (by omega)))
  have hlo_0_3 := mulLowN_spec_sub hw0.1 hw3.1 (fun k hk => hbd_sub 0 3 (by omega) k (by omega) (Or.inr hk))
  have hlo_1_2 := mulLowN_spec_sub hw1.1 hw2.1 (fun k hk => hbd_sub 1 2 (by omega) k (by omega) (Or.inr hk))
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hsp_0_0.1]
    try simp only [Mac47.Stage2.word_mul_left, Mac47.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 2) 0 hr]
    rw [if_pos rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (fk 2) (fk 2) L = H_sub; try ring
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hsp_0_0.2, hsp_0_1.1]
    try simp only [Mac47.Stage2.word_mul_left, Mac47.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 2) 1 hr]
    rw [if_neg (by decide : (1 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 2) L 1 0 r]
    generalize hsub (fk 2) (fk 2) L = H_sub; try ring
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hsp_0_1.2, hsp_0_2.1, hsp_1_1.1]
    try simp only [Mac47.Stage2.word_mul_left, Mac47.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 2) 2 hr]
    rw [if_neg (by decide : (2 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 2) L 2 0 r, hsub_sym (fk 2) L 1 0 (L + r)]
    generalize hsub (fk 2) (fk 2) L = H_sub; try ring
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hsp_0_2.2, hsp_1_1.2, hlo_0_3, hlo_1_2]
    try simp only [Mac47.Stage2.word_mul_left, Mac47.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 2) 3 hr]
    rw [if_neg (by decide : (3 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 2) L 2 1 r, hsub_sym (fk 2) L 3 0 r, hsub_sym (fk 2) L 2 0 (L + r)]
    generalize hsub (fk 2) (fk 2) L = H_sub; try ring

theorem f4_w0_v : Chunk24 L (fk 4) 0 f4_w0.val.1 ∧ Chunk24 L (fk 4) 1 f4_w0.val.2.1 ∧ Chunk24 L (fk 4) 2 f4_w0.val.2.2.1 ∧ Chunk24 L (fk 4) 3 f4_w0.val.2.2.2 := by
  have h := computeF4W0_sound f2_0_v f2_1_v f2_2_v f2_3_v (fun k hk => fk4_lt24_7 k (by omega))
  rwa [← dropSeq2 f4_w0.property] at h
theorem f4_0_v : Chunk24 L (fk 4) 0 f4_0 := f4_w0_v.1
theorem f4_1_v : Chunk24 L (fk 4) 1 f4_1 := f4_w0_v.2.1
theorem f4_2_v : Chunk24 L (fk 4) 2 f4_2 := f4_w0_v.2.2.1
theorem f4_3_v : Chunk24 L (fk 4) 3 f4_3 := f4_w0_v.2.2.2

theorem f4_0_ppq : chunkProfileValid L 158 (fk 4) 0 f4_0_ps ∧ f4_0_pq.1 = ∑ r ∈ range L, fk 4 (L * 0 + r) ∧ f4_0_pq.2 = ∑ r ∈ range L, r * fk 4 (L * 0 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f4_0_v f4_0_box.down
theorem f4_1_ppq : chunkProfileValid L 158 (fk 4) 1 f4_1_ps ∧ f4_1_pq.1 = ∑ r ∈ range L, fk 4 (L * 1 + r) ∧ f4_1_pq.2 = ∑ r ∈ range L, r * fk 4 (L * 1 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f4_1_v f4_1_box.down
theorem f4_2_ppq : chunkProfileValid L 158 (fk 4) 2 f4_2_ps ∧ f4_2_pq.1 = ∑ r ∈ range L, fk 4 (L * 2 + r) ∧ f4_2_pq.2 = ∑ r ∈ range L, r * fk 4 (L * 2 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f4_2_v f4_2_box.down
theorem f4_3_ppq : chunkProfileValid L 158 (fk 4) 3 f4_3_ps ∧ f4_3_pq.1 = ∑ r ∈ range L, fk 4 (L * 3 + r) ∧ f4_3_pq.2 = ∑ r ∈ range L, r * fk 4 (L * 3 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f4_3_v f4_3_box.down

end Mac47.Exec2
end
