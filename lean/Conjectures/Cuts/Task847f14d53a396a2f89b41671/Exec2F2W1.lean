import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F2W0

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

def computeF2W1 (w0 w1 w2 w3 w4 w5 w6 w7 : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let p0_3_hi := mulHighN L w0 w3
  let p1_2_hi := mulHighN L w1 w2
  let car_3 := 2 * p0_3_hi + 2 * p1_2_hi
  let m0_4 := mulSplitN L w0 w4
  let m1_3 := mulSplitN L w1 w3
  let m2_2 := mulSplitN L w2 w2
  let out_4 := 2 * m0_4.1 + 2 * m1_3.1 + m2_2.1 + car_3
  let car_4 := 2 * m0_4.2 + 2 * m1_3.2 + m2_2.2
  let m0_5 := mulSplitN L w0 w5
  let m1_4 := mulSplitN L w1 w4
  let m2_3 := mulSplitN L w2 w3
  let out_5 := 2 * m0_5.1 + 2 * m1_4.1 + 2 * m2_3.1 + car_4
  let car_5 := 2 * m0_5.2 + 2 * m1_4.2 + 2 * m2_3.2
  let m0_6 := mulSplitN L w0 w6
  let m1_5 := mulSplitN L w1 w5
  let m2_4 := mulSplitN L w2 w4
  let m3_3 := mulSplitN L w3 w3
  let out_6 := 2 * m0_6.1 + 2 * m1_5.1 + 2 * m2_4.1 + m3_3.1 + car_5
  let car_6 := 2 * m0_6.2 + 2 * m1_5.2 + 2 * m2_4.2 + m3_3.2
  let m0_7_lo := mulLowN L w0 w7
  let m1_6_lo := mulLowN L w1 w6
  let m2_5_lo := mulLowN L w2 w5
  let m3_4_lo := mulLowN L w3 w4
  let out_7 := 2 * m0_7_lo + 2 * m1_6_lo + 2 * m2_5_lo + 2 * m3_4_lo + car_6
  (out_4, out_5, out_6, out_7)

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f2_w1 : {v : ℕ × ℕ × ℕ × ℕ // v = seqVal2 f2_w0.val (computeF2W1 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
def f2_4 : ℕ := f2_w1.val.1
def f2_5 : ℕ := f2_w1.val.2.1
def f2_6 : ℕ := f2_w1.val.2.2.1
def f2_7 : ℕ := f2_w1.val.2.2.2
def f2_4_ps : List (ℕ × ℕ) := [(6831, 6), (6881, 6), (7002, 6), (7066, 6), (7192, 6), (7252, 6), (7328, 6), (7518, 6), (7546, 6), (7641, 6), (7821, 6), (7760, 6), (7903, 6), (8140, 6), (8055, 6), (8301, 6), (8364, 6), (8517, 6), (8517, 6), (8675, 6), (8760, 6), (8913, 6), (9001, 6), (9124, 6), (9289, 6), (9344, 6), (9449, 6), (9607, 6), (9628, 6), (9841, 6), (9982, 6), (10018, 6), (10272, 6), (10363, 6), (10464, 6), (10570, 6), (10762, 6), (10918, 6), (10953, 6), (11245, 6), (11343, 6), (11399, 6), (11628, 6), (11786, 6), (11812, 6), (11955, 6), (12198, 6), (12381, 6), (12415, 6), (12720, 6), (12803, 6), (12875, 6), (13225, 6), (13332, 6), (13415, 6), (13687, 6), (13794, 6), (13907, 6), (14104, 6), (14277, 6), (14481, 6), (14757, 6), (14895, 6), (15004, 6), (15237, 6), (15465, 6), (15735, 6), (15778, 6), (16036, 6), (16294, 6), (16344, 6), (16695, 6), (16818, 6), (17123, 6), (17231, 6), (17470, 6), (17890, 6), (17770, 6), (18178, 6), (18441, 6), (18592, 6), (18772, 6), (19242, 6), (19315, 6), (19555, 6), (19700, 6), (20192, 6), (20287, 6), (20597, 6), (20867, 7), (21095, 6), (21551, 6), (21567, 6), (21900, 6), (22205, 6), (22351, 6), (22694, 6), (22935, 6), (23332, 6), (23573, 6), (23857, 6), (24077, 10), (24637, 6), (24808, 6), (25028, 10), (25420, 10), (25823, 6), (26007, 6), (26412, 10), (26730, 6), (26888, 8), (27471, 10), (27736, 7), (27964, 8), (28393, 6), (28999, 6), (29106, 8), (29441, 6), (29955, 12), (30205, 6), (30521, 10), (31137, 10), (31371, 6), (31650, 8), (32319, 8), (32431, 8), (32931, 10), (33612, 10), (33827, 14), (34212, 14), (34679, 10), (35031, 10), (35555, 12), (35994, 10), (36398, 10), (36934, 10), (37380, 10), (37699, 10), (38183, 8), (38894, 10), (39047, 12), (39721, 12), (40338, 10), (40638, 8), (41331, 12), (41642, 10), (42226, 14), (42728, 14), (43377, 14), (43871, 10), (44316, 12), (45098, 10), (45338, 10), (46057, 12), (46661, 12), (47363, 12), (47703, 14), (48481, 12)]
def f2_4_pq : ℕ × ℕ := (3371484, 45683713403488)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def f2_4_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 (seqVal2 f2_w1.val f2_4) f2_4_ps = (true, f2_4_pq)) := ⟨by decide +kernel⟩
def f2_5_ps : List (ℕ × ℕ) := [(49118, 14), (49606, 14), (50173, 14), (50857, 12), (51512, 14), (52218, 14), (52865, 10), (53286, 14), (54044, 14), (54772, 14), (55489, 12), (56143, 12), (56770, 14), (57603, 12), (58339, 12), (59018, 14), (59773, 14), (60358, 14), (61121, 14), (61940, 14), (62750, 18), (63498, 14), (64458, 14), (65004, 14), (65704, 14), (66854, 16), (67674, 14), (68240, 14), (69337, 14), (70204, 14), (70903, 14), (71654, 14), (72632, 14), (73653, 14), (74576, 14), (75352, 14), (76519, 14), (77276, 14), (78395, 14), (79426, 14), (80174, 14), (81291, 14), (82477, 14), (83422, 16), (84098, 14), (85414, 14), (86379, 16), (87510, 14), (88531, 14), (89745, 14), (90677, 18), (92042, 14), (92917, 14), (94219, 18), (95400, 16), (96325, 16), (97787, 14), (98894, 14), (100175, 14), (101479, 14), (102659, 16), (103799, 14), (105276, 14), (106670, 16), (107843, 14), (109150, 14), (110484, 14), (111573, 16), (113393, 14), (114601, 14), (116122, 16), (117443, 16), (119187, 16), (120265, 16), (122010, 16), (123403, 18), (124758, 16), (126593, 16), (128064, 16), (129682, 20), (131318, 18), (132849, 18), (134473, 20), (136473, 16), (137754, 16), (139622, 16), (141107, 18), (142952, 18), (144728, 16), (146598, 18), (148340, 18), (150363, 16), (152082, 20), (153684, 16), (155930, 18), (157982, 16), (159565, 16), (161651, 20), (163487, 18), (165947, 20), (167669, 18), (169749, 16), (171788, 18), (173736, 16), (176391, 18), (178267, 18), (180606, 18), (182771, 18), (184898, 20), (187216, 18), (189698, 18), (191812, 18), (194498, 20), (196719, 20), (198971, 18), (201473, 20), (204118, 20), (206724, 18), (208709, 20), (211891, 20), (214328, 18), (217085, 18), (219610, 20), (222183, 20), (224730, 20), (228212, 20), (230433, 18), (233415, 20), (236445, 22), (239127, 20), (242134, 20), (245389, 22), (248241, 20), (251264, 22), (254073, 20), (257437, 22), (260359, 20), (264079, 22), (266809, 22), (270582, 20), (273496, 20), (276988, 24), (280396, 20), (283901, 22), (287323, 20), (290471, 24), (294719, 24), (298212, 22), (301565, 20), (305685, 22), (309227, 24), (313091, 24), (317038, 24), (320525, 20), (325039, 22), (328627, 22), (332415, 22), (337079, 22)]
def f2_5_pq : ℕ × ℕ := (23677386, 319816681470778)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def f2_5_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 (seqVal2 f2_w1.val f2_5) f2_5_ps = (true, f2_5_pq)) := ⟨by decide +kernel⟩
def f2_6_ps : List (ℕ × ℕ) := [(340772, 24), (345044, 24), (349402, 22), (353759, 26), (357992, 22), (362443, 28), (367101, 24), (371182, 26), (376302, 22), (380417, 22), (385096, 24), (389884, 22), (394696, 22), (399572, 24), (404513, 22), (409514, 24), (414538, 30), (419470, 24), (424768, 26), (430072, 24), (435194, 26), (440358, 26), (445888, 24), (451379, 26), (456977, 26), (462351, 28), (468089, 24), (474041, 32), (479551, 26), (485814, 24), (491629, 28), (497686, 24), (503910, 28), (509952, 30), (516160, 28), (522248, 26), (528899, 26), (535514, 28), (541533, 24), (548874, 28), (555224, 26), (562221, 24), (569359, 28), (575442, 30), (583079, 28), (590541, 36), (597196, 28), (604595, 32), (612533, 30), (619412, 28), (626985, 28), (634836, 34), (642693, 30), (650254, 30), (658601, 32), (666572, 30), (674718, 32), (682879, 32), (691323, 32), (699762, 30), (708159, 30), (717222, 32), (725784, 30), (734983, 36), (743110, 34), (752768, 32), (761954, 32), (771530, 36), (780196, 32), (790682, 30), (799557, 34), (809679, 30), (819869, 34), (829502, 32), (839490, 32), (850386, 36), (860406, 34), (870633, 34), (881832, 32), (892248, 32), (903302, 34), (914469, 36), (925704, 34), (936796, 34), (948144, 36), (960225, 36), (971354, 36), (983898, 38), (995316, 34), (1007701, 34), (1019389, 36), (1032402, 38), (1045218, 38), (1057694, 38), (1070762, 36), (1083652, 36), (1096906, 38), (1110668, 40), (1123681, 38), (1137590, 38), (1151668, 40), (1165588, 38), (1180407, 44), (1193873, 40), (1208674, 40), (1224069, 38), (1238205, 40), (1253463, 40), (1269048, 38), (1284379, 44), (1300313, 38), (1315714, 46), (1332187, 40), (1348260, 38), (1365323, 44), (1380938, 40), (1397938, 40), (1415574, 42), (1432403, 44), (1449618, 44), (1467805, 42), (1485651, 44), (1503742, 46), (1522145, 46), (1540822, 52), (1559456, 44), (1578499, 42), (1597736, 46), (1616888, 46), (1637078, 44), (1656801, 46), (1676874, 46), (1697217, 48), (1717500, 44), (1739685, 54), (1760161, 50), (1781577, 48), (1803536, 50), (1825332, 48), (1847625, 46), (1869889, 48), (1893333, 54), (1915564, 50), (1939022, 54), (1963126, 48), (1986840, 50), (2010439, 50), (2035766, 46), (2060492, 50), (2084763, 54), (2111382, 54), (2136356, 52), (2161992, 64), (2189160, 52), (2215301, 54), (2242357, 52), (2269676, 54), (2297650, 54)]
def f2_6_pq : ℕ × ℕ := (162542550, 2190924840786082)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def f2_6_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 (seqVal2 f2_4_box f2_6) f2_6_ps = (true, f2_6_pq)) := ⟨by decide +kernel⟩
def f2_7_ps : List (ℕ × ℕ) := [(2325307, 54), (2353874, 54), (2381879, 56), (2410850, 60), (2440387, 58), (2470552, 56), (2500157, 60), (2530972, 62), (2561211, 58), (2592832, 64), (2623794, 64), (2656226, 58), (2688680, 62), (2721082, 64), (2754586, 66), (2787338, 66), (2821830, 64), (2855193, 64), (2890817, 62), (2926299, 60), (2961100, 64), (2997122, 72), (3033980, 62), (3070913, 62), (3107276, 62), (3145976, 64), (3183581, 66), (3222563, 72), (3261786, 66), (3301872, 64), (3340969, 68), (3382364, 70), (3423269, 68), (3464219, 72), (3507679, 74), (3550250, 74), (3591909, 70), (3636644, 72), (3680814, 74), (3724680, 76), (3770840, 80), (3816142, 74), (3862648, 70), (3909255, 72), (3956795, 72), (4005048, 78), (4053235, 74), (4103166, 82), (4153091, 78), (4203028, 76), (4254149, 74), (4305802, 80), (4358067, 80), (4410609, 78), (4464136, 78), (4518618, 82), (4573621, 80), (4628806, 100), (4685547, 84), (4741748, 84), (4798681, 80), (4858561, 94), (4916450, 86), (4975905, 86), (5037567, 90), (5096960, 86), (5159221, 86), (5222653, 104), (5285495, 88), (5349001, 90), (5415118, 94), (5479937, 90), (5546426, 96), (5613929, 100), (5682321, 102), (5750287, 90), (5820639, 94), (5890436, 104), (5963230, 94), (6034649, 100), (6108707, 100), (6181244, 98), (6256876, 108), (6333025, 98), (6409031, 102), (6487618, 106), (6565879, 108), (6644359, 102), (6726874, 104), (6806523, 114), (6890007, 114), (6974199, 108), (7057520, 108), (7142767, 114), (7230151, 110), (7316992, 108), (7405402, 114), (7496410, 114), (7586275, 120), (7677664, 120), (7772023, 112), (7864789, 116), (7960416, 118), (8057588, 120), (8155599, 126), (8253080, 124), (8353524, 128), (8454489, 128), (8556188, 122), (8659977, 134), (8765770, 130), (8869953, 128), (8978823, 132), (9087736, 132), (9197348, 130), (9308681, 134), (9421848, 134), (9534525, 134), (9651485, 140), (9766665, 140), (9886290, 140), (10004640, 144), (10126273, 136), (10248454, 150), (10373068, 150), (10498074, 140), (10625224, 142), (10754233, 148), (10883504, 152), (11015286, 148), (11148871, 156), (11283767, 162), (11419062, 156), (11559482, 162), (11697032, 156), (11838651, 158), (11982073, 158), (12127794, 160), (12273040, 166), (12422380, 170), (12572446, 174), (12724304, 164), (12877498, 172), (13034294, 174), (13191953, 170), (13350086, 186), (13512474, 174), (13675594, 176), (13839870, 176), (14008559, 182), (14176946, 180), (14348296, 182), (14521334, 192), (14698205, 194), (14873754, 190), (15055117, 184), (15236564, 190), (15420903, 190)]
def f2_7_pq : ℕ × ℕ := (1096808074, 14758915487423438)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def f2_7_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 (seqVal2 f2_4_box f2_7) f2_7_ps = (true, f2_7_pq)) := ⟨by decide +kernel⟩

-- ==================== Theorems ====================
theorem computeF2W1_sound {w0 w1 w2 w3 w4 w5 w6 w7 : ℕ}
    (hw0 : Chunk24 L (fk 1) 0 w0)
    (hw1 : Chunk24 L (fk 1) 1 w1)
    (hw2 : Chunk24 L (fk 1) 2 w2)
    (hw3 : Chunk24 L (fk 1) 3 w3)
    (hw4 : Chunk24 L (fk 1) 4 w4)
    (hw5 : Chunk24 L (fk 1) 5 w5)
    (hw6 : Chunk24 L (fk 1) 6 w6)
    (hw7 : Chunk24 L (fk 1) 7 w7)
    (hbd : ∀ k < 8 * L, (fk 2) k < 2 ^ 24) :
    let r := computeF2W1 w0 w1 w2 w3 w4 w5 w6 w7
    Chunk24 L (fk 2) 4 r.1 ∧ Chunk24 L (fk 2) 5 r.2.1 ∧ Chunk24 L (fk 2) 6 r.2.2.1 ∧ Chunk24 L (fk 2) 7 r.2.2.2 := by
  dsimp only; generalize hreq : computeF2W1 w0 w1 w2 w3 w4 w5 w6 w7 = res; unfold computeF2W1 at hreq; dsimp only at hreq; rw [← hreq]; try dsimp only
  have hconv_eq : ∀ k, (fk 2) k = M847f.Const.conv (fk 1) (fk 1) k := fun k => by rw [show (2 : ℕ) = 1 + 1 from rfl, fk_add]
  have hbd_sub : ∀ a b, a + b ≤ 7 → ∀ k < 2 * L, a + b < 7 ∨ k < L → hsub (fk 1) (fk 1) L a b k < 2 ^ 24 := by
    intro a b hab k hk hlim
    have hlt : L * (a + b) + k < 8 * L := by
      rw [Nat.mul_comm L (a + b)]
      rcases hlim with hlt1 | hlt2
      · have h1 : (a + b + 2) * L ≤ (8) * L := Nat.mul_le_mul_right L (by omega)
        rw [Nat.add_mul] at h1; omega
      · have h1 : (a + b + 1) * L ≤ (8) * L := Nat.mul_le_mul_right L (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact lt_of_le_of_lt (hsub_le_conv L a b k (fk 1) (fk 1)) (by rw [← hconv_eq]; exact hbd _ hlt)
  have hhi_0_3 := mulHighN_spec_sub hw0.1 hw3.1 (fun k hk => hbd_sub 0 3 (by omega) k hk (Or.inl (by omega)))
  have hhi_1_2 := mulHighN_spec_sub hw1.1 hw2.1 (fun k hk => hbd_sub 1 2 (by omega) k hk (Or.inl (by omega)))
  have hsp_0_4 := mulSplitN_spec_sub hw0.1 hw4.1 (fun k hk => hbd_sub 0 4 (by omega) k hk (Or.inl (by omega)))
  have hsp_1_3 := mulSplitN_spec_sub hw1.1 hw3.1 (fun k hk => hbd_sub 1 3 (by omega) k hk (Or.inl (by omega)))
  have hsp_2_2 := mulSplitN_spec_sub hw2.1 hw2.1 (fun k hk => hbd_sub 2 2 (by omega) k hk (Or.inl (by omega)))
  have hsp_0_5 := mulSplitN_spec_sub hw0.1 hw5.1 (fun k hk => hbd_sub 0 5 (by omega) k hk (Or.inl (by omega)))
  have hsp_1_4 := mulSplitN_spec_sub hw1.1 hw4.1 (fun k hk => hbd_sub 1 4 (by omega) k hk (Or.inl (by omega)))
  have hsp_2_3 := mulSplitN_spec_sub hw2.1 hw3.1 (fun k hk => hbd_sub 2 3 (by omega) k hk (Or.inl (by omega)))
  have hsp_0_6 := mulSplitN_spec_sub hw0.1 hw6.1 (fun k hk => hbd_sub 0 6 (by omega) k hk (Or.inl (by omega)))
  have hsp_1_5 := mulSplitN_spec_sub hw1.1 hw5.1 (fun k hk => hbd_sub 1 5 (by omega) k hk (Or.inl (by omega)))
  have hsp_2_4 := mulSplitN_spec_sub hw2.1 hw4.1 (fun k hk => hbd_sub 2 4 (by omega) k hk (Or.inl (by omega)))
  have hsp_3_3 := mulSplitN_spec_sub hw3.1 hw3.1 (fun k hk => hbd_sub 3 3 (by omega) k hk (Or.inl (by omega)))
  have hlo_0_7 := mulLowN_spec_sub hw0.1 hw7.1 (fun k hk => hbd_sub 0 7 (by omega) k (by omega) (Or.inr hk))
  have hlo_1_6 := mulLowN_spec_sub hw1.1 hw6.1 (fun k hk => hbd_sub 1 6 (by omega) k (by omega) (Or.inr hk))
  have hlo_2_5 := mulLowN_spec_sub hw2.1 hw5.1 (fun k hk => hbd_sub 2 5 (by omega) k (by omega) (Or.inr hk))
  have hlo_3_4 := mulLowN_spec_sub hw3.1 hw4.1 (fun k hk => hbd_sub 3 4 (by omega) k (by omega) (Or.inr hk))
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hhi_0_3, hhi_1_2, hsp_0_4.1, hsp_1_3.1, hsp_2_2.1]
    try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 4 hr]
    rw [if_neg (by decide : (4 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 1) L 3 1 r, hsub_sym (fk 1) L 4 0 r, hsub_sym (fk 1) L 2 1 (L + r), hsub_sym (fk 1) L 3 0 (L + r)]
    generalize hsub (fk 1) (fk 1) L = H_sub; try ring
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hsp_0_4.2, hsp_1_3.2, hsp_2_2.2, hsp_0_5.1, hsp_1_4.1, hsp_2_3.1]
    try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 5 hr]
    rw [if_neg (by decide : (5 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 1) L 3 2 r, hsub_sym (fk 1) L 4 1 r, hsub_sym (fk 1) L 5 0 r, hsub_sym (fk 1) L 3 1 (L + r), hsub_sym (fk 1) L 4 0 (L + r)]
    generalize hsub (fk 1) (fk 1) L = H_sub; try ring
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hsp_0_5.2, hsp_1_4.2, hsp_2_3.2, hsp_0_6.1, hsp_1_5.1, hsp_2_4.1, hsp_3_3.1]
    try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 6 hr]
    rw [if_neg (by decide : (6 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 1) L 4 2 r, hsub_sym (fk 1) L 5 1 r, hsub_sym (fk 1) L 6 0 r, hsub_sym (fk 1) L 3 2 (L + r), hsub_sym (fk 1) L 4 1 (L + r), hsub_sym (fk 1) L 5 0 (L + r)]
    generalize hsub (fk 1) (fk 1) L = H_sub; try ring
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hsp_0_6.2, hsp_1_5.2, hsp_2_4.2, hsp_3_3.2, hlo_0_7, hlo_1_6, hlo_2_5, hlo_3_4]
    try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 7 hr]
    rw [if_neg (by decide : (7 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 1) L 4 3 r, hsub_sym (fk 1) L 5 2 r, hsub_sym (fk 1) L 6 1 r, hsub_sym (fk 1) L 7 0 r, hsub_sym (fk 1) L 4 2 (L + r), hsub_sym (fk 1) L 5 1 (L + r), hsub_sym (fk 1) L 6 0 (L + r)]
    generalize hsub (fk 1) (fk 1) L = H_sub; try ring

theorem f2_w1_v : Chunk24 L (fk 2) 4 f2_w1.val.1 ∧ Chunk24 L (fk 2) 5 f2_w1.val.2.1 ∧ Chunk24 L (fk 2) 6 f2_w1.val.2.2.1 ∧ Chunk24 L (fk 2) 7 f2_w1.val.2.2.2 := by
  have h := computeF2W1_sound h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 (fun k hk => fk2_lt24_13 k (by omega))
  rwa [← (dropSeq2 f2_w1.property)] at h
theorem f2_4_v : Chunk24 L (fk 2) 4 f2_4 := f2_w1_v.1
theorem f2_5_v : Chunk24 L (fk 2) 5 f2_5 := f2_w1_v.2.1
theorem f2_6_v : Chunk24 L (fk 2) 6 f2_6 := f2_w1_v.2.2.1
theorem f2_7_v : Chunk24 L (fk 2) 7 f2_7 := f2_w1_v.2.2.2
theorem f2_4_ppq : chunkProfileValid L 158 (fk 2) 4 f2_4_ps ∧ f2_4_pq.1 = ∑ r ∈ range L, fk 2 (L * 4 + r) ∧ f2_4_pq.2 = ∑ r ∈ range L, r * fk 2 (L * 4 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f2_4_v f2_4_box.down
theorem f2_5_ppq : chunkProfileValid L 158 (fk 2) 5 f2_5_ps ∧ f2_5_pq.1 = ∑ r ∈ range L, fk 2 (L * 5 + r) ∧ f2_5_pq.2 = ∑ r ∈ range L, r * fk 2 (L * 5 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f2_5_v f2_5_box.down
theorem f2_6_ppq : chunkProfileValid L 158 (fk 2) 6 f2_6_ps ∧ f2_6_pq.1 = ∑ r ∈ range L, fk 2 (L * 6 + r) ∧ f2_6_pq.2 = ∑ r ∈ range L, r * fk 2 (L * 6 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f2_6_v f2_6_box.down
theorem f2_7_ppq : chunkProfileValid L 158 (fk 2) 7 f2_7_ps ∧ f2_7_pq.1 = ∑ r ∈ range L, fk 2 (L * 7 + r) ∧ f2_7_pq.2 = ∑ r ∈ range L, r * fk 2 (L * 7 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f2_7_v f2_7_box.down


end M847f.Exec2
end
