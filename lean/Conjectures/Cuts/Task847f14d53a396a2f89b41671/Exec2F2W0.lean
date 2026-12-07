import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2A

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

-- ---------- F2 = F1 * F1 ----------
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def ok_cb_f2_24 : PLift (M847f.StreamProfile.checkBands (2 ^ 24) 257 (coarsen8 psF1) (coarsen8 psF1) = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def ok_cb_f2_p13 : PLift ((M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 p1_2_ps) (coarsen8 p1_10_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 p1_3_ps) (coarsen8 p1_9_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 p1_4_ps) (coarsen8 p1_8_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 p1_5_ps) (coarsen8 p1_7_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 p1_6_ps) (coarsen8 p1_6_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 p1_3_ps) (coarsen8 p1_10_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 p1_4_ps) (coarsen8 p1_9_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 p1_5_ps) (coarsen8 p1_8_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 p1_6_ps) (coarsen8 p1_7_ps)) = true) := ⟨by decide +kernel⟩

def computeF2W0 (w0 w1 w2 w3 : ℕ) : ℕ × ℕ × ℕ × ℕ :=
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
noncomputable def f2_w0 : {v : ℕ × ℕ × ℕ × ℕ // v = computeF2W0 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
def f2_0 : ℕ := f2_w0.val.1
def f2_1 : ℕ := f2_w0.val.2.1
def f2_2 : ℕ := f2_w0.val.2.2.1
def f2_3 : ℕ := f2_w0.val.2.2.2
def f2_0_ps : List (ℕ × ℕ) := [(1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (2, 2), (0, 0), (2, 2), (0, 0), (0, 0), (1, 1), (2, 2), (0, 0), (2, 2), (0, 0), (2, 2), (0, 0), (0, 0), (2, 2), (0, 0), (4, 2), (0, 0), (0, 0), (4, 2), (2, 2), (0, 0), (3, 2), (0, 0), (0, 0), (0, 0), (2, 2), (4, 2), (0, 0), (2, 2), (4, 2), (0, 0), (1, 1), (2, 2), (2, 2), (2, 2), (2, 2), (3, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (2, 2), (4, 2), (2, 2), (2, 2), (6, 2), (2, 2), (4, 2), (2, 2), (1, 1), (6, 2), (0, 0), (2, 2), (6, 2), (2, 2), (4, 2), (2, 2), (2, 2), (7, 2), (2, 2), (2, 2), (2, 2), (4, 2), (6, 2), (6, 2), (0, 0), (6, 2), (2, 2), (6, 2), (4, 2), (3, 2), (8, 2), (6, 2), (2, 2), (4, 2), (4, 2), (4, 2), (6, 2), (6, 2), (0, 0), (6, 2), (6, 2), (6, 2), (6, 2), (8, 2), (6, 2), (3, 2), (8, 2), (4, 2), (4, 2), (4, 2), (10, 2), (8, 2), (7, 2), (4, 2), (4, 2), (15, 2), (4, 2), (4, 2), (12, 2), (8, 2), (8, 2), (6, 2), (7, 2), (8, 2), (10, 2), (9, 2), (10, 2), (8, 2), (6, 2), (12, 2), (4, 2), (8, 2), (13, 2), (2, 2), (8, 2), (14, 2), (6, 2), (16, 2), (6, 2), (8, 2), (16, 2), (14, 2), (16, 2), (8, 2), (8, 2), (12, 2), (12, 2), (14, 2), (10, 2), (10, 2), (8, 2), (14, 2), (13, 2), (16, 2), (12, 2), (18, 2)]
def f2_0_pq : ℕ × ℕ := (712, 10773002754)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def f2_0_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 (seqVal2 f2_w0.val f2_0) f2_0_ps = (true, f2_0_pq)) := ⟨by decide +kernel⟩
def f2_1_ps : List (ℕ × ℕ) := [(16, 2), (10, 2), (15, 2), (10, 2), (18, 2), (14, 2), (8, 2), (14, 2), (16, 2), (14, 2), (23, 2), (20, 2), (17, 2), (14, 2), (16, 2), (18, 2), (14, 2), (14, 2), (24, 2), (18, 2), (12, 2), (26, 2), (14, 2), (20, 2), (8, 2), (27, 2), (22, 2), (17, 2), (22, 2), (24, 2), (18, 2), (16, 2), (18, 2), (24, 2), (31, 2), (28, 2), (16, 2), (26, 2), (22, 2), (30, 2), (22, 2), (21, 2), (24, 2), (38, 2), (24, 2), (19, 2), (28, 2), (18, 2), (38, 2), (22, 2), (28, 2), (35, 2), (26, 2), (32, 2), (28, 2), (32, 2), (28, 2), (37, 2), (24, 2), (29, 2), (32, 2), (26, 2), (32, 2), (42, 2), (32, 2), (38, 2), (30, 2), (44, 2), (38, 2), (35, 2), (37, 2), (32, 2), (42, 2), (50, 2), (29, 2), (40, 2), (37, 2), (48, 2), (48, 2), (32, 2), (46, 2), (42, 2), (32, 2), (44, 2), (54, 2), (48, 2), (45, 2), (48, 2), (54, 2), (42, 2), (52, 2), (52, 2), (48, 2), (54, 2), (48, 2), (52, 2), (51, 2), (54, 2), (66, 2), (39, 2), (62, 2), (55, 2), (54, 2), (64, 2), (55, 2), (62, 2), (58, 2), (60, 2), (51, 2), (66, 2), (65, 2), (62, 2), (62, 2), (78, 2), (68, 2), (68, 2), (68, 2), (79, 2), (64, 2), (82, 2), (78, 2), (73, 2), (74, 2), (66, 2), (80, 2), (83, 2), (84, 2), (76, 2), (70, 2), (81, 2), (94, 2), (71, 2), (86, 2), (92, 2), (87, 2), (82, 2), (98, 2), (93, 2), (91, 2), (80, 2), (92, 2), (92, 2), (108, 2), (98, 2), (99, 2), (108, 2), (98, 2), (118, 2), (92, 2), (110, 2), (116, 2), (98, 2), (110, 2), (109, 2), (104, 2), (123, 2), (119, 2), (112, 2)]
def f2_1_pq : ℕ × ℕ := (7830, 108055631198)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def f2_1_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 (seqVal2 f2_w0.val f2_1) f2_1_ps = (true, f2_1_pq)) := ⟨by decide +kernel⟩
def f2_2_ps : List (ℕ × ℕ) := [(119, 2), (116, 2), (116, 2), (126, 2), (130, 2), (140, 2), (126, 2), (132, 2), (135, 2), (134, 2), (132, 2), (131, 2), (150, 2), (132, 2), (142, 2), (158, 2), (139, 2), (145, 2), (144, 2), (149, 2), (156, 2), (166, 2), (139, 2), (162, 2), (160, 2), (156, 2), (177, 2), (148, 2), (174, 2), (173, 2), (178, 2), (178, 2), (195, 2), (170, 2), (185, 2), (174, 2), (190, 2), (177, 2), (202, 2), (196, 2), (189, 2), (216, 2), (193, 2), (212, 2), (226, 2), (203, 4), (234, 2), (212, 2), (202, 4), (224, 2), (221, 2), (227, 2), (236, 2), (220, 2), (226, 4), (223, 2), (249, 4), (254, 4), (237, 2), (266, 2), (253, 2), (262, 4), (265, 2), (284, 4), (252, 2), (259, 6), (268, 2), (288, 2), (304, 6), (281, 4), (282, 4), (292, 2), (298, 2), (297, 6), (302, 2), (308, 4), (347, 6), (304, 4), (321, 4), (316, 2), (324, 4), (329, 4), (333, 4), (362, 6), (343, 6), (376, 4), (354, 4), (334, 4), (363, 2), (375, 4), (382, 6), (378, 6), (368, 6), (424, 6), (392, 6), (411, 4), (410, 6), (419, 6), (408, 4), (418, 4), (445, 4), (422, 4), (417, 6), (438, 6), (430, 4), (460, 6), (447, 6), (480, 6), (482, 4), (465, 6), (500, 6), (477, 6), (500, 4), (539, 6), (501, 6), (523, 6), (554, 4), (499, 4), (551, 6), (541, 6), (568, 6), (522, 6), (593, 6), (586, 6), (604, 6), (595, 6), (585, 6), (621, 6), (615, 6), (586, 6), (618, 6), (640, 4), (638, 6), (670, 6), (665, 6), (713, 6), (661, 6), (688, 6), (667, 6), (694, 4), (754, 6), (727, 6), (694, 6), (773, 6), (766, 6), (723, 4), (784, 6), (775, 6), (810, 6), (821, 6), (839, 6), (823, 6), (820, 6), (883, 6), (829, 6), (867, 6), (876, 6), (889, 6)]
def f2_2_pq : ℕ × ℕ := (60561, 826341663296)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def f2_2_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 (seqVal2 f2_0_box f2_2) f2_2_ps = (true, f2_2_pq)) := ⟨by decide +kernel⟩
def f2_3_ps : List (ℕ × ℕ) := [(921, 6), (894, 6), (920, 6), (915, 6), (986, 6), (978, 6), (1023, 6), (968, 6), (1015, 6), (1005, 6), (1038, 6), (1034, 6), (1056, 6), (1052, 6), (1092, 6), (1079, 6), (1148, 6), (1088, 6), (1148, 6), (1175, 6), (1205, 6), (1184, 6), (1161, 6), (1217, 6), (1236, 6), (1228, 6), (1276, 6), (1288, 6), (1285, 6), (1283, 6), (1352, 6), (1359, 6), (1392, 6), (1341, 6), (1405, 6), (1467, 6), (1423, 6), (1447, 6), (1486, 6), (1476, 6), (1520, 6), (1564, 6), (1565, 6), (1541, 6), (1661, 6), (1625, 6), (1592, 6), (1665, 6), (1703, 6), (1680, 6), (1780, 6), (1742, 6), (1727, 6), (1822, 6), (1802, 6), (1792, 6), (1896, 6), (1867, 6), (1930, 6), (1878, 6), (1963, 6), (1944, 6), (2085, 6), (2019, 6), (2081, 6), (2083, 6), (2121, 6), (2123, 6), (2154, 6), (2222, 6), (2216, 6), (2296, 6), (2265, 6), (2318, 6), (2363, 6), (2347, 6), (2443, 6), (2409, 6), (2475, 6), (2474, 6), (2538, 6), (2547, 6), (2578, 6), (2683, 6), (2654, 6), (2723, 6), (2737, 6), (2780, 6), (2814, 6), (2822, 6), (2885, 6), (2928, 6), (2938, 6), (2974, 6), (3064, 6), (3000, 6), (3221, 6), (3072, 6), (3204, 6), (3244, 6), (3267, 6), (3241, 6), (3369, 6), (3409, 6), (3398, 6), (3483, 6), (3577, 6), (3548, 6), (3533, 6), (3733, 6), (3739, 6), (3741, 6), (3828, 6), (3877, 6), (3891, 6), (3948, 6), (4034, 6), (4068, 6), (4058, 6), (4165, 6), (4285, 6), (4297, 6), (4289, 6), (4405, 6), (4438, 6), (4511, 6), (4575, 6), (4584, 6), (4658, 6), (4730, 6), (4829, 6), (4776, 6), (4905, 6), (5013, 6), (5016, 6), (5131, 6), (5213, 6), (5106, 6), (5288, 6), (5461, 6), (5392, 6), (5551, 6), (5564, 6), (5661, 6), (5756, 6), (5715, 6), (5903, 6), (5927, 6), (6002, 6), (6019, 6), (6163, 6), (6289, 6), (6309, 6), (6439, 6), (6481, 6), (6518, 6), (6764, 6), (6800, 6)]
def f2_3_pq : ℕ × ℕ := (461875, 6292014700474)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def f2_3_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 (seqVal2 f2_0_box f2_3) f2_3_ps = (true, f2_3_pq)) := ⟨by decide +kernel⟩

-- ==================== Theorems ====================
theorem fk2_lt24_13 : ∀ k < 13 * L, fk 2 k < 2 ^ 24 := by
  have h := conv_of_checkBands_coarsen8 (2 ^ 24) psF1_valid psF1_valid
    (Or.inr (fun i hi => fk_one_zero_ge (by dsimp [lenB, nRows, R, LP] at *; omega)))
    (Or.inr (fun i hi => fk_one_zero_ge (by dsimp [lenB, nRows, R, LP] at *; omega))) ok_cb_f2_24.down
  intro k hk; rw [show (2 : ℕ) = 1 + 1 from rfl, fk_add]; exact h k (by dsimp [L, Lc, R, LP] at *; omega)
theorem computeF2W0_sound {w0 w1 w2 w3 : ℕ}
    (hw0 : Chunk24 L (fk 1) 0 w0)
    (hw1 : Chunk24 L (fk 1) 1 w1)
    (hw2 : Chunk24 L (fk 1) 2 w2)
    (hw3 : Chunk24 L (fk 1) 3 w3)
    (hbd : ∀ k < 4 * L, (fk 2) k < 2 ^ 24) :
    let r := computeF2W0 w0 w1 w2 w3
    Chunk24 L (fk 2) 0 r.1 ∧ Chunk24 L (fk 2) 1 r.2.1 ∧ Chunk24 L (fk 2) 2 r.2.2.1 ∧ Chunk24 L (fk 2) 3 r.2.2.2 := by
  dsimp only; generalize hreq : computeF2W0 w0 w1 w2 w3 = res; unfold computeF2W0 at hreq; dsimp only at hreq; rw [← hreq]; try dsimp only
  have hconv_eq : ∀ k, (fk 2) k = M847f.Const.conv (fk 1) (fk 1) k := fun k => by rw [show (2 : ℕ) = 1 + 1 from rfl, fk_add]
  have hbd_sub : ∀ a b, a + b ≤ 3 → ∀ k < 2 * L, a + b < 3 ∨ k < L → hsub (fk 1) (fk 1) L a b k < 2 ^ 24 := by
    intro a b hab k hk hlim
    have hlt : L * (a + b) + k < 4 * L := by
      rw [Nat.mul_comm L (a + b)]
      rcases hlim with hlt1 | hlt2
      · have h1 : (a + b + 2) * L ≤ (4) * L := Nat.mul_le_mul_right L (by omega)
        rw [Nat.add_mul] at h1; omega
      · have h1 : (a + b + 1) * L ≤ (4) * L := Nat.mul_le_mul_right L (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact lt_of_le_of_lt (hsub_le_conv L a b k (fk 1) (fk 1)) (by rw [← hconv_eq]; exact hbd _ hlt)
  have hsp_0_0 := mulSplitN_spec_sub hw0.1 hw0.1 (fun k hk => hbd_sub 0 0 (by omega) k hk (Or.inl (by omega)))
  have hsp_0_1 := mulSplitN_spec_sub hw0.1 hw1.1 (fun k hk => hbd_sub 0 1 (by omega) k hk (Or.inl (by omega)))
  have hsp_0_2 := mulSplitN_spec_sub hw0.1 hw2.1 (fun k hk => hbd_sub 0 2 (by omega) k hk (Or.inl (by omega)))
  have hsp_1_1 := mulSplitN_spec_sub hw1.1 hw1.1 (fun k hk => hbd_sub 1 1 (by omega) k hk (Or.inl (by omega)))
  have hlo_0_3 := mulLowN_spec_sub hw0.1 hw3.1 (fun k hk => hbd_sub 0 3 (by omega) k (by omega) (Or.inr hk))
  have hlo_1_2 := mulLowN_spec_sub hw1.1 hw2.1 (fun k hk => hbd_sub 1 2 (by omega) k (by omega) (Or.inr hk))
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hsp_0_0.1]
    try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 0 hr]
    rw [if_pos rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (fk 1) (fk 1) L = H_sub; try ring
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hsp_0_0.2, hsp_0_1.1]
    try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 1 hr]
    rw [if_neg (by decide : (1 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 1) L 1 0 r]
    generalize hsub (fk 1) (fk 1) L = H_sub; try ring
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hsp_0_1.2, hsp_0_2.1, hsp_1_1.1]
    try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 2 hr]
    rw [if_neg (by decide : (2 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 1) L 2 0 r, hsub_sym (fk 1) L 1 0 (L + r)]
    generalize hsub (fk 1) (fk 1) L = H_sub; try ring
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hsp_0_2.2, hsp_1_1.2, hlo_0_3, hlo_1_2]
    try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 3 hr]
    rw [if_neg (by decide : (3 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 1) L 2 1 r, hsub_sym (fk 1) L 3 0 r, hsub_sym (fk 1) L 2 0 (L + r)]
    generalize hsub (fk 1) (fk 1) L = H_sub; try ring

theorem f2_w0_v : Chunk24 L (fk 2) 0 f2_w0.val.1 ∧ Chunk24 L (fk 2) 1 f2_w0.val.2.1 ∧ Chunk24 L (fk 2) 2 f2_w0.val.2.2.1 ∧ Chunk24 L (fk 2) 3 f2_w0.val.2.2.2 := by
  have h := computeF2W0_sound h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 (fun k hk => fk2_lt24_13 k (by omega))
  rwa [← f2_w0.property] at h
theorem f2_0_v : Chunk24 L (fk 2) 0 f2_0 := f2_w0_v.1
theorem f2_1_v : Chunk24 L (fk 2) 1 f2_1 := f2_w0_v.2.1
theorem f2_2_v : Chunk24 L (fk 2) 2 f2_2 := f2_w0_v.2.2.1
theorem f2_3_v : Chunk24 L (fk 2) 3 f2_3 := f2_w0_v.2.2.2
theorem f2_0_ppq : chunkProfileValid L 158 (fk 2) 0 f2_0_ps ∧ f2_0_pq.1 = ∑ r ∈ range L, fk 2 (L * 0 + r) ∧ f2_0_pq.2 = ∑ r ∈ range L, r * fk 2 (L * 0 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f2_0_v f2_0_box.down
theorem f2_1_ppq : chunkProfileValid L 158 (fk 2) 1 f2_1_ps ∧ f2_1_pq.1 = ∑ r ∈ range L, fk 2 (L * 1 + r) ∧ f2_1_pq.2 = ∑ r ∈ range L, r * fk 2 (L * 1 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f2_1_v f2_1_box.down
theorem f2_2_ppq : chunkProfileValid L 158 (fk 2) 2 f2_2_ps ∧ f2_2_pq.1 = ∑ r ∈ range L, fk 2 (L * 2 + r) ∧ f2_2_pq.2 = ∑ r ∈ range L, r * fk 2 (L * 2 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f2_2_v f2_2_box.down
theorem f2_3_ppq : chunkProfileValid L 158 (fk 2) 3 f2_3_ps ∧ f2_3_pq.1 = ∑ r ∈ range L, fk 2 (L * 3 + r) ∧ f2_3_pq.2 = ∑ r ∈ range L, r * fk 2 (L * 3 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f2_3_v f2_3_box.down


end M847f.Exec2
end
