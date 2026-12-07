import Conjectures.Cuts.Task000cdd76013c03af172c1ea9.Carriedac47ff30P16

/-
Carried text. Each part below is the text of a module that is merged on the main branch,
credited to its author: the module lines are moved to the top of this file, the parts are
joined in dependency order and the final theorem is named Carriedac47ff30.main.
  Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F3, author hansontang, commit 9c24ce3d2e53df6c7ea79f04f8976b713a6de9f4
-/

-- part: Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F3, author hansontang, commit 9c24ce3d2e53
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset


theorem truncLow24S_word_eq {N n : ℕ} (hn : n ≤ N) (f : ℕ → ℕ) (hf : ∀ i < N, f i < 2 ^ 24) :
    truncLow24S n (word (2 ^ 24) N f) = word (2 ^ 24) n f := by
  rw [truncLow24S_eq_mod, show N = n + (N - n) by omega]
  exact (Mac47.ProfileCtxMod.word_mod_split (w := 24) (l := n) (h := N - n) f (fun i hi => hf i (by omega))).1

theorem mkMask24_48_mul_lt (M0 : ℕ) : mkMask24_48 M0 * 2 ^ 24 < 2 ^ (48 * M0) := by
  rw [mkMask24_48_eq]
  induction M0 with
  | zero => simp [word]
  | succ n ih =>
    unfold word at ih ⊢
    rw [Finset.sum_range_succ, Nat.add_mul]
    have hpow : (2 ^ 48 : ℕ) ^ n = 2 ^ (48 * n) := by rw [← Nat.pow_mul]
    rw [hpow, show 48 * (n + 1) = 48 * n + 48 by omega, Nat.pow_add]
    have h1 : (2 ^ 24 - 1) * 2 ^ (48 * n) * 2 ^ 24 = (2 ^ 24 - 1) * 2 ^ 24 * 2 ^ (48 * n) := by ring
    have h2 : (2 ^ 24 - 1) * 2 ^ 24 + 1 ≤ 2 ^ 48 := by decide
    have h3 : ((2 ^ 24 - 1) * 2 ^ 24 + 1) * 2 ^ (48 * n) ≤ 2 ^ 48 * 2 ^ (48 * n) := Nat.mul_le_mul_right _ h2
    rw [Nat.add_mul, Nat.one_mul] at h3
    rw [h1]; linarith [Nat.mul_comm (2 ^ (48 * n)) (2 ^ 48)]

theorem land_truncLow24S_eq {M0 : ℕ} (w : ℕ) :
    (w &&& mkMask24_48 M0) = (truncLow24S (2 * M0) w &&& mkMask24_48 M0) ∧
    ((w >>> 24) &&& mkMask24_48 M0) = (((truncLow24S (2 * M0) w) >>> 24) &&& mkMask24_48 M0) := by
  have hm := mkMask24_48_mul_lt M0
  have htr : truncLow24S (2 * M0) w = w % 2 ^ (48 * M0) := by
    rw [truncLow24S_eq_mod, Nat.one_shiftLeft, show 24 * (2 * M0) = 48 * M0 by omega]
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    rw [htr, Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
    by_cases hi : i < 48 * M0
    · simp [hi]
    · have hle : 2 ^ (48 * M0) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have hmlt : mkMask24_48 M0 < 2 ^ i := by
        have h1 : mkMask24_48 M0 ≤ mkMask24_48 M0 * 2 ^ 24 := Nat.le_mul_of_pos_right _ (by decide)
        omega
      simp [Nat.testBit_lt_two_pow hmlt]
  · apply Nat.eq_of_testBit_eq; intro i
    rw [htr, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
    by_cases hi : 24 + i < 48 * M0
    · simp [hi]
    · have hle : 2 ^ (48 * M0) ≤ 2 ^ (24 + i) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmlt : mkMask24_48 M0 < 2 ^ i := by
        have hpow : 2 ^ (24 + i) = 2 ^ i * 2 ^ 24 := by rw [Nat.add_comm, Nat.pow_add]
        have hlt2 : mkMask24_48 M0 * 2 ^ 24 < 2 ^ i * 2 ^ 24 := by omega
        exact Nat.lt_of_mul_lt_mul_right hlt2
      simp [Nat.testBit_lt_two_pow hmlt]

theorem sumEvenOdd48_trunc {M0 : ℕ} (ws : List ℕ) :
    sumEvenOdd48 (mkMask24_48 M0) ws = sumEvenOdd48 (mkMask24_48 M0) (ws.map (truncLow24S (2 * M0))) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, sumEvenOdd48, ih]
    have h := land_truncLow24S_eq (M0 := M0) w
    rw [h.1, h.2]

theorem add24SafeList_trunc {M0 : ℕ} (ws : List ℕ) :
    add24SafeList (mkMask24_48 M0) ws = add24SafeList (mkMask24_48 M0) (ws.map (truncLow24S (2 * M0))) := by
  unfold add24SafeList; rw [sumEvenOdd48_trunc]

theorem sumEvenOdd48_append (m : ℕ) (xs ys : List ℕ) :
    sumEvenOdd48 m (xs ++ ys) =
      ((sumEvenOdd48 m xs).1 + (sumEvenOdd48 m ys).1,
       (sumEvenOdd48 m xs).2 + (sumEvenOdd48 m ys).2) := by
  induction xs with
  | nil => simp [sumEvenOdd48]
  | cons x xs ih =>
    simp only [List.cons_append, sumEvenOdd48, ih]
    exact Prod.ext (by omega) (by omega)

theorem truncLow24S_m24L :
    truncLow24S (167 * 65536) (mkMask24_48 (L / 2)) = mkMask24_48 (167 * 32768) := by
  rw [truncLow24S_eq_mod, mkMask24_48_eq, mkMask24_48_eq]
  have h1 : L / 2 = 167 * 32768 + 149 * 32768 := by decide
  have h2 : 24 * (167 * 65536) = 48 * (167 * 32768) := by decide
  rw [h1, h2]
  exact (Mac47.ProfileCtxMod.word_mod_split (w := 48) (l := 167 * 32768) (h := 149 * 32768)
    (fun _ => 2 ^ 24 - 1) (fun _ _ => by decide)).1

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def cachedM24_167 : {v : ℕ // v = truncLow24S (167 * 65536) cachedM24L.val} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

theorem cachedM24_167_eq : cachedM24_167.val = mkMask24_48 (167 * 32768) := by
  rw [cachedM24_167.property, cachedM24L.property, truncLow24S_m24L]

def computeF3B11Hi (m24_167 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : ℕ) : ℕ × ℕ :=
  sumEvenOdd48 m24_167 [
    mulHighN L a0 b10, mulHighN L a1 b9, mulHighN L a2 b8, mulHighN L a3 b7, mulHighN L a4 b6,
    mulHighN L a5 b5, mulHighN L a6 b4, mulHighN L a7 b3, mulHighN L a8 b2, mulHighN L a9 b1,
    mulHighN L a10 b0]

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f3_b11_hi : {v : ℕ × ℕ // v = seqVal2 f3_b10.val (computeF3B11Hi cachedM24_167.val f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 f2_10 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


def g1_0_ps : List (ℕ × ℕ) := [(1, 1), (0, 0), (1, 1), (1, 1), (0, 0), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (0, 0), (1, 1), (0, 0), (1, 1), (2, 1), (2, 1), (1, 1), (0, 0), (0, 0), (1, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (6, 1), (4, 1), (4, 1), (6, 1), (3, 1), (7, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 1), (8, 1), (6, 1), (7, 1), (8, 1), (10, 1), (5, 1), (8, 1), (12, 1), (8, 1), (12, 1), (8, 1), (11, 1), (11, 1)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def g1_0_box : PLift (checkProfileTree cachedProfileCtx.val 79 baseData.g1_0 g1_0_ps = true) := ⟨by decide +kernel⟩
def g1_1_ps : List (ℕ × ℕ) := [(8, 1), (13, 1), (15, 1), (10, 1), (15, 1), (14, 1), (12, 1), (17, 1), (18, 1), (15, 1), (17, 1), (17, 1), (19, 1), (21, 1), (23, 1), (22, 1), (24, 1), (26, 1), (23, 1), (27, 1), (27, 1), (33, 1), (29, 1), (35, 1), (35, 1), (38, 1), (41, 1), (35, 1), (44, 1), (39, 1), (47, 1), (47, 1), (50, 1), (52, 1), (53, 1), (63, 1), (60, 1), (64, 1), (66, 1), (67, 1), (73, 1), (79, 1), (77, 1), (84, 1), (86, 1), (93, 1), (100, 1), (100, 1), (105, 1), (108, 1), (113, 1), (119, 1), (129, 1), (134, 1), (138, 1), (148, 1), (149, 1), (159, 1), (171, 1), (169, 1), (182, 1), (187, 1), (203, 1), (211, 1), (218, 1), (231, 1), (238, 1), (248, 1), (269, 1), (274, 1), (284, 1), (296, 1), (321, 1), (326, 1), (343, 1), (367, 1), (378, 1), (394, 1), (409, 1)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def g1_1_box : PLift (checkProfileTree cachedProfileCtx.val 79 baseData.g1_1 g1_1_ps = true) := ⟨by decide +kernel⟩
def g1_2_ps : List (ℕ × ℕ) := [(427, 1), (456, 1), (472, 1), (494, 1), (515, 1), (540, 1), (568, 1), (597, 1), (614, 1), (644, 1), (681, 1), (704, 1), (741, 1), (776, 1), (806, 1), (846, 1), (894, 1), (924, 1), (971, 1), (1013, 1), (1060, 1), (1107, 1), (1157, 1), (1220, 1), (1267, 1), (1332, 1), (1392, 1), (1443, 1), (1532, 1), (1587, 1), (1665, 1), (1741, 1), (1818, 1), (1909, 1), (1996, 1), (2086, 1), (2183, 1), (2281, 1), (2390, 1), (2495, 1), (2614, 1), (2730, 1), (2866, 1), (2991, 1), (3133, 1), (3278, 1), (3429, 1), (3584, 1), (3758, 1), (3913, 1), (4104, 1), (4296, 1), (4505, 1), (4698, 1), (4916, 1), (5147, 1), (5389, 1), (5636, 1), (5896, 1), (6152, 1), (6453, 1), (6752, 1), (7063, 1), (7392, 1), (7726, 1), (8092, 1), (8448, 1), (8862, 1), (9262, 1), (9683, 1), (10144, 1), (10606, 1), (11096, 1), (11612, 1), (12163, 1), (12692, 1), (13303, 1), (13920, 1), (14552, 1)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def g1_2_box : PLift (checkProfileTree cachedProfileCtx.val 79 baseData.g1_2 g1_2_ps = true) := ⟨by decide +kernel⟩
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
noncomputable def ok_cb_coarse_all : PLift ((
  Mac47.StreamProfile.checkBands (2 ^ 24) (3 * 79) psG1 psG1 &&
  Mac47.StreamProfile.checkBands (2 ^ 24) (3 * 79) psG2 psG1 &&
  Mac47.StreamProfile.checkBands (2 ^ 24) (3 * 79) psG2 psG2 &&
  Mac47.StreamProfile.checkBands (2 ^ 24) (2 * 79) psG3 psG3 &&
  Mac47.StreamProfile.checkBands (2 ^ 48) (2 * 79) g3_0_ps g3_2_ps &&
  Mac47.StreamProfile.checkBands (2 ^ 48) (2 * 79) g3_1_ps g3_1_ps &&
  Mac47.StreamProfile.checkBands (2 ^ 24) (1 * 79) psG4 psG3 &&
  Mac47.StreamProfile.checkBands (2 ^ 48) (2 * 79) g4_0_ps g3_1_ps &&
  Mac47.StreamProfile.checkBands (2 ^ 48) (2 * 79) g4_1_ps g3_0_ps &&
  Mac47.StreamProfile.checkBands (2 ^ 24) (1 * 79) psG4 psG4 &&
  Mac47.StreamProfile.checkBands (2 ^ 24) (2 * 79) g3_0_ps g3_1_ps &&
  Mac47.StreamProfile.checkBands (2 ^ 24) (2 * 79) g4_0_ps g3_0_ps) = true) := ⟨by decide +kernel⟩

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

def checkCoarseProfsBody (pctx : Mac47.ProfileCtxMod.ProfileCtx) (r2 r3 r4 : ℕ × ℕ × ℕ) : Bool :=
  checkProfileTree pctx 79 r2.1 g2_0_ps && checkProfileTree pctx 79 r2.2.1 g2_1_ps && checkProfileTree pctx 79 r2.2.2 g2_2_ps &&
  checkProfileTree pctx 79 r3.1 g3_0_ps && checkProfileTree pctx 79 r3.2.1 g3_1_ps && checkProfileTree pctx 79 r3.2.2 g3_2_ps &&
  checkProfileTree pctx 79 r4.1 g4_0_ps && checkProfileTree pctx 79 r4.2.1 g4_1_ps && checkProfileTree pctx 79 r4.2.2 g4_2_ps
def checkCoarseProfs (pctx : Mac47.ProfileCtxMod.ProfileCtx) (g0 g1 g2 : ℕ) : Bool :=
  let r2 := computeG2 g0 g1 g2
  let r3 := computeG3 r2.1 r2.2.1 r2.2.2 g0 g1 g2
  let r4 := computeG4 r2.1 r2.2.1 r2.2.2
  checkCoarseProfsBody pctx r2 r3 r4
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def ok_coarse_profs : PLift (checkCoarseProfs cachedProfileCtx.val baseData.g1_0 baseData.g1_1 baseData.g1_2 = true) := ⟨by decide +kernel⟩


def mul24SafePref (M0 m24 wA wB : ℕ) : Bool × ℕ :=
  bindNat (wA &&& m24) fun ae =>
  bindNat ((wA >>> 24) &&& m24) fun ao =>
  bindNat (wB &&& m24) fun be =>
  bindNat ((wB >>> 24) &&& m24) fun bo =>
  bindNat (ae * be + ((ao * bo) <<< 48)) fun ev =>
  bindNat (ae * bo + ao * be) fun od =>
  let sh := 48 * M0
  let hiMask := m24 <<< 24
  bindNat (ev - ((ev >>> sh) <<< sh)) fun evLo =>
  bindNat (od - ((od >>> sh) <<< sh)) fun odLo =>
  if (evLo &&& hiMask) == 0 && (odLo &&& hiMask) == 0 then
    (true, evLo + (odLo <<< 24))
  else (false, 0)

theorem mul24SafePref_spec_sub {L0 M0 : ℕ} (hM0 : 0 < M0) (hMle : 2 * M0 ≤ L0)
    {f g : ℕ → ℕ} {a b wA wB lo : ℕ}
    (hA : Chunk24 L0 f a wA) (hB : Chunk24 L0 g b wB)
    (hbd48 : ∀ k < 2 * L0, hsub f g L0 a b k < 2 ^ 48)
    (hok : mul24SafePref M0 (mkMask24_48 M0) wA wB = (true, lo)) :
    lo = word (2 ^ 24) (2 * M0) (fun r => hsub f g L0 a b r) ∧
    ∀ r < 2 * M0, hsub f g L0 a b r < 2 ^ 24 := by
  let f' : ℕ → ℕ := fun i => f (L0 * a + i)
  let g' : ℕ → ℕ := fun j => g (L0 * b + j)
  let h' : ℕ → ℕ := fun k => Mac47.Const.conv
    (fun i => if i < 2 * M0 then f' i else 0)
    (fun j => if j < 2 * M0 then g' j else 0) k
  have hle_sub : ∀ k, h' k ≤ hsub f g L0 a b k := fun k => by
    unfold h' hsub Mac47.Const.conv
    apply Finset.sum_le_sum; intro v _
    by_cases h1 : v.1 < 2 * M0 <;> by_cases h2 : v.2 < 2 * M0
    · simp [f', g', h1, h2, show v.1 < L0 by omega, show v.2 < L0 by omega]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have heq_sub : ∀ k < 2 * M0, h' k = hsub f g L0 a b k := fun k hk => by
    unfold h' hsub Mac47.Const.conv
    apply Finset.sum_congr rfl; intro v hv
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
    simp [f', g', show v.1 < 2 * M0 by omega, show v.2 < 2 * M0 by omega,
          show v.1 < L0 by omega, show v.2 < L0 by omega]
  have hbd_h' : ∀ k < 4 * M0, h' k < 2 ^ 48 := fun k hk =>
    lt_of_le_of_lt (hle_sub k) (hbd48 k (by omega))
  have hm24 := mkMask24_48_eq M0
  have hhiMask : mkMask24_48 M0 <<< 24 = word (2 ^ 48) M0 (fun _ => (2 ^ 24 - 1) <<< 24) := by
    rw [hm24, Nat.shiftLeft_eq, Mac47.BaseSieve.word_mul_right]
    apply Mac47.BaseSieve.word_congr; intro _ _; rw [Nat.shiftLeft_eq]
  have htrA : truncLow24S (2 * M0) wA = word (2 ^ 24) (2 * M0) f' := by
    rw [hA.1]; exact truncLow24S_word_eq hMle f' hA.2
  have htrB : truncLow24S (2 * M0) wB = word (2 ^ 24) (2 * M0) g' := by
    rw [hB.1]; exact truncLow24S_word_eq hMle g' hB.2
  have hlA := land_truncLow24S_eq (M0 := M0) wA
  have hlB := land_truncLow24S_eq (M0 := M0) wB
  rw [htrA] at hlA; rw [htrB] at hlB
  have hsafe := Mac47.Stage2.mul24Safe_spec
    (fun b0 n0 m0 f0 g0 => Mac47.BlockMul.word_mul_eq_conv b0 n0 m0 f0 g0)
    hM0 f' g' (fun r hr => hA.2 r (by omega)) (fun r hr => hB.2 r (by omega))
  dsimp only [Mac47.Stage2.mul24Safe] at hsafe
  unfold mul24SafePref at hok
  simp only [bindNat_eq] at hok
  rw [hlA.1, hlA.2, hlB.1, hlB.2, hm24] at hok
  rw [hsafe.1, hsafe.2] at hok
  have h2M : 2 * M0 = M0 + M0 := by omega
  have hev_lo := Mac47.ProfileCtxMod.word_sub_shr (w := 48) (l := M0) (h := M0)
    (fun r => h' (2 * r)) (fun r hr => hbd_h' (2 * r) (by omega))
  have hod_lo := Mac47.ProfileCtxMod.word_sub_shr (w := 48) (l := M0) (h := M0)
    (fun r => h' (2 * r + 1)) (fun r hr => hbd_h' (2 * r + 1) (by omega))
  rw [← h2M] at hev_lo hod_lo
  rw [hev_lo, hod_lo, ← hm24, hhiMask] at hok
  split_ifs at hok with hchk
  · simp only [Prod.mk.injEq, true_and] at hok
    subst hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨he1, ho1⟩ := hchk
    have hrec := Mac47.Stage2.mul24Safe_recombine (N := M0) h' rfl rfl
      (fun k hk => hbd_h' k (by omega)) he1 ho1
    exact ⟨hrec.1.trans (word_congr (fun r hr => heq_sub r hr)),
           fun r hr => by rw [← heq_sub r hr]; exact hrec.2 r hr⟩
  · exact Bool.noConfusion (congrArg Prod.fst hok)

theorem truncLow24S_m24Lc_271 :
    truncLow24S (271 * 16384) (mkMask24_48 (Lc / 2)) = mkMask24_48 (271 * 8192) := by
  rw [truncLow24S_eq_mod, mkMask24_48_eq, mkMask24_48_eq]
  have h1 : Lc / 2 = 271 * 8192 + 361 * 8192 := by decide
  have h2 : 24 * (271 * 16384) = 48 * (271 * 8192) := by decide
  rw [h1, h2]
  exact (Mac47.ProfileCtxMod.word_mod_split (w := 48) (l := 271 * 8192) (h := 361 * 8192)
    (fun _ => 2 ^ 24 - 1) (fun _ _ => by decide)).1

theorem truncLow24S_m24Lc_201 :
    truncLow24S (201 * 16384) (mkMask24_48 (Lc / 2)) = mkMask24_48 (201 * 8192) := by
  rw [truncLow24S_eq_mod, mkMask24_48_eq, mkMask24_48_eq]
  have h1 : Lc / 2 = 201 * 8192 + 431 * 8192 := by decide
  have h2 : 24 * (201 * 16384) = 48 * (201 * 8192) := by decide
  rw [h1, h2]
  exact (Mac47.ProfileCtxMod.word_mod_split (w := 48) (l := 201 * 8192) (h := 431 * 8192)
    (fun _ => 2 ^ 24 - 1) (fun _ _ => by decide)).1

def computeCoarseStreamsBody (pctx : Mac47.ProfileCtxMod.ProfileCtx) (m24Lc : ℕ) (r3 r4 : ℕ × ℕ × ℕ) : Bool × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ × List ℕ × List ℕ :=
  -- g6 = g3 * g3
  let m6_00 := mulSplitN Lc r3.1 r3.1
  let m6_01 := mulSplitN Lc r3.1 r3.2.1
  let g6_0 := m6_00.1
  let g6_1 := m6_00.2 + 2 * m6_01.1
  let pq6_0 := Mac47.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 Lc g6_0
  let pref6Up := Mac47.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (initPos6Up - 1 * Lc) (truncLow24S (initPos6Up - 1 * Lc) g6_1)
  let pref6Lo := Mac47.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (initPos6Lo - 1 * Lc) (truncLow24S (initPos6Lo - 1 * Lc) g6_1)
  let m24_271 := truncLow24S (271 * 16384) m24Lc
  let ls6_02 := mul24SafePref (271 * 8192) m24_271 r3.1 r3.2.2
  let ls6_11 := mul24SafePref (271 * 8192) m24_271 r3.2.1 r3.2.1
  if !(ls6_02.1 && ls6_11.1) then (false, (0, 0), (0, 0), (0, 0), [], [], []) else
  let r6_2 := add24SafeList m24_271 [m6_01.2, m6_01.2, ls6_02.2, ls6_02.2, ls6_11.2]
  if !r6_2.1 then (false, (0, 0), (0, 0), (0, 0), [], [], []) else
  let st6 := Mac47.StreamProfile.splitRange24 16384 43 589 g6_1 ++ Mac47.StreamProfile.splitRange24 16384 0 271 r6_2.2
  -- g7 = g4 * g3
  let m7_00 := mulSplitN Lc r4.1 r3.1
  let m24_201 := truncLow24S (201 * 16384) m24Lc
  let ls7_01 := mul24SafePref (201 * 8192) m24_201 r4.1 r3.2.1
  let ls7_10 := mul24SafePref (201 * 8192) m24_201 r4.2.1 r3.1
  if !(ls7_01.1 && ls7_10.1) then (false, (0, 0), (0, 0), (0, 0), [], [], []) else
  let r7_1 := add24SafeList m24_201 [m7_00.2, ls7_01.2, ls7_10.2]
  if !r7_1.1 then (false, (0, 0), (0, 0), (0, 0), [], [], []) else
  let st7 := Mac47.StreamProfile.splitRange24 16384 0 632 m7_00.1 ++ Mac47.StreamProfile.splitRange24 16384 0 201 r7_1.2
  -- g8 = g4 * g4
  let g8_0 := mulLowN Lc r4.1 r4.1
  let st8 := Mac47.StreamProfile.splitRange24 16384 0 130 g8_0
  (true, pq6_0, pref6Up, pref6Lo, st6, st7, st8)

def computeCoarseStreams (pctx : Mac47.ProfileCtxMod.ProfileCtx) (m24Lc g0 g1 g2 : ℕ) : Bool × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ × List ℕ × List ℕ :=
  let r2 := computeG2 g0 g1 g2
  let r3 := computeG3 r2.1 r2.2.1 r2.2.2 g0 g1 g2
  let r4 := computeG4 r2.1 r2.2.1 r2.2.2
  computeCoarseStreamsBody pctx m24Lc r3 r4

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def s2_coarse : {v : Bool × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ × List ℕ × List ℕ // v = seqVal2 f3_b11_hi.val (computeCoarseStreams cachedProfileCtx.val cachedM24Lc.val baseData.g1_0 baseData.g1_1 baseData.g1_2)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


-- ---------- Coarse g2..g8 (zero raw coarse chunks in Env!) ----------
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
  have hconv_eq : ∀ k, gk 2 k = Mac47.Const.conv (gk 1) (gk 1) k := fun k => by rw [show (2 : ℕ) = 1 + 1 from rfl, gk_add]
  have hm00 := mulSplitN_spec_sub h0.1 h0.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 0 k (gk 1) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hm01 := mulSplitN_spec_sub h0.1 h1.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 1 k (gk 1) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hl02 := mulLowN_spec_sub h0.1 h2.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 2 k (gk 1) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hl11 := mulLowN_spec_sub h1.1 h1.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 1 1 k (gk 1) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  refine ⟨⟨?_, fun r hr => hbd _ (by omega)⟩, ⟨?_, fun r hr => hbd _ (by omega)⟩, ⟨?_, fun r hr => hbd _ (by omega)⟩⟩
  · rw [hm00.1]; (try simp only [Mac47.Stage2.word_mul_left, Mac47.Stage2.word_add]); apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 1) (gk 1) 0 hr]
    rw [if_pos rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (gk 1) (gk 1) Lc = H_sub; try ring
  · rw [hm00.2, hm01.1]; (try simp only [Mac47.Stage2.word_mul_left, Mac47.Stage2.word_add]); apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 1) (gk 1) 1 hr]
    rw [if_neg (by decide : (1 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (gk 1) Lc 1 0 r]
    generalize hsub (gk 1) (gk 1) Lc = H_sub; try ring
  · rw [hm01.2, hl02, hl11]; (try simp only [Mac47.Stage2.word_mul_left, Mac47.Stage2.word_add]); apply word_congr; intro r hr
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
  have hconv_eq : ∀ k, gk 3 k = Mac47.Const.conv (gk 2) (gk 1) k := fun k => by rw [show (3 : ℕ) = 2 + 1 from rfl, gk_add]
  have hm00 := mulSplitN_spec_sub ha0.1 hb0.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 0 k (gk 2) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hm01 := mulSplitN_spec_sub ha0.1 hb1.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 1 k (gk 2) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hm10 := mulSplitN_spec_sub ha1.1 hb0.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 1 0 k (gk 2) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hl02 := mulLowN_spec_sub ha0.1 hb2.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 2 k (gk 2) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hl11 := mulLowN_spec_sub ha1.1 hb1.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 1 1 k (gk 2) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hl20 := mulLowN_spec_sub ha2.1 hb0.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 2 0 k (gk 2) (gk 1)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  refine ⟨⟨?_, fun r hr => hbd _ (by omega)⟩, ⟨?_, fun r hr => hbd _ (by omega)⟩, ⟨?_, fun r hr => hbd _ (by omega)⟩⟩
  · rw [hm00.1]; (try simp only [Mac47.Stage2.word_add]); apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 2) (gk 1) 0 hr]
    rw [if_pos rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (gk 2) (gk 1) Lc = H_sub; try ring
  · rw [hm00.2, hm01.1, hm10.1]; (try simp only [Mac47.Stage2.word_add]); apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 2) (gk 1) 1 hr]
    rw [if_neg (by decide : (1 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (gk 2) (gk 1) Lc = H_sub; try ring
  · rw [hm01.2, hm10.2, hl02, hl11, hl20]; (try simp only [Mac47.Stage2.word_add]); apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 2) (gk 1) 2 hr]
    rw [if_neg (by decide : (2 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (gk 2) (gk 1) Lc = H_sub; try ring

theorem computeG4_sound {g20 g21 g22 : ℕ} (h0 : Chunk24 Lc (gk 2) 0 g20) (h1 : Chunk24 Lc (gk 2) 1 g21) (h2 : Chunk24 Lc (gk 2) 2 g22)
    (hbd : ∀ k < 3 * Lc, gk 4 k < 2 ^ 24) :
    let r := computeG4 g20 g21 g22
    Chunk24 Lc (gk 4) 0 r.1 ∧ Chunk24 Lc (gk 4) 1 r.2.1 ∧ Chunk24 Lc (gk 4) 2 r.2.2 := by
  dsimp only; generalize hreq : computeG4 g20 g21 g22 = res; unfold computeG4 at hreq; dsimp only at hreq; rw [← hreq]; try dsimp only
  have hconv_eq : ∀ k, gk 4 k = Mac47.Const.conv (gk 2) (gk 2) k := fun k => by rw [show (4 : ℕ) = 2 + 2 from rfl, gk_add]
  have hm00 := mulSplitN_spec_sub h0.1 h0.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 0 k (gk 2) (gk 2)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hm01 := mulSplitN_spec_sub h0.1 h1.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 1 k (gk 2) (gk 2)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hl02 := mulLowN_spec_sub h0.1 h2.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 2 k (gk 2) (gk 2)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  have hl11 := mulLowN_spec_sub h1.1 h1.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 1 1 k (gk 2) (gk 2)) (by rw [← hconv_eq]; exact hbd _ (by omega)))
  refine ⟨⟨?_, fun r hr => hbd _ (by omega)⟩, ⟨?_, fun r hr => hbd _ (by omega)⟩, ⟨?_, fun r hr => hbd _ (by omega)⟩⟩
  · rw [hm00.1]; (try simp only [Mac47.Stage2.word_mul_left, Mac47.Stage2.word_add]); apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 2) (gk 2) 0 hr]
    rw [if_pos rfl]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (gk 2) (gk 2) Lc = H_sub; try ring
  · rw [hm00.2, hm01.1]; (try simp only [Mac47.Stage2.word_mul_left, Mac47.Stage2.word_add]); apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 2) (gk 2) 1 hr]
    rw [if_neg (by decide : (1 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (gk 2) Lc 1 0 r]
    generalize hsub (gk 2) (gk 2) Lc = H_sub; try ring
  · rw [hm01.2, hl02, hl11]; (try simp only [Mac47.Stage2.word_mul_left, Mac47.Stage2.word_add]); apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 2) (gk 2) 2 hr]
    rw [if_neg (by decide : (2 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (gk 2) Lc 2 0 r, hsub_sym (gk 2) Lc 1 0 (Lc + r)]
    generalize hsub (gk 2) (gk 2) Lc = H_sub; try ring

theorem checkCoarseProfsBody_spec {pctx : Mac47.ProfileCtxMod.ProfileCtx} {r2 r3 r4 : ℕ × ℕ × ℕ}
    (h : checkCoarseProfsBody pctx r2 r3 r4 = true) :
    checkProfileTree pctx 79 r2.1 g2_0_ps = true ∧ checkProfileTree pctx 79 r2.2.1 g2_1_ps = true ∧ checkProfileTree pctx 79 r2.2.2 g2_2_ps = true ∧
    checkProfileTree pctx 79 r3.1 g3_0_ps = true ∧ checkProfileTree pctx 79 r3.2.1 g3_1_ps = true ∧ checkProfileTree pctx 79 r3.2.2 g3_2_ps = true ∧
    checkProfileTree pctx 79 r4.1 g4_0_ps = true ∧ checkProfileTree pctx 79 r4.2.1 g4_1_ps = true ∧ checkProfileTree pctx 79 r4.2.2 g4_2_ps = true := by
  unfold checkCoarseProfsBody at h; simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem computeCoarseStreamsBody_sound {pctx : Mac47.ProfileCtxMod.ProfileCtx} (hpctx : pctx.Valid) {r3 r4 : ℕ × ℕ × ℕ}
    (hr3 : Chunk24 Lc (gk 3) 0 r3.1 ∧ Chunk24 Lc (gk 3) 1 r3.2.1 ∧ Chunk24 Lc (gk 3) 2 r3.2.2)
    (hr4 : Chunk24 Lc (gk 4) 0 r4.1 ∧ Chunk24 Lc (gk 4) 1 r4.2.1 ∧ Chunk24 Lc (gk 4) 2 r4.2.2)
    (hbd6_24 : ∀ k < 2 * Lc, gk 6 k < 2 ^ 24)
    (hp6_02_48 : ∀ k < 2 * Lc, hsub (gk 3) (gk 3) Lc 0 2 k < 2 ^ 48)
    (hp6_11_48 : ∀ k < 2 * Lc, hsub (gk 3) (gk 3) Lc 1 1 k < 2 ^ 48)
    (hbd7_24 : ∀ k < 1 * Lc, gk 7 k < 2 ^ 24)
    (hp7_01_48 : ∀ k < 2 * Lc, hsub (gk 4) (gk 3) Lc 0 1 k < 2 ^ 48)
    (hp7_10_48 : ∀ k < 2 * Lc, hsub (gk 4) (gk 3) Lc 1 0 k < 2 ^ 48)
    (hbd8_24 : ∀ k < 1 * Lc, gk 8 k < 2 ^ 24)
    (hp6_01 : ∀ k < 2 * Lc, hsub (gk 3) (gk 3) Lc 0 1 k < 2 ^ 24)
    (hp7_00 : ∀ k < 2 * Lc, hsub (gk 4) (gk 3) Lc 0 0 k < 2 ^ 24)
    {pq6_0 pref6Up pref6Lo : ℕ × ℕ} {st6 st7 st8 : List ℕ}
    (hok : computeCoarseStreamsBody pctx (mkMask24_48 (Lc / 2)) r3 r4 = (true, pq6_0, pref6Up, pref6Lo, st6, st7, st8)) :
    (pq6_0.1 = ∑ r ∈ range Lc, gk 6 (Lc * 0 + r) ∧ pq6_0.2 = ∑ r ∈ range Lc, r * gk 6 (Lc * 0 + r)) ∧
    (pref6Up.1 = ∑ r ∈ range (initPos6Up - 1 * Lc), gk 6 (Lc * 1 + r) ∧ pref6Up.2 = ∑ r ∈ range (initPos6Up - 1 * Lc), r * gk 6 (Lc * 1 + r)) ∧
    (pref6Lo.1 = ∑ r ∈ range (initPos6Lo - 1 * Lc), gk 6 (Lc * 1 + r) ∧ pref6Lo.2 = ∑ r ∈ range (initPos6Lo - 1 * Lc), r * gk 6 (Lc * 1 + r)) ∧
    Mac47.StreamProfile.Stream24.Valid (gk 6) ⟨16384, st6Base, st6⟩ ∧ st6.length = 860 ∧
    Mac47.StreamProfile.Stream24.Valid (gk 7) ⟨16384, st7Base, st7⟩ ∧ st7.length = 833 ∧
    Mac47.StreamProfile.Stream24.Valid (gk 8) ⟨16384, st8Base, st8⟩ ∧ st8.length = 130 := by
  unfold computeCoarseStreamsBody at hok; dsimp only at hok
  rw [truncLow24S_m24Lc_271, truncLow24S_m24Lc_201] at hok
  have hconv6 : ∀ k, gk 6 k = Mac47.Const.conv (gk 3) (gk 3) k := fun k => by rw [show (6 : ℕ) = 3 + 3 from rfl, gk_add]
  have hconv7 : ∀ k, gk 7 k = Mac47.Const.conv (gk 4) (gk 3) k := fun k => by rw [show (7 : ℕ) = 4 + 3 from rfl, gk_add]
  have hconv8 : ∀ k, gk 8 k = Mac47.Const.conv (gk 4) (gk 4) k := fun k => by rw [show (8 : ℕ) = 4 + 4 from rfl, gk_add]
  have hm6_00 := mulSplitN_spec_sub hr3.1.1 hr3.1.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 0 k (gk 3) (gk 3)) (by rw [← hconv6]; exact hbd6_24 _ (by omega)))
  have hm6_01 := mulSplitN_spec_sub hr3.1.1 hr3.2.1.1 hp6_01
  have hc6_0 : Chunk24 Lc (gk 6) 0 (mulSplitN Lc r3.1 r3.1).1 := by
    refine ⟨?_, fun r hr => hbd6_24 _ (by omega)⟩
    rw [hm6_00.1]; apply word_congr; intro r hr; have hconv_eq := hconv6
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 3) (gk 3) 0 hr]
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (gk 3) (gk 3) Lc = H_sub; ring
  have hc6_1 : Chunk24 Lc (gk 6) 1 ((mulSplitN Lc r3.1 r3.1).2 + 2 * (mulSplitN Lc r3.1 r3.2.1).1) := by
    refine ⟨?_, fun r hr => hbd6_24 _ (by omega)⟩
    rw [hm6_00.2, hm6_01.1]; simp only [Mac47.Stage2.word_mul_left, Mac47.Stage2.word_add]; apply word_congr; intro r hr; have hconv_eq := hconv6
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 3) (gk 3) 1 hr]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    simp only [hsub_sym (gk 3) Lc 1 0 r]
    generalize hsub (gk 3) (gk 3) Lc = H_sub; ring
  have hn6_eq : 2 * (271 * 8192) = 271 * 16384 := by decide
  have hn6_le : 271 * 16384 ≤ Lc := by decide
  have hn7_eq : 2 * (201 * 8192) = 201 * 16384 := by decide
  have hn7_le : 201 * 16384 ≤ Lc := by decide
  rcases hls6_02 : mul24SafePref (271 * 8192) (mkMask24_48 (271 * 8192)) r3.1 r3.2.2 with ⟨ok602, lo602⟩
  rcases hls6_11 : mul24SafePref (271 * 8192) (mkMask24_48 (271 * 8192)) r3.2.1 r3.2.1 with ⟨ok611, lo611⟩
  rw [hls6_02, hls6_11] at hok; cases ok602 <;> cases ok611
  · simp only [Bool.not_false, Bool.and_false, ↓reduceIte] at hok; exact Bool.noConfusion (congrArg Prod.fst hok)
  · simp only [Bool.not_false, Bool.false_and, ↓reduceIte] at hok; exact Bool.noConfusion (congrArg Prod.fst hok)
  · simp only [Bool.not_false, Bool.and_false, ↓reduceIte] at hok; exact Bool.noConfusion (congrArg Prod.fst hok)
  · simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hs602 := mul24SafePref_spec_sub (M0 := 271 * 8192) (by decide) (by decide) hr3.1 hr3.2.2 hp6_02_48 hls6_02
    have hs611 := mul24SafePref_spec_sub (M0 := 271 * 8192) (by decide) (by decide) hr3.2.1 hr3.2.1 hp6_11_48 hls6_11
    rw [hn6_eq] at hs602 hs611
    have ht6_01 : truncLow24S (271 * 16384) (mulSplitN Lc r3.1 r3.2.1).2 = word (2 ^ 24) (271 * 16384) (fun r => hsub (gk 3) (gk 3) Lc 0 1 (Lc + r)) := by
      rw [hm6_01.2]; exact truncLow24S_word_eq hn6_le _ (fun r hr => hp6_01 (Lc + r) (by omega))
    have ht602 : truncLow24S (271 * 16384) lo602 = word (2 ^ 24) (271 * 16384) (fun r => hsub (gk 3) (gk 3) Lc 0 2 r) := by
      rw [hs602.1]; exact truncLow24S_word_eq le_rfl _ hs602.2
    have ht611 : truncLow24S (271 * 16384) lo611 = word (2 ^ 24) (271 * 16384) (fun r => hsub (gk 3) (gk 3) Lc 1 1 r) := by
      rw [hs611.1]; exact truncLow24S_word_eq le_rfl _ hs611.2
    rw [add24SafeList_trunc (M0 := 271 * 8192)] at hok
    simp only [List.map_cons, List.map_nil, hn6_eq] at hok
    rcases hr62 : add24SafeList (mkMask24_48 (271 * 8192)) [truncLow24S (271 * 16384) (mulSplitN Lc r3.1 r3.2.1).2, truncLow24S (271 * 16384) (mulSplitN Lc r3.1 r3.2.1).2, truncLow24S (271 * 16384) lo602, truncLow24S (271 * 16384) lo602, truncLow24S (271 * 16384) lo611] with ⟨ok62, g6_2⟩
    rw [hr62] at hok; cases ok62
    · simp only [Bool.not_false, ↓reduceIte] at hok; exact Bool.noConfusion (congrArg Prod.fst hok)
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      have hfs62 := add24SafeList_spec (M0 := 271 * 8192) _ [fun r => hsub (gk 3) (gk 3) Lc 0 1 (Lc + r), fun r => hsub (gk 3) (gk 3) Lc 0 1 (Lc + r), fun r => hsub (gk 3) (gk 3) Lc 0 2 r, fun r => hsub (gk 3) (gk 3) Lc 0 2 r, fun r => hsub (gk 3) (gk 3) Lc 1 1 r] g6_2 (by decide) (by rw [hn6_eq]; exact (List.Forall₂.cons ⟨ht6_01, fun r hr => hp6_01 (Lc + r) (by omega)⟩ (List.Forall₂.cons ⟨ht6_01, fun r hr => hp6_01 (Lc + r) (by omega)⟩ (List.Forall₂.cons ⟨ht602, fun r hr => hs602.2 r hr⟩ (List.Forall₂.cons ⟨ht602, fun r hr => hs602.2 r hr⟩ (List.Forall₂.cons ⟨ht611, fun r hr => hs611.2 r hr⟩ List.Forall₂.nil)))))) hr62
      rw [hn6_eq] at hfs62
      have heq62 : ∀ r < 271 * 16384, listFunSum [fun r => hsub (gk 3) (gk 3) Lc 0 1 (Lc + r), fun r => hsub (gk 3) (gk 3) Lc 0 1 (Lc + r), fun r => hsub (gk 3) (gk 3) Lc 0 2 r, fun r => hsub (gk 3) (gk 3) Lc 0 2 r, fun r => hsub (gk 3) (gk 3) Lc 1 1 r] r = gk 6 (Lc * 2 + r) := by
        intro r hr; have hconv_eq := hconv6
        rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 3) (gk 3) 2 (by omega : r < Lc)]
        dsimp only [listFunSum]
        rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
        simp only [hsub_sym (gk 3) Lc 2 0 r, hsub_sym (gk 3) Lc 1 0 (Lc + r)]
        generalize hsub (gk 3) (gk 3) Lc = H_sub; ring
      have hc6_2 : g6_2 = word (2 ^ 24) (271 * 16384) (fun r => gk 6 (Lc * 2 + r)) ∧ ∀ r < 271 * 16384, gk 6 (Lc * 2 + r) < 2 ^ 24 :=
        ⟨hfs62.1.trans (word_congr heq62), fun r hr => by rw [← heq62 r hr]; exact hfs62.2 r hr⟩
      have hm7_00 := mulSplitN_spec_sub hr4.1.1 hr3.1.1 hp7_00
      have hc7_0 : Chunk24 Lc (gk 7) 0 (mulSplitN Lc r4.1 r3.1).1 := by
        refine ⟨?_, fun r hr => hbd7_24 _ (by omega)⟩
        rw [hm7_00.1]; apply word_congr; intro r hr; have hconv_eq := hconv7
        rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 4) (gk 3) 0 hr]
        rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
        generalize hsub (gk 4) (gk 3) Lc = H_sub; ring
      rcases hls7_01 : mul24SafePref (201 * 8192) (mkMask24_48 (201 * 8192)) r4.1 r3.2.1 with ⟨ok701, lo701⟩
      rcases hls7_10 : mul24SafePref (201 * 8192) (mkMask24_48 (201 * 8192)) r4.2.1 r3.1 with ⟨ok710, lo710⟩
      rw [hls7_01, hls7_10] at hok; cases ok701 <;> cases ok710
      · simp only [Bool.not_false, Bool.and_false, ↓reduceIte] at hok; exact Bool.noConfusion (congrArg Prod.fst hok)
      · simp only [Bool.not_false, Bool.false_and, ↓reduceIte] at hok; exact Bool.noConfusion (congrArg Prod.fst hok)
      · simp only [Bool.not_false, Bool.and_false, ↓reduceIte] at hok; exact Bool.noConfusion (congrArg Prod.fst hok)
      · simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        have hs701 := mul24SafePref_spec_sub (M0 := 201 * 8192) (by decide) (by decide) hr4.1 hr3.2.1 hp7_01_48 hls7_01
        have hs710 := mul24SafePref_spec_sub (M0 := 201 * 8192) (by decide) (by decide) hr4.2.1 hr3.1 hp7_10_48 hls7_10
        rw [hn7_eq] at hs701 hs710
        have ht7_00 : truncLow24S (201 * 16384) (mulSplitN Lc r4.1 r3.1).2 = word (2 ^ 24) (201 * 16384) (fun r => hsub (gk 4) (gk 3) Lc 0 0 (Lc + r)) := by
          rw [hm7_00.2]; exact truncLow24S_word_eq hn7_le _ (fun r hr => hp7_00 (Lc + r) (by omega))
        have ht701 : truncLow24S (201 * 16384) lo701 = word (2 ^ 24) (201 * 16384) (fun r => hsub (gk 4) (gk 3) Lc 0 1 r) := by
          rw [hs701.1]; exact truncLow24S_word_eq le_rfl _ hs701.2
        have ht710 : truncLow24S (201 * 16384) lo710 = word (2 ^ 24) (201 * 16384) (fun r => hsub (gk 4) (gk 3) Lc 1 0 r) := by
          rw [hs710.1]; exact truncLow24S_word_eq le_rfl _ hs710.2
        rw [add24SafeList_trunc (M0 := 201 * 8192)] at hok
        simp only [List.map_cons, List.map_nil, hn7_eq] at hok
        rcases hr71 : add24SafeList (mkMask24_48 (201 * 8192)) [truncLow24S (201 * 16384) (mulSplitN Lc r4.1 r3.1).2, truncLow24S (201 * 16384) lo701, truncLow24S (201 * 16384) lo710] with ⟨ok71, g7_1⟩
        rw [hr71] at hok; cases ok71
        · simp only [Bool.not_false, ↓reduceIte] at hok; exact Bool.noConfusion (congrArg Prod.fst hok)
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and] at hok
          have hfs71 := add24SafeList_spec (M0 := 201 * 8192) _ [fun r => hsub (gk 4) (gk 3) Lc 0 0 (Lc + r), fun r => hsub (gk 4) (gk 3) Lc 0 1 r, fun r => hsub (gk 4) (gk 3) Lc 1 0 r] g7_1 (by decide) (by rw [hn7_eq]; exact (List.Forall₂.cons ⟨ht7_00, fun r hr => hp7_00 (Lc + r) (by omega)⟩ (List.Forall₂.cons ⟨ht701, fun r hr => hs701.2 r hr⟩ (List.Forall₂.cons ⟨ht710, fun r hr => hs710.2 r hr⟩ List.Forall₂.nil)))) hr71
          rw [hn7_eq] at hfs71
          have heq71 : ∀ r < 201 * 16384, listFunSum [fun r => hsub (gk 4) (gk 3) Lc 0 0 (Lc + r), fun r => hsub (gk 4) (gk 3) Lc 0 1 r, fun r => hsub (gk 4) (gk 3) Lc 1 0 r] r = gk 7 (Lc * 1 + r) := by
            intro r hr; have hconv_eq := hconv7
            rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 4) (gk 3) 1 (by omega : r < Lc)]
            dsimp only [listFunSum]
            rw [ite_eq_right_iff.mpr (fun h => absurd h (by decide))]
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
            generalize hsub (gk 4) (gk 3) Lc = H_sub; ring
          have hc7_1 : g7_1 = word (2 ^ 24) (201 * 16384) (fun r => gk 7 (Lc * 1 + r)) ∧ ∀ r < 201 * 16384, gk 7 (Lc * 1 + r) < 2 ^ 24 :=
            ⟨hfs71.1.trans (word_congr heq71), fun r hr => by rw [← heq71 r hr]; exact hfs71.2 r hr⟩
          have hc8_0 : Chunk24 Lc (gk 8) 0 (mulLowN Lc r4.1 r4.1) := by
            refine ⟨?_, fun r hr => hbd8_24 _ (by omega)⟩
            rw [mulLowN_spec_sub hr4.1.1 hr4.1.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv Lc 0 0 k (gk 4) (gk 4)) (by rw [← hconv8]; exact hbd8_24 _ (by omega)))]
            apply word_congr; intro r hr; have hconv_eq := hconv8
            rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < Lc) (gk 4) (gk 4) 0 hr]
            rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
            generalize hsub (gk 4) (gk 4) Lc = H_sub; ring
          obtain ⟨hpq60, hpu6, hpl6, hst6_eq, hst7_eq, hst8_eq⟩ := hok
          have hpq60' := pq_of_full24 hpctx (by decide) hc6_0.1 hc6_0.2 hpq60.symm
          have hpu6' := pq_of_pref24 hpctx (by decide) (by decide) hc6_1 hpu6.symm
          have hpl6' := pq_of_pref24 hpctx (by decide) (by decide) hc6_1 hpl6.symm
          have hs6_1 := stream24_valid_of_splitRange (f := gk 6) (chunkLen := Lc) (nBlks := 632) (baseIdx := Lc * 1) (blockBins := 16384) (startBlk := 43) (count := 589) (by decide) (by decide) (by decide) (by decide) hc6_1.2
          rw [← hc6_1.1] at hs6_1; dsimp only at hs6_1
          have hs6_2 := stream24_valid_of_splitRange (f := gk 6) (chunkLen := 271 * 16384) (nBlks := 271) (baseIdx := Lc * 2) (blockBins := 16384) (startBlk := 0) (count := 271) rfl (by decide) (by decide) (by decide) hc6_2.2
          rw [← hc6_2.1] at hs6_2; dsimp only at hs6_2
          have hst6_v : Mac47.StreamProfile.Stream24.Valid (gk 6) ⟨16384, st6Base, st6⟩ := by
            rw [← hst6_eq]
            apply stream24_valid_append (n1 := 589) (n2 := 271) (by decide)
            · refine ⟨hs6_1.1, fun k hk => ?_⟩
              rw [hs6_1.2 k hk]; apply word_congr; intro r _; apply congrArg (gk 6); dsimp [st6Base, Lc, R]; omega
            · refine ⟨hs6_2.1, fun k hk => ?_⟩
              rw [hs6_2.2 k hk]; apply word_congr; intro r _; apply congrArg (gk 6); dsimp [st6Base, Lc, R]; omega
            · intro i hlo hhi
              by_cases hi1 : i < Lc * 2
              · have h := hc6_1.2 (i - Lc * 1) (by dsimp [st6Base, Lc, R] at *; omega)
                rwa [show Lc * 1 + (i - Lc * 1) = i by dsimp [st6Base, Lc, R] at *; omega] at h
              · have h := hc6_2.2 (i - Lc * 2) (by dsimp [st6Base, Lc, R] at *; omega)
                rwa [show Lc * 2 + (i - Lc * 2) = i by dsimp [st6Base, Lc, R] at *; omega] at h
          have hst6_len : st6.length = 860 := by rw [← hst6_eq, List.length_append, hs6_1.1, hs6_2.1]
          have hs7_0 := stream24_valid_of_splitRange (f := gk 7) (chunkLen := Lc) (nBlks := 632) (baseIdx := Lc * 0) (blockBins := 16384) (startBlk := 0) (count := 632) (by decide) (by decide) (by decide) (by decide) hc7_0.2
          rw [← hc7_0.1] at hs7_0; dsimp only at hs7_0
          have hs7_1 := stream24_valid_of_splitRange (f := gk 7) (chunkLen := 201 * 16384) (nBlks := 201) (baseIdx := Lc * 1) (blockBins := 16384) (startBlk := 0) (count := 201) rfl (by decide) (by decide) (by decide) hc7_1.2
          rw [← hc7_1.1] at hs7_1; dsimp only at hs7_1
          have hst7_v : Mac47.StreamProfile.Stream24.Valid (gk 7) ⟨16384, st7Base, st7⟩ := by
            rw [← hst7_eq]
            apply stream24_valid_append (n1 := 632) (n2 := 201) (by decide)
            · refine ⟨hs7_0.1, fun k hk => ?_⟩
              rw [hs7_0.2 k hk]; apply word_congr; intro r _; apply congrArg (gk 7); dsimp [st7Base, Lc, R]; omega
            · refine ⟨hs7_1.1, fun k hk => ?_⟩
              rw [hs7_1.2 k hk]; apply word_congr; intro r _; apply congrArg (gk 7); dsimp [st7Base, Lc, R]; omega
            · intro i hlo hhi
              by_cases hi0 : i < Lc
              · have h := hc7_0.2 i hi0
                simpa only [Nat.mul_zero, Nat.zero_add] using h
              · have h := hc7_1.2 (i - Lc * 1) (by dsimp [st7Base, Lc, R] at *; omega)
                rwa [show Lc * 1 + (i - Lc * 1) = i by dsimp [st7Base, Lc, R] at *; omega] at h
          have hst7_len : st7.length = 833 := by rw [← hst7_eq, List.length_append, hs7_0.1, hs7_1.1]
          have hst8 := stream24_valid_of_1 (f := gk 8) (chunkLen := Lc) (nBlks := 632) (c := 0) (blockBins := 16384) (startBlk := 0) (count := 130) (by decide) (by decide) (by decide) (by decide) hc8_0
          have hb8 : Lc * 0 + 0 * 16384 = st8Base := by decide
          dsimp only at hst8; rw [hb8, hst8_eq] at hst8
          exact ⟨hpq60', hpu6', hpl6', hst6_v, hst6_len, hst7_v, hst7_len, hst8.1, hst8.2⟩

theorem computeCoarseStreams_sound {pctx : Mac47.ProfileCtxMod.ProfileCtx} (hpctx : pctx.Valid) {g0 g1 g2 : ℕ}
    (h0 : Chunk24 Lc (gk 1) 0 g0) (h1 : Chunk24 Lc (gk 1) 1 g1) (h2 : Chunk24 Lc (gk 1) 2 g2)
    (hbd2 : ∀ k < 3 * Lc, gk 2 k < 2 ^ 24) (hbd3 : ∀ k < 3 * Lc, gk 3 k < 2 ^ 24) (hbd4 : ∀ k < 3 * Lc, gk 4 k < 2 ^ 24)
    (hbd6_24 : ∀ k < 2 * Lc, gk 6 k < 2 ^ 24)
    (hp6_02_48 : ∀ k < 2 * Lc, hsub (gk 3) (gk 3) Lc 0 2 k < 2 ^ 48)
    (hp6_11_48 : ∀ k < 2 * Lc, hsub (gk 3) (gk 3) Lc 1 1 k < 2 ^ 48)
    (hbd7_24 : ∀ k < 1 * Lc, gk 7 k < 2 ^ 24)
    (hp7_01_48 : ∀ k < 2 * Lc, hsub (gk 4) (gk 3) Lc 0 1 k < 2 ^ 48)
    (hp7_10_48 : ∀ k < 2 * Lc, hsub (gk 4) (gk 3) Lc 1 0 k < 2 ^ 48)
    (hbd8_24 : ∀ k < 1 * Lc, gk 8 k < 2 ^ 24)
    (hp6_01 : ∀ k < 2 * Lc, hsub (gk 3) (gk 3) Lc 0 1 k < 2 ^ 24)
    (hp7_00 : ∀ k < 2 * Lc, hsub (gk 4) (gk 3) Lc 0 0 k < 2 ^ 24)
    {pq6_0 pref6Up pref6Lo : ℕ × ℕ} {st6 st7 st8 : List ℕ}
    (hok : computeCoarseStreams pctx (mkMask24_48 (Lc / 2)) g0 g1 g2 = (true, pq6_0, pref6Up, pref6Lo, st6, st7, st8)) :
    (pq6_0.1 = ∑ r ∈ range Lc, gk 6 (Lc * 0 + r) ∧ pq6_0.2 = ∑ r ∈ range Lc, r * gk 6 (Lc * 0 + r)) ∧
    (pref6Up.1 = ∑ r ∈ range (initPos6Up - 1 * Lc), gk 6 (Lc * 1 + r) ∧ pref6Up.2 = ∑ r ∈ range (initPos6Up - 1 * Lc), r * gk 6 (Lc * 1 + r)) ∧
    (pref6Lo.1 = ∑ r ∈ range (initPos6Lo - 1 * Lc), gk 6 (Lc * 1 + r) ∧ pref6Lo.2 = ∑ r ∈ range (initPos6Lo - 1 * Lc), r * gk 6 (Lc * 1 + r)) ∧
    Mac47.StreamProfile.Stream24.Valid (gk 6) ⟨16384, st6Base, st6⟩ ∧ st6.length = 860 ∧
    Mac47.StreamProfile.Stream24.Valid (gk 7) ⟨16384, st7Base, st7⟩ ∧ st7.length = 833 ∧
    Mac47.StreamProfile.Stream24.Valid (gk 8) ⟨16384, st8Base, st8⟩ ∧ st8.length = 130 := by
  have hr2 := computeG2_sound h0 h1 h2 hbd2
  have hr3 := computeG3_sound hr2.1 hr2.2.1 hr2.2.2 h0 h1 h2 hbd3
  have hr4 := computeG4_sound hr2.1 hr2.2.1 hr2.2.2 hbd4
  exact computeCoarseStreamsBody_sound hpctx hr3 hr4 hbd6_24 hp6_02_48 hp6_11_48 hbd7_24 hp7_01_48 hp7_10_48 hbd8_24 hp6_01 hp7_00 hok

theorem s2_coarse_v :
    (s2_coarse.val.2.1.1 = ∑ r ∈ range Lc, gk 6 (Lc * 0 + r) ∧ s2_coarse.val.2.1.2 = ∑ r ∈ range Lc, r * gk 6 (Lc * 0 + r)) ∧
    (s2_coarse.val.2.2.1.1 = ∑ r ∈ range (initPos6Up - 1 * Lc), gk 6 (Lc * 1 + r) ∧ s2_coarse.val.2.2.1.2 = ∑ r ∈ range (initPos6Up - 1 * Lc), r * gk 6 (Lc * 1 + r)) ∧
    (s2_coarse.val.2.2.2.1.1 = ∑ r ∈ range (initPos6Lo - 1 * Lc), gk 6 (Lc * 1 + r) ∧ s2_coarse.val.2.2.2.1.2 = ∑ r ∈ range (initPos6Lo - 1 * Lc), r * gk 6 (Lc * 1 + r)) ∧
    Mac47.StreamProfile.Stream24.Valid (gk 6) ⟨16384, st6Base, s2_coarse.val.2.2.2.2.1⟩ ∧ s2_coarse.val.2.2.2.2.1.length = 860 ∧
    Mac47.StreamProfile.Stream24.Valid (gk 7) ⟨16384, st7Base, s2_coarse.val.2.2.2.2.2.1⟩ ∧ s2_coarse.val.2.2.2.2.2.1.length = 833 ∧
    Mac47.StreamProfile.Stream24.Valid (gk 8) ⟨16384, st8Base, s2_coarse.val.2.2.2.2.2.2⟩ ∧ s2_coarse.val.2.2.2.2.2.2.length = 130 := by
  have hcb := ok_cb_coarse_all.down; simp only [Bool.and_eq_true] at hcb
  have hcp := checkCoarseProfsBody_spec ok_coarse_profs.down
  have hbd2 : ∀ k < 3 * Lc, gk 2 k < 2 ^ 24 := fun k hk => by rw [show (2 : ℕ) = 1 + 1 from rfl, gk_add]; exact conv_of_checkBands_lim (2 ^ 24) psG1_valid psG1_valid (Or.inl (by decide)) (Or.inl (by decide)) hcb.1.1.1.1.1.1.1.1.1.1.1 k (by dsimp [Lc, LP] at *; omega)
  have hr2 := computeG2_sound g1_0_c24 g1_1_c24 g1_2_c24 hbd2
  have hp2_0 := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) hr2.1 hcp.1
  have hp2_1 := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) hr2.2.1 hcp.2.1
  have hp2_2 := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) hr2.2.2 hcp.2.2.1
  have hpsG2 : profileListValid (gk 2) (3 * 79) psG2 := profileListValid_append_chunk (by decide) (profileListValid_append_chunk (by decide) (profileListValid_of_chunk0 hp2_0) hp2_1) hp2_2
  have hbd3 : ∀ k < 3 * Lc, gk 3 k < 2 ^ 24 := fun k hk => by rw [show (3 : ℕ) = 2 + 1 from rfl, gk_add]; exact conv_of_checkBands_lim (2 ^ 24) hpsG2 psG1_valid (Or.inl (by decide)) (Or.inl (by decide)) hcb.1.1.1.1.1.1.1.1.1.1.2 k (by dsimp [Lc, LP] at *; omega)
  have hbd4 : ∀ k < 3 * Lc, gk 4 k < 2 ^ 24 := fun k hk => by rw [show (4 : ℕ) = 2 + 2 from rfl, gk_add]; exact conv_of_checkBands_lim (2 ^ 24) hpsG2 hpsG2 (Or.inl (by decide)) (Or.inl (by decide)) hcb.1.1.1.1.1.1.1.1.1.2 k (by dsimp [Lc, LP] at *; omega)
  have hr3 := computeG3_sound hr2.1 hr2.2.1 hr2.2.2 g1_0_c24 g1_1_c24 g1_2_c24 hbd3
  have hr4 := computeG4_sound hr2.1 hr2.2.1 hr2.2.2 hbd4
  have hp3_0 := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) hr3.1 hcp.2.2.2.1
  have hp3_1 := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) hr3.2.1 hcp.2.2.2.2.1
  have hp3_2 := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) hr3.2.2 hcp.2.2.2.2.2.1
  have hpsG3 : profileListValid (gk 3) (3 * 79) psG3 := profileListValid_append_chunk (by decide) (profileListValid_append_chunk (by decide) (profileListValid_of_chunk0 hp3_0) hp3_1) hp3_2
  have hp4_0 := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) hr4.1 hcp.2.2.2.2.2.2.1
  have hp4_1 := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) hr4.2.1 hcp.2.2.2.2.2.2.2.1
  have hp4_2 := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) hr4.2.2 hcp.2.2.2.2.2.2.2.2
  have hpsG4 : profileListValid (gk 4) (3 * 79) psG4 := profileListValid_append_chunk (by decide) (profileListValid_append_chunk (by decide) (profileListValid_of_chunk0 hp4_0) hp4_1) hp4_2
  have hbd6_24 : ∀ k < 2 * Lc, gk 6 k < 2 ^ 24 := fun k hk => by rw [show (6 : ℕ) = 3 + 3 from rfl, gk_add]; exact conv_of_checkBands_lim (2 ^ 24) hpsG3 hpsG3 (Or.inl (by decide)) (Or.inl (by decide)) hcb.1.1.1.1.1.1.1.1.2 k (by dsimp [Lc, LP] at *; omega)
  have hp6_02_48 := pair_sub_bound_lim (2 ^ 48) (by decide) hp3_0 hp3_2 hcb.1.1.1.1.1.1.1.2
  have hp6_11_48 := pair_sub_bound_lim (2 ^ 48) (by decide) hp3_1 hp3_1 hcb.1.1.1.1.1.1.2
  have hbd7_24 : ∀ k < 1 * Lc, gk 7 k < 2 ^ 24 := fun k hk => by rw [show (7 : ℕ) = 4 + 3 from rfl, gk_add]; exact conv_of_checkBands_lim (2 ^ 24) hpsG4 hpsG3 (Or.inl (by decide)) (Or.inl (by decide)) hcb.1.1.1.1.1.2 k (by dsimp [Lc, LP] at *; omega)
  have hp7_01_48 := pair_sub_bound_lim (2 ^ 48) (by decide) hp4_0 hp3_1 hcb.1.1.1.1.2
  have hp7_10_48 := pair_sub_bound_lim (2 ^ 48) (by decide) hp4_1 hp3_0 hcb.1.1.1.2
  have hbd8_24 : ∀ k < 1 * Lc, gk 8 k < 2 ^ 24 := fun k hk => by rw [show (8 : ℕ) = 4 + 4 from rfl, gk_add]; exact conv_of_checkBands_lim (2 ^ 24) hpsG4 hpsG4 (Or.inl (by decide)) (Or.inl (by decide)) hcb.1.1.2 k (by dsimp [Lc, LP] at *; omega)
  have hp6_01 := pair_sub_bound (by decide) hp3_0 hp3_1 hcb.1.2
  have hp7_00 := pair_sub_bound (by decide) hp4_0 hp3_0 hcb.2
  have hok : computeCoarseStreams cachedProfileCtx.val (mkMask24_48 (Lc / 2)) baseData.g1_0 baseData.g1_1 baseData.g1_2 = (true, s2_coarse.val.2.1, s2_coarse.val.2.2.1, s2_coarse.val.2.2.2.1, s2_coarse.val.2.2.2.2.1, s2_coarse.val.2.2.2.2.2.1, s2_coarse.val.2.2.2.2.2.2) :=
    (congrArg (fun m => computeCoarseStreams cachedProfileCtx.val m baseData.g1_0 baseData.g1_1 baseData.g1_2) cachedM24Lc.property.symm).trans ((dropSeq2 s2_coarse.property).symm.trans (prod_true_eq rfl))
  exact computeCoarseStreams_sound cachedProfileCtx_valid g1_0_c24 g1_1_c24 g1_2_c24 hbd2 hbd3 hbd4 hbd6_24 hp6_02_48 hp6_11_48 hbd7_24 hp7_01_48 hp7_10_48 hbd8_24 hp6_01 hp7_00 hok


end Mac47.Exec2
end
