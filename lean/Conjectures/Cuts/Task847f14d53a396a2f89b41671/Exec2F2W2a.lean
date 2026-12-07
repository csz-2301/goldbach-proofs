import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F2W1

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

def computeF2W2a (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : ℕ) : ℕ × ℕ :=
  let p0_7_hi := mulHighN L w0 w7
  let p1_6_hi := mulHighN L w1 w6
  let p2_5_hi := mulHighN L w2 w5
  let p3_4_hi := mulHighN L w3 w4
  let car_7 := 2 * p0_7_hi + 2 * p1_6_hi + 2 * p2_5_hi + 2 * p3_4_hi
  let m0_8 := mulSplitN L w0 w8
  let m1_7 := mulSplitN L w1 w7
  let m2_6 := mulSplitN L w2 w6
  let m3_5 := mulSplitN L w3 w5
  let m4_4 := mulSplitN L w4 w4
  let out_8 := 2 * m0_8.1 + 2 * m1_7.1 + 2 * m2_6.1 + 2 * m3_5.1 + m4_4.1 + car_7
  let car_8 := 2 * m0_8.2 + 2 * m1_7.2 + 2 * m2_6.2 + 2 * m3_5.2 + m4_4.2
  let m0_9_lo := mulLowN L w0 w9
  let m1_8_lo := mulLowN L w1 w8
  let m2_7_lo := mulLowN L w2 w7
  let m3_6_lo := mulLowN L w3 w6
  let m4_5_lo := mulLowN L w4 w5
  let out_9 := 2 * m0_9_lo + 2 * m1_8_lo + 2 * m2_7_lo + 2 * m3_6_lo + 2 * m4_5_lo + car_8
  (out_8, out_9)

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f2_w2a : {v : ℕ × ℕ // v = seqVal2 f2_w1.val (computeF2W2a baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
def f2_8 : ℕ := f2_w2a.val.1
def f2_9 : ℕ := f2_w2a.val.2
def f2_8_ps : List (ℕ × ℕ) := [(15607036, 200), (15794477, 190), (15986327, 198), (16179518, 196), (16374031, 204), (16572867, 208), (16771334, 200), (16975111, 210), (17180363, 210), (17387209, 210), (17597344, 214), (17810018, 226), (18024879, 216), (18241634, 226), (18462646, 232), (18687021, 226), (18909274, 234), (19139705, 224), (19371783, 232), (19602503, 234), (19841253, 246), (20079891, 244), (20321927, 260), (20567824, 238), (20816603, 244), (21066667, 256), (21321345, 250), (21579161, 260), (21839587, 262), (22102633, 254), (22369093, 258), (22638743, 270), (22911711, 266), (23187988, 268), (23468347, 278), (23751923, 272), (24037440, 284), (24327209, 270), (24621325, 274), (24918724, 280), (25218369, 314), (25523038, 288), (25830501, 286), (26140635, 292), (26457826, 292), (26776020, 300), (27098433, 302), (27426510, 304), (27756198, 310), (28089418, 314), (28430543, 310), (28772220, 346), (29117557, 334), (29471154, 328), (29825473, 336), (30184119, 342), (30550014, 326), (30914849, 344), (31288885, 336), (31666629, 342), (32049148, 354), (32432876, 366), (32824755, 352), (33220725, 352), (33619803, 364), (34025435, 372), (34435998, 370), (34848825, 372), (35271626, 368), (35694472, 382), (36124181, 384), (36560916, 404), (37001000, 396), (37445425, 400), (37896985, 402), (38353061, 410), (38815424, 410), (39283475, 412), (39756106, 420), (40233846, 422), (40718951, 432), (41210377, 432), (41704856, 434), (42207546, 446), (42715370, 458), (43230021, 456), (43750297, 460), (44276017, 458), (44809755, 472), (45350799, 464), (45894831, 472), (46447524, 482), (47004371, 478), (47575594, 474), (48143592, 484), (48725738, 514), (49309447, 512), (49903425, 530), (50505762, 506), (51110644, 508), (51726674, 516), (52351270, 530), (52977586, 526), (53617017, 538), (54261814, 550), (54914324, 552), (55574088, 550), (56243645, 556), (56920074, 562), (57604711, 580), (58299295, 574), (58996907, 582), (59707788, 596), (60427452, 596), (61152983, 604), (61888830, 624), (62632283, 614), (63384764, 616), (64148292, 624), (64917816, 628), (65700842, 626), (66489607, 650), (67289878, 672), (68097222, 664), (68916686, 704), (69744785, 678), (70583758, 672), (71430578, 690), (72291897, 712), (73158875, 720), (74038657, 710), (74928224, 718), (75828203, 750), (76740920, 742), (77662748, 742), (78595226, 748), (79539958, 764), (80496206, 754), (81463808, 766), (82439662, 780), (83433739, 794), (84433964, 786), (85448738, 802), (86476841, 814), (87514485, 818), (88565971, 840), (89631238, 854), (90704934, 842), (91794704, 862), (92900333, 878), (94014435, 880), (95142793, 878), (96285653, 896), (97443070, 902), (98610942, 910), (99796322, 920), (100997465, 938), (102205432, 948)]
def f2_8_pq : ℕ × ℕ := (7300058276, 98099319431155218)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def f2_8_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 (seqVal2 f2_w2a.val f2_8) f2_8_ps = (true, f2_8_pq)) := ⟨by decide +kernel⟩
def f2_9_ps : List (ℕ × ℕ) := [(103435330, 960), (104678277, 968), (105932909, 978), (107204414, 1000), (108495317, 988), (109792983, 1008), (111114791, 1004), (112446288, 1028), (113798846, 1068), (115160186, 1062), (116546301, 1060), (117944397, 1096), (119361018, 1094), (120793762, 1094), (122240606, 1120), (123708397, 1122), (125193754, 1130), (126694400, 1148), (128217282, 1180), (129754444, 1178), (131312823, 1190), (132887799, 1212), (134482121, 1208), (136095751, 1214), (137726527, 1238), (139381286, 1258), (141051727, 1284), (142745370, 1282), (144458147, 1300), (146188680, 1326), (147945537, 1318), (149718514, 1344), (151513147, 1360), (153333824, 1358), (155170172, 1398), (157029833, 1396), (158915531, 1432), (160820550, 1426), (162749093, 1440), (164700550, 1446), (166674955, 1478), (168673557, 1502), (170697219, 1544), (172744430, 1536), (174812968, 1556), (176911389, 1578), (179032240, 1632), (181178825, 1596), (183349150, 1614), (185546515, 1644), (187772743, 1656), (190023728, 1688), (192299926, 1688), (194607287, 1702), (196937674, 1726), (199298054, 1730), (201687016, 1770), (204106782, 1786), (206549967, 1808), (209025016, 1828), (211530129, 1830), (214067158, 1868), (216627154, 1916), (219229038, 1892), (221853774, 1928), (224510029, 1946), (227202767, 1962), (229923648, 1980), (232675862, 2030), (235467448, 2048), (238287903, 2068), (241140066, 2096), (244030540, 2114), (246953618, 2134), (249909237, 2232), (252906632, 2182), (255933221, 2242), (258998305, 2260), (262103415, 2288), (265238510, 2286), (268415994, 2310), (271633845, 2318), (274882641, 2350), (278176953, 2372), (281506696, 2402), (284878295, 2440), (288287900, 2492), (291740383, 2528), (295234343, 2508), (298768184, 2532), (302347337, 2602), (305964626, 2594), (309626147, 2638), (313336974, 2666), (317087419, 2712), (320880290, 2704), (324722103, 2808), (328609973, 2788), (332540583, 2822), (336526020, 2876), (340549645, 2866), (344629277, 2924), (348750892, 2976), (352925283, 2984), (357145997, 3010), (361424171, 3078), (365750260, 3134), (370122412, 3106), (374552807, 3156), (379034182, 3172), (383571263, 3220), (388159461, 3274), (392805655, 3318), (397502409, 3312), (402257521, 3368), (407071739, 3400), (411941512, 3476), (416868215, 3494), (421859076, 3522), (426900713, 3574), (432010107, 3628), (437174043, 3636), (442407243, 3738), (447696797, 3724), (453050621, 3792), (458468569, 3832), (463954689, 3872), (469501035, 3894), (475115257, 3946), (480797149, 3984), (486547478, 4040), (492363562, 4084), (498251730, 4144), (504212738, 4172), (510237365, 4212), (516339642, 4270), (522515333, 4302), (528758207, 4380), (535081310, 4398), (541481168, 4478), (547947404, 4584), (554501749, 4564), (561134454, 4644), (567835816, 4690), (574623334, 4722), (581494898, 4842), (588445307, 4864), (595479880, 4894), (602593171, 4940), (609798099, 5034), (617083343, 5038), (624460331, 5152), (631922737, 5232), (639473998, 5252), (647115587, 5316), (654847019, 5368), (662672804, 5408), (670590977, 5516)]
def f2_9_pq : ℕ × ℕ := (48058232726, 645112941295148612)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def f2_9_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 (seqVal2 f2_8_box f2_9) f2_9_ps = (true, f2_9_pq)) := ⟨by decide +kernel⟩

-- ==================== Theorems ====================
theorem computeF2W2a_sound {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : ℕ}
    (hw0 : Chunk24 L (fk 1) 0 w0)
    (hw1 : Chunk24 L (fk 1) 1 w1)
    (hw2 : Chunk24 L (fk 1) 2 w2)
    (hw3 : Chunk24 L (fk 1) 3 w3)
    (hw4 : Chunk24 L (fk 1) 4 w4)
    (hw5 : Chunk24 L (fk 1) 5 w5)
    (hw6 : Chunk24 L (fk 1) 6 w6)
    (hw7 : Chunk24 L (fk 1) 7 w7)
    (hw8 : Chunk24 L (fk 1) 8 w8)
    (hw9 : Chunk24 L (fk 1) 9 w9)
    (hbd : ∀ k < 10 * L, (fk 2) k < 2 ^ 24) :
    let r := computeF2W2a w0 w1 w2 w3 w4 w5 w6 w7 w8 w9
    Chunk24 L (fk 2) 8 r.1 ∧ Chunk24 L (fk 2) 9 r.2 := by
  dsimp only; generalize hreq : computeF2W2a w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 = res; unfold computeF2W2a at hreq; dsimp only at hreq; rw [← hreq]; try dsimp only
  have hconv_eq : ∀ k, (fk 2) k = M847f.Const.conv (fk 1) (fk 1) k := fun k => by rw [show (2 : ℕ) = 1 + 1 from rfl, fk_add]
  have hbd_sub : ∀ a b, a + b ≤ 9 → ∀ k < 2 * L, a + b < 9 ∨ k < L → hsub (fk 1) (fk 1) L a b k < 2 ^ 24 := by
    intro a b hab k hk hlim
    have hlt : L * (a + b) + k < 10 * L := by
      rw [Nat.mul_comm L (a + b)]
      rcases hlim with hlt1 | hlt2
      · have h1 : (a + b + 2) * L ≤ (10) * L := Nat.mul_le_mul_right L (by omega)
        rw [Nat.add_mul] at h1; omega
      · have h1 : (a + b + 1) * L ≤ (10) * L := Nat.mul_le_mul_right L (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact lt_of_le_of_lt (hsub_le_conv L a b k (fk 1) (fk 1)) (by rw [← hconv_eq]; exact hbd _ hlt)
  have hhi_0_7 := mulHighN_spec_sub hw0.1 hw7.1 (fun k hk => hbd_sub 0 7 (by omega) k hk (Or.inl (by omega)))
  have hhi_1_6 := mulHighN_spec_sub hw1.1 hw6.1 (fun k hk => hbd_sub 1 6 (by omega) k hk (Or.inl (by omega)))
  have hhi_2_5 := mulHighN_spec_sub hw2.1 hw5.1 (fun k hk => hbd_sub 2 5 (by omega) k hk (Or.inl (by omega)))
  have hhi_3_4 := mulHighN_spec_sub hw3.1 hw4.1 (fun k hk => hbd_sub 3 4 (by omega) k hk (Or.inl (by omega)))
  have hsp_0_8 := mulSplitN_spec_sub hw0.1 hw8.1 (fun k hk => hbd_sub 0 8 (by omega) k hk (Or.inl (by omega)))
  have hsp_1_7 := mulSplitN_spec_sub hw1.1 hw7.1 (fun k hk => hbd_sub 1 7 (by omega) k hk (Or.inl (by omega)))
  have hsp_2_6 := mulSplitN_spec_sub hw2.1 hw6.1 (fun k hk => hbd_sub 2 6 (by omega) k hk (Or.inl (by omega)))
  have hsp_3_5 := mulSplitN_spec_sub hw3.1 hw5.1 (fun k hk => hbd_sub 3 5 (by omega) k hk (Or.inl (by omega)))
  have hsp_4_4 := mulSplitN_spec_sub hw4.1 hw4.1 (fun k hk => hbd_sub 4 4 (by omega) k hk (Or.inl (by omega)))
  have hlo_0_9 := mulLowN_spec_sub hw0.1 hw9.1 (fun k hk => hbd_sub 0 9 (by omega) k (by omega) (Or.inr hk))
  have hlo_1_8 := mulLowN_spec_sub hw1.1 hw8.1 (fun k hk => hbd_sub 1 8 (by omega) k (by omega) (Or.inr hk))
  have hlo_2_7 := mulLowN_spec_sub hw2.1 hw7.1 (fun k hk => hbd_sub 2 7 (by omega) k (by omega) (Or.inr hk))
  have hlo_3_6 := mulLowN_spec_sub hw3.1 hw6.1 (fun k hk => hbd_sub 3 6 (by omega) k (by omega) (Or.inr hk))
  have hlo_4_5 := mulLowN_spec_sub hw4.1 hw5.1 (fun k hk => hbd_sub 4 5 (by omega) k (by omega) (Or.inr hk))
  refine ⟨?_, ?_⟩
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hhi_0_7, hhi_1_6, hhi_2_5, hhi_3_4, hsp_0_8.1, hsp_1_7.1, hsp_2_6.1, hsp_3_5.1, hsp_4_4.1]
    try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 8 hr]
    rw [if_neg (by decide : (8 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 1) L 5 3 r, hsub_sym (fk 1) L 6 2 r, hsub_sym (fk 1) L 7 1 r, hsub_sym (fk 1) L 8 0 r, hsub_sym (fk 1) L 4 3 (L + r), hsub_sym (fk 1) L 5 2 (L + r), hsub_sym (fk 1) L 6 1 (L + r), hsub_sym (fk 1) L 7 0 (L + r)]
    generalize hsub (fk 1) (fk 1) L = H_sub; try ring
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hsp_0_8.2, hsp_1_7.2, hsp_2_6.2, hsp_3_5.2, hsp_4_4.2, hlo_0_9, hlo_1_8, hlo_2_7, hlo_3_6, hlo_4_5]
    try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 9 hr]
    rw [if_neg (by decide : (9 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 1) L 5 4 r, hsub_sym (fk 1) L 6 3 r, hsub_sym (fk 1) L 7 2 r, hsub_sym (fk 1) L 8 1 r, hsub_sym (fk 1) L 9 0 r, hsub_sym (fk 1) L 5 3 (L + r), hsub_sym (fk 1) L 6 2 (L + r), hsub_sym (fk 1) L 7 1 (L + r), hsub_sym (fk 1) L 8 0 (L + r)]
    generalize hsub (fk 1) (fk 1) L = H_sub; try ring

theorem f2_w2a_v : Chunk24 L (fk 2) 8 f2_w2a.val.1 ∧ Chunk24 L (fk 2) 9 f2_w2a.val.2 := by
  have h := computeF2W2a_sound h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 h1_8_c24 h1_9_c24 (fun k hk => fk2_lt24_13 k (by omega))
  rwa [← (dropSeq2 f2_w2a.property)] at h
theorem f2_8_v : Chunk24 L (fk 2) 8 f2_8 := f2_w2a_v.1
theorem f2_9_v : Chunk24 L (fk 2) 9 f2_9 := f2_w2a_v.2
theorem f2_8_ppq : chunkProfileValid L 158 (fk 2) 8 f2_8_ps ∧ f2_8_pq.1 = ∑ r ∈ range L, fk 2 (L * 8 + r) ∧ f2_8_pq.2 = ∑ r ∈ range L, r * fk 2 (L * 8 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f2_8_v f2_8_box.down
theorem f2_9_ppq : chunkProfileValid L 158 (fk 2) 9 f2_9_ps ∧ f2_9_pq.1 = ∑ r ∈ range L, fk 2 (L * 9 + r) ∧ f2_9_pq.2 = ∑ r ∈ range L, r * fk 2 (L * 9 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f2_9_v f2_9_box.down


end M847f.Exec2
end
