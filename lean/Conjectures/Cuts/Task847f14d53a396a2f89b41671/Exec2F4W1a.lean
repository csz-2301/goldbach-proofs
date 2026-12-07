import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F4W0

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

def computeF4W1a (w0 w1 w2 w3 w4 w5 : ℕ) : ℕ × ℕ :=
  let p0_3_hi := mulHighN L w0 w3
  let p1_2_hi := mulHighN L w1 w2
  let car_3 := 2 * p0_3_hi + 2 * p1_2_hi
  let m0_4 := mulSplitN L w0 w4
  let m1_3 := mulSplitN L w1 w3
  let m2_2 := mulSplitN L w2 w2
  let out_4 := 2 * m0_4.1 + 2 * m1_3.1 + m2_2.1 + car_3
  let car_4 := 2 * m0_4.2 + 2 * m1_3.2 + m2_2.2
  let m0_5_lo := mulLowN L w0 w5
  let m1_4_lo := mulLowN L w1 w4
  let m2_3_lo := mulLowN L w2 w3
  let out_5 := 2 * m0_5_lo + 2 * m1_4_lo + 2 * m2_3_lo + car_4
  (out_4, out_5)

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_w1a : {v : ℕ × ℕ // v = seqVal2 f4_w0.val (computeF4W1a f2_0 f2_1 f2_2 f2_3 f2_4 f2_5)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
def f4_4 : ℕ := f4_w1a.val.1
def f4_5 : ℕ := f4_w1a.val.2
def f4_4_ps : List (ℕ × ℕ) := [(6741708, 528), (6841687, 420), (6940094, 444), (7048670, 408), (7157978, 492), (7261114, 540), (7373422, 420), (7477304, 444), (7591250, 504), (7702352, 480), (7822746, 528), (7935826, 504), (8060228, 540), (8179190, 456), (8287128, 504), (8430772, 528), (8556699, 480), (8671244, 444), (8812960, 720), (8943334, 576), (9071296, 468), (9212544, 492), (9337808, 480), (9490615, 528), (9633150, 480), (9767992, 528), (9916220, 540), (10064508, 576), (10213176, 576), (10371142, 504), (10525284, 576), (10673346, 552), (10836094, 624), (11005697, 516), (11163542, 564), (11329795, 576), (11489448, 516), (11670568, 600), (11835774, 552), (12018759, 552), (12197238, 516), (12375954, 564), (12562644, 588), (12746534, 588), (12937030, 672), (13130629, 552), (13327544, 588), (13513734, 648), (13725560, 696), (13922684, 600), (14139732, 624), (14332872, 612), (14546706, 576), (14778111, 720), (14981040, 648), (15212716, 600), (15436088, 768), (15655202, 696), (15884692, 792), (16129497, 684), (16367906, 624), (16605908, 636), (16862072, 660), (17091246, 624), (17356839, 708), (17606548, 708), (17873002, 732), (18126308, 672), (18405365, 648), (18674092, 696), (18942800, 744), (19229398, 720), (19513846, 660), (19793860, 712), (20073717, 768), (20395804, 792), (20679608, 708), (20986350, 792), (21291898, 744), (21609346, 672), (21929736, 732), (22246005, 780), (22582680, 744), (22902364, 780), (23241407, 816), (23576346, 864), (23938582, 732), (24275402, 804), (24635542, 792), (25003988, 876), (25356594, 756), (25743329, 804), (26114958, 816), (26484040, 912), (26875372, 984), (27295420, 876), (27661418, 864), (28082868, 984), (28491870, 792), (28894422, 888), (29337051, 828), (29762482, 876), (30197945, 924), (30634102, 912), (31081448, 924), (31536156, 936), (31986258, 852), (32465258, 936), (32936374, 876), (33421472, 900), (33905689, 1008), (34395554, 936), (34899769, 960), (35405060, 864), (35927318, 912), (36442048, 984), (36982389, 1020), (37507784, 984), (38064256, 1020), (38618506, 972), (39169687, 1020), (39759946, 1068), (40307956, 972), (40915090, 1080), (41510259, 1128), (42109846, 1008), (42702536, 1080), (43363184, 1080), (43959852, 1104), (44605536, 1236), (45259154, 1116), (45907413, 1332), (46576418, 1104), (47243510, 1236), (47936425, 1128), (48629935, 1140), (49335436, 1416), (50059604, 1128), (50778493, 1188), (51517628, 1176), (52257308, 1224), (53005374, 1176), (53770468, 1236), (54574848, 1236), (55330652, 1236), (56149982, 1224), (56938388, 1296), (57789297, 1248), (58629252, 1236), (59438582, 1404), (60324862, 1356), (61199910, 1272), (62057232, 1308), (62971439, 1464), (63904488, 1536), (64773604, 1344), (65749825, 1464), (66694104, 1344)]
def f4_4_pq : ℕ × ℕ := (4172531369, 58462403359352832)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def f4_4_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 (seqVal2 f4_w1a.val f4_4) f4_4_ps = (true, f4_4_pq)) := ⟨by decide +kernel⟩
def f4_5_ps : List (ℕ × ℕ) := [(67631416, 1572), (68628792, 1380), (69598256, 1372), (70615496, 1428), (71620239, 1464), (72661442, 1536), (73694086, 1464), (74763579, 1464), (75838952, 1608), (76944938, 1620), (78028368, 1524), (79165503, 1572), (80300044, 1692), (81440464, 1536), (82617322, 1644), (83791100, 1716), (85020572, 1560), (86247094, 1632), (87456502, 1620), (88738673, 1740), (89989627, 1632), (91286088, 1716), (92604862, 1644), (93937368, 1836), (95244118, 1716), (96656608, 1692), (98034850, 1776), (99428662, 1740), (100836606, 1776), (102292418, 1848), (103776126, 1860), (105233002, 1972), (106742951, 1860), (108291968, 1896), (109824554, 1896), (111397936, 1908), (112992733, 1936), (114608018, 2004), (116260042, 1936), (117903782, 1968), (119574842, 2160), (121322820, 2200), (123016030, 2124), (124807503, 2160), (126536134, 2172), (128381532, 2040), (130213213, 2304), (132063368, 2208), (133946940, 2256), (135851606, 2292), (137814733, 2292), (139779469, 2172), (141748818, 2304), (143772166, 2592), (145815492, 2556), (147881111, 2400), (150003876, 2376), (152123720, 2772), (154300626, 2392), (156520196, 2676), (158707674, 2532), (160980855, 2652), (163277460, 2584), (165610468, 2592), (167920624, 2748), (170351273, 2616), (172737964, 2616), (175205308, 2584), (177699763, 2772), (180205464, 2928), (182775619, 2844), (185384910, 2868), (188002626, 2748), (190661041, 2952), (193383174, 3168), (196118392, 2928), (198908666, 3540), (201720125, 3108), (204574454, 3060), (207477033, 3564), (210413473, 3108), (213408556, 3180), (216414808, 3120), (219520668, 3576), (222570654, 3216), (225758744, 3504), (228923484, 3372), (232187101, 3352), (235459652, 3384), (238814002, 3504), (242170492, 3312), (245583736, 3580), (249070567, 3540), (252587504, 3636), (256146069, 3576), (259808176, 3564), (263423069, 3672), (267162136, 3552), (270935098, 3672), (274745201, 4152), (278647366, 3816), (282627672, 3708), (286518781, 3864), (290618573, 4020), (294686422, 3888), (298880914, 4224), (303062846, 4488), (307357224, 4284), (311644980, 4236), (316073206, 4080), (320498747, 4320), (325040406, 4092), (329630497, 4452), (334254456, 4752), (338919574, 4500), (343734463, 4572), (348567044, 4572), (353493080, 4572), (358455522, 4560), (363428881, 4872), (368649794, 4596), (373775648, 4716), (379000106, 5034), (384338716, 4728), (389745225, 4860), (395237834, 5040), (400793780, 4932), (406416378, 5148), (412129003, 5076), (417891822, 5172), (423791992, 5224), (429744490, 5820), (435716628, 5364), (441888723, 5256), (448040232, 5544), (454313896, 5832), (460698090, 5592), (467176057, 6024), (473715782, 5668), (480344952, 5676), (487107605, 5964), (493885224, 5844), (500862568, 6240), (507822275, 6100), (514972620, 6216), (522145927, 6096), (529438456, 6532), (536905124, 6468), (544375511, 6372), (551983828, 6540), (559733566, 6876), (567564819, 6588), (575450192, 6684), (583551295, 6756), (591694306, 6756), (599967854, 7128), (608312546, 7024), (616864639, 7044)]
def f4_5_pq : ℕ × ℕ := (39556613592, 549940775579194024)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def f4_5_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 (seqVal2 f4_4_box f4_5) f4_5_ps = (true, f4_5_pq)) := ⟨by decide +kernel⟩

-- ==================== Theorems ====================
theorem computeF4W1a_sound {w0 w1 w2 w3 w4 w5 : ℕ}
    (hw0 : Chunk24 L (fk 2) 0 w0)
    (hw1 : Chunk24 L (fk 2) 1 w1)
    (hw2 : Chunk24 L (fk 2) 2 w2)
    (hw3 : Chunk24 L (fk 2) 3 w3)
    (hw4 : Chunk24 L (fk 2) 4 w4)
    (hw5 : Chunk24 L (fk 2) 5 w5)
    (hbd : ∀ k < 6 * L, (fk 4) k < 2 ^ 24) :
    let r := computeF4W1a w0 w1 w2 w3 w4 w5
    Chunk24 L (fk 4) 4 r.1 ∧ Chunk24 L (fk 4) 5 r.2 := by
  dsimp only; generalize hreq : computeF4W1a w0 w1 w2 w3 w4 w5 = res; unfold computeF4W1a at hreq; dsimp only at hreq; rw [← hreq]; try dsimp only
  have hconv_eq : ∀ k, (fk 4) k = M847f.Const.conv (fk 2) (fk 2) k := fun k => by rw [show (4 : ℕ) = 2 + 2 from rfl, fk_add]
  have hbd_sub : ∀ a b, a + b ≤ 5 → ∀ k < 2 * L, a + b < 5 ∨ k < L → hsub (fk 2) (fk 2) L a b k < 2 ^ 24 := by
    intro a b hab k hk hlim
    have hlt : L * (a + b) + k < 6 * L := by
      rw [Nat.mul_comm L (a + b)]
      rcases hlim with hlt1 | hlt2
      · have h1 : (a + b + 2) * L ≤ (6) * L := Nat.mul_le_mul_right L (by omega)
        rw [Nat.add_mul] at h1; omega
      · have h1 : (a + b + 1) * L ≤ (6) * L := Nat.mul_le_mul_right L (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact lt_of_le_of_lt (hsub_le_conv L a b k (fk 2) (fk 2)) (by rw [← hconv_eq]; exact hbd _ hlt)
  have hhi_0_3 := mulHighN_spec_sub hw0.1 hw3.1 (fun k hk => hbd_sub 0 3 (by omega) k hk (Or.inl (by omega)))
  have hhi_1_2 := mulHighN_spec_sub hw1.1 hw2.1 (fun k hk => hbd_sub 1 2 (by omega) k hk (Or.inl (by omega)))
  have hsp_0_4 := mulSplitN_spec_sub hw0.1 hw4.1 (fun k hk => hbd_sub 0 4 (by omega) k hk (Or.inl (by omega)))
  have hsp_1_3 := mulSplitN_spec_sub hw1.1 hw3.1 (fun k hk => hbd_sub 1 3 (by omega) k hk (Or.inl (by omega)))
  have hsp_2_2 := mulSplitN_spec_sub hw2.1 hw2.1 (fun k hk => hbd_sub 2 2 (by omega) k hk (Or.inl (by omega)))
  have hlo_0_5 := mulLowN_spec_sub hw0.1 hw5.1 (fun k hk => hbd_sub 0 5 (by omega) k (by omega) (Or.inr hk))
  have hlo_1_4 := mulLowN_spec_sub hw1.1 hw4.1 (fun k hk => hbd_sub 1 4 (by omega) k (by omega) (Or.inr hk))
  have hlo_2_3 := mulLowN_spec_sub hw2.1 hw3.1 (fun k hk => hbd_sub 2 3 (by omega) k (by omega) (Or.inr hk))
  refine ⟨?_, ?_⟩
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hhi_0_3, hhi_1_2, hsp_0_4.1, hsp_1_3.1, hsp_2_2.1]
    try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 2) 4 hr]
    rw [if_neg (by decide : (4 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 2) L 3 1 r, hsub_sym (fk 2) L 4 0 r, hsub_sym (fk 2) L 2 1 (L + r), hsub_sym (fk 2) L 3 0 (L + r)]
    generalize hsub (fk 2) (fk 2) L = H_sub; try ring
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hsp_0_4.2, hsp_1_3.2, hsp_2_2.2, hlo_0_5, hlo_1_4, hlo_2_3]
    try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 2) 5 hr]
    rw [if_neg (by decide : (5 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 2) L 3 2 r, hsub_sym (fk 2) L 4 1 r, hsub_sym (fk 2) L 5 0 r, hsub_sym (fk 2) L 3 1 (L + r), hsub_sym (fk 2) L 4 0 (L + r)]
    generalize hsub (fk 2) (fk 2) L = H_sub; try ring

theorem f4_w1a_v : Chunk24 L (fk 4) 4 f4_w1a.val.1 ∧ Chunk24 L (fk 4) 5 f4_w1a.val.2 := by
  have h := computeF4W1a_sound f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v (fun k hk => fk4_lt24_7 k (by omega))
  rwa [← (dropSeq2 f4_w1a.property)] at h
theorem f4_4_v : Chunk24 L (fk 4) 4 f4_4 := f4_w1a_v.1
theorem f4_5_v : Chunk24 L (fk 4) 5 f4_5 := f4_w1a_v.2
theorem f4_4_ppq : chunkProfileValid L 158 (fk 4) 4 f4_4_ps ∧ f4_4_pq.1 = ∑ r ∈ range L, fk 4 (L * 4 + r) ∧ f4_4_pq.2 = ∑ r ∈ range L, r * fk 4 (L * 4 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f4_4_v f4_4_box.down
theorem f4_5_ppq : chunkProfileValid L 158 (fk 4) 5 f4_5_ps ∧ f4_5_pq.1 = ∑ r ∈ range L, fk 4 (L * 5 + r) ∧ f4_5_pq.2 = ∑ r ∈ range L, r * fk 4 (L * 5 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f4_5_v f4_5_box.down


end M847f.Exec2
end
