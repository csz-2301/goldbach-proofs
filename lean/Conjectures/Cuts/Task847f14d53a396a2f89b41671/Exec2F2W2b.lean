import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F2W2a

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

def computeF2W2b (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : ℕ) : ℕ × ℕ :=
  let p0_9_hi := mulHighN L w0 w9
  let p1_8_hi := mulHighN L w1 w8
  let p2_7_hi := mulHighN L w2 w7
  let p3_6_hi := mulHighN L w3 w6
  let p4_5_hi := mulHighN L w4 w5
  let car_9 := 2 * p0_9_hi + 2 * p1_8_hi + 2 * p2_7_hi + 2 * p3_6_hi + 2 * p4_5_hi
  let m0_10 := mulSplitN L w0 w10
  let m1_9 := mulSplitN L w1 w9
  let m2_8 := mulSplitN L w2 w8
  let m3_7 := mulSplitN L w3 w7
  let m4_6 := mulSplitN L w4 w6
  let m5_5 := mulSplitN L w5 w5
  let out_10 := 2 * m0_10.1 + 2 * m1_9.1 + 2 * m2_8.1 + 2 * m3_7.1 + 2 * m4_6.1 + m5_5.1 + car_9
  let car_10 := 2 * m0_10.2 + 2 * m1_9.2 + 2 * m2_8.2 + 2 * m3_7.2 + 2 * m4_6.2 + m5_5.2
  let m1_10_lo := mulLowN L w1 w10
  let m2_9_lo := mulLowN L w2 w9
  let m3_8_lo := mulLowN L w3 w8
  let m4_7_lo := mulLowN L w4 w7
  let m5_6_lo := mulLowN L w5 w6
  let out_11 := 2 * m1_10_lo + 2 * m2_9_lo + 2 * m3_8_lo + 2 * m4_7_lo + 2 * m5_6_lo + car_10
  (out_10, out_11)

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f2_w2b : {v : ℕ × ℕ // v = seqVal2 f2_w2a.val (computeF2W2b baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
def f2_10 : ℕ := f2_w2b.val.1
def f2_11 : ℕ := f2_w2b.val.2
def f2_10_ps : List (ℕ × ℕ) := [(678601116, 5612), (686714143, 5598), (694915487, 5700), (703217704, 5758), (711622572, 5802), (720123620, 5884), (728720913, 5950), (737432075, 6072), (746240105, 6126), (755151888, 6150), (764176685, 6244), (773303580, 6332), (782536631, 6390), (791887870, 6482), (801345109, 6552), (810911628, 6592), (820597429, 6706), (830404798, 6746), (840313712, 6948), (850352235, 6918), (860508954, 6972), (870781057, 7046), (881181073, 7136), (891705756, 7202), (902346030, 7306), (913125453, 7384), (924029503, 7486), (935057780, 7548), (946222515, 7626), (957522595, 7742), (968949163, 7838), (980522166, 7948), (992228119, 8042), (1004065035, 8086), (1016057079, 8242), (1028184141, 8360), (1040454527, 8362), (1052878912, 8482), (1065442184, 8610), (1078160070, 8700), (1091028936, 8770), (1104047957, 8976), (1117223672, 8994), (1130559951, 9068), (1144049624, 9244), (1157703917, 9348), (1171520316, 9448), (1185499850, 9560), (1199642069, 9648), (1213965545, 9784), (1228445102, 9896), (1243100295, 9936), (1257937225, 10066), (1272940011, 10206), (1288131601, 10344), (1303497478, 10498), (1319050482, 10584), (1334781638, 10696), (1350708070, 10806), (1366827382, 10958), (1383121528, 11140), (1399630207, 11178), (1416318831, 11354), (1433213533, 11554), (1450308246, 11590), (1467606114, 11740), (1485111033, 11853), (1502822082, 12038), (1520749418, 12128), (1538883650, 12278), (1557236156, 12442), (1575807876, 12618), (1594599187, 12768), (1613610144, 12906), (1632862533, 13012), (1652322878, 13180), (1672027547, 13352), (1691962335, 13494), (1712141791, 13632), (1732554448, 13740), (1753202306, 13954), (1774111006, 14220), (1795265954, 14282), (1816662898, 14476), (1838322483, 14642), (1860233793, 14862), (1882415334, 15000), (1904854135, 15136), (1927558721, 15322), (1950530929, 15502), (1973784365, 15648), (1997307916, 15834), (2021115301, 16038), (2045206073, 16224), (2069581201, 16406), (2094245727, 16634), (2119200945, 16782), (2144459527, 17082), (2170013717, 17180), (2195880103, 17492), (2222038996, 17640), (2248523738, 17764), (2275311967, 18032), (2302428796, 18352), (2329861714, 18414), (2357618617, 18638), (2385707204, 18906), (2414135951, 19072), (2442896264, 19338), (2472003913, 19566), (2501449061, 19798), (2531255142, 19958), (2561406794, 20240), (2591921571, 20550), (2622794087, 20778), (2654040728, 20966), (2685649594, 21262), (2717642382, 21460), (2750015147, 21710), (2782770724, 21954), (2815907512, 22228), (2849451218, 22442), (2883394209, 22734), (2917722966, 23060), (2952475094, 23282), (2987636214, 23656), (3023214731, 23846), (3059218388, 24120), (3095652217, 24420), (3132511849, 24700), (3169810607, 24950), (3207556391, 25282), (3245745838, 25558), (3284392400, 25976), (3323503162, 26210), (3363066757, 26522), (3403109192, 26722), (3443629956, 27050), (3484619548, 27426), (3526108686, 27710), (3568086229, 28152), (3610558449, 28368), (3653542503, 28776), (3697035918, 29062), (3741037763, 29282), (3785574025, 29730), (3830629747, 30154), (3876222446, 30420), (3922360459, 30854), (3969053539, 31174), (4016278465, 31524), (4064084456, 31888), (4112457153, 32312), (4161389259, 32710), (4186662267, 32900), (4206600848, 33074), (4256683278, 33408), (4307368359, 33756)]
def f2_10_pq : ℕ × ℕ := (313369318992, 4201408824724341172)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def f2_10_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 (seqVal2 f2_w2b.val f2_10) f2_10_ps = (true, f2_10_pq)) := ⟨by decide +kernel⟩
def f2_11_ps : List (ℕ × ℕ) := [(4358655798, 34206), (4410543636, 34582), (4463063261, 35006), (4516197228, 35510), (4569961219, 35912), (4624366411, 36256), (4627546187, 36314), (4680383270, 36642), (4735701418, 37094), (4738376784, 37096), (4794834310, 37498), (4851967210, 37954), (4909782878, 38500), (4968283154, 38974), (5027479996, 39528), (5087384023, 39930), (5147990096, 40260), (5171219178, 40390), (5216801630, 40780), (5278976734, 41380), (5341902506, 41758), (5405563561, 42322), (5439035908, 42526), (5480679264, 42904), (5539854038, 43322), (5557913711, 43472), (5624218510, 44130), (5691297292, 44432), (5759181025, 45092), (5827867249, 45584), (5897379270, 46064), (5961027337, 46524), (5984654118, 46866), (6056048589, 47308), (6128306240, 47924), (6201418163, 48452), (6234689482, 48618), (6295645107, 49234), (6370774232, 49842), (6446811695, 50364), (6523736780, 50902), (6601586888, 51510), (6649260347, 51846), (6705565463, 52352), (6785615213, 52924), (6866612184, 53558), (6948564299, 54252), (7031511994, 54824), (7115433059, 55450), (7200358714, 56244), (7234417378, 56436), (7318511266, 57138), (7405878397, 57722), (7473678493, 58164), (7529371203, 58688), (7584336028, 59044), (7655719012, 59668), (7747160261, 60526), (7824874509, 60970), (7879028114, 61492), (7938793676, 61774), (8013877605, 62402), (8109652696, 63162), (8182480265, 63640), (8250216125, 64248), (8348844786, 65050), (8448648386, 65788), (8549635110, 66552), (8651838490, 67456), (8755255118, 68312), (8859895786, 68922), (8965797019, 69808), (9072956673, 70584), (9175482688, 71374), (9236898268, 71842), (9347318974, 72714), (9439345431, 73354), (9517748077, 74088), (9631550793, 74978), (9746707672, 75908), (9841544543, 76358), (9920326633, 77170), (9991246156, 77870), (10110739669, 78648), (10231687502, 79494), (10354058119, 80462), (10477899977, 81444), (10603214026, 82376), (10677452314, 83026), (10760820247, 83786), (10878181481, 84528), (11008346289, 85618), (11121567792, 86274), (11218958382, 87300), (11353212673, 88322), (11487808224, 89480), (11572370563, 89992), (11710870713, 91016), (11803528688, 91668), (11938156346, 92726), (12081049190, 93868), (12184886875, 94558), (12317376240, 95772), (12464833986, 96844), (12574203621, 97602), (12669714167, 98270), (12807997837, 99424), (12961378931, 100728), (13116588100, 102000), (13273650542, 102964), (13374889898, 103734), (13484468602, 104590), (13632148272, 105544), (13735555035, 106466), (13865536030, 107714), (14031662423, 108910), (14199789066, 110166), (14369924498, 111590), (14532349416, 112512), (14662042082, 113660), (14837735013, 115202), (15015514567, 116511), (15195441298, 117868), (15362088853, 118980), (15507394002, 120240), (15654714232, 121494), (15776016452, 122454), (15939835924, 123316), (16098500931, 124818), (16283242282, 126238), (16410096171, 127026), (16575126283, 128450), (16773876433, 129994), (16974984660, 131572), (17134289469, 132758), (17329816544, 134386), (17498317787, 135618), (17693296929, 137040), (17868484566, 138528), (18065619594, 140014), (18243320525, 141256), (18392787659, 142452), (18608340057, 144200), (18782493171, 145518), (18952479341, 146596), (19126926638, 148116), (19356447444, 149984), (19581992164, 151492), (19769532209, 153182), (20006782996, 154902), (20246860205, 157160), (20489813311, 158930), (20681856478, 160174), (20868643128, 161380), (21063396248, 163336), (21270547314, 164662), (21525891016, 166878), (21784282750, 168684)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def f2_11_box : PLift (checkProfileTree cachedProfileCtx.val 158 (seqVal2 f2_10_box f2_11) f2_11_ps = true) := ⟨by decide +kernel⟩
def psF2 : List (ℕ × ℕ) := f2_0_ps ++ f2_1_ps ++ f2_2_ps ++ f2_3_ps ++ f2_4_ps ++ f2_5_ps ++ f2_6_ps ++ f2_7_ps ++ f2_8_ps ++ f2_9_ps ++ f2_10_ps ++ f2_11_ps
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def f2_11_pref_up : {v : ℕ × ℕ // v = seqVal2 f2_11_box (M847f.PQProfile.pqTree24 cachedProfileCtx.val.b48 cachedProfileCtx.val.b48sq cachedProfileCtx.val.mask24_48_4096 (initPos2Up - 11 * L) (truncLow24S (initPos2Up - 11 * L) f2_11))} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def st2_11_blks : {v : List ℕ // v = seqVal2 f2_11_box (M847f.StreamProfile.splitRange24 65536 9 307 f2_11)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


-- ==================== Theorems ====================
theorem computeF2W2b_sound {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : ℕ}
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
    (hw10 : Chunk24 L (fk 1) 10 w10)
    (hbd : ∀ k < 12 * L, (fk 2) k < 2 ^ 24) :
    let r := computeF2W2b w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10
    Chunk24 L (fk 2) 10 r.1 ∧ Chunk24 L (fk 2) 11 r.2 := by
  dsimp only; generalize hreq : computeF2W2b w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 = res; unfold computeF2W2b at hreq; dsimp only at hreq; rw [← hreq]; try dsimp only
  have hconv_eq : ∀ k, (fk 2) k = M847f.Const.conv (fk 1) (fk 1) k := fun k => by rw [show (2 : ℕ) = 1 + 1 from rfl, fk_add]
  have hbd_sub : ∀ a b, a + b ≤ 11 → ∀ k < 2 * L, a + b < 11 ∨ k < L → hsub (fk 1) (fk 1) L a b k < 2 ^ 24 := by
    intro a b hab k hk hlim
    have hlt : L * (a + b) + k < 12 * L := by
      rw [Nat.mul_comm L (a + b)]
      rcases hlim with hlt1 | hlt2
      · have h1 : (a + b + 2) * L ≤ (12) * L := Nat.mul_le_mul_right L (by omega)
        rw [Nat.add_mul] at h1; omega
      · have h1 : (a + b + 1) * L ≤ (12) * L := Nat.mul_le_mul_right L (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact lt_of_le_of_lt (hsub_le_conv L a b k (fk 1) (fk 1)) (by rw [← hconv_eq]; exact hbd _ hlt)
  have hhi_0_9 := mulHighN_spec_sub hw0.1 hw9.1 (fun k hk => hbd_sub 0 9 (by omega) k hk (Or.inl (by omega)))
  have hhi_1_8 := mulHighN_spec_sub hw1.1 hw8.1 (fun k hk => hbd_sub 1 8 (by omega) k hk (Or.inl (by omega)))
  have hhi_2_7 := mulHighN_spec_sub hw2.1 hw7.1 (fun k hk => hbd_sub 2 7 (by omega) k hk (Or.inl (by omega)))
  have hhi_3_6 := mulHighN_spec_sub hw3.1 hw6.1 (fun k hk => hbd_sub 3 6 (by omega) k hk (Or.inl (by omega)))
  have hhi_4_5 := mulHighN_spec_sub hw4.1 hw5.1 (fun k hk => hbd_sub 4 5 (by omega) k hk (Or.inl (by omega)))
  have hsp_0_10 := mulSplitN_spec_sub hw0.1 hw10.1 (fun k hk => hbd_sub 0 10 (by omega) k hk (Or.inl (by omega)))
  have hsp_1_9 := mulSplitN_spec_sub hw1.1 hw9.1 (fun k hk => hbd_sub 1 9 (by omega) k hk (Or.inl (by omega)))
  have hsp_2_8 := mulSplitN_spec_sub hw2.1 hw8.1 (fun k hk => hbd_sub 2 8 (by omega) k hk (Or.inl (by omega)))
  have hsp_3_7 := mulSplitN_spec_sub hw3.1 hw7.1 (fun k hk => hbd_sub 3 7 (by omega) k hk (Or.inl (by omega)))
  have hsp_4_6 := mulSplitN_spec_sub hw4.1 hw6.1 (fun k hk => hbd_sub 4 6 (by omega) k hk (Or.inl (by omega)))
  have hsp_5_5 := mulSplitN_spec_sub hw5.1 hw5.1 (fun k hk => hbd_sub 5 5 (by omega) k hk (Or.inl (by omega)))
  have hlo_1_10 := mulLowN_spec_sub hw1.1 hw10.1 (fun k hk => hbd_sub 1 10 (by omega) k (by omega) (Or.inr hk))
  have hlo_2_9 := mulLowN_spec_sub hw2.1 hw9.1 (fun k hk => hbd_sub 2 9 (by omega) k (by omega) (Or.inr hk))
  have hlo_3_8 := mulLowN_spec_sub hw3.1 hw8.1 (fun k hk => hbd_sub 3 8 (by omega) k (by omega) (Or.inr hk))
  have hlo_4_7 := mulLowN_spec_sub hw4.1 hw7.1 (fun k hk => hbd_sub 4 7 (by omega) k (by omega) (Or.inr hk))
  have hlo_5_6 := mulLowN_spec_sub hw5.1 hw6.1 (fun k hk => hbd_sub 5 6 (by omega) k (by omega) (Or.inr hk))
  refine ⟨?_, ?_⟩
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hhi_0_9, hhi_1_8, hhi_2_7, hhi_3_6, hhi_4_5, hsp_0_10.1, hsp_1_9.1, hsp_2_8.1, hsp_3_7.1, hsp_4_6.1, hsp_5_5.1]
    try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 10 hr]
    rw [if_neg (by decide : (10 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 1) L 6 4 r, hsub_sym (fk 1) L 7 3 r, hsub_sym (fk 1) L 8 2 r, hsub_sym (fk 1) L 9 1 r, hsub_sym (fk 1) L 10 0 r, hsub_sym (fk 1) L 5 4 (L + r), hsub_sym (fk 1) L 6 3 (L + r), hsub_sym (fk 1) L 7 2 (L + r), hsub_sym (fk 1) L 8 1 (L + r), hsub_sym (fk 1) L 9 0 (L + r)]
    generalize hsub (fk 1) (fk 1) L = H_sub; try ring
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hsp_0_10.2, hsp_1_9.2, hsp_2_8.2, hsp_3_7.2, hsp_4_6.2, hsp_5_5.2, hlo_1_10, hlo_2_9, hlo_3_8, hlo_4_7, hlo_5_6]
    try simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 11 hr]
    rw [if_neg (by decide : (11 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_fk1_zero_right (fk 1) 0 (b := 11) (by decide) r, hsub_fk1_zero_left (fk 1) (a := 11) (by decide) 0 r, hsub_sym (fk 1) L 6 5 r, hsub_sym (fk 1) L 7 4 r, hsub_sym (fk 1) L 8 3 r, hsub_sym (fk 1) L 9 2 r, hsub_sym (fk 1) L 10 1 r, hsub_sym (fk 1) L 6 4 (L + r), hsub_sym (fk 1) L 7 3 (L + r), hsub_sym (fk 1) L 8 2 (L + r), hsub_sym (fk 1) L 9 1 (L + r), hsub_sym (fk 1) L 10 0 (L + r)]
    generalize hsub (fk 1) (fk 1) L = H_sub; try ring

theorem f2_w2b_v : Chunk24 L (fk 2) 10 f2_w2b.val.1 ∧ Chunk24 L (fk 2) 11 f2_w2b.val.2 := by
  have h := computeF2W2b_sound h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 h1_8_c24 h1_9_c24 h1_10_c24 (fun k hk => fk2_lt24_13 k (by omega))
  rwa [← (dropSeq2 f2_w2b.property)] at h
theorem f2_10_v : Chunk24 L (fk 2) 10 f2_10 := f2_w2b_v.1
theorem f2_11_v : Chunk24 L (fk 2) 11 f2_11 := f2_w2b_v.2
theorem f2_10_ppq : chunkProfileValid L 158 (fk 2) 10 f2_10_ps ∧ f2_10_pq.1 = ∑ r ∈ range L, fk 2 (L * 10 + r) ∧ f2_10_pq.2 = ∑ r ∈ range L, r * fk 2 (L * 10 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f2_10_v f2_10_box.down
theorem f2_11_prof : chunkProfileValid L 158 (fk 2) 11 f2_11_ps := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) f2_11_v f2_11_box.down

theorem psF2_valid : profileListValid (fk 2) (12 * 158) psF2 := by
  have h0 := profileListValid_of_chunk0 f2_0_ppq.1
  have h1 := profileListValid_append_chunk (by decide) h0 f2_1_ppq.1
  have h2 := profileListValid_append_chunk (by decide) h1 f2_2_ppq.1
  have h3 := profileListValid_append_chunk (by decide) h2 f2_3_ppq.1
  have h4 := profileListValid_append_chunk (by decide) h3 f2_4_ppq.1
  have h5 := profileListValid_append_chunk (by decide) h4 f2_5_ppq.1
  have h6 := profileListValid_append_chunk (by decide) h5 f2_6_ppq.1
  have h7 := profileListValid_append_chunk (by decide) h6 f2_7_ppq.1
  have h8 := profileListValid_append_chunk (by decide) h7 f2_8_ppq.1
  have h9 := profileListValid_append_chunk (by decide) h8 f2_9_ppq.1
  have h10 := profileListValid_append_chunk (by decide) h9 f2_10_ppq.1
  exact profileListValid_append_chunk (by decide) h10 f2_11_prof

end M847f.Exec2
end
