import Conjectures.Cuts.Task000cdd76013c03af172c1ea9.Carriedac47ff30P12

/-
Carried text. Each part below is the text of a module that is merged on the main branch,
credited to its author: the module lines are moved to the top of this file, the parts are
joined in dependency order and the final theorem is named Carriedac47ff30.main.
  Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F2, author hansontang, commit 9c24ce3d2e53df6c7ea79f04f8976b713a6de9f4
-/

-- part: Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F2, author hansontang, commit 9c24ce3d2e53
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f2_w2 : {v : ℕ × ℕ × ℕ × ℕ // v = seqVal2 f2_w1.val (computeF2W2 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def f2_8 : ℕ := f2_w2.val.1
noncomputable def f2_9 : ℕ := f2_w2.val.2.1
noncomputable def f2_10 : ℕ := f2_w2.val.2.2.1
noncomputable def f2_11 : ℕ := f2_w2.val.2.2.2
noncomputable def f2_8_ps : List (ℕ × ℕ) := [(15607036, 200), (15794477, 190), (15986327, 198), (16179518, 196), (16374031, 204), (16572867, 208), (16771334, 200), (16975111, 210), (17180363, 210), (17387209, 210), (17597344, 214), (17810018, 226), (18024879, 216), (18241634, 226), (18462646, 232), (18687021, 226), (18909274, 234), (19139705, 224), (19371783, 232), (19602503, 234), (19841253, 246), (20079891, 244), (20321927, 260), (20567824, 238), (20816603, 244), (21066667, 256), (21321345, 250), (21579161, 260), (21839587, 262), (22102633, 254), (22369093, 258), (22638743, 270), (22911711, 266), (23187988, 268), (23468347, 278), (23751923, 272), (24037440, 284), (24327209, 270), (24621325, 274), (24918724, 280), (25218369, 314), (25523038, 288), (25830501, 286), (26140635, 292), (26457826, 292), (26776020, 300), (27098433, 302), (27426510, 304), (27756198, 310), (28089418, 314), (28430543, 310), (28772220, 346), (29117557, 334), (29471154, 328), (29825473, 336), (30184119, 342), (30550014, 326), (30914849, 344), (31288885, 336), (31666629, 342), (32049148, 354), (32432876, 366), (32824755, 352), (33220725, 352), (33619803, 364), (34025435, 372), (34435998, 370), (34848825, 372), (35271626, 368), (35694472, 382), (36124181, 384), (36560916, 404), (37001000, 396), (37445425, 400), (37896985, 402), (38353061, 410), (38815424, 410), (39283475, 412), (39756106, 420), (40233846, 422), (40718951, 432), (41210377, 432), (41704856, 434), (42207546, 446), (42715370, 458), (43230021, 456), (43750297, 460), (44276017, 458), (44809755, 472), (45350799, 464), (45894831, 472), (46447524, 482), (47004371, 478), (47575594, 474), (48143592, 484), (48725738, 514), (49309447, 512), (49903425, 530), (50505762, 506), (51110644, 508), (51726674, 516), (52351270, 530), (52977586, 526), (53617017, 538), (54261814, 550), (54914324, 552), (55574088, 550), (56243645, 556), (56920074, 562), (57604711, 580), (58299295, 574), (58996907, 582), (59707788, 596), (60427452, 596), (61152983, 604), (61888830, 624), (62632283, 614), (63384764, 616), (64148292, 624), (64917816, 628), (65700842, 626), (66489607, 650), (67289878, 672), (68097222, 664), (68916686, 704), (69744785, 678), (70583758, 672), (71430578, 690), (72291897, 712), (73158875, 720), (74038657, 710), (74928224, 718), (75828203, 750), (76740920, 742), (77662748, 742), (78595226, 748), (79539958, 764), (80496206, 754), (81463808, 766), (82439662, 780), (83433739, 794), (84433964, 786), (85448738, 802), (86476841, 814), (87514485, 818), (88565971, 840), (89631238, 854), (90704934, 842), (91794704, 862), (92900333, 878), (94014435, 880), (95142793, 878), (96285653, 896), (97443070, 902), (98610942, 910), (99796322, 920), (100997465, 938), (102205432, 948)]
noncomputable def f2_8_pq : ℕ × ℕ := (7300058276, 98099319431155218)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f2_8_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 f2_8 f2_8_ps = (true, f2_8_pq)) := ⟨by decide +kernel⟩
noncomputable def f2_9_ps : List (ℕ × ℕ) := [(103435330, 960), (104678277, 968), (105932909, 978), (107204414, 1000), (108495317, 988), (109792983, 1008), (111114791, 1004), (112446288, 1028), (113798846, 1068), (115160186, 1062), (116546301, 1060), (117944397, 1096), (119361018, 1094), (120793762, 1094), (122240606, 1120), (123708397, 1122), (125193754, 1130), (126694400, 1148), (128217282, 1180), (129754444, 1178), (131312823, 1190), (132887799, 1212), (134482121, 1208), (136095751, 1214), (137726527, 1238), (139381286, 1258), (141051727, 1284), (142745370, 1282), (144458147, 1300), (146188680, 1326), (147945537, 1318), (149718514, 1344), (151513147, 1360), (153333824, 1358), (155170172, 1398), (157029833, 1396), (158915531, 1432), (160820550, 1426), (162749093, 1440), (164700550, 1446), (166674955, 1478), (168673557, 1502), (170697219, 1544), (172744430, 1536), (174812968, 1556), (176911389, 1578), (179032240, 1632), (181178825, 1596), (183349150, 1614), (185546515, 1644), (187772743, 1656), (190023728, 1688), (192299926, 1688), (194607287, 1702), (196937674, 1726), (199298054, 1730), (201687016, 1770), (204106782, 1786), (206549967, 1808), (209025016, 1828), (211530129, 1830), (214067158, 1868), (216627154, 1916), (219229038, 1892), (221853774, 1928), (224510029, 1946), (227202767, 1962), (229923648, 1980), (232675862, 2030), (235467448, 2048), (238287903, 2068), (241140066, 2096), (244030540, 2114), (246953618, 2134), (249909237, 2232), (252906632, 2182), (255933221, 2242), (258998305, 2260), (262103415, 2288), (265238510, 2286), (268415994, 2310), (271633845, 2318), (274882641, 2350), (278176953, 2372), (281506696, 2402), (284878295, 2440), (288287900, 2492), (291740383, 2528), (295234343, 2508), (298768184, 2532), (302347337, 2602), (305964626, 2594), (309626147, 2638), (313336974, 2666), (317087419, 2712), (320880290, 2704), (324722103, 2808), (328609973, 2788), (332540583, 2822), (336526020, 2876), (340549645, 2866), (344629277, 2924), (348750892, 2976), (352925283, 2984), (357145997, 3010), (361424171, 3078), (365750260, 3134), (370122412, 3106), (374552807, 3156), (379034182, 3172), (383571263, 3220), (388159461, 3274), (392805655, 3318), (397502409, 3312), (402257521, 3368), (407071739, 3400), (411941512, 3476), (416868215, 3494), (421859076, 3522), (426900713, 3574), (432010107, 3628), (437174043, 3636), (442407243, 3738), (447696797, 3724), (453050621, 3792), (458468569, 3832), (463954689, 3872), (469501035, 3894), (475115257, 3946), (480797149, 3984), (486547478, 4040), (492363562, 4084), (498251730, 4144), (504212738, 4172), (510237365, 4212), (516339642, 4270), (522515333, 4302), (528758207, 4380), (535081310, 4398), (541481168, 4478), (547947404, 4584), (554501749, 4564), (561134454, 4644), (567835816, 4690), (574623334, 4722), (581494898, 4842), (588445307, 4864), (595479880, 4894), (602593171, 4940), (609798099, 5034), (617083343, 5038), (624460331, 5152), (631922737, 5232), (639473998, 5252), (647115587, 5316), (654847019, 5368), (662672804, 5408), (670590977, 5516)]
noncomputable def f2_9_pq : ℕ × ℕ := (48058232726, 645112941295148612)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f2_9_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 f2_9 f2_9_ps = (true, f2_9_pq)) := ⟨by decide +kernel⟩
noncomputable def f2_10_ps : List (ℕ × ℕ) := [(678601116, 5612), (686714143, 5598), (694915487, 5700), (703217704, 5758), (711622572, 5802), (720123620, 5884), (728720913, 5950), (737432075, 6072), (746240105, 6126), (755151888, 6150), (764176685, 6244), (773303580, 6332), (782536631, 6390), (791887870, 6482), (801345109, 6552), (810911628, 6592), (820597429, 6706), (830404798, 6746), (840313712, 6948), (850352235, 6918), (860508954, 6972), (870781057, 7046), (881181073, 7136), (891705756, 7202), (902346030, 7306), (913125453, 7384), (924029503, 7486), (935057780, 7548), (946222515, 7626), (957522595, 7742), (968949163, 7838), (980522166, 7948), (992228119, 8042), (1004065035, 8086), (1016057079, 8242), (1028184141, 8360), (1040454527, 8362), (1052878912, 8482), (1065442184, 8610), (1078160070, 8700), (1091028936, 8770), (1104047957, 8976), (1117223672, 8994), (1130559951, 9068), (1144049624, 9244), (1157703917, 9348), (1171520316, 9448), (1185499850, 9560), (1199642069, 9648), (1213965545, 9784), (1228445102, 9896), (1243100295, 9936), (1257937225, 10066), (1272940011, 10206), (1288131601, 10344), (1303497478, 10498), (1319050482, 10584), (1334781638, 10696), (1350708070, 10806), (1366827382, 10958), (1383121528, 11140), (1399630207, 11178), (1416318831, 11354), (1433213533, 11554), (1450308246, 11590), (1467606114, 11740), (1485111033, 11853), (1502822082, 12038), (1520749418, 12128), (1538883650, 12278), (1557236156, 12442), (1575807876, 12618), (1594599187, 12768), (1613610144, 12906), (1632862533, 13012), (1652322878, 13180), (1672027547, 13352), (1691962335, 13494), (1712141791, 13632), (1732554448, 13740), (1753202306, 13954), (1774111006, 14220), (1795265954, 14282), (1816662898, 14476), (1838322483, 14642), (1860233793, 14862), (1882415334, 15000), (1904854135, 15136), (1927558721, 15322), (1950530929, 15502), (1973784365, 15648), (1997307916, 15834), (2021115301, 16038), (2045206073, 16224), (2069581201, 16406), (2094245727, 16634), (2119200945, 16782), (2144459527, 17082), (2170013717, 17180), (2195880103, 17492), (2222038996, 17640), (2248523738, 17764), (2275311967, 18032), (2302428796, 18352), (2329861714, 18414), (2357618617, 18638), (2385707204, 18906), (2414135951, 19072), (2442896264, 19338), (2472003913, 19566), (2501449061, 19798), (2531255142, 19958), (2561406794, 20240), (2591921571, 20550), (2622794087, 20778), (2654040728, 20966), (2685649594, 21262), (2717642382, 21460), (2750015147, 21710), (2782770724, 21954), (2815907512, 22228), (2849451218, 22442), (2883394209, 22734), (2917722966, 23060), (2952475094, 23282), (2987636214, 23656), (3023214731, 23846), (3059218388, 24120), (3095652217, 24420), (3132511849, 24700), (3169810607, 24950), (3207556391, 25282), (3245745838, 25558), (3284392400, 25976), (3323503162, 26210), (3363066757, 26522), (3403109192, 26722), (3443629956, 27050), (3484619548, 27426), (3526108686, 27710), (3568086229, 28152), (3610558449, 28368), (3653542503, 28776), (3697035918, 29062), (3741037763, 29282), (3785574025, 29730), (3830629747, 30154), (3876222446, 30420), (3922360459, 30854), (3969053539, 31174), (4016278465, 31524), (4064084456, 31888), (4112457153, 32312), (4161389259, 32710), (4186662267, 32900), (4206600848, 33074), (4256683278, 33408), (4307368359, 33756)]
noncomputable def f2_10_pq : ℕ × ℕ := (313369318992, 4201408824724341172)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f2_10_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 f2_10 f2_10_ps = (true, f2_10_pq)) := ⟨by decide +kernel⟩
noncomputable def f2_11_ps : List (ℕ × ℕ) := [(4358655798, 34206), (4410543636, 34582), (4463063261, 35006), (4516197228, 35510), (4569961219, 35912), (4624366411, 36256), (4627546187, 36314), (4680383270, 36642), (4735701418, 37094), (4738376784, 37096), (4794834310, 37498), (4851967210, 37954), (4909782878, 38500), (4968283154, 38974), (5027479996, 39528), (5087384023, 39930), (5147990096, 40260), (5171219178, 40390), (5216801630, 40780), (5278976734, 41380), (5341902506, 41758), (5405563561, 42322), (5439035908, 42526), (5480679264, 42904), (5539854038, 43322), (5557913711, 43472), (5624218510, 44130), (5691297292, 44432), (5759181025, 45092), (5827867249, 45584), (5897379270, 46064), (5961027337, 46524), (5984654118, 46866), (6056048589, 47308), (6128306240, 47924), (6201418163, 48452), (6234689482, 48618), (6295645107, 49234), (6370774232, 49842), (6446811695, 50364), (6523736780, 50902), (6601586888, 51510), (6649260347, 51846), (6705565463, 52352), (6785615213, 52924), (6866612184, 53558), (6948564299, 54252), (7031511994, 54824), (7115433059, 55450), (7200358714, 56244), (7234417378, 56436), (7318511266, 57138), (7405878397, 57722), (7473678493, 58164), (7529371203, 58688), (7584336028, 59044), (7655719012, 59668), (7747160261, 60526), (7824874509, 60970), (7879028114, 61492), (7938793676, 61774), (8013877605, 62402), (8109652696, 63162), (8182480265, 63640), (8250216125, 64248), (8348844786, 65050), (8448648386, 65788), (8549635110, 66552), (8651838490, 67456), (8755255118, 68312), (8859895786, 68922), (8965797019, 69808), (9072956673, 70584), (9175482688, 71374), (9236898268, 71842), (9347318974, 72714), (9439345431, 73354), (9517748077, 74088), (9631550793, 74978), (9746707672, 75908), (9841544543, 76358), (9920326633, 77170), (9991246156, 77870), (10110739669, 78648), (10231687502, 79494), (10354058119, 80462), (10477899977, 81444), (10603214026, 82376), (10677452314, 83026), (10760820247, 83786), (10878181481, 84528), (11008346289, 85618), (11121567792, 86274), (11218958382, 87300), (11353212673, 88322), (11487808224, 89480), (11572370563, 89992), (11710870713, 91016), (11803528688, 91668), (11938156346, 92726), (12081049190, 93868), (12184886875, 94558), (12317376240, 95772), (12464833986, 96844), (12574203621, 97602), (12669714167, 98270), (12807997837, 99424), (12961378931, 100728), (13116588100, 102000), (13273650542, 102964), (13374889898, 103734), (13484468602, 104590), (13632148272, 105544), (13735555035, 106466), (13865536030, 107714), (14031662423, 108910), (14199789066, 110166), (14369924498, 111590), (14532349416, 112512), (14662042082, 113660), (14837735013, 115202), (15015514567, 116511), (15195441298, 117868), (15362088853, 118980), (15507394002, 120240), (15654714232, 121494), (15776016452, 122454), (15939835924, 123316), (16098500931, 124818), (16283242282, 126238), (16410096171, 127026), (16575126283, 128450), (16773876433, 129994), (16974984660, 131572), (17134289469, 132758), (17329816544, 134386), (17498317787, 135618), (17693296929, 137040), (17868484566, 138528), (18065619594, 140014), (18243320525, 141256), (18392787659, 142452), (18608340057, 144200), (18782493171, 145518), (18952479341, 146596), (19126926638, 148116), (19356447444, 149984), (19581992164, 151492), (19769532209, 153182), (20006782996, 154902), (20246860205, 157160), (20489813311, 158930), (20681856478, 160174), (20868643128, 161380), (21063396248, 163336), (21270547314, 164662), (21525891016, 166878), (21784282750, 168684)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f2_11_box : PLift (checkProfileTree cachedProfileCtx.val 158 f2_11 f2_11_ps = true) := ⟨by decide +kernel⟩
def psF2 : List (ℕ × ℕ) := f2_0_ps ++ f2_1_ps ++ f2_2_ps ++ f2_3_ps ++ f2_4_ps ++ f2_5_ps ++ f2_6_ps ++ f2_7_ps ++ f2_8_ps ++ f2_9_ps ++ f2_10_ps ++ f2_11_ps
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f2_11_pref_up : {v : ℕ × ℕ // v = Mac47.PQProfile.pqTree24 cachedProfileCtx.val.b48 cachedProfileCtx.val.b48sq cachedProfileCtx.val.mask24_48_4096 (initPos2Up - 11 * L) (truncLow24S (initPos2Up - 11 * L) f2_11)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def st2_11_blks : {v : List ℕ // v = Mac47.StreamProfile.splitRange24 65536 9 307 f2_11} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

theorem computeF2W2_sound {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : ℕ}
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
    let r := computeF2W2 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10
    Chunk24 L (fk 2) 8 r.1 ∧ Chunk24 L (fk 2) 9 r.2.1 ∧ Chunk24 L (fk 2) 10 r.2.2.1 ∧ Chunk24 L (fk 2) 11 r.2.2.2 := by
  dsimp only; generalize hreq : computeF2W2 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 = res; unfold computeF2W2 at hreq; dsimp only at hreq; rw [← hreq]; try dsimp only
  have hconv_eq : ∀ k, (fk 2) k = Mac47.Const.conv (fk 1) (fk 1) k := fun k => by rw [show (2 : ℕ) = 1 + 1 from rfl, fk_add]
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
  have hhi_0_7 := mulHighN_spec_sub hw0.1 hw7.1 (fun k hk => hbd_sub 0 7 (by omega) k hk (Or.inl (by omega)))
  have hhi_1_6 := mulHighN_spec_sub hw1.1 hw6.1 (fun k hk => hbd_sub 1 6 (by omega) k hk (Or.inl (by omega)))
  have hhi_2_5 := mulHighN_spec_sub hw2.1 hw5.1 (fun k hk => hbd_sub 2 5 (by omega) k hk (Or.inl (by omega)))
  have hhi_3_4 := mulHighN_spec_sub hw3.1 hw4.1 (fun k hk => hbd_sub 3 4 (by omega) k hk (Or.inl (by omega)))
  have hsp_0_8 := mulSplitN_spec_sub hw0.1 hw8.1 (fun k hk => hbd_sub 0 8 (by omega) k hk (Or.inl (by omega)))
  have hsp_1_7 := mulSplitN_spec_sub hw1.1 hw7.1 (fun k hk => hbd_sub 1 7 (by omega) k hk (Or.inl (by omega)))
  have hsp_2_6 := mulSplitN_spec_sub hw2.1 hw6.1 (fun k hk => hbd_sub 2 6 (by omega) k hk (Or.inl (by omega)))
  have hsp_3_5 := mulSplitN_spec_sub hw3.1 hw5.1 (fun k hk => hbd_sub 3 5 (by omega) k hk (Or.inl (by omega)))
  have hsp_4_4 := mulSplitN_spec_sub hw4.1 hw4.1 (fun k hk => hbd_sub 4 4 (by omega) k hk (Or.inl (by omega)))
  have hsp_0_9 := mulSplitN_spec_sub hw0.1 hw9.1 (fun k hk => hbd_sub 0 9 (by omega) k hk (Or.inl (by omega)))
  have hsp_1_8 := mulSplitN_spec_sub hw1.1 hw8.1 (fun k hk => hbd_sub 1 8 (by omega) k hk (Or.inl (by omega)))
  have hsp_2_7 := mulSplitN_spec_sub hw2.1 hw7.1 (fun k hk => hbd_sub 2 7 (by omega) k hk (Or.inl (by omega)))
  have hsp_3_6 := mulSplitN_spec_sub hw3.1 hw6.1 (fun k hk => hbd_sub 3 6 (by omega) k hk (Or.inl (by omega)))
  have hsp_4_5 := mulSplitN_spec_sub hw4.1 hw5.1 (fun k hk => hbd_sub 4 5 (by omega) k hk (Or.inl (by omega)))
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
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hhi_0_7, hhi_1_6, hhi_2_5, hhi_3_4, hsp_0_8.1, hsp_1_7.1, hsp_2_6.1, hsp_3_5.1, hsp_4_4.1]
    try simp only [Mac47.Stage2.word_mul_left, Mac47.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 8 hr]
    rw [if_neg (by decide : (8 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 1) L 5 3 r, hsub_sym (fk 1) L 6 2 r, hsub_sym (fk 1) L 7 1 r, hsub_sym (fk 1) L 8 0 r, hsub_sym (fk 1) L 4 3 (L + r), hsub_sym (fk 1) L 5 2 (L + r), hsub_sym (fk 1) L 6 1 (L + r), hsub_sym (fk 1) L 7 0 (L + r)]
    generalize hsub (fk 1) (fk 1) L = H_sub; try ring
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hsp_0_8.2, hsp_1_7.2, hsp_2_6.2, hsp_3_5.2, hsp_4_4.2, hsp_0_9.1, hsp_1_8.1, hsp_2_7.1, hsp_3_6.1, hsp_4_5.1]
    try simp only [Mac47.Stage2.word_mul_left, Mac47.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 9 hr]
    rw [if_neg (by decide : (9 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 1) L 5 4 r, hsub_sym (fk 1) L 6 3 r, hsub_sym (fk 1) L 7 2 r, hsub_sym (fk 1) L 8 1 r, hsub_sym (fk 1) L 9 0 r, hsub_sym (fk 1) L 5 3 (L + r), hsub_sym (fk 1) L 6 2 (L + r), hsub_sym (fk 1) L 7 1 (L + r), hsub_sym (fk 1) L 8 0 (L + r)]
    generalize hsub (fk 1) (fk 1) L = H_sub; try ring
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hsp_0_9.2, hsp_1_8.2, hsp_2_7.2, hsp_3_6.2, hsp_4_5.2, hsp_0_10.1, hsp_1_9.1, hsp_2_8.1, hsp_3_7.1, hsp_4_6.1, hsp_5_5.1]
    try simp only [Mac47.Stage2.word_mul_left, Mac47.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 10 hr]
    rw [if_neg (by decide : (10 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 1) L 6 4 r, hsub_sym (fk 1) L 7 3 r, hsub_sym (fk 1) L 8 2 r, hsub_sym (fk 1) L 9 1 r, hsub_sym (fk 1) L 10 0 r, hsub_sym (fk 1) L 5 4 (L + r), hsub_sym (fk 1) L 6 3 (L + r), hsub_sym (fk 1) L 7 2 (L + r), hsub_sym (fk 1) L 8 1 (L + r), hsub_sym (fk 1) L 9 0 (L + r)]
    generalize hsub (fk 1) (fk 1) L = H_sub; try ring
  · refine ⟨?_, fun r hr => hbd _ (by omega)⟩
    rw [hsp_0_10.2, hsp_1_9.2, hsp_2_8.2, hsp_3_7.2, hsp_4_6.2, hsp_5_5.2, hlo_1_10, hlo_2_9, hlo_3_8, hlo_4_7, hlo_5_6]
    try simp only [Mac47.Stage2.word_mul_left, Mac47.Stage2.word_add]
    apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 11 hr]
    rw [if_neg (by decide : (11 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_fk1_zero_right (fk 1) 0 (b := 11) (by decide) r, hsub_fk1_zero_left (fk 1) (a := 11) (by decide) 0 r, hsub_sym (fk 1) L 6 5 r, hsub_sym (fk 1) L 7 4 r, hsub_sym (fk 1) L 8 3 r, hsub_sym (fk 1) L 9 2 r, hsub_sym (fk 1) L 10 1 r, hsub_sym (fk 1) L 6 4 (L + r), hsub_sym (fk 1) L 7 3 (L + r), hsub_sym (fk 1) L 8 2 (L + r), hsub_sym (fk 1) L 9 1 (L + r), hsub_sym (fk 1) L 10 0 (L + r)]
    generalize hsub (fk 1) (fk 1) L = H_sub; try ring

theorem f2_w2_v : Chunk24 L (fk 2) 8 f2_w2.val.1 ∧ Chunk24 L (fk 2) 9 f2_w2.val.2.1 ∧ Chunk24 L (fk 2) 10 f2_w2.val.2.2.1 ∧ Chunk24 L (fk 2) 11 f2_w2.val.2.2.2 := by
  have h := computeF2W2_sound h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 h1_8_c24 h1_9_c24 h1_10_c24 (fun k hk => fk2_lt24_13 k (by omega))
  rwa [← (dropSeq2 f2_w2.property)] at h
theorem f2_8_v : Chunk24 L (fk 2) 8 f2_8 := f2_w2_v.1
theorem f2_9_v : Chunk24 L (fk 2) 9 f2_9 := f2_w2_v.2.1
theorem f2_10_v : Chunk24 L (fk 2) 10 f2_10 := f2_w2_v.2.2.1
theorem f2_11_v : Chunk24 L (fk 2) 11 f2_11 := f2_w2_v.2.2.2

theorem f2_8_ppq : chunkProfileValid L 158 (fk 2) 8 f2_8_ps ∧ f2_8_pq.1 = ∑ r ∈ range L, fk 2 (L * 8 + r) ∧ f2_8_pq.2 = ∑ r ∈ range L, r * fk 2 (L * 8 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f2_8_v f2_8_box.down
theorem f2_9_ppq : chunkProfileValid L 158 (fk 2) 9 f2_9_ps ∧ f2_9_pq.1 = ∑ r ∈ range L, fk 2 (L * 9 + r) ∧ f2_9_pq.2 = ∑ r ∈ range L, r * fk 2 (L * 9 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f2_9_v f2_9_box.down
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


def computeF2Tail (m24 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : ℕ) : Bool × List ℕ :=
  let p11_1_10 := mulHighN L w1 w10
  let p11_2_9 := mulHighN L w2 w9
  let p11_3_8 := mulHighN L w3 w8
  let p11_4_7 := mulHighN L w4 w7
  let p11_5_6 := mulHighN L w5 w6
  let m12_2_10 := mulSplitN L w2 w10
  let m12_3_9 := mulSplitN L w3 w9
  let m12_4_8 := mulSplitN L w4 w8
  let m12_5_7 := mulSplitN L w5 w7
  let m12_6_6 := mulSplitN L w6 w6
  let c12 := 2 * p11_1_10 + 2 * p11_2_9 + 2 * p11_3_8 + 2 * p11_4_7 + 2 * p11_5_6 + 2 * m12_2_10.1 + 2 * m12_3_9.1 + 2 * m12_4_8.1 + 2 * m12_5_7.1 + m12_6_6.1
  let b12 := Mac47.StreamProfile.splitRange24 65536 0 316 c12
  let l13_3_10 := mulLowN L w3 w10
  let l13_4_9 := mulLowN L w4 w9
  let l13_5_8 := mulLowN L w5 w8
  let l13_6_7 := mulLowN L w6 w7
  let r13 := add24SafeList m24 [m12_2_10.2, m12_2_10.2, m12_3_9.2, m12_3_9.2, m12_4_8.2, m12_4_8.2, m12_5_7.2, m12_5_7.2, m12_6_6.2, l13_3_10, l13_3_10, l13_4_9, l13_4_9, l13_5_8, l13_5_8, l13_6_7, l13_6_7]
  if r13.1 then (true, b12 ++ Mac47.StreamProfile.splitRange24 65536 0 237 r13.2) else (false, [])

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f2_st2_tail : {v : Bool × List ℕ // v = seqVal2 f2_w2.val (computeF2Tail cachedM24L.val baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

theorem computeF2Tail_sound {w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : ℕ} {blks : List ℕ}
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
    (hbd13 : ∀ k < 13 * L, fk 2 k < 2 ^ 24)
    (hp_2_10 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 2 10 k < 2 ^ 24)
    (hp_3_9 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 3 9 k < 2 ^ 24)
    (hp_4_8 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 4 8 k < 2 ^ 24)
    (hp_5_7 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 5 7 k < 2 ^ 24)
    (hp_6_6 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 6 6 k < 2 ^ 24)
    (hp_3_10 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 3 10 k < 2 ^ 24)
    (hp_4_9 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 4 9 k < 2 ^ 24)
    (hp_5_8 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 5 8 k < 2 ^ 24)
    (hp_6_7 : ∀ k < 2 * L, hsub (fk 1) (fk 1) L 6 7 k < 2 ^ 24)
    (hok : computeF2Tail (mkMask24_48 (L / 2)) w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 = (true, blks)) :
    ∃ c12 c13, Chunk24 L (fk 2) 12 c12 ∧ Chunk24 L (fk 2) 13 c13 ∧
      blks = Mac47.StreamProfile.splitRange24 65536 0 316 c12 ++ Mac47.StreamProfile.splitRange24 65536 0 237 c13 := by
  unfold computeF2Tail at hok; dsimp only at hok
  have hconv_eq : ∀ k, fk 2 k = Mac47.Const.conv (fk 1) (fk 1) k := fun k => by rw [show (2 : ℕ) = 1 + 1 from rfl, fk_add]
  have hp11_1_10 := mulHighN_spec_sub hw1.1 hw10.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 1 10 k (fk 1) (fk 1)) (by rw [← hconv_eq]; exact hbd13 _ (by omega)))
  have hp11_2_9 := mulHighN_spec_sub hw2.1 hw9.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 2 9 k (fk 1) (fk 1)) (by rw [← hconv_eq]; exact hbd13 _ (by omega)))
  have hp11_3_8 := mulHighN_spec_sub hw3.1 hw8.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 3 8 k (fk 1) (fk 1)) (by rw [← hconv_eq]; exact hbd13 _ (by omega)))
  have hp11_4_7 := mulHighN_spec_sub hw4.1 hw7.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 4 7 k (fk 1) (fk 1)) (by rw [← hconv_eq]; exact hbd13 _ (by omega)))
  have hp11_5_6 := mulHighN_spec_sub hw5.1 hw6.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 5 6 k (fk 1) (fk 1)) (by rw [← hconv_eq]; exact hbd13 _ (by omega)))
  have hm12_2_10 := mulSplitN_spec_sub hw2.1 hw10.1 hp_2_10
  have hm12_3_9 := mulSplitN_spec_sub hw3.1 hw9.1 hp_3_9
  have hm12_4_8 := mulSplitN_spec_sub hw4.1 hw8.1 hp_4_8
  have hm12_5_7 := mulSplitN_spec_sub hw5.1 hw7.1 hp_5_7
  have hm12_6_6 := mulSplitN_spec_sub hw6.1 hw6.1 hp_6_6
  have hl13_3_10 := mulLowN_spec_sub hw3.1 hw10.1 (fun k hk => hp_3_10 k (by omega))
  have hl13_4_9 := mulLowN_spec_sub hw4.1 hw9.1 (fun k hk => hp_4_9 k (by omega))
  have hl13_5_8 := mulLowN_spec_sub hw5.1 hw8.1 (fun k hk => hp_5_8 k (by omega))
  have hl13_6_7 := mulLowN_spec_sub hw6.1 hw7.1 (fun k hk => hp_6_7 k (by omega))
  set c12 := 2 * mulHighN L w1 w10 + 2 * mulHighN L w2 w9 + 2 * mulHighN L w3 w8 + 2 * mulHighN L w4 w7 + 2 * mulHighN L w5 w6 + 2 * (mulSplitN L w2 w10).1 + 2 * (mulSplitN L w3 w9).1 + 2 * (mulSplitN L w4 w8).1 + 2 * (mulSplitN L w5 w7).1 + (mulSplitN L w6 w6).1
  have hc12 : Chunk24 L (fk 2) 12 c12 := by
    refine ⟨?_, fun r hr => hbd13 _ (by omega)⟩
    dsimp only [c12]; rw [hp11_1_10, hp11_2_9, hp11_3_8, hp11_4_7, hp11_5_6, hm12_2_10.1, hm12_3_9.1, hm12_4_8.1, hm12_5_7.1, hm12_6_6.1]
    simp only [Mac47.Stage2.word_mul_left, Mac47.Stage2.word_add]; apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 12 hr]
    rw [if_neg (by decide : (12 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_fk1_zero_right (fk 1) 0 (b := 12) (by decide) r, hsub_fk1_zero_right (fk 1) 1 (b := 11) (by decide) r, hsub_fk1_zero_left (fk 1) (a := 11) (by decide) 1 r, hsub_fk1_zero_left (fk 1) (a := 12) (by decide) 0 r, hsub_fk1_zero_right (fk 1) 0 (b := 11) (by decide) (L + r), hsub_fk1_zero_left (fk 1) (a := 11) (by decide) 0 (L + r), hsub_sym (fk 1) L 7 5 r, hsub_sym (fk 1) L 8 4 r, hsub_sym (fk 1) L 9 3 r, hsub_sym (fk 1) L 10 2 r, hsub_sym (fk 1) L 6 5 (L + r), hsub_sym (fk 1) L 7 4 (L + r), hsub_sym (fk 1) L 8 3 (L + r), hsub_sym (fk 1) L 9 2 (L + r), hsub_sym (fk 1) L 10 1 (L + r)]
    generalize hsub (fk 1) (fk 1) L = H_sub; try ring
  rcases hr13 : add24SafeList (mkMask24_48 (L / 2)) [(mulSplitN L w2 w10).2, (mulSplitN L w2 w10).2, (mulSplitN L w3 w9).2, (mulSplitN L w3 w9).2, (mulSplitN L w4 w8).2, (mulSplitN L w4 w8).2, (mulSplitN L w5 w7).2, (mulSplitN L w5 w7).2, (mulSplitN L w6 w6).2, mulLowN L w3 w10, mulLowN L w3 w10, mulLowN L w4 w9, mulLowN L w4 w9, mulLowN L w5 w8, mulLowN L w5 w8, mulLowN L w6 w7, mulLowN L w6 w7] with ⟨ok13, c13⟩
  rw [hr13] at hok; cases ok13
  · simp at hok
  · simp only [Bool.true_and, Bool.and_true, ↓reduceIte] at hok
    have h2L_13 : 2 * (L / 2) = L := by decide
    have hfs_13 := add24SafeList_spec (M0 := (L / 2)) _ [fun r => hsub (fk 1) (fk 1) L 2 10 (L + r), fun r => hsub (fk 1) (fk 1) L 2 10 (L + r), fun r => hsub (fk 1) (fk 1) L 3 9 (L + r), fun r => hsub (fk 1) (fk 1) L 3 9 (L + r), fun r => hsub (fk 1) (fk 1) L 4 8 (L + r), fun r => hsub (fk 1) (fk 1) L 4 8 (L + r), fun r => hsub (fk 1) (fk 1) L 5 7 (L + r), fun r => hsub (fk 1) (fk 1) L 5 7 (L + r), fun r => hsub (fk 1) (fk 1) L 6 6 (L + r), fun r => hsub (fk 1) (fk 1) L 3 10 r, fun r => hsub (fk 1) (fk 1) L 3 10 r, fun r => hsub (fk 1) (fk 1) L 4 9 r, fun r => hsub (fk 1) (fk 1) L 4 9 r, fun r => hsub (fk 1) (fk 1) L 5 8 r, fun r => hsub (fk 1) (fk 1) L 5 8 r, fun r => hsub (fk 1) (fk 1) L 6 7 r, fun r => hsub (fk 1) (fk 1) L 6 7 r] c13 (by decide) (by rw [h2L_13]; exact (List.Forall₂.cons ⟨hm12_2_10.2, fun r hr => hp_2_10 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hm12_2_10.2, fun r hr => hp_2_10 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hm12_3_9.2, fun r hr => hp_3_9 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hm12_3_9.2, fun r hr => hp_3_9 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hm12_4_8.2, fun r hr => hp_4_8 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hm12_4_8.2, fun r hr => hp_4_8 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hm12_5_7.2, fun r hr => hp_5_7 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hm12_5_7.2, fun r hr => hp_5_7 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hm12_6_6.2, fun r hr => hp_6_6 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hl13_3_10, fun r hr => hp_3_10 r (by omega)⟩ (List.Forall₂.cons ⟨hl13_3_10, fun r hr => hp_3_10 r (by omega)⟩ (List.Forall₂.cons ⟨hl13_4_9, fun r hr => hp_4_9 r (by omega)⟩ (List.Forall₂.cons ⟨hl13_4_9, fun r hr => hp_4_9 r (by omega)⟩ (List.Forall₂.cons ⟨hl13_5_8, fun r hr => hp_5_8 r (by omega)⟩ (List.Forall₂.cons ⟨hl13_5_8, fun r hr => hp_5_8 r (by omega)⟩ (List.Forall₂.cons ⟨hl13_6_7, fun r hr => hp_6_7 r (by omega)⟩ (List.Forall₂.cons ⟨hl13_6_7, fun r hr => hp_6_7 r (by omega)⟩ List.Forall₂.nil)))))))))))))))))) hr13
    rw [h2L_13] at hfs_13
    have heq_13 : ∀ r < L, listFunSum [fun r => hsub (fk 1) (fk 1) L 2 10 (L + r), fun r => hsub (fk 1) (fk 1) L 2 10 (L + r), fun r => hsub (fk 1) (fk 1) L 3 9 (L + r), fun r => hsub (fk 1) (fk 1) L 3 9 (L + r), fun r => hsub (fk 1) (fk 1) L 4 8 (L + r), fun r => hsub (fk 1) (fk 1) L 4 8 (L + r), fun r => hsub (fk 1) (fk 1) L 5 7 (L + r), fun r => hsub (fk 1) (fk 1) L 5 7 (L + r), fun r => hsub (fk 1) (fk 1) L 6 6 (L + r), fun r => hsub (fk 1) (fk 1) L 3 10 r, fun r => hsub (fk 1) (fk 1) L 3 10 r, fun r => hsub (fk 1) (fk 1) L 4 9 r, fun r => hsub (fk 1) (fk 1) L 4 9 r, fun r => hsub (fk 1) (fk 1) L 5 8 r, fun r => hsub (fk 1) (fk 1) L 5 8 r, fun r => hsub (fk 1) (fk 1) L 6 7 r, fun r => hsub (fk 1) (fk 1) L 6 7 r] r = (fk 2) (L * 13 + r) := by
      intro r hr
      rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 1) (fk 1) 13 hr]
      dsimp only [listFunSum]
      rw [if_neg (by decide : (13 : ℕ) ≠ 0)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
      try simp only [hsub_fk1_zero_right (fk 1) 0 (b := 13) (by decide) r, hsub_fk1_zero_right (fk 1) 1 (b := 12) (by decide) r, hsub_fk1_zero_right (fk 1) 2 (b := 11) (by decide) r, hsub_fk1_zero_left (fk 1) (a := 11) (by decide) 2 r, hsub_fk1_zero_left (fk 1) (a := 12) (by decide) 1 r, hsub_fk1_zero_left (fk 1) (a := 13) (by decide) 0 r, hsub_fk1_zero_right (fk 1) 0 (b := 12) (by decide) (L + r), hsub_fk1_zero_right (fk 1) 1 (b := 11) (by decide) (L + r), hsub_fk1_zero_left (fk 1) (a := 11) (by decide) 1 (L + r), hsub_fk1_zero_left (fk 1) (a := 12) (by decide) 0 (L + r), hsub_sym (fk 1) L 7 6 r, hsub_sym (fk 1) L 8 5 r, hsub_sym (fk 1) L 9 4 r, hsub_sym (fk 1) L 10 3 r, hsub_sym (fk 1) L 7 5 (L + r), hsub_sym (fk 1) L 8 4 (L + r), hsub_sym (fk 1) L 9 3 (L + r), hsub_sym (fk 1) L 10 2 (L + r)]
      generalize hsub (fk 1) (fk 1) L = H_sub; try ring
    have hc13 : Chunk24 L (fk 2) 13 c13 := ⟨hfs_13.1.trans (word_congr heq_13), fun r hr => by rw [← heq_13 r hr]; exact hfs_13.2 r hr⟩
    simp only [Prod.mk.injEq, true_and] at hok
    exact ⟨c12, c13, hc12, hc13, hok.symm⟩

theorem f2_st2_valid : Mac47.StreamProfile.Stream24.Valid (fk 2) ⟨65536, st2Base, st2_11_blks.val ++ f2_st2_tail.val.2⟩ ∧ (st2_11_blks.val ++ f2_st2_tail.val.2).length = 860 := by
  have hp := ok_cb_f2_p13.down; simp only [Bool.and_eq_true] at hp
  have hok : computeF2Tail (mkMask24_48 (L / 2)) baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10 = (true, f2_st2_tail.val.2) :=
    (congrArg (fun m => computeF2Tail m baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10) cachedM24L.property.symm).trans ((dropSeq2 f2_st2_tail.property).symm.trans (prod_true_eq rfl))
  obtain ⟨c12, c13, hc12, hc13, hblks⟩ := computeF2Tail_sound h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 h1_8_c24 h1_9_c24 h1_10_c24 fk2_lt24_13 (pair_sub_bound_coarsen8 (by decide) p1_2_v p1_10_v hp.1.1.1.1.1.1.1.1) (pair_sub_bound_coarsen8 (by decide) p1_3_v p1_9_v hp.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) p1_4_v p1_8_v hp.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) p1_5_v p1_7_v hp.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) p1_6_v p1_6_v hp.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) p1_3_v p1_10_v hp.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) p1_4_v p1_9_v hp.1.1.2) (pair_sub_bound_coarsen8 (by decide) p1_5_v p1_8_v hp.1.2) (pair_sub_bound_coarsen8 (by decide) p1_6_v p1_7_v hp.2) hok
  rw [st2_11_blks.property, hblks]
  have hs := stream24_valid_of_3 (f := fk 2) (chunkLen := L) (nBlks := 316) (c := 11) (blockBins := 65536) (startBlk := 9) (n1 := 307) (n3 := 237) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) f2_11_v hc12 hc13
  have hbase : L * 11 + 9 * 65536 = st2Base := by dsimp [st2Base]; ring
  dsimp only at hs; rw [hbase] at hs; exact hs


end Mac47.Exec2
end
