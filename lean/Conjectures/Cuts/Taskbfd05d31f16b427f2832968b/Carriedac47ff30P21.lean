import Conjectures.Cuts.Taskbfd05d31f16b427f2832968b.Carriedac47ff30P20

/-
Carried text. Each part below is the text of a module that is merged on the main branch,
credited to its author: the module lines are moved to the top of this file, the parts are
joined in dependency order and the final theorem is named Carriedac47ff30.main.
  Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F4a, author hansontang, commit 9c24ce3d2e53df6c7ea79f04f8976b713a6de9f4
-/

-- part: Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F4a, author hansontang, commit 9c24ce3d2e53
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset

def computeF4W1 (m24 w0 w1 w2 w3 w4 w5 w6 w7 : ℕ) : Bool × ℕ × ℕ × ℕ × ℕ :=
  let p3_0_3 := mulHighN L w0 w3
  let p3_1_2 := mulHighN L w1 w2
  let car_3 := 2 * p3_0_3 + 2 * p3_1_2
  let m4_0_4 := mulSplitN L w0 w4
  let m4_1_3 := mulSplitN L w1 w3
  let m4_2_2 := mulSplitN L w2 w2
  let out_4 := 2 * m4_0_4.1 + 2 * m4_1_3.1 + m4_2_2.1 + car_3
  let car_4 := 2 * m4_0_4.2 + 2 * m4_1_3.2 + m4_2_2.2
  let m5_0_5 := mulSplitN L w0 w5
  let m5_1_4 := mulSplitN L w1 w4
  let m5_2_3 := mulSplitN L w2 w3
  let out_5 := 2 * m5_0_5.1 + 2 * m5_1_4.1 + 2 * m5_2_3.1 + car_4
  let car_5 := 2 * m5_0_5.2 + 2 * m5_1_4.2 + 2 * m5_2_3.2
  let m6_0_6 := mulSplitN L w0 w6
  let m6_1_5 := mulSplitN L w1 w5
  let m6_2_4 := mulSplitN L w2 w4
  let m6_3_3 := mulSplitN L w3 w3
  let out_6 := 2 * m6_0_6.1 + 2 * m6_1_5.1 + 2 * m6_2_4.1 + m6_3_3.1 + car_5
  let l7_0_7 := mulLowN L w0 w7
  let l7_1_6 := mulLowN L w1 w6
  let l7_2_5 := mulLowN L w2 w5
  let l7_3_4 := mulLowN L w3 w4
  let r7 := add24SafeList m24 [m6_0_6.2, m6_0_6.2, m6_1_5.2, m6_1_5.2, m6_2_4.2, m6_2_4.2, m6_3_3.2, l7_0_7, l7_0_7, l7_1_6, l7_1_6, l7_2_5, l7_2_5, l7_3_4, l7_3_4]
  if r7.1 then (true, out_4, out_5, out_6, r7.2) else (false, 0, 0, 0, 0)

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_w1 : {v : Bool × ℕ × ℕ × ℕ × ℕ // v = seqVal2 f4_w0.val (computeF4W1 cachedM24L.val f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
noncomputable def f4_4 : ℕ := f4_w1.val.2.1
noncomputable def f4_5 : ℕ := f4_w1.val.2.2.1
noncomputable def f4_6 : ℕ := f4_w1.val.2.2.2.1
noncomputable def f4_7 : ℕ := f4_w1.val.2.2.2.2
noncomputable def f4_4_ps : List (ℕ × ℕ) := [(6741708, 528), (6841687, 420), (6940094, 444), (7048670, 408), (7157978, 492), (7261114, 540), (7373422, 420), (7477304, 444), (7591250, 504), (7702352, 480), (7822746, 528), (7935826, 504), (8060228, 540), (8179190, 456), (8287128, 504), (8430772, 528), (8556699, 480), (8671244, 444), (8812960, 720), (8943334, 576), (9071296, 468), (9212544, 492), (9337808, 480), (9490615, 528), (9633150, 480), (9767992, 528), (9916220, 540), (10064508, 576), (10213176, 576), (10371142, 504), (10525284, 576), (10673346, 552), (10836094, 624), (11005697, 516), (11163542, 564), (11329795, 576), (11489448, 516), (11670568, 600), (11835774, 552), (12018759, 552), (12197238, 516), (12375954, 564), (12562644, 588), (12746534, 588), (12937030, 672), (13130629, 552), (13327544, 588), (13513734, 648), (13725560, 696), (13922684, 600), (14139732, 624), (14332872, 612), (14546706, 576), (14778111, 720), (14981040, 648), (15212716, 600), (15436088, 768), (15655202, 696), (15884692, 792), (16129497, 684), (16367906, 624), (16605908, 636), (16862072, 660), (17091246, 624), (17356839, 708), (17606548, 708), (17873002, 732), (18126308, 672), (18405365, 648), (18674092, 696), (18942800, 744), (19229398, 720), (19513846, 660), (19793860, 712), (20073717, 768), (20395804, 792), (20679608, 708), (20986350, 792), (21291898, 744), (21609346, 672), (21929736, 732), (22246005, 780), (22582680, 744), (22902364, 780), (23241407, 816), (23576346, 864), (23938582, 732), (24275402, 804), (24635542, 792), (25003988, 876), (25356594, 756), (25743329, 804), (26114958, 816), (26484040, 912), (26875372, 984), (27295420, 876), (27661418, 864), (28082868, 984), (28491870, 792), (28894422, 888), (29337051, 828), (29762482, 876), (30197945, 924), (30634102, 912), (31081448, 924), (31536156, 936), (31986258, 852), (32465258, 936), (32936374, 876), (33421472, 900), (33905689, 1008), (34395554, 936), (34899769, 960), (35405060, 864), (35927318, 912), (36442048, 984), (36982389, 1020), (37507784, 984), (38064256, 1020), (38618506, 972), (39169687, 1020), (39759946, 1068), (40307956, 972), (40915090, 1080), (41510259, 1128), (42109846, 1008), (42702536, 1080), (43363184, 1080), (43959852, 1104), (44605536, 1236), (45259154, 1116), (45907413, 1332), (46576418, 1104), (47243510, 1236), (47936425, 1128), (48629935, 1140), (49335436, 1416), (50059604, 1128), (50778493, 1188), (51517628, 1176), (52257308, 1224), (53005374, 1176), (53770468, 1236), (54574848, 1236), (55330652, 1236), (56149982, 1224), (56938388, 1296), (57789297, 1248), (58629252, 1236), (59438582, 1404), (60324862, 1356), (61199910, 1272), (62057232, 1308), (62971439, 1464), (63904488, 1536), (64773604, 1344), (65749825, 1464), (66694104, 1344)]
noncomputable def f4_4_pq : ℕ × ℕ := (4172531369, 58462403359352832)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_4_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 f4_4 f4_4_ps = (true, f4_4_pq)) := ⟨by decide +kernel⟩
noncomputable def f4_5_ps : List (ℕ × ℕ) := [(67631416, 1572), (68628792, 1380), (69598256, 1372), (70615496, 1428), (71620239, 1464), (72661442, 1536), (73694086, 1464), (74763579, 1464), (75838952, 1608), (76944938, 1620), (78028368, 1524), (79165503, 1572), (80300044, 1692), (81440464, 1536), (82617322, 1644), (83791100, 1716), (85020572, 1560), (86247094, 1632), (87456502, 1620), (88738673, 1740), (89989627, 1632), (91286088, 1716), (92604862, 1644), (93937368, 1836), (95244118, 1716), (96656608, 1692), (98034850, 1776), (99428662, 1740), (100836606, 1776), (102292418, 1848), (103776126, 1860), (105233002, 1972), (106742951, 1860), (108291968, 1896), (109824554, 1896), (111397936, 1908), (112992733, 1936), (114608018, 2004), (116260042, 1936), (117903782, 1968), (119574842, 2160), (121322820, 2200), (123016030, 2124), (124807503, 2160), (126536134, 2172), (128381532, 2040), (130213213, 2304), (132063368, 2208), (133946940, 2256), (135851606, 2292), (137814733, 2292), (139779469, 2172), (141748818, 2304), (143772166, 2592), (145815492, 2556), (147881111, 2400), (150003876, 2376), (152123720, 2772), (154300626, 2392), (156520196, 2676), (158707674, 2532), (160980855, 2652), (163277460, 2584), (165610468, 2592), (167920624, 2748), (170351273, 2616), (172737964, 2616), (175205308, 2584), (177699763, 2772), (180205464, 2928), (182775619, 2844), (185384910, 2868), (188002626, 2748), (190661041, 2952), (193383174, 3168), (196118392, 2928), (198908666, 3540), (201720125, 3108), (204574454, 3060), (207477033, 3564), (210413473, 3108), (213408556, 3180), (216414808, 3120), (219520668, 3576), (222570654, 3216), (225758744, 3504), (228923484, 3372), (232187101, 3352), (235459652, 3384), (238814002, 3504), (242170492, 3312), (245583736, 3580), (249070567, 3540), (252587504, 3636), (256146069, 3576), (259808176, 3564), (263423069, 3672), (267162136, 3552), (270935098, 3672), (274745201, 4152), (278647366, 3816), (282627672, 3708), (286518781, 3864), (290618573, 4020), (294686422, 3888), (298880914, 4224), (303062846, 4488), (307357224, 4284), (311644980, 4236), (316073206, 4080), (320498747, 4320), (325040406, 4092), (329630497, 4452), (334254456, 4752), (338919574, 4500), (343734463, 4572), (348567044, 4572), (353493080, 4572), (358455522, 4560), (363428881, 4872), (368649794, 4596), (373775648, 4716), (379000106, 5034), (384338716, 4728), (389745225, 4860), (395237834, 5040), (400793780, 4932), (406416378, 5148), (412129003, 5076), (417891822, 5172), (423791992, 5224), (429744490, 5820), (435716628, 5364), (441888723, 5256), (448040232, 5544), (454313896, 5832), (460698090, 5592), (467176057, 6024), (473715782, 5668), (480344952, 5676), (487107605, 5964), (493885224, 5844), (500862568, 6240), (507822275, 6100), (514972620, 6216), (522145927, 6096), (529438456, 6532), (536905124, 6468), (544375511, 6372), (551983828, 6540), (559733566, 6876), (567564819, 6588), (575450192, 6684), (583551295, 6756), (591694306, 6756), (599967854, 7128), (608312546, 7024), (616864639, 7044)]
noncomputable def f4_5_pq : ℕ × ℕ := (39556613592, 549940775579194024)
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_5_box : PLift (checkProfAndPQTree cachedProfileCtx.val 158 f4_5 f4_5_ps = (true, f4_5_pq)) := ⟨by decide +kernel⟩
noncomputable def f4_6_ps : List (ℕ × ℕ) := [(625450956, 7176), (634149121, 7452), (643132034, 7932), (651981052, 7284), (661086766, 7548), (670342746, 8136), (679715872, 7932), (689211035, 7704), (698732792, 8188), (708566162, 8472), (718438528, 8088), (728469046, 8292), (738510963, 8332), (748930004, 8616), (759290272, 8700), (769879804, 8664), (780644632, 8628), (791438511, 8844), (802526421, 8728), (813650280, 9160), (825020932, 9548), (836491770, 9168), (848127231, 9412), (859941167, 9432), (871903054, 9312), (883971130, 9480), (896392772, 9940), (908773928, 9772), (921383272, 9840), (934221124, 9832), (947186675, 10272), (960419580, 10200), (973676152, 10560), (987195328, 10404), (1000954136, 10992), (1014838052, 10780), (1028931793, 11232), (1043205111, 11040), (1057667755, 10936), (1072471188, 11076), (1087200879, 11464), (1102298630, 11676), (1117703930, 11712), (1133141986, 12088), (1148734388, 12216), (1164814885, 11964), (1180865670, 12312), (1197276587, 12384), (1213890949, 12250), (1230689219, 12468), (1247655012, 13104), (1265058716, 13104), (1282574784, 13004), (1300270900, 13116), (1318279780, 13188), (1336583944, 13636), (1355062394, 14004), (1373767275, 13924), (1392888358, 14124), (1411949101, 14124), (1431581264, 14940), (1451498764, 14692), (1471460913, 15136), (1491794042, 14832), (1512410212, 15084), (1533293568, 15668), (1554498143, 15180), (1576026014, 15588), (1597771312, 15852), (1619905709, 16740), (1642130037, 16572), (1664934126, 16488), (1687887838, 16800), (1711097893, 17484), (1734861834, 17176), (1758705169, 17436), (1783047908, 17832), (1807550022, 17736), (1832567884, 17904), (1857852648, 17952), (1883382093, 18756), (1909435615, 18660), (1935739196, 18828), (1962378848, 19920), (1989409345, 19320), (2016912140, 19484), (2044586991, 20592), (2072840714, 20008), (2101333044, 20284), (2130283033, 20376), (2159687596, 20784), (2189342905, 21084), (2219445618, 21184), (2250089626, 21780), (2281056510, 21964), (2312401491, 22020), (2344186637, 22504), (2376404430, 22704), (2409212980, 22876), (2442223340, 23424), (2475890912, 23064), (2509871140, 24460), (2544381484, 24300), (2579400326, 24832), (2614726174, 24396), (2650767553, 25360), (2687166846, 25020), (2724086280, 25868), (2761398982, 25956), (2799330336, 26012), (2837908652, 26872), (2876795436, 26740), (2916160738, 27208), (2956223070, 27372), (2996967926, 27544), (3037949889, 28588), (3079625334, 28752), (3121903648, 29232), (3164699300, 29664), (3208076994, 31768), (3252098178, 30008), (3296653305, 30436), (3341799780, 31788), (3387777696, 31704), (3434032464, 31672), (3481084089, 32116), (3528867852, 32752), (3577132127, 32856), (3626048183, 32800), (3675820490, 33904), (3726121594, 34364), (3777083097, 34368), (3828843146, 34488), (3881268671, 35484), (3934363624, 36012), (3988231983, 36132), (4042654740, 36556), (4098107434, 37320), (4153983178, 38568), (4210909228, 38180), (4268479382, 38496), (4326795854, 39288), (4385939312, 39556), (4445869808, 40036), (4506688636, 40620), (4568110933, 40824), (4630746822, 42004), (4693988224, 43068), (4757964277, 42932), (4822944538, 43324), (4888868268, 45112), (4955683047, 44596), (5023200494, 44700), (5091789629, 45832), (5161240041, 46596), (5231756732, 47040), (5303049128, 46844), (5375457959, 47772)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_6_box : PLift (checkProfileTree cachedProfileCtx.val 158 f4_6 f4_6_ps = true) := ⟨by decide +kernel⟩
noncomputable def f4_7_ps : List (ℕ × ℕ) := [(5448769900, 47764), (5523152454, 49120), (5598441221, 51164), (5674660413, 50020), (5752214118, 50144), (5830515537, 51484), (5909940182, 52912), (5990419872, 52840), (6072243198, 53732), (6154940913, 55476), (6238639668, 54968), (6323657950, 54832), (6409867368, 56500), (6497069587, 57320), (6585542060, 57624), (6675301021, 60492), (6765972994, 58772), (6858257886, 60148), (6951552542, 61572), (7046140356, 62736), (7141856599, 62756), (7239079479, 63676), (7337584013, 63540), (7437240436, 66888), (7538572428, 65912), (7640981608, 67192), (7744942385, 67162), (7850048913, 69340), (7956879733, 69876), (8064870457, 69680), (8174583518, 70364), (8285685098, 71272), (8398233768, 71584), (8512091972, 73152), (8627908187, 74604), (8745050858, 76404), (8863576904, 76696), (8984164844, 77524), (9106005154, 78816), (9229488042, 79168), (9354965874, 79616), (9481964942, 82520), (9610319830, 84076), (9740731021, 82984), (9873200248, 84496), (10006748361, 86820), (10142536723, 87992), (10280056594, 88252), (10419602389, 88484), (10560710132, 90400), (10703742502, 90648), (10848991296, 92156), (10995958768, 93712), (11144770683, 95368), (11295936168, 95700), (11448858541, 96868), (11604023982, 98560), (11761275970, 100644), (11920251038, 101604), (12081815307, 103680), (12245398712, 103544), (12411112317, 105412), (12579117334, 105536), (12749190389, 108248), (12921918188, 108308), (13096595717, 111156), (13273642908, 111492), (13453652972, 114200), (13635334987, 114892), (13819632558, 116452), (14006639371, 119068), (14195931140, 119992), (14387835498, 121028), (14582609398, 125380), (14779456709, 124308), (14978905833, 124840), (15181630833, 127180), (15386792055, 129408), (15594459230, 130652), (15805163336, 131904), (16018749767, 133576), (16234838210, 135052), (16454203624, 138000), (16676449453, 138792), (16901697826, 142188), (17129277575, 143340), (17360890292, 146644), (17595122877, 146972), (17832432648, 148812), (18073156709, 150248), (18316668313, 151636), (18564136789, 154764), (18814186264, 158272), (19068243911, 157664), (19325175237, 160100), (19585522642, 161464), (19849794814, 164084), (20117523474, 166736), (20388321854, 169568), (20663234620, 171800), (20941695086, 172552), (21223564520, 175808), (21509646010, 178316), (21799618579, 180100), (22093060727, 183568), (22390188101, 184108), (22692380335, 187476), (22997772230, 189116), (23306943431, 191800), (23621185954, 195060), (23938947062, 197828), (24260956166, 199216), (24587584204, 203168), (24918497095, 206688), (25253368289, 207560), (25593380108, 209352), (25937851266, 213244), (26286066096, 216484), (26640041220, 219008), (26998057280, 222992), (27361185485, 224224), (27728678560, 229984), (28101575396, 231416), (28479507780, 232332), (28862016061, 237728), (29249610006, 239828), (29643074652, 242300), (30041109844, 246472), (30444578155, 248820), (30853641130, 251960), (31267522891, 255204), (31687863633, 260328), (32113209424, 262508), (32544375767, 266452), (32981134321, 268662), (33424029246, 272352), (33872630296, 274420), (34326959951, 279532), (34787690394, 282568), (35254632492, 288252), (35727439243, 293984), (36206399912, 294512), (36692267645, 297004), (37184049050, 300528), (37683225433, 307548), (38188121868, 310592), (38700089911, 317668), (39218712718, 318164), (39744846313, 320268), (40277311010, 326792), (40816905500, 332652), (41363912985, 334956), (41918487100, 338356), (42479613258, 344468), (43048759575, 349588), (43625572657, 352784), (44209768362, 358608), (44801519982, 362764)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_7_box : PLift (checkProfileTree cachedProfileCtx.val 158 f4_7 f4_7_ps = true) := ⟨by decide +kernel⟩
def psF4 : List (ℕ × ℕ) := f4_0_ps ++ f4_1_ps ++ f4_2_ps ++ f4_3_ps ++ f4_4_ps ++ f4_5_ps ++ f4_6_ps ++ f4_7_ps
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_6_pref_up : {v : ℕ × ℕ // v = Mac47.PQProfile.pqTree24 cachedProfileCtx.val.b48 cachedProfileCtx.val.b48sq cachedProfileCtx.val.mask24_48_4096 (initPos4Up - 6 * L) (truncLow24S (initPos4Up - 6 * L) f4_6)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_6_pref_lo : {v : ℕ × ℕ // v = Mac47.PQProfile.pqTree24 cachedProfileCtx.val.b48 cachedProfileCtx.val.b48sq cachedProfileCtx.val.mask24_48_4096 (initPos4Lo - 6 * L) (truncLow24S (initPos4Lo - 6 * L) f4_6)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def st4_67_blks : {v : List ℕ // v = Mac47.StreamProfile.splitRange24 65536 184 132 f4_6 ++ Mac47.StreamProfile.splitRange24 65536 0 316 f4_7} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


theorem computeF4W1_sound {w0 w1 w2 w3 w4 w5 w6 w7 out4 out5 out6 out7 : ℕ}
    (hw0 : Chunk24 L (fk 2) 0 w0)
    (hw1 : Chunk24 L (fk 2) 1 w1)
    (hw2 : Chunk24 L (fk 2) 2 w2)
    (hw3 : Chunk24 L (fk 2) 3 w3)
    (hw4 : Chunk24 L (fk 2) 4 w4)
    (hw5 : Chunk24 L (fk 2) 5 w5)
    (hw6 : Chunk24 L (fk 2) 6 w6)
    (hw7 : Chunk24 L (fk 2) 7 w7)
    (hbd7 : ∀ k < 7 * L, fk 4 k < 2 ^ 24)
    (hp_0_6 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 0 6 k < 2 ^ 24)
    (hp_1_5 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 1 5 k < 2 ^ 24)
    (hp_2_4 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 2 4 k < 2 ^ 24)
    (hp_3_3 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 3 3 k < 2 ^ 24)
    (hp_0_7 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 0 7 k < 2 ^ 24)
    (hp_1_6 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 1 6 k < 2 ^ 24)
    (hp_2_5 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 2 5 k < 2 ^ 24)
    (hp_3_4 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 3 4 k < 2 ^ 24)
    (hok : computeF4W1 (mkMask24_48 (L / 2)) w0 w1 w2 w3 w4 w5 w6 w7 = (true, out4, out5, out6, out7)) :
    Chunk24 L (fk 4) 4 out4 ∧ Chunk24 L (fk 4) 5 out5 ∧ Chunk24 L (fk 4) 6 out6 ∧ Chunk24 L (fk 4) 7 out7 := by
  unfold computeF4W1 at hok; dsimp only at hok
  have hconv_eq : ∀ k, fk 4 k = Mac47.Const.conv (fk 2) (fk 2) k := fun k => by rw [show (4 : ℕ) = 2 + 2 from rfl, fk_add]
  have hbd_sub : ∀ a b, a + b ≤ 5 → ∀ k < 2 * L, hsub (fk 2) (fk 2) L a b k < 2 ^ 24 := fun a b hab k hk =>
    lt_of_le_of_lt (hsub_le_conv L a b k (fk 2) (fk 2)) (by rw [← hconv_eq]; exact hbd7 _ (by rw [Nat.mul_comm L (a + b)]; have h1 : (a + b + 2) * L ≤ 7 * L := Nat.mul_le_mul_right L (by omega); rw [Nat.add_mul] at h1; omega))
  have hp3_0_3 := mulHighN_spec_sub hw0.1 hw3.1 (hbd_sub 0 3 (by omega))
  have hp3_1_2 := mulHighN_spec_sub hw1.1 hw2.1 (hbd_sub 1 2 (by omega))
  have hm4_0_4 := mulSplitN_spec_sub hw0.1 hw4.1 (hbd_sub 0 4 (by omega))
  have hm4_1_3 := mulSplitN_spec_sub hw1.1 hw3.1 (hbd_sub 1 3 (by omega))
  have hm4_2_2 := mulSplitN_spec_sub hw2.1 hw2.1 (hbd_sub 2 2 (by omega))
  have hm5_0_5 := mulSplitN_spec_sub hw0.1 hw5.1 (hbd_sub 0 5 (by omega))
  have hm5_1_4 := mulSplitN_spec_sub hw1.1 hw4.1 (hbd_sub 1 4 (by omega))
  have hm5_2_3 := mulSplitN_spec_sub hw2.1 hw3.1 (hbd_sub 2 3 (by omega))
  have hm6_0_6 := mulSplitN_spec_sub hw0.1 hw6.1 hp_0_6
  have hm6_1_5 := mulSplitN_spec_sub hw1.1 hw5.1 hp_1_5
  have hm6_2_4 := mulSplitN_spec_sub hw2.1 hw4.1 hp_2_4
  have hm6_3_3 := mulSplitN_spec_sub hw3.1 hw3.1 hp_3_3
  have hl7_0_7 := mulLowN_spec_sub hw0.1 hw7.1 (fun k hk => hp_0_7 k (by omega))
  have hl7_1_6 := mulLowN_spec_sub hw1.1 hw6.1 (fun k hk => hp_1_6 k (by omega))
  have hl7_2_5 := mulLowN_spec_sub hw2.1 hw5.1 (fun k hk => hp_2_5 k (by omega))
  have hl7_3_4 := mulLowN_spec_sub hw3.1 hw4.1 (fun k hk => hp_3_4 k (by omega))
  rcases hr7 : add24SafeList (mkMask24_48 (L / 2)) [(mulSplitN L w0 w6).2, (mulSplitN L w0 w6).2, (mulSplitN L w1 w5).2, (mulSplitN L w1 w5).2, (mulSplitN L w2 w4).2, (mulSplitN L w2 w4).2, (mulSplitN L w3 w3).2, mulLowN L w0 w7, mulLowN L w0 w7, mulLowN L w1 w6, mulLowN L w1 w6, mulLowN L w2 w5, mulLowN L w2 w5, mulLowN L w3 w4, mulLowN L w3 w4] with ⟨ok7, c7⟩
  rw [hr7] at hok; cases ok7
  · simp at hok
  · simp only [Bool.true_and, Bool.and_true, ↓reduceIte] at hok
    have h2L_7 : 2 * (L / 2) = L := by decide
    have hfs_7 := add24SafeList_spec (M0 := (L / 2)) _ [fun r => hsub (fk 2) (fk 2) L 0 6 (L + r), fun r => hsub (fk 2) (fk 2) L 0 6 (L + r), fun r => hsub (fk 2) (fk 2) L 1 5 (L + r), fun r => hsub (fk 2) (fk 2) L 1 5 (L + r), fun r => hsub (fk 2) (fk 2) L 2 4 (L + r), fun r => hsub (fk 2) (fk 2) L 2 4 (L + r), fun r => hsub (fk 2) (fk 2) L 3 3 (L + r), fun r => hsub (fk 2) (fk 2) L 0 7 r, fun r => hsub (fk 2) (fk 2) L 0 7 r, fun r => hsub (fk 2) (fk 2) L 1 6 r, fun r => hsub (fk 2) (fk 2) L 1 6 r, fun r => hsub (fk 2) (fk 2) L 2 5 r, fun r => hsub (fk 2) (fk 2) L 2 5 r, fun r => hsub (fk 2) (fk 2) L 3 4 r, fun r => hsub (fk 2) (fk 2) L 3 4 r] c7 (by decide) (by rw [h2L_7]; exact (List.Forall₂.cons ⟨hm6_0_6.2, fun r hr => hp_0_6 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hm6_0_6.2, fun r hr => hp_0_6 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hm6_1_5.2, fun r hr => hp_1_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hm6_1_5.2, fun r hr => hp_1_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hm6_2_4.2, fun r hr => hp_2_4 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hm6_2_4.2, fun r hr => hp_2_4 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hm6_3_3.2, fun r hr => hp_3_3 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hl7_0_7, fun r hr => hp_0_7 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_0_7, fun r hr => hp_0_7 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_1_6, fun r hr => hp_1_6 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_1_6, fun r hr => hp_1_6 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_2_5, fun r hr => hp_2_5 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_2_5, fun r hr => hp_2_5 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_3_4, fun r hr => hp_3_4 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_3_4, fun r hr => hp_3_4 r (by omega)⟩ List.Forall₂.nil)))))))))))))))) hr7
    rw [h2L_7] at hfs_7
    have heq_7 : ∀ r < L, listFunSum [fun r => hsub (fk 2) (fk 2) L 0 6 (L + r), fun r => hsub (fk 2) (fk 2) L 0 6 (L + r), fun r => hsub (fk 2) (fk 2) L 1 5 (L + r), fun r => hsub (fk 2) (fk 2) L 1 5 (L + r), fun r => hsub (fk 2) (fk 2) L 2 4 (L + r), fun r => hsub (fk 2) (fk 2) L 2 4 (L + r), fun r => hsub (fk 2) (fk 2) L 3 3 (L + r), fun r => hsub (fk 2) (fk 2) L 0 7 r, fun r => hsub (fk 2) (fk 2) L 0 7 r, fun r => hsub (fk 2) (fk 2) L 1 6 r, fun r => hsub (fk 2) (fk 2) L 1 6 r, fun r => hsub (fk 2) (fk 2) L 2 5 r, fun r => hsub (fk 2) (fk 2) L 2 5 r, fun r => hsub (fk 2) (fk 2) L 3 4 r, fun r => hsub (fk 2) (fk 2) L 3 4 r] r = (fk 4) (L * 7 + r) := by
      intro r hr
      rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 2) 7 hr]
      dsimp only [listFunSum]
      rw [if_neg (by decide : (7 : ℕ) ≠ 0)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
      try simp only [hsub_sym (fk 2) L 4 3 r, hsub_sym (fk 2) L 5 2 r, hsub_sym (fk 2) L 6 1 r, hsub_sym (fk 2) L 7 0 r, hsub_sym (fk 2) L 4 2 (L + r), hsub_sym (fk 2) L 5 1 (L + r), hsub_sym (fk 2) L 6 0 (L + r)]
      generalize hsub (fk 2) (fk 2) L = H_sub; try ring
    have hc7 : Chunk24 L (fk 4) 7 c7 := ⟨hfs_7.1.trans (word_congr heq_7), fun r hr => by rw [← heq_7 r hr]; exact hfs_7.2 r hr⟩
    simp only [Prod.mk.injEq, true_and] at hok
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hok
    refine ⟨⟨?_, fun r hr => hbd7 _ (by omega)⟩, ⟨?_, fun r hr => hbd7 _ (by omega)⟩, ⟨?_, fun r hr => hbd7 _ (by omega)⟩, hc7⟩
    · rw [hp3_0_3, hp3_1_2, hm4_0_4.1, hm4_1_3.1, hm4_2_2.1]; simp only [Mac47.Stage2.word_mul_left, Mac47.Stage2.word_add]; apply word_congr; intro r hr
      rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 2) 4 hr]
      rw [if_neg (by decide : (4 : ℕ) ≠ 0)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
      try simp only [hsub_sym (fk 2) L 3 1 r, hsub_sym (fk 2) L 4 0 r, hsub_sym (fk 2) L 2 1 (L + r), hsub_sym (fk 2) L 3 0 (L + r)]
      generalize hsub (fk 2) (fk 2) L = H_sub; try ring
    · rw [hm4_0_4.2, hm4_1_3.2, hm4_2_2.2, hm5_0_5.1, hm5_1_4.1, hm5_2_3.1]; simp only [Mac47.Stage2.word_mul_left, Mac47.Stage2.word_add]; apply word_congr; intro r hr
      rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 2) 5 hr]
      rw [if_neg (by decide : (5 : ℕ) ≠ 0)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
      try simp only [hsub_sym (fk 2) L 3 2 r, hsub_sym (fk 2) L 4 1 r, hsub_sym (fk 2) L 5 0 r, hsub_sym (fk 2) L 3 1 (L + r), hsub_sym (fk 2) L 4 0 (L + r)]
      generalize hsub (fk 2) (fk 2) L = H_sub; try ring
    · rw [hm5_0_5.2, hm5_1_4.2, hm5_2_3.2, hm6_0_6.1, hm6_1_5.1, hm6_2_4.1, hm6_3_3.1]; simp only [Mac47.Stage2.word_mul_left, Mac47.Stage2.word_add]; apply word_congr; intro r hr
      rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 2) 6 hr]
      rw [if_neg (by decide : (6 : ℕ) ≠ 0)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
      try simp only [hsub_sym (fk 2) L 4 2 r, hsub_sym (fk 2) L 5 1 r, hsub_sym (fk 2) L 6 0 r, hsub_sym (fk 2) L 3 2 (L + r), hsub_sym (fk 2) L 4 1 (L + r), hsub_sym (fk 2) L 5 0 (L + r)]
      generalize hsub (fk 2) (fk 2) L = H_sub; try ring

theorem f4_w1_v : Chunk24 L (fk 4) 4 f4_w1.val.2.1 ∧ Chunk24 L (fk 4) 5 f4_w1.val.2.2.1 ∧ Chunk24 L (fk 4) 6 f4_w1.val.2.2.2.1 ∧ Chunk24 L (fk 4) 7 f4_w1.val.2.2.2.2 := by
  have hp := ok_cb_f4_pairs.down; simp only [Bool.and_eq_true] at hp
  have hok : computeF4W1 (mkMask24_48 (L / 2)) f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 = (true, f4_w1.val.2.1, f4_w1.val.2.2.1, f4_w1.val.2.2.2.1, f4_w1.val.2.2.2.2) :=
    (congrArg (fun m => computeF4W1 m f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7) cachedM24L.property.symm).trans ((dropSeq2 f4_w1.property).symm.trans (prod_true_eq rfl))
  exact computeF4W1_sound f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v f2_7_v fk4_lt24_7 (pair_sub_bound_coarsen8 (by decide) f2_0_ppq.1 f2_6_ppq.1 hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 f2_5_ppq.1 hp.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 f2_4_ppq.1 hp.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_3_ppq.1 f2_3_ppq.1 hp.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_0_ppq.1 f2_7_ppq.1 hp.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 f2_6_ppq.1 hp.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 f2_5_ppq.1 hp.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_3_ppq.1 f2_4_ppq.1 hp.1.1.1.1.1.1.1.2) hok
theorem f4_4_v : Chunk24 L (fk 4) 4 f4_4 := f4_w1_v.1
theorem f4_5_v : Chunk24 L (fk 4) 5 f4_5 := f4_w1_v.2.1
theorem f4_6_v : Chunk24 L (fk 4) 6 f4_6 := f4_w1_v.2.2.1
theorem f4_7_v : Chunk24 L (fk 4) 7 f4_7 := f4_w1_v.2.2.2

theorem f4_4_ppq : chunkProfileValid L 158 (fk 4) 4 f4_4_ps ∧ f4_4_pq.1 = ∑ r ∈ range L, fk 4 (L * 4 + r) ∧ f4_4_pq.2 = ∑ r ∈ range L, r * fk 4 (L * 4 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f4_4_v f4_4_box.down
theorem f4_5_ppq : chunkProfileValid L 158 (fk 4) 5 f4_5_ps ∧ f4_5_pq.1 = ∑ r ∈ range L, fk 4 (L * 5 + r) ∧ f4_5_pq.2 = ∑ r ∈ range L, r * fk 4 (L * 5 + r) :=
  chunkProfileValid_of_checkProfAndPQ cachedProfileCtx_valid (by decide) f4_5_v f4_5_box.down
theorem f4_6_prof : chunkProfileValid L 158 (fk 4) 6 f4_6_ps := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) f4_6_v f4_6_box.down
theorem f4_7_prof : chunkProfileValid L 158 (fk 4) 7 f4_7_ps := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) f4_7_v f4_7_box.down
theorem psF4_valid : profileListValid (fk 4) (8 * 158) psF4 := by
  have h0 := profileListValid_of_chunk0 f4_0_ppq.1
  have h1 := profileListValid_append_chunk (by decide) h0 f4_1_ppq.1
  have h2 := profileListValid_append_chunk (by decide) h1 f4_2_ppq.1
  have h3 := profileListValid_append_chunk (by decide) h2 f4_3_ppq.1
  have h4 := profileListValid_append_chunk (by decide) h3 f4_4_ppq.1
  have h5 := profileListValid_append_chunk (by decide) h4 f4_5_ppq.1
  have h6 := profileListValid_append_chunk (by decide) h5 f4_6_prof
  exact profileListValid_append_chunk (by decide) h6 f4_7_prof


end Mac47.Exec2
end
