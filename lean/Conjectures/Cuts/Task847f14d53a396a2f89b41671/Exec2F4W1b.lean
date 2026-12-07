import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F4W1a

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

def computeF4C6 (w0 w1 w2 w3 w4 w5 w6 : ℕ) : ℕ :=
  let p5_0_5 := mulHighN L w0 w5
  let p5_1_4 := mulHighN L w1 w4
  let p5_2_3 := mulHighN L w2 w3
  let l6_0_6 := mulLowN L w0 w6
  let l6_1_5 := mulLowN L w1 w5
  let l6_2_4 := mulLowN L w2 w4
  let l6_3_3 := mulLowN L w3 w3
  2 * p5_0_5 + 2 * p5_1_4 + 2 * p5_2_3 + 2 * l6_0_6 + 2 * l6_1_5 + 2 * l6_2_4 + l6_3_3

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_6_val : {v : ℕ // v = seqVal2 f4_w1a.val (computeF4C6 f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
def f4_6 : ℕ := f4_6_val.val
def f4_6_ps : List (ℕ × ℕ) := [(625450956, 7176), (634149121, 7452), (643132034, 7932), (651981052, 7284), (661086766, 7548), (670342746, 8136), (679715872, 7932), (689211035, 7704), (698732792, 8188), (708566162, 8472), (718438528, 8088), (728469046, 8292), (738510963, 8332), (748930004, 8616), (759290272, 8700), (769879804, 8664), (780644632, 8628), (791438511, 8844), (802526421, 8728), (813650280, 9160), (825020932, 9548), (836491770, 9168), (848127231, 9412), (859941167, 9432), (871903054, 9312), (883971130, 9480), (896392772, 9940), (908773928, 9772), (921383272, 9840), (934221124, 9832), (947186675, 10272), (960419580, 10200), (973676152, 10560), (987195328, 10404), (1000954136, 10992), (1014838052, 10780), (1028931793, 11232), (1043205111, 11040), (1057667755, 10936), (1072471188, 11076), (1087200879, 11464), (1102298630, 11676), (1117703930, 11712), (1133141986, 12088), (1148734388, 12216), (1164814885, 11964), (1180865670, 12312), (1197276587, 12384), (1213890949, 12250), (1230689219, 12468), (1247655012, 13104), (1265058716, 13104), (1282574784, 13004), (1300270900, 13116), (1318279780, 13188), (1336583944, 13636), (1355062394, 14004), (1373767275, 13924), (1392888358, 14124), (1411949101, 14124), (1431581264, 14940), (1451498764, 14692), (1471460913, 15136), (1491794042, 14832), (1512410212, 15084), (1533293568, 15668), (1554498143, 15180), (1576026014, 15588), (1597771312, 15852), (1619905709, 16740), (1642130037, 16572), (1664934126, 16488), (1687887838, 16800), (1711097893, 17484), (1734861834, 17176), (1758705169, 17436), (1783047908, 17832), (1807550022, 17736), (1832567884, 17904), (1857852648, 17952), (1883382093, 18756), (1909435615, 18660), (1935739196, 18828), (1962378848, 19920), (1989409345, 19320), (2016912140, 19484), (2044586991, 20592), (2072840714, 20008), (2101333044, 20284), (2130283033, 20376), (2159687596, 20784), (2189342905, 21084), (2219445618, 21184), (2250089626, 21780), (2281056510, 21964), (2312401491, 22020), (2344186637, 22504), (2376404430, 22704), (2409212980, 22876), (2442223340, 23424), (2475890912, 23064), (2509871140, 24460), (2544381484, 24300), (2579400326, 24832), (2614726174, 24396), (2650767553, 25360), (2687166846, 25020), (2724086280, 25868), (2761398982, 25956), (2799330336, 26012), (2837908652, 26872), (2876795436, 26740), (2916160738, 27208), (2956223070, 27372), (2996967926, 27544), (3037949889, 28588), (3079625334, 28752), (3121903648, 29232), (3164699300, 29664), (3208076994, 31768), (3252098178, 30008), (3296653305, 30436), (3341799780, 31788), (3387777696, 31704), (3434032464, 31672), (3481084089, 32116), (3528867852, 32752), (3577132127, 32856), (3626048183, 32800), (3675820490, 33904), (3726121594, 34364), (3777083097, 34368), (3828843146, 34488), (3881268671, 35484), (3934363624, 36012), (3988231983, 36132), (4042654740, 36556), (4098107434, 37320), (4153983178, 38568), (4210909228, 38180), (4268479382, 38496), (4326795854, 39288), (4385939312, 39556), (4445869808, 40036), (4506688636, 40620), (4568110933, 40824), (4630746822, 42004), (4693988224, 43068), (4757964277, 42932), (4822944538, 43324), (4888868268, 45112), (4955683047, 44596), (5023200494, 44700), (5091789629, 45832), (5161240041, 46596), (5231756732, 47040), (5303049128, 46844), (5375457959, 47772)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def f4_6_box : PLift (checkProfileTree cachedProfileCtx.val 158 (seqVal2 f4_6_val.val f4_6) f4_6_ps = true) := ⟨by decide +kernel⟩

-- ==================== Theorems ====================
theorem computeF4C6_sound {w0 w1 w2 w3 w4 w5 w6 : ℕ}
    (hw0 : Chunk24 L (fk 2) 0 w0)
    (hw1 : Chunk24 L (fk 2) 1 w1)
    (hw2 : Chunk24 L (fk 2) 2 w2)
    (hw3 : Chunk24 L (fk 2) 3 w3)
    (hw4 : Chunk24 L (fk 2) 4 w4)
    (hw5 : Chunk24 L (fk 2) 5 w5)
    (hw6 : Chunk24 L (fk 2) 6 w6)
    (hbd7 : ∀ k < 7 * L, fk 4 k < 2 ^ 24)
    (hp_0_6 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 0 6 k < 2 ^ 24)
    (hp_1_5 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 1 5 k < 2 ^ 24)
    (hp_2_4 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 2 4 k < 2 ^ 24)
    (hp_3_3 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 3 3 k < 2 ^ 24)
    : Chunk24 L (fk 4) 6 (computeF4C6 w0 w1 w2 w3 w4 w5 w6) := by
  unfold computeF4C6; dsimp only
  have hconv_eq : ∀ k, fk 4 k = M847f.Const.conv (fk 2) (fk 2) k := fun k => by rw [show (4 : ℕ) = 2 + 2 from rfl, fk_add]
  have hbd_sub : ∀ a b, a + b ≤ 5 → ∀ k < 2 * L, hsub (fk 2) (fk 2) L a b k < 2 ^ 24 := fun a b hab k hk =>
    lt_of_le_of_lt (hsub_le_conv L a b k (fk 2) (fk 2)) (by rw [← hconv_eq]; exact hbd7 _ (by rw [Nat.mul_comm L (a + b)]; have h1 : (a + b + 2) * L ≤ 7 * L := Nat.mul_le_mul_right L (by omega); rw [Nat.add_mul] at h1; omega))
  have hp5_0_5 := mulHighN_spec_sub hw0.1 hw5.1 (hbd_sub 0 5 (by omega))
  have hp5_1_4 := mulHighN_spec_sub hw1.1 hw4.1 (hbd_sub 1 4 (by omega))
  have hp5_2_3 := mulHighN_spec_sub hw2.1 hw3.1 (hbd_sub 2 3 (by omega))
  have hl6_0_6 := mulLowN_spec_sub hw0.1 hw6.1 (fun k hk => hp_0_6 k (by omega))
  have hl6_1_5 := mulLowN_spec_sub hw1.1 hw5.1 (fun k hk => hp_1_5 k (by omega))
  have hl6_2_4 := mulLowN_spec_sub hw2.1 hw4.1 (fun k hk => hp_2_4 k (by omega))
  have hl6_3_3 := mulLowN_spec_sub hw3.1 hw3.1 (fun k hk => hp_3_3 k (by omega))
  refine ⟨?_, fun r hr => hbd7 _ (by omega)⟩
  rw [hp5_0_5, hp5_1_4, hp5_2_3, hl6_0_6, hl6_1_5, hl6_2_4, hl6_3_3]; simp only [M847f.Stage2.word_mul_left, M847f.Stage2.word_add]; apply word_congr; intro r hr
  rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 2) 6 hr]
  rw [if_neg (by decide : (6 : ℕ) ≠ 0)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
  try simp only [hsub_sym (fk 2) L 4 2 r, hsub_sym (fk 2) L 5 1 r, hsub_sym (fk 2) L 6 0 r, hsub_sym (fk 2) L 3 2 (L + r), hsub_sym (fk 2) L 4 1 (L + r), hsub_sym (fk 2) L 5 0 (L + r)]
  generalize hsub (fk 2) (fk 2) L = H_sub; try ring

theorem f4_6_v : Chunk24 L (fk 4) 6 f4_6 := by
  have hp := ok_cb_f4_pairs.down; simp only [Bool.and_eq_true] at hp
  have h := computeF4C6_sound f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v fk4_lt24_7 (pair_sub_bound_coarsen8 (by decide) f2_0_ppq.1 f2_6_ppq.1 hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 f2_5_ppq.1 hp.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 f2_4_ppq.1 hp.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_3_ppq.1 f2_3_ppq.1 hp.1.1.1.1.1.1.1.1.1.1.1.2)
  rwa [← (dropSeq2 f4_6_val.property)] at h
theorem f4_6_prof : chunkProfileValid L 158 (fk 4) 6 f4_6_ps := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) f4_6_v f4_6_box.down


end M847f.Exec2
end
