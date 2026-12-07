import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F4W1b

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

def computeF4C7 (m24 w0 w1 w2 w3 w4 w5 w6 w7 : ℕ) : Bool × ℕ :=
  add24Safe2 m24 [mulHighN L w0 w6, mulHighN L w1 w5, mulHighN L w2 w4, mulLowN L w0 w7, mulLowN L w1 w6, mulLowN L w2 w5, mulLowN L w3 w4] [mulHighN L w3 w3]

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_7_val : {v : Bool × ℕ // v = seqVal2 f4_6_box (computeF4C7 cachedM24L.val f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
def f4_7 : ℕ := f4_7_val.val.2
def f4_7_ps : List (ℕ × ℕ) := [(5448769900, 47764), (5523152454, 49120), (5598441221, 51164), (5674660413, 50020), (5752214118, 50144), (5830515537, 51484), (5909940182, 52912), (5990419872, 52840), (6072243198, 53732), (6154940913, 55476), (6238639668, 54968), (6323657950, 54832), (6409867368, 56500), (6497069587, 57320), (6585542060, 57624), (6675301021, 60492), (6765972994, 58772), (6858257886, 60148), (6951552542, 61572), (7046140356, 62736), (7141856599, 62756), (7239079479, 63676), (7337584013, 63540), (7437240436, 66888), (7538572428, 65912), (7640981608, 67192), (7744942385, 67162), (7850048913, 69340), (7956879733, 69876), (8064870457, 69680), (8174583518, 70364), (8285685098, 71272), (8398233768, 71584), (8512091972, 73152), (8627908187, 74604), (8745050858, 76404), (8863576904, 76696), (8984164844, 77524), (9106005154, 78816), (9229488042, 79168), (9354965874, 79616), (9481964942, 82520), (9610319830, 84076), (9740731021, 82984), (9873200248, 84496), (10006748361, 86820), (10142536723, 87992), (10280056594, 88252), (10419602389, 88484), (10560710132, 90400), (10703742502, 90648), (10848991296, 92156), (10995958768, 93712), (11144770683, 95368), (11295936168, 95700), (11448858541, 96868), (11604023982, 98560), (11761275970, 100644), (11920251038, 101604), (12081815307, 103680), (12245398712, 103544), (12411112317, 105412), (12579117334, 105536), (12749190389, 108248), (12921918188, 108308), (13096595717, 111156), (13273642908, 111492), (13453652972, 114200), (13635334987, 114892), (13819632558, 116452), (14006639371, 119068), (14195931140, 119992), (14387835498, 121028), (14582609398, 125380), (14779456709, 124308), (14978905833, 124840), (15181630833, 127180), (15386792055, 129408), (15594459230, 130652), (15805163336, 131904), (16018749767, 133576), (16234838210, 135052), (16454203624, 138000), (16676449453, 138792), (16901697826, 142188), (17129277575, 143340), (17360890292, 146644), (17595122877, 146972), (17832432648, 148812), (18073156709, 150248), (18316668313, 151636), (18564136789, 154764), (18814186264, 158272), (19068243911, 157664), (19325175237, 160100), (19585522642, 161464), (19849794814, 164084), (20117523474, 166736), (20388321854, 169568), (20663234620, 171800), (20941695086, 172552), (21223564520, 175808), (21509646010, 178316), (21799618579, 180100), (22093060727, 183568), (22390188101, 184108), (22692380335, 187476), (22997772230, 189116), (23306943431, 191800), (23621185954, 195060), (23938947062, 197828), (24260956166, 199216), (24587584204, 203168), (24918497095, 206688), (25253368289, 207560), (25593380108, 209352), (25937851266, 213244), (26286066096, 216484), (26640041220, 219008), (26998057280, 222992), (27361185485, 224224), (27728678560, 229984), (28101575396, 231416), (28479507780, 232332), (28862016061, 237728), (29249610006, 239828), (29643074652, 242300), (30041109844, 246472), (30444578155, 248820), (30853641130, 251960), (31267522891, 255204), (31687863633, 260328), (32113209424, 262508), (32544375767, 266452), (32981134321, 268662), (33424029246, 272352), (33872630296, 274420), (34326959951, 279532), (34787690394, 282568), (35254632492, 288252), (35727439243, 293984), (36206399912, 294512), (36692267645, 297004), (37184049050, 300528), (37683225433, 307548), (38188121868, 310592), (38700089911, 317668), (39218712718, 318164), (39744846313, 320268), (40277311010, 326792), (40816905500, 332652), (41363912985, 334956), (41918487100, 338356), (42479613258, 344468), (43048759575, 349588), (43625572657, 352784), (44209768362, 358608), (44801519982, 362764)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def f4_7_box : PLift (checkProfileTree cachedProfileCtx.val 158 (seqVal2 f4_7_val.val f4_7) f4_7_ps = true) := ⟨by decide +kernel⟩
def psF4 : List (ℕ × ℕ) := f4_0_ps ++ f4_1_ps ++ f4_2_ps ++ f4_3_ps ++ f4_4_ps ++ f4_5_ps ++ f4_6_ps ++ f4_7_ps
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def f4_6_pref_up : {v : ℕ × ℕ // v = seqVal2 f4_7_box (M847f.PQProfile.pqTree24 cachedProfileCtx.val.b48 cachedProfileCtx.val.b48sq cachedProfileCtx.val.mask24_48_4096 (initPos4Up - 6 * L) (truncLow24S (initPos4Up - 6 * L) f4_6))} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def f4_6_pref_lo : {v : ℕ × ℕ // v = seqVal2 f4_7_box (M847f.PQProfile.pqTree24 cachedProfileCtx.val.b48 cachedProfileCtx.val.b48sq cachedProfileCtx.val.mask24_48_4096 (initPos4Lo - 6 * L) (truncLow24S (initPos4Lo - 6 * L) f4_6))} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def st4_67_blks : {v : List ℕ // v = seqVal2 f4_7_box (M847f.StreamProfile.splitRange24 65536 184 132 f4_6 ++ M847f.StreamProfile.splitRange24 65536 0 316 f4_7)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


-- ==================== Theorems ====================
theorem computeF4C7_sound {w0 w1 w2 w3 w4 w5 w6 w7 out7 : ℕ}
    (hw0 : Chunk24 L (fk 2) 0 w0)
    (hw1 : Chunk24 L (fk 2) 1 w1)
    (hw2 : Chunk24 L (fk 2) 2 w2)
    (hw3 : Chunk24 L (fk 2) 3 w3)
    (hw4 : Chunk24 L (fk 2) 4 w4)
    (hw5 : Chunk24 L (fk 2) 5 w5)
    (hw6 : Chunk24 L (fk 2) 6 w6)
    (hw7 : Chunk24 L (fk 2) 7 w7)
    (hp_0_6 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 0 6 k < 2 ^ 24)
    (hp_1_5 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 1 5 k < 2 ^ 24)
    (hp_2_4 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 2 4 k < 2 ^ 24)
    (hp_3_3 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 3 3 k < 2 ^ 24)
    (hp_0_7 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 0 7 k < 2 ^ 24)
    (hp_1_6 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 1 6 k < 2 ^ 24)
    (hp_2_5 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 2 5 k < 2 ^ 24)
    (hp_3_4 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 3 4 k < 2 ^ 24)
    (hok : computeF4C7 (mkMask24_48 (L / 2)) w0 w1 w2 w3 w4 w5 w6 w7 = (true, out7)) :
    Chunk24 L (fk 4) 7 out7 := by
  unfold computeF4C7 at hok
  rw [add24Safe2_eq] at hok
  rw [show ([mulHighN L w0 w6, mulHighN L w1 w5, mulHighN L w2 w4, mulLowN L w0 w7, mulLowN L w1 w6, mulLowN L w2 w5, mulLowN L w3 w4] ++ [mulHighN L w0 w6, mulHighN L w1 w5, mulHighN L w2 w4, mulLowN L w0 w7, mulLowN L w1 w6, mulLowN L w2 w5, mulLowN L w3 w4] ++ [mulHighN L w3 w3]) = [mulHighN L w0 w6, mulHighN L w1 w5, mulHighN L w2 w4, mulLowN L w0 w7, mulLowN L w1 w6, mulLowN L w2 w5, mulLowN L w3 w4, mulHighN L w0 w6, mulHighN L w1 w5, mulHighN L w2 w4, mulLowN L w0 w7, mulLowN L w1 w6, mulLowN L w2 w5, mulLowN L w3 w4, mulHighN L w3 w3] from rfl] at hok
  have hconv_eq : ∀ k, fk 4 k = M847f.Const.conv (fk 2) (fk 2) k := fun k => by rw [show (4 : ℕ) = 2 + 2 from rfl, fk_add]
  have hp6_0_6 := mulHighN_spec_sub hw0.1 hw6.1 hp_0_6
  have hp6_1_5 := mulHighN_spec_sub hw1.1 hw5.1 hp_1_5
  have hp6_2_4 := mulHighN_spec_sub hw2.1 hw4.1 hp_2_4
  have hp6_3_3 := mulHighN_spec_sub hw3.1 hw3.1 hp_3_3
  have hl7_0_7 := mulLowN_spec_sub hw0.1 hw7.1 (fun k hk => hp_0_7 k (by omega))
  have hl7_1_6 := mulLowN_spec_sub hw1.1 hw6.1 (fun k hk => hp_1_6 k (by omega))
  have hl7_2_5 := mulLowN_spec_sub hw2.1 hw5.1 (fun k hk => hp_2_5 k (by omega))
  have hl7_3_4 := mulLowN_spec_sub hw3.1 hw4.1 (fun k hk => hp_3_4 k (by omega))
  have h2L_7 : 2 * (L / 2) = L := by decide
  have hfs_7 := add24SafeList_spec (M0 := (L / 2)) _ [fun r => hsub (fk 2) (fk 2) L 0 6 (L + r), fun r => hsub (fk 2) (fk 2) L 1 5 (L + r), fun r => hsub (fk 2) (fk 2) L 2 4 (L + r), fun r => hsub (fk 2) (fk 2) L 0 7 r, fun r => hsub (fk 2) (fk 2) L 1 6 r, fun r => hsub (fk 2) (fk 2) L 2 5 r, fun r => hsub (fk 2) (fk 2) L 3 4 r, fun r => hsub (fk 2) (fk 2) L 0 6 (L + r), fun r => hsub (fk 2) (fk 2) L 1 5 (L + r), fun r => hsub (fk 2) (fk 2) L 2 4 (L + r), fun r => hsub (fk 2) (fk 2) L 0 7 r, fun r => hsub (fk 2) (fk 2) L 1 6 r, fun r => hsub (fk 2) (fk 2) L 2 5 r, fun r => hsub (fk 2) (fk 2) L 3 4 r, fun r => hsub (fk 2) (fk 2) L 3 3 (L + r)] out7 (by decide) (by rw [h2L_7]; exact (List.Forall₂.cons ⟨hp6_0_6, fun r hr => hp_0_6 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_1_5, fun r hr => hp_1_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_2_4, fun r hr => hp_2_4 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hl7_0_7, fun r hr => hp_0_7 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_1_6, fun r hr => hp_1_6 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_2_5, fun r hr => hp_2_5 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_3_4, fun r hr => hp_3_4 r (by omega)⟩ (List.Forall₂.cons ⟨hp6_0_6, fun r hr => hp_0_6 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_1_5, fun r hr => hp_1_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_2_4, fun r hr => hp_2_4 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hl7_0_7, fun r hr => hp_0_7 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_1_6, fun r hr => hp_1_6 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_2_5, fun r hr => hp_2_5 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_3_4, fun r hr => hp_3_4 r (by omega)⟩ (List.Forall₂.cons ⟨hp6_3_3, fun r hr => hp_3_3 (L + r) (by omega)⟩ List.Forall₂.nil)))))))))))))))) hok
  rw [h2L_7] at hfs_7
  have heq_7 : ∀ r < L, listFunSum [fun r => hsub (fk 2) (fk 2) L 0 6 (L + r), fun r => hsub (fk 2) (fk 2) L 1 5 (L + r), fun r => hsub (fk 2) (fk 2) L 2 4 (L + r), fun r => hsub (fk 2) (fk 2) L 0 7 r, fun r => hsub (fk 2) (fk 2) L 1 6 r, fun r => hsub (fk 2) (fk 2) L 2 5 r, fun r => hsub (fk 2) (fk 2) L 3 4 r, fun r => hsub (fk 2) (fk 2) L 0 6 (L + r), fun r => hsub (fk 2) (fk 2) L 1 5 (L + r), fun r => hsub (fk 2) (fk 2) L 2 4 (L + r), fun r => hsub (fk 2) (fk 2) L 0 7 r, fun r => hsub (fk 2) (fk 2) L 1 6 r, fun r => hsub (fk 2) (fk 2) L 2 5 r, fun r => hsub (fk 2) (fk 2) L 3 4 r, fun r => hsub (fk 2) (fk 2) L 3 3 (L + r)] r = (fk 4) (L * 7 + r) := by
    intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 2) 7 hr]
    dsimp only [listFunSum]
    rw [if_neg (by decide : (7 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 2) L 4 3 r, hsub_sym (fk 2) L 5 2 r, hsub_sym (fk 2) L 6 1 r, hsub_sym (fk 2) L 7 0 r, hsub_sym (fk 2) L 4 2 (L + r), hsub_sym (fk 2) L 5 1 (L + r), hsub_sym (fk 2) L 6 0 (L + r)]
    generalize hsub (fk 2) (fk 2) L = H_sub; try ring
  exact ⟨hfs_7.1.trans (word_congr heq_7), fun r hr => by rw [← heq_7 r hr]; exact hfs_7.2 r hr⟩

theorem f4_7_v : Chunk24 L (fk 4) 7 f4_7 := by
  have hp := ok_cb_f4_pairs.down; simp only [Bool.and_eq_true] at hp
  have hok : computeF4C7 (mkMask24_48 (L / 2)) f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 = (true, f4_7_val.val.2) :=
    (congrArg (fun m => computeF4C7 m f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7) cachedM24L.property.symm).trans ((dropSeq2 f4_7_val.property).symm.trans (prod_true_eq rfl))
  exact computeF4C7_sound f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v f2_7_v (pair_sub_bound_coarsen8 (by decide) f2_0_ppq.1 f2_6_ppq.1 hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 f2_5_ppq.1 hp.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 f2_4_ppq.1 hp.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_3_ppq.1 f2_3_ppq.1 hp.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_0_ppq.1 f2_7_ppq.1 hp.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 f2_6_ppq.1 hp.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 f2_5_ppq.1 hp.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_3_ppq.1 f2_4_ppq.1 hp.1.1.1.1.1.1.1.2) hok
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

end M847f.Exec2
end
