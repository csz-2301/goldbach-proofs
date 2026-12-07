import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F4
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F5A2
import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F5B

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def ok_cb_f5_c7_pref : PLift ((M847f.StreamProfile.checkBands (2 ^ 24) 13 f4_2_ps p1_5_ps && M847f.StreamProfile.checkBands (2 ^ 24) 13 f4_3_ps p1_4_ps) = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def m24F5C7 : {v : ℕ // v = mkMask24_48 ((26 * 65536) / 2)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
def computeF5C (m24N a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℕ) : Bool × List ℕ :=
  mapOk (M847f.StreamProfile.splitRange24 65536 0 26) [] (add24SafeListFast m24N [truncLow24S (26 * 65536) (mulHighN L a0 b6), truncLow24S (26 * 65536) (mulHighN L a1 b5), truncLow24S (26 * 65536) (mulHighN L a2 b4), truncLow24S (26 * 65536) (mulHighN L a3 b3), truncLow24S (26 * 65536) (mulHighN L a4 b2), truncLow24S (26 * 65536) (mulHighN L a5 b1), truncLow24S (26 * 65536) (mulHighN L a6 b0), mulLowN (26 * 65536) (truncLow24S (26 * 65536) a0) (truncLow24S (26 * 65536) b7), mulLowN (26 * 65536) (truncLow24S (26 * 65536) a1) (truncLow24S (26 * 65536) b6), mulLowN (26 * 65536) (truncLow24S (26 * 65536) a2) (truncLow24S (26 * 65536) b5), mulLowN (26 * 65536) (truncLow24S (26 * 65536) a3) (truncLow24S (26 * 65536) b4), mulLowN (26 * 65536) (truncLow24S (26 * 65536) a4) (truncLow24S (26 * 65536) b3), mulLowN (26 * 65536) (truncLow24S (26 * 65536) a5) (truncLow24S (26 * 65536) b2), mulLowN (26 * 65536) (truncLow24S (26 * 65536) a6) (truncLow24S (26 * 65536) b1), mulLowN (26 * 65536) (truncLow24S (26 * 65536) a7) (truncLow24S (26 * 65536) b0)])

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f5_outC : {v : Bool × List ℕ // v = seqVal2 f5_outB.val (computeF5C m24F5C7.val f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 f4_7 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
def f5_out : {v : Bool × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ // v = (true, f5_outA.val.1, f5_outA.val.2.1, f5_outA.val.2.2.1, (f5_outA.val.2.2.2 ++ f5_outA2.val) ++ (f5_outB.val.2 ++ f5_outC.val.2))} := ⟨_, rfl⟩


-- ==================== Theorems ====================
theorem computeF5C_sound {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℕ} {blks : List ℕ}
    (ha0 : Chunk24 L (fk 4) 0 a0)
    (ha1 : Chunk24 L (fk 4) 1 a1)
    (ha2 : Chunk24 L (fk 4) 2 a2)
    (ha3 : Chunk24 L (fk 4) 3 a3)
    (ha4 : Chunk24 L (fk 4) 4 a4)
    (ha5 : Chunk24 L (fk 4) 5 a5)
    (ha6 : Chunk24 L (fk 4) 6 a6)
    (ha7 : Chunk24 L (fk 4) 7 a7)
    (hb0 : Chunk24 L (fk 1) 0 b0)
    (hb1 : Chunk24 L (fk 1) 1 b1)
    (hb2 : Chunk24 L (fk 1) 2 b2)
    (hb3 : Chunk24 L (fk 1) 3 b3)
    (hb4 : Chunk24 L (fk 1) 4 b4)
    (hb5 : Chunk24 L (fk 1) 5 b5)
    (hb6 : Chunk24 L (fk 1) 6 b6)
    (hb7 : Chunk24 L (fk 1) 7 b7)
    (hp_2_5 : ∀ k < (26 * 65536), hsub (fk 4) (fk 1) L 2 5 k < 2 ^ 24)
    (hp_3_4 : ∀ k < (26 * 65536), hsub (fk 4) (fk 1) L 3 4 k < 2 ^ 24)
    (hp_0_6 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 0 6 k < 2 ^ 24)
    (hp_1_5 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 1 5 k < 2 ^ 24)
    (hp_2_4 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 2 4 k < 2 ^ 24)
    (hp_3_3 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 3 3 k < 2 ^ 24)
    (hp_4_2 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 4 2 k < 2 ^ 24)
    (hp_5_1 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 5 1 k < 2 ^ 24)
    (hp_6_0 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 6 0 k < 2 ^ 24)
    (hp_0_7 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 0 7 k < 2 ^ 24)
    (hp_1_6 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 1 6 k < 2 ^ 24)
    (hp_4_3 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 4 3 k < 2 ^ 24)
    (hp_5_2 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 5 2 k < 2 ^ 24)
    (hp_6_1 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 6 1 k < 2 ^ 24)
    (hp_7_0 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 7 0 k < 2 ^ 24)
    (hok : computeF5C (mkMask24_48 ((26 * 65536) / 2)) a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 = (true, blks)) :
    ∃ c7, Prefix24 (26 * 65536) L (fk 5) 7 c7 ∧ blks = M847f.StreamProfile.splitRange24 65536 0 26 c7 := by
  unfold computeF5C at hok
  have hconv_eq : ∀ k, fk 5 k = M847f.Const.conv (fk 4) (fk 1) k := fun k => by rw [show (5 : ℕ) = 4 + 1 from rfl, fk_add]
  have hNL : (26 * 65536) ≤ L := by decide
  have hp6_0_6 := mulHighN_trunc_spec_sub hNL ha0 hb6 hp_0_6
  have hp6_1_5 := mulHighN_trunc_spec_sub hNL ha1 hb5 hp_1_5
  have hp6_2_4 := mulHighN_trunc_spec_sub hNL ha2 hb4 hp_2_4
  have hp6_3_3 := mulHighN_trunc_spec_sub hNL ha3 hb3 hp_3_3
  have hp6_4_2 := mulHighN_trunc_spec_sub hNL ha4 hb2 hp_4_2
  have hp6_5_1 := mulHighN_trunc_spec_sub hNL ha5 hb1 hp_5_1
  have hp6_6_0 := mulHighN_trunc_spec_sub hNL ha6 hb0 hp_6_0
  have hl7_0_7 := mulLowN_trunc_spec_sub hNL ha0 hb7 (fun k hk => hp_0_7 k (by omega))
  have hl7_1_6 := mulLowN_trunc_spec_sub hNL ha1 hb6 (fun k hk => hp_1_6 k (by omega))
  have hl7_2_5 := mulLowN_trunc_spec_sub hNL ha2 hb5 hp_2_5
  have hl7_3_4 := mulLowN_trunc_spec_sub hNL ha3 hb4 hp_3_4
  have hl7_4_3 := mulLowN_trunc_spec_sub hNL ha4 hb3 (fun k hk => hp_4_3 k (by omega))
  have hl7_5_2 := mulLowN_trunc_spec_sub hNL ha5 hb2 (fun k hk => hp_5_2 k (by omega))
  have hl7_6_1 := mulLowN_trunc_spec_sub hNL ha6 hb1 (fun k hk => hp_6_1 k (by omega))
  have hl7_7_0 := mulLowN_trunc_spec_sub hNL ha7 hb0 (fun k hk => hp_7_0 k (by omega))
  obtain ⟨hr7, hblks⟩ := mapOk_eq_true hok
  set c7 := (add24SafeListFast (mkMask24_48 ((26 * 65536) / 2)) [truncLow24S (26 * 65536) (mulHighN L a0 b6), truncLow24S (26 * 65536) (mulHighN L a1 b5), truncLow24S (26 * 65536) (mulHighN L a2 b4), truncLow24S (26 * 65536) (mulHighN L a3 b3), truncLow24S (26 * 65536) (mulHighN L a4 b2), truncLow24S (26 * 65536) (mulHighN L a5 b1), truncLow24S (26 * 65536) (mulHighN L a6 b0), mulLowN (26 * 65536) (truncLow24S (26 * 65536) a0) (truncLow24S (26 * 65536) b7), mulLowN (26 * 65536) (truncLow24S (26 * 65536) a1) (truncLow24S (26 * 65536) b6), mulLowN (26 * 65536) (truncLow24S (26 * 65536) a2) (truncLow24S (26 * 65536) b5), mulLowN (26 * 65536) (truncLow24S (26 * 65536) a3) (truncLow24S (26 * 65536) b4), mulLowN (26 * 65536) (truncLow24S (26 * 65536) a4) (truncLow24S (26 * 65536) b3), mulLowN (26 * 65536) (truncLow24S (26 * 65536) a5) (truncLow24S (26 * 65536) b2), mulLowN (26 * 65536) (truncLow24S (26 * 65536) a6) (truncLow24S (26 * 65536) b1), mulLowN (26 * 65536) (truncLow24S (26 * 65536) a7) (truncLow24S (26 * 65536) b0)]).2
  rw [add24SafeListFast_eq] at hr7
  have h2L_7 : 2 * ((26 * 65536) / 2) = (26 * 65536) := by decide
  have hfs_7 := add24SafeList_spec (M0 := ((26 * 65536) / 2)) _ [fun r => hsub (fk 4) (fk 1) L 0 6 (L + r), fun r => hsub (fk 4) (fk 1) L 1 5 (L + r), fun r => hsub (fk 4) (fk 1) L 2 4 (L + r), fun r => hsub (fk 4) (fk 1) L 3 3 (L + r), fun r => hsub (fk 4) (fk 1) L 4 2 (L + r), fun r => hsub (fk 4) (fk 1) L 5 1 (L + r), fun r => hsub (fk 4) (fk 1) L 6 0 (L + r), fun r => hsub (fk 4) (fk 1) L 0 7 r, fun r => hsub (fk 4) (fk 1) L 1 6 r, fun r => hsub (fk 4) (fk 1) L 2 5 r, fun r => hsub (fk 4) (fk 1) L 3 4 r, fun r => hsub (fk 4) (fk 1) L 4 3 r, fun r => hsub (fk 4) (fk 1) L 5 2 r, fun r => hsub (fk 4) (fk 1) L 6 1 r, fun r => hsub (fk 4) (fk 1) L 7 0 r] c7 (by decide) (by rw [h2L_7]; exact (List.Forall₂.cons ⟨hp6_0_6, fun r hr => hp_0_6 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_1_5, fun r hr => hp_1_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_2_4, fun r hr => hp_2_4 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_3_3, fun r hr => hp_3_3 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_4_2, fun r hr => hp_4_2 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_5_1, fun r hr => hp_5_1 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_6_0, fun r hr => hp_6_0 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hl7_0_7, fun r hr => hp_0_7 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_1_6, fun r hr => hp_1_6 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_2_5, fun r hr => hp_2_5 r hr⟩ (List.Forall₂.cons ⟨hl7_3_4, fun r hr => hp_3_4 r hr⟩ (List.Forall₂.cons ⟨hl7_4_3, fun r hr => hp_4_3 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_5_2, fun r hr => hp_5_2 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_6_1, fun r hr => hp_6_1 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_7_0, fun r hr => hp_7_0 r (by omega)⟩ List.Forall₂.nil)))))))))))))))) hr7
  rw [h2L_7] at hfs_7
  have heq_7 : ∀ r < (26 * 65536), listFunSum [fun r => hsub (fk 4) (fk 1) L 0 6 (L + r), fun r => hsub (fk 4) (fk 1) L 1 5 (L + r), fun r => hsub (fk 4) (fk 1) L 2 4 (L + r), fun r => hsub (fk 4) (fk 1) L 3 3 (L + r), fun r => hsub (fk 4) (fk 1) L 4 2 (L + r), fun r => hsub (fk 4) (fk 1) L 5 1 (L + r), fun r => hsub (fk 4) (fk 1) L 6 0 (L + r), fun r => hsub (fk 4) (fk 1) L 0 7 r, fun r => hsub (fk 4) (fk 1) L 1 6 r, fun r => hsub (fk 4) (fk 1) L 2 5 r, fun r => hsub (fk 4) (fk 1) L 3 4 r, fun r => hsub (fk 4) (fk 1) L 4 3 r, fun r => hsub (fk 4) (fk 1) L 5 2 r, fun r => hsub (fk 4) (fk 1) L 6 1 r, fun r => hsub (fk 4) (fk 1) L 7 0 r] r = (fk 5) (L * 7 + r) := by
    intro r hr; have hrL : r < L := lt_of_lt_of_le hr (by decide : (26 * 65536) ≤ L)
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 4) (fk 1) 7 hrL]
    dsimp only [listFunSum]
    rw [if_neg (by decide : (7 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (fk 4) (fk 1) L = H_sub; try ring
  have hc7 : Prefix24 (26 * 65536) L (fk 5) 7 c7 := ⟨hfs_7.1.trans (word_congr heq_7), fun r hr => by rw [← heq_7 r hr]; exact hfs_7.2 r hr⟩
  exact ⟨c7, hc7, hblks⟩

theorem f5_out_v :
    (f5_out.val.2.1.1 = ∑ r ∈ range L, ∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) r ∧
     f5_out.val.2.1.2 = ∑ r ∈ range L, r * ∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) r) ∧
    (f5_out.val.2.2.1.1 = ∑ r ∈ range (initPos5Up - 4 * L), fk 5 (L * 4 + r) ∧ f5_out.val.2.2.1.2 = ∑ r ∈ range (initPos5Up - 4 * L), r * fk 5 (L * 4 + r)) ∧
    (f5_out.val.2.2.2.1.1 = ∑ r ∈ range (initPos5Lo - 4 * L), fk 5 (L * 4 + r) ∧ f5_out.val.2.2.2.1.2 = ∑ r ∈ range (initPos5Lo - 4 * L), r * fk 5 (L * 4 + r)) ∧
    M847f.StreamProfile.Stream24.Valid (fk 5) ⟨65536, st5Base, f5_out.val.2.2.2.2⟩ ∧ f5_out.val.2.2.2.2.length = 860 := by
  have hA := computeF5A_sound cachedProfileCtx_valid f4_0_v f4_1_v f4_2_v f4_3_v f4_4_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 fk5_lt24_6
  rw [← dropSeq2 f5_outA.property] at hA
  obtain ⟨hpq3, hpu, hpl, c4, hc4, hblksA⟩ := hA
  have hA2 := computeF5A2_sound f4_0_v f4_1_v f4_2_v f4_3_v f4_4_v f4_5_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 fk5_lt24_6
  rw [← dropSeq2 f5_outA2.property] at hA2
  obtain ⟨c5, hc5, hblksA2⟩ := hA2
  have hp := ok_cb_f5_pairs.down; simp only [Bool.and_eq_true] at hp
  have hpp := ok_cb_f5_c7_pref.down; simp only [Bool.and_eq_true] at hpp
  have hokB : computeF5B (mkMask24_48 (L / 2)) f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 = (true, f5_outB.val.2) :=
    (congrArg (fun m => computeF5B m f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6) cachedM24L.property.symm).trans ((dropSeq2 f5_outB.property).symm.trans (prod_true_eq rfl))
  obtain ⟨c6, hc6, hblksB⟩ := computeF5B_sound f4_0_v f4_1_v f4_2_v f4_3_v f4_4_v f4_5_v f4_6_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 (pair_sub_bound_coarsen8 (by decide) f4_0_ppq.1 p1_5_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) (pair_sub_bound_coarsen8 (by decide) f4_1_ppq.1 p1_4_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_2_ppq.1 p1_3_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_3_ppq.1 p1_2_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_4_ppq.1 p1_1_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_5_ppq.1 p1_0_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_0_ppq.1 p1_6_v hp.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_1_ppq.1 p1_5_v hp.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_2_ppq.1 p1_4_v hp.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_3_ppq.1 p1_3_v hp.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_4_ppq.1 p1_2_v hp.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_5_ppq.1 p1_1_v hp.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_6_prof p1_0_v hp.1.1.1.1.1.1.2) hokB
  have hokC : computeF5C (mkMask24_48 ((26 * 65536) / 2)) f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 f4_7 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 = (true, f5_outC.val.2) :=
    (congrArg (fun m => computeF5C m f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 f4_7 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7) m24F5C7.property.symm).trans ((dropSeq2 f5_outC.property).symm.trans (prod_true_eq rfl))
  obtain ⟨c7, hc7, hblksC⟩ := computeF5C_sound f4_0_v f4_1_v f4_2_v f4_3_v f4_4_v f4_5_v f4_6_v f4_7_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 (fun k hk => pair_sub_bound_prefix_lim (2 ^ 24) 13 (by decide) (by decide) f4_2_ppq.1 p1_5_v hpp.1 k (lt_of_lt_of_le hk (by decide : (26 * 65536) ≤ 13 * LP))) (fun k hk => pair_sub_bound_prefix_lim (2 ^ 24) 13 (by decide) (by decide) f4_3_ppq.1 p1_4_v hpp.2 k (lt_of_lt_of_le hk (by decide : (26 * 65536) ≤ 13 * LP))) (pair_sub_bound_coarsen8 (by decide) f4_0_ppq.1 p1_6_v hp.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_1_ppq.1 p1_5_v hp.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_2_ppq.1 p1_4_v hp.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_3_ppq.1 p1_3_v hp.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_4_ppq.1 p1_2_v hp.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_5_ppq.1 p1_1_v hp.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_6_prof p1_0_v hp.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_0_ppq.1 p1_7_v hp.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_1_ppq.1 p1_6_v hp.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_4_ppq.1 p1_3_v hp.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_5_ppq.1 p1_2_v hp.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_6_prof p1_1_v hp.1.2) (pair_sub_bound_coarsen8 (by decide) f4_7_prof p1_0_v hp.2) hokC
  have hst := stream24_valid_of_4_pref (f := fk 5) (chunkLen := L) (nBlks := 316) (c := 4) (blockBins := 65536) (startBlk := 114) (n1 := 202) (n4 := 26) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc4 hc5 hc6 hc7
  have hbase : L * 4 + 114 * 65536 = st5Base := by dsimp [st5Base]; ring
  have hlist : f5_out.val.2.2.2.2 = (M847f.StreamProfile.splitRange24 65536 114 202 c4 ++ M847f.StreamProfile.splitRange24 65536 0 316 c5) ++ (M847f.StreamProfile.splitRange24 65536 0 316 c6 ++ M847f.StreamProfile.splitRange24 65536 0 26 c7) :=
    congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) hblksA hblksA2) (congrArg₂ (· ++ ·) hblksB hblksC)
  dsimp only at hst; rw [hbase, ← hlist] at hst
  exact ⟨hpq3, hpu, hpl, hst.1, hst.2⟩


end M847f.Exec2
end
