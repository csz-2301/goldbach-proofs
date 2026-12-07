import Conjectures.Cuts.Taskbfd05d31f16b427f2832968b.Carriedac47ff30P25

/-
Carried text. Each part below is the text of a module that is merged on the main branch,
credited to its author: the module lines are moved to the top of this file, the parts are
joined in dependency order and the final theorem is named Carriedac47ff30.main.
  Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F5, author hansontang, commit 9c24ce3d2e53df6c7ea79f04f8976b713a6de9f4
-/

-- part: Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F5, author hansontang, commit 9c24ce3d2e53
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset


def computeF5B7 (m24 a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℕ) : Bool × List ℕ :=
  let p6_0_6 := mulHighN L a0 b6
  let p6_1_5 := mulHighN L a1 b5
  let p6_2_4 := mulHighN L a2 b4
  let p6_3_3 := mulHighN L a3 b3
  let p6_4_2 := mulHighN L a4 b2
  let p6_5_1 := mulHighN L a5 b1
  let p6_6_0 := mulHighN L a6 b0
  let l7_0_7 := mulLowN L a0 b7
  let l7_1_6 := mulLowN L a1 b6
  let ls7_2_5 := mul24SafeLow (L / 2) m24 a2 b5
  let ls7_3_4 := mul24SafeLow (L / 2) m24 a3 b4
  let l7_4_3 := mulLowN L a4 b3
  let l7_5_2 := mulLowN L a5 b2
  let l7_6_1 := mulLowN L a6 b1
  let l7_7_0 := mulLowN L a7 b0
  if !(ls7_2_5.1 && ls7_3_4.1) then (false, []) else
  let r7 := add24SafeList m24 [p6_0_6, p6_1_5, p6_2_4, p6_3_3, p6_4_2, p6_5_1, p6_6_0, l7_0_7, l7_1_6, ls7_2_5.2, ls7_3_4.2, l7_4_3, l7_5_2, l7_6_1, l7_7_0]
  if r7.1 then (true, Mac47.StreamProfile.splitRange24 65536 0 26 r7.2) else (false, [])

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f5_b7 : {v : Bool × List ℕ // v = seqVal2 f5_b6.val (computeF5B7 cachedM24L.val f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 f4_7 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

noncomputable def f5_out : {v : Bool × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ // v = (f5_b6.val.1 && f5_b7.val.1, f5_partA.val.1, f5_partA.val.2.1, f5_partA.val.2.2.1, f5_partA.val.2.2.2 ++ (f5_b6.val.2 ++ f5_b7.val.2))} := ⟨(f5_b6.val.1 && f5_b7.val.1, f5_partA.val.1, f5_partA.val.2.1, f5_partA.val.2.2.1, f5_partA.val.2.2.2 ++ (f5_b6.val.2 ++ f5_b7.val.2)), rfl⟩

theorem computeF5B7_sound {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℕ} {blks : List ℕ}
    (ha0 : Chunk24 L (fk 4) 0 a0) (ha1 : Chunk24 L (fk 4) 1 a1) (ha2 : Chunk24 L (fk 4) 2 a2) (ha3 : Chunk24 L (fk 4) 3 a3)
    (ha4 : Chunk24 L (fk 4) 4 a4) (ha5 : Chunk24 L (fk 4) 5 a5) (ha6 : Chunk24 L (fk 4) 6 a6) (ha7 : Chunk24 L (fk 4) 7 a7)
    (hb0 : Chunk24 L (fk 1) 0 b0) (hb1 : Chunk24 L (fk 1) 1 b1) (hb2 : Chunk24 L (fk 1) 2 b2) (hb3 : Chunk24 L (fk 1) 3 b3)
    (hb4 : Chunk24 L (fk 1) 4 b4) (hb5 : Chunk24 L (fk 1) 5 b5) (hb6 : Chunk24 L (fk 1) 6 b6) (hb7 : Chunk24 L (fk 1) 7 b7)
    (hp48_25 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 2 5 k < 2 ^ 48)
    (hp48_34 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 3 4 k < 2 ^ 48)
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
    (hok : computeF5B7 (mkMask24_48 (L / 2)) a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 = (true, blks)) :
    ∃ c7, Chunk24 L (fk 5) 7 c7 ∧ blks = Mac47.StreamProfile.splitRange24 65536 0 26 c7 := by
  unfold computeF5B7 at hok; dsimp only at hok
  have hconv_eq : ∀ k, fk 5 k = Mac47.Const.conv (fk 4) (fk 1) k := fun k => by rw [show (5 : ℕ) = 4 + 1 from rfl, fk_add]
  have h2L : 2 * (L / 2) = L := by decide
  have h4L : 4 * (L / 2) = 2 * L := by decide
  have hp6_0_6 := mulHighN_spec_sub ha0.1 hb6.1 hp_0_6
  have hp6_1_5 := mulHighN_spec_sub ha1.1 hb5.1 hp_1_5
  have hp6_2_4 := mulHighN_spec_sub ha2.1 hb4.1 hp_2_4
  have hp6_3_3 := mulHighN_spec_sub ha3.1 hb3.1 hp_3_3
  have hp6_4_2 := mulHighN_spec_sub ha4.1 hb2.1 hp_4_2
  have hp6_5_1 := mulHighN_spec_sub ha5.1 hb1.1 hp_5_1
  have hp6_6_0 := mulHighN_spec_sub ha6.1 hb0.1 hp_6_0
  have hl7_0_7 := mulLowN_spec_sub ha0.1 hb7.1 (fun k hk => hp_0_7 k (by omega))
  have hl7_1_6 := mulLowN_spec_sub ha1.1 hb6.1 (fun k hk => hp_1_6 k (by omega))
  have hl7_4_3 := mulLowN_spec_sub ha4.1 hb3.1 (fun k hk => hp_4_3 k (by omega))
  have hl7_5_2 := mulLowN_spec_sub ha5.1 hb2.1 (fun k hk => hp_5_2 k (by omega))
  have hl7_6_1 := mulLowN_spec_sub ha6.1 hb1.1 (fun k hk => hp_6_1 k (by omega))
  have hl7_7_0 := mulLowN_spec_sub ha7.1 hb0.1 (fun k hk => hp_7_0 k (by omega))
  rcases hls25 : mul24SafeLow (L / 2) (mkMask24_48 (L / 2)) a2 b5 with ⟨ok25, lo25⟩
  rcases hls34 : mul24SafeLow (L / 2) (mkMask24_48 (L / 2)) a3 b4 with ⟨ok34, lo34⟩
  rw [hls25, hls34] at hok; cases ok25 <;> cases ok34
  · simp only [Bool.false_eq_true, Bool.not_false, Bool.and_false, Bool.false_and, ↓reduceIte] at hok; exact Bool.noConfusion (congrArg Prod.fst hok)
  · simp only [Bool.false_eq_true, Bool.not_false, Bool.and_false, Bool.false_and, ↓reduceIte] at hok; exact Bool.noConfusion (congrArg Prod.fst hok)
  · simp only [Bool.false_eq_true, Bool.not_false, Bool.and_false, Bool.false_and, ↓reduceIte] at hok; exact Bool.noConfusion (congrArg Prod.fst hok)
  · simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hs25 := mul24SafeLow_spec (M0 := L / 2) (by decide) (by rw [h2L]; exact ha2) (by rw [h2L]; exact hb5) (fun k hk => by rw [h2L]; exact hp48_25 k (by rw [h4L] at hk; exact hk)) hls25
    have hs34 := mul24SafeLow_spec (M0 := L / 2) (by decide) (by rw [h2L]; exact ha3) (by rw [h2L]; exact hb4) (fun k hk => by rw [h2L]; exact hp48_34 k (by rw [h4L] at hk; exact hk)) hls34
    rw [h2L] at hs25 hs34
    rcases hr7 : add24SafeList (mkMask24_48 (L / 2)) [mulHighN L a0 b6, mulHighN L a1 b5, mulHighN L a2 b4, mulHighN L a3 b3, mulHighN L a4 b2, mulHighN L a5 b1, mulHighN L a6 b0, mulLowN L a0 b7, mulLowN L a1 b6, lo25, lo34, mulLowN L a4 b3, mulLowN L a5 b2, mulLowN L a6 b1, mulLowN L a7 b0] with ⟨ok7, c7⟩
    rw [hr7] at hok; cases ok7
    · simp at hok
    · simp only [↓reduceIte, Prod.mk.injEq, true_and] at hok
      have hfs_7 := add24SafeList_spec (M0 := L / 2) _ [fun r => hsub (fk 4) (fk 1) L 0 6 (L + r), fun r => hsub (fk 4) (fk 1) L 1 5 (L + r), fun r => hsub (fk 4) (fk 1) L 2 4 (L + r), fun r => hsub (fk 4) (fk 1) L 3 3 (L + r), fun r => hsub (fk 4) (fk 1) L 4 2 (L + r), fun r => hsub (fk 4) (fk 1) L 5 1 (L + r), fun r => hsub (fk 4) (fk 1) L 6 0 (L + r), fun r => hsub (fk 4) (fk 1) L 0 7 r, fun r => hsub (fk 4) (fk 1) L 1 6 r, fun r => hsub (fk 4) (fk 1) L 2 5 r, fun r => hsub (fk 4) (fk 1) L 3 4 r, fun r => hsub (fk 4) (fk 1) L 4 3 r, fun r => hsub (fk 4) (fk 1) L 5 2 r, fun r => hsub (fk 4) (fk 1) L 6 1 r, fun r => hsub (fk 4) (fk 1) L 7 0 r] c7 (by decide) (by rw [h2L]; exact (List.Forall₂.cons ⟨hp6_0_6, fun r hr => hp_0_6 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_1_5, fun r hr => hp_1_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_2_4, fun r hr => hp_2_4 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_3_3, fun r hr => hp_3_3 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_4_2, fun r hr => hp_4_2 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_5_1, fun r hr => hp_5_1 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp6_6_0, fun r hr => hp_6_0 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hl7_0_7, fun r hr => hp_0_7 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_1_6, fun r hr => hp_1_6 r (by omega)⟩ (List.Forall₂.cons ⟨hs25.1, fun r hr => hs25.2 r (by omega)⟩ (List.Forall₂.cons ⟨hs34.1, fun r hr => hs34.2 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_4_3, fun r hr => hp_4_3 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_5_2, fun r hr => hp_5_2 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_6_1, fun r hr => hp_6_1 r (by omega)⟩ (List.Forall₂.cons ⟨hl7_7_0, fun r hr => hp_7_0 r (by omega)⟩ List.Forall₂.nil)))))))))))))))) hr7
      rw [h2L] at hfs_7
      have heq_7 : ∀ r < L, listFunSum [fun r => hsub (fk 4) (fk 1) L 0 6 (L + r), fun r => hsub (fk 4) (fk 1) L 1 5 (L + r), fun r => hsub (fk 4) (fk 1) L 2 4 (L + r), fun r => hsub (fk 4) (fk 1) L 3 3 (L + r), fun r => hsub (fk 4) (fk 1) L 4 2 (L + r), fun r => hsub (fk 4) (fk 1) L 5 1 (L + r), fun r => hsub (fk 4) (fk 1) L 6 0 (L + r), fun r => hsub (fk 4) (fk 1) L 0 7 r, fun r => hsub (fk 4) (fk 1) L 1 6 r, fun r => hsub (fk 4) (fk 1) L 2 5 r, fun r => hsub (fk 4) (fk 1) L 3 4 r, fun r => hsub (fk 4) (fk 1) L 4 3 r, fun r => hsub (fk 4) (fk 1) L 5 2 r, fun r => hsub (fk 4) (fk 1) L 6 1 r, fun r => hsub (fk 4) (fk 1) L 7 0 r] r = (fk 5) (L * 7 + r) := by
        intro r hr
        rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 4) (fk 1) 7 hr]
        dsimp only [listFunSum]
        rw [if_neg (by decide : (7 : ℕ) ≠ 0)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
        generalize hsub (fk 4) (fk 1) L = H_sub; try ring
      exact ⟨c7, ⟨hfs_7.1.trans (word_congr heq_7), fun r hr => by rw [← heq_7 r hr]; exact hfs_7.2 r hr⟩, hok.symm⟩

theorem f5_out_v :
    (f5_out.val.2.1.1 = ∑ r ∈ range L, ∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) r ∧
     f5_out.val.2.1.2 = ∑ r ∈ range L, r * ∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) r) ∧
    (f5_out.val.2.2.1.1 = ∑ r ∈ range (initPos5Up - 4 * L), fk 5 (L * 4 + r) ∧ f5_out.val.2.2.1.2 = ∑ r ∈ range (initPos5Up - 4 * L), r * fk 5 (L * 4 + r)) ∧
    (f5_out.val.2.2.2.1.1 = ∑ r ∈ range (initPos5Lo - 4 * L), fk 5 (L * 4 + r) ∧ f5_out.val.2.2.2.1.2 = ∑ r ∈ range (initPos5Lo - 4 * L), r * fk 5 (L * 4 + r)) ∧
    Mac47.StreamProfile.Stream24.Valid (fk 5) ⟨65536, st5Base, f5_out.val.2.2.2.2⟩ ∧ f5_out.val.2.2.2.2.length = 860 := by
  have hp := ok_cb_f5_pairs.down; simp only [Bool.and_eq_true] at hp
  have hp48 := ok_cb_f5_48.down; simp only [Bool.and_eq_true] at hp48
  have hA := computeF5A_sound cachedProfileCtx_valid f4_0_v f4_1_v f4_2_v f4_3_v f4_4_v f4_5_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 fk5_lt24_6 (pair_sub_bound_coarsen8 (by decide) f4_0_ppq.1 p1_5_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) (pair_sub_bound_coarsen8 (by decide) f4_1_ppq.1 p1_4_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_2_ppq.1 p1_3_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_3_ppq.1 p1_2_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_4_ppq.1 p1_1_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_5_ppq.1 p1_0_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.2)
  rw [← dropSeq2 f5_partA.property] at hA
  obtain ⟨hpq3, hpu, hpl, c4, c5, hc4, hc5, hblksA⟩ := hA
  have hok6 : computeF5B6 (mkMask24_48 (L / 2)) f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 = (true, f5_b6.val.2) :=
    (congrArg (fun m => computeF5B6 m f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6) cachedM24L.property.symm).trans ((dropSeq2 f5_b6.property).symm.trans (prod_true_eq rfl))
  obtain ⟨c6, hc6, hblks6⟩ := computeF5B6_sound f4_0_v f4_1_v f4_2_v f4_3_v f4_4_v f4_5_v f4_6_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 (pair_sub_bound_coarsen8 (by decide) f4_0_ppq.1 p1_5_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) (pair_sub_bound_coarsen8 (by decide) f4_1_ppq.1 p1_4_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_2_ppq.1 p1_3_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_3_ppq.1 p1_2_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_4_ppq.1 p1_1_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_5_ppq.1 p1_0_v hp.1.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_0_ppq.1 p1_6_v hp.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_1_ppq.1 p1_5_v hp.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_2_ppq.1 p1_4_v hp.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_3_ppq.1 p1_3_v hp.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_4_ppq.1 p1_2_v hp.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_5_ppq.1 p1_1_v hp.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_6_prof p1_0_v hp.1.1.1.1.1.1.2) hok6
  have hok7 : computeF5B7 (mkMask24_48 (L / 2)) f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 f4_7 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 = (true, f5_b7.val.2) :=
    (congrArg (fun m => computeF5B7 m f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 f4_7 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7) cachedM24L.property.symm).trans ((dropSeq2 f5_b7.property).symm.trans (prod_true_eq rfl))
  obtain ⟨c7, hc7, hblks7⟩ := computeF5B7_sound f4_0_v f4_1_v f4_2_v f4_3_v f4_4_v f4_5_v f4_6_v f4_7_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 (pair_sub_bound_lim (2 ^ 48) (by decide) f4_2_ppq.1 p1_5_v hp48.1) (pair_sub_bound_lim (2 ^ 48) (by decide) f4_3_ppq.1 p1_4_v hp48.2) (pair_sub_bound_coarsen8 (by decide) f4_0_ppq.1 p1_6_v hp.1.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_1_ppq.1 p1_5_v hp.1.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_2_ppq.1 p1_4_v hp.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_3_ppq.1 p1_3_v hp.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_4_ppq.1 p1_2_v hp.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_5_ppq.1 p1_1_v hp.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_6_prof p1_0_v hp.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_0_ppq.1 p1_7_v hp.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_1_ppq.1 p1_6_v hp.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_4_ppq.1 p1_3_v hp.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_5_ppq.1 p1_2_v hp.1.1.2) (pair_sub_bound_coarsen8 (by decide) f4_6_prof p1_1_v hp.1.2) (pair_sub_bound_coarsen8 (by decide) f4_7_prof p1_0_v hp.2) hok7
  have hst := stream24_valid_of_4 (f := fk 5) (chunkLen := L) (nBlks := 316) (c := 4) (blockBins := 65536) (startBlk := 114) (n1 := 202) (n4 := 26) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc4 hc5 hc6 hc7
  have hbase : L * 4 + 114 * 65536 = st5Base := by dsimp [st5Base]; ring
  have hblks : f5_out.val.2.2.2.2 = (Mac47.StreamProfile.splitRange24 65536 114 202 c4 ++ Mac47.StreamProfile.splitRange24 65536 0 316 c5) ++ (Mac47.StreamProfile.splitRange24 65536 0 316 c6 ++ Mac47.StreamProfile.splitRange24 65536 0 26 c7) := by
    change f5_partA.val.2.2.2 ++ (f5_b6.val.2 ++ f5_b7.val.2) = _
    rw [hblksA, hblks6, hblks7]
  dsimp only at hst; rw [hbase, ← hblks] at hst
  exact ⟨hpq3, hpu, hpl, hst.1, hst.2⟩




end Mac47.Exec2
end
