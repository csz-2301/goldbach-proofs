import Conjectures.Cuts.Task000cdd76013c03af172c1ea9.Carriedac47ff30P14

/-
Carried text. Each part below is the text of a module that is merged on the main branch,
credited to its author: the module lines are moved to the top of this file, the parts are
joined in dependency order and the final theorem is named Carriedac47ff30.main.
  Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F3a2, author hansontang, commit 9c24ce3d2e53df6c7ea79f04f8976b713a6de9f4
-/

-- part: Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F3a2, author hansontang, commit 9c24ce3d2e53
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset


def computeF3A2 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : ℕ) : List ℕ :=
  let p8_0_8 := mulHighN L a0 b8
  let p8_1_7 := mulHighN L a1 b7
  let p8_2_6 := mulHighN L a2 b6
  let p8_3_5 := mulHighN L a3 b5
  let p8_4_4 := mulHighN L a4 b4
  let p8_5_3 := mulHighN L a5 b3
  let p8_6_2 := mulHighN L a6 b2
  let p8_7_1 := mulHighN L a7 b1
  let p8_8_0 := mulHighN L a8 b0
  let car_8 := p8_0_8 + p8_1_7 + p8_2_6 + p8_3_5 + p8_4_4 + p8_5_3 + p8_6_2 + p8_7_1 + p8_8_0
  let l9_0_9 := mulLowN L a0 b9
  let l9_1_8 := mulLowN L a1 b8
  let l9_2_7 := mulLowN L a2 b7
  let l9_3_6 := mulLowN L a3 b6
  let l9_4_5 := mulLowN L a4 b5
  let l9_5_4 := mulLowN L a5 b4
  let l9_6_3 := mulLowN L a6 b3
  let l9_7_2 := mulLowN L a7 b2
  let l9_8_1 := mulLowN L a8 b1
  let l9_9_0 := mulLowN L a9 b0
  let c9 := car_8 + l9_0_9 + l9_1_8 + l9_2_7 + l9_3_6 + l9_4_5 + l9_5_4 + l9_6_3 + l9_7_2 + l9_8_1 + l9_9_0
  Mac47.StreamProfile.splitRange24 65536 0 316 c9

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f3_a2 : {v : List ℕ // v = seqVal2 f3_a1.val (computeF3A2 f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

noncomputable def f3_partA : {v : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ // v = (f3_a1.val.1, f3_a1.val.2.1, f3_a1.val.2.2.1, f3_a1.val.2.2.2 ++ f3_a2.val)} := ⟨(f3_a1.val.1, f3_a1.val.2.1, f3_a1.val.2.2.1, f3_a1.val.2.2.2 ++ f3_a2.val), rfl⟩

theorem computeF3A2_sound {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : ℕ}
    (ha0 : Chunk24 L (fk 2) 0 a0) (ha1 : Chunk24 L (fk 2) 1 a1) (ha2 : Chunk24 L (fk 2) 2 a2)
    (ha3 : Chunk24 L (fk 2) 3 a3) (ha4 : Chunk24 L (fk 2) 4 a4) (ha5 : Chunk24 L (fk 2) 5 a5)
    (ha6 : Chunk24 L (fk 2) 6 a6) (ha7 : Chunk24 L (fk 2) 7 a7) (ha8 : Chunk24 L (fk 2) 8 a8) (ha9 : Chunk24 L (fk 2) 9 a9)
    (hb0 : Chunk24 L (fk 1) 0 b0) (hb1 : Chunk24 L (fk 1) 1 b1) (hb2 : Chunk24 L (fk 1) 2 b2)
    (hb3 : Chunk24 L (fk 1) 3 b3) (hb4 : Chunk24 L (fk 1) 4 b4) (hb5 : Chunk24 L (fk 1) 5 b5)
    (hb6 : Chunk24 L (fk 1) 6 b6) (hb7 : Chunk24 L (fk 1) 7 b7) (hb8 : Chunk24 L (fk 1) 8 b8) (hb9 : Chunk24 L (fk 1) 9 b9)
    (hbd10 : ∀ k < 10 * L, fk 3 k < 2 ^ 24) :
    ∃ c9, Chunk24 L (fk 3) 9 c9 ∧ computeF3A2 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 = Mac47.StreamProfile.splitRange24 65536 0 316 c9 := by
  dsimp only [computeF3A2]
  have hconv_eq : ∀ k, fk 3 k = Mac47.Const.conv (fk 2) (fk 1) k := fun k => by rw [show (3 : ℕ) = 2 + 1 from rfl, fk_add]
  have hbd_sub : ∀ a b, a + b ≤ 8 → ∀ k < 2 * L, hsub (fk 2) (fk 1) L a b k < 2 ^ 24 := fun a b hab k hk =>
    lt_of_le_of_lt (hsub_le_conv L a b k (fk 2) (fk 1)) (by rw [← hconv_eq]; exact hbd10 _ (by rw [Nat.mul_comm L (a + b)]; have h1 : (a + b + 2) * L ≤ 10 * L := Nat.mul_le_mul_right L (by omega); rw [Nat.add_mul] at h1; omega))
  have hp8_0_8 := mulHighN_spec_sub ha0.1 hb8.1 (hbd_sub 0 8 (by omega))
  have hp8_1_7 := mulHighN_spec_sub ha1.1 hb7.1 (hbd_sub 1 7 (by omega))
  have hp8_2_6 := mulHighN_spec_sub ha2.1 hb6.1 (hbd_sub 2 6 (by omega))
  have hp8_3_5 := mulHighN_spec_sub ha3.1 hb5.1 (hbd_sub 3 5 (by omega))
  have hp8_4_4 := mulHighN_spec_sub ha4.1 hb4.1 (hbd_sub 4 4 (by omega))
  have hp8_5_3 := mulHighN_spec_sub ha5.1 hb3.1 (hbd_sub 5 3 (by omega))
  have hp8_6_2 := mulHighN_spec_sub ha6.1 hb2.1 (hbd_sub 6 2 (by omega))
  have hp8_7_1 := mulHighN_spec_sub ha7.1 hb1.1 (hbd_sub 7 1 (by omega))
  have hp8_8_0 := mulHighN_spec_sub ha8.1 hb0.1 (hbd_sub 8 0 (by omega))
  have hl9_0_9 := mulLowN_spec_sub ha0.1 hb9.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 0 9 k (fk 2) (fk 1)) (by rw [← hconv_eq]; exact hbd10 _ (by omega)))
  have hl9_1_8 := mulLowN_spec_sub ha1.1 hb8.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 1 8 k (fk 2) (fk 1)) (by rw [← hconv_eq]; exact hbd10 _ (by omega)))
  have hl9_2_7 := mulLowN_spec_sub ha2.1 hb7.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 2 7 k (fk 2) (fk 1)) (by rw [← hconv_eq]; exact hbd10 _ (by omega)))
  have hl9_3_6 := mulLowN_spec_sub ha3.1 hb6.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 3 6 k (fk 2) (fk 1)) (by rw [← hconv_eq]; exact hbd10 _ (by omega)))
  have hl9_4_5 := mulLowN_spec_sub ha4.1 hb5.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 4 5 k (fk 2) (fk 1)) (by rw [← hconv_eq]; exact hbd10 _ (by omega)))
  have hl9_5_4 := mulLowN_spec_sub ha5.1 hb4.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 5 4 k (fk 2) (fk 1)) (by rw [← hconv_eq]; exact hbd10 _ (by omega)))
  have hl9_6_3 := mulLowN_spec_sub ha6.1 hb3.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 6 3 k (fk 2) (fk 1)) (by rw [← hconv_eq]; exact hbd10 _ (by omega)))
  have hl9_7_2 := mulLowN_spec_sub ha7.1 hb2.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 7 2 k (fk 2) (fk 1)) (by rw [← hconv_eq]; exact hbd10 _ (by omega)))
  have hl9_8_1 := mulLowN_spec_sub ha8.1 hb1.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 8 1 k (fk 2) (fk 1)) (by rw [← hconv_eq]; exact hbd10 _ (by omega)))
  have hl9_9_0 := mulLowN_spec_sub ha9.1 hb0.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 9 0 k (fk 2) (fk 1)) (by rw [← hconv_eq]; exact hbd10 _ (by omega)))
  set c9 := (mulHighN L a0 b8 + mulHighN L a1 b7 + mulHighN L a2 b6 + mulHighN L a3 b5 + mulHighN L a4 b4 + mulHighN L a5 b3 + mulHighN L a6 b2 + mulHighN L a7 b1 + mulHighN L a8 b0) + mulLowN L a0 b9 + mulLowN L a1 b8 + mulLowN L a2 b7 + mulLowN L a3 b6 + mulLowN L a4 b5 + mulLowN L a5 b4 + mulLowN L a6 b3 + mulLowN L a7 b2 + mulLowN L a8 b1 + mulLowN L a9 b0
  have hc9 : Chunk24 L (fk 3) 9 c9 := by
    refine ⟨?_, fun r hr => hbd10 _ (by omega)⟩
    dsimp only [c9]; rw [hp8_0_8, hp8_1_7, hp8_2_6, hp8_3_5, hp8_4_4, hp8_5_3, hp8_6_2, hp8_7_1, hp8_8_0, hl9_0_9, hl9_1_8, hl9_2_7, hl9_3_6, hl9_4_5, hl9_5_4, hl9_6_3, hl9_7_2, hl9_8_1, hl9_9_0]; simp only [Mac47.Stage2.word_add]; apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 1) 9 hr]
    rw [if_neg (by decide : (9 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (fk 2) (fk 1) L = H_sub; try ring
  exact ⟨c9, hc9, rfl⟩

theorem f3_partA_v :
    (f3_partA.val.1.1 = ∑ r ∈ range L, ∑ a ∈ range 8, hsub (fk 2) (fk 1) L a (7 - a) r ∧
     f3_partA.val.1.2 = ∑ r ∈ range L, r * ∑ a ∈ range 8, hsub (fk 2) (fk 1) L a (7 - a) r) ∧
    (f3_partA.val.2.1.1 = ∑ r ∈ range (initPos3Up - 8 * L), fk 3 (L * 8 + r) ∧ f3_partA.val.2.1.2 = ∑ r ∈ range (initPos3Up - 8 * L), r * fk 3 (L * 8 + r)) ∧
    (f3_partA.val.2.2.1.1 = ∑ r ∈ range (initPos3Lo - 8 * L), fk 3 (L * 8 + r) ∧ f3_partA.val.2.2.1.2 = ∑ r ∈ range (initPos3Lo - 8 * L), r * fk 3 (L * 8 + r)) ∧
    ∃ c8 c9, Chunk24 L (fk 3) 8 c8 ∧ Chunk24 L (fk 3) 9 c9 ∧
      f3_partA.val.2.2.2 = Mac47.StreamProfile.splitRange24 65536 255 61 c8 ++ Mac47.StreamProfile.splitRange24 65536 0 316 c9 := by
  have h1 := computeF3A1_sound cachedProfileCtx_valid f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v f2_7_v f2_8_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 h1_8_c24 fk3_lt24_10
  rw [← dropSeq2 f3_a1.property] at h1
  obtain ⟨hpq7, hpu, hpl, c8, hc8, hblks8⟩ := h1
  have h2 := computeF3A2_sound f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v f2_7_v f2_8_v f2_9_v h1_0_c24 h1_1_c24 h1_2_c24 h1_3_c24 h1_4_c24 h1_5_c24 h1_6_c24 h1_7_c24 h1_8_c24 h1_9_c24 fk3_lt24_10
  rw [← dropSeq2 f3_a2.property] at h2
  obtain ⟨c9, hc9, hblks9⟩ := h2
  exact ⟨hpq7, hpu, hpl, c8, c9, hc8, hc9, by change f3_a1.val.2.2.2 ++ f3_a2.val = _; rw [hblks8, hblks9]⟩




end Mac47.Exec2
end
