import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F3Bh

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

def computeF3PartB (hi a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : ℕ) : List ℕ :=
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
  let c9 := hi + (l9_0_9 + l9_1_8 + l9_2_7 + l9_3_6 + l9_4_5 + l9_5_4 + l9_6_3 + l9_7_2 + l9_8_1 + l9_9_0)
  M847f.StreamProfile.splitRange24 65536 0 316 c9

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f3_partB_blk : {v : List ℕ // v = seqVal2 f3_b_hi.val (computeF3PartB f3_b_hi.val f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


-- ==================== Theorems ====================
theorem computeF3PartB_sound {hi a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : ℕ}
    (hhi : hi = word (2 ^ 24) L (fun r => ∑ a ∈ range 9, hsub (fk 2) (fk 1) L a (8 - a) (L + r)))
    (ha0 : Chunk24 L (fk 2) 0 a0)
    (ha1 : Chunk24 L (fk 2) 1 a1)
    (ha2 : Chunk24 L (fk 2) 2 a2)
    (ha3 : Chunk24 L (fk 2) 3 a3)
    (ha4 : Chunk24 L (fk 2) 4 a4)
    (ha5 : Chunk24 L (fk 2) 5 a5)
    (ha6 : Chunk24 L (fk 2) 6 a6)
    (ha7 : Chunk24 L (fk 2) 7 a7)
    (ha8 : Chunk24 L (fk 2) 8 a8)
    (ha9 : Chunk24 L (fk 2) 9 a9)
    (hb0 : Chunk24 L (fk 1) 0 b0)
    (hb1 : Chunk24 L (fk 1) 1 b1)
    (hb2 : Chunk24 L (fk 1) 2 b2)
    (hb3 : Chunk24 L (fk 1) 3 b3)
    (hb4 : Chunk24 L (fk 1) 4 b4)
    (hb5 : Chunk24 L (fk 1) 5 b5)
    (hb6 : Chunk24 L (fk 1) 6 b6)
    (hb7 : Chunk24 L (fk 1) 7 b7)
    (hb8 : Chunk24 L (fk 1) 8 b8)
    (hb9 : Chunk24 L (fk 1) 9 b9)
    (hbd10 : ∀ k < 10 * L, fk 3 k < 2 ^ 24) :
    ∃ c9, Chunk24 L (fk 3) 9 c9 ∧ computeF3PartB hi a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 = M847f.StreamProfile.splitRange24 65536 0 316 c9 := by
  unfold computeF3PartB; dsimp only
  have hconv_eq : ∀ k, fk 3 k = M847f.Const.conv (fk 2) (fk 1) k := fun k => by rw [show (3 : ℕ) = 2 + 1 from rfl, fk_add]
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
  set c9 := hi + (mulLowN L a0 b9 + mulLowN L a1 b8 + mulLowN L a2 b7 + mulLowN L a3 b6 + mulLowN L a4 b5 + mulLowN L a5 b4 + mulLowN L a6 b3 + mulLowN L a7 b2 + mulLowN L a8 b1 + mulLowN L a9 b0)
  have hc9 : Chunk24 L (fk 3) 9 c9 := by
    refine ⟨?_, fun r hr => hbd10 _ (by omega)⟩
    dsimp only [c9]; rw [hhi, hl9_0_9, hl9_1_8, hl9_2_7, hl9_3_6, hl9_4_5, hl9_5_4, hl9_6_3, hl9_7_2, hl9_8_1, hl9_9_0]; simp only [M847f.Stage2.word_add]; apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 1) 9 hr]
    rw [if_neg (by decide : (9 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (fk 2) (fk 1) L = H_sub; try ring
  exact ⟨c9, hc9, rfl⟩


end M847f.Exec2
end
