import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F5A

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

def computeF5A2 (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ) : List ℕ :=
  let p4_0_4 := mulHighN L a0 b4
  let p4_1_3 := mulHighN L a1 b3
  let p4_2_2 := mulHighN L a2 b2
  let p4_3_1 := mulHighN L a3 b1
  let p4_4_0 := mulHighN L a4 b0
  let l5_0_5 := mulLowN L a0 b5
  let l5_1_4 := mulLowN L a1 b4
  let l5_2_3 := mulLowN L a2 b3
  let l5_3_2 := mulLowN L a3 b2
  let l5_4_1 := mulLowN L a4 b1
  let l5_5_0 := mulLowN L a5 b0
  let c5 := (p4_0_4 + p4_1_3 + p4_2_2 + p4_3_1 + p4_4_0) + l5_0_5 + l5_1_4 + l5_2_3 + l5_3_2 + l5_4_1 + l5_5_0
  M847f.StreamProfile.splitRange24 65536 0 316 c5

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f5_outA2 : {v : List ℕ // v = seqVal2 cachedM24L.val (computeF5A2 f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


-- ==================== Theorems ====================
theorem computeF5A2_sound {a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ}
    (ha0 : Chunk24 L (fk 4) 0 a0)
    (ha1 : Chunk24 L (fk 4) 1 a1)
    (ha2 : Chunk24 L (fk 4) 2 a2)
    (ha3 : Chunk24 L (fk 4) 3 a3)
    (ha4 : Chunk24 L (fk 4) 4 a4)
    (ha5 : Chunk24 L (fk 4) 5 a5)
    (hb0 : Chunk24 L (fk 1) 0 b0)
    (hb1 : Chunk24 L (fk 1) 1 b1)
    (hb2 : Chunk24 L (fk 1) 2 b2)
    (hb3 : Chunk24 L (fk 1) 3 b3)
    (hb4 : Chunk24 L (fk 1) 4 b4)
    (hb5 : Chunk24 L (fk 1) 5 b5)
    (hbd6 : ∀ k < 6 * L, fk 5 k < 2 ^ 24) :
    ∃ c5, Chunk24 L (fk 5) 5 c5 ∧ computeF5A2 a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 = M847f.StreamProfile.splitRange24 65536 0 316 c5 := by
  unfold computeF5A2; dsimp only
  have hconv_eq : ∀ k, fk 5 k = M847f.Const.conv (fk 4) (fk 1) k := fun k => by rw [show (5 : ℕ) = 4 + 1 from rfl, fk_add]
  have hbd_sub : ∀ a b, a + b ≤ 4 → ∀ k < 2 * L, hsub (fk 4) (fk 1) L a b k < 2 ^ 24 := fun a b hab k hk =>
    lt_of_le_of_lt (hsub_le_conv L a b k (fk 4) (fk 1)) (by rw [← hconv_eq]; exact hbd6 _ (by rw [Nat.mul_comm L (a + b)]; have h1 : (a + b + 2) * L ≤ 6 * L := Nat.mul_le_mul_right L (by omega); rw [Nat.add_mul] at h1; omega))
  have hp4_0_4 := mulHighN_spec_sub ha0.1 hb4.1 (hbd_sub 0 4 (by omega))
  have hp4_1_3 := mulHighN_spec_sub ha1.1 hb3.1 (hbd_sub 1 3 (by omega))
  have hp4_2_2 := mulHighN_spec_sub ha2.1 hb2.1 (hbd_sub 2 2 (by omega))
  have hp4_3_1 := mulHighN_spec_sub ha3.1 hb1.1 (hbd_sub 3 1 (by omega))
  have hp4_4_0 := mulHighN_spec_sub ha4.1 hb0.1 (hbd_sub 4 0 (by omega))
  have hl5_0_5 := mulLowN_spec_sub ha0.1 hb5.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 0 5 k (fk 4) (fk 1)) (by rw [← hconv_eq]; exact hbd6 _ (by omega)))
  have hl5_1_4 := mulLowN_spec_sub ha1.1 hb4.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 1 4 k (fk 4) (fk 1)) (by rw [← hconv_eq]; exact hbd6 _ (by omega)))
  have hl5_2_3 := mulLowN_spec_sub ha2.1 hb3.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 2 3 k (fk 4) (fk 1)) (by rw [← hconv_eq]; exact hbd6 _ (by omega)))
  have hl5_3_2 := mulLowN_spec_sub ha3.1 hb2.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 3 2 k (fk 4) (fk 1)) (by rw [← hconv_eq]; exact hbd6 _ (by omega)))
  have hl5_4_1 := mulLowN_spec_sub ha4.1 hb1.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 4 1 k (fk 4) (fk 1)) (by rw [← hconv_eq]; exact hbd6 _ (by omega)))
  have hl5_5_0 := mulLowN_spec_sub ha5.1 hb0.1 (fun k hk => lt_of_le_of_lt (hsub_le_conv L 5 0 k (fk 4) (fk 1)) (by rw [← hconv_eq]; exact hbd6 _ (by omega)))
  set c5 := (mulHighN L a0 b4 + mulHighN L a1 b3 + mulHighN L a2 b2 + mulHighN L a3 b1 + mulHighN L a4 b0) + mulLowN L a0 b5 + mulLowN L a1 b4 + mulLowN L a2 b3 + mulLowN L a3 b2 + mulLowN L a4 b1 + mulLowN L a5 b0
  have hc5 : Chunk24 L (fk 5) 5 c5 := by
    refine ⟨?_, fun r hr => hbd6 _ (by omega)⟩
    dsimp only [c5]; rw [hp4_0_4, hp4_1_3, hp4_2_2, hp4_3_1, hp4_4_0, hl5_0_5, hl5_1_4, hl5_2_3, hl5_3_2, hl5_4_1, hl5_5_0]; simp only [M847f.Stage2.word_add]; apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 4) (fk 1) 5 hr]
    rw [if_neg (by decide : (5 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (fk 4) (fk 1) L = H_sub; try ring
  exact ⟨c5, hc5, rfl⟩


end M847f.Exec2
end
