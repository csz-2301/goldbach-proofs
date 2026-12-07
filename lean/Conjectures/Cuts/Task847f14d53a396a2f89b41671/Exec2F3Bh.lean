import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F3A

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

def computeF3BHi (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℕ) : ℕ :=
  mulHighN L a0 b8 + mulHighN L a1 b7 + mulHighN L a2 b6 + mulHighN L a3 b5 + mulHighN L a4 b4 + mulHighN L a5 b3 + mulHighN L a6 b2 + mulHighN L a7 b1 + mulHighN L a8 b0
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f3_b_hi : {v : ℕ // v = seqVal2 cachedM24L.val (computeF3BHi f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


-- ==================== Theorems ====================
theorem computeF3BHi_sound {a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℕ}
    (ha0 : Chunk24 L (fk 2) 0 a0)
    (ha1 : Chunk24 L (fk 2) 1 a1)
    (ha2 : Chunk24 L (fk 2) 2 a2)
    (ha3 : Chunk24 L (fk 2) 3 a3)
    (ha4 : Chunk24 L (fk 2) 4 a4)
    (ha5 : Chunk24 L (fk 2) 5 a5)
    (ha6 : Chunk24 L (fk 2) 6 a6)
    (ha7 : Chunk24 L (fk 2) 7 a7)
    (ha8 : Chunk24 L (fk 2) 8 a8)
    (hb0 : Chunk24 L (fk 1) 0 b0)
    (hb1 : Chunk24 L (fk 1) 1 b1)
    (hb2 : Chunk24 L (fk 1) 2 b2)
    (hb3 : Chunk24 L (fk 1) 3 b3)
    (hb4 : Chunk24 L (fk 1) 4 b4)
    (hb5 : Chunk24 L (fk 1) 5 b5)
    (hb6 : Chunk24 L (fk 1) 6 b6)
    (hb7 : Chunk24 L (fk 1) 7 b7)
    (hb8 : Chunk24 L (fk 1) 8 b8)
    (hbd10 : ∀ k < 10 * L, fk 3 k < 2 ^ 24) :
    computeF3BHi a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 = word (2 ^ 24) L (fun r => ∑ a ∈ range 9, hsub (fk 2) (fk 1) L a (8 - a) (L + r)) := by
  unfold computeF3BHi
  have hconv_eq : ∀ k, fk 3 k = M847f.Const.conv (fk 2) (fk 1) k := fun k => by rw [show (3 : ℕ) = 2 + 1 from rfl, fk_add]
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
  rw [hp8_0_8, hp8_1_7, hp8_2_6, hp8_3_5, hp8_4_4, hp8_5_3, hp8_6_2, hp8_7_1, hp8_8_0]; simp only [M847f.Stage2.word_add]; apply word_congr; intro r _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]; try ring

end M847f.Exec2
end
