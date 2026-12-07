import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F3A

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

def computeF3A2Hi (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℕ) : ℕ :=
  mulHighN L a0 b7 + mulHighN L a1 b6 + mulHighN L a2 b5 + mulHighN L a3 b4 + mulHighN L a4 b3 + mulHighN L a5 b2 + mulHighN L a6 b1 + mulHighN L a7 b0
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f3_a2_hi : {v : ℕ // v = seqVal2 cachedM24L.val (computeF3A2Hi f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


-- ==================== Theorems ====================
theorem computeF3A2Hi_sound {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℕ}
    (ha0 : Chunk24 L (fk 2) 0 a0)
    (ha1 : Chunk24 L (fk 2) 1 a1)
    (ha2 : Chunk24 L (fk 2) 2 a2)
    (ha3 : Chunk24 L (fk 2) 3 a3)
    (ha4 : Chunk24 L (fk 2) 4 a4)
    (ha5 : Chunk24 L (fk 2) 5 a5)
    (ha6 : Chunk24 L (fk 2) 6 a6)
    (ha7 : Chunk24 L (fk 2) 7 a7)
    (hb0 : Chunk24 L (fk 1) 0 b0)
    (hb1 : Chunk24 L (fk 1) 1 b1)
    (hb2 : Chunk24 L (fk 1) 2 b2)
    (hb3 : Chunk24 L (fk 1) 3 b3)
    (hb4 : Chunk24 L (fk 1) 4 b4)
    (hb5 : Chunk24 L (fk 1) 5 b5)
    (hb6 : Chunk24 L (fk 1) 6 b6)
    (hb7 : Chunk24 L (fk 1) 7 b7)
    (hbd10 : ∀ k < 10 * L, fk 3 k < 2 ^ 24) :
    computeF3A2Hi a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 = word (2 ^ 24) L (fun r => ∑ a ∈ range 8, hsub (fk 2) (fk 1) L a (7 - a) (L + r)) := by
  unfold computeF3A2Hi
  have hconv_eq : ∀ k, fk 3 k = M847f.Const.conv (fk 2) (fk 1) k := fun k => by rw [show (3 : ℕ) = 2 + 1 from rfl, fk_add]
  have hbd_sub : ∀ a b, a + b ≤ 8 → ∀ k < 2 * L, hsub (fk 2) (fk 1) L a b k < 2 ^ 24 := fun a b hab k hk =>
    lt_of_le_of_lt (hsub_le_conv L a b k (fk 2) (fk 1)) (by rw [← hconv_eq]; exact hbd10 _ (by rw [Nat.mul_comm L (a + b)]; have h1 : (a + b + 2) * L ≤ 10 * L := Nat.mul_le_mul_right L (by omega); rw [Nat.add_mul] at h1; omega))
  have hp7_0_7 := mulHighN_spec_sub ha0.1 hb7.1 (hbd_sub 0 7 (by omega))
  have hp7_1_6 := mulHighN_spec_sub ha1.1 hb6.1 (hbd_sub 1 6 (by omega))
  have hp7_2_5 := mulHighN_spec_sub ha2.1 hb5.1 (hbd_sub 2 5 (by omega))
  have hp7_3_4 := mulHighN_spec_sub ha3.1 hb4.1 (hbd_sub 3 4 (by omega))
  have hp7_4_3 := mulHighN_spec_sub ha4.1 hb3.1 (hbd_sub 4 3 (by omega))
  have hp7_5_2 := mulHighN_spec_sub ha5.1 hb2.1 (hbd_sub 5 2 (by omega))
  have hp7_6_1 := mulHighN_spec_sub ha6.1 hb1.1 (hbd_sub 6 1 (by omega))
  have hp7_7_0 := mulHighN_spec_sub ha7.1 hb0.1 (hbd_sub 7 0 (by omega))
  rw [hp7_0_7, hp7_1_6, hp7_2_5, hp7_3_4, hp7_4_3, hp7_5_2, hp7_6_1, hp7_7_0]; simp only [M847f.Stage2.word_add]; apply word_congr; intro r _
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]; try ring

end M847f.Exec2
end
