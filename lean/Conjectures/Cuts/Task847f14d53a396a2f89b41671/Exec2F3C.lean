import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F3Ch

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

def computeF3PartC (m24 hi a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : ℕ) : Bool × List ℕ :=
  mapOk (M847f.StreamProfile.splitRange24 65536 0 316) [] (add24SafeListFast m24 [hi, mulLowN L a0 b10, mulLowN L a1 b9, mulLowN L a2 b8, mulLowN L a3 b7, mulLowN L a4 b6, mulLowN L a5 b5, mulLowN L a6 b4, mulLowN L a7 b3, mulLowN L a8 b2, mulLowN L a9 b1, mulLowN L a10 b0])

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f3_partC : {v : Bool × List ℕ // v = seqVal2 f3_c_hi.val (computeF3PartC cachedM24L.val f3_c_hi.val.2 f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 f2_10 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


-- ==================== Theorems ====================
theorem computeF3PartC_sound {hi a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : ℕ} {blks : List ℕ}
    (hhi : hi = word (2 ^ 24) L (listFunSum [fun r => hsub (fk 2) (fk 1) L 0 9 (L + r), fun r => hsub (fk 2) (fk 1) L 1 8 (L + r), fun r => hsub (fk 2) (fk 1) L 2 7 (L + r), fun r => hsub (fk 2) (fk 1) L 3 6 (L + r), fun r => hsub (fk 2) (fk 1) L 4 5 (L + r), fun r => hsub (fk 2) (fk 1) L 5 4 (L + r), fun r => hsub (fk 2) (fk 1) L 6 3 (L + r), fun r => hsub (fk 2) (fk 1) L 7 2 (L + r), fun r => hsub (fk 2) (fk 1) L 8 1 (L + r), fun r => hsub (fk 2) (fk 1) L 9 0 (L + r)]) ∧ ∀ r < L, listFunSum [fun r => hsub (fk 2) (fk 1) L 0 9 (L + r), fun r => hsub (fk 2) (fk 1) L 1 8 (L + r), fun r => hsub (fk 2) (fk 1) L 2 7 (L + r), fun r => hsub (fk 2) (fk 1) L 3 6 (L + r), fun r => hsub (fk 2) (fk 1) L 4 5 (L + r), fun r => hsub (fk 2) (fk 1) L 5 4 (L + r), fun r => hsub (fk 2) (fk 1) L 6 3 (L + r), fun r => hsub (fk 2) (fk 1) L 7 2 (L + r), fun r => hsub (fk 2) (fk 1) L 8 1 (L + r), fun r => hsub (fk 2) (fk 1) L 9 0 (L + r)] r < 2 ^ 24)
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
    (ha10 : Chunk24 L (fk 2) 10 a10)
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
    (hb10 : Chunk24 L (fk 1) 10 b10)
    (hp_0_10 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 0 10 k < 2 ^ 24)
    (hp_1_9 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 1 9 k < 2 ^ 24)
    (hp_2_8 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 2 8 k < 2 ^ 24)
    (hp_3_7 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 3 7 k < 2 ^ 24)
    (hp_4_6 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 4 6 k < 2 ^ 24)
    (hp_5_5 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 5 5 k < 2 ^ 24)
    (hp_6_4 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 6 4 k < 2 ^ 24)
    (hp_7_3 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 7 3 k < 2 ^ 24)
    (hp_8_2 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 8 2 k < 2 ^ 24)
    (hp_9_1 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 9 1 k < 2 ^ 24)
    (hp_10_0 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 10 0 k < 2 ^ 24)
    (hok : computeF3PartC (mkMask24_48 (L / 2)) hi a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 = (true, blks)) :
    ∃ c10, Chunk24 L (fk 3) 10 c10 ∧ blks = M847f.StreamProfile.splitRange24 65536 0 316 c10 := by
  unfold computeF3PartC at hok
  have hconv_eq : ∀ k, fk 3 k = M847f.Const.conv (fk 2) (fk 1) k := fun k => by rw [show (3 : ℕ) = 2 + 1 from rfl, fk_add]
  have hl10_0_10 := mulLowN_spec_sub ha0.1 hb10.1 (fun k hk => hp_0_10 k (by omega))
  have hl10_1_9 := mulLowN_spec_sub ha1.1 hb9.1 (fun k hk => hp_1_9 k (by omega))
  have hl10_2_8 := mulLowN_spec_sub ha2.1 hb8.1 (fun k hk => hp_2_8 k (by omega))
  have hl10_3_7 := mulLowN_spec_sub ha3.1 hb7.1 (fun k hk => hp_3_7 k (by omega))
  have hl10_4_6 := mulLowN_spec_sub ha4.1 hb6.1 (fun k hk => hp_4_6 k (by omega))
  have hl10_5_5 := mulLowN_spec_sub ha5.1 hb5.1 (fun k hk => hp_5_5 k (by omega))
  have hl10_6_4 := mulLowN_spec_sub ha6.1 hb4.1 (fun k hk => hp_6_4 k (by omega))
  have hl10_7_3 := mulLowN_spec_sub ha7.1 hb3.1 (fun k hk => hp_7_3 k (by omega))
  have hl10_8_2 := mulLowN_spec_sub ha8.1 hb2.1 (fun k hk => hp_8_2 k (by omega))
  have hl10_9_1 := mulLowN_spec_sub ha9.1 hb1.1 (fun k hk => hp_9_1 k (by omega))
  have hl10_10_0 := mulLowN_spec_sub ha10.1 hb0.1 (fun k hk => hp_10_0 k (by omega))
  obtain ⟨hr10, hblks⟩ := mapOk_eq_true hok
  set c10 := (add24SafeListFast (mkMask24_48 (L / 2)) [hi, mulLowN L a0 b10, mulLowN L a1 b9, mulLowN L a2 b8, mulLowN L a3 b7, mulLowN L a4 b6, mulLowN L a5 b5, mulLowN L a6 b4, mulLowN L a7 b3, mulLowN L a8 b2, mulLowN L a9 b1, mulLowN L a10 b0]).2
  rw [add24SafeListFast_eq] at hr10
  have h2L_10 : 2 * (L / 2) = L := by decide
  have hfs_10 := add24SafeList_spec (M0 := (L / 2)) _ [listFunSum [fun r => hsub (fk 2) (fk 1) L 0 9 (L + r), fun r => hsub (fk 2) (fk 1) L 1 8 (L + r), fun r => hsub (fk 2) (fk 1) L 2 7 (L + r), fun r => hsub (fk 2) (fk 1) L 3 6 (L + r), fun r => hsub (fk 2) (fk 1) L 4 5 (L + r), fun r => hsub (fk 2) (fk 1) L 5 4 (L + r), fun r => hsub (fk 2) (fk 1) L 6 3 (L + r), fun r => hsub (fk 2) (fk 1) L 7 2 (L + r), fun r => hsub (fk 2) (fk 1) L 8 1 (L + r), fun r => hsub (fk 2) (fk 1) L 9 0 (L + r)], fun r => hsub (fk 2) (fk 1) L 0 10 r, fun r => hsub (fk 2) (fk 1) L 1 9 r, fun r => hsub (fk 2) (fk 1) L 2 8 r, fun r => hsub (fk 2) (fk 1) L 3 7 r, fun r => hsub (fk 2) (fk 1) L 4 6 r, fun r => hsub (fk 2) (fk 1) L 5 5 r, fun r => hsub (fk 2) (fk 1) L 6 4 r, fun r => hsub (fk 2) (fk 1) L 7 3 r, fun r => hsub (fk 2) (fk 1) L 8 2 r, fun r => hsub (fk 2) (fk 1) L 9 1 r, fun r => hsub (fk 2) (fk 1) L 10 0 r] c10 (by decide) (by rw [h2L_10]; exact (List.Forall₂.cons hhi (List.Forall₂.cons ⟨hl10_0_10, fun r hr => hp_0_10 r (by omega)⟩ (List.Forall₂.cons ⟨hl10_1_9, fun r hr => hp_1_9 r (by omega)⟩ (List.Forall₂.cons ⟨hl10_2_8, fun r hr => hp_2_8 r (by omega)⟩ (List.Forall₂.cons ⟨hl10_3_7, fun r hr => hp_3_7 r (by omega)⟩ (List.Forall₂.cons ⟨hl10_4_6, fun r hr => hp_4_6 r (by omega)⟩ (List.Forall₂.cons ⟨hl10_5_5, fun r hr => hp_5_5 r (by omega)⟩ (List.Forall₂.cons ⟨hl10_6_4, fun r hr => hp_6_4 r (by omega)⟩ (List.Forall₂.cons ⟨hl10_7_3, fun r hr => hp_7_3 r (by omega)⟩ (List.Forall₂.cons ⟨hl10_8_2, fun r hr => hp_8_2 r (by omega)⟩ (List.Forall₂.cons ⟨hl10_9_1, fun r hr => hp_9_1 r (by omega)⟩ (List.Forall₂.cons ⟨hl10_10_0, fun r hr => hp_10_0 r (by omega)⟩ List.Forall₂.nil))))))))))))) hr10
  rw [h2L_10] at hfs_10
  have heq_10 : ∀ r < L, listFunSum [listFunSum [fun r => hsub (fk 2) (fk 1) L 0 9 (L + r), fun r => hsub (fk 2) (fk 1) L 1 8 (L + r), fun r => hsub (fk 2) (fk 1) L 2 7 (L + r), fun r => hsub (fk 2) (fk 1) L 3 6 (L + r), fun r => hsub (fk 2) (fk 1) L 4 5 (L + r), fun r => hsub (fk 2) (fk 1) L 5 4 (L + r), fun r => hsub (fk 2) (fk 1) L 6 3 (L + r), fun r => hsub (fk 2) (fk 1) L 7 2 (L + r), fun r => hsub (fk 2) (fk 1) L 8 1 (L + r), fun r => hsub (fk 2) (fk 1) L 9 0 (L + r)], fun r => hsub (fk 2) (fk 1) L 0 10 r, fun r => hsub (fk 2) (fk 1) L 1 9 r, fun r => hsub (fk 2) (fk 1) L 2 8 r, fun r => hsub (fk 2) (fk 1) L 3 7 r, fun r => hsub (fk 2) (fk 1) L 4 6 r, fun r => hsub (fk 2) (fk 1) L 5 5 r, fun r => hsub (fk 2) (fk 1) L 6 4 r, fun r => hsub (fk 2) (fk 1) L 7 3 r, fun r => hsub (fk 2) (fk 1) L 8 2 r, fun r => hsub (fk 2) (fk 1) L 9 1 r, fun r => hsub (fk 2) (fk 1) L 10 0 r] r = (fk 3) (L * 10 + r) := by
    intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 1) 10 hr]
    dsimp only [listFunSum]
    rw [if_neg (by decide : (10 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (fk 2) (fk 1) L = H_sub; try ring
  have hc10 : Chunk24 L (fk 3) 10 c10 := ⟨hfs_10.1.trans (word_congr heq_10), fun r hr => by rw [← heq_10 r hr]; exact hfs_10.2 r hr⟩
  exact ⟨c10, hc10, hblks⟩


end M847f.Exec2
end
