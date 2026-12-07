import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F4W1c

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

def computeF5B (m24 a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : ℕ) : Bool × List ℕ :=
  mapOk (M847f.StreamProfile.splitRange24 65536 0 316) [] (add24SafeListFast m24 [mulHighN L a0 b5, mulHighN L a1 b4, mulHighN L a2 b3, mulHighN L a3 b2, mulHighN L a4 b1, mulHighN L a5 b0, mulLowN L a0 b6, mulLowN L a1 b5, mulLowN L a2 b4, mulLowN L a3 b3, mulLowN L a4 b2, mulLowN L a5 b1, mulLowN L a6 b0])

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f5_outB : {v : Bool × List ℕ // v = seqVal2 cachedM24L.val (computeF5B cachedM24L.val f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


-- ==================== Theorems ====================
theorem computeF5B_sound {a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : ℕ} {blks : List ℕ}
    (ha0 : Chunk24 L (fk 4) 0 a0)
    (ha1 : Chunk24 L (fk 4) 1 a1)
    (ha2 : Chunk24 L (fk 4) 2 a2)
    (ha3 : Chunk24 L (fk 4) 3 a3)
    (ha4 : Chunk24 L (fk 4) 4 a4)
    (ha5 : Chunk24 L (fk 4) 5 a5)
    (ha6 : Chunk24 L (fk 4) 6 a6)
    (hb0 : Chunk24 L (fk 1) 0 b0)
    (hb1 : Chunk24 L (fk 1) 1 b1)
    (hb2 : Chunk24 L (fk 1) 2 b2)
    (hb3 : Chunk24 L (fk 1) 3 b3)
    (hb4 : Chunk24 L (fk 1) 4 b4)
    (hb5 : Chunk24 L (fk 1) 5 b5)
    (hb6 : Chunk24 L (fk 1) 6 b6)
    (hp_0_5 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 0 5 k < 2 ^ 24)
    (hp_1_4 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 1 4 k < 2 ^ 24)
    (hp_2_3 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 2 3 k < 2 ^ 24)
    (hp_3_2 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 3 2 k < 2 ^ 24)
    (hp_4_1 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 4 1 k < 2 ^ 24)
    (hp_5_0 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 5 0 k < 2 ^ 24)
    (hp_0_6 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 0 6 k < 2 ^ 24)
    (hp_1_5 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 1 5 k < 2 ^ 24)
    (hp_2_4 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 2 4 k < 2 ^ 24)
    (hp_3_3 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 3 3 k < 2 ^ 24)
    (hp_4_2 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 4 2 k < 2 ^ 24)
    (hp_5_1 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 5 1 k < 2 ^ 24)
    (hp_6_0 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 6 0 k < 2 ^ 24)
    (hok : computeF5B (mkMask24_48 (L / 2)) a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 = (true, blks)) :
    ∃ c6, Chunk24 L (fk 5) 6 c6 ∧ blks = M847f.StreamProfile.splitRange24 65536 0 316 c6 := by
  unfold computeF5B at hok
  have hconv_eq : ∀ k, fk 5 k = M847f.Const.conv (fk 4) (fk 1) k := fun k => by rw [show (5 : ℕ) = 4 + 1 from rfl, fk_add]
  have h2L : 2 * (L / 2) = L := by decide
  have hp5_0_5 := mulHighN_spec_sub ha0.1 hb5.1 hp_0_5
  have hp5_1_4 := mulHighN_spec_sub ha1.1 hb4.1 hp_1_4
  have hp5_2_3 := mulHighN_spec_sub ha2.1 hb3.1 hp_2_3
  have hp5_3_2 := mulHighN_spec_sub ha3.1 hb2.1 hp_3_2
  have hp5_4_1 := mulHighN_spec_sub ha4.1 hb1.1 hp_4_1
  have hp5_5_0 := mulHighN_spec_sub ha5.1 hb0.1 hp_5_0
  have hl6_0_6 := mulLowN_spec_sub ha0.1 hb6.1 (fun k hk => hp_0_6 k (by omega))
  have hl6_1_5 := mulLowN_spec_sub ha1.1 hb5.1 (fun k hk => hp_1_5 k (by omega))
  have hl6_2_4 := mulLowN_spec_sub ha2.1 hb4.1 (fun k hk => hp_2_4 k (by omega))
  have hl6_3_3 := mulLowN_spec_sub ha3.1 hb3.1 (fun k hk => hp_3_3 k (by omega))
  have hl6_4_2 := mulLowN_spec_sub ha4.1 hb2.1 (fun k hk => hp_4_2 k (by omega))
  have hl6_5_1 := mulLowN_spec_sub ha5.1 hb1.1 (fun k hk => hp_5_1 k (by omega))
  have hl6_6_0 := mulLowN_spec_sub ha6.1 hb0.1 (fun k hk => hp_6_0 k (by omega))
  obtain ⟨hr6, hblks⟩ := mapOk_eq_true hok
  set c6 := (add24SafeListFast (mkMask24_48 (L / 2)) [mulHighN L a0 b5, mulHighN L a1 b4, mulHighN L a2 b3, mulHighN L a3 b2, mulHighN L a4 b1, mulHighN L a5 b0, mulLowN L a0 b6, mulLowN L a1 b5, mulLowN L a2 b4, mulLowN L a3 b3, mulLowN L a4 b2, mulLowN L a5 b1, mulLowN L a6 b0]).2
  rw [add24SafeListFast_eq] at hr6
  have h2L_6 : 2 * (L / 2) = L := by decide
  have hfs_6 := add24SafeList_spec (M0 := (L / 2)) _ [fun r => hsub (fk 4) (fk 1) L 0 5 (L + r), fun r => hsub (fk 4) (fk 1) L 1 4 (L + r), fun r => hsub (fk 4) (fk 1) L 2 3 (L + r), fun r => hsub (fk 4) (fk 1) L 3 2 (L + r), fun r => hsub (fk 4) (fk 1) L 4 1 (L + r), fun r => hsub (fk 4) (fk 1) L 5 0 (L + r), fun r => hsub (fk 4) (fk 1) L 0 6 r, fun r => hsub (fk 4) (fk 1) L 1 5 r, fun r => hsub (fk 4) (fk 1) L 2 4 r, fun r => hsub (fk 4) (fk 1) L 3 3 r, fun r => hsub (fk 4) (fk 1) L 4 2 r, fun r => hsub (fk 4) (fk 1) L 5 1 r, fun r => hsub (fk 4) (fk 1) L 6 0 r] c6 (by decide) (by rw [h2L_6]; exact (List.Forall₂.cons ⟨hp5_0_5, fun r hr => hp_0_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp5_1_4, fun r hr => hp_1_4 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp5_2_3, fun r hr => hp_2_3 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp5_3_2, fun r hr => hp_3_2 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp5_4_1, fun r hr => hp_4_1 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp5_5_0, fun r hr => hp_5_0 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hl6_0_6, fun r hr => hp_0_6 r (by omega)⟩ (List.Forall₂.cons ⟨hl6_1_5, fun r hr => hp_1_5 r (by omega)⟩ (List.Forall₂.cons ⟨hl6_2_4, fun r hr => hp_2_4 r (by omega)⟩ (List.Forall₂.cons ⟨hl6_3_3, fun r hr => hp_3_3 r (by omega)⟩ (List.Forall₂.cons ⟨hl6_4_2, fun r hr => hp_4_2 r (by omega)⟩ (List.Forall₂.cons ⟨hl6_5_1, fun r hr => hp_5_1 r (by omega)⟩ (List.Forall₂.cons ⟨hl6_6_0, fun r hr => hp_6_0 r (by omega)⟩ List.Forall₂.nil)))))))))))))) hr6
  rw [h2L_6] at hfs_6
  have heq_6 : ∀ r < L, listFunSum [fun r => hsub (fk 4) (fk 1) L 0 5 (L + r), fun r => hsub (fk 4) (fk 1) L 1 4 (L + r), fun r => hsub (fk 4) (fk 1) L 2 3 (L + r), fun r => hsub (fk 4) (fk 1) L 3 2 (L + r), fun r => hsub (fk 4) (fk 1) L 4 1 (L + r), fun r => hsub (fk 4) (fk 1) L 5 0 (L + r), fun r => hsub (fk 4) (fk 1) L 0 6 r, fun r => hsub (fk 4) (fk 1) L 1 5 r, fun r => hsub (fk 4) (fk 1) L 2 4 r, fun r => hsub (fk 4) (fk 1) L 3 3 r, fun r => hsub (fk 4) (fk 1) L 4 2 r, fun r => hsub (fk 4) (fk 1) L 5 1 r, fun r => hsub (fk 4) (fk 1) L 6 0 r] r = (fk 5) (L * 6 + r) := by
    intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 4) (fk 1) 6 hr]
    dsimp only [listFunSum]
    rw [if_neg (by decide : (6 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (fk 4) (fk 1) L = H_sub; try ring
  have hc6 : Chunk24 L (fk 5) 6 c6 := ⟨hfs_6.1.trans (word_congr heq_6), fun r hr => by rw [← heq_6 r hr]; exact hfs_6.2 r hr⟩
  exact ⟨c6, hc6, hblks⟩


end M847f.Exec2
end
