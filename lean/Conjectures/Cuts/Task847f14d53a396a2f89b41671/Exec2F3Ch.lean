import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F2

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

def computeF3CHi (m24 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : ℕ) : Bool × ℕ :=
  add24SafeListFast m24 [mulHighN L a0 b9, mulHighN L a1 b8, mulHighN L a2 b7, mulHighN L a3 b6, mulHighN L a4 b5, mulHighN L a5 b4, mulHighN L a6 b3, mulHighN L a7 b2, mulHighN L a8 b1, mulHighN L a9 b0]

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f3_c_hi : {v : Bool × ℕ // v = seqVal2 cachedM24L.val (computeF3CHi cachedM24L.val f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


-- ==================== Theorems ====================
theorem computeF3CHi_sound {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 hi : ℕ}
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
    (hp_0_9 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 0 9 k < 2 ^ 24)
    (hp_1_8 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 1 8 k < 2 ^ 24)
    (hp_2_7 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 2 7 k < 2 ^ 24)
    (hp_3_6 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 3 6 k < 2 ^ 24)
    (hp_4_5 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 4 5 k < 2 ^ 24)
    (hp_5_4 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 5 4 k < 2 ^ 24)
    (hp_6_3 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 6 3 k < 2 ^ 24)
    (hp_7_2 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 7 2 k < 2 ^ 24)
    (hp_8_1 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 8 1 k < 2 ^ 24)
    (hp_9_0 : ∀ k < 2 * L, hsub (fk 2) (fk 1) L 9 0 k < 2 ^ 24)
    (hok : computeF3CHi (mkMask24_48 (L / 2)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 = (true, hi)) :
    hi = word (2 ^ 24) L (listFunSum [fun r => hsub (fk 2) (fk 1) L 0 9 (L + r), fun r => hsub (fk 2) (fk 1) L 1 8 (L + r), fun r => hsub (fk 2) (fk 1) L 2 7 (L + r), fun r => hsub (fk 2) (fk 1) L 3 6 (L + r), fun r => hsub (fk 2) (fk 1) L 4 5 (L + r), fun r => hsub (fk 2) (fk 1) L 5 4 (L + r), fun r => hsub (fk 2) (fk 1) L 6 3 (L + r), fun r => hsub (fk 2) (fk 1) L 7 2 (L + r), fun r => hsub (fk 2) (fk 1) L 8 1 (L + r), fun r => hsub (fk 2) (fk 1) L 9 0 (L + r)]) ∧ ∀ r < L, listFunSum [fun r => hsub (fk 2) (fk 1) L 0 9 (L + r), fun r => hsub (fk 2) (fk 1) L 1 8 (L + r), fun r => hsub (fk 2) (fk 1) L 2 7 (L + r), fun r => hsub (fk 2) (fk 1) L 3 6 (L + r), fun r => hsub (fk 2) (fk 1) L 4 5 (L + r), fun r => hsub (fk 2) (fk 1) L 5 4 (L + r), fun r => hsub (fk 2) (fk 1) L 6 3 (L + r), fun r => hsub (fk 2) (fk 1) L 7 2 (L + r), fun r => hsub (fk 2) (fk 1) L 8 1 (L + r), fun r => hsub (fk 2) (fk 1) L 9 0 (L + r)] r < 2 ^ 24 := by
  unfold computeF3CHi at hok; rw [add24SafeListFast_eq] at hok
  have h2L : 2 * (L / 2) = L := by decide
  have hp9_0_9 := mulHighN_spec_sub ha0.1 hb9.1 hp_0_9
  have hp9_1_8 := mulHighN_spec_sub ha1.1 hb8.1 hp_1_8
  have hp9_2_7 := mulHighN_spec_sub ha2.1 hb7.1 hp_2_7
  have hp9_3_6 := mulHighN_spec_sub ha3.1 hb6.1 hp_3_6
  have hp9_4_5 := mulHighN_spec_sub ha4.1 hb5.1 hp_4_5
  have hp9_5_4 := mulHighN_spec_sub ha5.1 hb4.1 hp_5_4
  have hp9_6_3 := mulHighN_spec_sub ha6.1 hb3.1 hp_6_3
  have hp9_7_2 := mulHighN_spec_sub ha7.1 hb2.1 hp_7_2
  have hp9_8_1 := mulHighN_spec_sub ha8.1 hb1.1 hp_8_1
  have hp9_9_0 := mulHighN_spec_sub ha9.1 hb0.1 hp_9_0
  have hfs := add24SafeList_spec (M0 := L / 2) _ [fun r => hsub (fk 2) (fk 1) L 0 9 (L + r), fun r => hsub (fk 2) (fk 1) L 1 8 (L + r), fun r => hsub (fk 2) (fk 1) L 2 7 (L + r), fun r => hsub (fk 2) (fk 1) L 3 6 (L + r), fun r => hsub (fk 2) (fk 1) L 4 5 (L + r), fun r => hsub (fk 2) (fk 1) L 5 4 (L + r), fun r => hsub (fk 2) (fk 1) L 6 3 (L + r), fun r => hsub (fk 2) (fk 1) L 7 2 (L + r), fun r => hsub (fk 2) (fk 1) L 8 1 (L + r), fun r => hsub (fk 2) (fk 1) L 9 0 (L + r)] hi (by decide) (by rw [h2L]; exact (List.Forall₂.cons ⟨hp9_0_9, fun r hr => hp_0_9 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp9_1_8, fun r hr => hp_1_8 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp9_2_7, fun r hr => hp_2_7 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp9_3_6, fun r hr => hp_3_6 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp9_4_5, fun r hr => hp_4_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp9_5_4, fun r hr => hp_5_4 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp9_6_3, fun r hr => hp_6_3 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp9_7_2, fun r hr => hp_7_2 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp9_8_1, fun r hr => hp_8_1 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp9_9_0, fun r hr => hp_9_0 (L + r) (by omega)⟩ List.Forall₂.nil))))))))))) hok
  rw [h2L] at hfs; exact hfs


end M847f.Exec2
end
