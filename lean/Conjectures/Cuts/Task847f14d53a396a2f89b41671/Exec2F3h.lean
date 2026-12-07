import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F4

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def m24F3C11 : {v : ℕ // v = mkMask24_48 ((167 * 65536) / 2)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
def computeF3DHi (m24N a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : ℕ) : Bool × ℕ :=
  add24SafeListFast m24N [truncLow24S (167 * 65536) (mulHighN L a0 b10), truncLow24S (167 * 65536) (mulHighN L a1 b9), truncLow24S (167 * 65536) (mulHighN L a2 b8), truncLow24S (167 * 65536) (mulHighN L a3 b7), truncLow24S (167 * 65536) (mulHighN L a4 b6), truncLow24S (167 * 65536) (mulHighN L a5 b5), truncLow24S (167 * 65536) (mulHighN L a6 b4), truncLow24S (167 * 65536) (mulHighN L a7 b3), truncLow24S (167 * 65536) (mulHighN L a8 b2), truncLow24S (167 * 65536) (mulHighN L a9 b1), truncLow24S (167 * 65536) (mulHighN L a10 b0)]

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f3_d_hi : {v : Bool × ℕ // v = seqVal2 m24F3C11.val (computeF3DHi m24F3C11.val f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 f2_10 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8 baseData.h1_9 baseData.h1_10)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


-- ==================== Theorems ====================
theorem computeF3DHi_sound {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 hi : ℕ}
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
    (hok : computeF3DHi (mkMask24_48 ((167 * 65536) / 2)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 = (true, hi)) :
    hi = word (2 ^ 24) (167 * 65536) (listFunSum [fun r => hsub (fk 2) (fk 1) L 0 10 (L + r), fun r => hsub (fk 2) (fk 1) L 1 9 (L + r), fun r => hsub (fk 2) (fk 1) L 2 8 (L + r), fun r => hsub (fk 2) (fk 1) L 3 7 (L + r), fun r => hsub (fk 2) (fk 1) L 4 6 (L + r), fun r => hsub (fk 2) (fk 1) L 5 5 (L + r), fun r => hsub (fk 2) (fk 1) L 6 4 (L + r), fun r => hsub (fk 2) (fk 1) L 7 3 (L + r), fun r => hsub (fk 2) (fk 1) L 8 2 (L + r), fun r => hsub (fk 2) (fk 1) L 9 1 (L + r), fun r => hsub (fk 2) (fk 1) L 10 0 (L + r)]) ∧ ∀ r < (167 * 65536), listFunSum [fun r => hsub (fk 2) (fk 1) L 0 10 (L + r), fun r => hsub (fk 2) (fk 1) L 1 9 (L + r), fun r => hsub (fk 2) (fk 1) L 2 8 (L + r), fun r => hsub (fk 2) (fk 1) L 3 7 (L + r), fun r => hsub (fk 2) (fk 1) L 4 6 (L + r), fun r => hsub (fk 2) (fk 1) L 5 5 (L + r), fun r => hsub (fk 2) (fk 1) L 6 4 (L + r), fun r => hsub (fk 2) (fk 1) L 7 3 (L + r), fun r => hsub (fk 2) (fk 1) L 8 2 (L + r), fun r => hsub (fk 2) (fk 1) L 9 1 (L + r), fun r => hsub (fk 2) (fk 1) L 10 0 (L + r)] r < 2 ^ 24 := by
  unfold computeF3DHi at hok; rw [add24SafeListFast_eq] at hok
  have hNL : (167 * 65536) ≤ L := by decide
  have h2N : 2 * ((167 * 65536) / 2) = (167 * 65536) := by decide
  have hp10_0_10 := mulHighN_trunc_spec_sub hNL ha0 hb10 hp_0_10
  have hp10_1_9 := mulHighN_trunc_spec_sub hNL ha1 hb9 hp_1_9
  have hp10_2_8 := mulHighN_trunc_spec_sub hNL ha2 hb8 hp_2_8
  have hp10_3_7 := mulHighN_trunc_spec_sub hNL ha3 hb7 hp_3_7
  have hp10_4_6 := mulHighN_trunc_spec_sub hNL ha4 hb6 hp_4_6
  have hp10_5_5 := mulHighN_trunc_spec_sub hNL ha5 hb5 hp_5_5
  have hp10_6_4 := mulHighN_trunc_spec_sub hNL ha6 hb4 hp_6_4
  have hp10_7_3 := mulHighN_trunc_spec_sub hNL ha7 hb3 hp_7_3
  have hp10_8_2 := mulHighN_trunc_spec_sub hNL ha8 hb2 hp_8_2
  have hp10_9_1 := mulHighN_trunc_spec_sub hNL ha9 hb1 hp_9_1
  have hp10_10_0 := mulHighN_trunc_spec_sub hNL ha10 hb0 hp_10_0
  have hfs := add24SafeList_spec (M0 := (167 * 65536) / 2) _ [fun r => hsub (fk 2) (fk 1) L 0 10 (L + r), fun r => hsub (fk 2) (fk 1) L 1 9 (L + r), fun r => hsub (fk 2) (fk 1) L 2 8 (L + r), fun r => hsub (fk 2) (fk 1) L 3 7 (L + r), fun r => hsub (fk 2) (fk 1) L 4 6 (L + r), fun r => hsub (fk 2) (fk 1) L 5 5 (L + r), fun r => hsub (fk 2) (fk 1) L 6 4 (L + r), fun r => hsub (fk 2) (fk 1) L 7 3 (L + r), fun r => hsub (fk 2) (fk 1) L 8 2 (L + r), fun r => hsub (fk 2) (fk 1) L 9 1 (L + r), fun r => hsub (fk 2) (fk 1) L 10 0 (L + r)] hi (by decide) (by rw [h2N]; exact (List.Forall₂.cons ⟨hp10_0_10, fun r hr => hp_0_10 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_1_9, fun r hr => hp_1_9 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_2_8, fun r hr => hp_2_8 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_3_7, fun r hr => hp_3_7 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_4_6, fun r hr => hp_4_6 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_5_5, fun r hr => hp_5_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_6_4, fun r hr => hp_6_4 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_7_3, fun r hr => hp_7_3 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_8_2, fun r hr => hp_8_2 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_9_1, fun r hr => hp_9_1 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp10_10_0, fun r hr => hp_10_0 (L + r) (by omega)⟩ List.Forall₂.nil)))))))))))) hok
  rw [h2N] at hfs; exact hfs


end M847f.Exec2
end
