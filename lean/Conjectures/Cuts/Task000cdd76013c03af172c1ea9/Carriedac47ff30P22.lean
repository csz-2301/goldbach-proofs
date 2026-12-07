import Conjectures.Cuts.Task000cdd76013c03af172c1ea9.Carriedac47ff30P13

/-
Carried text. Each part below is the text of a module that is merged on the main branch,
credited to its author: the module lines are moved to the top of this file, the parts are
joined in dependency order and the final theorem is named Carriedac47ff30.main.
  Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F4b, author hansontang, commit 9c24ce3d2e53df6c7ea79f04f8976b713a6de9f4
-/

-- part: Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F4b, author hansontang, commit 9c24ce3d2e53
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset


def computeF4B8 (m24 w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℕ) : Bool × List ℕ :=
  let p7_0_7 := mulHighN L w0 w7
  let p7_1_6 := mulHighN L w1 w6
  let p7_2_5 := mulHighN L w2 w5
  let p7_3_4 := mulHighN L w3 w4
  let l8_0_8 := mulLowN L w0 w8
  let l8_1_7 := mulLowN L w1 w7
  let l8_2_6 := mulLowN L w2 w6
  let l8_3_5 := mulLowN L w3 w5
  let ls8_4_4 := mul24SafeLow (L / 2) m24 w4 w4
  if !ls8_4_4.1 then (false, []) else
  let r8 := add24SafeList m24 [p7_0_7, p7_0_7, p7_1_6, p7_1_6, p7_2_5, p7_2_5, p7_3_4, p7_3_4, l8_0_8, l8_0_8, l8_1_7, l8_1_7, l8_2_6, l8_2_6, l8_3_5, l8_3_5, ls8_4_4.2]
  if r8.1 then (true, Mac47.StreamProfile.splitRange24 65536 0 316 r8.2) else (false, [])

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_b8 : {v : Bool × List ℕ // v = seqVal2 f2_st2_tail.val (computeF4B8 cachedM24L.val f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


theorem computeF4B8_sound {w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℕ} {blks : List ℕ}
    (hw0 : Chunk24 L (fk 2) 0 w0)
    (hw1 : Chunk24 L (fk 2) 1 w1)
    (hw2 : Chunk24 L (fk 2) 2 w2)
    (hw3 : Chunk24 L (fk 2) 3 w3)
    (hw4 : Chunk24 L (fk 2) 4 w4)
    (hw5 : Chunk24 L (fk 2) 5 w5)
    (hw6 : Chunk24 L (fk 2) 6 w6)
    (hw7 : Chunk24 L (fk 2) 7 w7)
    (hw8 : Chunk24 L (fk 2) 8 w8)
    (hp48_44 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 4 4 k < 2 ^ 48)
    (hp_0_7 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 0 7 k < 2 ^ 24)
    (hp_1_6 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 1 6 k < 2 ^ 24)
    (hp_2_5 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 2 5 k < 2 ^ 24)
    (hp_3_4 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 3 4 k < 2 ^ 24)
    (hp_0_8 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 0 8 k < 2 ^ 24)
    (hp_1_7 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 1 7 k < 2 ^ 24)
    (hp_2_6 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 2 6 k < 2 ^ 24)
    (hp_3_5 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 3 5 k < 2 ^ 24)
    (hok : computeF4B8 (mkMask24_48 (L / 2)) w0 w1 w2 w3 w4 w5 w6 w7 w8 = (true, blks)) :
    ∃ c8, Chunk24 L (fk 4) 8 c8 ∧ blks = Mac47.StreamProfile.splitRange24 65536 0 316 c8 := by
  unfold computeF4B8 at hok; dsimp only at hok
  have hconv_eq : ∀ k, fk 4 k = Mac47.Const.conv (fk 2) (fk 2) k := fun k => by rw [show (4 : ℕ) = 2 + 2 from rfl, fk_add]
  have h2L : 2 * (L / 2) = L := by decide
  have h4L : 4 * (L / 2) = 2 * L := by decide
  have hp7_0_7 := mulHighN_spec_sub hw0.1 hw7.1 hp_0_7
  have hp7_1_6 := mulHighN_spec_sub hw1.1 hw6.1 hp_1_6
  have hp7_2_5 := mulHighN_spec_sub hw2.1 hw5.1 hp_2_5
  have hp7_3_4 := mulHighN_spec_sub hw3.1 hw4.1 hp_3_4
  have hl8_0_8 := mulLowN_spec_sub hw0.1 hw8.1 (fun k hk => hp_0_8 k (by omega))
  have hl8_1_7 := mulLowN_spec_sub hw1.1 hw7.1 (fun k hk => hp_1_7 k (by omega))
  have hl8_2_6 := mulLowN_spec_sub hw2.1 hw6.1 (fun k hk => hp_2_6 k (by omega))
  have hl8_3_5 := mulLowN_spec_sub hw3.1 hw5.1 (fun k hk => hp_3_5 k (by omega))
  rcases hls44 : mul24SafeLow (L / 2) (mkMask24_48 (L / 2)) w4 w4 with ⟨ok44, lo44⟩
  rw [hls44] at hok; cases ok44
  · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hok; exact Bool.noConfusion (congrArg Prod.fst hok)
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    have hs44 := mul24SafeLow_spec (M0 := L / 2) (by decide) (by rw [h2L]; exact hw4) (by rw [h2L]; exact hw4) (fun k hk => by rw [h2L]; exact hp48_44 k (by rw [h4L] at hk; exact hk)) hls44
    rw [h2L] at hs44
    rcases hr8 : add24SafeList (mkMask24_48 (L / 2)) [mulHighN L w0 w7, mulHighN L w0 w7, mulHighN L w1 w6, mulHighN L w1 w6, mulHighN L w2 w5, mulHighN L w2 w5, mulHighN L w3 w4, mulHighN L w3 w4, mulLowN L w0 w8, mulLowN L w0 w8, mulLowN L w1 w7, mulLowN L w1 w7, mulLowN L w2 w6, mulLowN L w2 w6, mulLowN L w3 w5, mulLowN L w3 w5, lo44] with ⟨ok8, c8⟩
    rw [hr8] at hok; cases ok8
    · simp at hok
    · simp only [↓reduceIte, Prod.mk.injEq, true_and] at hok
      have hfs_8 := add24SafeList_spec (M0 := L / 2) _ [fun r => hsub (fk 2) (fk 2) L 0 7 (L + r), fun r => hsub (fk 2) (fk 2) L 0 7 (L + r), fun r => hsub (fk 2) (fk 2) L 1 6 (L + r), fun r => hsub (fk 2) (fk 2) L 1 6 (L + r), fun r => hsub (fk 2) (fk 2) L 2 5 (L + r), fun r => hsub (fk 2) (fk 2) L 2 5 (L + r), fun r => hsub (fk 2) (fk 2) L 3 4 (L + r), fun r => hsub (fk 2) (fk 2) L 3 4 (L + r), fun r => hsub (fk 2) (fk 2) L 0 8 r, fun r => hsub (fk 2) (fk 2) L 0 8 r, fun r => hsub (fk 2) (fk 2) L 1 7 r, fun r => hsub (fk 2) (fk 2) L 1 7 r, fun r => hsub (fk 2) (fk 2) L 2 6 r, fun r => hsub (fk 2) (fk 2) L 2 6 r, fun r => hsub (fk 2) (fk 2) L 3 5 r, fun r => hsub (fk 2) (fk 2) L 3 5 r, fun r => hsub (fk 2) (fk 2) L 4 4 r] c8 (by decide) (by rw [h2L]; exact (List.Forall₂.cons ⟨hp7_0_7, fun r hr => hp_0_7 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp7_0_7, fun r hr => hp_0_7 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp7_1_6, fun r hr => hp_1_6 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp7_1_6, fun r hr => hp_1_6 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp7_2_5, fun r hr => hp_2_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp7_2_5, fun r hr => hp_2_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp7_3_4, fun r hr => hp_3_4 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp7_3_4, fun r hr => hp_3_4 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hl8_0_8, fun r hr => hp_0_8 r (by omega)⟩ (List.Forall₂.cons ⟨hl8_0_8, fun r hr => hp_0_8 r (by omega)⟩ (List.Forall₂.cons ⟨hl8_1_7, fun r hr => hp_1_7 r (by omega)⟩ (List.Forall₂.cons ⟨hl8_1_7, fun r hr => hp_1_7 r (by omega)⟩ (List.Forall₂.cons ⟨hl8_2_6, fun r hr => hp_2_6 r (by omega)⟩ (List.Forall₂.cons ⟨hl8_2_6, fun r hr => hp_2_6 r (by omega)⟩ (List.Forall₂.cons ⟨hl8_3_5, fun r hr => hp_3_5 r (by omega)⟩ (List.Forall₂.cons ⟨hl8_3_5, fun r hr => hp_3_5 r (by omega)⟩ (List.Forall₂.cons ⟨hs44.1, fun r hr => hs44.2 r (by omega)⟩ List.Forall₂.nil)))))))))))))))))) hr8
      rw [h2L] at hfs_8
      have heq_8 : ∀ r < L, listFunSum [fun r => hsub (fk 2) (fk 2) L 0 7 (L + r), fun r => hsub (fk 2) (fk 2) L 0 7 (L + r), fun r => hsub (fk 2) (fk 2) L 1 6 (L + r), fun r => hsub (fk 2) (fk 2) L 1 6 (L + r), fun r => hsub (fk 2) (fk 2) L 2 5 (L + r), fun r => hsub (fk 2) (fk 2) L 2 5 (L + r), fun r => hsub (fk 2) (fk 2) L 3 4 (L + r), fun r => hsub (fk 2) (fk 2) L 3 4 (L + r), fun r => hsub (fk 2) (fk 2) L 0 8 r, fun r => hsub (fk 2) (fk 2) L 0 8 r, fun r => hsub (fk 2) (fk 2) L 1 7 r, fun r => hsub (fk 2) (fk 2) L 1 7 r, fun r => hsub (fk 2) (fk 2) L 2 6 r, fun r => hsub (fk 2) (fk 2) L 2 6 r, fun r => hsub (fk 2) (fk 2) L 3 5 r, fun r => hsub (fk 2) (fk 2) L 3 5 r, fun r => hsub (fk 2) (fk 2) L 4 4 r] r = fk 4 (L * 8 + r) := by
        intro r hr
        rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 2) 8 hr]
        dsimp only [listFunSum]
        rw [if_neg (by decide : (8 : ℕ) ≠ 0)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
        try simp only [hsub_sym (fk 2) L 5 3 r, hsub_sym (fk 2) L 6 2 r, hsub_sym (fk 2) L 7 1 r, hsub_sym (fk 2) L 8 0 r, hsub_sym (fk 2) L 4 3 (L + r), hsub_sym (fk 2) L 5 2 (L + r), hsub_sym (fk 2) L 6 1 (L + r), hsub_sym (fk 2) L 7 0 (L + r)]
        generalize hsub (fk 2) (fk 2) L = H_sub; try ring
      exact ⟨c8, ⟨hfs_8.1.trans (word_congr heq_8), fun r hr => by rw [← heq_8 r hr]; exact hfs_8.2 r hr⟩, hok.symm⟩




end Mac47.Exec2
end
