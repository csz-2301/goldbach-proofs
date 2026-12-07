import Conjectures.Cuts.Taskf76b5d2597727a3b925b510d.Carriedac47ff30P21

/-
Carried text. Each part below is the text of a module that is merged on the main branch,
credited to its author: the module lines are moved to the top of this file, the parts are
joined in dependency order and the final theorem is named Carriedac47ff30.main.
  Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F5a, author hansontang, commit 9c24ce3d2e53df6c7ea79f04f8976b713a6de9f4
-/

-- part: Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F5a, author hansontang, commit 9c24ce3d2e53
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def ok_cb_f5_24 : PLift (Mac47.StreamProfile.checkBands (2 ^ 24) 119 (coarsen8 psF4) (coarsen8 psF1) = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def ok_cb_f5_48 : PLift ((Mac47.StreamProfile.checkBands (2 ^ 48) (2 * 158) f4_2_ps p1_5_ps && Mac47.StreamProfile.checkBands (2 ^ 48) (2 * 158) f4_3_ps p1_4_ps) = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def ok_cb_f5_pairs : PLift ((Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_0_ps) (coarsen8 p1_5_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_1_ps) (coarsen8 p1_4_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_2_ps) (coarsen8 p1_3_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_3_ps) (coarsen8 p1_2_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_4_ps) (coarsen8 p1_1_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_5_ps) (coarsen8 p1_0_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_0_ps) (coarsen8 p1_6_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_1_ps) (coarsen8 p1_5_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_2_ps) (coarsen8 p1_4_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_3_ps) (coarsen8 p1_3_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_4_ps) (coarsen8 p1_2_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_5_ps) (coarsen8 p1_1_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_6_ps) (coarsen8 p1_0_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_0_ps) (coarsen8 p1_7_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_1_ps) (coarsen8 p1_6_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_4_ps) (coarsen8 p1_3_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_5_ps) (coarsen8 p1_2_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_6_ps) (coarsen8 p1_1_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f4_7_ps) (coarsen8 p1_0_ps)) = true) := ⟨by decide +kernel⟩



def computeF5A (pctx : Mac47.ProfileCtxMod.ProfileCtx) (a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ :=
  let m3_0_3 := mulSplitN L a0 b3
  let m3_1_2 := mulSplitN L a1 b2
  let m3_2_1 := mulSplitN L a2 b1
  let m3_3_0 := mulSplitN L a3 b0
  let s3_lo := m3_0_3.1 + m3_1_2.1 + m3_2_1.1 + m3_3_0.1
  let car_3 := m3_0_3.2 + m3_1_2.2 + m3_2_1.2 + m3_3_0.2
  let pq3 := Mac47.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 L s3_lo
  let m4_0_4 := mulSplitN L a0 b4
  let m4_1_3 := mulSplitN L a1 b3
  let m4_2_2 := mulSplitN L a2 b2
  let m4_3_1 := mulSplitN L a3 b1
  let m4_4_0 := mulSplitN L a4 b0
  let c4 := car_3 + m4_0_4.1 + m4_1_3.1 + m4_2_2.1 + m4_3_1.1 + m4_4_0.1
  let car_4 := m4_0_4.2 + m4_1_3.2 + m4_2_2.2 + m4_3_1.2 + m4_4_0.2
  let prefUp := Mac47.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (initPos5Up - 4 * L) (truncLow24S (initPos5Up - 4 * L) c4)
  let prefLo := Mac47.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (initPos5Lo - 4 * L) (truncLow24S (initPos5Lo - 4 * L) c4)
  let blk4 := Mac47.StreamProfile.splitRange24 65536 114 202 c4
  let l5_0_5 := mulLowN L a0 b5
  let l5_1_4 := mulLowN L a1 b4
  let l5_2_3 := mulLowN L a2 b3
  let l5_3_2 := mulLowN L a3 b2
  let l5_4_1 := mulLowN L a4 b1
  let l5_5_0 := mulLowN L a5 b0
  let c5 := car_4 + l5_0_5 + l5_1_4 + l5_2_3 + l5_3_2 + l5_4_1 + l5_5_0
  let blk5 := Mac47.StreamProfile.splitRange24 65536 0 316 c5
  (pq3, prefUp, prefLo, blk4 ++ blk5)

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f5_partA : {v : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ // v = seqVal2 f4_w1.val (computeF5A cachedProfileCtx.val f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

theorem fk5_lt24_6 : ∀ k < 6 * L, fk 5 k < 2 ^ 24 := by
  have h := conv_of_checkBands_coarsen8 (2 ^ 24) psF4_valid psF1_valid (Or.inl (by decide)) (Or.inr (fun i hi => fk_one_zero_ge (by dsimp [lenB, nRows, R, LP] at *; omega))) ok_cb_f5_24.down
  intro k hk; rw [show (5 : ℕ) = 4 + 1 from rfl, fk_add]; exact h k (by dsimp [L, Lc, R, LP] at *; omega)

theorem computeF5A_sound {pctx : Mac47.ProfileCtxMod.ProfileCtx} (hpctx : pctx.Valid) {a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 : ℕ}
    (ha0 : Chunk24 L (fk 4) 0 a0) (ha1 : Chunk24 L (fk 4) 1 a1) (ha2 : Chunk24 L (fk 4) 2 a2)
    (ha3 : Chunk24 L (fk 4) 3 a3) (ha4 : Chunk24 L (fk 4) 4 a4) (ha5 : Chunk24 L (fk 4) 5 a5)
    (hb0 : Chunk24 L (fk 1) 0 b0) (hb1 : Chunk24 L (fk 1) 1 b1) (hb2 : Chunk24 L (fk 1) 2 b2)
    (hb3 : Chunk24 L (fk 1) 3 b3) (hb4 : Chunk24 L (fk 1) 4 b4) (hb5 : Chunk24 L (fk 1) 5 b5)
    (hbd6 : ∀ k < 6 * L, fk 5 k < 2 ^ 24)
    (hp_0_5 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 0 5 k < 2 ^ 24)
    (hp_1_4 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 1 4 k < 2 ^ 24)
    (hp_2_3 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 2 3 k < 2 ^ 24)
    (hp_3_2 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 3 2 k < 2 ^ 24)
    (hp_4_1 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 4 1 k < 2 ^ 24)
    (hp_5_0 : ∀ k < 2 * L, hsub (fk 4) (fk 1) L 5 0 k < 2 ^ 24) :
    let res := computeF5A pctx a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5
    (res.1.1 = ∑ r ∈ range L, ∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) r ∧
     res.1.2 = ∑ r ∈ range L, r * ∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) r) ∧
    (res.2.1.1 = ∑ r ∈ range (initPos5Up - 4 * L), fk 5 (L * 4 + r) ∧ res.2.1.2 = ∑ r ∈ range (initPos5Up - 4 * L), r * fk 5 (L * 4 + r)) ∧
    (res.2.2.1.1 = ∑ r ∈ range (initPos5Lo - 4 * L), fk 5 (L * 4 + r) ∧ res.2.2.1.2 = ∑ r ∈ range (initPos5Lo - 4 * L), r * fk 5 (L * 4 + r)) ∧
    ∃ c4 c5, Chunk24 L (fk 5) 4 c4 ∧ Chunk24 L (fk 5) 5 c5 ∧
      res.2.2.2 = Mac47.StreamProfile.splitRange24 65536 114 202 c4 ++ Mac47.StreamProfile.splitRange24 65536 0 316 c5 := by
  dsimp only [computeF5A]
  have hconv_eq : ∀ k, fk 5 k = Mac47.Const.conv (fk 4) (fk 1) k := fun k => by rw [show (5 : ℕ) = 4 + 1 from rfl, fk_add]
  have hbd_sub : ∀ a b, a + b ≤ 4 → ∀ k < 2 * L, hsub (fk 4) (fk 1) L a b k < 2 ^ 24 := fun a b hab k hk =>
    lt_of_le_of_lt (hsub_le_conv L a b k (fk 4) (fk 1)) (by rw [← hconv_eq]; exact hbd6 _ (by rw [Nat.mul_comm L (a + b)]; have h1 : (a + b + 2) * L ≤ 6 * L := Nat.mul_le_mul_right L (by omega); rw [Nat.add_mul] at h1; omega))
  have hm3_0_3 := mulSplitN_spec_sub ha0.1 hb3.1 (hbd_sub 0 3 (by omega))
  have hm3_1_2 := mulSplitN_spec_sub ha1.1 hb2.1 (hbd_sub 1 2 (by omega))
  have hm3_2_1 := mulSplitN_spec_sub ha2.1 hb1.1 (hbd_sub 2 1 (by omega))
  have hm3_3_0 := mulSplitN_spec_sub ha3.1 hb0.1 (hbd_sub 3 0 (by omega))
  have hm4_0_4 := mulSplitN_spec_sub ha0.1 hb4.1 (hbd_sub 0 4 (by omega))
  have hm4_1_3 := mulSplitN_spec_sub ha1.1 hb3.1 (hbd_sub 1 3 (by omega))
  have hm4_2_2 := mulSplitN_spec_sub ha2.1 hb2.1 (hbd_sub 2 2 (by omega))
  have hm4_3_1 := mulSplitN_spec_sub ha3.1 hb1.1 (hbd_sub 3 1 (by omega))
  have hm4_4_0 := mulSplitN_spec_sub ha4.1 hb0.1 (hbd_sub 4 0 (by omega))
  have hl5_0_5 := mulLowN_spec_sub ha0.1 hb5.1 (fun k hk => hp_0_5 k (by omega))
  have hl5_1_4 := mulLowN_spec_sub ha1.1 hb4.1 (fun k hk => hp_1_4 k (by omega))
  have hl5_2_3 := mulLowN_spec_sub ha2.1 hb3.1 (fun k hk => hp_2_3 k (by omega))
  have hl5_3_2 := mulLowN_spec_sub ha3.1 hb2.1 (fun k hk => hp_3_2 k (by omega))
  have hl5_4_1 := mulLowN_spec_sub ha4.1 hb1.1 (fun k hk => hp_4_1 k (by omega))
  have hl5_5_0 := mulLowN_spec_sub ha5.1 hb0.1 (fun k hk => hp_5_0 k (by omega))
  have hs3_lo : (mulSplitN L a0 b3).1 + (mulSplitN L a1 b2).1 + (mulSplitN L a2 b1).1 + (mulSplitN L a3 b0).1 = word (2 ^ 24) L (fun r => ∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) r) := by
    rw [hm3_0_3.1, hm3_1_2.1, hm3_2_1.1, hm3_3_0.1]; simp only [Mac47.Stage2.word_add]; apply word_congr; intro r _
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; try ring
  have hs3_lt : ∀ r < L, (∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) r) < 2 ^ 24 := fun r hr => by
    have h1 := conv_chunk_decomp_hsub (by decide : 0 < L) (fk 4) (fk 1) 3 hr
    have h2 : fk 5 (L * 3 + r) < 2 ^ 24 := hbd6 _ (by omega)
    rw [hconv_eq, h1] at h2; exact lt_of_le_of_lt (Nat.le_add_right _ _) h2
  have hc4 : Chunk24 L (fk 5) 4 (((mulSplitN L a0 b3).2 + (mulSplitN L a1 b2).2 + (mulSplitN L a2 b1).2 + (mulSplitN L a3 b0).2) + (mulSplitN L a0 b4).1 + (mulSplitN L a1 b3).1 + (mulSplitN L a2 b2).1 + (mulSplitN L a3 b1).1 + (mulSplitN L a4 b0).1) := by
    refine ⟨?_, fun r hr => hbd6 _ (by omega)⟩
    rw [hm3_0_3.2, hm3_1_2.2, hm3_2_1.2, hm3_3_0.2, hm4_0_4.1, hm4_1_3.1, hm4_2_2.1, hm4_3_1.1, hm4_4_0.1]; simp only [Mac47.Stage2.word_add]; apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 4) (fk 1) 4 hr]
    rw [if_neg (by decide : (4 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (fk 4) (fk 1) L = H_sub; try ring
  have hc5 : Chunk24 L (fk 5) 5 (((mulSplitN L a0 b4).2 + (mulSplitN L a1 b3).2 + (mulSplitN L a2 b2).2 + (mulSplitN L a3 b1).2 + (mulSplitN L a4 b0).2) + mulLowN L a0 b5 + mulLowN L a1 b4 + mulLowN L a2 b3 + mulLowN L a3 b2 + mulLowN L a4 b1 + mulLowN L a5 b0) := by
    refine ⟨?_, fun r hr => hbd6 _ (by omega)⟩
    rw [hm4_0_4.2, hm4_1_3.2, hm4_2_2.2, hm4_3_1.2, hm4_4_0.2, hl5_0_5, hl5_1_4, hl5_2_3, hl5_3_2, hl5_4_1, hl5_5_0]; simp only [Mac47.Stage2.word_add]; apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 4) (fk 1) 5 hr]
    rw [if_neg (by decide : (5 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (fk 4) (fk 1) L = H_sub; try ring
  exact ⟨pq_of_full24 hpctx (by decide) hs3_lo hs3_lt rfl,
    pq_of_pref24 hpctx (by decide) (by decide) hc4 rfl,
    pq_of_pref24 hpctx (by decide) (by decide) hc4 rfl,
    _, _, hc4, hc5, rfl⟩

def computeF5B6 (m24 a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : ℕ) : Bool × List ℕ :=
  let p5_0_5 := mulHighN L a0 b5
  let p5_1_4 := mulHighN L a1 b4
  let p5_2_3 := mulHighN L a2 b3
  let p5_3_2 := mulHighN L a3 b2
  let p5_4_1 := mulHighN L a4 b1
  let p5_5_0 := mulHighN L a5 b0
  let l6_0_6 := mulLowN L a0 b6
  let l6_1_5 := mulLowN L a1 b5
  let l6_2_4 := mulLowN L a2 b4
  let l6_3_3 := mulLowN L a3 b3
  let l6_4_2 := mulLowN L a4 b2
  let l6_5_1 := mulLowN L a5 b1
  let l6_6_0 := mulLowN L a6 b0
  let r6 := add24SafeList m24 [p5_0_5, p5_1_4, p5_2_3, p5_3_2, p5_4_1, p5_5_0, l6_0_6, l6_1_5, l6_2_4, l6_3_3, l6_4_2, l6_5_1, l6_6_0]
  if r6.1 then (true, Mac47.StreamProfile.splitRange24 65536 0 316 r6.2) else (false, [])

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f5_b6 : {v : Bool × List ℕ // v = seqVal2 f5_partA.val (computeF5B6 cachedM24L.val f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

theorem computeF5B6_sound {a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : ℕ} {blks : List ℕ}
    (ha0 : Chunk24 L (fk 4) 0 a0) (ha1 : Chunk24 L (fk 4) 1 a1) (ha2 : Chunk24 L (fk 4) 2 a2)
    (ha3 : Chunk24 L (fk 4) 3 a3) (ha4 : Chunk24 L (fk 4) 4 a4) (ha5 : Chunk24 L (fk 4) 5 a5) (ha6 : Chunk24 L (fk 4) 6 a6)
    (hb0 : Chunk24 L (fk 1) 0 b0) (hb1 : Chunk24 L (fk 1) 1 b1) (hb2 : Chunk24 L (fk 1) 2 b2)
    (hb3 : Chunk24 L (fk 1) 3 b3) (hb4 : Chunk24 L (fk 1) 4 b4) (hb5 : Chunk24 L (fk 1) 5 b5) (hb6 : Chunk24 L (fk 1) 6 b6)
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
    (hok : computeF5B6 (mkMask24_48 (L / 2)) a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 = (true, blks)) :
    ∃ c6, Chunk24 L (fk 5) 6 c6 ∧ blks = Mac47.StreamProfile.splitRange24 65536 0 316 c6 := by
  unfold computeF5B6 at hok; dsimp only at hok
  have hconv_eq : ∀ k, fk 5 k = Mac47.Const.conv (fk 4) (fk 1) k := fun k => by rw [show (5 : ℕ) = 4 + 1 from rfl, fk_add]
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
  rcases hr6 : add24SafeList (mkMask24_48 (L / 2)) [mulHighN L a0 b5, mulHighN L a1 b4, mulHighN L a2 b3, mulHighN L a3 b2, mulHighN L a4 b1, mulHighN L a5 b0, mulLowN L a0 b6, mulLowN L a1 b5, mulLowN L a2 b4, mulLowN L a3 b3, mulLowN L a4 b2, mulLowN L a5 b1, mulLowN L a6 b0] with ⟨ok6, c6⟩
  rw [hr6] at hok; cases ok6
  · simp at hok
  · simp only [↓reduceIte, Prod.mk.injEq, true_and] at hok
    have hfs_6 := add24SafeList_spec (M0 := L / 2) _ [fun r => hsub (fk 4) (fk 1) L 0 5 (L + r), fun r => hsub (fk 4) (fk 1) L 1 4 (L + r), fun r => hsub (fk 4) (fk 1) L 2 3 (L + r), fun r => hsub (fk 4) (fk 1) L 3 2 (L + r), fun r => hsub (fk 4) (fk 1) L 4 1 (L + r), fun r => hsub (fk 4) (fk 1) L 5 0 (L + r), fun r => hsub (fk 4) (fk 1) L 0 6 r, fun r => hsub (fk 4) (fk 1) L 1 5 r, fun r => hsub (fk 4) (fk 1) L 2 4 r, fun r => hsub (fk 4) (fk 1) L 3 3 r, fun r => hsub (fk 4) (fk 1) L 4 2 r, fun r => hsub (fk 4) (fk 1) L 5 1 r, fun r => hsub (fk 4) (fk 1) L 6 0 r] c6 (by decide) (by rw [h2L]; exact (List.Forall₂.cons ⟨hp5_0_5, fun r hr => hp_0_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp5_1_4, fun r hr => hp_1_4 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp5_2_3, fun r hr => hp_2_3 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp5_3_2, fun r hr => hp_3_2 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp5_4_1, fun r hr => hp_4_1 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp5_5_0, fun r hr => hp_5_0 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hl6_0_6, fun r hr => hp_0_6 r (by omega)⟩ (List.Forall₂.cons ⟨hl6_1_5, fun r hr => hp_1_5 r (by omega)⟩ (List.Forall₂.cons ⟨hl6_2_4, fun r hr => hp_2_4 r (by omega)⟩ (List.Forall₂.cons ⟨hl6_3_3, fun r hr => hp_3_3 r (by omega)⟩ (List.Forall₂.cons ⟨hl6_4_2, fun r hr => hp_4_2 r (by omega)⟩ (List.Forall₂.cons ⟨hl6_5_1, fun r hr => hp_5_1 r (by omega)⟩ (List.Forall₂.cons ⟨hl6_6_0, fun r hr => hp_6_0 r (by omega)⟩ List.Forall₂.nil)))))))))))))) hr6
    rw [h2L] at hfs_6
    have heq_6 : ∀ r < L, listFunSum [fun r => hsub (fk 4) (fk 1) L 0 5 (L + r), fun r => hsub (fk 4) (fk 1) L 1 4 (L + r), fun r => hsub (fk 4) (fk 1) L 2 3 (L + r), fun r => hsub (fk 4) (fk 1) L 3 2 (L + r), fun r => hsub (fk 4) (fk 1) L 4 1 (L + r), fun r => hsub (fk 4) (fk 1) L 5 0 (L + r), fun r => hsub (fk 4) (fk 1) L 0 6 r, fun r => hsub (fk 4) (fk 1) L 1 5 r, fun r => hsub (fk 4) (fk 1) L 2 4 r, fun r => hsub (fk 4) (fk 1) L 3 3 r, fun r => hsub (fk 4) (fk 1) L 4 2 r, fun r => hsub (fk 4) (fk 1) L 5 1 r, fun r => hsub (fk 4) (fk 1) L 6 0 r] r = fk 5 (L * 6 + r) := by
      intro r hr
      rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 4) (fk 1) 6 hr]
      dsimp only [listFunSum]
      rw [if_neg (by decide : (6 : ℕ) ≠ 0)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
      generalize hsub (fk 4) (fk 1) L = H_sub; try ring
    exact ⟨c6, ⟨hfs_6.1.trans (word_congr heq_6), fun r hr => by rw [← heq_6 r hr]; exact hfs_6.2 r hr⟩, hok.symm⟩


end Mac47.Exec2
end
