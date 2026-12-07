import Conjectures.Cuts.Taskbfd05d31f16b427f2832968b.Carriedac47ff30P13

/-
Carried text. Each part below is the text of a module that is merged on the main branch,
credited to its author: the module lines are moved to the top of this file, the parts are
joined in dependency order and the final theorem is named Carriedac47ff30.main.
  Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F3a, author hansontang, commit 9c24ce3d2e53df6c7ea79f04f8976b713a6de9f4
-/

-- part: Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2F3a, author hansontang, commit 9c24ce3d2e53
noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def ok_cb_f3_24 : PLift (Mac47.StreamProfile.checkBands (2 ^ 24) 198 (coarsen8 psF2) (coarsen8 psF1) = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def ok_cb_f3_48 : PLift ((Mac47.StreamProfile.checkBands (2 ^ 48) (2 * 158) f2_5_ps p1_6_ps && Mac47.StreamProfile.checkBands (2 ^ 48) (2 * 158) f2_6_ps p1_5_ps) = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def ok_cb_f3_pairs : PLift ((Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_0_ps) (coarsen8 p1_9_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_1_ps) (coarsen8 p1_8_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_2_ps) (coarsen8 p1_7_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_3_ps) (coarsen8 p1_6_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_4_ps) (coarsen8 p1_5_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_5_ps) (coarsen8 p1_4_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_6_ps) (coarsen8 p1_3_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_7_ps) (coarsen8 p1_2_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_8_ps) (coarsen8 p1_1_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_9_ps) (coarsen8 p1_0_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_0_ps) (coarsen8 p1_10_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_1_ps) (coarsen8 p1_9_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_2_ps) (coarsen8 p1_8_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_3_ps) (coarsen8 p1_7_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_4_ps) (coarsen8 p1_6_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_5_ps) (coarsen8 p1_5_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_6_ps) (coarsen8 p1_4_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_7_ps) (coarsen8 p1_3_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_8_ps) (coarsen8 p1_2_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_9_ps) (coarsen8 p1_1_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_10_ps) (coarsen8 p1_0_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_1_ps) (coarsen8 p1_10_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_2_ps) (coarsen8 p1_9_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_3_ps) (coarsen8 p1_8_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_4_ps) (coarsen8 p1_7_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_7_ps) (coarsen8 p1_4_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_8_ps) (coarsen8 p1_3_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_9_ps) (coarsen8 p1_2_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_10_ps) (coarsen8 p1_1_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 f2_11_ps) (coarsen8 p1_0_ps)) = true) := ⟨by decide +kernel⟩



def computeF3A1 (pctx : Mac47.ProfileCtxMod.ProfileCtx) (a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ :=
  let m7_0_7 := mulSplitN L a0 b7
  let m7_1_6 := mulSplitN L a1 b6
  let m7_2_5 := mulSplitN L a2 b5
  let m7_3_4 := mulSplitN L a3 b4
  let m7_4_3 := mulSplitN L a4 b3
  let m7_5_2 := mulSplitN L a5 b2
  let m7_6_1 := mulSplitN L a6 b1
  let m7_7_0 := mulSplitN L a7 b0
  let s7_lo := m7_0_7.1 + m7_1_6.1 + m7_2_5.1 + m7_3_4.1 + m7_4_3.1 + m7_5_2.1 + m7_6_1.1 + m7_7_0.1
  let car_7 := m7_0_7.2 + m7_1_6.2 + m7_2_5.2 + m7_3_4.2 + m7_4_3.2 + m7_5_2.2 + m7_6_1.2 + m7_7_0.2
  let pq7 := Mac47.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 L s7_lo
  let l8_0_8 := mulLowN L a0 b8
  let l8_1_7 := mulLowN L a1 b7
  let l8_2_6 := mulLowN L a2 b6
  let l8_3_5 := mulLowN L a3 b5
  let l8_4_4 := mulLowN L a4 b4
  let l8_5_3 := mulLowN L a5 b3
  let l8_6_2 := mulLowN L a6 b2
  let l8_7_1 := mulLowN L a7 b1
  let l8_8_0 := mulLowN L a8 b0
  let c8 := car_7 + l8_0_8 + l8_1_7 + l8_2_6 + l8_3_5 + l8_4_4 + l8_5_3 + l8_6_2 + l8_7_1 + l8_8_0
  let prefUp := Mac47.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (initPos3Up - 8 * L) (truncLow24S (initPos3Up - 8 * L) c8)
  let prefLo := Mac47.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (initPos3Lo - 8 * L) (truncLow24S (initPos3Lo - 8 * L) c8)
  let blk8 := Mac47.StreamProfile.splitRange24 65536 255 61 c8
  (pq7, prefUp, prefLo, blk8)

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f3_a1 : {v : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ // v = seqVal2 f2_st2_tail.val (computeF3A1 cachedProfileCtx.val f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

theorem fk3_lt24_10 : ∀ k < 10 * L, fk 3 k < 2 ^ 24 := by
  have h := conv_of_checkBands_coarsen8 (2 ^ 24) psF2_valid psF1_valid (Or.inl (by decide)) (Or.inr (fun i hi => fk_one_zero_ge (by dsimp [lenB, nRows, R, LP] at *; omega))) ok_cb_f3_24.down
  intro k hk; rw [show (3 : ℕ) = 2 + 1 from rfl, fk_add]; exact h k (by dsimp [L, Lc, R, LP] at *; omega)

theorem computeF3A1_sound {pctx : Mac47.ProfileCtxMod.ProfileCtx} (hpctx : pctx.Valid) {a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℕ}
    (ha0 : Chunk24 L (fk 2) 0 a0) (ha1 : Chunk24 L (fk 2) 1 a1) (ha2 : Chunk24 L (fk 2) 2 a2)
    (ha3 : Chunk24 L (fk 2) 3 a3) (ha4 : Chunk24 L (fk 2) 4 a4) (ha5 : Chunk24 L (fk 2) 5 a5)
    (ha6 : Chunk24 L (fk 2) 6 a6) (ha7 : Chunk24 L (fk 2) 7 a7) (ha8 : Chunk24 L (fk 2) 8 a8)
    (hb0 : Chunk24 L (fk 1) 0 b0) (hb1 : Chunk24 L (fk 1) 1 b1) (hb2 : Chunk24 L (fk 1) 2 b2)
    (hb3 : Chunk24 L (fk 1) 3 b3) (hb4 : Chunk24 L (fk 1) 4 b4) (hb5 : Chunk24 L (fk 1) 5 b5)
    (hb6 : Chunk24 L (fk 1) 6 b6) (hb7 : Chunk24 L (fk 1) 7 b7) (hb8 : Chunk24 L (fk 1) 8 b8)
    (hbd10 : ∀ k < 10 * L, fk 3 k < 2 ^ 24) :
    let r := computeF3A1 pctx a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8
    (r.1.1 = ∑ t ∈ range L, ∑ a ∈ range 8, hsub (fk 2) (fk 1) L a (7 - a) t ∧
     r.1.2 = ∑ t ∈ range L, t * ∑ a ∈ range 8, hsub (fk 2) (fk 1) L a (7 - a) t) ∧
    (r.2.1.1 = ∑ t ∈ range (initPos3Up - 8 * L), fk 3 (L * 8 + t) ∧ r.2.1.2 = ∑ t ∈ range (initPos3Up - 8 * L), t * fk 3 (L * 8 + t)) ∧
    (r.2.2.1.1 = ∑ t ∈ range (initPos3Lo - 8 * L), fk 3 (L * 8 + t) ∧ r.2.2.1.2 = ∑ t ∈ range (initPos3Lo - 8 * L), t * fk 3 (L * 8 + t)) ∧
    ∃ c8, Chunk24 L (fk 3) 8 c8 ∧ r.2.2.2 = Mac47.StreamProfile.splitRange24 65536 255 61 c8 := by
  dsimp only [computeF3A1]
  have hconv_eq : ∀ k, fk 3 k = Mac47.Const.conv (fk 2) (fk 1) k := fun k => by rw [show (3 : ℕ) = 2 + 1 from rfl, fk_add]
  have hbd_sub : ∀ a b, a + b ≤ 8 → ∀ k < 2 * L, hsub (fk 2) (fk 1) L a b k < 2 ^ 24 := fun a b hab k hk =>
    lt_of_le_of_lt (hsub_le_conv L a b k (fk 2) (fk 1)) (by rw [← hconv_eq]; exact hbd10 _ (by rw [Nat.mul_comm L (a + b)]; have h1 : (a + b + 2) * L ≤ 10 * L := Nat.mul_le_mul_right L (by omega); rw [Nat.add_mul] at h1; omega))
  have hm7_0_7 := mulSplitN_spec_sub ha0.1 hb7.1 (hbd_sub 0 7 (by omega))
  have hm7_1_6 := mulSplitN_spec_sub ha1.1 hb6.1 (hbd_sub 1 6 (by omega))
  have hm7_2_5 := mulSplitN_spec_sub ha2.1 hb5.1 (hbd_sub 2 5 (by omega))
  have hm7_3_4 := mulSplitN_spec_sub ha3.1 hb4.1 (hbd_sub 3 4 (by omega))
  have hm7_4_3 := mulSplitN_spec_sub ha4.1 hb3.1 (hbd_sub 4 3 (by omega))
  have hm7_5_2 := mulSplitN_spec_sub ha5.1 hb2.1 (hbd_sub 5 2 (by omega))
  have hm7_6_1 := mulSplitN_spec_sub ha6.1 hb1.1 (hbd_sub 6 1 (by omega))
  have hm7_7_0 := mulSplitN_spec_sub ha7.1 hb0.1 (hbd_sub 7 0 (by omega))
  have hl8_0_8 := mulLowN_spec_sub ha0.1 hb8.1 (fun k hk => hbd_sub 0 8 (by omega) k (by omega))
  have hl8_1_7 := mulLowN_spec_sub ha1.1 hb7.1 (fun k hk => hbd_sub 1 7 (by omega) k (by omega))
  have hl8_2_6 := mulLowN_spec_sub ha2.1 hb6.1 (fun k hk => hbd_sub 2 6 (by omega) k (by omega))
  have hl8_3_5 := mulLowN_spec_sub ha3.1 hb5.1 (fun k hk => hbd_sub 3 5 (by omega) k (by omega))
  have hl8_4_4 := mulLowN_spec_sub ha4.1 hb4.1 (fun k hk => hbd_sub 4 4 (by omega) k (by omega))
  have hl8_5_3 := mulLowN_spec_sub ha5.1 hb3.1 (fun k hk => hbd_sub 5 3 (by omega) k (by omega))
  have hl8_6_2 := mulLowN_spec_sub ha6.1 hb2.1 (fun k hk => hbd_sub 6 2 (by omega) k (by omega))
  have hl8_7_1 := mulLowN_spec_sub ha7.1 hb1.1 (fun k hk => hbd_sub 7 1 (by omega) k (by omega))
  have hl8_8_0 := mulLowN_spec_sub ha8.1 hb0.1 (fun k hk => hbd_sub 8 0 (by omega) k (by omega))
  have hs7_lo : (mulSplitN L a0 b7).1 + (mulSplitN L a1 b6).1 + (mulSplitN L a2 b5).1 + (mulSplitN L a3 b4).1 + (mulSplitN L a4 b3).1 + (mulSplitN L a5 b2).1 + (mulSplitN L a6 b1).1 + (mulSplitN L a7 b0).1 = word (2 ^ 24) L (fun r => ∑ a ∈ range 8, hsub (fk 2) (fk 1) L a (7 - a) r) := by
    rw [hm7_0_7.1, hm7_1_6.1, hm7_2_5.1, hm7_3_4.1, hm7_4_3.1, hm7_5_2.1, hm7_6_1.1, hm7_7_0.1]; simp only [Mac47.Stage2.word_add]; apply word_congr; intro r _
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; try ring
  have hs7_lt : ∀ r < L, (∑ a ∈ range 8, hsub (fk 2) (fk 1) L a (7 - a) r) < 2 ^ 24 := fun r hr => by
    have h1 := conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 1) 7 hr
    have h2 : fk 3 (L * 7 + r) < 2 ^ 24 := hbd10 _ (by omega)
    rw [hconv_eq, h1] at h2; exact lt_of_le_of_lt (Nat.le_add_right _ _) h2
  set c8 := ((mulSplitN L a0 b7).2 + (mulSplitN L a1 b6).2 + (mulSplitN L a2 b5).2 + (mulSplitN L a3 b4).2 + (mulSplitN L a4 b3).2 + (mulSplitN L a5 b2).2 + (mulSplitN L a6 b1).2 + (mulSplitN L a7 b0).2) + mulLowN L a0 b8 + mulLowN L a1 b7 + mulLowN L a2 b6 + mulLowN L a3 b5 + mulLowN L a4 b4 + mulLowN L a5 b3 + mulLowN L a6 b2 + mulLowN L a7 b1 + mulLowN L a8 b0
  have hc8 : Chunk24 L (fk 3) 8 c8 := by
    refine ⟨?_, fun r hr => hbd10 _ (by omega)⟩
    dsimp only [c8]; rw [hm7_0_7.2, hm7_1_6.2, hm7_2_5.2, hm7_3_4.2, hm7_4_3.2, hm7_5_2.2, hm7_6_1.2, hm7_7_0.2, hl8_0_8, hl8_1_7, hl8_2_6, hl8_3_5, hl8_4_4, hl8_5_3, hl8_6_2, hl8_7_1, hl8_8_0]; simp only [Mac47.Stage2.word_add]; apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 1) 8 hr]
    rw [if_neg (by decide : (8 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (fk 2) (fk 1) L = H_sub; try ring
  exact ⟨pq_of_full24 hpctx (by decide) hs7_lo hs7_lt rfl, pq_of_pref24 hpctx (by decide) (by decide) hc8 rfl, pq_of_pref24 hpctx (by decide) (by decide) hc8 rfl, ⟨c8, hc8, rfl⟩⟩


end Mac47.Exec2
end
