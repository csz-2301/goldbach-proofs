import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F2

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

-- ---------- F3 = F2 * F1 (5 streaming parts, zero raw f3 in Env!) ----------
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def ok_cb_f3_24 : PLift (M847f.StreamProfile.checkBands (2 ^ 24) 198 (coarsen8 psF2) (coarsen8 psF1) = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def ok_cb_f3_pairs : PLift ((M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_0_ps) (coarsen8 p1_9_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_1_ps) (coarsen8 p1_8_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_2_ps) (coarsen8 p1_7_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_3_ps) (coarsen8 p1_6_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_4_ps) (coarsen8 p1_5_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_5_ps) (coarsen8 p1_4_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_6_ps) (coarsen8 p1_3_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_7_ps) (coarsen8 p1_2_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_8_ps) (coarsen8 p1_1_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_9_ps) (coarsen8 p1_0_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_0_ps) (coarsen8 p1_10_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_1_ps) (coarsen8 p1_9_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_2_ps) (coarsen8 p1_8_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_3_ps) (coarsen8 p1_7_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_4_ps) (coarsen8 p1_6_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_5_ps) (coarsen8 p1_5_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_6_ps) (coarsen8 p1_4_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_7_ps) (coarsen8 p1_3_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_8_ps) (coarsen8 p1_2_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_9_ps) (coarsen8 p1_1_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_10_ps) (coarsen8 p1_0_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_1_ps) (coarsen8 p1_10_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_2_ps) (coarsen8 p1_9_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_3_ps) (coarsen8 p1_8_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_4_ps) (coarsen8 p1_7_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_7_ps) (coarsen8 p1_4_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_8_ps) (coarsen8 p1_3_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_9_ps) (coarsen8 p1_2_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_10_ps) (coarsen8 p1_1_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f2_11_ps) (coarsen8 p1_0_ps)) = true) := ⟨by decide +kernel⟩

def computeF3PartA (pctx : M847f.ProfileCtxMod.ProfileCtx) (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℕ) : ℕ × ℕ :=
  let l7_0_7 := mulLowN L a0 b7
  let l7_1_6 := mulLowN L a1 b6
  let l7_2_5 := mulLowN L a2 b5
  let l7_3_4 := mulLowN L a3 b4
  let l7_4_3 := mulLowN L a4 b3
  let l7_5_2 := mulLowN L a5 b2
  let l7_6_1 := mulLowN L a6 b1
  let l7_7_0 := mulLowN L a7 b0
  let s7_lo := l7_0_7 + l7_1_6 + l7_2_5 + l7_3_4 + l7_4_3 + l7_5_2 + l7_6_1 + l7_7_0
  M847f.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 L s7_lo

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f3_partA : {v : ℕ × ℕ // v = seqVal2 ok_cb_f3_pairs (computeF3PartA cachedProfileCtx.val f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


-- ==================== Theorems ====================
theorem fk3_lt24_10 : ∀ k < 10 * L, fk 3 k < 2 ^ 24 := by
  have h := conv_of_checkBands_coarsen8 (2 ^ 24) psF2_valid psF1_valid (Or.inl (by decide)) (Or.inr (fun i hi => fk_one_zero_ge (by dsimp [lenB, nRows, R, LP] at *; omega))) ok_cb_f3_24.down
  intro k hk; rw [show (3 : ℕ) = 2 + 1 from rfl, fk_add]; exact h k (by dsimp [L, Lc, R, LP] at *; omega)
theorem computeF3PartA_sound {pctx : M847f.ProfileCtxMod.ProfileCtx} (hpctx : pctx.Valid) {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : ℕ}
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
    let r := computeF3PartA pctx a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
    r.1 = ∑ t ∈ range L, ∑ a ∈ range 8, hsub (fk 2) (fk 1) L a (7 - a) t ∧
    r.2 = ∑ t ∈ range L, t * ∑ a ∈ range 8, hsub (fk 2) (fk 1) L a (7 - a) t := by
  dsimp only; generalize hreq : computeF3PartA pctx a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 = res; unfold computeF3PartA at hreq; dsimp only at hreq; rw [← hreq]; try dsimp only
  have hconv_eq : ∀ k, fk 3 k = M847f.Const.conv (fk 2) (fk 1) k := fun k => by rw [show (3 : ℕ) = 2 + 1 from rfl, fk_add]
  have hbd_sub : ∀ a b, a + b ≤ 8 → ∀ k < 2 * L, hsub (fk 2) (fk 1) L a b k < 2 ^ 24 := fun a b hab k hk =>
    lt_of_le_of_lt (hsub_le_conv L a b k (fk 2) (fk 1)) (by rw [← hconv_eq]; exact hbd10 _ (by rw [Nat.mul_comm L (a + b)]; have h1 : (a + b + 2) * L ≤ 10 * L := Nat.mul_le_mul_right L (by omega); rw [Nat.add_mul] at h1; omega))
  have hl7_0_7 := mulLowN_spec_sub ha0.1 hb7.1 (fun k hk => hbd_sub 0 7 (by omega) k (by omega))
  have hl7_1_6 := mulLowN_spec_sub ha1.1 hb6.1 (fun k hk => hbd_sub 1 6 (by omega) k (by omega))
  have hl7_2_5 := mulLowN_spec_sub ha2.1 hb5.1 (fun k hk => hbd_sub 2 5 (by omega) k (by omega))
  have hl7_3_4 := mulLowN_spec_sub ha3.1 hb4.1 (fun k hk => hbd_sub 3 4 (by omega) k (by omega))
  have hl7_4_3 := mulLowN_spec_sub ha4.1 hb3.1 (fun k hk => hbd_sub 4 3 (by omega) k (by omega))
  have hl7_5_2 := mulLowN_spec_sub ha5.1 hb2.1 (fun k hk => hbd_sub 5 2 (by omega) k (by omega))
  have hl7_6_1 := mulLowN_spec_sub ha6.1 hb1.1 (fun k hk => hbd_sub 6 1 (by omega) k (by omega))
  have hl7_7_0 := mulLowN_spec_sub ha7.1 hb0.1 (fun k hk => hbd_sub 7 0 (by omega) k (by omega))
  have hs7_lo : mulLowN L a0 b7 + mulLowN L a1 b6 + mulLowN L a2 b5 + mulLowN L a3 b4 + mulLowN L a4 b3 + mulLowN L a5 b2 + mulLowN L a6 b1 + mulLowN L a7 b0 = word (2 ^ 24) L (fun r => ∑ a ∈ range 8, hsub (fk 2) (fk 1) L a (7 - a) r) := by
    rw [hl7_0_7, hl7_1_6, hl7_2_5, hl7_3_4, hl7_4_3, hl7_5_2, hl7_6_1, hl7_7_0]; simp only [M847f.Stage2.word_add]; apply word_congr; intro r _
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; try ring
  have hs7_lt : ∀ r < L, (∑ a ∈ range 8, hsub (fk 2) (fk 1) L a (7 - a) r) < 2 ^ 24 := fun r hr => by
    have h1 := conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 1) 7 hr
    have h2 : fk 3 (L * 7 + r) < 2 ^ 24 := hbd10 _ (by omega)
    rw [hconv_eq, h1] at h2; exact lt_of_le_of_lt (Nat.le_add_right _ _) h2
  exact pq_of_full24 hpctx (by decide) hs7_lo hs7_lt rfl


end M847f.Exec2
end
