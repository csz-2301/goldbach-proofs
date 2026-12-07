import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F4W1c

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

-- ---------- F5 = F4 * F1 (zero raw f5 chunks in Env!) ----------
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def ok_cb_f5_24 : PLift (M847f.StreamProfile.checkBands (2 ^ 24) 119 (coarsen8 psF4) (coarsen8 psF1) = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def ok_cb_f5_pairs : PLift ((M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f4_0_ps) (coarsen8 p1_5_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f4_1_ps) (coarsen8 p1_4_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f4_2_ps) (coarsen8 p1_3_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f4_3_ps) (coarsen8 p1_2_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f4_4_ps) (coarsen8 p1_1_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f4_5_ps) (coarsen8 p1_0_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f4_0_ps) (coarsen8 p1_6_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f4_1_ps) (coarsen8 p1_5_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f4_2_ps) (coarsen8 p1_4_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f4_3_ps) (coarsen8 p1_3_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f4_4_ps) (coarsen8 p1_2_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f4_5_ps) (coarsen8 p1_1_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f4_6_ps) (coarsen8 p1_0_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f4_0_ps) (coarsen8 p1_7_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f4_1_ps) (coarsen8 p1_6_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f4_4_ps) (coarsen8 p1_3_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f4_5_ps) (coarsen8 p1_2_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f4_6_ps) (coarsen8 p1_1_ps) && M847f.StreamProfile.checkBands (2 ^ 24) ((2 * 158 + 7) / 8) (coarsen8 f4_7_ps) (coarsen8 p1_0_ps)) = true) := ⟨by decide +kernel⟩

def computeF5A (pctx : M847f.ProfileCtxMod.ProfileCtx) (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ :=
  let m3_0_3 := mulSplitN L a0 b3
  let m3_1_2 := mulSplitN L a1 b2
  let m3_2_1 := mulSplitN L a2 b1
  let m3_3_0 := mulSplitN L a3 b0
  let s3_lo := m3_0_3.1 + m3_1_2.1 + m3_2_1.1 + m3_3_0.1
  let car_3 := m3_0_3.2 + m3_1_2.2 + m3_2_1.2 + m3_3_0.2
  let pq3 := M847f.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 L s3_lo
  let l4_0_4 := mulLowN L a0 b4
  let l4_1_3 := mulLowN L a1 b3
  let l4_2_2 := mulLowN L a2 b2
  let l4_3_1 := mulLowN L a3 b1
  let l4_4_0 := mulLowN L a4 b0
  let c4 := car_3 + l4_0_4 + l4_1_3 + l4_2_2 + l4_3_1 + l4_4_0
  let prefUp := M847f.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (initPos5Up - 4 * L) (truncLow24S (initPos5Up - 4 * L) c4)
  let prefLo := M847f.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (initPos5Lo - 4 * L) (truncLow24S (initPos5Lo - 4 * L) c4)
  let blk4 := M847f.StreamProfile.splitRange24 65536 114 202 c4
  (pq3, prefUp, prefLo, blk4)

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f5_outA : {v : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × List ℕ // v = seqVal2 ok_cb_f5_pairs (computeF5A cachedProfileCtx.val f4_0 f4_1 f4_2 f4_3 f4_4 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


-- ==================== Theorems ====================
theorem fk5_lt24_6 : ∀ k < 6 * L, fk 5 k < 2 ^ 24 := by
  have h := conv_of_checkBands_coarsen8 (2 ^ 24) psF4_valid psF1_valid (Or.inl (by decide)) (Or.inr (fun i hi => fk_one_zero_ge (by dsimp [lenB, nRows, R, LP] at *; omega))) ok_cb_f5_24.down
  intro k hk; rw [show (5 : ℕ) = 4 + 1 from rfl, fk_add]; exact h k (by dsimp [L, Lc, R, LP] at *; omega)
theorem computeF5A_sound {pctx : M847f.ProfileCtxMod.ProfileCtx} (hpctx : pctx.Valid) {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : ℕ}
    (ha0 : Chunk24 L (fk 4) 0 a0)
    (ha1 : Chunk24 L (fk 4) 1 a1)
    (ha2 : Chunk24 L (fk 4) 2 a2)
    (ha3 : Chunk24 L (fk 4) 3 a3)
    (ha4 : Chunk24 L (fk 4) 4 a4)
    (hb0 : Chunk24 L (fk 1) 0 b0)
    (hb1 : Chunk24 L (fk 1) 1 b1)
    (hb2 : Chunk24 L (fk 1) 2 b2)
    (hb3 : Chunk24 L (fk 1) 3 b3)
    (hb4 : Chunk24 L (fk 1) 4 b4)
    (hbd6 : ∀ k < 6 * L, fk 5 k < 2 ^ 24) :
    let r := computeF5A pctx a0 a1 a2 a3 a4 b0 b1 b2 b3 b4
    (r.1.1 = ∑ t ∈ range L, ∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) t ∧
     r.1.2 = ∑ t ∈ range L, t * ∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) t) ∧
    (r.2.1.1 = ∑ t ∈ range (initPos5Up - 4 * L), fk 5 (L * 4 + t) ∧ r.2.1.2 = ∑ t ∈ range (initPos5Up - 4 * L), t * fk 5 (L * 4 + t)) ∧
    (r.2.2.1.1 = ∑ t ∈ range (initPos5Lo - 4 * L), fk 5 (L * 4 + t) ∧ r.2.2.1.2 = ∑ t ∈ range (initPos5Lo - 4 * L), t * fk 5 (L * 4 + t)) ∧
    ∃ c4, Chunk24 L (fk 5) 4 c4 ∧ r.2.2.2 = M847f.StreamProfile.splitRange24 65536 114 202 c4 := by
  dsimp only; generalize hreq : computeF5A pctx a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 = res; unfold computeF5A at hreq; dsimp only at hreq; rw [← hreq]; try dsimp only
  have hconv_eq : ∀ k, fk 5 k = M847f.Const.conv (fk 4) (fk 1) k := fun k => by rw [show (5 : ℕ) = 4 + 1 from rfl, fk_add]
  have hbd_sub : ∀ a b, a + b ≤ 4 → ∀ k < 2 * L, hsub (fk 4) (fk 1) L a b k < 2 ^ 24 := fun a b hab k hk =>
    lt_of_le_of_lt (hsub_le_conv L a b k (fk 4) (fk 1)) (by rw [← hconv_eq]; exact hbd6 _ (by rw [Nat.mul_comm L (a + b)]; have h1 : (a + b + 2) * L ≤ 6 * L := Nat.mul_le_mul_right L (by omega); rw [Nat.add_mul] at h1; omega))
  have hm3_0_3 := mulSplitN_spec_sub ha0.1 hb3.1 (hbd_sub 0 3 (by omega))
  have hm3_1_2 := mulSplitN_spec_sub ha1.1 hb2.1 (hbd_sub 1 2 (by omega))
  have hm3_2_1 := mulSplitN_spec_sub ha2.1 hb1.1 (hbd_sub 2 1 (by omega))
  have hm3_3_0 := mulSplitN_spec_sub ha3.1 hb0.1 (hbd_sub 3 0 (by omega))
  have hl4_0_4 := mulLowN_spec_sub ha0.1 hb4.1 (fun k hk => hbd_sub 0 4 (by omega) k (by omega))
  have hl4_1_3 := mulLowN_spec_sub ha1.1 hb3.1 (fun k hk => hbd_sub 1 3 (by omega) k (by omega))
  have hl4_2_2 := mulLowN_spec_sub ha2.1 hb2.1 (fun k hk => hbd_sub 2 2 (by omega) k (by omega))
  have hl4_3_1 := mulLowN_spec_sub ha3.1 hb1.1 (fun k hk => hbd_sub 3 1 (by omega) k (by omega))
  have hl4_4_0 := mulLowN_spec_sub ha4.1 hb0.1 (fun k hk => hbd_sub 4 0 (by omega) k (by omega))
  have hs3_lo : (mulSplitN L a0 b3).1 + (mulSplitN L a1 b2).1 + (mulSplitN L a2 b1).1 + (mulSplitN L a3 b0).1 = word (2 ^ 24) L (fun r => ∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) r) := by
    rw [hm3_0_3.1, hm3_1_2.1, hm3_2_1.1, hm3_3_0.1]; simp only [M847f.Stage2.word_add]; apply word_congr; intro r _
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; try ring
  have hs3_lt : ∀ r < L, (∑ a ∈ range 4, hsub (fk 4) (fk 1) L a (3 - a) r) < 2 ^ 24 := fun r hr => by
    have h1 := conv_chunk_decomp_hsub (by decide : 0 < L) (fk 4) (fk 1) 3 hr
    have h2 : fk 5 (L * 3 + r) < 2 ^ 24 := hbd6 _ (by omega)
    rw [hconv_eq, h1] at h2; exact lt_of_le_of_lt (Nat.le_add_right _ _) h2
  set c4 := ((mulSplitN L a0 b3).2 + (mulSplitN L a1 b2).2 + (mulSplitN L a2 b1).2 + (mulSplitN L a3 b0).2) + mulLowN L a0 b4 + mulLowN L a1 b3 + mulLowN L a2 b2 + mulLowN L a3 b1 + mulLowN L a4 b0
  have hc4 : Chunk24 L (fk 5) 4 c4 := by
    refine ⟨?_, fun r hr => hbd6 _ (by omega)⟩
    dsimp only [c4]; rw [hm3_0_3.2, hm3_1_2.2, hm3_2_1.2, hm3_3_0.2, hl4_0_4, hl4_1_3, hl4_2_2, hl4_3_1, hl4_4_0]; simp only [M847f.Stage2.word_add]; apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 4) (fk 1) 4 hr]
    rw [if_neg (by decide : (4 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (fk 4) (fk 1) L = H_sub; try ring
  exact ⟨pq_of_full24 hpctx (by decide) hs3_lo hs3_lt rfl, pq_of_pref24 hpctx (by decide) (by decide) hc4 rfl, pq_of_pref24 hpctx (by decide) (by decide) hc4 rfl, ⟨c4, hc4, rfl⟩⟩


end M847f.Exec2
end
