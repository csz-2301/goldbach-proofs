import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F3A2h

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

def computeF3PartA2 (pctx : M847f.ProfileCtxMod.ProfileCtx) (hi a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) × List ℕ :=
  let l8_0_8 := mulLowN L a0 b8
  let l8_1_7 := mulLowN L a1 b7
  let l8_2_6 := mulLowN L a2 b6
  let l8_3_5 := mulLowN L a3 b5
  let l8_4_4 := mulLowN L a4 b4
  let l8_5_3 := mulLowN L a5 b3
  let l8_6_2 := mulLowN L a6 b2
  let l8_7_1 := mulLowN L a7 b1
  let l8_8_0 := mulLowN L a8 b0
  let c8 := hi + (l8_0_8 + l8_1_7 + l8_2_6 + l8_3_5 + l8_4_4 + l8_5_3 + l8_6_2 + l8_7_1 + l8_8_0)
  let prefUp := M847f.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (initPos3Up - 8 * L) (truncLow24S (initPos3Up - 8 * L) c8)
  let prefLo := M847f.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 (initPos3Lo - 8 * L) (truncLow24S (initPos3Lo - 8 * L) c8)
  let blk8 := M847f.StreamProfile.splitRange24 65536 255 61 c8
  (prefUp, prefLo, blk8)

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f3_partA2 : {v : (ℕ × ℕ) × (ℕ × ℕ) × List ℕ // v = seqVal2 f3_a2_hi.val (computeF3PartA2 cachedProfileCtx.val f3_a2_hi.val f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 baseData.h1_0 baseData.h1_1 baseData.h1_2 baseData.h1_3 baseData.h1_4 baseData.h1_5 baseData.h1_6 baseData.h1_7 baseData.h1_8)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl


-- ==================== Theorems ====================
theorem computeF3PartA2_sound {pctx : M847f.ProfileCtxMod.ProfileCtx} (hpctx : pctx.Valid) {hi a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℕ}
    (hhi : hi = word (2 ^ 24) L (fun r => ∑ a ∈ range 8, hsub (fk 2) (fk 1) L a (7 - a) (L + r)))
    (ha0 : Chunk24 L (fk 2) 0 a0)
    (ha1 : Chunk24 L (fk 2) 1 a1)
    (ha2 : Chunk24 L (fk 2) 2 a2)
    (ha3 : Chunk24 L (fk 2) 3 a3)
    (ha4 : Chunk24 L (fk 2) 4 a4)
    (ha5 : Chunk24 L (fk 2) 5 a5)
    (ha6 : Chunk24 L (fk 2) 6 a6)
    (ha7 : Chunk24 L (fk 2) 7 a7)
    (ha8 : Chunk24 L (fk 2) 8 a8)
    (hb0 : Chunk24 L (fk 1) 0 b0)
    (hb1 : Chunk24 L (fk 1) 1 b1)
    (hb2 : Chunk24 L (fk 1) 2 b2)
    (hb3 : Chunk24 L (fk 1) 3 b3)
    (hb4 : Chunk24 L (fk 1) 4 b4)
    (hb5 : Chunk24 L (fk 1) 5 b5)
    (hb6 : Chunk24 L (fk 1) 6 b6)
    (hb7 : Chunk24 L (fk 1) 7 b7)
    (hb8 : Chunk24 L (fk 1) 8 b8)
    (hbd10 : ∀ k < 10 * L, fk 3 k < 2 ^ 24) :
    let r := computeF3PartA2 pctx hi a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8
    (r.1.1 = ∑ t ∈ range (initPos3Up - 8 * L), fk 3 (L * 8 + t) ∧ r.1.2 = ∑ t ∈ range (initPos3Up - 8 * L), t * fk 3 (L * 8 + t)) ∧
    (r.2.1.1 = ∑ t ∈ range (initPos3Lo - 8 * L), fk 3 (L * 8 + t) ∧ r.2.1.2 = ∑ t ∈ range (initPos3Lo - 8 * L), t * fk 3 (L * 8 + t)) ∧
    ∃ c8, Chunk24 L (fk 3) 8 c8 ∧ r.2.2 = M847f.StreamProfile.splitRange24 65536 255 61 c8 := by
  dsimp only; generalize hreq : computeF3PartA2 pctx hi a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8 = res; unfold computeF3PartA2 at hreq; dsimp only at hreq; rw [← hreq]; try dsimp only
  have hconv_eq : ∀ k, fk 3 k = M847f.Const.conv (fk 2) (fk 1) k := fun k => by rw [show (3 : ℕ) = 2 + 1 from rfl, fk_add]
  have hbd_sub : ∀ a b, a + b ≤ 8 → ∀ k < 2 * L, hsub (fk 2) (fk 1) L a b k < 2 ^ 24 := fun a b hab k hk =>
    lt_of_le_of_lt (hsub_le_conv L a b k (fk 2) (fk 1)) (by rw [← hconv_eq]; exact hbd10 _ (by rw [Nat.mul_comm L (a + b)]; have h1 : (a + b + 2) * L ≤ 10 * L := Nat.mul_le_mul_right L (by omega); rw [Nat.add_mul] at h1; omega))
  have hl8_0_8 := mulLowN_spec_sub ha0.1 hb8.1 (fun k hk => hbd_sub 0 8 (by omega) k (by omega))
  have hl8_1_7 := mulLowN_spec_sub ha1.1 hb7.1 (fun k hk => hbd_sub 1 7 (by omega) k (by omega))
  have hl8_2_6 := mulLowN_spec_sub ha2.1 hb6.1 (fun k hk => hbd_sub 2 6 (by omega) k (by omega))
  have hl8_3_5 := mulLowN_spec_sub ha3.1 hb5.1 (fun k hk => hbd_sub 3 5 (by omega) k (by omega))
  have hl8_4_4 := mulLowN_spec_sub ha4.1 hb4.1 (fun k hk => hbd_sub 4 4 (by omega) k (by omega))
  have hl8_5_3 := mulLowN_spec_sub ha5.1 hb3.1 (fun k hk => hbd_sub 5 3 (by omega) k (by omega))
  have hl8_6_2 := mulLowN_spec_sub ha6.1 hb2.1 (fun k hk => hbd_sub 6 2 (by omega) k (by omega))
  have hl8_7_1 := mulLowN_spec_sub ha7.1 hb1.1 (fun k hk => hbd_sub 7 1 (by omega) k (by omega))
  have hl8_8_0 := mulLowN_spec_sub ha8.1 hb0.1 (fun k hk => hbd_sub 8 0 (by omega) k (by omega))
  set c8 := hi + (mulLowN L a0 b8 + mulLowN L a1 b7 + mulLowN L a2 b6 + mulLowN L a3 b5 + mulLowN L a4 b4 + mulLowN L a5 b3 + mulLowN L a6 b2 + mulLowN L a7 b1 + mulLowN L a8 b0)
  have hc8 : Chunk24 L (fk 3) 8 c8 := by
    refine ⟨?_, fun r hr => hbd10 _ (by omega)⟩
    dsimp only [c8]; rw [hhi, hl8_0_8, hl8_1_7, hl8_2_6, hl8_3_5, hl8_4_4, hl8_5_3, hl8_6_2, hl8_7_1, hl8_8_0]; simp only [M847f.Stage2.word_add]; apply word_congr; intro r hr
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 1) 8 hr]
    rw [if_neg (by decide : (8 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    generalize hsub (fk 2) (fk 1) L = H_sub; try ring
  exact ⟨pq_of_pref24 hpctx (by decide) (by decide) hc8 rfl, pq_of_pref24 hpctx (by decide) (by decide) hc8 rfl, ⟨c8, hc8, rfl⟩⟩


end M847f.Exec2
end
