import Conjectures.Cuts.Task000cdd76013c03af172c1ea9.Carriedac47ff30P07
import Conjectures.Cuts.Task000cdd76013c03af172c1ea9.Carriedac47ff30P09
import Conjectures.Cuts.Task000cdd76013c03af172c1ea9.Carriedac47ff30P08
import Conjectures.Cuts.Task000cdd76013c03af172c1ea9.Carriedac47ff30P06

/-
Carried text. Each part below is the text of a module that is merged on the main branch,
credited to its author: the module lines are moved to the top of this file, the parts are
joined in dependency order and the final theorem is named Carriedac47ff30.main.
  Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2A, author hansontang, commit 9c24ce3d2e53df6c7ea79f04f8976b713a6de9f4
-/

-- part: Conjectures.Cuts.Taskac47ff306746681c7cc0ecdc.Exec2A, author hansontang, commit 9c24ce3d2e53
noncomputable section
namespace Mac47.Exec1
open Mac47.Const Mac47.Pipeline

noncomputable def baseData : BaseData :=
  ⟨h1_0.val, h1_1.val, h1_2.val, h1_3.val, h1_4.val, h1_5.val, h1_6.val, h1_7.val, h1_8.val, h1_9.val, h1_10.val,
   g1_0.val, g1_1.val, g1_2.val,
   50, 636036141, 224, 2906875721, 1248, 16750856612, 7746, 103091627338, 46084, 611716229326, 274116, 3641229453971, 1634823, 21717022743017, 9746350, 129465888240376, 58101022, 771788752845583, 346365299, 4600970572236179, 1966741195, 25419730553470218,
   2382918157, 514079610004527186, 2382918158⟩

theorem baseData_valid : baseData.Valid :=
  baseData_valid_of_chunks baseData
    h1_0_v h1_1_v h1_2_v h1_3_v h1_4_v h1_5_v h1_6_v h1_7_v h1_8_v h1_9_v h1_10_v
    g1_0_v g1_1_v g1_2_v
    (by decide) (by decide) (by decide)

end Mac47.Exec1
end


-- ==================== m847f_stage2_helpers.lean ====================

noncomputable section

namespace Mac47.Pipeline
open Mac47.Const Mac47.BaseSieve Mac47.FastProfile Finset

theorem prod_true_eq {α : Type*} {p : Bool × α} (h : p.1 = true) : p = (true, p.2) :=
  Prod.ext h rfl

def hsub (f g : ℕ → ℕ) (L0 a b k : ℕ) : ℕ :=
  Mac47.Const.conv
    (fun i => if i < L0 then f (L0 * a + i) else 0)
    (fun j => if j < L0 then g (L0 * b + j) else 0) k

theorem conv_chunk_decomp_hsub {L0 : ℕ} (hL0 : 0 < L0) (f g : ℕ → ℕ) (c : ℕ) {r : ℕ} (hr : r < L0) :
    Mac47.Const.conv f g (L0 * c + r) =
      (∑ a ∈ range (c + 1), hsub f g L0 a (c - a) r) +
      (if c = 0 then 0 else ∑ a ∈ range c, hsub f g L0 a (c - 1 - a) (L0 + r)) :=
  Mac47.Stage2.chunk_conv_decomp hL0 f g c r hr

theorem hsub_sym (f : ℕ → ℕ) (L0 a b k : ℕ) :
    hsub f f L0 a b k = hsub f f L0 b a k := by
  unfold hsub Mac47.Const.conv
  refine Finset.sum_bij (fun v _ => (v.2, v.1)) ?_ ?_ ?_ ?_
  · intro v hv
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp only; omega)
  · intro u _ v _ huv
    exact Prod.ext (congrArg Prod.snd huv) (congrArg Prod.fst huv)
  · intro u hu
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
    exact ⟨(u.2, u.1), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp only; omega), rfl⟩
  · intro v _; dsimp only; ring

theorem hsub_fk1_zero_left (g : ℕ → ℕ) {a : ℕ} (ha : 11 ≤ a) (b k : ℕ) :
    hsub (fk 1) g L a b k = 0 := by
  unfold hsub Mac47.Const.conv
  apply Finset.sum_eq_zero; intro v _
  by_cases hv : v.1 < L
  · have hge : lenB ≤ L * a + v.1 := by
      have h1 : 11 * L ≤ L * a := by rw [Nat.mul_comm L a]; exact Nat.mul_le_mul_right L ha
      have h2 : lenB ≤ 11 * L := by dsimp [lenB, nRows, L]; omega
      omega
    simp [hv, fk_one_zero_ge hge]
  · simp [hv]

theorem hsub_fk1_zero_right (f : ℕ → ℕ) (a : ℕ) {b : ℕ} (hb : 11 ≤ b) (k : ℕ) :
    hsub f (fk 1) L a b k = 0 := by
  unfold hsub Mac47.Const.conv
  apply Finset.sum_eq_zero; intro v _
  by_cases hv : v.2 < L
  · have hge : lenB ≤ L * b + v.2 := by
      have h1 : 11 * L ≤ L * b := by rw [Nat.mul_comm L b]; exact Nat.mul_le_mul_right L hb
      have h2 : lenB ≤ 11 * L := by dsimp [lenB, nRows, L]; omega
      omega
    simp [hv, fk_one_zero_ge hge]
  · simp [hv]

def Chunk24 (L0 : ℕ) (f : ℕ → ℕ) (c w : ℕ) : Prop :=
  w = word (2 ^ 24) L0 (fun r => f (L0 * c + r)) ∧
  ∀ r < L0, f (L0 * c + r) < 2 ^ 24

theorem fineChunk24_to_chunk24 {c w p q : ℕ} (h : FineChunk24Valid c w p q) :
    Chunk24 L (fk 1) c w := by
  refine ⟨?_, fun r hr => ?_⟩
  · rw [h.1]; apply word_congr; intro r _; rw [Nat.mul_comm]
  · rw [Nat.mul_comm]; exact lt_trans (h.2.2.2 r hr) (by decide)

theorem coarseChunk24_to_chunk24 {c w : ℕ} (h : CoarseChunk24Valid c w) :
    Chunk24 Lc (gk 1) c w := by
  refine ⟨?_, fun r hr => ?_⟩
  · rw [h.1]; apply word_congr; intro r _; rw [Nat.mul_comm]
  · rw [Nat.mul_comm]; exact lt_trans (h.2 r hr) (by decide)

def chunkProfileValid (L0 nPer : ℕ) (f : ℕ → ℕ) (c : ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  ps.length = nPer ∧
  ∀ p < nPer, (ps.getD p (0, 0)).1 = ∑ r ∈ range LP, f (L0 * c + p * LP + r) ∧
    ∀ r < LP, f (L0 * c + p * LP + r) ≤ (ps.getD p (0, 0)).2

theorem chunkProfileValid_of_checkProfileTree {pctx : Mac47.ProfileCtxMod.ProfileCtx}
    (hp : pctx.Valid) {L0 nPer c w : ℕ} {f : ℕ → ℕ} {ps : List (ℕ × ℕ)}
    (hL0 : L0 = nPer * LP) (hc : Chunk24 L0 f c w)
    (hok : checkProfileTree pctx nPer w ps = true) :
    chunkProfileValid L0 nPer f c ps := by
  have h1 : w = word (2 ^ 24) (nPer * LP) (fun i => f (L0 * c + i)) := by rw [← hL0]; exact hc.1
  rw [h1] at hok
  exact checkProfileTree_sound pctx hp f nPer (L0 * c) ps (fun i hi => hc.2 i (by rw [hL0]; exact hi)) hok

theorem chunkProfileValid_of_checkProfAndPQ {pctx : Mac47.ProfileCtxMod.ProfileCtx}
    (hp : pctx.Valid) {L0 nPer c w P Q : ℕ} {f : ℕ → ℕ} {ps : List (ℕ × ℕ)}
    (hL0 : L0 = nPer * LP) (hc : Chunk24 L0 f c w)
    (hok : checkProfAndPQTree pctx nPer w ps = (true, P, Q)) :
    chunkProfileValid L0 nPer f c ps ∧
    P = ∑ r ∈ range L0, f (L0 * c + r) ∧
    Q = ∑ r ∈ range L0, r * f (L0 * c + r) := by
  have h1 : w = word (2 ^ 24) (nPer * LP) (fun i => f (L0 * c + i)) := by rw [← hL0]; exact hc.1
  rw [h1] at hok
  have hs := checkProfAndPQTree_sound pctx hp f nPer (L0 * c) ps P Q (fun i hi => hc.2 i (by rw [hL0]; exact hi)) hok
  refine ⟨⟨hs.1, hs.2.1⟩, ?_, ?_⟩
  · rw [hs.2.2.1]; exact Finset.sum_congr (congrArg range hL0.symm) (fun _ _ => rfl)
  · rw [hs.2.2.2]; exact Finset.sum_congr (congrArg range hL0.symm) (fun _ _ => rfl)

theorem profileListValid_of_chunk0 {L0 nPer : ℕ} {f : ℕ → ℕ} {ps : List (ℕ × ℕ)}
    (h : chunkProfileValid L0 nPer f 0 ps) :
    profileListValid f (1 * nPer) ps := by
  rw [Nat.one_mul]
  refine ⟨h.1, fun p hp => ?_⟩
  have := h.2 p hp
  simpa only [Nat.mul_zero, Nat.zero_add] using this

theorem profileListValid_append_chunk {L0 nPer c : ℕ} {f : ℕ → ℕ} {ps1 ps2 : List (ℕ × ℕ)}
    (hL0 : L0 = nPer * LP)
    (h1 : profileListValid f (c * nPer) ps1)
    (h2 : chunkProfileValid L0 nPer f c ps2) :
    profileListValid f ((c + 1) * nPer) (ps1 ++ ps2) := by
  apply profileListValid_of_chunks h1
  refine ⟨h2.1, fun p hp => ?_⟩
  have heq : c * (nPer * LP) = L0 * c := by rw [← hL0, Nat.mul_comm]
  simpa only [heq] using h2.2 p hp

theorem pair_sub_bound_lim (lim : ℕ) {L0 nPer c1 c2 : ℕ} {f g : ℕ → ℕ} {psA psB : List (ℕ × ℕ)}
    (hL0 : L0 = nPer * LP)
    (hA : chunkProfileValid L0 nPer f c1 psA)
    (hB : chunkProfileValid L0 nPer g c2 psB)
    (hchk : Mac47.StreamProfile.checkBands lim (2 * nPer) psA psB = true) :
    ∀ k < 2 * L0, hsub f g L0 c1 c2 k < lim := by
  let f' : ℕ → ℕ := fun i => if i < L0 then f (L0 * c1 + i) else 0
  let g' : ℕ → ℕ := fun j => if j < L0 then g (L0 * c2 + j) else 0
  have hpA : profileListValid f' nPer psA := by
    refine ⟨hA.1, fun p hp => ⟨?_, fun r hr => ?_⟩⟩
    · rw [(hA.2 p hp).1]; apply Finset.sum_congr rfl; intro r hr
      have hr' := Finset.mem_range.mp hr
      have hlt : p * LP + r < L0 := by
        rw [hL0]; have : (p + 1) * LP ≤ nPer * LP := Nat.mul_le_mul_right LP (by omega)
        rw [Nat.succ_mul] at this; omega
      simp [f', hlt, Nat.add_assoc]
    · have hlt : p * LP + r < L0 := by
        rw [hL0]; have : (p + 1) * LP ≤ nPer * LP := Nat.mul_le_mul_right LP (by omega)
        rw [Nat.succ_mul] at this; omega
      simp only [f', hlt, ↓reduceIte, ← Nat.add_assoc]; exact (hA.2 p hp).2 r hr
  have hpB : profileListValid g' nPer psB := by
    refine ⟨hB.1, fun p hp => ⟨?_, fun r hr => ?_⟩⟩
    · rw [(hB.2 p hp).1]; apply Finset.sum_congr rfl; intro r hr
      have hr' := Finset.mem_range.mp hr
      have hlt : p * LP + r < L0 := by
        rw [hL0]; have : (p + 1) * LP ≤ nPer * LP := Nat.mul_le_mul_right LP (by omega)
        rw [Nat.succ_mul] at this; omega
      simp [g', hlt, Nat.add_assoc]
    · have hlt : p * LP + r < L0 := by
        rw [hL0]; have : (p + 1) * LP ≤ nPer * LP := Nat.mul_le_mul_right LP (by omega)
        rw [Nat.succ_mul] at this; omega
      simp only [g', hlt, ↓reduceIte, ← Nat.add_assoc]; exact (hB.2 p hp).2 r hr
  have hconv := conv_of_checkBands_lim lim hpA hpB
    (Or.inr (fun i hi => by simp [f', show ¬ i < L0 by rw [hL0]; omega]))
    (Or.inr (fun j hj => by simp [g', show ¬ j < L0 by rw [hL0]; omega]))
    hchk
  intro k hk
  exact hconv k (by rw [Nat.mul_assoc, ← hL0]; exact hk)

theorem pair_sub_bound {L0 nPer c1 c2 : ℕ} {f g : ℕ → ℕ} {psA psB : List (ℕ × ℕ)}
    (hL0 : L0 = nPer * LP)
    (hA : chunkProfileValid L0 nPer f c1 psA)
    (hB : chunkProfileValid L0 nPer g c2 psB)
    (hchk : Mac47.StreamProfile.checkBands (2 ^ 24) (2 * nPer) psA psB = true) :
    ∀ k < 2 * L0, hsub f g L0 c1 c2 k < 2 ^ 24 :=
  pair_sub_bound_lim (2 ^ 24) hL0 hA hB hchk

theorem mulSplitN_spec_sub {L0 : ℕ} {f g : ℕ → ℕ} {a b wA wB : ℕ}
    (hA : wA = word (2 ^ 24) L0 (fun r => f (L0 * a + r)))
    (hB : wB = word (2 ^ 24) L0 (fun r => g (L0 * b + r)))
    (hbd : ∀ k < 2 * L0, hsub f g L0 a b k < 2 ^ 24) :
    (mulSplitN L0 wA wB).1 = word (2 ^ 24) L0 (fun r => hsub f g L0 a b r) ∧
    (mulSplitN L0 wA wB).2 = word (2 ^ 24) L0 (fun r => hsub f g L0 a b (L0 + r)) := by
  rw [hA, hB]
  have heq : mulSplitN L0 (word (2 ^ 24) L0 (fun r => f (L0 * a + r))) (word (2 ^ 24) L0 (fun r => g (L0 * b + r))) =
      ((word (2 ^ 24) L0 (fun r => f (L0 * a + r)) * word (2 ^ 24) L0 (fun r => g (L0 * b + r))) % ((1 : ℕ) <<< (24 * L0)),
       (word (2 ^ 24) L0 (fun r => f (L0 * a + r)) * word (2 ^ 24) L0 (fun r => g (L0 * b + r))) >>> (24 * L0)) := by
    unfold mulSplitN; rw [bindNat_eq]
    exact Prod.ext (by
      have := truncLow24S_eq_mod L0 (word (2 ^ 24) L0 (fun r => f (L0 * a + r)) * word (2 ^ 24) L0 (fun r => g (L0 * b + r)))
      unfold truncLow24S at this; rw [bindNat_eq] at this; exact this) rfl
  rw [heq]
  exact Mac47.Stage2.word_mul_split_exact
    (fun b0 n0 m0 f0 g0 => Mac47.BlockMul.word_mul_eq_conv b0 n0 m0 f0 g0)
    (fun r => f (L0 * a + r)) (fun r => g (L0 * b + r)) hbd

theorem mulLowN_spec_sub {L0 : ℕ} {f g : ℕ → ℕ} {a b wA wB : ℕ}
    (hA : wA = word (2 ^ 24) L0 (fun r => f (L0 * a + r)))
    (hB : wB = word (2 ^ 24) L0 (fun r => g (L0 * b + r)))
    (hbd : ∀ k < L0, hsub f g L0 a b k < 2 ^ 24) :
    mulLowN L0 wA wB = word (2 ^ 24) L0 (fun r => hsub f g L0 a b r) := by
  rw [hA, hB]
  have h1 := Mac47.Stage2.word_mul_mod_low
    (fun b0 n0 m0 f0 g0 => Mac47.BlockMul.word_mul_eq_conv b0 n0 m0 f0 g0)
    (fun r => f (L0 * a + r)) (fun r => g (L0 * b + r)) hbd
  rw [mulLowN, truncLow24S_eq_mod, h1]
  apply word_congr; intro r hr
  unfold hsub Mac47.Const.conv; apply Finset.sum_congr rfl; intro v hv
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
  simp [show v.1 < L0 by omega, show v.2 < L0 by omega]

theorem mulHighN_spec_sub {L0 : ℕ} {f g : ℕ → ℕ} {a b wA wB : ℕ}
    (hA : wA = word (2 ^ 24) L0 (fun r => f (L0 * a + r)))
    (hB : wB = word (2 ^ 24) L0 (fun r => g (L0 * b + r)))
    (hbd : ∀ k < 2 * L0, hsub f g L0 a b k < 2 ^ 24) :
    mulHighN L0 wA wB = word (2 ^ 24) L0 (fun r => hsub f g L0 a b (L0 + r)) := by
  have h := (mulSplitN_spec_sub hA hB hbd).2
  unfold mulSplitN at h; rw [bindNat_eq] at h; exact h

theorem mul24SafeSplit_spec_sub {M0 : ℕ} (hM0 : 0 < M0) {f g : ℕ → ℕ} {a b wA wB lo hi : ℕ}
    (hA : Chunk24 (2 * M0) f a wA) (hB : Chunk24 (2 * M0) g b wB)
    (hbd48 : ∀ k < 4 * M0, hsub f g (2 * M0) a b k < 2 ^ 48)
    (hok : mul24SafeSplit M0 (mkMask24_48 M0) wA wB = (true, lo, hi)) :
    lo = word (2 ^ 24) (2 * M0) (fun r => hsub f g (2 * M0) a b r) ∧
    hi = word (2 ^ 24) (2 * M0) (fun r => hsub f g (2 * M0) a b (2 * M0 + r)) ∧
    ∀ k < 4 * M0, hsub f g (2 * M0) a b k < 2 ^ 24 := by
  let f' : ℕ → ℕ := fun i => if i < 2 * M0 then f (2 * M0 * a + i) else 0
  let g' : ℕ → ℕ := fun j => if j < 2 * M0 then g (2 * M0 * b + j) else 0
  have hwA : wA = word (2 ^ 24) (2 * M0) (fun r => f' (2 * M0 * 0 + r)) := by
    rw [hA.1]; apply word_congr; intro r hr; simp [f', hr]
  have hwB : wB = word (2 ^ 24) (2 * M0) (fun r => g' (2 * M0 * 0 + r)) := by
    rw [hB.1]; apply word_congr; intro r hr; simp [g', hr]
  rw [hwA, hwB] at hok
  have hs := mul24SafeSplit_spec hM0 (a := 0) (b := 0)
    (fun r hr => by simp [f', hr]; exact hA.2 r hr)
    (fun r hr => by simp [g', hr]; exact hB.2 r hr)
    (fun k hk => by rw [Nat.add_zero, Nat.mul_zero, Nat.zero_add]; exact hbd48 k hk) hok
  have hsub_eq : ∀ k, Mac47.Const.conv (fun i => if i < 2 * M0 then f' (2 * M0 * 0 + i) else 0)
      (fun j => if j < 2 * M0 then g' (2 * M0 * 0 + j) else 0) k = hsub f g (2 * M0) a b k := fun k => by
    unfold hsub Mac47.Const.conv; apply Finset.sum_congr rfl; intro v _
    by_cases h1 : v.1 < 2 * M0 <;> by_cases h2 : v.2 < 2 * M0 <;> simp [f', g', h1, h2]
  exact ⟨hs.1.trans (word_congr (fun r _ => hsub_eq r)),
         hs.2.1.trans (word_congr (fun r _ => hsub_eq (2 * M0 + r))),
         fun k hk => by rw [← hsub_eq k]; exact hs.2.2 k hk⟩

theorem mul24SafeLow_spec {M0 : ℕ} (hM0 : 0 < M0) {f g : ℕ → ℕ} {a b wA wB lo : ℕ}
    (hA : Chunk24 (2 * M0) f a wA) (hB : Chunk24 (2 * M0) g b wB)
    (hbd48 : ∀ k < 4 * M0, hsub f g (2 * M0) a b k < 2 ^ 48)
    (hok : mul24SafeLow M0 (mkMask24_48 M0) wA wB = (true, lo)) :
    lo = word (2 ^ 24) (2 * M0) (fun r => hsub f g (2 * M0) a b r) ∧
    ∀ k < 4 * M0, hsub f g (2 * M0) a b k < 2 ^ 24 := by
  unfold mul24SafeLow at hok
  dsimp only at hok
  rcases hsp : mul24SafeSplit M0 (mkMask24_48 M0) wA wB with ⟨ok, lo', hi'⟩
  rw [hsp] at hok
  simp only [Prod.mk.injEq] at hok
  obtain ⟨rfl, rfl⟩ := hok
  have hs := mul24SafeSplit_spec_sub hM0 hA hB hbd48 hsp
  exact ⟨hs.1, hs.2.2⟩

theorem word24_split_eo {M0 : ℕ} (f : ℕ → ℕ) (hf : ∀ i < 2 * M0, f i < 2 ^ 24) :
    let m24 := word (2 ^ 48) M0 (fun _ => 2 ^ 24 - 1)
    let w := word (2 ^ 24) (2 * M0) f
    w &&& m24 = word (2 ^ 48) M0 (fun u => f (2 * u)) ∧
    (w >>> 24) &&& m24 = word (2 ^ 48) M0 (fun u => f (2 * u + 1)) := by
  intro m24 w
  have h48 : ∀ u < M0, f (2 * u) + 2 ^ 24 * f (2 * u + 1) < 2 ^ 48 := fun u hu => by
    have h0 := hf (2 * u) (by omega); have h1 := hf (2 * u + 1) (by omega)
    have h1' : f (2 * u + 1) ≤ 2 ^ 24 - 1 := by omega
    have h2 : 2 ^ 24 * f (2 * u + 1) ≤ 2 ^ 24 * (2 ^ 24 - 1) := Nat.mul_le_mul_left _ h1'
    have h3 : 2 ^ 24 + 2 ^ 24 * (2 ^ 24 - 1) ≤ 2 ^ 48 := by decide
    omega
  have hm48 : ∀ u < M0, 2 ^ 24 - 1 < 2 ^ 48 := fun _ _ => by decide
  have hw48 : w = word (2 ^ 48) M0 (fun u => f (2 * u) + 2 ^ 24 * f (2 * u + 1)) :=
    Mac47.Stage3.word24_as_word48 M0 f
  constructor
  · rw [hw48, word_and (w := 48) (n := M0) (by decide) _ _ h48 hm48]
    apply word_congr; intro u hu
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf (2 * u) (by omega))]
  · rw [hw48, word_shr_and (w := 48) (n := M0) (s := 24) (k := 24) (by decide) (by decide) _ h48]
    apply word_congr; intro u hu
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 24),
        Nat.div_eq_of_lt (hf (2 * u) (by omega)), Nat.zero_add, Nat.mod_eq_of_lt (hf (2 * u + 1) (by omega))]

def sumEvenOdd48 (m24 : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | w :: ws =>
    let p := sumEvenOdd48 m24 ws
    (p.1 + (w &&& m24), p.2 + ((w >>> 24) &&& m24))

def add24SafeList (m24 : ℕ) (ws : List ℕ) : Bool × ℕ :=
  let hiMask := m24 <<< 24
  let p := sumEvenOdd48 m24 ws
  if (p.1 &&& hiMask) == 0 && (p.2 &&& hiMask) == 0 then
    (true, p.1 + (p.2 <<< 24))
  else (false, 0)

def listFunSum : List (ℕ → ℕ) → ℕ → ℕ
  | [], _ => 0
  | f :: fs, r => f r + listFunSum fs r

theorem sumEvenOdd48_spec {M0 : ℕ} (ws : List ℕ) (fs : List (ℕ → ℕ))
    (hmatch : List.Forall₂ (fun w f => w = word (2 ^ 24) (2 * M0) f ∧ ∀ r < 2 * M0, f r < 2 ^ 24) ws fs) :
    let m24 := word (2 ^ 48) M0 (fun _ => 2 ^ 24 - 1)
    sumEvenOdd48 m24 ws =
      (word (2 ^ 48) M0 (fun u => listFunSum fs (2 * u)),
       word (2 ^ 48) M0 (fun u => listFunSum fs (2 * u + 1))) := by
  intro m24
  induction hmatch with
  | nil =>
    simp only [sumEvenOdd48, listFunSum]
    exact Prod.ext (by unfold word; simp) (by unfold word; simp)
  | @cons w f ws fs hwf hrest ih =>
    simp only [sumEvenOdd48, ih, listFunSum]
    have heo := word24_split_eo f hwf.2
    dsimp only at heo
    dsimp only [m24]
    rw [hwf.1, heo.1, heo.2]
    exact Prod.ext
      (by dsimp only; rw [Mac47.Stage2.word_add]; apply word_congr; intro u _; omega)
      (by dsimp only; rw [Mac47.Stage2.word_add]; apply word_congr; intro u _; omega)

private theorem listFunSum_lt {M0 : ℕ} (fs : List (ℕ → ℕ))
    (hlen : fs.length ≤ 32)
    (hbd : ∀ f ∈ fs, ∀ r < 2 * M0, f r < 2 ^ 24) :
    ∀ r < 2 * M0, listFunSum fs r < 2 ^ 48 := by
  have hle : ∀ (gs : List (ℕ → ℕ)), (∀ f ∈ gs, ∀ r < 2 * M0, f r < 2 ^ 24) →
      ∀ r < 2 * M0, listFunSum gs r ≤ gs.length * 2 ^ 24 := by
    intro gs; induction gs with
    | nil => intro _ _ _; simp [listFunSum]
    | cons f rest ih =>
      intro hg r hr
      simp only [listFunSum, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := hg f List.mem_cons_self r hr
      have h2 := ih (fun g hgm => hg g (List.mem_cons_of_mem f hgm)) r hr
      omega
  intro r hr
  have h1 := hle fs hbd r hr
  have h2 : fs.length * 2 ^ 24 ≤ 32 * 2 ^ 24 := Nat.mul_le_mul_right _ hlen
  have h3 : 32 * 2 ^ 24 < 2 ^ 48 := by decide
  omega

theorem add24SafeList_spec {M0 : ℕ} (ws : List ℕ) (fs : List (ℕ → ℕ)) (res : ℕ)
    (hlen : fs.length ≤ 32)
    (hmatch : List.Forall₂ (fun w f => w = word (2 ^ 24) (2 * M0) f ∧ ∀ r < 2 * M0, f r < 2 ^ 24) ws fs)
    (hok : add24SafeList (mkMask24_48 M0) ws = (true, res)) :
    res = word (2 ^ 24) (2 * M0) (fun r => listFunSum fs r) ∧
    ∀ r < 2 * M0, listFunSum fs r < 2 ^ 24 := by
  have hm24 := mkMask24_48_eq M0
  have hhiMask : mkMask24_48 M0 <<< 24 = word (2 ^ 48) M0 (fun _ => (2 ^ 24 - 1) <<< 24) := by
    rw [hm24, Nat.shiftLeft_eq, word_mul_right]
    apply word_congr; intro _ _; rw [Nat.shiftLeft_eq]
  have hsum := sumEvenOdd48_spec ws fs hmatch
  unfold add24SafeList at hok
  dsimp only at hok
  rw [hhiMask, hm24, hsum] at hok
  dsimp only at hok
  split_ifs at hok with hchk
  · simp only [Prod.mk.injEq, true_and] at hok
    subst hok
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    have hmem : ∀ f ∈ fs, ∀ r < 2 * M0, f r < 2 ^ 24 := by
      clear hchk hsum hm24 hhiMask hlen
      induction hmatch with
      | nil => intro _ hf; cases hf
      | @cons _ _ _ _ hw0 _ ih =>
        intro f hf
        rcases List.mem_cons.mp hf with rfl | hrest
        · exact hw0.2
        · exact ih f hrest
    have hbd48 : ∀ r < 2 * M0, listFunSum fs r < 2 ^ 48 := listFunSum_lt fs hlen hmem
    exact Mac47.Stage2.mul24Safe_recombine (N := M0) (listFunSum fs) rfl rfl hbd48 hchk.1 hchk.2
  · simp at hok

theorem stream24_valid_of_1 {f : ℕ → ℕ} {chunkLen nBlks c blockBins startBlk count : ℕ}
    (hchunk : chunkLen = nBlks * blockBins) (hbb : 0 < blockBins)
    (hlim : startBlk + count ≤ nBlks) (hcnt : count ≤ 4096)
    {w : ℕ} (hc : Chunk24 chunkLen f c w) :
    let blks := Mac47.StreamProfile.splitRange24 blockBins startBlk count w
    Mac47.StreamProfile.Stream24.Valid f ⟨blockBins, chunkLen * c + startBlk * blockBins, blks⟩ ∧
    blks.length = count := by
  intro blks
  have hsp := stream24_valid_of_splitRange (f := f) (baseIdx := chunkLen * c) hchunk hbb hlim hcnt hc.2
  rw [← hc.1] at hsp
  dsimp only at hsp
  refine ⟨⟨hbb, ?_, ?_⟩, hsp.1⟩
  · intro i hlo hhi
    dsimp only at hlo hhi
    rw [hsp.1] at hhi
    have h1 : i - chunkLen * c < chunkLen := by
      have : (startBlk + count) * blockBins ≤ nBlks * blockBins := Nat.mul_le_mul_right blockBins hlim
      rw [← hchunk, Nat.add_mul] at this; omega
    have := hc.2 (i - chunkLen * c) h1
    rwa [show chunkLen * c + (i - chunkLen * c) = i by omega] at this
  · intro k hk
    dsimp only at hk ⊢
    rw [hsp.1] at hk
    rw [hsp.2 k hk]
    apply word_congr; intro r _
    congr 1; ring

theorem stream24_valid_of_2 {f : ℕ → ℕ} {chunkLen nBlks c blockBins startBlk n1 n2 : ℕ}
    (hchunk : chunkLen = nBlks * blockBins) (hbb : 0 < blockBins)
    (h1eq : startBlk + n1 = nBlks) (h2le : n2 ≤ nBlks)
    (hn1 : n1 ≤ 4096) (hn2 : n2 ≤ 4096)
    {w1 w2 : ℕ} (hc1 : Chunk24 chunkLen f c w1) (hc2 : Chunk24 chunkLen f (c + 1) w2) :
    let b1 := Mac47.StreamProfile.splitRange24 blockBins startBlk n1 w1
    let b2 := Mac47.StreamProfile.splitRange24 blockBins 0 n2 w2
    Mac47.StreamProfile.Stream24.Valid f ⟨blockBins, chunkLen * c + startBlk * blockBins, b1 ++ b2⟩ ∧
    (b1 ++ b2).length = n1 + n2 := by
  intro b1 b2
  have hs1 := stream24_valid_of_splitRange (f := f) (baseIdx := chunkLen * c) (startBlk := startBlk) hchunk hbb (by omega) hn1 hc1.2
  have hs2 := stream24_valid_of_splitRange (f := f) (baseIdx := chunkLen * (c + 1)) (startBlk := 0) hchunk hbb (by omega) hn2 hc2.2
  rw [← hc1.1] at hs1; rw [← hc2.1] at hs2
  dsimp only at hs1 hs2
  have hbase2 : chunkLen * (c + 1) = chunkLen * c + startBlk * blockBins + n1 * blockBins := by
    have h1 : chunkLen = startBlk * blockBins + n1 * blockBins := by
      rw [hchunk, ← h1eq, Nat.add_mul]
    rw [Nat.mul_succ]; omega
  refine ⟨stream24_valid_append hbb
    ⟨hs1.1, fun k hk => by rw [hs1.2 k hk]; apply word_congr; intro r _; congr 1; ring⟩
    ⟨hs2.1, fun k hk => by rw [hs2.2 k hk]; apply word_congr; intro r _; congr 1; rw [hbase2]; ring⟩
    (fun i hlo hhi => by
      by_cases hlt : i < chunkLen * (c + 1)
      · have := hc1.2 (i - chunkLen * c) (by rw [Nat.mul_succ] at hlt; omega)
        rwa [show chunkLen * c + (i - chunkLen * c) = i by omega] at this
      · have hlt2 : i - chunkLen * (c + 1) < chunkLen := by
          have : n2 * blockBins ≤ nBlks * blockBins := Nat.mul_le_mul_right blockBins h2le
          rw [← hchunk] at this
          rw [Nat.add_mul, ← Nat.add_assoc, ← hbase2] at hhi; omega
        have := hc2.2 (i - chunkLen * (c + 1)) hlt2
        rwa [show chunkLen * (c + 1) + (i - chunkLen * (c + 1)) = i by omega] at this),
    by rw [List.length_append, show b1.length = n1 from hs1.1, show b2.length = n2 from hs2.1]⟩

theorem stream24_valid_of_3 {f : ℕ → ℕ} {chunkLen nBlks c blockBins startBlk n1 n3 : ℕ}
    (hchunk : chunkLen = nBlks * blockBins) (hbb : 0 < blockBins)
    (h1eq : startBlk + n1 = nBlks) (h3le : n3 ≤ nBlks)
    (hn1 : n1 ≤ 4096) (hnB : nBlks ≤ 4096) (hn3 : n3 ≤ 4096)
    {w1 w2 w3 : ℕ}
    (hc1 : Chunk24 chunkLen f c w1) (hc2 : Chunk24 chunkLen f (c + 1) w2) (hc3 : Chunk24 chunkLen f (c + 2) w3) :
    let b1 := Mac47.StreamProfile.splitRange24 blockBins startBlk n1 w1
    let b2 := Mac47.StreamProfile.splitRange24 blockBins 0 nBlks w2
    let b3 := Mac47.StreamProfile.splitRange24 blockBins 0 n3 w3
    Mac47.StreamProfile.Stream24.Valid f ⟨blockBins, chunkLen * c + startBlk * blockBins, b1 ++ (b2 ++ b3)⟩ ∧
    (b1 ++ (b2 ++ b3)).length = n1 + nBlks + n3 := by
  intro b1 b2 b3
  have hs1 := stream24_valid_of_splitRange (f := f) (baseIdx := chunkLen * c) (startBlk := startBlk) hchunk hbb (by omega) hn1 hc1.2
  have hs2 := stream24_valid_of_2 hchunk hbb (by omega : 0 + nBlks = nBlks) h3le hnB hn3 hc2 hc3
  rw [← hc1.1] at hs1
  dsimp only at hs1 hs2
  have hbase2 : chunkLen * (c + 1) = chunkLen * c + startBlk * blockBins + n1 * blockBins := by
    have h1 : chunkLen = startBlk * blockBins + n1 * blockBins := by
      rw [hchunk, ← h1eq, Nat.add_mul]
    rw [Nat.mul_succ]; omega
  have h2list : (b2 ++ b3).length = nBlks + n3 := hs2.2
  refine ⟨stream24_valid_append hbb
    ⟨hs1.1, fun k hk => by rw [hs1.2 k hk]; apply word_congr; intro r _; congr 1; ring⟩
    ⟨h2list, fun k hk => by
      have hv := hs2.1.2.2 k (by rw [h2list]; exact hk)
      dsimp only at hv
      rw [hv]; apply word_congr; intro r _; congr 1; rw [hbase2]; ring⟩
    (fun i hlo hhi => by
      by_cases hlt : i < chunkLen * (c + 1)
      · have := hc1.2 (i - chunkLen * c) (by rw [Nat.mul_succ] at hlt; omega)
        rwa [show chunkLen * c + (i - chunkLen * c) = i by omega] at this
      · apply hs2.1.2.1 i (by dsimp only; omega)
        dsimp only; rw [h2list]
        have heq : chunkLen * c + startBlk * blockBins + (n1 + (nBlks + n3)) * blockBins =
            chunkLen * (c + 1) + 0 * blockBins + (nBlks + n3) * blockBins := by rw [hbase2]; ring
        omega),
    by rw [List.length_append, show b1.length = n1 from hs1.1, h2list]; omega⟩

theorem stream24_valid_of_4 {f : ℕ → ℕ} {chunkLen nBlks c blockBins startBlk n1 n4 : ℕ}
    (hchunk : chunkLen = nBlks * blockBins) (hbb : 0 < blockBins)
    (h1eq : startBlk + n1 = nBlks) (h4le : n4 ≤ nBlks)
    (hn1 : n1 ≤ 4096) (hnB : nBlks ≤ 4096) (hn4 : n4 ≤ 4096)
    {w1 w2 w3 w4 : ℕ}
    (hc1 : Chunk24 chunkLen f c w1) (hc2 : Chunk24 chunkLen f (c + 1) w2)
    (hc3 : Chunk24 chunkLen f (c + 2) w3) (hc4 : Chunk24 chunkLen f (c + 3) w4) :
    let b1 := Mac47.StreamProfile.splitRange24 blockBins startBlk n1 w1
    let b2 := Mac47.StreamProfile.splitRange24 blockBins 0 nBlks w2
    let b3 := Mac47.StreamProfile.splitRange24 blockBins 0 nBlks w3
    let b4 := Mac47.StreamProfile.splitRange24 blockBins 0 n4 w4
    Mac47.StreamProfile.Stream24.Valid f ⟨blockBins, chunkLen * c + startBlk * blockBins, (b1 ++ b2) ++ (b3 ++ b4)⟩ ∧
    ((b1 ++ b2) ++ (b3 ++ b4)).length = n1 + nBlks + nBlks + n4 := by
  intro b1 b2 b3 b4
  have hs12 := stream24_valid_of_2 hchunk hbb h1eq le_rfl hn1 hnB hc1 hc2
  have hs34 := stream24_valid_of_2 hchunk hbb (by omega : 0 + nBlks = nBlks) h4le hnB hn4 hc3 hc4
  dsimp only at hs12 hs34
  have hbase3 : chunkLen * (c + 2) = chunkLen * c + startBlk * blockBins + (n1 + nBlks) * blockBins := by
    have h2 : chunkLen * 2 = startBlk * blockBins + (n1 + nBlks) * blockBins := by
      rw [hchunk, ← h1eq]; ring
    linarith [show chunkLen * (c + 2) = chunkLen * c + chunkLen * 2 by ring]
  refine ⟨stream24_valid_append hbb
    ⟨hs12.2, fun k hk => by
      have hv := hs12.1.2.2 k (by rw [hs12.2]; exact hk)
      dsimp only at hv; exact hv⟩
    ⟨hs34.2, fun k hk => by
      have hv := hs34.1.2.2 k (by rw [hs34.2]; exact hk)
      dsimp only at hv; rw [hv]; apply word_congr; intro r _; congr 1; rw [hbase3]; ring⟩
    (fun i hlo hhi => by
      by_cases hlt : i < chunkLen * (c + 2)
      · apply hs12.1.2.1 i (by dsimp only; exact hlo)
        dsimp only; rw [hs12.2]; omega
      · apply hs34.1.2.1 i (by dsimp only; omega)
        dsimp only; rw [hs34.2]
        have heq : chunkLen * c + startBlk * blockBins + (n1 + nBlks + (nBlks + n4)) * blockBins =
            chunkLen * (c + 2) + 0 * blockBins + (nBlks + n4) * blockBins := by rw [hbase3]; ring
        omega),
    by rw [List.length_append, show (b1 ++ b2).length = n1 + nBlks from hs12.2,
           show (b3 ++ b4).length = nBlks + n4 from hs34.2]; omega⟩

theorem pq_of_pref24 {pctx : Mac47.ProfileCtxMod.ProfileCtx} (hp : pctx.Valid)
    {L0 c w nPref : ℕ} {f : ℕ → ℕ} (hPref : nPref ≤ L0) (h536 : nPref ≤ 536870912)
    (hc : Chunk24 L0 f c w) {P Q : ℕ}
    (heq : (P, Q) = Mac47.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 nPref (truncLow24S nPref w)) :
    P = ∑ r ∈ range nPref, f (L0 * c + r) ∧ Q = ∑ r ∈ range nPref, r * f (L0 * c + r) := by
  have hlo : truncLow24S nPref w = word (2 ^ 24) nPref (fun r => f (L0 * c + r)) := by
    rw [hc.1]; unfold truncLow24S; rw [bindNat_eq]
    have hLsp : L0 = nPref + (L0 - nPref) := by omega
    have hw_eq : word (2 ^ 24) L0 (fun r => f (L0 * c + r)) =
        word (2 ^ 24) (nPref + (L0 - nPref)) (fun r => f (L0 * c + r)) :=
      congrArg (fun n => word (2 ^ 24) n (fun r => f (L0 * c + r))) hLsp
    rw [hw_eq]
    exact Mac47.ProfileCtxMod.word_sub_shr (w := 24) (l := nPref) (h := L0 - nPref)
      (fun r => f (L0 * c + r)) (fun i hi => hc.2 i (by omega))
  obtain ⟨hb48, hb48sq, _, _, _, hmask⟩ := hp
  rw [hlo, hb48sq, hb48, hmask] at heq
  rw [Mac47.PQProfile.pqTree24_spec exactPQ48_leaf h536 (fun r => f (L0 * c + r))
    (fun i hi => hc.2 i (by omega))] at heq
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

theorem pq_of_full24 {pctx : Mac47.ProfileCtxMod.ProfileCtx} (hp : pctx.Valid)
    {L0 w : ℕ} {f : ℕ → ℕ} (h536 : L0 ≤ 536870912)
    (hw : w = word (2 ^ 24) L0 f) (hf : ∀ r < L0, f r < 2 ^ 24) {P Q : ℕ}
    (heq : (P, Q) = Mac47.PQProfile.pqTree24 pctx.b48 pctx.b48sq pctx.mask24_48_4096 L0 w) :
    P = ∑ r ∈ range L0, f r ∧ Q = ∑ r ∈ range L0, r * f r := by
  obtain ⟨hb48, hb48sq, _, _, _, hmask⟩ := hp
  rw [hw, hb48sq, hb48, hmask] at heq
  rw [Mac47.PQProfile.pqTree24_spec exactPQ48_leaf h536 f hf] at heq
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

theorem pq_add_chunk {L0 m : ℕ} {f : ℕ → ℕ} {P0 Q0 Pc Qc : ℕ}
    (hprev : P0 = ∑ i ∈ range (m * L0), f i ∧ Q0 = ∑ i ∈ range (m * L0), i * f i)
    (hc : Pc = ∑ r ∈ range L0, f (L0 * m + r) ∧ Qc = ∑ r ∈ range L0, r * f (L0 * m + r)) :
    P0 + Pc = ∑ i ∈ range ((m + 1) * L0), f i ∧
    Q0 + (Qc + (m * L0) * Pc) = ∑ i ∈ range ((m + 1) * L0), i * f i := by
  have hsc := Mac47.Stage2.pq_shift_combine f (m * L0) L0
  rw [show m * L0 + L0 = (m + 1) * L0 by ring] at hsc
  have hmc : L0 * m = m * L0 := Nat.mul_comm L0 m
  rw [hmc] at hc
  exact ⟨by rw [hprev.1, hc.1, hsc.1], by rw [hprev.2, hc.1, hc.2, hsc.2]; ring⟩

theorem pq_add_pref {L0 m nPref : ℕ} {f : ℕ → ℕ} {P0 Q0 Pp Qp : ℕ}
    (hprev : P0 = ∑ i ∈ range (m * L0), f i ∧ Q0 = ∑ i ∈ range (m * L0), i * f i)
    (hp : Pp = ∑ r ∈ range nPref, f (L0 * m + r) ∧ Qp = ∑ r ∈ range nPref, r * f (L0 * m + r)) :
    P0 + Pp = ∑ i ∈ range (m * L0 + nPref), f i ∧
    Q0 + (Qp + (m * L0) * Pp) = ∑ i ∈ range (m * L0 + nPref), i * f i := by
  have hsc := Mac47.Stage2.pq_shift_combine f (m * L0) nPref
  have hmc : L0 * m = m * L0 := Nat.mul_comm L0 m
  rw [hmc] at hp
  exact ⟨by rw [hprev.1, hp.1, hsc.1], by rw [hprev.2, hp.1, hp.2, hsc.2]; ring⟩

theorem pq_zero (L0 : ℕ) (f : ℕ → ℕ) :
    0 = ∑ i ∈ range (0 * L0), f i ∧ 0 = ∑ i ∈ range (0 * L0), i * f i := by
  simp

theorem pq_coarse_scale4 {n Q : ℕ} {g : ℕ → ℕ} (hQ : Q = ∑ i ∈ range n, i * g i) :
    4 * Q = ∑ i ∈ range n, (4 * i) * g i := by
  rw [hQ, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

def mergeBand (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 + b.1, max a.2 b.2)

def coarsen2 : List (ℕ × ℕ) → List (ℕ × ℕ)
  | a :: b :: xs => mergeBand a b :: coarsen2 xs
  | [a] => [a]
  | [] => []

def coarsen8 (ps : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  coarsen2 (coarsen2 (coarsen2 ps))

theorem coarsen2_length : ∀ ps : List (ℕ × ℕ), (coarsen2 ps).length = (ps.length + 1) / 2
  | [] => by simp [coarsen2]
  | [_] => by simp [coarsen2]
  | _ :: _ :: xs => by
      simp only [coarsen2, List.length_cons, coarsen2_length xs]
      omega

theorem coarsen2_getD : ∀ (ps : List (ℕ × ℕ)) (q : ℕ),
    (coarsen2 ps).getD q (0, 0) = mergeBand (ps.getD (2 * q) (0, 0)) (ps.getD (2 * q + 1) (0, 0))
  | [], _ => by simp [coarsen2, mergeBand]
  | [a], 0 => by simp [coarsen2, mergeBand]
  | [a], q + 1 => by
      have h0 : ([a] : List (ℕ × ℕ)).getD (q + 1) (0, 0) = (0, 0) := by
        simp [List.getD_eq_getElem?_getD]
      have h1 : ([a] : List (ℕ × ℕ)).getD (2 * (q + 1)) (0, 0) = (0, 0) := by
        simp [List.getD_eq_getElem?_getD]
      have h2 : ([a] : List (ℕ × ℕ)).getD (2 * (q + 1) + 1) (0, 0) = (0, 0) := by
        simp [List.getD_eq_getElem?_getD]
      simp only [coarsen2, h0, h1, h2, mergeBand, Nat.add_zero, max_self]
  | a :: b :: _, 0 => by simp [coarsen2, mergeBand]
  | a :: b :: xs, q + 1 => by
      have ih := coarsen2_getD xs q
      have h1 : (a :: b :: xs).getD (2 * (q + 1)) (0, 0) = xs.getD (2 * q) (0, 0) := by
        rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, List.getD_cons_succ, List.getD_cons_succ]
      have h2 : (a :: b :: xs).getD (2 * (q + 1) + 1) (0, 0) = xs.getD (2 * q + 1) (0, 0) := by
        rw [show 2 * (q + 1) + 1 = (2 * q + 2) + 1 by omega, List.getD_cons_succ,
            show 2 * q + 2 = (2 * q + 1) + 1 by omega, List.getD_cons_succ]
      simp only [coarsen2, List.getD_cons_succ, h1, h2]
      exact ih

def ListProfileValid (W : ℕ) (f : ℕ → ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  (∀ i, ps.length * W ≤ i → f i = 0) ∧
  (∀ p < ps.length, ∑ r ∈ range W, f (p * W + r) ≤ (ps.getD p (0, 0)).1) ∧
  (∀ p < ps.length, ∀ r < W, f (p * W + r) ≤ (ps.getD p (0, 0)).2)

theorem listProfileValid_coarsen2 {W : ℕ} {f : ℕ → ℕ} {ps : List (ℕ × ℕ)}
    (h : ListProfileValid W f ps) :
    ListProfileValid (2 * W) f (coarsen2 ps) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [coarsen2_length] at hi
    have hle : ps.length ≤ 2 * ((ps.length + 1) / 2) := by omega
    have hmul : ps.length * W ≤ (ps.length + 1) / 2 * (2 * W) := by
      have := Nat.mul_le_mul_right W hle
      linarith
    exact h.1 i (le_trans hmul hi)
  · intro q hq
    rw [coarsen2_length] at hq
    rw [coarsen2_getD]
    dsimp only [mergeBand]
    have hsplit : ∑ r ∈ range (2 * W), f (q * (2 * W) + r) =
        (∑ r ∈ range W, f ((2 * q) * W + r)) + (∑ r ∈ range W, f ((2 * q + 1) * W + r)) := by
      rw [show 2 * W = W + W by omega, Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl; intro r _; congr 1; ring
      · apply Finset.sum_congr rfl; intro r _; congr 1; ring
    rw [hsplit]
    have hs1 : ∑ r ∈ range W, f ((2 * q) * W + r) ≤ (ps.getD (2 * q) (0, 0)).1 :=
      h.2.1 (2 * q) (by omega)
    have hs2 : ∑ r ∈ range W, f ((2 * q + 1) * W + r) ≤ (ps.getD (2 * q + 1) (0, 0)).1 := by
      by_cases hlt : 2 * q + 1 < ps.length
      · exact h.2.1 (2 * q + 1) hlt
      · have hz : ∑ r ∈ range W, f ((2 * q + 1) * W + r) = 0 := by
          apply Finset.sum_eq_zero; intro r _
          exact h.1 _ (le_trans (Nat.mul_le_mul_right W (by omega : ps.length ≤ 2 * q + 1)) (Nat.le_add_right _ _))
        rw [hz]; exact Nat.zero_le _
    exact Nat.add_le_add hs1 hs2
  · intro q hq r hr
    rw [coarsen2_length] at hq
    rw [coarsen2_getD]
    dsimp only [mergeBand]
    by_cases hrW : r < W
    · have heq : q * (2 * W) + r = (2 * q) * W + r := by ring
      rw [heq]
      exact le_trans (h.2.2 (2 * q) (by omega) r hrW) (le_max_left _ _)
    · have heq : q * (2 * W) + r = (2 * q + 1) * W + (r - W) := by
        have : r = W + (r - W) := by omega
        calc q * (2 * W) + r = q * (2 * W) + (W + (r - W)) := by rw [← this]
          _ = (2 * q + 1) * W + (r - W) := by ring
      rw [heq]
      by_cases hlt : 2 * q + 1 < ps.length
      · exact le_trans (h.2.2 (2 * q + 1) hlt (r - W) (by omega)) (le_max_right _ _)
      · have hz : f ((2 * q + 1) * W + (r - W)) = 0 :=
          h.1 _ (le_trans (Nat.mul_le_mul_right W (by omega : ps.length ≤ 2 * q + 1)) (Nat.le_add_right _ _))
        rw [hz]; exact Nat.zero_le _

theorem listProfileValid_coarsen8 {W : ℕ} {f : ℕ → ℕ} {ps : List (ℕ × ℕ)}
    (h : ListProfileValid W f ps) :
    ListProfileValid (8 * W) f (coarsen8 ps) := by
  have h1 := listProfileValid_coarsen2 h
  have h2 := listProfileValid_coarsen2 h1
  have h3 := listProfileValid_coarsen2 h2
  have hW : 2 * (2 * (2 * W)) = 8 * W := by ring
  rw [hW] at h3
  exact h3

theorem conv_of_checkBands_coarsen8 (lim : ℕ) {f g : ℕ → ℕ} {nA nB nOut : ℕ}
    {psA psB : List (ℕ × ℕ)}
    (hA : profileListValid f nA psA) (hB : profileListValid g nB psB)
    (hA_cov : 8 * nOut ≤ nA ∨ ∀ i, nA * LP ≤ i → f i = 0)
    (hB_cov : 8 * nOut ≤ nB ∨ ∀ i, nB * LP ≤ i → g i = 0)
    (hchk : Mac47.StreamProfile.checkBands lim nOut (coarsen8 psA) (coarsen8 psB) = true) :
    ∀ k < nOut * (8 * LP), Mac47.Const.conv f g k < lim := by
  let fT : ℕ → ℕ := fun i => if i < nA * LP then f i else 0
  let gT : ℕ → ℕ := fun j => if j < nB * LP then g j else 0
  have hLP_A : ListProfileValid LP fT psA := by
    refine ⟨fun i hi => ?_, fun p hp => ?_, fun p hp r hr => ?_⟩
    · rw [hA.1] at hi; simp [fT, show ¬ i < nA * LP by omega]
    · rw [hA.1] at hp; rw [(hA.2 p hp).1]
      apply Finset.sum_le_sum; intro r hr
      have hlt : p * LP + r < nA * LP := by
        have hr' := Finset.mem_range.mp hr
        have : (p + 1) * LP ≤ nA * LP := Nat.mul_le_mul_right LP (by omega)
        rw [Nat.succ_mul] at this; omega
      simp [fT, hlt]
    · rw [hA.1] at hp
      have hlt : p * LP + r < nA * LP := by
        have : (p + 1) * LP ≤ nA * LP := Nat.mul_le_mul_right LP (by omega)
        rw [Nat.succ_mul] at this; omega
      simp only [fT, hlt, ↓reduceIte]; exact (hA.2 p hp).2 r hr
  have hLP_B : ListProfileValid LP gT psB := by
    refine ⟨fun i hi => ?_, fun p hp => ?_, fun p hp r hr => ?_⟩
    · rw [hB.1] at hi; simp [gT, show ¬ i < nB * LP by omega]
    · rw [hB.1] at hp; rw [(hB.2 p hp).1]
      apply Finset.sum_le_sum; intro r hr
      have hlt : p * LP + r < nB * LP := by
        have hr' := Finset.mem_range.mp hr
        have : (p + 1) * LP ≤ nB * LP := Nat.mul_le_mul_right LP (by omega)
        rw [Nat.succ_mul] at this; omega
      simp [gT, hlt]
    · rw [hB.1] at hp
      have hlt : p * LP + r < nB * LP := by
        have : (p + 1) * LP ≤ nB * LP := Nat.mul_le_mul_right LP (by omega)
        rw [Nat.succ_mul] at this; omega
      simp only [gT, hlt, ↓reduceIte]; exact (hB.2 p hp).2 r hr
  have hA8 := listProfileValid_coarsen8 hLP_A
  have hB8 := listProfileValid_coarsen8 hLP_B
  let pf : Mac47.Profile24.Profile (8 * LP) fT :=
    { len := (coarsen8 psA).length
      sums := fun p => ((coarsen8 psA).getD p (0, 0)).1
      maxs := fun p => ((coarsen8 psA).getD p (0, 0)).2
      zero_above := hA8.1
      sum_ok := hA8.2.1
      max_ok := hA8.2.2 }
  let pg : Mac47.Profile24.Profile (8 * LP) gT :=
    { len := (coarsen8 psB).length
      sums := fun p => ((coarsen8 psB).getD p (0, 0)).1
      maxs := fun p => ((coarsen8 psB).getD p (0, 0)).2
      zero_above := hB8.1
      sum_ok := hB8.2.1
      max_ok := hB8.2.2 }
  have hbd := Mac47.StreamProfile.checkBands_sound hchk
  intro k hk
  have hk8LP : k / (8 * LP) < nOut := (Nat.div_lt_iff_lt_mul (by decide : 0 < 8 * LP)).mpr hk
  have hconv_eq : Mac47.Const.conv f g k = Mac47.Const.conv fT gT k := by
    unfold Mac47.Const.conv; apply Finset.sum_congr rfl; intro v hv
    have hvk := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
    have hf_eq : f v.1 = fT v.1 := by
      dsimp only [fT]
      rcases hA_cov with hle | hz
      · have hv_lt : v.1 < 8 * nOut * LP := by
          have : nOut * (8 * LP) = 8 * nOut * LP := by ring
          omega
        simp [lt_of_lt_of_le hv_lt (Nat.mul_le_mul_right LP hle)]
      · by_cases hlt : v.1 < nA * LP
        · simp [hlt]
        · simp [hlt, hz v.1 (by omega)]
    have hg_eq : g v.2 = gT v.2 := by
      dsimp only [gT]
      rcases hB_cov with hle | hz
      · have hv_lt : v.2 < 8 * nOut * LP := by
          have : nOut * (8 * LP) = 8 * nOut * LP := by ring
          omega
        simp [lt_of_lt_of_le hv_lt (Nat.mul_le_mul_right LP hle)]
      · by_cases hlt : v.2 < nB * LP
        · simp [hlt]
        · simp [hlt, hz v.2 (by omega)]
    rw [hf_eq, hg_eq]
  rw [hconv_eq]
  exact lt_of_le_of_lt (Mac47.Profile24.Profile.convolution_le (by decide) pf pg k) (hbd (k / (8 * LP)) hk8LP)

theorem pair_sub_bound_coarsen8 {L0 nPer c1 c2 : ℕ} {f g : ℕ → ℕ} {psA psB : List (ℕ × ℕ)}
    (hL0 : L0 = nPer * LP)
    (hA : chunkProfileValid L0 nPer f c1 psA)
    (hB : chunkProfileValid L0 nPer g c2 psB)
    (hchk : Mac47.StreamProfile.checkBands (2 ^ 24) ((2 * nPer + 7) / 8) (coarsen8 psA) (coarsen8 psB) = true) :
    ∀ k < 2 * L0, hsub f g L0 c1 c2 k < 2 ^ 24 := by
  let f' : ℕ → ℕ := fun i => if i < L0 then f (L0 * c1 + i) else 0
  let g' : ℕ → ℕ := fun j => if j < L0 then g (L0 * c2 + j) else 0
  have hpA : profileListValid f' nPer psA := by
    refine ⟨hA.1, fun p hp => ⟨?_, fun r hr => ?_⟩⟩
    · rw [(hA.2 p hp).1]; apply Finset.sum_congr rfl; intro r hr
      have hr' := Finset.mem_range.mp hr
      have hlt : p * LP + r < L0 := by
        rw [hL0]; have : (p + 1) * LP ≤ nPer * LP := Nat.mul_le_mul_right LP (by omega)
        rw [Nat.succ_mul] at this; omega
      simp [f', hlt, Nat.add_assoc]
    · have hlt : p * LP + r < L0 := by
        rw [hL0]; have : (p + 1) * LP ≤ nPer * LP := Nat.mul_le_mul_right LP (by omega)
        rw [Nat.succ_mul] at this; omega
      simp only [f', hlt, ↓reduceIte, ← Nat.add_assoc]; exact (hA.2 p hp).2 r hr
  have hpB : profileListValid g' nPer psB := by
    refine ⟨hB.1, fun p hp => ⟨?_, fun r hr => ?_⟩⟩
    · rw [(hB.2 p hp).1]; apply Finset.sum_congr rfl; intro r hr
      have hr' := Finset.mem_range.mp hr
      have hlt : p * LP + r < L0 := by
        rw [hL0]; have : (p + 1) * LP ≤ nPer * LP := Nat.mul_le_mul_right LP (by omega)
        rw [Nat.succ_mul] at this; omega
      simp [g', hlt, Nat.add_assoc]
    · have hlt : p * LP + r < L0 := by
        rw [hL0]; have : (p + 1) * LP ≤ nPer * LP := Nat.mul_le_mul_right LP (by omega)
        rw [Nat.succ_mul] at this; omega
      simp only [g', hlt, ↓reduceIte, ← Nat.add_assoc]; exact (hB.2 p hp).2 r hr
  have hconv := conv_of_checkBands_coarsen8 (2 ^ 24) hpA hpB
    (Or.inr (fun i hi => by simp [f', show ¬ i < L0 by rw [hL0]; omega]))
    (Or.inr (fun j hj => by simp [g', show ¬ j < L0 by rw [hL0]; omega]))
    hchk
  intro k hk
  have hle : 2 * nPer ≤ ((2 * nPer + 7) / 8) * 8 := by omega
  have hlt : k < ((2 * nPer + 7) / 8) * (8 * LP) := by
    have hmul := Nat.mul_le_mul_right LP hle
    have : ((2 * nPer + 7) / 8) * 8 * LP = ((2 * nPer + 7) / 8) * (8 * LP) := by ring
    have : 2 * L0 = 2 * nPer * LP := by rw [hL0]; ring
    omega
  exact hconv k hlt

end Mac47.Pipeline
end

-- ==================== Exec2 ====================

noncomputable section
namespace Mac47.Exec2
open Mac47.Const Mac47.BaseSieve Mac47.Pipeline Mac47.Exec1 Mac47.FastProfile Finset

def seqVal2 {α β γ : Type} (a : α × β) (b : γ) : γ := match a with | (_, _) => b
def seqPLift {P : Prop} {γ : Type} (a : PLift P) (b : γ) : γ := match a with | PLift.up _ => b
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def cachedM24L : {v : ℕ // v = mkMask24_48 (L / 2)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def cachedM24Lc : {v : ℕ // v = mkMask24_48 (Lc / 2)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl

-- ---------- F1 profiles (11 chunks, PLift-verified) ----------

theorem dropSeq2 {α β γ : Type} {a : α × β} {b v : γ} (h : v = seqVal2 a b) : v = b := by cases a; exact h

noncomputable def p1_0_ps : List (ℕ × ℕ) := [(1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (1, 1), (1, 1), (0, 0), (0, 0), (0, 0), (1, 1), (1, 1), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (1, 1), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (1, 1), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (1, 1), (0, 0), (1, 1), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (1, 1), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (1, 1), (0, 0), (1, 1), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (1, 1), (1, 1), (0, 0), (1, 1), (0, 0), (1, 1), (1, 1), (0, 0), (0, 0), (1, 1), (0, 0), (1, 1), (0, 0), (1, 1), (0, 0), (1, 1), (1, 1), (0, 0), (1, 1), (1, 1), (1, 1), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (0, 0), (1, 1), (1, 1), (1, 1)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def p1_0_box : PLift (checkProfileTree cachedProfileCtx.val 158 baseData.h1_0 p1_0_ps = true) := ⟨by decide +kernel⟩
noncomputable def p1_1_ps : List (ℕ × ℕ) := [(1, 1), (0, 0), (0, 0), (0, 0), (1, 1), (1, 1), (0, 0), (0, 0), (2, 1), (1, 1), (0, 0), (1, 1), (0, 0), (1, 1), (1, 1), (0, 0), (1, 1), (1, 1), (1, 1), (0, 0), (1, 1), (1, 1), (1, 1), (0, 0), (0, 0), (2, 1), (0, 0), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (2, 1), (1, 1), (0, 0), (1, 1), (0, 0), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (0, 0), (2, 1), (0, 0), (0, 0), (1, 1), (1, 1), (0, 0), (1, 1), (1, 1), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 0), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 0), (2, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (1, 1), (0, 0), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 0), (3, 1), (1, 1), (2, 1), (2, 1), (0, 0), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 0), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 0), (3, 1), (2, 1), (2, 1), (2, 1), (0, 0), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 0), (2, 1), (2, 1), (1, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (5, 1), (2, 1), (1, 1), (3, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (6, 1)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def p1_1_box : PLift (checkProfileTree cachedProfileCtx.val 158 baseData.h1_1 p1_1_ps = true) := ⟨by decide +kernel⟩
noncomputable def p1_2_ps : List (ℕ × ℕ) := [(2, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (6, 1), (4, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (3, 1), (4, 1), (7, 1), (6, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 1), (4, 1), (2, 1), (5, 1), (6, 1), (5, 1), (3, 1), (6, 1), (5, 1), (4, 1), (4, 1), (6, 1), (7, 1), (6, 1), (6, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (5, 1), (7, 1), (6, 1), (5, 1), (6, 1), (7, 1), (5, 1), (6, 1), (8, 1), (7, 1), (6, 1), (4, 1), (6, 1), (9, 1), (6, 1), (6, 1), (6, 1), (8, 1), (6, 1), (9, 1), (4, 1), (8, 1), (9, 1), (9, 1), (7, 1), (7, 1), (8, 1), (6, 1), (8, 1), (6, 1), (11, 1), (9, 1), (9, 1), (6, 1), (11, 1), (9, 1), (9, 1), (11, 1), (8, 1), (7, 1), (12, 1), (7, 1), (10, 1), (11, 1), (13, 1), (6, 1), (8, 1), (12, 1), (9, 1), (11, 1), (8, 1), (13, 1), (12, 1), (11, 1), (9, 1), (10, 1), (9, 1), (12, 1), (8, 1), (15, 1), (12, 1), (13, 1), (10, 1), (12, 1), (12, 1), (12, 1), (14, 1), (12, 1), (12, 1), (13, 1), (12, 1), (14, 1), (13, 1), (14, 1), (14, 1), (14, 1), (11, 1), (17, 1), (16, 1), (16, 1), (14, 1), (15, 1), (15, 1), (16, 1), (14, 1), (15, 1), (18, 1), (17, 1), (14, 1), (17, 1), (16, 1), (14, 1), (19, 1), (18, 1), (16, 1)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def p1_2_box : PLift (checkProfileTree cachedProfileCtx.val 158 baseData.h1_2 p1_2_ps = true) := ⟨by decide +kernel⟩
noncomputable def p1_3_ps : List (ℕ × ℕ) := [(16, 1), (17, 1), (17, 1), (17, 1), (19, 1), (20, 1), (18, 1), (19, 1), (22, 1), (20, 1), (18, 1), (21, 1), (20, 1), (18, 1), (21, 1), (19, 1), (20, 1), (24, 1), (21, 1), (23, 1), (21, 1), (21, 1), (22, 1), (23, 1), (27, 1), (21, 1), (23, 1), (29, 1), (23, 1), (25, 1), (25, 1), (25, 1), (28, 1), (22, 1), (26, 1), (26, 1), (27, 1), (26, 1), (25, 1), (30, 1), (25, 1), (28, 1), (29, 1), (30, 1), (27, 1), (27, 1), (28, 1), (28, 1), (36, 1), (27, 1), (34, 1), (32, 1), (31, 1), (32, 1), (33, 1), (31, 1), (35, 1), (35, 1), (34, 1), (33, 1), (36, 1), (35, 1), (36, 1), (39, 1), (36, 1), (37, 1), (37, 1), (40, 1), (35, 1), (37, 1), (40, 1), (36, 1), (42, 1), (41, 1), (43, 1), (42, 1), (40, 1), (46, 1), (40, 1), (41, 1), (47, 1), (41, 1), (45, 1), (47, 1), (46, 1), (44, 1), (46, 1), (49, 1), (44, 1), (48, 1), (53, 1), (46, 1), (52, 1), (52, 1), (51, 1), (50, 1), (55, 1), (55, 1), (56, 1), (56, 1), (53, 1), (53, 1), (55, 1), (59, 1), (59, 1), (58, 1), (60, 1), (59, 1), (57, 1), (62, 1), (63, 1), (61, 1), (64, 1), (60, 1), (65, 1), (65, 1), (70, 1), (69, 1), (71, 1), (61, 1), (73, 1), (69, 1), (72, 1), (69, 1), (66, 1), (77, 1), (73, 1), (74, 1), (75, 1), (74, 1), (80, 1), (79, 1), (81, 1), (81, 1), (79, 1), (85, 1), (79, 1), (83, 1), (86, 1), (82, 1), (89, 1), (86, 1), (89, 1), (92, 1), (94, 1), (92, 1), (93, 1), (95, 1), (94, 1), (96, 1), (94, 1), (93, 1), (104, 1), (103, 1), (94, 1), (107, 1), (103, 1), (105, 1)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def p1_3_box : PLift (checkProfileTree cachedProfileCtx.val 158 baseData.h1_3 p1_3_ps = true) := ⟨by decide +kernel⟩
noncomputable def p1_4_ps : List (ℕ × ℕ) := [(107, 1), (105, 1), (110, 1), (105, 1), (110, 1), (114, 1), (115, 1), (117, 1), (113, 1), (118, 1), (122, 1), (119, 1), (120, 1), (124, 1), (124, 1), (126, 1), (127, 1), (126, 1), (129, 1), (133, 1), (133, 1), (132, 1), (136, 1), (139, 1), (140, 1), (141, 1), (141, 1), (146, 1), (147, 1), (148, 1), (152, 1), (150, 1), (152, 1), (151, 1), (156, 1), (155, 1), (159, 1), (162, 1), (157, 1), (166, 1), (168, 1), (166, 1), (171, 1), (176, 1), (172, 1), (175, 1), (177, 1), (180, 1), (180, 1), (182, 1), (194, 1), (185, 1), (192, 1), (191, 1), (199, 1), (194, 1), (202, 1), (199, 1), (205, 1), (200, 1), (209, 1), (210, 1), (213, 1), (214, 1), (220, 1), (227, 1), (221, 1), (226, 1), (222, 1), (230, 1), (237, 1), (235, 1), (240, 1), (242, 1), (243, 1), (246, 1), (249, 1), (246, 1), (263, 1), (255, 1), (259, 1), (260, 1), (271, 1), (270, 1), (270, 1), (278, 1), (277, 1), (282, 1), (282, 1), (286, 1), (296, 1), (293, 1), (301, 1), (305, 1), (305, 1), (309, 1), (315, 1), (313, 1), (315, 1), (324, 1), (333, 1), (329, 1), (333, 1), (337, 1), (339, 1), (347, 1), (348, 1), (358, 1), (357, 1), (369, 1), (354, 1), (363, 1), (379, 1), (382, 1), (381, 1), (390, 1), (389, 1), (392, 1), (403, 1), (403, 1), (406, 1), (421, 1), (415, 1), (423, 1), (425, 1), (439, 1), (435, 1), (442, 1), (445, 1), (456, 1), (457, 1), (460, 1), (462, 1), (481, 1), (484, 1), (482, 1), (496, 1), (493, 1), (501, 1), (506, 1), (514, 1), (516, 1), (532, 1), (524, 1), (532, 1), (552, 1), (547, 1), (552, 1), (564, 1), (563, 1), (580, 1), (574, 1), (587, 1), (590, 1), (606, 1), (607, 1), (614, 1), (621, 1)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def p1_4_box : PLift (checkProfileTree cachedProfileCtx.val 158 baseData.h1_4 p1_4_ps = true) := ⟨by decide +kernel⟩
noncomputable def p1_5_ps : List (ℕ × ℕ) := [(627, 1), (633, 1), (648, 1), (648, 1), (655, 1), (663, 1), (677, 1), (681, 1), (683, 1), (689, 1), (703, 1), (713, 1), (717, 1), (733, 1), (730, 1), (745, 1), (756, 1), (760, 1), (771, 1), (776, 1), (793, 1), (793, 1), (805, 1), (814, 1), (826, 1), (833, 1), (848, 1), (843, 1), (866, 1), (872, 1), (883, 1), (884, 1), (910, 1), (907, 1), (920, 1), (936, 1), (941, 1), (961, 1), (956, 1), (971, 1), (990, 1), (996, 1), (1008, 1), (1023, 1), (1032, 1), (1041, 1), (1054, 1), (1068, 1), (1080, 1), (1094, 1), (1108, 1), (1119, 1), (1129, 1), (1149, 1), (1151, 1), (1165, 1), (1181, 1), (1201, 1), (1206, 1), (1223, 1), (1234, 1), (1253, 1), (1266, 1), (1283, 1), (1290, 1), (1308, 1), (1326, 1), (1331, 1), (1354, 1), (1378, 1), (1384, 1), (1403, 1), (1416, 1), (1433, 1), (1448, 1), (1467, 1), (1478, 1), (1503, 1), (1507, 1), (1534, 1), (1541, 1), (1570, 1), (1591, 1), (1600, 1), (1624, 1), (1638, 1), (1663, 1), (1672, 1), (1698, 1), (1719, 1), (1736, 1), (1757, 1), (1768, 1), (1802, 1), (1813, 1), (1843, 1), (1861, 1), (1875, 1), (1901, 1), (1920, 1), (1934, 1), (1971, 1), (1987, 1), (2007, 1), (2038, 1), (2060, 1), (2081, 1), (2099, 1), (2123, 1), (2145, 1), (2187, 1), (2209, 1), (2220, 1), (2246, 1), (2279, 1), (2299, 1), (2328, 1), (2356, 1), (2387, 1), (2402, 1), (2437, 1), (2457, 1), (2499, 1), (2515, 1), (2550, 1), (2580, 1), (2611, 1), (2632, 1), (2668, 1), (2695, 1), (2728, 1), (2770, 1), (2784, 1), (2814, 1), (2856, 1), (2883, 1), (2923, 1), (2950, 1), (2998, 1), (3012, 1), (3053, 1), (3100, 1), (3118, 1), (3155, 1), (3204, 1), (3215, 1), (3283, 1), (3298, 1), (3342, 1), (3380, 1), (3420, 1), (3459, 1), (3504, 1), (3537, 1), (3572, 1), (3624, 1), (3652, 1), (3704, 1)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def p1_5_box : PLift (checkProfileTree cachedProfileCtx.val 158 baseData.h1_5 p1_5_ps = true) := ⟨by decide +kernel⟩
noncomputable def p1_6_ps : List (ℕ × ℕ) := [(3747, 1), (3775, 1), (3832, 1), (3876, 1), (3908, 1), (3968, 1), (4010, 1), (4056, 1), (4092, 1), (4151, 1), (4180, 1), (4238, 1), (4282, 1), (4342, 1), (4383, 1), (4439, 1), (4484, 1), (4538, 1), (4588, 1), (4636, 1), (4697, 1), (4753, 1), (4802, 1), (4856, 1), (4906, 1), (4962, 1), (5025, 1), (5074, 1), (5143, 1), (5196, 1), (5252, 1), (5314, 1), (5371, 1), (5434, 1), (5504, 1), (5555, 1), (5617, 1), (5691, 1), (5752, 1), (5820, 1), (5872, 1), (5959, 1), (6018, 1), (6093, 1), (6151, 1), (6226, 1), (6295, 1), (6360, 1), (6449, 1), (6517, 1), (6582, 1), (6672, 1), (6732, 1), (6809, 1), (6896, 1), (6972, 1), (7045, 1), (7125, 1), (7220, 1), (7290, 1), (7364, 1), (7465, 1), (7548, 1), (7640, 1), (7718, 1), (7785, 1), (7905, 1), (7970, 1), (8078, 1), (8168, 1), (8253, 1), (8349, 1), (8456, 1), (8550, 1), (8636, 1), (8724, 1), (8848, 1), (8933, 1), (9050, 1), (9138, 1), (9239, 1), (9360, 1), (9449, 1), (9558, 1), (9676, 1), (9790, 1), (9898, 1), (10004, 1), (10134, 1), (10220, 1), (10352, 1), (10469, 1), (10595, 1), (10717, 1), (10827, 1), (10948, 1), (11082, 1), (11200, 1), (11339, 1), (11460, 1), (11593, 1), (11723, 1), (11858, 1), (11989, 1), (12123, 1), (12265, 1), (12398, 1), (12541, 1), (12701, 1), (12830, 1), (12982, 1), (13111, 1), (13276, 1), (13424, 1), (13597, 1), (13727, 1), (13883, 1), (14048, 1), (14198, 1), (14371, 1), (14524, 1), (14697, 1), (14863, 1), (15029, 1), (15204, 1), (15380, 1), (15543, 1), (15723, 1), (15906, 1), (16090, 1), (16264, 1), (16456, 1), (16648, 1), (16825, 1), (17019, 1), (17215, 1), (17411, 1), (17608, 1), (17803, 1), (18013, 1), (18203, 1), (18437, 1), (18618, 1), (18837, 1), (19073, 1), (19268, 1), (19486, 1), (19719, 1), (19933, 1), (20173, 1), (20396, 1), (20622, 1), (20857, 1), (21089, 1), (21345, 1), (21574, 1), (21832, 1), (22075, 1)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def p1_6_box : PLift (checkProfileTree cachedProfileCtx.val 158 baseData.h1_6 p1_6_ps = true) := ⟨by decide +kernel⟩
noncomputable def p1_7_ps : List (ℕ × ℕ) := [(22321, 1), (22578, 1), (22829, 1), (23101, 1), (23351, 1), (23617, 1), (23885, 1), (24158, 1), (24437, 1), (24707, 1), (24998, 1), (25291, 1), (25548, 1), (25872, 1), (26143, 1), (26446, 1), (26736, 1), (27050, 1), (27373, 1), (27668, 1), (27985, 1), (28294, 1), (28621, 1), (28951, 1), (29281, 1), (29607, 1), (29951, 1), (30288, 1), (30631, 1), (30971, 1), (31342, 1), (31683, 1), (32050, 1), (32404, 1), (32778, 1), (33148, 1), (33537, 1), (33896, 1), (34304, 1), (34684, 1), (35080, 1), (35477, 1), (35875, 1), (36297, 2), (36704, 2), (37111, 2), (37545, 2), (37966, 2), (38392, 2), (38838, 2), (39268, 2), (39724, 2), (40169, 2), (40636, 2), (41081, 2), (41562, 2), (42039, 2), (42495, 2), (42999, 2), (43475, 2), (43968, 2), (44485, 2), (44978, 2), (45482, 2), (46017, 2), (46527, 2), (47055, 2), (47602, 2), (48126, 2), (48674, 2), (49245, 2), (49797, 2), (50360, 2), (50924, 2), (51509, 2), (52090, 2), (52679, 2), (53289, 2), (53892, 2), (54504, 2), (55128, 2), (55745, 2), (56392, 2), (57027, 2), (57670, 2), (58323, 2), (58978, 2), (59670, 2), (60329, 2), (61026, 2), (61725, 2), (62424, 2), (63122, 2), (63838, 2), (64576, 2), (65316, 2), (66031, 2), (66809, 2), (67553, 2), (68313, 2), (69097, 2), (69891, 2), (70675, 2), (71494, 2), (72297, 2), (73115, 2), (73946, 2), (74780, 2), (75635, 2), (76507, 2), (77355, 2), (78243, 2), (79139, 2), (80022, 2), (80943, 2), (81877, 2), (82789, 2), (83739, 2), (84678, 2), (85646, 2), (86625, 2), (87607, 2), (88599, 2), (89595, 2), (90638, 2), (91652, 2), (92682, 2), (93766, 2), (94804, 2), (95888, 2), (96997, 2), (98079, 2), (99203, 2), (100324, 2), (101464, 2), (102617, 2), (103796, 2), (104971, 2), (106162, 2), (107360, 2), (108578, 3), (109811, 3), (111066, 3), (112328, 3), (113620, 3), (114877, 3), (116205, 3), (117506, 3), (118868, 3), (120201, 3), (121577, 3), (122953, 3), (124349, 3), (125770, 3), (127184, 3), (128634, 3), (130105, 3), (131575, 3)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def p1_7_box : PLift (checkProfileTree cachedProfileCtx.val 158 baseData.h1_7 p1_7_ps = true) := ⟨by decide +kernel⟩
noncomputable def p1_8_ps : List (ℕ × ℕ) := [(133085, 3), (134591, 3), (136111, 3), (137660, 3), (139227, 3), (140802, 3), (142425, 3), (144014, 3), (145664, 4), (147318, 4), (148996, 4), (150680, 4), (152390, 4), (154132, 4), (155884, 4), (157663, 4), (159433, 4), (161272, 4), (163092, 4), (164936, 4), (166815, 4), (168716, 4), (170638, 4), (172548, 4), (174527, 4), (176505, 4), (178529, 4), (180540, 4), (182604, 4), (184672, 4), (186769, 4), (188886, 4), (191044, 4), (193202, 4), (195409, 4), (197634, 4), (199858, 4), (202144, 4), (204445, 4), (206765, 4), (209119, 4), (211480, 4), (213898, 4), (216316, 4), (218790, 5), (221260, 5), (223774, 5), (226342, 5), (228898, 5), (231496, 5), (234127, 5), (236784, 5), (239484, 5), (242208, 5), (244965, 5), (247723, 5), (250554, 5), (253406, 5), (256268, 5), (259204, 5), (262125, 5), (265110, 5), (268135, 5), (271164, 5), (274256, 5), (277389, 5), (280519, 5), (283712, 5), (286925, 5), (290196, 6), (293487, 6), (296835, 6), (300209, 6), (303599, 6), (307079, 6), (310544, 6), (314089, 6), (317649, 6), (321264, 6), (324902, 6), (328592, 6), (332357, 6), (336092, 6), (339932, 6), (343807, 6), (347704, 6), (351662, 6), (355653, 6), (359685, 6), (363778, 6), (367915, 7), (372089, 7), (376316, 7), (380616, 7), (384926, 7), (389293, 7), (393722, 7), (398173, 7), (402738, 7), (407290, 7), (411928, 7), (416590, 7), (421335, 7), (426121, 7), (430976, 7), (435872, 7), (440818, 7), (445832, 7), (450905, 7), (456016, 7), (461185, 7), (466441, 7), (471741, 7), (477096, 8), (482519, 8), (488020, 8), (493560, 8), (499160, 8), (504832, 8), (510584, 8), (516371, 8), (522230, 8), (528176, 8), (534180, 8), (540243, 8), (546401, 8), (552569, 9), (558877, 9), (565244, 9), (571653, 9), (578129, 9), (584713, 9), (591341, 9), (598080, 10), (604887, 10), (611756, 9), (618702, 10), (625736, 10), (632835, 10), (640018, 10), (647301, 10), (654665, 10), (662094, 10), (669625, 10), (677236, 11), (684916, 10), (692725, 11), (700580, 10), (708541, 10), (716587, 11), (724736, 10), (732961, 11), (741319, 11), (749735, 11), (758228, 11), (766873, 11), (775579, 11), (784400, 11)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def p1_8_box : PLift (checkProfileTree cachedProfileCtx.val 158 baseData.h1_8 p1_8_ps = true) := ⟨by decide +kernel⟩
noncomputable def p1_9_ps : List (ℕ × ℕ) := [(793291, 11), (802302, 12), (811449, 11), (820665, 12), (829987, 12), (839411, 12), (848955, 12), (858616, 12), (868320, 12), (878231, 12), (888222, 12), (898306, 13), (908487, 12), (918826, 13), (929256, 13), (939846, 13), (950486, 13), (961339, 13), (972223, 14), (983301, 13), (994431, 13), (1005749, 13), (1017216, 14), (1028730, 14), (1040437, 14), (1052246, 14), (1064218, 14), (1076305, 15), (1088539, 14), (1100894, 15), (1113419, 15), (1126080, 15), (1138864, 15), (1151805, 15), (1164907, 15), (1178116, 15), (1191536, 15), (1205067, 15), (1218734, 16), (1232607, 15), (1246627, 16), (1260761, 16), (1275118, 16), (1289587, 17), (1304242, 17), (1319079, 16), (1334072, 17), (1349217, 17), (1364522, 17), (1380068, 16), (1395748, 18), (1411599, 17), (1427635, 17), (1443859, 18), (1460267, 18), (1476863, 18), (1493635, 18), (1510638, 18), (1527784, 19), (1545147, 19), (1562700, 19), (1580458, 19), (1598437, 20), (1616582, 19), (1634930, 20), (1653545, 20), (1672346, 20), (1691320, 20), (1710550, 20), (1729968, 20), (1749658, 21), (1769517, 21), (1789614, 22), (1809984, 21), (1830559, 21), (1851319, 23), (1872399, 22), (1893640, 21), (1915171, 21), (1936914, 22), (1958960, 22), (1981235, 22), (2003705, 22), (2026493, 23), (2049494, 23), (2072827, 23), (2096343, 23), (2120203, 24), (2144258, 24), (2168646, 24), (2193321, 24), (2218194, 25), (2243410, 25), (2268926, 25), (2294679, 25), (2320752, 25), (2347162, 26), (2373806, 26), (2400788, 26), (2428067, 27), (2455652, 27), (2483575, 26), (2511788, 26), (2540344, 27), (2569177, 28), (2598416, 29), (2627904, 28), (2657781, 28), (2687972, 29), (2718532, 29), (2749435, 29), (2780666, 30), (2812243, 30), (2844233, 30), (2876551, 29), (2909200, 30), (2942296, 31), (2975729, 32), (3009533, 32), (3043715, 32), (3078333, 33), (3113295, 32), (3148689, 32), (3184461, 33), (3220630, 33), (3257249, 33), (3294258, 34), (3331714, 34), (3369530, 35), (3407847, 35), (3446595, 35), (3485708, 36), (3525353, 37), (3565405, 36), (3605904, 37), (3646898, 36), (3688355, 38), (3730241, 39), (3772630, 38), (3815533, 38), (3858854, 40), (3902703, 38), (3947094, 40), (3991884, 39), (4037289, 41), (4083152, 41), (4129553, 42), (4176496, 42), (4223929, 41), (4271955, 43), (4320472, 42), (4369588, 43), (4419251, 44), (4469430, 44), (4520260, 43), (4571597, 45), (4623561, 45), (4676094, 46)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def p1_9_box : PLift (checkProfileTree cachedProfileCtx.val 158 baseData.h1_9 p1_9_ps = true) := ⟨by decide +kernel⟩
noncomputable def p1_10_ps : List (ℕ × ℕ) := [(4729248, 45), (4782962, 45), (4837325, 47), (4892308, 47), (4947885, 49), (5004123, 48), (5060997, 49), (5118466, 49), (5176668, 49), (5235463, 50), (5294976, 51), (5355143, 50), (5415985, 51), (5477562, 51), (5539775, 52), (5602749, 54), (5666388, 54), (5730787, 54), (5795924, 54), (5861761, 55), (5928392, 55), (5995753, 56), (6063901, 56), (6132795, 57), (6202504, 57), (6272943, 58), (6344246, 59), (6416333, 60), (6489249, 60), (6562985, 60), (6637579, 61), (6713013, 62), (6789280, 64), (6866431, 63), (6944475, 64), (7023360, 64), (7103185, 65), (7183910, 66), (7265524, 66), (7348098, 67), (7431598, 68), (7516048, 70), (7601456, 69), (7687863, 69), (7775181, 70), (7863524, 71), (7952924, 72), (8043274, 73), (8134667, 73), (8227132, 74), (8320630, 75), (8415139, 75), (8510780, 76), (8607522, 78), (8705282, 78), (8804245, 79), (8904255, 79), (9005453, 80), (9107809, 82), (9211317, 82), (9315948, 83), (9421832, 84), (9528893, 84), (9637173, 85), (9746665, 88), (9857469, 89), (9969476, 88), (10082699, 89), (10197347, 90), (10313162, 90), (10430427, 91), (10548933, 92), (10668769, 94), (10790012, 95), (10912664, 95), (11036629, 96), (11162050, 97), (11288894, 100), (11417188, 100), (11546934, 100), (11678129, 101), (11810827, 103), (11945075, 104), (12080787, 104), (12218071, 106), (12356910, 107), (12497333, 108), (12639331, 109), (12782953, 110), (12928265, 112), (13075134, 114), (13223691, 113), (13374009, 115), (13525979, 116), (13679648, 116), (13835131, 119), (13992310, 119), (14151331, 122), (14312143, 122), (14474777, 124), (14639244, 124), (14805616, 126), (14973875, 128), (15143989, 130), (15316111, 129), (15490157, 133), (15666147, 134), (15844198, 136), (16024265, 137), (16206324, 138), (16390454, 138), (16576739, 140), (16765149, 142), (16955599, 143), (17148325, 146), (17343163, 148), (17540216, 148), (17739566, 149), (17941156, 150), (18145007, 152), (18351236, 156), (18559755, 155), (18770647, 157), (18983944, 158), (19199676, 161), (19417852, 162), (19638495, 163), (19861682, 165), (20087353, 167), (20315650, 169), (20546488, 174), (20779967, 172), (21016102, 176), (21254943, 178), (21496413, 180), (21740716, 183), (21987783, 183), (22237631, 185), (22490335, 185), (22745908, 188), (23004379, 192), (23265795, 193), (23530143, 194), (23797553, 197), (24067975, 198), (24341447, 200), (24618087, 203), (24897806, 205), (25180771, 206), (25466901, 209), (25756271, 212), (26048957, 214), (26345000, 216), (26644326, 217), (11546360, 221), (0, 0), (0, 0), (0, 0)]
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def p1_10_box : PLift (checkProfileTree cachedProfileCtx.val 158 baseData.h1_10 p1_10_ps = true) := ⟨by decide +kernel⟩
def psF1 : List (ℕ × ℕ) := p1_0_ps ++ p1_1_ps ++ p1_2_ps ++ p1_3_ps ++ p1_4_ps ++ p1_5_ps ++ p1_6_ps ++ p1_7_ps ++ p1_8_ps ++ p1_9_ps ++ p1_10_ps
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def ok_cb_f2_24 : PLift (Mac47.StreamProfile.checkBands (2 ^ 24) 257 (coarsen8 psF1) (coarsen8 psF1) = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def ok_cb_f2_p13 : PLift ((Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 p1_2_ps) (coarsen8 p1_10_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 p1_3_ps) (coarsen8 p1_9_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 p1_4_ps) (coarsen8 p1_8_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 p1_5_ps) (coarsen8 p1_7_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 p1_6_ps) (coarsen8 p1_6_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 p1_3_ps) (coarsen8 p1_10_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 p1_4_ps) (coarsen8 p1_9_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 p1_5_ps) (coarsen8 p1_8_ps) && Mac47.StreamProfile.checkBands (2 ^ 24) 40 (coarsen8 p1_6_ps) (coarsen8 p1_7_ps)) = true) := ⟨by decide +kernel⟩

def computeF2W0 (w0 w1 w2 w3 : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let m0_0 := mulSplitN L w0 w0
  let out_0 := m0_0.1
  let car_0 := m0_0.2
  let m0_1 := mulSplitN L w0 w1
  let out_1 := 2 * m0_1.1 + car_0
  let car_1 := 2 * m0_1.2
  let m0_2 := mulSplitN L w0 w2
  let m1_1 := mulSplitN L w1 w1
  let out_2 := 2 * m0_2.1 + m1_1.1 + car_1
  let car_2 := 2 * m0_2.2 + m1_1.2
  let m0_3_lo := mulLowN L w0 w3
  let m1_2_lo := mulLowN L w1 w2
  let out_3 := 2 * m0_3_lo + 2 * m1_2_lo + car_2
  (out_0, out_1, out_2, out_3)

def computeF2W1 (w0 w1 w2 w3 w4 w5 w6 w7 : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let p0_3_hi := mulHighN L w0 w3
  let p1_2_hi := mulHighN L w1 w2
  let car_3 := 2 * p0_3_hi + 2 * p1_2_hi
  let m0_4 := mulSplitN L w0 w4
  let m1_3 := mulSplitN L w1 w3
  let m2_2 := mulSplitN L w2 w2
  let out_4 := 2 * m0_4.1 + 2 * m1_3.1 + m2_2.1 + car_3
  let car_4 := 2 * m0_4.2 + 2 * m1_3.2 + m2_2.2
  let m0_5 := mulSplitN L w0 w5
  let m1_4 := mulSplitN L w1 w4
  let m2_3 := mulSplitN L w2 w3
  let out_5 := 2 * m0_5.1 + 2 * m1_4.1 + 2 * m2_3.1 + car_4
  let car_5 := 2 * m0_5.2 + 2 * m1_4.2 + 2 * m2_3.2
  let m0_6 := mulSplitN L w0 w6
  let m1_5 := mulSplitN L w1 w5
  let m2_4 := mulSplitN L w2 w4
  let m3_3 := mulSplitN L w3 w3
  let out_6 := 2 * m0_6.1 + 2 * m1_5.1 + 2 * m2_4.1 + m3_3.1 + car_5
  let car_6 := 2 * m0_6.2 + 2 * m1_5.2 + 2 * m2_4.2 + m3_3.2
  let m0_7_lo := mulLowN L w0 w7
  let m1_6_lo := mulLowN L w1 w6
  let m2_5_lo := mulLowN L w2 w5
  let m3_4_lo := mulLowN L w3 w4
  let out_7 := 2 * m0_7_lo + 2 * m1_6_lo + 2 * m2_5_lo + 2 * m3_4_lo + car_6
  (out_4, out_5, out_6, out_7)

def computeF2W2 (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let p0_7_hi := mulHighN L w0 w7
  let p1_6_hi := mulHighN L w1 w6
  let p2_5_hi := mulHighN L w2 w5
  let p3_4_hi := mulHighN L w3 w4
  let car_7 := 2 * p0_7_hi + 2 * p1_6_hi + 2 * p2_5_hi + 2 * p3_4_hi
  let m0_8 := mulSplitN L w0 w8
  let m1_7 := mulSplitN L w1 w7
  let m2_6 := mulSplitN L w2 w6
  let m3_5 := mulSplitN L w3 w5
  let m4_4 := mulSplitN L w4 w4
  let out_8 := 2 * m0_8.1 + 2 * m1_7.1 + 2 * m2_6.1 + 2 * m3_5.1 + m4_4.1 + car_7
  let car_8 := 2 * m0_8.2 + 2 * m1_7.2 + 2 * m2_6.2 + 2 * m3_5.2 + m4_4.2
  let m0_9 := mulSplitN L w0 w9
  let m1_8 := mulSplitN L w1 w8
  let m2_7 := mulSplitN L w2 w7
  let m3_6 := mulSplitN L w3 w6
  let m4_5 := mulSplitN L w4 w5
  let out_9 := 2 * m0_9.1 + 2 * m1_8.1 + 2 * m2_7.1 + 2 * m3_6.1 + 2 * m4_5.1 + car_8
  let car_9 := 2 * m0_9.2 + 2 * m1_8.2 + 2 * m2_7.2 + 2 * m3_6.2 + 2 * m4_5.2
  let m0_10 := mulSplitN L w0 w10
  let m1_9 := mulSplitN L w1 w9
  let m2_8 := mulSplitN L w2 w8
  let m3_7 := mulSplitN L w3 w7
  let m4_6 := mulSplitN L w4 w6
  let m5_5 := mulSplitN L w5 w5
  let out_10 := 2 * m0_10.1 + 2 * m1_9.1 + 2 * m2_8.1 + 2 * m3_7.1 + 2 * m4_6.1 + m5_5.1 + car_9
  let car_10 := 2 * m0_10.2 + 2 * m1_9.2 + 2 * m2_8.2 + 2 * m3_7.2 + 2 * m4_6.2 + m5_5.2
  let m1_10_lo := mulLowN L w1 w10
  let m2_9_lo := mulLowN L w2 w9
  let m3_8_lo := mulLowN L w3 w8
  let m4_7_lo := mulLowN L w4 w7
  let m5_6_lo := mulLowN L w5 w6
  let out_11 := 2 * m1_10_lo + 2 * m2_9_lo + 2 * m3_8_lo + 2 * m4_7_lo + 2 * m5_6_lo + car_10
  (out_8, out_9, out_10, out_11)



theorem h1_0_c24 : Chunk24 L (fk 1) 0 baseData.h1_0 := fineChunk24_to_chunk24 h1_0_v
theorem p1_0_v : chunkProfileValid L 158 (fk 1) 0 p1_0_ps := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) h1_0_c24 p1_0_box.down
theorem h1_1_c24 : Chunk24 L (fk 1) 1 baseData.h1_1 := fineChunk24_to_chunk24 h1_1_v
theorem p1_1_v : chunkProfileValid L 158 (fk 1) 1 p1_1_ps := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) h1_1_c24 p1_1_box.down
theorem h1_2_c24 : Chunk24 L (fk 1) 2 baseData.h1_2 := fineChunk24_to_chunk24 h1_2_v
theorem p1_2_v : chunkProfileValid L 158 (fk 1) 2 p1_2_ps := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) h1_2_c24 p1_2_box.down
theorem h1_3_c24 : Chunk24 L (fk 1) 3 baseData.h1_3 := fineChunk24_to_chunk24 h1_3_v
theorem p1_3_v : chunkProfileValid L 158 (fk 1) 3 p1_3_ps := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) h1_3_c24 p1_3_box.down
theorem h1_4_c24 : Chunk24 L (fk 1) 4 baseData.h1_4 := fineChunk24_to_chunk24 h1_4_v
theorem p1_4_v : chunkProfileValid L 158 (fk 1) 4 p1_4_ps := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) h1_4_c24 p1_4_box.down
theorem h1_5_c24 : Chunk24 L (fk 1) 5 baseData.h1_5 := fineChunk24_to_chunk24 h1_5_v
theorem p1_5_v : chunkProfileValid L 158 (fk 1) 5 p1_5_ps := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) h1_5_c24 p1_5_box.down
theorem h1_6_c24 : Chunk24 L (fk 1) 6 baseData.h1_6 := fineChunk24_to_chunk24 h1_6_v
theorem p1_6_v : chunkProfileValid L 158 (fk 1) 6 p1_6_ps := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) h1_6_c24 p1_6_box.down
theorem h1_7_c24 : Chunk24 L (fk 1) 7 baseData.h1_7 := fineChunk24_to_chunk24 h1_7_v
theorem p1_7_v : chunkProfileValid L 158 (fk 1) 7 p1_7_ps := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) h1_7_c24 p1_7_box.down
theorem h1_8_c24 : Chunk24 L (fk 1) 8 baseData.h1_8 := fineChunk24_to_chunk24 h1_8_v
theorem p1_8_v : chunkProfileValid L 158 (fk 1) 8 p1_8_ps := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) h1_8_c24 p1_8_box.down
theorem h1_9_c24 : Chunk24 L (fk 1) 9 baseData.h1_9 := fineChunk24_to_chunk24 h1_9_v
theorem p1_9_v : chunkProfileValid L 158 (fk 1) 9 p1_9_ps := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) h1_9_c24 p1_9_box.down
theorem h1_10_c24 : Chunk24 L (fk 1) 10 baseData.h1_10 := fineChunk24_to_chunk24 h1_10_v
theorem p1_10_v : chunkProfileValid L 158 (fk 1) 10 p1_10_ps := chunkProfileValid_of_checkProfileTree cachedProfileCtx_valid (by decide) h1_10_c24 p1_10_box.down
theorem psF1_valid : profileListValid (fk 1) (11 * 158) psF1 := by
  have h0 := profileListValid_of_chunk0 p1_0_v
  have h1 := profileListValid_append_chunk (by decide) h0 p1_1_v
  have h2 := profileListValid_append_chunk (by decide) h1 p1_2_v
  have h3 := profileListValid_append_chunk (by decide) h2 p1_3_v
  have h4 := profileListValid_append_chunk (by decide) h3 p1_4_v
  have h5 := profileListValid_append_chunk (by decide) h4 p1_5_v
  have h6 := profileListValid_append_chunk (by decide) h5 p1_6_v
  have h7 := profileListValid_append_chunk (by decide) h6 p1_7_v
  have h8 := profileListValid_append_chunk (by decide) h7 p1_8_v
  have h9 := profileListValid_append_chunk (by decide) h8 p1_9_v
  have h10 := profileListValid_append_chunk (by decide) h9 p1_10_v
  exact h10


end Mac47.Exec2
end
