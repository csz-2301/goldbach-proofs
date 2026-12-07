import Conjectures.Cuts.Task847f14d53a396a2f89b41671.Exec2F4a

noncomputable section
namespace M847f.Exec2
open M847f.Const M847f.BaseSieve M847f.Pipeline M847f.Exec1 M847f.FastProfile Finset

def Prefix24 (N L0 : ℕ) (f : ℕ → ℕ) (c w : ℕ) : Prop :=
  w = word (2 ^ 24) N (fun r => f (L0 * c + r)) ∧
  ∀ r < N, f (L0 * c + r) < 2 ^ 24
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
def ok_cb_f4_c9_pref : PLift ((M847f.StreamProfile.checkBands (2 ^ 24) 48 f2_3_ps f2_6_ps && M847f.StreamProfile.checkBands (2 ^ 24) 48 f2_4_ps f2_5_ps) = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def m24F4C9 : {v : ℕ // v = mkMask24_48 ((96 * 65536) / 2)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
def computeF4C9 (m24L m24N w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : ℕ) : Bool × List ℕ :=
  bindOk [] (mul24SafeSplit (L / 2) m24L w4 w4) fun p44 =>
    mapOk (M847f.StreamProfile.splitRange24 65536 0 96) [] (add24Safe2 m24N [truncLow24S (96 * 65536) (mulHighN L w0 w8), truncLow24S (96 * 65536) (mulHighN L w1 w7), truncLow24S (96 * 65536) (mulHighN L w2 w6), truncLow24S (96 * 65536) (mulHighN L w3 w5), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w0) (truncLow24S (96 * 65536) w9), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w1) (truncLow24S (96 * 65536) w8), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w2) (truncLow24S (96 * 65536) w7), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w3) (truncLow24S (96 * 65536) w6), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w4) (truncLow24S (96 * 65536) w5)] [truncLow24S (96 * 65536) p44.2])

set_option maxRecDepth 64000 in set_option maxHeartbeats 0 in
noncomputable def f4_c9_blks : {v : Bool × List ℕ // v = seqVal2 f4_c8_blks.val (computeF4C9 cachedM24L.val m24F4C9.val f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9)} := by refine ⟨?v, ?c⟩; case c => reduce; rfl
def f4_st4_tail : {v : Bool × List ℕ // v = (true, f4_c8_blks.val.2 ++ f4_c9_blks.val.2)} := ⟨_, rfl⟩


-- ==================== Theorems ====================
theorem truncLow24S_word {L0 N : ℕ} {f : ℕ → ℕ} {w : ℕ} (hN : N ≤ L0)
    (hw : w = word (2 ^ 24) L0 f) (hbd : ∀ r < L0, f r < 2 ^ 24) :
    truncLow24S N w = word (2 ^ 24) N f := by
  rw [truncLow24S_eq_mod, hw]
  have hL : L0 = N + (L0 - N) := by omega
  rw [hL]
  exact (M847f.ProfileCtxMod.word_mod_split (w := 24) (l := N) (h := L0 - N) f (fun i hi => hbd i (by omega))).1
theorem mulLowN_trunc_spec_sub {L0 N : ℕ} {f g : ℕ → ℕ} {a b wA wB : ℕ} (hN : N ≤ L0)
    (hA : Chunk24 L0 f a wA) (hB : Chunk24 L0 g b wB)
    (hbd : ∀ k < N, hsub f g L0 a b k < 2 ^ 24) :
    mulLowN N (truncLow24S N wA) (truncLow24S N wB) = word (2 ^ 24) N (fun r => hsub f g L0 a b r) := by
  let f' : ℕ → ℕ := fun i => f (L0 * a + i)
  let g' : ℕ → ℕ := fun j => g (L0 * b + j)
  have hA' : truncLow24S N wA = word (2 ^ 24) N (fun r => f' (N * 0 + r)) := by
    rw [truncLow24S_word hN hA.1 hA.2]; apply word_congr; intro r _; simp [f']
  have hB' : truncLow24S N wB = word (2 ^ 24) N (fun r => g' (N * 0 + r)) := by
    rw [truncLow24S_word hN hB.1 hB.2]; apply word_congr; intro r _; simp [g']
  have heq : ∀ k < N, hsub f' g' N 0 0 k = hsub f g L0 a b k := fun k hk => by
    unfold hsub M847f.Const.conv; apply Finset.sum_congr rfl; intro v hv
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
    simp [f', g', show v.1 < N by omega, show v.2 < N by omega, show v.1 < L0 by omega, show v.2 < L0 by omega]
  have h1 := mulLowN_spec_sub (L0 := N) (f := f') (g := g') (a := 0) (b := 0) hA' hB' (fun k hk => by rw [heq k hk]; exact hbd k hk)
  exact h1.trans (word_congr heq)
theorem mulHighN_trunc_spec_sub {L0 N : ℕ} {f g : ℕ → ℕ} {a b wA wB : ℕ} (hN : N ≤ L0)
    (hA : Chunk24 L0 f a wA) (hB : Chunk24 L0 g b wB)
    (hbd : ∀ k < 2 * L0, hsub f g L0 a b k < 2 ^ 24) :
    truncLow24S N (mulHighN L0 wA wB) = word (2 ^ 24) N (fun r => hsub f g L0 a b (L0 + r)) :=
  truncLow24S_word hN (mulHighN_spec_sub hA.1 hB.1 hbd) (fun r hr => hbd (L0 + r) (by omega))
theorem mul24SafeLow_trunc_spec_sub {L0 M0 : ℕ} (hM0 : 0 < M0) (hN : 2 * M0 ≤ L0)
    {f g : ℕ → ℕ} {a b wA wB lo : ℕ}
    (hA : Chunk24 L0 f a wA) (hB : Chunk24 L0 g b wB)
    (hbd48 : ∀ k < 2 * L0, hsub f g L0 a b k < 2 ^ 48)
    (hok : mul24SafeLow M0 (mkMask24_48 M0) (truncLow24S (2 * M0) wA) (truncLow24S (2 * M0) wB) = (true, lo)) :
    lo = word (2 ^ 24) (2 * M0) (fun r => hsub f g L0 a b r) ∧
    ∀ r < 2 * M0, hsub f g L0 a b r < 2 ^ 24 := by
  let f' : ℕ → ℕ := fun i => f (L0 * a + i)
  let g' : ℕ → ℕ := fun j => g (L0 * b + j)
  have hA' : Chunk24 (2 * M0) f' 0 (truncLow24S (2 * M0) wA) := by
    refine ⟨?_, fun r hr => by simpa [f'] using hA.2 r (by omega)⟩
    rw [truncLow24S_word hN hA.1 hA.2]; apply word_congr; intro r _; simp [f']
  have hB' : Chunk24 (2 * M0) g' 0 (truncLow24S (2 * M0) wB) := by
    refine ⟨?_, fun r hr => by simpa [g'] using hB.2 r (by omega)⟩
    rw [truncLow24S_word hN hB.1 hB.2]; apply word_congr; intro r _; simp [g']
  have hle : ∀ k, hsub f' g' (2 * M0) 0 0 k ≤ hsub f g L0 a b k := fun k => by
    unfold hsub M847f.Const.conv; apply Finset.sum_le_sum; intro v _
    by_cases h1 : v.1 < 2 * M0 <;> by_cases h2 : v.2 < 2 * M0 <;> simp [f', g', h1, h2, show v.1 < 2 * M0 → v.1 < L0 by omega, show v.2 < 2 * M0 → v.2 < L0 by omega]
  have heq : ∀ r < 2 * M0, hsub f' g' (2 * M0) 0 0 r = hsub f g L0 a b r := fun r hr => by
    unfold hsub M847f.Const.conv; apply Finset.sum_congr rfl; intro v hv
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hv
    simp [f', g', show v.1 < 2 * M0 by omega, show v.2 < 2 * M0 by omega, show v.1 < L0 by omega, show v.2 < L0 by omega]
  have hs := mul24SafeLow_spec hM0 hA' hB' (fun k hk => lt_of_le_of_lt (hle k) (hbd48 k (by omega))) hok
  exact ⟨hs.1.trans (word_congr heq), fun r hr => by rw [← heq r hr]; exact hs.2 r (by omega)⟩
theorem pair_sub_bound_prefix_lim (lim nOut : ℕ) {L0 nPer c1 c2 : ℕ} {f g : ℕ → ℕ} {psA psB : List (ℕ × ℕ)}
    (hL0 : L0 = nPer * LP) (hnOut : nOut ≤ nPer)
    (hA : chunkProfileValid L0 nPer f c1 psA) (hB : chunkProfileValid L0 nPer g c2 psB)
    (hchk : M847f.StreamProfile.checkBands lim nOut psA psB = true) :
    ∀ k < nOut * LP, hsub f g L0 c1 c2 k < lim := by
  let f' : ℕ → ℕ := fun i => if i < L0 then f (L0 * c1 + i) else 0
  let g' : ℕ → ℕ := fun j => if j < L0 then g (L0 * c2 + j) else 0
  have hpA : profileListValid f' nPer psA := by
    refine ⟨hA.1, fun p hp => ⟨?_, fun r hr => ?_⟩⟩
    · rw [(hA.2 p hp).1]; apply Finset.sum_congr rfl; intro r hr
      have hr' := Finset.mem_range.mp hr
      have hlt : p * LP + r < L0 := by rw [hL0]; have : (p + 1) * LP ≤ nPer * LP := Nat.mul_le_mul_right LP (by omega); rw [Nat.succ_mul] at this; omega
      simp [f', hlt, Nat.add_assoc]
    · have hlt : p * LP + r < L0 := by rw [hL0]; have : (p + 1) * LP ≤ nPer * LP := Nat.mul_le_mul_right LP (by omega); rw [Nat.succ_mul] at this; omega
      simp only [f', hlt, ↓reduceIte, ← Nat.add_assoc]; exact (hA.2 p hp).2 r hr
  have hpB : profileListValid g' nPer psB := by
    refine ⟨hB.1, fun p hp => ⟨?_, fun r hr => ?_⟩⟩
    · rw [(hB.2 p hp).1]; apply Finset.sum_congr rfl; intro r hr
      have hr' := Finset.mem_range.mp hr
      have hlt : p * LP + r < L0 := by rw [hL0]; have : (p + 1) * LP ≤ nPer * LP := Nat.mul_le_mul_right LP (by omega); rw [Nat.succ_mul] at this; omega
      simp [g', hlt, Nat.add_assoc]
    · have hlt : p * LP + r < L0 := by rw [hL0]; have : (p + 1) * LP ≤ nPer * LP := Nat.mul_le_mul_right LP (by omega); rw [Nat.succ_mul] at this; omega
      simp only [g', hlt, ↓reduceIte, ← Nat.add_assoc]; exact (hB.2 p hp).2 r hr
  exact conv_of_checkBands_lim lim hpA hpB (Or.inl hnOut) (Or.inl hnOut) hchk
theorem stream24_valid_of_2_pref {f : ℕ → ℕ} {chunkLen nBlks c blockBins startBlk n1 n2 : ℕ}
    (hchunk : chunkLen = nBlks * blockBins) (hbb : 0 < blockBins)
    (h1eq : startBlk + n1 = nBlks) (h2le : n2 ≤ nBlks) (hn1 : n1 ≤ 4096) (hn2 : n2 ≤ 4096)
    {w1 w2 : ℕ} (hc1 : Chunk24 chunkLen f c w1) (hc2 : Prefix24 (n2 * blockBins) chunkLen f (c + 1) w2) :
    let b1 := M847f.StreamProfile.splitRange24 blockBins startBlk n1 w1
    let b2 := M847f.StreamProfile.splitRange24 blockBins 0 n2 w2
    M847f.StreamProfile.Stream24.Valid f ⟨blockBins, chunkLen * c + startBlk * blockBins, b1 ++ b2⟩ ∧ (b1 ++ b2).length = n1 + n2 := by
  intro b1 b2
  have hs1 := stream24_valid_of_splitRange (f := f) (baseIdx := chunkLen * c) (startBlk := startBlk) hchunk hbb (by omega) hn1 hc1.2
  have hs2 := stream24_valid_of_splitRange (f := f) (baseIdx := chunkLen * (c + 1)) (chunkLen := n2 * blockBins) (nBlks := n2) (startBlk := 0) (count := n2) rfl hbb (by omega) hn2 hc2.2
  rw [← hc1.1] at hs1; rw [← hc2.1] at hs2; dsimp only at hs1 hs2
  have hbase2 : chunkLen * (c + 1) = chunkLen * c + startBlk * blockBins + n1 * blockBins := by
    have h1 : chunkLen = startBlk * blockBins + n1 * blockBins := by rw [hchunk, ← h1eq, Nat.add_mul]
    rw [Nat.mul_succ]; omega
  refine ⟨stream24_valid_append hbb
    ⟨hs1.1, fun k hk => by rw [hs1.2 k hk]; apply word_congr; intro r _; congr 1; ring⟩
    ⟨hs2.1, fun k hk => by rw [hs2.2 k hk]; apply word_congr; intro r _; congr 1; rw [hbase2]; ring⟩
    (fun i hlo hhi => by
      by_cases hlt : i < chunkLen * (c + 1)
      · have := hc1.2 (i - chunkLen * c) (by rw [Nat.mul_succ] at hlt; omega); rwa [show chunkLen * c + (i - chunkLen * c) = i by omega] at this
      · have hlt2 : i - chunkLen * (c + 1) < n2 * blockBins := by
          rw [Nat.add_mul, ← Nat.add_assoc, ← hbase2] at hhi; omega
        have := hc2.2 (i - chunkLen * (c + 1)) hlt2; rwa [show chunkLen * (c + 1) + (i - chunkLen * (c + 1)) = i by omega] at this),
    by rw [List.length_append, show b1.length = n1 from hs1.1, show b2.length = n2 from hs2.1]⟩
theorem stream24_valid_of_4_pref {f : ℕ → ℕ} {chunkLen nBlks c blockBins startBlk n1 n4 : ℕ}
    (hchunk : chunkLen = nBlks * blockBins) (hbb : 0 < blockBins)
    (h1eq : startBlk + n1 = nBlks) (h4le : n4 ≤ nBlks) (hn1 : n1 ≤ 4096) (hnB : nBlks ≤ 4096) (hn4 : n4 ≤ 4096)
    {w1 w2 w3 w4 : ℕ} (hc1 : Chunk24 chunkLen f c w1) (hc2 : Chunk24 chunkLen f (c + 1) w2)
    (hc3 : Chunk24 chunkLen f (c + 2) w3) (hc4 : Prefix24 (n4 * blockBins) chunkLen f (c + 3) w4) :
    let b1 := M847f.StreamProfile.splitRange24 blockBins startBlk n1 w1
    let b2 := M847f.StreamProfile.splitRange24 blockBins 0 nBlks w2
    let b3 := M847f.StreamProfile.splitRange24 blockBins 0 nBlks w3
    let b4 := M847f.StreamProfile.splitRange24 blockBins 0 n4 w4
    M847f.StreamProfile.Stream24.Valid f ⟨blockBins, chunkLen * c + startBlk * blockBins, (b1 ++ b2) ++ (b3 ++ b4)⟩ ∧ ((b1 ++ b2) ++ (b3 ++ b4)).length = n1 + nBlks + nBlks + n4 := by
  intro b1 b2 b3 b4
  have hs12 := stream24_valid_of_2 hchunk hbb h1eq le_rfl hn1 hnB hc1 hc2
  have hs34 := stream24_valid_of_2_pref hchunk hbb (by omega : 0 + nBlks = nBlks) h4le hnB hn4 hc3 hc4
  dsimp only at hs12 hs34
  have hbase3 : chunkLen * (c + 2) = chunkLen * c + startBlk * blockBins + (n1 + nBlks) * blockBins := by
    have h2 : chunkLen * 2 = startBlk * blockBins + (n1 + nBlks) * blockBins := by rw [hchunk, ← h1eq]; ring
    linarith [show chunkLen * (c + 2) = chunkLen * c + chunkLen * 2 by ring]
  refine ⟨stream24_valid_append hbb
    ⟨hs12.2, fun k hk => by have hv := hs12.1.2.2 k (by rw [hs12.2]; exact hk); dsimp only at hv; exact hv⟩
    ⟨hs34.2, fun k hk => by have hv := hs34.1.2.2 k (by rw [hs34.2]; exact hk); dsimp only at hv; rw [hv]; apply word_congr; intro r _; congr 1; rw [hbase3]; ring⟩
    (fun i hlo hhi => by
      by_cases hlt : i < chunkLen * (c + 2)
      · apply hs12.1.2.1 i (by dsimp only; omega); dsimp only; rw [hs12.2]; omega
      · apply hs34.1.2.1 i (by dsimp only; omega); dsimp only; rw [hs34.2]
        have heq : chunkLen * c + startBlk * blockBins + (n1 + nBlks + (nBlks + n4)) * blockBins = chunkLen * (c + 2) + 0 * blockBins + (nBlks + n4) * blockBins := by rw [hbase3]; ring
        omega),
    by rw [List.length_append, show (b1 ++ b2).length = n1 + nBlks from hs12.2, show (b3 ++ b4).length = nBlks + n4 from hs34.2]; omega⟩

theorem computeF4C9_sound {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : ℕ} {blks : List ℕ}
    (hw0 : Chunk24 L (fk 2) 0 w0)
    (hw1 : Chunk24 L (fk 2) 1 w1)
    (hw2 : Chunk24 L (fk 2) 2 w2)
    (hw3 : Chunk24 L (fk 2) 3 w3)
    (hw4 : Chunk24 L (fk 2) 4 w4)
    (hw5 : Chunk24 L (fk 2) 5 w5)
    (hw6 : Chunk24 L (fk 2) 6 w6)
    (hw7 : Chunk24 L (fk 2) 7 w7)
    (hw8 : Chunk24 L (fk 2) 8 w8)
    (hw9 : Chunk24 L (fk 2) 9 w9)
    (hp48_44 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 4 4 k < 2 ^ 48)
    (hp_3_6 : ∀ k < (96 * 65536), hsub (fk 2) (fk 2) L 3 6 k < 2 ^ 24)
    (hp_4_5 : ∀ k < (96 * 65536), hsub (fk 2) (fk 2) L 4 5 k < 2 ^ 24)
    (hp_0_8 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 0 8 k < 2 ^ 24)
    (hp_1_7 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 1 7 k < 2 ^ 24)
    (hp_2_6 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 2 6 k < 2 ^ 24)
    (hp_3_5 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 3 5 k < 2 ^ 24)
    (hp_0_9 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 0 9 k < 2 ^ 24)
    (hp_1_8 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 1 8 k < 2 ^ 24)
    (hp_2_7 : ∀ k < 2 * L, hsub (fk 2) (fk 2) L 2 7 k < 2 ^ 24)
    (hok : computeF4C9 (mkMask24_48 (L / 2)) (mkMask24_48 ((96 * 65536) / 2)) w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 = (true, blks)) :
    ∃ c9, Prefix24 (96 * 65536) L (fk 4) 9 c9 ∧ blks = M847f.StreamProfile.splitRange24 65536 0 96 c9 := by
  unfold computeF4C9 at hok
  have hconv_eq : ∀ k, fk 4 k = M847f.Const.conv (fk 2) (fk 2) k := fun k => by rw [show (4 : ℕ) = 2 + 2 from rfl, fk_add]
  have h2L : 2 * (L / 2) = L := by decide
  have hNL : (96 * 65536) ≤ L := by decide
  have hp8_0_8 := mulHighN_trunc_spec_sub hNL hw0 hw8 hp_0_8
  have hp8_1_7 := mulHighN_trunc_spec_sub hNL hw1 hw7 hp_1_7
  have hp8_2_6 := mulHighN_trunc_spec_sub hNL hw2 hw6 hp_2_6
  have hp8_3_5 := mulHighN_trunc_spec_sub hNL hw3 hw5 hp_3_5
  have hl9_0_9 := mulLowN_trunc_spec_sub hNL hw0 hw9 (fun k hk => hp_0_9 k (by omega))
  have hl9_1_8 := mulLowN_trunc_spec_sub hNL hw1 hw8 (fun k hk => hp_1_8 k (by omega))
  have hl9_2_7 := mulLowN_trunc_spec_sub hNL hw2 hw7 (fun k hk => hp_2_7 k (by omega))
  have hl9_3_6 := mulLowN_trunc_spec_sub hNL hw3 hw6 hp_3_6
  have hl9_4_5 := mulLowN_trunc_spec_sub hNL hw4 hw5 hp_4_5
  obtain ⟨hms44, hok⟩ := bindOk_eq_true hok
  set p44 := (mul24SafeSplit (L / 2) (mkMask24_48 (L / 2)) w4 w4).2
  have hw4' : Chunk24 (2 * (L / 2)) (fk 2) 4 w4 := by rw [h2L]; exact hw4
  have h4L : 4 * (L / 2) = 2 * L := by decide
  have hs44 := mul24SafeSplit_spec_sub (M0 := L / 2) (by decide) hw4' hw4' (fun k hk => by rw [h2L]; exact hp48_44 k (by rw [h4L] at hk; exact hk)) hms44
  rw [h2L] at hs44
  have hp8_4_4 := truncLow24S_word hNL hs44.2.1 (fun r hr => hs44.2.2 (L + r) (by omega))
  obtain ⟨hr9, hblks⟩ := mapOk_eq_true hok
  set c9 := (add24Safe2 (mkMask24_48 ((96 * 65536) / 2)) [truncLow24S (96 * 65536) (mulHighN L w0 w8), truncLow24S (96 * 65536) (mulHighN L w1 w7), truncLow24S (96 * 65536) (mulHighN L w2 w6), truncLow24S (96 * 65536) (mulHighN L w3 w5), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w0) (truncLow24S (96 * 65536) w9), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w1) (truncLow24S (96 * 65536) w8), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w2) (truncLow24S (96 * 65536) w7), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w3) (truncLow24S (96 * 65536) w6), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w4) (truncLow24S (96 * 65536) w5)] [truncLow24S (96 * 65536) p44.2]).2
  rw [add24Safe2_eq] at hr9
  rw [show ([truncLow24S (96 * 65536) (mulHighN L w0 w8), truncLow24S (96 * 65536) (mulHighN L w1 w7), truncLow24S (96 * 65536) (mulHighN L w2 w6), truncLow24S (96 * 65536) (mulHighN L w3 w5), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w0) (truncLow24S (96 * 65536) w9), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w1) (truncLow24S (96 * 65536) w8), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w2) (truncLow24S (96 * 65536) w7), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w3) (truncLow24S (96 * 65536) w6), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w4) (truncLow24S (96 * 65536) w5)] ++ [truncLow24S (96 * 65536) (mulHighN L w0 w8), truncLow24S (96 * 65536) (mulHighN L w1 w7), truncLow24S (96 * 65536) (mulHighN L w2 w6), truncLow24S (96 * 65536) (mulHighN L w3 w5), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w0) (truncLow24S (96 * 65536) w9), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w1) (truncLow24S (96 * 65536) w8), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w2) (truncLow24S (96 * 65536) w7), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w3) (truncLow24S (96 * 65536) w6), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w4) (truncLow24S (96 * 65536) w5)] ++ [truncLow24S (96 * 65536) p44.2]) = [truncLow24S (96 * 65536) (mulHighN L w0 w8), truncLow24S (96 * 65536) (mulHighN L w1 w7), truncLow24S (96 * 65536) (mulHighN L w2 w6), truncLow24S (96 * 65536) (mulHighN L w3 w5), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w0) (truncLow24S (96 * 65536) w9), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w1) (truncLow24S (96 * 65536) w8), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w2) (truncLow24S (96 * 65536) w7), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w3) (truncLow24S (96 * 65536) w6), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w4) (truncLow24S (96 * 65536) w5), truncLow24S (96 * 65536) (mulHighN L w0 w8), truncLow24S (96 * 65536) (mulHighN L w1 w7), truncLow24S (96 * 65536) (mulHighN L w2 w6), truncLow24S (96 * 65536) (mulHighN L w3 w5), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w0) (truncLow24S (96 * 65536) w9), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w1) (truncLow24S (96 * 65536) w8), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w2) (truncLow24S (96 * 65536) w7), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w3) (truncLow24S (96 * 65536) w6), mulLowN (96 * 65536) (truncLow24S (96 * 65536) w4) (truncLow24S (96 * 65536) w5), truncLow24S (96 * 65536) p44.2] from rfl] at hr9
  have h2L_9 : 2 * ((96 * 65536) / 2) = (96 * 65536) := by decide
  have hfs_9 := add24SafeList_spec (M0 := ((96 * 65536) / 2)) _ [fun r => hsub (fk 2) (fk 2) L 0 8 (L + r), fun r => hsub (fk 2) (fk 2) L 1 7 (L + r), fun r => hsub (fk 2) (fk 2) L 2 6 (L + r), fun r => hsub (fk 2) (fk 2) L 3 5 (L + r), fun r => hsub (fk 2) (fk 2) L 0 9 r, fun r => hsub (fk 2) (fk 2) L 1 8 r, fun r => hsub (fk 2) (fk 2) L 2 7 r, fun r => hsub (fk 2) (fk 2) L 3 6 r, fun r => hsub (fk 2) (fk 2) L 4 5 r, fun r => hsub (fk 2) (fk 2) L 0 8 (L + r), fun r => hsub (fk 2) (fk 2) L 1 7 (L + r), fun r => hsub (fk 2) (fk 2) L 2 6 (L + r), fun r => hsub (fk 2) (fk 2) L 3 5 (L + r), fun r => hsub (fk 2) (fk 2) L 0 9 r, fun r => hsub (fk 2) (fk 2) L 1 8 r, fun r => hsub (fk 2) (fk 2) L 2 7 r, fun r => hsub (fk 2) (fk 2) L 3 6 r, fun r => hsub (fk 2) (fk 2) L 4 5 r, fun r => hsub (fk 2) (fk 2) L 4 4 (L + r)] c9 (by decide) (by rw [h2L_9]; exact (List.Forall₂.cons ⟨hp8_0_8, fun r hr => hp_0_8 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp8_1_7, fun r hr => hp_1_7 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp8_2_6, fun r hr => hp_2_6 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp8_3_5, fun r hr => hp_3_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hl9_0_9, fun r hr => hp_0_9 r (by omega)⟩ (List.Forall₂.cons ⟨hl9_1_8, fun r hr => hp_1_8 r (by omega)⟩ (List.Forall₂.cons ⟨hl9_2_7, fun r hr => hp_2_7 r (by omega)⟩ (List.Forall₂.cons ⟨hl9_3_6, fun r hr => hp_3_6 r hr⟩ (List.Forall₂.cons ⟨hl9_4_5, fun r hr => hp_4_5 r hr⟩ (List.Forall₂.cons ⟨hp8_0_8, fun r hr => hp_0_8 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp8_1_7, fun r hr => hp_1_7 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp8_2_6, fun r hr => hp_2_6 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hp8_3_5, fun r hr => hp_3_5 (L + r) (by omega)⟩ (List.Forall₂.cons ⟨hl9_0_9, fun r hr => hp_0_9 r (by omega)⟩ (List.Forall₂.cons ⟨hl9_1_8, fun r hr => hp_1_8 r (by omega)⟩ (List.Forall₂.cons ⟨hl9_2_7, fun r hr => hp_2_7 r (by omega)⟩ (List.Forall₂.cons ⟨hl9_3_6, fun r hr => hp_3_6 r hr⟩ (List.Forall₂.cons ⟨hl9_4_5, fun r hr => hp_4_5 r hr⟩ (List.Forall₂.cons ⟨hp8_4_4, fun r hr => hs44.2.2 (L + r) (by omega)⟩ List.Forall₂.nil)))))))))))))))))))) hr9
  rw [h2L_9] at hfs_9
  have heq_9 : ∀ r < (96 * 65536), listFunSum [fun r => hsub (fk 2) (fk 2) L 0 8 (L + r), fun r => hsub (fk 2) (fk 2) L 1 7 (L + r), fun r => hsub (fk 2) (fk 2) L 2 6 (L + r), fun r => hsub (fk 2) (fk 2) L 3 5 (L + r), fun r => hsub (fk 2) (fk 2) L 0 9 r, fun r => hsub (fk 2) (fk 2) L 1 8 r, fun r => hsub (fk 2) (fk 2) L 2 7 r, fun r => hsub (fk 2) (fk 2) L 3 6 r, fun r => hsub (fk 2) (fk 2) L 4 5 r, fun r => hsub (fk 2) (fk 2) L 0 8 (L + r), fun r => hsub (fk 2) (fk 2) L 1 7 (L + r), fun r => hsub (fk 2) (fk 2) L 2 6 (L + r), fun r => hsub (fk 2) (fk 2) L 3 5 (L + r), fun r => hsub (fk 2) (fk 2) L 0 9 r, fun r => hsub (fk 2) (fk 2) L 1 8 r, fun r => hsub (fk 2) (fk 2) L 2 7 r, fun r => hsub (fk 2) (fk 2) L 3 6 r, fun r => hsub (fk 2) (fk 2) L 4 5 r, fun r => hsub (fk 2) (fk 2) L 4 4 (L + r)] r = (fk 4) (L * 9 + r) := by
    intro r hr; have hrL : r < L := lt_of_lt_of_le hr (by decide : (96 * 65536) ≤ L)
    rw [hconv_eq, conv_chunk_decomp_hsub (by decide : 0 < L) (fk 2) (fk 2) 9 hrL]
    dsimp only [listFunSum]
    rw [if_neg (by decide : (9 : ℕ) ≠ 0)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub]
    try simp only [hsub_sym (fk 2) L 5 4 r, hsub_sym (fk 2) L 6 3 r, hsub_sym (fk 2) L 7 2 r, hsub_sym (fk 2) L 8 1 r, hsub_sym (fk 2) L 9 0 r, hsub_sym (fk 2) L 5 3 (L + r), hsub_sym (fk 2) L 6 2 (L + r), hsub_sym (fk 2) L 7 1 (L + r), hsub_sym (fk 2) L 8 0 (L + r)]
    generalize hsub (fk 2) (fk 2) L = H_sub; try ring
  have hc9 : Prefix24 (96 * 65536) L (fk 4) 9 c9 := ⟨hfs_9.1.trans (word_congr heq_9), fun r hr => by rw [← heq_9 r hr]; exact hfs_9.2 r hr⟩
  exact ⟨c9, hc9, hblks⟩

theorem f4_st4_valid : M847f.StreamProfile.Stream24.Valid (fk 4) ⟨65536, st4Base, st4_67_blks.val ++ f4_st4_tail.val.2⟩ ∧ (st4_67_blks.val ++ f4_st4_tail.val.2).length = 860 := by
  have hp := ok_cb_f4_pairs.down; simp only [Bool.and_eq_true] at hp
  have hp48 := ok_cb_f4_48.down; simp only [Bool.and_eq_true] at hp48
  have hpp := ok_cb_f4_c9_pref.down; simp only [Bool.and_eq_true] at hpp
  have hok8 : computeF4C8 (mkMask24_48 (L / 2)) f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 = (true, f4_c8_blks.val.2) :=
    (congrArg (fun m => computeF4C8 m f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8) cachedM24L.property.symm).trans ((dropSeq2 f4_c8_blks.property).symm.trans (prod_true_eq rfl))
  obtain ⟨c8, hc8, hblks8⟩ := computeF4C8_sound f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v f2_7_v f2_8_v (pair_sub_bound_lim (2 ^ 48) (by decide) f2_4_ppq.1 f2_4_ppq.1 hp48.1.1) (pair_sub_bound_coarsen8 (by decide) f2_0_ppq.1 f2_7_ppq.1 hp.1.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 f2_6_ppq.1 hp.1.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 f2_5_ppq.1 hp.1.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_3_ppq.1 f2_4_ppq.1 hp.1.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_0_ppq.1 f2_8_ppq.1 hp.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 f2_7_ppq.1 hp.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 f2_6_ppq.1 hp.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_3_ppq.1 f2_5_ppq.1 hp.1.1.1.2) hok8
  have hok9 : computeF4C9 (mkMask24_48 (L / 2)) (mkMask24_48 ((96 * 65536) / 2)) f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 = (true, f4_c9_blks.val.2) :=
    (congrArg₂ (fun mL mN => computeF4C9 mL mN f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9) cachedM24L.property.symm m24F4C9.property.symm).trans ((dropSeq2 f4_c9_blks.property).symm.trans (prod_true_eq rfl))
  obtain ⟨c9, hc9, hblks9⟩ := computeF4C9_sound f2_0_v f2_1_v f2_2_v f2_3_v f2_4_v f2_5_v f2_6_v f2_7_v f2_8_v f2_9_v (pair_sub_bound_lim (2 ^ 48) (by decide) f2_4_ppq.1 f2_4_ppq.1 hp48.1.1) (fun k hk => pair_sub_bound_prefix_lim (2 ^ 24) 48 (by decide) (by decide) f2_3_ppq.1 f2_6_ppq.1 hpp.1 k (lt_of_lt_of_le hk (by decide : (96 * 65536) ≤ 48 * LP))) (fun k hk => pair_sub_bound_prefix_lim (2 ^ 24) 48 (by decide) (by decide) f2_4_ppq.1 f2_5_ppq.1 hpp.2 k (lt_of_lt_of_le hk (by decide : (96 * 65536) ≤ 48 * LP))) (pair_sub_bound_coarsen8 (by decide) f2_0_ppq.1 f2_8_ppq.1 hp.1.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 f2_7_ppq.1 hp.1.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 f2_6_ppq.1 hp.1.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_3_ppq.1 f2_5_ppq.1 hp.1.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_0_ppq.1 f2_9_ppq.1 hp.1.1.2) (pair_sub_bound_coarsen8 (by decide) f2_1_ppq.1 f2_8_ppq.1 hp.1.2) (pair_sub_bound_coarsen8 (by decide) f2_2_ppq.1 f2_7_ppq.1 hp.2) hok9
  have hlist : st4_67_blks.val ++ f4_st4_tail.val.2 = (M847f.StreamProfile.splitRange24 65536 184 132 f4_6 ++ M847f.StreamProfile.splitRange24 65536 0 316 f4_7) ++ (M847f.StreamProfile.splitRange24 65536 0 316 c8 ++ M847f.StreamProfile.splitRange24 65536 0 96 c9) :=
    congrArg₂ (· ++ ·) (dropSeq2 st4_67_blks.property) (congrArg₂ (· ++ ·) hblks8 hblks9)
  have hs := stream24_valid_of_4_pref (f := fk 4) (chunkLen := L) (nBlks := 316) (c := 6) (blockBins := 65536) (startBlk := 184) (n1 := 132) (n4 := 96) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) f4_6_v f4_7_v hc8 hc9
  have hbase : L * 6 + 184 * 65536 = st4Base := by dsimp [st4Base]; ring
  dsimp only at hs; rw [hbase, ← hlist] at hs; exact hs


end M847f.Exec2
end
