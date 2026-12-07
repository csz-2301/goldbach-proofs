import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M32Stage2B04C01
import Conjectures.Cuts.Task784adf3ee775545957178eba.M33Stage2B04C02

noncomputable section

namespace T784G4.Stage2
section ShortBridge
open Finset T784G4.Const T784G4.Spec T784.DeMoivreJensen
open scoped BigOperators Polynomial
theorem R_cert_le_shortRampSum (sm : SplitMap) (U : ℕ) (hU : jMin ≤ U) :
    R_cert sm U ≤ shortRampSum U := by
  have h840M : (0 : ℝ) < (commonScale : ℝ) * (M : ℝ) := by norm_num [commonScale, M]
  unfold R_cert
  rw [div_le_iff₀ h840M]
  have hexpand : shortRampSum U * ((commonScale : ℝ) * (M : ℝ)) =
      ∑ k ∈ range 8, (-1 : ℝ) ^ k * ((commonScale : ℝ) / ((k : ℝ) + 1)) *
        ∑ vec : Fin (k + 1) → Atom B,
          (∑ i : Fin (k + 1), (M : ℝ) * Real.log (atomVal (vec i) : ℝ)) *
            ramp (U : ℝ) (L : ℝ) (∑ i : Fin (k + 1), (M : ℝ) * Real.log (atomVal (vec i) : ℝ)) := by
    unfold shortRampSum
    rw [Finset.sum_mul]
    have hswap :
        ∑ n ∈ range (node U + 1),
          (∑ k ∈ range 8, (-1 : ℝ) ^ k / ((k : ℝ) + 1) * Real.log (n : ℝ) *
            (T784.LogSplit.atoms B ^ (k + 1)) n) *
            ramp (U : ℝ) (L : ℝ) ((M : ℝ) * Real.log (n : ℝ)) *
            ((commonScale : ℝ) * (M : ℝ)) =
        ∑ k ∈ range 8, (-1 : ℝ) ^ k * ((commonScale : ℝ) / ((k : ℝ) + 1)) * (M : ℝ) *
          (∑ n ∈ range (node U + 1),
            Real.log (n : ℝ) * (T784.LogSplit.atoms B ^ (k + 1)) n *
              ramp (U : ℝ) (L : ℝ) ((M : ℝ) * Real.log (n : ℝ))) := by
      trans (∑ n ∈ range (node U + 1), ∑ k ∈ range 8,
          (-1 : ℝ) ^ k * ((commonScale : ℝ) / ((k : ℝ) + 1)) * (M : ℝ) *
            (Real.log (n : ℝ) * (T784.LogSplit.atoms B ^ (k + 1)) n *
              ramp (U : ℝ) (L : ℝ) ((M : ℝ) * Real.log (n : ℝ))))
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum]
    rw [hswap]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [atoms_pow_ramp_sum (k + 1) (by omega) U]
    have hMne : (M : ℝ) ≠ 0 := by norm_num [M]
    field_simp [hMne]
  rw [hexpand]
  have h8 : ∀ F : ℕ → ℝ, ∑ k ∈ range 8, F k =
      F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 + F 7 := by
    intro F
    simp [Finset.sum_range_succ]
  rw [h8]
  have h1 := k1_exact_lower sm U hU
  have h2 := evenK_upper_bound sm 2 (by norm_num) (by norm_num) U hU
  have h3 := oddK_lower_bound sm 3 (by norm_num) (by norm_num) U hU
  have h4 := evenK_upper_bound sm 4 (by norm_num) (by norm_num) U hU
  have h5 := oddK_lower_bound sm 5 (by norm_num) (by norm_num) U hU
  have h6 := evenK_upper_bound sm 6 (by norm_num) (by norm_num) U hU
  have h7 := oddK_lower_bound sm 7 (by norm_num) (by norm_num) U hU
  have h8b := evenK_upper_bound sm 8 (by norm_num) (by norm_num) U hU
  unfold R_cert_scaled cK commonScale
  norm_num
  linarith [h1, h2, h3, h4, h5, h6, h7, h8b]

end ShortBridge
end T784G4.Stage2
namespace T784G4.Stage2
section Band4SoundB
open Finset Polynomial T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem computeBand4_sound (hok : computeBand4.ok4 = true) : Band4Sound computeBand4 := by
  revert hok
  refine b4_elim_aux (fun z => z.ok4 = true → Band4Sound z) ?_
  intro x y hx hy hok
  have hok_split := packBase_ok4_split y x.ok hok
  obtain ⟨hc2_0_lt, hc2_1_lt, hc4_0_lt, hc4_1_lt, hc2_0, hc2_1, hc4_0, hc4_1⟩ :=
    computeBand4_c24_sound (hx ▸ hok_split.1)
  rw [← hx] at hc2_0 hc2_1 hc4_0 hc4_1
  obtain ⟨h60_lt, h61_lt, hc6_0, hc6_1, h70_lt, h71_lt, hc7_0, hc7_1, h80_lt, hc8_0⟩ :=
    computeBand4_c678_sound x hc2_0_lt hc2_1_lt hc4_0_lt hc4_1_lt hc2_0 hc2_1 hc4_0 hc4_1 (hy ▸ hok_split.2)
  rw [← hy] at hc6_0 hc6_1 hc7_0 hc7_1 hc8_0
  exact computeBand4_packBase_sound y x.ok
    h60_lt h61_lt hc6_0 hc6_1 h70_lt h71_lt hc7_0 hc7_1 h80_lt hc8_0 hok

end Band4SoundB
end T784G4.Stage2
namespace T784G4.Stage2
section Band2SoundB1
open Finset Polynomial T784G4 T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem computeBand2_k2_sound_aux (x0 x1 x2 x3 : ℕ)
    (hx0 : x0 = word (2 ^ 48) L2h (fun i => (poly2 Stage1.splitMap).coeff i))
    (hx1 : x1 = word (2 ^ 48) L2h (fun i => (poly2 Stage1.splitMap).coeff (L2h + i)))
    (hx2 : x2 = word (2 ^ 48) L2h (fun i => (poly2 Stage1.splitMap).coeff (2 * L2h + i)))
    (hx3 : x3 = word (2 ^ 48) L2h (fun i => (poly2 Stage1.splitMap).coeff (3 * L2h + i)))
    (m0 m1 m2 m3 m4 m5 : Bool × ℕ × ℕ) (a2_1 a2_2a a2_2 a2_3a a2_3b a2_3 : Bool × ℕ)
    (hm0 : m0 = certPair48 316 true x0 x0)
    (hm1 : m1 = certPair48 316 false x0 x1)
    (hm2 : m2 = certPair48 316 false x0 x2)
    (hm3 : m3 = certPair48 110 false x0 x3)
    (hm4 : m4 = certPair48 316 true x1 x1)
    (hm5 : m5 = certPair48 110 false x1 x2)
    (ha1 : a2_1 = certAdd2W 48 316 m0.2.2 m1.2.1)
    (ha2a : a2_2a = certAdd2W 48 316 m4.2.1 m1.2.2)
    (ha2 : a2_2 = certAdd2W 48 316 a2_2a.2 m2.2.1)
    (ha3a : a2_3a = certAdd2W 48 110 m4.2.2 m2.2.2)
    (ha3b : a2_3b = certAdd2W 48 110 a2_3a.2 m3.2.1)
    (ha3 : a2_3 = certAdd2W 48 110 a2_3b.2 m5.2.1)
    (hok : (m0.1 && m1.1 && m2.1 && m3.1 && m4.1 && m5.1 &&
        a2_1.1 && a2_2a.1 && a2_2.1 && a2_3a.1 && a2_3b.1 && a2_3.1) = true) :
    S2B2C4Spec 2 (S2B2C4.mk (m0.1 && m1.1 && m2.1 && m3.1 && m4.1 && m5.1 &&
        a2_1.1 && a2_2a.1 && a2_2.1 && a2_3a.1 && a2_3b.1 && a2_3.1)
      m0.2.1 a2_1.2 a2_2.2 a2_3.2) := by
  have hoks := b2_and12 hok
  have hhat2_lt : ∀ c, hat2 Stage1.splitMap.h1 c < 2 ^ 48 :=
    fun c => (b2_hat2_lt_16 Stage1.splitMap c).trans (by norm_num)
  have hp2_lt : ∀ c, (poly2 Stage1.splitMap).coeff c < 2 ^ 48 :=
    fun c => by rw [b2_poly2_coeff_eq]; exact hhat2_lt c
  have hx3_tr : Nat.land x3 (onesMask (Nat.mul 48 (110 * R))) =
      word (2 ^ 48) (110 * R) (fun i => (poly2 Stage1.splitMap).coeff (3 * L2h + i)) :=
    b2_trunc_aux L2h (110 * R) (by decide) x3 _ (fun i _ => hp2_lt _) hx3
  have hm3' : m3 = certPair48 110 false x0 (Nat.land x3 (onesMask (Nat.mul 48 (110 * R)))) :=
    hm3.trans (b2_certPair48_mask_r 110 false x0 x3)
  exact sqr4_chunks48 (poly2 Stage1.splitMap) x0 x1 x2 (Nat.land x3 (onesMask (Nat.mul 48 (110 * R))))
    (fun i _ => hp2_lt _) (fun i _ => hp2_lt _) (fun i _ => hp2_lt _) (fun i _ => hp2_lt _)
    hx0 hx1 hx2 hx3_tr m0 m1 m2 m3 m4 m5 hm0 hm1 hm2 hm3' hm4 hm5
    a2_1 a2_2a a2_2 a2_3a a2_3b a2_3 ha1 ha2a ha2 ha3a ha3b ha3 hoks

theorem computeBand2_k4_sound_aux (k2 : S2B2C4) (hk2 : S2B2C4Spec 2 k2)
    (m6 m7 m8 m9 m10 m11 : Bool × ℕ × ℕ) (a4_1 a4_2a a4_2 a4_3a a4_3b a4_3 : Bool × ℕ)
    (hm6 : m6 = certPair48 316 true k2.c0 k2.c0)
    (hm7 : m7 = certPair48 316 false k2.c0 k2.c1)
    (hm8 : m8 = certPair48 316 false k2.c0 k2.c2)
    (hm9 : m9 = certPair48 110 false k2.c0 k2.c3)
    (hm10 : m10 = certPair48 316 true k2.c1 k2.c1)
    (hm11 : m11 = certPair48 110 false k2.c1 k2.c2)
    (ha1 : a4_1 = certAdd2W 48 316 m6.2.2 m7.2.1)
    (ha2a : a4_2a = certAdd2W 48 316 m10.2.1 m7.2.2)
    (ha2 : a4_2 = certAdd2W 48 316 a4_2a.2 m8.2.1)
    (ha3a : a4_3a = certAdd2W 48 110 m10.2.2 m8.2.2)
    (ha3b : a4_3b = certAdd2W 48 110 a4_3a.2 m9.2.1)
    (ha3 : a4_3 = certAdd2W 48 110 a4_3b.2 m11.2.1)
    (hok : (m6.1 && m7.1 && m8.1 && m9.1 && m10.1 && m11.1 &&
        a4_1.1 && a4_2a.1 && a4_2.1 && a4_3a.1 && a4_3b.1 && a4_3.1) = true) :
    S2B2C4Spec 4 (S2B2C4.mk (m6.1 && m7.1 && m8.1 && m9.1 && m10.1 && m11.1 &&
        a4_1.1 && a4_2a.1 && a4_2.1 && a4_3a.1 && a4_3b.1 && a4_3.1)
      m6.2.1 a4_1.2 a4_2.2 a4_3.2) := by
  have hoks := b2_and12 hok
  rcases hk2 with ⟨h20, h21, h22, h23, hc20, hc21, hc22, hc23⟩
  have h := sqr4_chunks48 (poly2 Stage1.splitMap ^ 2) k2.c0 k2.c1 k2.c2 k2.c3 h20 h21 h22 h23
    hc20 hc21 hc22 hc23 m6 m7 m8 m9 m10 m11 hm6 hm7 hm8 hm9 hm10 hm11
    a4_1 a4_2a a4_2 a4_3a a4_3b a4_3 ha1 ha2a ha2 ha3a ha3b ha3 hoks
  rwa [show (poly2 Stage1.splitMap ^ 2) ^ 2 = poly2 Stage1.splitMap ^ 4 by ring] at h

theorem computeBand2_k5_sound (k4 : S2B2C4) (hk4 : S2B2C4Spec 4 k4)
    (hok : (computeBand2_k5 k4).ok = true) :
    S2B2K5Spec (computeBand2_k5 k4) := by
  refine computeBand2_k5_elim k4 (fun k5 => k5.ok = true → S2B2K5Spec k5) ?_ hok
  intro m12 m13 m14 m15 m16 a5_1 a5_2a a5_2b a5_2c a5_2
    hm12 hm13 hm14 hm15 hm16 ha1 ha2a ha2b ha2c ha2 hok_in
  exact computeBand2_k5_sound_aux k4 hk4 c2h1_48_0 c2h1_48_1 c2h1_48_2
    b2_c2h1_48_0_word b2_c2h1_48_1_word b2_c2h1_48_2_word
    m12 m13 m14 m15 m16 a5_1 a5_2a a5_2b a5_2c a5_2
    hm12 hm13 hm14 hm15 hm16 ha1 ha2a ha2b ha2c ha2 hok_in

end Band2SoundB1
end T784G4.Stage2
namespace T784G4.Stage2
section Band2SoundB2
open Finset Polynomial T784G4 T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem computeBand2_b5_le (k4 : S2B2C4) (k5 : S2B2K5) (w5 : ℕ)
    (h40_lt : ∀ i < L2h, (poly2 Stage1.splitMap ^ 4).coeff i < 2 ^ 48)
    (hc4_0 : k4.c0 = word (2 ^ 48) L2h (fun i => (poly2 Stage1.splitMap ^ 4).coeff i))
    (h51_lt : ∀ i < L2h,
      conv (fun u => (poly2 Stage1.splitMap ^ 4).coeff u) (fun u => (poly2 Stage1.splitMap).coeff (L2h + u)) L2h L2h i +
      conv (fun u => (poly2 Stage1.splitMap ^ 4).coeff (L2h + u)) (fun u => (poly2 Stage1.splitMap).coeff u) L2h L2h i < 2 ^ 48)
    (hc5_1 : k5.c5_1 = word (2 ^ 48) L2h (fun i =>
      conv (fun u => (poly2 Stage1.splitMap ^ 4).coeff u) (fun u => (poly2 Stage1.splitMap).coeff (L2h + u)) L2h L2h i +
      conv (fun u => (poly2 Stage1.splitMap ^ 4).coeff (L2h + u)) (fun u => (poly2 Stage1.splitMap).coeff u) L2h L2h i))
    (h52_lt : ∀ i < 166 * R, fk2 Stage1.splitMap 5 (2 * L2h + i) < 2 ^ 48)
    (hc5_2 : k5.c5_2 = word (2 ^ 48) (166 * R) (fun i => fk2 Stage1.splitMap 5 (2 * L2h + i)))
    (hw5 : ∀ c < winLen2, lane 36 c w5 * 2 ^ 12 ≤ fk2 Stage1.splitMap 5 (winOff5 + c)) :
    (computeBand2_b5 k4 k5 (Nat.sub winOff5 (Nat.mul 2 L2h)) w5 : ℝ) ≤
      (cK 5 : ℝ) * mainOddK Stage1.splitMap 5 jMin := by
  set pre5 := Nat.sub winOff5 (Nat.mul 2 L2h)
  unfold computeBand2_b5
  extract_lets pq_c40 pq_c10 pq5_00 pq5_1 pq5_2
  have hhat2_lt : ∀ c, hat2 Stage1.splitMap.h1 c < 2 ^ 48 :=
    fun c => (b2_hat2_lt_16 Stage1.splitMap c).trans (by norm_num)
  have hp4_0 := pqWordW_sound 48 L2h (by norm_num) (by decide) (by decide) _ h40_lt k4.c0 hc4_0
  have hp_c10 := pqWordW_sound 48 L2h (by norm_num) (by decide) (by decide) _
    (fun i _ => by rw [b2_poly2_coeff_eq]; exact hhat2_lt _) c2h1_48_0 b2_c2h1_48_0_word
  have hp5_00_eq := b2_pqConvPair_eq pq_c40.1 pq_c40.2 pq_c10.1 pq_c10.2
    (fun u => (poly2 Stage1.splitMap ^ 4).coeff u) (fun u => (poly2 Stage1.splitMap).coeff u)
    L2h hp4_0.1 hp4_0.2 hp_c10.1 hp_c10.2
  have hb5_00 := pqBaseTerm_odd_le 5 168 2 25 (5 * off) (2 * L2h)
    (fun j => conv (fun u => (poly2 Stage1.splitMap ^ 4).coeff u) (fun u => (poly2 Stage1.splitMap).coeff u) L2h L2h j) (by norm_num) (by decide)
  rw [← hp5_00_eq.1, ← hp5_00_eq.2] at hb5_00
  have hp5_1 := pqWordW_sound 48 L2h (by norm_num) (by decide) (by decide) _ h51_lt k5.c5_1 hc5_1
  have hb5_1 := pqBaseTerm_odd_le 5 168 2 25 (5 * off + 2 * L2h) L2h
    (fun i =>
      conv (fun u => (poly2 Stage1.splitMap ^ 4).coeff u) (fun u => (poly2 Stage1.splitMap).coeff (L2h + u)) L2h L2h i +
      conv (fun u => (poly2 Stage1.splitMap ^ 4).coeff (L2h + u)) (fun u => (poly2 Stage1.splitMap).coeff u) L2h L2h i)
    (by norm_num) (by decide)
  rw [← hp5_1.1, ← hp5_1.2] at hb5_1
  have hc5_2_tr : Nat.land k5.c5_2 (onesMask (Nat.mul 48 pre5)) =
      word (2 ^ 48) pre5 (fun i => fk2 Stage1.splitMap 5 (2 * L2h + i)) :=
    b2_trunc_aux (166 * R) pre5 (by decide) k5.c5_2 _ h52_lt hc5_2
  have hp5_2 := pqWordW_sound 48 pre5 (by norm_num) (by decide) (by decide) _ (fun i hi => h52_lt i (lt_of_lt_of_le hi (by decide))) _ hc5_2_tr
  have hb5_2 := pqBaseTerm_odd_le 5 168 2 25 (5 * off + 4 * L2h) pre5 (fun i => fk2 Stage1.splitMap 5 (2 * L2h + i)) (by norm_num) (by decide)
  rw [← hp5_2.1, ← hp5_2.2] at hb5_2
  have hb5_ramp := baseRamp48_odd_le Stage1.splitMap 5 2 36 12 winOff5 w5 (Or.inr (Or.inl rfl)) (by decide) (by norm_num) (by decide) (by decide)
    (fun c hc => by simpa [fK] using hw5 c (lt_of_le_of_lt hc (by decide))) (by decide)
  have hsp5 := mainOddK_split_base Stage1.splitMap 5 2 winOff5 (by decide) (by norm_num) (by decide) (by decide)
  have h5_sum := b2_h5_sum_eq pre5 b2_winOff5_sub
  rw [hsp5, mul_add, h5_sum, mul_add, mul_add]
  have hc5 : (cK 5 : ℕ) = 168 := by decide
  have hsh5 : shK 5 = 25 := by decide
  rw [hc5, hsh5] at hb5_ramp
  rw [hc5]; dsimp only [pq5_00, pq5_1, pq5_2]
  change ((pqBaseTerm 5 168 2 25 (5 * off)
        (pqConvPair pq_c40.1 pq_c40.2 pq_c10.1 pq_c10.2).1
        (pqConvPair pq_c40.1 pq_c40.2 pq_c10.1 pq_c10.2).2 false +
      pqBaseTerm 5 168 2 25 (5 * off + 2 * L2h) (pqWordW 48 L2h k5.c5_1).1 (pqWordW 48 L2h k5.c5_1).2 false +
      pqBaseTerm 5 168 2 25 (5 * off + 4 * L2h)
        (pqWordW 48 pre5 (k5.c5_2.land (onesMask (Nat.mul 48 pre5)))).1
        (pqWordW 48 pre5 (k5.c5_2.land (onesMask (Nat.mul 48 pre5)))).2 false +
      baseRamp48 5 168 2 36 12 25 false w5 : ℕ) : ℝ) ≤ _
  push_cast at hb5_00 hb5_1 hb5_2 hb5_ramp ⊢
  linarith [hb5_00, hb5_1, hb5_2, hb5_ramp]

end Band2SoundB2
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K2BSec
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem computeBand1_m2A_sound (hok : computeBand1_m2A.ok = true) :
    M2ASpecP (poly1 T784G4.Stage1.splitMap) computeBand1_m2A := by
  revert hok
  refine computeBand1_m2A_elim (fun a => a.ok = true → M2ASpecP (poly1 T784G4.Stage1.splitMap) a) ?_
  intro m00 m01 m02 m03 m04 m05 m11 m12 hm00 hm01 hm02 hm03 hm04 hm05 hm11 hm12 hok_in
  exact computeBand1_m2A_soundP_aux (poly1 T784G4.Stage1.splitMap)
    (fun i _ => by rw [show i = 0 * L1h + i by ring]; exact h1_36_lt 0 i)
    (fun i _ => by rw [show L1h + i = 1 * L1h + i by ring]; exact h1_36_lt 1 i)
    (fun i _ => h1_36_lt 2 i) (fun i _ => h1_36_lt 3 i)
    (fun i _ => h1_36_lt 4 i) (fun i _ => h1_36_lt 5 i)
    h1_36_0 h1_36_1 h1_36_2 h1_36_3 h1_36_4 h1_36_5
    h1_36_0_word h1_36_1_word h1_36_2_word h1_36_3_word h1_36_4_word h1_36_5_word
    m00 m01 m02 m03 m04 m05 m11 m12 hm00 hm01 hm02 hm03 hm04 hm05 hm11 hm12 hok_in

theorem computeBand1_m2B_sound (hok : computeBand1_m2B.ok = true) :
    M2BSpecP (poly1 T784G4.Stage1.splitMap) computeBand1_m2B := by
  revert hok
  refine computeBand1_m2B_elim (fun b => b.ok = true → M2BSpecP (poly1 T784G4.Stage1.splitMap) b) ?_
  intro m13 m14 m15 m22 m23 m24 m25 m33 m34 hm13 hm14 hm15 hm22 hm23 hm24 hm25 hm33 hm34 hok_in
  exact computeBand1_m2B_soundP_aux (poly1 T784G4.Stage1.splitMap)
    (fun i _ => by rw [show L1h + i = 1 * L1h + i by ring]; exact h1_36_lt 1 i)
    (fun i _ => h1_36_lt 2 i) (fun i _ => h1_36_lt 3 i)
    (fun i _ => h1_36_lt 4 i) (fun i _ => h1_36_lt 5 i)
    h1_36_1 h1_36_2 h1_36_3 h1_36_4 h1_36_5
    h1_36_1_word h1_36_2_word h1_36_3_word h1_36_4_word h1_36_5_word
    m13 m14 m15 m22 m23 m24 m25 m33 m34 hm13 hm14 hm15 hm22 hm23 hm24 hm25 hm33 hm34 hok_in

theorem computeBand1_h2Lo_soundP (P : ℕ[X]) (a : S2B1M2A) (b : S2B1M2B)
    (ha : M2ASpecP P a) (hb : M2BSpecP P b) (hok : (computeBand1_h2Lo a b).1 = true) :
    (∀ c < 5, ∀ i < L1h, (P ^ 2).coeff (c * L1h + i) < 2 ^ 36) ∧
    (computeBand1_h2Lo a b).2.1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff i) ∧
    (computeBand1_h2Lo a b).2.2.1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (L1h + i)) ∧
    (computeBand1_h2Lo a b).2.2.2.1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (2 * L1h + i)) ∧
    (computeBand1_h2Lo a b).2.2.2.2.1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (3 * L1h + i)) ∧
    (computeBand1_h2Lo a b).2.2.2.2.2 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (4 * L1h + i)) := by
  revert hok
  refine computeBand1_h2Lo_elim a b (fun lo => lo.1 = true →
    (∀ c < 5, ∀ i < L1h, (P ^ 2).coeff (c * L1h + i) < 2 ^ 36) ∧
    lo.2.1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff i) ∧
    lo.2.2.1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (L1h + i)) ∧
    lo.2.2.2.1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (2 * L1h + i)) ∧
    lo.2.2.2.2.1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (3 * L1h + i)) ∧
    lo.2.2.2.2.2 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (4 * L1h + i))) ?_
  intro a2_1 a2_2a a2_2 a2_3a a2_3b a2_3 a2_4a a2_4b a2_4c a2_4
    h1 h2a h2 h3a h3b h3 h4a h4b h4c h4 hok'
  rcases ha with ⟨s00, s01, s02, s03, s04, _, s11, s12⟩
  rcases hb with ⟨s13, _, _, s22, _, _, _, _, _⟩
  have ⟨k1, k2a, k2, k3a, k3b, k3, k4a, k4b, k4c, k4⟩ := b1_and10 hok'
  have hLp : 0 < L1h := by decide
  have t1 := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ (fun i hi => s00.1 (L1h + i) (by omega)) (fun i hi => s01.1 i (by omega)) a.m00.2 a.m01.1 s00.2.2 s01.2.1 a2_1 h1 k1
  have t2a := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ (fun i hi => s11.1 i (by omega)) (fun i hi => s01.1 (L1h + i) (by omega)) a.m11.1 a.m01.2 s11.2.1 s01.2.2 a2_2a h2a k2a
  have t2 := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ t2a.1 (fun i hi => s02.1 i (by omega)) a2_2a.2 a.m02.1 t2a.2 s02.2.1 a2_2 h2 k2
  have t3a := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ (fun i hi => s11.1 (L1h + i) (by omega)) (fun i hi => s02.1 (L1h + i) (by omega)) a.m11.2 a.m02.2 s11.2.2 s02.2.2 a2_3a h3a k3a
  have t3b := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ t3a.1 (fun i hi => s03.1 i (by omega)) a2_3a.2 a.m03.1 t3a.2 s03.2.1 a2_3b h3b k3b
  have t3 := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ t3b.1 (fun i hi => s12.1 i (by omega)) a2_3b.2 a.m12.1 t3b.2 s12.2.1 a2_3 h3 k3
  have t4a := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ (fun i hi => s22.1 i (by omega)) (fun i hi => s03.1 (L1h + i) (by omega)) b.m22.1 a.m03.2 s22.2.1 s03.2.2 a2_4a h4a k4a
  have t4b := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ t4a.1 (fun i hi => s12.1 (L1h + i) (by omega)) a2_4a.2 a.m12.2 t4a.2 s12.2.2 a2_4b h4b k4b
  have t4c := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ t4b.1 (fun i hi => s04.1 i (by omega)) a2_4b.2 a.m04.1 t4b.2 s04.2.1 a2_4c h4c k4c
  have t4 := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ t4c.1 (fun i hi => s13.1 i (by omega)) a2_4c.2 b.m13.1 t4c.2 s13.2.1 a2_4 h4 k4
  have f0 : ∀ i < L1h, (P ^ 2).coeff i = conv (fun u => P.coeff u) (fun u => P.coeff u) L1h L1h i :=
    fun i hi => by rw [sq]; exact b1_poly_mul_c0 P P L1h i hLp hi
  have f1 := fun i (hi : i < L1h) => (congrArg (fun Q : ℕ[X] => Q.coeff (L1h + i)) (sq P)).trans (b1_poly_mul_c1_symm P L1h i hLp hi)
  have f2 := fun i (hi : i < L1h) => (congrArg (fun Q : ℕ[X] => Q.coeff (2 * L1h + i)) (sq P)).trans (b1_poly_mul_c2_symm P L1h i hLp hi)
  have f3 := fun i (hi : i < L1h) => (congrArg (fun Q : ℕ[X] => Q.coeff (3 * L1h + i)) (sq P)).trans (b1_poly_mul_c3_symm P L1h i hLp hi)
  have f4 : ∀ i < L1h, (P ^ 2).coeff (4 * L1h + i) = _ := fun i hi => b1_poly_sqr_chunk_4 P L1h i hLp hi
  refine ⟨fun c hc i hi => ?_,
    by rw [s00.2.1]; apply word_congr; intro i hi; exact (f0 i hi).symm,
    by rw [t1.2]; apply word_congr; intro i hi; exact (f1 i hi).symm,
    by rw [t2.2]; apply word_congr; intro i hi; exact (f2 i hi).symm,
    by rw [t3.2]; apply word_congr; intro i hi; exact (f3 i hi).symm,
    by rw [t4.2]; apply word_congr; intro i hi; exact (f4 i hi).symm⟩
  interval_cases c
  · simp only [zero_mul, zero_add]; rw [f0 i hi]; exact s00.1 i (by omega)
  · simp only [one_mul]; rw [f1 i hi]; exact t1.1 i hi
  · rw [f2 i hi]; exact t2.1 i hi
  · rw [f3 i hi]; exact t3.1 i hi
  · rw [f4 i hi]; exact t4.1 i hi

end Band1K2BSec
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K2CSec
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem computeBand1_h2Hi_soundP (P : ℕ[X])
    (hdeg : ∀ j, 6 * L1h ≤ j → P.coeff j = 0)
    (a : S2B1M2A) (b : S2B1M2B) (ha : M2ASpecP P a) (hb : M2BSpecP P b)
    (hok : (computeBand1_h2Hi a b).1 = true) :
    (∀ i < L1h, (P ^ 2).coeff (5 * L1h + i) < 2 ^ 36) ∧
    (∀ i < L1h, (P ^ 2).coeff (6 * L1h + i) < 2 ^ 36) ∧
    (∀ i < 353 * R, (P ^ 2).coeff (7 * L1h + i) < 2 ^ 36) ∧
    (computeBand1_h2Hi a b).2.1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (5 * L1h + i)) ∧
    (computeBand1_h2Hi a b).2.2.1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (6 * L1h + i)) ∧
    (computeBand1_h2Hi a b).2.2.2 = word (2 ^ 36) (353 * R) (fun i => (P ^ 2).coeff (7 * L1h + i)) := by
  revert hok
  refine computeBand1_h2Hi_elim a b (fun hi => hi.1 = true →
    (∀ i < L1h, (P ^ 2).coeff (5 * L1h + i) < 2 ^ 36) ∧
    (∀ i < L1h, (P ^ 2).coeff (6 * L1h + i) < 2 ^ 36) ∧
    (∀ i < 353 * R, (P ^ 2).coeff (7 * L1h + i) < 2 ^ 36) ∧
    hi.2.1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (5 * L1h + i)) ∧
    hi.2.2.1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (6 * L1h + i)) ∧
    hi.2.2.2 = word (2 ^ 36) (353 * R) (fun i => (P ^ 2).coeff (7 * L1h + i))) ?_
  intro a2_5a a2_5b a2_5c a2_5d a2_5 a2_6a a2_6b a2_6c a2_6d a2_6 a2_7a a2_7b a2_7c a2_7
    h5a h5b h5c h5d h5 h6a h6b h6c h6d h6 h7a h7b h7c h7 hok'
  rcases ha with ⟨_, _, _, _, s04, s05, _, _⟩
  rcases hb with ⟨s13, s14, s15, s22, s23, s24, s25, s33, s34⟩
  have ⟨k5a, k5b, k5c, k5d, k5, k6a, k6b, k6c, k6d, k6, k7a, k7b, k7c, k7⟩ := b1_and14 hok'
  have hLp : 0 < L1h := by decide
  have h353 : 353 * R ≤ L1h := Nat.mul_le_mul_right R (by norm_num)
  have t5a := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ (fun i hi => s22.1 (L1h + i) (by omega)) (fun i hi => s04.1 (L1h + i) (by omega)) b.m22.2 a.m04.2 s22.2.2 s04.2.2 a2_5a h5a k5a
  have t5b := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ t5a.1 (fun i hi => s13.1 (L1h + i) (by omega)) a2_5a.2 b.m13.2 t5a.2 s13.2.2 a2_5b h5b k5b
  have t5c := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ t5b.1 (fun i hi => s05.1 i (by omega)) a2_5b.2 a.m05.1 t5b.2 s05.2.1 a2_5c h5c k5c
  have t5d := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ t5c.1 (fun i hi => s14.1 i (by omega)) a2_5c.2 b.m14.1 t5c.2 s14.2.1 a2_5d h5d k5d
  have t5 := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ t5d.1 (fun i hi => s23.1 i (by omega)) a2_5d.2 b.m23.1 t5d.2 s23.2.1 a2_5 h5 k5
  have t6a := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ (fun i hi => s33.1 i (by omega)) (fun i hi => s05.1 (L1h + i) (by omega)) b.m33.1 a.m05.2 s33.2.1 s05.2.2 a2_6a h6a k6a
  have t6b := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ t6a.1 (fun i hi => s14.1 (L1h + i) (by omega)) a2_6a.2 b.m14.2 t6a.2 s14.2.2 a2_6b h6b k6b
  have t6c := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ t6b.1 (fun i hi => s23.1 (L1h + i) (by omega)) a2_6b.2 b.m23.2 t6b.2 s23.2.2 a2_6c h6c k6c
  have t6d := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ t6c.1 (fun i hi => s15.1 i (by omega)) a2_6c.2 b.m15.1 t6c.2 s15.2.1 a2_6d h6d k6d
  have t6 := b1_add2W_of_cert 36 400 L1h L1h L1h (le_refl _) (le_refl _) rfl (le_refl _) (le_refl _) _ _ t6d.1 (fun i hi => s24.1 i (by omega)) a2_6d.2 b.m24.1 t6d.2 s24.2.1 a2_6 h6 k6
  have t7a := b1_add2W_of_cert 36 353 (353 * R) L1h L1h (le_refl _) (by norm_num) rfl h353 h353 _ _ (fun i hi => s33.1 (L1h + i) (by omega)) (fun i hi => s15.1 (L1h + i) (by omega)) b.m33.2 b.m15.2 s33.2.2 s15.2.2 a2_7a h7a k7a
  have t7b := b1_add2W_of_cert 36 353 (353 * R) (353 * R) L1h (le_refl _) (by norm_num) rfl (le_refl _) h353 _ _ t7a.1 (fun i hi => s24.1 (L1h + i) (by omega)) a2_7a.2 b.m24.2 t7a.2 s24.2.2 a2_7b h7b k7b
  have t7c := b1_add2W_of_cert 36 353 (353 * R) (353 * R) (353 * R) (le_refl _) (by norm_num) rfl (le_refl _) (le_refl _) _ _ t7b.1 (fun i hi => s25.1 i (by omega)) a2_7b.2 b.m25.1 t7b.2 s25.2.1 a2_7c h7c k7c
  have t7 := b1_add2W_of_cert 36 353 (353 * R) (353 * R) (353 * R) (le_refl _) (by norm_num) rfl (le_refl _) (le_refl _) _ _ t7c.1 (fun i hi => s34.1 i (by omega)) a2_7c.2 b.m34.1 t7c.2 s34.2.1 a2_7 h7 k7
  have f5 : ∀ i < L1h, (P ^ 2).coeff (5 * L1h + i) = _ := fun i hi => b1_poly_sqr_chunk_5 P L1h i hLp hi
  have f6 : ∀ i < L1h, (P ^ 2).coeff (6 * L1h + i) = _ := fun i hi => b1_poly_sqr_chunk_6 P L1h i hLp hi hdeg
  have f7 : ∀ i < 353 * R, (P ^ 2).coeff (7 * L1h + i) =
      ((((conv (fun u => P.coeff (3 * L1h + u)) (fun u => P.coeff (3 * L1h + u)) L1h L1h (L1h + i) +
          2 * conv (fun u => P.coeff (L1h + u)) (fun u => P.coeff (5 * L1h + u)) L1h L1h (L1h + i)) +
         2 * conv (fun u => P.coeff (2 * L1h + u)) (fun u => P.coeff (4 * L1h + u)) L1h L1h (L1h + i)) +
        2 * conv (fun u => P.coeff (2 * L1h + u)) (fun u => P.coeff (5 * L1h + u)) (353 * R) (353 * R) i) +
       2 * conv (fun u => P.coeff (3 * L1h + u)) (fun u => P.coeff (4 * L1h + u)) (353 * R) (353 * R) i) := by
    intro i hi
    rw [b1_poly_sqr_chunk_7 P L1h i hLp (lt_of_lt_of_le hi h353) hdeg,
      b1_conv_trunc_prefix _ _ L1h (353 * R) i h353 hi,
      b1_conv_trunc_prefix _ _ L1h (353 * R) i h353 hi]
  exact ⟨fun i hi => by rw [f5 i hi]; exact t5.1 i hi,
         fun i hi => by rw [f6 i hi]; exact t6.1 i hi,
         fun i hi => by rw [f7 i hi]; exact t7.1 i hi,
         by rw [t5.2]; apply word_congr; intro i hi; exact (f5 i hi).symm,
         by rw [t6.2]; apply word_congr; intro i hi; exact (f6 i hi).symm,
         by rw [t7.2]; apply word_congr; intro i hi; exact (f7 i hi).symm⟩

end Band1K2CSec
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K3A1
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem computeBand1_m3A_soundP (P : ℕ[X]) (h2 : S2B1H2)
    (h2lt : ∀ c < 7, ∀ i < L1h, (P ^ 2).coeff (c * L1h + i) < 2 ^ 36)
    (hw20 : h2.h0 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff i))
    (hw21 : h2.h1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (L1h + i)))
    (hw22 : h2.h2 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (2 * L1h + i)))
    (hw23 : h2.h3 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (3 * L1h + i)))
    (hw24 : h2.h4 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (4 * L1h + i)))
    (hPlt : ∀ c i, P.coeff (c * L1h + i) < 2 ^ 36)
    (hx0 : h1_36_0 = word (2 ^ 36) L1h (fun i => P.coeff i))
    (hx1 : h1_36_1 = word (2 ^ 36) L1h (fun i => P.coeff (L1h + i)))
    (hx2 : h1_36_2 = word (2 ^ 36) L1h (fun i => P.coeff (2 * L1h + i)))
    (hx3 : h1_36_3 = word (2 ^ 36) L1h (fun i => P.coeff (3 * L1h + i)))
    (hx4 : h1_36_4 = word (2 ^ 36) L1h (fun i => P.coeff (4 * L1h + i)))
    (hx5 : h1_36_5 = word (2 ^ 36) L1h (fun i => P.coeff (5 * L1h + i)))
    (hok : (computeBand1_m3A h2).ok = true) : M3ASpecP P (computeBand1_m3A h2) := by
  revert hok
  refine computeBand1_m3A_elim h2 (fun a => a.ok = true → M3ASpecP P a) ?_
  intro k04 k13 k22 k31 k40 k05 k14 k23 hk04 hk13 hk22 hk31 hk40 hk05 hk14 hk23 hok_in
  exact computeBand1_m3A_soundP_aux P h2 h2lt hw20 hw21 hw22 hw23 hw24
    (fun i _ => by simpa only [Nat.zero_mul, Nat.zero_add] using hPlt 0 i)
    (fun i _ => by simpa only [Nat.one_mul] using hPlt 1 i)
    (fun i _ => hPlt 2 i) (fun i _ => hPlt 3 i) (fun i _ => hPlt 4 i) (fun i _ => hPlt 5 i)
    h1_36_0 h1_36_1 h1_36_2 h1_36_3 h1_36_4 h1_36_5 hx0 hx1 hx2 hx3 hx4 hx5
    k04 k13 k22 k31 k40 k05 k14 k23 hk04 hk13 hk22 hk31 hk40 hk05 hk14 hk23 hok_in

theorem computeBand1_m3B_soundP (P : ℕ[X]) (h2 : S2B1H2)
    (h2lt : ∀ c < 7, ∀ i < L1h, (P ^ 2).coeff (c * L1h + i) < 2 ^ 36)
    (hw21 : h2.h1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (L1h + i)))
    (hw22 : h2.h2 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (2 * L1h + i)))
    (hw23 : h2.h3 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (3 * L1h + i)))
    (hw24 : h2.h4 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (4 * L1h + i)))
    (hw25 : h2.h5 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (5 * L1h + i)))
    (hw26 : h2.h6 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (6 * L1h + i)))
    (hPlt : ∀ c i, P.coeff (c * L1h + i) < 2 ^ 36)
    (hx0 : h1_36_0 = word (2 ^ 36) L1h (fun i => P.coeff i))
    (hx1 : h1_36_1 = word (2 ^ 36) L1h (fun i => P.coeff (L1h + i)))
    (hx2 : h1_36_2 = word (2 ^ 36) L1h (fun i => P.coeff (2 * L1h + i)))
    (hx3 : h1_36_3 = word (2 ^ 36) L1h (fun i => P.coeff (3 * L1h + i)))
    (hx4 : h1_36_4 = word (2 ^ 36) L1h (fun i => P.coeff (4 * L1h + i)))
    (hx5 : h1_36_5 = word (2 ^ 36) L1h (fun i => P.coeff (5 * L1h + i)))
    (hok : (computeBand1_m3B h2).ok = true) : M3BSpecP P (computeBand1_m3B h2) := by
  revert hok
  refine computeBand1_m3B_elim h2 (fun b => b.ok = true → M3BSpecP P b) ?_
  intro k32 k41 k50 k15 k24 k33 k42 k51 k60 hk32 hk41 hk50 hk15 hk24 hk33 hk42 hk51 hk60 hok_in
  exact computeBand1_m3B_soundP_aux P h2 h2lt hw21 hw22 hw23 hw24 hw25 hw26
    (fun i _ => by simpa only [Nat.zero_mul, Nat.zero_add] using hPlt 0 i)
    (fun i _ => by simpa only [Nat.one_mul] using hPlt 1 i)
    (fun i _ => hPlt 2 i) (fun i _ => hPlt 3 i) (fun i _ => hPlt 4 i) (fun i _ => hPlt 5 i)
    h1_36_0 h1_36_1 h1_36_2 h1_36_3 h1_36_4 h1_36_5 hx0 hx1 hx2 hx3 hx4 hx5
    k32 k41 k50 k15 k24 k33 k42 k51 k60 hk32 hk41 hk50 hk15 hk24 hk33 hk42 hk51 hk60 hok_in

end Band1K3A1
end T784G4.Stage2
namespace T784G4.Stage2
section TeleStepA1
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem blk_odd_steps_bound (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (hb1 : Band1Sound b1) (hb2 : Band2Sound b2) (hb4 : Band4Sound b4)
    (b u : ℕ) (hb : b < nStreamBlks) (hu : u < 65536) (hgrid : streamBlk * b + u < nGrid) :
    let w := buildDeltaWins mkS2FusionCtx b1 b2 b4 b
    let p := buildDeltaPrevs b1 b2 b4 b
    let oddMain := buildDeltaOddMain mkS2FusionCtx b1 b2 b4 w p
    ((lane 96 u oddMain : ℕ) : ℝ) ≤
      (cK 3 : ℝ) * (mainOddK T784G4.Stage1.splitMap 3 (w.U0 + u + 1) - mainOddK T784G4.Stage1.splitMap 3 (w.U0 + u)) +
      (cK 5 : ℝ) * (mainOddK T784G4.Stage1.splitMap 5 (w.U0 + u + 1) - mainOddK T784G4.Stage1.splitMap 5 (w.U0 + u)) +
      (cK 7 : ℝ) * (mainOddK T784G4.Stage1.splitMap 7 (w.U0 + u + 1) - mainOddK T784G4.Stage1.splitMap 7 (w.U0 + u)) ∧
    ∃ fO : ℕ → ℕ, oddMain = word (2 ^ 96) 65536 fO ∧ ∀ i < 65536, fO i < 3 * 2 ^ 92 := by
  unfold buildDeltaWins buildDeltaPrevs buildDeltaOddMain; dsimp only
  set r0 := Nat.mul 65536 b; set U0 := Nat.add jMin r0; set base := Nat.sub jMin 48
  set idx1 := Nat.add r0 48; set c2 := Nat.add (Nat.shiftRight r0 1) 24; set c4 := Nat.add (Nat.shiftRight r0 2) 12
  set W3 := sliceFine36To96 mkS2FusionCtx.ms36to96_16 idx1 b1.w3
  set W5 := sliceS2To96 mkS2FusionCtx c2 b2.w5
  set W7 := sliceS4_32To96 mkS2FusionCtx.ms32to96_14 mkS2FusionCtx.msUp4 c4 b4.w7
  set p3 := prev5Fine 36 idx1 U0 b1.w3; set p5 := prev5S2 c2 U0 b2.w5; set p7 := prev5S4 32 c4 U0 b4.w7
  set odd3 := oddMainStep96 mkS2FusionCtx 3 782936746 36 U0 p3.1 p3.2 W3 (scalarOddMCur 3 1 36 base (Nat.sub U0 1) b1.w3)
  set odd5 := oddMainStep96 mkS2FusionCtx 5 28 13 U0 p5.1 p5.2 W5 (scalarOddMCur 5 2 36 base (Nat.sub U0 1) b2.w5)
  set odd7 := oddMainStep96 mkS2FusionCtx 7 20 16 U0 p7.1 p7.2 W7 (scalarOddMCur 7 4 32 base (Nat.sub U0 1) b4.w7)
  have hU0_lo : jMin ≤ U0 := by change jMin ≤ jMin + 65536 * b; omega
  have hU0_hi : U0 + 65536 ≤ 137390000 := by change jMin + 65536 * b + 65536 ≤ 137390000; exact blk_U0_hi b hb
  have hU0_u_lt : U0 + u < jMax := by
    have hgn : jMin + nGrid = jMax := by decide
    unfold streamBlk at hgrid; change jMin + 65536 * b + u < jMax; omega
  have h48 : 48 ≤ jMin := by decide
  have hsl := blk_slices_eq b1 b2 b4 b hb; have hpr := blk_prev5_eq b1 b2 b4 b hb
  have hrf3 : ∀ pos, readFineAt 1 36 (jMin - 48) pos b1.w3 < 2 ^ 36 := fun pos => readFineAt_lt 1 36 _ pos _
  have hrf5 : ∀ pos, readFineAt 2 36 (jMin - 48) pos b2.w5 < 2 ^ 36 := fun pos => readFineAt_lt 2 36 _ pos _
  have hrf7 : ∀ pos, readFineAt 4 32 (jMin - 48) pos b4.w7 < 2 ^ 36 := fun pos => (readFineAt_lt 4 32 _ pos _).trans_le (by norm_num)
  have hbase_eq : base = jMin - 48 := rfl
  have h6U0 : 6 ≤ U0 := by have : 6 ≤ jMin := (by decide); omega
  have hgeU : (jMin - 48) + 5 ≤ U0 - 1 := by omega
  have hodd3 := oddStep_le_at T784G4.Stage1.splitMap 3 782936746 36 pShift3 U0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hU0_lo hU0_hi (by unfold cK pShift3 shK commonScale; norm_num) _ hrf3 u hu
    (fun pos hlo hhi => by
      have hsub : 3 * off + winOff3 = jMin - 48 := by decide
      have hlen : jMin - 48 + winLen1 = jMax + 56 := by decide
      have hs3 : sK 3 = 1 := by decide
      rw [hs3]
      have hc : pos % 1 = 0 ∧ 3 * off ≤ pos ∧ (pos - 3 * off) / 1 < nK 3 :=
        ⟨by omega, by have : 3 * off ≤ jMin - 48 := (by decide); omega, by have : jMax - 3 * off < nK 3 := (by decide); omega⟩
      rw [ite_eq_left hc, readFineAt_of_div 1 36 (jMin - 48) pos b1.w3 (Or.inl rfl) (by omega) (by omega), Nat.div_one]
      have hle := (hb1.2.1 (pos - (jMin - 48)) (by omega)).1
      rw [fK_eq_fk1 T784G4.Stage1.splitMap 3 ((pos - 3 * off) / 1) (by norm_num)]
      rw [show (pos - 3 * off) / 1 = winOff3 + (pos - (jMin - 48)) by omega]; exact Nat.cast_le.mpr hle)
    p3.1 p3.2 W3 (scalarOddMCur 3 1 36 base (Nat.sub U0 1) b1.w3) hpr.2.1.1 hpr.2.1.2 hsl.2.1 (by rw [hbase_eq]; exact scalarOddMCur_eq 3 1 36 (jMin - 48) (U0 - 1) b1.w3 hgeU)
  have hodd5 := oddStep_le_at T784G4.Stage1.splitMap 5 28 13 pShift5 U0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hU0_lo hU0_hi (by unfold cK pShift5 shK commonScale; norm_num) _ hrf5 u hu
    (fun pos hlo hhi => by
      have hsub : 5 * off + 2 * winOff5 = jMin - 48 := by decide
      have hlen : jMax < jMin - 48 + 2 * winLen2 := by decide
      have hs5 : sK 5 = 2 := by decide
      by_cases h2 : pos % 2 = 0
      · rw [hs5]
        have hc : pos % 2 = 0 ∧ 5 * off ≤ pos ∧ (pos - 5 * off) / 2 < nK 5 :=
          ⟨by omega, by have : 5 * off ≤ jMin - 48 := (by decide); omega, by have : jMax - 5 * off < 2 * nK 5 := (by decide); omega⟩
        rw [ite_eq_left hc, readFineAt_of_div 2 36 (jMin - 48) pos b2.w5 (Or.inr (Or.inl rfl)) h2 (by omega)]
        have hle := (hb2.2.1 ((pos - (jMin - 48)) / 2) (by omega)).1
        rw [fK_eq_fk2 T784G4.Stage1.splitMap 5 ((pos - 5 * off) / 2) (by norm_num) (by norm_num)]
        rw [show (pos - 5 * off) / 2 = winOff5 + (pos - (jMin - 48)) / 2 by omega]; exact Nat.cast_le.mpr hle
      · rw [hs5, ite_eq_right (by omega)]; exact readFineAt_of_not_div 2 36 (jMin - 48) pos b2.w5 (Or.inr (Or.inl rfl)) h2)
    p5.1 p5.2 W5 (scalarOddMCur 5 2 36 base (Nat.sub U0 1) b2.w5) hpr.2.2.2.1.1 hpr.2.2.2.1.2 hsl.2.2.2.1 (by rw [hbase_eq]; exact scalarOddMCur_eq 5 2 36 (jMin - 48) (U0 - 1) b2.w5 hgeU)
  have hodd7 := oddStep_le_at T784G4.Stage1.splitMap 7 20 16 pShift7 U0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hU0_lo hU0_hi (by unfold cK pShift7 shK commonScale; norm_num) _ hrf7 u hu
    (fun pos hlo hhi => by
      have hsub : 7 * off + 4 * winOff7 = jMin - 48 := by decide
      have hlen : jMax < jMin - 48 + 4 * winLen4 := by decide
      have hs7 : sK 7 = 4 := by decide
      by_cases h4 : pos % 4 = 0
      · rw [hs7]
        have hc : pos % 4 = 0 ∧ 7 * off ≤ pos ∧ (pos - 7 * off) / 4 < nK 7 :=
          ⟨by omega, by have : 7 * off ≤ jMin - 48 := (by decide); omega, by have : jMax - 7 * off < 4 * nK 7 := (by decide); omega⟩
        rw [ite_eq_left hc, readFineAt_of_div 4 32 (jMin - 48) pos b4.w7 (Or.inr (Or.inr rfl)) h4 (by omega)]
        have hle := (hb4.2.1 ((pos - (jMin - 48)) / 4) (by omega)).1
        rw [fK_eq_fk4 T784G4.Stage1.splitMap 7 ((pos - 7 * off) / 4) (by norm_num) (by norm_num)]
        rw [show (pos - 7 * off) / 4 = winOff7 + (pos - (jMin - 48)) / 4 by omega]; exact Nat.cast_le.mpr hle
      · rw [hs7, ite_eq_right (by omega)]; exact readFineAt_of_not_div 4 32 (jMin - 48) pos b4.w7 (Or.inr (Or.inr rfl)) h4)
    p7.1 p7.2 W7 (scalarOddMCur 7 4 32 base (Nat.sub U0 1) b4.w7) hpr.2.2.2.2.2.1.1 hpr.2.2.2.2.2.1.2 hsl.2.2.2.2.2.1 (by rw [hbase_eq]; exact scalarOddMCur_eq 7 4 32 (jMin - 48) (U0 - 1) b4.w7 hgeU)
  rcases oddStep_word_lt 3 782936746 36 U0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h6U0 hU0_hi _ hrf3
    p3.1 p3.2 W3 (scalarOddMCur 3 1 36 base (Nat.sub U0 1) b1.w3) hpr.2.1.1 hpr.2.1.2 hsl.2.1
    (by rw [hbase_eq]; exact scalarOddMCur_eq 3 1 36 (jMin - 48) (U0 - 1) b1.w3 hgeU) with ⟨fO3, ho3w, hfO3⟩
  rcases oddStep_word_lt 5 28 13 U0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h6U0 hU0_hi _ hrf5
    p5.1 p5.2 W5 (scalarOddMCur 5 2 36 base (Nat.sub U0 1) b2.w5) hpr.2.2.2.1.1 hpr.2.2.2.1.2 hsl.2.2.2.1
    (by rw [hbase_eq]; exact scalarOddMCur_eq 5 2 36 (jMin - 48) (U0 - 1) b2.w5 hgeU) with ⟨fO5, ho5w, hfO5⟩
  rcases oddStep_word_lt 7 20 16 U0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h6U0 hU0_hi _ hrf7
    p7.1 p7.2 W7 (scalarOddMCur 7 4 32 base (Nat.sub U0 1) b4.w7) hpr.2.2.2.2.2.1.1 hpr.2.2.2.2.2.1.2 hsl.2.2.2.2.2.1
    (by rw [hbase_eq]; exact scalarOddMCur_eq 7 4 32 (jMin - 48) (U0 - 1) b4.w7 hgeU) with ⟨fO7, ho7w, hfO7⟩
  have hs := word_sum3_sound odd3 odd5 odd7 fO3 fO5 fO7 ho3w ho5w ho7w hfO3 hfO5 hfO7 u hu
  exact ⟨by change ((lane 96 u ((odd3 + odd5) + odd7) : ℕ) : ℝ) ≤ _; rw [hs.1]; linarith [hodd3, hodd5, hodd7], hs.2⟩

end TeleStepA1
end T784G4.Stage2
namespace T784G4.Stage2
section TeleStepB1
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem blk_even_steps_bound (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (hb1 : Band1Sound b1) (hb2 : Band2Sound b2) (hb4 : Band4Sound b4)
    (b u : ℕ) (hb : b < nStreamBlks) (hu : u < 65536) (hgrid : streamBlk * b + u < nGrid) :
    let w := buildDeltaWins mkS2FusionCtx b1 b2 b4 b
    let p := buildDeltaPrevs b1 b2 b4 b
    let evenMain := buildDeltaEvenMain mkS2FusionCtx b1 b2 b4 w p
    (cK 2 : ℝ) * (mainEvenK T784G4.Stage1.splitMap 2 (w.U0 + u + 1) - mainEvenK T784G4.Stage1.splitMap 2 (w.U0 + u)) +
    (cK 4 : ℝ) * (mainEvenK T784G4.Stage1.splitMap 4 (w.U0 + u + 1) - mainEvenK T784G4.Stage1.splitMap 4 (w.U0 + u)) +
    (cK 6 : ℝ) * (mainEvenK T784G4.Stage1.splitMap 6 (w.U0 + u + 1) - mainEvenK T784G4.Stage1.splitMap 6 (w.U0 + u)) +
    (cK 8 : ℝ) * (mainEvenK T784G4.Stage1.splitMap 8 (w.U0 + u + 1) - mainEvenK T784G4.Stage1.splitMap 8 (w.U0 + u)) ≤
      ((lane 96 u evenMain : ℕ) : ℝ) ∧
    ∃ fE : ℕ → ℕ, evenMain = word (2 ^ 96) 65536 fE ∧ ∀ i < 65536, fE i < 4 * 2 ^ 92 := by
  unfold buildDeltaWins buildDeltaPrevs buildDeltaEvenMain; dsimp only
  set r0 := Nat.mul 65536 b; set U0 := Nat.add jMin r0; set base := Nat.sub jMin 48
  set idx1 := Nat.add r0 48; set c2 := Nat.add (Nat.shiftRight r0 1) 24; set c4 := Nat.add (Nat.shiftRight r0 2) 12
  set W2 := sliceFine32To96 mkS2FusionCtx.ms32to96_16 idx1 b1.w2
  set W4 := sliceS2To96 mkS2FusionCtx c2 b2.w4
  set W6 := sliceS4_36To96 mkS2FusionCtx.ms36to96_14 mkS2FusionCtx.msUp4 c4 b4.w6
  set W8 := sliceK8To96 mkS2FusionCtx U0 b4.w8
  set p2 := prev5Fine 32 idx1 U0 b1.w2; set p4 := prev5S2 c2 U0 b2.w4; set p6 := prev5S4 36 c4 U0 b4.w6
  set p8 := if Nat.ble 136052740 U0 then prev5S4 32 (Nat.shiftRight (Nat.sub U0 136052736) 2) U0 b4.w8 else (0, 0)
  set even2 := evenMainStep96 mkS2FusionCtx 2 70 8 U0 p2.1 p2.2 W2 (scalarEvenMCur 2 1 32 base (Nat.add U0 65536) b1.w2)
  set even4 := evenMainStep96 mkS2FusionCtx 4 35 12 U0 p4.1 p4.2 W4 (scalarEvenMCur 4 2 36 base (Nat.add U0 65536) b2.w4)
  set even6 := evenMainStep96 mkS2FusionCtx 6 391468374 38 U0 p6.1 p6.2 W6 (scalarEvenMCur 6 4 36 base (Nat.add U0 65536) b4.w6)
  set even8 := evenMainStep96 mkS2FusionCtx 8 35 17 U0 p8.1 p8.2 W8 (scalarEvenMCur 8 4 32 136052736 (Nat.add U0 65536) b4.w8)
  have hU0_lo : jMin ≤ U0 := by change jMin ≤ jMin + 65536 * b; omega
  have hU0_hi : U0 + 65536 ≤ 137390000 := by change jMin + 65536 * b + 65536 ≤ 137390000; exact blk_U0_hi b hb
  have hU0_u1_le : U0 + u + 1 ≤ jMax := by
    have hgn : jMin + nGrid = jMax := by decide
    unfold streamBlk at hgrid; change jMin + 65536 * b + u + 1 ≤ jMax; omega
  have h48 : 48 ≤ jMin := by decide
  have hsl := blk_slices_eq b1 b2 b4 b hb; have hpr := blk_prev5_eq b1 b2 b4 b hb
  have hrf2 : ∀ pos, readFineAt 1 32 (jMin - 48) pos b1.w2 < 2 ^ 36 := fun pos => (readFineAt_lt 1 32 _ pos _).trans_le (by norm_num)
  have hrf4 : ∀ pos, readFineAt 2 36 (jMin - 48) pos b2.w4 < 2 ^ 36 := fun pos => readFineAt_lt 2 36 _ pos _
  have hrf6 : ∀ pos, readFineAt 4 36 (jMin - 48) pos b4.w6 < 2 ^ 36 := fun pos => readFineAt_lt 4 36 _ pos _
  have hrf8 : ∀ pos, readFineAt 4 32 136052736 pos b4.w8 < 2 ^ 36 := fun pos => (readFineAt_lt 4 32 _ pos _).trans_le (by norm_num)
  have hbase_eq : base = jMin - 48 := rfl
  have h6U0 : 6 ≤ U0 := by have : 6 ≤ jMin := (by decide); omega
  have heven2 := evenStep_ge_at T784G4.Stage1.splitMap 2 70 8 pShift2 U0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hU0_lo hU0_hi (by unfold cK pShift2 shK commonScale; norm_num) _ hrf2 u hu
    (fun pos hlo hhi _ _ _ => by
      have hsub : 2 * off + winOff2 = jMin - 48 := by decide
      have hlen : jMax < jMin - 48 + winLen1 := by decide
      have hs2 : sK 2 = 1 := by decide
      rw [hs2, readFineAt_of_div 1 32 (jMin - 48) pos b1.w2 (Or.inl rfl) (by omega) (by omega)]; simp only [Nat.div_one]
      have hle := hb1.1 (pos - (jMin - 48)) (by omega)
      rw [fK_eq_fk1 T784G4.Stage1.splitMap 2 (pos - 2 * off) (by norm_num)]
      rw [show pos - 2 * off = winOff2 + (pos - (jMin - 48)) by omega]; exact Nat.cast_le.mpr hle)
    p2.1 p2.2 W2 (scalarEvenMCur 2 1 32 base (Nat.add U0 65536) b1.w2) hpr.1.1 hpr.1.2 hsl.1
    (by rw [hbase_eq]; exact scalarEvenMCur_eq 2 1 32 (jMin - 48) (U0 + 65536) b1.w2)
  have heven4 := evenStep_ge_at T784G4.Stage1.splitMap 4 35 12 pShift4 U0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hU0_lo hU0_hi (by unfold cK pShift4 shK commonScale; norm_num) _ hrf4 u hu
    (fun pos hlo hhi hmod _ _ => by
      have hsub : 4 * off + 2 * winOff4 = jMin - 48 := by decide
      have hlen : jMax < jMin - 48 + 2 * winLen2 := by decide
      have hs4 : sK 4 = 2 := by decide
      rw [hs4] at hmod ⊢
      rw [readFineAt_of_div 2 36 (jMin - 48) pos b2.w4 (Or.inr (Or.inl rfl)) hmod (by omega)]
      have hle := hb2.1 ((pos - (jMin - 48)) / 2) (by omega)
      rw [fK_eq_fk2 T784G4.Stage1.splitMap 4 ((pos - 4 * off) / 2) (by norm_num) (by norm_num)]
      rw [show (pos - 4 * off) / 2 = winOff4 + (pos - (jMin - 48)) / 2 by omega]; exact Nat.cast_le.mpr hle)
    p4.1 p4.2 W4 (scalarEvenMCur 4 2 36 base (Nat.add U0 65536) b2.w4) hpr.2.2.1.1 hpr.2.2.1.2 hsl.2.2.1
    (by rw [hbase_eq]; exact scalarEvenMCur_eq 4 2 36 (jMin - 48) (U0 + 65536) b2.w4)
  have heven6 := evenStep_ge_at T784G4.Stage1.splitMap 6 391468374 38 pShift6 U0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hU0_lo hU0_hi (by unfold cK pShift6 shK commonScale; norm_num) _ hrf6 u hu
    (fun pos hlo hhi hmod _ _ => by
      have hsub : 6 * off + 4 * winOff6 = jMin - 48 := by decide
      have hlen : jMax < jMin - 48 + 4 * winLen4 := by decide
      have hs6 : sK 6 = 4 := by decide
      rw [hs6] at hmod ⊢
      rw [readFineAt_of_div 4 36 (jMin - 48) pos b4.w6 (Or.inr (Or.inr rfl)) hmod (by omega)]
      have hle := hb4.1 ((pos - (jMin - 48)) / 4) (by omega)
      rw [fK_eq_fk4 T784G4.Stage1.splitMap 6 ((pos - 6 * off) / 4) (by norm_num) (by norm_num)]
      rw [show (pos - 6 * off) / 4 = winOff6 + (pos - (jMin - 48)) / 4 by omega]; exact Nat.cast_le.mpr hle)
    p6.1 p6.2 W6 (scalarEvenMCur 6 4 36 base (Nat.add U0 65536) b4.w6) hpr.2.2.2.2.1.1 hpr.2.2.2.2.1.2 hsl.2.2.2.2.1
    (by rw [hbase_eq]; exact scalarEvenMCur_eq 6 4 36 (jMin - 48) (U0 + 65536) b4.w6)
  have heven8 := evenStep_ge_at T784G4.Stage1.splitMap 8 35 17 pShift8 U0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hU0_lo hU0_hi (by unfold cK pShift8 shK commonScale; norm_num) _ hrf8 u hu
    (fun pos hlo hhi hmod hge _ => by
      have h8off : 8 * off = 136052736 := by decide
      have hlen : jMax < 136052736 + 4 * winLen8 := by decide
      have hs8 : sK 8 = 4 := by decide
      rw [hs8] at hmod ⊢; rw [h8off] at hge
      rw [readFineAt_of_div 4 32 136052736 pos b4.w8 (Or.inr (Or.inr rfl)) hmod hge]
      have hle := hb4.2.2.1 ((pos - 136052736) / 4) (by omega)
      rw [fK_eq_fk4 T784G4.Stage1.splitMap 8 ((pos - 8 * off) / 4) (by norm_num) (by norm_num)]
      rw [show (pos - 8 * off) / 4 = (pos - 136052736) / 4 by omega]; exact Nat.cast_le.mpr hle)
    p8.1 p8.2 W8 (scalarEvenMCur 8 4 32 136052736 (Nat.add U0 65536) b4.w8) hpr.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2 hsl.2.2.2.2.2.2
    (scalarEvenMCur_eq 8 4 32 136052736 (U0 + 65536) b4.w8)
  rcases evenStep_word_lt 2 70 8 U0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h6U0 hU0_hi _ hrf2
    p2.1 p2.2 W2 (scalarEvenMCur 2 1 32 base (Nat.add U0 65536) b1.w2) hpr.1.1 hpr.1.2 hsl.1
    (by rw [hbase_eq]; exact scalarEvenMCur_eq 2 1 32 (jMin - 48) (U0 + 65536) b1.w2) with ⟨fE2, he2w, hfE2⟩
  rcases evenStep_word_lt 4 35 12 U0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h6U0 hU0_hi _ hrf4
    p4.1 p4.2 W4 (scalarEvenMCur 4 2 36 base (Nat.add U0 65536) b2.w4) hpr.2.2.1.1 hpr.2.2.1.2 hsl.2.2.1
    (by rw [hbase_eq]; exact scalarEvenMCur_eq 4 2 36 (jMin - 48) (U0 + 65536) b2.w4) with ⟨fE4, he4w, hfE4⟩
  rcases evenStep_word_lt 6 391468374 38 U0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h6U0 hU0_hi _ hrf6
    p6.1 p6.2 W6 (scalarEvenMCur 6 4 36 base (Nat.add U0 65536) b4.w6) hpr.2.2.2.2.1.1 hpr.2.2.2.2.1.2 hsl.2.2.2.2.1
    (by rw [hbase_eq]; exact scalarEvenMCur_eq 6 4 36 (jMin - 48) (U0 + 65536) b4.w6) with ⟨fE6, he6w, hfE6⟩
  rcases evenStep_word_lt 8 35 17 U0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) h6U0 hU0_hi _ hrf8
    p8.1 p8.2 W8 (scalarEvenMCur 8 4 32 136052736 (Nat.add U0 65536) b4.w8) hpr.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2 hsl.2.2.2.2.2.2
    (scalarEvenMCur_eq 8 4 32 136052736 (U0 + 65536) b4.w8) with ⟨fE8, he8w, hfE8⟩
  have hs := word_sum4_sound even2 even4 even6 even8 fE2 fE4 fE6 fE8 he2w he4w he6w he8w hfE2 hfE4 hfE6 hfE8 u hu
  exact ⟨by change _ ≤ ((lane 96 u (((even2 + even4) + even6) + even8) : ℕ) : ℝ); rw [hs.1]; linarith [heven2, heven4, heven6, heven8], hs.2⟩

end TeleStepB1
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFast
open T784G4.Const
open T784G4.Stage2.FusionBridge
def buildDeltaBlkFast (fctx : S2FastCtx) (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (b : ℕ) : Bool × ℕ :=
  let w := buildDeltaWinsFast fctx b1 b2 b4 b
  let p := buildDeltaPrevsFast b1 b2 b4 b
  let oddMain := buildDeltaOddMainFast fctx b1 b2 b4 w p
  let evenMain := buildDeltaEvenMainFast fctx b1 b2 b4 w p
  let penCur := buildDeltaPenCurFast fctx b1 b2 b4 w p
  let penNext := shiftNext1_96_fast (scalarPenAtFast b1 b2 b4 (Nat.add w.U0 65536)) penCur
  let oddRaw := Nat.add oddMain penCur
  let evenRaw := Nat.add evenMain penNext
  finalizeDeltaBlk fctx.ctx b oddRaw evenRaw

end FusionFast
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFastEq
open T784G4.Const
open T784G4.Stage2.FusionBridge
theorem scalarSumLenWin_eq (s w idxBase posMin posMax win len U : ℕ)
    (hlo : Nat.add posMin len ≤ Nat.add U 1) (hhi : U ≤ posMax) :
    scalarSumLenWin s w idxBase (posToC s idxBase posMin) len U
      (sliceWinPos s w idxBase posMin posMax win) =
      scalarSumLen s w idxBase len U win :=
  scalarSumLenWin_go_eq s w idxBase posMin posMax win U len 0 hlo hhi

theorem swarWPrevFast_eq (s w idxBase b U0 W win : ℕ) (hU0 : b ≤ U0) :
    ∀ (cs : List ℕ) (k : ℕ), k + cs.length ≤ b + 1 →
      swarWPrevFast mkS2FastCtx.maskAll
        (fun pos => readFineWin s w idxBase (posToC s idxBase (Nat.sub U0 b))
          (sliceWinPos s w idxBase (Nat.sub U0 b) (Nat.sub U0 1) win) pos) U0 W k cs =
      swarWPrev (fun pos => readFineAt s w idxBase pos win) U0 W k cs := by
  intro cs
  induction cs with
  | nil => intro _ _; rfl
  | cons c rest ih =>
    intro k hkb
    simp only [List.length_cons] at hkb
    unfold swarWPrevFast swarWPrev
    rw [swarShiftPrevWFast_eq s w idxBase b U0 W win k hU0 (by omega),
      ih (Nat.add k 1) (by simp only [nadd_eq]; omega)]

theorem swarWNextFast_eq (s w idxBase U0 W win : ℕ) :
    ∀ (cs : List ℕ), cs.length ≤ 4 →
      swarWNextFast
        (fun pos => readFineWin s w idxBase (posToC s idxBase (Nat.add U0 65536))
          (sliceWinPos s w idxBase (Nat.add U0 65536) (Nat.add U0 65539) win) pos) U0 W cs =
      swarWNext (fun pos => readFineAt s w idxBase pos win) U0 W cs := by
  intro cs
  induction cs with
  | nil => intro _; rfl
  | cons c rest ih =>
    intro hlen
    simp only [List.length_cons] at hlen
    unfold swarWNextFast swarWNext
    rw [swarShiftNextWFast_eq s w idxBase U0 W win rest.length (by omega), ih (by omega)]

theorem scalarPenOddTermFast_eq (shPen slack s w idxBase U win : ℕ) (cs : List ℕ)
    (hU : 48 ≤ U) (hs1 : 1 ≤ s) (hs4 : s ≤ 4) (hcs : cs.length ≤ 2 * s) :
    scalarPenOddTermFast shPen slack s w idxBase U win cs =
      let dmW := scalarWDown s w idxBase (Nat.add U (Nat.sub s 1)) win cs
      let scaled := Nat.mul U (Nat.add dmW slack)
      Nat.shiftRight (Nat.add scaled (Nat.sub (Nat.shiftLeft 1 shPen) 1)) shPen := by
  have hdm := scalarWDownWin_eq s w idxBase (Nat.sub U 4) (Nat.add U 3) win cs (Nat.add U (Nat.sub s 1))
    (by simp only [nadd_eq, nsub_eq]; omega) (by simp only [nadd_eq, nsub_eq]; omega)
  simp only [scalarPenOddTermFast, hdm]; rfl

theorem scalarEvenMCurFast_eq (k s w idxBase U win : ℕ) (hU : 5 ≤ U) :
    scalarEvenMCurFast k s w idxBase U win = scalarEvenMCur k s w idxBase U win := by
  have hgo := scalarEvenMCurFast_go_eq s w idxBase U win hU 6 0 0 (le_refl _)
  simp only [scalarEvenMCurFast, scalarEvenMCur, hgo]

end FusionFastEq
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA4
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem expandChunked_36_eq_linAux (x12 : ℕ) :
    ∀ (rem idx shDst acc : ℕ),
      expandChunkedAux 36 12 20 (masks12to36 20) (onesMask 12582912) 12582912 37748736
        rem (Nat.shiftRight x12 (Nat.mul idx 12582912)) shDst acc =
      linAux 37748736
        (fun i => expandLor (mkLorMasks 36 12 20 0)
          (Nat.land (Nat.shiftRight x12 (Nat.mul i 12582912)) (onesMask 12582912)))
        rem idx shDst acc
  | 0, _, _, _ => rfl
  | rem + 1, idx, shDst, acc => by
    unfold expandChunkedAux linAux
    dsimp only
    have hlt : Nat.land (Nat.shiftRight x12 (Nat.mul idx 12582912)) (onesMask 12582912) <
        2 ^ (12 * 2 ^ 20) := by
      rw [← exp_12582912_eq]
      exact land_onesMask_lt _ 12582912
    have hexp : T784G4.Stage2.MulCert.expandM 36 12 20 (masks12to36 20)
        (Nat.land (Nat.shiftRight x12 (Nat.mul idx 12582912)) (onesMask 12582912)) =
        expandLor (mkLorMasks 36 12 20 0)
          (Nat.land (Nat.shiftRight x12 (Nat.mul idx 12582912)) (onesMask 12582912)) :=
      (lorExpand_eq_mulCert 36 12 20 _ (by norm_num) (by norm_num) hlt).symm
    have hshr : Nat.shiftRight (Nat.shiftRight x12 (Nat.mul idx 12582912)) 12582912 =
        Nat.shiftRight x12 (Nat.mul (Nat.add idx 1) 12582912) := by
      rw [shiftRight_shiftRight_nat]
      exact congrArg (Nat.shiftRight x12) (by
        change idx * 12582912 + 12582912 = (idx + 1) * 12582912; ring)
    rw [hexp, hshr]
    exact expandChunked_36_eq_linAux x12 rem (Nat.add idx 1) (Nat.add shDst 37748736) _

theorem hat2Chunked20Aux_eq_linAux (startFine : ℕ) :
    ∀ (rem idx shDst acc : ℕ),
      hat2Chunked20Aux (masks12to48 20) (mkHatEvenMask2T 48 19) (mkHatMasks 48 19)
        rem (Nat.add startFine (Nat.mul idx 1048576)) shDst acc =
      linAux 25165824
        (c2h1_sub48 (HatBase.rep2T 24 19 (onesMask 12)) (mkLorMasks 48 24 19 0)
          (onesMask (Nat.mul 12 1048576))
          T784G4.Stage1.baseData.h1_0 T784G4.Stage1.baseData.h1_1 T784G4.Stage1.baseData.h1_2
          startFine)
        rem idx shDst acc
  | 0, _, _, _ => rfl
  | rem + 1, idx, shDst, acc => by
    unfold hat2Chunked20Aux linAux
    dsimp only
    let finePos := Nat.add startFine (Nat.mul idx 1048576)
    let prevOdd := if Nat.beq finePos 0 then 0 else sliceFine12 (Nat.sub finePos 1) 1
    have hprev : prevOdd < 2 ^ 12 := by
      dsimp only [prevOdd]
      split_ifs
      · exact Nat.two_pow_pos 12
      · exact sliceFine12_lt _ 1
    have hraw : sliceFine12 finePos 1048576 < 2 ^ (12 * 2 ^ 20) := by
      rw [← exp_12_1048576_eq]
      exact sliceFine12_lt finePos 1048576
    have hblk : hat2Word 48 19 (mkHatEvenMask2T 48 19) (mkHatMasks 48 19) prevOdd
        (expand12to48 20 (masks12to48 20) (sliceFine12 finePos 1048576)) =
        c2h1_sub48 (HatBase.rep2T 24 19 (onesMask 12)) (mkLorMasks 48 24 19 0)
          (onesMask (Nat.mul 12 1048576))
          T784G4.Stage1.baseData.h1_0 T784G4.Stage1.baseData.h1_1 T784G4.Stage1.baseData.h1_2
          startFine idx := by
      unfold c2h1_sub48
      dsimp only
      rw [sliceFine12Param_eq, sliceFine12Param_eq]
      exact (hat2Direct24_expandLor_eq prevOdd _ hprev hraw).symm
    have hpos : Nat.add (Nat.add startFine (Nat.mul idx 1048576)) 1048576 =
        Nat.add startFine (Nat.mul (Nat.add idx 1) 1048576) := by
      change startFine + idx * 1048576 + 1048576 = startFine + (idx + 1) * 1048576
      ring
    rw [hblk, hpos]
    exact hat2Chunked20Aux_eq_linAux startFine rem (Nat.add idx 1) (Nat.add shDst 25165824) _

theorem c4h1_0_comp_eq : c4h1_0_comp = c4h1_60_0 := by
  unfold c4h1_0_comp
  rw [c4h1_chunk60Fast_eq]
  delta c4h1_60_0; rfl

theorem c4h1_1_comp_eq : c4h1_1_comp = c4h1_60_1 := by
  unfold c4h1_1_comp
  rw [c4h1_chunk60Fast_eq]
  delta c4h1_60_1; rfl

end BandFastA4
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA5B
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem certPairFull_spec_36 (rows : ℕ) (hrows : rows ≤ 400) (isSqr : Bool) (A B X dX Y dY : ℕ)
    (hX : X = Nat.land A (mkCertMask 36 rows).maskM) (hdX : dX = dsum0 (2 ^ 36) (rows * R) X)
    (hY : Y = Nat.land B (mkCertMask 36 rows).maskM) (hdY : dY = dsum0 (2 ^ 36) (rows * R) Y)
    (hSqr : isSqr = true → X = Y ∧ dX = dY) :
    let cm := mkCertMask 36 rows
    let r := certPairFull 36 cm isSqr X dX Y dY
    let ref := certPair36 rows isSqr A B
    r.1 = ref.1 ∧ r.2.1 = ref.2.1 ∧ r.2.1 < 2 ^ cm.bits ∧ r.2.2.1 = dsum0 (2 ^ 36) (rows * R) r.2.1 ∧
    r.2.2.2.1 = ref.2.2 ∧ r.2.2.2.1 < 2 ^ cm.bits ∧ r.2.2.2.2 = dsum0 (2 ^ 36) (rows * R) r.2.2.2.1 := by
  have href : certPairRef 36 rows isSqr A B = certPair36 rows isSqr A B := by cases isSqr <;> rfl
  simpa only [href] using certPairFull_spec_gen 36 rows (by norm_num) hrows isSqr A B X dX Y dY hX hdX hY hdY hSqr

theorem certPairFull_spec_48 (rows : ℕ) (hrows : rows ≤ 400) (isSqr : Bool) (A B X dX Y dY : ℕ)
    (hX : X = Nat.land A (mkCertMask 48 rows).maskM) (hdX : dX = dsum0 (2 ^ 48) (rows * R) X)
    (hY : Y = Nat.land B (mkCertMask 48 rows).maskM) (hdY : dY = dsum0 (2 ^ 48) (rows * R) Y)
    (hSqr : isSqr = true → X = Y ∧ dX = dY) :
    let cm := mkCertMask 48 rows
    let r := certPairFull 48 cm isSqr X dX Y dY
    let ref := certPair48 rows isSqr A B
    r.1 = ref.1 ∧ r.2.1 = ref.2.1 ∧ r.2.1 < 2 ^ cm.bits ∧ r.2.2.1 = dsum0 (2 ^ 48) (rows * R) r.2.1 ∧
    r.2.2.2.1 = ref.2.2 ∧ r.2.2.2.1 < 2 ^ cm.bits ∧ r.2.2.2.2 = dsum0 (2 ^ 48) (rows * R) r.2.2.2.1 := by
  have href : certPairRef 48 rows isSqr A B = certPair48 rows isSqr A B := by cases isSqr <;> rfl
  simpa only [href] using certPairFull_spec_gen 48 rows (by norm_num) hrows isSqr A B X dX Y dY hX hdX hY hdY hSqr

theorem certPairFull_spec_60 (rows : ℕ) (hrows : rows ≤ 400) (isSqr : Bool) (A B X dX Y dY : ℕ)
    (hX : X = Nat.land A (mkCertMask 60 rows).maskM) (hdX : dX = dsum0 (2 ^ 60) (rows * R) X)
    (hY : Y = Nat.land B (mkCertMask 60 rows).maskM) (hdY : dY = dsum0 (2 ^ 60) (rows * R) Y)
    (hSqr : isSqr = true → X = Y ∧ dX = dY) :
    let cm := mkCertMask 60 rows
    let r := certPairFull 60 cm isSqr X dX Y dY
    let ref := certPair60 rows isSqr A B
    r.1 = ref.1 ∧ r.2.1 = ref.2.1 ∧ r.2.1 < 2 ^ cm.bits ∧ r.2.2.1 = dsum0 (2 ^ 60) (rows * R) r.2.1 ∧
    r.2.2.2.1 = ref.2.2 ∧ r.2.2.2.1 < 2 ^ cm.bits ∧ r.2.2.2.2 = dsum0 (2 ^ 60) (rows * R) r.2.2.2.1 := by
  have href : certPairRef 60 rows isSqr A B = certPair60 rows isSqr A B := by cases isSqr <;> rfl
  simpa only [href] using certPairFull_spec_gen 60 rows (by norm_num) hrows isSqr A B X dX Y dY hX hdX hY hdY hSqr

theorem certPairLo_spec_36 (rows : ℕ) (hrows : rows ≤ 400) (isSqr : Bool) (A B X dX Y dY : ℕ)
    (hX : X = Nat.land A (mkCertMask 36 rows).maskM) (hdX : dX = dsum0 (2 ^ 36) (rows * R) X)
    (hY : Y = Nat.land B (mkCertMask 36 rows).maskM) (hdY : dY = dsum0 (2 ^ 36) (rows * R) Y)
    (hSqr : isSqr = true → X = Y ∧ dX = dY) :
    let cm := mkCertMask 36 rows
    let m2w := repBin 72 (Nat.mul rows R) (onesMask 36)
    let r := certPairLo 36 cm m2w isSqr X dX Y dY
    let ref := certPair36 rows isSqr A B
    r.1 = ref.1 ∧ r.2 = ref.2.1 ∧ r.2 < 2 ^ cm.bits := by
  have href : certPairRef 36 rows isSqr A B = certPair36 rows isSqr A B := by cases isSqr <;> rfl
  have hsh : Nat.shiftLeft 36 1 = 72 := rfl
  simpa only [href, hsh] using certPairLo_spec_gen 36 rows (by norm_num) hrows isSqr A B X dX Y dY hX hdX hY hdY hSqr

theorem certPairLo_spec_48 (rows : ℕ) (hrows : rows ≤ 400) (isSqr : Bool) (A B X dX Y dY : ℕ)
    (hX : X = Nat.land A (mkCertMask 48 rows).maskM) (hdX : dX = dsum0 (2 ^ 48) (rows * R) X)
    (hY : Y = Nat.land B (mkCertMask 48 rows).maskM) (hdY : dY = dsum0 (2 ^ 48) (rows * R) Y)
    (hSqr : isSqr = true → X = Y ∧ dX = dY) :
    let cm := mkCertMask 48 rows
    let m2w := repBin 96 (Nat.mul rows R) (onesMask 48)
    let r := certPairLo 48 cm m2w isSqr X dX Y dY
    let ref := certPair48 rows isSqr A B
    r.1 = ref.1 ∧ r.2 = ref.2.1 ∧ r.2 < 2 ^ cm.bits := by
  have href : certPairRef 48 rows isSqr A B = certPair48 rows isSqr A B := by cases isSqr <;> rfl
  have hsh : Nat.shiftLeft 48 1 = 96 := rfl
  simpa only [href, hsh] using certPairLo_spec_gen 48 rows (by norm_num) hrows isSqr A B X dX Y dY hX hdX hY hdY hSqr

theorem certPairLo_spec_60 (rows : ℕ) (hrows : rows ≤ 400) (isSqr : Bool) (A B X dX Y dY : ℕ)
    (hX : X = Nat.land A (mkCertMask 60 rows).maskM) (hdX : dX = dsum0 (2 ^ 60) (rows * R) X)
    (hY : Y = Nat.land B (mkCertMask 60 rows).maskM) (hdY : dY = dsum0 (2 ^ 60) (rows * R) Y)
    (hSqr : isSqr = true → X = Y ∧ dX = dY) :
    let cm := mkCertMask 60 rows
    let m2w := repBin 120 (Nat.mul rows R) (onesMask 60)
    let r := certPairLo 60 cm m2w isSqr X dX Y dY
    let ref := certPair60 rows isSqr A B
    r.1 = ref.1 ∧ r.2 = ref.2.1 ∧ r.2 < 2 ^ cm.bits := by
  have href : certPairRef 60 rows isSqr A B = certPair60 rows isSqr A B := by cases isSqr <;> rfl
  have hsh : Nat.shiftLeft 60 1 = 120 := rfl
  simpa only [href, hsh] using certPairLo_spec_gen 60 rows (by norm_num) hrows isSqr A B X dX Y dY hX hdX hY hdY hSqr

end BandFastA5B
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA6
open Finset T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem certAddMask3_of_ok (w rows A B : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400)
    (hok : (certAddMask3 (mkCertMask w rows) A B).1 = true) :
    certAddMask3 (mkCertMask w rows) A B = certAddW w rows A B ∧
    (certAddMask3 (mkCertMask w rows) A B).2 < 2 ^ (mkCertMask w rows).bits := by
  set cm := mkCertMask w rows
  have hA := land_onesMask_lt_a5 A cm.bits
  have hB := land_onesMask_lt_a5 B cm.bits
  have h := certAddClean3_of_ok w rows (Nat.land A cm.maskM) (Nat.land B cm.maskM) hw hrows hA hB hok
  refine ⟨?_, h.2.1⟩
  unfold certAddMask3
  rw [h.1]
  unfold certAddW; simp only []
  have hm : cm.maskM = onesMask (Nat.mul w (Nat.mul rows R)) := rfl
  rw [hm, land_onesMask_idem A _ _ (le_refl _), land_onesMask_idem B _ _ (le_refl _)]

theorem certAddD4_of_ok (w rows A dA B dB : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400)
    (hA : A < 2 ^ (mkCertMask w rows).bits) (hB : B < 2 ^ (mkCertMask w rows).bits)
    (hdA : dA = dsum0 (2 ^ w) (rows * R) A) (hdB : dB = dsum0 (2 ^ w) (rows * R) B)
    (hok : (certAddD4 (mkCertMask w rows) A dA B dB).1 = true) :
    let r := certAddD4 (mkCertMask w rows) A dA B dB
    r.1 = (certAddW w rows A B).1 ∧ r.2.1 = (certAddW w rows A B).2 ∧
    r.2.1 < 2 ^ (mkCertMask w rows).bits ∧ r.2.2 = dsum0 (2 ^ w) (rows * R) r.2.1 := by
  have h := certAddClean3_of_ok w rows A B hw hrows hA hB hok
  unfold certAddD4; dsimp only
  refine ⟨congrArg Prod.fst h.1, congrArg Prod.snd h.1, h.2.1, ?_⟩
  rw [h.2.2, hdA, hdB]; rfl

theorem certAdd2Clean3_of_ok (w rows A B : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400)
    (hA : A < 2 ^ (mkCertMask w rows).bits) (hB : B < 2 ^ (mkCertMask w rows).bits)
    (hok : (certAdd2Clean3 (mkCertMask w rows) A B).1 = true) :
    certAdd2Clean3 (mkCertMask w rows) A B = certAdd2W w rows A B ∧
    (certAdd2Clean3 (mkCertMask w rows) A B).2 < 2 ^ (mkCertMask w rows).bits ∧
    dsum0 (2 ^ w) (rows * R) (certAdd2Clean3 (mkCertMask w rows) A B).2 =
      dsum0 (2 ^ w) (rows * R) A + Nat.shiftLeft (dsum0 (2 ^ w) (rows * R) B) 1 := by
  set cm := mkCertMask w rows
  set L := rows * R
  have hbits : cm.bits = w * L := rfl
  unfold certAdd2Clean3 at hok; dsimp only at hok
  rw [Bool.and_eq_true] at hok
  have htop0 : B &&& MulCert.rep w L (2 ^ (w - 1)) = 0 := by
    have h0 := Nat.eq_of_beq_eq_true hok.1
    rwa [cm_topM_eq w rows hw hrows] at h0
  have hfb : ∀ i < L, HatBase.lane w i B < 2 ^ w := fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos w)
  have hBw : B = MulCert.word (2 ^ w) L (fun i => HatBase.lane w i B) :=
    (word_lane_of_lt w L B (hbits ▸ hB)).symm
  have hfb_half : ∀ i < L, HatBase.lane w i B < 2 ^ (w - 1) := by
    intro i hi
    have htb := congrArg (fun z : ℕ => z.testBit (w * i + (w - 1))) htop0
    rw [Nat.testBit_and,
      MulCert.rep_bit w L (2 ^ (w - 1)) i (w - 1) (by omega)
        (Nat.pow_lt_pow_right (by norm_num) (by omega)) hi (by omega),
      Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at htb
    rw [hBw, MulCert.bit_word hfb hi (by omega)] at htb
    by_contra hge
    have h2w : 2 ^ w = 2 ^ (w - 1) * 2 := by
      conv_lhs => rw [show w = (w - 1) + 1 by omega]
      exact pow_succ 2 (w - 1)
    have hdiv1 : HatBase.lane w i B / 2 ^ (w - 1) = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by have := hfb i hi; omega)
    have htrue : (HatBase.lane w i B).testBit (w - 1) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hdiv1]; decide
    rw [htb] at htrue; exact Bool.noConfusion htrue
  have hB2_eq : Nat.shiftLeft B 1 = Nat.add B B := by
    change B <<< 1 = B + B; rw [Nat.shiftLeft_eq, pow_one]; ring
  have h2w_add : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
    conv_rhs => rw [show w = (w - 1) + 1 by omega]
    rw [pow_succ]; ring
  have hB2_lanes : ∀ i < L, HatBase.lane w i B + HatBase.lane w i B < 2 ^ w := fun i hi => by
    have := hfb_half i hi; omega
  have hB2_w : Nat.shiftLeft B 1 = MulCert.word (2 ^ w) L (fun i => HatBase.lane w i B + HatBase.lane w i B) := by
    rw [hB2_eq]; change B + B = _; conv_lhs => rw [hBw]
    exact MulCert.word_add (2 ^ w) L _ _
  have hB2_lt : Nat.shiftLeft B 1 < 2 ^ cm.bits := by
    rw [hB2_w, hbits]; exact MulCert.word_lt w L _ hB2_lanes
  have hdB_w : dsum0 (2 ^ w) L B = ∑ i ∈ range L, HatBase.lane w i B := by
    conv_lhs => rw [hBw]; exact dsum0_word (2 ^ w) L (Nat.two_pow_pos w) _ hfb
  have hdB2 : dsum0 (2 ^ w) L (Nat.shiftLeft B 1) = dsum0 (2 ^ w) L B + dsum0 (2 ^ w) L B := by
    rw [hB2_w, dsum0_word (2 ^ w) L (Nat.two_pow_pos w) _ hB2_lanes, hdB_w, Finset.sum_add_distrib]
  have hdB_cert : certAddW w rows B B = (true, Nat.shiftLeft B 1) := by
    unfold certAddW; simp only []
    have hBeq : Nat.land B (onesMask (Nat.mul w (Nat.mul rows R))) = B :=
      land_onesMask_of_lt B cm.bits hB
    rw [hBeq, ← hB2_eq]
    have hhi0 : Nat.beq (Nat.shiftRight (Nat.shiftLeft B 1) cm.bits) 0 = true := by
      change ((Nat.shiftLeft B 1) >>> cm.bits == 0) = true
      rw [Nat.shiftRight_eq_div_pow, beq_iff_eq]
      exact Nat.div_eq_of_lt hB2_lt
    have hd4 : dsumChunk4 w cm.m4 cm.d4 (Nat.shiftLeft B 1) =
        Nat.add (dsumChunk4 w cm.m4 cm.d4 B) (dsumChunk4 w cm.m4 cm.d4 B) := by
      change dsumChunk4 w cm.m4 cm.d4 (Nat.shiftLeft B 1) =
        dsumChunk4 w cm.m4 cm.d4 B + dsumChunk4 w cm.m4 cm.d4 B
      rw [cm_dsum4_eq_dsum0 w rows _ hw hrows hB2_lt, cm_dsum4_eq_dsum0 w rows _ hw hrows hB, hdB2]
    have hbeqD : Nat.beq (dsumChunk4 w cm.m4 cm.d4 (Nat.shiftLeft B 1))
        (Nat.add (dsumChunk4 w cm.m4 cm.d4 B) (dsumChunk4 w cm.m4 cm.d4 B)) = true :=
      beq_iff_eq.mpr hd4
    change (Nat.beq (Nat.shiftRight (Nat.shiftLeft B 1) cm.bits) 0 &&
      Nat.beq (dsumChunk4 w cm.m4 cm.d4 (Nat.shiftLeft B 1))
        (Nat.add (dsumChunk4 w cm.m4 cm.d4 B) (dsumChunk4 w cm.m4 cm.d4 B)), Nat.shiftLeft B 1) = _
    rw [hhi0, hbeqD]; rfl
  have hr := certAddClean3_of_ok w rows A (Nat.shiftLeft B 1) hw hrows hA hB2_lt hok.2
  refine ⟨?_, hr.2.1, ?_⟩
  · unfold certAdd2Clean3 certAdd2W; simp only []
    rw [hdB_cert, hok.1, hr.1]
  · have hpair : certAdd2Clean3 cm A B = (Nat.beq (Nat.land B cm.topM) 0 && (certAddClean3 cm A (Nat.shiftLeft B 1)).1, (certAddClean3 cm A (Nat.shiftLeft B 1)).2) := by
      unfold certAdd2Clean3; exact Prod.mk.eta.symm
    rw [hpair, hr.2.2, hdB2]
    change _ = _ + (dsum0 (2 ^ w) L B <<< 1)
    rw [Nat.shiftLeft_eq, pow_one]; ring

end BandFastA6
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastD2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem b1_split_eq_aux (h0 h1 h2_1 h3 h4 h5 : ℕ) :
    computeBand1_finPack h0 h1 h2_1 h3 (computeBand1_k2Pack h0 h1 h2_1 h3 h4 h5).base
      (computeBand1_k3Pack h0 h1 h2_1 h3 h4 h5 (computeBand1_k2Pack h0 h1 h2_1 h3 h4 h5)) =
    computeBand1Fast_aux h0 h1 h2_1 h3 h4 h5 := by
  unfold computeBand1_finPack computeBand1_k3Pack computeBand1_k2Pack
    computeBand1Fast_aux computeBand1_finFast
    computeBand1_k2Fast computeBand1_m2BFast computeBand1_m3BFast mkB1H1_rem
  simp only [Bool.and_assoc]

end BandFastD2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section ExecMat
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
def B4OkProp : Prop := b4_pack.val.ok4 = true

def b4_sync : PLift (b4_pack.val.ok4 = true) := ⟨by decide +kernel⟩

def b2_k2_bar : PLift (b2_k2_pack.val = computeBand2_k2Pack c2h1_0_pack.val c2h1_1_pack.val c2h1_2_pack.val c2h1_3_pack.val ∧ b2_k2_pack.val.base.ok = true) :=
  ⟨⟨b2_k2_pack_eq, b2_k2_sync.down⟩⟩

def b2_k4_sync : PLift (b2_k4_pack.val.base.ok = true) :=
  ⟨by decide +kernel⟩

theorem b2_k4_pack_eq : b2_k4_pack.val = computeBand2_k4Pack b2_k2_pack.val :=
  b2_k4_pack.property.trans (gatedVal_eq True.intro (computeBand2_k4Pack b2_k2_pack.val))

set_option maxHeartbeats 0 in
def b2_k5_pack : { o : S2B2K5 // o = gatedVal True.intro (computeBand2_k5Pack c2h1_0_pack.val c2h1_1_pack.val c2h1_2_pack.val b2_k4_pack.val) } :=
  by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; reduce
    try exact rfl

end ExecMat
end T784G4.Stage2

end
