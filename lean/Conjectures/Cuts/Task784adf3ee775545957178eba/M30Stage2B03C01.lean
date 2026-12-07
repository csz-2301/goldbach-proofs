import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M26Stage2B02C01
import Conjectures.Cuts.Task784adf3ee775545957178eba.M27Stage2B02C02
import Conjectures.Cuts.Task784adf3ee775545957178eba.M28Stage2B02C03
import Conjectures.Cuts.Task784adf3ee775545957178eba.M29Stage2B02C04

noncomputable section

namespace T784G4.Stage2
section ShortBridge
open Finset T784G4.Const T784G4.Spec T784.DeMoivreJensen
open scoped BigOperators Polynomial
theorem sum_wK_eq_tuple_expectation (sm : SplitMap) (k : ℕ) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (G : ℕ → ℝ) :
    ∑ j ∈ range (nK k), G j * wK sm k j =
      ∑ vec : Fin k → Atom B,
        ∑ r ∈ range (k + 1), G ((∑ i : Fin k, binK sm k (vec i)) + r) *
          pbPMF (List.ofFn (fun i : Fin k => thetaK sm k (vec i))) r := by
  simp_rw [wK_eq_pbPMF sm k hk1 hk8, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun vec _ => ?_
  set S := ∑ i : Fin k, binK sm k (vec i)
  have hS_lt : S + k < nK k := by
    have hbin_lt : ∀ i : Fin k, binK sm k (vec i) + 1 < baseN k := by
      intro i
      have hlt := sm.bin_lt (atomVal (vec i)) (atomVal_ge_41 (vec i)) (atomVal_le_B (vec i))
      unfold binK baseN bin2 bin4
      split_ifs <;> omega
    have hsum : S + k ≤ k * baseN k := by
      have h1 : ∑ i : Fin k, (binK sm k (vec i) + 1) ≤ ∑ _i : Fin k, baseN k :=
        Finset.sum_le_sum fun i _ => le_of_lt (hbin_lt i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin] at h1
      simpa [S] using h1
    unfold nK
    omega
  have hfilt : ∑ j ∈ range (nK k), G j * pbPMFAt (binK sm k) (thetaK sm k) vec j =
      ∑ j ∈ (range (nK k)).filter (fun j => S ≤ j ∧ j ≤ S + k),
        G j * pbPMF (List.ofFn (fun i : Fin k => thetaK sm k (vec i))) (j - S) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold pbPMFAt
    dsimp only [S]
    split_ifs <;> ring
  rw [hfilt]
  refine Finset.sum_bij (fun j _ => j - S) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  · intro j1 hj1 j2 hj2 heq
    simp only [Finset.mem_filter] at hj1 hj2
    omega
  · intro r hr
    have hrk : r < k + 1 := Finset.mem_range.mp hr
    refine ⟨S + r, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro j hj
    simp only [Finset.mem_filter] at hj
    rw [show S + (j - S) = j by omega]

theorem wKInt_eq_pbPMF (sm : SplitMap) (k : ℕ) (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (m : ℤ) :
    wKInt sm k m = ∑ vec : Fin k → Atom B,
      let S : ℤ := ((∑ i : Fin k, binK sm k (vec i) : ℕ) : ℤ)
      let ls := List.ofFn (fun i : Fin k => thetaK sm k (vec i))
      if 0 ≤ m - S ∧ m - S ≤ ls.length then pbPMF ls (m - S).toNat else 0 := by
  by_cases hm : 0 ≤ m
  · unfold wKInt
    rw [ite_eq_left hm, wK_eq_pbPMF sm k hk1 hk8]
    refine Finset.sum_congr rfl fun vec _ => ?_
    unfold pbPMFAt
    dsimp only
    rw [List.length_ofFn]
    set S := ∑ i : Fin k, binK sm k (vec i)
    by_cases hcond : S ≤ m.toNat ∧ m.toNat ≤ S + k
    · have hZ : (0 : ℤ) ≤ m - (S : ℤ) ∧ m - (S : ℤ) ≤ (k : ℤ) := by omega
      rw [ite_eq_left hcond, ite_eq_left hZ]
      congr 1
      omega
    · have hZ : ¬ ((0 : ℤ) ≤ m - (S : ℤ) ∧ m - (S : ℤ) ≤ (k : ℤ)) := by omega
      rw [ite_eq_right hcond, ite_eq_right hZ]
  · unfold wKInt
    rw [ite_eq_right hm]
    symm
    apply Finset.sum_eq_zero
    intro vec _
    dsimp only
    rw [ite_eq_right (by omega)]

end ShortBridge
end T784G4.Stage2
namespace T784G4.Stage2
section BandSoundA
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word
theorem h1_36_chunk_word (cIdx hiHalf : ℕ) (hc : cIdx < 3) (hh : hiHalf < 2) :
    expand12to36_L1h (h1_half12
      (if cIdx = 0 then T784G4.Stage1.baseData.h1_0
       else if cIdx = 1 then T784G4.Stage1.baseData.h1_1
       else T784G4.Stage1.baseData.h1_2) hiHalf) =
    word (2 ^ 36) L1h (fun i => T784G4.Stage1.splitMap.h1 ((2 * cIdx + hiHalf) * L1h + i)) := by
  have hv := T784G4.Stage1.baseData_valid
  rcases hv with ⟨h0, h1, h2, _, _, _⟩
  rw [cw_word_eq_mc] at h0 h1 h2
  have hW1 : W1 = 12 := rfl
  rw [hW1] at h0 h1 h2
  have hsm_lt : ∀ i, T784G4.Stage1.splitMap.h1 i < 2 ^ 12 := by
    intro i
    by_cases hi : i < lenB
    · exact T784G4.Stage1.splitMap.h1_lt i hi
    · rw [T784G4.Stage1.splitMap.h1_zero i (by omega)]; norm_num
  have hL1 : L1 = L1h + L1h := by decide
  have hchunk : (if cIdx = 0 then T784G4.Stage1.baseData.h1_0
      else if cIdx = 1 then T784G4.Stage1.baseData.h1_1
      else T784G4.Stage1.baseData.h1_2) =
      word (2 ^ 12) (L1h + L1h) (fun i => T784G4.Stage1.splitMap.h1 (cIdx * L1 + i)) := by
    rw [← hL1]
    interval_cases cIdx
    · simpa using h0
    · simpa using h1
    · simpa using h2
  have hhalf : h1_half12 (if cIdx = 0 then T784G4.Stage1.baseData.h1_0
      else if cIdx = 1 then T784G4.Stage1.baseData.h1_1
      else T784G4.Stage1.baseData.h1_2) hiHalf =
      word (2 ^ 12) L1h (fun i => T784G4.Stage1.splitMap.h1 ((2 * cIdx + hiHalf) * L1h + i)) := by
    unfold h1_half12
    dsimp only
    rw [hchunk]
    interval_cases hiHalf
    · simp only [show Nat.beq 0 0 = true from rfl, ↓reduceIte]
      rw [land_word_trunc 12 (L1h + L1h) L1h (by omega) _ (fun i _ => hsm_lt _)]
      apply word_congr; intro i _; exact congrArg T784G4.Stage1.splitMap.h1 (by rw [hL1]; ring)
    · simp only [show Nat.beq 1 0 = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [shiftRight_word_drop 12 L1h L1h _ (fun i _ => hsm_lt _)]
      apply word_congr; intro i _; exact congrArg T784G4.Stage1.splitMap.h1 (by rw [hL1]; ring)
  unfold expand12to36_L1h
  dsimp only
  rw [hhalf]
  have hexp := expandChunked_padded_sound (S := 36) (w := 12) (d := 20) (nBlks := 13) (N := L1h)
    (by norm_num) (by norm_num) (by decide)
    (fun i => T784G4.Stage1.splitMap.h1 ((2 * cIdx + hiHalf) * L1h + i))
    (fun i _ => hsm_lt _)
  have hms36 : ∀ d : ℕ, masks12to36 d = mkMasks 36 12 d 0 := fun _ => rfl
  rw [hms36 20, hexp]
  exact h1_36_trunc_aux L1h L1h (le_refl _) _ (fun i _ => (hsm_lt _).trans (by norm_num))

theorem c4h1_chunk60_word (cIdx : ℕ) :
    c4h1_chunk60 cIdx = word (2 ^ 60) L4h (fun c => hat4 T784G4.Stage1.splitMap.h1 (cIdx * L4h + c)) := by
  have hsm_lt : ∀ i, T784G4.Stage1.splitMap.h1 i < 2 ^ 12 := by
    intro i
    by_cases hi : i < lenB
    · exact T784G4.Stage1.splitMap.h1_lt i hi
    · rw [T784G4.Stage1.splitMap.h1_zero i (by omega)]; norm_num
  have hhat2_16 : ∀ j, T784G4.Stage2.HatCoarsen.hat2Fn T784G4.Stage1.splitMap.h1 j < 2 ^ 16 := by
    intro j; unfold T784G4.Stage2.HatCoarsen.hat2Fn
    split_ifs <;> (have := hsm_lt (2 * j - 1); have := hsm_lt (2 * j); have := hsm_lt (2 * j + 1); omega)
  have hhat2_lt : ∀ c, T784G4.Stage2.HatCoarsen.hat2Fn T784G4.Stage1.splitMap.h1 c < 2 ^ 60 :=
    fun c => (hhat2_16 c).trans (by norm_num)
  have hhat2_bound : ∀ (g : ℕ → ℕ), (∀ j, g j < 2 ^ 16) → ∀ c, T784G4.Stage2.HatCoarsen.hat2Fn g c < 2 ^ 60 := by
    intro g hg c; unfold T784G4.Stage2.HatCoarsen.hat2Fn
    split_ifs <;> (have := hg (2 * c - 1); have := hg (2 * c); have := hg (2 * c + 1); omega)
  have hhat4_lt : ∀ c, T784G4.Stage2.HatCoarsen.hat4Fn T784G4.Stage1.splitMap.h1 c < 2 ^ 60 :=
    hhat2_bound (T784G4.Stage2.HatCoarsen.hat2Fn T784G4.Stage1.splitMap.h1) hhat2_16
  unfold c4h1_chunk60
  dsimp only
  have h0 := c4h1_haux_sound (T784G4.Stage2.HatCoarsen.masks12to60 20) (mkHatEvenMask2T 60 19)
    (T784G4.Stage2.HatCoarsen.mkHatMasks 60 19) (mkHatEvenMask2T 60 18) (T784G4.Stage2.HatCoarsen.mkHatMasks 60 18)
    hhat4_lt (fun posC => c4h1_hblk_sound posC hsm_lt hhat2_lt hhat4_lt)
    17 (cIdx * L4h) 0 0 (by rw [zero_mul]; rfl)
  rw [show Nat.mul (Nat.mul 4 L4h) cIdx = 4 * (cIdx * L4h + 0 * 262144) by change 4 * L4h * cIdx = _; ring,
    show (0 : ℕ) = 60 * (0 * 262144) by rfl]
  rw [h0]
  rw [land_word_trunc 60 ((0 + 17) * 262144) L4h (by decide) _ (fun c _ => hhat4_lt _)]
  apply word_congr; intro c _; exact (hat4_eq_hat4Fn _ _).symm

end BandSoundA
end T784G4.Stage2
namespace T784G4.Stage2
section BandSoundB
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word
open scoped BigOperators Polynomial
theorem packWin16_sound (wSrc wDst pShift : ℕ) (isCeil : Bool) (nLanes N : ℕ)
    (hwD : 0 < wDst) (hwSD : wDst ≤ wSrc) (hp : pShift < wSrc)
    (hN : nLanes ≤ N) (hN_le : N ≤ ((nLanes + 65535) / 65536) * 65536)
    (f : ℕ → ℕ) (hf : ∀ i < N, f i < 2 ^ wSrc)
    (X : ℕ) (hX : X = word (2 ^ wSrc) N f)
    (hok : (packWin16 wSrc wDst pShift isCeil nLanes X).1 = true) :
    ∀ i < nLanes,
      let v := lane wDst i (packWin16 wSrc wDst pShift isCeil nLanes X).2
      if isCeil then f i ≤ v * 2 ^ pShift
      else v * 2 ^ pShift ≤ f i ∧ f i < (v + 1) * 2 ^ pShift := by
  have hpack := packWin16_word wSrc wDst pShift isCeil nLanes N hwD hwSD hp hN_le f hf X hX hok
  dsimp only at hpack
  intro i hi
  rw [hpack.1, T784G4.Stage2.MulCert.lane_word wDst nLanes _ hpack.2 hi]
  dsimp only
  rw [ite_eq_left (lt_of_lt_of_le hi hN)]
  by_cases hp0 : pShift = 0
  · rw [hp0]; simp only [↓reduceIte, pow_zero, mul_one]; cases isCeil <;> simp
  · rw [ite_eq_right hp0]
    cases isCeil with
    | true =>
      simp only [↓reduceIte]
      have hpos : 0 < 2 ^ pShift := Nat.two_pow_pos pShift
      have hmod : (f i + (2 ^ pShift - 1)) / 2 ^ pShift * 2 ^ pShift + (f i + (2 ^ pShift - 1)) % 2 ^ pShift =
          f i + (2 ^ pShift - 1) := by simpa [mul_comm] using Nat.div_add_mod (f i + (2 ^ pShift - 1)) (2 ^ pShift)
      have hlt := Nat.mod_lt (f i + (2 ^ pShift - 1)) hpos
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hpos : 0 < 2 ^ pShift := Nat.two_pow_pos pShift
      have hmod : f i / 2 ^ pShift * 2 ^ pShift + f i % 2 ^ pShift = f i := by
        simpa [mul_comm] using Nat.div_add_mod (f i) (2 ^ pShift)
      have hlt := Nat.mod_lt (f i) hpos
      constructor
      · omega
      · rw [add_mul, one_mul]; omega

end BandSoundB
end T784G4.Stage2
namespace T784G4.Stage2
section Band2SoundB1
open Finset Polynomial T784G4 T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem computeBand2_k5_sound_aux (k4 : S2B2C4) (hk4 : S2B2C4Spec 4 k4)
    (x0 x1 x2 : ℕ)
    (hx0 : x0 = word (2 ^ 48) L2h (fun i => (poly2 Stage1.splitMap).coeff i))
    (hx1 : x1 = word (2 ^ 48) L2h (fun i => (poly2 Stage1.splitMap).coeff (L2h + i)))
    (hx2 : x2 = word (2 ^ 48) L2h (fun i => (poly2 Stage1.splitMap).coeff (2 * L2h + i)))
    (m12 m13 m14 m15 m16 : Bool × ℕ × ℕ) (a5_1 a5_2a a5_2b a5_2c a5_2 : Bool × ℕ)
    (hm12 : m12 = certPair48 316 false k4.c0 x1)
    (hm13 : m13 = certPair48 316 false k4.c1 x0)
    (hm14 : m14 = certPair48 166 false k4.c0 x2)
    (hm15 : m15 = certPair48 166 false k4.c1 x1)
    (hm16 : m16 = certPair48 166 false k4.c2 x0)
    (ha1 : a5_1 = certAddW 48 316 m12.2.1 m13.2.1)
    (ha2a : a5_2a = certAddW 48 166 m12.2.2 m13.2.2)
    (ha2b : a5_2b = certAddW 48 166 a5_2a.2 m14.2.1)
    (ha2c : a5_2c = certAddW 48 166 a5_2b.2 m15.2.1)
    (ha2 : a5_2 = certAddW 48 166 a5_2c.2 m16.2.1)
    (hok : (m12.1 && m13.1 && m14.1 && m15.1 && m16.1 &&
        a5_1.1 && a5_2a.1 && a5_2b.1 && a5_2c.1 && a5_2.1) = true) :
    S2B2K5Spec (S2B2K5.mk (m12.1 && m13.1 && m14.1 && m15.1 && m16.1 &&
        a5_1.1 && a5_2a.1 && a5_2b.1 && a5_2c.1 && a5_2.1) a5_1.2 a5_2.2) := by
  have hL2 : L2h = 316 * R := rfl
  have hL2p : 0 < L2h := by decide
  have h166_le : 166 * R ≤ L2h := by decide
  have hoks := b2_and10 hok
  rcases hk4 with ⟨h40, h41, h42, _, hc4_0, hc4_1, hc4_2, _⟩
  have hhat2_lt : ∀ c, hat2 Stage1.splitMap.h1 c < 2 ^ 48 :=
    fun c => (b2_hat2_lt_16 Stage1.splitMap c).trans (by norm_num)
  have hp2_lt : ∀ c, (poly2 Stage1.splitMap).coeff c < 2 ^ 48 :=
    fun c => by rw [b2_poly2_coeff_eq]; exact hhat2_lt c
  have s12 := certPair48_sound 316 (le_refl _) false L2h L2h (le_refl _) (le_refl _) _ _
    h40 (fun i _ => hp2_lt _) (fun h => Bool.noConfusion h) k4.c0 x1 hc4_0 hx1 (hm12 ▸ hoks.1)
  have s13 := certPair48_sound 316 (le_refl _) false L2h L2h (le_refl _) (le_refl _) _ _
    h41 (fun i _ => hp2_lt _) (fun h => Bool.noConfusion h) k4.c1 x0 hc4_1 hx0 (hm13 ▸ hoks.2.1)
  have s14 := certPair48_sound 166 (by norm_num) false L2h L2h h166_le h166_le _ _
    h40 (fun i _ => hp2_lt _) (fun h => Bool.noConfusion h) k4.c0 x2 hc4_0 hx2 (hm14 ▸ hoks.2.2.1)
  have s15 := certPair48_sound 166 (by norm_num) false L2h L2h h166_le h166_le _ _
    h41 (fun i _ => hp2_lt _) (fun h => Bool.noConfusion h) k4.c1 x1 hc4_1 hx1 (hm15 ▸ hoks.2.2.2.1)
  have s16 := certPair48_sound 166 (by norm_num) false L2h L2h h166_le h166_le _ _
    h42 (fun i _ => hp2_lt _) (fun h => Bool.noConfusion h) k4.c2 x0 hc4_2 hx0 (hm16 ▸ hoks.2.2.2.2.1)
  rw [← hm12, ← hL2] at s12; rw [← hm13, ← hL2] at s13
  rw [← hm14] at s14; rw [← hm15] at s15; rw [← hm16] at s16
  have t51 := certAddW_sound 48 316 (by norm_num) (by norm_num) L2h L2h (le_refl _) (le_refl _) _ _
    (fun i hi => s12.1 i (by omega)) (fun i hi => s13.1 i (by omega)) m12.2.1 m13.2.1 s12.2.1 s13.2.1 (ha1 ▸ hoks.2.2.2.2.2.1)
  rw [← ha1, ← hL2] at t51
  have t52a := certAddW_sound 48 166 (by norm_num) (by norm_num) L2h L2h h166_le h166_le _ _
    (fun i hi => s12.1 (L2h + i) (by omega)) (fun i hi => s13.1 (L2h + i) (by omega)) m12.2.2 m13.2.2 s12.2.2 s13.2.2 (ha2a ▸ hoks.2.2.2.2.2.2.1)
  rw [← ha2a] at t52a
  have t52b := certAddW_sound 48 166 (by norm_num) (by norm_num) (166 * R) (166 * R) (le_refl _) (le_refl _) _ _
    t52a.1 (fun i hi => s14.1 i (by omega)) a5_2a.2 m14.2.1 t52a.2 s14.2.1 (ha2b ▸ hoks.2.2.2.2.2.2.2.1)
  rw [← ha2b] at t52b
  have t52c := certAddW_sound 48 166 (by norm_num) (by norm_num) (166 * R) (166 * R) (le_refl _) (le_refl _) _ _
    t52b.1 (fun i hi => s15.1 i (by omega)) a5_2b.2 m15.2.1 t52b.2 s15.2.1 (ha2c ▸ hoks.2.2.2.2.2.2.2.2.1)
  rw [← ha2c] at t52c
  have t52 := certAddW_sound 48 166 (by norm_num) (by norm_num) (166 * R) (166 * R) (le_refl _) (le_refl _) _ _
    t52c.1 (fun i hi => s16.1 i (by omega)) a5_2c.2 m16.2.1 t52c.2 s16.2.1 (ha2 ▸ hoks.2.2.2.2.2.2.2.2.2)
  rw [← ha2] at t52
  have hp5 : poly2 Stage1.splitMap ^ 5 = poly2 Stage1.splitMap ^ 4 * poly2 Stage1.splitMap := by ring
  have hc5_2_f : ∀ i < 166 * R, fk2 Stage1.splitMap 5 (2 * L2h + i) =
      (((conv (fun u => (poly2 Stage1.splitMap ^ 4).coeff u) (fun u => (poly2 Stage1.splitMap).coeff (L2h + u)) L2h L2h (L2h + i) +
         conv (fun u => (poly2 Stage1.splitMap ^ 4).coeff (L2h + u)) (fun u => (poly2 Stage1.splitMap).coeff u) L2h L2h (L2h + i)) +
        conv (fun u => (poly2 Stage1.splitMap ^ 4).coeff u) (fun u => (poly2 Stage1.splitMap).coeff (2 * L2h + u)) (166 * R) (166 * R) i) +
       conv (fun u => (poly2 Stage1.splitMap ^ 4).coeff (L2h + u)) (fun u => (poly2 Stage1.splitMap).coeff (L2h + u)) (166 * R) (166 * R) i) +
      conv (fun u => (poly2 Stage1.splitMap ^ 4).coeff (2 * L2h + u)) (fun u => (poly2 Stage1.splitMap).coeff u) (166 * R) (166 * R) i := by
    intro i hi; unfold fk2
    rw [hp5, poly_mul_c2 _ _ L2h i hL2p (lt_of_lt_of_le hi h166_le),
      b2_conv_trunc_prefix _ _ L2h (166 * R) i h166_le hi,
      b2_conv_trunc_prefix _ _ L2h (166 * R) i h166_le hi,
      b2_conv_trunc_prefix _ _ L2h (166 * R) i h166_le hi]
  exact ⟨t51.1, t51.2, fun i hi => by rw [hc5_2_f i hi]; exact t52.1 i hi,
    by rw [t52.2]; apply word_congr; intro i hi; exact (hc5_2_f i hi).symm⟩

end Band2SoundB1
end T784G4.Stage2
namespace T784G4.Stage2
section Band2SoundB2
open Finset Polynomial T784G4 T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem computeBand2_b4_ge (k4 : S2B2C4) (w4 : ℕ)
    (h40_lt : ∀ i < L2h, (poly2 Stage1.splitMap ^ 4).coeff i < 2 ^ 48)
    (h41_lt : ∀ i < L2h, (poly2 Stage1.splitMap ^ 4).coeff (L2h + i) < 2 ^ 48)
    (h42_lt : ∀ i < L2h, (poly2 Stage1.splitMap ^ 4).coeff (2 * L2h + i) < 2 ^ 48)
    (hc4_0 : k4.c0 = word (2 ^ 48) L2h (fun i => (poly2 Stage1.splitMap ^ 4).coeff i))
    (hc4_1 : k4.c1 = word (2 ^ 48) L2h (fun i => (poly2 Stage1.splitMap ^ 4).coeff (L2h + i)))
    (hc4_2 : k4.c2 = word (2 ^ 48) L2h (fun i => (poly2 Stage1.splitMap ^ 4).coeff (2 * L2h + i)))
    (hw4 : ∀ c < winLen2, fk2 Stage1.splitMap 4 (winOff4 + c) ≤ lane 36 c w4 * 2 ^ 8) :
    (cK 4 : ℝ) * mainEvenK Stage1.splitMap 4 jMin ≤
      (computeBand2_b4 k4 (Nat.sub winOff4 (Nat.mul 2 L2h)) w4 : ℝ) := by
  set pre4 := Nat.sub winOff4 (Nat.mul 2 L2h)
  unfold computeBand2_b4
  extract_lets pq4_0 pq4_1 pq4_2
  have hp4_0 := pqWordW_sound 48 L2h (by norm_num) (by decide) (by decide) _ h40_lt k4.c0 hc4_0
  have hp4_1 := pqWordW_sound 48 L2h (by norm_num) (by decide) (by decide) _ h41_lt k4.c1 hc4_1
  have hc4_2_tr : Nat.land k4.c2 (onesMask (Nat.mul 48 pre4)) =
      word (2 ^ 48) pre4 (fun i => (poly2 Stage1.splitMap ^ 4).coeff (2 * L2h + i)) :=
    b2_trunc_aux L2h pre4 (by decide) k4.c2 _ h42_lt hc4_2
  have hp4_2 := pqWordW_sound 48 pre4 (by norm_num) (by decide) (by decide) _ (fun i hi => h42_lt i (lt_of_lt_of_le hi (by decide))) _ hc4_2_tr
  have hb4_0 := pqBaseTerm_even_ge 4 210 2 20 (4 * off) L2h (fun i => (poly2 Stage1.splitMap ^ 4).coeff i)
  rw [← hp4_0.1, ← hp4_0.2] at hb4_0
  have hb4_1 := pqBaseTerm_even_ge 4 210 2 20 (4 * off + 2 * L2h) L2h (fun i => (poly2 Stage1.splitMap ^ 4).coeff (L2h + i))
  rw [← hp4_1.1, ← hp4_1.2] at hb4_1
  have hb4_2 := pqBaseTerm_even_ge 4 210 2 20 (4 * off + 4 * L2h) pre4 (fun i => (poly2 Stage1.splitMap ^ 4).coeff (2 * L2h + i))
  rw [← hp4_2.1, ← hp4_2.2] at hb4_2
  have hb4_ramp := baseRamp48_even_ge Stage1.splitMap 4 2 36 8 winOff4 w4 (Or.inr (Or.inl rfl)) (by decide) (by norm_num) (by decide) (by decide)
    (fun c hc => by simpa [fK] using hw4 c (lt_of_le_of_lt hc (by decide))) (by decide)
  have hsp4 := mainEvenK_split_base Stage1.splitMap 4 2 winOff4 (by decide) (by norm_num) (by decide) (by decide)
  have h4_sum := b2_h4_sum_aux Stage1.splitMap winOff4 L2h pre4 (by decide)
  rw [hsp4, mul_add, h4_sum, mul_add, mul_add]
  have hc4 : (cK 4 : ℕ) = 210 := by decide
  have hsh4 : shK 4 = 20 := by decide
  rw [hc4, hsh4] at hb4_ramp
  rw [hc4]; dsimp [pq4_0, pq4_1, pq4_2]
  rw [b2_land_eq k4.c2 48 pre4] at hb4_2
  push_cast at hb4_0 hb4_1 hb4_2 hb4_ramp ⊢
  linarith [hb4_0, hb4_1, hb4_2, hb4_ramp]

end Band2SoundB2
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K3A3
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem computeBand1_b2_ge (h2 : S2B1H2) (w2 : ℕ)
    (h2lt : ∀ c < 7, ∀ i < L1h, fk1 T784G4.Stage1.splitMap 2 (c * L1h + i) < 2 ^ 36)
    (h27lt : ∀ i < 353 * R, fk1 T784G4.Stage1.splitMap 2 (7 * L1h + i) < 2 ^ 36)
    (hw20 : h2.h0 = word (2 ^ 36) L1h (fun i => fk1 T784G4.Stage1.splitMap 2 i))
    (hw21 : h2.h1 = word (2 ^ 36) L1h (fun i => fk1 T784G4.Stage1.splitMap 2 (L1h + i)))
    (hw22 : h2.h2 = word (2 ^ 36) L1h (fun i => fk1 T784G4.Stage1.splitMap 2 (2 * L1h + i)))
    (hw23 : h2.h3 = word (2 ^ 36) L1h (fun i => fk1 T784G4.Stage1.splitMap 2 (3 * L1h + i)))
    (hw24 : h2.h4 = word (2 ^ 36) L1h (fun i => fk1 T784G4.Stage1.splitMap 2 (4 * L1h + i)))
    (hw25 : h2.h5 = word (2 ^ 36) L1h (fun i => fk1 T784G4.Stage1.splitMap 2 (5 * L1h + i)))
    (hw26 : h2.h6 = word (2 ^ 36) L1h (fun i => fk1 T784G4.Stage1.splitMap 2 (6 * L1h + i)))
    (hw27 : h2.h7 = word (2 ^ 36) (353 * R) (fun i => fk1 T784G4.Stage1.splitMap 2 (7 * L1h + i)))
    (hw2 : ∀ c < winLen1, fk1 T784G4.Stage1.splitMap 2 (winOff2 + c) ≤ lane 32 c w2 * 2 ^ 0) :
    (cK 2 : ℝ) * mainEvenK T784G4.Stage1.splitMap 2 jMin ≤
      (computeBand1_b2 h2 (Nat.sub winOff2 (Nat.mul 7 L1h)) w2 : ℝ) := by
  set sm := T784G4.Stage1.splitMap
  set pre2 := Nat.sub winOff2 (Nat.mul 7 L1h)
  unfold computeBand1_b2
  extract_lets p2_0 p2_1 p2_2 p2_3 p2_4 p2_5 p2_6 p2_7
  have hp2_0 := pqWordW_sound 36 L1h (le_refl _) (by decide) (by decide) _ (fun i hi => by have h := h2lt 0 (by norm_num) i hi; simp only [Nat.zero_mul, Nat.zero_add] at h; exact h) h2.h0 hw20
  have hp2_1 := pqWordW_sound 36 L1h (le_refl _) (by decide) (by decide) _ (fun i hi => by have h := h2lt 1 (by norm_num) i hi; simp only [Nat.one_mul] at h; exact h) h2.h1 hw21
  have hp2_2 := pqWordW_sound 36 L1h (le_refl _) (by decide) (by decide) _ (fun i hi => h2lt 2 (by norm_num) i hi) h2.h2 hw22
  have hp2_3 := pqWordW_sound 36 L1h (le_refl _) (by decide) (by decide) _ (fun i hi => h2lt 3 (by norm_num) i hi) h2.h3 hw23
  have hp2_4 := pqWordW_sound 36 L1h (le_refl _) (by decide) (by decide) _ (fun i hi => h2lt 4 (by norm_num) i hi) h2.h4 hw24
  have hp2_5 := pqWordW_sound 36 L1h (le_refl _) (by decide) (by decide) _ (fun i hi => h2lt 5 (by norm_num) i hi) h2.h5 hw25
  have hp2_6 := pqWordW_sound 36 L1h (le_refl _) (by decide) (by decide) _ (fun i hi => h2lt 6 (by norm_num) i hi) h2.h6 hw26
  have hw27_tr : Nat.land h2.h7 (onesMask (Nat.mul 36 pre2)) =
      word (2 ^ 36) pre2 (fun i => fk1 sm 2 (7 * L1h + i)) := by
    rw [hw27]; exact land_word_trunc 36 (353 * R) pre2 (by decide) _ h27lt
  have hp2_7 := pqWordW_sound 36 pre2 (le_refl _) (by decide) (by decide) _ (fun i hi => h27lt i (lt_of_lt_of_le hi (by decide))) _ hw27_tr
  have hb2_0 := pqBaseTerm_even_ge 2 420 1 8 (2 * off) L1h (fun i => fk1 sm 2 i); rw [← hp2_0.1, ← hp2_0.2] at hb2_0
  have hb2_1 := pqBaseTerm_even_ge 2 420 1 8 (2 * off + L1h) L1h (fun i => fk1 sm 2 (L1h + i)); rw [← hp2_1.1, ← hp2_1.2] at hb2_1
  have hb2_2 := pqBaseTerm_even_ge 2 420 1 8 (2 * off + 2 * L1h) L1h (fun i => fk1 sm 2 (2 * L1h + i)); rw [← hp2_2.1, ← hp2_2.2] at hb2_2
  have hb2_3 := pqBaseTerm_even_ge 2 420 1 8 (2 * off + 3 * L1h) L1h (fun i => fk1 sm 2 (3 * L1h + i)); rw [← hp2_3.1, ← hp2_3.2] at hb2_3
  have hb2_4 := pqBaseTerm_even_ge 2 420 1 8 (2 * off + 4 * L1h) L1h (fun i => fk1 sm 2 (4 * L1h + i)); rw [← hp2_4.1, ← hp2_4.2] at hb2_4
  have hb2_5 := pqBaseTerm_even_ge 2 420 1 8 (2 * off + 5 * L1h) L1h (fun i => fk1 sm 2 (5 * L1h + i)); rw [← hp2_5.1, ← hp2_5.2] at hb2_5
  have hb2_6 := pqBaseTerm_even_ge 2 420 1 8 (2 * off + 6 * L1h) L1h (fun i => fk1 sm 2 (6 * L1h + i)); rw [← hp2_6.1, ← hp2_6.2] at hb2_6
  have hb2_7 := pqBaseTerm_even_ge 2 420 1 8 (2 * off + 7 * L1h) pre2 (fun i => fk1 sm 2 (7 * L1h + i)); rw [← hp2_7.1, ← hp2_7.2] at hb2_7
  have hb2_ramp := baseRamp48_even_ge sm 2 1 32 0 winOff2 w2 (Or.inl rfl) (by decide) (by norm_num) (by decide) (by decide)
    (fun c hc => by have h := hw2 c (lt_of_le_of_lt hc (by decide)); simpa [fK] using h) (by decide)
  have hsp2 := mainEvenK_split_base sm 2 1 winOff2 (by decide) (by norm_num) (by decide) (by decide)
  rw [hsp2, mul_add]
  have hsplit7 : ∑ j ∈ range winOff2, (((2 * off + 1 * j : ℕ) : ℝ) + deltaK 2) * wK sm 2 j =
      (∑ i ∈ range L1h, (((2 * off + 1 * i : ℕ) : ℝ) + deltaK 2) * ((fk1 sm 2 i : ℝ) / ((2 ^ 8 : ℕ) : ℝ))) +
      (∑ i ∈ range L1h, ((((2 * off + L1h) + 1 * i : ℕ) : ℝ) + deltaK 2) * ((fk1 sm 2 (L1h + i) : ℝ) / ((2 ^ 8 : ℕ) : ℝ))) +
      (∑ i ∈ range L1h, ((((2 * off + 2 * L1h) + 1 * i : ℕ) : ℝ) + deltaK 2) * ((fk1 sm 2 (2 * L1h + i) : ℝ) / ((2 ^ 8 : ℕ) : ℝ))) +
      (∑ i ∈ range L1h, ((((2 * off + 3 * L1h) + 1 * i : ℕ) : ℝ) + deltaK 2) * ((fk1 sm 2 (3 * L1h + i) : ℝ) / ((2 ^ 8 : ℕ) : ℝ))) +
      (∑ i ∈ range L1h, ((((2 * off + 4 * L1h) + 1 * i : ℕ) : ℝ) + deltaK 2) * ((fk1 sm 2 (4 * L1h + i) : ℝ) / ((2 ^ 8 : ℕ) : ℝ))) +
      (∑ i ∈ range L1h, ((((2 * off + 5 * L1h) + 1 * i : ℕ) : ℝ) + deltaK 2) * ((fk1 sm 2 (5 * L1h + i) : ℝ) / ((2 ^ 8 : ℕ) : ℝ))) +
      (∑ i ∈ range L1h, ((((2 * off + 6 * L1h) + 1 * i : ℕ) : ℝ) + deltaK 2) * ((fk1 sm 2 (6 * L1h + i) : ℝ) / ((2 ^ 8 : ℕ) : ℝ))) +
      (∑ i ∈ range pre2, ((((2 * off + 7 * L1h) + 1 * i : ℕ) : ℝ) + deltaK 2) * ((fk1 sm 2 (7 * L1h + i) : ℝ) / ((2 ^ 8 : ℕ) : ℝ))) := by
    rw [show winOff2 = 7 * L1h + pre2 by decide, k3_sum_k2_split7 L1h pre2]
    rw [k3_sum_k2_chunk0_eq sm L1h, k3_sum_k2_chunk_eq sm L1h L1h, k3_sum_k2_chunk_eq sm (2 * L1h) L1h,
      k3_sum_k2_chunk_eq sm (3 * L1h) L1h, k3_sum_k2_chunk_eq sm (4 * L1h) L1h, k3_sum_k2_chunk_eq sm (5 * L1h) L1h,
      k3_sum_k2_chunk_eq sm (6 * L1h) L1h, k3_sum_k2_chunk_eq sm (7 * L1h) pre2]
  rw [hsplit7]
  have hc2 : (cK 2 : ℕ) = 420 := by decide
  have hsh2 : shK 2 = 8 := by decide
  rw [hc2, hsh2] at hb2_ramp
  have hp2_7_norm : pqWordW 36 pre2 (h2.h7.land (onesMask (Nat.mul 36 pre2))) = p2_7 := rfl
  rw [hp2_7_norm] at hb2_7
  have hp2_0_norm : pqWordW 36 L1h h2.h0 = p2_0 := rfl
  have hp2_1_norm : pqWordW 36 L1h h2.h1 = p2_1 := rfl
  have hp2_2_norm : pqWordW 36 L1h h2.h2 = p2_2 := rfl
  have hp2_3_norm : pqWordW 36 L1h h2.h3 = p2_3 := rfl
  have hp2_4_norm : pqWordW 36 L1h h2.h4 = p2_4 := rfl
  have hp2_5_norm : pqWordW 36 L1h h2.h5 = p2_5 := rfl
  have hp2_6_norm : pqWordW 36 L1h h2.h6 = p2_6 := rfl
  rw [hp2_0_norm] at hb2_0; rw [hp2_1_norm] at hb2_1; rw [hp2_2_norm] at hb2_2
  rw [hp2_3_norm] at hb2_3; rw [hp2_4_norm] at hb2_4; rw [hp2_5_norm] at hb2_5; rw [hp2_6_norm] at hb2_6
  have hcast_b2 :
      ((Nat.add
          (Nat.add (pqBaseTerm 2 420 1 8 (Nat.mul 2 off) p2_0.1 p2_0.2 true)
            (Nat.add (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) L1h) p2_1.1 p2_1.2 true)
              (Nat.add (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) (Nat.mul 2 L1h)) p2_2.1 p2_2.2 true)
                (Nat.add (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) (Nat.mul 3 L1h)) p2_3.1 p2_3.2 true)
                  (Nat.add (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) (Nat.mul 4 L1h)) p2_4.1 p2_4.2 true)
                    (Nat.add (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) (Nat.mul 5 L1h)) p2_5.1 p2_5.2 true)
                      (Nat.add (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) (Nat.mul 6 L1h)) p2_6.1 p2_6.2 true)
                        (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) (Nat.mul 7 L1h)) p2_7.1 p2_7.2 true))))))))
          (baseRamp48 2 420 1 32 0 8 true w2) : ℕ) : ℝ) =
      (((pqBaseTerm 2 420 1 8 (2 * off) p2_0.1 p2_0.2 true : ℕ) : ℝ) +
       ((pqBaseTerm 2 420 1 8 (2 * off + L1h) p2_1.1 p2_1.2 true : ℕ) : ℝ) +
       ((pqBaseTerm 2 420 1 8 (2 * off + 2 * L1h) p2_2.1 p2_2.2 true : ℕ) : ℝ) +
       ((pqBaseTerm 2 420 1 8 (2 * off + 3 * L1h) p2_3.1 p2_3.2 true : ℕ) : ℝ) +
       ((pqBaseTerm 2 420 1 8 (2 * off + 4 * L1h) p2_4.1 p2_4.2 true : ℕ) : ℝ) +
       ((pqBaseTerm 2 420 1 8 (2 * off + 5 * L1h) p2_5.1 p2_5.2 true : ℕ) : ℝ) +
       ((pqBaseTerm 2 420 1 8 (2 * off + 6 * L1h) p2_6.1 p2_6.2 true : ℕ) : ℝ) +
       ((pqBaseTerm 2 420 1 8 (2 * off + 7 * L1h) p2_7.1 p2_7.2 true : ℕ) : ℝ)) +
      ((baseRamp48 2 420 1 32 0 8 true w2 : ℕ) : ℝ) := by
    have hnat_add : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
    have hnat_mul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
    simp only [hnat_add, hnat_mul, Nat.cast_add]; ring
  rw [hc2, hcast_b2]
  simp only [mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hb2_0 hb2_1) hb2_2) hb2_3) hb2_4) hb2_5) hb2_6) hb2_7) hb2_ramp

end Band1K3A3
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K3B1
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem computeBand1_b3_leP (P : ℕ[X]) (sm : SplitMap)
    (hP3 : ∀ j, fk1 sm 3 j = (P ^ 3).coeff j)
    (h2 : S2B1H2) (h3_4 h3_5 w3 : ℕ)
    (h2lt : ∀ c < 7, ∀ i < L1h, (P ^ 2).coeff (c * L1h + i) < 2 ^ 36)
    (hw20 : h2.h0 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff i))
    (hw21 : h2.h1 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (L1h + i)))
    (hw22 : h2.h2 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (2 * L1h + i)))
    (hw23 : h2.h3 = word (2 ^ 36) L1h (fun i => (P ^ 2).coeff (3 * L1h + i)))
    (hPlt : ∀ c i, P.coeff (c * L1h + i) < 2 ^ 36)
    (hx0 : h1_36_0 = word (2 ^ 36) L1h (fun i => P.coeff i))
    (hx1 : h1_36_1 = word (2 ^ 36) L1h (fun i => P.coeff (L1h + i)))
    (hx2 : h1_36_2 = word (2 ^ 36) L1h (fun i => P.coeff (2 * L1h + i)))
    (hx3 : h1_36_3 = word (2 ^ 36) L1h (fun i => P.coeff (3 * L1h + i)))
    (h34lt : ∀ i < L1h, f34P P i < 2 ^ 36)
    (hw34 : h3_4 = word (2 ^ 36) L1h (f34P P))
    (h35lt : ∀ i < L1h, (P ^ 3).coeff (5 * L1h + i) < 2 ^ 36)
    (hw35 : h3_5 = word (2 ^ 36) L1h (fun i => (P ^ 3).coeff (5 * L1h + i)))
    (hw3 : ∀ c < winLen1, lane 36 c w3 * 2 ^ 0 ≤ fk1 sm 3 (winOff3 + c)) :
    (computeBand1_b3 h2 h3_4 h3_5 (Nat.sub winOff3 (Nat.mul 5 L1h)) w3 : ℝ) ≤
      (cK 3 : ℝ) * mainOddK sm 3 jMin := by
  set pre3 := Nat.sub winOff3 (Nat.mul 5 L1h)
  unfold computeBand1_b3
  extract_lets p2_0 p2_1 p2_2 p2_3 p1_0 p1_1 p1_2 p1_3 b3_pq p3_4 p3_5
  have hp2_0 := pqWordW_sound 36 L1h (le_refl _) (by decide) (by decide) _ (fun i hi => by have h := h2lt 0 (by norm_num) i hi; simp only [Nat.zero_mul, Nat.zero_add] at h; exact h) h2.h0 hw20
  have hp2_1 := pqWordW_sound 36 L1h (le_refl _) (by decide) (by decide) _ (fun i hi => by have h := h2lt 1 (by norm_num) i hi; simp only [Nat.one_mul] at h; exact h) h2.h1 hw21
  have hp2_2 := pqWordW_sound 36 L1h (le_refl _) (by decide) (by decide) _ (fun i hi => h2lt 2 (by norm_num) i hi) h2.h2 hw22
  have hp2_3 := pqWordW_sound 36 L1h (le_refl _) (by decide) (by decide) _ (fun i hi => h2lt 3 (by norm_num) i hi) h2.h3 hw23
  have hp1_0 := pqWordW_sound 36 L1h (le_refl _) (by decide) (by decide) _ (fun i _ => by have h := hPlt 0 i; simp only [Nat.zero_mul, Nat.zero_add] at h; exact h) h1_36_0 hx0
  have hp1_1 := pqWordW_sound 36 L1h (le_refl _) (by decide) (by decide) _ (fun i _ => by have h := hPlt 1 i; simp only [Nat.one_mul] at h; exact h) h1_36_1 hx1
  have hp1_2 := pqWordW_sound 36 L1h (le_refl _) (by decide) (by decide) _ (fun i _ => hPlt 2 i) h1_36_2 hx2
  have hp1_3 := pqWordW_sound 36 L1h (le_refl _) (by decide) (by decide) _ (fun i _ => hPlt 3 i) h1_36_3 hx3
  have h3off_pos : 1 ≤ 3 * off := by decide
  have hpq3_pair : ∀ (sIdx : ℕ) (fa fb : ℕ → ℕ) (pa pb : ℕ × ℕ),
      pa.1 = ∑ i ∈ range L1h, fa i → pa.2 = ∑ i ∈ range L1h, i * fa i →
      pb.1 = ∑ i ∈ range L1h, fb i → pb.2 = ∑ i ∈ range L1h, i * fb i →
      ((pqPair3 sIdx pa pb : ℕ) : ℝ) ≤
      ((280 : ℕ) : ℝ) * ∑ j ∈ range (2 * L1h),
        ((((3 * off + sIdx * L1h) + 1 * j : ℕ) : ℝ) - deltaK 3) *
          ((conv fa fb L1h L1h j : ℝ) / ((2 ^ 12 : ℕ) : ℝ)) := by
    intro sIdx fa fb pa pb hpa1 hpa2 hpb1 hpb2
    have hcp := b1_conv_pq_sum_eq fa fb L1h
    have h1 := pqBaseTerm_odd_le 3 280 1 12 (3 * off + sIdx * L1h) (2 * L1h) (fun j => conv fa fb L1h L1h j) (by norm_num) (by omega)
    unfold pqPair3 pqConvPair
    dsimp only
    rw [hpa1, hpa2, hpb1, hpb2]
    have hnat_add : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
    have hnat_mul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
    simp only [hnat_add, hnat_mul]
    rw [← hcp.1, show (∑ i ∈ range L1h, i * fa i) * (∑ i ∈ range L1h, fb i) +
        (∑ i ∈ range L1h, fa i) * (∑ i ∈ range L1h, i * fb i) =
      (∑ u ∈ range L1h, fa u) * (∑ v ∈ range L1h, v * fb v) +
        (∑ u ∈ range L1h, u * fa u) * (∑ v ∈ range L1h, fb v) by ring, ← hcp.2]
    exact h1
  have b3_00 := hpq3_pair 0 _ _ p2_0 p1_0 hp2_0.1 hp2_0.2 hp1_0.1 hp1_0.2
  have b3_01 := hpq3_pair 1 _ _ p2_0 p1_1 hp2_0.1 hp2_0.2 hp1_1.1 hp1_1.2
  have b3_02 := hpq3_pair 2 _ _ p2_0 p1_2 hp2_0.1 hp2_0.2 hp1_2.1 hp1_2.2
  have b3_03 := hpq3_pair 3 _ _ p2_0 p1_3 hp2_0.1 hp2_0.2 hp1_3.1 hp1_3.2
  have b3_10 := hpq3_pair 1 _ _ p2_1 p1_0 hp2_1.1 hp2_1.2 hp1_0.1 hp1_0.2
  have b3_11 := hpq3_pair 2 _ _ p2_1 p1_1 hp2_1.1 hp2_1.2 hp1_1.1 hp1_1.2
  have b3_12 := hpq3_pair 3 _ _ p2_1 p1_2 hp2_1.1 hp2_1.2 hp1_2.1 hp1_2.2
  have b3_20 := hpq3_pair 2 _ _ p2_2 p1_0 hp2_2.1 hp2_2.2 hp1_0.1 hp1_0.2
  have b3_21 := hpq3_pair 3 _ _ p2_2 p1_1 hp2_2.1 hp2_2.2 hp1_1.1 hp1_1.2
  have b3_30 := hpq3_pair 3 _ _ p2_3 p1_0 hp2_3.1 hp2_3.2 hp1_0.1 hp1_0.2
  have hp3_4 := pqWordW_sound 36 L1h (le_refl _) (by decide) (by decide) (f34P P) h34lt h3_4 hw34
  have hb3_4 := pqBaseTerm_odd_le 3 280 1 12 (3 * off + 4 * L1h) L1h (f34P P) (by norm_num) (by decide)
  rw [← hp3_4.1, ← hp3_4.2] at hb3_4
  dsimp only [f34P] at hb3_4
  have hp3_4_norm : pqWordW 36 L1h h3_4 = p3_4 := rfl
  rw [hp3_4_norm] at hb3_4
  have hw35_tr := k3b_land_word_trunc_aux 36 L1h pre3 (by decide) _ h35lt h3_5 hw35
  have hp3_5 := pqWordW_sound 36 pre3 (le_refl _) (by decide) (by decide) _ (fun i hi => h35lt i (lt_of_lt_of_le hi (by decide))) _ hw35_tr
  have hb3_5 := pqBaseTerm_odd_le 3 280 1 12 (3 * off + 5 * L1h) pre3 (fun i => (P ^ 3).coeff (5 * L1h + i)) (by norm_num) (by decide)
  rw [← hp3_5.1, ← hp3_5.2] at hb3_5
  have hp3_5_norm : pqWordW 36 pre3 (h3_5.land (onesMask (Nat.mul 36 pre3))) = p3_5 := rfl
  rw [hp3_5_norm] at hb3_5
  have hb3_ramp := baseRamp48_odd_le sm 3 1 36 0 winOff3 w3 (Or.inl rfl) (by decide) (by norm_num) (by decide) (by decide)
    (fun c hc => by have h := hw3 c (lt_of_le_of_lt hc (by decide)); simpa [fK] using h) (by decide)
  have hsp3 := mainOddK_split_base sm 3 1 winOff3 (by decide) (by norm_num) (by decide) (by decide)
  have hbelow3 := poly_mul_k3_below5 (P ^ 2) P L1h (by decide)
    (fun j => ((((3 * off + j : ℕ) : ℝ) - deltaK 3) / ((2 ^ 12 : ℕ) : ℝ)))
  rw [hsp3, mul_add, show winOff3 = 5 * L1h + pre3 by decide, k3_sum_range_add_aux1 (5 * L1h) pre3, mul_add]
  rw [sum_k3_pre5_eqP P sm (5 * L1h) hP3, hbelow3, sum_k3_rem5_eqP P sm (5 * L1h) pre3 hP3]
  have hc3 : (cK 3 : ℕ) = 280 := by decide
  have hsh3 : shK 3 = 12 := by decide
  rw [hc3, hsh3] at hb3_ramp
  simp only [sum_k3_rew0_eq L1h (2 * L1h), sum_k3_rew1_eq L1h (2 * L1h),
    sum_k3_rew_eq 2 L1h (2 * L1h), sum_k3_rew_eq 3 L1h (2 * L1h), sum_k3_rew_eq 4 L1h L1h]
  have hb3_pq_cast : (b3_pq : ℝ) =
      ((pqPair3 0 p2_0 p1_0 : ℕ) : ℝ) + ((pqPair3 1 p2_0 p1_1 : ℕ) : ℝ) +
      ((pqPair3 2 p2_0 p1_2 : ℕ) : ℝ) + ((pqPair3 3 p2_0 p1_3 : ℕ) : ℝ) +
      ((pqPair3 1 p2_1 p1_0 : ℕ) : ℝ) + ((pqPair3 2 p2_1 p1_1 : ℕ) : ℝ) +
      ((pqPair3 3 p2_1 p1_2 : ℕ) : ℝ) + ((pqPair3 2 p2_2 p1_0 : ℕ) : ℝ) +
      ((pqPair3 3 p2_2 p1_1 : ℕ) : ℝ) + ((pqPair3 3 p2_3 p1_0 : ℕ) : ℝ) := by
    dsimp only [b3_pq]
    have hnat_add : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
    simp only [hnat_add, Nat.cast_add]; ring
  have hb3_top_cast :
      ((Nat.add
          (Nat.add b3_pq
            (Nat.add (pqBaseTerm 3 280 1 12 (Nat.add (Nat.mul 3 off) (Nat.mul 4 L1h)) p3_4.1 p3_4.2 false)
              (pqBaseTerm 3 280 1 12 (Nat.add (Nat.mul 3 off) (Nat.mul 5 L1h)) p3_5.1 p3_5.2 false)))
          (baseRamp48 3 280 1 36 0 12 false w3) : ℕ) : ℝ) =
      (b3_pq : ℝ) +
      ((pqBaseTerm 3 280 1 12 (3 * off + 4 * L1h) p3_4.1 p3_4.2 false : ℕ) : ℝ) +
      ((pqBaseTerm 3 280 1 12 (3 * off + 5 * L1h) p3_5.1 p3_5.2 false : ℕ) : ℝ) +
      ((baseRamp48 3 280 1 36 0 12 false w3 : ℕ) : ℝ) := by
    have hnat_add : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
    have hnat_mul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
    simp only [hnat_add, hnat_mul, Nat.cast_add]; ring
  rw [hc3, hb3_top_cast, hb3_pq_cast]
  simp only [mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    b3_00 b3_01) b3_02) b3_03) b3_10) b3_11) b3_12) b3_20) b3_21) b3_30) hb3_4) hb3_5) hb3_ramp

end Band1K3B1
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundEven
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem oddMainStep96_word (k cNum shFinal U0 : ℕ)
    (hk8 : k ≤ 8) (hsh : shFinal ≤ 96) (hcNum : cNum ≤ 782936746)
    (hU0_lo : 6 ≤ U0) (hU0_hi : U0 + 65536 ≤ 137390000)
    (rf : ℕ → ℕ) (hrf : ∀ pos, rf pos < 2 ^ 36)
    (pW pXW W prevM : ℕ)
    (hpW : pW = word (2 ^ 96) 5 (fun i => rf (U0 - 5 + i)))
    (hpXW : pXW = word (2 ^ 96) 5 (fun i => (U0 - 5 + i) * rf (U0 - 5 + i)))
    (hW : W = word (2 ^ 96) 65536 (fun u => rf (U0 + u)))
    (hprevM : prevM = (65536 * (∑ d ∈ range 6, (U0 - 1 - d) * rf (U0 - 1 - d)) -
        2049 * k * (∑ d ∈ range 6, rf (U0 - 1 - d))) / 65536) :
    let mAt (V : ℕ) : ℕ :=
      (65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) - 2049 * k * (∑ d ∈ range 6, rf (V - d))) / 65536
    oddMainStep96 mkS2FusionCtx k cNum shFinal U0 pW pXW W prevM =
      word (2 ^ 96) 65536 (fun u =>
        (cNum * (((65536 - 2049 * k) * mAt (U0 + u) + 2049 * k * mAt (U0 + u - 1)) / 65536)) / 2 ^ shFinal) := by
  set mAt : ℕ → ℕ := fun V =>
    (65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) - 2049 * k * (∑ d ∈ range 6, rf (V - d))) / 65536
  have hXW : Nat.add (Nat.mul U0 W) (idxMul96 mkS2FusionCtx.idxMs W) =
      word (2 ^ 96) 65536 (fun u => (U0 + u) * rf (U0 + u)) := by
    change U0 * W + idxMul96 mkIdxMasks96 W = _
    rw [hW, idxMul96_sound _ (fun u _ => (hrf _).trans (by norm_num)), word_mul_left, word_add]
    apply word_congr; intro u _; ring
  have hsW_lt : ∀ V, ∑ d ∈ range 6, rf (V - d) < 6 * 2 ^ 36 := fun V => by
    have h := Finset.sum_lt_sum_of_nonempty (s := range 6) (by simp) (fun d _ => hrf (V - d))
    simpa [Finset.sum_const] using h
  have hsXW_lt : ∀ V, V ≤ 137390000 → ∑ d ∈ range 6, (V - d) * rf (V - d) < 6 * 137390000 * 2 ^ 36 := fun V hV => by
    have h : ∑ d ∈ range 6, (V - d) * rf (V - d) < ∑ _d ∈ range 6, (137390000 * 2 ^ 36) :=
      Finset.sum_lt_sum_of_nonempty (by simp) (fun d _ => by
        calc (V - d) * rf (V - d) ≤ 137390000 * rf (V - d) := Nat.mul_le_mul_right _ (by omega)
          _ < 137390000 * 2 ^ 36 := Nat.mul_lt_mul_of_pos_left (hrf _) (by norm_num))
    simpa [Finset.sum_const, mul_assoc] using h
  have hm_lt : ∀ V, V ≤ 137390000 → mAt V < 6 * 137390000 * 2 ^ 36 := fun V hV => by
    dsimp [mAt]
    calc _ ≤ (65536 * (∑ d ∈ range 6, (V - d) * rf (V - d))) / 65536 := Nat.div_le_div_right (Nat.sub_le _ _)
      _ = ∑ d ∈ range 6, (V - d) * rf (V - d) := Nat.mul_div_right _ (by norm_num)
      _ < 6 * 137390000 * 2 ^ 36 := hsXW_lt V hV
  have hS6W := s2SlidingSum6Word96_word (fun i => rf (U0 - 5 + i)) (fun u => rf (U0 + u)) 65536 pW W
    (by norm_num) hpW hW (fun v hv => by
      have heq : sum6Window (fun i => rf (U0 - 5 + i)) (fun u => rf (U0 + u)) v =
          ∑ d ∈ range 6, rf (U0 + v - d) := by
        rw [sum6Window]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd6 : d < 6 := Finset.mem_range.mp hd
        split_ifs with h
        · exact congrArg rf (by omega)
        · exact congrArg rf (by omega)
      rw [heq]; exact (hsW_lt _).trans (by norm_num))
  have hS6XW := s2SlidingSum6Word96_word
    (fun i => (U0 - 5 + i) * rf (U0 - 5 + i)) (fun u => (U0 + u) * rf (U0 + u)) 65536 pXW _
    (by norm_num) hpXW hXW (fun v hv => by
      have heq : sum6Window (fun i => (U0 - 5 + i) * rf (U0 - 5 + i)) (fun u => (U0 + u) * rf (U0 + u)) v =
          ∑ d ∈ range 6, (U0 + v - d) * rf (U0 + v - d) := by
        rw [sum6Window]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd6 : d < 6 := Finset.mem_range.mp hd
        split_ifs with h <;> exact congrArg (fun x => x * rf x) (by omega)
      rw [heq]; exact (hsXW_lt _ (by omega)).trans (by norm_num))
  set eW : ℕ → ℕ := fun v => ∑ d ∈ range 6, s2ExtSeq6 (fun i => rf (U0 - 5 + i)) (fun u => rf (U0 + u)) 65536 (v + d)
  set eXW : ℕ → ℕ := fun v => ∑ d ∈ range 6,
    s2ExtSeq6 (fun i => (U0 - 5 + i) * rf (U0 - 5 + i)) (fun u => (U0 + u) * rf (U0 + u)) 65536 (v + d)
  have hno_borrow : ∀ v < 5 + 65536, 2049 * k * eW v ≤ 65536 * eXW v := by
    intro v _
    dsimp [eW, eXW]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [s2ExtSeq6_rf_eq U0 (by omega), s2ExtSeq6_xrf_eq U0 (by omega)]
    split_ifs with h
    · have h1 : 2049 * k ≤ 65536 * (U0 + (v + d) - 5) := by
        have hv1 : 1 ≤ U0 + (v + d) - 5 := by omega
        calc 2049 * k ≤ 65536 * 1 := by omega
          _ ≤ 65536 * (U0 + (v + d) - 5) := Nat.mul_le_mul_left 65536 hv1
      calc 2049 * k * rf (U0 + (v + d) - 5)
          ≤ 65536 * (U0 + (v + d) - 5) * rf (U0 + (v + d) - 5) := Nat.mul_le_mul_right _ h1
        _ = 65536 * ((U0 + (v + d) - 5) * rf (U0 + (v + d) - 5)) := by ring
    · simp
  have heXW_lt : ∀ v < 5 + 65536, 65536 * eXW v < 2 ^ 96 := by
    intro v _
    have h1 : eXW v < 6 * 137390000 * 2 ^ 36 := by
      dsimp [eXW]
      have h : ∑ d ∈ range 6, s2ExtSeq6 (fun i => (U0 - 5 + i) * rf (U0 - 5 + i)) (fun u => (U0 + u) * rf (U0 + u)) 65536 (v + d) <
          ∑ _d ∈ range 6, (137390000 * 2 ^ 36) :=
        Finset.sum_lt_sum_of_nonempty (by simp) (fun d _ => by
          rw [s2ExtSeq6_xrf_eq U0 (by omega)]
          split_ifs with hlt
          · calc (U0 + (v + d) - 5) * rf (U0 + (v + d) - 5)
                < (U0 + (v + d) - 5) * 2 ^ 36 := Nat.mul_lt_mul_of_pos_left (hrf _) (by omega)
              _ ≤ 137390000 * 2 ^ 36 := Nat.mul_le_mul_right _ (by omega)
          · positivity)
      simpa [Finset.sum_const, mul_assoc] using h
    calc 65536 * eXW v < 65536 * (6 * 137390000 * 2 ^ 36) := Nat.mul_lt_mul_of_pos_left h1 (by norm_num)
      _ < 2 ^ 96 := by norm_num
  have hlo80 : mkS2FusionCtx.maskLo80 = rep 96 65536 ((1 <<< (96 - 16)) - 1) := mkS2FusionCtx_maskLo80
  have hmaskF : rep2T 96 16 (Nat.sub (Nat.shiftLeft 1 (Nat.sub 96 shFinal)) 1) =
      rep 96 65536 ((1 <<< (96 - shFinal)) - 1) := rep2T_96_16_sub_shiftLeft_sub shFinal hsh
  unfold oddMainStep96
  extract_lets mAt' XW s6XW s6W dK num1 mCur mPrev wCur blend mBlend scaled maskHiF
  have hs6XW' : s6XW = word (2 ^ 96) (5 + 65536) eXW := by dsimp only [s6XW, XW]; exact hS6XW.1
  have hs6W' : s6W = word (2 ^ 96) (5 + 65536) eW := hS6W.1
  have hnum1 : num1 = word (2 ^ 96) (5 + 65536) (fun v => 65536 * eXW v - 2049 * k * eW v) := by
    dsimp only [num1, dK]; rw [hs6XW', hs6W']
    change (word (2 ^ 96) (5 + 65536) eXW <<< 16) - (2049 * k) * word (2 ^ 96) (5 + 65536) eW = _
    rw [Nat.shiftLeft_eq, mul_comm _ (2 ^ 16), word_mul_left, word_mul_left,
      word_sub (2 ^ 96) (5 + 65536) _ _ (by simpa using hno_borrow)]
  have hmCur : mCur = word (2 ^ 96) 65536 (fun u => mAt (U0 + u)) := by
    dsimp only [mCur]; rw [hnum1]
    rw [shiftFloor96_word_out 16 65536 (5 + 65536) (by norm_num) (by omega) _
      (fun v hv => lt_of_le_of_lt (Nat.sub_le _ _) (heXW_lt v hv)) _ _ hlo80 rfl]
    apply word_congr; intro u hu; dsimp [mAt, eXW, eW]
    have h1 : (∑ d ∈ range 6, s2ExtSeq6 (fun i => (U0 - 5 + i) * rf (U0 - 5 + i)) (fun u => (U0 + u) * rf (U0 + u)) 65536 (u + d)) =
        ∑ d ∈ range 6, (U0 + u - d) * rf (U0 + u - d) := by
      simp_rw [s2ExtSeq6_xrf_eq U0 (by omega)]; exact sum6_ext_eq U0 hU0_lo (fun p => p * rf p) u hu
    have h2 : (∑ d ∈ range 6, s2ExtSeq6 (fun i => rf (U0 - 5 + i)) (fun u => rf (U0 + u)) 65536 (u + d)) =
        ∑ d ∈ range 6, rf (U0 + u - d) := by
      simp_rw [s2ExtSeq6_rf_eq U0 (by omega)]; exact sum6_ext_eq U0 hU0_lo rf u hu
    rw [h1, h2]
  have hmPrev : mPrev = word (2 ^ 96) 65536 (fun u => mAt (U0 + u - 1)) := by
    dsimp only [mPrev]; rw [hmCur]; unfold shiftPrev1_96
    have hp1 : prevM = word (2 ^ 96) 1 (fun _ => mAt (U0 - 1)) := by
      simp [word, T784G4.Stage2.FusionBridge.word, hprevM, mAt]
    rw [hp1, shiftPrevK_96_sound 1 (by norm_num) _ _
      (fun _ _ => (hm_lt _ (by omega)).trans (by norm_num))
      (fun u hu => (hm_lt _ (by omega)).trans (by norm_num))]
    apply word_congr; intro u _
    cases u with
    | zero => simp
    | succ v => simp only [show ¬ (v + 1 < 1) by omega, ↓reduceIte]; exact congrArg mAt (by omega)
  have hblend : blend = word (2 ^ 96) 65536 (fun u => (65536 - 2049 * k) * mAt (U0 + u) + 2049 * k * mAt (U0 + u - 1)) := by
    dsimp only [blend, wCur, dK]; rw [hmCur, hmPrev]
    change (65536 - 2049 * k) * word (2 ^ 96) 65536 _ + (2049 * k) * word (2 ^ 96) 65536 _ = _
    rw [word_mul_left, word_mul_left, word_add]
  have hblend_lt : ∀ u < 65536,
      (65536 - 2049 * k) * mAt (U0 + u) + 2049 * k * mAt (U0 + u - 1) < 65536 * (6 * 137390000 * 2 ^ 36) := by
    intro u hu
    exact nat_blend_lt k _ _ _ (by omega) (hm_lt (U0 + u) (by omega)) (hm_lt (U0 + u - 1) (by omega))
  have hmBlend : mBlend = word (2 ^ 96) 65536 (fun u => ((65536 - 2049 * k) * mAt (U0 + u) + 2049 * k * mAt (U0 + u - 1)) / 65536) := by
    dsimp only [mBlend]; rw [hblend]
    exact shiftFloor96_word_out 16 65536 65536 (by norm_num) (le_refl _) _
      (fun u hu => (hblend_lt u hu).trans (by norm_num)) _ _ hlo80 rfl
  have hscaled : scaled = word (2 ^ 96) 65536 (fun u => cNum * (((65536 - 2049 * k) * mAt (U0 + u) + 2049 * k * mAt (U0 + u - 1)) / 65536)) := by
    dsimp only [scaled]; rw [hmBlend]; exact word_mul_left _ _ _ _
  have hsc_lt : ∀ u < 65536,
      cNum * (((65536 - 2049 * k) * mAt (U0 + u) + 2049 * k * mAt (U0 + u - 1)) / 65536) < 2 ^ 96 := by
    intro u hu
    have h1 : ((65536 - 2049 * k) * mAt (U0 + u) + 2049 * k * mAt (U0 + u - 1)) / 65536 < 6 * 137390000 * 2 ^ 36 :=
      Nat.div_lt_of_lt_mul (hblend_lt u hu)
    calc _ ≤ 782936746 * (6 * 137390000 * 2 ^ 36) := Nat.mul_le_mul hcNum (le_of_lt h1)
      _ < 2 ^ 96 := by norm_num
  rw [hscaled]
  dsimp only [maskHiF]
  exact shiftFloor96_word_out shFinal 65536 65536 hsh (le_refl _) _ hsc_lt _ _ hmaskF rfl

theorem evenMainStep96_word (k cNum shFinal U0 : ℕ)
    (hk8 : k ≤ 8) (hsh : shFinal ≤ 38) (hcNum : cNum ≤ 391468374)
    (hU0_lo : 6 ≤ U0) (hU0_hi : U0 + 65536 ≤ 137390000)
    (rf : ℕ → ℕ) (hrf : ∀ pos, rf pos < 2 ^ 36)
    (pW pXW W nextM : ℕ)
    (hpW : pW = word (2 ^ 96) 5 (fun i => rf (U0 - 5 + i)))
    (hpXW : pXW = word (2 ^ 96) 5 (fun i => (U0 - 5 + i) * rf (U0 - 5 + i)))
    (hW : W = word (2 ^ 96) 65536 (fun u => rf (U0 + u)))
    (hnextM : nextM = (65536 * (∑ d ∈ range 6, (U0 + 65536 - d) * rf (U0 + 65536 - d)) +
        2049 * k * (∑ d ∈ range 6, rf (U0 + 65536 - d)) + 65535) / 65536) :
    let mAt (V : ℕ) : ℕ :=
      (65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) + 2049 * k * (∑ d ∈ range 6, rf (V - d)) + 65535) / 65536
    evenMainStep96 mkS2FusionCtx k cNum shFinal U0 pW pXW W nextM =
      word (2 ^ 96) 65536 (fun u =>
        (cNum * (((65536 - 2049 * k) * mAt (U0 + u) + 2049 * k * mAt (U0 + u + 1) + 65535) / 65536) +
          (2 ^ shFinal - 1)) / 2 ^ shFinal) := by
  set mAt : ℕ → ℕ := fun V =>
    (65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) + 2049 * k * (∑ d ∈ range 6, rf (V - d)) + 65535) / 65536
  have hXW : Nat.add (Nat.mul U0 W) (idxMul96 mkS2FusionCtx.idxMs W) =
      word (2 ^ 96) 65536 (fun u => (U0 + u) * rf (U0 + u)) := by
    change U0 * W + idxMul96 mkIdxMasks96 W = _
    rw [hW, idxMul96_sound _ (fun u _ => (hrf _).trans (by norm_num)), word_mul_left, word_add]
    apply word_congr; intro u _; ring
  have hsW_lt : ∀ V, ∑ d ∈ range 6, rf (V - d) < 6 * 2 ^ 36 := fun V => by
    have h := Finset.sum_lt_sum_of_nonempty (s := range 6) (by simp) (fun d _ => hrf (V - d))
    simpa [Finset.sum_const] using h
  have hsXW_lt : ∀ V, V ≤ 137390000 → ∑ d ∈ range 6, (V - d) * rf (V - d) < 6 * 137390000 * 2 ^ 36 := fun V hV => by
    have h : ∑ d ∈ range 6, (V - d) * rf (V - d) < ∑ _d ∈ range 6, (137390000 * 2 ^ 36) :=
      Finset.sum_lt_sum_of_nonempty (by simp) (fun d _ => by
        calc (V - d) * rf (V - d) ≤ 137390000 * rf (V - d) := Nat.mul_le_mul_right _ (by omega)
          _ < 137390000 * 2 ^ 36 := Nat.mul_lt_mul_of_pos_left (hrf _) (by norm_num))
    simpa [Finset.sum_const, mul_assoc] using h
  have hm_lt : ∀ V, V ≤ 137390000 → mAt V < 6 * 137390002 * 2 ^ 36 := fun V hV => by
    dsimp [mAt]
    have h1 := hsXW_lt V hV
    have h2 := hsW_lt V
    have hnum : 65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) + 2049 * k * (∑ d ∈ range 6, rf (V - d)) + 65535 <
        65536 * (6 * 137390002 * 2 ^ 36) := by
      have hdk : 2049 * k ≤ 65536 := by omega
      have ha := Nat.mul_lt_mul_of_pos_left h1 (by norm_num : 0 < 65536)
      have hb : 2049 * k * ∑ d ∈ range 6, rf (V - d) ≤ 65536 * (6 * 2 ^ 36) := Nat.mul_le_mul hdk h2.le
      calc 65536 * (∑ d ∈ range 6, (V - d) * rf (V - d)) + 2049 * k * (∑ d ∈ range 6, rf (V - d)) + 65535
          < 65536 * (6 * 137390000 * 2 ^ 36) + 65536 * (6 * 2 ^ 36) + 65535 := by linarith
        _ < 65536 * (6 * 137390002 * 2 ^ 36) := by norm_num
    exact Nat.div_lt_of_lt_mul hnum
  have hS6W := s2SlidingSum6Word96_word (fun i => rf (U0 - 5 + i)) (fun u => rf (U0 + u)) 65536 pW W
    (by norm_num) hpW hW (fun v hv => by
      have heq : sum6Window (fun i => rf (U0 - 5 + i)) (fun u => rf (U0 + u)) v =
          ∑ d ∈ range 6, rf (U0 + v - d) := by
        rw [sum6Window]; refine Finset.sum_congr rfl fun d hd => ?_
        have hd6 : d < 6 := Finset.mem_range.mp hd
        split_ifs with h <;> exact congrArg rf (by omega)
      rw [heq]; exact (hsW_lt _).trans (by norm_num))
  have hS6XW := s2SlidingSum6Word96_word
    (fun i => (U0 - 5 + i) * rf (U0 - 5 + i)) (fun u => (U0 + u) * rf (U0 + u)) 65536 pXW _
    (by norm_num) hpXW hXW (fun v hv => by
      have heq : sum6Window (fun i => (U0 - 5 + i) * rf (U0 - 5 + i)) (fun u => (U0 + u) * rf (U0 + u)) v =
          ∑ d ∈ range 6, (U0 + v - d) * rf (U0 + v - d) := by
        rw [sum6Window]; refine Finset.sum_congr rfl fun d hd => ?_
        have hd6 : d < 6 := Finset.mem_range.mp hd
        split_ifs with h <;> exact congrArg (fun x => x * rf x) (by omega)
      rw [heq]; exact (hsXW_lt _ (by omega)).trans (by norm_num))
  set eW : ℕ → ℕ := fun v => ∑ d ∈ range 6, s2ExtSeq6 (fun i => rf (U0 - 5 + i)) (fun u => rf (U0 + u)) 65536 (v + d)
  set eXW : ℕ → ℕ := fun v => ∑ d ∈ range 6,
    s2ExtSeq6 (fun i => (U0 - 5 + i) * rf (U0 - 5 + i)) (fun u => (U0 + u) * rf (U0 + u)) 65536 (v + d)
  have he_lt : ∀ v < 5 + 65536, 65536 * eXW v + 2049 * k * eW v + 65535 < 2 ^ 96 := by
    intro v _
    have h1 : eXW v < 6 * 137390000 * 2 ^ 36 := by
      dsimp [eXW]
      have h : ∑ d ∈ range 6, s2ExtSeq6 (fun i => (U0 - 5 + i) * rf (U0 - 5 + i)) (fun u => (U0 + u) * rf (U0 + u)) 65536 (v + d) <
          ∑ _d ∈ range 6, (137390000 * 2 ^ 36) :=
        Finset.sum_lt_sum_of_nonempty (by simp) (fun d _ => by
          rw [s2ExtSeq6_xrf_eq U0 (by omega)]; split_ifs with hlt
          · calc (U0 + (v + d) - 5) * rf (U0 + (v + d) - 5)
                < (U0 + (v + d) - 5) * 2 ^ 36 := Nat.mul_lt_mul_of_pos_left (hrf _) (by omega)
              _ ≤ 137390000 * 2 ^ 36 := Nat.mul_le_mul_right _ (by omega)
          · positivity)
      simpa [Finset.sum_const, mul_assoc] using h
    have h2 : eW v < 6 * 2 ^ 36 := by
      dsimp [eW]
      have h : ∑ d ∈ range 6, s2ExtSeq6 (fun i => rf (U0 - 5 + i)) (fun u => rf (U0 + u)) 65536 (v + d) <
          ∑ _d ∈ range 6, (2 ^ 36) :=
        Finset.sum_lt_sum_of_nonempty (by simp) (fun d _ => by
          rw [s2ExtSeq6_rf_eq U0 (by omega)]; split_ifs with hlt; exact hrf _; positivity)
      simpa [Finset.sum_const] using h
    have hdk : 2049 * k ≤ 65536 := by omega
    calc 65536 * eXW v + 2049 * k * eW v + 65535
        < 65536 * (6 * 137390000 * 2 ^ 36) + 65536 * (6 * 2 ^ 36) + 65535 := by
          have ha := Nat.mul_lt_mul_of_pos_left h1 (by norm_num : 0 < 65536)
          have hb : 2049 * k * eW v ≤ 65536 * (6 * 2 ^ 36) := Nat.mul_le_mul hdk h2.le
          omega
      _ < 2 ^ 96 := by norm_num
  have hadd16 : mkS2FusionCtx.add16Mask = rep 96 65536 ((1 <<< 16) - 1) := mkS2FusionCtx_add16Mask
  have hlo80 : mkS2FusionCtx.maskLo80 = rep 96 65536 ((1 <<< (96 - 16)) - 1) := mkS2FusionCtx_maskLo80
  have haddF : rep2T 96 16 (Nat.sub (Nat.shiftLeft 1 shFinal) 1) = rep 96 65536 ((1 <<< shFinal) - 1) :=
    rep2T_96_16_sub_shiftLeft shFinal (by omega)
  have hmaskF : rep2T 96 16 (Nat.sub (Nat.shiftLeft 1 (Nat.sub 96 shFinal)) 1) =
      rep 96 65536 ((1 <<< (96 - shFinal)) - 1) :=
    rep2T_96_16_sub_shiftLeft_sub shFinal (by omega)
  unfold evenMainStep96
  extract_lets mAt' XW s6XW s6W dK num1 mCur mNext wCur blend mBlend scaled addF maskHiF
  have hs6XW' : s6XW = word (2 ^ 96) (5 + 65536) eXW := by dsimp only [s6XW, XW]; exact hS6XW.1
  have hs6W' : s6W = word (2 ^ 96) (5 + 65536) eW := hS6W.1
  have hnum1 : num1 = word (2 ^ 96) (5 + 65536) (fun v => 65536 * eXW v + 2049 * k * eW v) := by
    dsimp only [num1, dK]; rw [hs6XW', hs6W']
    change (word (2 ^ 96) (5 + 65536) eXW <<< 16) + (2049 * k) * word (2 ^ 96) (5 + 65536) eW = _
    rw [Nat.shiftLeft_eq, mul_comm _ (2 ^ 16), word_mul_left, word_mul_left, word_add]
  have hmCur : mCur = word (2 ^ 96) 65536 (fun u => mAt (U0 + u)) := by
    dsimp only [mCur]; rw [hnum1]
    rw [shiftCeil96_word_out 16 65536 (5 + 65536) (by norm_num) (by omega) _
      (fun v hv => lt_of_le_of_lt (Nat.le_add_right _ 65535) (he_lt v hv))
      (fun v hv => he_lt v (by omega)) _ _ _ hadd16 hlo80 rfl]
    apply word_congr; intro u hu; dsimp [mAt, eXW, eW]
    have h1 : (∑ d ∈ range 6, s2ExtSeq6 (fun i => (U0 - 5 + i) * rf (U0 - 5 + i)) (fun u => (U0 + u) * rf (U0 + u)) 65536 (u + d)) =
        ∑ d ∈ range 6, (U0 + u - d) * rf (U0 + u - d) := by
      simp_rw [s2ExtSeq6_xrf_eq U0 (by omega)]; exact sum6_ext_eq U0 hU0_lo (fun p => p * rf p) u hu
    have h2 : (∑ d ∈ range 6, s2ExtSeq6 (fun i => rf (U0 - 5 + i)) (fun u => rf (U0 + u)) 65536 (u + d)) =
        ∑ d ∈ range 6, rf (U0 + u - d) := by
      simp_rw [s2ExtSeq6_rf_eq U0 (by omega)]; exact sum6_ext_eq U0 hU0_lo rf u hu
    rw [h1, h2]
  have hmNext : mNext = word (2 ^ 96) 65536 (fun u => mAt (U0 + u + 1)) := by
    dsimp only [mNext]; rw [hmCur]; unfold shiftNext1_96
    have hn1 : nextM = word (2 ^ 96) 1 (fun _ => mAt (U0 + 65536)) := by
      simp [word, T784G4.Stage2.FusionBridge.word, hnextM, mAt]
    rw [hn1, shiftNextK_96_sound 1 (by norm_num) _ _
      (fun _ _ => (hm_lt _ (by omega)).trans (by norm_num))
      (fun u hu => (hm_lt _ (by omega)).trans (by norm_num))]
    apply word_congr; intro u hu
    by_cases hlt : u + 1 < 65536
    · rw [ite_eq_left hlt]; exact congrArg mAt (by omega)
    · rw [ite_eq_right hlt]; exact congrArg mAt (by omega)
  have hblend : blend = word (2 ^ 96) 65536 (fun u => (65536 - 2049 * k) * mAt (U0 + u) + 2049 * k * mAt (U0 + u + 1)) := by
    dsimp only [blend, wCur, dK]; rw [hmCur, hmNext]
    change (65536 - 2049 * k) * word (2 ^ 96) 65536 _ + (2049 * k) * word (2 ^ 96) 65536 _ = _
    rw [word_mul_left, word_mul_left, word_add]
  have hblend_lt : ∀ u < 65536,
      (65536 - 2049 * k) * mAt (U0 + u) + 2049 * k * mAt (U0 + u + 1) + 65535 < 65536 * (6 * 137390003 * 2 ^ 36) := by
    intro u hu
    have hbl := nat_blend_lt k _ _ _ (by omega) (hm_lt (U0 + u) (by omega)) (hm_lt (U0 + u + 1) (by omega))
    calc _ < 65536 * (6 * 137390002 * 2 ^ 36) + 65536 := by omega
      _ < 65536 * (6 * 137390003 * 2 ^ 36) := by norm_num
  have hmBlend : mBlend = word (2 ^ 96) 65536 (fun u => ((65536 - 2049 * k) * mAt (U0 + u) + 2049 * k * mAt (U0 + u + 1) + 65535) / 65536) := by
    dsimp only [mBlend]; rw [hblend]
    exact shiftCeil96_word_out 16 65536 65536 (by norm_num) (le_refl _) _
      (fun u hu => lt_of_le_of_lt (Nat.le_add_right _ 65535) ((hblend_lt u hu).trans (by norm_num)))
      (fun u hu => (hblend_lt u hu).trans (by norm_num)) _ _ _ hadd16 hlo80 rfl
  have hscaled : scaled = word (2 ^ 96) 65536 (fun u => cNum * (((65536 - 2049 * k) * mAt (U0 + u) + 2049 * k * mAt (U0 + u + 1) + 65535) / 65536)) := by
    dsimp only [scaled]; rw [hmBlend]; exact word_mul_left _ _ _ _
  have hsc_lt : ∀ u < 65536,
      cNum * (((65536 - 2049 * k) * mAt (U0 + u) + 2049 * k * mAt (U0 + u + 1) + 65535) / 65536) + (2 ^ shFinal - 1) < 2 ^ 96 := by
    intro u hu
    have h1 : ((65536 - 2049 * k) * mAt (U0 + u) + 2049 * k * mAt (U0 + u + 1) + 65535) / 65536 < 6 * 137390003 * 2 ^ 36 :=
      Nat.div_lt_of_lt_mul (hblend_lt u hu)
    have h2 : 2 ^ shFinal ≤ 2 ^ 38 := Nat.pow_le_pow_right (by norm_num) hsh
    calc _ ≤ 391468374 * (6 * 137390003 * 2 ^ 36) + 2 ^ 38 := by have := Nat.mul_le_mul hcNum h1.le; omega
      _ < 2 ^ 96 := by norm_num
  rw [hscaled]
  dsimp only [addF, maskHiF]
  exact shiftCeil96_word_out shFinal 65536 65536 (by omega) (le_refl _) _
    (fun u hu => lt_of_le_of_lt (Nat.le_add_right _ _) (hsc_lt u hu)) hsc_lt _ _ _ haddF hmaskF rfl

end FusionSoundEven
end T784G4.Stage2
namespace T784G4.Stage2
section PenBridge
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem penOddBand96_word (shPen slack s w idxBase U0 W win : ℕ)
    (csPos csNeg : List ℕ)
    (hsh : shPen ≤ 16) (hslack : slack ≤ 160) (hw36 : w ≤ 36)
    (hs1 : 1 ≤ s) (hpos : csPos.length = s) (hs4 : s ≤ 4) (hneg : csNeg.length ≤ 4)
    (hsum : (csPos ++ csNeg).sum ≤ 800)
    (hU0_lo : 48 ≤ U0) (hU0_hi : U0 + 65536 ≤ 137390000)
    (hW : W = word (2 ^ 96) 65536 (fun u => readFineAt s w idxBase (U0 + u) win)) :
    penOddBand96 mkS2FusionCtx shPen slack s w idxBase U0 W win csPos csNeg =
      word (2 ^ 96) 65536 (fun u =>
        let U := U0 + u
        let dmW := scalarWDown s w idxBase (U + (s - 1)) win (csPos ++ csNeg)
        (U * (dmW + slack) + (2 ^ shPen - 1)) / 2 ^ shPen) := by
  have hnxt := swarWNext_word s w idxBase U0 W win hw36 hW csPos (by omega)
  have hprv := swarWPrev_word s w idxBase U0 W win hw36 hU0_lo hW csNeg 1 (by omega)
  unfold penOddBand96
  extract_lets rf dmW dmSlack scaled addP maskHiP
  set dmFn : ℕ → ℕ := fun u => scalarWDown s w idxBase (U0 + u + (s - 1)) win (csPos ++ csNeg)
  have hdmW' : dmW = word (2 ^ 96) 65536 dmFn := by
    dsimp only [dmW, rf]
    rw [hnxt, hprv]
    change word (2 ^ 96) 65536 _ + word (2 ^ 96) 65536 _ = _
    rw [word_add]
    apply word_congr; intro u _
    dsimp [dmFn]
    rw [scalarWDown_append, hpos,
      show U0 + u + (s - 1) = U0 + u + s - 1 by omega,
      show U0 + u + s - 1 - s = U0 + u - 1 by omega]
  have hdm_lt : ∀ u < 65536, dmFn u ≤ 800 * 2 ^ 36 := fun u _ =>
    (scalarWDown_le s w idxBase win hw36 (csPos ++ csNeg) _).trans (Nat.mul_le_mul_right _ hsum)
  have hslack_w : dmSlack = word (2 ^ 96) 65536 (fun u => dmFn u + slack) := by
    dsimp only [dmSlack]
    rw [hdmW']
    by_cases hs0 : slack = 0
    · subst hs0; simp
    · have hne : Nat.beq slack 0 = false := Bool.eq_false_iff.mpr fun h => hs0 (Nat.eq_of_beq_eq_true h)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h16 : (2 ^ 16 : ℕ) = 65536 := by norm_num
      have ht := rep2T_eq_rep 16 96 slack (by norm_num) (by omega)
      rw [h16] at ht
      rw [ht, rep_eq 96 65536 slack (by norm_num)]
      exact word_add _ _ _ _
  have hsc_w : scaled = word (2 ^ 96) 65536 (fun u => (U0 + u) * (dmFn u + slack)) := by
    dsimp only [scaled]
    rw [hslack_w]
    change U0 * word (2 ^ 96) 65536 _ + idxMul96 mkIdxMasks96 (word (2 ^ 96) 65536 _) = _
    rw [idxMul96_sound _ (fun u hu => by have := hdm_lt u hu; omega), word_mul_left, word_add]
    apply word_congr; intro u _; ring
  have hsc_lt : ∀ u < 65536, (U0 + u) * (dmFn u + slack) + (2 ^ shPen - 1) < 2 ^ 96 := by
    intro u hu
    have h1 := hdm_lt u hu
    have h2 : 2 ^ shPen ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hsh
    have huU : U0 + u ≤ 137390000 := by omega
    have hds : dmFn u + slack ≤ 800 * 2 ^ 36 + 160 := by omega
    have h12 : (U0 + u) * (dmFn u + slack) ≤ 137390000 * (800 * 2 ^ 36 + 160) := Nat.mul_le_mul huU hds
    calc _ ≤ 137390000 * (800 * 2 ^ 36 + 160) + 2 ^ 16 := by omega
      _ < 2 ^ 96 := by norm_num
  have haddP : addP = rep 96 65536 ((1 <<< shPen) - 1) := by
    dsimp only [addP]; exact rep2T_96_16_sub_shiftLeft shPen (by omega)
  have hmaskP : maskHiP = rep 96 65536 ((1 <<< (96 - shPen)) - 1) := by
    dsimp only [maskHiP]; exact rep2T_96_16_sub_shiftLeft_sub shPen (by omega)
  rw [hsc_w]
  exact shiftCeil96_word_out shPen 65536 65536 (by omega) (le_refl _) _
    (fun u hu => lt_of_le_of_lt (Nat.le_add_right _ _) (hsc_lt u hu)) hsc_lt _ _ _ haddP hmaskP rfl

end PenBridge
end T784G4.Stage2
namespace T784G4.Stage2
section PenEvenBridge
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem penEvenBand96_word (qCoeff shPen s w idxBase U0 pW W win : ℕ) (cs : List ℕ)
    (hq : qCoeff ≤ 560) (hsh : shPen ≤ 16) (hw36 : w ≤ 36)
    (hs : s ≤ 4) (hcs : cs.length ≤ 8) (hsum : cs.sum ≤ 800)
    (hU0_lo : 48 ≤ U0) (hU0_hi : U0 + 65536 ≤ 137390000)
    (hpW : pW = word (2 ^ 96) 5 (fun i => readFineAt s w idxBase (U0 - 5 + i) win))
    (hW : W = word (2 ^ 96) 65536 (fun u => readFineAt s w idxBase (U0 + u) win)) :
    penEvenBand96 mkS2FusionCtx qCoeff shPen s w idxBase U0 pW W win cs =
      word (2 ^ 96) 65536 (fun u =>
        let U := U0 + u
        let dmW := scalarWDown s w idxBase (U + s - 6) win cs
        let q84 := scalarSumLen s w idxBase 48 (U + 36) win + scalarSumLen s w idxBase 48 U win
        (U * dmW + qCoeff * q84 + (2 ^ shPen - 1)) / 2 ^ shPen) := by
  set rf : ℕ → ℕ := fun pos => readFineAt s w idxBase pos win
  have hrf_lt : ∀ pos, rf pos < 2 ^ 36 := fun pos =>
    (readFineAt_lt s w idxBase pos win).trans_le (Nat.pow_le_pow_right (by norm_num) hw36)
  have hsumLen_lt : ∀ len pos, scalarSumLen s w idxBase len pos win ≤ len * 2 ^ 36 := fun len pos => by
    rw [scalarSumLen_eq_sum]
    have h := Finset.sum_le_sum (s := range len) fun d _ => le_of_lt (hrf_lt (pos - d))
    simpa [Finset.sum_const] using h
  have hdm_w2 : penEvenDm96 s w idxBase U0 W win cs =
      word (2 ^ 96) 65536 (fun u => scalarWDown s w idxBase (U0 + u + s - 6) win cs) := by
    unfold penEvenDm96
    rw [swarWPrev_word s w idxBase U0 W win hw36 hU0_lo hW cs (Nat.sub 6 s) (by change 6 - s + cs.length ≤ 48; omega)]
    apply word_congr; intro u _
    exact congrArg (fun p => scalarWDown s w idxBase p win cs) (by change U0 + u - (6 - s) = U0 + u + s - 6; omega)
  have hs6_raw := s2SlidingSum6Word96_word (fun i => rf (U0 - 5 + i)) (fun u => rf (U0 + u)) 65536 pW W
    (by norm_num) hpW hW (fun v hv => by
      have heq : sum6Window (fun i => rf (U0 - 5 + i)) (fun u => rf (U0 + u)) v =
          scalarSumLen s w idxBase 6 (U0 + v) win := by
        rw [sum6Window, scalarSumLen_eq_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd6 : d < 6 := Finset.mem_range.mp hd
        split_ifs with h <;> exact congrArg rf (by omega)
      rw [heq]; exact (hsumLen_lt 6 _).trans_lt (by norm_num))
  have hs6_w : Nat.land (slidingSum6Word96 pW W) (onesMask 6291456) =
      word (2 ^ 96) 65536 (fun u => scalarSumLen s w idxBase 6 (U0 + u) win) := by
    change slidingSum6Word96 pW W &&& ((1 <<< 6291456) - 1) = _
    rw [show (6291456 : ℕ) = 96 * 65536 by norm_num, hs6_raw.2]
    apply word_congr; intro u hu
    rw [sum6Window, scalarSumLen_eq_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd6 : d < 6 := Finset.mem_range.mp hd
    split_ifs with h <;> exact congrArg rf (by omega)
  have hs12_w : Nat.add (word (2 ^ 96) 65536 (fun u => scalarSumLen s w idxBase 6 (U0 + u) win))
        (shiftPrevK_96 6 (packSeq96 (fun pos => scalarSumLen s w idxBase 6 pos win) (Nat.sub U0 6) 6)
          (word (2 ^ 96) 65536 (fun u => scalarSumLen s w idxBase 6 (U0 + u) win))) =
      word (2 ^ 96) 65536 (fun u => scalarSumLen s w idxBase 12 (U0 + u) win) := by
    simpa [show (6 + 6 : ℕ) = 12 from rfl] using scalarSumLen_double_word s w idxBase 6 U0 win (by norm_num) hw36 hU0_lo
  have hs24_w : Nat.add (word (2 ^ 96) 65536 (fun u => scalarSumLen s w idxBase 12 (U0 + u) win))
        (shiftPrevK_96 12 (packSeq96 (fun pos => scalarSumLen s w idxBase 12 pos win) (Nat.sub U0 12) 12)
          (word (2 ^ 96) 65536 (fun u => scalarSumLen s w idxBase 12 (U0 + u) win))) =
      word (2 ^ 96) 65536 (fun u => scalarSumLen s w idxBase 24 (U0 + u) win) := by
    simpa [show (12 + 12 : ℕ) = 24 from rfl] using scalarSumLen_double_word s w idxBase 12 U0 win (by norm_num) hw36 hU0_lo
  have hs48_w : Nat.add (word (2 ^ 96) 65536 (fun u => scalarSumLen s w idxBase 24 (U0 + u) win))
        (shiftPrevK_96 24 (packSeq96 (fun pos => scalarSumLen s w idxBase 24 pos win) (Nat.sub U0 24) 24)
          (word (2 ^ 96) 65536 (fun u => scalarSumLen s w idxBase 24 (U0 + u) win))) =
      word (2 ^ 96) 65536 (fun u => scalarSumLen s w idxBase 48 (U0 + u) win) := by
    simpa [show (24 + 24 : ℕ) = 48 from rfl] using scalarSumLen_double_word s w idxBase 24 U0 win (by norm_num) hw36 hU0_lo
  have hf48_lt : ∀ pos, scalarSumLen s w idxBase 48 pos win < 2 ^ 96 := fun p =>
    (hsumLen_lt 48 p).trans_lt (by norm_num)
  have hq84_w : Nat.add (shiftNextK_96 36 (packSeq96 (fun pos => scalarSumLen s w idxBase 48 pos win) (Nat.add U0 65536) 36)
        (word (2 ^ 96) 65536 (fun u => scalarSumLen s w idxBase 48 (U0 + u) win)))
      (word (2 ^ 96) 65536 (fun u => scalarSumLen s w idxBase 48 (U0 + u) win)) =
      word (2 ^ 96) 65536 (fun u => scalarSumLen s w idxBase 48 (U0 + u + 36) win + scalarSumLen s w idxBase 48 (U0 + u) win) := by
    rw [packSeq96_sound _ (U0 + 65536) 36 (fun _ _ => hf48_lt _),
      shiftNextK_96_sound 36 (by norm_num) _ _ (fun _ _ => hf48_lt _) (fun _ _ => hf48_lt _)]
    change word (2 ^ 96) 65536 _ + word (2 ^ 96) 65536 _ = _
    rw [word_add]; apply word_congr; intro u hu
    split_ifs with hlt
    · rw [show U0 + (u + 36) = U0 + u + 36 by omega]
    · rw [show Nat.add U0 65536 + (u + 36 - 65536) = U0 + u + 36 by
        change U0 + 65536 + (u + 36 - 65536) = U0 + u + 36; omega]
  have hq_word : penEvenQ84_96 s w idxBase U0 pW W win =
      word (2 ^ 96) 65536 (fun u => scalarSumLen s w idxBase 48 (U0 + u + 36) win + scalarSumLen s w idxBase 48 (U0 + u) win) := by
    unfold penEvenQ84_96
    extract_lets s6 f6 s12 f12 s24 f24 s48 f48
    have hs6' : s6 = word (2 ^ 96) 65536 (fun u => scalarSumLen s w idxBase 6 (U0 + u) win) := hs6_w
    have hs12' : s12 = word (2 ^ 96) 65536 (fun u => scalarSumLen s w idxBase 12 (U0 + u) win) := by
      change Nat.add s6 (shiftPrevK_96 6 (packSeq96 (fun pos => scalarSumLen s w idxBase 6 pos win) (Nat.sub U0 6) 6) s6) = _
      rw [hs6']; exact hs12_w
    have hs24' : s24 = word (2 ^ 96) 65536 (fun u => scalarSumLen s w idxBase 24 (U0 + u) win) := by
      change Nat.add s12 (shiftPrevK_96 12 (packSeq96 (fun pos => scalarSumLen s w idxBase 12 pos win) (Nat.sub U0 12) 12) s12) = _
      rw [hs12']; exact hs24_w
    have hs48' : s48 = word (2 ^ 96) 65536 (fun u => scalarSumLen s w idxBase 48 (U0 + u) win) := by
      change Nat.add s24 (shiftPrevK_96 24 (packSeq96 (fun pos => scalarSumLen s w idxBase 24 pos win) (Nat.sub U0 24) 24) s24) = _
      rw [hs24']; exact hs48_w
    change Nat.add (shiftNextK_96 36 (packSeq96 (fun pos => scalarSumLen s w idxBase 48 pos win) (Nat.add U0 65536) 36) s48) s48 = _
    rw [hs48']; exact hq84_w
  unfold penEvenBand96
  extract_lets dmW q84 udm scaled addP maskHiP
  set dmFn : ℕ → ℕ := fun u => scalarWDown s w idxBase (U0 + u + s - 6) win cs
  set qFn : ℕ → ℕ := fun u =>
    scalarSumLen s w idxBase 48 (U0 + u + 36) win + scalarSumLen s w idxBase 48 (U0 + u) win
  have hdmW' : dmW = word (2 ^ 96) 65536 dmFn := hdm_w2
  have hq84' : q84 = word (2 ^ 96) 65536 qFn := hq_word
  have hdm_lt : ∀ u < 65536, dmFn u ≤ 800 * 2 ^ 36 := fun u _ =>
    (scalarWDown_le s w idxBase win hw36 cs _).trans (Nat.mul_le_mul_right _ hsum)
  have hq_lt : ∀ u < 65536, qFn u ≤ 96 * 2 ^ 36 := fun u _ => by
    dsimp [qFn]; have := hsumLen_lt 48 (U0 + u + 36); have := hsumLen_lt 48 (U0 + u); omega
  have hudm_w : udm = word (2 ^ 96) 65536 (fun u => (U0 + u) * dmFn u) := by
    change Nat.add (Nat.mul U0 dmW) (idxMul96 mkS2FusionCtx.idxMs dmW) = _
    rw [hdmW']
    change U0 * word (2 ^ 96) 65536 _ + idxMul96 mkIdxMasks96 (word (2 ^ 96) 65536 _) = _
    rw [idxMul96_sound _ (fun u hu => (hdm_lt u hu).trans_lt (by norm_num)), word_mul_left, word_add]
    apply word_congr; intro u _; ring
  have hsc_w : scaled = word (2 ^ 96) 65536 (fun u => (U0 + u) * dmFn u + qCoeff * qFn u) := by
    change Nat.add udm (Nat.mul qCoeff q84) = _
    rw [hudm_w, hq84']
    change word (2 ^ 96) 65536 _ + qCoeff * word (2 ^ 96) 65536 _ = _
    rw [word_mul_left, word_add]
  have hsc_lt : ∀ u < 65536, (U0 + u) * dmFn u + qCoeff * qFn u + (2 ^ shPen - 1) < 2 ^ 96 := by
    intro u hu
    have h1 := hdm_lt u hu; have h2 := hq_lt u hu
    have h3 : 2 ^ shPen ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hsh
    have huU : U0 + u ≤ 137390000 := by omega
    calc _ ≤ 137390000 * (800 * 2 ^ 36) + 560 * (96 * 2 ^ 36) + 2 ^ 16 := by
          have h12 : (U0 + u) * dmFn u ≤ 137390000 * (800 * 2 ^ 36) := Nat.mul_le_mul huU h1
          have hqB : qCoeff * qFn u ≤ 560 * (96 * 2 ^ 36) := Nat.mul_le_mul hq h2
          omega
      _ < 2 ^ 96 := by norm_num
  have haddP : addP = rep 96 65536 ((1 <<< shPen) - 1) := rep2T_96_16_sub_shiftLeft shPen (by omega)
  have hmaskP : maskHiP = rep 96 65536 ((1 <<< (96 - shPen)) - 1) := rep2T_96_16_sub_shiftLeft_sub shPen (by omega)
  exact shiftCeil96_word_out shPen 65536 65536 (by omega) (le_refl _) _
    (fun u hu => lt_of_le_of_lt (Nat.le_add_right _ _) (hsc_lt u hu)) hsc_lt _ _ _ haddP hmaskP hsc_w

end PenEvenBridge
end T784G4.Stage2
namespace T784G4.Stage2
section PenDomB
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem scalarPenAt_ge_penalties (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (hb1 : Band1Sound b1) (hb2 : Band2Sound b2) (hb4 : Band4Sound b4)
    (U : ℕ) (hU_lo : jMin ≤ U) (hU_hi : U ≤ jMax) :
    penTotalScaled T784G4.Stage1.splitMap U ≤ (scalarPenAt b1 b2 b4 U : ℝ) := by
  have hoff4 : off % 4 = 0 := by decide
  have hbase4 : (jMin - 48) % 4 = 0 := by decide
  have hj48 : 48 ≤ jMin := by decide
  have h2 := penEven_dom T784G4.Stage1.splitMap 2 35 8 1 32 pShift2 (jMin - 48) b1.w2 U [3, 44]
    (Or.inl rfl) (by decide) (by norm_num) (by norm_num) hU_lo hU_hi (by decide) (by decide)
    (fun t ht => by interval_cases t; constructor <;> (unfold cK cDM deltaK eps1 commonScale; norm_num))
    (by unfold cK commonScale; norm_num)
    (fun m hlo hhi => by
      have hr := readFineAt_of_div 1 32 (jMin - 48) (2 * off + 1 * m) b1.w2 (Or.inl rfl) (by omega) (by omega)
      rw [hr]
      have hidx : (2 * off + 1 * m - (jMin - 48)) / 1 < winLen1 := by
        have hwl : jMax + 36 < (jMin - 48) + winLen1 := by decide
        omega
      have hsub : winOff2 + (2 * off + 1 * m - (jMin - 48)) / 1 = m := by
        have hw : 2 * off + winOff2 = jMin - 48 := by decide
        omega
      have hle := hb1.1 _ hidx
      rw [hsub] at hle
      rw [fK_eq_fk1 _ 2 m (by norm_num)]
      exact hle)
  have h3 := penOdd_dom T784G4.Stage1.splitMap 3 12 0 1 36 pShift3 (jMin - 48) b1.w3 U [43, 5]
    (Or.inl rfl) (by decide) (by norm_num) (by norm_num) hU_lo hU_hi (by decide) (by decide) (Or.inl rfl)
    (fun t ht => by interval_cases t; constructor <;> (unfold cK cDM deltaK eps1 commonScale; norm_num))
    (fun m hlo hhi => by
      have hr := readFineAt_of_div 1 36 (jMin - 48) (3 * off + 1 * m) b1.w3 (Or.inl rfl) (by omega) (by omega)
      rw [hr]
      have hidx : (3 * off + 1 * m - (jMin - 48)) / 1 < winLen1 := by
        have hwl : jMax < (jMin - 48) + winLen1 := by decide
        omega
      have hsub : winOff3 + (3 * off + 1 * m - (jMin - 48)) / 1 = m := by
        have hw : 3 * off + winOff3 = jMin - 48 := by decide
        omega
      have hlt := (hb1.2.1 _ hidx).2
      rw [hsub] at hlt
      rw [fK_eq_fk1 _ 3 m (by norm_num)]
      simp only [pShift3, ↓reduceIte, add_zero, pow_zero, mul_one] at hlt ⊢
      exact Nat.le_of_lt_succ hlt)
  have h4 := penEven_dom T784G4.Stage1.splitMap 4 140 12 2 36 pShift4 (jMin - 48) b2.w4 U [6, 48, 79, 37]
    (Or.inr (Or.inl rfl)) (by decide) (by norm_num) (by norm_num) hU_lo hU_hi (by decide) (by decide)
    (fun t ht => by interval_cases t <;> constructor <;> (unfold cK cDM deltaK eps1 commonScale; norm_num))
    (by unfold cK commonScale; norm_num)
    (fun m hlo hhi => by
      have hr := readFineAt_of_div 2 36 (jMin - 48) (4 * off + 2 * m) b2.w4 (Or.inr (Or.inl rfl)) (by omega) (by omega)
      rw [hr]
      have hidx : (4 * off + 2 * m - (jMin - 48)) / 2 < winLen2 := by
        have hwl : jMax + 36 < (jMin - 48) + 2 * winLen2 := by decide
        omega
      have hsub : winOff4 + (4 * off + 2 * m - (jMin - 48)) / 2 = m := by
        have hw : 4 * off + 2 * winOff4 = jMin - 48 := by decide
        omega
      have hle := hb2.1 _ hidx
      rw [hsub] at hle
      rw [fK_eq_fk2 _ 4 m (by norm_num) (by norm_num)]
      exact hle)
  have h5 := penOdd_dom T784G4.Stage1.splitMap 5 13 84 2 36 pShift5 (jMin - 48) b2.w5 U [36, 78, 49, 7]
    (Or.inr (Or.inl rfl)) (by decide) (by norm_num) (by norm_num) hU_lo hU_hi (by decide) (by decide)
    (Or.inr (by unfold cK cDM commonScale; norm_num))
    (fun t ht => by interval_cases t <;> constructor <;> (unfold cK cDM deltaK eps1 commonScale; norm_num))
    (fun m hlo hhi => by
      have hr := readFineAt_of_div 2 36 (jMin - 48) (5 * off + 2 * m) b2.w5 (Or.inr (Or.inl rfl)) (by omega) (by omega)
      rw [hr]
      have hidx : (5 * off + 2 * m - (jMin - 48)) / 2 < winLen2 := by
        have hwl : jMax + 1 < (jMin - 48) + 2 * winLen2 := by decide
        omega
      have hsub : winOff5 + (5 * off + 2 * m - (jMin - 48)) / 2 = m := by
        have hw : 5 * off + 2 * winOff5 = jMin - 48 := by decide
        omega
      have hlt := (hb2.2.1 _ hidx).2
      rw [hsub] at hlt
      rw [fK_eq_fk2 _ 5 m (by norm_num) (by norm_num)]
      simp only [show ¬ (84 = 0) by norm_num, ↓reduceIte]
      exact Nat.le_of_lt hlt)
  have h6 := penEven_dom T784G4.Stage1.splitMap 6 560 14 4 36 pShift6 (jMin - 48) b4.w6 U [8, 48, 88, 128, 153, 113, 73, 33]
    (Or.inr (Or.inr rfl)) (by decide) (by norm_num) (by norm_num) hU_lo hU_hi (by decide) (by decide)
    (fun t ht => by interval_cases t <;> constructor <;> (unfold cK cDM deltaK eps1 commonScale; norm_num))
    (by unfold cK commonScale; norm_num)
    (fun m hlo hhi => by
      have hr := readFineAt_of_div 4 36 (jMin - 48) (6 * off + 4 * m) b4.w6 (Or.inr (Or.inr rfl)) (by omega) (by omega)
      rw [hr]
      have hidx : (6 * off + 4 * m - (jMin - 48)) / 4 < winLen4 := by
        have hwl : jMax + 36 < (jMin - 48) + 4 * winLen4 := by decide
        omega
      have hsub : winOff6 + (6 * off + 4 * m - (jMin - 48)) / 4 = m := by
        have hw : 6 * off + 4 * winOff6 = jMin - 48 := by decide
        omega
      have hle := hb4.1 _ hidx
      rw [hsub] at hle
      rw [fK_eq_fk4 _ 6 m (by norm_num) (by norm_num)]
      exact hle)
  have h7 := penOdd_dom T784G4.Stage1.splitMap 7 16 160 4 32 pShift7 (jMin - 48) b4.w7 U [32, 72, 112, 152, 129, 89, 49, 9]
    (Or.inr (Or.inr rfl)) (by decide) (by norm_num) (by norm_num) hU_lo hU_hi (by decide) (by decide)
    (Or.inr (by unfold cK cDM commonScale; norm_num))
    (fun t ht => by interval_cases t <;> constructor <;> (unfold cK cDM deltaK eps1 commonScale; norm_num))
    (fun m hlo hhi => by
      have hr := readFineAt_of_div 4 32 (jMin - 48) (7 * off + 4 * m) b4.w7 (Or.inr (Or.inr rfl)) (by omega) (by omega)
      rw [hr]
      have hidx : (7 * off + 4 * m - (jMin - 48)) / 4 < winLen4 := by
        have hwl : jMax + 3 < (jMin - 48) + 4 * winLen4 := by decide
        omega
      have hsub : winOff7 + (7 * off + 4 * m - (jMin - 48)) / 4 = m := by
        have hw : 7 * off + 4 * winOff7 = jMin - 48 := by decide
        omega
      have hlt := (hb4.2.1 _ hidx).2
      rw [hsub] at hlt
      rw [fK_eq_fk4 _ 7 m (by norm_num) (by norm_num)]
      simp only [show ¬ (160 = 0) by norm_num, ↓reduceIte]
      exact Nat.le_of_lt hlt)
  have h8 := penEven_dom T784G4.Stage1.splitMap 8 560 16 4 32 pShift8 136052736 b4.w8 U [10, 49, 88, 127, 146, 107, 69, 30]
    (Or.inr (Or.inr rfl)) (by decide) (by norm_num) (by norm_num) hU_lo hU_hi (by decide) (by decide)
    (fun t ht => by interval_cases t <;> constructor <;> (unfold cK cDM deltaK eps1 commonScale; norm_num))
    (by unfold cK commonScale; norm_num)
    (fun m hlo hhi => by
      have h8off : 8 * off = 136052736 := by decide
      have hr := readFineAt_of_div 4 32 136052736 (8 * off + 4 * m) b4.w8 (Or.inr (Or.inr rfl)) (by omega) (by omega)
      rw [hr]
      have hidx : (8 * off + 4 * m - 136052736) / 4 < winLen8 := by
        have hwl : jMax + 36 < 136052736 + 4 * winLen8 := by decide
        omega
      have hsub : (8 * off + 4 * m - 136052736) / 4 = m := by omega
      have hle := hb4.2.2.1 _ hidx
      rw [hsub] at hle ⊢
      rw [fK_eq_fk4 _ 8 m (by norm_num) (by norm_num)]
      exact hle)
  unfold penTotalScaled scalarPenAt
  dsimp only
  have hshr : ∀ a b : ℕ, Nat.shiftRight a b = a / 2 ^ b := fun a b => by
    change a >>> b = a / 2 ^ b; exact Nat.shiftRight_eq_div_pow a b
  have hshl1 : ∀ b : ℕ, Nat.shiftLeft 1 b = 2 ^ b := fun b => by
    change 1 <<< b = 2 ^ b; exact Nat.one_shiftLeft b
  have hsub : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
  have hmul : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  have hadd : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  simp only [hshr, hshl1, hsub, hmul, hadd] at h2 h3 h4 h5 h6 h7 h8 ⊢
  norm_num only at h2 h3 h4 h5 h6 h7 h8 ⊢
  rw [show U + 1 - 6 = U - 5 by omega] at h2
  rw [show U + 2 - 6 = U - 4 by omega] at h4
  rw [show U + 4 - 6 = U - 2 by omega] at h6 h8
  push_cast
  linarith [h2, h3, h4, h5, h6, h7, h8]

end PenDomB
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFast
open T784G4.Const
open T784G4.Stage2.FusionBridge
def penEvenBand96Fast (fctx : S2FastCtx) (qCoeff shPen s w idxBase U0 pW W win : ℕ)
    (cs : List ℕ) : ℕ :=
  let cL := posToC s idxBase (Nat.sub U0 48)
  let subL := sliceWinPos s w idxBase (Nat.sub U0 48) (Nat.sub U0 1) win
  let cR := posToC s idxBase (Nat.sub (Nat.add U0 65536) 47)
  let subR := sliceWinPos s w idxBase (Nat.sub (Nat.add U0 65536) 47) (Nat.add U0 65571) win
  let dmW := penEvenDm96Fast fctx.maskAll s w idxBase U0 W cL subL cs
  let q84 := penEvenQ84_96Fast fctx.maskAll s w idxBase U0 pW W cL subL cR subR
  let udm := Nat.add (Nat.mul U0 dmW) (idxMul96 fctx.ctx.idxMs dmW)
  let scaled := Nat.add udm (Nat.mul qCoeff q84)
  shiftCeil96 shPen (fastAddP fctx shPen) (fastMaskHiP fctx shPen) scaled

end FusionFast
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA7
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem packWin16Tree_eq (wSrc wDst pShift : ℕ) (isCeil : Bool) (nLanes X : ℕ)
    (hBlks : Nat.shiftRight (Nat.add nLanes 65535) 16 ≤ 512) :
    packWin16Tree wSrc wDst pShift isCeil nLanes X =
      packWin16 wSrc wDst pShift isCeil nLanes X := by
  unfold packWin16Tree packWin16; simp only []
  have hf : ∀ x, packBlk16 wSrc wDst pShift isCeil (MulCert.mkMasks wSrc wDst 16 0)
      (if Nat.beq pShift 0 then 0 else FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 pShift) 1))
      (FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc pShift)) 1))
      (FusionBridge.rep2T wSrc 16 (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc wDst)) 1) wDst))
      (FusionBridge.rep2T wSrc 16 (Nat.shiftLeft 1 (Nat.sub wSrc 1)))
      (Nat.land (Nat.land x (onesMask (Nat.mul wSrc 65536))) (onesMask (Nat.mul wSrc 65536))) =
    packBlk16 wSrc wDst pShift isCeil (MulCert.mkMasks wSrc wDst 16 0)
      (if Nat.beq pShift 0 then 0 else FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 pShift) 1))
      (FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc pShift)) 1))
      (FusionBridge.rep2T wSrc 16 (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc wDst)) 1) wDst))
      (FusionBridge.rep2T wSrc 16 (Nat.shiftLeft 1 (Nat.sub wSrc 1)))
      (Nat.land x (onesMask (Nat.mul wSrc 65536))) := fun x => by
    rw [land_onesMask_idem x _ _ (le_refl _)]
  rw [packWin16TreeAux_eq_range _ _ _ hf 9 _ X (by rw [show (2 ^ 9 : ℕ) = 512 by norm_num]; exact hBlks),
    packWin16Aux_eq_range]
  dsimp only
  rw [Bool.true_and]
  apply Prod.ext
  · rfl
  · change Nat.land _ _ = Nat.land (0 ||| (_ <<< 0)) _
    rw [Nat.shiftLeft_zero, Nat.zero_or]

end BandFastA7
end T784G4.Stage2

end
