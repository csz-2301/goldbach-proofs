import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M21Stage2B01C02

noncomputable section

namespace T784G4.Stage2
section MulCertExt
open Finset T784G4.Const
open T784G4.Stage2.MulCert
theorem word_eq_mulCert (b n : ℕ) (f : ℕ → ℕ) :
    T784G4.Const.word b n f = T784G4.Stage2.MulCert.word b n f := rfl

theorem word_eq_hatCoarsen (b n : ℕ) (f : ℕ → ℕ) :
    T784G4.Const.word b n f = T784G4.Stage2.HatCoarsen.HatBase.word b n f := rfl

theorem hat2_eq_hat2Fn (f : ℕ → ℕ) (c : ℕ) :
    T784G4.Const.hat2 f c = T784G4.Stage2.HatCoarsen.hat2Fn f c := rfl

theorem hat4_eq_hat4Fn (f : ℕ → ℕ) (c : ℕ) :
    T784G4.Const.hat4 f c = T784G4.Stage2.HatCoarsen.hat4Fn f c := rfl

def pow2Nat (n : ℕ) : ℕ := Nat.shiftLeft 1 n

end MulCertExt
end T784G4.Stage2
namespace T784G4.Stage2
section ChunkAlgebra
open Finset T784G4.Const T784G4.Spec
def L3rem1 : ℕ := 234 * R

def L4rem2 : ℕ := 110 * R
def L5rem2 : ℕ := 166 * R

theorem max_prod_bits_safe :
    2 * W_s1 * L1h < 2 ^ 30 - 64 ∧
    2 * W_s2 * L2h < 2 ^ 30 - 64 ∧
    2 * W_s4 * L4h < 2 ^ 30 - 64 := by
  decide

theorem k1_below_ramp : off + lenB < jMin - L := by decide

theorem s1_k3_pq_below_ramp : 3 * off + 5 * L1h < jMin - L := by decide

theorem s1_k2_high_above_jMax : jMax + 4 < 2 * off + 8 * L1h := by decide

theorem s1_k3_covers_jMax : jMax + 4 < 3 * off + 6 * L1h + L3rem1 := by decide

theorem s2_k4_k5_covers_jMax :
    jMax + 4 < 4 * off + 2 * (3 * L2h + L4rem2) ∧
    jMax + 4 < 5 * off + 2 * (2 * L2h + L5rem2) := by
  decide

theorem conv_trunc_eq (f g : ℕ → ℕ) (m n j : ℕ) (hj : j < m) (hmn : m ≤ n) :
    MulCert.conv f g m m j = MulCert.conv f g n n j := by
  unfold MulCert.conv
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsum := HasAntidiagonal.mem_antidiagonal.mp hx
  have hx1 : x.1 < m := by omega
  have hx2 : x.2 < m := by omega
  have hx1' : x.1 < n := by omega
  have hx2' : x.2 < n := by omega
  simp [hx1, hx2, hx1', hx2']

end ChunkAlgebra
end T784G4.Stage2
namespace T784G4.Stage2
section ShortBridge
open Finset T784G4.Const T784G4.Spec T784.DeMoivreJensen
open scoped BigOperators Polynomial
noncomputable def cDM (k : ℕ) : ℝ :=
  ((((k + 1) / 2 : ℕ) * (((k + 1) + 1) / 2 : ℕ) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)

noncomputable def wKInt (sm : SplitMap) (k : ℕ) (m : ℤ) : ℝ :=
  if 0 ≤ m then wK sm k m.toNat else 0

noncomputable def mEvenK (k U : ℕ) : ℤ :=
  Int.floor (((U : ℝ) - (k * off : ℝ) + deltaK k - (L : ℝ)) / (sK k : ℝ))

noncomputable def alphaEvenK (k U : ℕ) : ℝ :=
  ((U : ℝ) - (k * off : ℝ) + deltaK k - (L : ℝ)) / (sK k : ℝ) - (mEvenK k U : ℝ)

noncomputable def qPenEvenK (sm : SplitMap) (k U : ℕ) : ℝ :=
  ((sK k : ℝ) ^ 2 * (k : ℝ) / (4 * (L : ℝ))) *
    ∑ j ∈ range (nK k),
      if U - L ≤ k * off + sK k * (j + k) ∧ k * off + sK k * j ≤ U + k * sK k + 1 then wK sm k j else 0

end ShortBridge
end T784G4.Stage2
namespace T784G4.Stage2
section FusionCore
open T784G4.Const
open T784G4.Stage2.FusionBridge
def wBits2 : ℕ := 32
def wBits3 : ℕ := 36
def wBits4 : ℕ := 36
def wBits5 : ℕ := 36
def wBits6 : ℕ := 36
def wBits7 : ℕ := 32
def wBits8 : ℕ := 32

def winOff8 : ℕ := 0

end FusionCore
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundA
open Finset T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
theorem fb_word_eq (B n : ℕ) (f : ℕ → ℕ) :
    T784G4.Stage2.FusionBridge.word B n f = T784G4.Const.word B n f := rfl

end FusionSoundA
end T784G4.Stage2
namespace T784G4.Stage2
section BandSoundA
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word
theorem mc_word_eq_hc (b n : ℕ) (f : ℕ → ℕ) :
    T784G4.Stage2.MulCert.word b n f = T784G4.Stage2.HatCoarsen.HatBase.word b n f := rfl

theorem mc_conv_eq_hc (fa fb : ℕ → ℕ) (n m j : ℕ) :
    T784G4.Stage2.MulCert.conv fa fb n m j = T784G4.Stage2.HatCoarsen.HatBase.conv fa fb n m j := rfl

theorem mc_rep_eq_hc (w n v : ℕ) :
    T784G4.Stage2.MulCert.rep w n v = T784G4.Stage2.HatCoarsen.HatBase.rep w n v := rfl

theorem mkHatEvenMask_eq_rep (w n : ℕ) :
    T784G4.Stage2.HatCoarsen.mkHatEvenMask w n =
    T784G4.Stage2.HatCoarsen.HatBase.rep (2 * w) n ((1 <<< w) - 1) := by
  unfold T784G4.Stage2.HatCoarsen.mkHatEvenMask
  rw [show Nat.add w w = 2 * w by change w + w = 2 * w; omega]
  rfl

theorem mkHatMasks_eq_mkMasks (w d : ℕ) :
    T784G4.Stage2.HatCoarsen.mkHatMasks w d =
    T784G4.Stage2.HatCoarsen.HatBase.mkMasks (2 * w) w d 0 := by
  unfold T784G4.Stage2.HatCoarsen.mkHatMasks
  rw [show Nat.add w w = 2 * w by change w + w = 2 * w; omega]

theorem cw_word_eq_mc (b n : ℕ) (f : ℕ → ℕ) :
    T784G4.Const.word b n f = T784G4.Stage2.MulCert.word b n f := rfl

theorem nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr fun heq => h (Nat.eq_of_beq_eq_true heq)

theorem not_le_of_not_ble {a b : ℕ} (h : ¬ Nat.ble a b = true) : ¬ (a ≤ b) :=
  fun hle => h (by simpa [Nat.ble_eq] using hle)

theorem not_lt_of_not_blt {a b : ℕ} (h : ¬ Nat.blt a b = true) : ¬ (a < b) :=
  fun hlt => h (by simpa [Nat.blt_eq] using hlt)

theorem word_pad_zero (w M K : ℕ) (f : ℕ → ℕ) (hz : ∀ j < K, f (M + j) = 0) :
    word (2 ^ w) M f = word (2 ^ w) (M + K) f := by
  rw [word_split, word_zero _ _ hz, mul_zero, add_zero]

theorem h1_36_trunc_aux (N M : ℕ) (hMN : M ≤ N) (f : ℕ → ℕ)
    (hf : ∀ i < N, f i < 2 ^ 36) :
    Nat.land (word (2 ^ 36) N f) (onesMask (Nat.mul 36 M)) = word (2 ^ 36) M f :=
  land_word_trunc 36 N M hMN f hf

end BandSoundA
end T784G4.Stage2
namespace T784G4.Stage2
section BandSoundB
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word
open scoped BigOperators Polynomial
theorem packWin16Aux_ok_false (wSrc wDst pShift : ℕ) (isCeil : Bool) (ms : List ℕ)
    (addM maskLo maskHi topM maskSrc blkSrcBits blkDstBits : ℕ) :
    ∀ (rem xRem shDst acc : ℕ),
      (packWin16Aux wSrc wDst pShift isCeil ms addM maskLo maskHi topM maskSrc blkSrcBits blkDstBits
        rem xRem shDst false acc).1 = false := by
  intro rem
  induction rem with
  | zero => intros; rfl
  | succ r ih => intros; unfold packWin16Aux; dsimp only; rw [Bool.false_and]; exact ih _ _ _

end BandSoundB
end T784G4.Stage2
namespace T784G4.Stage2
section BaseRampSoundB
open Finset T784G4.Spec T784G4.Stage2.MulCert T784.DeMoivreJensen
open T784G4.Const hiding word
open scoped BigOperators
theorem mainEvenK_8_jMin_zero (sm : SplitMap) : mainEvenK sm 8 jMin = 0 := by
  unfold mainEvenK
  refine Finset.sum_eq_zero fun j _ => ?_
  have hgt : (jMin : ℝ) + deltaK 8 ≤ ((8 * off + sK 8 * j : ℕ) : ℝ) := by
    have h1 : jMin + 1 ≤ 8 * off := by decide
    have hδ : deltaK 8 ≤ 1 := by unfold deltaK eps1; norm_num
    have h2 : ((jMin + 1 : ℕ) : ℝ) ≤ ((8 * off + sK 8 * j : ℕ) : ℝ) := by exact_mod_cast (by omega : jMin + 1 ≤ 8 * off + sK 8 * j)
    rw [Nat.cast_add, Nat.cast_one] at h2; linarith
  have hrm : ramp ((jMin : ℝ) + deltaK 8) (L : ℝ) ((8 * off + sK 8 * j : ℕ) : ℝ) = 0 := by
    unfold ramp L; rw [max_eq_left (by linarith), max_eq_left (by linarith)]; norm_num
  rw [hrm, mul_zero, zero_mul]

end BaseRampSoundB
end T784G4.Stage2
namespace T784G4.Stage2
section Band4SoundA
open Finset Polynomial T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem lt_two_mul_of_lt {L i : ℕ} (hi : i < L) : i < 2 * L := by omega

theorem add_lt_two_mul {L i : ℕ} (hi : i < L) : L + i < 2 * L := by omega

noncomputable def wpoly4 (n : ℕ) (f : ℕ → ℕ) : ℕ[X] :=
  ∑ j ∈ range n, Polynomial.C (f j) * (Polynomial.X : ℕ[X]) ^ j

theorem poly_sum_range_coeff (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (wpoly4 n f).coeff i = if i < n then f i else 0 := by
  simp only [wpoly4, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (range n) i f]
  simp only [Finset.mem_range]

theorem poly_mul_c0 (P Q : ℕ[X]) (L i : ℕ) (hL : 0 < L) (hi : i < L) :
    (P * Q).coeff i = conv (fun u => P.coeff u) (fun u => Q.coeff u) L L i := by
  have h := poly_mul_coeff_chunks P Q L 0 i hL hi
  simpa using h

theorem hat2_lt_16 (sm : SplitMap) (c : ℕ) : hat2 sm.h1 c < 2 ^ 16 := by
  have hsm : ∀ i, sm.h1 i < 2 ^ 12 := fun i => by
    by_cases hi : i < lenB
    · exact sm.h1_lt i hi
    · rw [sm.h1_zero i (by omega)]; norm_num
  unfold hat2
  split_ifs <;> (have := hsm (2 * c - 1); have := hsm (2 * c); have := hsm (2 * c + 1); omega)

theorem hat4_lt_60 (sm : SplitMap) (c : ℕ) : hat4 sm.h1 c < 2 ^ 60 := by
  change (if c = 0 then 0 else hat2 sm.h1 (2 * c - 1)) + 2 * hat2 sm.h1 (2 * c) + hat2 sm.h1 (2 * c + 1) < 2 ^ 60
  split_ifs <;> (have := hat2_lt_16 sm (2 * c - 1); have := hat2_lt_16 sm (2 * c); have := hat2_lt_16 sm (2 * c + 1); omega)

theorem s2b4c24_ok (b : Bool) (c20 c21 c40 c41 : ℕ) :
    ({ ok := b, c2_0 := c20, c2_1 := c21, c4_0 := c40, c4_1 := c41 } : S2B4C24).ok = b := rfl

theorem s2b4c24_c20 (b : Bool) (c20 c21 c40 c41 : ℕ) :
    ({ ok := b, c2_0 := c20, c2_1 := c21, c4_0 := c40, c4_1 := c41 } : S2B4C24).c2_0 = c20 := rfl

theorem s2b4c24_c21 (b : Bool) (c20 c21 c40 c41 : ℕ) :
    ({ ok := b, c2_0 := c20, c2_1 := c21, c4_0 := c40, c4_1 := c41 } : S2B4C24).c2_1 = c21 := rfl

theorem s2b4c24_c40 (b : Bool) (c20 c21 c40 c41 : ℕ) :
    ({ ok := b, c2_0 := c20, c2_1 := c21, c4_0 := c40, c4_1 := c41 } : S2B4C24).c4_0 = c40 := rfl

theorem s2b4c24_c41 (b : Bool) (c20 c21 c40 c41 : ℕ) :
    ({ ok := b, c2_0 := c20, c2_1 := c21, c4_0 := c40, c4_1 := c41 } : S2B4C24).c4_1 = c41 := rfl

theorem s2b4c678_ok (b : Bool) (c60 c61 c70 c71 c80 : ℕ) :
    ({ ok := b, c6_0 := c60, c6_1 := c61, c7_0 := c70, c7_1 := c71, c8_0 := c80 } : S2B4C678).ok = b := rfl

theorem s2b4c678_fields (b : Bool) (c60 c61 c70 c71 c80 : ℕ) :
    ({ ok := b, c6_0 := c60, c6_1 := c61, c7_0 := c70, c7_1 := c71, c8_0 := c80 } : S2B4C678).c6_0 = c60 ∧
    ({ ok := b, c6_0 := c60, c6_1 := c61, c7_0 := c70, c7_1 := c71, c8_0 := c80 } : S2B4C678).c6_1 = c61 ∧
    ({ ok := b, c6_0 := c60, c6_1 := c61, c7_0 := c70, c7_1 := c71, c8_0 := c80 } : S2B4C678).c7_0 = c70 ∧
    ({ ok := b, c6_0 := c60, c6_1 := c61, c7_0 := c70, c7_1 := c71, c8_0 := c80 } : S2B4C678).c7_1 = c71 ∧
    ({ ok := b, c6_0 := c60, c6_1 := c61, c7_0 := c70, c7_1 := c71, c8_0 := c80 } : S2B4C678).c8_0 = c80 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem s2band4_fields (b : Bool) (bs : ℤ) (w6 w7 w8 : ℕ) :
    ({ ok4 := b, base4 := bs, w6 := w6, w7 := w7, w8 := w8 } : S2Band4Out).base4 = bs ∧
    ({ ok4 := b, base4 := bs, w6 := w6, w7 := w7, w8 := w8 } : S2Band4Out).w6 = w6 ∧
    ({ ok4 := b, base4 := bs, w6 := w6, w7 := w7, w8 := w8 } : S2Band4Out).w7 = w7 ∧
    ({ ok4 := b, base4 := bs, w6 := w6, w7 := w7, w8 := w8 } : S2Band4Out).w8 = w8 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem band4_b6_sum_aux (sm : SplitMap) (L p6 wOff6 : ℕ) (hw : wOff6 = L + p6) :
    ∑ j ∈ range wOff6, (((6 * off + 4 * j : ℕ) : ℝ) + deltaK 6) * wK sm 6 j =
      (∑ i ∈ range L, (((6 * off + 4 * i : ℕ) : ℝ) + deltaK 6) * ((fk4 sm 6 i : ℝ) / ((2 ^ 36 : ℕ) : ℝ))) +
      (∑ i ∈ range p6, ((((6 * off + 4 * L) + 4 * i : ℕ) : ℝ) + deltaK 6) * ((fk4 sm 6 (L + i) : ℝ) / ((2 ^ 36 : ℕ) : ℝ))) := by
  rw [hw, Finset.sum_range_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · unfold wK fK shK; simp only [show ¬ (6 ≤ 3) by norm_num, show ¬ (6 ≤ 5) by norm_num, ↓reduceIte]
  · unfold wK fK shK; simp only [show ¬ (6 ≤ 3) by norm_num, show ¬ (6 ≤ 5) by norm_num, ↓reduceIte]
    rw [show 6 * off + 4 * (L + i) = 6 * off + 4 * L + 4 * i by ring]

theorem band4_b7_sum_aux (sm : SplitMap) (wOff7 : ℕ) :
    ∑ j ∈ range wOff7, (((7 * off + 4 * j : ℕ) : ℝ) - deltaK 7) * wK sm 7 j =
      ∑ i ∈ range wOff7, (((7 * off + 4 * i : ℕ) : ℝ) - deltaK 7) * ((fk4 sm 7 i : ℝ) / ((2 ^ 42 : ℕ) : ℝ)) :=
  Finset.sum_congr rfl fun i _ => by
    unfold wK fK shK; simp only [show ¬ (7 ≤ 3) by norm_num, show ¬ (7 ≤ 5) by norm_num, ↓reduceIte]

theorem b4_trunc_aux (nLen mLen : ℕ) (hMN : mLen ≤ nLen) (w : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < nLen, f i < 2 ^ 60) (hw : w = word (2 ^ 60) nLen f) :
    Nat.land w (onesMask (Nat.mul 60 mLen)) = word (2 ^ 60) mLen f := by
  rw [hw]; exact land_word_trunc 60 nLen mLen hMN f hf

end Band4SoundA
end T784G4.Stage2
namespace T784G4.Stage2
section Band4SoundB
open Finset Polynomial T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem lt_two_mul_of_lt_b {L i : ℕ} (hi : i < L) : i < 2 * L := by omega

theorem add_lt_two_mul_b {L i : ℕ} (hi : i < L) : L + i < 2 * L := by omega

theorem lt_two_mul_of_le_b {L M i : ℕ} (hML : M ≤ L) (hi : i < M) : i < 2 * L := by omega

theorem b4_elim_aux (P : S2Band4Out → Prop)
    (h : ∀ (x : S2B4C24) (y : S2B4C678), x = computeBand4_c24 → y = computeBand4_c678 x →
      P (computeBand4_packBase y x.ok)) :
    P computeBand4 := by
  let x := computeBand4_c24
  let y := computeBand4_c678 x
  exact h x y rfl rfl

end Band4SoundB
end T784G4.Stage2
namespace T784G4.Stage2
section Band2SoundA
open Finset Polynomial T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
noncomputable def b2_wpoly (n : ℕ) (f : ℕ → ℕ) : ℕ[X] :=
  ∑ j ∈ Finset.range n, Polynomial.C (f j) * (Polynomial.X : ℕ[X]) ^ j

theorem b2_wpoly_coeff (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (b2_wpoly n f).coeff i = if i < n then f i else 0 := by
  simp only [b2_wpoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range n) i f]
  simp only [Finset.mem_range]

theorem b2_conv_eq_range (fa fb : ℕ → ℕ) (n m j : ℕ) :
    conv fa fb n m j = ∑ u ∈ range (j + 1), if u < n ∧ j - u < m then fa u * fb (j - u) else 0 := by
  unfold conv
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => (if x < n then fa x else 0) * (if y < m then fb y else 0))]
  refine Finset.sum_congr rfl fun u _ => by by_cases h1 : u < n <;> by_cases h2 : j - u < m <;> simp [h1, h2]

theorem b2_conv_trunc_prefix (fa fb : ℕ → ℕ) (L L' j : ℕ) (hL : L' ≤ L) (hj : j < L') :
    conv fa fb L L j = conv fa fb L' L' j := by
  rw [b2_conv_eq_range, b2_conv_eq_range]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : u ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  simp only [show u < L by omega, show j - u < L by omega, show u < L' by omega, show j - u < L' by omega,
    and_self, ↓reduceIte]

theorem b2_hat2_lt_16 (sm : SplitMap) (c : ℕ) : hat2 sm.h1 c < 2 ^ 16 := by
  have hsm : ∀ i, sm.h1 i < 2 ^ 12 := fun i => by
    by_cases hi : i < lenB
    · exact sm.h1_lt i hi
    · rw [sm.h1_zero i (by omega)]; norm_num
  unfold hat2
  split_ifs <;> (have := hsm (2 * c - 1); have := hsm (2 * c); have := hsm (2 * c + 1); omega)

theorem b2_word_coeff_zero (b L : ℕ) (P : ℕ[X]) :
    word b L (fun i => P.coeff (0 * L + i)) = word b L (fun i => P.coeff i) :=
  MulCert.word_congr b L fun i _ => by rw [zero_mul, zero_add]

theorem b2_word_coeff_one (b L : ℕ) (P : ℕ[X]) :
    word b L (fun i => P.coeff (1 * L + i)) = word b L (fun i => P.coeff (L + i)) :=
  MulCert.word_congr b L fun i _ => by rw [one_mul]

theorem b2_c2h1_48_0_def : c2h1_48_0 = c2h1_chunk48 0 := by delta c2h1_48_0; rfl
theorem b2_c2h1_48_1_def : c2h1_48_1 = c2h1_chunk48 1 := by delta c2h1_48_1; rfl
theorem b2_c2h1_48_2_def : c2h1_48_2 = c2h1_chunk48 2 := by delta c2h1_48_2; rfl
theorem b2_c2h1_48_3_def : c2h1_48_3 = c2h1_chunk48 3 := by delta c2h1_48_3; rfl

theorem poly_mul_c2 (P Q : ℕ[X]) (L i : ℕ) (hL : 0 < L) (hi : i < L) :
    (P * Q).coeff (2 * L + i) =
      (((conv (fun u => P.coeff u) (fun u => Q.coeff (L + u)) L L (L + i) +
         conv (fun u => P.coeff (L + u)) (fun u => Q.coeff u) L L (L + i)) +
        conv (fun u => P.coeff u) (fun u => Q.coeff (2 * L + u)) L L i) +
       conv (fun u => P.coeff (L + u)) (fun u => Q.coeff (L + u)) L L i) +
      conv (fun u => P.coeff (2 * L + u)) (fun u => Q.coeff u) L L i := by
  have h := poly_mul_coeff_chunks P Q L 2 i hL hi
  simp only [show (2 : ℕ) ≠ 0 by norm_num, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, zero_mul, one_mul, show 2 - 0 = 2 by rfl,
    show 2 - 1 = 1 by rfl, show 2 - 1 - 1 = 0 by rfl] at h
  rw [h]; ring

end Band2SoundA
end T784G4.Stage2
namespace T784G4.Stage2
section Band2SoundB1
open Finset Polynomial T784G4 T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem b2_trunc_aux (n m : ℕ) (hmn : m ≤ n) (w : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < n, f i < 2 ^ 48) (hw : w = word (2 ^ 48) n f) :
    Nat.land w (onesMask (Nat.mul 48 m)) = word (2 ^ 48) m f := by
  rw [hw]; exact land_word_trunc 48 n m hmn f hf

def S2B2C4Spec (k : ℕ) (c : S2B2C4) : Prop :=
  (∀ i < L2h, (poly2 Stage1.splitMap ^ k).coeff i < 2 ^ 48) ∧
  (∀ i < L2h, (poly2 Stage1.splitMap ^ k).coeff (L2h + i) < 2 ^ 48) ∧
  (∀ i < L2h, (poly2 Stage1.splitMap ^ k).coeff (2 * L2h + i) < 2 ^ 48) ∧
  (∀ i < 110 * R, (poly2 Stage1.splitMap ^ k).coeff (3 * L2h + i) < 2 ^ 48) ∧
  c.c0 = word (2 ^ 48) L2h (fun i => (poly2 Stage1.splitMap ^ k).coeff i) ∧
  c.c1 = word (2 ^ 48) L2h (fun i => (poly2 Stage1.splitMap ^ k).coeff (L2h + i)) ∧
  c.c2 = word (2 ^ 48) L2h (fun i => (poly2 Stage1.splitMap ^ k).coeff (2 * L2h + i)) ∧
  c.c3 = word (2 ^ 48) (110 * R) (fun i => (poly2 Stage1.splitMap ^ k).coeff (3 * L2h + i))

def S2B2K5Spec (k5 : S2B2K5) : Prop :=
  (∀ i < L2h,
    conv (fun u => (poly2 Stage1.splitMap ^ 4).coeff u) (fun u => (poly2 Stage1.splitMap).coeff (L2h + u)) L2h L2h i +
    conv (fun u => (poly2 Stage1.splitMap ^ 4).coeff (L2h + u)) (fun u => (poly2 Stage1.splitMap).coeff u) L2h L2h i < 2 ^ 48) ∧
  k5.c5_1 = word (2 ^ 48) L2h (fun i =>
    conv (fun u => (poly2 Stage1.splitMap ^ 4).coeff u) (fun u => (poly2 Stage1.splitMap).coeff (L2h + u)) L2h L2h i +
    conv (fun u => (poly2 Stage1.splitMap ^ 4).coeff (L2h + u)) (fun u => (poly2 Stage1.splitMap).coeff u) L2h L2h i) ∧
  (∀ i < 166 * R, fk2 Stage1.splitMap 5 (2 * L2h + i) < 2 ^ 48) ∧
  k5.c5_2 = word (2 ^ 48) (166 * R) (fun i => fk2 Stage1.splitMap 5 (2 * L2h + i))

end Band2SoundB1
end T784G4.Stage2
namespace T784G4.Stage2
section Band2SoundB2
open Finset Polynomial T784G4 T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem b2_land_eq (a m b : ℕ) :
    Nat.land a (onesMask (Nat.mul m b)) = a &&& onesMask (m * b) := rfl

theorem b2_pre4_le_L2h : winOff4 - 2 * L2h ≤ L2h := by decide
theorem b2_pre5_le_166 : winOff5 - 2 * L2h ≤ 166 * R := by decide
theorem b2_pre4_add : (winOff4 - 2 * L2h) + winLen2 ≤ L2h + 110 * R := by decide
theorem b2_pre5_add : (winOff5 - 2 * L2h) + winLen2 ≤ 166 * R := by decide
theorem b2_pre5_ble_L2h : Nat.ble (Nat.add (winOff5 - 2 * L2h) winLen2) L2h = true := by decide
theorem b2_pre5_ble_166 : Nat.ble (Nat.add (winOff5 - 2 * L2h) winLen2) (166 * R) = true := by decide

theorem b2_winOff5_sub : winOff5 = 2 * L2h + Nat.sub winOff5 (Nat.mul 2 L2h) := by decide

end Band2SoundB2
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K2CSec
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem b1_sum_k2_split7 (L rem : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (7 * L + rem), f j =
      (∑ i ∈ range L, f i) + (∑ i ∈ range L, f (L + i)) + (∑ i ∈ range L, f (2 * L + i)) +
      (∑ i ∈ range L, f (3 * L + i)) + (∑ i ∈ range L, f (4 * L + i)) + (∑ i ∈ range L, f (5 * L + i)) +
      (∑ i ∈ range L, f (6 * L + i)) + (∑ i ∈ range rem, f (7 * L + i)) := by
  rw [Finset.sum_range_add, show 7 * L = 6 * L + L by ring, Finset.sum_range_add,
    show 6 * L = 5 * L + L by ring, Finset.sum_range_add, show 5 * L = 4 * L + L by ring, Finset.sum_range_add,
    show 4 * L = 3 * L + L by ring, Finset.sum_range_add, show 3 * L = 2 * L + L by ring, Finset.sum_range_add,
    show 2 * L = L + L by ring, Finset.sum_range_add]

theorem b1_sum_k2_chunk0_eq (sm : SplitMap) (L : ℕ) :
    ∑ i ∈ range L, (((2 * off + 1 * i : ℕ) : ℝ) + deltaK 2) * wK sm 2 i =
      ∑ i ∈ range L, (((2 * off + 1 * i : ℕ) : ℝ) + deltaK 2) * ((fk1 sm 2 i : ℝ) / ((2 ^ 8 : ℕ) : ℝ)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold wK fK shK; simp only [show 2 ≤ 3 by norm_num, ↓reduceIte]

theorem b1_sum_k2_chunk_eq (sm : SplitMap) (base L : ℕ) :
    ∑ i ∈ range L, (((2 * off + 1 * (base + i) : ℕ) : ℝ) + deltaK 2) * wK sm 2 (base + i) =
      ∑ i ∈ range L, ((((2 * off + base) + 1 * i : ℕ) : ℝ) + deltaK 2) * ((fk1 sm 2 (base + i) : ℝ) / ((2 ^ 8 : ℕ) : ℝ)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold wK fK shK; simp only [show 2 ≤ 3 by norm_num, ↓reduceIte]
  rw [show 2 * off + 1 * (base + i) = (2 * off + base) + 1 * i by ring]

end Band1K2CSec
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K3A0
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
noncomputable def f34P (P : ℕ[X]) (i : ℕ) : ℕ :=
  ((((conv (fun u => (P ^ 2).coeff u) (fun u => P.coeff (4 * L1h + u)) L1h L1h i +
      conv (fun u => (P ^ 2).coeff (L1h + u)) (fun u => P.coeff (3 * L1h + u)) L1h L1h i) +
     conv (fun u => (P ^ 2).coeff (2 * L1h + u)) (fun u => P.coeff (2 * L1h + u)) L1h L1h i) +
    conv (fun u => (P ^ 2).coeff (3 * L1h + u)) (fun u => P.coeff (L1h + u)) L1h L1h i) +
   conv (fun u => (P ^ 2).coeff (4 * L1h + u)) (fun u => P.coeff u) L1h L1h i)

end Band1K3A0
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K3A3
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem k3_sum_k2_split7 (L rem : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (7 * L + rem), f j =
      (∑ i ∈ range L, f i) + (∑ i ∈ range L, f (L + i)) + (∑ i ∈ range L, f (2 * L + i)) +
      (∑ i ∈ range L, f (3 * L + i)) + (∑ i ∈ range L, f (4 * L + i)) + (∑ i ∈ range L, f (5 * L + i)) +
      (∑ i ∈ range L, f (6 * L + i)) + (∑ i ∈ range rem, f (7 * L + i)) := by
  rw [Finset.sum_range_add, show 7 * L = 6 * L + L by ring, Finset.sum_range_add,
    show 6 * L = 5 * L + L by ring, Finset.sum_range_add, show 5 * L = 4 * L + L by ring, Finset.sum_range_add,
    show 4 * L = 3 * L + L by ring, Finset.sum_range_add, show 3 * L = 2 * L + L by ring, Finset.sum_range_add,
    show 2 * L = L + L by ring, Finset.sum_range_add]

theorem k3_sum_k2_chunk0_eq (sm : SplitMap) (L : ℕ) :
    ∑ i ∈ range L, (((2 * off + 1 * i : ℕ) : ℝ) + deltaK 2) * wK sm 2 i =
      ∑ i ∈ range L, (((2 * off + 1 * i : ℕ) : ℝ) + deltaK 2) * ((fk1 sm 2 i : ℝ) / ((2 ^ 8 : ℕ) : ℝ)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold wK fK shK; simp only [show 2 ≤ 3 by norm_num, ↓reduceIte]

theorem k3_sum_k2_chunk_eq (sm : SplitMap) (base L : ℕ) :
    ∑ i ∈ range L, (((2 * off + 1 * (base + i) : ℕ) : ℝ) + deltaK 2) * wK sm 2 (base + i) =
      ∑ i ∈ range L, ((((2 * off + base) + 1 * i : ℕ) : ℝ) + deltaK 2) * ((fk1 sm 2 (base + i) : ℝ) / ((2 ^ 8 : ℕ) : ℝ)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold wK fK shK; simp only [show 2 ≤ 3 by norm_num, ↓reduceIte]
  rw [show 2 * off + 1 * (base + i) = (2 * off + base) + 1 * i by ring]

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
theorem k3_sum_range_add_aux1 (A B : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (A + B), f j = (∑ i ∈ range A, f i) + ∑ i ∈ range B, f (A + i) :=
  Finset.sum_range_add f A B

theorem sum_k3_pre5_eqP (P : ℕ[X]) (sm : SplitMap) (N : ℕ)
    (hP3 : ∀ j, fk1 sm 3 j = (P ^ 3).coeff j) :
    ∑ j ∈ range N, (((3 * off + 1 * j : ℕ) : ℝ) - deltaK 3) * wK sm 3 j =
      ∑ j ∈ range N, ((((3 * off + j : ℕ) : ℝ) - deltaK 3) / ((2 ^ 12 : ℕ) : ℝ)) *
        (((P ^ 2 * P).coeff j : ℕ) : ℝ) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold wK fK shK; simp only [show 3 ≤ 3 by norm_num, ↓reduceIte, one_mul, hP3 j]
  rw [show P ^ 3 = P ^ 2 * P by ring]; ring

theorem sum_k3_rem5_eqP (P : ℕ[X]) (sm : SplitMap) (base N : ℕ)
    (hP3 : ∀ j, fk1 sm 3 j = (P ^ 3).coeff j) :
    ∑ i ∈ range N, (((3 * off + 1 * (base + i) : ℕ) : ℝ) - deltaK 3) * wK sm 3 (base + i) =
      ∑ i ∈ range N, ((((3 * off + base) + 1 * i : ℕ) : ℝ) - deltaK 3) * (((P ^ 3).coeff (base + i) : ℝ) / ((2 ^ 12 : ℕ) : ℝ)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold wK fK shK; simp only [show 3 ≤ 3 by norm_num, ↓reduceIte, hP3 (base + i)]
  rw [show 3 * off + 1 * (base + i) = (3 * off + base) + 1 * i by ring]

theorem sum_k3_rew_eq (sIdx L N : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range N, ((((3 * off + (sIdx * L + j) : ℕ) : ℝ) - deltaK 3) / ((2 ^ 12 : ℕ) : ℝ)) * (f j : ℝ) =
      ∑ j ∈ range N, ((((3 * off + sIdx * L) + 1 * j : ℕ) : ℝ) - deltaK 3) * ((f j : ℝ) / ((2 ^ 12 : ℕ) : ℝ)) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show 3 * off + (sIdx * L + j) = 3 * off + sIdx * L + 1 * j by ring]; ring

theorem sum_k3_rew0_eq (L N : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range N, ((((3 * off + j : ℕ) : ℝ) - deltaK 3) / ((2 ^ 12 : ℕ) : ℝ)) * (f j : ℝ) =
      ∑ j ∈ range N, ((((3 * off + 0 * L) + 1 * j : ℕ) : ℝ) - deltaK 3) * ((f j : ℝ) / ((2 ^ 12 : ℕ) : ℝ)) := by
  refine Finset.sum_congr rfl fun j _ => by simp only [zero_mul, add_zero, one_mul]; ring

theorem sum_k3_rew1_eq (L N : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ range N, ((((3 * off + (L + j) : ℕ) : ℝ) - deltaK 3) / ((2 ^ 12 : ℕ) : ℝ)) * (f j : ℝ) =
      ∑ j ∈ range N, ((((3 * off + 1 * L) + 1 * j : ℕ) : ℝ) - deltaK 3) * ((f j : ℝ) / ((2 ^ 12 : ℕ) : ℝ)) := by
  refine Finset.sum_congr rfl fun j _ => by rw [show 3 * off + (L + j) = 3 * off + 1 * L + 1 * j by ring]; ring

theorem k3b_land_word_trunc_aux (w N M : ℕ) (hMN : M ≤ N) (f : ℕ → ℕ)
    (hf : ∀ i < N, f i < 2 ^ w) (hw_src : ℕ) (hw : hw_src = word (2 ^ w) N f) :
    Nat.land hw_src (onesMask (Nat.mul w M)) = word (2 ^ w) M f := by
  rw [hw]; exact land_word_trunc w N M hMN f hf

end Band1K3B1
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K3B2
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem add_assoc_sub_ok (a b c d : ℕ) (hle : a * b ≤ c) :
    a * b + (Nat.sub c (a * b) + d) = c + d := by
  change a * b + (c - a * b + d) = c + d; omega

theorem add_assoc_sub6_ok (L w c : ℕ) (hL : 5 * L ≤ w) (hle : L ≤ Nat.sub w (5 * L) + c) :
    6 * L + (Nat.sub w (5 * L) + c - L) = w + c := by
  change L ≤ w - 5 * L + c at hle
  change 6 * L + (w - 5 * L + c - L) = w + c
  omega

end Band1K3B2
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundB
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
noncomputable def mainTotalScaled (sm : SplitMap) (U : ℕ) : ℝ :=
  (cK 1 : ℝ) * mainK1 sm
  + (cK 3 : ℝ) * mainOddK sm 3 U
  + (cK 5 : ℝ) * mainOddK sm 5 U
  + (cK 7 : ℝ) * mainOddK sm 7 U
  - (cK 2 : ℝ) * mainEvenK sm 2 U
  - (cK 4 : ℝ) * mainEvenK sm 4 U
  - (cK 6 : ℝ) * mainEvenK sm 6 U
  - (cK 8 : ℝ) * mainEvenK sm 8 U

theorem sum6_ext_eq (U0 : ℕ) (hU0 : 6 ≤ U0) (f : ℕ → ℕ) (v : ℕ) (hv : v < 65536) :
    (∑ d ∈ range 6, if v + d < 5 + 65536 then f (U0 + (v + d) - 5) else 0) =
      ∑ d ∈ range 6, f (U0 + v - d) := by
  rw [← Finset.sum_range_reflect (fun d => f (U0 + v - d)) 6]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd6 : d < 6 := Finset.mem_range.mp hd
  rw [ite_eq_left (by omega)]
  exact congrArg f (by omega)

end FusionSoundB
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundEven
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem nat_blend_lt (k A B C : ℕ) (hdk : 2049 * k ≤ 65536) (hA : A < C) (hB : B < C) :
    (65536 - 2049 * k) * A + 2049 * k * B < 65536 * C := by
  by_cases hpos : 0 < 2049 * k
  · calc (65536 - 2049 * k) * A + 2049 * k * B
        ≤ (65536 - 2049 * k) * C + 2049 * k * B := Nat.add_le_add_right (Nat.mul_le_mul_left _ hA.le) _
      _ < (65536 - 2049 * k) * C + 2049 * k * C := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hB hpos) _
      _ = 65536 * C := by rw [← Nat.add_mul, Nat.sub_add_cancel hdk]
  · have h0 : 2049 * k = 0 := by omega
    rw [h0, Nat.sub_zero, zero_mul, Nat.add_zero]
    exact Nat.mul_lt_mul_of_pos_left hA (by norm_num)

end FusionSoundEven
end T784G4.Stage2
namespace T784G4.Stage2
section PenEvenBridge
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem step_land_word_trunc (w n t : ℕ) (htn : t ≤ n) (f : ℕ → ℕ) (hf : ∀ i < n, f i < 2 ^ w) :
    Nat.land (word (2 ^ w) n f) ((1 <<< (w * t)) - 1) = word (2 ^ w) t f := by
  change word (2 ^ w) n f &&& ((1 <<< (w * t)) - 1) = _
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, word_mod w n t f hf htn]

end PenEvenBridge
end T784G4.Stage2
namespace T784G4.Stage2
section PenDomA
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem readFineAt_of_not_div (s w idxBase pos win : ℕ)
    (hs : s = 1 ∨ s = 2 ∨ s = 4) (hndiv : pos % s ≠ 0) :
    readFineAt s w idxBase pos win = 0 := by
  unfold readFineAt
  have hland : Nat.land pos (Nat.sub s 1) ≠ 0 := by
    rcases hs with rfl | rfl | rfl
    · omega
    · change pos &&& 1 ≠ 0; rw [show (1 : ℕ) = 2 ^ 1 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; omega
    · change pos &&& 3 ≠ 0; rw [show (3 : ℕ) = 2 ^ 2 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hbeq : Nat.beq (Nat.land pos (Nat.sub s 1)) 0 = false :=
    Bool.eq_false_iff.mpr fun h => hland (Nat.eq_of_beq_eq_true h)
  rw [hbeq]; simp

theorem readFineAt_of_lt (s w idxBase pos win : ℕ) (hlt : pos < idxBase) :
    readFineAt s w idxBase pos win = 0 := by
  unfold readFineAt
  have hblt : Nat.blt pos idxBase = true := by
    rw [Nat.blt_eq]; exact hlt
  rw [hblt]; simp only [↓reduceIte, ite_self]

theorem fK_eq_fk1 (sm : SplitMap) (k j : ℕ) (hk : k ≤ 3) : fK sm k j = fk1 sm k j := by
  unfold fK; simp [hk]

theorem fK_eq_fk2 (sm : SplitMap) (k j : ℕ) (hk1 : ¬ k ≤ 3) (hk2 : k ≤ 5) : fK sm k j = fk2 sm k j := by
  unfold fK; simp [hk1, hk2]

theorem fK_eq_fk4 (sm : SplitMap) (k j : ℕ) (hk1 : ¬ k ≤ 3) (hk2 : ¬ k ≤ 5) : fK sm k j = fk4 sm k j := by
  unfold fK; simp [hk1, hk2]

end PenDomA
end T784G4.Stage2
namespace T784G4.Stage2
section TeleStepA
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem lane96_add_eq (u A B : ℕ) (fA fB : ℕ → ℕ) (hu : u < 65536)
    (hA : A = word (2 ^ 96) 65536 fA) (hB : B = word (2 ^ 96) 65536 fB)
    (hlt : ∀ i < 65536, fA i + fB i < 2 ^ 96) :
    lane 96 u (A + B) = lane 96 u A + lane 96 u B := by
  rw [hA, hB, word_add, lane_word 96 65536 _ hlt hu,
    lane_word 96 65536 _ (fun i hi => lt_of_le_of_lt (Nat.le_add_right _ _) (hlt i hi)) hu,
    lane_word 96 65536 _ (fun i hi => lt_of_le_of_lt (Nat.le_add_left _ _) (hlt i hi)) hu]

theorem blk_U0_hi (b : ℕ) (hb : b < nStreamBlks) : jMin + 65536 * b + 65536 ≤ 137390000 :=
  calc jMin + 65536 * b + 65536 = jMin + (b + 1) * 65536 := by ring
    _ ≤ jMin + nStreamBlks * 65536 := Nat.add_le_add_left (Nat.mul_le_mul_right 65536 hb) jMin
    _ ≤ 137390000 := by decide

end TeleStepA
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
structure PowerData where
  baseShort0 : ℤ
  deltaBlks : List ℕ
  deltaAt : ℕ → ℕ

def PowerData.shortAt (pd : PowerData) (r : ℕ) : ℤ :=
  pd.baseShort0 + ((∑ v ∈ range r, pd.deltaAt v : ℕ) : ℤ) - ((r * deltaBias : ℕ) : ℤ)

end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFast
open T784G4.Const
open T784G4.Stage2.FusionBridge
def fastRepSlack (fctx : S2FastCtx) (slack : ℕ) : ℕ :=
  if Nat.beq slack 84 then fctx.repSlack84
  else if Nat.beq slack 160 then fctx.repSlack160
  else rep2T 96 16 slack

def scalarEvenMCurFast (k s w idxBase U win : ℕ) : ℕ :=
  let dK := Nat.mul 2049 k
  let posMin := Nat.sub U 5
  let cMin := posToC s idxBase posMin
  let subW := sliceWinPos s w idxBase posMin U win
  let rec go : ℕ → ℕ → ℕ → ℕ × ℕ
    | 0, sXW, sW => (sXW, sW)
    | d + 1, sXW, sW =>
      let pos := Nat.sub U d
      let v := readFineWin s w idxBase cMin subW pos
      go d (Nat.add sXW (Nat.mul pos v)) (Nat.add sW v)
  let res := go 6 0 0
  Nat.shiftRight (Nat.add (Nat.add (Nat.shiftLeft res.1 16) (Nat.mul dK res.2)) 65535) 16

end FusionFast
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFastEq
open T784G4.Const
open T784G4.Stage2.FusionBridge
theorem blt_false_le {a b : ℕ} (h : Nat.blt a b = false) : b ≤ a := by
  have h1 : (Nat.blt a b = true) = (a < b) := Nat.blt_eq
  have h2 : ¬ (a < b) := by intro hlt; rw [← h1, h] at hlt; exact Bool.false_ne_true hlt
  exact Nat.not_lt.mp h2

theorem blt_false_of_le {a b : ℕ} (h : b ≤ a) : Nat.blt a b = false := by
  rw [Bool.eq_false_iff]
  intro hlt
  have h1 : (Nat.blt a b = true) = (a < b) := Nat.blt_eq
  rw [h1] at hlt
  omega

theorem lt_add_sub_add_one {a b c : ℕ} (_ha : a ≤ b) (hb : b ≤ c) :
    Nat.sub b a < Nat.add (Nat.sub c a) 1 := by
  simp only [nadd_eq, nsub_eq]; omega

theorem nat_add_sub_eq_of_le {a b : ℕ} (h : a ≤ b) : Nat.add a (Nat.sub b a) = b := by
  simp only [nadd_eq, nsub_eq]; omega

theorem packSeq96_congr (f g : ℕ → ℕ) (startU : ℕ) :
    ∀ n : ℕ, (∀ i < n, f (Nat.add startU i) = g (Nat.add startU i)) →
      packSeq96 f startU n = packSeq96 g startU n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hfg
    unfold packSeq96
    rw [ih (fun i hi => hfg i (Nat.lt_succ_of_lt hi)), hfg n (Nat.lt_succ_self n)]

theorem fastRepSlack_eq (slack : ℕ) :
    fastRepSlack mkS2FastCtx slack = rep2T 96 16 slack := by
  unfold fastRepSlack
  split_ifs with h84 h160
  · rw [Nat.eq_of_beq_eq_true h84]; rfl
  · rw [Nat.eq_of_beq_eq_true h160]; rfl
  · rfl

theorem sub_add_le_sub {U0 a b k i : ℕ} (hU : b ≤ U0) (h1 : a ≤ b) (hk : k ≤ a) (hi : i < k) :
    Nat.sub U0 b ≤ Nat.add (Nat.sub U0 a) i ∧ Nat.add (Nat.sub U0 a) i ≤ Nat.sub U0 1 := by
  simp only [nadd_eq, nsub_eq]; omega

theorem sub_sum_range {U0 a b len k i : ℕ} (hU : b ≤ U0) (h1 : a + len ≤ b + 1)
    (hlen : 1 ≤ len) (hk : k ≤ a) (hi : i < k) :
    Nat.add (Nat.sub U0 b) len ≤ Nat.add (Nat.add (Nat.sub U0 a) i) 1 ∧
      Nat.add (Nat.sub U0 a) i ≤ Nat.sub U0 1 := by
  simp only [nadd_eq, nsub_eq]; omega

theorem r_sum_range {U0 i : ℕ} (hi : i < 36) :
    Nat.add (Nat.sub (Nat.add U0 65536) 47) 48 ≤ Nat.add (Nat.add (Nat.add U0 65536) i) 1 ∧
      Nat.add (Nat.add U0 65536) i ≤ Nat.add U0 65571 := by
  simp only [nadd_eq, nsub_eq]; omega

theorem r_next_range {U0 k i : ℕ} (hk : k ≤ 4) (hi : i < k) :
    Nat.add U0 65536 ≤ Nat.add (Nat.add U0 65536) i ∧
      Nat.add (Nat.add U0 65536) i ≤ Nat.add U0 65539 := by
  simp only [nadd_eq]; omega

theorem even_term_qa {U : ℕ} (hU : 48 ≤ U) :
    Nat.add (Nat.sub U 47) 48 ≤ Nat.add (Nat.add U 36) 1 := by
  simp only [nadd_eq, nsub_eq]; omega

theorem even_term_qb {U : ℕ} (hU : 48 ≤ U) :
    Nat.add (Nat.sub U 47) 48 ≤ Nat.add U 1 ∧ U ≤ Nat.add U 36 := by
  simp only [nadd_eq, nsub_eq]; omega

theorem odd_mcur_bounds {idxBase U d : ℕ} (hge : Nat.add idxBase 5 ≤ U) (hd : d + 1 ≤ 6) :
    idxBase ≤ Nat.sub U d ∧ Nat.sub U 5 ≤ Nat.sub U d ∧ Nat.sub U d ≤ U ∧ idxBase ≤ U := by
  simp only [nadd_eq, nsub_eq] at hge ⊢; omega

theorem even_mcur_bounds {U d : ℕ} (hU : 5 ≤ U) (hd : d + 1 ≤ 6) :
    Nat.sub U 5 ≤ Nat.sub U d ∧ Nat.sub U d ≤ U := by
  simp only [nsub_eq]; omega

theorem prev5_idx_eq {idx0 : ℕ} (hidx : 5 ≤ idx0) :
    Nat.add (Nat.sub idx0 5) 0 = Nat.sub idx0 5 ∧
    Nat.add (Nat.sub idx0 5) 1 = Nat.sub idx0 4 ∧
    Nat.add (Nat.sub idx0 5) 2 = Nat.sub idx0 3 ∧
    Nat.add (Nat.sub idx0 5) 3 = Nat.sub idx0 2 ∧
    Nat.add (Nat.sub idx0 5) 4 = Nat.sub idx0 1 := by
  simp only [nadd_eq, nsub_eq]; omega

theorem prev5S2_idx_eq {c0 : ℕ} (hc : 2 ≤ c0) :
    Nat.add (Nat.sub c0 2) 0 = Nat.sub c0 2 ∧
    Nat.add (Nat.sub c0 2) 1 = Nat.sub c0 1 := by
  simp only [nadd_eq, nsub_eq]; omega

end FusionFastEq
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def certAddD4 (cm : S2CertMask) (A dA B dB : ℕ) : Bool × ℕ × ℕ :=
  let r := certAddClean3 cm A B
  (r.1, r.2, Nat.add dA dB)

theorem h1_half12Fast_eq (chunk hiHalf : ℕ) :
    h1_half12Fast (onesMask (Nat.mul 12 L1h)) chunk hiHalf = h1_half12 chunk hiHalf := by
  unfold h1_half12Fast h1_half12
  split_ifs <;> rfl

def lorRange (blkBits : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | start, n + 1 =>
    Nat.lor (f start) (Nat.shiftLeft (lorRange blkBits f (Nat.add start 1) n) blkBits)

def linAux (blkBits : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | rem + 1, idx, shDst, acc =>
    let acc' := Nat.lor acc (Nat.shiftLeft (f idx) shDst)
    linAux blkBits f rem (Nat.add idx 1) (Nat.add shDst blkBits) acc'

theorem lorRange_zero (blkBits : ℕ) (f : ℕ → ℕ) (start : ℕ) :
    lorRange blkBits f start 0 = 0 := rfl

theorem lorRange_succ (blkBits : ℕ) (f : ℕ → ℕ) (start n : ℕ) :
    lorRange blkBits f start (n + 1) =
      Nat.lor (f start) (Nat.shiftLeft (lorRange blkBits f (Nat.add start 1) n) blkBits) := rfl

theorem concatTree_step (blkBits : ℕ) (f : ℕ → ℕ) (fuel start m' : ℕ) :
    concatTree blkBits f (fuel + 1) start (m' + 2) =
      let mid := Nat.shiftRight (m' + 2) 1
      Nat.lor (concatTree blkBits f fuel start mid)
        (Nat.shiftLeft (concatTree blkBits f fuel (Nat.add start mid) (Nat.sub (m' + 2) mid))
          (Nat.mul mid blkBits)) := rfl

theorem shiftLeft_lor_nat (a b k : ℕ) :
    Nat.shiftLeft (Nat.lor a b) k = Nat.lor (Nat.shiftLeft a k) (Nat.shiftLeft b k) := by
  apply Nat.eq_of_testBit_eq
  intro p
  change ((a ||| b) <<< k).testBit p = ((a <<< k) ||| (b <<< k)).testBit p
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_or]
  cases decide (k ≤ p) <;> rfl

theorem shiftLeft_shiftLeft_nat (a j k : ℕ) :
    Nat.shiftLeft (Nat.shiftLeft a j) k = Nat.shiftLeft a (Nat.add j k) := by
  change (a <<< j) <<< k = a <<< (j + k)
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, mul_assoc, ← pow_add]

theorem shiftRight_shiftRight_nat (x a b : ℕ) :
    Nat.shiftRight (Nat.shiftRight x a) b = Nat.shiftRight x (Nat.add a b) := by
  change (x >>> a) >>> b = x >>> (a + b)
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← pow_add]

end BandFastA
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem testBit_add_pow2_lt {a b k j : ℕ} (ha : a < 2 ^ k) (hj : j < k) :
    (a + 2 ^ k * b).testBit j = a.testBit j := by
  have hmod : (a + 2 ^ k * b) % 2 ^ k = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have e := congrArg (fun z : ℕ => z.testBit j) hmod
  rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and] at e
  exact e

theorem testBit_add_pow2_ge {a b k j : ℕ} (ha : a < 2 ^ k) (hj : k ≤ j) :
    (a + 2 ^ k * b).testBit j = b.testBit (j - k) := by
  have hdiv : (a + 2 ^ k * b) / 2 ^ k = b := by
    rw [add_comm, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, add_zero]
  have hp : j = (j - k) + k := (Nat.sub_add_cancel hj).symm
  conv_lhs => rw [hp, ← Nat.testBit_div_two_pow, hdiv]

theorem two_mul_add_one_lt {a b : ℕ} (h : a < b) : 2 * a + 1 < 2 * b := by
  have h1 : 2 * a + 1 < 2 * (a + 1) := by
    rw [Nat.mul_succ]; exact Nat.lt_succ_self (2 * a + 1)
  exact h1.trans_le (Nat.mul_le_mul_left 2 h)

end BandFastA2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA4
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem land_onesMask_lt (x n : ℕ) : Nat.land x (onesMask n) < 2 ^ n := by
  change x &&& onesMask n < 2 ^ n
  rw [onesMask_eq, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos n)

theorem exp_12582912_eq : 12582912 = 12 * 2 ^ 20 := by norm_num

theorem exp_12_1048576_eq : 12 * 1048576 = 12 * 2 ^ 20 := by norm_num

def c2h1_chunk48Trim (m12 : ℕ) (ms48 : List (ℕ × ℕ))
    (maskBlk maskTrim c0 c1 c2 cIdx nSub : ℕ) : ℕ :=
  let startFine := Nat.mul (Nat.mul 2 L2h) cIdx
  let raw := concatTree 25165824 (c2h1_sub48 m12 ms48 maskBlk c0 c1 c2 startFine) 6 0 nSub
  Nat.land raw maskTrim

def c2h1_3_comp : ℕ :=
  let m12 := HatBase.rep2T 24 19 (onesMask 12)
  let ms48 := mkLorMasks 48 24 19 0
  let maskBlk := onesMask (Nat.mul 12 1048576)
  let mask110 := onesMask (Nat.mul 48 (Nat.mul 110 R))
  c2h1_chunk48Trim m12 ms48 maskBlk mask110
    T784G4.Stage1.baseData.h1_0 T784G4.Stage1.baseData.h1_1 T784G4.Stage1.baseData.h1_2 3 7

def h1_36_4_comp : ℕ :=
  h1_36_fast (mkLorMasks 36 12 20 0) (onesMask (Nat.mul 12 1048576))
    (onesMask (Nat.mul 36 L1h)) (onesMask (Nat.mul 12 L1h)) T784G4.Stage1.baseData.h1_2 0

def h1_36_5_comp : ℕ :=
  h1_36_fast (mkLorMasks 36 12 20 0) (onesMask (Nat.mul 12 1048576))
    (onesMask (Nat.mul 36 L1h)) (onesMask (Nat.mul 12 L1h)) T784G4.Stage1.baseData.h1_2 1

end BandFastA4
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA5
open Finset T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem land_onesMask_idem (x m n : ℕ) (hmn : m ≤ n) :
    Nat.land (Nat.land x (onesMask n)) (onesMask m) = Nat.land x (onesMask m) := by
  apply Nat.eq_of_testBit_eq
  intro p
  change ((x &&& onesMask n) &&& onesMask m).testBit p = (x &&& onesMask m).testBit p
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, onesMask_eq, onesMask_eq,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases hp : p < m
  · rw [decide_eq_true hp, decide_eq_true (lt_of_lt_of_le hp hmn), Bool.and_true]
  · rw [decide_eq_false hp, Bool.and_false, Bool.and_false]

theorem cap_L2 (w L2 : ℕ) (hw : 36 ≤ w) (hL2 : L2 ≤ 14000000) :
    L2 * 2 ^ w < 2 ^ (2 * w) - 1 := by
  have h1 : L2 ≤ 2 ^ 24 := by omega
  have h2 : 2 ^ (24 + w) + 2 ≤ 2 ^ (2 * w) := by
    have hp := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show 24 + w + 1 ≤ 2 * w by omega)
    rw [pow_succ] at hp
    have hpos : 2 ^ 1 ≤ 2 ^ (24 + w) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  calc L2 * 2 ^ w ≤ 2 ^ 24 * 2 ^ w := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (24 + w) := (pow_add 2 24 w).symm
    _ < 2 ^ (2 * w) - 1 := by omega

theorem cap_L4 (w L4 : ℕ) (hw : 36 ≤ w) (hL4 : L4 ≤ 400 * 8192) :
    L4 * L4 * 2 ^ w < 2 ^ (4 * w) - 1 := by
  have h1 : L4 * L4 ≤ 2 ^ 44 := (Nat.mul_le_mul hL4 hL4).trans (by norm_num)
  have h2 : 2 ^ (44 + w) + 2 ≤ 2 ^ (4 * w) := by
    have hp := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show 44 + w + 1 ≤ 4 * w by omega)
    rw [pow_succ] at hp
    have hpos : 2 ^ 1 ≤ 2 ^ (44 + w) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  calc L4 * L4 * 2 ^ w ≤ 2 ^ 44 * 2 ^ w := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (44 + w) := (pow_add 2 44 w).symm
    _ < 2 ^ (4 * w) - 1 := by omega

theorem cm_d2_eq (w rows : ℕ) : (mkCertMask w rows).d2 = 2 ^ (2 * w) - 1 := by
  change onesMask (Nat.shiftLeft w 1) = _
  rw [onesMask_eq, show Nat.shiftLeft w 1 = 2 * w by change w <<< 1 = 2 * w; rw [Nat.shiftLeft_eq]; ring]

theorem cm_d4_eq (w rows : ℕ) : (mkCertMask w rows).d4 = (1 <<< (4 * w)) - 1 := by
  change onesMask (Nat.shiftLeft w 2) = _
  rw [show Nat.shiftLeft w 2 = 4 * w by change w <<< 2 = 4 * w; rw [Nat.shiftLeft_eq]; ring]; rfl

end BandFastA5
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA5B
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def certPairRef (w rows : ℕ) (isSqr : Bool) (A B : ℕ) : Bool × ℕ × ℕ :=
  let cm := mkCertMask w rows
  let X := Nat.land A cm.maskM
  let dX := dsumChunk4 w cm.m4 cm.d4 X
  if isSqr then
    let r := sqrCert4 w cm.bits cm.maskM cm.m4 cm.d4 X dX
    (r.1, r.2.1, r.2.2.2.1)
  else
    let Y := Nat.land B cm.maskM
    let dY := dsumChunk4 w cm.m4 cm.d4 Y
    let r := mulCert4 w cm.bits cm.maskM cm.m4 cm.d4 X dX Y dY
    (r.1, r.2.1, r.2.2.2.1)

theorem land_lor_shiftLeft_onesMask (a b k m : ℕ) (hmk : m ≤ k) :
    Nat.land (Nat.lor a (Nat.shiftLeft b k)) (onesMask m) = Nat.land a (onesMask m) := by
  apply Nat.eq_of_testBit_eq
  intro p
  change ((a ||| (b <<< k)) &&& onesMask m).testBit p = (a &&& onesMask m).testBit p
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft,
    onesMask_eq, Nat.testBit_two_pow_sub_one]
  by_cases hp : p < m
  · rw [decide_eq_true hp, decide_eq_false (Nat.not_le.mpr (lt_of_lt_of_le hp hmk)),
      Bool.false_and, Bool.or_false, Bool.and_true]
  · rw [decide_eq_false hp, Bool.and_false, Bool.and_false]

end BandFastA5B
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA6
open Finset T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem mod_mul_decomp (x a b : ℕ) :
    x % (a * b) = x % a + a * (x / a % b) := by
  have h1 := (Nat.div_add_mod (x % (a * b)) a).symm
  rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h1
  omega

end BandFastA6
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA7
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem shr_land_onesMask (x a b : ℕ) :
    Nat.shiftRight (Nat.land x (onesMask (a + b))) a = Nat.land (Nat.shiftRight x a) (onesMask b) := by
  apply Nat.eq_of_testBit_eq
  intro p
  change ((x &&& onesMask (a + b)) >>> a).testBit p = ((x >>> a) &&& onesMask b).testBit p
  rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight,
    onesMask_eq, onesMask_eq, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases hp : p < b
  · rw [decide_eq_true hp, decide_eq_true (show a + p < a + b by omega)]
  · rw [decide_eq_false hp, decide_eq_false (show ¬ (a + p < a + b) by omega)]

theorem rep2T_zero_a7 : ∀ (k st : ℕ), FusionBridge.rep2T st k 0 = 0
  | 0, _ => rfl
  | k + 1, st => by
    unfold FusionBridge.rep2T
    rw [show Nat.lor 0 (Nat.shiftLeft 0 st) = 0 by change 0 ||| (0 <<< st) = 0; rw [Nat.zero_shiftLeft, Nat.zero_or]]
    exact rep2T_zero_a7 k _

end BandFastA7
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastB
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand4_c24Aux (c1_0 c1_1 : ℕ) : S2B4C24 :=
  let m0 := certPair60 135 true c1_0 c1_0
  let m1 := certPair60 135 false c1_0 c1_1
  let a2_1 := certAdd2W 60 135 m0.2.2 m1.2.1
  let m2 := certPair60 135 true m0.2.1 m0.2.1
  let m3 := certPair60 135 false m0.2.1 a2_1.2
  let a4_1 := certAdd2W 60 135 m2.2.2 m3.2.1
  { ok := m0.1 && m1.1 && a2_1.1 && m2.1 && m3.1 && a4_1.1
    c2_0 := m0.2.1, c2_1 := a2_1.2
    c4_0 := m2.2.1, c4_1 := a4_1.2 }

theorem b4_h0_eq : c4h1_chunk60 0 = c4h1_60_0 := by delta c4h1_60_0; rfl
theorem b4_h1_eq : c4h1_chunk60 1 = c4h1_60_1 := by delta c4h1_60_1; rfl

end BandFastB
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastB2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def mkB2In (cm316 cm110 : S2CertMask) (c0 c1 c2 c3 : ℕ) : S2B2In :=
  { d0 := mkPairD 48 cm316 c0, d1 := mkPairD 48 cm316 c1, d2 := mkPairD 48 cm316 c2
    d0_s := mkPairD 48 cm110 c0, d1_s := mkPairD 48 cm110 c1
    d2_s := mkPairD 48 cm110 c2, d3_s := mkPairD 48 cm110 c3 }
def mkB2InFromD (cm110 : S2CertMask) (k : S2B2C4D) : S2B2In :=
  { d0 := k.d0, d1 := k.d1, d2 := k.d2
    d0_s := mkPairD 48 cm110 k.base.c0, d1_s := mkPairD 48 cm110 k.base.c1
    d2_s := mkPairD 48 cm110 k.base.c2, d3_s := mkPairD 48 cm110 k.base.c3 }
def computeBand2_b4Fast (cm316 : S2CertMask) (k4 : S2B2C4) (pq4_0 : ℕ × ℕ) (pre4 w4 : ℕ) : ℕ :=
  let pq4_1 := pqWordWH 48 cm316 k4.c1
  let pq4_2 := pqWordW 48 pre4 (Nat.land k4.c2 (onesMask (Nat.mul 48 pre4)))
  Nat.add
    (Nat.add
      (Nat.add (pqBaseTerm 4 210 2 20 (Nat.mul 4 off) pq4_0.1 pq4_0.2 true)
        (pqBaseTerm 4 210 2 20 (Nat.add (Nat.mul 4 off) (Nat.mul 2 L2h)) pq4_1.1 pq4_1.2 true))
      (pqBaseTerm 4 210 2 20 (Nat.add (Nat.mul 4 off) (Nat.mul 4 L2h)) pq4_2.1 pq4_2.2 true))
    (baseRamp48 4 210 2 36 8 20 true (Nat.land w4 (onesMask (Nat.mul 36 49))))
def computeBand2_b5Fast (cm316 : S2CertMask) (c0 : ℕ) (k5 : S2B2K5)
    (pq_c40 : ℕ × ℕ) (pre5 w5 : ℕ) : ℕ :=
  let pq_c10 := pqWordWH 48 cm316 c0
  let pq5_00 := pqConvPair pq_c40.1 pq_c40.2 pq_c10.1 pq_c10.2
  let pq5_1 := pqWordWH 48 cm316 k5.c5_1
  let pq5_2 := pqWordW 48 pre5 (Nat.land k5.c5_2 (onesMask (Nat.mul 48 pre5)))
  Nat.add
    (Nat.add
      (Nat.add (pqBaseTerm 5 168 2 25 (Nat.mul 5 off) pq5_00.1 pq5_00.2 false)
        (pqBaseTerm 5 168 2 25 (Nat.add (Nat.mul 5 off) (Nat.mul 2 L2h)) pq5_1.1 pq5_1.2 false))
      (pqBaseTerm 5 168 2 25 (Nat.add (Nat.mul 5 off) (Nat.mul 4 L2h)) pq5_2.1 pq5_2.2 false))
    (baseRamp48 5 168 2 36 12 25 false (Nat.land w5 (onesMask (Nat.mul 36 49))))
theorem b2_h2_eq : c2h1_chunk48 2 = c2h1_48_2 := by delta c2h1_48_2; rfl
theorem b2_h3_eq : c2h1_chunk48 3 = c2h1_48_3 := by delta c2h1_48_3; rfl
end BandFastB2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastC
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def PairD400Spec (p : ℕ × ℕ × ℕ × ℕ) (ref : ℕ × ℕ) : Prop :=
  p.1 = ref.1 ∧ p.1 < 2 ^ (mkCertMask 36 400).bits ∧ p.2.1 = dsum0 (2 ^ 36) (400 * R) p.1 ∧
  p.2.2.1 = ref.2 ∧ p.2.2.1 < 2 ^ (mkCertMask 36 400).bits ∧ p.2.2.2 = dsum0 (2 ^ 36) (400 * R) p.2.2.1

end BandFastC
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastD
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand1_h3_4Fast (cm400 : S2CertMask) (a : S2B1M3A) : Bool × ℕ :=
  let s4a := certAddClean3 cm400 a.k04.1 a.k13.1
  let s4b := certAddClean3 cm400 s4a.2 a.k22.1
  let s4c := certAddClean3 cm400 s4b.2 a.k31.1
  let s4d := certAddClean3 cm400 s4c.2 a.k40.1
  (s4a.1 && s4b.1 && s4c.1 && s4d.1, s4d.2)

def computeBand1_h3_5Fast (cm400 : S2CertMask) (a : S2B1M3A) (b : S2B1M3B) : Bool × ℕ :=
  let s5a := certAddClean3 cm400 a.k04.2 a.k13.2
  let s5b := certAddClean3 cm400 s5a.2 a.k22.2
  let s5c := certAddClean3 cm400 s5b.2 a.k31.2
  let s5d := certAddClean3 cm400 s5c.2 a.k40.2
  let s5e := certAddClean3 cm400 s5d.2 a.k05.1
  let s5f := certAddClean3 cm400 s5e.2 a.k14.1
  let s5g := certAddClean3 cm400 s5f.2 a.k23.1
  let s5h := certAddClean3 cm400 s5g.2 b.k32.1
  let s5i := certAddClean3 cm400 s5h.2 b.k41.1
  let s5j := certAddClean3 cm400 s5i.2 b.k50.1
  (s5a.1 && s5b.1 && s5c.1 && s5d.1 && s5e.1 && s5f.1 && s5g.1 && s5h.1 && s5i.1 && s5j.1, s5j.2)

def computeBand1_p2Core (cm400 : S2CertMask) (h2 : S2B1H2) : S2B1P2Core :=
  { p0 := pqWordWH 36 cm400 h2.h0, p1 := pqWordWH 36 cm400 h2.h1
    p2 := pqWordWH 36 cm400 h2.h2, p3 := pqWordWH 36 cm400 h2.h3 }

end BandFastD
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastD2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem b1_h3_eq : expand12to36_L1h (h1_half12 T784G4.Stage1.baseData.h1_1 1) = h1_36_3 := by
  delta h1_36_3; rfl
theorem b1_h4_eq : expand12to36_L1h (h1_half12 T784G4.Stage1.baseData.h1_2 0) = h1_36_4 := by
  delta h1_36_4; rfl
theorem b1_h5_eq : expand12to36_L1h (h1_half12 T784G4.Stage1.baseData.h1_2 1) = h1_36_5 := by
  delta h1_36_5; rfl

end BandFastD2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section ExecMat
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
def s1_sync : PLift (Nat.beq (Nat.land T784G4.Stage1.baseData.h1_2 0) 0 = true) :=
  ⟨by decide +kernel⟩

def c2h1_0_sync : PLift (Nat.beq (Nat.land c2h1_0_pack.val 0) 0 = true) :=
  ⟨by decide +kernel⟩

def h1_36_0_sync : PLift (Nat.beq (Nat.land h1_36_0_pack.val 0) 0 = true) :=
  ⟨by decide +kernel⟩

def h1_36_1_sync : PLift (Nat.beq (Nat.land h1_36_1_pack.val 0) 0 = true) :=
  ⟨by decide +kernel⟩

def h1_36_2_sync : PLift (Nat.beq (Nat.land h1_36_2_pack.val 0) 0 = true) :=
  ⟨by decide +kernel⟩

def h1_36_3_sync : PLift (Nat.beq (Nat.land h1_36_3_pack.val 0) 0 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def h1_36_4_pack : { x : ℕ // x = gatedVal True.intro h1_36_4_comp } :=
  by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; reduce
    try exact rfl

set_option maxHeartbeats 0 in
def h1_36_5_pack : { x : ℕ // x = gatedVal True.intro h1_36_5_comp } :=
  by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; reduce
    try exact rfl

end ExecMat
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section WaveExec
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
set_option maxHeartbeats 0 in
def cachedFastCtx : { c : S2FastCtx // c = gatedVal True.intro mkS2FastCtx } :=
  by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl

def cachedFastCtx_sync : PLift (Nat.beq (Nat.land cachedFastCtx.val.maskAll 0) 0 = true) :=
  ⟨by decide +kernel⟩

theorem cachedFastCtx_eq : cachedFastCtx.val = mkS2FastCtx :=
  cachedFastCtx.property.trans (gatedVal_eq True.intro mkS2FastCtx)

def s2_export_sep : Unit := ()

end WaveExec
end T784G4.Stage2

end
