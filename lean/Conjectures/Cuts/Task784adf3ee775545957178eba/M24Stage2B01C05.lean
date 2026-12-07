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
section SpecBridge
open Finset T784G4.Const T784G4.Spec T784.DeMoivreJensen
open scoped BigOperators Polynomial
theorem hat2_atom_weight (b c : ℕ) (t : ℝ) :
    ((if c = 0 then 0 else (if b = 2 * c - 1 then 1 - t else 0) + (if b + 1 = 2 * c - 1 then t else 0)) +
      2 * ((if b = 2 * c then 1 - t else 0) + (if b + 1 = 2 * c then t else 0)) +
      ((if b = 2 * c + 1 then 1 - t else 0) + (if b + 1 = 2 * c + 1 then t else 0))) / 2 =
    (if b / 2 = c then 1 - (((b % 2 : ℕ) : ℝ) + t) / 2 else 0) +
    (if b / 2 + 1 = c then (((b % 2 : ℕ) : ℝ) + t) / 2 else 0) := by
  have hmod : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · rw [h0]; simp only [Nat.cast_zero, zero_add]
    split_ifs <;> first | omega | ring
  · rw [h1]; simp only [Nat.cast_one]
    split_ifs <;> first | omega | ring

theorem telescope_shortAt_le (baseOdd0 baseEven0 : ℕ) (dOdd dEven pen : ℕ → ℕ)
    (deltaAt : ℕ → ℕ)
    (hdelta : ∀ v < nGrid, (deltaAt v : ℤ) - (deltaBias : ℤ) =
      ((dOdd v : ℤ) + (pen v : ℤ)) - ((dEven v : ℤ) + (pen (v + 1) : ℤ)))
    (hstep : ∀ r ≤ nGrid,
      (((baseOdd0 : ℤ) + ((∑ v ∈ range r, dOdd v : ℕ) : ℤ) -
        ((baseEven0 : ℤ) + ((∑ v ∈ range r, dEven v : ℕ) : ℤ)) - (pen r : ℤ) : ℤ) : ℝ) /
          ((commonScale : ℝ) * (M : ℝ)) ≤ shortRampSum (gridU r)) :
    ∀ r ≤ nGrid,
      ((((baseOdd0 : ℤ) - (baseEven0 : ℤ) - (pen 0 : ℤ)) +
        ((∑ v ∈ range r, deltaAt v : ℕ) : ℤ) - ((r * deltaBias : ℕ) : ℤ) : ℤ) : ℝ) /
          ((commonScale : ℝ) * (M : ℝ)) ≤ shortRampSum (gridU r) := by
  intro r hr
  have htel :
      ((baseOdd0 : ℤ) - (baseEven0 : ℤ) - (pen 0 : ℤ)) +
        ((∑ v ∈ range r, deltaAt v : ℕ) : ℤ) - ((r * deltaBias : ℕ) : ℤ) =
      (baseOdd0 : ℤ) + ((∑ v ∈ range r, dOdd v : ℕ) : ℤ) -
        ((baseEven0 : ℤ) + ((∑ v ∈ range r, dEven v : ℕ) : ℤ)) - (pen r : ℤ) := by
    induction r with
    | zero => simp
    | succ m ih =>
      have hm : m < nGrid := by omega
      have ihm := ih (by omega)
      have hd := hdelta m hm
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      push_cast at ihm hd ⊢
      linarith
  rw [htel]
  exact hstep r hr

end SpecBridge
end T784G4.Stage2
namespace T784G4.Stage2
section ChunkAlgebra
open Finset T784G4.Const T784G4.Spec
def L7rem4h : ℕ := L7rem4
def L8_4h : ℕ := L8_4

theorem s4_k6_k7_k8_covers_jMax :
    jMax + 4 < 6 * off + 4 * (2 * L4h) ∧
    jMax + 4 < 7 * off + 4 * (L4h + L7rem4h) ∧
    jMax + 4 < 8 * off + 4 * L8_4h := by
  decide

end ChunkAlgebra
end T784G4.Stage2
namespace T784G4.Stage2
section InputPrep
open T784G4.Const T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
theorem mkHatEvenMask2T_eq (w d : ℕ) (hw : 0 < w) :
    mkHatEvenMask2T w d = mkHatEvenMask w (2 ^ d) := by
  unfold mkHatEvenMask2T mkHatEvenMask
  have hstep : 0 < Nat.add w w := Nat.add_pos_left hw w
  have hv : Nat.sub (Nat.shiftLeft 1 w) 1 < 2 ^ Nat.add w w := by
    have hsh : Nat.shiftLeft 1 w = 2 ^ w := Nat.one_shiftLeft w
    have hlt : 2 ^ w ≤ 2 ^ (w + w) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right w w)
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    change Nat.shiftLeft 1 w - 1 < 2 ^ (w + w)
    rw [hsh]
    exact Nat.lt_of_lt_of_le (Nat.sub_lt hpos (Nat.succ_pos 0)) hlt
  exact T784G4.Stage2.HatCoarsen.HatBase.rep2T_eq_rep d (Nat.add w w) _ hstep hv

end InputPrep
end T784G4.Stage2
namespace T784G4.Stage2
section ShortBridge
open Finset T784G4.Const T784G4.Spec T784.DeMoivreJensen
open scoped BigOperators Polynomial
noncomputable def polyOf (N : ℕ) (h : ℕ → ℕ) : ℕ[X] :=
  ∑ i ∈ range N, Polynomial.C (h i) * (Polynomial.X : ℕ[X]) ^ i

theorem polyOf_coeff (N : ℕ) (h : ℕ → ℕ) (i : ℕ) :
    (polyOf N h).coeff i = if i < N then h i else 0 := by
  unfold polyOf
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℕ[X]), (∑ k ∈ s, f k).coeff i = ∑ k ∈ s, (f k).coeff i := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Polynomial.coeff_add, ih, Finset.sum_cons]
  rw [hsum]
  by_cases hi : i < N
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · simp [Polynomial.coeff_C_mul_X_pow]
    · intro j _ hne; simp [Polynomial.coeff_C_mul_X_pow, hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hi) hnot
  · rw [ite_eq_right hi]
    apply Finset.sum_eq_zero
    intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    have hne : i ≠ j := by omega
    simp [Polynomial.coeff_C_mul_X_pow, hne]

end ShortBridge
end T784G4.Stage2
namespace T784G4.Stage2
section ChunkExecB
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand1_h3_4 (a : S2B1M3A) : Bool × ℕ :=
  let s4a := certAddW 36 400 a.k04.1 a.k13.1
  let s4b := certAddW 36 400 s4a.2 a.k22.1
  let s4c := certAddW 36 400 s4b.2 a.k31.1
  let s4d := certAddW 36 400 s4c.2 a.k40.1
  (s4a.1 && s4b.1 && s4c.1 && s4d.1, s4d.2)

def computeBand1_b2 (h2 : S2B1H2) (pre2 w2 : ℕ) : ℕ :=
  let p2_0 := pqWordW 36 L1h h2.h0
  let p2_1 := pqWordW 36 L1h h2.h1
  let p2_2 := pqWordW 36 L1h h2.h2
  let p2_3 := pqWordW 36 L1h h2.h3
  let p2_4 := pqWordW 36 L1h h2.h4
  let p2_5 := pqWordW 36 L1h h2.h5
  let p2_6 := pqWordW 36 L1h h2.h6
  let p2_7 := pqWordW 36 pre2 (Nat.land h2.h7 (onesMask (Nat.mul 36 pre2)))
  Nat.add
    (Nat.add (pqBaseTerm 2 420 1 8 (Nat.mul 2 off) p2_0.1 p2_0.2 true)
      (Nat.add (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) L1h) p2_1.1 p2_1.2 true)
        (Nat.add (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) (Nat.mul 2 L1h)) p2_2.1 p2_2.2 true)
          (Nat.add (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) (Nat.mul 3 L1h)) p2_3.1 p2_3.2 true)
            (Nat.add (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) (Nat.mul 4 L1h)) p2_4.1 p2_4.2 true)
              (Nat.add (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) (Nat.mul 5 L1h)) p2_5.1 p2_5.2 true)
                (Nat.add (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) (Nat.mul 6 L1h)) p2_6.1 p2_6.2 true)
                  (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) (Nat.mul 7 L1h)) p2_7.1 p2_7.2 true))))))))
    (baseRamp48 2 420 1 32 0 8 true w2)

end ChunkExecB
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundA
open Finset T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
theorem land_mask96_lane (keep u X : ℕ) :
    lane 96 u (Nat.land X (onesMask (Nat.mul 96 keep))) =
      if u < keep then lane 96 u X else 0 := by
  unfold lane onesMask
  change ((X &&& ((1 <<< (96 * keep)) - 1)) >>> (96 * u)) % 2 ^ 96 = _
  rw [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  by_cases hu : u < keep
  · rw [ite_eq_left hu]
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 96
    · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
        Bool.true_and, Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow,
        Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]
    · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_false hj,
        Bool.false_and, Bool.false_and]
  · rw [ite_eq_right hu]
    have hlt : X % 2 ^ (96 * keep) < 2 ^ (96 * u) :=
      (Nat.mod_lt X (Nat.two_pow_pos _)).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

theorem mkS2FusionCtx_masks :
    mkS2FusionCtx.bias59 = rep 96 65536 (1 <<< 59) ∧
    mkS2FusionCtx.guard95 = rep 96 65536 (1 <<< 95) ∧
    mkS2FusionCtx.maskHi36 = rep 96 65536 (((1 <<< 36) - 1) <<< 60) ∧
    mkS2FusionCtx.maskHi2 = rep 96 65536 (3 <<< 94) ∧
    mkS2FusionCtx.ms96to60 = masks96to60 16 := by
  have h16 : (2 ^ 16 : ℕ) = 65536 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · unfold mkS2FusionCtx; dsimp only
    rw [show Nat.shiftLeft 1 59 = 1 <<< 59 from rfl]
    have h := rep2T_eq_rep 16 96 (1 <<< 59) (by norm_num) (by norm_num)
    rw [h16] at h; exact h
  · unfold mkS2FusionCtx; dsimp only
    rw [show Nat.shiftLeft 1 95 = 1 <<< 95 from rfl]
    have h := rep2T_eq_rep 16 96 (1 <<< 95) (by norm_num) (by norm_num)
    rw [h16] at h; exact h
  · unfold mkS2FusionCtx; dsimp only
    rw [show Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 36) 1) 60 = (((1 <<< 36) - 1) <<< 60) from rfl]
    have h := rep2T_eq_rep 16 96 (((1 <<< 36) - 1) <<< 60) (by norm_num) (by norm_num)
    rw [h16] at h; exact h
  · unfold mkS2FusionCtx; dsimp only
    rw [show Nat.shiftLeft 3 94 = 3 <<< 94 from rfl]
    have h := rep2T_eq_rep 16 96 (3 <<< 94) (by norm_num) (by norm_num)
    rw [h16] at h; exact h

end FusionSoundA
end T784G4.Stage2
namespace T784G4.Stage2
section BandSoundA
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word
theorem shiftRight_word_drop (w M K : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < M, f i < 2 ^ w) :
    Nat.shiftRight (word (2 ^ w) (M + K) f) (Nat.mul w M) =
      word (2 ^ w) K (fun i => f (M + i)) := by
  change (word (2 ^ w) (M + K) f) >>> (w * M) = _
  rw [Nat.shiftRight_eq_div_pow, word_split, ← pow_mul,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (word_lt w M f hf), zero_add]

theorem sliceOne12_word (c N s n : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < N, f i < 2 ^ 12) (hsn : s + n ≤ N) (hc : c = word (2 ^ 12) N f) :
    sliceOne12 c s n = word (2 ^ 12) n (fun i => f (s + i)) := by
  unfold sliceOne12
  dsimp only
  have hsp : word (2 ^ 12) N f = word (2 ^ 12) (s + (N - s)) f :=
    congrArg (fun m => word (2 ^ 12) m f) (by omega)
  rw [hc, hsp, shiftRight_word_drop 12 s (N - s) f (fun i hi => hf i (by omega))]
  exact land_word_trunc 12 (N - s) n (by omega) (fun i => f (s + i)) (fun i hi => hf (s + i) (by omega))

end BandSoundA
end T784G4.Stage2
namespace T784G4.Stage2
section BandSoundB
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word
open scoped BigOperators Polynomial
theorem packWin16_eq_pair (wSrc wDst pShift : ℕ) (isCeil : Bool) (nLanes X : ℕ) :
    packWin16 wSrc wDst pShift isCeil nLanes X =
      ((packWin16Aux wSrc wDst pShift isCeil
          (T784G4.Stage2.MulCert.mkMasks wSrc wDst 16 0)
          (if Nat.beq pShift 0 then 0 else T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 pShift) 1))
          (T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc pShift)) 1))
          (T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc wDst)) 1) wDst))
          (T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.shiftLeft 1 (Nat.sub wSrc 1)))
          (onesMask (Nat.mul wSrc 65536)) (Nat.mul wSrc 65536) (Nat.mul wDst 65536)
          (Nat.shiftRight (Nat.add nLanes 65535) 16) X 0 true 0).1,
       Nat.land (packWin16Aux wSrc wDst pShift isCeil
          (T784G4.Stage2.MulCert.mkMasks wSrc wDst 16 0)
          (if Nat.beq pShift 0 then 0 else T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 pShift) 1))
          (T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc pShift)) 1))
          (T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc wDst)) 1) wDst))
          (T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.shiftLeft 1 (Nat.sub wSrc 1)))
          (onesMask (Nat.mul wSrc 65536)) (Nat.mul wSrc 65536) (Nat.mul wDst 65536)
          (Nat.shiftRight (Nat.add nLanes 65535) 16) X 0 true 0).2
         (onesMask (Nat.mul wDst nLanes))) := rfl

end BandSoundB
end T784G4.Stage2
namespace T784G4.Stage2
section Band4SoundA
open Finset Polynomial T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem c24_elim_aux (P : S2B4C24 → Prop)
    (h : ∀ (m0 m1 : Bool × ℕ × ℕ) (a2_1 : Bool × ℕ) (m2 m3 : Bool × ℕ × ℕ) (a4_1 : Bool × ℕ),
      m0 = certPair60 135 true c4h1_60_0 c4h1_60_0 →
      m1 = certPair60 135 false c4h1_60_0 c4h1_60_1 →
      a2_1 = certAdd2W 60 135 m0.2.2 m1.2.1 →
      m2 = certPair60 135 true m0.2.1 m0.2.1 →
      m3 = certPair60 135 false m0.2.1 a2_1.2 →
      a4_1 = certAdd2W 60 135 m2.2.2 m3.2.1 →
      P { ok := m0.1 && m1.1 && a2_1.1 && m2.1 && m3.1 && a4_1.1
          c2_0 := m0.2.1, c2_1 := a2_1.2, c4_0 := m2.2.1, c4_1 := a4_1.2 }) :
    P computeBand4_c24 := by
  let m0 := certPair60 135 true c4h1_60_0 c4h1_60_0
  let m1 := certPair60 135 false c4h1_60_0 c4h1_60_1
  let a2_1 := certAdd2W 60 135 m0.2.2 m1.2.1
  let m2 := certPair60 135 true m0.2.1 m0.2.1
  let m3 := certPair60 135 false m0.2.1 a2_1.2
  let a4_1 := certAdd2W 60 135 m2.2.2 m3.2.1
  exact h m0 m1 a2_1 m2 m3 a4_1 rfl rfl rfl rfl rfl rfl

theorem c678_elim_aux (x : S2B4C24) (P : S2B4C678 → Prop)
    (h : ∀ (m4 m5 m6 : Bool × ℕ × ℕ) (a6_1a a6_1 : Bool × ℕ)
      (m7 m8 m9 : Bool × ℕ × ℕ) (a7_1a a7_1 : Bool × ℕ) (m10 : Bool × ℕ × ℕ),
      m4 = certPair60 135 false x.c4_0 x.c2_0 →
      m5 = certPair60 135 false x.c4_0 x.c2_1 →
      m6 = certPair60 135 false x.c4_1 x.c2_0 →
      a6_1a = certAddW 60 135 m4.2.2 m5.2.1 →
      a6_1 = certAddW 60 135 a6_1a.2 m6.2.1 →
      m7 = certPair60 135 false m4.2.1 c4h1_60_0 →
      m8 = certPair60 5 false m4.2.1 c4h1_60_1 →
      m9 = certPair60 5 false a6_1.2 c4h1_60_0 →
      a7_1a = certAddW 60 5 m7.2.2 m8.2.1 →
      a7_1 = certAddW 60 5 a7_1a.2 m9.2.1 →
      m10 = certPair60 10 true x.c4_0 x.c4_0 →
      P { ok := m4.1 && m5.1 && m6.1 && a6_1a.1 && a6_1.1 &&
            m7.1 && m8.1 && m9.1 && a7_1a.1 && a7_1.1 && m10.1
          c6_0 := m4.2.1, c6_1 := a6_1.2
          c7_0 := m7.2.1, c7_1 := a7_1.2, c8_0 := m10.2.1 }) :
    P (computeBand4_c678 x) := by
  let m4 := certPair60 135 false x.c4_0 x.c2_0
  let m5 := certPair60 135 false x.c4_0 x.c2_1
  let m6 := certPair60 135 false x.c4_1 x.c2_0
  let a6_1a := certAddW 60 135 m4.2.2 m5.2.1
  let a6_1 := certAddW 60 135 a6_1a.2 m6.2.1
  let m7 := certPair60 135 false m4.2.1 c4h1_60_0
  let m8 := certPair60 5 false m4.2.1 c4h1_60_1
  let m9 := certPair60 5 false a6_1.2 c4h1_60_0
  let a7_1a := certAddW 60 5 m7.2.2 m8.2.1
  let a7_1 := certAddW 60 5 a7_1a.2 m9.2.1
  let m10 := certPair60 10 true x.c4_0 x.c4_0
  exact h m4 m5 m6 a6_1a a6_1 m7 m8 m9 a7_1a a7_1 m10 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Band4SoundA
end T784G4.Stage2
namespace T784G4.Stage2
section Band2SoundA
open Finset Polynomial T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem b2_certPair48_mask_r (rows : ℕ) (isSqr : Bool) (A B : ℕ) :
    certPair48 rows isSqr A B =
    certPair48 rows isSqr A (Nat.land B (onesMask (Nat.mul 48 (Nat.mul rows R)))) := by
  unfold certPair48
  extract_lets lanes L4 bits maskM m4 d4 X dX rT Y1 dY1 r1 Y2 dY2 r2
  cases isSqr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hY : Y2 = Y1 := by
      dsimp only [Y2, Y1, maskM, bits, lanes]
      change (B &&& onesMask (Nat.mul 48 (Nat.mul rows R))) &&& onesMask (Nat.mul 48 (Nat.mul rows R)) =
        B &&& onesMask (Nat.mul 48 (Nat.mul rows R))
      rw [Nat.and_assoc, Nat.and_self]
    have hdY : dY2 = dY1 := by dsimp only [dY2, dY1]; rw [hY]
    have hr : r2 = r1 := by dsimp only [r2, r1]; rw [hY, hdY]
    rw [hr]
  · simp only [↓reduceIte]

theorem conv_symm (fa fb : ℕ → ℕ) (L j : ℕ) : conv fb fa L L j = conv fa fb L L j :=
  T784G4.Stage2.MulCert.conv_symm fb fa L L j

theorem poly_mul_c2_symm (P : ℕ[X]) (L i : ℕ) (hL : 0 < L) (hi : i < L) :
    (P * P).coeff (2 * L + i) =
      (conv (fun u => P.coeff (L + u)) (fun u => P.coeff (L + u)) L L i +
       2 * conv (fun u => P.coeff u) (fun u => P.coeff (L + u)) L L (L + i)) +
      2 * conv (fun u => P.coeff u) (fun u => P.coeff (2 * L + u)) L L i := by
  have h := poly_mul_coeff_chunks P P L 2 i hL hi
  simp only [show (2 : ℕ) ≠ 0 by norm_num, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, zero_mul, one_mul, show 2 - 0 = 2 by rfl,
    show 2 - 1 = 1 by rfl, show 2 - 1 - 1 = 0 by rfl] at h
  rw [h, conv_symm (fun u => P.coeff u) (fun u => P.coeff (2 * L + u)) L i,
    conv_symm (fun u => P.coeff u) (fun u => P.coeff (L + u)) L (L + i)]
  ring

theorem poly_mul_c3_symm (P : ℕ[X]) (L i : ℕ) (hL : 0 < L) (hi : i < L) :
    (P * P).coeff (3 * L + i) =
      ((conv (fun u => P.coeff (L + u)) (fun u => P.coeff (L + u)) L L (L + i) +
        2 * conv (fun u => P.coeff u) (fun u => P.coeff (2 * L + u)) L L (L + i)) +
       2 * conv (fun u => P.coeff u) (fun u => P.coeff (3 * L + u)) L L i) +
      2 * conv (fun u => P.coeff (L + u)) (fun u => P.coeff (2 * L + u)) L L i := by
  have h := poly_mul_coeff_chunks P P L 3 i hL hi
  simp only [show (3 : ℕ) ≠ 0 by norm_num, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, zero_mul, one_mul, show 3 - 0 = 3 by rfl,
    show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, show 3 - 1 - 2 = 0 by rfl] at h
  rw [h, conv_symm (fun u => P.coeff u) (fun u => P.coeff (3 * L + u)) L i,
    conv_symm (fun u => P.coeff (L + u)) (fun u => P.coeff (2 * L + u)) L i,
    conv_symm (fun u => P.coeff u) (fun u => P.coeff (2 * L + u)) L (L + i)]
  ring

end Band2SoundA
end T784G4.Stage2
namespace T784G4.Stage2
section Band2SoundB1
open Finset Polynomial T784G4 T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem b2_and {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

theorem b2_and12 {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 : Bool}
    (h : (b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 && b10 && b11) = true) :
    b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧
    b6 = true ∧ b7 = true ∧ b8 = true ∧ b9 = true ∧ b10 = true ∧ b11 = true := by
  have ⟨h, h11⟩ := b2_and h; have ⟨h, h10⟩ := b2_and h; have ⟨h, h9⟩ := b2_and h
  have ⟨h, h8⟩ := b2_and h; have ⟨h, h7⟩ := b2_and h; have ⟨h, h6⟩ := b2_and h
  have ⟨h, h5⟩ := b2_and h; have ⟨h, h4⟩ := b2_and h; have ⟨h, h3⟩ := b2_and h
  have ⟨h, h2⟩ := b2_and h; have ⟨h0, h1⟩ := b2_and h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem b2_and10 {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool}
    (h : (b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9) = true) :
    b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧
    b5 = true ∧ b6 = true ∧ b7 = true ∧ b8 = true ∧ b9 = true := by
  have ⟨h, h9⟩ := b2_and h; have ⟨h, h8⟩ := b2_and h; have ⟨h, h7⟩ := b2_and h
  have ⟨h, h6⟩ := b2_and h; have ⟨h, h5⟩ := b2_and h; have ⟨h, h4⟩ := b2_and h
  have ⟨h, h3⟩ := b2_and h; have ⟨h, h2⟩ := b2_and h; have ⟨h0, h1⟩ := b2_and h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem computeBand2_k2_elim (P : S2B2C4 → Prop)
    (h : ∀ (m0 m1 m2 m3 m4 m5 : Bool × ℕ × ℕ) (a2_1 a2_2a a2_2 a2_3a a2_3b a2_3 : Bool × ℕ),
      m0 = certPair48 316 true c2h1_48_0 c2h1_48_0 →
      m1 = certPair48 316 false c2h1_48_0 c2h1_48_1 →
      m2 = certPair48 316 false c2h1_48_0 c2h1_48_2 →
      m3 = certPair48 110 false c2h1_48_0 c2h1_48_3 →
      m4 = certPair48 316 true c2h1_48_1 c2h1_48_1 →
      m5 = certPair48 110 false c2h1_48_1 c2h1_48_2 →
      a2_1 = certAdd2W 48 316 m0.2.2 m1.2.1 →
      a2_2a = certAdd2W 48 316 m4.2.1 m1.2.2 →
      a2_2 = certAdd2W 48 316 a2_2a.2 m2.2.1 →
      a2_3a = certAdd2W 48 110 m4.2.2 m2.2.2 →
      a2_3b = certAdd2W 48 110 a2_3a.2 m3.2.1 →
      a2_3 = certAdd2W 48 110 a2_3b.2 m5.2.1 →
      P (S2B2C4.mk (m0.1 && m1.1 && m2.1 && m3.1 && m4.1 && m5.1 &&
          a2_1.1 && a2_2a.1 && a2_2.1 && a2_3a.1 && a2_3b.1 && a2_3.1)
        m0.2.1 a2_1.2 a2_2.2 a2_3.2)) :
    P computeBand2_k2 := by
  unfold computeBand2_k2
  extract_lets m0 m1 m2 m3 m4 m5 a2_1 a2_2a a2_2 a2_3a a2_3b a2_3
  exact h m0 m1 m2 m3 m4 m5 a2_1 a2_2a a2_2 a2_3a a2_3b a2_3
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem computeBand2_k4_elim (k2 : S2B2C4) (P : S2B2C4 → Prop)
    (h : ∀ (m6 m7 m8 m9 m10 m11 : Bool × ℕ × ℕ) (a4_1 a4_2a a4_2 a4_3a a4_3b a4_3 : Bool × ℕ),
      m6 = certPair48 316 true k2.c0 k2.c0 →
      m7 = certPair48 316 false k2.c0 k2.c1 →
      m8 = certPair48 316 false k2.c0 k2.c2 →
      m9 = certPair48 110 false k2.c0 k2.c3 →
      m10 = certPair48 316 true k2.c1 k2.c1 →
      m11 = certPair48 110 false k2.c1 k2.c2 →
      a4_1 = certAdd2W 48 316 m6.2.2 m7.2.1 →
      a4_2a = certAdd2W 48 316 m10.2.1 m7.2.2 →
      a4_2 = certAdd2W 48 316 a4_2a.2 m8.2.1 →
      a4_3a = certAdd2W 48 110 m10.2.2 m8.2.2 →
      a4_3b = certAdd2W 48 110 a4_3a.2 m9.2.1 →
      a4_3 = certAdd2W 48 110 a4_3b.2 m11.2.1 →
      P (S2B2C4.mk (m6.1 && m7.1 && m8.1 && m9.1 && m10.1 && m11.1 &&
          a4_1.1 && a4_2a.1 && a4_2.1 && a4_3a.1 && a4_3b.1 && a4_3.1)
        m6.2.1 a4_1.2 a4_2.2 a4_3.2)) :
    P (computeBand2_k4 k2) := by
  unfold computeBand2_k4
  extract_lets m6 m7 m8 m9 m10 m11 a4_1 a4_2a a4_2 a4_3a a4_3b a4_3
  exact h m6 m7 m8 m9 m10 m11 a4_1 a4_2a a4_2 a4_3a a4_3b a4_3
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem computeBand2_k5_elim (k4 : S2B2C4) (P : S2B2K5 → Prop)
    (h : ∀ (m12 m13 m14 m15 m16 : Bool × ℕ × ℕ) (a5_1 a5_2a a5_2b a5_2c a5_2 : Bool × ℕ),
      m12 = certPair48 316 false k4.c0 c2h1_48_1 →
      m13 = certPair48 316 false k4.c1 c2h1_48_0 →
      m14 = certPair48 166 false k4.c0 c2h1_48_2 →
      m15 = certPair48 166 false k4.c1 c2h1_48_1 →
      m16 = certPair48 166 false k4.c2 c2h1_48_0 →
      a5_1 = certAddW 48 316 m12.2.1 m13.2.1 →
      a5_2a = certAddW 48 166 m12.2.2 m13.2.2 →
      a5_2b = certAddW 48 166 a5_2a.2 m14.2.1 →
      a5_2c = certAddW 48 166 a5_2b.2 m15.2.1 →
      a5_2 = certAddW 48 166 a5_2c.2 m16.2.1 →
      P (S2B2K5.mk (m12.1 && m13.1 && m14.1 && m15.1 && m16.1 &&
          a5_1.1 && a5_2a.1 && a5_2b.1 && a5_2c.1 && a5_2.1) a5_1.2 a5_2.2)) :
    P (computeBand2_k5 k4) := by
  unfold computeBand2_k5
  extract_lets m12 m13 m14 m15 m16 a5_1 a5_2a a5_2b a5_2c a5_2
  exact h m12 m13 m14 m15 m16 a5_1 a5_2a a5_2b a5_2c a5_2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Band2SoundB1
end T784G4.Stage2
namespace T784G4.Stage2
section Band2SoundB2
open Finset Polynomial T784G4 T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem sum_range_add_aux2 (A B : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (A + B), f j = (∑ i ∈ range A, f i) + ∑ i ∈ range B, f (A + i) :=
  Finset.sum_range_add f A B

theorem b2_h4_sum_aux (sm : SplitMap) (W4 L p4 : ℕ) (hW4 : W4 = (L + L) + p4) :
    ∑ j ∈ range W4, (((4 * off + 2 * j : ℕ) : ℝ) + deltaK 4) * wK sm 4 j =
      (∑ i ∈ range L, (((4 * off + 2 * i : ℕ) : ℝ) + deltaK 4) * (((poly2 sm ^ 4).coeff i : ℝ) / ((2 ^ 20 : ℕ) : ℝ))) +
      (∑ i ∈ range L, ((((4 * off + 2 * L) + 2 * i : ℕ) : ℝ) + deltaK 4) * (((poly2 sm ^ 4).coeff (L + i) : ℝ) / ((2 ^ 20 : ℕ) : ℝ))) +
      (∑ i ∈ range p4, ((((4 * off + 4 * L) + 2 * i : ℕ) : ℝ) + deltaK 4) * (((poly2 sm ^ 4).coeff (2 * L + i) : ℝ) / ((2 ^ 20 : ℕ) : ℝ))) := by
  rw [hW4, sum_range_add_aux2 (L + L) p4, sum_range_add_aux2 L L]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun i _ => by
      unfold wK fK fk2 shK; simp only [show ¬ (4 ≤ 3) by norm_num, show 4 ≤ 5 by norm_num, ↓reduceIte]
  · refine Finset.sum_congr rfl fun i _ => by
      unfold wK fK fk2 shK; simp only [show ¬ (4 ≤ 3) by norm_num, show 4 ≤ 5 by norm_num, ↓reduceIte]
      rw [show 4 * off + 2 * (L + i) = 4 * off + 2 * L + 2 * i by ring]
  · refine Finset.sum_congr rfl fun i _ => by
      unfold wK fK fk2 shK; simp only [show ¬ (4 ≤ 3) by norm_num, show 4 ≤ 5 by norm_num, ↓reduceIte]
      rw [show L + L + i = 2 * L + i by ring, show 4 * off + 2 * (2 * L + i) = 4 * off + 4 * L + 2 * i by ring]

theorem computeBand2_elim (P : S2Band2Out → Prop)
    (h : ∀ (k2 k4 : S2B2C4) (k5 : S2B2K5) (pre4 pre5 w4Raw w5Raw : ℕ)
      (w4c w5c : Bool × ℕ) (b4 b5 : ℕ),
      k2 = computeBand2_k2 →
      k4 = computeBand2_k4 k2 →
      k5 = computeBand2_k5 k4 →
      pre4 = Nat.sub winOff4 (Nat.mul 2 L2h) →
      pre5 = Nat.sub winOff5 (Nat.mul 2 L2h) →
      w4Raw = slice2ChunksW 48 L2h pre4 winLen2 k4.c2 k4.c3 →
      w5Raw = slice2ChunksW 48 L2h pre5 winLen2 k5.c5_2 0 →
      w4c = packWin16 48 36 8 true winLen2 w4Raw →
      w5c = packWin16 48 36 12 false winLen2 w5Raw →
      b4 = computeBand2_b4 k4 pre4 w4c.2 →
      b5 = computeBand2_b5 k4 k5 pre5 w5c.2 →
      P { ok2 := k2.ok && k4.ok && k5.ok && w4c.1 && w5c.1
          base2 := (b5 : ℤ) - (b4 : ℤ)
          w4 := w4c.2, w5 := w5c.2 }) :
    P computeBand2 := by
  let k2 := computeBand2_k2
  let k4 := computeBand2_k4 k2
  let k5 := computeBand2_k5 k4
  let pre4 := Nat.sub winOff4 (Nat.mul 2 L2h)
  let pre5 := Nat.sub winOff5 (Nat.mul 2 L2h)
  let w4Raw := slice2ChunksW 48 L2h pre4 winLen2 k4.c2 k4.c3
  let w5Raw := slice2ChunksW 48 L2h pre5 winLen2 k5.c5_2 0
  let w4c := packWin16 48 36 8 true winLen2 w4Raw
  let w5c := packWin16 48 36 12 false winLen2 w5Raw
  let b4 := computeBand2_b4 k4 pre4 w4c.2
  let b5 := computeBand2_b5 k4 k5 pre5 w5c.2
  exact h k2 k4 k5 pre4 pre5 w4Raw w5Raw w4c w5c b4 b5 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Band2SoundB2
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K2ASec
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
noncomputable def b1_wpoly (n : ℕ) (f : ℕ → ℕ) : ℕ[X] :=
  ∑ j ∈ Finset.range n, Polynomial.C (f j) * (Polynomial.X : ℕ[X]) ^ j

theorem b1_wpoly_coeff (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (b1_wpoly n f).coeff i = if i < n then f i else 0 := by
  unfold b1_wpoly
  have hsum : ∀ (s : Finset ℕ) (g : ℕ → ℕ[X]), (∑ k ∈ s, g k).coeff i = ∑ k ∈ s, (g k).coeff i := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty, Polynomial.coeff_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Polynomial.coeff_add, ih, Finset.sum_cons]
  rw [hsum]
  by_cases hi : i < n
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    · intro j _ hji
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (Ne.symm hji)]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hi))
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    have hne : i ≠ j := by omega
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hne]

theorem b1_conv_eq_range (fa fb : ℕ → ℕ) (n m j : ℕ) :
    conv fa fb n m j = ∑ u ∈ range (j + 1), if u < n ∧ j - u < m then fa u * fb (j - u) else 0 := by
  unfold conv
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => (if x < n then fa x else 0) * (if y < m then fb y else 0))]
  refine Finset.sum_congr rfl fun u _ => by by_cases h1 : u < n <;> by_cases h2 : j - u < m <;> simp [h1, h2]

theorem b1_conv_trunc_prefix (fa fb : ℕ → ℕ) (L L' j : ℕ) (hL : L' ≤ L) (hj : j < L') :
    conv fa fb L L j = conv fa fb L' L' j := by
  rw [b1_conv_eq_range, b1_conv_eq_range]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : u ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  simp only [show u < L by omega, show j - u < L by omega, show u < L' by omega, show j - u < L' by omega,
    and_self, ↓reduceIte]

theorem b1_conv_symm (fa fb : ℕ → ℕ) (L j : ℕ) : conv fb fa L L j = conv fa fb L L j := by
  rw [b1_conv_eq_range, b1_conv_eq_range]
  rw [← Finset.sum_range_reflect (fun u => if u < L ∧ j - u < L then fa u * fb (j - u) else 0) (j + 1)]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : u ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
  simp only [show j + 1 - 1 - u = j - u by omega, show j - (j - u) = u by omega, and_comm, mul_comm]

end Band1K2ASec
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K2SpecSec
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem b1_and {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h

theorem b1_and4 {b0 b1 b2 b3 : Bool}
    (h : (b0 && b1 && b2 && b3) = true) :
    b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true := by
  have ⟨h, h3⟩ := b1_and h; have ⟨h, h2⟩ := b1_and h; have ⟨h0, h1⟩ := b1_and h
  exact ⟨h0, h1, h2, h3⟩

theorem b1_and8 {b0 b1 b2 b3 b4 b5 b6 b7 : Bool}
    (h : (b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7) = true) :
    b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true ∧ b7 = true := by
  have ⟨h, h7⟩ := b1_and h; have ⟨h, h6⟩ := b1_and h; have ⟨h, h5⟩ := b1_and h
  have ⟨h, h4⟩ := b1_and h; have ⟨h, h3⟩ := b1_and h; have ⟨h, h2⟩ := b1_and h
  have ⟨h0, h1⟩ := b1_and h; exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

end Band1K2SpecSec
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K3A2
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem computeBand1_h3_4_elim (a : S2B1M3A) (Q : Bool × ℕ → Prop)
    (h : ∀ s4a s4b s4c s4d : Bool × ℕ,
      s4a = certAddW 36 400 a.k04.1 a.k13.1 →
      s4b = certAddW 36 400 s4a.2 a.k22.1 →
      s4c = certAddW 36 400 s4b.2 a.k31.1 →
      s4d = certAddW 36 400 s4c.2 a.k40.1 →
      Q (s4a.1 && s4b.1 && s4c.1 && s4d.1, s4d.2)) :
    Q (computeBand1_h3_4 a) := by
  let s4a := certAddW 36 400 a.k04.1 a.k13.1
  let s4b := certAddW 36 400 s4a.2 a.k22.1
  let s4c := certAddW 36 400 s4b.2 a.k31.1
  let s4d := certAddW 36 400 s4c.2 a.k40.1
  exact h s4a s4b s4c s4d rfl rfl rfl rfl

end Band1K3A2
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundB
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem rep2T_96_16_sub_shiftLeft (sh : ℕ) (hsh : sh ≤ 96) :
    rep2T 96 16 (Nat.sub (Nat.shiftLeft 1 sh) 1) = rep 96 65536 ((1 <<< sh) - 1) := by
  have h16 : (2 ^ 16 : ℕ) = 65536 := by norm_num
  have hlt : (1 <<< sh) - 1 < 2 ^ 96 := by
    rw [Nat.one_shiftLeft]
    have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) hsh
    have := Nat.two_pow_pos sh; omega
  have ht := rep2T_eq_rep 16 96 ((1 <<< sh) - 1) (by norm_num) hlt
  rw [h16] at ht
  rw [show Nat.sub (Nat.shiftLeft 1 sh) 1 = (1 <<< sh) - 1 from rfl]
  exact ht

theorem rep2T_96_16_sub_shiftLeft_sub (sh : ℕ) (hsh : sh ≤ 96) :
    rep2T 96 16 (Nat.sub (Nat.shiftLeft 1 (Nat.sub 96 sh)) 1) = rep 96 65536 ((1 <<< (96 - sh)) - 1) := by
  rw [show Nat.sub 96 sh = 96 - sh from rfl]
  exact rep2T_96_16_sub_shiftLeft (96 - sh) (by omega)

theorem mkS2FusionCtx_maskLo80 :
    mkS2FusionCtx.maskLo80 = rep 96 65536 ((1 <<< (96 - 16)) - 1) := by
  unfold mkS2FusionCtx; dsimp only
  rw [show (96 - 16 : ℕ) = 80 from rfl]
  exact rep2T_96_16_sub_shiftLeft 80 (by norm_num)

theorem mkS2FusionCtx_add16Mask :
    mkS2FusionCtx.add16Mask = rep 96 65536 ((1 <<< 16) - 1) := by
  unfold mkS2FusionCtx; dsimp only
  exact rep2T_96_16_sub_shiftLeft 16 (by norm_num)

def s2ExtSeq6 (p f : ℕ → ℕ) (n k : ℕ) : ℕ :=
  if k < 5 then p k else if k < 5 + n then f (k - 5) else 0

theorem s2Sum6Window_eq_extSeq6 (p f : ℕ → ℕ) (n i : ℕ) (hi : i < n) :
    sum6Window p f i = ∑ d ∈ range 6, s2ExtSeq6 p f n (i + d) := by
  rw [sum6Window, ← Finset.sum_range_reflect (fun d => s2ExtSeq6 p f n (i + d)) 6]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd6 : d < 6 := mem_range.mp hd
  dsimp only [s2ExtSeq6]
  rw [show 6 - 1 - d = 5 - d by omega]
  by_cases hdi : d ≤ i
  · have h1 : ¬ (i + (5 - d) < 5) := by omega
    have h2 : i + (5 - d) < 5 + n := by omega
    rw [ite_eq_left hdi, ite_eq_right h1, ite_eq_left h2]
    exact congrArg f (by omega)
  · have h1 : i + (5 - d) < 5 := by omega
    rw [ite_eq_right hdi, ite_eq_left h1]
    exact congrArg p (by omega)

theorem s2ExtSeq6_rf_eq (U0 : ℕ) (hU0 : 5 ≤ U0) (rf : ℕ → ℕ) (k : ℕ) :
    s2ExtSeq6 (fun i => rf (U0 - 5 + i)) (fun u => rf (U0 + u)) 65536 k =
      if k < 5 + 65536 then rf (U0 + k - 5) else 0 := by
  unfold s2ExtSeq6
  split_ifs <;> first | exact congrArg rf (by omega) | omega

theorem s2ExtSeq6_xrf_eq (U0 : ℕ) (hU0 : 5 ≤ U0) (rf : ℕ → ℕ) (k : ℕ) :
    s2ExtSeq6 (fun i => (U0 - 5 + i) * rf (U0 - 5 + i)) (fun u => (U0 + u) * rf (U0 + u)) 65536 k =
      if k < 5 + 65536 then (U0 + k - 5) * rf (U0 + k - 5) else 0 := by
  unfold s2ExtSeq6
  split_ifs <;> first | exact congrArg (fun x => x * rf x) (by omega) | omega

theorem shiftFloor96_word_out (sh n m : ℕ) (hsh : sh ≤ 96) (hnm : n ≤ m)
    (f : ℕ → ℕ) (hf : ∀ i < m, f i < 2 ^ 96) (maskHi w : ℕ)
    (hmask : maskHi = rep 96 n ((1 <<< (96 - sh)) - 1)) (hw : w = word (2 ^ 96) m f) :
    shiftFloor96 sh maskHi w = word (2 ^ 96) n (fun i => f i / 2 ^ sh) := by
  have hlane := shiftFloor96_le sh n m hsh hnm f hf maskHi w hmask hw
  have hlt_all : shiftFloor96 sh maskHi w < 2 ^ (96 * n) := by
    unfold shiftFloor96
    change (w >>> sh) &&& maskHi < 2 ^ (96 * n)
    have h1 : (w >>> sh) &&& maskHi ≤ maskHi := Nat.and_le_right
    have hm : maskHi < 2 ^ (96 * n) := by
      rw [hmask, rep_eq 96 n _ (by norm_num)]
      exact word_lt 96 n _ (fun _ _ => by
        rw [Nat.one_shiftLeft]
        have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show 96 - sh ≤ 96 by omega)
        have := Nat.two_pow_pos (96 - sh); omega)
    exact lt_of_le_of_lt h1 hm
  have hq_lt : ∀ i < n, f i / 2 ^ sh < 2 ^ 96 := fun i hi =>
    (Nat.div_le_self _ _).trans_lt (hf i (lt_of_lt_of_le hi hnm))
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hq : p / 96 < n
  · have hr : p % 96 < 96 := Nat.mod_lt p (by norm_num)
    have hp : 96 * (p / 96) + p % 96 = p := Nat.div_add_mod p 96
    rw [← hp, bit_word hq_lt hq hr]
    have hl := (hlane (p / 96) hq).1
    rw [Nat.shiftRight_eq_div_pow] at hl
    rw [← hl]; unfold lane
    rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and,
      Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow, add_comm]
  · have hpge : 96 * n ≤ p := by omega
    rw [Nat.testBit_lt_two_pow (hlt_all.trans_le (Nat.pow_le_pow_right (by norm_num) hpge)),
      Nat.testBit_lt_two_pow ((word_lt 96 n _ hq_lt).trans_le (Nat.pow_le_pow_right (by norm_num) hpge))]

theorem shiftCeil96_word_out (sh n m : ℕ) (hsh : sh ≤ 96) (hnm : n ≤ m)
    (f : ℕ → ℕ) (hf : ∀ i < m, f i < 2 ^ 96) (hadd_lt : ∀ i < n, f i + (2 ^ sh - 1) < 2 ^ 96)
    (addMask maskHi w : ℕ)
    (hadd : addMask = rep 96 n ((1 <<< sh) - 1))
    (hmask : maskHi = rep 96 n ((1 <<< (96 - sh)) - 1)) (hw : w = word (2 ^ 96) m f) :
    shiftCeil96 sh addMask maskHi w = word (2 ^ 96) n (fun i => (f i + (2 ^ sh - 1)) / 2 ^ sh) := by
  have hlane := shiftCeil96_ge sh n m hsh hnm f hf hadd_lt addMask maskHi w hadd hmask hw
  have hlt_all : shiftCeil96 sh addMask maskHi w < 2 ^ (96 * n) := by
    unfold shiftCeil96
    change ((w + addMask) >>> sh) &&& maskHi < 2 ^ (96 * n)
    have h1 : ((w + addMask) >>> sh) &&& maskHi ≤ maskHi := Nat.and_le_right
    have hm : maskHi < 2 ^ (96 * n) := by
      rw [hmask, rep_eq 96 n _ (by norm_num)]
      exact word_lt 96 n _ (fun _ _ => by
        rw [Nat.one_shiftLeft]
        have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show 96 - sh ≤ 96 by omega)
        have := Nat.two_pow_pos (96 - sh); omega)
    exact lt_of_le_of_lt h1 hm
  have hq_lt : ∀ i < n, (f i + (2 ^ sh - 1)) / 2 ^ sh < 2 ^ 96 := fun i hi =>
    (Nat.div_le_self _ _).trans_lt (hadd_lt i hi)
  apply Nat.eq_of_testBit_eq
  intro p
  by_cases hq : p / 96 < n
  · have hr : p % 96 < 96 := Nat.mod_lt p (by norm_num)
    have hp : 96 * (p / 96) + p % 96 = p := Nat.div_add_mod p 96
    rw [← hp, bit_word hq_lt hq hr]
    have hl := (hlane (p / 96) hq).1
    rw [Nat.shiftRight_eq_div_pow] at hl
    rw [← hl]; unfold lane
    rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and,
      Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow, add_comm]
  · have hpge : 96 * n ≤ p := by omega
    rw [Nat.testBit_lt_two_pow (hlt_all.trans_le (Nat.pow_le_pow_right (by norm_num) hpge)),
      Nat.testBit_lt_two_pow ((word_lt 96 n _ hq_lt).trans_le (Nat.pow_le_pow_right (by norm_num) hpge))]

end FusionSoundB
end T784G4.Stage2
namespace T784G4.Stage2
section PenBridge
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem scalarWDown_eq_sum (s w idxBase win : ℕ) :
    ∀ (cs : List ℕ) (startPos : ℕ),
      scalarWDown s w idxBase startPos win cs =
        ∑ d ∈ range cs.length, cs.getD d 0 * readFineAt s w idxBase (startPos - d) win := by
  intro cs
  induction cs with
  | nil => intro _; simp [scalarWDown]
  | cons c rest ih =>
    intro startPos
    simp only [scalarWDown, List.length_cons]
    change c * readFineAt s w idxBase startPos win + scalarWDown s w idxBase (startPos - 1) win rest = _
    rw [ih (startPos - 1), Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.sub_zero, add_comm]
    refine congrArg (c * readFineAt s w idxBase startPos win + ·) ?_
    refine Finset.sum_congr rfl fun d _ => ?_
    exact congrArg (fun p => rest.getD d 0 * readFineAt s w idxBase p win) (by omega)

theorem scalarWDown_append (s w idxBase win : ℕ) (cs1 cs2 : List ℕ) :
    ∀ startPos : ℕ,
      scalarWDown s w idxBase startPos win (cs1 ++ cs2) =
        scalarWDown s w idxBase startPos win cs1 +
          scalarWDown s w idxBase (startPos - cs1.length) win cs2 := by
  induction cs1 with
  | nil => intro startPos; simp [scalarWDown]
  | cons c rest ih =>
    intro startPos
    simp only [List.cons_append, scalarWDown, List.length_cons]
    change c * readFineAt s w idxBase startPos win +
        scalarWDown s w idxBase (startPos - 1) win (rest ++ cs2) =
      (c * readFineAt s w idxBase startPos win +
        scalarWDown s w idxBase (startPos - 1) win rest) +
      scalarWDown s w idxBase (startPos - (rest.length + 1)) win cs2
    rw [ih (startPos - 1), show startPos - 1 - rest.length = startPos - (rest.length + 1) by omega,
      Nat.add_assoc]

end PenBridge
end T784G4.Stage2
namespace T784G4.Stage2
section PenDomA
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem sum_two_weighted_le_scalarWDown (s w idxBase startPos win : ℕ) (cs : List ℕ) (d1 d2 : ℕ)
    (hne : d1 ≠ d2) (h1 : d1 < cs.length) (h2 : d2 < cs.length) :
    cs.getD d1 0 * readFineAt s w idxBase (startPos - d1) win +
      cs.getD d2 0 * readFineAt s w idxBase (startPos - d2) win ≤
    scalarWDown s w idxBase startPos win cs := by
  rw [scalarWDown_eq_sum]
  have hsub : ({d1, d2} : Finset ℕ) ⊆ range cs.length := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by assumption)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun d => cs.getD d 0 * readFineAt s w idxBase (startPos - d) win) hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hne] at hle
  exact hle

end PenDomA
end T784G4.Stage2
namespace T784G4.Stage2
section TelePrepA
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem scalarEvenMCur_eq (k s w idxBase U win : ℕ) :
    scalarEvenMCur k s w idxBase U win =
      (65536 * (∑ d ∈ range 6, (U - d) * readFineAt s w idxBase (U - d) win) +
       2049 * k * (∑ d ∈ range 6, readFineAt s w idxBase (U - d) win) + 65535) / 65536 := by
  have hsub_n : ∀ a b : ℕ, Nat.sub a b = a - b := fun _ _ => rfl
  have hmul_n : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  have hadd_n : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
  have hshr : ∀ a b : ℕ, Nat.shiftRight a b = a / 2 ^ b := fun a b => by
    change a >>> b = a / 2 ^ b; exact Nat.shiftRight_eq_div_pow a b
  have hshl : ∀ a b : ℕ, Nat.shiftLeft a b = a * 2 ^ b := fun a b => by
    change a <<< b = a * 2 ^ b; exact Nat.shiftLeft_eq a b
  unfold scalarEvenMCur
  have hgo : ∀ (n sXW sW : ℕ),
      scalarEvenMCur.go s w idxBase U win n sXW sW =
      (sXW + ∑ d ∈ range n, (U - d) * readFineAt s w idxBase (U - d) win,
       sW + ∑ d ∈ range n, readFineAt s w idxBase (U - d) win) := by
    intro n; induction n with
    | zero => intro sXW sW; simp [scalarEvenMCur.go]
    | succ m ih =>
      intro sXW sW
      unfold scalarEvenMCur.go
      rw [ih, Finset.sum_range_succ, Finset.sum_range_succ]
      ext <;> dsimp only <;> unfold readFineAt <;> simp only [hadd_n, hmul_n, hsub_n] <;> ring
  rw [hgo 6 0 0]
  dsimp only
  simp only [zero_add, hshr, hshl, hadd_n, hmul_n]
  norm_num only
  rw [mul_comm _ 65536]

theorem oddStep_lane_lt92 (U0 cNum shFinal k : ℕ) (rf : ℕ → ℕ)
    (hU0_hi : U0 + 65536 ≤ 137390000) (hc : cNum ≤ 2 ^ shFinal) (hk : k ≤ 8) (hrf : ∀ p, rf p < 2 ^ 36)
    (v : ℕ) (hv : v < 65536) :
    (cNum * (((65536 - 2049 * k) * ((65536 * (∑ d ∈ range 6, (U0 + v - d) * rf (U0 + v - d)) - 2049 * k * (∑ d ∈ range 6, rf (U0 + v - d))) / 65536) +
      2049 * k * ((65536 * (∑ d ∈ range 6, (U0 + v - 1 - d) * rf (U0 + v - 1 - d)) - 2049 * k * (∑ d ∈ range 6, rf (U0 + v - 1 - d))) / 65536)) / 65536)) / 2 ^ shFinal < 2 ^ 92 := by
  have h1 : ∀ V ≤ 137390000, ∑ d ∈ range 6, (V - d) * rf (V - d) ≤ 6 * 137390000 * 2 ^ 36 := fun V hV => by
    calc _ ≤ ∑ _d ∈ range 6, (137390000 * 2 ^ 36) := Finset.sum_le_sum fun d _ =>
            Nat.mul_le_mul (by omega) (le_of_lt (hrf (V - d)))
      _ = _ := by simp
  have hd1 : (65536 * (∑ d ∈ range 6, (U0 + v - d) * rf (U0 + v - d)) - 2049 * k * (∑ d ∈ range 6, rf (U0 + v - d))) / 65536 ≤ 6 * 137390000 * 2 ^ 36 :=
    (Nat.div_le_div_right (Nat.sub_le _ _)).trans (by rw [Nat.mul_div_right _ (by norm_num)]; exact h1 (U0 + v) (by omega))
  have hd2 : (65536 * (∑ d ∈ range 6, (U0 + v - 1 - d) * rf (U0 + v - 1 - d)) - 2049 * k * (∑ d ∈ range 6, rf (U0 + v - 1 - d))) / 65536 ≤ 6 * 137390000 * 2 ^ 36 :=
    (Nat.div_le_div_right (Nat.sub_le _ _)).trans (by rw [Nat.mul_div_right _ (by norm_num)]; exact h1 (U0 + v - 1) (by omega))
  have hdk : 2049 * k ≤ 65536 := by omega
  set x1 := (65536 * (∑ d ∈ range 6, (U0 + v - d) * rf (U0 + v - d)) - 2049 * k * (∑ d ∈ range 6, rf (U0 + v - d))) / 65536
  set x2 := (65536 * (∑ d ∈ range 6, (U0 + v - 1 - d) * rf (U0 + v - 1 - d)) - 2049 * k * (∑ d ∈ range 6, rf (U0 + v - 1 - d))) / 65536
  have hd3 : ((65536 - 2049 * k) * x1 + 2049 * k * x2) / 65536 ≤ 6 * 137390000 * 2 ^ 36 := by
    have hle : (65536 - 2049 * k) * x1 + 2049 * k * x2 ≤ 65536 * (6 * 137390000 * 2 ^ 36) := by
      calc (65536 - 2049 * k) * x1 + 2049 * k * x2
          ≤ (65536 - 2049 * k) * (6 * 137390000 * 2 ^ 36) + 2049 * k * (6 * 137390000 * 2 ^ 36) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hd1) (Nat.mul_le_mul_left _ hd2)
        _ = ((65536 - 2049 * k) + 2049 * k) * (6 * 137390000 * 2 ^ 36) := by ring
        _ = 65536 * (6 * 137390000 * 2 ^ 36) := by rw [Nat.sub_add_cancel hdk]
    exact (Nat.div_le_div_right hle).trans (by rw [Nat.mul_div_right _ (by norm_num)])
  have hdiv := Nat.div_le_div_right (Nat.mul_le_mul hc hd3) (c := 2 ^ shFinal)
  rw [mul_comm (2 ^ shFinal), Nat.mul_div_cancel _ (Nat.two_pow_pos shFinal)] at hdiv
  exact hdiv.trans_lt (by norm_num)

end TelePrepA
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFast
open T784G4.Const
open T784G4.Stage2.FusionBridge
def fastAddP (fctx : S2FastCtx) (shPen : ℕ) : ℕ :=
  if Nat.beq shPen 8 then fctx.addP8
  else if Nat.beq shPen 12 then fctx.addP12
  else if Nat.beq shPen 13 then fctx.addP13
  else if Nat.beq shPen 14 then fctx.addP14
  else if Nat.beq shPen 16 then fctx.addP16
  else if Nat.beq shPen 17 then fctx.addP17
  else if Nat.beq shPen 38 then fctx.addP38
  else rep2T 96 16 (onesMask shPen)

def fastMaskHiP (fctx : S2FastCtx) (shPen : ℕ) : ℕ :=
  if Nat.beq shPen 8 then fctx.maskHiP8
  else if Nat.beq shPen 12 then fctx.maskHiP12
  else if Nat.beq shPen 13 then fctx.maskHiP13
  else if Nat.beq shPen 14 then fctx.maskHiP14
  else if Nat.beq shPen 16 then fctx.maskHiP16
  else if Nat.beq shPen 17 then fctx.maskHiP17
  else if Nat.beq shPen 36 then fctx.maskHiP36
  else if Nat.beq shPen 38 then fctx.maskHiP38
  else rep2T 96 16 (onesMask (Nat.sub 96 shPen))

def scalarOddMCurFast (k s w idxBase U win : ℕ) : ℕ :=
  let dK := Nat.mul 2049 k
  let posMin := Nat.sub U 5
  let cMin := posToC s idxBase posMin
  let subW := sliceWinPos s w idxBase posMin U win
  let rec go : ℕ → ℕ → ℕ → ℕ × ℕ
    | 0, sXW, sW => (sXW, sW)
    | d + 1, sXW, sW =>
      let pos := Nat.sub U d
      let v :=
        if Nat.beq (Nat.land pos (Nat.sub s 1)) 0 then
          let rel := Nat.sub pos idxBase
          let c := if Nat.beq s 1 then rel else if Nat.beq s 2 then Nat.shiftRight rel 1 else Nat.shiftRight rel 2
          getLaneW w (Nat.sub c cMin) subW
        else 0
      go d (Nat.add sXW (Nat.mul pos v)) (Nat.add sW v)
  let res := go 6 0 0
  Nat.shiftRight (Nat.sub (Nat.shiftLeft res.1 16) (Nat.mul dK res.2)) 16

def sliceK8To96Fast (fctx : S2FastCtx) (U0 win8 : ℕ) : ℕ :=
  let base8 := 136052736
  let endU := Nat.add U0 65536
  if Nat.ble endU base8 then
    0
  else if Nat.ble base8 U0 then
    let startC := Nat.shiftRight (Nat.sub U0 base8) 2
    sliceS4_32To96 fctx.ctx.ms32to96_14 fctx.ctx.msUp4 startC win8
  else
    let offLanes := Nat.sub base8 U0
    let w0 := sliceS4_32To96 fctx.ctx.ms32to96_14 fctx.ctx.msUp4 0 win8
    Nat.land (Nat.shiftLeft w0 (Nat.mul 96 offLanes)) fctx.maskAll

def buildDeltaWinsFast (fctx : S2FastCtx) (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (b : ℕ) : S2BlkWins :=
  let r0 := Nat.mul 65536 b
  let U0 := Nat.add jMin r0
  let base := Nat.sub jMin 48
  let idx1 := Nat.add r0 48
  let c2 := Nat.add (Nat.shiftRight r0 1) 24
  let c4 := Nat.add (Nat.shiftRight r0 2) 12
  { U0 := U0, base := base
    W2 := sliceFine32To96 fctx.ctx.ms32to96_16 idx1 b1.w2
    W3 := sliceFine36To96 fctx.ctx.ms36to96_16 idx1 b1.w3
    W4 := sliceS2To96 fctx.ctx c2 b2.w4
    W5 := sliceS2To96 fctx.ctx c2 b2.w5
    W6 := sliceS4_36To96 fctx.ctx.ms36to96_14 fctx.ctx.msUp4 c4 b4.w6
    W7 := sliceS4_32To96 fctx.ctx.ms32to96_14 fctx.ctx.msUp4 c4 b4.w7
    W8 := sliceK8To96Fast fctx U0 b4.w8 }

end FusionFast
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFastEq
open T784G4.Const
open T784G4.Stage2.FusionBridge
theorem nmul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl

theorem mul_add_lt_mul_of_lt {w i count p : ℕ} (hi : i < count) (hp : p < w) :
    Nat.mul w i + p < Nat.mul w count := by
  simp only [nmul_eq]
  have h1 : w * i + p < w * (i + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have h2 : w * (i + 1) ≤ w * count := Nat.mul_le_mul_left w hi
  omega

theorem fastAddP_eq (shPen : ℕ) :
    fastAddP mkS2FastCtx shPen = rep2T 96 16 (Nat.sub (Nat.shiftLeft 1 shPen) 1) := by
  unfold fastAddP
  split_ifs with h8 h12 h13 h14 h16 h17 h38
  · rw [Nat.eq_of_beq_eq_true h8]; rfl
  · rw [Nat.eq_of_beq_eq_true h12]; rfl
  · rw [Nat.eq_of_beq_eq_true h13]; rfl
  · rw [Nat.eq_of_beq_eq_true h14]; rfl
  · rw [Nat.eq_of_beq_eq_true h16]; rfl
  · rw [Nat.eq_of_beq_eq_true h17]; rfl
  · rw [Nat.eq_of_beq_eq_true h38]; rfl
  · rfl

theorem fastMaskHiP_eq (shPen : ℕ) :
    fastMaskHiP mkS2FastCtx shPen = rep2T 96 16 (Nat.sub (Nat.shiftLeft 1 (Nat.sub 96 shPen)) 1) := by
  unfold fastMaskHiP
  split_ifs with h8 h12 h13 h14 h16 h17 h36 h38
  · rw [Nat.eq_of_beq_eq_true h8]; rfl
  · rw [Nat.eq_of_beq_eq_true h12]; rfl
  · rw [Nat.eq_of_beq_eq_true h13]; rfl
  · rw [Nat.eq_of_beq_eq_true h14]; rfl
  · rw [Nat.eq_of_beq_eq_true h16]; rfl
  · rw [Nat.eq_of_beq_eq_true h17]; rfl
  · rw [Nat.eq_of_beq_eq_true h36]; rfl
  · rw [Nat.eq_of_beq_eq_true h38]; rfl
  · rfl

theorem sliceK8To96Fast_eq (U0 win8 : ℕ) :
    sliceK8To96Fast mkS2FastCtx U0 win8 = sliceK8To96 mkS2FusionCtx U0 win8 := rfl

theorem blk_idx_bounds (b : ℕ) :
    5 ≤ Nat.add (Nat.mul 65536 b) 48 ∧
    2 ≤ Nat.add (Nat.shiftRight (Nat.mul 65536 b) 1) 24 ∧
    48 ≤ Nat.add jMin (Nat.mul 65536 b) ∧
    Nat.add (Nat.sub jMin 48) 5 ≤ Nat.sub (Nat.add jMin (Nat.mul 65536 b)) 1 ∧
    5 ≤ Nat.add (Nat.add jMin (Nat.mul 65536 b)) 65536 := by
  have hj : jMin = 126757856 := rfl
  simp only [hj, nadd_eq, nsub_eq, nmul_eq]
  omega

end FusionFastEq
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem pqWordWH_eq (w rows X : ℕ) :
    pqWordWH w (mkCertMask w rows) X = pqWordW w (Nat.mul rows R) X := rfl

theorem pqWordWH_60_135 (X : ℕ) :
    pqWordWH 60 (mkCertMask 60 135) X = pqWordW 60 L4h X := by
  rw [pqWordWH_eq]; rfl

theorem pqWordWH_48_316 (X : ℕ) :
    pqWordWH 48 (mkCertMask 48 316) X = pqWordW 48 L2h X := by
  rw [pqWordWH_eq]; rfl

theorem pqWordWH_36_400 (X : ℕ) :
    pqWordWH 36 (mkCertMask 36 400) X = pqWordW 36 L1h X := by
  rw [pqWordWH_eq]; rfl

end BandFastA
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def bPack (w d : ℕ) (f : ℕ → ℕ) (g : ℕ) : ℕ :=
  HatBase.word (2 ^ w) (2 ^ d) (fun i => f (g * 2 ^ d + i))

theorem bPack_succ (w d : ℕ) (f : ℕ → ℕ) (g : ℕ) :
    bPack w (d + 1) f g =
      bPack w d f (2 * g) + 2 ^ (w * 2 ^ d) * bPack w d f (2 * g + 1) := by
  unfold bPack
  rw [pow_succ', two_mul, HatBase.word_split, ← pow_mul]
  exact congrArg₂ Nat.add
    (HatBase.word_congr _ _ (fun i _ => congrArg f (by ring)))
    (congrArg (2 ^ (w * 2 ^ d) * ·) (HatBase.word_congr _ _ (fun i _ => congrArg f (by ring))))

theorem bPack_lt (w d logG : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ (logG + d), f i < 2 ^ w) :
    ∀ q < 2 ^ logG, bPack w d f q < 2 ^ (w * 2 ^ d) := by
  intro q hq
  apply HatBase.word_lt
  intro i hi
  have hq1 : q + 1 ≤ 2 ^ logG := hq
  have hbound : q * 2 ^ d + i < 2 ^ (logG + d) := by
    calc q * 2 ^ d + i < q * 2 ^ d + 2 ^ d := Nat.add_lt_add_left hi _
      _ = (q + 1) * 2 ^ d := by ring
      _ ≤ 2 ^ logG * 2 ^ d := Nat.mul_le_mul_right _ hq1
      _ = 2 ^ (logG + d) := (pow_add 2 logG d).symm
  exact hf _ hbound

end BandFastA2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA3
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def hat4Direct48 (mask12 mask24 prev1 prev2 X12 : ℕ) : ℕ :=
  let y24 := hat2Direct24 mask12 prev1 X12
  let prev := Nat.land (Nat.add (Nat.shiftLeft y24 24) prev2) mask24
  let even := Nat.land y24 mask24
  let odd := Nat.land (Nat.shiftRight y24 24) mask24
  Nat.add (Nat.add prev (Nat.shiftLeft even 1)) odd

end BandFastA3
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA4
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def c4h1_sub60 (m12 m24 : ℕ) (ms60 : List ℕ) (maskBlk c0 c1 c2 startFine idx : ℕ) : ℕ :=
  let finePos := Nat.add startFine (Nat.mul idx 1048576)
  let prev1 := if Nat.beq finePos 0 then 0 else sliceFine12Param maskBlk c0 c1 c2 (Nat.sub finePos 1) 1
  let prev2 :=
    if Nat.beq finePos 0 then 0
    else
      let f_m3 := sliceFine12Param maskBlk c0 c1 c2 (Nat.sub finePos 3) 1
      let f_m2 := sliceFine12Param maskBlk c0 c1 c2 (Nat.sub finePos 2) 1
      Nat.add (Nat.add f_m3 (Nat.shiftLeft f_m2 1)) prev1
  let raw12 := sliceFine12Param maskBlk c0 c1 c2 finePos 1048576
  let z48 := hat4Direct48 m12 m24 prev1 prev2 raw12
  expand48to60 18 ms60 z48

def c2h1_1_comp : ℕ :=
  let m12 := HatBase.rep2T 24 19 (onesMask 12)
  let ms48 := mkLorMasks 48 24 19 0
  let maskBlk := onesMask (Nat.mul 12 1048576)
  let mask48 := onesMask (Nat.mul 48 L2h)
  c2h1_chunk48Fast m12 ms48 maskBlk mask48
    T784G4.Stage1.baseData.h1_0 T784G4.Stage1.baseData.h1_1 T784G4.Stage1.baseData.h1_2 1

def c2h1_2_comp : ℕ :=
  let m12 := HatBase.rep2T 24 19 (onesMask 12)
  let ms48 := mkLorMasks 48 24 19 0
  let maskBlk := onesMask (Nat.mul 12 1048576)
  let mask48 := onesMask (Nat.mul 48 L2h)
  c2h1_chunk48Fast m12 ms48 maskBlk mask48
    T784G4.Stage1.baseData.h1_0 T784G4.Stage1.baseData.h1_1 T784G4.Stage1.baseData.h1_2 2

end BandFastA4
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA5
open Finset T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem land_onesMask_lt_a5 (x n : ℕ) : Nat.land x (onesMask n) < 2 ^ n := by
  change x &&& onesMask n < 2 ^ n
  rw [onesMask_eq, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos n)

theorem pow_succ_mod_add (b n : ℕ) : ∃ q : ℕ, (b + 1) ^ n = 1 + b * q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨1 + (b + 1) * q, by rw [pow_succ, hq]; ring⟩

theorem word_eq_total_add_mul (b n : ℕ) (f : ℕ → ℕ) :
    ∃ z : ℕ, MulCert.word (b + 1) n f = (∑ i ∈ range n, f i) + b * z := by
  induction n with
  | zero => exact ⟨0, by simp [MulCert.word]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨q, hq⟩ := pow_succ_mod_add b n
    refine ⟨z + f n * q, ?_⟩
    rw [MulCert.word, Finset.sum_range_succ, Finset.sum_range_succ]
    change MulCert.word (b + 1) n f + f n * (b + 1) ^ n = _
    rw [hz, hq]; ring

theorem land_rep_2w_a5 (w L A : ℕ) (h : ℕ → ℕ) (hw : 0 < w)
    (hh : ∀ c < L, h c < 2 ^ w)
    (hbit : ∀ c < L, ∀ r < w, A.testBit (2 * w * c + r) = (h c).testBit r) :
    Nat.land A (MulCert.rep (2 * w) L (2 ^ w - 1)) = MulCert.word (2 ^ (2 * w)) L h := by
  have hw2 : 0 < 2 * w := Nat.mul_pos two_pos hw
  have hwle : w ≤ 2 * w := Nat.le_mul_of_pos_left w two_pos
  have hh2 : ∀ c < L, h c < 2 ^ (2 * w) := fun c hc =>
    (hh c hc).trans_le (Nat.pow_le_pow_right (by norm_num) hwle)
  have hm1 : 2 ^ w - 1 < 2 ^ (2 * w) :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos w) Nat.zero_lt_one)
      (Nat.pow_le_pow_right (by norm_num) hwle)
  apply Nat.eq_of_testBit_eq
  intro p
  change (A &&& MulCert.rep (2 * w) L (2 ^ w - 1)).testBit p = _
  rw [Nat.testBit_and]
  by_cases hp : p < 2 * w * L
  · let c := p / (2 * w)
    let r := p % (2 * w)
    have hc : c < L := Nat.div_lt_of_lt_mul (mul_comm (2 * w) L ▸ hp)
    have hr : r < 2 * w := Nat.mod_lt p hw2
    have hp_eq : p = 2 * w * c + r := (Nat.div_add_mod p (2 * w)).symm
    rw [hp_eq, MulCert.rep_bit (2 * w) L _ c r hw2 hm1 hc hr,
      MulCert.bit_word hh2 hc hr, Nat.testBit_two_pow_sub_one]
    by_cases hrw : r < w
    · rw [decide_eq_true hrw, Bool.and_true]; exact hbit c hc r hrw
    · rw [decide_eq_false hrw, Bool.and_false]
      exact (Nat.testBit_lt_two_pow ((hh c hc).trans_le
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hrw)))).symm
  · have hbig : 2 ^ (2 * w * L) ≤ 2 ^ p :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hp)
    have hm_lt : MulCert.rep (2 * w) L (2 ^ w - 1) < 2 ^ (2 * w * L) := by
      rw [MulCert.rep_eq (2 * w) L _ hw2]
      exact MulCert.word_lt (2 * w) L _ (fun _ _ => hm1)
    rw [Nat.testBit_lt_two_pow (hm_lt.trans_le hbig), Bool.and_false,
      Nat.testBit_lt_two_pow ((MulCert.word_lt (2 * w) L _ hh2).trans_le hbig)]

theorem lor_shiftLeft_eq_add_a5 {a b k : ℕ} (ha : a < 2 ^ k) :
    Nat.lor a (Nat.shiftLeft b k) = a + 2 ^ k * b := by
  change a ||| (b <<< k) = a + 2 ^ k * b
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hp : p < k
  · have hmod : (a + 2 ^ k * b) % 2 ^ k = a := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    have e := congrArg (fun z : ℕ => z.testBit p) hmod
    rw [Nat.testBit_mod_two_pow, decide_eq_true hp, Bool.true_and] at e
    rw [decide_eq_false (Nat.not_le.mpr hp), Bool.false_and, Bool.or_false, e]
  · have hge : k ≤ p := Nat.le_of_not_lt hp
    have ha0 : a.testBit p = false :=
      Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by norm_num) hge))
    have hdiv : (a + 2 ^ k * b) / 2 ^ k = b := by
      rw [add_comm, Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, add_zero]
    have hpe : p = (p - k) + k := (Nat.sub_add_cancel hge).symm
    rw [ha0, decide_eq_true hge, Bool.true_and, Bool.false_or]
    conv_rhs => rw [hpe, ← Nat.testBit_div_two_pow, hdiv]

theorem rot_lt_sub_one (B lo hi : ℕ) (hB : 0 < B)
    (hlo : lo < B) (hhi : hi < B) (hS : lo + B * hi < B * B - 1) :
    hi + B * lo < B * B - 1 := by
  have hBB : B * (B - 1) + B = B * B := by
    calc B * (B - 1) + B = B * ((B - 1) + 1) := by ring
      _ = B * B := by rw [Nat.sub_add_cancel hB]
  have hle : hi + B * lo ≤ B * B - 1 := by
    have hmul : B * (lo + 1) ≤ B * B := Nat.mul_le_mul_left B hlo
    have hlt : hi + B * lo < B * B := by
      calc hi + B * lo < B + B * lo := Nat.add_lt_add_right hhi _
        _ = B * (lo + 1) := by ring
        _ ≤ B * B := hmul
    omega
  by_contra hge
  have hB1 : 1 ≤ B * B := Nat.mul_pos hB hB
  have h1 : hi + B * lo + 1 = B * B := by omega
  have hlo1 : lo = B - 1 := by
    by_contra hne
    have hmul : B * (lo + 1) ≤ B * (B - 1) := Nat.mul_le_mul_left B (by omega)
    have hlt : hi + B * lo < B * (lo + 1) := by
      calc hi + B * lo < B + B * lo := Nat.add_lt_add_right hhi _
        _ = B * (lo + 1) := by ring
    omega
  have hhi1 : hi = B - 1 := by rw [hlo1] at h1; omega
  rw [hlo1, hhi1] at hS; omega

end BandFastA5
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA6
open Finset T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem add_testBit_xor_iff (A B k : ℕ) :
    (A + B).testBit k = (A.testBit k ^^ B.testBit k) ↔ A % 2 ^ k + B % 2 ^ k < 2 ^ k := by
  set p := 2 ^ k
  have hp : 0 < p := Nat.two_pow_pos k
  set c := (A % p + B % p) / p
  have hA : A = A % p + p * (A / p) := by rw [add_comm]; exact (Nat.div_add_mod A p).symm
  have hB : B = B % p + p * (B / p) := by rw [add_comm]; exact (Nat.div_add_mod B p).symm
  have hdiv : (A + B) / p = c + (A / p + B / p) := by
    have hsum : A + B = (A % p + B % p) + p * (A / p + B / p) := by
      (conv_lhs => rw [hA, hB])
      ring
    rw [hsum, Nat.add_mul_div_left _ _ hp]
  have hc_lt : c < 2 := by
    have h1 : A % p < p := Nat.mod_lt A hp
    have h2 : B % p < p := Nat.mod_lt B hp
    exact Nat.div_lt_of_lt_mul (show A % p + B % p < p * 2 by omega)
  have hc0 : c = 0 ↔ A % p + B % p < p := Nat.div_eq_zero_iff_lt hp
  have htb : ∀ x : ℕ, x.testBit k = decide (x / p % 2 = 1) := by
    intro x; rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [htb (A + B), htb A, htb B, hdiv, ← hc0]
  have ha : A / p % 2 = 0 ∨ A / p % 2 = 1 := Nat.mod_two_eq_zero_or_one (A / p)
  have hb : B / p % 2 = 0 ∨ B / p % 2 = 1 := Nat.mod_two_eq_zero_or_one (B / p)
  have hc : c = 0 ∨ c = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hc_lt)
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    simp [hc, Nat.add_mod, ha, hb]

end BandFastA6
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA7
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def packRange (blkSrcBits blkDstBits : ℕ) (f : ℕ → Bool × ℕ) : ℕ → ℕ → Bool × ℕ
  | 0, _ => (true, 0)
  | n + 1, x =>
    let cur := f x
    let rest := packRange blkSrcBits blkDstBits f n (Nat.shiftRight x blkSrcBits)
    (cur.1 && rest.1, Nat.lor cur.2 (Nat.shiftLeft rest.2 blkDstBits))

theorem packRange_zero (blkSrcBits blkDstBits : ℕ) (f : ℕ → Bool × ℕ) (x : ℕ) :
    packRange blkSrcBits blkDstBits f 0 x = (true, 0) := rfl

theorem packRange_succ (blkSrcBits blkDstBits : ℕ) (f : ℕ → Bool × ℕ) (n x : ℕ) :
    packRange blkSrcBits blkDstBits f (n + 1) x =
      ((f x).1 && (packRange blkSrcBits blkDstBits f n (Nat.shiftRight x blkSrcBits)).1,
       Nat.lor (f x).2 (Nat.shiftLeft (packRange blkSrcBits blkDstBits f n (Nat.shiftRight x blkSrcBits)).2 blkDstBits)) := rfl

theorem slice2ChunksW_lt (w chunkLanes startLane nLanes cA cB : ℕ) :
    slice2ChunksW w chunkLanes startLane nLanes cA cB < 2 ^ (Nat.mul w nLanes) := by
  unfold slice2ChunksW; dsimp only
  split_ifs with h
  · exact land_onesMask_lt_a5 _ _
  · have hlo : chunkLanes - startLane ≤ nLanes := by
      have hgt : chunkLanes < startLane + nLanes :=
        Nat.lt_of_not_le (fun hle => h (Nat.ble_eq_true_of_le hle))
      omega
    have ha := land_onesMask_lt_a5 (Nat.shiftRight cA (Nat.mul w startLane)) (Nat.mul w (Nat.sub chunkLanes startLane))
    have hb := land_onesMask_lt_a5 cB (Nat.mul w (Nat.sub nLanes (Nat.sub chunkLanes startLane)))
    change _ ||| (_ <<< _) < 2 ^ (w * nLanes)
    have h1 : Nat.land (Nat.shiftRight cA (Nat.mul w startLane))
        (onesMask (Nat.mul w (Nat.sub chunkLanes startLane))) < 2 ^ (w * nLanes) :=
      ha.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left w hlo))
    have hsum : Nat.mul w (Nat.sub nLanes (Nat.sub chunkLanes startLane)) +
        w * (chunkLanes - startLane) = w * nLanes := by
      change w * (nLanes - (chunkLanes - startLane)) + w * (chunkLanes - startLane) = w * nLanes
      rw [← Nat.mul_add, Nat.sub_add_cancel hlo]
    have h2 : Nat.land cB (onesMask (Nat.mul w (Nat.sub nLanes (Nat.sub chunkLanes startLane)))) <<<
        (w * (chunkLanes - startLane)) < 2 ^ (w * nLanes) := by
      rw [Nat.shiftLeft_eq]
      have hm := Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos (w * (chunkLanes - startLane)))
      rwa [← pow_add, hsum] at hm
    exact Nat.or_lt_two_pow h1 h2

theorem getLaneW_land_onesMask (w c n win : ℕ) (hc : c < n) :
    getLaneW w c (Nat.land win (onesMask (Nat.mul w n))) = getLaneW w c win := by
  unfold getLaneW
  apply Nat.eq_of_testBit_eq
  intro p
  change (((win &&& onesMask (w * n)) >>> (w * c)) &&& onesMask w).testBit p =
    ((win >>> (w * c)) &&& onesMask w).testBit p
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    Nat.testBit_and, onesMask_eq, onesMask_eq, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases hp : p < w
  · have hlt : w * c + p < w * n := by
      calc w * c + p < w * c + w := Nat.add_lt_add_left hp _
        _ = w * (c + 1) := by ring
        _ ≤ w * n := Nat.mul_le_mul_left w hc
    rw [decide_eq_true hp, decide_eq_true hlt, Bool.and_true]
  · rw [decide_eq_false hp, Bool.and_false, Bool.and_false]

theorem baseRamp48_go_land49_eq (s w : ℕ) (isEven : Bool) (win dK baseU : ℕ) :
    ∀ (i acc : ℕ),
      baseRamp48.go s w isEven (Nat.land win (onesMask (Nat.mul w 49))) dK baseU i acc =
        baseRamp48.go s w isEven win dK baseU i acc
  | 0, acc => rfl
  | i + 1, acc => by
    unfold baseRamp48.go
    have hu49 : Nat.sub 48 i < 49 := Nat.lt_succ_of_le (Nat.sub_le 48 i)
    have hc49 : (if Nat.beq s 1 then Nat.sub 48 i
        else if Nat.beq s 2 then Nat.shiftRight (Nat.sub 48 i) 1
        else Nat.shiftRight (Nat.sub 48 i) 2) < 49 := by
      split_ifs
      · exact hu49
      · change (48 - i) >>> 1 < 49; rw [Nat.shiftRight_eq_div_pow]; omega
      · change (48 - i) >>> 2 < 49; rw [Nat.shiftRight_eq_div_pow]; omega
    dsimp only
    rw [getLaneW_land_onesMask w _ 49 win hc49]
    exact baseRamp48_go_land49_eq s w isEven win dK baseU i _

end BandFastA7
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastD
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand1_b2Fast (cm400 : S2CertMask) (pc : S2B1P2Core) (h2 : S2B1H2) (pre2 w2 : ℕ) : ℕ :=
  let p2_4 := pqWordWH 36 cm400 h2.h4
  let p2_5 := pqWordWH 36 cm400 h2.h5
  let p2_6 := pqWordWH 36 cm400 h2.h6
  let p2_7 := pqWordW 36 pre2 (Nat.land h2.h7 (onesMask (Nat.mul 36 pre2)))
  Nat.add
    (Nat.add (pqBaseTerm 2 420 1 8 (Nat.mul 2 off) pc.p0.1 pc.p0.2 true)
      (Nat.add (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) L1h) pc.p1.1 pc.p1.2 true)
        (Nat.add (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) (Nat.mul 2 L1h)) pc.p2.1 pc.p2.2 true)
          (Nat.add (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) (Nat.mul 3 L1h)) pc.p3.1 pc.p3.2 true)
            (Nat.add (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) (Nat.mul 4 L1h)) p2_4.1 p2_4.2 true)
              (Nat.add (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) (Nat.mul 5 L1h)) p2_5.1 p2_5.2 true)
                (Nat.add (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) (Nat.mul 6 L1h)) p2_6.1 p2_6.2 true)
                  (pqBaseTerm 2 420 1 8 (Nat.add (Nat.mul 2 off) (Nat.mul 7 L1h)) p2_7.1 p2_7.2 true))))))))
    (baseRamp48 2 420 1 32 0 8 true (Nat.land w2 (onesMask (Nat.mul 32 49))))

end BandFastD
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section ExecMat
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
set_option maxHeartbeats 0 in
def c2h1_1_pack : { x : ℕ // x = gatedVal True.intro c2h1_1_comp } :=
  by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; reduce
    try exact rfl

set_option maxHeartbeats 0 in
def c2h1_2_pack : { x : ℕ // x = gatedVal True.intro c2h1_2_comp } :=
  by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; reduce
    try exact rfl

end ExecMat
end T784G4.Stage2

end
