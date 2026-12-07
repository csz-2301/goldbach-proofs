import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M20Stage2B01C01
import Conjectures.Cuts.Task784adf3ee775545957178eba.M22Stage2B01C03
import Conjectures.Cuts.Task784adf3ee775545957178eba.M23Stage2B01C04
import Conjectures.Cuts.Task784adf3ee775545957178eba.M24Stage2B01C05
import Conjectures.Cuts.Task784adf3ee775545957178eba.M25Stage2B01C06

noncomputable section

namespace T784G4.Stage2
section MulCertExt
open Finset T784G4.Const
open T784G4.Stage2.MulCert
theorem expandChunked_sound (S w d nBlks : ℕ) (hw : 0 < w) (hS : w ≤ S)
    (f : ℕ → ℕ) (hf : ∀ i < nBlks * 2 ^ d, f i < 2 ^ w) :
    expandChunked S w d nBlks (mkMasks S w d 0)
      (MulCert.word (2 ^ w) (nBlks * 2 ^ d) f) =
    MulCert.word (2 ^ S) (nBlks * 2 ^ d) f := by
  unfold expandChunked
  dsimp only
  have h1 : Nat.shiftLeft 1 d = 2 ^ d := Nat.one_shiftLeft d
  have h2 : Nat.mul w (2 ^ d) = w * 2 ^ d := rfl
  have h3 : Nat.mul S (2 ^ d) = S * 2 ^ d := rfl
  have h4 : onesMask (w * 2 ^ d) = (1 <<< (w * 2 ^ d)) - 1 := rfl
  rw [h1, h2, h3, h4]
  have h0 := expandChunkedAux_eq S w d hw hS nBlks 0 f 0 (by simp) hf
  simpa using h0

theorem expandChunked_padded_sound (S w d nBlks N : ℕ) (hw : 0 < w) (hS : w ≤ S)
    (hN : N ≤ nBlks * 2 ^ d)
    (f : ℕ → ℕ) (hf : ∀ i < N, f i < 2 ^ w) :
    expandChunked S w d nBlks (mkMasks S w d 0) (MulCert.word (2 ^ w) N f) =
    MulCert.word (2 ^ S) N f := by
  let g : ℕ → ℕ := fun i => if i < N then f i else 0
  have hg : ∀ i < nBlks * 2 ^ d, g i < 2 ^ w := by
    intro i _
    dsimp [g]
    split_ifs with hi
    · exact hf i hi
    · exact Nat.two_pow_pos w
  have hw1 : MulCert.word (2 ^ w) N f = MulCert.word (2 ^ w) (nBlks * 2 ^ d) g := by
    rw [word_pad (2 ^ w) N (nBlks * 2 ^ d) f hN]
  have hw2 : MulCert.word (2 ^ S) N f = MulCert.word (2 ^ S) (nBlks * 2 ^ d) g := by
    rw [word_pad (2 ^ S) N (nBlks * 2 ^ d) f hN]
  rw [hw1, hw2]
  exact expandChunked_sound S w d nBlks hw hS g hg

end MulCertExt
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundA
open Finset T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
theorem finalizeDeltaBlk_lane_active (b oddRaw evenRaw : ℕ)
    (hok : (finalizeDeltaBlk mkS2FusionCtx b oddRaw evenRaw).1 = true) :
    ∀ u < streamBlk, streamBlk * b + u < nGrid →
      lane deltaBits u (finalizeDeltaBlk mkS2FusionCtx b oddRaw evenRaw).2 =
        2 ^ 59 + lane 96 u oddRaw - lane 96 u evenRaw ∧
      lane 96 u evenRaw ≤ 2 ^ 59 + lane 96 u oddRaw ∧
      2 ^ 59 + lane 96 u oddRaw - lane 96 u evenRaw < 2 ^ 60 := by
  obtain ⟨hbias, hguard, hhi36, hhi2, hms⟩ := mkS2FusionCtx_masks
  unfold finalizeDeltaBlk at hok ⊢
  dsimp only at hok ⊢
  set odd96 := if Nat.ble (Nat.add (Nat.mul 65536 b) 65536) nGrid then oddRaw
    else Nat.land oddRaw (onesMask (Nat.mul 96 (Nat.sub nGrid (Nat.mul 65536 b))))
  set even96 := if Nat.ble (Nat.add (Nat.mul 65536 b) 65536) nGrid then evenRaw
    else Nat.land evenRaw (onesMask (Nat.mul 96 (Nat.sub nGrid (Nat.mul 65536 b))))
  have hself := swarCheckBiased60_self_sound mkS2FusionCtx.bias59 mkS2FusionCtx.guard95
    mkS2FusionCtx.maskHi36 mkS2FusionCtx.maskHi2 odd96 even96 hbias hguard hhi36 hhi2 hok
  intro u hu hgrid
  have hlt_lane : ∀ (X : ℕ), lane 96 u (if Nat.ble (Nat.add (Nat.mul 65536 b) 65536) nGrid then X
      else Nat.land X (onesMask (Nat.mul 96 (Nat.sub nGrid (Nat.mul 65536 b))))) = lane 96 u X := by
    intro X; split_ifs with hble
    · rfl
    · have hkeep : u < Nat.sub nGrid (Nat.mul 65536 b) := by
        have hsb : streamBlk = 65536 := rfl
        rw [hsb] at hgrid
        change u < nGrid - 65536 * b; omega
      rw [land_mask96_lane, ite_eq_left hkeep]
  have ho : lane 96 u odd96 = lane 96 u oddRaw := hlt_lane oddRaw
  have he : lane 96 u even96 = lane 96 u evenRaw := hlt_lane evenRaw
  have hbd := hself.1 u hu
  rw [ho, he] at hbd
  refine ⟨?_, hbd.1, hbd.2⟩
  rw [hms, hself.2]
  change lane 60 u (word (2 ^ 60) 65536 (fun v => 2 ^ 59 + lane 96 v odd96 - lane 96 v even96)) = _
  rw [lane_word 60 65536 _ (fun v hv => (hself.1 v hv).2) hu, ho, he]

end FusionSoundA
end T784G4.Stage2
namespace T784G4.Stage2
section BandSoundA
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word
theorem c4h1_haux_sound (ms60 : List ℕ) (evenM1 : ℕ) (hatMs1 : List ℕ) (evenM2 : ℕ) (hatMs2 : List ℕ)
    (hhat4_lt : ∀ c, T784G4.Stage2.HatCoarsen.hat4Fn T784G4.Stage1.splitMap.h1 c < 2 ^ 60)
    (hstep : ∀ posC : ℕ,
      let prev1 := if Nat.beq (4 * posC) 0 then 0 else sliceFine12 (Nat.sub (4 * posC) 1) 1
      let prev2 := if Nat.beq (4 * posC) 0 then 0 else
        Nat.add (Nat.add (sliceFine12 (Nat.sub (4 * posC) 3) 1)
          (Nat.shiftLeft (sliceFine12 (Nat.sub (4 * posC) 2) 1) 1)) prev1
      T784G4.Stage2.HatCoarsen.hat4Word 60 18 evenM1 hatMs1 evenM2 hatMs2 prev1 prev2
        (T784G4.Stage2.HatCoarsen.expand12to60 20 ms60 (sliceFine12 (4 * posC) 1048576)) =
      word (2 ^ 60) 262144 (fun c => T784G4.Stage2.HatCoarsen.hat4Fn T784G4.Stage1.splitMap.h1 (posC + c))) :
    ∀ (rem offC acc k : ℕ),
      acc = word (2 ^ 60) (k * 262144) (fun c => T784G4.Stage2.HatCoarsen.hat4Fn T784G4.Stage1.splitMap.h1 (offC + c)) →
      hat4Chunked20Aux ms60 evenM1 hatMs1 evenM2 hatMs2
        rem (4 * (offC + k * 262144)) (60 * (k * 262144)) acc =
      word (2 ^ 60) ((k + rem) * 262144) (fun c => T784G4.Stage2.HatCoarsen.hat4Fn T784G4.Stage1.splitMap.h1 (offC + c)) := by
  intro rem
  induction rem with
  | zero => intro offC acc k hacc; unfold hat4Chunked20Aux; rw [Nat.add_zero]; exact hacc
  | succ r ih =>
    intro offC acc k hacc
    unfold hat4Chunked20Aux
    dsimp only
    set posC := offC + k * 262144
    have hblk := hstep posC
    dsimp only at hblk
    have hcat : Nat.lor acc (Nat.shiftLeft (word (2 ^ 60) 262144 (fun c => T784G4.Stage2.HatCoarsen.hat4Fn T784G4.Stage1.splitMap.h1 (posC + c)))
          (60 * (k * 262144))) =
        word (2 ^ 60) ((k + 1) * 262144) (fun c => T784G4.Stage2.HatCoarsen.hat4Fn T784G4.Stage1.splitMap.h1 (offC + c)) := by
      rw [hacc, show 60 * (k * 262144) = Nat.mul 60 (k * 262144) from rfl,
        lor_shift_word_concat 60 (k * 262144) 262144 _ _ (fun c _ => hhat4_lt _)]
      rw [show k * 262144 + 262144 = (k + 1) * 262144 by ring]
      apply word_congr; intro c _
      split_ifs with h
      · rfl
      · exact congrArg (T784G4.Stage2.HatCoarsen.hat4Fn T784G4.Stage1.splitMap.h1) (by dsimp [posC]; omega)
    rw [hblk, show Nat.add (4 * posC) 1048576 = 4 * (offC + (k + 1) * 262144) by change 4 * (offC + k * 262144) + 1048576 = _; ring,
      show Nat.add (60 * (k * 262144)) 15728640 = 60 * ((k + 1) * 262144) by change 60 * (k * 262144) + 15728640 = _; ring]
    have hres := ih offC _ (k + 1) hcat
    rw [show k + (r + 1) = k + 1 + r by omega]
    exact hres

end BandSoundA
end T784G4.Stage2
namespace T784G4.Stage2
section BandSoundB
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word
open scoped BigOperators Polynomial
theorem slice2ChunksW_sound (w chunkA chunkB startLane nLanes : ℕ)
    (hs : startLane ≤ chunkA) (hn : startLane + nLanes ≤ chunkA + chunkB)
    (fa fb : ℕ → ℕ)
    (hfa : ∀ i < chunkA, fa i < 2 ^ w) (hfb : ∀ i < chunkB, fb i < 2 ^ w)
    (cA cB : ℕ) (hA : cA = word (2 ^ w) chunkA fa) (hB : cB = word (2 ^ w) chunkB fb) :
    slice2ChunksW w chunkA startLane nLanes cA cB =
      word (2 ^ w) nLanes (fun i =>
        if startLane + i < chunkA then fa (startLane + i) else fb (startLane + i - chunkA)) := by
  unfold slice2ChunksW
  dsimp only
  by_cases hfit : startLane + nLanes ≤ chunkA
  · have hble : Nat.ble (Nat.add startLane nLanes) chunkA = true := by
      simpa [Nat.ble_eq] using hfit
    simp only [hble, ↓reduceIte]
    have hsp : word (2 ^ w) chunkA fa = word (2 ^ w) (startLane + (chunkA - startLane)) fa :=
      congrArg (fun m => word (2 ^ w) m fa) (by omega)
    rw [hA, hsp, shiftRight_word_drop w startLane (chunkA - startLane) fa (fun i hi => hfa i (by omega)),
      land_word_trunc w (chunkA - startLane) nLanes (by omega) _ (fun i hi => hfa _ (by omega))]
    apply word_congr; intro i hi; simp [show startLane + i < chunkA by omega]
  · have hble : Nat.ble (Nat.add startLane nLanes) chunkA = false :=
      Bool.eq_false_iff.mpr fun h => hfit (by simpa [Nat.ble_eq] using h)
    simp only [hble, Bool.false_eq_true, ↓reduceIte]
    set loN := chunkA - startLane
    set hiN := nLanes - loN
    have hsp : word (2 ^ w) chunkA fa = word (2 ^ w) (startLane + loN) fa :=
      congrArg (fun m => word (2 ^ w) m fa) (by omega)
    have hlo : Nat.land (Nat.shiftRight cA (Nat.mul w startLane)) (onesMask (Nat.mul w loN)) =
        word (2 ^ w) loN (fun i => fa (startLane + i)) := by
      rw [hA, hsp, shiftRight_word_drop w startLane loN fa (fun i hi => hfa i (by omega)),
        land_word_trunc w loN loN (le_refl _) _ (fun i hi => hfa _ (by omega))]
    have hhi : Nat.land cB (onesMask (Nat.mul w hiN)) =
        word (2 ^ w) hiN fb := by
      rw [hB]; exact land_word_trunc w chunkB hiN (by omega) fb hfb
    have hloN : Nat.sub chunkA startLane = loN := rfl
    have hhiN : Nat.sub nLanes loN = hiN := rfl
    rw [hloN, hhiN, hlo, hhi, lor_shift_word_concat w loN hiN _ _ (fun i hi => hfa _ (by omega)),
      show loN + hiN = nLanes by omega]
    apply word_congr; intro i hi
    split_ifs with h1 h2
    · rfl
    · omega
    · omega
    · exact congrArg fb (by omega)

end BandSoundB
end T784G4.Stage2
namespace T784G4.Stage2
section Band4SoundA
open Finset Polynomial T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem poly1_coeff_eq (sm : SplitMap) (i : ℕ) : (poly1 sm).coeff i = sm.h1 i := by
  have hdef : poly1 sm = wpoly4 lenB sm.h1 := rfl
  rw [hdef, poly_sum_range_coeff]
  by_cases hi : i < lenB
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi, sm.h1_zero i (by omega)]

theorem poly2_coeff_eq (sm : SplitMap) (c : ℕ) : (poly2 sm).coeff c = hat2 sm.h1 c := by
  have hdef : poly2 sm = wpoly4 (lenB / 2 + 1) (hat2 sm.h1) := rfl
  rw [hdef, poly_sum_range_coeff]
  by_cases hlt : c < lenB / 2 + 1
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right hlt]
    have hlen : lenB = 6 * L1h := by decide
    have hdiv : lenB / 2 = 3 * L1h := by decide
    unfold hat2
    split_ifs with h0
    · omega
    · rw [sm.h1_zero (2 * c - 1) (by omega), sm.h1_zero (2 * c) (by omega), sm.h1_zero (2 * c + 1) (by omega)]

theorem poly4_coeff_eq (sm : SplitMap) (c : ℕ) : (poly4 sm).coeff c = hat4 sm.h1 c := by
  have hdef : poly4 sm = wpoly4 (lenB / 4 + 2) (hat4 sm.h1) := rfl
  rw [hdef, poly_sum_range_coeff]
  by_cases hlt : c < lenB / 4 + 2
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right hlt]
    have hlen : lenB = 6 * L1h := by decide
    have hdiv2 : lenB / 2 = 3 * L1h := by decide
    have hdiv4 : lenB / 4 = 3 * L1h / 2 := by decide
    have hhat2_z : ∀ u, u ≥ lenB / 2 + 1 → hat2 sm.h1 u = 0 := by
      intro u hu; unfold hat2; split_ifs with h0
      · omega
      · rw [sm.h1_zero (2 * u - 1) (by omega), sm.h1_zero (2 * u) (by omega), sm.h1_zero (2 * u + 1) (by omega)]
    change 0 = (if c = 0 then 0 else hat2 sm.h1 (2 * c - 1)) + 2 * hat2 sm.h1 (2 * c) + hat2 sm.h1 (2 * c + 1)
    split_ifs with h0
    · omega
    · rw [hhat2_z (2 * c - 1) (by omega), hhat2_z (2 * c) (by omega), hhat2_z (2 * c + 1) (by omega)]

end Band4SoundA
end T784G4.Stage2
namespace T784G4.Stage2
section Band2SoundA
open Finset Polynomial T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem b2_poly2_coeff_eq (sm : SplitMap) (c : ℕ) : (poly2 sm).coeff c = hat2 sm.h1 c := by
  have hdef : poly2 sm = b2_wpoly (lenB / 2 + 1) (hat2 sm.h1) := rfl
  rw [hdef, b2_wpoly_coeff]
  split_ifs with hc
  · rfl
  · have hlen : lenB = 6 * L1h := by decide
    have hdiv : lenB / 2 = 3 * L1h := by decide
    symm; unfold hat2
    split_ifs with h0
    · omega
    · rw [sm.h1_zero (2 * c - 1) (by omega), sm.h1_zero (2 * c) (by omega), sm.h1_zero (2 * c + 1) (by omega)]

end Band2SoundA
end T784G4.Stage2
namespace T784G4.Stage2
section Band2SoundB2
open Finset Polynomial T784G4 T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem b2_h5_sum_eq_aux (sm : SplitMap) (W5 L2 p5 : ℕ) (hL2 : 0 < L2) (hW5 : W5 = 2 * L2 + p5) :
    ∑ j ∈ range W5, (((5 * off + 2 * j : ℕ) : ℝ) - deltaK 5) * wK sm 5 j =
      (∑ j ∈ range (2 * L2), (((5 * off + 2 * j : ℕ) : ℝ) - deltaK 5) *
        ((conv (fun u => (poly2 sm ^ 4).coeff u) (fun u => (poly2 sm).coeff u) L2 L2 j : ℝ) / ((2 ^ 25 : ℕ) : ℝ))) +
      (∑ i ∈ range L2, ((((5 * off + 2 * L2) + 2 * i : ℕ) : ℝ) - deltaK 5) *
        (((conv (fun u => (poly2 sm ^ 4).coeff u) (fun u => (poly2 sm).coeff (L2 + u)) L2 L2 i +
           conv (fun u => (poly2 sm ^ 4).coeff (L2 + u)) (fun u => (poly2 sm).coeff u) L2 L2 i : ℕ) : ℝ) / ((2 ^ 25 : ℕ) : ℝ))) +
      (∑ i ∈ range p5, ((((5 * off + 4 * L2) + 2 * i : ℕ) : ℝ) - deltaK 5) * ((fk2 sm 5 (2 * L2 + i) : ℝ) / ((2 ^ 25 : ℕ) : ℝ))) := by
  have hp5 : poly2 sm ^ 5 = poly2 sm ^ 4 * poly2 sm := by ring
  have hwK : ∀ j, wK sm 5 j =
      ((((poly2 sm ^ 4 * poly2 sm).coeff j : ℕ) : ℝ) / ((2 ^ 25 : ℕ) : ℝ)) := by
    intro j; unfold wK fK fk2 shK
    simp only [show ¬ (5 ≤ 3) by norm_num, show 5 ≤ 5 by norm_num, ↓reduceIte, hp5]
  have hfk2 : ∀ i, fk2 sm 5 (2 * L2 + i) =
      (poly2 sm ^ 4 * poly2 sm).coeff (2 * L2 + i) := by
    intro i; unfold fk2; rw [hp5]
  have hL : ∑ j ∈ range W5, (((5 * off + 2 * j : ℕ) : ℝ) - deltaK 5) * wK sm 5 j =
      ∑ j ∈ range (2 * L2 + p5), (((5 * off + 2 * j : ℕ) : ℝ) - deltaK 5) *
        ((((poly2 sm ^ 4 * poly2 sm).coeff j : ℕ) : ℝ) / ((2 ^ 25 : ℕ) : ℝ)) := by
    rw [hW5]
    exact Finset.sum_congr rfl fun j _ => by rw [hwK j]
  have hR : ∑ i ∈ range p5, ((((5 * off + 4 * L2) + 2 * i : ℕ) : ℝ) - deltaK 5) *
        ((fk2 sm 5 (2 * L2 + i) : ℝ) / ((2 ^ 25 : ℕ) : ℝ)) =
      ∑ i ∈ range p5, ((((5 * off + 4 * L2) + 2 * i : ℕ) : ℝ) - deltaK 5) *
        ((((poly2 sm ^ 4 * poly2 sm).coeff (2 * L2 + i) : ℕ) : ℝ) / ((2 ^ 25 : ℕ) : ℝ)) :=
    Finset.sum_congr rfl fun i _ => by rw [hfk2 i]
  rw [hL, hR]
  exact b2_h5_sum_aux (poly2 sm ^ 4) (poly2 sm) L2 p5 hL2

theorem b2_h5_sum_eq (pre5 : ℕ) (hpre5_eq : winOff5 = 2 * L2h + pre5) :
    ∑ j ∈ range winOff5, (((5 * off + 2 * j : ℕ) : ℝ) - deltaK 5) * wK Stage1.splitMap 5 j =
      (∑ j ∈ range (2 * L2h), (((5 * off + 2 * j : ℕ) : ℝ) - deltaK 5) *
        ((conv (fun u => (poly2 Stage1.splitMap ^ 4).coeff u) (fun u => (poly2 Stage1.splitMap).coeff u) L2h L2h j : ℝ) / ((2 ^ 25 : ℕ) : ℝ))) +
      (∑ i ∈ range L2h, ((((5 * off + 2 * L2h) + 2 * i : ℕ) : ℝ) - deltaK 5) *
        (((conv (fun u => (poly2 Stage1.splitMap ^ 4).coeff u) (fun u => (poly2 Stage1.splitMap).coeff (L2h + u)) L2h L2h i +
           conv (fun u => (poly2 Stage1.splitMap ^ 4).coeff (L2h + u)) (fun u => (poly2 Stage1.splitMap).coeff u) L2h L2h i : ℕ) : ℝ) / ((2 ^ 25 : ℕ) : ℝ))) +
      (∑ i ∈ range pre5, ((((5 * off + 4 * L2h) + 2 * i : ℕ) : ℝ) - deltaK 5) * ((fk2 Stage1.splitMap 5 (2 * L2h + i) : ℝ) / ((2 ^ 25 : ℕ) : ℝ))) :=
  b2_h5_sum_eq_aux Stage1.splitMap winOff5 L2h pre5 (by decide) hpre5_eq

end Band2SoundB2
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K2ASec
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem b1_poly1_coeff_eq (sm : SplitMap) (i : ℕ) : (poly1 sm).coeff i = sm.h1 i := by
  have hdef : poly1 sm = b1_wpoly lenB sm.h1 := rfl
  rw [hdef, b1_wpoly_coeff]
  split_ifs with hi
  · rfl
  · exact (sm.h1_zero i (by omega)).symm

theorem b1_poly_mul_c1_symm (P : ℕ[X]) (L i : ℕ) (hL : 0 < L) (hi : i < L) :
    (P * P).coeff (L + i) =
      conv (fun u => P.coeff u) (fun u => P.coeff u) L L (L + i) +
      2 * conv (fun u => P.coeff u) (fun u => P.coeff (L + u)) L L i := by
  rw [b1_poly_mul_c1 P P L i hL hi, b1_conv_symm (fun u => P.coeff u) (fun u => P.coeff (L + u)) L i]
  ring

theorem b1_poly_mul_c2_symm (P : ℕ[X]) (L i : ℕ) (hL : 0 < L) (hi : i < L) :
    (P * P).coeff (2 * L + i) =
      (conv (fun u => P.coeff (L + u)) (fun u => P.coeff (L + u)) L L i +
       2 * conv (fun u => P.coeff u) (fun u => P.coeff (L + u)) L L (L + i)) +
      2 * conv (fun u => P.coeff u) (fun u => P.coeff (2 * L + u)) L L i := by
  rw [b1_poly_mul_c2 P P L i hL hi,
    b1_conv_symm (fun u => P.coeff u) (fun u => P.coeff (2 * L + u)) L i,
    b1_conv_symm (fun u => P.coeff u) (fun u => P.coeff (L + u)) L (L + i)]
  ring

theorem b1_poly_mul_c3_symm (P : ℕ[X]) (L i : ℕ) (hL : 0 < L) (hi : i < L) :
    (P * P).coeff (3 * L + i) =
      ((conv (fun u => P.coeff (L + u)) (fun u => P.coeff (L + u)) L L (L + i) +
        2 * conv (fun u => P.coeff u) (fun u => P.coeff (2 * L + u)) L L (L + i)) +
       2 * conv (fun u => P.coeff u) (fun u => P.coeff (3 * L + u)) L L i) +
      2 * conv (fun u => P.coeff (L + u)) (fun u => P.coeff (2 * L + u)) L L i := by
  have h := poly_mul_coeff_chunks P P L 3 i hL hi
  simp only [show (3 : ℕ) ≠ 0 by norm_num, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, zero_mul, one_mul, show 3 - 0 = 3 by rfl,
    show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, show 3 - 1 - 2 = 0 by rfl] at h
  rw [h, b1_conv_symm (fun u => P.coeff u) (fun u => P.coeff (3 * L + u)) L i,
    b1_conv_symm (fun u => P.coeff (L + u)) (fun u => P.coeff (2 * L + u)) L i,
    b1_conv_symm (fun u => P.coeff u) (fun u => P.coeff (2 * L + u)) L (L + i)]
  ring

theorem h1_36_lt (c i : ℕ) : (poly1 T784G4.Stage1.splitMap).coeff (c * L1h + i) < 2 ^ 36 := by
  rw [b1_poly1_coeff_eq]
  by_cases h : c * L1h + i < lenB
  · exact (T784G4.Stage1.splitMap.h1_lt _ h).trans (by rw [show W1 = 12 from rfl]; norm_num)
  · rw [T784G4.Stage1.splitMap.h1_zero _ (by omega)]; norm_num

theorem b1_poly_sqr_chunk_4 (P : ℕ[X]) (L i : ℕ) (hL : 0 < L) (hi : i < L) :
    (P ^ 2).coeff (4 * L + i) =
      ((((conv (fun u => P.coeff (2 * L + u)) (fun u => P.coeff (2 * L + u)) L L i +
          2 * conv (fun u => P.coeff u) (fun u => P.coeff (3 * L + u)) L L (L + i)) +
         2 * conv (fun u => P.coeff (L + u)) (fun u => P.coeff (2 * L + u)) L L (L + i)) +
        2 * conv (fun u => P.coeff u) (fun u => P.coeff (4 * L + u)) L L i) +
       2 * conv (fun u => P.coeff (L + u)) (fun u => P.coeff (3 * L + u)) L L i) := by
  rw [sq]
  have h := poly_mul_coeff_chunks P P L 4 i hL hi
  simp only [show (4 : ℕ) ≠ 0 by norm_num, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, zero_mul, one_mul,
    show 4 - 0 = 4 by rfl, show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl,
    show 4 - 1 - 3 = 0 by rfl] at h
  rw [h,
    b1_conv_symm (fun u => P.coeff (4 * L + u)) (fun u => P.coeff u) L i,
    b1_conv_symm (fun u => P.coeff (3 * L + u)) (fun u => P.coeff (L + u)) L i,
    b1_conv_symm (fun u => P.coeff (3 * L + u)) (fun u => P.coeff u) L (L + i),
    b1_conv_symm (fun u => P.coeff (2 * L + u)) (fun u => P.coeff (L + u)) L (L + i)]
  ring

theorem b1_poly_sqr_chunk_5 (P : ℕ[X]) (L i : ℕ) (hL : 0 < L) (hi : i < L) :
    (P ^ 2).coeff (5 * L + i) =
      (((((conv (fun u => P.coeff (2 * L + u)) (fun u => P.coeff (2 * L + u)) L L (L + i) +
           2 * conv (fun u => P.coeff u) (fun u => P.coeff (4 * L + u)) L L (L + i)) +
          2 * conv (fun u => P.coeff (L + u)) (fun u => P.coeff (3 * L + u)) L L (L + i)) +
         2 * conv (fun u => P.coeff u) (fun u => P.coeff (5 * L + u)) L L i) +
        2 * conv (fun u => P.coeff (L + u)) (fun u => P.coeff (4 * L + u)) L L i) +
       2 * conv (fun u => P.coeff (2 * L + u)) (fun u => P.coeff (3 * L + u)) L L i) := by
  rw [sq]
  have h := poly_mul_coeff_chunks P P L 5 i hL hi
  simp only [show (5 : ℕ) ≠ 0 by norm_num, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, zero_mul, one_mul,
    show 5 - 0 = 5 by rfl, show 5 - 1 = 4 by rfl, show 5 - 2 = 3 by rfl, show 5 - 3 = 2 by rfl, show 5 - 4 = 1 by rfl,
    show 5 - 1 - 4 = 0 by rfl] at h
  rw [h,
    b1_conv_symm (fun u => P.coeff (5 * L + u)) (fun u => P.coeff u) L i,
    b1_conv_symm (fun u => P.coeff (4 * L + u)) (fun u => P.coeff (L + u)) L i,
    b1_conv_symm (fun u => P.coeff (3 * L + u)) (fun u => P.coeff (2 * L + u)) L i,
    b1_conv_symm (fun u => P.coeff (4 * L + u)) (fun u => P.coeff u) L (L + i),
    b1_conv_symm (fun u => P.coeff (3 * L + u)) (fun u => P.coeff (L + u)) L (L + i)]
  ring

theorem b1_poly_sqr_chunk_6 (P : ℕ[X]) (L i : ℕ) (hL : 0 < L) (hi : i < L)
    (hdeg : ∀ j, 6 * L ≤ j → P.coeff j = 0) :
    (P ^ 2).coeff (6 * L + i) =
      (((((conv (fun u => P.coeff (3 * L + u)) (fun u => P.coeff (3 * L + u)) L L i +
           2 * conv (fun u => P.coeff u) (fun u => P.coeff (5 * L + u)) L L (L + i)) +
          2 * conv (fun u => P.coeff (L + u)) (fun u => P.coeff (4 * L + u)) L L (L + i)) +
         2 * conv (fun u => P.coeff (2 * L + u)) (fun u => P.coeff (3 * L + u)) L L (L + i)) +
        2 * conv (fun u => P.coeff (L + u)) (fun u => P.coeff (5 * L + u)) L L i) +
       2 * conv (fun u => P.coeff (2 * L + u)) (fun u => P.coeff (4 * L + u)) L L i) := by
  rw [sq]
  have h := poly_mul_coeff_chunks P P L 6 i hL hi
  simp only [show (6 : ℕ) ≠ 0 by norm_num, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, zero_mul, one_mul,
    show 6 - 0 = 6 by rfl, show 6 - 1 = 5 by rfl, show 6 - 2 = 4 by rfl, show 6 - 3 = 3 by rfl,
    show 6 - 4 = 2 by rfl, show 6 - 5 = 1 by rfl,
    show 6 - 1 - 5 = 0 by rfl] at h
  have hz1 : conv (fun u => P.coeff u) (fun u => P.coeff (6 * L + u)) L L i = 0 := by
    rw [b1_conv_eq_range]; refine Finset.sum_eq_zero fun u _ => ?_; split_ifs
    · rw [hdeg _ (Nat.le_add_right _ _), mul_zero]
    · rfl
  have hz2 : conv (fun u => P.coeff (6 * L + u)) (fun u => P.coeff u) L L i = 0 := by
    rw [b1_conv_symm]; exact hz1
  rw [h, hz1, hz2,
    b1_conv_symm (fun u => P.coeff (5 * L + u)) (fun u => P.coeff (L + u)) L i,
    b1_conv_symm (fun u => P.coeff (4 * L + u)) (fun u => P.coeff (2 * L + u)) L i,
    b1_conv_symm (fun u => P.coeff (5 * L + u)) (fun u => P.coeff u) L (L + i),
    b1_conv_symm (fun u => P.coeff (4 * L + u)) (fun u => P.coeff (L + u)) L (L + i),
    b1_conv_symm (fun u => P.coeff (3 * L + u)) (fun u => P.coeff (2 * L + u)) L (L + i)]
  ring

theorem b1_poly_sqr_chunk_7 (P : ℕ[X]) (L i : ℕ) (hL : 0 < L) (hi : i < L)
    (hdeg : ∀ j, 6 * L ≤ j → P.coeff j = 0) :
    (P ^ 2).coeff (7 * L + i) =
      ((((conv (fun u => P.coeff (3 * L + u)) (fun u => P.coeff (3 * L + u)) L L (L + i) +
          2 * conv (fun u => P.coeff (L + u)) (fun u => P.coeff (5 * L + u)) L L (L + i)) +
         2 * conv (fun u => P.coeff (2 * L + u)) (fun u => P.coeff (4 * L + u)) L L (L + i)) +
        2 * conv (fun u => P.coeff (2 * L + u)) (fun u => P.coeff (5 * L + u)) L L i) +
       2 * conv (fun u => P.coeff (3 * L + u)) (fun u => P.coeff (4 * L + u)) L L i) := by
  rw [sq]
  have h := poly_mul_coeff_chunks P P L 7 i hL hi
  simp only [show (7 : ℕ) ≠ 0 by norm_num, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, zero_mul, one_mul,
    show 7 - 0 = 7 by rfl, show 7 - 1 = 6 by rfl, show 7 - 2 = 5 by rfl, show 7 - 3 = 4 by rfl,
    show 7 - 4 = 3 by rfl, show 7 - 5 = 2 by rfl, show 7 - 6 = 1 by rfl,
    show 7 - 1 - 6 = 0 by rfl] at h
  have hz : ∀ a b j, (6 ≤ a ∨ 6 ≤ b) → conv (fun u => P.coeff (a * L + u)) (fun u => P.coeff (b * L + u)) L L j = 0 := by
    intro a b j hab; rw [b1_conv_eq_range]; refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs
    · rcases hab with ha | hb
      · rw [hdeg _ (le_trans (Nat.mul_le_mul_right L ha) (Nat.le_add_right _ _)), zero_mul]
      · rw [hdeg _ (le_trans (Nat.mul_le_mul_right L hb) (Nat.le_add_right _ _)), mul_zero]
    · rfl
  have hzL : ∀ b j, 6 ≤ b → conv (fun u => P.coeff u) (fun u => P.coeff (b * L + u)) L L j = 0 := fun b j hb => by
    have h0 := hz 0 b j (Or.inr hb); simpa only [zero_mul, zero_add] using h0
  have hzR : ∀ a j, 6 ≤ a → conv (fun u => P.coeff (a * L + u)) (fun u => P.coeff u) L L j = 0 := fun a j ha => by
    have h0 := hz a 0 j (Or.inl ha); simpa only [zero_mul, zero_add] using h0
  have hz1L : ∀ b j, 6 ≤ b → conv (fun u => P.coeff (L + u)) (fun u => P.coeff (b * L + u)) L L j = 0 := fun b j hb => by
    have h0 := hz 1 b j (Or.inr hb); simpa only [one_mul] using h0
  have hz1R : ∀ a j, 6 ≤ a → conv (fun u => P.coeff (a * L + u)) (fun u => P.coeff (L + u)) L L j = 0 := fun a j ha => by
    have h0 := hz a 1 j (Or.inl ha); simpa only [one_mul] using h0
  rw [h,
    hzL 7 i (by norm_num), hz1L 6 i (by norm_num),
    hz1R 6 i (by norm_num), hzR 7 i (by norm_num),
    hzL 6 (L + i) (by norm_num), hzR 6 (L + i) (by norm_num),
    b1_conv_symm (fun u => P.coeff (5 * L + u)) (fun u => P.coeff (2 * L + u)) L i,
    b1_conv_symm (fun u => P.coeff (4 * L + u)) (fun u => P.coeff (3 * L + u)) L i,
    b1_conv_symm (fun u => P.coeff (5 * L + u)) (fun u => P.coeff (L + u)) L (L + i),
    b1_conv_symm (fun u => P.coeff (4 * L + u)) (fun u => P.coeff (2 * L + u)) L (L + i)]
  ring

end Band1K2ASec
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K2SpecSec
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem b1_and9 {b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool}
    (h : (b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8) = true) :
    b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true ∧ b7 = true ∧ b8 = true := by
  have ⟨h, h8⟩ := b1_and h; have ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := b1_and8 h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem b1_and10 {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool}
    (h : (b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9) = true) :
    b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true ∧ b7 = true ∧ b8 = true ∧ b9 = true := by
  have ⟨h, h9⟩ := b1_and h; have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := b1_and9 h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end Band1K2SpecSec
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K2CSec
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem computeBand1_k2_elim (P : S2B1H2 → Prop)
    (h : ∀ (a : S2B1M2A) (b : S2B1M2B)
      (lo : Bool × ℕ × ℕ × ℕ × ℕ × ℕ) (hi : Bool × ℕ × ℕ × ℕ),
      a = computeBand1_m2A →
      b = computeBand1_m2B →
      lo = computeBand1_h2Lo a b →
      hi = computeBand1_h2Hi a b →
      P (S2B1H2.mk (a.ok && b.ok && lo.1 && hi.1)
        lo.2.1 lo.2.2.1 lo.2.2.2.1 lo.2.2.2.2.1 lo.2.2.2.2.2 hi.2.1 hi.2.2.1 hi.2.2.2)) :
    P computeBand1_k2 := by
  let a := computeBand1_m2A
  let b := computeBand1_m2B
  let lo := computeBand1_h2Lo a b
  let hi := computeBand1_h2Hi a b
  exact h a b lo hi rfl rfl rfl rfl

end Band1K2CSec
end T784G4.Stage2
namespace T784G4.Stage2
section PenBridge
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem swarShiftPrevW_word (s w idxBase U0 W win k : ℕ)
    (hw36 : w ≤ 36) (hk : k ≤ 48) (hU0 : 48 ≤ U0)
    (hW : W = word (2 ^ 96) 65536 (fun u => readFineAt s w idxBase (U0 + u) win)) :
    swarShiftPrevW (fun pos => readFineAt s w idxBase pos win) U0 W k =
      word (2 ^ 96) 65536 (fun u => readFineAt s w idxBase (U0 + u - k) win) := by
  have hrf_lt : ∀ pos, readFineAt s w idxBase pos win < 2 ^ 96 := fun pos =>
    ((readFineAt_lt s w idxBase pos win).trans_le (Nat.pow_le_pow_right (by norm_num) hw36)).trans (by norm_num)
  unfold swarShiftPrevW
  by_cases hk0 : k = 0
  · subst hk0
    simp only [show Nat.beq 0 0 = true from rfl, ↓reduceIte, Nat.sub_zero, hW]
  · have hne : Nat.beq k 0 = false := Bool.eq_false_iff.mpr fun h => hk0 (Nat.eq_of_beq_eq_true h)
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, hW]
    rw [show Nat.sub U0 k = U0 - k from rfl,
      packSeq96_sound _ (U0 - k) k (fun _ _ => hrf_lt _),
      shiftPrevK_96_sound k (by omega) _ _ (fun _ _ => hrf_lt _) (fun _ _ => hrf_lt _)]
    apply word_congr; intro u _
    split_ifs with hlt <;> exact congrArg (fun p => readFineAt s w idxBase p win) (by omega)

theorem swarShiftNextW_word (s w idxBase U0 W win k : ℕ)
    (hw36 : w ≤ 36) (hk : k ≤ 4)
    (hW : W = word (2 ^ 96) 65536 (fun u => readFineAt s w idxBase (U0 + u) win)) :
    swarShiftNextW (fun pos => readFineAt s w idxBase pos win) U0 W k =
      word (2 ^ 96) 65536 (fun u => readFineAt s w idxBase (U0 + u + k) win) := by
  have hrf_lt : ∀ pos, readFineAt s w idxBase pos win < 2 ^ 96 := fun pos =>
    ((readFineAt_lt s w idxBase pos win).trans_le (Nat.pow_le_pow_right (by norm_num) hw36)).trans (by norm_num)
  unfold swarShiftNextW
  by_cases hk0 : k = 0
  · subst hk0
    simp only [show Nat.beq 0 0 = true from rfl, ↓reduceIte, Nat.add_zero, hW]
  · have hne : Nat.beq k 0 = false := Bool.eq_false_iff.mpr fun h => hk0 (Nat.eq_of_beq_eq_true h)
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, hW]
    rw [show Nat.add U0 65536 = U0 + 65536 from rfl,
      packSeq96_sound _ (U0 + 65536) k (fun _ _ => hrf_lt _),
      shiftNextK_96_sound k (by omega) _ _ (fun _ _ => hrf_lt _) (fun _ _ => hrf_lt _)]
    apply word_congr; intro u hu
    split_ifs with hlt <;> exact congrArg (fun p => readFineAt s w idxBase p win) (by omega)

theorem swarWPrev_word (s w idxBase U0 W win : ℕ)
    (hw36 : w ≤ 36) (hU0 : 48 ≤ U0)
    (hW : W = word (2 ^ 96) 65536 (fun u => readFineAt s w idxBase (U0 + u) win)) :
    ∀ (cs : List ℕ) (k : ℕ), k + cs.length ≤ 48 →
      swarWPrev (fun pos => readFineAt s w idxBase pos win) U0 W k cs =
        word (2 ^ 96) 65536 (fun u => scalarWDown s w idxBase (U0 + u - k) win cs) := by
  intro cs
  induction cs with
  | nil => intro k _; simp [swarWPrev, scalarWDown, word]
  | cons c rest ih =>
    intro k hlen
    simp only [List.length_cons] at hlen
    unfold swarWPrev
    rw [swarShiftPrevW_word s w idxBase U0 W win k hw36 (by omega) hU0 hW,
      ih (Nat.add k 1) (by change k + 1 + rest.length ≤ 48; omega)]
    change c * word (2 ^ 96) 65536 _ + word (2 ^ 96) 65536 _ = _
    rw [word_mul_left, word_add]
    apply word_congr; intro u _
    simp only [scalarWDown]
    change c * readFineAt s w idxBase (U0 + u - k) win +
        scalarWDown s w idxBase (U0 + u - (k + 1)) win rest =
      c * readFineAt s w idxBase (U0 + u - k) win +
        scalarWDown s w idxBase (U0 + u - k - 1) win rest
    rw [show U0 + u - (k + 1) = U0 + u - k - 1 by omega]

theorem swarWNext_word (s w idxBase U0 W win : ℕ)
    (hw36 : w ≤ 36)
    (hW : W = word (2 ^ 96) 65536 (fun u => readFineAt s w idxBase (U0 + u) win)) :
    ∀ (cs : List ℕ), cs.length ≤ 4 →
      swarWNext (fun pos => readFineAt s w idxBase pos win) U0 W cs =
        word (2 ^ 96) 65536 (fun u => scalarWDown s w idxBase (U0 + u + cs.length - 1) win cs) := by
  intro cs
  induction cs with
  | nil => intro _; simp [swarWNext, scalarWDown, word]
  | cons c rest ih =>
    intro hlen
    simp only [List.length_cons] at hlen
    unfold swarWNext
    rw [swarShiftNextW_word s w idxBase U0 W win rest.length hw36 (by omega) hW, ih (by omega)]
    change c * word (2 ^ 96) 65536 _ + word (2 ^ 96) 65536 _ = _
    rw [word_mul_left, word_add]
    apply word_congr; intro u _
    simp only [scalarWDown, List.length_cons]
    change c * readFineAt s w idxBase (U0 + u + rest.length) win +
        scalarWDown s w idxBase (U0 + u + rest.length - 1) win rest =
      c * readFineAt s w idxBase (U0 + u + (rest.length + 1) - 1) win +
        scalarWDown s w idxBase (U0 + u + (rest.length + 1) - 1 - 1) win rest
    rw [show U0 + u + (rest.length + 1) - 1 = U0 + u + rest.length by omega]

end PenBridge
end T784G4.Stage2
namespace T784G4.Stage2
section PenEvenBridge
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem scalarSumLen_double_word (s w idxBase len U0 win : ℕ)
    (hlen : len ≤ 48) (hw36 : w ≤ 36) (hU0 : 48 ≤ U0) :
    let f := fun pos => scalarSumLen s w idxBase len pos win
    let W := word (2 ^ 96) 65536 (fun u => f (U0 + u))
    Nat.add W (shiftPrevK_96 len (packSeq96 f (Nat.sub U0 len) len) W) =
      word (2 ^ 96) 65536 (fun u => scalarSumLen s w idxBase (len + len) (U0 + u) win) := by
  intro f W
  have hf_lt : ∀ pos, f pos < 2 ^ 96 := fun pos => by
    dsimp [f]; rw [scalarSumLen_eq_sum]
    have h : ∑ d ∈ range len, readFineAt s w idxBase (pos - d) win ≤ ∑ _d ∈ range len, (2 ^ 36) :=
      Finset.sum_le_sum fun d _ => le_of_lt ((readFineAt_lt s w idxBase _ win).trans_le (Nat.pow_le_pow_right (by norm_num) hw36))
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
    calc _ ≤ len * 2 ^ 36 := h
      _ ≤ 48 * 2 ^ 36 := Nat.mul_le_mul_right _ hlen
      _ < 2 ^ 96 := by norm_num
  have hpk : packSeq96 f (Nat.sub U0 len) len = word (2 ^ 96) len (fun i => f (U0 - len + i)) :=
    packSeq96_sound f (U0 - len) len (fun i _ => hf_lt _)
  change Nat.add (word (2 ^ 96) 65536 (fun u => f (U0 + u)))
    (shiftPrevK_96 len (packSeq96 f (Nat.sub U0 len) len) (word (2 ^ 96) 65536 (fun u => f (U0 + u)))) = _
  rw [hpk, shiftPrevK_96_sound len (by omega) (fun i => f (U0 - len + i)) (fun u => f (U0 + u))
    (fun _ _ => hf_lt _) (fun _ _ => hf_lt _)]
  change word (2 ^ 96) 65536 _ + word (2 ^ 96) 65536 _ = _
  rw [word_add]
  apply word_congr; intro u _
  rw [scalarSumLen_add]
  dsimp [f]
  split_ifs with hlt
  · exact congrArg (fun p => scalarSumLen s w idxBase len (U0 + u) win + scalarSumLen s w idxBase len p win) (by omega)
  · exact congrArg (fun p => scalarSumLen s w idxBase len (U0 + u) win + scalarSumLen s w idxBase len p win) (by omega)

end PenEvenBridge
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
theorem PowerData.shortAt_telescope (pd : PowerData) (r0 u : ℕ) :
    pd.shortAt (r0 + u) =
      pd.shortAt r0 + ((∑ v ∈ range u, pd.deltaAt (r0 + v) : ℕ) : ℤ) - ((u * deltaBias : ℕ) : ℤ) := by
  induction u with
  | zero => simp [PowerData.shortAt]
  | succ m ih =>
    unfold PowerData.shortAt at ih ⊢
    rw [show r0 + (m + 1) = (r0 + m) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
    push_cast at ih ⊢
    linarith

def PowerData.Valid (_sm : SplitMap) (pd : PowerData) : Prop :=
  pd.deltaBlks.length = nStreamBlks ∧
  (∀ b < nStreamBlks,
    pd.deltaBlks.getD b 0 =
      T784G4.Const.word (2 ^ deltaBits) streamBlk (fun u =>
        if streamBlk * b + u < nGrid then pd.deltaAt (streamBlk * b + u) else deltaBias)) ∧
  (∀ r < nGrid, pd.deltaAt r < 2 ^ deltaBits) ∧
  (∀ r ≤ nGrid, ((pd.shortAt r : ℝ) / ((commonScale : ℝ) * (M : ℝ))) ≤ shortRampSum (gridU r))

end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFast
open T784G4.Const
open T784G4.Stage2.FusionBridge
def swarWPrevFast (maskAll : ℕ) (rf : ℕ → ℕ) (U0 W k : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: rest =>
    Nat.add (Nat.mul c (swarShiftPrevWFast maskAll rf U0 W k))
      (swarWPrevFast maskAll rf U0 W (Nat.add k 1) rest)

def swarWNextFast (rf : ℕ → ℕ) (U0 W : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: rest =>
    Nat.add (Nat.mul c (swarShiftNextWFast rf U0 W rest.length)) (swarWNextFast rf U0 W rest)

def penOddBand96Fast (fctx : S2FastCtx) (shPen slack s w idxBase U0 W win : ℕ)
    (csPos csNeg : List ℕ) : ℕ :=
  let cL := posToC s idxBase (Nat.sub U0 4)
  let subL := sliceWinPos s w idxBase (Nat.sub U0 4) (Nat.sub U0 1) win
  let cR := posToC s idxBase (Nat.add U0 65536)
  let subR := sliceWinPos s w idxBase (Nat.add U0 65536) (Nat.add U0 65539) win
  let rfL := fun pos => readFineWin s w idxBase cL subL pos
  let rfR := fun pos => readFineWin s w idxBase cR subR pos
  let dmW := Nat.add (swarWNextFast rfR U0 W csPos) (swarWPrevFast fctx.maskAll rfL U0 W 1 csNeg)
  let dmSlack := if Nat.beq slack 0 then dmW else Nat.add dmW (fastRepSlack fctx slack)
  let scaled := Nat.add (Nat.mul U0 dmSlack) (idxMul96 fctx.ctx.idxMs dmSlack)
  shiftCeil96 shPen (fastAddP fctx shPen) (fastMaskHiP fctx shPen) scaled

def penEvenDm96Fast (maskAll s w idxBase U0 W cL subL : ℕ) (cs : List ℕ) : ℕ :=
  let rf := fun pos => readFineWin s w idxBase cL subL pos
  swarWPrevFast maskAll rf U0 W (Nat.sub 6 s) cs

def scalarPenAtFast (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out) (U : ℕ) : ℕ :=
  let base := Nat.sub jMin 48
  Nat.add (scalarPenEvenTermFast 35 8 1 32 base U b1.w2 [3, 44])
    (Nat.add (scalarPenOddTermFast 12 0 1 36 base U b1.w3 [43, 5])
      (Nat.add (scalarPenEvenTermFast 140 12 2 36 base U b2.w4 [6, 48, 79, 37])
        (Nat.add (scalarPenOddTermFast 13 84 2 36 base U b2.w5 [36, 78, 49, 7])
          (Nat.add (scalarPenEvenTermFast 560 14 4 36 base U b4.w6 [8, 48, 88, 128, 153, 113, 73, 33])
            (Nat.add (scalarPenOddTermFast 16 160 4 32 base U b4.w7 [32, 72, 112, 152, 129, 89, 49, 9])
              (scalarPenEvenTermFast 560 16 4 32 136052736 U b4.w8 [10, 49, 88, 127, 146, 107, 69, 30]))))))

def oddMainStep96Fast (fctx : S2FastCtx) (k cNum shFinal U0 : ℕ)
    (pW pXW W prevM : ℕ) : ℕ :=
  let XW := Nat.add (Nat.mul U0 W) (idxMul96 fctx.ctx.idxMs W)
  let s6XW := slidingSum6Word96 pXW XW
  let s6W := slidingSum6Word96 pW W
  let dK := Nat.mul 2049 k
  let num1 := Nat.sub (Nat.shiftLeft s6XW 16) (Nat.mul dK s6W)
  let mCur := shiftFloor96 16 fctx.ctx.maskLo80 num1
  let mPrev := shiftPrev1_96_fast fctx.maskAll prevM mCur
  let wCur := Nat.sub 65536 dK
  let blend := Nat.add (Nat.mul wCur mCur) (Nat.mul dK mPrev)
  let mBlend := shiftFloor96 16 fctx.ctx.maskLo80 blend
  let scaled := Nat.mul cNum mBlend
  shiftFloor96 shFinal (fastMaskHiP fctx shFinal) scaled

def evenMainStep96Fast (fctx : S2FastCtx) (k cNum shFinal U0 : ℕ)
    (pW pXW W nextM : ℕ) : ℕ :=
  let XW := Nat.add (Nat.mul U0 W) (idxMul96 fctx.ctx.idxMs W)
  let s6XW := slidingSum6Word96 pXW XW
  let s6W := slidingSum6Word96 pW W
  let dK := Nat.mul 2049 k
  let num1 := Nat.add (Nat.shiftLeft s6XW 16) (Nat.mul dK s6W)
  let mCur := shiftCeil96 16 fctx.ctx.add16Mask fctx.ctx.maskLo80 num1
  let mNext := shiftNext1_96_fast nextM mCur
  let wCur := Nat.sub 65536 dK
  let blend := Nat.add (Nat.mul wCur mCur) (Nat.mul dK mNext)
  let mBlend := shiftCeil96 16 fctx.ctx.add16Mask fctx.ctx.maskLo80 blend
  let scaled := Nat.mul cNum mBlend
  shiftCeil96 shFinal (fastAddP fctx shFinal) (fastMaskHiP fctx shFinal) scaled

def buildDeltaOddMainFast (fctx : S2FastCtx) (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (w : S2BlkWins) (p : S2BlkPrevs) : ℕ :=
  let odd3 := oddMainStep96Fast fctx 3 782936746 36 w.U0 p.p3.1 p.p3.2 w.W3
    (scalarOddMCurFast 3 1 36 w.base (Nat.sub w.U0 1) b1.w3)
  let odd5 := oddMainStep96Fast fctx 5 28 13 w.U0 p.p5.1 p.p5.2 w.W5
    (scalarOddMCurFast 5 2 36 w.base (Nat.sub w.U0 1) b2.w5)
  let odd7 := oddMainStep96Fast fctx 7 20 16 w.U0 p.p7.1 p.p7.2 w.W7
    (scalarOddMCurFast 7 4 32 w.base (Nat.sub w.U0 1) b4.w7)
  Nat.add (Nat.add odd3 odd5) odd7

def buildDeltaEvenMainFast (fctx : S2FastCtx) (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (w : S2BlkWins) (p : S2BlkPrevs) : ℕ :=
  let even2 := evenMainStep96Fast fctx 2 70 8 w.U0 p.p2.1 p.p2.2 w.W2
    (scalarEvenMCurFast 2 1 32 w.base (Nat.add w.U0 65536) b1.w2)
  let even4 := evenMainStep96Fast fctx 4 35 12 w.U0 p.p4.1 p.p4.2 w.W4
    (scalarEvenMCurFast 4 2 36 w.base (Nat.add w.U0 65536) b2.w4)
  let even6 := evenMainStep96Fast fctx 6 391468374 38 w.U0 p.p6.1 p.p6.2 w.W6
    (scalarEvenMCurFast 6 4 36 w.base (Nat.add w.U0 65536) b4.w6)
  let even8 := evenMainStep96Fast fctx 8 35 17 w.U0 p.p8.1 p.p8.2 w.W8
    (scalarEvenMCurFast 8 4 32 136052736 (Nat.add w.U0 65536) b4.w8)
  Nat.add (Nat.add (Nat.add even2 even4) even6) even8

end FusionFast
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFastEq
open T784G4.Const
open T784G4.Stage2.FusionBridge
theorem shiftPrev1_96_fast_eq (prevVal W : ℕ) :
    shiftPrev1_96_fast mkS2FastCtx.maskAll prevVal W = shiftPrev1_96 prevVal W := rfl

theorem shiftNext1_96_fast_eq (nextVal W : ℕ) :
    shiftNext1_96_fast nextVal W = shiftNext1_96 nextVal W := rfl

theorem oddMainStep96Fast_eq (k cNum shFinal U0 pW pXW W prevM : ℕ) :
    oddMainStep96Fast mkS2FastCtx k cNum shFinal U0 pW pXW W prevM =
      oddMainStep96 mkS2FusionCtx k cNum shFinal U0 pW pXW W prevM := by
  unfold oddMainStep96Fast oddMainStep96
  simp only [shiftPrev1_96_fast_eq, fastMaskHiP_eq]
  rfl

theorem evenMainStep96Fast_eq (k cNum shFinal U0 pW pXW W nextM : ℕ) :
    evenMainStep96Fast mkS2FastCtx k cNum shFinal U0 pW pXW W nextM =
      evenMainStep96 mkS2FusionCtx k cNum shFinal U0 pW pXW W nextM := by
  unfold evenMainStep96Fast evenMainStep96
  simp only [shiftNext1_96_fast_eq, fastAddP_eq, fastMaskHiP_eq]
  rfl

theorem buildDeltaWinsFast_eq (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out) (b : ℕ) :
    buildDeltaWinsFast mkS2FastCtx b1 b2 b4 b = buildDeltaWins mkS2FusionCtx b1 b2 b4 b := by
  unfold buildDeltaWinsFast buildDeltaWins
  simp only [sliceK8To96Fast_eq]
  rfl

end FusionFastEq
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem linAux_eq_lorRange (blkBits : ℕ) (f : ℕ → ℕ) :
    ∀ (rem idx shDst acc : ℕ),
      linAux blkBits f rem idx shDst acc =
        Nat.lor acc (Nat.shiftLeft (lorRange blkBits f idx rem) shDst)
  | 0, _, shDst, acc => by
    unfold linAux
    rw [lorRange_zero]
    change acc = acc ||| (0 <<< shDst)
    rw [Nat.zero_shiftLeft, Nat.or_zero]
  | rem + 1, idx, shDst, acc => by
    unfold linAux
    dsimp only
    rw [lorRange_succ, linAux_eq_lorRange blkBits f rem (Nat.add idx 1) (Nat.add shDst blkBits)]
    rw [shiftLeft_lor_nat, shiftLeft_shiftLeft_nat]
    change (acc ||| (f idx <<< shDst)) ||| (lorRange blkBits f (idx + 1) rem <<< (shDst + blkBits)) =
      acc ||| ((f idx <<< shDst) ||| (lorRange blkBits f (idx + 1) rem <<< (blkBits + shDst)))
    rw [Nat.add_comm shDst blkBits, Nat.or_assoc]

end BandFastA
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA4
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def c4h1_chunk60Fast (m12 m24 : ℕ) (ms60 : List ℕ)
    (maskBlk mask60 c0 c1 c2 cIdx : ℕ) : ℕ :=
  let startFine := Nat.mul (Nat.mul 4 L4h) cIdx
  let raw := concatTree 15728640 (c4h1_sub60 m12 m24 ms60 maskBlk c0 c1 c2 startFine) 6 0 17
  Nat.land raw mask60

def c4h1_0_comp : ℕ :=
  let m12 := HatBase.rep2T 24 19 (onesMask 12)
  let m24 := HatBase.rep2T 48 18 (onesMask 24)
  let ms60 := masks48to60 18
  let maskBlk := onesMask (Nat.mul 12 1048576)
  let mask60 := onesMask (Nat.mul 60 L4h)
  c4h1_chunk60Fast m12 m24 ms60 maskBlk mask60
    T784G4.Stage1.baseData.h1_0 T784G4.Stage1.baseData.h1_1 T784G4.Stage1.baseData.h1_2 0

def c4h1_1_comp : ℕ :=
  let m12 := HatBase.rep2T 24 19 (onesMask 12)
  let m24 := HatBase.rep2T 48 18 (onesMask 24)
  let ms60 := masks48to60 18
  let maskBlk := onesMask (Nat.mul 12 1048576)
  let mask60 := onesMask (Nat.mul 60 L4h)
  c4h1_chunk60Fast m12 m24 ms60 maskBlk mask60
    T784G4.Stage1.baseData.h1_0 T784G4.Stage1.baseData.h1_1 T784G4.Stage1.baseData.h1_2 1

end BandFastA4
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA7
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem baseRamp48_land49_eq (k cKVal s w pSh sh : ℕ) (isEven : Bool) (win : ℕ) :
    baseRamp48 k cKVal s w pSh sh isEven (Nat.land win (onesMask (Nat.mul w 49))) =
      baseRamp48 k cKVal s w pSh sh isEven win := by
  unfold baseRamp48
  exact congrArg (fun g =>
    let raw := Nat.mul cKVal g
    let shEff := Nat.add (Nat.sub sh pSh) 32
    let den := Nat.mul 6 (Nat.shiftLeft 1 shEff)
    if isEven then Nat.div (Nat.add raw (Nat.sub den 1)) den else Nat.div raw den)
    (baseRamp48_go_land49_eq s w isEven win (Nat.mul 2049 k) (Nat.sub jMin 48) 49 0)

end BandFastA7
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastB
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand4_c24Fast (cm135 : S2CertMask) (c1_0 dx0 c1_1 dx1 : ℕ) : S2B4C24H :=
  let m0 := certPairFull 60 cm135 true c1_0 dx0 c1_0 dx0
  let m1 := certPairFull 60 cm135 false c1_0 dx0 c1_1 dx1
  let a2_1 := certAdd2D4 cm135 m0.2.2.2.1 m0.2.2.2.2 m1.2.1 m1.2.2.1
  let c20d := (m0.2.1, m0.2.2.1)
  let c21d := (a2_1.2.1, a2_1.2.2)
  let m2 := certPairFull 60 cm135 true c20d.1 c20d.2 c20d.1 c20d.2
  let m3 := certPairFull 60 cm135 false c20d.1 c20d.2 c21d.1 c21d.2
  let a4_1 := certAdd2D4 cm135 m2.2.2.2.1 m2.2.2.2.2 m3.2.1 m3.2.2.1
  { base :=
      { ok := m0.1 && m1.1 && a2_1.1 && m2.1 && m3.1 && a4_1.1
        c2_0 := m0.2.1, c2_1 := a2_1.2.1
        c4_0 := m2.2.1, c4_1 := a4_1.2.1 }
    c20d := c20d, c21d := c21d
    c40d := (m2.2.1, m2.2.2.1), c41d := (a4_1.2.1, a4_1.2.2) }

def computeBand4_packBaseFast (cm135 : S2CertMask) (y : S2B4C678) (okPrev : Bool) : S2Band4Out :=
  let pre6 := Nat.sub winOff6 L4h
  let w6Raw := slice2ChunksW 60 L4h pre6 winLen4 y.c6_1 0
  let w7Raw := slice2ChunksW 60 L4h winOff7 winLen4 y.c7_0 y.c7_1
  let w6c := packWin16Tree 60 36 22 true winLen4 w6Raw
  let w7c := packWin16Tree 60 32 26 false winLen4 w7Raw
  let w8c := packWin16Tree 60 32 32 true winLen8 y.c8_0
  let pq6_0 := pqWordWH 60 cm135 y.c6_0
  let pq6_1 := pqWordW 60 pre6 (Nat.land y.c6_1 (onesMask (Nat.mul 60 pre6)))
  let b6 := Nat.add
    (Nat.add (pqBaseTerm 6 140 4 36 (Nat.mul 6 off) pq6_0.1 pq6_0.2 true)
      (pqBaseTerm 6 140 4 36 (Nat.add (Nat.mul 6 off) (Nat.mul 4 L4h)) pq6_1.1 pq6_1.2 true))
    (baseRamp48 6 140 4 36 22 36 true (Nat.land w6c.2 (onesMask (Nat.mul 36 49))))
  let pq7_0 := pqWordW 60 winOff7 (Nat.land y.c7_0 (onesMask (Nat.mul 60 winOff7)))
  let b7 := Nat.add
    (pqBaseTerm 7 120 4 42 (Nat.mul 7 off) pq7_0.1 pq7_0.2 false)
    (baseRamp48 7 120 4 32 26 42 false (Nat.land w7c.2 (onesMask (Nat.mul 32 49))))
  { ok4 := okPrev && y.ok && w6c.1 && w7c.1 && w8c.1
    base4 := (b7 : ℤ) - (b6 : ℤ)
    w6 := w6c.2, w7 := w7c.2, w8 := w8c.2 }

def computeBand4Fast_aux (c1_0 c1_1 : ℕ) : S2Band4Out :=
  let cm135 := mkCertMask 60 135
  let cm5 := mkCertMask 60 5
  let cm10 := mkCertMask 60 10
  let m2w5 := repBin 120 (Nat.mul 5 R) (onesMask 60)
  let m2w10 := repBin 120 (Nat.mul 10 R) (onesMask 60)
  let d0 := mkPairD 60 cm135 c1_0
  let d1 := mkPairD 60 cm135 c1_1
  let x := computeBand4_c24Fast cm135 d0.1 d0.2 d1.1 d1.2
  let c6 := computeBand4_c6Fast cm135 x
  let y := computeBand4_c78Fast cm135 cm5 cm10 m2w5 m2w10 x.base.c4_0 d0.1 d0.2 c1_0 c1_1 c6
  computeBand4_packBaseFast cm135 y x.base.ok

def computeBand4Aux (c1_0 c1_1 : ℕ) : S2Band4Out :=
  let x := computeBand4_c24Aux c1_0 c1_1
  let y := computeBand4_c678Aux x c1_0 c1_1
  computeBand4_packBase y x.ok

theorem b4Aux_inst : computeBand4Aux c4h1_60_0 c4h1_60_1 = computeBand4 := by
  unfold computeBand4Aux computeBand4 computeBand4_c24Aux computeBand4_c24
    computeBand4_c678Aux computeBand4_c678; rfl

end BandFastB
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastB2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand2_k5Pack (c0 c1 c2 : ℕ) (k4 : S2B2C4D) : S2B2K5 :=
  let cm316 := mkCertMask 48 316
  let cm166 := mkCertMask 48 166
  let m2w166 := repBin 96 (Nat.mul 166 R) (onesMask 48)
  computeBand2_k5Fast cm316 cm166 m2w166
    k4.d0 k4.d1 (mkPairD 48 cm316 c0) (mkPairD 48 cm316 c1)
    (mkPairD 48 cm166 k4.base.c0) (mkPairD 48 cm166 k4.base.c1) (mkPairD 48 cm166 k4.base.c2)
    (mkPairD 48 cm166 c0) (mkPairD 48 cm166 c1) (mkPairD 48 cm166 c2)

theorem b2Aux_c3_mask (c0 c1 c2 c3 : ℕ) :
    computeBand2Aux c0 c1 c2 (Nat.land c3 (onesMask (Nat.mul 48 (Nat.mul 110 R)))) =
      computeBand2Aux c0 c1 c2 c3 := by
  unfold computeBand2Aux computeBand2_sqrAux certPair48
  simp only [land_onesMask_idem c3 _ _ (le_refl _)]
theorem b2Aux_inst :
    computeBand2Aux c2h1_48_0 c2h1_48_1 c2h1_48_2 c2h1_48_3 = computeBand2 := by
  unfold computeBand2Aux computeBand2; simp only []
  rw [b2_k2_inst, b2_k4_inst, b2_k5_inst, b2_b5_inst]

end BandFastB2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastC
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand1_h2LoFast (cm400 : S2CertMask) (a : S2B1M2AD) (b : S2B1M2BD) :
    Bool × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  let a2_1 := certAdd2D4 cm400 a.m00.2.2.1 a.m00.2.2.2 a.m01.1 a.m01.2.1
  let a2_2a := certAdd2D4 cm400 a.m11.1 a.m11.2.1 a.m01.2.2.1 a.m01.2.2.2
  let a2_2 := certAdd2D4 cm400 a2_2a.2.1 a2_2a.2.2 a.m02.1 a.m02.2.1
  let a2_3a := certAdd2D4 cm400 a.m11.2.2.1 a.m11.2.2.2 a.m02.2.2.1 a.m02.2.2.2
  let a2_3b := certAdd2D4 cm400 a2_3a.2.1 a2_3a.2.2 a.m03.1 a.m03.2.1
  let a2_3 := certAdd2D4 cm400 a2_3b.2.1 a2_3b.2.2 a.m12.1 a.m12.2.1
  let a2_4a := certAdd2D4 cm400 b.m22.1 b.m22.2.1 a.m03.2.2.1 a.m03.2.2.2
  let a2_4b := certAdd2D4 cm400 a2_4a.2.1 a2_4a.2.2 a.m12.2.2.1 a.m12.2.2.2
  let a2_4c := certAdd2D4 cm400 a2_4b.2.1 a2_4b.2.2 a.m04.1 a.m04.2.1
  let a2_4 := certAdd2D4 cm400 a2_4c.2.1 a2_4c.2.2 b.m13.1 b.m13.2.1
  let ok := a2_1.1 && a2_2a.1 && a2_2.1 && a2_3a.1 && a2_3b.1 && a2_3.1 &&
    a2_4a.1 && a2_4b.1 && a2_4c.1 && a2_4.1
  (ok, (a.m00.1, a.m00.2.1), a2_1.2, a2_2.2, a2_3.2, a2_4.2)

def computeBand1_h2Hi56Fast (cm400 : S2CertMask) (a : S2B1M2AD) (b : S2B1M2BD) :
    Bool × (ℕ × ℕ) × ℕ :=
  let a2_5a := certAdd2D4 cm400 b.m22.2.2.1 b.m22.2.2.2 a.m04.2.2.1 a.m04.2.2.2
  let a2_5b := certAdd2D4 cm400 a2_5a.2.1 a2_5a.2.2 b.m13.2.2.1 b.m13.2.2.2
  let a2_5c := certAdd2D4 cm400 a2_5b.2.1 a2_5b.2.2 a.m05.1 a.m05.2.1
  let a2_5d := certAdd2D4 cm400 a2_5c.2.1 a2_5c.2.2 b.m14.1 b.m14.2.1
  let a2_5 := certAdd2D4 cm400 a2_5d.2.1 a2_5d.2.2 b.m23.1 b.m23.2.1
  let a2_6a := certAdd2Clean3 cm400 b.m33.1 a.m05.2.2.1
  let a2_6b := certAdd2Clean3 cm400 a2_6a.2 b.m14.2.2.1
  let a2_6c := certAdd2Clean3 cm400 a2_6b.2 b.m23.2.2.1
  let a2_6d := certAdd2Clean3 cm400 a2_6c.2 b.m15.1
  let a2_6 := certAdd2Clean3 cm400 a2_6d.2 b.m24.1
  (a2_5a.1 && a2_5b.1 && a2_5c.1 && a2_5d.1 && a2_5.1 &&
    a2_6a.1 && a2_6b.1 && a2_6c.1 && a2_6d.1 && a2_6.1, a2_5.2, a2_6.2)

def computeBand1_h2HiFast (cm400 cm353 : S2CertMask) (a : S2B1M2AD) (b : S2B1M2BD) :
    Bool × (ℕ × ℕ) × ℕ × ℕ :=
  let p56 := computeBand1_h2Hi56Fast cm400 a b
  let a2_7a := certAdd2Mask3 cm353 b.m33.2.2.1 b.m15.2.2.1
  let a2_7b := certAdd2MaskR3 cm353 a2_7a.2 b.m24.2.2.1
  let a2_7c := certAdd2Clean3 cm353 a2_7b.2 b.m25.1
  let a2_7 := certAdd2Clean3 cm353 a2_7c.2 b.m34.1
  (p56.1 && a2_7a.1 && a2_7b.1 && a2_7c.1 && a2_7.1, p56.2.1, p56.2.2, a2_7.2)

end BandFastC
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastD
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand1_finFast (cm400 : S2CertMask) (h0 h1 h2_1 h3 : ℕ)
    (h2 : S2B1H2) (m3A : S2B1M3A) (m3B : S2B1M3B)
    (h3_4 h3_5 h3_6 : Bool × ℕ) : S2Band1Out :=
  let pre2 := Nat.sub winOff2 (Nat.mul 7 L1h)
  let pre3 := Nat.sub winOff3 (Nat.mul 5 L1h)
  let w2c := packWin16Tree 36 32 0 true winLen1 (slice2ChunksW 36 L2rem1 pre2 winLen1 h2.h7 0)
  let w3Raw := slice2ChunksW 36 L1h pre3 winLen1 h3_5.2 h3_6.2
  let b1 := Nat.shiftRight
    (Nat.mul 105 (Nat.add (Nat.mul (Nat.sub (Nat.shiftLeft off 16) 2049) T784G4.Stage1.baseData.P1)
      (Nat.shiftLeft T784G4.Stage1.baseData.Q1 16))) 17
  let pc := computeBand1_p2Core cm400 h2
  let b2 := computeBand1_b2Fast cm400 pc h2 pre2 w2c.2
  let b3 := computeBand1_b3Fast cm400 pc h0 h1 h2_1 h3 h3_4.2 h3_5.2 pre3 w3Raw
  { ok1 := h2.ok && m3A.ok && m3B.ok && h3_4.1 && h3_5.1 && h3_6.1 && w2c.1 && true
    base1 := (b1 : ℤ) + (b3 : ℤ) - (b2 : ℤ)
    w2 := w2c.2, w3 := w3Raw }

def computeBand1_k3Pack (h0 h1 h2_1 h3 h4 h5 : ℕ) (h2o : S2B1H2DOut) : S2B1H3Out :=
  let cm400 := mkCertMask 36 400
  let cm234 := mkCertMask 36 234
  let m2w234 := repBin 72 (Nat.mul 234 R) (onesMask 36)
  let d4 := mkB1H1_400 cm400 h0 h1 h2_1 h3 h4 h5
  let dr234 : S2B1H1_rem :=
    { d2_353 := (0, 0), d3_353 := (0, 0), d4_353 := (0, 0), d5_353 := (0, 0)
      d0_234 := mkPairD 36 cm234 h0, d1_234 := mkPairD 36 cm234 h1
      d2_234 := mkPairD 36 cm234 h2_1, d3_234 := mkPairD 36 cm234 h3
      d4_234 := mkPairD 36 cm234 h4, d5_234 := mkPairD 36 cm234 h5 }
  let h2d := mkB1H2DFrom cm234 h2o
  let m3A := computeBand1_m3AFast cm400 h2d d4
  let m3B := computeBand1_m3BFast cm400 cm234 m2w234 h2d d4 dr234
  let h3_4 := computeBand1_h3_4Fast cm400 m3A
  let h3_5 := computeBand1_h3_5Fast cm400 m3A m3B
  let h3_6 := computeBand1_h3_6Fast cm234 m3A m3B
  { ok := m3A.ok && m3B.ok && h3_4.1 && h3_5.1 && h3_6.1
    h3_4 := h3_4.2, h3_5 := h3_5.2, h3_6 := h3_6.2 }

def computeBand1_finPack (h0 h1 h2_1 h3 : ℕ) (h2 : S2B1H2) (h3o : S2B1H3Out) : S2Band1Out :=
  let cm400 := mkCertMask 36 400
  let pre2 := Nat.sub winOff2 (Nat.mul 7 L1h)
  let pre3 := Nat.sub winOff3 (Nat.mul 5 L1h)
  let w2c := packWin16Tree 36 32 0 true winLen1 (slice2ChunksW 36 L2rem1 pre2 winLen1 h2.h7 0)
  let w3Raw := slice2ChunksW 36 L1h pre3 winLen1 h3o.h3_5 h3o.h3_6
  let b1 := Nat.shiftRight
    (Nat.mul 105 (Nat.add (Nat.mul (Nat.sub (Nat.shiftLeft off 16) 2049) T784G4.Stage1.baseData.P1)
      (Nat.shiftLeft T784G4.Stage1.baseData.Q1 16))) 17
  let pc := computeBand1_p2Core cm400 h2
  let b2 := computeBand1_b2Fast cm400 pc h2 pre2 w2c.2
  let b3 := computeBand1_b3Fast cm400 pc h0 h1 h2_1 h3 h3o.h3_4 h3o.h3_5 pre3 w3Raw
  { ok1 := h2.ok && h3o.ok && w2c.1 && true
    base1 := (b1 : ℤ) + (b3 : ℤ) - (b2 : ℤ)
    w2 := w2c.2, w3 := w3Raw }

end BandFastD
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section ExecMat
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
def c2h1_1_sync : PLift (Nat.beq (Nat.land c2h1_1_pack.val 0) 0 = true) :=
  ⟨by decide +kernel⟩

def c2h1_2_sync : PLift (Nat.beq (Nat.land c2h1_2_pack.val 0) 0 = true) :=
  ⟨by decide +kernel⟩

set_option maxHeartbeats 0 in
def c2h1_3_pack : { x : ℕ // x = gatedVal True.intro c2h1_3_comp } :=
  by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; reduce
    try exact rfl

def c2h1_3_sync : PLift (Nat.beq (Nat.land c2h1_3_pack.val 0) 0 = true) :=
  ⟨by decide +kernel⟩

theorem c2h1_3_gate_eq : c2h1_3_pack.val = c2h1_3_comp :=
  c2h1_3_pack.property.trans (gatedVal_eq True.intro c2h1_3_comp)

def h1_36_4_sync : PLift (Nat.beq (Nat.land h1_36_4_pack.val 0) 0 = true) :=
  ⟨by decide +kernel⟩

def h1_36_5_sync : PLift (Nat.beq (Nat.land h1_36_5_pack.val 0) 0 = true) :=
  ⟨by decide +kernel⟩

end ExecMat
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section WaveExec
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
def cachedFastCtx_bar : PLift (cachedFastCtx.val = mkS2FastCtx ∧ Nat.beq (Nat.land cachedFastCtx.val.maskAll 0) 0 = true) :=
  ⟨⟨cachedFastCtx_eq, cachedFastCtx_sync.down⟩⟩

end WaveExec
end T784G4.Stage2

end
