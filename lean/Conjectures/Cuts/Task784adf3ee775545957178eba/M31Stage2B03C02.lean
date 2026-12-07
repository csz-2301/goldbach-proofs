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
noncomputable def R_cert (sm : SplitMap) (U : ℕ) : ℝ :=
  R_cert_scaled sm U / ((commonScale : ℝ) * (M : ℝ))

end ShortBridge
end T784G4.Stage2
namespace T784G4.Stage2
section BandSoundB
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word
open scoped BigOperators Polynomial
theorem certAdd2W_sound (w rows : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400)
    (Na Nb : ℕ) (hNa : rows * R ≤ Na) (hNb : rows * R ≤ Nb)
    (fa fb : ℕ → ℕ)
    (hfa : ∀ i < Na, fa i < 2 ^ w) (hfb : ∀ i < Nb, fb i < 2 ^ w)
    (A B : ℕ) (hA : A = word (2 ^ w) Na fa) (hB : B = word (2 ^ w) Nb fb)
    (hok : (certAdd2W w rows A B).1 = true) :
    (∀ i < rows * R, fa i + 2 * fb i < 2 ^ w) ∧
    (certAdd2W w rows A B).2 = word (2 ^ w) (rows * R) (fun i => fa i + 2 * fb i) := by
  unfold certAdd2W at hok ⊢
  dsimp only at hok ⊢
  rw [Bool.and_eq_true] at hok
  have h1 := certAddW_sound w rows hw hrows Nb Nb hNb hNb fb fb hfb hfb B B hB hB hok.1
  have h2 := certAddW_sound w rows hw hrows Na (rows * R) hNa (le_refl _) fa (fun i => fb i + fb i) hfa h1.1 A _ hA h1.2 hok.2
  refine ⟨fun i hi => by have := h2.1 i hi; omega, ?_⟩
  rw [h2.2]
  apply word_congr; intro i _; ring

end BandSoundB
end T784G4.Stage2
namespace T784G4.Stage2
section Band2SoundA
open Finset Polynomial T784G4.Spec T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
open T784G4.Const hiding word conv
open scoped BigOperators
theorem b2_c2h1_word (cIdx : ℕ) :
    c2h1_chunk48 cIdx =
    word (2 ^ 48) L2h (fun i => (poly2 T784G4.Stage1.splitMap).coeff (cIdx * L2h + i)) := by
  rw [c2h1_chunk48_word cIdx]
  apply MulCert.word_congr; intro i _; exact (b2_poly2_coeff_eq _ _).symm

end Band2SoundA
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K2SpecSec
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem pairSpec36_of_cert (rows L Na : ℕ) (hrows : rows ≤ 400) (hL : rows * R = L) (hLe : L ≤ Na)
    (isSqr : Bool) (fa fb : ℕ → ℕ) (hfa : ∀ i < Na, fa i < 2 ^ 36) (hfb : ∀ i < Na, fb i < 2 ^ 36)
    (hEq : isSqr = true → fa = fb)
    (A B : ℕ) (hA : A = word (2 ^ 36) Na fa) (hB : B = word (2 ^ 36) Na fb)
    (m : Bool × ℕ × ℕ) (hm : m = certPair36 rows isSqr A B) (hok : m.1 = true) :
    PairSpec36 L fa fb m.2 := by
  subst hL; subst hm
  exact certPair36_sound rows hrows isSqr Na Na hLe hLe fa fb hfa hfb hEq A B hA hB hok

theorem b1_and14 {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Bool}
    (h : (b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 && b10 && b11 && b12 && b13) = true) :
    b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true ∧
    b7 = true ∧ b8 = true ∧ b9 = true ∧ b10 = true ∧ b11 = true ∧ b12 = true ∧ b13 = true := by
  have ⟨h, h13⟩ := b1_and h; have ⟨h, h12⟩ := b1_and h; have ⟨h, h11⟩ := b1_and h; have ⟨h, h10⟩ := b1_and h
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := b1_and10 h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

end Band1K2SpecSec
end T784G4.Stage2
namespace T784G4.Stage2
section Band1K3A2
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem k3_addW_of_cert (rows L Na Nb : ℕ) (hrows : rows ≤ 400) (hL : rows * R = L)
    (hNa : L ≤ Na) (hNb : L ≤ Nb)
    (fa fb : ℕ → ℕ) (hfa : ∀ i < Na, fa i < 2 ^ 36) (hfb : ∀ i < Nb, fb i < 2 ^ 36)
    (A B : ℕ) (hA : A = word (2 ^ 36) Na fa) (hB : B = word (2 ^ 36) Nb fb)
    (s : Bool × ℕ) (hs : s = certAddW 36 rows A B) (hok : s.1 = true) :
    (∀ i < L, fa i + fb i < 2 ^ 36) ∧ s.2 = word (2 ^ 36) L (fun i => fa i + fb i) := by
  subst hL; subst hs
  exact certAddW_sound 36 rows (le_refl _) hrows Na Nb hNa hNb fa fb hfa hfb A B hA hB hok

theorem k3_and11 {b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : Bool}
    (h : (b0 && b1 && b2 && b3 && b4 && b5 && b6 && b7 && b8 && b9 && b10) = true) :
    b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧
    b6 = true ∧ b7 = true ∧ b8 = true ∧ b9 = true ∧ b10 = true := by
  have ⟨h, h10⟩ := b1_and h
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := b1_and10 h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

end Band1K3A2
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundB
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem R_cert_scaled_eq_sub (sm : SplitMap) (U : ℕ) :
    R_cert_scaled sm U = mainTotalScaled sm U - penTotalScaled sm U := by
  unfold R_cert_scaled mainTotalScaled penTotalScaled; ring

end FusionSoundB
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFastEq
open T784G4.Const
open T784G4.Stage2.FusionBridge
theorem readFineWin_sliceWinPos_eq (s w idxBase posMin posMax win pos : ℕ)
    (hlo : posMin ≤ pos) (hhi : pos ≤ posMax) :
    readFineWin s w idxBase (posToC s idxBase posMin) (sliceWinPos s w idxBase posMin posMax win) pos =
      readFineAt s w idxBase pos win := by
  by_cases hb : Nat.blt pos idxBase = true
  · unfold readFineWin readFineAt
    by_cases ha : Nat.beq (Nat.land pos (Nat.sub s 1)) 0 = true
    · rw [ite_eq_left ha, ite_eq_left ha, ite_eq_left hb, ite_eq_left hb]
    · rw [ite_eq_right ha, ite_eq_right ha]
  · have hbf : Nat.blt pos idxBase = false := Bool.eq_false_iff.mpr hb
    have hge : idxBase ≤ pos := blt_false_le hbf
    have hmax : Nat.blt posMax idxBase = false := blt_false_of_le (Nat.le_trans hge hhi)
    unfold sliceWinPos
    rw [ite_eq_right (by rw [hmax]; exact Bool.false_ne_true)]
    apply readFineWin_eq
    · intro _; exact posToC_le s idxBase posMin pos hlo hge
    · intro _
      have h1 := posToC_le s idxBase posMin pos hlo hge
      have h2 := le_posToC s idxBase pos posMax hhi hge
      simp only [nadd_eq, nsub_eq] at h1 h2 ⊢
      omega

theorem scalarOddMCurFast_eq (k s w idxBase U win : ℕ) (hge : Nat.add idxBase 5 ≤ U) :
    scalarOddMCurFast k s w idxBase U win = scalarOddMCur k s w idxBase U win := by
  have hgo := scalarOddMCurFast_go_eq s w idxBase U win hge 6 0 0 (le_refl _)
  simp only [scalarOddMCurFast, scalarOddMCur, hgo]

theorem buildDeltaPrevsFast_eq (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out) (b : ℕ) :
    buildDeltaPrevsFast b1 b2 b4 b = buildDeltaPrevs b1 b2 b4 b := by
  have hb := blk_idx_bounds b
  unfold buildDeltaPrevsFast buildDeltaPrevs
  simp only [prev5FineFast_eq _ _ _ _ hb.1, prev5S2Fast_eq _ _ _ hb.2.1]

end FusionFastEq
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem concatTree_eq_linAux (blkBits : ℕ) (f : ℕ → ℕ) (k start n : ℕ) (hn : n ≤ 2 ^ k) :
    concatTree blkBits f (k + 1) start n = linAux blkBits f n start 0 0 := by
  rw [concatTree_eq_lorRange blkBits f k start n hn, linAux_eq_lorRange]
  change lorRange blkBits f start n = 0 ||| (lorRange blkBits f start n <<< 0)
  rw [Nat.shiftLeft_zero, Nat.zero_or]

end BandFastA
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem lorExpand_word (S w d : ℕ) (hw : 0 < w) (h2w : 2 * w ≤ S) (f : ℕ → ℕ)
    (hf : ∀ i < 2 ^ d, f i < 2 ^ w) :
    expandLor (mkLorMasks S w d 0) (HatBase.word (2 ^ w) (2 ^ d) f) =
      HatBase.word (2 ^ S) (2 ^ d) f := by
  have h := expandLor_aux S w hw h2w f d 0 (fun i hi => hf i (by rwa [Nat.zero_add] at hi))
  simp only [pow_zero, Nat.zero_add] at h
  have hstart : HatBase.word (2 ^ (S * 2 ^ d)) 1 (bPack w d f) =
      HatBase.word (2 ^ w) (2 ^ d) f := by
    simp only [HatBase.word, bPack, Finset.range_one, Finset.sum_singleton,
      pow_zero, mul_one, zero_mul, zero_add]
  rwa [hstart] at h

end BandFastA2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA5
open Finset T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem cm_dsum2_eq_dsum0 (w rows X : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400)
    (hX : X < 2 ^ (mkCertMask w rows).bits) :
    dsumChunk2 w (mkCertMask w rows).m2 (mkCertMask w rows).d2 X =
      dsum0 (2 ^ w) (rows * R) X := by
  have hR : R = 2 * 16384 := by decide
  have h2L2 : 2 * (rows * 16384) = rows * R := by rw [hR]; ring
  have hX' : X < 2 ^ (2 * w * (rows * 16384)) := by
    have hb : (mkCertMask w rows).bits = 2 * w * (rows * 16384) := by
      change w * (rows * R) = _; rw [← h2L2]; ring
    rwa [← hb]
  rw [cm_m2_eq w rows hw hrows, cm_d2_eq,
    dsumChunk2_eq_dsum0 w (rows * 16384) X (by omega) (cap_L2 w _ hw (by omega)) hX', h2L2]

theorem cm_dsum4_eq_dsum0 (w rows X : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400)
    (hX : X < 2 ^ (mkCertMask w rows).bits) :
    dsumChunk4 w (mkCertMask w rows).m4 (mkCertMask w rows).d4 X =
      dsum0 (2 ^ w) (rows * R) X := by
  have hR : R = 4 * 8192 := by decide
  have h4L4 : 4 * (rows * 8192) = rows * R := by rw [hR]; ring
  have hX' : X < 2 ^ (4 * w * (rows * 8192)) := by
    have hb : (mkCertMask w rows).bits = 4 * w * (rows * 8192) := by
      change w * (rows * R) = _; rw [← h4L4]; ring
    rwa [← hb]
  rw [cm_m4_eq w rows hw hrows, cm_d4_eq,
    dsumChunk4_eq w (rows * 8192) X (by omega) (cap_L4 w _ hw (by omega)) hX', h4L4]

end BandFastA5
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA6
open Finset T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem cm_topM_eq (w rows : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400) :
    (mkCertMask w rows).topM = MulCert.rep w (rows * R) (2 ^ (w - 1)) := by
  have hlsb := cm_lsbM_eq w rows hw hrows
  have htop : (mkCertMask w rows).topM = Nat.shiftLeft (mkCertMask w rows).lsbM (w - 1) := rfl
  rw [htop, hlsb]
  change (MulCert.rep w (rows * R) 1) <<< (w - 1) = _
  rw [Nat.shiftLeft_eq, MulCert.rep_eq w (rows * R) 1 (by omega),
    MulCert.rep_eq w (rows * R) (2 ^ (w - 1)) (by omega), MulCert.word_mul_right]
  exact MulCert.word_congr _ _ (fun _ _ => by ring)

end BandFastA6
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA7
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem packWin16_id_slice2 (chunkLanes startLane nLanes cA cB : ℕ) :
    packWin16 36 36 0 false nLanes (slice2ChunksW 36 chunkLanes startLane nLanes cA cB) =
      (true, slice2ChunksW 36 chunkLanes startLane nLanes cA cB) := by
  rw [packWin16_id_eq, land_onesMask_of_lt _ _ (slice2ChunksW_lt 36 chunkLanes startLane nLanes cA cB)]

end BandFastA7
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastB
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand4Fast (c1_0 c1_1 : ℕ) : S2Band4Out :=
  computeBand4Fast_aux c1_0 c1_1

end BandFastB
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastB2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem b2_split_eq_aux (c0 c1 c2 c3 : ℕ) :
    computeBand2_finPack c0 (computeBand2_k2Pack c0 c1 c2 c3).base.ok
      (computeBand2_k4Pack (computeBand2_k2Pack c0 c1 c2 c3)).base
      (computeBand2_k5Pack c0 c1 c2 (computeBand2_k4Pack (computeBand2_k2Pack c0 c1 c2 c3))) =
    computeBand2Fast_aux c0 c1 c2 c3 := rfl

end BandFastB2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastC
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def computeBand1_k2Fast (cm400 cm353 : S2CertMask) (d : S2B1H1_400) (r : S2B1H1_rem) : S2B1H2DOut :=
  let a := computeBand1_m2AFast cm400 d
  let b := computeBand1_m2BFast cm400 cm353 d r
  let lo := computeBand1_h2LoFast cm400 a b
  let hi := computeBand1_h2HiFast cm400 cm353 a b
  { base :=
      { ok := a.ok && b.ok && lo.1 && hi.1
        h0 := lo.2.1.1, h1 := lo.2.2.1.1, h2 := lo.2.2.2.1.1
        h3 := lo.2.2.2.2.1.1, h4 := lo.2.2.2.2.2.1
        h5 := hi.2.1.1, h6 := hi.2.2.1, h7 := hi.2.2.2 }
    k0 := lo.2.1, k1 := lo.2.2.1, k2 := lo.2.2.2.1
    k3 := lo.2.2.2.2.1, k4 := lo.2.2.2.2.2, k5 := hi.2.1 }

end BandFastC
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastD2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem b1Aux_inst :
    computeBand1Aux h1_36_0 h1_36_1 h1_36_2 h1_36_3 h1_36_4 h1_36_5 = computeBand1 := by
  unfold computeBand1Aux computeBand1; simp only []
  rw [b1_k2_inst, b1_m3A_inst, b1_m3B_inst, b1_b3_inst]

end BandFastD2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section ExecMat
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
def s1_gate_bar :
    PLift (T784G4.Stage1.baseData.Valid T784G4.Stage1.splitMap ∧ Nat.beq (Nat.land T784G4.Stage1.baseData.h1_2 0) 0 = true) :=
  ⟨⟨T784G4.Stage1.stage1_done_bar.down, s1_sync.down⟩⟩

set_option maxHeartbeats 0 in
def c4h1_0_pack : { x : ℕ // x = gatedVal True.intro c4h1_0_comp } :=
  by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; reduce
    try exact rfl

set_option maxHeartbeats 0 in
def c4h1_1_pack : { x : ℕ // x = gatedVal True.intro c4h1_1_comp } :=
  by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; reduce
    try exact rfl

def c2h1_3_bar : PLift (c2h1_3_pack.val = c2h1_3_comp ∧ Nat.beq (Nat.land c2h1_3_pack.val 0) 0 = true) :=
  ⟨⟨c2h1_3_gate_eq, c2h1_3_sync.down⟩⟩

set_option maxHeartbeats 0 in
def b2_k2_pack : { o : S2B2C4D // o = gatedVal True.intro (computeBand2_k2Pack c2h1_0_pack.val c2h1_1_pack.val c2h1_2_pack.val c2h1_3_pack.val) } :=
  by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; reduce
    try exact rfl

end ExecMat
end T784G4.Stage2

end
