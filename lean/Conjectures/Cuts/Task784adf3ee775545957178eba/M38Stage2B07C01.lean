import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M36Stage2B06C01
import Conjectures.Cuts.Task784adf3ee775545957178eba.M37Stage2B06C02

noncomputable section

namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFastEq
open T784G4.Const
open T784G4.Stage2.FusionBridge
theorem buildDeltaBlkFast_eq (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out) (b : ℕ) :
    buildDeltaBlkFast mkS2FastCtx b1 b2 b4 b = buildDeltaBlkReal mkS2FusionCtx b1 b2 b4 b := by
  have hbd48 : 48 ≤ Nat.add (Nat.add jMin (Nat.mul 65536 b)) 65536 :=
    Nat.le_trans (blk_idx_bounds b).2.2.1 (Nat.le_add_right _ 65536)
  have hU48 : 48 ≤ Nat.add (buildDeltaWins mkS2FusionCtx b1 b2 b4 b).U0 65536 := hbd48
  unfold buildDeltaBlkFast buildDeltaBlkReal
  simp only [buildDeltaWinsFast_eq b1 b2 b4 b, buildDeltaPrevsFast_eq b1 b2 b4 b,
    buildDeltaOddMainFast_eq b1 b2 b4 b, buildDeltaEvenMainFast_eq b1 b2 b4 b,
    buildDeltaPenCurFast_eq b1 b2 b4 b, scalarPenAtFast_eq b1 b2 b4 _ hU48,
    shiftNext1_96_fast_eq]
  rfl

theorem buildDeltaBatchFastAux_eq (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out) :
    ∀ nBlks b0 : ℕ,
      buildDeltaBatchFastAux mkS2FastCtx b1 b2 b4 nBlks b0 =
        buildDeltaBatchAux mkS2FusionCtx b1 b2 b4 nBlks b0 := by
  intro nBlks
  induction nBlks with
  | zero => intro _; rfl
  | succ rem ih =>
    intro b0
    unfold buildDeltaBatchFastAux buildDeltaBatchAux
    rw [buildDeltaBlkFast_eq b1 b2 b4 b0, ih (Nat.add b0 1)]

theorem buildDeltaBatchFast_eq (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out) (nBlks b0 : ℕ) :
    buildDeltaBatchFast b1 b2 b4 nBlks b0 = buildDeltaBatch b1 b2 b4 nBlks b0 :=
  buildDeltaBatchFastAux_eq b1 b2 b4 nBlks b0

end FusionFastEq
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastB
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem computeBand4Fast_eq_of_ok (c1_0 c1_1 : ℕ) (h0 : c1_0 = c4h1_60_0) (h1 : c1_1 = c4h1_60_1)
    (hok : (computeBand4Fast c1_0 c1_1).ok4 = true) :
    computeBand4Fast c1_0 c1_1 = computeBand4 := by
  rw [h0, h1] at hok ⊢
  unfold computeBand4Fast at hok ⊢
  exact (b4Fast_aux_eq_of_ok c4h1_60_0 c4h1_60_1 hok).trans b4Aux_inst

end BandFastB
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastB2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem computeBand2_split_eq_of_ok (c0 c1 c2 c3 : ℕ) (k2 k4 : S2B2C4D) (k5 : S2B2K5)
    (hc0 : c0 = c2h1_48_0) (hc1 : c1 = c2h1_48_1) (hc2 : c2 = c2h1_48_2)
    (hc3 : c3 = Nat.land c2h1_48_3 (onesMask (Nat.mul 48 (Nat.mul 110 R))))
    (hk2 : k2 = computeBand2_k2Pack c0 c1 c2 c3) (hk4 : k4 = computeBand2_k4Pack k2)
    (hk5 : k5 = computeBand2_k5Pack c0 c1 c2 k4)
    (hok : (computeBand2_finPack c0 k2.base.ok k4.base k5).ok2 = true) :
    computeBand2_finPack c0 k2.base.ok k4.base k5 = computeBand2 := by
  subst hk5; subst hk4; subst hk2; rw [b2_split_eq_aux] at hok ⊢
  rw [hc0, hc1, hc2, hc3] at hok ⊢
  exact ((b2Fast_aux_eq_of_ok _ _ _ _ hok).trans (b2Aux_c3_mask _ _ _ _)).trans b2Aux_inst

end BandFastB2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastD2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem b1Fast_aux_eq_of_ok (h0 h1 h2_1 h3 h4 h5 : ℕ)
    (hok : (computeBand1Fast_aux h0 h1 h2_1 h3 h4 h5).ok1 = true) :
    computeBand1Fast_aux h0 h1 h2_1 h3 h4 h5 = computeBand1Aux h0 h1 h2_1 h3 h4 h5 := by
  unfold computeBand1Fast_aux computeBand1_finFast computeBand1_p2Core
    computeBand1_b2Fast computeBand1_b3Fast at hok ⊢
  unfold computeBand1Aux computeBand1_b2 computeBand1_b3Aux; simp only [] at hok ⊢
  simp only [Bool.and_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨hk2_ok, _⟩, _⟩, hh34_ok⟩, hh35_ok⟩, hh36_ok⟩, _⟩, _⟩
  set h2o := computeBand1_k2Fast (mkCertMask 36 400) (mkCertMask 36 353)
    (mkB1H1_400 (mkCertMask 36 400) h0 h1 h2_1 h3 h4 h5)
    (mkB1H1_rem (mkCertMask 36 353) (mkCertMask 36 234) h0 h1 h2_1 h3 h4 h5)
  set m3A := computeBand1_m3AFast (mkCertMask 36 400) (mkB1H2DFrom (mkCertMask 36 234) h2o)
    (mkB1H1_400 (mkCertMask 36 400) h0 h1 h2_1 h3 h4 h5)
  set m3B := computeBand1_m3BFast (mkCertMask 36 400) (mkCertMask 36 234)
    (repBin 72 (Nat.mul 234 R) (onesMask 36)) (mkB1H2DFrom (mkCertMask 36 234) h2o)
    (mkB1H1_400 (mkCertMask 36 400) h0 h1 h2_1 h3 h4 h5)
    (mkB1H1_rem (mkCertMask 36 353) (mkCertMask 36 234) h0 h1 h2_1 h3 h4 h5)
  have hk2 := b1_k2Fast_spec h0 h1 h2_1 h3 h4 h5 hk2_ok
  rcases hk2 with ⟨hk2b, k0a, k0b, k0c, k1a, k1b, k1c, k2a, k2b, k2c, k3a, k3b, k3c, k4a, k4b, k4c, k5a, k5b, k5c⟩
  have hm3A := b1_m3AFast_spec h2o h0 h1 h2_1 h3 h4 h5 ⟨k0a, k0b, k0c⟩ ⟨k1a, k1b, k1c⟩ ⟨k2a, k2b, k2c⟩ ⟨k3a, k3b, k3c⟩ ⟨k4a, k4b, k4c⟩
  rcases hm3A with ⟨hm3A_eq, a04, a13, a22, a31, a40, a05, a14, a23, b04, b13, b22, b31, b40⟩
  have hm3B := b1_m3BFast_spec h2o h0 h1 h2_1 h3 h4 h5 ⟨k3a, k3b, k3c⟩ ⟨k4a, k4b, k4c⟩ ⟨k5a, k5b, k5c⟩
  rcases hm3B with ⟨hb_ok, hb32, hb41, hb50, lb32, lb41, lb50, hb15, lb15, hb24, lb24, hb33, lb33, hb42, lb42, hb51, lb51, hb60, lb60⟩
  have hh34 : computeBand1_h3_4Fast (mkCertMask 36 400) m3A = computeBand1_h3_4 m3A := by
    unfold computeBand1_h3_4Fast at hh34_ok ⊢; unfold computeBand1_h3_4; simp only [] at hh34_ok ⊢
    simp only [Bool.and_eq_true] at hh34_ok
    have q1 := certAddClean3_of_ok 36 400 _ _ (by norm_num) (by norm_num) a04 a13 hh34_ok.1.1.1
    have q2 := certAddClean3_of_ok 36 400 _ _ (by norm_num) (by norm_num) q1.2.1 a22 hh34_ok.1.1.2
    have q3 := certAddClean3_of_ok 36 400 _ _ (by norm_num) (by norm_num) q2.2.1 a31 hh34_ok.1.2
    have q4 := certAddClean3_of_ok 36 400 _ _ (by norm_num) (by norm_num) q3.2.1 a40 hh34_ok.2
    rw [q4.1, q3.1, q2.1, q1.1]
  have hh35 : computeBand1_h3_5Fast (mkCertMask 36 400) m3A m3B = computeBand1_h3_5 m3A (computeBand1_m3BAux h2o.base h0 h1 h2_1 h3 h4 h5) := by
    unfold computeBand1_h3_5Fast at hh35_ok ⊢; unfold computeBand1_h3_5; simp only [] at hh35_ok ⊢
    simp only [Bool.and_eq_true] at hh35_ok
    rcases hh35_ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩, o8⟩, o9⟩, o10⟩
    have q1 := certAddClean3_of_ok 36 400 _ _ (by norm_num) (by norm_num) b04 b13 o1
    have q2 := certAddClean3_of_ok 36 400 _ _ (by norm_num) (by norm_num) q1.2.1 b22 o2
    have q3 := certAddClean3_of_ok 36 400 _ _ (by norm_num) (by norm_num) q2.2.1 b31 o3
    have q4 := certAddClean3_of_ok 36 400 _ _ (by norm_num) (by norm_num) q3.2.1 b40 o4
    have q5 := certAddClean3_of_ok 36 400 _ _ (by norm_num) (by norm_num) q4.2.1 a05 o5
    have q6 := certAddClean3_of_ok 36 400 _ _ (by norm_num) (by norm_num) q5.2.1 a14 o6
    have q7 := certAddClean3_of_ok 36 400 _ _ (by norm_num) (by norm_num) q6.2.1 a23 o7
    have q8 := certAddClean3_of_ok 36 400 _ _ (by norm_num) (by norm_num) q7.2.1 lb32 o8
    have q9 := certAddClean3_of_ok 36 400 _ _ (by norm_num) (by norm_num) q8.2.1 lb41 o9
    have q10 := certAddClean3_of_ok 36 400 _ _ (by norm_num) (by norm_num) q9.2.1 lb50 o10
    rw [q10.1, q9.1, q8.1, q7.1, q6.1, q5.1, q4.1, q3.1, q2.1, q1.1, hb32, hb41, hb50]
  have hh36 : computeBand1_h3_6Fast (mkCertMask 36 234) m3A m3B = computeBand1_h3_6 m3A (computeBand1_m3BAux h2o.base h0 h1 h2_1 h3 h4 h5) := by
    unfold computeBand1_h3_6Fast at hh36_ok ⊢; unfold computeBand1_h3_6; simp only [] at hh36_ok ⊢
    simp only [Bool.and_eq_true] at hh36_ok
    rcases hh36_ok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩, o8⟩, o9⟩, o10⟩, o11⟩
    have q1 := certAddMask3_of_ok 36 234 _ _ (by norm_num) (by norm_num) o1
    have q2 := certAddMaskR3_of_ok 36 234 _ _ (by norm_num) (by norm_num) q1.2 o2
    have q3 := certAddMaskR3_of_ok 36 234 _ _ (by norm_num) (by norm_num) q2.2 o3
    have q4 := certAddMaskR3_of_ok 36 234 _ _ (by norm_num) (by norm_num) q3.2 o4
    have q5 := certAddMaskR3_of_ok 36 234 _ _ (by norm_num) (by norm_num) q4.2 o5
    have q6 := certAddClean3_of_ok 36 234 _ _ (by norm_num) (by norm_num) q5.2 lb15 o6
    have q7 := certAddClean3_of_ok 36 234 _ _ (by norm_num) (by norm_num) q6.2.1 lb24 o7
    have q8 := certAddClean3_of_ok 36 234 _ _ (by norm_num) (by norm_num) q7.2.1 lb33 o8
    have q9 := certAddClean3_of_ok 36 234 _ _ (by norm_num) (by norm_num) q8.2.1 lb42 o9
    have q10 := certAddClean3_of_ok 36 234 _ _ (by norm_num) (by norm_num) q9.2.1 lb51 o10
    have q11 := certAddClean3_of_ok 36 234 _ _ (by norm_num) (by norm_num) q10.2.1 lb60 o11
    rw [q11.1, q10.1, q9.1, q8.1, q7.1, q6.1, q5.1, q4.1, q3.1, q2.1, q1.1,
      hb32, hb41, hb50, hb15, hb24, hb33, hb42, hb51, hb60]
  simp only [pqWordWH_36_400, baseRamp48_land49_eq, packWin16Tree_eq 36 32 0 true winLen1 _ (by decide), packWin16_id_slice2]
  simp only [m3A, m3B, h2o] at hh34 hh35 hh36 hb_ok hm3A_eq hk2b ⊢; rw [hh34, hh35, hh36, hb_ok, hm3A_eq, hk2b]

theorem computeBand1_split_eq_of_ok (h0 h1 h2 h3 h4 h5 : ℕ)
    (h2o : S2B1H2DOut) (h3o : S2B1H3Out)
    (hh0 : h0 = h1_36_0) (hh1 : h1 = h1_36_1) (hh2 : h2 = h1_36_2)
    (hh3 : h3 = h1_36_3) (hh4 : h4 = h1_36_4) (hh5 : h5 = h1_36_5)
    (hh2o : h2o = computeBand1_k2Pack h0 h1 h2 h3 h4 h5)
    (hh3o : h3o = computeBand1_k3Pack h0 h1 h2 h3 h4 h5 h2o)
    (hok : (computeBand1_finPack h0 h1 h2 h3 h2o.base h3o).ok1 = true) :
    computeBand1_finPack h0 h1 h2 h3 h2o.base h3o = computeBand1 := by
  subst hh3o; subst hh2o; rw [b1_split_eq_aux] at hok ⊢
  rw [hh0, hh1, hh2, hh3, hh4, hh5] at hok ⊢
  exact (b1Fast_aux_eq_of_ok h1_36_0 h1_36_1 h1_36_2 h1_36_3 h1_36_4 h1_36_5 hok).trans b1Aux_inst

end BandFastD2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section ExecMat
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
theorem b4_pack_eq : b4_pack.val = computeBand4 := by
  have heq : b4_pack.val = (computeBand4Fast c4h1_0_pack.val c4h1_1_pack.val) :=
    b4_pack.property.trans (gatedVal_eq True.intro (computeBand4Fast c4h1_0_pack.val c4h1_1_pack.val))
  have hok : (computeBand4Fast c4h1_0_pack.val c4h1_1_pack.val).ok4 = true := heq ▸ b4_ok
  exact heq.trans (computeBand4Fast_eq_of_ok _ _ c4h1_0_pack_eq c4h1_1_pack_eq hok)

theorem b4_sound : Band4Sound b4_pack.val := by
  have hok : computeBand4.ok4 = true := by rw [← b4_pack_eq]; exact b4_ok
  rw [b4_pack_eq]
  exact computeBand4_sound hok

def b4_bar : PLift (B4OkProp ∧ Band4Sound b4_pack.val) :=
  ⟨⟨b4_sync.down, b4_sound⟩⟩

theorem c2h1_3_pack_eq : c2h1_3_pack.val = Nat.land c2h1_48_3 (onesMask (Nat.mul 48 (Nat.mul 110 R))) :=
  c2h1_3_gate_eq.trans c2h1_3_comp_eq

theorem b2_pack_eq : b2_pack.val = computeBand2 := by
  have heq : b2_pack.val = (computeBand2_finPack c2h1_0_pack.val b2_k2_pack.val.base.ok b2_k4_pack.val.base b2_k5_pack.val) :=
    b2_pack.property.trans (gatedVal_eq True.intro (computeBand2_finPack c2h1_0_pack.val b2_k2_pack.val.base.ok b2_k4_pack.val.base b2_k5_pack.val))
  have hok : (computeBand2_finPack c2h1_0_pack.val b2_k2_pack.val.base.ok b2_k4_pack.val.base b2_k5_pack.val).ok2 = true := heq ▸ b2_ok
  exact heq.trans (computeBand2_split_eq_of_ok _ _ _ _ _ _ _ c2h1_0_pack_eq c2h1_1_pack_eq c2h1_2_pack_eq c2h1_3_pack_eq b2_k2_pack_eq b2_k4_pack_eq b2_k5_pack_eq hok)

theorem b2_sound : Band2Sound b2_pack.val := by
  have hok : computeBand2.ok2 = true := by rw [← b2_pack_eq]; exact b2_ok
  rw [b2_pack_eq]
  exact computeBand2_sound hok

def b2_bar : PLift (B2OkProp ∧ Band2Sound b2_pack.val) :=
  ⟨⟨b2_sync.down, b2_sound⟩⟩

theorem h1_36_0_pack_eq : h1_36_0_pack.val = h1_36_0 :=
  (h1_36_0_pack.property.trans (gatedVal_eq True.intro h1_36_0_comp)).trans h1_36_0_comp_eq

def h1_36_0_bar : PLift (h1_36_0_pack.val = h1_36_0 ∧ Nat.beq (Nat.land h1_36_0_pack.val 0) 0 = true) :=
  ⟨⟨h1_36_0_pack_eq, h1_36_0_sync.down⟩⟩

theorem h1_36_1_pack_eq : h1_36_1_pack.val = h1_36_1 :=
  (h1_36_1_pack.property.trans (gatedVal_eq True.intro h1_36_1_comp)).trans h1_36_1_comp_eq

def h1_36_1_bar : PLift (h1_36_1_pack.val = h1_36_1 ∧ Nat.beq (Nat.land h1_36_1_pack.val 0) 0 = true) :=
  ⟨⟨h1_36_1_pack_eq, h1_36_1_sync.down⟩⟩

theorem h1_36_2_pack_eq : h1_36_2_pack.val = h1_36_2 :=
  (h1_36_2_pack.property.trans (gatedVal_eq True.intro h1_36_2_comp)).trans h1_36_2_comp_eq

def h1_36_2_bar : PLift (h1_36_2_pack.val = h1_36_2 ∧ Nat.beq (Nat.land h1_36_2_pack.val 0) 0 = true) :=
  ⟨⟨h1_36_2_pack_eq, h1_36_2_sync.down⟩⟩

theorem h1_36_3_pack_eq : h1_36_3_pack.val = h1_36_3 :=
  (h1_36_3_pack.property.trans (gatedVal_eq True.intro h1_36_3_comp)).trans h1_36_3_comp_eq

def h1_36_3_bar : PLift (h1_36_3_pack.val = h1_36_3 ∧ Nat.beq (Nat.land h1_36_3_pack.val 0) 0 = true) :=
  ⟨⟨h1_36_3_pack_eq, h1_36_3_sync.down⟩⟩

theorem h1_36_4_pack_eq : h1_36_4_pack.val = h1_36_4 :=
  (h1_36_4_pack.property.trans (gatedVal_eq True.intro h1_36_4_comp)).trans h1_36_4_comp_eq

def h1_36_4_bar : PLift (h1_36_4_pack.val = h1_36_4 ∧ Nat.beq (Nat.land h1_36_4_pack.val 0) 0 = true) :=
  ⟨⟨h1_36_4_pack_eq, h1_36_4_sync.down⟩⟩

theorem h1_36_5_pack_eq : h1_36_5_pack.val = h1_36_5 :=
  (h1_36_5_pack.property.trans (gatedVal_eq True.intro h1_36_5_comp)).trans h1_36_5_comp_eq

def h1_36_5_bar : PLift (h1_36_5_pack.val = h1_36_5 ∧ Nat.beq (Nat.land h1_36_5_pack.val 0) 0 = true) :=
  ⟨⟨h1_36_5_pack_eq, h1_36_5_sync.down⟩⟩

theorem b1_ok : B1OkProp := b1_sync.down

theorem b1_pack_eq : b1_pack.val = computeBand1 := by
  have heq : b1_pack.val = (computeBand1_finPack h1_36_0_pack.val h1_36_1_pack.val h1_36_2_pack.val h1_36_3_pack.val b1_k2_pack.val.base b1_k3_pack.val) :=
    b1_pack.property.trans (gatedVal_eq True.intro (computeBand1_finPack h1_36_0_pack.val h1_36_1_pack.val h1_36_2_pack.val h1_36_3_pack.val b1_k2_pack.val.base b1_k3_pack.val))
  have hok : (computeBand1_finPack h1_36_0_pack.val h1_36_1_pack.val h1_36_2_pack.val h1_36_3_pack.val b1_k2_pack.val.base b1_k3_pack.val).ok1 = true := heq ▸ b1_ok
  exact heq.trans (computeBand1_split_eq_of_ok _ _ _ _ _ _ _ _ h1_36_0_pack_eq h1_36_1_pack_eq h1_36_2_pack_eq h1_36_3_pack_eq h1_36_4_pack_eq h1_36_5_pack_eq b1_k2_pack_eq b1_k3_pack_eq hok)

theorem b1_sound : Band1Sound b1_pack.val := by
  have hok : computeBand1.ok1 = true := by rw [← b1_pack_eq]; exact b1_ok
  rw [b1_pack_eq]
  exact computeBand1_sound hok

def b1_bar : PLift (B1OkProp ∧ Band1Sound b1_pack.val) :=
  ⟨⟨b1_sync.down, b1_sound⟩⟩

end ExecMat
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section WaveExec
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
theorem _dbf_eq : _DBF = buildDeltaBlkFast mkS2FastCtx computeBand1 computeBand2 computeBand4 := by
  unfold _DBF
  have h0 : buildDeltaBlkFast cachedFastCtx.val = buildDeltaBlkFast mkS2FastCtx :=
    congrArg buildDeltaBlkFast cachedFastCtx_eq
  have h1 : buildDeltaBlkFast cachedFastCtx.val b1_pack.val = buildDeltaBlkFast mkS2FastCtx computeBand1 :=
    (congrFun h0 b1_pack.val).trans (congrArg (buildDeltaBlkFast mkS2FastCtx) b1_pack_eq)
  have h2 : buildDeltaBlkFast cachedFastCtx.val b1_pack.val b2_pack.val =
      buildDeltaBlkFast mkS2FastCtx computeBand1 computeBand2 :=
    (congrFun h1 b2_pack.val).trans (congrArg (buildDeltaBlkFast mkS2FastCtx computeBand1) b2_pack_eq)
  exact (congrFun h2 b4_pack.val).trans
    (congrArg (buildDeltaBlkFast mkS2FastCtx computeBand1 computeBand2) b4_pack_eq)
theorem _dbr {P : Prop} (h : P) (b : ℕ) (p : { q : Bool × ℕ // q = gatedVal h (_DBF b) }) :
    p.val = _DBR b :=
  (p.property.trans (gatedVal_eq h (_DBF b))).trans
    ((congrFun _dbf_eq b).trans (buildDeltaBlkFast_eq computeBand1 computeBand2 computeBand4 b))

set_option maxHeartbeats 0 in
def db0 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 0) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db0_ok : db0.val.1 = true := by decide
theorem db0_r : db0.val = _DBR 0 := _dbr _ 0 db0
set_option maxHeartbeats 0 in
def db1 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 1) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db1_ok : db1.val.1 = true := by decide
theorem db1_r : db1.val = _DBR 1 := _dbr _ 1 db1
set_option maxHeartbeats 0 in
def db2 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 2) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db2_ok : db2.val.1 = true := by decide
theorem db2_r : db2.val = _DBR 2 := _dbr _ 2 db2
set_option maxHeartbeats 0 in
def db3 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 3) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db3_ok : db3.val.1 = true := by decide
theorem db3_r : db3.val = _DBR 3 := _dbr _ 3 db3
set_option maxHeartbeats 0 in
def db4 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 4) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db4_ok : db4.val.1 = true := by decide
theorem db4_r : db4.val = _DBR 4 := _dbr _ 4 db4
set_option maxHeartbeats 0 in
def db5 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 5) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db5_ok : db5.val.1 = true := by decide
theorem db5_r : db5.val = _DBR 5 := _dbr _ 5 db5
def dw00_s : PLift (db5.val.1 = true) := ⟨by decide +kernel⟩
def dw00_b : PLift (db0.val.1 = true ∧ db1.val.1 = true ∧ db2.val.1 = true ∧ db3.val.1 = true ∧ db4.val.1 = true ∧ db5.val.1 = true ∧ db0.val = _DBR 0 ∧ db1.val = _DBR 1 ∧ db2.val = _DBR 2 ∧ db3.val = _DBR 3 ∧ db4.val = _DBR 4 ∧ db5.val = _DBR 5 ∧ db5.val.1 = true) := ⟨⟨db0_ok, db1_ok, db2_ok, db3_ok, db4_ok, db5_ok, db0_r, db1_r, db2_r, db3_r, db4_r, db5_r, dw00_s.down⟩⟩

set_option maxHeartbeats 0 in
def db6 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 6) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db6_ok : db6.val.1 = true := by decide
theorem db6_r : db6.val = _DBR 6 := _dbr _ 6 db6
set_option maxHeartbeats 0 in
def db7 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 7) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db7_ok : db7.val.1 = true := by decide
theorem db7_r : db7.val = _DBR 7 := _dbr _ 7 db7
set_option maxHeartbeats 0 in
def db8 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 8) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db8_ok : db8.val.1 = true := by decide
theorem db8_r : db8.val = _DBR 8 := _dbr _ 8 db8
set_option maxHeartbeats 0 in
def db9 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 9) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db9_ok : db9.val.1 = true := by decide
theorem db9_r : db9.val = _DBR 9 := _dbr _ 9 db9
set_option maxHeartbeats 0 in
def db10 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 10) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db10_ok : db10.val.1 = true := by decide
theorem db10_r : db10.val = _DBR 10 := _dbr _ 10 db10
set_option maxHeartbeats 0 in
def db11 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 11) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db11_ok : db11.val.1 = true := by decide
theorem db11_r : db11.val = _DBR 11 := _dbr _ 11 db11
def dw01_s : PLift (db11.val.1 = true) := ⟨by decide +kernel⟩
def dw01_b : PLift (db6.val.1 = true ∧ db7.val.1 = true ∧ db8.val.1 = true ∧ db9.val.1 = true ∧ db10.val.1 = true ∧ db11.val.1 = true ∧ db6.val = _DBR 6 ∧ db7.val = _DBR 7 ∧ db8.val = _DBR 8 ∧ db9.val = _DBR 9 ∧ db10.val = _DBR 10 ∧ db11.val = _DBR 11 ∧ db11.val.1 = true) := ⟨⟨db6_ok, db7_ok, db8_ok, db9_ok, db10_ok, db11_ok, db6_r, db7_r, db8_r, db9_r, db10_r, db11_r, dw01_s.down⟩⟩

set_option maxHeartbeats 0 in
def db12 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 12) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db12_ok : db12.val.1 = true := by decide
theorem db12_r : db12.val = _DBR 12 := _dbr _ 12 db12
set_option maxHeartbeats 0 in
def db13 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 13) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db13_ok : db13.val.1 = true := by decide
theorem db13_r : db13.val = _DBR 13 := _dbr _ 13 db13
set_option maxHeartbeats 0 in
def db14 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 14) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db14_ok : db14.val.1 = true := by decide
theorem db14_r : db14.val = _DBR 14 := _dbr _ 14 db14
set_option maxHeartbeats 0 in
def db15 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 15) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db15_ok : db15.val.1 = true := by decide
theorem db15_r : db15.val = _DBR 15 := _dbr _ 15 db15
set_option maxHeartbeats 0 in
def db16 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 16) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db16_ok : db16.val.1 = true := by decide
theorem db16_r : db16.val = _DBR 16 := _dbr _ 16 db16
set_option maxHeartbeats 0 in
def db17 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 17) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db17_ok : db17.val.1 = true := by decide
theorem db17_r : db17.val = _DBR 17 := _dbr _ 17 db17
def dw02_s : PLift (db17.val.1 = true) := ⟨by decide +kernel⟩
def dw02_b : PLift (db12.val.1 = true ∧ db13.val.1 = true ∧ db14.val.1 = true ∧ db15.val.1 = true ∧ db16.val.1 = true ∧ db17.val.1 = true ∧ db12.val = _DBR 12 ∧ db13.val = _DBR 13 ∧ db14.val = _DBR 14 ∧ db15.val = _DBR 15 ∧ db16.val = _DBR 16 ∧ db17.val = _DBR 17 ∧ db17.val.1 = true) := ⟨⟨db12_ok, db13_ok, db14_ok, db15_ok, db16_ok, db17_ok, db12_r, db13_r, db14_r, db15_r, db16_r, db17_r, dw02_s.down⟩⟩

set_option maxHeartbeats 0 in
def db18 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 18) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db18_ok : db18.val.1 = true := by decide
theorem db18_r : db18.val = _DBR 18 := _dbr _ 18 db18
set_option maxHeartbeats 0 in
def db19 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 19) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db19_ok : db19.val.1 = true := by decide
theorem db19_r : db19.val = _DBR 19 := _dbr _ 19 db19
set_option maxHeartbeats 0 in
def db20 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 20) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db20_ok : db20.val.1 = true := by decide
theorem db20_r : db20.val = _DBR 20 := _dbr _ 20 db20
set_option maxHeartbeats 0 in
def db21 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 21) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db21_ok : db21.val.1 = true := by decide
theorem db21_r : db21.val = _DBR 21 := _dbr _ 21 db21
set_option maxHeartbeats 0 in
def db22 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 22) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db22_ok : db22.val.1 = true := by decide
theorem db22_r : db22.val = _DBR 22 := _dbr _ 22 db22
set_option maxHeartbeats 0 in
def db23 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 23) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db23_ok : db23.val.1 = true := by decide
theorem db23_r : db23.val = _DBR 23 := _dbr _ 23 db23
def dw03_s : PLift (db23.val.1 = true) := ⟨by decide +kernel⟩
def dw03_b : PLift (db18.val.1 = true ∧ db19.val.1 = true ∧ db20.val.1 = true ∧ db21.val.1 = true ∧ db22.val.1 = true ∧ db23.val.1 = true ∧ db18.val = _DBR 18 ∧ db19.val = _DBR 19 ∧ db20.val = _DBR 20 ∧ db21.val = _DBR 21 ∧ db22.val = _DBR 22 ∧ db23.val = _DBR 23 ∧ db23.val.1 = true) := ⟨⟨db18_ok, db19_ok, db20_ok, db21_ok, db22_ok, db23_ok, db18_r, db19_r, db20_r, db21_r, db22_r, db23_r, dw03_s.down⟩⟩

set_option maxHeartbeats 0 in
def db24 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 24) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db24_ok : db24.val.1 = true := by decide
theorem db24_r : db24.val = _DBR 24 := _dbr _ 24 db24
set_option maxHeartbeats 0 in
def db25 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 25) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db25_ok : db25.val.1 = true := by decide
theorem db25_r : db25.val = _DBR 25 := _dbr _ 25 db25
set_option maxHeartbeats 0 in
def db26 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 26) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db26_ok : db26.val.1 = true := by decide
theorem db26_r : db26.val = _DBR 26 := _dbr _ 26 db26
set_option maxHeartbeats 0 in
def db27 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 27) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db27_ok : db27.val.1 = true := by decide
theorem db27_r : db27.val = _DBR 27 := _dbr _ 27 db27
set_option maxHeartbeats 0 in
def db28 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 28) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db28_ok : db28.val.1 = true := by decide
theorem db28_r : db28.val = _DBR 28 := _dbr _ 28 db28
set_option maxHeartbeats 0 in
def db29 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 29) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db29_ok : db29.val.1 = true := by decide
theorem db29_r : db29.val = _DBR 29 := _dbr _ 29 db29
def dw04_s : PLift (db29.val.1 = true) := ⟨by decide +kernel⟩
def dw04_b : PLift (db24.val.1 = true ∧ db25.val.1 = true ∧ db26.val.1 = true ∧ db27.val.1 = true ∧ db28.val.1 = true ∧ db29.val.1 = true ∧ db24.val = _DBR 24 ∧ db25.val = _DBR 25 ∧ db26.val = _DBR 26 ∧ db27.val = _DBR 27 ∧ db28.val = _DBR 28 ∧ db29.val = _DBR 29 ∧ db29.val.1 = true) := ⟨⟨db24_ok, db25_ok, db26_ok, db27_ok, db28_ok, db29_ok, db24_r, db25_r, db26_r, db27_r, db28_r, db29_r, dw04_s.down⟩⟩

set_option maxHeartbeats 0 in
def db30 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 30) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db30_ok : db30.val.1 = true := by decide
theorem db30_r : db30.val = _DBR 30 := _dbr _ 30 db30
set_option maxHeartbeats 0 in
def db31 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 31) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db31_ok : db31.val.1 = true := by decide
theorem db31_r : db31.val = _DBR 31 := _dbr _ 31 db31
set_option maxHeartbeats 0 in
def db32 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 32) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db32_ok : db32.val.1 = true := by decide
theorem db32_r : db32.val = _DBR 32 := _dbr _ 32 db32
set_option maxHeartbeats 0 in
def db33 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 33) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db33_ok : db33.val.1 = true := by decide
theorem db33_r : db33.val = _DBR 33 := _dbr _ 33 db33
set_option maxHeartbeats 0 in
def db34 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 34) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db34_ok : db34.val.1 = true := by decide
theorem db34_r : db34.val = _DBR 34 := _dbr _ 34 db34
set_option maxHeartbeats 0 in
def db35 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 35) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db35_ok : db35.val.1 = true := by decide
theorem db35_r : db35.val = _DBR 35 := _dbr _ 35 db35
def dw05_s : PLift (db35.val.1 = true) := ⟨by decide +kernel⟩
def dw05_b : PLift (db30.val.1 = true ∧ db31.val.1 = true ∧ db32.val.1 = true ∧ db33.val.1 = true ∧ db34.val.1 = true ∧ db35.val.1 = true ∧ db30.val = _DBR 30 ∧ db31.val = _DBR 31 ∧ db32.val = _DBR 32 ∧ db33.val = _DBR 33 ∧ db34.val = _DBR 34 ∧ db35.val = _DBR 35 ∧ db35.val.1 = true) := ⟨⟨db30_ok, db31_ok, db32_ok, db33_ok, db34_ok, db35_ok, db30_r, db31_r, db32_r, db33_r, db34_r, db35_r, dw05_s.down⟩⟩

set_option maxHeartbeats 0 in
def db36 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 36) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db36_ok : db36.val.1 = true := by decide
theorem db36_r : db36.val = _DBR 36 := _dbr _ 36 db36
set_option maxHeartbeats 0 in
def db37 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 37) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db37_ok : db37.val.1 = true := by decide
theorem db37_r : db37.val = _DBR 37 := _dbr _ 37 db37
set_option maxHeartbeats 0 in
def db38 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 38) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db38_ok : db38.val.1 = true := by decide
theorem db38_r : db38.val = _DBR 38 := _dbr _ 38 db38
set_option maxHeartbeats 0 in
def db39 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 39) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db39_ok : db39.val.1 = true := by decide
theorem db39_r : db39.val = _DBR 39 := _dbr _ 39 db39
set_option maxHeartbeats 0 in
def db40 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 40) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db40_ok : db40.val.1 = true := by decide
theorem db40_r : db40.val = _DBR 40 := _dbr _ 40 db40
set_option maxHeartbeats 0 in
def db41 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 41) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db41_ok : db41.val.1 = true := by decide
theorem db41_r : db41.val = _DBR 41 := _dbr _ 41 db41
def dw06_s : PLift (db41.val.1 = true) := ⟨by decide +kernel⟩
def dw06_b : PLift (db36.val.1 = true ∧ db37.val.1 = true ∧ db38.val.1 = true ∧ db39.val.1 = true ∧ db40.val.1 = true ∧ db41.val.1 = true ∧ db36.val = _DBR 36 ∧ db37.val = _DBR 37 ∧ db38.val = _DBR 38 ∧ db39.val = _DBR 39 ∧ db40.val = _DBR 40 ∧ db41.val = _DBR 41 ∧ db41.val.1 = true) := ⟨⟨db36_ok, db37_ok, db38_ok, db39_ok, db40_ok, db41_ok, db36_r, db37_r, db38_r, db39_r, db40_r, db41_r, dw06_s.down⟩⟩

set_option maxHeartbeats 0 in
def db42 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 42) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db42_ok : db42.val.1 = true := by decide
theorem db42_r : db42.val = _DBR 42 := _dbr _ 42 db42
set_option maxHeartbeats 0 in
def db43 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 43) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db43_ok : db43.val.1 = true := by decide
theorem db43_r : db43.val = _DBR 43 := _dbr _ 43 db43
set_option maxHeartbeats 0 in
def db44 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 44) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db44_ok : db44.val.1 = true := by decide
theorem db44_r : db44.val = _DBR 44 := _dbr _ 44 db44
set_option maxHeartbeats 0 in
def db45 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 45) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db45_ok : db45.val.1 = true := by decide
theorem db45_r : db45.val = _DBR 45 := _dbr _ 45 db45
set_option maxHeartbeats 0 in
def db46 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 46) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db46_ok : db46.val.1 = true := by decide
theorem db46_r : db46.val = _DBR 46 := _dbr _ 46 db46
set_option maxHeartbeats 0 in
def db47 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 47) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db47_ok : db47.val.1 = true := by decide
theorem db47_r : db47.val = _DBR 47 := _dbr _ 47 db47
def dw07_s : PLift (db47.val.1 = true) := ⟨by decide +kernel⟩
def dw07_b : PLift (db42.val.1 = true ∧ db43.val.1 = true ∧ db44.val.1 = true ∧ db45.val.1 = true ∧ db46.val.1 = true ∧ db47.val.1 = true ∧ db42.val = _DBR 42 ∧ db43.val = _DBR 43 ∧ db44.val = _DBR 44 ∧ db45.val = _DBR 45 ∧ db46.val = _DBR 46 ∧ db47.val = _DBR 47 ∧ db47.val.1 = true) := ⟨⟨db42_ok, db43_ok, db44_ok, db45_ok, db46_ok, db47_ok, db42_r, db43_r, db44_r, db45_r, db46_r, db47_r, dw07_s.down⟩⟩

set_option maxHeartbeats 0 in
def db48 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 48) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db48_ok : db48.val.1 = true := by decide
theorem db48_r : db48.val = _DBR 48 := _dbr _ 48 db48
set_option maxHeartbeats 0 in
def db49 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 49) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db49_ok : db49.val.1 = true := by decide
theorem db49_r : db49.val = _DBR 49 := _dbr _ 49 db49
set_option maxHeartbeats 0 in
def db50 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 50) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db50_ok : db50.val.1 = true := by decide
theorem db50_r : db50.val = _DBR 50 := _dbr _ 50 db50
set_option maxHeartbeats 0 in
def db51 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 51) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db51_ok : db51.val.1 = true := by decide
theorem db51_r : db51.val = _DBR 51 := _dbr _ 51 db51
set_option maxHeartbeats 0 in
def db52 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 52) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db52_ok : db52.val.1 = true := by decide
theorem db52_r : db52.val = _DBR 52 := _dbr _ 52 db52
set_option maxHeartbeats 0 in
def db53 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 53) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db53_ok : db53.val.1 = true := by decide
theorem db53_r : db53.val = _DBR 53 := _dbr _ 53 db53
def dw08_s : PLift (db53.val.1 = true) := ⟨by decide +kernel⟩
def dw08_b : PLift (db48.val.1 = true ∧ db49.val.1 = true ∧ db50.val.1 = true ∧ db51.val.1 = true ∧ db52.val.1 = true ∧ db53.val.1 = true ∧ db48.val = _DBR 48 ∧ db49.val = _DBR 49 ∧ db50.val = _DBR 50 ∧ db51.val = _DBR 51 ∧ db52.val = _DBR 52 ∧ db53.val = _DBR 53 ∧ db53.val.1 = true) := ⟨⟨db48_ok, db49_ok, db50_ok, db51_ok, db52_ok, db53_ok, db48_r, db49_r, db50_r, db51_r, db52_r, db53_r, dw08_s.down⟩⟩

set_option maxHeartbeats 0 in
def db54 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 54) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db54_ok : db54.val.1 = true := by decide
theorem db54_r : db54.val = _DBR 54 := _dbr _ 54 db54
set_option maxHeartbeats 0 in
def db55 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 55) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db55_ok : db55.val.1 = true := by decide
theorem db55_r : db55.val = _DBR 55 := _dbr _ 55 db55
set_option maxHeartbeats 0 in
def db56 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 56) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db56_ok : db56.val.1 = true := by decide
theorem db56_r : db56.val = _DBR 56 := _dbr _ 56 db56
set_option maxHeartbeats 0 in
def db57 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 57) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db57_ok : db57.val.1 = true := by decide
theorem db57_r : db57.val = _DBR 57 := _dbr _ 57 db57
set_option maxHeartbeats 0 in
def db58 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 58) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db58_ok : db58.val.1 = true := by decide
theorem db58_r : db58.val = _DBR 58 := _dbr _ 58 db58
set_option maxHeartbeats 0 in
def db59 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 59) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db59_ok : db59.val.1 = true := by decide
theorem db59_r : db59.val = _DBR 59 := _dbr _ 59 db59
def dw09_s : PLift (db59.val.1 = true) := ⟨by decide +kernel⟩
def dw09_b : PLift (db54.val.1 = true ∧ db55.val.1 = true ∧ db56.val.1 = true ∧ db57.val.1 = true ∧ db58.val.1 = true ∧ db59.val.1 = true ∧ db54.val = _DBR 54 ∧ db55.val = _DBR 55 ∧ db56.val = _DBR 56 ∧ db57.val = _DBR 57 ∧ db58.val = _DBR 58 ∧ db59.val = _DBR 59 ∧ db59.val.1 = true) := ⟨⟨db54_ok, db55_ok, db56_ok, db57_ok, db58_ok, db59_ok, db54_r, db55_r, db56_r, db57_r, db58_r, db59_r, dw09_s.down⟩⟩

set_option maxHeartbeats 0 in
def db60 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 60) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db60_ok : db60.val.1 = true := by decide
theorem db60_r : db60.val = _DBR 60 := _dbr _ 60 db60
set_option maxHeartbeats 0 in
def db61 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 61) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db61_ok : db61.val.1 = true := by decide
theorem db61_r : db61.val = _DBR 61 := _dbr _ 61 db61
set_option maxHeartbeats 0 in
def db62 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 62) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db62_ok : db62.val.1 = true := by decide
theorem db62_r : db62.val = _DBR 62 := _dbr _ 62 db62
set_option maxHeartbeats 0 in
def db63 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 63) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db63_ok : db63.val.1 = true := by decide
theorem db63_r : db63.val = _DBR 63 := _dbr _ 63 db63
set_option maxHeartbeats 0 in
def db64 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 64) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db64_ok : db64.val.1 = true := by decide
theorem db64_r : db64.val = _DBR 64 := _dbr _ 64 db64
set_option maxHeartbeats 0 in
def db65 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 65) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db65_ok : db65.val.1 = true := by decide
theorem db65_r : db65.val = _DBR 65 := _dbr _ 65 db65
def dw10_s : PLift (db65.val.1 = true) := ⟨by decide +kernel⟩
def dw10_b : PLift (db60.val.1 = true ∧ db61.val.1 = true ∧ db62.val.1 = true ∧ db63.val.1 = true ∧ db64.val.1 = true ∧ db65.val.1 = true ∧ db60.val = _DBR 60 ∧ db61.val = _DBR 61 ∧ db62.val = _DBR 62 ∧ db63.val = _DBR 63 ∧ db64.val = _DBR 64 ∧ db65.val = _DBR 65 ∧ db65.val.1 = true) := ⟨⟨db60_ok, db61_ok, db62_ok, db63_ok, db64_ok, db65_ok, db60_r, db61_r, db62_r, db63_r, db64_r, db65_r, dw10_s.down⟩⟩

set_option maxHeartbeats 0 in
def db66 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 66) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db66_ok : db66.val.1 = true := by decide
theorem db66_r : db66.val = _DBR 66 := _dbr _ 66 db66
set_option maxHeartbeats 0 in
def db67 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 67) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db67_ok : db67.val.1 = true := by decide
theorem db67_r : db67.val = _DBR 67 := _dbr _ 67 db67
set_option maxHeartbeats 0 in
def db68 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 68) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db68_ok : db68.val.1 = true := by decide
theorem db68_r : db68.val = _DBR 68 := _dbr _ 68 db68
set_option maxHeartbeats 0 in
def db69 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 69) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db69_ok : db69.val.1 = true := by decide
theorem db69_r : db69.val = _DBR 69 := _dbr _ 69 db69
set_option maxHeartbeats 0 in
def db70 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 70) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db70_ok : db70.val.1 = true := by decide
theorem db70_r : db70.val = _DBR 70 := _dbr _ 70 db70
set_option maxHeartbeats 0 in
def db71 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 71) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db71_ok : db71.val.1 = true := by decide
theorem db71_r : db71.val = _DBR 71 := _dbr _ 71 db71
def dw11_s : PLift (db71.val.1 = true) := ⟨by decide +kernel⟩
def dw11_b : PLift (db66.val.1 = true ∧ db67.val.1 = true ∧ db68.val.1 = true ∧ db69.val.1 = true ∧ db70.val.1 = true ∧ db71.val.1 = true ∧ db66.val = _DBR 66 ∧ db67.val = _DBR 67 ∧ db68.val = _DBR 68 ∧ db69.val = _DBR 69 ∧ db70.val = _DBR 70 ∧ db71.val = _DBR 71 ∧ db71.val.1 = true) := ⟨⟨db66_ok, db67_ok, db68_ok, db69_ok, db70_ok, db71_ok, db66_r, db67_r, db68_r, db69_r, db70_r, db71_r, dw11_s.down⟩⟩

set_option maxHeartbeats 0 in
def db72 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 72) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db72_ok : db72.val.1 = true := by decide
theorem db72_r : db72.val = _DBR 72 := _dbr _ 72 db72
set_option maxHeartbeats 0 in
def db73 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 73) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db73_ok : db73.val.1 = true := by decide
theorem db73_r : db73.val = _DBR 73 := _dbr _ 73 db73
set_option maxHeartbeats 0 in
def db74 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 74) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db74_ok : db74.val.1 = true := by decide
theorem db74_r : db74.val = _DBR 74 := _dbr _ 74 db74
set_option maxHeartbeats 0 in
def db75 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 75) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db75_ok : db75.val.1 = true := by decide
theorem db75_r : db75.val = _DBR 75 := _dbr _ 75 db75
set_option maxHeartbeats 0 in
def db76 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 76) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db76_ok : db76.val.1 = true := by decide
theorem db76_r : db76.val = _DBR 76 := _dbr _ 76 db76
set_option maxHeartbeats 0 in
def db77 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 77) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db77_ok : db77.val.1 = true := by decide
theorem db77_r : db77.val = _DBR 77 := _dbr _ 77 db77
def dw12_s : PLift (db77.val.1 = true) := ⟨by decide +kernel⟩
def dw12_b : PLift (db72.val.1 = true ∧ db73.val.1 = true ∧ db74.val.1 = true ∧ db75.val.1 = true ∧ db76.val.1 = true ∧ db77.val.1 = true ∧ db72.val = _DBR 72 ∧ db73.val = _DBR 73 ∧ db74.val = _DBR 74 ∧ db75.val = _DBR 75 ∧ db76.val = _DBR 76 ∧ db77.val = _DBR 77 ∧ db77.val.1 = true) := ⟨⟨db72_ok, db73_ok, db74_ok, db75_ok, db76_ok, db77_ok, db72_r, db73_r, db74_r, db75_r, db76_r, db77_r, dw12_s.down⟩⟩

set_option maxHeartbeats 0 in
def db78 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 78) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db78_ok : db78.val.1 = true := by decide
theorem db78_r : db78.val = _DBR 78 := _dbr _ 78 db78
set_option maxHeartbeats 0 in
def db79 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 79) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db79_ok : db79.val.1 = true := by decide
theorem db79_r : db79.val = _DBR 79 := _dbr _ 79 db79
set_option maxHeartbeats 0 in
def db80 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 80) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db80_ok : db80.val.1 = true := by decide
theorem db80_r : db80.val = _DBR 80 := _dbr _ 80 db80
set_option maxHeartbeats 0 in
def db81 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 81) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db81_ok : db81.val.1 = true := by decide
theorem db81_r : db81.val = _DBR 81 := _dbr _ 81 db81
set_option maxHeartbeats 0 in
def db82 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 82) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db82_ok : db82.val.1 = true := by decide
theorem db82_r : db82.val = _DBR 82 := _dbr _ 82 db82
set_option maxHeartbeats 0 in
def db83 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 83) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db83_ok : db83.val.1 = true := by decide
theorem db83_r : db83.val = _DBR 83 := _dbr _ 83 db83
def dw13_s : PLift (db83.val.1 = true) := ⟨by decide +kernel⟩
def dw13_b : PLift (db78.val.1 = true ∧ db79.val.1 = true ∧ db80.val.1 = true ∧ db81.val.1 = true ∧ db82.val.1 = true ∧ db83.val.1 = true ∧ db78.val = _DBR 78 ∧ db79.val = _DBR 79 ∧ db80.val = _DBR 80 ∧ db81.val = _DBR 81 ∧ db82.val = _DBR 82 ∧ db83.val = _DBR 83 ∧ db83.val.1 = true) := ⟨⟨db78_ok, db79_ok, db80_ok, db81_ok, db82_ok, db83_ok, db78_r, db79_r, db80_r, db81_r, db82_r, db83_r, dw13_s.down⟩⟩

set_option maxHeartbeats 0 in
def db84 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 84) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db84_ok : db84.val.1 = true := by decide
theorem db84_r : db84.val = _DBR 84 := _dbr _ 84 db84
set_option maxHeartbeats 0 in
def db85 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 85) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db85_ok : db85.val.1 = true := by decide
theorem db85_r : db85.val = _DBR 85 := _dbr _ 85 db85
set_option maxHeartbeats 0 in
def db86 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 86) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db86_ok : db86.val.1 = true := by decide
theorem db86_r : db86.val = _DBR 86 := _dbr _ 86 db86
set_option maxHeartbeats 0 in
def db87 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 87) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db87_ok : db87.val.1 = true := by decide
theorem db87_r : db87.val = _DBR 87 := _dbr _ 87 db87
set_option maxHeartbeats 0 in
def db88 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 88) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db88_ok : db88.val.1 = true := by decide
theorem db88_r : db88.val = _DBR 88 := _dbr _ 88 db88
set_option maxHeartbeats 0 in
def db89 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 89) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db89_ok : db89.val.1 = true := by decide
theorem db89_r : db89.val = _DBR 89 := _dbr _ 89 db89
def dw14_s : PLift (db89.val.1 = true) := ⟨by decide +kernel⟩
def dw14_b : PLift (db84.val.1 = true ∧ db85.val.1 = true ∧ db86.val.1 = true ∧ db87.val.1 = true ∧ db88.val.1 = true ∧ db89.val.1 = true ∧ db84.val = _DBR 84 ∧ db85.val = _DBR 85 ∧ db86.val = _DBR 86 ∧ db87.val = _DBR 87 ∧ db88.val = _DBR 88 ∧ db89.val = _DBR 89 ∧ db89.val.1 = true) := ⟨⟨db84_ok, db85_ok, db86_ok, db87_ok, db88_ok, db89_ok, db84_r, db85_r, db86_r, db87_r, db88_r, db89_r, dw14_s.down⟩⟩

set_option maxHeartbeats 0 in
def db90 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 90) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db90_ok : db90.val.1 = true := by decide
theorem db90_r : db90.val = _DBR 90 := _dbr _ 90 db90
set_option maxHeartbeats 0 in
def db91 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 91) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db91_ok : db91.val.1 = true := by decide
theorem db91_r : db91.val = _DBR 91 := _dbr _ 91 db91
set_option maxHeartbeats 0 in
def db92 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 92) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db92_ok : db92.val.1 = true := by decide
theorem db92_r : db92.val = _DBR 92 := _dbr _ 92 db92
set_option maxHeartbeats 0 in
def db93 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 93) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db93_ok : db93.val.1 = true := by decide
theorem db93_r : db93.val = _DBR 93 := _dbr _ 93 db93
set_option maxHeartbeats 0 in
def db94 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 94) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db94_ok : db94.val.1 = true := by decide
theorem db94_r : db94.val = _DBR 94 := _dbr _ 94 db94
set_option maxHeartbeats 0 in
def db95 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 95) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db95_ok : db95.val.1 = true := by decide
theorem db95_r : db95.val = _DBR 95 := _dbr _ 95 db95
def dw15_s : PLift (db95.val.1 = true) := ⟨by decide +kernel⟩
def dw15_b : PLift (db90.val.1 = true ∧ db91.val.1 = true ∧ db92.val.1 = true ∧ db93.val.1 = true ∧ db94.val.1 = true ∧ db95.val.1 = true ∧ db90.val = _DBR 90 ∧ db91.val = _DBR 91 ∧ db92.val = _DBR 92 ∧ db93.val = _DBR 93 ∧ db94.val = _DBR 94 ∧ db95.val = _DBR 95 ∧ db95.val.1 = true) := ⟨⟨db90_ok, db91_ok, db92_ok, db93_ok, db94_ok, db95_ok, db90_r, db91_r, db92_r, db93_r, db94_r, db95_r, dw15_s.down⟩⟩

set_option maxHeartbeats 0 in
def db96 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 96) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db96_ok : db96.val.1 = true := by decide
theorem db96_r : db96.val = _DBR 96 := _dbr _ 96 db96
set_option maxHeartbeats 0 in
def db97 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 97) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db97_ok : db97.val.1 = true := by decide
theorem db97_r : db97.val = _DBR 97 := _dbr _ 97 db97
set_option maxHeartbeats 0 in
def db98 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 98) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db98_ok : db98.val.1 = true := by decide
theorem db98_r : db98.val = _DBR 98 := _dbr _ 98 db98
set_option maxHeartbeats 0 in
def db99 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 99) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db99_ok : db99.val.1 = true := by decide
theorem db99_r : db99.val = _DBR 99 := _dbr _ 99 db99
set_option maxHeartbeats 0 in
def db100 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 100) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db100_ok : db100.val.1 = true := by decide
theorem db100_r : db100.val = _DBR 100 := _dbr _ 100 db100
set_option maxHeartbeats 0 in
def db101 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 101) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db101_ok : db101.val.1 = true := by decide
theorem db101_r : db101.val = _DBR 101 := _dbr _ 101 db101
def dw16_s : PLift (db101.val.1 = true) := ⟨by decide +kernel⟩
def dw16_b : PLift (db96.val.1 = true ∧ db97.val.1 = true ∧ db98.val.1 = true ∧ db99.val.1 = true ∧ db100.val.1 = true ∧ db101.val.1 = true ∧ db96.val = _DBR 96 ∧ db97.val = _DBR 97 ∧ db98.val = _DBR 98 ∧ db99.val = _DBR 99 ∧ db100.val = _DBR 100 ∧ db101.val = _DBR 101 ∧ db101.val.1 = true) := ⟨⟨db96_ok, db97_ok, db98_ok, db99_ok, db100_ok, db101_ok, db96_r, db97_r, db98_r, db99_r, db100_r, db101_r, dw16_s.down⟩⟩

set_option maxHeartbeats 0 in
def db102 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 102) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db102_ok : db102.val.1 = true := by decide
theorem db102_r : db102.val = _DBR 102 := _dbr _ 102 db102
set_option maxHeartbeats 0 in
def db103 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 103) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db103_ok : db103.val.1 = true := by decide
theorem db103_r : db103.val = _DBR 103 := _dbr _ 103 db103
set_option maxHeartbeats 0 in
def db104 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 104) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db104_ok : db104.val.1 = true := by decide
theorem db104_r : db104.val = _DBR 104 := _dbr _ 104 db104
set_option maxHeartbeats 0 in
def db105 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 105) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db105_ok : db105.val.1 = true := by decide
theorem db105_r : db105.val = _DBR 105 := _dbr _ 105 db105
set_option maxHeartbeats 0 in
def db106 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 106) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db106_ok : db106.val.1 = true := by decide
theorem db106_r : db106.val = _DBR 106 := _dbr _ 106 db106
set_option maxHeartbeats 0 in
def db107 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 107) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db107_ok : db107.val.1 = true := by decide
theorem db107_r : db107.val = _DBR 107 := _dbr _ 107 db107
def dw17_s : PLift (db107.val.1 = true) := ⟨by decide +kernel⟩
def dw17_b : PLift (db102.val.1 = true ∧ db103.val.1 = true ∧ db104.val.1 = true ∧ db105.val.1 = true ∧ db106.val.1 = true ∧ db107.val.1 = true ∧ db102.val = _DBR 102 ∧ db103.val = _DBR 103 ∧ db104.val = _DBR 104 ∧ db105.val = _DBR 105 ∧ db106.val = _DBR 106 ∧ db107.val = _DBR 107 ∧ db107.val.1 = true) := ⟨⟨db102_ok, db103_ok, db104_ok, db105_ok, db106_ok, db107_ok, db102_r, db103_r, db104_r, db105_r, db106_r, db107_r, dw17_s.down⟩⟩

set_option maxHeartbeats 0 in
def db108 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 108) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db108_ok : db108.val.1 = true := by decide
theorem db108_r : db108.val = _DBR 108 := _dbr _ 108 db108
set_option maxHeartbeats 0 in
def db109 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 109) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db109_ok : db109.val.1 = true := by decide
theorem db109_r : db109.val = _DBR 109 := _dbr _ 109 db109
set_option maxHeartbeats 0 in
def db110 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 110) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db110_ok : db110.val.1 = true := by decide
theorem db110_r : db110.val = _DBR 110 := _dbr _ 110 db110
set_option maxHeartbeats 0 in
def db111 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 111) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db111_ok : db111.val.1 = true := by decide
theorem db111_r : db111.val = _DBR 111 := _dbr _ 111 db111
set_option maxHeartbeats 0 in
def db112 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 112) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db112_ok : db112.val.1 = true := by decide
theorem db112_r : db112.val = _DBR 112 := _dbr _ 112 db112
set_option maxHeartbeats 0 in
def db113 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 113) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db113_ok : db113.val.1 = true := by decide
theorem db113_r : db113.val = _DBR 113 := _dbr _ 113 db113
def dw18_s : PLift (db113.val.1 = true) := ⟨by decide +kernel⟩
def dw18_b : PLift (db108.val.1 = true ∧ db109.val.1 = true ∧ db110.val.1 = true ∧ db111.val.1 = true ∧ db112.val.1 = true ∧ db113.val.1 = true ∧ db108.val = _DBR 108 ∧ db109.val = _DBR 109 ∧ db110.val = _DBR 110 ∧ db111.val = _DBR 111 ∧ db112.val = _DBR 112 ∧ db113.val = _DBR 113 ∧ db113.val.1 = true) := ⟨⟨db108_ok, db109_ok, db110_ok, db111_ok, db112_ok, db113_ok, db108_r, db109_r, db110_r, db111_r, db112_r, db113_r, dw18_s.down⟩⟩

set_option maxHeartbeats 0 in
def db114 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 114) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db114_ok : db114.val.1 = true := by decide
theorem db114_r : db114.val = _DBR 114 := _dbr _ 114 db114
set_option maxHeartbeats 0 in
def db115 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 115) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db115_ok : db115.val.1 = true := by decide
theorem db115_r : db115.val = _DBR 115 := _dbr _ 115 db115
set_option maxHeartbeats 0 in
def db116 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 116) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db116_ok : db116.val.1 = true := by decide
theorem db116_r : db116.val = _DBR 116 := _dbr _ 116 db116
set_option maxHeartbeats 0 in
def db117 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 117) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db117_ok : db117.val.1 = true := by decide
theorem db117_r : db117.val = _DBR 117 := _dbr _ 117 db117
set_option maxHeartbeats 0 in
def db118 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 118) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db118_ok : db118.val.1 = true := by decide
theorem db118_r : db118.val = _DBR 118 := _dbr _ 118 db118
set_option maxHeartbeats 0 in
def db119 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 119) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db119_ok : db119.val.1 = true := by decide
theorem db119_r : db119.val = _DBR 119 := _dbr _ 119 db119
def dw19_s : PLift (db119.val.1 = true) := ⟨by decide +kernel⟩
def dw19_b : PLift (db114.val.1 = true ∧ db115.val.1 = true ∧ db116.val.1 = true ∧ db117.val.1 = true ∧ db118.val.1 = true ∧ db119.val.1 = true ∧ db114.val = _DBR 114 ∧ db115.val = _DBR 115 ∧ db116.val = _DBR 116 ∧ db117.val = _DBR 117 ∧ db118.val = _DBR 118 ∧ db119.val = _DBR 119 ∧ db119.val.1 = true) := ⟨⟨db114_ok, db115_ok, db116_ok, db117_ok, db118_ok, db119_ok, db114_r, db115_r, db116_r, db117_r, db118_r, db119_r, dw19_s.down⟩⟩

set_option maxHeartbeats 0 in
def db120 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 120) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db120_ok : db120.val.1 = true := by decide
theorem db120_r : db120.val = _DBR 120 := _dbr _ 120 db120
set_option maxHeartbeats 0 in
def db121 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 121) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db121_ok : db121.val.1 = true := by decide
theorem db121_r : db121.val = _DBR 121 := _dbr _ 121 db121
set_option maxHeartbeats 0 in
def db122 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 122) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db122_ok : db122.val.1 = true := by decide
theorem db122_r : db122.val = _DBR 122 := _dbr _ 122 db122
set_option maxHeartbeats 0 in
def db123 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 123) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db123_ok : db123.val.1 = true := by decide
theorem db123_r : db123.val = _DBR 123 := _dbr _ 123 db123
set_option maxHeartbeats 0 in
def db124 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 124) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db124_ok : db124.val.1 = true := by decide
theorem db124_r : db124.val = _DBR 124 := _dbr _ 124 db124
set_option maxHeartbeats 0 in
def db125 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 125) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db125_ok : db125.val.1 = true := by decide
theorem db125_r : db125.val = _DBR 125 := _dbr _ 125 db125
def dw20_s : PLift (db125.val.1 = true) := ⟨by decide +kernel⟩
def dw20_b : PLift (db120.val.1 = true ∧ db121.val.1 = true ∧ db122.val.1 = true ∧ db123.val.1 = true ∧ db124.val.1 = true ∧ db125.val.1 = true ∧ db120.val = _DBR 120 ∧ db121.val = _DBR 121 ∧ db122.val = _DBR 122 ∧ db123.val = _DBR 123 ∧ db124.val = _DBR 124 ∧ db125.val = _DBR 125 ∧ db125.val.1 = true) := ⟨⟨db120_ok, db121_ok, db122_ok, db123_ok, db124_ok, db125_ok, db120_r, db121_r, db122_r, db123_r, db124_r, db125_r, dw20_s.down⟩⟩

set_option maxHeartbeats 0 in
def db126 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 126) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db126_ok : db126.val.1 = true := by decide
theorem db126_r : db126.val = _DBR 126 := _dbr _ 126 db126
set_option maxHeartbeats 0 in
def db127 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 127) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db127_ok : db127.val.1 = true := by decide
theorem db127_r : db127.val = _DBR 127 := _dbr _ 127 db127
set_option maxHeartbeats 0 in
def db128 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 128) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db128_ok : db128.val.1 = true := by decide
theorem db128_r : db128.val = _DBR 128 := _dbr _ 128 db128
set_option maxHeartbeats 0 in
def db129 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 129) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db129_ok : db129.val.1 = true := by decide
theorem db129_r : db129.val = _DBR 129 := _dbr _ 129 db129
set_option maxHeartbeats 0 in
def db130 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 130) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db130_ok : db130.val.1 = true := by decide
theorem db130_r : db130.val = _DBR 130 := _dbr _ 130 db130
set_option maxHeartbeats 0 in
def db131 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 131) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db131_ok : db131.val.1 = true := by decide
theorem db131_r : db131.val = _DBR 131 := _dbr _ 131 db131
def dw21_s : PLift (db131.val.1 = true) := ⟨by decide +kernel⟩
def dw21_b : PLift (db126.val.1 = true ∧ db127.val.1 = true ∧ db128.val.1 = true ∧ db129.val.1 = true ∧ db130.val.1 = true ∧ db131.val.1 = true ∧ db126.val = _DBR 126 ∧ db127.val = _DBR 127 ∧ db128.val = _DBR 128 ∧ db129.val = _DBR 129 ∧ db130.val = _DBR 130 ∧ db131.val = _DBR 131 ∧ db131.val.1 = true) := ⟨⟨db126_ok, db127_ok, db128_ok, db129_ok, db130_ok, db131_ok, db126_r, db127_r, db128_r, db129_r, db130_r, db131_r, dw21_s.down⟩⟩

set_option maxHeartbeats 0 in
def db132 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 132) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db132_ok : db132.val.1 = true := by decide
theorem db132_r : db132.val = _DBR 132 := _dbr _ 132 db132
set_option maxHeartbeats 0 in
def db133 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 133) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db133_ok : db133.val.1 = true := by decide
theorem db133_r : db133.val = _DBR 133 := _dbr _ 133 db133
set_option maxHeartbeats 0 in
def db134 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 134) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db134_ok : db134.val.1 = true := by decide
theorem db134_r : db134.val = _DBR 134 := _dbr _ 134 db134
set_option maxHeartbeats 0 in
def db135 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 135) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db135_ok : db135.val.1 = true := by decide
theorem db135_r : db135.val = _DBR 135 := _dbr _ 135 db135
set_option maxHeartbeats 0 in
def db136 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 136) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db136_ok : db136.val.1 = true := by decide
theorem db136_r : db136.val = _DBR 136 := _dbr _ 136 db136
set_option maxHeartbeats 0 in
def db137 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 137) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db137_ok : db137.val.1 = true := by decide
theorem db137_r : db137.val = _DBR 137 := _dbr _ 137 db137
def dw22_s : PLift (db137.val.1 = true) := ⟨by decide +kernel⟩
def dw22_b : PLift (db132.val.1 = true ∧ db133.val.1 = true ∧ db134.val.1 = true ∧ db135.val.1 = true ∧ db136.val.1 = true ∧ db137.val.1 = true ∧ db132.val = _DBR 132 ∧ db133.val = _DBR 133 ∧ db134.val = _DBR 134 ∧ db135.val = _DBR 135 ∧ db136.val = _DBR 136 ∧ db137.val = _DBR 137 ∧ db137.val.1 = true) := ⟨⟨db132_ok, db133_ok, db134_ok, db135_ok, db136_ok, db137_ok, db132_r, db133_r, db134_r, db135_r, db136_r, db137_r, dw22_s.down⟩⟩

set_option maxHeartbeats 0 in
def db138 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 138) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db138_ok : db138.val.1 = true := by decide
theorem db138_r : db138.val = _DBR 138 := _dbr _ 138 db138
set_option maxHeartbeats 0 in
def db139 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 139) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db139_ok : db139.val.1 = true := by decide
theorem db139_r : db139.val = _DBR 139 := _dbr _ 139 db139
set_option maxHeartbeats 0 in
def db140 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 140) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db140_ok : db140.val.1 = true := by decide
theorem db140_r : db140.val = _DBR 140 := _dbr _ 140 db140
set_option maxHeartbeats 0 in
def db141 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 141) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db141_ok : db141.val.1 = true := by decide
theorem db141_r : db141.val = _DBR 141 := _dbr _ 141 db141
set_option maxHeartbeats 0 in
def db142 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 142) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db142_ok : db142.val.1 = true := by decide
theorem db142_r : db142.val = _DBR 142 := _dbr _ 142 db142
set_option maxHeartbeats 0 in
def db143 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 143) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db143_ok : db143.val.1 = true := by decide
theorem db143_r : db143.val = _DBR 143 := _dbr _ 143 db143
def dw23_s : PLift (db143.val.1 = true) := ⟨by decide +kernel⟩
def dw23_b : PLift (db138.val.1 = true ∧ db139.val.1 = true ∧ db140.val.1 = true ∧ db141.val.1 = true ∧ db142.val.1 = true ∧ db143.val.1 = true ∧ db138.val = _DBR 138 ∧ db139.val = _DBR 139 ∧ db140.val = _DBR 140 ∧ db141.val = _DBR 141 ∧ db142.val = _DBR 142 ∧ db143.val = _DBR 143 ∧ db143.val.1 = true) := ⟨⟨db138_ok, db139_ok, db140_ok, db141_ok, db142_ok, db143_ok, db138_r, db139_r, db140_r, db141_r, db142_r, db143_r, dw23_s.down⟩⟩

set_option maxHeartbeats 0 in
def db144 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 144) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db144_ok : db144.val.1 = true := by decide
theorem db144_r : db144.val = _DBR 144 := _dbr _ 144 db144
set_option maxHeartbeats 0 in
def db145 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 145) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db145_ok : db145.val.1 = true := by decide
theorem db145_r : db145.val = _DBR 145 := _dbr _ 145 db145
set_option maxHeartbeats 0 in
def db146 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 146) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db146_ok : db146.val.1 = true := by decide
theorem db146_r : db146.val = _DBR 146 := _dbr _ 146 db146
set_option maxHeartbeats 0 in
def db147 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 147) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db147_ok : db147.val.1 = true := by decide
theorem db147_r : db147.val = _DBR 147 := _dbr _ 147 db147
set_option maxHeartbeats 0 in
def db148 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 148) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db148_ok : db148.val.1 = true := by decide
theorem db148_r : db148.val = _DBR 148 := _dbr _ 148 db148
set_option maxHeartbeats 0 in
def db149 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 149) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db149_ok : db149.val.1 = true := by decide
theorem db149_r : db149.val = _DBR 149 := _dbr _ 149 db149
def dw24_s : PLift (db149.val.1 = true) := ⟨by decide +kernel⟩
def dw24_b : PLift (db144.val.1 = true ∧ db145.val.1 = true ∧ db146.val.1 = true ∧ db147.val.1 = true ∧ db148.val.1 = true ∧ db149.val.1 = true ∧ db144.val = _DBR 144 ∧ db145.val = _DBR 145 ∧ db146.val = _DBR 146 ∧ db147.val = _DBR 147 ∧ db148.val = _DBR 148 ∧ db149.val = _DBR 149 ∧ db149.val.1 = true) := ⟨⟨db144_ok, db145_ok, db146_ok, db147_ok, db148_ok, db149_ok, db144_r, db145_r, db146_r, db147_r, db148_r, db149_r, dw24_s.down⟩⟩

set_option maxHeartbeats 0 in
def db150 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 150) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db150_ok : db150.val.1 = true := by decide
theorem db150_r : db150.val = _DBR 150 := _dbr _ 150 db150
set_option maxHeartbeats 0 in
def db151 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 151) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db151_ok : db151.val.1 = true := by decide
theorem db151_r : db151.val = _DBR 151 := _dbr _ 151 db151
set_option maxHeartbeats 0 in
def db152 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 152) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db152_ok : db152.val.1 = true := by decide
theorem db152_r : db152.val = _DBR 152 := _dbr _ 152 db152
set_option maxHeartbeats 0 in
def db153 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 153) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db153_ok : db153.val.1 = true := by decide
theorem db153_r : db153.val = _DBR 153 := _dbr _ 153 db153
set_option maxHeartbeats 0 in
def db154 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 154) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db154_ok : db154.val.1 = true := by decide
theorem db154_r : db154.val = _DBR 154 := _dbr _ 154 db154
set_option maxHeartbeats 0 in
def db155 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 155) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db155_ok : db155.val.1 = true := by decide
theorem db155_r : db155.val = _DBR 155 := _dbr _ 155 db155
def dw25_s : PLift (db155.val.1 = true) := ⟨by decide +kernel⟩
def dw25_b : PLift (db150.val.1 = true ∧ db151.val.1 = true ∧ db152.val.1 = true ∧ db153.val.1 = true ∧ db154.val.1 = true ∧ db155.val.1 = true ∧ db150.val = _DBR 150 ∧ db151.val = _DBR 151 ∧ db152.val = _DBR 152 ∧ db153.val = _DBR 153 ∧ db154.val = _DBR 154 ∧ db155.val = _DBR 155 ∧ db155.val.1 = true) := ⟨⟨db150_ok, db151_ok, db152_ok, db153_ok, db154_ok, db155_ok, db150_r, db151_r, db152_r, db153_r, db154_r, db155_r, dw25_s.down⟩⟩

set_option maxHeartbeats 0 in
def db156 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 156) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db156_ok : db156.val.1 = true := by decide
theorem db156_r : db156.val = _DBR 156 := _dbr _ 156 db156
set_option maxHeartbeats 0 in
def db157 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 157) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db157_ok : db157.val.1 = true := by decide
theorem db157_r : db157.val = _DBR 157 := _dbr _ 157 db157
set_option maxHeartbeats 0 in
def db158 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 158) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db158_ok : db158.val.1 = true := by decide
theorem db158_r : db158.val = _DBR 158 := _dbr _ 158 db158
set_option maxHeartbeats 0 in
def db159 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 159) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db159_ok : db159.val.1 = true := by decide
theorem db159_r : db159.val = _DBR 159 := _dbr _ 159 db159
set_option maxHeartbeats 0 in
def db160 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 160) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db160_ok : db160.val.1 = true := by decide
theorem db160_r : db160.val = _DBR 160 := _dbr _ 160 db160
set_option maxHeartbeats 0 in
def db161 : { p : Bool × ℕ // p = gatedVal True.intro (_DBF 161) } := by
 refine ⟨?v, ?c⟩; case c =>
  conv => rhs; reduce
  try exact rfl
theorem db161_ok : db161.val.1 = true := by decide
theorem db161_r : db161.val = _DBR 161 := _dbr _ 161 db161
def dw26_s : PLift (db161.val.1 = true) := ⟨by decide +kernel⟩
def dw26_b : PLift (db156.val.1 = true ∧ db157.val.1 = true ∧ db158.val.1 = true ∧ db159.val.1 = true ∧ db160.val.1 = true ∧ db161.val.1 = true ∧ db156.val = _DBR 156 ∧ db157.val = _DBR 157 ∧ db158.val = _DBR 158 ∧ db159.val = _DBR 159 ∧ db160.val = _DBR 160 ∧ db161.val = _DBR 161 ∧ db161.val.1 = true) := ⟨⟨db156_ok, db157_ok, db158_ok, db159_ok, db160_ok, db161_ok, db156_r, db157_r, db158_r, db159_r, db160_r, db161_r, dw26_s.down⟩⟩

def baseShort0_sync : PLift (Nat.beq (Nat.land baseShort0_pack.val.natAbs 0) 0 = true) := ⟨by decide +kernel⟩
theorem baseShort0_eq :
    baseShort0_pack.val = computeBand1.base1 + computeBand2.base2 + computeBand4.base4 -
      (scalarPenAt computeBand1 computeBand2 computeBand4 jMin : ℤ) := by
  have h0 : baseShort0_pack.val =
      b1_pack.val.base1 + b2_pack.val.base2 + b4_pack.val.base4 -
        (scalarPenAt b1_pack.val b2_pack.val b4_pack.val jMin : ℤ) :=
    baseShort0_pack.property.trans (gatedVal_eq True.intro _)
  have h1 : (b1_pack.val, b2_pack.val, b4_pack.val) = (computeBand1, computeBand2, computeBand4) :=
    Prod.ext b1_pack_eq (Prod.ext b2_pack_eq b4_pack_eq)
  exact h0.trans (congrArg (fun p : S2Band1Out × S2Band2Out × S2Band4Out =>
    p.1.base1 + p.2.1.base2 + p.2.2.base4 - (scalarPenAt p.1 p.2.1 p.2.2 jMin : ℤ)) h1)
def baseShort0_bar : PLift (baseShort0_pack.val = computeBand1.base1 + computeBand2.base2 + computeBand4.base4 -
    (scalarPenAt computeBand1 computeBand2 computeBand4 jMin : ℤ) ∧
    Nat.beq (Nat.land baseShort0_pack.val.natAbs 0) 0 = true) :=
  ⟨⟨baseShort0_eq, baseShort0_sync.down⟩⟩

def dl00 : List ℕ := [db0.val.2, db1.val.2, db2.val.2, db3.val.2, db4.val.2, db5.val.2]
theorem dl00_s : BlkListSpec computeBand1 computeBand2 computeBand4 0 6 dl00 := by
  have h := dw00_b.down
  exact blkListSpec_six _DBR 0 db0.val db1.val db2.val db3.val db4.val db5.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl01 : List ℕ := [db6.val.2, db7.val.2, db8.val.2, db9.val.2, db10.val.2, db11.val.2]
theorem dl01_s : BlkListSpec computeBand1 computeBand2 computeBand4 6 6 dl01 := by
  have h := dw01_b.down
  exact blkListSpec_six _DBR 6 db6.val db7.val db8.val db9.val db10.val db11.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl02 : List ℕ := [db12.val.2, db13.val.2, db14.val.2, db15.val.2, db16.val.2, db17.val.2]
theorem dl02_s : BlkListSpec computeBand1 computeBand2 computeBand4 12 6 dl02 := by
  have h := dw02_b.down
  exact blkListSpec_six _DBR 12 db12.val db13.val db14.val db15.val db16.val db17.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl03 : List ℕ := [db18.val.2, db19.val.2, db20.val.2, db21.val.2, db22.val.2, db23.val.2]
theorem dl03_s : BlkListSpec computeBand1 computeBand2 computeBand4 18 6 dl03 := by
  have h := dw03_b.down
  exact blkListSpec_six _DBR 18 db18.val db19.val db20.val db21.val db22.val db23.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl04 : List ℕ := [db24.val.2, db25.val.2, db26.val.2, db27.val.2, db28.val.2, db29.val.2]
theorem dl04_s : BlkListSpec computeBand1 computeBand2 computeBand4 24 6 dl04 := by
  have h := dw04_b.down
  exact blkListSpec_six _DBR 24 db24.val db25.val db26.val db27.val db28.val db29.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl05 : List ℕ := [db30.val.2, db31.val.2, db32.val.2, db33.val.2, db34.val.2, db35.val.2]
theorem dl05_s : BlkListSpec computeBand1 computeBand2 computeBand4 30 6 dl05 := by
  have h := dw05_b.down
  exact blkListSpec_six _DBR 30 db30.val db31.val db32.val db33.val db34.val db35.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl06 : List ℕ := [db36.val.2, db37.val.2, db38.val.2, db39.val.2, db40.val.2, db41.val.2]
theorem dl06_s : BlkListSpec computeBand1 computeBand2 computeBand4 36 6 dl06 := by
  have h := dw06_b.down
  exact blkListSpec_six _DBR 36 db36.val db37.val db38.val db39.val db40.val db41.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl07 : List ℕ := [db42.val.2, db43.val.2, db44.val.2, db45.val.2, db46.val.2, db47.val.2]
theorem dl07_s : BlkListSpec computeBand1 computeBand2 computeBand4 42 6 dl07 := by
  have h := dw07_b.down
  exact blkListSpec_six _DBR 42 db42.val db43.val db44.val db45.val db46.val db47.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl08 : List ℕ := [db48.val.2, db49.val.2, db50.val.2, db51.val.2, db52.val.2, db53.val.2]
theorem dl08_s : BlkListSpec computeBand1 computeBand2 computeBand4 48 6 dl08 := by
  have h := dw08_b.down
  exact blkListSpec_six _DBR 48 db48.val db49.val db50.val db51.val db52.val db53.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl09 : List ℕ := [db54.val.2, db55.val.2, db56.val.2, db57.val.2, db58.val.2, db59.val.2]
theorem dl09_s : BlkListSpec computeBand1 computeBand2 computeBand4 54 6 dl09 := by
  have h := dw09_b.down
  exact blkListSpec_six _DBR 54 db54.val db55.val db56.val db57.val db58.val db59.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl10 : List ℕ := [db60.val.2, db61.val.2, db62.val.2, db63.val.2, db64.val.2, db65.val.2]
theorem dl10_s : BlkListSpec computeBand1 computeBand2 computeBand4 60 6 dl10 := by
  have h := dw10_b.down
  exact blkListSpec_six _DBR 60 db60.val db61.val db62.val db63.val db64.val db65.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl11 : List ℕ := [db66.val.2, db67.val.2, db68.val.2, db69.val.2, db70.val.2, db71.val.2]
theorem dl11_s : BlkListSpec computeBand1 computeBand2 computeBand4 66 6 dl11 := by
  have h := dw11_b.down
  exact blkListSpec_six _DBR 66 db66.val db67.val db68.val db69.val db70.val db71.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl12 : List ℕ := [db72.val.2, db73.val.2, db74.val.2, db75.val.2, db76.val.2, db77.val.2]
theorem dl12_s : BlkListSpec computeBand1 computeBand2 computeBand4 72 6 dl12 := by
  have h := dw12_b.down
  exact blkListSpec_six _DBR 72 db72.val db73.val db74.val db75.val db76.val db77.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl13 : List ℕ := [db78.val.2, db79.val.2, db80.val.2, db81.val.2, db82.val.2, db83.val.2]
theorem dl13_s : BlkListSpec computeBand1 computeBand2 computeBand4 78 6 dl13 := by
  have h := dw13_b.down
  exact blkListSpec_six _DBR 78 db78.val db79.val db80.val db81.val db82.val db83.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl14 : List ℕ := [db84.val.2, db85.val.2, db86.val.2, db87.val.2, db88.val.2, db89.val.2]
theorem dl14_s : BlkListSpec computeBand1 computeBand2 computeBand4 84 6 dl14 := by
  have h := dw14_b.down
  exact blkListSpec_six _DBR 84 db84.val db85.val db86.val db87.val db88.val db89.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl15 : List ℕ := [db90.val.2, db91.val.2, db92.val.2, db93.val.2, db94.val.2, db95.val.2]
theorem dl15_s : BlkListSpec computeBand1 computeBand2 computeBand4 90 6 dl15 := by
  have h := dw15_b.down
  exact blkListSpec_six _DBR 90 db90.val db91.val db92.val db93.val db94.val db95.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl16 : List ℕ := [db96.val.2, db97.val.2, db98.val.2, db99.val.2, db100.val.2, db101.val.2]
theorem dl16_s : BlkListSpec computeBand1 computeBand2 computeBand4 96 6 dl16 := by
  have h := dw16_b.down
  exact blkListSpec_six _DBR 96 db96.val db97.val db98.val db99.val db100.val db101.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl17 : List ℕ := [db102.val.2, db103.val.2, db104.val.2, db105.val.2, db106.val.2, db107.val.2]
theorem dl17_s : BlkListSpec computeBand1 computeBand2 computeBand4 102 6 dl17 := by
  have h := dw17_b.down
  exact blkListSpec_six _DBR 102 db102.val db103.val db104.val db105.val db106.val db107.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl18 : List ℕ := [db108.val.2, db109.val.2, db110.val.2, db111.val.2, db112.val.2, db113.val.2]
theorem dl18_s : BlkListSpec computeBand1 computeBand2 computeBand4 108 6 dl18 := by
  have h := dw18_b.down
  exact blkListSpec_six _DBR 108 db108.val db109.val db110.val db111.val db112.val db113.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl19 : List ℕ := [db114.val.2, db115.val.2, db116.val.2, db117.val.2, db118.val.2, db119.val.2]
theorem dl19_s : BlkListSpec computeBand1 computeBand2 computeBand4 114 6 dl19 := by
  have h := dw19_b.down
  exact blkListSpec_six _DBR 114 db114.val db115.val db116.val db117.val db118.val db119.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl20 : List ℕ := [db120.val.2, db121.val.2, db122.val.2, db123.val.2, db124.val.2, db125.val.2]
theorem dl20_s : BlkListSpec computeBand1 computeBand2 computeBand4 120 6 dl20 := by
  have h := dw20_b.down
  exact blkListSpec_six _DBR 120 db120.val db121.val db122.val db123.val db124.val db125.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl21 : List ℕ := [db126.val.2, db127.val.2, db128.val.2, db129.val.2, db130.val.2, db131.val.2]
theorem dl21_s : BlkListSpec computeBand1 computeBand2 computeBand4 126 6 dl21 := by
  have h := dw21_b.down
  exact blkListSpec_six _DBR 126 db126.val db127.val db128.val db129.val db130.val db131.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl22 : List ℕ := [db132.val.2, db133.val.2, db134.val.2, db135.val.2, db136.val.2, db137.val.2]
theorem dl22_s : BlkListSpec computeBand1 computeBand2 computeBand4 132 6 dl22 := by
  have h := dw22_b.down
  exact blkListSpec_six _DBR 132 db132.val db133.val db134.val db135.val db136.val db137.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl23 : List ℕ := [db138.val.2, db139.val.2, db140.val.2, db141.val.2, db142.val.2, db143.val.2]
theorem dl23_s : BlkListSpec computeBand1 computeBand2 computeBand4 138 6 dl23 := by
  have h := dw23_b.down
  exact blkListSpec_six _DBR 138 db138.val db139.val db140.val db141.val db142.val db143.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl24 : List ℕ := [db144.val.2, db145.val.2, db146.val.2, db147.val.2, db148.val.2, db149.val.2]
theorem dl24_s : BlkListSpec computeBand1 computeBand2 computeBand4 144 6 dl24 := by
  have h := dw24_b.down
  exact blkListSpec_six _DBR 144 db144.val db145.val db146.val db147.val db148.val db149.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl25 : List ℕ := [db150.val.2, db151.val.2, db152.val.2, db153.val.2, db154.val.2, db155.val.2]
theorem dl25_s : BlkListSpec computeBand1 computeBand2 computeBand4 150 6 dl25 := by
  have h := dw25_b.down
  exact blkListSpec_six _DBR 150 db150.val db151.val db152.val db153.val db154.val db155.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1
def dl26 : List ℕ := [db156.val.2, db157.val.2, db158.val.2, db159.val.2, db160.val.2, db161.val.2]
theorem dl26_s : BlkListSpec computeBand1 computeBand2 computeBand4 156 6 dl26 := by
  have h := dw26_b.down
  exact blkListSpec_six _DBR 156 db156.val db157.val db158.val db159.val db160.val db161.val h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.1

def allDeltaBlks : List ℕ :=
  ((((dl00 ++ (dl01 ++ dl02)) ++ (dl03 ++ (dl04 ++ dl05))) ++ ((dl06 ++ (dl07 ++ dl08)) ++ ((dl09 ++ dl10) ++ (dl11 ++ dl12)))) ++ (((dl13 ++ (dl14 ++ dl15)) ++ ((dl16 ++ dl17) ++ (dl18 ++ dl19))) ++ ((dl20 ++ (dl21 ++ dl22)) ++ ((dl23 ++ dl24) ++ (dl25 ++ dl26)))))

theorem allDeltaBlks_spec :
    BlkListSpec computeBand1 computeBand2 computeBand4 0 nStreamBlks allDeltaBlks := by
  have hns : (162 : ℕ) = nStreamBlks := by decide
  rw [← hns]
  exact _ba 0 78 84 _ _ (_ba 0 36 42 _ _ (_ba 0 18 18 _ _ (_ba 0 6 12 _ _ (dl00_s) (_ba 6 6 6 _ _ (dl01_s) (dl02_s))) (_ba 18 6 12 _ _ (dl03_s) (_ba 24 6 6 _ _ (dl04_s) (dl05_s)))) (_ba 36 18 24 _ _ (_ba 36 6 12 _ _ (dl06_s) (_ba 42 6 6 _ _ (dl07_s) (dl08_s))) (_ba 54 12 12 _ _ (_ba 54 6 6 _ _ (dl09_s) (dl10_s)) (_ba 66 6 6 _ _ (dl11_s) (dl12_s))))) (_ba 78 42 42 _ _ (_ba 78 18 24 _ _ (_ba 78 6 12 _ _ (dl13_s) (_ba 84 6 6 _ _ (dl14_s) (dl15_s))) (_ba 96 12 12 _ _ (_ba 96 6 6 _ _ (dl16_s) (dl17_s)) (_ba 108 6 6 _ _ (dl18_s) (dl19_s)))) (_ba 120 18 24 _ _ (_ba 120 6 12 _ _ (dl20_s) (_ba 126 6 6 _ _ (dl21_s) (dl22_s))) (_ba 138 12 12 _ _ (_ba 138 6 6 _ _ (dl23_s) (dl24_s)) (_ba 150 6 6 _ _ (dl25_s) (dl26_s)))))

def powerData : PowerData :=
  { baseShort0 := baseShort0_pack.val
    deltaBlks := allDeltaBlks
    deltaAt := fun r => lane deltaBits (r % streamBlk) (allDeltaBlks.getD (r / streamBlk) 0) }

theorem powerData_valid : powerData.Valid T784G4.Stage1.splitMap := by
  have _hs1 := s1_gate_bar.down
  have _hbs0 := baseShort0_bar.down
  have hb4_bar := b4_bar.down
  have hb2_bar := b2_bar.down
  have hb1_bar := b1_bar.down
  have hb4_snd : Band4Sound computeBand4 := by rw [← b4_pack_eq]; exact hb4_bar.2
  have hb2_snd : Band2Sound computeBand2 := by rw [← b2_pack_eq]; exact hb2_bar.2
  have hb1_snd : Band1Sound computeBand1 := by rw [← b1_pack_eq]; exact hb1_bar.2
  have hspec := allDeltaBlks_spec
  have hlen : allDeltaBlks.length = nStreamBlks := hspec.1
  have hblk_eq : ∀ b < nStreamBlks,
      allDeltaBlks.getD b 0 = (buildDeltaBlkReal mkS2FusionCtx computeBand1 computeBand2 computeBand4 b).2 := by
    intro b hb
    have h := hspec.2.1 b hb
    rw [Nat.zero_add] at h
    exact h
  have hblk_ok : ∀ b < nStreamBlks,
      (buildDeltaBlkReal mkS2FusionCtx computeBand1 computeBand2 computeBand4 b).1 = true := by
    intro b hb
    have h := hspec.2.2 b hb
    rw [Nat.zero_add] at h
    exact h
  have hpd_eq : powerData =
      { baseShort0 := computeBand1.base1 + computeBand2.base2 + computeBand4.base4 -
          (scalarPenAt computeBand1 computeBand2 computeBand4 jMin : ℤ)
        deltaBlks := allDeltaBlks
        deltaAt := fun r => lane deltaBits (r % streamBlk) (allDeltaBlks.getD (r / streamBlk) 0) } := by
    dsimp only [powerData]
    rw [baseShort0_eq]
  refine ⟨hlen, ?_, ?_, ?_⟩
  · intro b hb
    have heq := hblk_eq b hb
    have hok := hblk_ok b hb
    have hw := deltaBlk_word_eq computeBand1 computeBand2 computeBand4 b hok
    dsimp only [powerData]
    rw [heq]
    conv_lhs => rw [hw]
    rw [← fb_word_eq]
    apply word_congr
    intro u hu
    split_ifs with hlt
    · have hsb : 0 < streamBlk := by decide
      have hdiv : (streamBlk * b + u) / streamBlk = b := by
        rw [Nat.mul_add_div hsb, Nat.div_eq_of_lt hu, Nat.add_zero]
      have hmod : (streamBlk * b + u) % streamBlk = u := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
      rw [hdiv, hmod, heq]
    · rfl
  · intro r _
    exact lane_lt_pow deltaBits (r % streamBlk) (allDeltaBlks.getD (r / streamBlk) 0)
  · have hmain := shortAt_le_shortRampSum computeBand1 computeBand2 computeBand4
      hb1_snd hb2_snd hb4_snd allDeltaBlks hblk_eq hblk_ok
    intro r hr
    rw [hpd_eq]
    exact hmain r hr

def Stage2DoneProp : Prop := powerData.Valid T784G4.Stage1.splitMap

theorem s2_export_valid : Stage2DoneProp := powerData_valid

def stage2_done_bar : PLift Stage2DoneProp := ⟨s2_export_valid⟩

end WaveExec
end T784G4.Stage2

end
