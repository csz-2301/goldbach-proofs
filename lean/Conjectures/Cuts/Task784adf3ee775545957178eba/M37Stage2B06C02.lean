import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M34Stage2B05C01
import Conjectures.Cuts.Task784adf3ee775545957178eba.M35Stage2B05C02

noncomputable section

namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFast
open T784G4.Const
open T784G4.Stage2.FusionBridge
def buildDeltaBatchFastAux (fctx : S2FastCtx) (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out) :
    ℕ → ℕ → Bool × List ℕ
  | 0, _ => (true, [])
  | rem + 1, b =>
    let cur := buildDeltaBlkFast fctx b1 b2 b4 b
    let rest := buildDeltaBatchFastAux fctx b1 b2 b4 rem (Nat.add b 1)
    (cur.1 && rest.1, cur.2 :: rest.2)

def buildDeltaBatchFast (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out) (nBlks b0 : ℕ) :
    Bool × List ℕ :=
  let fctx := mkS2FastCtx
  buildDeltaBatchFastAux fctx b1 b2 b4 nBlks b0

def buildDeltaBatchFastCtx (fctx : S2FastCtx) (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (nBlks b0 : ℕ) : Bool × List ℕ :=
  buildDeltaBatchFastAux fctx b1 b2 b4 nBlks b0

end FusionFast
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFastEq
open T784G4.Const
open T784G4.Stage2.FusionBridge
theorem scalarPenEvenTermFast_eq (qCoeff shPen s w idxBase U win : ℕ) (cs : List ℕ)
    (hU : 48 ≤ U) (hs4 : s ≤ 4) (hcs : cs.length ≤ 8) :
    scalarPenEvenTermFast qCoeff shPen s w idxBase U win cs =
      let dmW := scalarWDown s w idxBase (Nat.sub (Nat.add U s) 6) win cs
      let q84 := Nat.add (scalarSumLen s w idxBase 48 (Nat.add U 36) win) (scalarSumLen s w idxBase 48 U win)
      let scaled := Nat.add (Nat.mul U dmW) (Nat.mul qCoeff q84)
      Nat.shiftRight (Nat.add scaled (Nat.sub (Nat.shiftLeft 1 shPen) 1)) shPen := by
  have hdm := scalarWDownWin_eq s w idxBase (Nat.sub U 47) (Nat.add U 36) win cs (Nat.sub (Nat.add U s) 6)
    (by simp only [nadd_eq, nsub_eq]; omega) (by simp only [nadd_eq, nsub_eq]; omega)
  have qa := even_term_qa hU
  have qb := even_term_qb hU
  have hqa := scalarSumLenWin_eq s w idxBase (Nat.sub U 47) (Nat.add U 36) win 48 (Nat.add U 36) qa (le_refl _)
  have hqb := scalarSumLenWin_eq s w idxBase (Nat.sub U 47) (Nat.add U 36) win 48 U qb.1 qb.2
  simp only [scalarPenEvenTermFast, hdm, hqa, hqb]; rfl

theorem scalarPenAtFast_eq (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out) (U : ℕ)
    (hU : 48 ≤ U) :
    scalarPenAtFast b1 b2 b4 U = scalarPenAt b1 b2 b4 U := by
  have he2 := scalarPenEvenTermFast_eq 35 8 1 32 (Nat.sub jMin 48) U b1.w2 [3, 44] hU (by decide) (by decide)
  have ho3 := scalarPenOddTermFast_eq 12 0 1 36 (Nat.sub jMin 48) U b1.w3 [43, 5] hU (by decide) (by decide) (by decide)
  have he4 := scalarPenEvenTermFast_eq 140 12 2 36 (Nat.sub jMin 48) U b2.w4 [6, 48, 79, 37] hU (by decide) (by decide)
  have ho5 := scalarPenOddTermFast_eq 13 84 2 36 (Nat.sub jMin 48) U b2.w5 [36, 78, 49, 7] hU (by decide) (by decide) (by decide)
  have he6 := scalarPenEvenTermFast_eq 560 14 4 36 (Nat.sub jMin 48) U b4.w6 [8, 48, 88, 128, 153, 113, 73, 33] hU (by decide) (by decide)
  have ho7 := scalarPenOddTermFast_eq 16 160 4 32 (Nat.sub jMin 48) U b4.w7 [32, 72, 112, 152, 129, 89, 49, 9] hU (by decide) (by decide) (by decide)
  have he8 := scalarPenEvenTermFast_eq 560 16 4 32 136052736 U b4.w8 [10, 49, 88, 127, 146, 107, 69, 30] hU (by decide) (by decide)
  simp only [scalarPenAtFast, scalarPenAt]
  rw [he2, ho3, he4, ho5, he6, ho7, he8]

theorem buildDeltaEvenMainFast_eq (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out) (b : ℕ)
    (p : S2BlkPrevs) :
    buildDeltaEvenMainFast mkS2FastCtx b1 b2 b4 (buildDeltaWins mkS2FusionCtx b1 b2 b4 b) p =
      buildDeltaEvenMain mkS2FusionCtx b1 b2 b4 (buildDeltaWins mkS2FusionCtx b1 b2 b4 b) p := by
  have h5 : 5 ≤ Nat.add (buildDeltaWins mkS2FusionCtx b1 b2 b4 b).U0 65536 :=
    (blk_idx_bounds b).2.2.2.2
  unfold buildDeltaEvenMainFast buildDeltaEvenMain
  simp only [scalarEvenMCurFast_eq 2 1 32 _ _ b1.w2 h5,
    scalarEvenMCurFast_eq 4 2 36 _ _ b2.w4 h5,
    scalarEvenMCurFast_eq 6 4 36 _ _ b4.w6 h5,
    scalarEvenMCurFast_eq 8 4 32 136052736 _ b4.w8 h5,
    evenMainStep96Fast_eq]

end FusionFastEq
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA6
open Finset T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem certAddMaskR3_of_ok (w rows A B : ℕ) (hw : 36 ≤ w) (hrows : rows ≤ 400)
    (hA : A < 2 ^ (mkCertMask w rows).bits)
    (hok : (certAddMaskR3 (mkCertMask w rows) A B).1 = true) :
    certAddMaskR3 (mkCertMask w rows) A B = certAddW w rows A B ∧
    (certAddMaskR3 (mkCertMask w rows) A B).2 < 2 ^ (mkCertMask w rows).bits := by
  have heq : certAddMaskR3 (mkCertMask w rows) A B = certAddMask3 (mkCertMask w rows) A B := by
    unfold certAddMaskR3 certAddMask3
    have hAm : Nat.land A (mkCertMask w rows).maskM = A :=
      land_onesMask_of_lt A (mkCertMask w rows).bits hA
    rw [hAm]
  rw [heq] at hok ⊢
  exact certAddMask3_of_ok w rows A B hw hrows hok

end BandFastA6
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastD2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem b1_m3BFast_spec (h2o : S2B1H2DOut) (h0 h1 h2_1 h3 h4 h5 : ℕ)
    (hk3 : h2o.k3.1 = h2o.base.h3 ∧ h2o.k3.1 < 2 ^ (mkCertMask 36 400).bits ∧ h2o.k3.2 = dsum0 (2 ^ 36) (400 * R) h2o.k3.1)
    (hk4 : h2o.k4.1 = h2o.base.h4 ∧ h2o.k4.1 < 2 ^ (mkCertMask 36 400).bits ∧ h2o.k4.2 = dsum0 (2 ^ 36) (400 * R) h2o.k4.1)
    (hk5 : h2o.k5.1 = h2o.base.h5 ∧ h2o.k5.1 < 2 ^ (mkCertMask 36 400).bits ∧ h2o.k5.2 = dsum0 (2 ^ 36) (400 * R) h2o.k5.1) :
    let cm400 := mkCertMask 36 400
    let cm353 := mkCertMask 36 353
    let cm234 := mkCertMask 36 234
    let m2w234 := repBin 72 (Nat.mul 234 R) (onesMask 36)
    let b := computeBand1_m3BFast cm400 cm234 m2w234 (mkB1H2DFrom cm234 h2o)
      (mkB1H1_400 cm400 h0 h1 h2_1 h3 h4 h5) (mkB1H1_rem cm353 cm234 h0 h1 h2_1 h3 h4 h5)
    let r := computeBand1_m3BAux h2o.base h0 h1 h2_1 h3 h4 h5
    b.ok = r.ok ∧ b.k32 = r.k32 ∧ b.k41 = r.k41 ∧ b.k50 = r.k50 ∧
    b.k32.1 < 2 ^ cm400.bits ∧ b.k41.1 < 2 ^ cm400.bits ∧ b.k50.1 < 2 ^ cm400.bits ∧
    b.k15.1 = r.k15.1 ∧ b.k15.1 < 2 ^ cm234.bits ∧ b.k24.1 = r.k24.1 ∧ b.k24.1 < 2 ^ cm234.bits ∧
    b.k33.1 = r.k33.1 ∧ b.k33.1 < 2 ^ cm234.bits ∧ b.k42.1 = r.k42.1 ∧ b.k42.1 < 2 ^ cm234.bits ∧
    b.k51.1 = r.k51.1 ∧ b.k51.1 < 2 ^ cm234.bits ∧ b.k60.1 = r.k60.1 ∧ b.k60.1 < 2 ^ cm234.bits := by
  intro cm400 cm353 cm234 m2w234 b r
  have s0 := mkPairD_spec 36 400 h0 (by norm_num) (by norm_num)
  have s1 := mkPairD_spec 36 400 h1 (by norm_num) (by norm_num)
  have s2 := mkPairD_spec 36 400 h2_1 (by norm_num) (by norm_num)
  have r0 := mkPairD_spec 36 234 h0 (by norm_num) (by norm_num)
  have r1 := mkPairD_spec 36 234 h1 (by norm_num) (by norm_num)
  have r2 := mkPairD_spec 36 234 h2_1 (by norm_num) (by norm_num)
  have r3 := mkPairD_spec 36 234 h3 (by norm_num) (by norm_num)
  have r4 := mkPairD_spec 36 234 h4 (by norm_num) (by norm_num)
  have r5 := mkPairD_spec 36 234 h5 (by norm_num) (by norm_num)
  have t1 := mkPairD_spec 36 234 h2o.base.h1 (by norm_num) (by norm_num)
  have t2 := mkPairD_spec 36 234 h2o.base.h2 (by norm_num) (by norm_num)
  have t3 := mkPairD_spec 36 234 h2o.base.h3 (by norm_num) (by norm_num)
  have t4 := mkPairD_spec 36 234 h2o.base.h4 (by norm_num) (by norm_num)
  have t5 := mkPairD_spec 36 234 h2o.base.h5 (by norm_num) (by norm_num)
  have t6 := mkPairD_spec 36 234 h2o.base.h6 (by norm_num) (by norm_num)
  have p32 := certPairFull_spec_36 400 (by norm_num) false h2o.base.h3 h2_1 _ _ _ _ (hk3.1 ▸ (land_onesMask_of_lt _ cm400.bits hk3.2.1).symm) hk3.2.2 s2.1 s2.2.2 (fun h => Bool.noConfusion h)
  have p41 := certPairFull_spec_36 400 (by norm_num) false h2o.base.h4 h1 _ _ _ _ (hk4.1 ▸ (land_onesMask_of_lt _ cm400.bits hk4.2.1).symm) hk4.2.2 s1.1 s1.2.2 (fun h => Bool.noConfusion h)
  have p50 := certPairFull_spec_36 400 (by norm_num) false h2o.base.h5 h0 _ _ _ _ (hk5.1 ▸ (land_onesMask_of_lt _ cm400.bits hk5.2.1).symm) hk5.2.2 s0.1 s0.2.2 (fun h => Bool.noConfusion h)
  have p15 := certPairLo_spec_36 234 (by norm_num) false h2o.base.h1 h5 _ _ _ _ t1.1 t1.2.2 r5.1 r5.2.2 (fun h => Bool.noConfusion h)
  have p24 := certPairLo_spec_36 234 (by norm_num) false h2o.base.h2 h4 _ _ _ _ t2.1 t2.2.2 r4.1 r4.2.2 (fun h => Bool.noConfusion h)
  have p33 := certPairLo_spec_36 234 (by norm_num) false h2o.base.h3 h3 _ _ _ _ t3.1 t3.2.2 r3.1 r3.2.2 (fun h => Bool.noConfusion h)
  have p42 := certPairLo_spec_36 234 (by norm_num) false h2o.base.h4 h2_1 _ _ _ _ t4.1 t4.2.2 r2.1 r2.2.2 (fun h => Bool.noConfusion h)
  have p51 := certPairLo_spec_36 234 (by norm_num) false h2o.base.h5 h1 _ _ _ _ t5.1 t5.2.2 r1.1 r1.2.2 (fun h => Bool.noConfusion h)
  have p60 := certPairLo_spec_36 234 (by norm_num) false h2o.base.h6 h0 _ _ _ _ t6.1 t6.2.2 r0.1 r0.2.2 (fun h => Bool.noConfusion h)
  change (computeBand1_m3BFast (mkCertMask 36 400) (mkCertMask 36 234) (repBin 72 (Nat.mul 234 R) (onesMask 36)) (mkB1H2DFrom (mkCertMask 36 234) h2o) (mkB1H1_400 (mkCertMask 36 400) h0 h1 h2_1 h3 h4 h5) (mkB1H1_rem (mkCertMask 36 353) (mkCertMask 36 234) h0 h1 h2_1 h3 h4 h5)).ok = (computeBand1_m3BAux h2o.base h0 h1 h2_1 h3 h4 h5).ok ∧ _
  unfold computeBand1_m3BFast computeBand1_m3BAux mkB1H2DFrom mkB1H1_400 mkB1H1_rem; extract_lets
  exact ⟨by rw [p32.1, p41.1, p50.1, p15.1, p24.1, p33.1, p42.1, p51.1, p60.1],
    Prod.ext p32.2.1 p32.2.2.2.2.1, Prod.ext p41.2.1 p41.2.2.2.2.1, Prod.ext p50.2.1 p50.2.2.2.2.1,
    p32.2.2.1, p41.2.2.1, p50.2.2.1,
    p15.2.1, p15.2.2, p24.2.1, p24.2.2, p33.2.1, p33.2.2, p42.2.1, p42.2.2, p51.2.1, p51.2.2, p60.2.1, p60.2.2⟩

end BandFastD2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section ExecMat
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
theorem c4h1_1_pack_eq : c4h1_1_pack.val = c4h1_60_1 :=
  (c4h1_1_pack.property.trans (gatedVal_eq True.intro c4h1_1_comp)).trans c4h1_1_comp_eq

def c4h1_1_bar : PLift (c4h1_1_pack.val = c4h1_60_1 ∧ Nat.beq (Nat.land c4h1_1_pack.val 0) 0 = true) :=
  ⟨⟨c4h1_1_pack_eq, c4h1_1_sync.down⟩⟩

theorem b4_ok : B4OkProp := b4_sync.down

def b2_k4_bar : PLift (b2_k4_pack.val = computeBand2_k4Pack b2_k2_pack.val ∧ b2_k4_pack.val.base.ok = true) :=
  ⟨⟨b2_k4_pack_eq, b2_k4_sync.down⟩⟩

def b2_k5_sync : PLift (b2_k5_pack.val.ok = true) :=
  ⟨by decide +kernel⟩

theorem b2_k5_pack_eq : b2_k5_pack.val = computeBand2_k5Pack c2h1_0_pack.val c2h1_1_pack.val c2h1_2_pack.val b2_k4_pack.val :=
  b2_k5_pack.property.trans (gatedVal_eq True.intro (computeBand2_k5Pack c2h1_0_pack.val c2h1_1_pack.val c2h1_2_pack.val b2_k4_pack.val))

def b2_k5_bar : PLift (b2_k5_pack.val = computeBand2_k5Pack c2h1_0_pack.val c2h1_1_pack.val c2h1_2_pack.val b2_k4_pack.val ∧ b2_k5_pack.val.ok = true) :=
  ⟨⟨b2_k5_pack_eq, b2_k5_sync.down⟩⟩

def b1_k2_sync : PLift (b1_k2_pack.val.base.ok = true) :=
  ⟨by decide +kernel⟩

theorem b1_k2_pack_eq : b1_k2_pack.val = computeBand1_k2Pack h1_36_0_pack.val h1_36_1_pack.val h1_36_2_pack.val h1_36_3_pack.val h1_36_4_pack.val h1_36_5_pack.val :=
  b1_k2_pack.property.trans (gatedVal_eq True.intro (computeBand1_k2Pack h1_36_0_pack.val h1_36_1_pack.val h1_36_2_pack.val h1_36_3_pack.val h1_36_4_pack.val h1_36_5_pack.val))

def b1_k2_bar : PLift (b1_k2_pack.val = computeBand1_k2Pack h1_36_0_pack.val h1_36_1_pack.val h1_36_2_pack.val h1_36_3_pack.val h1_36_4_pack.val h1_36_5_pack.val ∧ b1_k2_pack.val.base.ok = true) :=
  ⟨⟨b1_k2_pack_eq, b1_k2_sync.down⟩⟩

end ExecMat
end T784G4.Stage2

end
