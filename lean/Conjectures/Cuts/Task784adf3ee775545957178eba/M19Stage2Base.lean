import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M08S2HatCoarsenP02
import Conjectures.Cuts.Task784adf3ee775545957178eba.M18Stage1P05

noncomputable section

namespace T784G4.Stage2
section MulCertExt
open Finset T784G4.Const
open T784G4.Stage2.MulCert
def onesMask (n : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 n) 1

theorem onesMask_eq (n : ℕ) : onesMask n = 2 ^ n - 1 := by
  unfold onesMask
  rw [show Nat.shiftLeft 1 n = 1 <<< n from rfl, Nat.one_shiftLeft]
  rfl

def repBinAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, n, step, cur, acc =>
    let acc' :=
      if Nat.beq (Nat.land n 1) 1 then
        Nat.lor (Nat.shiftLeft acc step) cur
      else
        acc
    let n' := Nat.shiftRight n 1
    if Nat.beq n' 0 then
      acc'
    else
      repBinAux fuel n' (Nat.shiftLeft step 1) (Nat.lor cur (Nat.shiftLeft cur step)) acc'

def repBin (step n unit : ℕ) : ℕ :=
  repBinAux 32 n step unit 0

def pqStride4 (m4 d4 x : ℕ) : ℕ × ℕ :=
  let y := Nat.land x m4
  (Nat.mod y d4, Nat.mod (Nat.div y d4) d4)

def pqChunk4 (w m4 d4 X : ℕ) : ℕ × ℕ :=
  let r0 := pqStride4 m4 d4 X
  let r1 := pqStride4 m4 d4 (Nat.shiftRight X w)
  let r2 := pqStride4 m4 d4 (Nat.shiftRight X (Nat.add w w))
  let r3 := pqStride4 m4 d4 (Nat.shiftRight X (Nat.add (Nat.add w w) w))
  let P := Nat.add (Nat.add (Nat.add r0.1 r1.1) r2.1) r3.1
  let M := Nat.add (Nat.add (Nat.add r0.2 r1.2) r2.2) r3.2
  (P, Nat.add (Nat.shiftLeft M 2) (Nat.add r1.1 (Nat.add (Nat.shiftLeft r2.1 1) (Nat.mul 3 r3.1))))

abbrev shiftFloor96 := T784G4.Stage2.FusionBridge.shiftFloor96
abbrev shiftCeil96 := T784G4.Stage2.FusionBridge.shiftCeil96
abbrev fuseBiased60 := T784G4.Stage2.FusionBridge.fuseBiased60
abbrev masks96to60 := T784G4.Stage2.FusionBridge.masks96to60
abbrev compact96to60 := T784G4.Stage2.FusionBridge.compact96to60

def expandChunkedAux (S w d : ℕ) (ms : List ℕ) (maskSrc blkSrcBits blkDstBits : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | rem + 1, xRem, shDst, acc =>
    let slice := Nat.land xRem maskSrc
    let expBlk := expandM S w d ms slice
    let acc' := Nat.lor acc (Nat.shiftLeft expBlk shDst)
    expandChunkedAux S w d ms maskSrc blkSrcBits blkDstBits rem
      (Nat.shiftRight xRem blkSrcBits) (Nat.add shDst blkDstBits) acc'

def expandChunked (S w d nBlks : ℕ) (ms : List ℕ) (x : ℕ) : ℕ :=
  let blkLanes := Nat.shiftLeft 1 d
  let blkSrcBits := Nat.mul w blkLanes
  let blkDstBits := Nat.mul S blkLanes
  let maskSrc := onesMask blkSrcBits
  expandChunkedAux S w d ms maskSrc blkSrcBits blkDstBits nBlks x 0 0

end MulCertExt
end T784G4.Stage2
namespace T784G4.Stage2
section ChunkAlgebra
open Finset T784G4.Const T784G4.Spec
def L1h : ℕ := 400 * R
def L2h : ℕ := 316 * R
def L4h : ℕ := L4
end ChunkAlgebra
end T784G4.Stage2
namespace T784G4.Stage2
section InputPrep
open T784G4.Const T784G4.Stage2.MulCert T784G4.Stage2.HatCoarsen
def h1_half12 (chunk hiHalf : ℕ) : ℕ :=
  let bits12 := Nat.mul 12 L1h
  let mask12 := onesMask bits12
  if Nat.beq hiHalf 0 then Nat.land chunk mask12 else Nat.shiftRight chunk bits12

def expand12to36_L1h (x12 : ℕ) : ℕ :=
  let ms36 := masks12to36 20
  let raw36 := expandChunked 36 12 20 13 ms36 x12
  Nat.land raw36 (onesMask (Nat.mul 36 L1h))

def h1_36_0 : ℕ := expand12to36_L1h (h1_half12 T784G4.Stage1.baseData.h1_0 0)
def h1_36_1 : ℕ := expand12to36_L1h (h1_half12 T784G4.Stage1.baseData.h1_0 1)
def h1_36_2 : ℕ := expand12to36_L1h (h1_half12 T784G4.Stage1.baseData.h1_1 0)
def h1_36_3 : ℕ := expand12to36_L1h (h1_half12 T784G4.Stage1.baseData.h1_1 1)
def h1_36_4 : ℕ := expand12to36_L1h (h1_half12 T784G4.Stage1.baseData.h1_2 0)
def h1_36_5 : ℕ := expand12to36_L1h (h1_half12 T784G4.Stage1.baseData.h1_2 1)

def sliceOne12 (chunk startInChunk nBins : ℕ) : ℕ :=
  let bits := Nat.mul 12 nBins
  let mask := onesMask bits
  Nat.land (Nat.shiftRight chunk (Nat.mul 12 startInChunk)) mask

def sliceFine12 (startBin nBins : ℕ) : ℕ :=
  let c0 := T784G4.Stage1.baseData.h1_0
  let c1 := T784G4.Stage1.baseData.h1_1
  let c2 := T784G4.Stage1.baseData.h1_2
  let L1x2 := Nat.add L1 L1
  let L1x3 := Nat.add L1x2 L1
  if Nat.blt startBin L1 then
    let endBin := Nat.add startBin nBins
    if Nat.ble endBin L1 then
      sliceOne12 c0 startBin nBins
    else
      let loN := Nat.sub L1 startBin
      let hiN := Nat.sub nBins loN
      Nat.lor (sliceOne12 c0 startBin loN) (Nat.shiftLeft (sliceOne12 c1 0 hiN) (Nat.mul 12 loN))
  else if Nat.blt startBin L1x2 then
    let off1 := Nat.sub startBin L1
    let end1 := Nat.add off1 nBins
    if Nat.ble end1 L1 then
      sliceOne12 c1 off1 nBins
    else
      let loN := Nat.sub L1 off1
      let hiN := Nat.sub nBins loN
      Nat.lor (sliceOne12 c1 off1 loN) (Nat.shiftLeft (sliceOne12 c2 0 hiN) (Nat.mul 12 loN))
  else if Nat.blt startBin L1x3 then
    sliceOne12 c2 (Nat.sub startBin L1x2) nBins
  else
    0

def mkHatEvenMask2T (w d : ℕ) : ℕ :=
  T784G4.Stage2.HatCoarsen.HatBase.rep2T (Nat.add w w) d (Nat.sub (Nat.shiftLeft 1 w) 1)

def hat2Chunked20Aux (ms48 : List ℕ) (evenM : ℕ) (hatMs : List ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | rem + 1, finePos, shDst, acc =>
    let prevOdd := if Nat.beq finePos 0 then 0 else sliceFine12 (Nat.sub finePos 1) 1
    let raw12 := sliceFine12 finePos 1048576
    let raw48 := expand12to48 20 ms48 raw12
    let blk48 := hat2Word 48 19 evenM hatMs prevOdd raw48
    let acc' := Nat.lor acc (Nat.shiftLeft blk48 shDst)
    hat2Chunked20Aux ms48 evenM hatMs rem (Nat.add finePos 1048576) (Nat.add shDst 25165824) acc'

def c2h1_chunk48 (cIdx : ℕ) : ℕ :=
  let startFine := Nat.mul (Nat.mul 2 L2h) cIdx
  let ms48 := masks12to48 20
  let evenM := mkHatEvenMask2T 48 19
  let hatMs := mkHatMasks 48 19
  let raw := hat2Chunked20Aux ms48 evenM hatMs 20 startFine 0 0
  Nat.land raw (onesMask (Nat.mul 48 L2h))

def c2h1_48_0 : ℕ := c2h1_chunk48 0
def c2h1_48_1 : ℕ := c2h1_chunk48 1
def c2h1_48_2 : ℕ := c2h1_chunk48 2
def c2h1_48_3 : ℕ := c2h1_chunk48 3

def hat4Chunked20Aux (ms60 : List ℕ) (evenM1 : ℕ) (hatMs1 : List ℕ)
    (evenM2 : ℕ) (hatMs2 : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | rem + 1, finePos, shDst, acc =>
    let prev1 := if Nat.beq finePos 0 then 0 else sliceFine12 (Nat.sub finePos 1) 1
    let prev2 :=
      if Nat.beq finePos 0 then 0
      else
        let f_m3 := sliceFine12 (Nat.sub finePos 3) 1
        let f_m2 := sliceFine12 (Nat.sub finePos 2) 1
        Nat.add (Nat.add f_m3 (Nat.shiftLeft f_m2 1)) prev1
    let raw12 := sliceFine12 finePos 1048576
    let raw60 := expand12to60 20 ms60 raw12
    let blk60 := hat4Word 60 18 evenM1 hatMs1 evenM2 hatMs2 prev1 prev2 raw60
    let acc' := Nat.lor acc (Nat.shiftLeft blk60 shDst)
    hat4Chunked20Aux ms60 evenM1 hatMs1 evenM2 hatMs2 rem (Nat.add finePos 1048576) (Nat.add shDst 15728640) acc'

def c4h1_chunk60 (cIdx : ℕ) : ℕ :=
  let startFine := Nat.mul (Nat.mul 4 L4h) cIdx
  let ms60 := masks12to60 20
  let evenM1 := mkHatEvenMask2T 60 19
  let hatMs1 := mkHatMasks 60 19
  let evenM2 := mkHatEvenMask2T 60 18
  let hatMs2 := mkHatMasks 60 18
  let raw := hat4Chunked20Aux ms60 evenM1 hatMs1 evenM2 hatMs2 17 startFine 0 0
  Nat.land raw (onesMask (Nat.mul 60 L4h))

def c4h1_60_0 : ℕ := c4h1_chunk60 0
def c4h1_60_1 : ℕ := c4h1_chunk60 1

end InputPrep
end T784G4.Stage2
namespace T784G4.Stage2
section ShortBridge
open Finset T784G4.Const T784G4.Spec T784.DeMoivreJensen
open scoped BigOperators Polynomial
def cK (k : ℕ) : ℕ := commonScale / k
def sK (k : ℕ) : ℕ := if k ≤ 3 then 1 else if k ≤ 5 then 2 else 4
def shK (k : ℕ) : ℕ := if k ≤ 3 then 4 * k else if k ≤ 5 then 5 * k else 6 * k
def baseN (k : ℕ) : ℕ := if k ≤ 3 then lenB else if k ≤ 5 then lenB / 2 + 1 else lenB / 4 + 2
def nK (k : ℕ) : ℕ := k * baseN k + 1

noncomputable def fK (sm : SplitMap) (k j : ℕ) : ℕ :=
  if k ≤ 3 then fk1 sm k j else if k ≤ 5 then fk2 sm k j else fk4 sm k j

noncomputable def wK (sm : SplitMap) (k j : ℕ) : ℝ :=
  (fK sm k j : ℝ) / ((2 ^ shK k : ℕ) : ℝ)

noncomputable def deltaK (k : ℕ) : ℝ := (k : ℝ) * eps1

noncomputable def mainK1 (sm : SplitMap) : ℝ :=
  (((off : ℝ) - deltaK 1) * (∑ j ∈ range lenB, (sm.h1 j : ℝ)) +
    ∑ j ∈ range lenB, (j : ℝ) * (sm.h1 j : ℝ)) / 16

noncomputable def mainOddK (sm : SplitMap) (k U : ℕ) : ℝ :=
  ∑ j ∈ range (nK k),
    (((k * off + sK k * j : ℕ) : ℝ) - deltaK k) *
      ramp ((U : ℝ) - deltaK k) (L : ℝ) ((k * off + sK k * j : ℕ) : ℝ) * wK sm k j

noncomputable def mainEvenK (sm : SplitMap) (k U : ℕ) : ℝ :=
  ∑ j ∈ range (nK k),
    (((k * off + sK k * j : ℕ) : ℝ) + deltaK k) *
      ramp ((U : ℝ) + deltaK k) (L : ℝ) ((k * off + sK k * j : ℕ) : ℝ) * wK sm k j

end ShortBridge
end T784G4.Stage2
namespace T784G4.Stage2
section SwarFusion
open Finset
open T784G4.Stage2.FusionBridge
def bitMask96 (b : ℕ) : ℕ :=
  let all96 := Nat.sub (Nat.shiftLeft 1 96) 1
  let onesRun := rep2T 96 b all96
  let halfBits := Nat.mul 96 (Nat.shiftLeft 1 b)
  let periodBits := Nat.shiftLeft halfBits 1
  let onePeriod := Nat.shiftLeft onesRun halfBits
  rep2T periodBits (Nat.sub 15 b) onePeriod

def mkIdxMasks96Aux : ℕ → List ℕ
  | 0 => []
  | b + 1 => bitMask96 (Nat.sub 15 b) :: mkIdxMasks96Aux b

def mkIdxMasks96 : List ℕ :=
  mkIdxMasks96Aux 16

def idxMul96Aux : ℕ → List ℕ → ℕ → ℕ → ℕ
  | _, [], _, acc => acc
  | b, m :: ms, w, acc =>
    let masked := Nat.land w m
    let acc' := Nat.add acc (Nat.shiftLeft masked b)
    idxMul96Aux (Nat.add b 1) ms w acc'

def idxMul96 (ms : List ℕ) (w : ℕ) : ℕ :=
  idxMul96Aux 0 ms w 0

def masksUpsample2 : List ℕ := T784G4.Stage2.MulCert.mkMasks 192 96 15 0
def upsample2Word96 (ms : List ℕ) (w : ℕ) : ℕ := T784G4.Stage2.MulCert.expandM 192 96 15 ms w

def masksUpsample4 : List ℕ := T784G4.Stage2.MulCert.mkMasks 384 96 14 0
def upsample4Word96 (ms : List ℕ) (w : ℕ) : ℕ := T784G4.Stage2.MulCert.expandM 384 96 14 ms w

def swarCheckBiased60 (bias59 guard95 maskHi36 maskHi2 odd96 even96 : ℕ) : Bool :=
  let oddFit := Nat.beq (Nat.shiftRight odd96 6291456) 0 && Nat.beq (Nat.land odd96 maskHi2) 0
  let evenFit := Nat.beq (Nat.shiftRight even96 6291456) 0 && Nat.beq (Nat.land even96 maskHi2) 0
  let diff := Nat.sub (Nat.add (Nat.add bias59 odd96) guard95) even96
  let noBorrow := Nat.beq (Nat.land diff guard95) guard95
  let fused := fuseBiased60 bias59 odd96 even96
  let hiZero := Nat.beq (Nat.land fused maskHi36) 0
  oddFit && evenFit && noBorrow && hiZero

end SwarFusion
end T784G4.Stage2
namespace T784G4.Stage2
section FusionCore
open T784G4.Const
open T784G4.Stage2.FusionBridge
def pShift2 : ℕ := 0
def pShift3 : ℕ := 0
def pShift4 : ℕ := 8
def pShift5 : ℕ := 12
def pShift6 : ℕ := 22
def pShift7 : ℕ := 26
def pShift8 : ℕ := 32

def winOff2 : ℕ := 92744624
def winOff3 : ℕ := 75738032
def winOff4 : ℕ := 29365720
def winOff5 : ℕ := 20862424
def winOff6 : ℕ := 6179564
def winOff7 : ℕ := 1927916
def winLen1 : ℕ := 10563280
def winLen2 : ℕ := 5281640
def winLen4 : ℕ := 2640820
def winLen8 : ℕ := 317104

structure S2Band4Out where
  ok4 : Bool
  base4 : ℤ
  w6 : ℕ
  w7 : ℕ
  w8 : ℕ

structure S2Band2Out where
  ok2 : Bool
  base2 : ℤ
  w4 : ℕ
  w5 : ℕ

structure S2Band1Out where
  ok1 : Bool
  base1 : ℤ
  w2 : ℕ
  w3 : ℕ

structure S2FusionCtx where
  ms96to60 : List ℕ
  ms32to96_16 : List ℕ
  ms36to96_16 : List ℕ
  ms36to96_15 : List ℕ
  ms36to96_14 : List ℕ
  ms32to96_14 : List ℕ
  msUp2 : List ℕ
  msUp4 : List ℕ
  idxMs : List ℕ
  bias59 : ℕ
  guard95 : ℕ
  maskHi36 : ℕ
  maskHi2 : ℕ
  maskLo80 : ℕ
  add16Mask : ℕ

def mkS2FusionCtx : S2FusionCtx :=
  { ms96to60 := masks96to60 16
    ms32to96_16 := T784G4.Stage2.MulCert.mkMasks 96 32 16 0
    ms36to96_16 := T784G4.Stage2.MulCert.mkMasks 96 36 16 0
    ms36to96_15 := T784G4.Stage2.MulCert.mkMasks 96 36 15 0
    ms36to96_14 := T784G4.Stage2.MulCert.mkMasks 96 36 14 0
    ms32to96_14 := T784G4.Stage2.MulCert.mkMasks 96 32 14 0
    msUp2 := masksUpsample2
    msUp4 := masksUpsample4
    idxMs := mkIdxMasks96
    bias59 := rep2T 96 16 (Nat.shiftLeft 1 59)
    guard95 := rep2T 96 16 (Nat.shiftLeft 1 95)
    maskHi36 := rep2T 96 16 (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 36) 1) 60)
    maskHi2 := rep2T 96 16 (Nat.shiftLeft 3 94)
    maskLo80 := rep2T 96 16 (Nat.sub (Nat.shiftLeft 1 80) 1)
    add16Mask := rep2T 96 16 (Nat.sub (Nat.shiftLeft 1 16) 1) }

def getLaneW (w idx X : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight X (Nat.mul w idx)) (Nat.sub (Nat.shiftLeft 1 w) 1)

def pack5_96 (v0 v1 v2 v3 v4 : ℕ) : ℕ :=
  Nat.lor v0
    (Nat.lor (Nat.shiftLeft v1 96)
      (Nat.lor (Nat.shiftLeft v2 192)
        (Nat.lor (Nat.shiftLeft v3 288) (Nat.shiftLeft v4 384))))

def shiftPrevK_96 (k prevK W : ℕ) : ℕ :=
  let maskAll := onesMask 6291456
  Nat.lor prevK (Nat.land (Nat.shiftLeft W (Nat.mul 96 k)) maskAll)

def shiftNextK_96 (k nextK W : ℕ) : ℕ :=
  Nat.lor (Nat.shiftRight W (Nat.mul 96 k)) (Nat.shiftLeft nextK (Nat.mul 96 (Nat.sub 65536 k)))

def shiftPrev1_96 (prevVal W : ℕ) : ℕ := shiftPrevK_96 1 prevVal W

def shiftNext1_96 (nextVal W : ℕ) : ℕ := shiftNextK_96 1 nextVal W

def readFineAt (s w idxBase pos win : ℕ) : ℕ :=
  if Nat.beq (Nat.land pos (Nat.sub s 1)) 0 then
    if Nat.blt pos idxBase then 0
    else
      let rel := Nat.sub pos idxBase
      let c := if Nat.beq s 1 then rel else if Nat.beq s 2 then Nat.shiftRight rel 1 else Nat.shiftRight rel 2
      getLaneW w c win
  else 0

def packSeq96 (f : ℕ → ℕ) (startU : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.lor (packSeq96 f startU n) (Nat.shiftLeft (f (Nat.add startU n)) (Nat.mul 96 n))

def sliceFine32To96 (ms : List ℕ) (startIdx win : ℕ) : ℕ :=
  let raw := Nat.land (Nat.shiftRight win (Nat.mul 32 startIdx)) (onesMask 2097152)
  T784G4.Stage2.MulCert.expandM 96 32 16 ms raw

def sliceFine36To96 (ms : List ℕ) (startIdx win : ℕ) : ℕ :=
  let raw := Nat.land (Nat.shiftRight win (Nat.mul 36 startIdx)) (onesMask 2359296)
  T784G4.Stage2.MulCert.expandM 96 36 16 ms raw

def sliceS2To96 (ctx : S2FusionCtx) (startC win : ℕ) : ℕ :=
  let raw := Nat.land (Nat.shiftRight win (Nat.mul 36 startC)) (onesMask 1179648)
  let exp96 := T784G4.Stage2.MulCert.expandM 96 36 15 ctx.ms36to96_15 raw
  upsample2Word96 ctx.msUp2 exp96

def sliceS4_36To96 (ms14 msUp4 : List ℕ) (startC win : ℕ) : ℕ :=
  let raw := Nat.land (Nat.shiftRight win (Nat.mul 36 startC)) (onesMask 589824)
  let exp96 := T784G4.Stage2.MulCert.expandM 96 36 14 ms14 raw
  upsample4Word96 msUp4 exp96

def sliceS4_32To96 (ms14 msUp4 : List ℕ) (startC win : ℕ) : ℕ :=
  let raw := Nat.land (Nat.shiftRight win (Nat.mul 32 startC)) (onesMask 524288)
  let exp96 := T784G4.Stage2.MulCert.expandM 96 32 14 ms14 raw
  upsample4Word96 msUp4 exp96

def sliceK8To96 (ctx : S2FusionCtx) (U0 win8 : ℕ) : ℕ :=
  let base8 := 136052736
  let endU := Nat.add U0 65536
  if Nat.ble endU base8 then
    0
  else if Nat.ble base8 U0 then
    let startC := Nat.shiftRight (Nat.sub U0 base8) 2
    sliceS4_32To96 ctx.ms32to96_14 ctx.msUp4 startC win8
  else
    let offLanes := Nat.sub base8 U0
    let w0 := sliceS4_32To96 ctx.ms32to96_14 ctx.msUp4 0 win8
    let maskAll := onesMask 6291456
    Nat.land (Nat.shiftLeft w0 (Nat.mul 96 offLanes)) maskAll

def prev5Fine (w idx0 U0 win : ℕ) : ℕ × ℕ :=
  let v0 := getLaneW w (Nat.sub idx0 5) win
  let v1 := getLaneW w (Nat.sub idx0 4) win
  let v2 := getLaneW w (Nat.sub idx0 3) win
  let v3 := getLaneW w (Nat.sub idx0 2) win
  let v4 := getLaneW w (Nat.sub idx0 1) win
  let pW := pack5_96 v0 v1 v2 v3 v4
  let pXW := pack5_96
    (Nat.mul (Nat.sub U0 5) v0) (Nat.mul (Nat.sub U0 4) v1)
    (Nat.mul (Nat.sub U0 3) v2) (Nat.mul (Nat.sub U0 2) v3) (Nat.mul (Nat.sub U0 1) v4)
  (pW, pXW)

def prev5S2 (c0 U0 win : ℕ) : ℕ × ℕ :=
  let v4 := getLaneW 36 (Nat.sub c0 2) win
  let v2 := getLaneW 36 (Nat.sub c0 1) win
  let pW := pack5_96 0 v4 0 v2 0
  let pXW := pack5_96 0 (Nat.mul (Nat.sub U0 4) v4) 0 (Nat.mul (Nat.sub U0 2) v2) 0
  (pW, pXW)

def prev5S4 (w c0 U0 win : ℕ) : ℕ × ℕ :=
  let v4 := getLaneW w (Nat.sub c0 1) win
  let pW := pack5_96 0 v4 0 0 0
  let pXW := pack5_96 0 (Nat.mul (Nat.sub U0 4) v4) 0 0 0
  (pW, pXW)

def oddMainStep96 (ctx : S2FusionCtx) (k cNum shFinal U0 : ℕ)
    (pW pXW W prevM : ℕ) : ℕ :=
  let XW := Nat.add (Nat.mul U0 W) (idxMul96 ctx.idxMs W)
  let s6XW := slidingSum6Word96 pXW XW
  let s6W := slidingSum6Word96 pW W
  let dK := Nat.mul 2049 k
  let num1 := Nat.sub (Nat.shiftLeft s6XW 16) (Nat.mul dK s6W)
  let mCur := shiftFloor96 16 ctx.maskLo80 num1
  let mPrev := shiftPrev1_96 prevM mCur
  let wCur := Nat.sub 65536 dK
  let blend := Nat.add (Nat.mul wCur mCur) (Nat.mul dK mPrev)
  let mBlend := shiftFloor96 16 ctx.maskLo80 blend
  let scaled := Nat.mul cNum mBlend
  let maskHiF := rep2T 96 16 (Nat.sub (Nat.shiftLeft 1 (Nat.sub 96 shFinal)) 1)
  shiftFloor96 shFinal maskHiF scaled

def evenMainStep96 (ctx : S2FusionCtx) (k cNum shFinal U0 : ℕ)
    (pW pXW W nextM : ℕ) : ℕ :=
  let XW := Nat.add (Nat.mul U0 W) (idxMul96 ctx.idxMs W)
  let s6XW := slidingSum6Word96 pXW XW
  let s6W := slidingSum6Word96 pW W
  let dK := Nat.mul 2049 k
  let num1 := Nat.add (Nat.shiftLeft s6XW 16) (Nat.mul dK s6W)
  let mCur := shiftCeil96 16 ctx.add16Mask ctx.maskLo80 num1
  let mNext := shiftNext1_96 nextM mCur
  let wCur := Nat.sub 65536 dK
  let blend := Nat.add (Nat.mul wCur mCur) (Nat.mul dK mNext)
  let mBlend := shiftCeil96 16 ctx.add16Mask ctx.maskLo80 blend
  let scaled := Nat.mul cNum mBlend
  let addF := rep2T 96 16 (Nat.sub (Nat.shiftLeft 1 shFinal) 1)
  let maskHiF := rep2T 96 16 (Nat.sub (Nat.shiftLeft 1 (Nat.sub 96 shFinal)) 1)
  shiftCeil96 shFinal addF maskHiF scaled

def scalarOddMCur (k s w idxBase U : ℕ) (win : ℕ) : ℕ :=
  let dK := Nat.mul 2049 k
  let rec go : ℕ → ℕ → ℕ → ℕ × ℕ
    | 0, sXW, sW => (sXW, sW)
    | d + 1, sXW, sW =>
      let pos := Nat.sub U d
      let v :=
        if Nat.beq (Nat.land pos (Nat.sub s 1)) 0 then
          let rel := Nat.sub pos idxBase
          let c := if Nat.beq s 1 then rel else if Nat.beq s 2 then Nat.shiftRight rel 1 else Nat.shiftRight rel 2
          getLaneW w c win
        else 0
      go d (Nat.add sXW (Nat.mul pos v)) (Nat.add sW v)
  let res := go 6 0 0
  Nat.shiftRight (Nat.sub (Nat.shiftLeft res.1 16) (Nat.mul dK res.2)) 16

def scalarEvenMCur (k s w idxBase U : ℕ) (win : ℕ) : ℕ :=
  let dK := Nat.mul 2049 k
  let rec go : ℕ → ℕ → ℕ → ℕ × ℕ
    | 0, sXW, sW => (sXW, sW)
    | d + 1, sXW, sW =>
      let pos := Nat.sub U d
      let v :=
        if Nat.beq (Nat.land pos (Nat.sub s 1)) 0 then
          if Nat.blt pos idxBase then 0
          else
            let rel := Nat.sub pos idxBase
            let c := if Nat.beq s 1 then rel else if Nat.beq s 2 then Nat.shiftRight rel 1 else Nat.shiftRight rel 2
            getLaneW w c win
        else 0
      go d (Nat.add sXW (Nat.mul pos v)) (Nat.add sW v)
  let res := go 6 0 0
  Nat.shiftRight (Nat.add (Nat.add (Nat.shiftLeft res.1 16) (Nat.mul dK res.2)) 65535) 16

def scalarSumLen (s w idxBase len U win : ℕ) : ℕ :=
  let rec go : ℕ → ℕ → ℕ
    | 0, acc => acc
    | d + 1, acc => go d (Nat.add acc (readFineAt s w idxBase (Nat.sub U d) win))
  go len 0

def scalarWDown (s w idxBase startPos win : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: rest =>
    Nat.add (Nat.mul c (readFineAt s w idxBase startPos win))
      (scalarWDown s w idxBase (Nat.sub startPos 1) win rest)

def scalarPenAt (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out) (U : ℕ) : ℕ :=
  let base := Nat.sub jMin 48
  let termOdd (shPen slack s w idxBase win : ℕ) (cs : List ℕ) : ℕ :=
    let dmW := scalarWDown s w idxBase (Nat.add U (Nat.sub s 1)) win cs
    let scaled := Nat.mul U (Nat.add dmW slack)
    Nat.shiftRight (Nat.add scaled (Nat.sub (Nat.shiftLeft 1 shPen) 1)) shPen
  let termEven (qCoeff shPen s w idxBase win : ℕ) (cs : List ℕ) : ℕ :=
    let dmW := scalarWDown s w idxBase (Nat.sub (Nat.add U s) 6) win cs
    let q84 := Nat.add (scalarSumLen s w idxBase 48 (Nat.add U 36) win) (scalarSumLen s w idxBase 48 U win)
    let scaled := Nat.add (Nat.mul U dmW) (Nat.mul qCoeff q84)
    Nat.shiftRight (Nat.add scaled (Nat.sub (Nat.shiftLeft 1 shPen) 1)) shPen
  Nat.add (termEven 35 8 1 32 base b1.w2 [3, 44])
    (Nat.add (termOdd 12 0 1 36 base b1.w3 [43, 5])
      (Nat.add (termEven 140 12 2 36 base b2.w4 [6, 48, 79, 37])
        (Nat.add (termOdd 13 84 2 36 base b2.w5 [36, 78, 49, 7])
          (Nat.add (termEven 560 14 4 36 base b4.w6 [8, 48, 88, 128, 153, 113, 73, 33])
            (Nat.add (termOdd 16 160 4 32 base b4.w7 [32, 72, 112, 152, 129, 89, 49, 9])
              (termEven 560 16 4 32 136052736 b4.w8 [10, 49, 88, 127, 146, 107, 69, 30]))))))

def swarShiftPrevW (rf : ℕ → ℕ) (U0 W k : ℕ) : ℕ :=
  if Nat.beq k 0 then W else shiftPrevK_96 k (packSeq96 rf (Nat.sub U0 k) k) W

def swarShiftNextW (rf : ℕ → ℕ) (U0 W k : ℕ) : ℕ :=
  if Nat.beq k 0 then W else shiftNextK_96 k (packSeq96 rf (Nat.add U0 65536) k) W

def swarWPrev (rf : ℕ → ℕ) (U0 W k : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: rest => Nat.add (Nat.mul c (swarShiftPrevW rf U0 W k)) (swarWPrev rf U0 W (Nat.add k 1) rest)

def swarWNext (rf : ℕ → ℕ) (U0 W : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: rest => Nat.add (Nat.mul c (swarShiftNextW rf U0 W rest.length)) (swarWNext rf U0 W rest)

def penOddBand96 (ctx : S2FusionCtx) (shPen slack s w idxBase U0 W win : ℕ)
    (csPos csNeg : List ℕ) : ℕ :=
  let rf := fun pos => readFineAt s w idxBase pos win
  let dmW := Nat.add (swarWNext rf U0 W csPos) (swarWPrev rf U0 W 1 csNeg)
  let dmSlack := if Nat.beq slack 0 then dmW else Nat.add dmW (rep2T 96 16 slack)
  let scaled := Nat.add (Nat.mul U0 dmSlack) (idxMul96 ctx.idxMs dmSlack)
  let addP := rep2T 96 16 (Nat.sub (Nat.shiftLeft 1 shPen) 1)
  let maskHiP := rep2T 96 16 (Nat.sub (Nat.shiftLeft 1 (Nat.sub 96 shPen)) 1)
  shiftCeil96 shPen addP maskHiP scaled

def penEvenDm96 (s w idxBase U0 W win : ℕ) (cs : List ℕ) : ℕ :=
  let rf := fun pos => readFineAt s w idxBase pos win
  swarWPrev rf U0 W (Nat.sub 6 s) cs

def penEvenQ84_96 (s w idxBase U0 pW W win : ℕ) : ℕ :=
  let s6 := Nat.land (slidingSum6Word96 pW W) (onesMask 6291456)
  let f6 := fun pos => scalarSumLen s w idxBase 6 pos win
  let s12 := Nat.add s6 (shiftPrevK_96 6 (packSeq96 f6 (Nat.sub U0 6) 6) s6)
  let f12 := fun pos => scalarSumLen s w idxBase 12 pos win
  let s24 := Nat.add s12 (shiftPrevK_96 12 (packSeq96 f12 (Nat.sub U0 12) 12) s12)
  let f24 := fun pos => scalarSumLen s w idxBase 24 pos win
  let s48 := Nat.add s24 (shiftPrevK_96 24 (packSeq96 f24 (Nat.sub U0 24) 24) s24)
  let f48 := fun pos => scalarSumLen s w idxBase 48 pos win
  Nat.add (shiftNextK_96 36 (packSeq96 f48 (Nat.add U0 65536) 36) s48) s48

def penEvenBand96 (ctx : S2FusionCtx) (qCoeff shPen s w idxBase U0 pW W win : ℕ)
    (cs : List ℕ) : ℕ :=
  let dmW := penEvenDm96 s w idxBase U0 W win cs
  let q84 := penEvenQ84_96 s w idxBase U0 pW W win
  let udm := Nat.add (Nat.mul U0 dmW) (idxMul96 ctx.idxMs dmW)
  let scaled := Nat.add udm (Nat.mul qCoeff q84)
  let addP := rep2T 96 16 (Nat.sub (Nat.shiftLeft 1 shPen) 1)
  let maskHiP := rep2T 96 16 (Nat.sub (Nat.shiftLeft 1 (Nat.sub 96 shPen)) 1)
  shiftCeil96 shPen addP maskHiP scaled

def finalizeDeltaBlk (ctx : S2FusionCtx) (b oddRaw evenRaw : ℕ) : Bool × ℕ :=
  let r0 := Nat.mul 65536 b
  let odd96 :=
    if Nat.ble (Nat.add r0 65536) nGrid then oddRaw
    else Nat.land oddRaw (onesMask (Nat.mul 96 (Nat.sub nGrid r0)))
  let even96 :=
    if Nat.ble (Nat.add r0 65536) nGrid then evenRaw
    else Nat.land evenRaw (onesMask (Nat.mul 96 (Nat.sub nGrid r0)))
  let ok := swarCheckBiased60 ctx.bias59 ctx.guard95 ctx.maskHi36 ctx.maskHi2 odd96 even96
  (ok, compact96to60 16 ctx.ms96to60 (fuseBiased60 ctx.bias59 odd96 even96))

structure S2BlkWins where
  U0 : ℕ
  base : ℕ
  W2 : ℕ
  W3 : ℕ
  W4 : ℕ
  W5 : ℕ
  W6 : ℕ
  W7 : ℕ
  W8 : ℕ

structure S2BlkPrevs where
  p2 : ℕ × ℕ
  p3 : ℕ × ℕ
  p4 : ℕ × ℕ
  p5 : ℕ × ℕ
  p6 : ℕ × ℕ
  p7 : ℕ × ℕ
  p8 : ℕ × ℕ

def buildDeltaWins (ctx : S2FusionCtx) (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (b : ℕ) : S2BlkWins :=
  let r0 := Nat.mul 65536 b
  let U0 := Nat.add jMin r0
  let base := Nat.sub jMin 48
  let idx1 := Nat.add r0 48
  let c2 := Nat.add (Nat.shiftRight r0 1) 24
  let c4 := Nat.add (Nat.shiftRight r0 2) 12
  { U0 := U0, base := base
    W2 := sliceFine32To96 ctx.ms32to96_16 idx1 b1.w2
    W3 := sliceFine36To96 ctx.ms36to96_16 idx1 b1.w3
    W4 := sliceS2To96 ctx c2 b2.w4
    W5 := sliceS2To96 ctx c2 b2.w5
    W6 := sliceS4_36To96 ctx.ms36to96_14 ctx.msUp4 c4 b4.w6
    W7 := sliceS4_32To96 ctx.ms32to96_14 ctx.msUp4 c4 b4.w7
    W8 := sliceK8To96 ctx U0 b4.w8 }

def buildDeltaPrevs (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out) (b : ℕ) : S2BlkPrevs :=
  let r0 := Nat.mul 65536 b
  let U0 := Nat.add jMin r0
  let idx1 := Nat.add r0 48
  let c2 := Nat.add (Nat.shiftRight r0 1) 24
  let c4 := Nat.add (Nat.shiftRight r0 2) 12
  { p2 := prev5Fine 32 idx1 U0 b1.w2
    p3 := prev5Fine 36 idx1 U0 b1.w3
    p4 := prev5S2 c2 U0 b2.w4
    p5 := prev5S2 c2 U0 b2.w5
    p6 := prev5S4 36 c4 U0 b4.w6
    p7 := prev5S4 32 c4 U0 b4.w7
    p8 := if Nat.ble 136052740 U0 then
        prev5S4 32 (Nat.shiftRight (Nat.sub U0 136052736) 2) U0 b4.w8
      else (0, 0) }

def buildDeltaOddMain (ctx : S2FusionCtx) (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (w : S2BlkWins) (p : S2BlkPrevs) : ℕ :=
  let odd3 := oddMainStep96 ctx 3 782936746 36 w.U0 p.p3.1 p.p3.2 w.W3
    (scalarOddMCur 3 1 36 w.base (Nat.sub w.U0 1) b1.w3)
  let odd5 := oddMainStep96 ctx 5 28 13 w.U0 p.p5.1 p.p5.2 w.W5
    (scalarOddMCur 5 2 36 w.base (Nat.sub w.U0 1) b2.w5)
  let odd7 := oddMainStep96 ctx 7 20 16 w.U0 p.p7.1 p.p7.2 w.W7
    (scalarOddMCur 7 4 32 w.base (Nat.sub w.U0 1) b4.w7)
  Nat.add (Nat.add odd3 odd5) odd7

def buildDeltaEvenMain (ctx : S2FusionCtx) (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (w : S2BlkWins) (p : S2BlkPrevs) : ℕ :=
  let even2 := evenMainStep96 ctx 2 70 8 w.U0 p.p2.1 p.p2.2 w.W2
    (scalarEvenMCur 2 1 32 w.base (Nat.add w.U0 65536) b1.w2)
  let even4 := evenMainStep96 ctx 4 35 12 w.U0 p.p4.1 p.p4.2 w.W4
    (scalarEvenMCur 4 2 36 w.base (Nat.add w.U0 65536) b2.w4)
  let even6 := evenMainStep96 ctx 6 391468374 38 w.U0 p.p6.1 p.p6.2 w.W6
    (scalarEvenMCur 6 4 36 w.base (Nat.add w.U0 65536) b4.w6)
  let even8 := evenMainStep96 ctx 8 35 17 w.U0 p.p8.1 p.p8.2 w.W8
    (scalarEvenMCur 8 4 32 136052736 (Nat.add w.U0 65536) b4.w8)
  Nat.add (Nat.add (Nat.add even2 even4) even6) even8

def buildDeltaPenCur (ctx : S2FusionCtx) (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (w : S2BlkWins) (p : S2BlkPrevs) : ℕ :=
  Nat.add (penEvenBand96 ctx 35 8 1 32 w.base w.U0 p.p2.1 w.W2 b1.w2 [3, 44])
    (Nat.add (penOddBand96 ctx 12 0 1 36 w.base w.U0 w.W3 b1.w3 [43] [5])
      (Nat.add (penEvenBand96 ctx 140 12 2 36 w.base w.U0 p.p4.1 w.W4 b2.w4 [6, 48, 79, 37])
        (Nat.add (penOddBand96 ctx 13 84 2 36 w.base w.U0 w.W5 b2.w5 [36, 78] [49, 7])
          (Nat.add (penEvenBand96 ctx 560 14 4 36 w.base w.U0 p.p6.1 w.W6 b4.w6 [8, 48, 88, 128, 153, 113, 73, 33])
            (Nat.add (penOddBand96 ctx 16 160 4 32 w.base w.U0 w.W7 b4.w7 [32, 72, 112, 152] [129, 89, 49, 9])
              (penEvenBand96 ctx 560 16 4 32 136052736 w.U0 p.p8.1 w.W8 b4.w8 [10, 49, 88, 127, 146, 107, 69, 30]))))))

def buildDeltaBlkReal (ctx : S2FusionCtx) (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (b : ℕ) : Bool × ℕ :=
  let w := buildDeltaWins ctx b1 b2 b4 b
  let p := buildDeltaPrevs b1 b2 b4 b
  let oddMain := buildDeltaOddMain ctx b1 b2 b4 w p
  let evenMain := buildDeltaEvenMain ctx b1 b2 b4 w p
  let penCur := buildDeltaPenCur ctx b1 b2 b4 w p
  let penNext := shiftNext1_96 (scalarPenAt b1 b2 b4 (Nat.add w.U0 65536)) penCur
  let oddRaw := Nat.add oddMain penCur
  let evenRaw := Nat.add evenMain penNext
  finalizeDeltaBlk ctx b oddRaw evenRaw

end FusionCore
end T784G4.Stage2
namespace T784G4.Stage2
section ChunkExecA
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def certPair36 (rows : ℕ) (isSqr : Bool) (A B : ℕ) : Bool × ℕ × ℕ :=
  let lanes := Nat.mul rows R
  let L4 := Nat.shiftRight lanes 2
  let bits := Nat.mul 36 lanes
  let maskM := onesMask bits
  let m4 := repBin 144 L4 (Nat.sub (Nat.shiftLeft 1 36) 1)
  let d4 := Nat.sub (Nat.shiftLeft 1 144) 1
  let X := Nat.land A maskM
  let dX := dsumChunk144 m4 d4 X
  if isSqr then
    let r := sqrCert36 bits maskM m4 d4 X dX
    (r.1, r.2.1, r.2.2.2.1)
  else
    let Y := Nat.land B maskM
    let dY := dsumChunk144 m4 d4 Y
    let r := mulCert36 bits maskM m4 d4 X dX Y dY
    (r.1, r.2.1, r.2.2.2.1)

def certPair48 (rows : ℕ) (isSqr : Bool) (A B : ℕ) : Bool × ℕ × ℕ :=
  let lanes := Nat.mul rows R
  let L4 := Nat.shiftRight lanes 2
  let bits := Nat.mul 48 lanes
  let maskM := onesMask bits
  let m4 := repBin 192 L4 (Nat.sub (Nat.shiftLeft 1 48) 1)
  let d4 := Nat.sub (Nat.shiftLeft 1 192) 1
  let X := Nat.land A maskM
  let dX := dsumChunk192 m4 d4 X
  if isSqr then
    let r := sqrCert48 bits maskM m4 d4 X dX
    (r.1, r.2.1, r.2.2.2.1)
  else
    let Y := Nat.land B maskM
    let dY := dsumChunk192 m4 d4 Y
    let r := mulCert48 bits maskM m4 d4 X dX Y dY
    (r.1, r.2.1, r.2.2.2.1)

def certPair60 (rows : ℕ) (isSqr : Bool) (A B : ℕ) : Bool × ℕ × ℕ :=
  let lanes := Nat.mul rows R
  let L4 := Nat.shiftRight lanes 2
  let bits := Nat.mul 60 lanes
  let maskM := onesMask bits
  let m4 := repBin 240 L4 (Nat.sub (Nat.shiftLeft 1 60) 1)
  let d4 := Nat.sub (Nat.shiftLeft 1 240) 1
  let X := Nat.land A maskM
  let dX := dsumChunk240 m4 d4 X
  if isSqr then
    let r := sqrCert60 bits maskM m4 d4 X dX
    (r.1, r.2.1, r.2.2.2.1)
  else
    let Y := Nat.land B maskM
    let dY := dsumChunk240 m4 d4 Y
    let r := mulCert60 bits maskM m4 d4 X dX Y dY
    (r.1, r.2.1, r.2.2.2.1)

def certAddW (w rows A B : ℕ) : Bool × ℕ :=
  let lanes := Nat.mul rows R
  let L4 := Nat.shiftRight lanes 2
  let bits := Nat.mul w lanes
  let maskM := onesMask bits
  let X := Nat.land A maskM
  let Y := Nat.land B maskM
  let w4 := Nat.shiftLeft w 2
  let m4 := repBin w4 L4 (Nat.sub (Nat.shiftLeft 1 w) 1)
  let d4 := Nat.sub (Nat.shiftLeft 1 w4) 1
  let S := Nat.add X Y
  let hi0 := Nat.beq (Nat.shiftRight S bits) 0
  let okD := Nat.beq (dsumChunk4 w m4 d4 S) (Nat.add (dsumChunk4 w m4 d4 X) (dsumChunk4 w m4 d4 Y))
  (hi0 && okD, S)

def certAdd2W (w rows A B : ℕ) : Bool × ℕ :=
  let dB := certAddW w rows B B
  let s := certAddW w rows A dB.2
  (dB.1 && s.1, s.2)

def pqWordW (w lanes X : ℕ) : ℕ × ℕ :=
  let L4 := Nat.shiftRight lanes 2
  let w4 := Nat.shiftLeft w 2
  let m4 := repBin w4 L4 (Nat.sub (Nat.shiftLeft 1 w) 1)
  let d4 := Nat.sub (Nat.shiftLeft 1 w4) 1
  pqChunk4 w m4 d4 X

def pqBaseTerm (k cKVal s sh offK P Q : ℕ) (isEven : Bool) : ℕ :=
  let dK := Nat.mul 2049 k
  let offScaled :=
    if isEven then Nat.add (Nat.shiftLeft offK 16) dK
    else Nat.sub (Nat.shiftLeft offK 16) dK
  let num := Nat.mul cKVal (Nat.add (Nat.mul offScaled P) (Nat.shiftLeft (Nat.mul s Q) 16))
  let shTot := Nat.add sh 16
  if isEven then
    Nat.shiftRight (Nat.add num (Nat.sub (Nat.shiftLeft 1 shTot) 1)) shTot
  else
    Nat.shiftRight num shTot

def baseRamp48 (k cKVal s w pSh sh : ℕ) (isEven : Bool) (win : ℕ) : ℕ :=
  let dK := Nat.mul 2049 k
  let baseU := Nat.sub jMin 48
  let rec go : ℕ → ℕ → ℕ
    | 0, acc => acc
    | i + 1, acc =>
      let u := Nat.sub 48 i
      let pos := Nat.add baseU u
      let contrib :=
        if Nat.beq (Nat.land pos (Nat.sub s 1)) 0 then
          let c := if Nat.beq s 1 then u else if Nat.beq s 2 then Nat.shiftRight u 1 else Nat.shiftRight u 2
          let fv := getLaneW w c win
          let rem := Nat.sub jMin pos
          let rw :=
            if isEven then
              if Nat.ble 6 rem then 393216
              else Nat.add (Nat.shiftLeft rem 16) dK
            else
              if Nat.ble 7 rem then 393216
              else if Nat.beq rem 0 then 0
              else Nat.sub (Nat.shiftLeft rem 16) dK
          let xScaled :=
            if isEven then Nat.add (Nat.shiftLeft pos 16) dK
            else Nat.sub (Nat.shiftLeft pos 16) dK
          Nat.mul (Nat.mul xScaled rw) fv
        else 0
      go i (Nat.add acc contrib)
  let raw := Nat.mul cKVal (go 49 0)
  let shEff := Nat.add (Nat.sub sh pSh) 32
  let den := Nat.mul 6 (Nat.shiftLeft 1 shEff)
  if isEven then
    Nat.div (Nat.add raw (Nat.sub den 1)) den
  else
    Nat.div raw den

def pqConvPair (Pa Qa Pb Qb : ℕ) : ℕ × ℕ :=
  (Nat.mul Pa Pb, Nat.add (Nat.mul Qa Pb) (Nat.mul Pa Qb))

def packBlk16 (wSrc wDst pShift : ℕ) (isCeil : Bool) (ms : List ℕ)
    (addM maskLo maskHi topM raw : ℕ) : Bool × ℕ :=
  let topOk := if isCeil && !(Nat.beq pShift 0) then Nat.beq (Nat.land raw topM) 0 else true
  let shifted :=
    if Nat.beq pShift 0 then raw
    else if isCeil then
      Nat.land (Nat.shiftRight (Nat.add raw addM) pShift) maskLo
    else
      Nat.land (Nat.shiftRight raw pShift) maskLo
  let ok := topOk && Nat.beq (Nat.land shifted maskHi) 0
  (ok, T784G4.Stage2.MulCert.compactM wSrc wDst 16 ms shifted)

def packWin16Aux (wSrc wDst pShift : ℕ) (isCeil : Bool) (ms : List ℕ)
    (addM maskLo maskHi topM maskSrc blkSrcBits blkDstBits : ℕ) :
    ℕ → ℕ → ℕ → Bool → ℕ → Bool × ℕ
  | 0, _, _, okAcc, acc => (okAcc, acc)
  | rem + 1, xRem, shDst, okAcc, acc =>
    let slice := Nat.land xRem maskSrc
    let blk := packBlk16 wSrc wDst pShift isCeil ms addM maskLo maskHi topM slice
    let acc' := Nat.lor acc (Nat.shiftLeft blk.2 shDst)
    packWin16Aux wSrc wDst pShift isCeil ms addM maskLo maskHi topM maskSrc blkSrcBits blkDstBits
      rem (Nat.shiftRight xRem blkSrcBits) (Nat.add shDst blkDstBits) (okAcc && blk.1) acc'

def packWin16 (wSrc wDst pShift : ℕ) (isCeil : Bool) (nLanes X : ℕ) : Bool × ℕ :=
  let nBlks := Nat.shiftRight (Nat.add nLanes 65535) 16
  let ms := T784G4.Stage2.MulCert.mkMasks wSrc wDst 16 0
  let addM :=
    if Nat.beq pShift 0 then 0
    else T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 pShift) 1)
  let maskLo := T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc pShift)) 1)
  let maskHi := T784G4.Stage2.FusionBridge.rep2T wSrc 16
    (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (Nat.sub wSrc wDst)) 1) wDst)
  let topM := T784G4.Stage2.FusionBridge.rep2T wSrc 16 (Nat.shiftLeft 1 (Nat.sub wSrc 1))
  let blkSrcBits := Nat.mul wSrc 65536
  let blkDstBits := Nat.mul wDst 65536
  let maskSrc := onesMask blkSrcBits
  let res := packWin16Aux wSrc wDst pShift isCeil ms addM maskLo maskHi topM maskSrc blkSrcBits blkDstBits
    nBlks X 0 true 0
  let outBits := Nat.mul wDst nLanes
  (res.1, Nat.land res.2 (onesMask outBits))

def slice2ChunksW (w chunkLanes startLane nLanes cA cB : ℕ) : ℕ :=
  let loN := if Nat.ble (Nat.add startLane nLanes) chunkLanes then nLanes else Nat.sub chunkLanes startLane
  let loBits := Nat.mul w loN
  let loPart := Nat.land (Nat.shiftRight cA (Nat.mul w startLane)) (onesMask loBits)
  if Nat.ble (Nat.add startLane nLanes) chunkLanes then
    loPart
  else
    let hiN := Nat.sub nLanes loN
    let hiPart := Nat.land cB (onesMask (Nat.mul w hiN))
    Nat.lor loPart (Nat.shiftLeft hiPart loBits)

structure S2B4C24 where
  ok : Bool
  c2_0 : ℕ
  c2_1 : ℕ
  c4_0 : ℕ
  c4_1 : ℕ

def computeBand4_c24 : S2B4C24 :=
  let m0 := certPair60 135 true c4h1_60_0 c4h1_60_0
  let m1 := certPair60 135 false c4h1_60_0 c4h1_60_1
  let a2_1 := certAdd2W 60 135 m0.2.2 m1.2.1
  let m2 := certPair60 135 true m0.2.1 m0.2.1
  let m3 := certPair60 135 false m0.2.1 a2_1.2
  let a4_1 := certAdd2W 60 135 m2.2.2 m3.2.1
  { ok := m0.1 && m1.1 && a2_1.1 && m2.1 && m3.1 && a4_1.1
    c2_0 := m0.2.1, c2_1 := a2_1.2
    c4_0 := m2.2.1, c4_1 := a4_1.2 }

structure S2B4C678 where
  ok : Bool
  c6_0 : ℕ
  c6_1 : ℕ
  c7_0 : ℕ
  c7_1 : ℕ
  c8_0 : ℕ

def computeBand4_c678 (x : S2B4C24) : S2B4C678 :=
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
  { ok := m4.1 && m5.1 && m6.1 && a6_1a.1 && a6_1.1 &&
      m7.1 && m8.1 && m9.1 && a7_1a.1 && a7_1.1 && m10.1
    c6_0 := m4.2.1, c6_1 := a6_1.2
    c7_0 := m7.2.1, c7_1 := a7_1.2
    c8_0 := m10.2.1 }

def computeBand4_packBase (y : S2B4C678) (okPrev : Bool) : S2Band4Out :=
  let pre6 := Nat.sub winOff6 L4h
  let w6Raw := slice2ChunksW 60 L4h pre6 winLen4 y.c6_1 0
  let w7Raw := slice2ChunksW 60 L4h winOff7 winLen4 y.c7_0 y.c7_1
  let w6c := packWin16 60 36 22 true winLen4 w6Raw
  let w7c := packWin16 60 32 26 false winLen4 w7Raw
  let w8c := packWin16 60 32 32 true winLen8 y.c8_0
  let pq6_0 := pqWordW 60 L4h y.c6_0
  let pq6_1 := pqWordW 60 pre6 (Nat.land y.c6_1 (onesMask (Nat.mul 60 pre6)))
  let b6 := Nat.add
    (Nat.add (pqBaseTerm 6 140 4 36 (Nat.mul 6 off) pq6_0.1 pq6_0.2 true)
      (pqBaseTerm 6 140 4 36 (Nat.add (Nat.mul 6 off) (Nat.mul 4 L4h)) pq6_1.1 pq6_1.2 true))
    (baseRamp48 6 140 4 36 22 36 true w6c.2)
  let pq7_0 := pqWordW 60 winOff7 (Nat.land y.c7_0 (onesMask (Nat.mul 60 winOff7)))
  let b7 := Nat.add
    (pqBaseTerm 7 120 4 42 (Nat.mul 7 off) pq7_0.1 pq7_0.2 false)
    (baseRamp48 7 120 4 32 26 42 false w7c.2)
  { ok4 := okPrev && y.ok && w6c.1 && w7c.1 && w8c.1
    base4 := (b7 : ℤ) - (b6 : ℤ)
    w6 := w6c.2, w7 := w7c.2, w8 := w8c.2 }

def computeBand4 : S2Band4Out :=
  let x := computeBand4_c24
  let y := computeBand4_c678 x
  computeBand4_packBase y x.ok

structure S2B2C4 where
  ok : Bool
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ

def computeBand2_k2 : S2B2C4 :=
  let m0 := certPair48 316 true c2h1_48_0 c2h1_48_0
  let m1 := certPair48 316 false c2h1_48_0 c2h1_48_1
  let m2 := certPair48 316 false c2h1_48_0 c2h1_48_2
  let m3 := certPair48 110 false c2h1_48_0 c2h1_48_3
  let m4 := certPair48 316 true c2h1_48_1 c2h1_48_1
  let m5 := certPair48 110 false c2h1_48_1 c2h1_48_2
  let a2_1 := certAdd2W 48 316 m0.2.2 m1.2.1
  let a2_2a := certAdd2W 48 316 m4.2.1 m1.2.2
  let a2_2 := certAdd2W 48 316 a2_2a.2 m2.2.1
  let a2_3a := certAdd2W 48 110 m4.2.2 m2.2.2
  let a2_3b := certAdd2W 48 110 a2_3a.2 m3.2.1
  let a2_3 := certAdd2W 48 110 a2_3b.2 m5.2.1
  { ok := m0.1 && m1.1 && m2.1 && m3.1 && m4.1 && m5.1 &&
      a2_1.1 && a2_2a.1 && a2_2.1 && a2_3a.1 && a2_3b.1 && a2_3.1
    c0 := m0.2.1, c1 := a2_1.2, c2 := a2_2.2, c3 := a2_3.2 }

def computeBand2_k4 (k2 : S2B2C4) : S2B2C4 :=
  let m6 := certPair48 316 true k2.c0 k2.c0
  let m7 := certPair48 316 false k2.c0 k2.c1
  let m8 := certPair48 316 false k2.c0 k2.c2
  let m9 := certPair48 110 false k2.c0 k2.c3
  let m10 := certPair48 316 true k2.c1 k2.c1
  let m11 := certPair48 110 false k2.c1 k2.c2
  let a4_1 := certAdd2W 48 316 m6.2.2 m7.2.1
  let a4_2a := certAdd2W 48 316 m10.2.1 m7.2.2
  let a4_2 := certAdd2W 48 316 a4_2a.2 m8.2.1
  let a4_3a := certAdd2W 48 110 m10.2.2 m8.2.2
  let a4_3b := certAdd2W 48 110 a4_3a.2 m9.2.1
  let a4_3 := certAdd2W 48 110 a4_3b.2 m11.2.1
  { ok := m6.1 && m7.1 && m8.1 && m9.1 && m10.1 && m11.1 &&
      a4_1.1 && a4_2a.1 && a4_2.1 && a4_3a.1 && a4_3b.1 && a4_3.1
    c0 := m6.2.1, c1 := a4_1.2, c2 := a4_2.2, c3 := a4_3.2 }

structure S2B2K5 where
  ok : Bool
  c5_1 : ℕ
  c5_2 : ℕ

def computeBand2_k5 (k4 : S2B2C4) : S2B2K5 :=
  let m12 := certPair48 316 false k4.c0 c2h1_48_1
  let m13 := certPair48 316 false k4.c1 c2h1_48_0
  let m14 := certPair48 166 false k4.c0 c2h1_48_2
  let m15 := certPair48 166 false k4.c1 c2h1_48_1
  let m16 := certPair48 166 false k4.c2 c2h1_48_0
  let a5_1 := certAddW 48 316 m12.2.1 m13.2.1
  let a5_2a := certAddW 48 166 m12.2.2 m13.2.2
  let a5_2b := certAddW 48 166 a5_2a.2 m14.2.1
  let a5_2c := certAddW 48 166 a5_2b.2 m15.2.1
  let a5_2 := certAddW 48 166 a5_2c.2 m16.2.1
  { ok := m12.1 && m13.1 && m14.1 && m15.1 && m16.1 &&
      a5_1.1 && a5_2a.1 && a5_2b.1 && a5_2c.1 && a5_2.1
    c5_1 := a5_1.2, c5_2 := a5_2.2 }

def computeBand2_b4 (k4 : S2B2C4) (pre4 w4 : ℕ) : ℕ :=
  let pq4_0 := pqWordW 48 L2h k4.c0
  let pq4_1 := pqWordW 48 L2h k4.c1
  let pq4_2 := pqWordW 48 pre4 (Nat.land k4.c2 (onesMask (Nat.mul 48 pre4)))
  Nat.add
    (Nat.add
      (Nat.add (pqBaseTerm 4 210 2 20 (Nat.mul 4 off) pq4_0.1 pq4_0.2 true)
        (pqBaseTerm 4 210 2 20 (Nat.add (Nat.mul 4 off) (Nat.mul 2 L2h)) pq4_1.1 pq4_1.2 true))
      (pqBaseTerm 4 210 2 20 (Nat.add (Nat.mul 4 off) (Nat.mul 4 L2h)) pq4_2.1 pq4_2.2 true))
    (baseRamp48 4 210 2 36 8 20 true w4)

def computeBand2_b5 (k4 : S2B2C4) (k5 : S2B2K5) (pre5 w5 : ℕ) : ℕ :=
  let pq_c40 := pqWordW 48 L2h k4.c0
  let pq_c10 := pqWordW 48 L2h c2h1_48_0
  let pq5_00 := pqConvPair pq_c40.1 pq_c40.2 pq_c10.1 pq_c10.2
  let pq5_1 := pqWordW 48 L2h k5.c5_1
  let pq5_2 := pqWordW 48 pre5 (Nat.land k5.c5_2 (onesMask (Nat.mul 48 pre5)))
  Nat.add
    (Nat.add
      (Nat.add (pqBaseTerm 5 168 2 25 (Nat.mul 5 off) pq5_00.1 pq5_00.2 false)
        (pqBaseTerm 5 168 2 25 (Nat.add (Nat.mul 5 off) (Nat.mul 2 L2h)) pq5_1.1 pq5_1.2 false))
      (pqBaseTerm 5 168 2 25 (Nat.add (Nat.mul 5 off) (Nat.mul 4 L2h)) pq5_2.1 pq5_2.2 false))
    (baseRamp48 5 168 2 36 12 25 false w5)

def computeBand2 : S2Band2Out :=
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
  { ok2 := k2.ok && k4.ok && k5.ok && w4c.1 && w5c.1
    base2 := (b5 : ℤ) - (b4 : ℤ)
    w4 := w4c.2, w5 := w5c.2 }

end ChunkExecA
end T784G4.Stage2
namespace T784G4.Stage2
section ChunkExecB
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
structure S2B1M2A where
  ok : Bool
  m00 : ℕ × ℕ
  m01 : ℕ × ℕ
  m02 : ℕ × ℕ
  m03 : ℕ × ℕ
  m04 : ℕ × ℕ
  m05 : ℕ × ℕ
  m11 : ℕ × ℕ
  m12 : ℕ × ℕ

structure S2B1M2B where
  ok : Bool
  m13 : ℕ × ℕ
  m14 : ℕ × ℕ
  m15 : ℕ × ℕ
  m22 : ℕ × ℕ
  m23 : ℕ × ℕ
  m24 : ℕ × ℕ
  m25 : ℕ × ℕ
  m33 : ℕ × ℕ
  m34 : ℕ × ℕ

structure S2B1H2 where
  ok : Bool
  h0 : ℕ
  h1 : ℕ
  h2 : ℕ
  h3 : ℕ
  h4 : ℕ
  h5 : ℕ
  h6 : ℕ
  h7 : ℕ

structure S2B1M3A where
  ok : Bool
  k04 : ℕ × ℕ
  k13 : ℕ × ℕ
  k22 : ℕ × ℕ
  k31 : ℕ × ℕ
  k40 : ℕ × ℕ
  k05 : ℕ × ℕ
  k14 : ℕ × ℕ
  k23 : ℕ × ℕ

structure S2B1M3B where
  ok : Bool
  k32 : ℕ × ℕ
  k41 : ℕ × ℕ
  k50 : ℕ × ℕ
  k15 : ℕ × ℕ
  k24 : ℕ × ℕ
  k33 : ℕ × ℕ
  k42 : ℕ × ℕ
  k51 : ℕ × ℕ
  k60 : ℕ × ℕ

end ChunkExecB
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundA
open Finset T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
theorem lane_lt_pow (w i x : ℕ) : lane w i x < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos w)

end FusionSoundA
end T784G4.Stage2
namespace T784G4.Stage2
section BandSoundA
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word
theorem land_word_trunc (w N M : ℕ) (hMN : M ≤ N) (f : ℕ → ℕ)
    (hf : ∀ i < N, f i < 2 ^ w) :
    Nat.land (word (2 ^ w) N f) (onesMask (Nat.mul w M)) =
      word (2 ^ w) M f := by
  unfold onesMask
  change (word (2 ^ w) N f) &&& ((1 <<< (w * M)) - 1) = _
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  have hsp := word_split (2 ^ w) M (N - M) f
  rw [show M + (N - M) = N by omega] at hsp
  rw [hsp, ← pow_mul, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (word_lt w M f (fun i hi => hf i (lt_of_lt_of_le hi hMN)))

end BandSoundA
end T784G4.Stage2
namespace T784G4.Stage2
section BandSoundC
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word conv
open scoped BigOperators Polynomial
theorem poly_mul_coeff_chunks (P Q : ℕ[X]) (L c i : ℕ) (hL : 0 < L) (hi : i < L) :
    (P * Q).coeff (c * L + i) =
      (∑ a ∈ range (c + 1),
        conv (fun u => P.coeff (a * L + u)) (fun u => Q.coeff ((c - a) * L + u)) L L i) +
      (if c = 0 then 0 else
        ∑ a ∈ range c,
          conv (fun u => P.coeff (a * L + u)) (fun u => Q.coeff ((c - 1 - a) * L + u)) L L (L + i)) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => P.coeff x * Q.coeff y)]

  have hpart : ∀ n : ℕ, ∑ x ∈ range (c * L + i + 1), P.coeff x * Q.coeff (c * L + i - x) =
      (∑ a ∈ range (c + 1), ∑ u ∈ range (i + 1), P.coeff (a * L + u) * Q.coeff ((c - a) * L + (i - u))) +
      (if c = 0 then 0 else
        ∑ a ∈ range c, ∑ u ∈ Finset.Ico (i + 1) L, P.coeff (a * L + u) * Q.coeff ((c - 1 - a) * L + (L + i - u))) := by
    intro _
    induction c with
    | zero =>
      simp only [zero_mul, zero_add, Nat.sub_zero, Finset.range_one, Finset.sum_singleton, ↓reduceIte, add_zero]
    | succ m ih =>

      have hsplit : ∑ x ∈ range ((m + 1) * L + i + 1), P.coeff x * Q.coeff ((m + 1) * L + i - x) =
          (∑ a ∈ range (m + 1), ∑ u ∈ range L, P.coeff (a * L + u) * Q.coeff ((m + 1) * L + i - (a * L + u))) +
          (∑ u ∈ range (i + 1), P.coeff ((m + 1) * L + u) * Q.coeff ((m + 1) * L + i - ((m + 1) * L + u))) := by
        have hstep : ∀ k : ℕ, ∑ x ∈ range (k * L), P.coeff x * Q.coeff ((m + 1) * L + i - x) =
            ∑ a ∈ range k, ∑ u ∈ range L, P.coeff (a * L + u) * Q.coeff ((m + 1) * L + i - (a * L + u)) := by
          intro k
          induction k with
          | zero => simp
          | succ k' ihk =>
            rw [show (k' + 1) * L = k' * L + L by ring, Finset.sum_range_add, ihk, Finset.sum_range_succ]
        rw [show (m + 1) * L + i + 1 = (m + 1) * L + (i + 1) by omega, Finset.sum_range_add, hstep (m + 1)]
      rw [hsplit]
      have hinner : ∀ a ∈ range (m + 1),
          ∑ u ∈ range L, P.coeff (a * L + u) * Q.coeff ((m + 1) * L + i - (a * L + u)) =
          (∑ u ∈ range (i + 1), P.coeff (a * L + u) * Q.coeff ((m + 1 - a) * L + (i - u))) +
          (∑ u ∈ Finset.Ico (i + 1) L, P.coeff (a * L + u) * Q.coeff ((m - a) * L + (L + i - u))) := by
        intro a ha
        have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hrg : range L = range (i + 1) ∪ Finset.Ico (i + 1) L := by
          ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (range (i + 1)) (Finset.Ico (i + 1) L) := by
          rw [Finset.disjoint_left]; intro u hu1 hu2
          simp only [Finset.mem_range, Finset.mem_Ico] at hu1 hu2; omega
        rw [hrg, Finset.sum_union hdisj]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun u hu => ?_) (Finset.sum_congr rfl fun u hu => ?_)
        · have hui : u ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
          have hmul : (m + 1) * L = (m + 1 - a) * L + a * L := by
            rw [← add_mul, Nat.sub_add_cancel (by omega)]
          exact congrArg (fun k => P.coeff (a * L + u) * Q.coeff k) (by omega)
        · simp only [Finset.mem_Ico] at hu
          have hmul : (m + 1) * L = (m - a) * L + a * L + L := by
            have hma : (m - a) + a = m := by omega
            calc (m + 1) * L = ((m - a) + a + 1) * L := by rw [hma]
              _ = (m - a) * L + a * L + L := by ring
          exact congrArg (fun k => P.coeff (a * L + u) * Q.coeff k) (by omega)
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      conv_rhs => rw [Finset.sum_range_succ (f := fun a => ∑ u ∈ range (i + 1), P.coeff (a * L + u) * Q.coeff ((m + 1 - a) * L + (i - u)))]
      have hlast : ∑ u ∈ range (i + 1), P.coeff ((m + 1) * L + u) * Q.coeff ((m + 1) * L + i - ((m + 1) * L + u)) =
          ∑ u ∈ range (i + 1), P.coeff ((m + 1) * L + u) * Q.coeff ((m + 1 - (m + 1)) * L + (i - u)) := by
        refine Finset.sum_congr rfl fun u _ =>
          congrArg (fun k => P.coeff ((m + 1) * L + u) * Q.coeff k) (by simp only [Nat.sub_self, zero_mul, zero_add]; omega)
      rw [hlast]
      ring
  rw [hpart 0]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => ?_) ?_
  · unfold conv
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
      (if x < L then P.coeff (a * L + x) else 0) * (if y < L then Q.coeff ((c - a) * L + y) else 0))]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hui : u ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    simp [show u < L by omega, show i - u < L by omega]
  · split_ifs with hc0
    · rfl
    · refine Finset.sum_congr rfl fun a _ => ?_
      unfold conv
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y =>
        (if x < L then P.coeff (a * L + x) else 0) * (if y < L then Q.coeff ((c - 1 - a) * L + y) else 0))]
      have hrg : range (L + i + 1) = (range (i + 1) ∪ Finset.Ico (i + 1) L) ∪ Finset.Ico L (L + i + 1) := by
        ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd1 : Disjoint (range (i + 1)) (Finset.Ico (i + 1) L) := by
        rw [Finset.disjoint_left]; intro u h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      have hd2 : Disjoint (range (i + 1) ∪ Finset.Ico (i + 1) L) (Finset.Ico L (L + i + 1)) := by
        rw [Finset.disjoint_left]; intro u h1 h2; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hrg, Finset.sum_union hd2, Finset.sum_union hd1]
      have hz1 : ∑ u ∈ range (i + 1), (if u < L then P.coeff (a * L + u) else 0) *
          (if L + i - u < L then Q.coeff ((c - 1 - a) * L + (L + i - u)) else 0) = 0 :=
        Finset.sum_eq_zero fun u hu => by have := Finset.mem_range.mp hu; simp [show ¬ (L + i - u < L) by omega]
      have hz2 : ∑ u ∈ Finset.Ico L (L + i + 1), (if u < L then P.coeff (a * L + u) else 0) *
          (if L + i - u < L then Q.coeff ((c - 1 - a) * L + (L + i - u)) else 0) = 0 :=
        Finset.sum_eq_zero fun u hu => by simp only [Finset.mem_Ico] at hu; simp [show ¬ (u < L) by omega]
      rw [hz1, hz2, zero_add, add_zero]
      refine Finset.sum_congr rfl fun u hu => ?_
      simp only [Finset.mem_Ico] at hu
      simp [show u < L by omega, show L + i - u < L by omega]

def Band4Sound (b4 : S2Band4Out) : Prop :=
  (∀ c < winLen4, fk4 T784G4.Stage1.splitMap 6 (winOff6 + c) ≤ lane 36 c b4.w6 * 2 ^ pShift6) ∧
  (∀ c < winLen4, lane 32 c b4.w7 * 2 ^ pShift7 ≤ fk4 T784G4.Stage1.splitMap 7 (winOff7 + c) ∧
    fk4 T784G4.Stage1.splitMap 7 (winOff7 + c) < (lane 32 c b4.w7 + 1) * 2 ^ pShift7) ∧
  (∀ c < winLen8, fk4 T784G4.Stage1.splitMap 8 c ≤ lane 32 c b4.w8 * 2 ^ pShift8) ∧
  ((b4.base4 : ℝ) ≤ (cK 7 : ℝ) * mainOddK T784G4.Stage1.splitMap 7 jMin
    - (cK 6 : ℝ) * mainEvenK T784G4.Stage1.splitMap 6 jMin
    - (cK 8 : ℝ) * mainEvenK T784G4.Stage1.splitMap 8 jMin)

def Band2Sound (b2 : S2Band2Out) : Prop :=
  (∀ c < winLen2, fk2 T784G4.Stage1.splitMap 4 (winOff4 + c) ≤ lane 36 c b2.w4 * 2 ^ pShift4) ∧
  (∀ c < winLen2, lane 36 c b2.w5 * 2 ^ pShift5 ≤ fk2 T784G4.Stage1.splitMap 5 (winOff5 + c) ∧
    fk2 T784G4.Stage1.splitMap 5 (winOff5 + c) < (lane 36 c b2.w5 + 1) * 2 ^ pShift5) ∧
  ((b2.base2 : ℝ) ≤ (cK 5 : ℝ) * mainOddK T784G4.Stage1.splitMap 5 jMin
    - (cK 4 : ℝ) * mainEvenK T784G4.Stage1.splitMap 4 jMin)

def Band1Sound (b1 : S2Band1Out) : Prop :=
  (∀ c < winLen1, fk1 T784G4.Stage1.splitMap 2 (winOff2 + c) ≤ lane 32 c b1.w2 * 2 ^ pShift2) ∧
  (∀ c < winLen1, lane 36 c b1.w3 * 2 ^ pShift3 ≤ fk1 T784G4.Stage1.splitMap 3 (winOff3 + c) ∧
    fk1 T784G4.Stage1.splitMap 3 (winOff3 + c) < (lane 36 c b1.w3 + 1) * 2 ^ pShift3) ∧
  ((b1.base1 : ℝ) ≤ (cK 1 : ℝ) * mainK1 T784G4.Stage1.splitMap
    + (cK 3 : ℝ) * mainOddK T784G4.Stage1.splitMap 3 jMin
    - (cK 2 : ℝ) * mainEvenK T784G4.Stage1.splitMap 2 jMin)

end BandSoundC
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFast
open T784G4.Const
open T784G4.Stage2.FusionBridge
structure S2FastCtx where
  ctx : S2FusionCtx
  maskAll : ℕ
  repSlack84 : ℕ
  repSlack160 : ℕ
  addP8 : ℕ
  maskHiP8 : ℕ
  addP12 : ℕ
  maskHiP12 : ℕ
  addP13 : ℕ
  maskHiP13 : ℕ
  addP14 : ℕ
  maskHiP14 : ℕ
  addP16 : ℕ
  maskHiP16 : ℕ
  addP17 : ℕ
  maskHiP17 : ℕ
  maskHiP36 : ℕ
  addP38 : ℕ
  maskHiP38 : ℕ

def mkS2FastCtx : S2FastCtx :=
  { ctx := mkS2FusionCtx
    maskAll := onesMask 6291456
    repSlack84 := rep2T 96 16 84
    repSlack160 := rep2T 96 16 160
    addP8 := rep2T 96 16 (onesMask 8)
    maskHiP8 := rep2T 96 16 (onesMask (Nat.sub 96 8))
    addP12 := rep2T 96 16 (onesMask 12)
    maskHiP12 := rep2T 96 16 (onesMask (Nat.sub 96 12))
    addP13 := rep2T 96 16 (onesMask 13)
    maskHiP13 := rep2T 96 16 (onesMask (Nat.sub 96 13))
    addP14 := rep2T 96 16 (onesMask 14)
    maskHiP14 := rep2T 96 16 (onesMask (Nat.sub 96 14))
    addP16 := rep2T 96 16 (onesMask 16)
    maskHiP16 := rep2T 96 16 (onesMask (Nat.sub 96 16))
    addP17 := rep2T 96 16 (onesMask 17)
    maskHiP17 := rep2T 96 16 (onesMask (Nat.sub 96 17))
    maskHiP36 := rep2T 96 16 (onesMask (Nat.sub 96 36))
    addP38 := rep2T 96 16 (onesMask 38)
    maskHiP38 := rep2T 96 16 (onesMask (Nat.sub 96 38)) }

def sliceWin (w startIdx count win : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight win (Nat.mul w startIdx)) (onesMask (Nat.mul w count))

def posToC (s idxBase pos : ℕ) : ℕ :=
  if Nat.ble pos idxBase then 0
  else
    let rel := Nat.sub pos idxBase
    if Nat.beq s 1 then rel else if Nat.beq s 2 then Nat.shiftRight rel 1 else Nat.shiftRight rel 2

def sliceWinPos (s w idxBase posMin posMax win : ℕ) : ℕ :=
  if Nat.blt posMax idxBase then 0
  else
    let cMin := posToC s idxBase posMin
    let cMax := posToC s idxBase posMax
    sliceWin w cMin (Nat.add (Nat.sub cMax cMin) 1) win

def readFineWin (s w idxBase startIdx subWin pos : ℕ) : ℕ :=
  if Nat.beq (Nat.land pos (Nat.sub s 1)) 0 then
    if Nat.blt pos idxBase then 0
    else
      let rel := Nat.sub pos idxBase
      let c := if Nat.beq s 1 then rel else if Nat.beq s 2 then Nat.shiftRight rel 1 else Nat.shiftRight rel 2
      getLaneW w (Nat.sub c startIdx) subWin
  else 0

end FusionFast
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section FusionFastEq
open T784G4.Const
open T784G4.Stage2.FusionBridge
theorem nadd_eq (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nsub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
end FusionFastEq
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
structure S2CertMask where
  bits : ℕ
  maskM : ℕ
  m2 : ℕ
  d2 : ℕ
  lsbM : ℕ
  topM : ℕ
  m4 : ℕ
  d4 : ℕ

def mkCertMask (w rows : ℕ) : S2CertMask :=
  let lanes := Nat.mul rows R
  let L2 := Nat.shiftRight lanes 1
  let L4 := Nat.shiftRight lanes 2
  let bits := Nat.mul w lanes
  let maskM := onesMask bits
  let w2 := Nat.shiftLeft w 1
  let m2 := repBin w2 L2 (onesMask w)
  let d2 := onesMask w2
  let lsbM := repBin w lanes 1
  let topM := Nat.shiftLeft lsbM (Nat.sub w 1)
  let w4 := Nat.shiftLeft w 2
  let m4 := repBin w4 L4 (Nat.sub (Nat.shiftLeft 1 w) 1)
  let d4 := Nat.sub (Nat.shiftLeft 1 w4) 1
  { bits := bits, maskM := maskM, m2 := m2, d2 := d2,
    lsbM := lsbM, topM := topM, m4 := m4, d4 := d4 }

def dsumChunk2 (w m2 d2 X : ℕ) : ℕ :=
  let e := Nat.land X m2
  let o := Nat.sub X e
  let s0 := Nat.mod e d2
  let r1 := Nat.mod o d2
  let maskW := onesMask w
  let s1 := Nat.lor (Nat.shiftRight r1 w) (Nat.shiftLeft (Nat.land r1 maskW) w)
  Nat.add s0 s1

def mkPairD (w : ℕ) (cm : S2CertMask) (A : ℕ) : ℕ × ℕ :=
  let X := Nat.land A cm.maskM
  (X, dsumChunk2 w cm.m2 cm.d2 X)

def pqWordWH (w : ℕ) (cm : S2CertMask) (X : ℕ) : ℕ × ℕ :=
  pqChunk4 w cm.m4 cm.d4 X

def certPairFull (w : ℕ) (cm : S2CertMask) (isSqr : Bool) (X dX Y dY : ℕ) :
    Bool × ℕ × ℕ × ℕ × ℕ :=
  let p := if isSqr then Nat.pow X 2 else Nat.mul X Y
  let lo := Nat.land p cm.maskM
  let hi := Nat.shiftRight p cm.bits
  let dlo := dsumChunk2 w cm.m2 cm.d2 lo
  let dhi := dsumChunk2 w cm.m2 cm.d2 hi
  (Nat.beq (Nat.add dlo dhi) (Nat.mul dX dY), lo, dlo, hi, dhi)

def certAddClean3 (cm : S2CertMask) (A B : ℕ) : Bool × ℕ :=
  let S := Nat.add A B
  let hi0 := Nat.beq (Nat.shiftRight S cm.bits) 0
  let okC := Nat.beq (Nat.land (Nat.xor S (Nat.xor A B)) cm.lsbM) 0
  (hi0 && okC, S)

def h1_half12Fast (mask12 chunk hiHalf : ℕ) : ℕ :=
  if Nat.beq hiHalf 0 then Nat.land chunk mask12 else Nat.shiftRight chunk (Nat.mul 12 L1h)

def sliceOne12Fast (maskBlk chunk startInChunk nBins : ℕ) : ℕ :=
  let m := if Nat.beq nBins 1048576 then maskBlk else onesMask (Nat.mul 12 nBins)
  Nat.land (Nat.shiftRight chunk (Nat.mul 12 startInChunk)) m

def sliceFine12Param (maskBlk c0 c1 c2 startBin nBins : ℕ) : ℕ :=
  let L1x2 := Nat.add L1 L1
  let L1x3 := Nat.add L1x2 L1
  if Nat.blt startBin L1 then
    let endBin := Nat.add startBin nBins
    if Nat.ble endBin L1 then
      sliceOne12Fast maskBlk c0 startBin nBins
    else
      let loN := Nat.sub L1 startBin
      let hiN := Nat.sub nBins loN
      Nat.lor (sliceOne12Fast maskBlk c0 startBin loN)
        (Nat.shiftLeft (sliceOne12Fast maskBlk c1 0 hiN) (Nat.mul 12 loN))
  else if Nat.blt startBin L1x2 then
    let off1 := Nat.sub startBin L1
    let end1 := Nat.add off1 nBins
    if Nat.ble end1 L1 then
      sliceOne12Fast maskBlk c1 off1 nBins
    else
      let loN := Nat.sub L1 off1
      let hiN := Nat.sub nBins loN
      Nat.lor (sliceOne12Fast maskBlk c1 off1 loN)
        (Nat.shiftLeft (sliceOne12Fast maskBlk c2 0 hiN) (Nat.mul 12 loN))
  else if Nat.blt startBin L1x3 then
    sliceOne12Fast maskBlk c2 (Nat.sub startBin L1x2) nBins
  else
    0

def concatTree (blkBits : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, _, 0 => 0
  | _ + 1, start, 1 => f start
  | fuel + 1, start, n =>
    let mid := Nat.shiftRight n 1
    let lo := concatTree blkBits f fuel start mid
    let hi := concatTree blkBits f fuel (Nat.add start mid) (Nat.sub n mid)
    Nat.lor lo (Nat.shiftLeft hi (Nat.mul mid blkBits))

end BandFastA
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def mkLorMasks (S w : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | d + 1, logG =>
    let h := Nat.shiftLeft 1 d
    let k := Nat.mul w h
    let sh := Nat.mul (Nat.sub S w) h
    let mask := HatBase.rep2T (Nat.mul S h) (Nat.add logG 1) (onesMask k)
    (sh, mask) :: mkLorMasks S w d (Nat.add logG 1)

def expandLor : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | (sh, m) :: ms, x =>
    expandLor ms (Nat.land (Nat.lor x (Nat.shiftLeft x sh)) m)

end BandFastA2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA3
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def hat2Direct24 (mask12 prevLast X12 : ℕ) : ℕ :=
  let prev := Nat.land (Nat.add (Nat.shiftLeft X12 12) prevLast) mask12
  let even := Nat.land X12 mask12
  let odd := Nat.land (Nat.shiftRight X12 12) mask12
  Nat.add (Nat.add prev (Nat.shiftLeft even 1)) odd

end BandFastA3
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA4
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def expand12to36_L1hFast (ms36 : List (ℕ × ℕ)) (maskBlk mask36 x12 : ℕ) : ℕ :=
  let raw36 := concatTree 37748736
    (fun idx => expandLor ms36 (Nat.land (Nat.shiftRight x12 (Nat.mul idx 12582912)) maskBlk))
    5 0 13
  Nat.land raw36 mask36

def h1_36_fast (ms36 : List (ℕ × ℕ)) (maskBlk mask36 mask12 chunk hiHalf : ℕ) : ℕ :=
  expand12to36_L1hFast ms36 maskBlk mask36 (h1_half12Fast mask12 chunk hiHalf)

def c2h1_sub48 (m12 : ℕ) (ms48 : List (ℕ × ℕ)) (maskBlk c0 c1 c2 startFine idx : ℕ) : ℕ :=
  let finePos := Nat.add startFine (Nat.mul idx 1048576)
  let prevOdd := if Nat.beq finePos 0 then 0 else sliceFine12Param maskBlk c0 c1 c2 (Nat.sub finePos 1) 1
  let raw12 := sliceFine12Param maskBlk c0 c1 c2 finePos 1048576
  let y24 := hat2Direct24 m12 prevOdd raw12
  expandLor ms48 y24

def c2h1_chunk48Fast (m12 : ℕ) (ms48 : List (ℕ × ℕ))
    (maskBlk mask48 c0 c1 c2 cIdx : ℕ) : ℕ :=
  let startFine := Nat.mul (Nat.mul 2 L2h) cIdx
  let raw := concatTree 25165824 (c2h1_sub48 m12 ms48 maskBlk c0 c1 c2 startFine) 6 0 20
  Nat.land raw mask48

def c2h1_0_comp : ℕ :=
  let m12 := HatBase.rep2T 24 19 (onesMask 12)
  let ms48 := mkLorMasks 48 24 19 0
  let maskBlk := onesMask (Nat.mul 12 1048576)
  let mask48 := onesMask (Nat.mul 48 L2h)
  c2h1_chunk48Fast m12 ms48 maskBlk mask48
    T784G4.Stage1.baseData.h1_0 T784G4.Stage1.baseData.h1_1 T784G4.Stage1.baseData.h1_2 0

def h1_36_0_comp : ℕ :=
  h1_36_fast (mkLorMasks 36 12 20 0) (onesMask (Nat.mul 12 1048576))
    (onesMask (Nat.mul 36 L1h)) (onesMask (Nat.mul 12 L1h)) T784G4.Stage1.baseData.h1_0 0

def h1_36_1_comp : ℕ :=
  h1_36_fast (mkLorMasks 36 12 20 0) (onesMask (Nat.mul 12 1048576))
    (onesMask (Nat.mul 36 L1h)) (onesMask (Nat.mul 12 L1h)) T784G4.Stage1.baseData.h1_0 1

def h1_36_2_comp : ℕ :=
  h1_36_fast (mkLorMasks 36 12 20 0) (onesMask (Nat.mul 12 1048576))
    (onesMask (Nat.mul 36 L1h)) (onesMask (Nat.mul 12 L1h)) T784G4.Stage1.baseData.h1_1 0

def h1_36_3_comp : ℕ :=
  h1_36_fast (mkLorMasks 36 12 20 0) (onesMask (Nat.mul 12 1048576))
    (onesMask (Nat.mul 36 L1h)) (onesMask (Nat.mul 12 L1h)) T784G4.Stage1.baseData.h1_1 1

end BandFastA4
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA5
open Finset T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
theorem land_onesMask_of_lt (x n : ℕ) (hx : x < 2 ^ n) :
    Nat.land x (onesMask n) = x := by
  change x &&& onesMask n = x
  rw [onesMask_eq, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt hx

end BandFastA5
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastB
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
structure S2B4C24H where
  base : S2B4C24
  c20d : ℕ × ℕ
  c21d : ℕ × ℕ
  c40d : ℕ × ℕ
  c41d : ℕ × ℕ

end BandFastB
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastB2
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
structure S2B2In where
  d0 : ℕ × ℕ
  d1 : ℕ × ℕ
  d2 : ℕ × ℕ
  d0_s : ℕ × ℕ
  d1_s : ℕ × ℕ
  d2_s : ℕ × ℕ
  d3_s : ℕ × ℕ

structure S2B2C4D where
  base : S2B2C4
  d0 : ℕ × ℕ
  d1 : ℕ × ℕ
  d2 : ℕ × ℕ
end BandFastB2
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastC
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
structure S2B1M2AD where
  ok : Bool
  m00 : ℕ × ℕ × ℕ × ℕ
  m01 : ℕ × ℕ × ℕ × ℕ
  m02 : ℕ × ℕ × ℕ × ℕ
  m03 : ℕ × ℕ × ℕ × ℕ
  m04 : ℕ × ℕ × ℕ × ℕ
  m05 : ℕ × ℕ × ℕ × ℕ
  m11 : ℕ × ℕ × ℕ × ℕ
  m12 : ℕ × ℕ × ℕ × ℕ

structure S2B1H2DOut where
  base : S2B1H2
  k0 : ℕ × ℕ
  k1 : ℕ × ℕ
  k2 : ℕ × ℕ
  k3 : ℕ × ℕ
  k4 : ℕ × ℕ
  k5 : ℕ × ℕ

end BandFastC
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastD
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
structure S2B1P2Core where
  p0 : ℕ × ℕ
  p1 : ℕ × ℕ
  p2 : ℕ × ℕ
  p3 : ℕ × ℕ

end BandFastD
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section ExecMat
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
def gatedVal {α : Type} {P : Prop} (_ : P) (x : α) : α := x

theorem gatedVal_eq {α : Type} {P : Prop} (h : P) (x : α) :
    gatedVal h x = x := rfl

set_option maxHeartbeats 0 in
def c2h1_0_pack : { x : ℕ // x = gatedVal True.intro c2h1_0_comp } :=
  by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; reduce
    try exact rfl

set_option maxHeartbeats 0 in
def h1_36_0_pack : { x : ℕ // x = gatedVal True.intro h1_36_0_comp } :=
  by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; reduce
    try exact rfl

set_option maxHeartbeats 0 in
def h1_36_1_pack : { x : ℕ // x = gatedVal True.intro h1_36_1_comp } :=
  by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; reduce
    try exact rfl

set_option maxHeartbeats 0 in
def h1_36_2_pack : { x : ℕ // x = gatedVal True.intro h1_36_2_comp } :=
  by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; reduce
    try exact rfl

set_option maxHeartbeats 0 in
def h1_36_3_pack : { x : ℕ // x = gatedVal True.intro h1_36_3_comp } :=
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
def BlkListSpec (b1 : S2Band1Out) (b2 : S2Band2Out) (b4 : S2Band4Out)
    (off len : ℕ) (xs : List ℕ) : Prop :=
  xs.length = len ∧
  (∀ j < len, xs.getD j 0 = (buildDeltaBlkReal mkS2FusionCtx b1 b2 b4 (off + j)).2) ∧
  (∀ j < len, (buildDeltaBlkReal mkS2FusionCtx b1 b2 b4 (off + j)).1 = true)

theorem blkListSpec_six (f : ℕ → Bool × ℕ) (off : ℕ)
    (p0 p1 p2 p3 p4 p5 : Bool × ℕ)
    (hok0 : p0.1 = true) (hok1 : p1.1 = true) (hok2 : p2.1 = true)
    (hok3 : p3.1 = true) (hok4 : p4.1 = true) (hok5 : p5.1 = true)
    (h0 : p0 = f off) (h1 : p1 = f (off + 1)) (h2 : p2 = f (off + 2))
    (h3 : p3 = f (off + 3)) (h4 : p4 = f (off + 4)) (h5 : p5 = f (off + 5)) :
    ([p0.2, p1.2, p2.2, p3.2, p4.2, p5.2]).length = 6 ∧
    (∀ j < 6, ([p0.2, p1.2, p2.2, p3.2, p4.2, p5.2]).getD j 0 = (f (off + j)).2) ∧
    (∀ j < 6, (f (off + j)).1 = true) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro j hj
    interval_cases j
    · rw [Nat.add_zero, ← h0]; rfl
    · rw [← h1]; rfl
    · rw [← h2]; rfl
    · rw [← h3]; rfl
    · rw [← h4]; rfl
    · rw [← h5]; rfl
  · intro j hj
    interval_cases j
    · rw [Nat.add_zero, ← h0]; exact hok0
    · rw [← h1]; exact hok1
    · rw [← h2]; exact hok2
    · rw [← h3]; exact hok3
    · rw [← h4]; exact hok4
    · rw [← h5]; exact hok5

end WaveExec
end T784G4.Stage2

end
