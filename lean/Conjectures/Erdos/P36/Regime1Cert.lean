import Conjectures.Erdos.P36.Regime1Data
import Conjectures.Erdos.P36.Regime1ClenshawData

/-
Adapted from github.com/hhmm-umr/erdos-36-lower-bound
(commit f6e6945ff01d8a3170f05c0c16c5d9737f861df8).
Copyright 2026 The Erdos36LowerBound Authors.
Licensed under the Apache License, Version 2.0; you may not use this file
except in compliance with the License. You may obtain a copy of the License at
http://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software distributed
under the License is distributed on an AS IS BASIS, WITHOUT WARRANTIES OR
CONDITIONS OF ANY KIND, either express or implied.
-/

/-!
# Pure-Kernel Integer Certificate Verification for Regime I

All Regime I numerical inequalities (autocorrelation, 60-bit scalar constants,
4-chunk Chebyshev moments, 8-checkpoint bivariate Clenshaw recurrence,
exact `41 × 40` and `40 × 40` integer matrix products, and strict diagonal dominance
at 121-bit fixed-point scale) are verified purely by the kernel `decide` tactic
purely within the kernel under default resource limits.
-/


namespace Erdos36.Regime1Cert

open Erdos36.Regime1Data

/-! ### Basic Pure-Integer List & Matrix Operations -/

def dotList : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotList xs ys

def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

def sumSqList : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSqList xs

def frobSqMat (M : List (List Int)) : Int :=
  sumList (M.map sumSqList)

def addList : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addList xs ys

def subList : List Int → List Int → List Int
  | [], ys => ys.map (- ·)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: subList xs ys

def scaleList (k : Int) (xs : List Int) : List Int := xs.map (k * ·)

def shift2Row : List Int → List Int
  | [] => []
  | [a] => [0, 2 * a]
  | a :: b :: rest =>
    b :: (2 * a + rest.headD 0) :: addList (b :: rest) (rest.drop 1)

def addMat : List (List Int) → List (List Int) → List (List Int)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => addList x y :: addMat xs ys

def subMat : List (List Int) → List (List Int) → List (List Int)
  | [], ys => ys.map (fun r => r.map (- ·))
  | xs, [] => xs
  | x :: xs, y :: ys => subList x y :: subMat xs ys

def scaleMat (k : Int) (M : List (List Int)) : List (List Int) :=
  M.map (scaleList k)

def shift2Rows : List (List Int) → List (List Int)
  | [] => []
  | [r0] => [[], scaleList 2 r0]
  | r0 :: r1 :: rest =>
    r1 :: addList (scaleList 2 r0) (rest.headD []) :: addMat (r1 :: rest) (rest.drop 1)

def mulXY2Mat (M : List (List Int)) : List (List Int) :=
  subMat (shift2Rows M) (M.map shift2Row)

def addE00 (c : Int) : List (List Int) → List (List Int)
  | [] => [[c]]
  | [] :: rest => [c] :: rest
  | (x :: xs) :: rest => ((x + c) :: xs) :: rest

def triStep (c : Int) (M1 M2 : List (List Int)) : List (List Int) :=
  addE00 c (subMat (mulXY2Mat M1) (scaleMat 4 M2))

def finalStep (B1 B2 : List (List Int)) : List (List Int) :=
  addE00 (aInt.getD 0 0 * (2 ^ 81 : Int)) (subMat (mulXY2Mat B1) (scaleMat 8 B2))

def getMat (M : List (List Int)) (j l : Nat) : Int :=
  (M.getD j []).getD l 0

def clenshawAdvance (r : Nat) : Nat → List (List Int) × List (List Int) → List (List Int) × List (List Int)
  | 0, st => st
  | n + 1, (M1, M2) =>
    let k := 80 - r
    let cScaled := if k % 2 == 0 then aInt.getD (k / 2) 0 * (2 ^ r : Int) else 0
    clenshawAdvance (r + 1) n (triStep cScaled M1 M2, M1)

def clenshawState : Nat → List (List Int) × List (List Int)
  | 0 => ([], [])
  | r + 1 =>
    let (M1, M2) := clenshawState r
    let k := 80 - r
    let cScaled := if k % 2 == 0 then aInt.getD (k / 2) 0 * (2 ^ r : Int) else 0
    (triStep cScaled M1 M2, M1)

/-! ### 1. Dimensions, Partition Order, and Autocorrelation Checks -/

def checkDims : Bool :=
  qInt.length == 41 && aInt.length == 41 && edgesNum.length == 80 && invPNum.length == 79 &&
  zwHiTerms.length == 41 && zwLoTerms.length == 41 && iwLoTerms.length == 41 &&
  intPHiTerms.length == 79 &&
  momChunk0.length == 81 && momChunk1.length == 81 && momChunk2.length == 81 &&
  momChunk3.length == 81 && momApprox.length == 81 &&
  geTildeRows.length == 41 && geTildeRows.all (fun r => r.length == 41) &&
  goTildeRows.length == 40 && goTildeRows.all (fun r => r.length == 40) &&
  deApprox.length == 40 && deApprox.all (fun r => r.length == 40) &&
  doApprox.length == 40 && doApprox.all (fun r => r.length == 40) &&
  beCols.length == 40 && beCols.all (fun c => c.length == 41) &&
  boCols.length == 40 && boCols.all (fun c => c.length == 40) &&
  reCols.length == 40 && reCols.all (fun c => c.length == 40) &&
  roCols.length == 40 && roCols.all (fun c => c.length == 40) &&
  qeCols.length == 40 && qeCols.all (fun c => c.length == 41) &&
  qoCols.length == 40 && qoCols.all (fun c => c.length == 40)

theorem h_dims : checkDims = true := by decide

def checkEdges : Bool :=
  edgesNum.getD 0 999 == 0 && edgesNum.getD 79 0 == 256 &&
  (List.range 79).all (fun b => edgesNum.getD b 0 < edgesNum.getD (b + 1) 0) &&
  invPNum.all (fun n => 0 < n)

theorem h_edges : checkEdges = true := by decide

def autocorrInt (d : Nat) : Int :=
  if d == 0 then sumSqList qInt
  else 2 * sumList ((List.range (41 - d)).map (fun m => qInt.getD m 0 * qInt.getD (m + d) 0))

def checkAutocorr : Bool :=
  (List.range 41).all (fun d => aInt.getD d 0 == autocorrInt d)

theorem h_autocorr : checkAutocorr = true := by decide

/-! ### 2. 60-Bit Scalar Constants & Final Regime I Bound -/

def S60 : Int := 2 ^ 60
def qDenSq : Int := qDen * qDen

/-- Check `zwLoTerms[d] / 2^60 ≤ 4 * aInt[d] / (qDen^2 * (1 - 4*d^2)) ≤ zwHiTerms[d] / 2^60`. -/
def checkZwTerm (d : Nat) : Bool :=
  let a := aInt.getD d 0
  let lo := zwLoTerms.getD d 0
  let hi := zwHiTerms.getD d 0
  if d == 0 then
    lo * qDenSq ≤ 4 * a * S60 && 4 * a * S60 ≤ hi * qDenSq
  else
    let den : Int := qDenSq * (4 * (d : Int) * (d : Int) - 1) -- positive
    -- 4*a / (-den) = (-4*a) / den
    lo * den ≤ (-4 * a) * S60 && (-4 * a) * S60 ≤ hi * den

/-- Check `iwLoTerms[d] / 2^60 ≤ (aInt[d] / qDen^2) * chebJ d`. -/
def checkIwTerm (d : Nat) : Bool :=
  let a := aInt.getD d 0
  let lo := iwLoTerms.getD d 0
  if d == 0 then
    lo * qDenSq ≤ a * S60
  else if d == 1 then
    lo * (3 * qDenSq) ≤ (-2 * a) * S60
  else
    let dI : Int := d
    -- chebJ d = -2 / (4d^2 - 1) + (if d % 2 == 0 then 1 / (d^2 - 1) else 0)
    let p1 : Int := 4 * dI * dI - 1
    let p2 : Int := dI * dI - 1
    let numJ : Int := if d % 2 == 0 then -2 * p2 + p1 else -2 * p2
    let denJ : Int := qDenSq * p1 * p2 -- positive
    lo * denJ ≤ (a * numJ) * S60

/-- Check `2 * ((edges[b+1] - edges[b]) / 256) * (1000 / invPNum[b]) ≤ intPHiTerms[b] / 2^60`. -/
def checkIntPTerm (b : Nat) : Bool :=
  let dx : Int := (edgesNum.getD (b + 1) 0 : Int) - (edgesNum.getD b 0 : Int)
  let nb : Int := invPNum.getD b 1
  let hi := intPHiTerms.getD b 0
  2 * dx * invPDen * S60 ≤ hi * (256 * nb)

theorem sumList_append (xs ys : List Int) : sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil => simp [sumList]
  | cons x xs ih => simp [sumList, ih, Int.add_assoc]

theorem frobSqMat_append (M1 M2 : List (List Int)) :
    frobSqMat (M1 ++ M2) = frobSqMat M1 + frobSqMat M2 := by
  simp [frobSqMat, List.map_append, sumList_append]

theorem h_zw_terms : (List.range 41).all checkZwTerm = true := by decide
theorem h_iw_terms : (List.range 41).all checkIwTerm = true := by decide
theorem h_intP_terms_0 : (List.range 40).all checkIntPTerm = true := by decide
theorem h_intP_terms_1 : (List.range 39).all (fun t => checkIntPTerm (40 + t)) = true := by decide

theorem h_sum_zwHi : sumList zwHiTerms = 1152926418554212858 := by decide
theorem h_sum_zwLo : sumList zwLoTerms = 1152926418554212817 := by decide
theorem h_sum_iwLo : sumList iwLoTerms = 444578737467002181 := by decide
theorem h_sum_intPHi_0 : sumList (intPHiTerms.take 40) = 397109878799284 := by decide
theorem h_sum_intPHi_1 : sumList (intPHiTerms.drop 40) = 5390681143858193 := by decide

theorem h_sum_intPHi : sumList intPHiTerms = 5787791022657477 := by
  rw [← List.take_append_drop 40 intPHiTerms, sumList_append, h_sum_intPHi_0, h_sum_intPHi_1]
  decide

theorem h_scalar_ineq :
    0 < sumList zwLoTerms ∧
    38058 * sumList zwHiTerms * gammaDen * (mu1Den * mu1Den) ≤
      100000 * ((sumList iwLoTerms - sumList intPHiTerms) * gammaDen * (mu1Den * mu1Den) -
        4 * gammaNum * (mu1Num * mu1Num) * S60) := by
  rw [h_sum_zwLo, h_sum_zwHi, h_sum_iwLo, h_sum_intPHi]
  decide

/-! ### 3. 4-Chunk Exact Integer Chebyshev Moments (52-bit Approximation) -/

def S56 : Int := 2 ^ 56
def S52 : Int := 2 ^ 52

/-- Build the edge-weight list `(e_k, n_{k-1} - n_k)` for interior edges `k ∈ [lo+1 .. hi]`. -/
def edgeChunkPairs (lo hi : Nat) : List (Int × Int) :=
  (List.range (hi - lo)).map fun t =>
    let k := lo + t + 1
    ((edgesNum.getD k 0 : Int), (invPNum.getD (k - 1) 0 : Int) - (invPNum.getD k 0 : Int))

/-- One-pass sweep checking all `r = 1..80` for an edge chunk against `approx` (scaled by `2^56`). -/
def checkChunkLoop (approx : List Int) :
    Nat → Nat → Int → List (Int × Int × Int × Int) → Bool
  | 0, _, _, _ => true
  | rem + 1, r, pow256, st =>
    let st2r := st.map fun (e, w, sp, sc) => (e, w, sc, 2 * e * sc - 65536 * sp)
    let st2rp1 := st2r.map fun (e, w, sp, sc) => (e, w, sc, 2 * e * sc - 65536 * sp)
    let powNext := pow256 * 65536
    let rI : Int := r
    let numR := sumList ((st.zip st2rp1).map fun ((_, w, _, s2rm1), (_, _, _, s2rp1)) =>
      w * ((2 * rI - 1) * s2rp1 - (2 * rI + 1) * 65536 * s2rm1))
    let denR : Int := 1000 * (2 * rI + 1) * (2 * rI - 1) * powNext
    let appR := approx.getD r 0
    let ok := Int.natAbs (S56 * numR - denR * appR) ≤ Int.natAbs denR
    ok && checkChunkLoop approx rem (r + 1) powNext st2rp1

def checkMomChunk (lo hi : Nat) (approx : List Int) : Bool :=
  let pairs := edgeChunkPairs lo hi
  let num0 := 2 * sumList (pairs.map fun (e, w) => w * e)
  let den0 : Int := 256000
  let ok0 := Int.natAbs (S56 * num0 - den0 * approx.getD 0 0) ≤ Int.natAbs den0
  let st0 := pairs.map fun (e, w) => (e, w, (1 : Int), e)
  ok0 && checkChunkLoop approx 80 1 256 st0

theorem h_mom_chunk0 : checkMomChunk 0 20 momChunk0 = true := by decide
theorem h_mom_chunk1 : checkMomChunk 20 40 momChunk1 = true := by decide
theorem h_mom_chunk2 : checkMomChunk 40 60 momChunk2 = true := by decide
theorem h_mom_chunk3 : checkMomChunk 60 78 momChunk3 = true := by decide

/-- Combine the 4 chunk bounds (each `≤ 2^-56`, total `≤ 2^-54`) with the `x = 1` endpoint term
and verify `|chunkSum + endTerm - momApprox[r]/2^52| ≤ 3 / 2^54`, giving total error `≤ 2^-52`. -/
def checkMomCombine : Bool :=
  let n78 : Int := invPNum.getD 78 0
  (List.range 81).all fun r =>
    let sChunks := momChunk0.getD r 0 + momChunk1.getD r 0 + momChunk2.getD r 0 + momChunk3.getD r 0
    let app := momApprox.getD r 0
    if r == 0 then
      -- |sChunks / 2^56 + 2*n78/1000 - app/2^52| ≤ 3 / 2^54
      -- Multiply by 1000 * 2^56: |1000 * sChunks + 2*n78 * 2^56 - 1000 * 16 * app| ≤ 3 * 4 * 1000
      Int.natAbs (1000 * sChunks + 2 * n78 * S56 - 16000 * app) ≤ 12000
    else
      let rI : Int := r
      let dEnd : Int := 1000 * (2 * rI + 1) * (2 * rI - 1)
      -- endTerm = -2 * n78 / dEnd
      Int.natAbs (dEnd * sChunks - 2 * n78 * S56 - 16 * dEnd * app) ≤ Int.natAbs (12 * dEnd)

theorem h_mom_combine : checkMomCombine = true := by decide

/-! ### 4. Checkpointed Exact Bivariate Clenshaw Verification -/

def snap15A_c0 : List (List Int) := [
  [Int.ofNat 4589163794040671872, Int.ofNat 0, Int.negSucc 651067236816078731, Int.ofNat 0, Int.negSucc 39603996451487087, Int.ofNat 0, Int.negSucc 48263184265314603, Int.ofNat 0, Int.ofNat 23798340941871936, Int.ofNat 0, Int.negSucc 8834110373257099, Int.ofNat 0, Int.negSucc 1329549385153391, Int.ofNat 0, Int.negSucc 9934670136171],
  [Int.ofNat 0, Int.ofNat 5769712648070590784, Int.ofNat 0, Int.negSucc 776457786965019119, Int.ofNat 0, Int.negSucc 104724665770873167, Int.ofNat 0, Int.ofNat 54760380554305568, Int.ofNat 0, Int.negSucc 10076667155471263, Int.ofNat 0, Int.ofNat 10490036430094576, Int.ofNat 0, Int.ofNat 278170763812816],
  [Int.negSucc 651067236816078731, Int.ofNat 0, Int.ofNat 1970950743885647488, Int.ofNat 0, Int.negSucc 247141273201510663, Int.ofNat 0, Int.negSucc 123107209584825663, Int.ofNat 0, Int.ofNat 55701312847465976, Int.ofNat 0, Int.negSucc 19724891105070783, Int.ofNat 0, Int.negSucc 1808109964783303],
  [Int.ofNat 0, Int.negSucc 776457786965019119, Int.ofNat 0, Int.ofNat 702270224426419648, Int.ofNat 0, Int.negSucc 154338291217547167, Int.ofNat 0, Int.ofNat 3672231287936528, Int.ofNat 0, Int.ofNat 6684711500648016, Int.ofNat 0, Int.ofNat 7232439859133216],
  [Int.negSucc 39603996451487087, Int.ofNat 0, Int.negSucc 247141273201510663, Int.ofNat 0, Int.ofNat 395315113531464448, Int.ofNat 0, Int.negSucc 202112470837567511, Int.ofNat 0, Int.ofNat 54571632767699168, Int.ofNat 0, Int.negSucc 19889209612616343],
  [Int.ofNat 0, Int.negSucc 104724665770873167, Int.ofNat 0, Int.negSucc 154338291217547167, Int.ofNat 0, Int.ofNat 323603776277678400, Int.ofNat 0, Int.negSucc 143004399343644431, Int.ofNat 0, Int.ofNat 39778419225232688],
  [Int.negSucc 48263184265314603, Int.ofNat 0, Int.negSucc 123107209584825663, Int.ofNat 0, Int.negSucc 202112470837567511, Int.ofNat 0, Int.ofNat 186727675513534848, Int.ofNat 0, Int.negSucc 59667628837849031],
  [Int.ofNat 0, Int.ofNat 54760380554305568, Int.ofNat 0, Int.ofNat 3672231287936528, Int.ofNat 0, Int.negSucc 143004399343644431, Int.ofNat 0, Int.ofNat 68191575814684608],
  [Int.ofNat 23798340941871936, Int.ofNat 0, Int.ofNat 55701312847465976, Int.ofNat 0, Int.ofNat 54571632767699168, Int.ofNat 0, Int.negSucc 59667628837849031],
  [Int.ofNat 0, Int.negSucc 10076667155471263, Int.ofNat 0, Int.ofNat 6684711500648016, Int.ofNat 0, Int.ofNat 39778419225232688],
  [Int.negSucc 8834110373257099, Int.ofNat 0, Int.negSucc 19724891105070783, Int.ofNat 0, Int.negSucc 19889209612616343],
  [Int.ofNat 0, Int.ofNat 10490036430094576, Int.ofNat 0, Int.ofNat 7232439859133216],
  [Int.negSucc 1329549385153391, Int.ofNat 0, Int.negSucc 1808109964783303],
  [Int.ofNat 0, Int.ofNat 278170763812816],
  [Int.negSucc 9934670136171]
]
def snap15A : List (List Int) := snap15A_c0

def snap15B_c0 : List (List Int) := [
  [Int.ofNat 0, Int.ofNat 1227975954849798272, Int.ofNat 0, Int.ofNat 9097497838729068, Int.ofNat 0, Int.ofNat 2675804324002044, Int.ofNat 0, Int.negSucc 8733917816368991, Int.ofNat 0, Int.ofNat 3869203143542048, Int.ofNat 0, Int.ofNat 1101051972021436, Int.ofNat 0, Int.ofNat 9934670136172],
  [Int.negSucc 1227975954849798271, Int.ofNat 0, Int.ofNat 865799731320761952, Int.ofNat 0, Int.ofNat 32992096938975048, Int.ofNat 0, Int.negSucc 59757641404695311, Int.ofNat 0, Int.ofNat 15660448573361472, Int.ofNat 0, Int.negSucc 7433550854340911, Int.ofNat 0, Int.negSucc 258301423540471],
  [Int.ofNat 0, Int.negSucc 865799731320761951, Int.ofNat 0, Int.ofNat 295797540471387104, Int.ofNat 0, Int.ofNat 23901556316738160, Int.ofNat 0, Int.negSucc 28241848486746095, Int.ofNat 0, Int.ofNat 10304406223495472, Int.ofNat 0, Int.ofNat 1549808541242832],
  [Int.negSucc 9097497838729067, Int.ofNat 0, Int.negSucc 295797540471387103, Int.ofNat 0, Int.ofNat 168940089016299520, Int.ofNat 0, Int.negSucc 42376506470200559, Int.ofNat 0, Int.ofNat 6023884895801080, Int.ofNat 0, Int.negSucc 5682631317890383],
  [Int.ofNat 0, Int.negSucc 32992096938975047, Int.ofNat 0, Int.negSucc 168940089016299519, Int.ofNat 0, Int.ofNat 150691513608638208, Int.ofNat 0, Int.negSucc 48984873357889655, Int.ofNat 0, Int.ofNat 14206578294725960],
  [Int.negSucc 2675804324002043, Int.ofNat 0, Int.negSucc 23901556316738159, Int.ofNat 0, Int.negSucc 150691513608638207, Int.ofNat 0, Int.ofNat 90741084840818016, Int.ofNat 0, Int.negSucc 25571840930506727],
  [Int.ofNat 0, Int.ofNat 59757641404695312, Int.ofNat 0, Int.ofNat 42376506470200560, Int.ofNat 0, Int.negSucc 90741084840818015, Int.ofNat 0, Int.ofNat 34095787907342304],
  [Int.ofNat 8733917816368992, Int.ofNat 0, Int.ofNat 28241848486746096, Int.ofNat 0, Int.ofNat 48984873357889656, Int.ofNat 0, Int.negSucc 34095787907342303],
  [Int.ofNat 0, Int.negSucc 15660448573361471, Int.ofNat 0, Int.negSucc 6023884895801079, Int.ofNat 0, Int.ofNat 25571840930506728],
  [Int.negSucc 3869203143542047, Int.ofNat 0, Int.negSucc 10304406223495471, Int.ofNat 0, Int.negSucc 14206578294725959],
  [Int.ofNat 0, Int.ofNat 7433550854340912, Int.ofNat 0, Int.ofNat 5682631317890384],
  [Int.negSucc 1101051972021435, Int.ofNat 0, Int.negSucc 1549808541242831],
  [Int.ofNat 0, Int.ofNat 258301423540472],
  [Int.negSucc 9934670136171]
]
def snap15B : List (List Int) := snap15B_c0

theorem h_snap15 : clenshawAdvance 0 15 ([], []) = (snap15A, snap15B) := by decide
theorem h_snap25 : clenshawAdvance 15 10 (snap15A, snap15B) = (snap25A, snap25B) := by decide
theorem h_snap40 : clenshawAdvance 25 15 (snap25A, snap25B) = (snap40A, snap40B) := by decide
theorem h_snap50 : clenshawAdvance 40 10 (snap40A, snap40B) = (snap50A, snap50B) := by decide
theorem h_snap58 : clenshawAdvance 50 8 (snap50A, snap50B) = (snap58A, snap58B) := by decide
theorem h_snap65 : clenshawAdvance 58 7 (snap58A, snap58B) = (snap65A, snap65B) := by decide
theorem h_snap71 : clenshawAdvance 65 6 (snap65A, snap65B) = (snap71A, snap71B) := by decide
theorem h_snap76 : clenshawAdvance 71 5 (snap71A, snap71B) = (snap76A, snap76B) := by decide
theorem h_snap80 : clenshawAdvance 76 4 (snap76A, snap76B) = (snap80A, snap80B) := by decide

def DDen : Int := qDenSq * (2 ^ 81 : Int)

def checkDParityRow (D : List (List Int)) (j : Nat) : Bool :=
  let row := D.getD j []
  (List.range row.length).all fun l =>
    if (j + l) % 2 == 1 then row.getD l 0 == 0 else true

def checkDParityRange (lo hi : Nat) : Bool :=
  let D := finalStep snap80A snap80B
  D.length ≤ 81 && (List.range (hi - lo)).all (fun t => checkDParityRow D (lo + t))

theorem h_D_parity_0 : checkDParityRange 0 41 = true := by decide
theorem h_D_parity_1 : checkDParityRange 41 81 = true := by decide

def checkDeRows (lo hi : Nat) : Bool :=
  let D := finalStep snap80A snap80B
  (List.range (hi - lo)).all fun t =>
    let j := lo + t
    let dRow := D.getD (2 * (j + 1)) []
    let aRow := deApprox.getD j []
    (List.range 40).all fun l =>
      Int.natAbs (S52 * dRow.getD (2 * (l + 1)) 0 - DDen * aRow.getD l 0) ≤ Int.natAbs DDen

def checkDoRows (lo hi : Nat) : Bool :=
  let D := finalStep snap80A snap80B
  (List.range (hi - lo)).all fun t =>
    let j := lo + t
    let dRow := D.getD (2 * j + 1) []
    let aRow := doApprox.getD j []
    (List.range 40).all fun l =>
      Int.natAbs (S52 * dRow.getD (2 * l + 1) 0 - DDen * aRow.getD l 0) ≤ Int.natAbs DDen

theorem h_de_rows0 : checkDeRows 0 10 = true := by decide
theorem h_de_rows1 : checkDeRows 10 20 = true := by decide
theorem h_de_rows2 : checkDeRows 20 30 = true := by decide
theorem h_de_rows3 : checkDeRows 30 40 = true := by decide

theorem h_do_rows0 : checkDoRows 0 10 = true := by decide
theorem h_do_rows1 : checkDoRows 10 20 = true := by decide
theorem h_do_rows2 : checkDoRows 20 30 = true := by decide
theorem h_do_rows3 : checkDoRows 30 40 = true := by decide

def checkMatSymm (n : Nat) (M : List (List Int)) : Bool :=
  (List.range n).all fun i =>
    let ri := M.getD i []
    (List.range n).all fun j => ri.getD j 0 == (M.getD j []).getD i 0

theorem h_de_symm : checkMatSymm 40 deApprox = true := by decide
theorem h_do_symm : checkMatSymm 40 doApprox = true := by decide

/-! ### 5. Gram Table Verification & Precomputed Matrix Products `Q = G̃ B` -/

def checkGeTilde : Bool :=
  (List.range 41).all fun j =>
    let row := geTildeRows.getD j []
    (List.range 41).all fun l =>
      row.getD l 0 == momApprox.getD (j + l) 0 + momApprox.getD (Int.natAbs ((j : Int) - l)) 0

def checkGoTilde : Bool :=
  (List.range 40).all fun j =>
    let row := goTildeRows.getD j []
    (List.range 40).all fun l =>
      row.getD l 0 == momApprox.getD (j + l + 1) 0 + momApprox.getD (Int.natAbs ((j : Int) - l)) 0

theorem h_ge_tilde : checkGeTilde = true := by decide
theorem h_go_tilde : checkGoTilde = true := by decide

def checkQeCol (i : Nat) : Bool :=
  let bCol := beCols.getD i []
  let qCol := qeCols.getD i []
  geTildeRows.map (fun gRow => dotList gRow bCol) == qCol

def checkQoCol (i : Nat) : Bool :=
  let bCol := boCols.getD i []
  let qCol := qoCols.getD i []
  goTildeRows.map (fun gRow => dotList gRow bCol) == qCol

def checkQeCols (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun t => checkQeCol (lo + t)

def checkQoCols (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun t => checkQoCol (lo + t)

theorem h_qe_0 : checkQeCols 0 4 = true := by decide
theorem h_qe_1 : checkQeCols 4 8 = true := by decide
theorem h_qe_2 : checkQeCols 8 12 = true := by decide
theorem h_qe_3 : checkQeCols 12 16 = true := by decide
theorem h_qe_4 : checkQeCols 16 20 = true := by decide
theorem h_qe_5 : checkQeCols 20 24 = true := by decide
theorem h_qe_6 : checkQeCols 24 28 = true := by decide
theorem h_qe_7 : checkQeCols 28 32 = true := by decide
theorem h_qe_8 : checkQeCols 32 36 = true := by decide
theorem h_qe_9 : checkQeCols 36 40 = true := by decide

theorem h_qo_0 : checkQoCols 0 4 = true := by decide
theorem h_qo_1 : checkQoCols 4 8 = true := by decide
theorem h_qo_2 : checkQoCols 8 12 = true := by decide
theorem h_qo_3 : checkQoCols 12 16 = true := by decide
theorem h_qo_4 : checkQoCols 16 20 = true := by decide
theorem h_qo_5 : checkQoCols 20 24 = true := by decide
theorem h_qo_6 : checkQoCols 24 28 = true := by decide
theorem h_qo_7 : checkQoCols 28 32 = true := by decide
theorem h_qo_8 : checkQoCols 32 36 = true := by decide
theorem h_qo_9 : checkQoCols 36 40 = true := by decide

/-! ### 6. Frobenius Rounding Margin & 121-Bit Strict Diagonal Dominance -/

theorem h_frob_e_lo :
    frobSqMat (beCols_c0 ++ beCols_c1 ++ beCols_c2 ++ beCols_c3 ++ beCols_c4 ++ beCols_c5 ++ beCols_c6) =
      380164337960223131886 := by decide

theorem h_frob_e_hi :
    frobSqMat (beCols_c7 ++ beCols_c8 ++ beCols_c9 ++ beCols_c10 ++ beCols_c11 ++ beCols_c12 ++ beCols_c13) =
      118677705705422517449 := by decide

theorem h_frob_e : 82 * frobSqMat beCols + 10 * (2 ^ 69 : Int) = deltaEInt := by
  have hbe : beCols =
      (beCols_c0 ++ beCols_c1 ++ beCols_c2 ++ beCols_c3 ++ beCols_c4 ++ beCols_c5 ++ beCols_c6) ++
      (beCols_c7 ++ beCols_c8 ++ beCols_c9 ++ beCols_c10 ++ beCols_c11 ++ beCols_c12 ++ beCols_c13) := by
    simp only [beCols, List.append_assoc]
  rw [hbe, frobSqMat_append, h_frob_e_lo, h_frob_e_hi]
  decide
theorem h_frob_o : 80 * frobSqMat boCols + 10 * (2 ^ 69 : Int) = deltaOInt := by decide
theorem h_gamma_dyad : gammaDyad * gammaDen ≤ gammaNum * S52 := by decide

def S87 : Int := 2 ^ 87
def S67 : Int := 2 ^ 67
def S37 : Int := 2 ^ 37
def S69 : Int := 2 ^ 69

def entryEe (i j : Nat) : Int :=
  let bColI := beCols.getD i []
  let bColJ := beCols.getD j []
  let qColJ := qeCols.getD j []
  let rColI := reCols.getD i []
  let rColJ := reCols.getD j []
  (bColJ.getD (i + 1) 0 + bColI.getD (j + 1) 0) * S87 -
    dotList bColI qColJ -
    (deApprox.getD i []).getD j 0 * S67 -
    dotList rColI rColJ * S37

def entryEo (i j : Nat) : Int :=
  let bColI := boCols.getD i []
  let bColJ := boCols.getD j []
  let qColJ := qoCols.getD j []
  let rColI := roCols.getD i []
  let rColJ := roCols.getD j []
  (bColJ.getD i 0 + bColI.getD j 0) * S87 -
    dotList bColI qColJ -
    (doApprox.getD i []).getD j 0 * S67 -
    dotList rColI rColJ * S37 +
    if i == 0 && j == 0 then gammaDyad * S69 else 0

-- Even cleaner direct indexless traversal (keeping exact equality with entryEe / entryEo!)
def checkDdERowSimple (i : Nat) : Bool :=
  let diag := entryEe i i
  let off := sumList ((List.range 40).map fun j =>
    if j == i then 0 else (Int.natAbs (entryEe i j) : Int))
  off + deltaEInt ≤ diag

def checkDdORowSimple (i : Nat) : Bool :=
  let diag := entryEo i i
  let off := sumList ((List.range 40).map fun j =>
    if j == i then 0 else (Int.natAbs (entryEo i j) : Int))
  off + deltaOInt ≤ diag

def checkDdERange (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun t => checkDdERowSimple (lo + t)

def checkDdORange (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).all fun t => checkDdORowSimple (lo + t)

theorem h_dd_e_0 : checkDdERange 0 4 = true := by decide
theorem h_dd_e_1 : checkDdERange 4 8 = true := by decide
theorem h_dd_e_2 : checkDdERange 8 12 = true := by decide
theorem h_dd_e_3 : checkDdERange 12 16 = true := by decide
theorem h_dd_e_4 : checkDdERange 16 20 = true := by decide
theorem h_dd_e_5 : checkDdERange 20 24 = true := by decide
theorem h_dd_e_6 : checkDdERange 24 28 = true := by decide
theorem h_dd_e_7 : checkDdERange 28 32 = true := by decide
theorem h_dd_e_8 : checkDdERange 32 36 = true := by decide
theorem h_dd_e_9 : checkDdERange 36 40 = true := by decide

theorem h_dd_o_0 : checkDdORange 0 4 = true := by decide
theorem h_dd_o_1 : checkDdORange 4 8 = true := by decide
theorem h_dd_o_2 : checkDdORange 8 12 = true := by decide
theorem h_dd_o_3 : checkDdORange 12 16 = true := by decide
theorem h_dd_o_4 : checkDdORange 16 20 = true := by decide
theorem h_dd_o_5 : checkDdORange 20 24 = true := by decide
theorem h_dd_o_6 : checkDdORange 24 28 = true := by decide
theorem h_dd_o_7 : checkDdORange 28 32 = true := by decide
theorem h_dd_o_8 : checkDdORange 32 36 = true := by decide
theorem h_dd_o_9 : checkDdORange 36 40 = true := by decide

end Erdos36.Regime1Cert
