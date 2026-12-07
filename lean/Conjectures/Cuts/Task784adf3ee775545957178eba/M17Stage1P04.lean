import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M16Stage1P03

noncomputable section

namespace T784G4.Stage1
open Finset T784G4.Spec T784G4.Stage1.SwarSound T784G4.Stage1.BaseSieve128
open T784G4.Const (M R B r0 off nRows lenB L1 W1 qSplit wheel nAnchors Q Q56 eps1)
theorem live64Odd128_spec (ctx : Ctx128) (hctx : ctx.Valid) (mLoF wOddF : ℕ → ℕ)
    (hmLo : ∀ i < R, mLoF i ≤ 2 ^ 29 + 64) (hw : ∀ i < R, wOddF i ≤ 64) :
    let res := live64Odd128 ctx (word (2 ^ 128) R mLoF) (word (2 ^ 128) R wOddF)
    res.1 = word (2 ^ 128) R (fun i => ((range (wOddF i)).filter (fun b => (2 * (mLoF i + b) + 1).Coprime wheel)).card) ∧
    res.2 = word (2 ^ 128) R (fun i => ∑ b ∈ (range (wOddF i)).filter (fun b => (2 * (mLoF i + b) + 1).Coprime wheel), b) := by
  intro res
  have hlive := live64Odd128_live_eq ctx hctx mLoF wOddF hmLo hw
  have hswar : ctx.swar128 = mkSwar128Ctx 15 := hctx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let lf (i : ℕ) : ℕ := ∑ b ∈ range (wOddF i), if (2 * (mLoF i + b) + 1).Coprime wheel then 2 ^ b else 0
  have hlf_lt : ∀ i < R, lf i < 2 ^ 128 := fun i hi => by
    have hle : lf i ≤ ∑ b ∈ range (wOddF i), 2 ^ b := Finset.sum_le_sum fun _ _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
    rw [sum_range_two_pow] at hle
    have := Nat.one_le_two_pow (n := wOddF i)
    exact lt_of_lt_of_le (by omega : lf i < 2 ^ wOddF i) (Nat.pow_le_pow_right (by decide : 0 < 2) (by have := hw i hi; omega))
  have hlf_tb : ∀ i < R, ∀ b, (lf i).testBit b = (decide (b < wOddF i) && decide ((2 * (mLoF i + b) + 1).Coprime wheel)) :=
    fun i _ b => sum_pow2_ite_testBit (wOddF i) b (fun k => (2 * (mLoF i + k) + 1).Coprime wheel)
  have hsound := swar128CntMomRowCtx_sound R 15 le_rfl lf hlf_lt
  have hres_eq : res = swar128CntMomRowCtx (mkSwar128Ctx 15) (word (2 ^ 128) R lf) := by
    dsimp only [res]; unfold live64Odd128; dsimp only; rw [hswar, hlive]
  rw [hres_eq]
  constructor
  · rw [hsound.1]; refine word_congr fun i hi => ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    have hsplit : range 128 = range (wOddF i) ∪ Ico (wOddF i) 128 := by
      ext b; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; have := hw i hi; omega
    have hdisj : Disjoint (range (wOddF i)) (Ico (wOddF i) 128) :=
      Finset.disjoint_left.mpr fun b h1 h2 => by simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ b ∈ Ico (wOddF i) 128, (if (lf i).testBit b then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun b hb => by rw [hlf_tb i hi b]; simp only [Finset.mem_Ico] at hb; simp [show ¬ b < wOddF i by omega]
    rw [hzero, add_zero]; refine Finset.sum_congr rfl fun b hb => ?_
    simp only [hlf_tb i hi b, decide_eq_true (Finset.mem_range.mp hb), Bool.true_and, decide_eq_true_eq]
  · rw [hsound.2.1]; refine word_congr fun i hi => ?_
    rw [Finset.sum_filter]
    have hsplit : range 128 = range (wOddF i) ∪ Ico (wOddF i) 128 := by
      ext b; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; have := hw i hi; omega
    have hdisj : Disjoint (range (wOddF i)) (Ico (wOddF i) 128) :=
      Finset.disjoint_left.mpr fun b h1 h2 => by simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ b ∈ Ico (wOddF i) 128, (if (lf i).testBit b then b else 0) = 0 :=
      Finset.sum_eq_zero fun b hb => by rw [hlf_tb i hi b]; simp only [Finset.mem_Ico] at hb; simp only [decide_eq_false (show ¬ b < wOddF i by omega), Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [hzero, add_zero]; refine Finset.sum_congr rfl fun b hb => ?_
    simp only [hlf_tb i hi b, decide_eq_true (Finset.mem_range.mp hb), Bool.true_and, decide_eq_true_eq]

abbrev SegRes := ℕ × ℕ × ℕ

def blkBin (sr n i : ℕ) : ℕ :=
  (if i < n * R then MicroBins.loBin (sr * R + i) else 0) +
  (if 0 < i ∧ i ≤ n * R then MicroBins.chordA (sr * R + i - 1) else 0)

def RBlkOk (sr n : ℕ) (res : SegRes) : Prop :=
  res.1 = T784G4.Const.word (2 ^ W1) (n * R + 1) (blkBin sr n) ∧
  res.2.1 = 16 * ∑ t ∈ range (n * R), MicroBins.cnt (sr * R + t) ∧
  res.2.2 = ∑ t ∈ range (n * R),
    (16 * (sr * R + t) * MicroBins.cnt (sr * R + t) + MicroBins.chordA (sr * R + t))

def onesMask (n : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 n) 1

theorem onesMask_eq (n : ℕ) : onesMask n = 2 ^ n - 1 := by
  change ((1 : ℕ) <<< n) - 1 = 2 ^ n - 1
  rw [Nat.shiftLeft_eq, one_mul]

theorem const_word_eq (b n : ℕ) (f : ℕ → ℕ) :
    T784G4.Const.word b n f = word b n f := rfl

def finishChord48Pack (ctx : Ctx128) (cnt128 mom128 off25_128 : ℕ) : ℕ × ℕ × ℕ :=
  let packed128 := cnt128 + (mom128 <<< 6) + (off25_128 <<< 19)
  let p48 := compactLoop 48 128 0 ctx.cm48_128 packed128
  let cnt48 := p48 &&& ctx.m6_48
  let mom48 := (p48 >>> 6) &&& ctx.m13_48
  let off48 := (p48 >>> 19) &&& ctx.m26_48
  (cnt48, mom48, off48)

def finishChord48Hi (ctx : Ctx128) (k cnt48 mom48 off48 : ℕ) : ℕ :=
  let invS := MicroAnchor.invRowScale (r0 + k)
  let mom25 := ((mom48 * invS) >>> 8) &&& ctx.m32_48
  let val25 := mom25 + laneMul48 6 ctx.ones48 ctx.m32_48 cnt48 off48
  let corr25 := (laneMul48 16 ctx.ones48 ctx.m32_48 ctx.D48 val25 >>> 23) &&& ctx.m25_48
  let S25 := val25 - corr25
  let rawA := ((S25 + ctx.half20_48) >>> 21) &&& ctx.m12_48
  minLane 48 ctx.guard48 ctx.ones48 rawA (cnt48 <<< 4)

def finishChord48Out (ctx : Ctx128) (k cnt48 hi48 : ℕ) : SegRes :=
  let lo48 := (cnt48 <<< 4) - hi48
  let lo12 := compactLoop 12 48 0 ctx.cm12_48 lo48
  let hi12 := compactLoop 12 48 0 ctx.cm12_48 hi48
  let sumCnt := cnt48 % ctx.b48
  let sumTCnt := (cnt48 % ctx.b48sq) / ctx.b48
  let sumHi := hi48 % ctx.b48
  let P_row := sumCnt <<< 4
  let Q_row := ((k * R * sumCnt + sumTCnt) <<< 4) + sumHi
  (lo12 + (hi12 <<< 12), P_row, Q_row)

def finishChord48 (ctx : Ctx128) (k : ℕ) (cnt128 mom128 off25_128 : ℕ) : SegRes :=
  let pk := finishChord48Pack ctx cnt128 mom128 off25_128
  let hi48 := finishChord48Hi ctx k pk.1 pk.2.1 pk.2.2
  finishChord48Out ctx k pk.1 hi48

def rowStep128Window (ctx : Ctx128) (k : ℕ) : ℕ × ℕ × ℕ :=
  let A_r := MicroAnchor.rowAnchor (r0 + k) >>> 50
  let X0_128 := ((ctx.rowPoly128 * A_r) >>> 48) &&& ctx.mask80
  let E0_raw := (X0_128 >>> 48) &&& ctx.mask32
  let E0 := minLane 128 ctx.guard128 ctx.ones128 E0_raw ctx.valB
  let E_end := min (MicroAnchor.rowAnchor (r0 + k + 1) >>> 96) ((1 : ℕ) <<< 30)
  let E1 := (E0 >>> 128) ||| (E_end <<< (128 * (R - 1)))
  (X0_128, E0, E1)

def rowStep128Bounds (ctx : Ctx128) (k X0_128 E0 E1 : ℕ) : ℕ × ℕ × ℕ :=
  let mLo := ((E0 + ctx.ones128) >>> 1) &&& ctx.mask32
  let mHi := ((E1 + ctx.ones128) >>> 1) &&& ctx.mask32
  let wOdd := mHi - mLo
  let frac48 := ((ctx.ones128 + (E0 &&& ctx.ones128)) <<< 48) - (X0_128 &&& ctx.mask48)
  let invS := MicroAnchor.invRowScale (r0 + k)
  let off25_128 := ((frac48 * invS) >>> 57) &&& ctx.mask26
  (mLo, wOdd, off25_128)

def rowStep128 (ctx : Ctx128) (k : ℕ) : SegRes :=
  if 2393 ≤ k then (0, 0, 0)
  else
    let win := rowStep128Window ctx k
    let bd := rowStep128Bounds ctx k win.1 win.2.1 win.2.2
    let mLo := bd.1
    let wOdd := bd.2.1
    let off25_128 := bd.2.2
    if allLeLane ctx.guard128 ctx.ones128 1 wOdd then
      let cnt128 := live1Odd128 ctx mLo wOdd
      finishChord48 ctx k cnt128 0 off25_128
    else if allLeLane ctx.guard128 ctx.ones128 64 wOdd then
      let cm := live64Odd128 ctx mLo wOdd
      finishChord48 ctx k cm.1 cm.2 off25_128
    else
      let w0 := minLane 128 ctx.guard128 ctx.ones128 wOdd ctx.val64
      let w1 := wOdd - w0
      let cm0 := live64Odd128 ctx mLo w0
      let cm1 := live64Odd128 ctx (mLo + ctx.val64) w1
      finishChord48 ctx k (cm0.1 + cm1.1) (cm0.2 + cm1.2 + (cm1.1 <<< 6)) off25_128

def mergeSeg (a b : SegRes) (n1 : ℕ) : SegRes :=
  (a.1 + (b.1 <<< (12 * R * n1)), a.2.1 + b.2.1, a.2.2 + b.2.2)

def rangeStep (ctx : Ctx128) : ℕ → ℕ → ℕ → SegRes
  | 0, sr, _ => rowStep128 ctx sr
  | _ + 1, _, 0 => (0, 0, 0)
  | _ + 1, sr, 1 => rowStep128 ctx sr
  | fuel + 1, sr, n + 2 =>
      let h := (n + 2) / 2
      let r1 := rangeStep ctx fuel sr h
      let r2 := rangeStep ctx fuel (sr + h) (n + 2 - h)
      mergeSeg r1 r2 h

theorem rowAnchor_lt_2p127 {k : ℕ} (hk : k < 2393) :
    MicroAnchor.rowAnchor (r0 + k) < 2 ^ 127 := by
  have hr : r0 + k < 8192 := by dsimp [r0]; omega
  have hA := (MicroAnchor.rowAnchor_bounds hr).2
  have hr_le : ((r0 + k : ℕ) : ℝ) / 140 ≤ 20 + 86 / 100 := by
    have : r0 + k ≤ 2919 := by dsimp [r0]; omega
    have hR : ((r0 + k : ℕ) : ℝ) ≤ 2919 := by exact_mod_cast this
    linarith only [hR]
  have he1 : Real.exp 1 ≤ 27183 / 10000 := by linarith only [Real.exp_one_lt_d9]
  have he20 : Real.exp 20 ≤ (27183 / 10000 : ℝ) ^ 20 := by
    rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le he1 20
  have he086 : Real.exp (86 / 100 : ℝ) ≤ 24 / 10 := by
    have hbd := Real.exp_bound (x := (86 / 100 : ℝ)) (n := 4) (by norm_num) (by decide)
    have hsum : ∑ j ∈ range 4, (86 / 100 : ℝ) ^ j / (j.factorial : ℝ) =
        1 + 86 / 100 + (86 / 100) ^ 2 / 2 + (86 / 100) ^ 3 / 6 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
    rw [hsum, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 86 / 100)] at hbd
    have hup := (abs_sub_le_iff.mp hbd).1
    have h596 : ((Nat.succ 4 : ℕ) : ℝ) / ((4).factorial * (4 : ℕ) : ℝ) = 5 / 96 := by norm_num [Nat.factorial]
    rw [h596] at hup; norm_num at hup; linarith only [hup]
  have hexp_le : Real.exp (((r0 + k : ℕ) : ℝ) / 140) < (2 : ℝ) ^ 31 := by
    have hprod : Real.exp (20 + 86 / 100 : ℝ) ≤ (12 : ℝ) * (10 : ℝ) ^ 8 := by
      rw [Real.exp_add]
      have hmul := mul_le_mul he20 he086 (Real.exp_pos _).le (by positivity)
      have hnum : (27183 / 10000 : ℝ) ^ 20 * (24 / 10 : ℝ) ≤ (12 : ℝ) * (10 : ℝ) ^ 8 := by norm_num
      linarith only [hmul, hnum]
    have h12 : (12 : ℝ) * (10 : ℝ) ^ 8 < (2 : ℝ) ^ 31 := by norm_num
    exact lt_of_le_of_lt ((Real.exp_le_exp.mpr hr_le).trans hprod) h12
  have hQpos : (0 : ℝ) < (Q : ℝ) := by norm_num [Q]
  have hlt : (MicroAnchor.rowAnchor (r0 + k) : ℝ) < ((2 ^ 127 : ℕ) : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hexp_le hQpos
    have hQeq : (Q : ℝ) * (2 : ℝ) ^ 31 = ((2 ^ 127 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]; unfold Q; rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
    linarith only [hA, hmul, hQeq]
  exact_mod_cast hlt

theorem invRowScale_lt_2p52 {k : ℕ} (hk : k < 2393) :
    MicroAnchor.invRowScale (r0 + k) < 2 ^ 52 := by
  have hr : r0 + k < 3000 := by dsimp [r0]; omega
  have hI := (MicroAnchor.invRowScale_bounds hr).2
  have hexp40 : (40 : ℝ) ≤ Real.exp (((r0 + k : ℕ) : ℝ) / 140) := by
    have hrge : (r0 : ℝ) / 140 ≤ ((r0 + k : ℕ) : ℝ) / 140 := by
      apply div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right r0 k) (by norm_num)
    exact MicroBins.exp_r0_ge_40.trans (Real.exp_le_exp.mpr hrge)
  have he1 : 1 / (M : ℝ) ≤ Real.exp (1 / (M : ℝ)) - 1 := by
    linarith only [Real.add_one_le_exp (1 / (M : ℝ))]
  have hMpos : (0 : ℝ) < (M : ℝ) := by norm_num [M]
  have hden : 40 / (M : ℝ) ≤ Real.exp (((r0 + k : ℕ) : ℝ) / 140) * (Real.exp (1 / (M : ℝ)) - 1) := by
    have hmul := mul_le_mul hexp40 he1 (by positivity) (Real.exp_pos _).le
    linarith only [hmul, show (40 : ℝ) * (1 / (M : ℝ)) = 40 / (M : ℝ) by ring]
  have hdiv : ((2 ^ 34 : ℕ) : ℝ) / (Real.exp (((r0 + k : ℕ) : ℝ) / 140) * (Real.exp (1 / (M : ℝ)) - 1)) ≤
      ((2 ^ 34 : ℕ) : ℝ) / (40 / (M : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hden
  have hnum : ((2 ^ 34 : ℕ) : ℝ) / (40 / (M : ℝ)) < ((2 ^ 52 : ℕ) : ℝ) := by
    rw [div_div_eq_mul_div, div_lt_iff₀ (by norm_num)]
    exact_mod_cast (by decide +kernel : 2 ^ 34 * M < 2 ^ 52 * 40)
  have hltR : (MicroAnchor.invRowScale (r0 + k) : ℝ) < ((2 ^ 52 : ℕ) : ℝ) :=
    lt_of_le_of_lt (hI.trans hdiv) hnum
  exact_mod_cast hltR

theorem momOdd_lt_2p13 {i : ℕ} (hi : i < lenB) : MicroBins.momOdd i < 2 ^ 13 := by
  have hc := MicroBins.cnt_le_55 hi
  have hw := MicroBins.wOdd_le_118 hi
  have hle : MicroBins.momOdd i ≤ MicroBins.cnt i * 118 := by
    unfold MicroBins.momOdd MicroBins.cnt
    calc ∑ m ∈ MicroBins.binAtoms i, (m - MicroBins.mLo i)
        ≤ ∑ _m ∈ MicroBins.binAtoms i, 118 := Finset.sum_le_sum fun m hm => by
          have hIco := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
          have hw' : MicroBins.mHi i - MicroBins.mLo i ≤ 118 := hw
          omega
      _ = (MicroBins.binAtoms i).card * 118 := by rw [Finset.sum_const, smul_eq_mul]
  have hle2 : MicroBins.cnt i * 118 ≤ 55 * 118 := Nat.mul_le_mul_right 118 hc
  exact lt_of_le_of_lt (hle.trans hle2) (by decide)

theorem binAtoms_range_eq (i : ℕ) (hi : i < lenB) :
    MicroBins.cnt i = ((range (MicroBins.wOdd i)).filter (fun b => (2 * (MicroBins.mLo i + b) + 1).Coprime wheel)).card ∧
    MicroBins.momOdd i = ∑ b ∈ (range (MicroBins.wOdd i)).filter (fun b => (2 * (MicroBins.mLo i + b) + 1).Coprime wheel), b := by
  have hle : MicroBins.mLo i ≤ MicroBins.mHi i := by
    unfold MicroBins.mLo MicroBins.mHi; simp only [Nat.shiftRight_eq_div_pow, pow_one]
    exact Nat.div_le_div_right (Nat.add_le_add_right (MicroBins.edgeClamped_mono (Nat.le_succ i) hi) 1)
  have hcard : MicroBins.cnt i = ((range (MicroBins.wOdd i)).filter (fun b => (2 * (MicroBins.mLo i + b) + 1).Coprime wheel)).card := by
    unfold MicroBins.cnt MicroBins.binAtoms
    refine Finset.card_bij (fun m _ => m - MicroBins.mLo i) ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hm ⊢
      refine ⟨by unfold MicroBins.wOdd; generalize MicroBins.mLo i = ml at hm ⊢; generalize MicroBins.mHi i = mh at hm ⊢; omega, ?_⟩
      rw [Nat.add_sub_cancel' hm.1.1]; exact hm.2
    · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
      generalize MicroBins.mLo i = ml at ha hb hab; omega
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_range] at hu
      exact ⟨MicroBins.mLo i + u, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by unfold MicroBins.wOdd at hu; generalize MicroBins.mLo i = ml at hle hu ⊢; generalize MicroBins.mHi i = mh at hle hu ⊢; omega⟩, hu.2⟩, Nat.add_sub_cancel_left _ _⟩
  have hmom : MicroBins.momOdd i = ∑ b ∈ (range (MicroBins.wOdd i)).filter (fun b => (2 * (MicroBins.mLo i + b) + 1).Coprime wheel), b := by
    unfold MicroBins.momOdd MicroBins.binAtoms
    refine Finset.sum_bij (fun m _ => m - MicroBins.mLo i) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hm ⊢
      refine ⟨by unfold MicroBins.wOdd; generalize MicroBins.mLo i = ml at hm ⊢; generalize MicroBins.mHi i = mh at hm ⊢; omega, ?_⟩
      rw [Nat.add_sub_cancel' hm.1.1]; exact hm.2
    · intro a ha b hb hab; simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb
      generalize MicroBins.mLo i = ml at ha hb hab; omega
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_range] at hu
      exact ⟨MicroBins.mLo i + u, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by unfold MicroBins.wOdd at hu; generalize MicroBins.mLo i = ml at hle hu ⊢; generalize MicroBins.mHi i = mh at hle hu ⊢; omega⟩, hu.2⟩, Nat.add_sub_cancel_left _ _⟩
    · intro _ _; rfl
  exact ⟨hcard, hmom⟩

theorem finishChord48_spec_aux (ctx : Ctx128) (hctx : ctx.Valid) (k N : ℕ)
    (hk : k < 2393) (hN : N = R) :
    RBlkOk k 1 (finishChord48 ctx k
      (word (2 ^ 128) R (fun t => MicroBins.cnt (k * R + t)))
      (word (2 ^ 128) R (fun t => MicroBins.momOdd (k * R + t)))
      (word (2 ^ 128) R (fun t => MicroBins.off25 (k * R + t)))) := by
  have hkR : ∀ t < R, k * R + t < lenB := fun t ht => by
    have : (k + 1) * R ≤ lenB := by dsimp [lenB, nRows, R] at *; omega
    rw [Nat.add_mul, one_mul] at this; omega
  have hdiv : ∀ t < R, (k * R + t) / R = k := fun t ht => by
    rw [mul_comm k R, Nat.mul_add_div (by decide : 0 < R), Nat.div_eq_of_lt ht, add_zero]
  have hmod : ∀ t < R, (k * R + t) % R = t := fun t ht => by
    rw [mul_comm k R, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  have hcnt_lt : ∀ t < R, MicroBins.cnt (k * R + t) < 2 ^ 6 := fun t ht =>
    lt_of_le_of_lt (MicroBins.cnt_le_55 (hkR t ht)) (by decide)
  have hmom_lt : ∀ t < R, MicroBins.momOdd (k * R + t) < 2 ^ 13 := fun t ht =>
    momOdd_lt_2p13 (hkR t ht)
  have hoff_lt : ∀ t < R, MicroBins.off25 (k * R + t) < 2 ^ 26 := fun t _ =>
    Nat.mod_lt _ (by decide)
  have hpack_lt : ∀ t < R,
      MicroBins.cnt (k * R + t) + (MicroBins.momOdd (k * R + t) <<< 6) + (MicroBins.off25 (k * R + t) <<< 19) < 2 ^ 48 := fun t ht => by
    have h1 := hcnt_lt t ht; have h2 := hmom_lt t ht; have h3 := hoff_lt t ht
    simp only [Nat.shiftLeft_eq]
    generalize MicroBins.cnt (k * R + t) = c at h1 ⊢
    generalize MicroBins.momOdd (k * R + t) = m at h2 ⊢
    generalize MicroBins.off25 (k * R + t) = o at h3 ⊢
    omega
  rcases hctx with ⟨_, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _,
    hones48, hguard48, hm6, hm12, hm13, hm26, hm32, hm25, hhalf20, hD48, hcm48, hcm12, hb48, hb48sq⟩
  unfold finishChord48 finishChord48Pack finishChord48Hi finishChord48Out
  dsimp only
  let cnt128 := word (2 ^ 128) R (fun t => MicroBins.cnt (k * R + t))
  let mom128 := word (2 ^ 128) R (fun t => MicroBins.momOdd (k * R + t))
  let off25_128 := word (2 ^ 128) R (fun t => MicroBins.off25 (k * R + t))
  let packed128 := cnt128 + (mom128 <<< 6) + (off25_128 <<< 19)
  let p48 := compactLoop 48 128 0 ctx.cm48_128 packed128
  let cnt48 := p48 &&& ctx.m6_48
  let mom48 := (p48 >>> 6) &&& ctx.m13_48
  let off48 := (p48 >>> 19) &&& ctx.m26_48
  let invS := MicroAnchor.invRowScale (r0 + k)
  let mom25 := ((mom48 * invS) >>> 8) &&& ctx.m32_48
  let val25 := mom25 + laneMul48 6 ctx.ones48 ctx.m32_48 cnt48 off48
  let corr25 := (laneMul48 16 ctx.ones48 ctx.m32_48 ctx.D48 val25 >>> 23) &&& ctx.m25_48
  let S25 := val25 - corr25
  let rawA := ((S25 + ctx.half20_48) >>> 21) &&& ctx.m12_48
  let hi48 := minLane 48 ctx.guard48 ctx.ones48 rawA (cnt48 <<< 4)
  let lo48 := (cnt48 <<< 4) - hi48
  let lo12 := compactLoop 12 48 0 ctx.cm12_48 lo48
  let hi12 := compactLoop 12 48 0 ctx.cm12_48 hi48
  let rowOut := lo12 + (hi12 <<< 12)
  let sumCnt := cnt48 % ctx.b48
  let sumTCnt := (cnt48 % ctx.b48sq) / ctx.b48
  let sumHi := hi48 % ctx.b48
  let P_row := sumCnt <<< 4
  let Q_row := ((k * R * sumCnt + sumTCnt) <<< 4) + sumHi
  change RBlkOk k 1 (rowOut, P_row, Q_row)
  have hp48_eq : p48 = word (2 ^ 48) R (fun t =>
      MicroBins.cnt (k * R + t) + (MicroBins.momOdd (k * R + t) <<< 6) + (MicroBins.off25 (k * R + t) <<< 19)) := by
    dsimp only [p48, packed128, cnt128, mom128, off25_128]
    rw [word_shl_const, word_shl_const, word_add, word_add, hcm48, show R = 2 ^ 15 from rfl]
    exact compactLoop_spec 48 128 15 (by decide) (by decide) _ (fun t ht => hpack_lt t ht)
  have hcnt48 : cnt48 = word (2 ^ 48) R (fun t => MicroBins.cnt (k * R + t)) := by
    dsimp only [cnt48]; rw [hp48_eq, hm6, word_and (by decide) _ _ hpack_lt (fun _ _ => by decide)]
    refine word_congr fun t ht => ?_
    have h1 := hcnt_lt t ht
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have heq : MicroBins.cnt (k * R + t) + MicroBins.momOdd (k * R + t) * 2 ^ 6 + MicroBins.off25 (k * R + t) * 2 ^ 19 =
        MicroBins.cnt (k * R + t) + 2 ^ 6 * (MicroBins.momOdd (k * R + t) + MicroBins.off25 (k * R + t) * 2 ^ 13) := by ring
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  have hmom48 : mom48 = word (2 ^ 48) R (fun t => MicroBins.momOdd (k * R + t)) := by
    dsimp only [mom48]; rw [hp48_eq, hm13, word_shr_mask (by decide) (by decide) _ hpack_lt]
    refine word_congr fun t ht => ?_
    have h1 := hcnt_lt t ht; have h2 := hmom_lt t ht
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have heq : MicroBins.cnt (k * R + t) + MicroBins.momOdd (k * R + t) * 2 ^ 6 + MicroBins.off25 (k * R + t) * 2 ^ 19 =
        MicroBins.cnt (k * R + t) + 2 ^ 6 * (MicroBins.momOdd (k * R + t) + 2 ^ 13 * MicroBins.off25 (k * R + t)) := by ring
    rw [heq, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt h1, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  have hoff48 : off48 = word (2 ^ 48) R (fun t => MicroBins.off25 (k * R + t)) := by
    dsimp only [off48]; rw [hp48_eq, hm26, word_shr_mask (by decide) (by decide) _ hpack_lt]
    refine word_congr fun t ht => ?_
    have h1 := hcnt_lt t ht; have h2 := hmom_lt t ht; have h3 := hoff_lt t ht
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have hlo : MicroBins.cnt (k * R + t) + MicroBins.momOdd (k * R + t) * 2 ^ 6 < 2 ^ 19 := by
      generalize MicroBins.cnt (k * R + t) = c at h1 ⊢
      generalize MicroBins.momOdd (k * R + t) = m at h2 ⊢; omega
    rw [mul_comm (MicroBins.off25 (k * R + t)), Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hlo, zero_add, Nat.mod_eq_of_lt h3]
  have hmom25_lt : ∀ t < R, MicroBins.momOdd (k * R + t) * MicroAnchor.invRowScale (r0 + k) < 2 ^ 40 := fun t ht => by
    have hv := MicroBins.val25_lt (hkR t ht)
    have hm25 : MicroBins.mom25 (k * R + t) < 2 ^ 31 := lt_of_le_of_lt (Nat.le_add_right _ _) hv
    unfold MicroBins.mom25 at hm25
    rw [hdiv t ht, Nat.shiftRight_eq_div_pow] at hm25
    have hdm := Nat.div_add_mod (MicroBins.momOdd (k * R + t) * MicroAnchor.invRowScale (r0 + k)) (2 ^ 8)
    have hmlt := Nat.mod_lt (MicroBins.momOdd (k * R + t) * MicroAnchor.invRowScale (r0 + k)) (by decide : 0 < 2 ^ 8)
    generalize MicroBins.momOdd (k * R + t) * MicroAnchor.invRowScale (r0 + k) = prod at hm25 hdm hmlt ⊢
    omega
  have hmom25_eq : mom25 = word (2 ^ 48) R (fun t => MicroBins.mom25 (k * R + t)) := by
    dsimp only [mom25, invS]
    rw [hmom48, hm32, word_mul_right, word_shr_mask (by decide) (by decide) _ (fun t ht => lt_trans (hmom25_lt t ht) (by decide))]
    refine word_congr fun t ht => ?_
    unfold MicroBins.mom25; rw [hdiv t ht]
    apply Nat.mod_eq_of_lt; rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (hmom25_lt t ht)
  have hco := laneMul48_sound 6 R R (by decide) le_rfl
    (fun t => MicroBins.cnt (k * R + t)) (fun t => MicroBins.off25 (k * R + t))
    hcnt_lt (fun t ht => lt_trans (hoff_lt t ht) (by decide)) ctx.ones48 ctx.m32_48 hones48 hm32
  have hval25_eq : val25 = word (2 ^ 48) R (fun t => MicroBins.val25 (k * R + t)) := by
    dsimp only [val25]; rw [hmom25_eq, hcnt48, hoff48, hco.2.1, word_add]
    exact word_congr fun _ _ => rfl
  have hval_lt32 : ∀ t < R, MicroBins.val25 (k * R + t) < 2 ^ 32 := fun t ht =>
    lt_trans (MicroBins.val25_lt (hkR t ht)) (by decide)
  have hDv := laneMul48_sound 16 R R le_rfl le_rfl
    (fun t => MicroAnchor.polyD23 t) (fun t => MicroBins.val25 (k * R + t))
    (fun t ht => MicroAnchor.polyD23_lt t ht) hval_lt32 ctx.ones48 ctx.m32_48 hones48 hm32
  have hcorr_eq : corr25 = word (2 ^ 48) R (fun t => MicroBins.corr25 (k * R + t)) := by
    dsimp only [corr25]; rw [hval25_eq, hD48, hDv.2.1, hm25, word_shr_mask (by decide) (by decide) _ hDv.1]
    refine word_congr fun t ht => ?_
    unfold MicroBins.corr25; rw [hmod t ht, mul_comm]
    apply Nat.mod_eq_of_lt; rw [Nat.shiftRight_eq_div_pow]
    have hmul : MicroBins.val25 (k * R + t) * MicroAnchor.polyD23 t < 2 ^ 47 := by
      calc MicroBins.val25 (k * R + t) * MicroAnchor.polyD23 t < 2 ^ 31 * 2 ^ 16 :=
          Nat.mul_lt_mul'' (MicroBins.val25_lt (hkR t ht)) (MicroAnchor.polyD23_lt t ht)
        _ = 2 ^ 47 := by decide
    exact Nat.div_lt_of_lt_mul (lt_trans hmul (by decide))
  have hS25_eq : S25 = word (2 ^ 48) R (fun t => MicroBins.S25 (k * R + t)) := by
    dsimp only [S25]; rw [hval25_eq, hcorr_eq, word_sub (2 ^ 48) R _ _ (fun _ _ => MicroBins.corr25_le_val25)]
    exact word_congr fun _ _ => rfl
  have hS25_lt : ∀ t < R, MicroBins.S25 (k * R + t) + 2 ^ 20 < 2 ^ 48 := fun t ht => by
    have hv := MicroBins.val25_lt (hkR t ht)
    have hs : MicroBins.S25 (k * R + t) ≤ MicroBins.val25 (k * R + t) := Nat.sub_le _ _
    exact lt_of_le_of_lt (Nat.add_le_add_right (hs.trans hv.le) _) (by decide)
  have hrawA_eq : rawA = word (2 ^ 48) R (fun t => ((MicroBins.S25 (k * R + t) + 2 ^ 20) >>> 21) % 2 ^ 12) := by
    dsimp only [rawA]; rw [hS25_eq, hhalf20, word_add, hm12, word_shr_mask (by decide) (by decide) _ hS25_lt]
  have hcnt16_eq : cnt48 <<< 4 = word (2 ^ 48) R (fun t => 16 * MicroBins.cnt (k * R + t)) := by
    rw [hcnt48, word_shl_const]; refine word_congr fun _ _ => by rw [Nat.shiftLeft_eq]; ring
  have hhi_eq : hi48 = word (2 ^ 48) R (fun t => MicroBins.chordA (k * R + t)) := by
    dsimp only [hi48]
    rw [hrawA_eq, hcnt16_eq, hguard48, hones48,
      minLane_spec 48 (by decide) _ _ (fun _ _ => lt_trans (Nat.mod_lt _ (by decide)) (by decide))
        (fun t ht => lt_of_le_of_lt (Nat.mul_le_mul_left 16 (MicroBins.cnt_le_55 (hkR t ht))) (by decide))]
    exact word_congr fun _ _ => rfl
  have hlo_eq : lo48 = word (2 ^ 48) R (fun t => MicroBins.loBin (k * R + t)) := by
    dsimp only [lo48]; rw [hcnt16_eq, hhi_eq, word_sub (2 ^ 48) R _ _ (fun t _ => MicroBins.chordA_le (k * R + t))]
    exact word_congr fun _ _ => rfl
  have hlo_lt : ∀ t < R, MicroBins.loBin (k * R + t) < 2 ^ 12 := fun t ht =>
    lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left 16 (MicroBins.cnt_le_55 (hkR t ht)))) (by decide)
  have hhi_lt : ∀ t < R, MicroBins.chordA (k * R + t) < 2 ^ 12 := fun t ht =>
    lt_of_le_of_lt ((MicroBins.chordA_le _).trans (Nat.mul_le_mul_left 16 (MicroBins.cnt_le_55 (hkR t ht)))) (by decide)
  have hlo12_eq : lo12 = word (2 ^ 12) R (fun t => MicroBins.loBin (k * R + t)) := by
    dsimp only [lo12]; rw [hlo_eq, hcm12, show R = 2 ^ 15 from rfl]
    exact compactLoop_spec 12 48 15 (by decide) (by decide) _ (fun t ht => hlo_lt t ht)
  have hhi12_eq : hi12 = word (2 ^ 12) R (fun t => MicroBins.chordA (k * R + t)) := by
    dsimp only [hi12]; rw [hhi_eq, hcm12, show R = 2 ^ 15 from rfl]
    exact compactLoop_spec 12 48 15 (by decide) (by decide) _ (fun t ht => hhi_lt t ht)
  have hsum_cnt_lt : ∑ t ∈ range N, MicroBins.cnt (k * R + t) < 2 ^ 48 - 1 := by
    have h1 : ∑ t ∈ range N, MicroBins.cnt (k * R + t) ≤ ∑ _t ∈ range N, 55 :=
      Finset.sum_le_sum fun t ht => MicroBins.cnt_le_55 (hkR t (hN ▸ Finset.mem_range.mp ht))
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
    have hbd : N * 55 < 2 ^ 48 - 1 := by rw [hN]; norm_num [R]
    exact lt_of_le_of_lt h1 hbd
  have hsum_tcnt_lt : ∑ t ∈ range N, t * MicroBins.cnt (k * R + t) < 2 ^ 48 - 1 := by
    have h1 : ∑ t ∈ range N, t * MicroBins.cnt (k * R + t) ≤ ∑ _t ∈ range N, R * 55 :=
      Finset.sum_le_sum fun t ht => Nat.mul_le_mul (hN ▸ Finset.mem_range.mp ht).le (MicroBins.cnt_le_55 (hkR t (hN ▸ Finset.mem_range.mp ht)))
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
    have hbd : N * (R * 55) < 2 ^ 48 - 1 := by rw [hN]; norm_num [R]
    exact lt_of_le_of_lt h1 hbd
  have hsum_hi_lt : ∑ t ∈ range N, MicroBins.chordA (k * R + t) < 2 ^ 48 - 1 := by
    have h1 : ∑ t ∈ range N, MicroBins.chordA (k * R + t) ≤ ∑ _t ∈ range N, 880 :=
      Finset.sum_le_sum fun t ht =>
        (MicroBins.chordA_le _).trans (Nat.mul_le_mul_left 16 (MicroBins.cnt_le_55 (hkR t (hN ▸ Finset.mem_range.mp ht))))
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
    have hbd : N * 880 < 2 ^ 48 - 1 := by rw [hN]; norm_num [R]
    exact lt_of_le_of_lt h1 hbd
  have hcnt48N : cnt48 = word (2 ^ 48) N (fun t => MicroBins.cnt (k * R + t)) :=
    hcnt48.trans (congrArg (fun n => word (2 ^ 48) n _) hN.symm)
  have hhiN : hi48 = word (2 ^ 48) N (fun t => MicroBins.chordA (k * R + t)) :=
    hhi_eq.trans (congrArg (fun n => word (2 ^ 48) n _) hN.symm)
  have hsm := word_sum_and_moment (by decide : 2 ≤ 2 ^ 48) (fun t => MicroBins.cnt (k * R + t)) hsum_cnt_lt hsum_tcnt_lt
  have hshi : hi48 % ctx.b48 = ∑ t ∈ range N, MicroBins.chordA (k * R + t) := by
    rw [hhiN, hb48, word_mod_b_sub_one (2 ^ 48) N (by decide), Nat.mod_eq_of_lt hsum_hi_lt]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [rowOut]; rw [hlo12_eq, hhi12_eq, const_word_eq]
    have hlo12N : word (2 ^ 12) R (fun t => MicroBins.loBin (k * R + t)) = word (2 ^ 12) N (fun t => MicroBins.loBin (k * R + t)) :=
      congrArg (fun n => word (2 ^ 12) n _) hN.symm
    have hhi12N : word (2 ^ 12) R (fun t => MicroBins.chordA (k * R + t)) = word (2 ^ 12) N (fun t => MicroBins.chordA (k * R + t)) :=
      congrArg (fun n => word (2 ^ 12) n _) hN.symm
    have hblkN : word (2 ^ W1) (1 * R + 1) (blkBin k 1) = word (2 ^ 12) (N + 1) (blkBin k 1) := by
      rw [one_mul, hN]; rfl
    rw [hlo12N, hhi12N, hblkN, Nat.shiftLeft_eq]
    have h1 : word (2 ^ 12) N (fun t => MicroBins.loBin (k * R + t)) =
        word (2 ^ 12) (N + 1) (fun t => if t < N then MicroBins.loBin (k * R + t) else 0) := by
      rw [word_split (2 ^ 12) N 1]
      have htail : word (2 ^ 12) 1 (fun i => if N + i < N then MicroBins.loBin (k * R + (N + i)) else 0) = 0 :=
        word_zero _ _ fun i _ => ite_eq_right (by omega)
      rw [htail, mul_zero, add_zero]
      exact word_congr fun t ht => (ite_eq_left ht).symm
    have h2 : word (2 ^ 12) N (fun t => MicroBins.chordA (k * R + t)) * 2 ^ 12 =
        word (2 ^ 12) (N + 1) (fun t => if 0 < t ∧ t ≤ N then MicroBins.chordA (k * R + t - 1) else 0) := by
      unfold word; rw [Finset.sum_range_succ', Finset.sum_mul]
      simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.mp ht
      rw [ite_eq_left (by omega : 0 < t + 1 ∧ t + 1 ≤ N), show k * R + (t + 1) - 1 = k * R + t by omega, pow_succ]; ring
    rw [h1, h2, word_add]; refine word_congr fun t _ => by unfold blkBin; rw [one_mul, hN]
  · dsimp only [P_row, sumCnt]; rw [hcnt48N, hb48, hsm.1, Nat.shiftLeft_eq, one_mul, hN]; ring
  · have hq_main : (k * R * ∑ i ∈ range N, MicroBins.cnt (k * R + i) + ∑ i ∈ range N, i * MicroBins.cnt (k * R + i)) * 2 ^ 4 =
        ∑ t ∈ range N, 16 * (k * R + t) * MicroBins.cnt (k * R + t) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => by ring
    dsimp only [Q_row, sumCnt, sumTCnt, sumHi]
    rw [hshi, hcnt48N, hb48, hb48sq, hsm.1, hsm.2, Nat.shiftLeft_eq, one_mul, hq_main, ← Finset.sum_add_distrib, hN]

theorem finishChord48_spec (ctx : Ctx128) (hctx : ctx.Valid) {k : ℕ} (hk : k < 2393) :
    RBlkOk k 1 (finishChord48 ctx k
      (word (2 ^ 128) R (fun t => MicroBins.cnt (k * R + t)))
      (word (2 ^ 128) R (fun t => MicroBins.momOdd (k * R + t)))
      (word (2 ^ 128) R (fun t => MicroBins.off25 (k * R + t)))) :=
  finishChord48_spec_aux ctx hctx k R hk rfl

theorem poly5_50_zero : MicroAnchor.poly5_50 0 = 2 ^ 50 := by decide +kernel

theorem rowStep128_top_zero {k : ℕ} (htop : 2393 ≤ k) (hk : k < nRows) :
    RBlkOk k 1 (0, 0, 0) := by
  have hzero : ∀ t < R, MicroBins.cnt (k * R + t) = 0 ∧ MicroBins.chordA (k * R + t) = 0 ∧ MicroBins.loBin (k * R + t) = 0 := by
    intro t ht
    have hge : 2393 * R ≤ k * R + t := by have := Nat.mul_le_mul_right R htop; omega
    have hlt : k * R + t < lenB := by dsimp [lenB, nRows, R] at *; omega
    have hE0 : MicroBins.edgeClamped (k * R + t) = B :=
      le_antisymm (min_le_right _ _) (MicroBins.edgeClamped_2393 ▸ MicroBins.edgeClamped_mono hge hlt.le)
    have hE1 : MicroBins.edgeClamped (k * R + t + 1) = B :=
      le_antisymm (min_le_right _ _) (MicroBins.edgeClamped_2393 ▸ MicroBins.edgeClamped_mono (by omega) hlt)
    have hc0 : MicroBins.cnt (k * R + t) = 0 := by
      unfold MicroBins.cnt MicroBins.binAtoms MicroBins.mLo MicroBins.mHi
      rw [hE0, hE1, Finset.Ico_self, Finset.filter_empty, Finset.card_empty]
    have hA0 : MicroBins.chordA (k * R + t) = 0 := by
      have hle := MicroBins.chordA_le (k * R + t); rw [hc0, Nat.mul_zero] at hle; exact Nat.eq_zero_of_le_zero hle
    have hL0 : MicroBins.loBin (k * R + t) = 0 := by unfold MicroBins.loBin; rw [hc0, hA0]
    exact ⟨hc0, hA0, hL0⟩
  refine ⟨?_, ?_, ?_⟩
  · symm; rw [const_word_eq]; refine word_zero (2 ^ W1) (1 * R + 1) fun t ht => ?_
    unfold blkBin; rw [one_mul] at ht ⊢
    split_ifs with h1 h2 h3
    · rw [(hzero t h1).2.2, show k * R + t - 1 = k * R + (t - 1) by omega, (hzero (t - 1) (by omega)).2.1]
    · rw [(hzero t h1).2.2]
    · rw [show k * R + t - 1 = k * R + (t - 1) by omega, (hzero (t - 1) (by omega)).2.1]
    · rfl
  · rw [one_mul]; symm; simp [Finset.sum_eq_zero fun t ht => (hzero t (Finset.mem_range.mp ht)).1]
  · rw [one_mul]; symm; exact Finset.sum_eq_zero fun t ht => by
      have hz := hzero t (Finset.mem_range.mp ht); rw [hz.1, hz.2.1]; simp

theorem rowStep128_E_end_eq {k : ℕ} (hk2393 : k < 2393) :
    min (MicroAnchor.rowAnchor (r0 + k + 1) >>> 96) ((1 : ℕ) <<< 30) = MicroBins.edgeClamped (k * R + R) := by
  change min (MicroAnchor.rowAnchor (r0 + k + 1) >>> 96) B = min (MicroBins.rawEdge (k * R + R)) B
  apply congrArg (min · B); unfold MicroBins.rawEdge
  have hlt : k * R + R < lenB := by dsimp [lenB, nRows, R] at *; omega
  rw [ite_eq_left hlt]; unfold MicroBins.X0_48
  have hdv : (k * R + R) / R = k + 1 := by
    rw [show k * R + R = R * (k + 1) by ring, Nat.mul_div_right _ (by decide)]
  have hmd : (k * R + R) % R = 0 := by
    rw [show k * R + R = R * (k + 1) by ring, Nat.mul_mod_right]
  rw [hdv, hmd, show r0 + (k + 1) = r0 + k + 1 by omega]
  rw [poly5_50_zero]; simp only [Nat.shiftRight_eq_div_pow]
  set a := MicroAnchor.rowAnchor (r0 + k + 1) / 2 ^ 50
  have h50 : 2 ^ 50 = 2 ^ 2 * 2 ^ 48 := by decide
  have h48 : 2 ^ 48 = 2 ^ 2 * 2 ^ 46 := by decide
  have h96 : 2 ^ 96 = 2 ^ 50 * 2 ^ 46 := by decide
  rw [h50, show a * (2 ^ 2 * 2 ^ 48) = (a * 2 ^ 2) * 2 ^ 48 by ring,
    Nat.mul_div_cancel _ (by decide), h48, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel _ (by decide), show a / 2 ^ 46 = MicroAnchor.rowAnchor (r0 + k + 1) / 2 ^ 96 from by
      dsimp only [a]; rw [Nat.div_div_eq_div_mul, ← h96]]

theorem rowStep128_win_eq (ctx : Ctx128) (hctx : ctx.Valid) {k : ℕ} (hk2393 : k < 2393) :
    let win := rowStep128Window ctx k
    win.1 = word (2 ^ 128) R (fun t => MicroBins.X0_48 (k * R + t)) ∧
    win.2.1 = word (2 ^ 128) R (fun t => MicroBins.edgeClamped (k * R + t)) ∧
    win.2.2 = word (2 ^ 128) R (fun t => MicroBins.edgeClamped (k * R + t + 1)) := by
  unfold rowStep128Window
  extract_lets A_r X0_128 E0_raw E0 E_end E1
  have hkR : ∀ t < R, k * R + t < lenB := fun t ht => by dsimp [lenB, nRows, R] at *; omega
  have hdiv : ∀ t < R, (k * R + t) / R = k := fun t ht => by
    rw [mul_comm k R, Nat.mul_add_div (by decide : 0 < R), Nat.div_eq_of_lt ht, add_zero]
  have hmod : ∀ t < R, (k * R + t) % R = t := fun t ht => by
    rw [mul_comm k R, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  rcases hctx with ⟨hpoly, hones, hguard, hm32, _, _, hm80, _, _, hvalB, _⟩
  have hAr_lt : A_r < 2 ^ 77 := by
    dsimp only [A_r]; rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (rowAnchor_lt_2p127 hk2393)
  have hprod_lt : ∀ t < R, MicroAnchor.poly5_50 t * A_r < 2 ^ 128 := fun t ht => by
    calc MicroAnchor.poly5_50 t * A_r
        < 2 ^ 51 * 2 ^ 77 := Nat.mul_lt_mul'' (MicroAnchor.poly5_50_lt t ht.le) hAr_lt
      _ = 2 ^ 128 := by decide
  have hX0_eq : X0_128 = word (2 ^ 128) R (fun t => MicroBins.X0_48 (k * R + t)) := by
    dsimp only [X0_128]
    rw [hpoly, hm80, word_mul_right, word_shr_mask (by decide) (by decide) _ hprod_lt]
    refine word_congr fun t ht => ?_
    unfold MicroBins.X0_48; rw [hdiv t ht, hmod t ht, mul_comm]
    apply Nat.mod_eq_of_lt; rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hprod_lt t ht)
  have hX0_lt80 : ∀ t < R, MicroBins.X0_48 (k * R + t) < 2 ^ 80 := fun t ht => by
    unfold MicroBins.X0_48; rw [hdiv t ht, hmod t ht, mul_comm, Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (hprod_lt t ht)
  have hE0_raw_eq : E0_raw = word (2 ^ 128) R (fun t => MicroBins.rawEdge (k * R + t)) := by
    dsimp only [E0_raw]
    rw [hX0_eq, hm32, word_shr_mask (by decide) (by decide) _ (fun t ht => lt_trans (hX0_lt80 t ht) (by decide))]
    refine word_congr fun t ht => ?_
    unfold MicroBins.rawEdge; rw [ite_eq_left (hkR t ht)]
    apply Nat.mod_eq_of_lt; rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (hX0_lt80 t ht)
  have hE0_raw_lt : ∀ t < R, MicroBins.rawEdge (k * R + t) < 2 ^ 32 := fun t ht => by
    unfold MicroBins.rawEdge; rw [ite_eq_left (hkR t ht), Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (hX0_lt80 t ht)
  have hE0_eq : E0 = word (2 ^ 128) R (fun t => MicroBins.edgeClamped (k * R + t)) := by
    dsimp only [E0]
    rw [hE0_raw_eq, hguard, hones, hvalB, minLane_spec 128 (by decide) _ _
      (fun t ht => lt_trans (hE0_raw_lt t ht) (by decide)) (fun _ _ => by decide)]
    exact word_congr fun _ _ => rfl
  have hE_end_eq : E_end = MicroBins.edgeClamped (k * R + R) := rowStep128_E_end_eq hk2393
  have hE0_ltB : ∀ t < R, MicroBins.edgeClamped (k * R + t) ≤ B := fun _ _ => min_le_right _ _
  have hE1_eq : E1 = word (2 ^ 128) R (fun t => MicroBins.edgeClamped (k * R + t + 1)) := by
    dsimp only [E1]; rw [hE0_eq, hE_end_eq]
    have hshr := (word_split_mod_div 128 1 (R - 1) (fun t => MicroBins.edgeClamped (k * R + t))
      (fun t ht => lt_of_le_of_lt (hE0_ltB t (by dsimp [R] at *; omega)) (by decide))).2
    rw [show 1 + (R - 1) = R by decide, mul_one] at hshr
    rw [hshr]
    have hlt_tail : word (2 ^ 128) (R - 1) (fun i => MicroBins.edgeClamped (k * R + (1 + i))) < 2 ^ (128 * (R - 1)) :=
      word_lt 128 (R - 1) _ fun t ht => lt_of_le_of_lt (hE0_ltB (1 + t) (by dsimp [R] at *; omega)) (by decide)
    rw [or_shiftLeft_eq_add hlt_tail]
    have htail1 : MicroBins.edgeClamped (k * R + R) = word (2 ^ 128) 1 (fun _ => MicroBins.edgeClamped (k * R + R)) := by
      simp only [word, Finset.sum_range_one, pow_zero, mul_one]
    rw [htail1, mul_comm (2 ^ (128 * (R - 1))), ← Nat.shiftLeft_eq,
      word_shl_concat 128 (R - 1) 1, show R - 1 + 1 = R by decide]
    refine word_congr fun t ht => ?_
    by_cases hlt : t < R - 1
    · rw [ite_eq_left hlt]; exact congrArg MicroBins.edgeClamped (by omega)
    · rw [ite_eq_right hlt]; exact congrArg MicroBins.edgeClamped (by dsimp [R] at *; omega)
  exact ⟨hX0_eq, hE0_eq, hE1_eq⟩

theorem rowStep128_bounds_eq (ctx : Ctx128) (hctx : ctx.Valid) {k : ℕ} (hk2393 : k < 2393) :
    let win := rowStep128Window ctx k
    let bd := rowStep128Bounds ctx k win.1 win.2.1 win.2.2
    bd.1 = word (2 ^ 128) R (fun t => MicroBins.mLo (k * R + t)) ∧
    bd.2.1 = word (2 ^ 128) R (fun t => MicroBins.wOdd (k * R + t)) ∧
    bd.2.2 = word (2 ^ 128) R (fun t => MicroBins.off25 (k * R + t)) := by
  have hwin := rowStep128_win_eq ctx hctx hk2393
  dsimp only at hwin ⊢
  rcases hwin with ⟨hX0_eq, hE0_eq, hE1_eq⟩
  unfold rowStep128Bounds
  extract_lets mLo mHi wOdd frac48 invS off25_128
  have hkR : ∀ t < R, k * R + t < lenB := fun t ht => by dsimp [lenB, nRows, R] at *; omega
  have hdiv : ∀ t < R, (k * R + t) / R = k := fun t ht => by
    rw [mul_comm k R, Nat.mul_add_div (by decide : 0 < R), Nat.div_eq_of_lt ht, add_zero]
  rcases hctx with ⟨_, hones, _, hm32, hm48, _, _, hm26, _⟩
  have hE0_ltB : ∀ t < R, MicroBins.edgeClamped (k * R + t) ≤ B := fun _ _ => min_le_right _ _
  have hmLo_eq : mLo = word (2 ^ 128) R (fun t => MicroBins.mLo (k * R + t)) := by
    dsimp only [mLo]
    rw [hE0_eq, hones, hm32, word_add, word_shr_mask (by decide) (by decide) _
      (fun t ht => lt_of_le_of_lt (Nat.add_le_add_right (hE0_ltB t ht) 1) (by decide))]
    refine word_congr fun t ht => ?_
    unfold MicroBins.mLo; apply Nat.mod_eq_of_lt
    rw [Nat.shiftRight_eq_div_pow, pow_one]
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.add_le_add_right (hE0_ltB t ht) 1)) (by decide)
  have hE1_ltB : ∀ t < R, MicroBins.edgeClamped (k * R + t + 1) ≤ B := fun _ _ => min_le_right _ _
  have hmHi_eq : mHi = word (2 ^ 128) R (fun t => MicroBins.mHi (k * R + t)) := by
    dsimp only [mHi]
    rw [hE1_eq, hones, hm32, word_add, word_shr_mask (by decide) (by decide) _
      (fun t ht => lt_of_le_of_lt (Nat.add_le_add_right (hE1_ltB t ht) 1) (by decide))]
    refine word_congr fun t ht => ?_
    unfold MicroBins.mHi; apply Nat.mod_eq_of_lt
    rw [Nat.shiftRight_eq_div_pow, pow_one]
    exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.add_le_add_right (hE1_ltB t ht) 1)) (by decide)
  have hmLo_le_mHi : ∀ t < R, MicroBins.mLo (k * R + t) ≤ MicroBins.mHi (k * R + t) := fun t ht => by
    unfold MicroBins.mLo MicroBins.mHi; simp only [Nat.shiftRight_eq_div_pow, pow_one]
    exact Nat.div_le_div_right (Nat.add_le_add_right (MicroBins.edgeClamped_mono (Nat.le_succ _) (hkR t ht)) 1)
  have hwOdd_eq : wOdd = word (2 ^ 128) R (fun t => MicroBins.wOdd (k * R + t)) := by
    dsimp only [wOdd]; rw [hmHi_eq, hmLo_eq]; exact word_sub (2 ^ 128) R _ _ hmLo_le_mHi
  have hX0_lt80 : ∀ t < R, MicroBins.X0_48 (k * R + t) < 2 ^ 80 := fun t ht => by
    unfold MicroBins.X0_48; rw [hdiv t ht, Nat.shiftRight_eq_div_pow]
    have hAr_lt : MicroAnchor.rowAnchor (r0 + k) >>> 50 < 2 ^ 77 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (rowAnchor_lt_2p127 hk2393)
    have hmul : (MicroAnchor.rowAnchor (r0 + k) >>> 50) * MicroAnchor.poly5_50 ((k * R + t) % R) < 2 ^ 128 := by
      calc (MicroAnchor.rowAnchor (r0 + k) >>> 50) * MicroAnchor.poly5_50 ((k * R + t) % R)
          < 2 ^ 77 * 2 ^ 51 := Nat.mul_lt_mul'' hAr_lt (MicroAnchor.poly5_50_lt _ (Nat.mod_lt _ (by decide)).le)
        _ = 2 ^ 128 := by decide
    exact Nat.div_lt_of_lt_mul hmul
  have hfrac_eq : frac48 = word (2 ^ 128) R (fun t => MicroBins.frac48 (k * R + t)) := by
    dsimp only [frac48]
    have hones_m1 : ctx.ones128 = word (2 ^ 128) R (fun _ => 2 ^ 1 - 1) := hones
    rw [hE0_eq, hX0_eq, hm48]
    nth_rw 2 [hones_m1]
    rw [hones,
      word_and (by decide) _ _ (fun t ht => lt_of_le_of_lt (hE0_ltB t ht) (by decide)) (fun _ _ => by decide),
      word_and (by decide) _ _ (fun t ht => lt_trans (hX0_lt80 t ht) (by decide)) (fun _ _ => by decide),
      word_add, word_shl_const]
    have hsub_le : ∀ t < R, MicroBins.X0_48 (k * R + t) &&& (2 ^ 48 - 1) ≤
        (1 + (MicroBins.edgeClamped (k * R + t) &&& (2 ^ 1 - 1))) <<< 48 := fun t _ => by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
      have hmod : MicroBins.X0_48 (k * R + t) % 2 ^ 48 ≤ 1 * 2 ^ 48 := by
        rw [one_mul]; exact (Nat.mod_lt _ (by decide : 0 < 2 ^ 48)).le
      exact hmod.trans (Nat.mul_le_mul_right _ (Nat.le_add_right 1 _))
    rw [word_sub (2 ^ 128) R _ _ hsub_le]
    refine word_congr fun t _ => by
      unfold MicroBins.frac48
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, pow_one]
  have hfrac_le : ∀ t < R, MicroBins.frac48 (k * R + t) ≤ 2 ^ 49 := fun t _ => by
    have h1 : MicroBins.edgeClamped (k * R + t) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 2))
    have h2 : (1 + MicroBins.edgeClamped (k * R + t) % 2) * 2 ^ 48 ≤ 2 * 2 ^ 48 :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_left h1 1)
    have h3 : MicroBins.frac48 (k * R + t) ≤ (1 + MicroBins.edgeClamped (k * R + t) % 2) * 2 ^ 48 := Nat.sub_le _ _
    exact (h3.trans h2).trans (by decide)
  have hoff25_eq : off25_128 = word (2 ^ 128) R (fun t => MicroBins.off25 (k * R + t)) := by
    dsimp only [off25_128, invS]
    rw [hfrac_eq, hm26, word_mul_right, word_shr_mask (by decide) (by decide) _ (fun t ht => by
      calc MicroBins.frac48 (k * R + t) * MicroAnchor.invRowScale (r0 + k)
          < (2 ^ 49 + 1) * 2 ^ 52 := Nat.mul_lt_mul'' (Nat.lt_succ_of_le (hfrac_le t ht)) (invRowScale_lt_2p52 hk2393)
        _ < 2 ^ 128 := by decide)]
    refine word_congr fun t ht => by unfold MicroBins.off25; rw [hdiv t ht]
  exact ⟨hmLo_eq, hwOdd_eq, hoff25_eq⟩

theorem rowStep128_spec (ctx : Ctx128) (hctx : ctx.Valid) {k : ℕ} (hk : k < nRows) :
    RBlkOk k 1 (rowStep128 ctx k) := by
  unfold rowStep128
  by_cases htop : 2393 ≤ k
  · rw [ite_eq_left htop]; exact rowStep128_top_zero htop hk
  · rw [ite_eq_right htop]
    have hk2393 : k < 2393 := by omega
    have hkR : ∀ t < R, k * R + t < lenB := fun t ht => by dsimp [lenB, nRows, R] at *; omega
    have hbd := rowStep128_bounds_eq ctx hctx hk2393
    dsimp only at hbd ⊢
    rw [hbd.1, hbd.2.1, hbd.2.2]
    have hctx_save := hctx
    have hones := hctx.2.1
    have hguard := hctx.2.2.1
    have hval64 := hctx.2.2.2.2.2.2.2.2.2.2.1
    have hmLo_le : ∀ t < R, MicroBins.mLo (k * R + t) ≤ 2 ^ 29 := fun t ht => by
      unfold MicroBins.mLo; rw [Nat.shiftRight_eq_div_pow, pow_one]
      exact (Nat.div_le_div_right (Nat.add_le_add_right (min_le_right _ _) 1)).trans (by decide)
    have hw_le118 : ∀ t < R, MicroBins.wOdd (k * R + t) ≤ 118 := fun t ht => MicroBins.wOdd_le_118 (hkR t ht)
    have hw_lt127 : ∀ t < R, MicroBins.wOdd (k * R + t) < 2 ^ 127 := fun t ht => lt_of_le_of_lt (hw_le118 t ht) (by decide)
    by_cases hT1 : allLeLane ctx.guard128 ctx.ones128 1 (word (2 ^ 128) R (fun t => MicroBins.wOdd (k * R + t))) = true
    · rw [ite_eq_left hT1]
      rw [hguard, hones] at hT1
      have hw1 := allLeLane_spec 128 1 (by decide) (by decide) _ hw_lt127 hT1
      rw [live1Odd128_spec ctx hctx_save _ _ hmLo_le hw1]
      have hcnt_eq : word (2 ^ 128) R (fun t => if MicroBins.wOdd (k * R + t) = 1 ∧ (2 * MicroBins.mLo (k * R + t) + 1).Coprime wheel then 1 else 0) =
          word (2 ^ 128) R (fun t => MicroBins.cnt (k * R + t)) := by
        refine word_congr fun t ht => ?_
        rw [(binAtoms_range_eq (k * R + t) (hkR t ht)).1]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hw1 t ht) with h0 | h1
        · rw [h0]; simp
        · rw [h1, Finset.range_one, Finset.filter_singleton]
          simp only [add_zero, true_and]
          by_cases hcp : (2 * MicroBins.mLo (k * R + t) + 1).Coprime wheel
          · rw [ite_eq_left hcp, ite_eq_left hcp]; simp
          · rw [ite_eq_right hcp, ite_eq_right hcp]; simp
      have hmom_eq : (0 : ℕ) = word (2 ^ 128) R (fun t => MicroBins.momOdd (k * R + t)) := by
        symm; refine word_zero (2 ^ 128) R fun t ht => ?_
        rw [(binAtoms_range_eq (k * R + t) (hkR t ht)).2]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hw1 t ht) with h0 | h1
        · rw [h0]; simp
        · rw [h1, Finset.range_one, Finset.filter_singleton]
          simp only [add_zero]
          by_cases hcp : (2 * MicroBins.mLo (k * R + t) + 1).Coprime wheel
          · rw [ite_eq_left hcp]; simp
          · rw [ite_eq_right hcp]; simp
      rw [hcnt_eq, hmom_eq]; exact finishChord48_spec ctx hctx_save hk2393
    · rw [ite_eq_right hT1]
      by_cases hT2 : allLeLane ctx.guard128 ctx.ones128 64 (word (2 ^ 128) R (fun t => MicroBins.wOdd (k * R + t))) = true
      · rw [ite_eq_left hT2]
        rw [hguard, hones] at hT2
        have hw64 := allLeLane_spec 128 64 (by decide) (by decide) _ hw_lt127 hT2
        have hl := live64Odd128_spec ctx hctx_save _ _ (fun t ht => le_trans (hmLo_le t ht) (by decide)) hw64
        have hcnt_eq : (live64Odd128 ctx (word (2 ^ 128) R (fun t => MicroBins.mLo (k * R + t)))
            (word (2 ^ 128) R (fun t => MicroBins.wOdd (k * R + t)))).1 =
            word (2 ^ 128) R (fun t => MicroBins.cnt (k * R + t)) := by
          rw [hl.1]; exact word_congr fun t ht => (binAtoms_range_eq (k * R + t) (hkR t ht)).1.symm
        have hmom_eq : (live64Odd128 ctx (word (2 ^ 128) R (fun t => MicroBins.mLo (k * R + t)))
            (word (2 ^ 128) R (fun t => MicroBins.wOdd (k * R + t)))).2 =
            word (2 ^ 128) R (fun t => MicroBins.momOdd (k * R + t)) := by
          rw [hl.2]; exact word_congr fun t ht => (binAtoms_range_eq (k * R + t) (hkR t ht)).2.symm
        rw [hcnt_eq, hmom_eq]; exact finishChord48_spec ctx hctx_save hk2393
      · rw [ite_eq_right hT2]
        have hw0_eq : minLane 128 ctx.guard128 ctx.ones128 (word (2 ^ 128) R (fun t => MicroBins.wOdd (k * R + t))) ctx.val64 =
            word (2 ^ 128) R (fun t => min (MicroBins.wOdd (k * R + t)) 64) := by
          rw [hguard, hones, hval64, minLane_spec 128 (by decide) _ _ hw_lt127 (fun _ _ => by decide)]
        have hw1_eq : word (2 ^ 128) R (fun t => MicroBins.wOdd (k * R + t)) -
            word (2 ^ 128) R (fun t => min (MicroBins.wOdd (k * R + t)) 64) =
            word (2 ^ 128) R (fun t => MicroBins.wOdd (k * R + t) - min (MicroBins.wOdd (k * R + t)) 64) :=
          word_sub (2 ^ 128) R _ _ (fun _ _ => min_le_left _ _)
        have hmLo64_eq : word (2 ^ 128) R (fun t => MicroBins.mLo (k * R + t)) + ctx.val64 =
            word (2 ^ 128) R (fun t => MicroBins.mLo (k * R + t) + 64) := by rw [hval64, word_add]
        rw [hw0_eq, hw1_eq, hmLo64_eq]
        have hl0 := live64Odd128_spec ctx hctx_save (fun t => MicroBins.mLo (k * R + t))
          (fun t => min (MicroBins.wOdd (k * R + t)) 64)
          (fun t ht => le_trans (hmLo_le t ht) (by decide)) (fun _ _ => min_le_right _ _)
        have hl1 := live64Odd128_spec ctx hctx_save (fun t => MicroBins.mLo (k * R + t) + 64)
          (fun t => MicroBins.wOdd (k * R + t) - min (MicroBins.wOdd (k * R + t)) 64)
          (fun t ht => Nat.add_le_add_right (hmLo_le t ht) 64)
          (fun t ht => by
            have hle := hw_le118 t ht
            generalize MicroBins.wOdd (k * R + t) = w at hle ⊢; omega)
        rw [hl0.1, hl0.2, hl1.1, hl1.2, word_add, word_shl_const, word_add, word_add]
        have hsplit_pair : ∀ t < R,
            ((range (min (MicroBins.wOdd (k * R + t)) 64)).filter (fun b => (2 * (MicroBins.mLo (k * R + t) + b) + 1).Coprime wheel)).card +
            ((range (MicroBins.wOdd (k * R + t) - min (MicroBins.wOdd (k * R + t)) 64)).filter (fun b => (2 * (MicroBins.mLo (k * R + t) + 64 + b) + 1).Coprime wheel)).card =
              MicroBins.cnt (k * R + t) ∧
            (∑ b ∈ (range (min (MicroBins.wOdd (k * R + t)) 64)).filter (fun b => (2 * (MicroBins.mLo (k * R + t) + b) + 1).Coprime wheel), b) +
            (∑ b ∈ (range (MicroBins.wOdd (k * R + t) - min (MicroBins.wOdd (k * R + t)) 64)).filter (fun b => (2 * (MicroBins.mLo (k * R + t) + 64 + b) + 1).Coprime wheel), b) +
            (((range (MicroBins.wOdd (k * R + t) - min (MicroBins.wOdd (k * R + t)) 64)).filter (fun b => (2 * (MicroBins.mLo (k * R + t) + 64 + b) + 1).Coprime wheel)).card <<< 6) =
              MicroBins.momOdd (k * R + t) := by
          intro t ht
          have hba := binAtoms_range_eq (k * R + t) (hkR t ht)
          rw [hba.1, hba.2]
          generalize MicroBins.wOdd (k * R + t) = w
          generalize MicroBins.mLo (k * R + t) = ml
          by_cases h64 : w ≤ 64
          · rw [min_eq_left h64, Nat.sub_self]; simp
          · have hgt : 64 ≤ w := by omega
            rw [min_eq_right hgt]
            have hrunion : range w = range 64 ∪ Ico 64 w := by
              ext b; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
            have hdisj : Disjoint (range 64) (Ico 64 w) :=
              Finset.disjoint_left.mpr fun b h1 h2 => by simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
            rw [hrunion, Finset.filter_union,
              Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
              Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
            have hcard2 : ((range (w - 64)).filter (fun b => (2 * (ml + 64 + b) + 1).Coprime wheel)).card =
                ((Ico 64 w).filter (fun b => (2 * (ml + b) + 1).Coprime wheel)).card := by
              refine Finset.card_bij (fun b _ => 64 + b) ?_ ?_ ?_
              · intro b hb; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hb ⊢
                have hcp := hb.2; rw [show ml + 64 + b = ml + (64 + b) by omega] at hcp
                exact ⟨⟨by omega, by omega⟩, hcp⟩
              · intro _ _ _ _ h; omega
              · intro b hb; simp only [Finset.mem_filter, Finset.mem_Ico] at hb
                have hcp := hb.2; rw [show ml + b = ml + 64 + (b - 64) by omega] at hcp
                exact ⟨b - 64, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcp⟩, by omega⟩
            have hsum2 : ∑ b ∈ (Ico 64 w).filter (fun b => (2 * (ml + b) + 1).Coprime wheel), b =
                (∑ b ∈ (range (w - 64)).filter (fun b => (2 * (ml + 64 + b) + 1).Coprime wheel), b) +
                (((range (w - 64)).filter (fun b => (2 * (ml + 64 + b) + 1).Coprime wheel)).card <<< 6) := by
              have hbij : ∑ b ∈ (Ico 64 w).filter (fun b => (2 * (ml + b) + 1).Coprime wheel), b =
                  ∑ b ∈ (range (w - 64)).filter (fun b => (2 * (ml + 64 + b) + 1).Coprime wheel), (b + 64) := by
                refine Finset.sum_bij (fun b _ => b - 64) ?_ ?_ ?_ ?_
                · intro b hb; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hb ⊢
                  have hcp := hb.2; rw [show ml + b = ml + 64 + (b - 64) by omega] at hcp
                  exact ⟨by omega, hcp⟩
                · intro a ha b hb h; simp only [Finset.mem_filter, Finset.mem_Ico] at ha hb; omega
                · intro b hb; simp only [Finset.mem_filter, Finset.mem_range] at hb
                  have hcp := hb.2; rw [show ml + 64 + b = ml + (64 + b) by omega] at hcp
                  exact ⟨64 + b, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hcp⟩, by omega⟩
                · intro b hb; simp only [Finset.mem_filter, Finset.mem_Ico] at hb; omega
              rw [hbij, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.shiftLeft_eq]
            exact ⟨by rw [hcard2], by rw [hsum2]; omega⟩
        rw [word_congr (fun t ht => (hsplit_pair t ht).1), word_congr (fun t ht => (hsplit_pair t ht).2)]
        exact finishChord48_spec ctx hctx_save hk2393

theorem mergeSeg_valid {sr n1 n2 : ℕ} {a b : SegRes}
    (ha : RBlkOk sr n1 a) (hb : RBlkOk (sr + n1) n2 b) :
    RBlkOk sr (n1 + n2) (mergeSeg a b n1) := by
  unfold mergeSeg; rcases ha with ⟨ha1, ha2, ha3⟩; rcases hb with ⟨hb1, hb2, hb3⟩
  refine ⟨?_, ?_, ?_⟩
  · change a.1 + (b.1 <<< (12 * R * n1)) = T784G4.Const.word (2 ^ W1) ((n1 + n2) * R + 1) (blkBin sr (n1 + n2))
    rw [ha1, hb1, const_word_eq, const_word_eq, const_word_eq, Nat.shiftLeft_eq]
    have h1 : word (2 ^ W1) (n1 * R + 1) (blkBin sr n1) =
        word (2 ^ W1) ((n1 + n2) * R + 1) (fun i => if i < n1 * R + 1 then blkBin sr n1 i else 0) := by
      conv_rhs => rw [show (n1 + n2) * R + 1 = (n1 * R + 1) + n2 * R by ring, word_split]
      have h0 : word (2 ^ W1) (n2 * R) (fun i => if n1 * R + 1 + i < n1 * R + 1 then blkBin sr n1 (n1 * R + 1 + i) else 0) = 0 :=
        word_zero _ _ fun i _ => by rw [ite_eq_right (by omega)]
      rw [h0, mul_zero, add_zero]
      exact word_congr fun i hi => (ite_eq_left hi).symm
    have h2 : word (2 ^ W1) (n2 * R + 1) (blkBin (sr + n1) n2) * 2 ^ (12 * R * n1) =
        word (2 ^ W1) ((n1 + n2) * R + 1) (fun i => if n1 * R ≤ i then blkBin (sr + n1) n2 (i - n1 * R) else 0) := by
      conv_rhs => rw [show (n1 + n2) * R + 1 = n1 * R + (n2 * R + 1) by ring, word_split]
      have h0 : word (2 ^ W1) (n1 * R) (fun i => if n1 * R ≤ i then blkBin (sr + n1) n2 (i - n1 * R) else 0) = 0 :=
        word_zero _ _ fun i hi => by rw [ite_eq_right (by omega)]
      rw [h0, zero_add, show (2 ^ W1) ^ (n1 * R) = 2 ^ (12 * R * n1) by rw [show W1 = 12 from rfl, ← pow_mul]; exact congrArg (2 ^ ·) (by ring)]
      rw [mul_comm _ (2 ^ (12 * R * n1))]
      exact congrArg (2 ^ (12 * R * n1) * ·) (word_congr fun i _ => by rw [ite_eq_left (by omega), Nat.add_sub_cancel_left])
    rw [h1, h2, word_add]; refine word_congr fun i _ => ?_
    unfold blkBin
    have hr1 : (sr + n1) * R = sr * R + n1 * R := by ring
    have hr2 : (n1 + n2) * R = n1 * R + n2 * R := by ring
    rw [hr1, hr2]
    by_cases hlt : i < n1 * R
    · have hlt1 : i < n1 * R + 1 := by omega
      have hnotle : ¬ (n1 * R ≤ i) := by omega
      have hltsum : i < n1 * R + n2 * R := by omega
      rw [ite_eq_left hlt1, ite_eq_left hlt, ite_eq_right hnotle, add_zero, ite_eq_left hltsum]
      by_cases hi0 : 0 < i
      · rw [ite_eq_left ⟨hi0, hlt.le⟩, ite_eq_left ⟨hi0, by omega⟩]
      · rw [ite_eq_right (by omega : ¬ (0 < i ∧ i ≤ n1 * R)), ite_eq_right (by omega : ¬ (0 < i ∧ i ≤ n1 * R + n2 * R))]
    · by_cases heq : i = n1 * R
      · subst heq
        rw [ite_eq_left (by omega), ite_eq_left (le_refl _), ite_eq_right (lt_irrefl _),
          Nat.sub_self, ite_eq_right (by omega : ¬ (0 < 0 ∧ 0 ≤ n2 * R)), zero_add, add_zero]
        by_cases hn1 : n1 = 0
        · subst hn1; simp only [zero_mul, lt_irrefl, false_and, ↓reduceIte, zero_add, add_zero]
        · by_cases hn2 : n2 = 0
          · subst hn2
            have hp1 : 0 < n1 * R := by dsimp [R]; omega
            simp [hp1]
          · have hp1 : 0 < n1 * R := by dsimp [R]; omega
            have hp2 : 0 < n2 * R := by dsimp [R]; omega
            rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]; ring
      · have hgt : n1 * R < i := by omega
        rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_add,
          show sr * R + n1 * R + (i - n1 * R) = sr * R + i by omega]
        by_cases h1 : i < n1 * R + n2 * R
        · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_left (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h1]
          by_cases h2 : i ≤ n1 * R + n2 * R
          · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · change a.2.1 + b.2.1 = 16 * ∑ t ∈ range ((n1 + n2) * R), MicroBins.cnt (sr * R + t)
    rw [ha2, hb2, ← Nat.mul_add, show (n1 + n2) * R = n1 * R + n2 * R by ring, Finset.sum_range_add]
    have hs : ∑ t ∈ range (n2 * R), MicroBins.cnt ((sr + n1) * R + t) =
        ∑ t ∈ range (n2 * R), MicroBins.cnt (sr * R + (n1 * R + t)) :=
      Finset.sum_congr rfl fun t _ => congrArg MicroBins.cnt (by ring)
    rw [hs]
  · change a.2.2 + b.2.2 = ∑ t ∈ range ((n1 + n2) * R), (16 * (sr * R + t) * MicroBins.cnt (sr * R + t) + MicroBins.chordA (sr * R + t))
    rw [ha3, hb3, show (n1 + n2) * R = n1 * R + n2 * R by ring, Finset.sum_range_add]
    have hs : ∑ t ∈ range (n2 * R), (16 * ((sr + n1) * R + t) * MicroBins.cnt ((sr + n1) * R + t) + MicroBins.chordA ((sr + n1) * R + t)) =
        ∑ t ∈ range (n2 * R), (16 * (sr * R + (n1 * R + t)) * MicroBins.cnt (sr * R + (n1 * R + t)) + MicroBins.chordA (sr * R + (n1 * R + t))) :=
      Finset.sum_congr rfl fun t _ => by rw [show (sr + n1) * R + t = sr * R + (n1 * R + t) by ring]
    rw [hs]

theorem mrg {sr n1 sr2 n2 tot : ℕ} {a b : SegRes} (h1 : sr + n1 = sr2) (h2 : n1 + n2 = tot)
    (ha : RBlkOk sr n1 a) (hb : RBlkOk sr2 n2 b) : RBlkOk sr tot (mergeSeg a b n1) := by
  subst h1; subst h2; exact mergeSeg_valid ha hb

theorem rangeStep_valid (ctx : Ctx128) (hctx : ctx.Valid) :
    ∀ (fuel sr n : ℕ), 0 < n → n ≤ 2 ^ fuel → sr + n ≤ nRows →
      RBlkOk sr n (rangeStep ctx fuel sr n)
  | 0, sr, n, hpos, hle, hlim => by
    have : n = 1 := by omega
    subst this; dsimp only [rangeStep]; exact rowStep128_spec ctx hctx (by omega)
  | fuel + 1, sr, 0, hpos, _, _ => by omega
  | fuel + 1, sr, 1, _, _, hlim => by
    dsimp only [rangeStep]; exact rowStep128_spec ctx hctx (by omega)
  | fuel + 1, sr, n + 2, _, hle, hlim => by
    dsimp only [rangeStep]
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ]; ring
    have h1 : 0 < (n + 2) / 2 := by omega
    have h2 : (n + 2) / 2 ≤ 2 ^ fuel := by omega
    have h3 : 0 < n + 2 - (n + 2) / 2 := by omega
    have h4 : n + 2 - (n + 2) / 2 ≤ 2 ^ fuel := by omega
    have hr1 := rangeStep_valid ctx hctx fuel sr ((n + 2) / 2) h1 h2 (by omega)
    have hr2 := rangeStep_valid ctx hctx fuel (sr + (n + 2) / 2) (n + 2 - (n + 2) / 2) h3 h4 (by omega)
    have hm := mergeSeg_valid hr1 hr2
    rwa [Nat.add_sub_cancel' (by omega)] at hm

def baseDataOfSegs (s0 s1 s2 : SegRes) : BaseData :=
  let maskL1 := onesMask (W1 * L1)
  let h1_0 := s0.1 &&& maskL1
  let c0 := s0.1 >>> (W1 * L1)
  let s1' := s1.1 + c0
  let h1_1 := s1' &&& maskL1
  let c1 := s1' >>> (W1 * L1)
  let h1_2 := s2.1 + c1
  let P1 := s0.2.1 + s1.2.1 + s2.2.1
  let Q1 := s0.2.2 + s1.2.2 + s2.2.2
  { h1_0 := h1_0, h1_1 := h1_1, h1_2 := h1_2, P1 := P1, Q1 := Q1, wcB := 1 + P1 / 16 }

theorem word_split_onesMask (W N1 N2 : ℕ) (f : ℕ → ℕ) (hf : ∀ i < N1, f i < 2 ^ W) :
    word (2 ^ W) (N1 + N2) f &&& (2 ^ (W * N1) - 1) = word (2 ^ W) N1 f ∧
    word (2 ^ W) (N1 + N2) f >>> (W * N1) = word (2 ^ W) N2 (fun i => f (N1 + i)) := by
  have h := word_split_mod_div W N1 N2 f hf
  rw [Nat.shiftLeft_eq, one_mul] at h
  exact h

theorem sum_moment_h1_aux (N : ℕ) (hN : 0 < N) (h1 lo ch cn : ℕ → ℕ)
    (hstep : ∀ i < N, h1 i = lo i + (if i = 0 then 0 else ch (i - 1)))
    (hadd : ∀ i, lo i + ch i = 16 * cn i)
    (hlast : ch (N - 1) = 0) :
    ∑ i ∈ range N, (16 * i * cn i + ch i) = ∑ i ∈ range N, i * h1 i := by
  have hsplit : ∑ i ∈ range N, i * h1 i =
      (∑ i ∈ range N, i * lo i) + ∑ i ∈ range N, i * (if i = 0 then 0 else ch (i - 1)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [hstep i (Finset.mem_range.mp hi), Nat.mul_add]
  have hshift : ∑ i ∈ range N, i * (if i = 0 then 0 else ch (i - 1)) = ∑ i ∈ range N, (i + 1) * ch i := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [Nat.succ_eq_add_one] at hlast ⊢
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [zero_mul, ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, add_zero]
    rw [Nat.add_sub_cancel] at hlast; rw [hlast, mul_zero, add_zero]
  symm; rw [hsplit, hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ha := hadd i
  calc i * lo i + (i + 1) * ch i = i * (lo i + ch i) + ch i := by ring
    _ = i * (16 * cn i) + ch i := by rw [ha]
    _ = 16 * i * cn i + ch i := by ring

theorem word_one_slot (b : ℕ) (f : ℕ → ℕ) : word b 1 f = f 0 := by
  unfold word; rw [Finset.sum_range_one, pow_zero, mul_one]

theorem word_zero_slot_const (W N c : ℕ) (hN : 0 < N) :
    c = word (2 ^ W) N (fun i => if i = 0 then c else 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  unfold word; rw [Finset.sum_range_succ']
  simp only [ite_true, pow_zero, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, zero_mul, Finset.sum_const_zero, zero_add]

theorem word_drop_last_zero (W N : ℕ) (f : ℕ → ℕ) (hf : f N = 0) :
    word (2 ^ W) (N + 1) f = word (2 ^ W) N f := by
  rw [word_split (2 ^ W) N 1]
  have ht0 : word (2 ^ W) 1 (fun i => f (N + i)) = 0 := by
    rw [word_one_slot, add_zero, hf]
  rw [ht0, mul_zero, add_zero]

theorem sum_splitMap_h1_eq (N : ℕ) :
    ∑ i ∈ range N, splitMap.h1 i = ∑ i ∈ range N, MicroBins.h1Fn i :=
  Finset.sum_congr rfl fun _ _ => rfl

theorem sum_splitMap_mul_h1_eq (N : ℕ) :
    ∑ i ∈ range N, i * splitMap.h1 i = ∑ i ∈ range N, i * MicroBins.h1Fn i :=
  Finset.sum_congr rfl fun _ _ => rfl

theorem baseDataOfSegs_totals_aux (N : ℕ) (hN : N = lenB) {s0 s1 s2 : SegRes}
    (h0 : RBlkOk 0 800 s0) (h1 : RBlkOk 800 800 s1) (h2 : RBlkOk 1600 800 s2) :
    s0.2.1 + s1.2.1 + s2.2.1 = ∑ i ∈ range N, splitMap.h1 i ∧
    s0.2.2 + s1.2.2 + s2.2.2 = ∑ i ∈ range N, i * splitMap.h1 i ∧
    1 + (s0.2.1 + s1.2.1 + s2.2.1) / 16 = wheelCount wheel (B : ℝ) := by
  have hmerge01 := mergeSeg_valid h0 h1
  have hmerge012 := mergeSeg_valid hmerge01 h2
  have hlen : (800 + 800 + 800) * R = N := by rw [hN]; rfl
  have hP1 : s0.2.1 + s1.2.1 + s2.2.1 = ∑ i ∈ range N, splitMap.h1 i := by
    have hP := hmerge012.2.1
    change s0.2.1 + s1.2.1 + s2.2.1 = 16 * ∑ t ∈ range ((800 + 800 + 800) * R), MicroBins.cnt (0 * R + t) at hP
    have h0R : ∑ t ∈ range N, MicroBins.cnt (0 * R + t) = ∑ i ∈ range N, MicroBins.cnt i :=
      Finset.sum_congr rfl fun t _ => by rw [zero_mul, zero_add]
    rw [hP, hlen, h0R, sum_splitMap_h1_eq N, hN]
    exact MicroBins.sum_h1Fn_eq_16_sum_cnt.symm
  have hQ1 : s0.2.2 + s1.2.2 + s2.2.2 = ∑ i ∈ range N, i * splitMap.h1 i := by
    have hQ := hmerge012.2.2
    change s0.2.2 + s1.2.2 + s2.2.2 = ∑ t ∈ range ((800 + 800 + 800) * R),
      (16 * (0 * R + t) * MicroBins.cnt (0 * R + t) + MicroBins.chordA (0 * R + t)) at hQ
    have h0R : ∑ t ∈ range N, (16 * (0 * R + t) * MicroBins.cnt (0 * R + t) + MicroBins.chordA (0 * R + t)) =
        ∑ t ∈ range N, (16 * t * MicroBins.cnt t + MicroBins.chordA t) :=
      Finset.sum_congr rfl fun t _ => by rw [zero_mul, zero_add]
    rw [hQ, hlen, h0R, sum_splitMap_mul_h1_eq N]
    exact sum_moment_h1_aux N (by rw [hN]; decide) MicroBins.h1Fn MicroBins.loBin MicroBins.chordA MicroBins.cnt
      (fun i hi => by unfold MicroBins.h1Fn; rw [← hN]; exact ite_eq_left hi)
      (fun i => by unfold MicroBins.loBin; exact Nat.sub_add_cancel (MicroBins.chordA_le i))
      (by rw [hN]; exact MicroBins.chordA_last_zero)
  have hwcB : 1 + (s0.2.1 + s1.2.1 + s2.2.1) / 16 = wheelCount wheel (B : ℝ) := by
    rw [hP1, sum_splitMap_h1_eq N, hN]; exact MicroBins.wheelCount_B_val.symm
  exact ⟨hP1, hQ1, hwcB⟩

theorem baseDataOfSegs_valid {s0 s1 s2 : SegRes}
    (h0 : RBlkOk 0 800 s0) (h1 : RBlkOk 800 800 s1) (h2 : RBlkOk 1600 800 s2) :
    (baseDataOfSegs s0 s1 s2).Valid splitMap := by
  unfold baseDataOfSegs; rw [onesMask_eq]
  have hL1 : 800 * R = L1 := rfl
  have h2L1 : 1600 * R = 2 * L1 := by decide
  have h3L1 : 3 * L1 = lenB := by decide
  have hblk_lt : ∀ sr n i, sr + n ≤ nRows → i < n * R → blkBin sr n i < 2 ^ W1 := fun sr n i hlim hi => by
    have hlt : sr * R + i < lenB := by dsimp [lenB, nRows, R] at *; omega
    have h1 := MicroBins.cnt_le_55 hlt
    have hlo : MicroBins.loBin (sr * R + i) ≤ 16 * 55 := (Nat.sub_le _ _).trans (Nat.mul_le_mul_left 16 h1)
    have hch : (if 0 < i ∧ i ≤ n * R then MicroBins.chordA (sr * R + i - 1) else 0) ≤ 16 * 55 := by
      split_ifs with h
      · exact (MicroBins.chordA_le _).trans (Nat.mul_le_mul_left 16 (MicroBins.cnt_le_55 (by omega)))
      · exact Nat.zero_le _
    unfold blkBin; rw [ite_eq_left hi]
    exact lt_of_le_of_lt (Nat.add_le_add hlo hch) (by decide)

  have hs0_sp := word_split_onesMask W1 L1 1 (blkBin 0 800) (fun i hi => hblk_lt 0 800 i (by decide) (by rwa [hL1]))
  have hs0_1 : s0.1 = word (2 ^ W1) (L1 + 1) (blkBin 0 800) := by rw [← const_word_eq]; exact h0.1
  have hh0 : s0.1 &&& (2 ^ (W1 * L1) - 1) = T784G4.Const.word (2 ^ W1) L1 (fun i => splitMap.h1 i) := by
    rw [const_word_eq, hs0_1, hs0_sp.1]; refine word_congr fun i hi => ?_
    change blkBin 0 800 i = MicroBins.h1Fn i
    unfold blkBin MicroBins.h1Fn
    rw [zero_mul, zero_add, hL1, ite_eq_left hi, ite_eq_left (lt_trans hi (by decide))]
    by_cases hi0 : i = 0
    · subst hi0; rw [ite_eq_right (by omega), ite_eq_left rfl]
    · rw [ite_eq_left (by omega), ite_eq_right hi0]
  have hc0 : s0.1 >>> (W1 * L1) = MicroBins.chordA (L1 - 1) := by
    rw [hs0_1, hs0_sp.2, word_one_slot, add_zero]
    unfold blkBin; rw [zero_mul, zero_add, hL1, ite_eq_right (lt_irrefl _), ite_eq_left (by dsimp [L1, R]; omega), zero_add]

  have hs1_add : s1.1 + MicroBins.chordA (L1 - 1) =
      word (2 ^ W1) (L1 + 1) (fun i => if i < L1 then MicroBins.h1Fn (L1 + i) else MicroBins.chordA (2 * L1 - 1)) := by
    have h1eq : s1.1 = word (2 ^ W1) (L1 + 1) (blkBin 800 800) := by rw [← const_word_eq]; exact h1.1
    have hce : MicroBins.chordA (L1 - 1) = word (2 ^ W1) (L1 + 1) (fun i => if i = 0 then MicroBins.chordA (L1 - 1) else 0) :=
      word_zero_slot_const W1 (L1 + 1) (MicroBins.chordA (L1 - 1)) (Nat.succ_pos L1)
    rw [h1eq, hce, word_add]; refine word_congr fun i hi => ?_
    unfold blkBin; rw [hL1]
    by_cases hlt : i < L1
    · rw [ite_eq_left hlt, ite_eq_left hlt]; unfold MicroBins.h1Fn
      have hlim : L1 + i < lenB := by dsimp [L1, lenB, nRows, R] at *; omega
      rw [ite_eq_left hlim]
      by_cases hi0 : i = 0
      · subst hi0; simp only [ite_true, lt_self_iff_false, false_and, ite_false, add_zero,
          show L1 ≠ 0 by decide]
      · rw [ite_eq_right hi0, ite_eq_left (by omega), add_zero, ite_eq_right (by dsimp [L1, R]; omega)]
    · have hiL : i = L1 := by omega
      subst hiL; rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), ite_eq_right (by decide : L1 ≠ 0),
        ite_eq_left (by dsimp [L1, R]; omega), zero_add, add_zero, show L1 + L1 - 1 = 2 * L1 - 1 by omega]
  have hs1_sp := word_split_onesMask W1 L1 1 (fun i => if i < L1 then MicroBins.h1Fn (L1 + i) else MicroBins.chordA (2 * L1 - 1))
    (fun i hi => by rw [ite_eq_left hi]; exact MicroBins.h1Fn_lt (by dsimp [L1, lenB, nRows, R] at *; omega))
  have hh1 : (s1.1 + (s0.1 >>> (W1 * L1))) &&& (2 ^ (W1 * L1) - 1) =
      T784G4.Const.word (2 ^ W1) L1 (fun i => splitMap.h1 (L1 + i)) := by
    rw [const_word_eq, hc0, hs1_add, hs1_sp.1]; exact word_congr fun i hi => ite_eq_left hi
  have hc1 : (s1.1 + (s0.1 >>> (W1 * L1))) >>> (W1 * L1) = MicroBins.chordA (2 * L1 - 1) := by
    rw [hc0, hs1_add, hs1_sp.2, word_one_slot, add_zero, ite_eq_right (lt_irrefl _)]

  have hh2 : s2.1 + ((s1.1 + (s0.1 >>> (W1 * L1))) >>> (W1 * L1)) =
      T784G4.Const.word (2 ^ W1) L1 (fun i => splitMap.h1 (2 * L1 + i)) := by
    rw [const_word_eq, hc1]
    have h2eq : s2.1 = word (2 ^ W1) (L1 + 1) (blkBin 1600 800) := by rw [← const_word_eq]; exact h2.1
    have htop0 : blkBin 1600 800 L1 = 0 := by
      unfold blkBin
      have hpos : 0 < L1 ∧ L1 ≤ L1 := ⟨by decide, le_rfl⟩
      have htop_eq : 2 * L1 + L1 - 1 = lenB - 1 := by decide
      rw [hL1, h2L1, ite_eq_right (lt_irrefl _), ite_eq_left hpos, zero_add, htop_eq]
      exact MicroBins.chordA_last_zero
    have h2drop : s2.1 = word (2 ^ W1) L1 (blkBin 1600 800) := by
      rw [h2eq]; exact word_drop_last_zero W1 L1 (blkBin 1600 800) htop0
    have hce : MicroBins.chordA (2 * L1 - 1) = word (2 ^ W1) L1 (fun i => if i = 0 then MicroBins.chordA (2 * L1 - 1) else 0) :=
      word_zero_slot_const W1 L1 (MicroBins.chordA (2 * L1 - 1)) (by decide)
    rw [h2drop, hce, word_add]; refine word_congr fun i hi => ?_
    unfold blkBin; rw [hL1, h2L1, ite_eq_left hi]; change _ = MicroBins.h1Fn (2 * L1 + i)
    unfold MicroBins.h1Fn
    have hlim : 2 * L1 + i < lenB := by dsimp [L1, lenB, nRows, R] at *; omega
    rw [ite_eq_left hlim]
    by_cases hi0 : i = 0
    · subst hi0; simp only [ite_true, lt_self_iff_false, false_and, ite_false, add_zero,
        show 2 * L1 ≠ 0 by decide]
    · rw [ite_eq_right hi0, ite_eq_left (by omega), add_zero, ite_eq_right (by dsimp [L1, R]; omega)]

  have htot := baseDataOfSegs_totals_aux lenB rfl h0 h1 h2
  exact ⟨hh0, hh1, hh2, htot.1, htot.2.1, htot.2.2⟩

def cachedCtx : { c : Ctx128 // c = mkCtx128 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem cachedCtx_valid : cachedCtx.val.Valid := by rw [cachedCtx.property]; exact mkCtx128_valid
def rng (fuel sr n : ℕ) : SegRes := rangeStep cachedCtx.val fuel sr n
theorem bv {f s n : ℕ} (p : { r : SegRes // r = rng f s n })
    (h1 : 0 < n := by decide) (h2 : n ≤ 2 ^ f := by decide) (h3 : s + n ≤ nRows := by decide) :
    RBlkOk s n p.val := by rw [p.property]; exact rangeStep_valid cachedCtx.val cachedCtx_valid f s n h1 h2 h3
theorem m2 {s1 n1 s2 n2 : ℕ} {a b : SegRes} (t : ℕ)
    (ha : RBlkOk s1 n1 a) (hb : RBlkOk s2 n2 b)
    (h1 : s1 + n1 = s2 := by decide) (h2 : n1 + n2 = t := by decide) :
    RBlkOk s1 t (mergeSeg a b n1) := mrg h1 h2 ha hb
def s0 : { r : SegRes // r = rng 4 0 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k0 : RBlkOk 0 8 s0.val := bv s0
def s1 : { r : SegRes // r = rng 4 8 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k1 : RBlkOk 8 8 s1.val := bv s1
def s2 : { r : SegRes // r = rng 4 16 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k2 : RBlkOk 16 8 s2.val := bv s2
def s3 : { r : SegRes // r = rng 4 24 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k3 : RBlkOk 24 8 s3.val := bv s3
def s4 : { r : SegRes // r = rng 4 32 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k4 : RBlkOk 32 8 s4.val := bv s4
def s5 : { r : SegRes // r = rng 4 40 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k5 : RBlkOk 40 8 s5.val := bv s5
def s6 : { r : SegRes // r = rng 4 48 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k6 : RBlkOk 48 8 s6.val := bv s6
def s7 : { r : SegRes // r = rng 4 56 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k7 : RBlkOk 56 8 s7.val := bv s7
def bar_000 : PLift (RBlkOk 0 8 s0.val ∧ RBlkOk 8 8 s1.val ∧ RBlkOk 16 8 s2.val ∧ RBlkOk 24 8 s3.val ∧ RBlkOk 32 8 s4.val ∧ RBlkOk 40 8 s5.val ∧ RBlkOk 48 8 s6.val ∧ RBlkOk 56 8 s7.val) := ⟨⟨k0, k1, k2, k3, k4, k5, k6, k7⟩⟩
def s8 : { r : SegRes // r = rng 4 64 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k8 : RBlkOk 64 8 s8.val := bv s8
def s9 : { r : SegRes // r = rng 4 72 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k9 : RBlkOk 72 8 s9.val := bv s9
def s10 : { r : SegRes // r = rng 4 80 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k10 : RBlkOk 80 8 s10.val := bv s10
def s11 : { r : SegRes // r = rng 4 88 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k11 : RBlkOk 88 8 s11.val := bv s11
def s12 : { r : SegRes // r = rng 4 96 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k12 : RBlkOk 96 8 s12.val := bv s12
def s13 : { r : SegRes // r = rng 4 104 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k13 : RBlkOk 104 8 s13.val := bv s13
def s14 : { r : SegRes // r = rng 4 112 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k14 : RBlkOk 112 8 s14.val := bv s14
def s15 : { r : SegRes // r = rng 4 120 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k15 : RBlkOk 120 8 s15.val := bv s15
def bar_001 : PLift (RBlkOk 64 8 s8.val ∧ RBlkOk 72 8 s9.val ∧ RBlkOk 80 8 s10.val ∧ RBlkOk 88 8 s11.val ∧ RBlkOk 96 8 s12.val ∧ RBlkOk 104 8 s13.val ∧ RBlkOk 112 8 s14.val ∧ RBlkOk 120 8 s15.val) := ⟨⟨k8, k9, k10, k11, k12, k13, k14, k15⟩⟩
def s16 : { r : SegRes // r = rng 4 128 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k16 : RBlkOk 128 8 s16.val := bv s16
def s17 : { r : SegRes // r = rng 4 136 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k17 : RBlkOk 136 8 s17.val := bv s17
def s18 : { r : SegRes // r = rng 4 144 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k18 : RBlkOk 144 8 s18.val := bv s18
def s19 : { r : SegRes // r = rng 4 152 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k19 : RBlkOk 152 8 s19.val := bv s19
def s20 : { r : SegRes // r = rng 4 160 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k20 : RBlkOk 160 8 s20.val := bv s20
def s21 : { r : SegRes // r = rng 4 168 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k21 : RBlkOk 168 8 s21.val := bv s21
def s22 : { r : SegRes // r = rng 4 176 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k22 : RBlkOk 176 8 s22.val := bv s22
def s23 : { r : SegRes // r = rng 4 184 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k23 : RBlkOk 184 8 s23.val := bv s23
def bar_002 : PLift (RBlkOk 128 8 s16.val ∧ RBlkOk 136 8 s17.val ∧ RBlkOk 144 8 s18.val ∧ RBlkOk 152 8 s19.val ∧ RBlkOk 160 8 s20.val ∧ RBlkOk 168 8 s21.val ∧ RBlkOk 176 8 s22.val ∧ RBlkOk 184 8 s23.val) := ⟨⟨k16, k17, k18, k19, k20, k21, k22, k23⟩⟩
def s24 : { r : SegRes // r = rng 4 192 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k24 : RBlkOk 192 8 s24.val := bv s24
def s25 : { r : SegRes // r = rng 4 200 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k25 : RBlkOk 200 8 s25.val := bv s25
def s26 : { r : SegRes // r = rng 4 208 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k26 : RBlkOk 208 8 s26.val := bv s26
def s27 : { r : SegRes // r = rng 4 216 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k27 : RBlkOk 216 8 s27.val := bv s27
def s28 : { r : SegRes // r = rng 4 224 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k28 : RBlkOk 224 8 s28.val := bv s28
def s29 : { r : SegRes // r = rng 4 232 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k29 : RBlkOk 232 8 s29.val := bv s29
def s30 : { r : SegRes // r = rng 4 240 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k30 : RBlkOk 240 8 s30.val := bv s30
def s31 : { r : SegRes // r = rng 4 248 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k31 : RBlkOk 248 8 s31.val := bv s31
def bar_003 : PLift (RBlkOk 192 8 s24.val ∧ RBlkOk 200 8 s25.val ∧ RBlkOk 208 8 s26.val ∧ RBlkOk 216 8 s27.val ∧ RBlkOk 224 8 s28.val ∧ RBlkOk 232 8 s29.val ∧ RBlkOk 240 8 s30.val ∧ RBlkOk 248 8 s31.val) := ⟨⟨k24, k25, k26, k27, k28, k29, k30, k31⟩⟩
def s32 : { r : SegRes // r = rng 4 256 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k32 : RBlkOk 256 8 s32.val := bv s32
def s33 : { r : SegRes // r = rng 4 264 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k33 : RBlkOk 264 8 s33.val := bv s33
def s34 : { r : SegRes // r = rng 4 272 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k34 : RBlkOk 272 8 s34.val := bv s34
def s35 : { r : SegRes // r = rng 4 280 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k35 : RBlkOk 280 8 s35.val := bv s35
def s36 : { r : SegRes // r = rng 4 288 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k36 : RBlkOk 288 8 s36.val := bv s36
def s37 : { r : SegRes // r = rng 4 296 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k37 : RBlkOk 296 8 s37.val := bv s37
def s38 : { r : SegRes // r = rng 4 304 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k38 : RBlkOk 304 8 s38.val := bv s38
def s39 : { r : SegRes // r = rng 4 312 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k39 : RBlkOk 312 8 s39.val := bv s39
def bar_004 : PLift (RBlkOk 256 8 s32.val ∧ RBlkOk 264 8 s33.val ∧ RBlkOk 272 8 s34.val ∧ RBlkOk 280 8 s35.val ∧ RBlkOk 288 8 s36.val ∧ RBlkOk 296 8 s37.val ∧ RBlkOk 304 8 s38.val ∧ RBlkOk 312 8 s39.val) := ⟨⟨k32, k33, k34, k35, k36, k37, k38, k39⟩⟩
def s40 : { r : SegRes // r = rng 4 320 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k40 : RBlkOk 320 8 s40.val := bv s40
def s41 : { r : SegRes // r = rng 4 328 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k41 : RBlkOk 328 8 s41.val := bv s41
def s42 : { r : SegRes // r = rng 4 336 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k42 : RBlkOk 336 8 s42.val := bv s42
def s43 : { r : SegRes // r = rng 4 344 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k43 : RBlkOk 344 8 s43.val := bv s43
def s44 : { r : SegRes // r = rng 4 352 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k44 : RBlkOk 352 8 s44.val := bv s44
def s45 : { r : SegRes // r = rng 4 360 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k45 : RBlkOk 360 8 s45.val := bv s45
def s46 : { r : SegRes // r = rng 4 368 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k46 : RBlkOk 368 8 s46.val := bv s46
def s47 : { r : SegRes // r = rng 4 376 8 } := by refine ⟨?v, ?c⟩; case c => conv => rhs; reduce
theorem k47 : RBlkOk 376 8 s47.val := bv s47
end T784G4.Stage1

end
