import Mathlib
import Main
import Conjectures.Goldbach.LiLiuSquareRootExceptionalSet
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi

/- Balanced rough Goldbach representations on a dyadic interval. -/

namespace BalancedRoughProof

open Finset ArithmeticFunction MeasureTheory AddCircle Filter
open GoldbachDensity GoldbachDensityCircle GoldbachSquareRootLog
open scoped Topology

noncomputable section

/- The coefficient of the dilated, exponentially damped product is a weighted additive convolution. -/
private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev CircleOne := AddCircle (1 : ℝ)
abbrev F (y : ℝ) := positiveFrequencySeries (mangoldtWeight y)
abbrev V (y : ℝ) (Q : ℕ) := arcModel y Q Q (majorProfile y)

def T (r n : ℕ) : ℝ :=
  ∑ p ∈ range (n + 1), if r ∣ n - p then
    vonMangoldt p * vonMangoldt ((n - p) / r) else 0

private def sparse (w : ℕ → ℂ) (r k : ℕ) : ℂ :=
  if r ∣ k then w (k / r) else 0

private theorem sparse_at (w : ℕ → ℂ) {r : ℕ} (hr : 0 < r) (b : ℕ) :
    sparse w r (r * b) = w b := by
  simp [sparse, Nat.mul_div_cancel_left _ hr]

private theorem sparse_off (w : ℕ → ℂ) (r k : ℕ)
    (hk : k ∉ Set.range (fun b : ℕ => r * b)) : sparse w r k = 0 := by
  exact ite_eq_right (fun ⟨b, hb⟩ => hk ⟨b, hb.symm⟩)

private theorem sparse_summable {w : ℕ → ℂ} (hw : Summable (fun b => ‖w b‖))
    {r : ℕ} (hr : 0 < r) : Summable (fun k => ‖sparse w r k‖) := by
  have hi : Function.Injective (fun b : ℕ => r * b) := fun _ _ => Nat.eq_of_mul_eq_mul_left hr
  apply (hi.summable_iff (fun k hk => by simp [sparse_off w r k hk])).mp
  simpa only [Function.comp_def, sparse_at w hr] using hw

private theorem sparse_series (w : ℕ → ℂ) {r : ℕ} (hr : 0 < r) (t : CircleOne) :
    positiveFrequencySeries (sparse w r) t = positiveFrequencySeries w (r • t) := by
  have hi : Function.Injective (fun b : ℕ => r * b) := fun _ _ => Nat.eq_of_mul_eq_mul_left hr
  unfold positiveFrequencySeries
  rw [← hi.tsum_eq (f := fun k : ℕ => sparse w r k * fourier (k : ℤ) t)
    (Function.support_subset_iff'.mpr fun k hk => by simp [sparse_off w r k hk])]
  apply tsum_congr
  intro b
  rw [sparse_at w hr]
  congr 1
  simp only [fourier_apply, natCast_zsmul, smul_smul, Nat.mul_comm r b]

private theorem series_product {w z : ℕ → ℂ}
    (hw : Summable (fun n => ‖w n‖)) (hz : Summable (fun n => ‖z n‖)) (k : ℕ) :
    fourierCoeff (fun t : CircleOne => positiveFrequencySeries w t *
      positiveFrequencySeries z t) (k : ℤ) = ∑ j ∈ range (k + 1), w j * z (k-j) := by
  let b := fun n => ∑ j ∈ range (n+1), w j * z (n-j)
  have hb : Summable (fun n => ‖b n‖) := summable_norm_sum_mul_range_of_summable_norm hw hz
  have hf : (fun t : CircleOne => positiveFrequencySeries w t * positiveFrequencySeries z t) =
      positiveFrequencySeries b := by
    funext t
    let a := fun n : ℕ => w n * fourier (n : ℤ) t
    let c := fun n : ℕ => z n * fourier (n : ℤ) t
    have ha : Summable (fun n => ‖a n‖) := by simpa [a] using hw
    have hc : Summable (fun n => ‖c n‖) := by simpa [c] using hz
    change (∑' n : ℕ, a n) * (∑' n : ℕ, c n) = _
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha hc]
    apply tsum_congr
    intro n
    dsimp only [b,positiveFrequencySeries]
    rw [sum_mul]
    apply sum_congr rfl
    intro j hj
    have he : (j:ℤ) + (↑(n-j):ℤ) = n := by have := mem_range.mp hj; omega
    rw [← he, fourier_add]
    dsimp only [a,c]
    ring
  rw [hf, series_coefficient_nat hb]

theorem shifted_coefficient {y : ℝ} {r : ℕ} (hy : 1 ≤ y) (hr : 0 < r)
    (hyr : 1 ≤ y / r) (n : ℕ) :
    fourierCoeff (fun t : CircleOne => F y t * F (y / r) (r • t)) (n : ℤ) =
      ((Real.exp (-(n:ℝ) / y) * T r n : ℝ) : ℂ) := by
  simp_rw [← sparse_series (mangoldtWeight (y / r)) hr]
  rw [series_product (mangoldtWeight_summable hy)
    (sparse_summable (mangoldtWeight_summable hyr) hr), T, mul_sum]
  push_cast
  apply sum_congr rfl
  intro p hp
  by_cases hd : r ∣ n - p
  · have hpn : p ≤ n := by have := mem_range.mp hp; omega
    have hmul : (r:ℝ) * ((n-p)/r : ℕ) = (n:ℝ)-p := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hd, Nat.cast_sub hpn]
    have hrr : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have he : Real.exp (-(p:ℝ)/y) * Real.exp (-(((n-p)/r : ℕ):ℝ)/(y/r)) =
        Real.exp (-(n:ℝ)/y) := by
      rw [← Real.exp_add]
      congr 1
      field_simp
      linarith only [hmul]
    simp only [sparse, hd, ite_true, mangoldtWeight]
    push_cast
    have hc := congrArg Complex.ofReal he
    push_cast at hc
    rw [← hc]
    ring
  · simp [sparse, hd]

theorem model_shift {y b : ℝ} {r q : ℕ} (hr : 0 < r) :
    majorProfile (y / r) q (r * b) = (r:ℂ)⁻¹ * majorProfile y q b := by
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  unfold majorProfile
  push_cast
  rw [inv_div]
  have he : (r:ℂ) / (y:ℂ) - 2 * Real.pi * ((r:ℂ) * b) * Complex.I =
      (r:ℂ) * ((y:ℂ)⁻¹ - 2 * Real.pi * b * Complex.I) := by ring
  rw [he]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem circle_dilate {i : ℕ × ℕ} {b : ℝ} {t : CircleOne}
    (ht : ((b + arcCenter i : ℝ) : CircleOne) = t) (r : ℕ) :
    (((r:ℝ) * b + arcCenter (i.1, r * i.2) : ℝ) : CircleOne) = r • t := by
  rw [← ht, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  congr 1
  simp only [arcCenter, Nat.cast_mul]
  ring

/- On each retained major arc the dilated series can use the same rational denominator. This gives a common model for all eligible shifts. -/
/- The logarithmic totient and model energy estimates follow GoldbachSquareRootLog. -/
private theorem one_le_logScale {X : ℝ} (hX : 1 ≤ X) : 1 ≤ logScale X := by
  unfold logScale
  linarith [Real.log_nonneg hX]

private theorem totient_ratio_log {X : ℝ} {q : ℕ} (hX : 1 ≤ X) (hq : 0 < q)
    (hqx : (q : ℝ) ≤ X) : (q : ℝ) / q.totient ≤ 2 * logScale X := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hl₂ : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlx := Real.log_nonneg hX
  have hlog : Real.log q / Real.log 2 ≤ 2 * Real.log X := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    nlinarith only [Real.log_le_log hq0 hqx,
      mul_nonneg hlx (show 0 ≤ Real.log 2 - 1 / 2 by linarith)]
  have hr := Conjectures.Goldbach.DeepThreeQuartersFromFareyError_aux.totient_ratio_le q hq
  unfold logScale
  linarith

private theorem sum_inv_totient_log {Q : ℕ} {X : ℝ} (hX : 1 ≤ X) (hQ : (Q : ℝ) ≤ X) :
    ∑ q ∈ Icc 1 Q, (q.totient : ℝ)⁻¹ ≤ 2 * (logScale X) ^ 2 := by
  have hg := one_le_logScale hX
  have hh : ∑ q ∈ Icc 1 Q, (q : ℝ)⁻¹ ≤ logScale X := by
    have h := harmonic_le_one_add_log Q
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
    by_cases h0 : Q = 0
    · simp [h0, zero_le_one.trans hg]
    · have hq : (0 : ℝ) < Q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      exact h.trans (by unfold logScale; linarith [Real.log_le_log hq hQ])
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, (2 * logScale X) * (q : ℝ)⁻¹ := by
      refine sum_le_sum fun q hq => ?_
      have hq0 := (mem_Icc.mp hq).1
      have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
      have hqx := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans hQ
      rw [← div_eq_mul_inv, le_div_iff₀ hqR]
      simpa only [div_eq_mul_inv, mul_comm] using totient_ratio_log hX hq0 hqx
    _ = (2 * logScale X) * ∑ q ∈ Icc 1 Q, (q : ℝ)⁻¹ := (mul_sum ..).symm
    _ ≤ (2 * logScale X) * logScale X :=
      mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) (zero_le_one.trans hg))
    _ = _ := by ring

private theorem major_model_energy_log {X P : ℝ} {Q : ℕ} (hX : 1 ≤ X) (hp : 0 ≤ P)
    (hq : (Q : ℝ) ≤ X) (hsep : 2 * P * Q < X) :
    (∫ t, ‖arcModel X P Q (majorProfile X) t‖ ^ 2 ∂haarAddCircle) ≤
      (2 * Real.pi) * X * (logScale X) ^ 2 := by
  have hX0 := zero_lt_one.trans_le hX
  rw [arcModel_energy X P Q _ (majorProfile_continuous hX0) hX0 hp hsep, sum_arcIndices]
  apply le_trans (b := ∑ q ∈ Icc 1 Q, (Real.pi * X) * (q.totient : ℝ)⁻¹)
  · apply sum_le_sum
    intro q hq
    have hq0 : 0 < q := (mem_Icc.mp hq).1
    have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)
    have hcard : ((range q).filter (fun a => a.Coprime q)).card = q.totient := by
      simpa only [Nat.coprime_comm] using (Nat.totient_eq_card_coprime q).symm
    simp only [sum_const, nsmul_eq_mul, hcard]
    have h := majorProfile_interval_energy hX0 hq0 (h := arcWidth X P q)
      (div_nonneg hp (mul_nonneg (Nat.cast_nonneg _) hX0.le))
    apply (mul_le_mul_of_nonneg_left h hφ.le).trans_eq
    field_simp
  · rw [← mul_sum]
    calc
      _ ≤ (Real.pi * X) * (2 * (logScale X) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_inv_totient_log hX hq) (by positivity)
      _ = _ := by ring

def cut (y : ℝ) : ℕ := ⌊Real.sqrt (Real.sqrt y)⌋₊

theorem cut_le_root {y : ℝ} : (cut y : ℝ) ≤ Real.sqrt (Real.sqrt y) :=
  Nat.floor_le (Real.sqrt_nonneg _)

theorem root_eq_fourth {y : ℝ} (hy : 0 ≤ y) :
    Real.sqrt (Real.sqrt y) = y ^ (1/4:ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hy]
  norm_num

theorem cut_facts {y : ℝ} (hy : 256 ≤ y) :
    let Q := cut y
    let M := ⌊Real.sqrt y⌋₊
    0 < Q ∧ Q ≤ M ∧ 2 * (Q:ℝ) * Q < y ∧
      1 / ((M:ℝ) + 1) ≤ 2 / Real.sqrt y ∧ (Q:ℝ)/y ≤ 2 / Real.sqrt y ∧
      y / Q ≤ 2 * y^(3/4:ℝ) ∧ y^(1/4:ℝ) ≤ 2 * Q := by
  dsimp only
  let s := Real.sqrt y
  let t := Real.sqrt s
  have hy' : 0 < y := by linarith
  have hs : s^2 = y := Real.sq_sqrt hy'.le
  have ht : t^2 = s := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : 16 ≤ s := (Real.le_sqrt (by norm_num) hy'.le).mpr (by linarith)
  have ht4 : 4 ≤ t := (Real.le_sqrt (by norm_num) (Real.sqrt_nonneg y)).mpr (by linarith)
  have hQ : (cut y : ℝ) ≤ t := cut_le_root
  have htQ : t < (cut y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq : 0 < cut y := Nat.cast_pos.mp (by linarith : (0:ℝ) < cut y)
  have hsM : s < (⌊s⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  have hqs : (cut y:ℝ) ≤ s := hQ.trans (by nlinarith [sq_nonneg (t-1)])
  have hq2 : (cut y : ℝ)^2 ≤ t^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 2
  have hpow : t = y^(1/4:ℝ) := root_eq_fourth hy'.le
  have hmul : y ^ (3/4:ℝ) * t = y := by
    rw [hpow, ← Real.rpow_add hy']; norm_num
  refine ⟨hq, Nat.le_floor hqs, by nlinarith [sq_nonneg (s-2)], ?_, ?_, ?_, ?_⟩
  · apply (div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hy')).mpr
    linarith
  · apply (div_le_div_iff₀ hy' (Real.sqrt_pos.mpr hy')).mpr
    change (cut y:ℝ) * s ≤ 2*y
    nlinarith only [mul_le_mul_of_nonneg_right hqs (Real.sqrt_nonneg y), hs, hy'.le]
  · apply (div_le_iff₀ (Nat.cast_pos.mpr hq : (0:ℝ)<cut y)).mpr
    nlinarith only [hmul, mul_le_mul_of_nonneg_left
      (show t ≤ 2*(cut y:ℝ) by linarith) (Real.rpow_nonneg hy'.le (3/4:ℝ))]
  · rw [← hpow]; linarith

def LocalBound (C : ℝ) : Prop :=
  ∀ (y : ℝ) (i : ℕ × ℕ) (b : ℝ), 256 ≤ y → 0 < i.1 → i.2.Coprime i.1 →
    (i.1:ℝ) ≤ Real.sqrt y → |b| ≤ (2 / Real.sqrt y) / i.1 →
    ‖F y ((b + arcCenter i : ℝ) : CircleOne) - majorProfile y i.1 b‖ ≤
      C * y^(3/4:ℝ) * logScale y

theorem has_local_bound : ∃ C : ℝ, 0 < C ∧ LocalBound C :=
  rational_arc_log LFunction_eq_zero_re

private theorem uniform_error {C y : ℝ} (hC : LocalBound C) (hy : 256 ≤ y)
    (t : CircleOne) :
    ‖F y t - V y (cut y) t‖ ≤ (C+4) * y^(3/4:ℝ) * logScale y := by
  obtain ⟨hq,hqm,hsep,hdir,hwidth,hsize,_⟩ := cut_facts hy
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hlog := one_le_logScale hy1
  have hs : Real.sqrt y ≤ y := Real.sqrt_le_self_iff.mpr (Or.inr hy1)
  have h := global_error_of_rational_approximations (F y) (majorProfile y)
    hy0 (Nat.cast_nonneg _) hsep (hq.trans_le hqm) hqm hdir hwidth
    (show 0 ≤ 4 * y^(3/4:ℝ) * logScale y by positivity)
    (A := C*y^(3/4:ℝ)*logScale y)
    (fun i hi b hb => by
      obtain ⟨hip,him,_,hcop⟩ := mem_majorArcIndices.mp hi
      exact hC y i b hy hip hcop ((Nat.cast_le.mpr him).trans
        (Nat.floor_le (Real.sqrt_nonneg _))) hb)
    (fun i hi b _ hminor => by
      obtain ⟨hip,him,_,_⟩ := mem_majorArcIndices.mp hi
      have hiy := ((Nat.cast_le.mpr him).trans (Nat.floor_le (Real.sqrt_nonneg y))).trans hs
      exact (minor_profile_le_ratio hy0 hip hq hminor).trans
        ((mul_le_mul (totient_ratio_log hy1 hip hiy) hsize (by positivity) (by positivity)).trans_eq
          (by ring))) t
  exact h.trans_eq (by ring)

private theorem local_shift_error {C y : ℝ} (hC : LocalBound C) (hc : 0 < C)
    (hy : 65536 ≤ y) {r : ℕ} (hr : 0 < r) (hrs : (r:ℝ) ≤ Real.sqrt y)
    (hcq : r = 1 ∨ r.Prime ∧ cut y < r) (t : CircleOne) (hV : V y (cut y) t ≠ 0) :
    ‖F (y/r) (r • t) - (r:ℂ)⁻¹ * V y (cut y) t‖ ≤
      C * (y/r)^(3/4:ℝ) * logScale y := by
  have hy0 : 0 < y := by linarith
  have hr0 : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hs : 256 ≤ Real.sqrt y := (Real.le_sqrt (by norm_num) hy0.le).mpr (by linarith)
  have hsy : Real.sqrt y ≤ y/r := by
    apply (le_div_iff₀ hr0).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hrs (Real.sqrt_nonneg y),Real.sq_sqrt hy0.le]
  have hyr := hs.trans hsy
  obtain ⟨_,_,hsep,_,_,_,_⟩ := cut_facts (by linarith : 256 ≤ y)
  obtain ⟨i,hi,hm⟩ : ∃ i ∈ majorArcIndices (cut y),
      |arcCoordinate i t| ≤ arcWidth y (cut y) i.1 := by
    by_contra! h
    exact hV (arcModel_eq_zero_of_not_mem (majorProfile y) t h)
  obtain ⟨hi0,hiQ,_,hic⟩ := mem_majorArcIndices.mp hi
  have hic' : (r*i.2).Coprime i.1 := by
    rcases hcq with rfl | ⟨hpri,hlt⟩
    · simpa only [one_mul] using hic
    · exact Nat.Coprime.mul_left ((hpri.coprime_iff_not_dvd).mpr
        (fun hd => (Nat.not_le_of_gt (hiQ.trans_lt hlt)) (Nat.le_of_dvd hi0 hd))) hic
  let b := arcCoordinate i t
  have hQs := (cut_le_root (y := y)).trans (Real.sqrt_le_sqrt hsy)
  have hiR : 0 < (i.1:ℝ) := Nat.cast_pos.mpr hi0
  have hb : |(r:ℝ)*b| ≤ (2 / Real.sqrt (y/r))/i.1 := by
    rw [abs_mul, abs_of_pos hr0]
    calc
      _ ≤ (r:ℝ) * ((cut y:ℝ)/(i.1*y)) := mul_le_mul_of_nonneg_left hm hr0.le
      _ = ((cut y:ℝ)/(y/r))/i.1 := by field_simp
      _ ≤ (Real.sqrt (y/r)/(y/r))/i.1 := by gcongr
      _ = (1/Real.sqrt (y/r))/i.1 := by rw [Real.sqrt_div_self', one_div]
      _ ≤ _ := by gcongr; norm_num
  have hh := hC (y/r) (i.1, r*i.2) (r*b) hyr hi0 hic'
    ((Nat.cast_le.mpr hiQ).trans hQs) hb
  rw [circle_dilate (lift_arcCoordinate i t) r, model_shift (b := b) hr] at hh
  rw [V, arcModel_eq_of_mem (majorProfile y) hy0 (Nat.cast_nonneg _) hsep t hi hm]
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add_left (Real.log_le_log (by positivity) (div_le_self hy0.le hr1)) 2

private theorem mixed_bessel (E : Finset ℕ) (f g v : CircleOne → ℂ) (c : ℂ) {A B : ℝ}
    (hf : MemLp f 2 haarAddCircle) (hg : MemLp g 2 haarAddCircle)
    (hv : MemLp v 2 haarAddCircle) (hA : ∀ t, ‖f t - v t‖ ≤ A)
    (hB : ∀ t, v t ≠ 0 → ‖g t - c * v t‖ ≤ B) :
    ∑ n ∈ E, ‖fourierCoeff (fun t => f t * g t) (n:ℤ) -
      c * fourierCoeff (fun t => (v t)^2) (n:ℤ)‖^2 ≤
      2 * (A^2 * (∫ t, ‖g t‖^2 ∂haarAddCircle) +
        B^2 * (∫ t, ‖v t‖^2 ∂haarAddCircle)) := by
  let d := fun t => (f t - v t) * g t
  let e := fun t => (g t - c * v t) * v t
  have hd (t) : ‖d t‖ ≤ A * ‖g t‖ := by
    rw [show d t = _ from rfl, norm_mul]
    exact mul_le_mul_of_nonneg_right (hA t) (norm_nonneg _)
  have he (t) : ‖e t‖ ≤ B * ‖v t‖ := by
    by_cases ht : v t = 0
    · simp [e, ht]
    · rw [show e t = _ from rfl, norm_mul]
      exact mul_le_mul_of_nonneg_right (hB t ht) (norm_nonneg _)
  have hd' : MemLp d 2 haarAddCircle := hg.of_le_mul
    ((hf.aestronglyMeasurable.sub hv.aestronglyMeasurable).mul hg.aestronglyMeasurable)
    (Eventually.of_forall hd)
  have he' : MemLp e 2 haarAddCircle := hv.of_le_mul
    ((hg.aestronglyMeasurable.sub (hv.aestronglyMeasurable.const_mul c)).mul hv.aestronglyMeasurable)
    (Eventually.of_forall he)
  have hde := hd'.add he'
  have hfg : Integrable (fun t => f t * g t) haarAddCircle :=
    memLp_one_iff_integrable.mp (hf.fun_mul hg)
  have hvv : Integrable (fun t => (v t)^2) haarAddCircle := by
    simpa only [pow_two] using (memLp_one_iff_integrable.mp (hv.fun_mul hv))
  have hcoeff (n : ℤ) : fourierCoeff (d + e) n =
      fourierCoeff (fun t => f t * g t) n - c * fourierCoeff (fun t => (v t)^2) n := by
    rw [← fourierCoeff.const_mul]
    have hh : d + e = fun t => f t*g t - c*(v t)^2 := by
      funext t; simp only [Pi.add_apply,d,e]; ring
    rw [hh]
    simp only [fourierCoeff,smul_sub]
    exact integral_sub (hfg.fourier_smul _) ((hvv.const_mul c).fourier_smul _)
  simp_rw [← hcoeff]
  apply (nat_fourier_bessel E _ hde).trans
  have hgg := hg.norm.integrable_sq
  have hvv' := hv.norm.integrable_sq
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hgg.const_mul (A^2)) (hvv'.const_mul (B^2)), ← integral_const_mul]
  apply integral_mono hde.norm.integrable_sq (((hgg.const_mul _).add (hvv'.const_mul _)).const_mul _)
  intro t
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (d t) (e t)) 2
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hd t) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (he t) 2
  change ‖d t + e t‖^2 ≤ 2 * (A^2 * ‖g t‖^2 + B^2 * ‖v t‖^2)
  nlinarith only [h,h₁,h₂,sq_nonneg (‖d t‖ - ‖e t‖)]

def model (y : ℝ) (n : ℕ) : ℝ :=
  Real.exp ((n:ℝ)/y) * (majorArcCoefficient y (cut y) n).re

private theorem scale_square {x : ℝ} (hx : 0 ≤ x) :
    (x^(3/4:ℝ))^2 = x * Real.sqrt x := by
  rw [← Real.rpow_mul_natCast hx, Real.sqrt_eq_rpow, ← Real.rpow_one x]
  simp only [Real.rpow_one]
  rw [show (3/4:ℝ) * (2:ℕ) = 1 + 1/2 by norm_num,
    Real.rpow_add' hx (by norm_num), Real.rpow_one]

theorem shifted_mean_square :
    ∃ K : ℝ, 0 < K ∧ ∀ {y : ℝ} (E : Finset ℕ) {r : ℕ}, 65536 ≤ y →
      0 < r → (r:ℝ) ≤ Real.sqrt y → (r = 1 ∨ r.Prime ∧ cut y < r) →
      (∀ n ∈ E, (n:ℝ) ≤ y) →
      ∑ n ∈ E, |T r n - model y n / r|^2 ≤
        K * (y^(5/2:ℝ) / r) * (logScale y)^4 := by
  obtain ⟨C,hC,hloc⟩ := has_local_bound
  let A := C+4
  let K := Real.exp 1 ^ 2 * (4*A^2 + 4*Real.pi*C^2)
  refine ⟨K, by dsimp [K,A]; positivity, ?_⟩
  intro y E r hy hr hrs hcop hEy
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hr0 : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hyr1 : 1 ≤ y/r := (le_div_iff₀ hr0).mpr (by
    simpa only [one_mul] using hrs.trans (Real.sqrt_le_self_iff.mpr (Or.inr hy1)))
  have hyr : y/r ≤ y := div_le_self hy0.le hr1
  have hlog := one_le_logScale hy1
  have hlog' := one_le_logScale hyr1
  have hl : logScale (y/r) ≤ logScale y :=
    (add_le_add_left (Real.log_le_log (by positivity) hyr) 2)
  obtain ⟨_,hqm,hsep,_,_,_,_⟩ := cut_facts (by linarith : 256 ≤ y)
  have hqy := ((Nat.cast_le.mpr hqm).trans (Nat.floor_le (Real.sqrt_nonneg y))).trans
    (Real.sqrt_le_self_iff.mpr (Or.inr hy1))
  let z := y/r
  let L := logScale y
  let g := fun t : CircleOne => F z (r • t)
  have hF := series_continuous (mangoldtWeight_summable hy1)
  have hG := series_continuous (mangoldtWeight_summable hyr1)
  have hcG : Continuous g := hG.comp (continuous_id.nsmul r)
  have hg : MemLp g 2 haarAddCircle :=
    hcG.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmp : MeasurePreserving (fun t : CircleOne => r • t) haarAddCircle haarAddCircle := by
    simpa only [natCast_zsmul] using
      (Measure.measurePreserving_zsmul (G := CircleOne) haarAddCircle (n := (r:ℤ)) (by omega))
  have heg : (∫ t, ‖g t‖^2 ∂haarAddCircle) ≤ 2 * z * L^2 := by
    have hmeas : AEStronglyMeasurable (fun t : CircleOne => ‖F z t‖^2) haarAddCircle :=
      (hG.norm.pow 2).aestronglyMeasurable
    have heq : (∫ t, ‖g t‖^2 ∂haarAddCircle) = ∫ t, ‖F z t‖^2 ∂haarAddCircle := by
      conv_rhs => rw [← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hmeas)).symm
    rw [heq]
    apply (mangoldt_series_energy hyr1).trans
    change (logScale z)^2 * (z+1) ≤ 2*z*L^2
    have hl2 := pow_le_pow_left₀ (by linarith : 0 ≤ logScale (y/r)) hl 2
    change (logScale z)^2 ≤ L^2 at hl2
    nlinarith only [mul_le_mul_of_nonneg_right hl2 (show 0 ≤ z+1 by dsimp [z]; positivity),
      mul_nonneg (show 0≤z-1 from sub_nonneg.mpr hyr1) (sq_nonneg L)]
  have hev := major_model_energy_log hy1 (Nat.cast_nonneg (cut y)) hqy hsep
  have h := mixed_bessel E (F y) g (V y (cut y)) (r:ℂ)⁻¹
    (hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hg
    (arcModel_memLp y (cut y) (cut y) _ (majorProfile_continuous hy0) 2)
    (uniform_error hloc (by linarith : 256 ≤ y))
    (local_shift_error hloc hC hy hr hrs hcop)
  let err := fun n : ℕ => fourierCoeff (fun t : CircleOne => F y t * g t) (n:ℤ) -
    (r:ℂ)⁻¹ * fourierCoeff (fun t => (V y (cut y) t)^2) (n:ℤ)
  have hp (n : ℕ) (hn : n ∈ E) : |T r n - model y n/r| ≤ Real.exp 1 * ‖err n‖ := by
    have hform : (err n).re = Real.exp (-(n:ℝ)/y) * T r n -
        (majorArcCoefficient y (cut y) n).re / r := by
      simp only [err,g,z,shifted_coefficient hy1 hr hyr1,
        arcModel_coeff_eq_majorArcCoefficient (cut y) n hy0 hsep (majorProfile_continuous hy0),
        Complex.sub_re, Complex.ofReal_re]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      ring
    have hcancel : Real.exp ((n:ℝ)/y) * Real.exp (-(n:ℝ)/y) = 1 := by
      rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
    have heq : T r n - model y n/r = Real.exp ((n:ℝ)/y) * (err n).re := by
      rw [hform,model]; linear_combination -(T r n) * hcancel
    rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr ((div_le_one hy0).mpr (hEy n hn)))
      (Complex.abs_re_le_norm _) (abs_nonneg _) (Real.exp_pos _).le
  have hfin : (∑ n ∈ E, |T r n - model y n/r|^2) ≤
      Real.exp 1 ^ 2 * ∑ n ∈ E, ‖err n‖^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (hp n hn) 2
  have hys : y^(5/2:ℝ) = y*y*Real.sqrt y := by
    rw [Real.sqrt_eq_rpow, ← sq, ← Real.rpow_two, ← Real.rpow_add hy0]; norm_num
  have hzrt : Real.sqrt z ≤ Real.sqrt y := Real.sqrt_le_sqrt hyr
  have hc1 : (A*y^(3/4:ℝ)*L)^2 * (2*z*L^2) =
      2*A^2*(y^(5/2:ℝ)/r)*L^4 := by
    simp only [mul_pow,scale_square hy0.le,hys,z]; ring
  have hc2 : (C*z^(3/4:ℝ)*L)^2 * (2*Real.pi*y*L^2) ≤
      2*Real.pi*C^2*(y^(5/2:ℝ)/r)*L^4 := by
    simp only [mul_pow,scale_square (show 0≤z by dsimp [z]; positivity),hys]
    calc
      _ = (2*Real.pi*C^2*L^4*z*y) * Real.sqrt z := by ring
      _ ≤ (2*Real.pi*C^2*L^4*z*y) * Real.sqrt y := by gcongr
      _ = _ := by dsimp [z]; ring
  refine hfin.trans ((mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
    ((mul_le_mul_of_nonneg_left heg (sq_nonneg _)).trans_eq hc1)
    ((mul_le_mul_of_nonneg_left hev (sq_nonneg _)).trans hc2)) (by norm_num : (0:ℝ)≤2))
    (sq_nonneg (Real.exp 1))).trans_eq
  dsimp only [K,A,L]; ring

/- Extend the finite Euler product beyond all prime factors of the target, then bound the denominator tail by the weighted Euler estimate. -/
def twin : ℝ :=
  ∏' p : Nat.Primes, if 2 < p.1 then 1 - 1 / ((p.1:ℝ) - 1)^2 else 1

def divFactor (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1) / ((p:ℝ)-2)

def H (n : ℕ) : ℝ := twin * divFactor n * n / (Real.log n)^2

private def baseFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1

private theorem base_range (p : ℕ) : 0 ≤ baseFactor p ∧ baseFactor p ≤ 1 := by
  unfold baseFactor
  split_ifs with h
  · have hp : 3 ≤ (p:ℝ) := by exact_mod_cast h.2
    have hden : 1 ≤ ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-3)]
    exact ⟨sub_nonneg.mpr ((div_le_one (by linarith)).mpr hden),
      sub_le_self _ (by positivity)⟩
  · norm_num

private theorem twin_le_base (M : ℕ) : twin ≤ ∏ p ∈ primesThrough M, baseFactor p := by
  let f := fun s : Finset ℕ => ∏ p ∈ s, baseFactor p
  have ha : Antitone f := fun _ _ hs => prod_le_prod_of_subset_of_le_one₀ hs
    (fun p _ => (base_range p).1) (fun p _ _ => (base_range p).2)
  have hb : BddBelow (Set.range f) := ⟨0, fun _ ⟨s,hs⟩ => hs ▸ prod_nonneg (fun p _ => (base_range p).1)⟩
  have hprod : HasProd baseFactor (⨅ s, f s) := tendsto_atTop_ciInf ha hb
  have hsub := (Subtype.val_injective (p := Nat.Prime)).hasProd_iff
    (f := baseFactor) (a := ⨅ s, f s) (fun p hp => by
      have hnp : ¬ p.Prime := fun h => hp ⟨⟨p,h⟩,rfl⟩
      simp [baseFactor,hnp])
  have he : twin = ⨅ s, f s := by
    have hh := (hsub.mpr hprod).tprod_eq
    simpa only [twin,Nat.Primes,Function.comp_def,baseFactor,Subtype.property,true_and] using hh
  rw [he]
  exact ciInf_le hb (primesThrough M)

theorem divFactor_nonneg (n : ℕ) : 0 ≤ divFactor n := by
  apply prod_nonneg
  intro p hp
  have hh : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  exact div_nonneg (by linarith) (by linarith)

theorem H_nonneg (n : ℕ) : 0 ≤ H n := by
  have ht : 0 ≤ twin := tprod_nonneg (fun p : Nat.Primes => by
    simpa [baseFactor,p.property] using (base_range p.val).1)
  exact div_nonneg (mul_nonneg (mul_nonneg ht (divFactor_nonneg n)) (Nat.cast_nonneg _)) (sq_nonneg _)

private theorem singular_ge {n M : ℕ} (hn : 0 < n) (he : Even n) (hM : 2 ≤ M) (hnM : n ≤ M) :
    2*twin*divFactor n ≤ ∏ p ∈ primesThrough M, (1+localTerm n p) := by
  let S := primesThrough M
  let d := fun p : ℕ => if 2 < p ∧ p ∣ n then ((p:ℝ)-1)/((p:ℝ)-2) else 1
  have hfac (p : ℕ) (hp : p ∈ S) :
      1 + localTerm n p = (if p = 2 then (2:ℝ) else 1) * baseFactor p * d p := by
    have hp' := (mem_filter.mp hp).2
    by_cases hp2 : p = 2
    · subst p
      norm_num [d,baseFactor,localTerm,even_iff_two_dvd.mp he]
    have hgt : 2 < p := lt_of_le_of_ne hp'.two_le (Ne.symm hp2)
    have hpr : (2:ℝ) < p := by exact_mod_cast hgt
    by_cases hdiv : p ∣ n
    · simp only [hp2,ite_false,one_mul,baseFactor,hp',hgt,and_self,ite_true,d,hdiv,localTerm]
      field_simp [show (p:ℝ)-2 ≠ 0 by linarith, show (p:ℝ)-1 ≠ 0 by linarith]
      ring
    · simp [baseFactor,d,localTerm,hp2,hp',hgt,hdiv]; ring
  have h2 : 2 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_two⟩
  have hd : (∏ p ∈ S, d p) = divFactor n := by
    simp only [d, ← prod_filter,divFactor]
    congr 1
    ext p
    simp only [S,primesThrough,mem_filter,mem_range,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_,h⟩,hp,hdv⟩; exact ⟨⟨h,hdv,hn.ne'⟩,hp⟩
    · rintro ⟨⟨h,hdv,_⟩,hp⟩
      exact ⟨⟨by have := Nat.le_of_dvd hn hdv; omega,h⟩,hp,hdv⟩
  change _ ≤ ∏ p ∈ S, _
  rw [prod_congr rfl hfac,prod_mul_distrib,prod_mul_distrib,hd]
  simp only [prod_ite_eq',h2,ite_true]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (twin_le_base M) (by norm_num))
    (divFactor_nonneg n)

private theorem extended_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n M Q : ℕ}, 0 < n → 0 < Q → Q ≤ M →
      |(∏ p ∈ primesThrough M, (1+localTerm n p)) - truncatedSingular n Q| ≤
        B*(n:ℝ)^ε / Real.sqrt Q := by
  obtain ⟨B,hB,hbound⟩ := weighted_euler_bound hε
  refine ⟨B,hB,?_⟩
  intro n M Q hn hQ hQM
  have hsub : primesThrough Q ⊆ primesThrough M :=
    filter_subset_filter _ (range_mono (by omega))
  have hexp : truncatedSingular n Q = ∑ s ∈ (primesThrough M).powerset,
      if modulusOf s ≤ Q then localProduct n s else 0 := by
    apply sum_subset (powerset_mono.mpr hsub)
    intro s hs hh
    apply ite_eq_right
    intro hmod
    apply hh
    apply mem_powerset.mpr
    intro p hp
    have hsp := mem_powerset.mp hs
    have hpos : 0 < modulusOf s := prod_pos fun k hk => (mem_filter.mp (hsp hk)).2.pos
    have hd : p ∣ modulusOf s := dvd_prod_of_mem _ hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_of_dvd hpos hd; omega),
      (mem_filter.mp (hsp hp)).2⟩
  have hsp : 0 < Real.sqrt Q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hQ)
  rw [prod_one_add,hexp,← sum_sub_distrib]
  apply (le_div_iff₀' hsp).mpr
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) hsp.le)
  rw [mul_sum]
  apply le_trans _ ((weighted_singular_sum n M).le.trans (hbound n M hn))
  apply sum_le_sum
  intro s _
  change Real.sqrt Q * |localProduct n s - (if modulusOf s ≤ Q then localProduct n s else 0)| ≤ _
  split_ifs with h
  · simp only [sub_self,abs_zero,mul_zero]; positivity
  · rw [sub_zero]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast (not_le.mp h).le)) (abs_nonneg _)

theorem model_lower {a : ℝ} (ha : 0 < a) :
    ∀ᶠ y : ℝ in atTop, ∀ n : ℕ, y/2 ≤ n → (n:ℝ) ≤ y → Even n →
      (1-a)*n ≤ model y n ∧ (2*twin*divFactor n-a)*n ≤ model y n := by
  obtain ⟨A,hA,harch⟩ := majorArcCoefficient_error (by norm_num : (0:ℝ)<1/16)
  obtain ⟨B,hB,htail⟩ := extended_tail (by norm_num : (0:ℝ)<1/16)
  let K := 4*Real.exp 1*A+B
  have hK : 0 < K := by dsimp [K]; positivity
  filter_upwards [eventually_ge_atTop (256:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).eventually_ge_atTop (2*K/a)] with y hy hyK
  intro n hhalf hny heven
  have hy0 : 0 < y := by linarith
  have hnR : 0 < (n:ℝ) := by linarith
  have hn := Nat.cast_pos.mp hnR
  let Q := cut y
  obtain ⟨hq,_,_,_,_,_,hpow⟩ := cut_facts hy
  have hqR : 0 < (Q:ℝ) := Nat.cast_pos.mpr hq
  have hsQ := Real.sqrt_pos.mpr hqR
  have hq8 : y^(1/8:ℝ) ≤ 2*Real.sqrt Q := by
    have hs := Real.sqrt_le_sqrt hpow
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)] at hs
    have hroot : Real.sqrt (y^(1/4:ℝ)) = y^(1/8:ℝ) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hy0.le]; norm_num
    rw [hroot] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (by norm_num : Real.sqrt 2 ≤ 2) (Real.sqrt_nonneg _))
  have hn16 := Real.rpow_le_rpow hnR.le hny (by norm_num : (0:ℝ)≤1/16)
  have hsmall : K*(n:ℝ)^(1/16:ℝ) ≤ a*Real.sqrt Q := by
    have hyK' := (div_le_iff₀ ha).mp hyK
    have hs := mul_le_mul_of_nonneg_right hyK' (Real.rpow_nonneg hy0.le (1/16:ℝ))
    have hsq : y^(1/16:ℝ)*y^(1/16:ℝ) = y^(1/8:ℝ) := by
      rw [← Real.rpow_add hy0]; norm_num
    nlinarith only [hs,hsq,mul_le_mul_of_nonneg_left hn16 hK.le,
      mul_le_mul_of_nonneg_left hq8 ha.le,
      congrArg (fun v : ℝ => a*v) hsq]
  let M := max 2 (max n Q)
  have hM : 2 ≤ M := le_max_left ..
  have hnM : n ≤ M := (le_max_left n Q).trans (le_max_right ..)
  have hQM : Q ≤ M := (le_max_right n Q).trans (le_max_right ..)
  let S := ∏ p ∈ primesThrough M, (1+localTerm n p)
  have hSl : 1 ≤ S := by
    have hMr : (2:ℝ) ≤ M := by exact_mod_cast hM
    exact ((one_le_div (by linarith : 0 < (M:ℝ)-1)).mpr (by linarith)).trans
      (singular_product_lower heven M hM)
  have hSh : 2*twin*divFactor n ≤ S := singular_ge hn heven hM hnM
  have htr := (le_abs_self (S-truncatedSingular n Q)).trans (htail hn hq hQM)
  let e := Real.exp ((n:ℝ)/y)
  have he : 0 < e := Real.exp_pos _
  have he1 : e ≤ Real.exp 1 := Real.exp_le_exp.mpr ((div_le_one hy0).mpr hny)
  have hex : e*Real.exp (-(n:ℝ)/y) = 1 := by
    dsimp [e]; rw [← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero]
  let m := majorArcCoefficient y Q n
  have harch' : truncatedSingular n Q * ((n:ℝ)*Real.exp (-(n:ℝ)/y)) - m.re ≤
      2*y/Real.sqrt Q * (A*(n:ℝ)^(1/16:ℝ)) := by
    have hh := (Complex.abs_re_le_norm
      (m - ((truncatedSingular n Q * (n*Real.exp (-(n:ℝ)/y)) : ℝ):ℂ))).trans
      (harch hy0 hq hn)
    rw [Complex.sub_re,Complex.ofReal_re,abs_sub_comm] at hh
    exact (le_abs_self _).trans hh
  have hmain : truncatedSingular n Q * n - model y n ≤
      (4*Real.exp 1*A)*(n:ℝ)^(1/16:ℝ) / Real.sqrt Q * n := by
    have hh := mul_le_mul_of_nonneg_left harch' he.le
    have hex' := congrArg (fun v : ℝ => (truncatedSingular n Q * n)*v) hex
    change truncatedSingular n Q * n - e*m.re ≤ _
    apply le_trans (b := e*(2*y/Real.sqrt Q*(A*(n:ℝ)^(1/16:ℝ)))) (by
      linear_combination hh - hex' ) ?_
    have hpos : 0 ≤ A*(n:ℝ)^(1/16:ℝ)/Real.sqrt Q := by positivity
    have hym : e*y ≤ Real.exp 1*(2*n) := mul_le_mul he1 (by linarith) hy0.le (Real.exp_pos _).le
    linear_combination 2 * (mul_le_mul_of_nonneg_right hym hpos)
  have htotal : (S-a)*n ≤ model y n := by
    have hh := mul_le_mul_of_nonneg_right htr hnR.le
    have hsum := mul_le_mul_of_nonneg_right ((div_le_iff₀ hsQ).mpr hsmall) hnR.le
    dsimp only [K] at hsum
    linear_combination hmain + hh + hsum
  exact ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_right hSl a) hnR.le).trans htotal,
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hSh a) hnR.le).trans htotal⟩

/- Abel summation on power intervals and a finite partition determine the logarithmic weight of the small factors. -/
abbrev eps : ℝ := 1 / 1000000000
abbrev eta : ℝ := 1 / (1 + Real.exp 1)
abbrev beta : ℝ := 1 / 2 - 27 / 50000
abbrev lo : ℝ := eta * (1 - 2*eps)
abbrev J : ℝ := Real.log ((25027:ℝ)/24973)

theorem exp_ranges : 1/4 < lo ∧ lo ≤ eta ∧ eta ≤ beta ∧ beta ≤ 1/2 := by
  have h₁ : (4/15:ℝ) ≤ eta := (le_div_iff₀ (by positivity)).mpr (by linarith [Real.exp_one_lt_d9])
  have h₂ : eta ≤ (1/3:ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith [Real.exp_one_gt_d9])
  unfold lo beta eps
  constructor
  · linarith only [h₁]
  constructor
  · linarith only [h₁]
  constructor
  · linarith only [h₂]
  · norm_num

theorem J_range : (1/1000:ℝ) ≤ J ∧ J ≤ 1 := by
  constructor
  · exact (by norm_num : (1/1000:ℝ) ≤ 1-(((25027:ℝ)/24973)⁻¹)).trans
      (Real.one_sub_inv_le_log_of_pos (by norm_num))
  · exact (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<25027/24973)).trans (by norm_num)

theorem log_power_small (k : ℕ) {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^k ≤ d*x^b := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop (k:ℝ) hb).bound hd,
    eventually_ge_atTop (1:ℝ)] with x hx hx1
  simpa only [Real.rpow_natCast, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Real.log_nonneg hx1) k),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx1) b)] using hx

private theorem theta_error {d : ℝ} (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop, |GoldbachMertensSum.theta t-t| ≤ d*t := by
  have hRH : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hs1 hz
    have hnt : ¬∃ n : ℕ, s = -2*((n:ℂ)+1) := by
      rintro ⟨n,rfl⟩
      have hh : (-2*((n:ℂ)+1)).re = -2*((n:ℝ)+1) := by simp
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith only [riemannHypothesis s hz hnt hs1,hs]
  filter_upwards [eventually_ge_atTop (74:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    log_power_small 2 (b := 1/2) (d := d/3) (by norm_num) (by positivity)] with t ht hlog hsm
  have h1 : 1 ≤ t := by linarith
  have hpsi := Conjectures.Goldbach.RhSchoenfeldPsi hRH t (by linarith)
  have hset : Icc 1 ⌊t⌋₊ = Ioc 0 ⌊t⌋₊ := Finset.Icc_succ_left_eq_Ioc 0 _
  rw [hset,← Chebyshev.psi] at hpsi
  have htheta : GoldbachMertensSum.theta t = Chebyshev.theta t := by
    simp only [GoldbachMertensSum.theta,Chebyshev.theta,sum_filter,hset]
  rw [htheta]
  have hs := Real.sqrt_nonneg t
  have hsq := Real.sq_sqrt (zero_le_one.trans h1)
  rw [← Real.sqrt_eq_rpow] at hsm
  have hpsi' := hpsi.trans (div_le_self (mul_nonneg hs (sq_nonneg _))
    (by linarith [Real.pi_gt_three]))
  have ht' := Chebyshev.psi_sub_theta_le h1
  have hlog' : Real.log t ≤ (Real.log t)^2 := by nlinarith only [hlog,sq_nonneg (Real.log t-1)]
  rw [abs_le] at hpsi' ⊢
  have hs' := mul_le_mul_of_nonneg_left hsm hs
  have hlog'' := mul_le_mul_of_nonneg_left hlog' hs
  have heq := congrArg (fun u : ℝ => (d/3)*u) hsq
  constructor <;> nlinarith only [hpsi'.1,hpsi'.2,ht',hlog'',hs',heq,Chebyshev.theta_le_psi t,
    mul_nonneg hs (sq_nonneg (Real.log t))]

def primeBand (x u v : ℝ) : Finset ℕ := (Ioc ⌊x^u⌋₊ ⌊x^v⌋₊).filter Nat.Prime
def weight (x : ℝ) (r : ℕ) : ℝ := Real.log x / ((r:ℝ)*Real.log (x/r))
def W (x u v : ℝ) : ℝ := ∑ r ∈ primeBand x u v, weight x r

private theorem reciprocal_bin {u v d : ℝ} (hu : 0 < u) (huv : u ≤ v) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop,
      (∑ p ∈ primeBand x u v, 1/(p:ℝ)) ≤ Real.log (v/u) + d := by
  have hv : 0 < v := hu.trans_le huv
  let I := Real.log (v/u)
  have hi : 0 ≤ I := Real.log_nonneg ((one_le_div hu).mpr huv)
  let e := d/(I+2)
  have he : 0 < e := div_pos hd (by linarith)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (theta_error he)
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hu).eventually_ge_atTop (max T (Real.exp 1))] with x hx hxT
  let a := x^u
  let b := x^v
  have ha : Real.exp 1 ≤ a := (le_max_right ..).trans hxT
  have ha2 : 2 ≤ a := by linarith [Real.exp_one_gt_d9]
  have hab : a ≤ b := Real.rpow_le_rpow_of_exponent_le hx.le huv
  have hap : 0 < a := by linarith
  have hbp : 0 < b := hap.trans_le hab
  have hla : 1 ≤ Real.log a := (Real.le_log_iff_exp_le hap).mpr ha
  have hla' : 0 < Real.log a := by linarith
  have hlb : 0 < Real.log b := hla'.trans_le (Real.log_le_log hap hab)
  have h := Conjectures.Goldbach.MertensAbelBridge a b (fun t => e*t) ha2 hab (by fun_prop)
    (fun t ht => hT t (((le_max_left ..).trans hxT).trans ht.1))
  have hs := GoldbachMertensSmooth.baseline ha2 hab
  have hdiff : Real.log (Real.log b) - Real.log (Real.log a) = I := by
    rw [← Real.log_div hlb.ne' hla'.ne']
    unfold a b I
    rw [Real.log_rpow (by linarith : 0 < x),Real.log_rpow (by linarith : 0 < x)]
    congr 1
    field_simp [(Real.log_pos hx).ne']
  have hint : (∫ t in a..b, e*t*(Real.log t+1)/(t^2*Real.log t^2)) =
      e*∫ t in a..b, t*((Real.log t+1)/(t^2*Real.log t^2)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  rw [hint,hdiff] at h
  rw [hdiff] at hs
  have hbase (t : ℝ) (ht : 0 < t) :
      t * (1/(t*Real.log t)) = 1/Real.log t := by field_simp
  have hconst (t : ℝ) (ht : 0 < t) :
      e*t/(t*Real.log t) = e*(1/Real.log t) := by field_simp
  rw [hbase b hbp,hbase a hap] at hs
  rw [hconst b hbp,hconst a hap] at h
  have herr := (le_abs_self _).trans h
  have h1a : 1 / Real.log a ≤ 1 := (div_le_one hla').mpr hla
  have hed : e*(I+2) = d := by dsimp [e]; field_simp
  change (∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1/(p:ℝ)) ≤ I+d
  linear_combination herr + e * hs + 2 * (mul_le_mul_of_nonneg_left h1a he.le) + hed

private theorem weighted_bin {u v d : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1/2) (hd : 0 < d) :
    ∀ᶠ x : ℝ in atTop, W x u v ≤ Real.log (v/u)/(1-v) + 2*d := by
  filter_upwards [reciprocal_bin hu huv hd,eventually_gt_atTop (1:ℝ)] with x hsum hx
  have hv1 : 0 < 1-v := by linarith
  have hlog := Real.log_pos hx
  have hb (r : ℕ) (hr : r ∈ primeBand x u v) :
      weight x r ≤ (1/(1-v))*(1/(r:ℝ)) := by
    have hr0 : (0:ℝ) < r := Nat.cast_pos.mpr (mem_filter.mp hr).2.pos
    have hrx := (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hr).1).2).trans
      (Nat.floor_le (Real.rpow_nonneg (by linarith : 0 ≤ x) v))
    have hrlog := Real.log_le_log hr0 hrx
    rw [Real.log_rpow (by linarith : 0 < x)] at hrlog
    have hden : (1-v)*Real.log x ≤ Real.log (x/r) := by
      rw [Real.log_div (by linarith) hr0.ne']; linarith
    have hpos := (mul_pos hv1 hlog).trans_le hden
    unfold weight
    rw [one_div_mul_one_div,div_le_div_iff₀ (mul_pos hr0 hpos) (mul_pos hv1 hr0)]
    linear_combination (r:ℝ) * hden
  have hh := sum_le_sum hb
  rw [← mul_sum] at hh
  have hc : 1/(1-v) ≤ 2 := (div_le_iff₀ hv1).mpr (by linarith)
  exact hh.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans (by
    linear_combination d * hc))

private def logit (u : ℝ) : ℝ := Real.log (u/(1-u))

private theorem logit_sub {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hu' : u < 1) (hv' : v < 1) :
    logit v-logit u = Real.log (v/u)+Real.log ((1-u)/(1-v)) := by
  simp only [logit,Real.log_div hu.ne' (sub_pos.mpr hu').ne',
    Real.log_div hv.ne' (sub_pos.mpr hv').ne',Real.log_div hv.ne' hu.ne',
    Real.log_div (sub_pos.mpr hu').ne' (sub_pos.mpr hv').ne']
  ring

private theorem logit_cell {u v : ℝ} (hu : 1/4 ≤ u) (huv : u ≤ v) (hv : v ≤ 1/2) :
    Real.log (v/u)/(1-v) ≤ logit v-logit u+16*(v-u)^2 := by
  have h1 : 0 < u := by linarith
  have h2 : 0 < v := by linarith
  have h3 : 0 < 1-u := by linarith
  have h4 : 0 < 1-v := by linarith
  rw [logit_sub h1 h2 (by linarith) (by linarith)]
  have ha := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  have hb := Real.one_sub_inv_le_log_of_pos (div_pos h3 h4)
  have hc : (1/16:ℝ) ≤ u*(1-u)*(1-v) := by
    calc
      _ = (1/4:ℝ)*(1/2)*(1/2) := by norm_num
      _ ≤ _ := by gcongr <;> linarith
  have hrat : (v/(1-v))*(v/u-1) - (1-((1-u)/(1-v))⁻¹) = (v-u)^2/(u*(1-u)*(1-v)) := by
    field_simp; ring
  have hbound : (v-u)^2/(u*(1-u)*(1-v)) ≤ 16*(v-u)^2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg (v-u))]
  have he : Real.log (v/u)/(1-v) = Real.log (v/u)+v/(1-v)*Real.log (v/u) := by
    field_simp; ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left ha (div_nonneg h2.le h4.le),hb,hrat,hbound]

private theorem W_adjacent {x u v w : ℝ} (hx : 1 ≤ x) (huv : u ≤ v) (hvw : v ≤ w) :
    W x u v + W x v w = W x u w := by
  simp only [W,primeBand,sum_filter]
  exact sum_Ioc_consecutive _
    (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx huv))
    (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx hvw))

private theorem grid_estimate {a b : ℝ} (ha : 1/4 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2)
    (K : ℕ) (hK : 0 < K) :
    ∀ᶠ x : ℝ in atTop, W x a b ≤ logit b-logit a+(16*(b-a)^2+1)/(K:ℝ) := by
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK
  let s := (b-a)/(K:ℝ)
  let d := 1/(2*(K:ℝ)^2)
  let u (i : ℕ) := a+i*s
  have hd : 0 < d := by dsimp [d]; positivity
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hab) hk.le
  have hu (i : ℕ) : a ≤ u i := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hs)
  have hlast : u K = b := by dsimp [u,s]; field_simp; ring
  have hsucc (i : ℕ) : u (i+1) = u i+s := by dsimp [u]; push_cast; ring
  have hle (i : ℕ) (hi : i ≤ K) : u i ≤ b := hlast ▸ add_le_add_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hs) a
  have hEach (i : ℕ) (hi : i ≤ K) : ∀ᶠ x : ℝ in atTop,
      W x a (u i) ≤ logit (u i)-logit a+i*(16*s^2+2*d) := by
    induction i with
    | zero => exact Eventually.of_forall fun x => by simp [u,W,primeBand,Ioc_eq_empty_of_le]
    | succ i ih =>
      have hu' : u i ≤ u (i+1) := by rw [hsucc]; linarith
      have hmax := (hle (i+1) hi).trans hb
      have hlow := ha.trans (hu i)
      have hcell := logit_cell hlow hu' hmax
      have hdiff : u (i+1)-u i = s := by rw [hsucc]; ring
      rw [hdiff] at hcell
      filter_upwards [ih (by omega),weighted_bin (by linarith : 0 < u i) hu' hmax hd,
        eventually_ge_atTop (1:ℝ)] with x hleft hright hx
      rw [← W_adjacent hx (hu i) hu',Nat.cast_succ]
      linarith only [hleft,hright,hcell]
  filter_upwards [hEach K le_rfl] with x hx
  rw [hlast] at hx
  apply hx.trans_eq
  dsimp only [s,d]; field_simp

private theorem endpoint_logit : logit beta-logit lo ≤ 1-J+8*eps := by
  obtain ⟨hlo,hle,het,hb⟩ := exp_ranges
  have hp : 0 < lo := by linarith
  have he : 0 < eta := by linarith
  have hetH := het.trans hb
  have h1 : 0 < 1-eta := sub_pos.mpr (hetH.trans_lt (by norm_num))
  have h2 : 0 < 1-lo := by linarith
  have hlogb : logit beta = -J := by
    unfold logit J
    rw [show beta/(1-beta) = ((25027:ℝ)/24973)⁻¹ by norm_num [beta],Real.log_inv]
  have hloge : logit eta = -1 := by
    have h := Real.exp_pos 1
    have hratio : eta/(1-eta) = (Real.exp 1)⁻¹ := by unfold eta; field_simp; ring
    rw [logit,hratio,Real.log_inv,Real.log_exp]
  have hdif : eta-lo ≤ eps := by
    change eta - eta*(1-2*eps) ≤ eps
    calc
      _ = (2*eps)*eta := by ring
      _ ≤ (2*eps)*(1/2) := mul_le_mul_of_nonneg_left hetH (by norm_num)
      _ = _ := by ring
  have hA : eta/lo - 1 ≤ 4*(eta-lo) := by
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (show 0≤lo-1/4 by linarith)]
  have hB : (1-lo)/(1-eta) - 1 ≤ 2*(eta-lo) := by
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ h1).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hetH)]
  have hstep := logit_sub hp he (by linarith) (by linarith)
  linarith only [hlogb,hloge,hstep,Real.log_le_sub_one_of_pos (div_pos he hp),
    Real.log_le_sub_one_of_pos (div_pos h2 h1),hA,hB,hdif,show 0 < eps by norm_num]

theorem prime_weight_bound : ∀ᶠ x : ℝ in atTop, W x lo beta ≤ 1-J+10*eps := by
  obtain ⟨hlo,hle,het,hb⟩ := exp_ranges
  filter_upwards [grid_estimate hlo.le (hle.trans het) hb 1000000000 (by norm_num)] with x hx
  have hs : (beta-lo)^2 ≤ (1/4:ℝ)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr (hle.trans het)) (by linarith) 2
  have hnum : (16*(beta-lo)^2+1)/(1000000000:ℝ) ≤ 2*eps := by
    unfold eps; linarith only [hs]
  exact hx.trans ((add_le_add endpoint_logit hnum).trans_eq (by ring))

/- Sum the squared coefficient errors over the shifts and apply the second moment bound on the dyadic interval. -/
abbrev Y (X : ℕ) : ℝ := 2*(X:ℝ)
abbrev R (X : ℕ) : ℕ := ⌊(X:ℝ)^beta⌋₊
abbrev win (X : ℕ) := Ioc X (2*X)
abbrev mods (X : ℕ) := (Icc 1 (R X)).filter (fun r => r = 1 ∨ r.Prime ∧ cut (Y X) < r)
def errSum (X n : ℕ) : ℝ := ∑ r ∈ mods X, |T r n - model (Y X) n/r|
def bad (X : ℕ) := (win X).filter (fun n => eps*(X:ℝ) < errSum X n)

theorem one_mem_mods {X : ℕ} (hX : 0 < X) : 1 ∈ mods X := by
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,Nat.le_floor (Real.one_le_rpow hx (by norm_num [beta]))⟩,
    Or.inl rfl⟩

private theorem size_R {X : ℕ} (hx : (1:ℝ) ≤ X) :
    (R X : ℝ) ≤ (X:ℝ)^beta ∧ (R X:ℝ) ≤ Real.sqrt (Y X) ∧ (R X:ℝ) ≤ X := by
  have hR := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) beta)
  refine ⟨hR,?_,?_⟩
  · apply hR.trans
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num [beta] : beta ≤ 1/2)).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by dsimp [Y]; linarith) (by norm_num))
  · exact hR.trans ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num [beta] : beta ≤ 1)).trans_eq
      (Real.rpow_one _))

private theorem harmonic_mods {X : ℕ} (hX : 0 < X) :
    ∑ r ∈ mods X, (r:ℝ)⁻¹ ≤ 1 + Real.log X := by
  have hR := (mem_Icc.mp (mem_filter.mp (one_mem_mods hX)).1).2
  have hh := harmonic_le_one_add_log (R X)
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  have hle := (size_R (by exact_mod_cast hX : (1:ℝ) ≤ X)).2.2
  have hpos : 0 < (R X:ℝ) := Nat.cast_pos.mpr hR
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
  exact hh.trans (add_le_add_right (Real.log_le_log hpos hle) 1)

theorem exceptional_count :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      ((bad X).card:ℝ) ≤ C*(X:ℝ)^(1-(27/100000:ℝ)) := by
  obtain ⟨K,hK,hms⟩ := shifted_mean_square
  let A := K * (2:ℝ)^(5/2:ℝ) * 2 * 4^4
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A/eps^2,by positivity,?_⟩
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_ge_atTop (65536:ℕ),hcast.eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    hcast.eventually (log_power_small 5 (b := 27/100000) (d := 1) (by norm_num) (by norm_num))]
    with X hx hl hlog
  have hX : 0 < X := by omega
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hx' : (65536:ℝ) ≤ X := by exact_mod_cast hx
  have hy : 65536 ≤ Y X := by dsimp [Y]; linarith
  have hxp : 0 < (X:ℝ) := Nat.cast_pos.mpr hX
  change 1 ≤ Real.log (X:ℝ) at hl
  change Real.log (X:ℝ)^5 ≤ 1*(X:ℝ)^(27/100000:ℝ) at hlog
  rw [one_mul] at hlog
  let S := mods X
  let f := fun r n => |T r n-model (Y X) n/r|
  let B := K*(Y X)^(5/2:ℝ)*(logScale (Y X))^4
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs (r : ℕ) (hr : r ∈ S) : ∑ n ∈ win X, (f r n)^2 ≤ B*(r:ℝ)⁻¹ := by
    obtain ⟨hrI,hcop⟩ := mem_filter.mp hr
    obtain ⟨hr0,hrR⟩ := mem_Icc.mp hrI
    apply (hms (win X) hy hr0 ((Nat.cast_le.mpr hrR).trans (size_R h1).2.1) hcop
      (fun n hn => by dsimp [Y]; exact_mod_cast (mem_Ioc.mp hn).2)).trans_eq
    dsimp [B]; ring
  have hcard : (S.card:ℝ) ≤ (R X:ℝ) := by
    exact_mod_cast (card_le_card (filter_subset _ _)).trans (by simp [Nat.card_Icc])
  have hS : ∑ n ∈ win X, (errSum X n)^2 ≤ (R X:ℝ) * (B * (1+Real.log X)) := by
    calc
      _ ≤ ∑ n ∈ win X, (S.card:ℝ) * ∑ r ∈ S, (f r n)^2 := by
        apply sum_le_sum
        intro n _
        exact sq_sum_le_card_mul_sum_sq
      _ = (S.card:ℝ) * ∑ r ∈ S, ∑ n ∈ win X, (f r n)^2 := by rw [← mul_sum,sum_comm]
      _ ≤ (R X:ℝ) * (B * ∑ r ∈ S, (r:ℝ)⁻¹) := by
        apply mul_le_mul hcard _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
        rw [mul_sum]; exact sum_le_sum hs
      _ ≤ _ := by gcongr; exact harmonic_mods hX
  have hMark : ((bad X).card:ℝ)*(eps*(X:ℝ))^2 ≤ ∑ n ∈ win X, errSum X n ^ 2 := by
    calc
      _ = ∑ _n ∈ bad X, (eps*(X:ℝ))^2 := by simp
      _ ≤ ∑ n ∈ bad X, errSum X n ^ 2 := sum_le_sum (fun n hn =>
        pow_le_pow_left₀ (by positivity) (mem_filter.mp hn).2.le 2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hL : logScale (Y X) ≤ 4*Real.log X := by
    rw [logScale,Y,Real.log_mul (by norm_num) hxp.ne']
    linarith [Real.log_two_lt_d9]
  have hL0 : 0 ≤ logScale (Y X) := by unfold logScale; linarith [Real.log_nonneg (by linarith : 1≤Y X)]
  have hh0 : 0 ≤ 1+Real.log X := by linarith
  have hP : (X:ℝ)^beta * ((X:ℝ)^(5/2:ℝ)*(X:ℝ)^(27/100000:ℝ)) =
      (X:ℝ)^(1-(27/100000:ℝ)) * (X:ℝ)^2 := by
    rw [← Real.rpow_add hxp,← Real.rpow_add hxp,← Real.rpow_two,← Real.rpow_add hxp]
    norm_num [beta]
  have hupper : (R X:ℝ)*(B*(1+Real.log X)) ≤ A*(X:ℝ)^(1-(27/100000:ℝ))*(X:ℝ)^2 := by
    dsimp only [B,Y]
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hxp.le]
    calc
      _ ≤ (X:ℝ)^beta * ((K*((2:ℝ)^(5/2:ℝ)*(X:ℝ)^(5/2:ℝ))*(4*Real.log X)^4)*(2*Real.log X)) := by
        gcongr
        · exact (size_R h1).1
        · linarith
      _ = (A * (X:ℝ)^beta * (X:ℝ)^(5/2:ℝ))*Real.log X^5 := by dsimp [A]; ring
      _ ≤ (A * (X:ℝ)^beta * (X:ℝ)^(5/2:ℝ))*(X:ℝ)^(27/100000:ℝ) := by gcongr
      _ = _ := by linear_combination A*hP
  have hf := (hMark.trans hS).trans hupper
  apply (le_of_mul_le_mul_right (a := (eps*(X:ℝ))^2) (by
    calc
      _ ≤ _ := hf
      _ = _ := by field_simp) (by positivity))

open scoped Classical

/- Remove proper prime powers and both endpoints. The prime logarithms on the remaining representations recover the unweighted counts. -/
abbrev pairs (n : ℕ) := (range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime)
abbrev P (n : ℕ) : ℝ := (pairs n).card
def smallSet (X n : ℕ) := (range (n+1)).filter (fun p =>
  p.Prime ∧ ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r ≤ q ∧ r*q = n-p ∧
    (r:ℝ) ≥ ((n-p:ℕ):ℝ)^eta ∧ r ≤ R X)
abbrev Qsmall (X n : ℕ) : ℝ := (smallSet X n).card

private def pp (k : ℕ) : ℝ := if k.Prime then 0 else vonMangoldt k

private theorem pp_sum (n : ℕ) :
    ∑ k ∈ range (n+1), pp k = Chebyshev.psi n - Chebyshev.theta n := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,Finset.sum_filter]
  have hset : range (n+1) = insert 0 (Ioc 0 n) := by ext k; simp
  rw [hset,sum_insert (by simp)]
  simp only [pp,Nat.not_prime_zero,ite_false,ArithmeticFunction.map_zero,zero_add]
  apply sum_congr rfl
  intro k _
  by_cases h : k.Prime <;> simp [h]

private theorem pair_bound {n : ℕ} (hn : 0 < n) :
    T 1 n ≤ P n*(Real.log n)^2 + 2*(Chebyshev.psi n-Chebyshev.theta n)*Real.log n := by
  have hlog₀ : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlog (p : ℕ) (hp : p ≤ n) : vonMangoldt p ≤ Real.log n := by
    rcases eq_or_ne p 0 with rfl | hp₀
    · simpa using hlog₀
    exact vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp₀))
      (Nat.cast_le.mpr hp))
  have h (p : ℕ) (hp : p ∈ range (n+1)) :
      vonMangoldt p * vonMangoldt (n-p) ≤
      (if p.Prime ∧ (n-p).Prime then (Real.log n)^2 else 0) +
      (pp p * Real.log n + pp (n-p)*Real.log n) := by
    have hpn := Nat.le_of_lt_succ (mem_range.mp hp)
    by_cases ha : p.Prime
    · by_cases hb : (n-p).Prime
      · simpa [pp,ha,hb,pow_two] using
          (mul_le_mul (hlog p hpn) (hlog (n-p) (Nat.sub_le ..)) vonMangoldt_nonneg hlog₀)
      · simpa [pp,ha,hb,mul_comm] using
          (mul_le_mul_of_nonneg_right (hlog p hpn) (vonMangoldt_nonneg (n:=n-p)))
    · have hq : 0 ≤ pp (n-p) := by unfold pp; split_ifs <;> simp [vonMangoldt_nonneg]
      simp only [ha,false_and,ite_false,zero_add,pp]
      apply (mul_le_mul_of_nonneg_left (hlog (n-p) (Nat.sub_le ..)) vonMangoldt_nonneg).trans
      exact le_add_of_nonneg_right (mul_nonneg hq hlog₀)
  have hh := sum_le_sum h
  have href : (∑ k ∈ range (n+1), pp (n-k)) = ∑ k ∈ range (n+1), pp k := by
    simpa using sum_range_reflect pp (n+1)
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,href,pp_sum,← sum_filter] at hh
  simpa only [T,one_dvd,ite_true,Nat.div_one,sum_const,nsmul_eq_mul,P,pairs,two_mul,add_mul] using hh

theorem prime_power_removal : ∀ᶠ n : ℕ in atTop,
    T 1 n ≤ P n*(Real.log n)^2 + eps*n := by
  filter_upwards [eventually_ge_atTop (2:ℕ),tendsto_natCast_atTop_atTop.eventually
    (log_power_small 2 (b := 1/2) (d := eps/4) (by norm_num) (by norm_num))] with n hn hs
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hl := Real.log_nonneg h1
  have hpp := Chebyshev.psi_sub_theta_le h1
  change Real.log (n:ℝ)^2 ≤ eps/4*(n:ℝ)^(1/2:ℝ) at hs
  rw [← Real.sqrt_eq_rpow] at hs
  apply (pair_bound (by omega : 0 < n)).trans
  apply add_le_add le_rfl
  have hsq := Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  linear_combination 2 * (mul_le_mul_of_nonneg_right hpp hl) +
    4 * (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)) + eps * hsq

private def edges (n : ℕ) : Finset ℕ :=
  let e := range (⌊(n:ℝ)^(1-eps)⌋₊ + 1)
  e ∪ e.image (fun k => n-k)

private theorem edge_estimate : ∀ᶠ n : ℕ in atTop,
    ((edges n).card:ℝ)*(Real.log n)^2 ≤ eps*n := by
  filter_upwards [eventually_ge_atTop (1:ℕ),tendsto_natCast_atTop_atTop.eventually
    (log_power_small 2 (b := eps) (d := eps/4) (by norm_num) (by norm_num))] with n hn hs
  let m := ⌊(n:ℝ)^(1-eps)⌋₊
  have hcard : (edges n).card ≤ (m+1)+(m+1) :=
    (card_union_le ..).trans (Nat.add_le_add (card_range _).le
      (card_image_le.trans (card_range _).le))
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hm : (m:ℝ) ≤ (n:ℝ)^(1-eps) := Nat.floor_le (by positivity)
  have hge := Real.one_le_rpow h1 (by norm_num : 0 ≤ 1-eps)
  have hc : ((edges n).card:ℝ) ≤ 4*(n:ℝ)^(1-eps) := by
    have hh : ((edges n).card:ℝ) ≤ ((m:ℝ)+1)+((m:ℝ)+1) := by exact_mod_cast hcard
    linarith
  change Real.log (n:ℝ)^2 ≤ eps/4*(n:ℝ)^eps at hs
  apply (mul_le_mul hc hs (sq_nonneg _) (by positivity)).trans_eq
  have hprod : (n:ℝ)^(1-eps)*(n:ℝ)^eps = n := by rw [← Real.rpow_add hp]; simp
  linear_combination eps * hprod

private theorem away_edges {p n : ℕ} (hp : p ≤ n) (hc : p ∉ edges n) :
    (n:ℝ)^(1-eps) < p ∧ (n:ℝ)^(1-eps) < ((n-p:ℕ):ℝ) := by
  constructor
  · by_contra! h
    exact hc (mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h))))
  · by_contra! h
    exact hc (mem_union_right _ (mem_image.mpr ⟨n-p,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h)),by omega⟩))

private def coeff (n r p : ℕ) : ℝ :=
  if r ∣ n-p then vonMangoldt p * vonMangoldt ((n-p)/r) else 0

private theorem coeff_nonneg (n r p : ℕ) : 0 ≤ coeff n r p := by
  unfold coeff
  split_ifs
  · exact mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  · exact le_rfl

private def ratio (n r : ℕ) := Real.log n / Real.log ((n:ℝ)/r)

private theorem ratio_bounds {n r : ℕ} (hn : 1 < n) (hr : r ∈ primeBand n lo beta) :
    (1/2)*Real.log n ≤ Real.log ((n:ℝ)/r) ∧ 0 ≤ ratio n r ∧ ratio n r ≤ 2 := by
  have h1 : (1:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hr).2.pos
  have hrn := (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hr).1).2).trans
    (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) beta))
  have hl := Real.log_le_log hp hrn
  rw [Real.log_rpow (by linarith : 0 < (n:ℝ))] at hl
  have hlog := Real.log_pos h1
  have hv : (1/2)*Real.log n ≤ Real.log ((n:ℝ)/r) := by
    rw [Real.log_div (by linarith) hp.ne']
    linarith only [hl.trans (mul_le_mul_of_nonneg_right exp_ranges.2.2.2 hlog.le)]
  have hd : 0 < Real.log ((n:ℝ)/r) := by linarith
  exact ⟨hv,div_nonneg hlog.le hd.le,(div_le_iff₀ hd).mpr (by linarith)⟩

private theorem cutoff_below : ∀ᶠ n : ℕ in atTop,
    ∀ X : ℕ, X ≤ n → (cut (Y X):ℝ) ≤ (n:ℝ)^lo := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr exp_ranges.1)).eventually_ge_atTop
    ((2:ℝ)^(1/4:ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ),tendsto_natCast_atTop_atTop.eventually h] with n hn hs
  intro X hX
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  apply cut_le_root.trans
  rw [root_eq_fourth (by dsimp [Y]; positivity)]
  calc
    _ ≤ (2*(n:ℝ))^(1/4:ℝ) := by
      apply Real.rpow_le_rpow (by dsimp [Y]; positivity) _ (by norm_num)
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hX) (by norm_num)
    _ = (2:ℝ)^(1/4:ℝ)*(n:ℝ)^(1/4:ℝ) := Real.mul_rpow (by norm_num) hp.le
    _ ≤ (n:ℝ)^(lo-1/4)*(n:ℝ)^(1/4:ℝ) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring

private theorem bulk_member {X n p r : ℕ} (hn : 1 < n) (hX : X ≤ n)
    (hcut : (cut (Y X):ℝ) ≤ (n:ℝ)^lo) (he : (n:ℝ)^(1-eps) < ((n-p:ℕ):ℝ))
    (hr : r.Prime) (hrough : ((n-p:ℕ):ℝ)^eta ≤ r) (hR : r ≤ R X) :
    r ∈ primeBand n lo beta ∩ mods X := by
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hη : 0 < eta := by unfold eta; positivity
  have hee : lo < (1-eps)*eta := by
    unfold lo
    nlinarith only [mul_pos (by norm_num : 0 < eps) hη]
  have hlow : (n:ℝ)^lo < r := calc
    _ < (n:ℝ)^((1-eps)*eta) := Real.rpow_lt_rpow_of_exponent_lt hn1 hee
    _ = ((n:ℝ)^(1-eps))^eta := Real.rpow_mul (Nat.cast_nonneg _) _ _
    _ ≤ ((n-p:ℕ):ℝ)^eta := Real.rpow_le_rpow (by positivity) he.le hη.le
    _ ≤ _ := hrough
  have hhigh : (r:ℝ) ≤ (n:ℝ)^beta := (Nat.cast_le.mpr hR).trans
    ((Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg X) beta)).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg X) (Nat.cast_le.mpr hX) (by norm_num [beta])))
  have hfloor : ⌊(n:ℝ)^lo⌋₊ < r := by
    exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) lo)).trans_lt hlow
  have hcr : cut (Y X) < r := by exact_mod_cast hcut.trans_lt hlow
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hfloor,Nat.le_floor hhigh⟩,hr⟩,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hr.one_le,hR⟩,Or.inr ⟨hr,hcr⟩⟩⟩

private theorem bulk_weight {n p r q : ℕ} (hn : 1 < n) (hp : p.Prime) (hr : r.Prime)
    (hq : q.Prime) (hm : r*q = n-p) (hb : r ∈ primeBand n lo beta)
    (hp' : (n:ℝ)^(1-eps) < p) (hm' : (n:ℝ)^(1-eps) < ((n-p:ℕ):ℝ)) :
    (1-3*eps)*(Real.log n)^2 ≤ ratio n r * coeff n r p := by
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hr0 := (Nat.cast_pos.mpr hr.pos : (0:ℝ)<r)
  have hq0 := (Nat.cast_pos.mpr hq.pos : (0:ℝ)<q)
  let L := Real.log n
  let D := Real.log ((n:ℝ)/r)
  have hL : 0 < L := Real.log_pos hn1
  have hLD : (1/2)*L ≤ D := (ratio_bounds hn hb).1
  have hD : 0 < D := by linarith
  have hD' : D = L - Real.log r := Real.log_div hn0.ne' hr0.ne'
  have hpl := Real.log_le_log (Real.rpow_pos_of_pos hn0 _) hp'.le
  rw [Real.log_rpow hn0] at hpl
  have hql := Real.log_le_log (Real.rpow_pos_of_pos hn0 _) hm'.le
  rw [Real.log_rpow hn0,← hm,Nat.cast_mul,Real.log_mul hr0.ne' hq0.ne'] at hql
  have hq' : (1-2*eps)*D ≤ Real.log q := by
    change (1-eps)*L ≤ _ at hql
    linear_combination hql + 2*eps*hLD + hD'
  have hp0 : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hprod := mul_le_mul hpl hq' (mul_nonneg (by norm_num : 0 ≤ 1-2*eps) hD.le) hp0
  have hwt : (1-3*eps)*L*D ≤ Real.log p * Real.log q := by
    apply le_trans _ hprod
    have he : 1-3*eps ≤ (1-eps)*(1-2*eps) := by norm_num [eps]
    change (1-3*eps)*L*D ≤ ((1-eps)*L)*((1-2*eps)*D)
    linear_combination D*(L*he)
  have hd : r ∣ n-p := ⟨q,hm.symm⟩
  rw [coeff,ite_eq_left hd,← hm,Nat.mul_div_cancel_left _ hr.pos,
    vonMangoldt_apply_prime hp,vonMangoldt_apply_prime hq]
  change (1-3*eps)*L^2 ≤ L/D*(Real.log p*Real.log q)
  rw [div_mul_eq_mul_div,le_div_iff₀ hD]
  linear_combination L*hwt

private theorem raw_semiprime {X n : ℕ} (hn : 1 < n) (hX : X ≤ n)
    (hcut : (cut (Y X):ℝ) ≤ (n:ℝ)^lo) :
    (1-3*eps)*Qsmall X n*(Real.log n)^2 ≤ ((edges n).card:ℝ)*(Real.log n)^2 +
      ∑ r ∈ primeBand n lo beta ∩ mods X, ratio n r * T r n := by
  let S := smallSet X n
  let B := primeBand n lo beta ∩ mods X
  let L := (Real.log n)^2
  let edge := fun p : ℕ => if p ∈ edges n then L else 0
  have hnn (r : ℕ) (hr : r ∈ B) (p : ℕ) : 0 ≤ ratio n r * coeff n r p :=
    mul_nonneg (ratio_bounds hn (mem_inter.mp hr).1).2.1 (coeff_nonneg n r p)
  have hpoint (p : ℕ) (hp : p ∈ S) :
      (1-3*eps)*L ≤ edge p + ∑ r ∈ B, ratio n r*coeff n r p := by
    by_cases hc : p ∈ edges n
    · simp only [edge,hc,ite_true]
      have h := sum_nonneg (s := B) (fun r hr => hnn r hr p)
      have hL : 0 ≤ L := sq_nonneg _
      linarith only [h,mul_nonneg (by norm_num : 0 ≤ 3*eps) hL]
    · obtain ⟨hpn,hp, r,q,hr,hq,_,hm,hrough,hR⟩ := mem_filter.mp hp
      have hh := away_edges (Nat.le_of_lt_succ (mem_range.mp hpn)) hc
      have hrB := bulk_member hn hX hcut hh.2 hr hrough hR
      simp only [edge,hc,ite_false,zero_add]
      exact (bulk_weight hn hp hr hq hm (mem_inter.mp hrB).1 hh.1 hh.2).trans
        (single_le_sum (fun i hi => hnn i hi p) hrB)
  have hsum := sum_le_sum hpoint
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_comm (s := S) (t := B)] at hsum
  have hs : S ⊆ range (n+1) := filter_subset _ _
  have hedge : ∑ p ∈ S, edge p ≤ ((edges n).card:ℝ)*L := by
    simp only [edge,← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
      (fun p (hp : p ∈ S.filter (· ∈ edges n)) => (mem_filter.mp hp).2))) (sq_nonneg _)
  have hrest (r : ℕ) (hr : r ∈ B) :
      ∑ p ∈ S, ratio n r*coeff n r p ≤ ratio n r*T r n := by
    rw [T,mul_sum]
    exact sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => hnn r hr p)
  change (1-3*eps)*(S.card:ℝ)*L ≤ ((edges n).card:ℝ)*L + ∑ r ∈ B, _
  exact (le_of_eq (by ring)).trans (hsum.trans (add_le_add hedge (sum_le_sum hrest)))

private theorem main_sum_upper {X n : ℕ} (hn : 1 < n) (hm : 0 ≤ model (Y X) n) :
    ∑ r ∈ primeBand n lo beta ∩ mods X, ratio n r * T r n ≤
      model (Y X) n * W n lo beta + 2*errSum X n := by
  let B := primeBand n lo beta ∩ mods X
  let m := model (Y X) n
  have hweight (r : ℕ) : weight n r = ratio n r/(r:ℝ) := by dsimp [weight,ratio]; ring
  have hp (r : ℕ) (hr : r ∈ B) : ratio n r * T r n ≤
      m * weight n r + 2*|T r n-m/r| := by
    have h := ratio_bounds hn (mem_inter.mp hr).1
    have hh := mul_le_mul_of_nonneg_left (le_abs_self (T r n-m/r)) h.2.1
    have hs := mul_le_mul_of_nonneg_right h.2.2 (abs_nonneg (T r n-m/r))
    rw [hweight]
    linear_combination hh + hs
  have hs := sum_le_sum hp
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hs
  apply hs.trans (add_le_add (mul_le_mul_of_nonneg_left _ hm) (mul_le_mul_of_nonneg_left _ (by norm_num)))
  · exact sum_le_sum_of_subset_of_nonneg inter_subset_left (fun r hr _ => by
      rw [hweight]; exact div_nonneg (ratio_bounds hn hr).2.1 (Nat.cast_nonneg _))
  · exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => abs_nonneg _)

theorem good_estimate : ∀ᶠ X : ℕ in atTop, ∀ n ∈ win X, Even n →
    errSum X n ≤ eps*(X:ℝ) →
    Qsmall X n - P n + 2*J*H n ≤ (1/100000)*H n := by
  have hpow := prime_power_removal
  have hband := tendsto_natCast_atTop_atTop.eventually prime_weight_bound
  have hmod := tendsto_natCast_atTop_atTop.eventually (model_lower (by norm_num : 0 < eps))
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (2:ℕ)).and (hpow.and (edge_estimate.and (hband.and (cutoff_below.and hmod)))))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (2:ℕ)] with X hXN hX
  intro n hn he hE
  obtain ⟨hXn,hnX⟩ := mem_Ioc.mp hn
  obtain ⟨hn2,hpp,hedge,hW,hcut,_⟩ := hN n (by omega)
  have hmn := (hN (2*X) (by omega)).2.2.2.2.2 n
  rw [Nat.cast_mul,Nat.cast_ofNat] at hmn
  have hX' : (X:ℝ) ≤ n := by exact_mod_cast hXn.le
  have hn' : (n:ℝ) ≤ Y X := by dsimp [Y]; exact_mod_cast hnX
  obtain ⟨hlow,hfull⟩ := hmn (by linarith : Y X/2 ≤ n) hn' he
  let m := model (Y X) n
  let L := (Real.log (n:ℝ))^2
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hL : 0 < L := sq_pos_of_pos hl
  change (1-eps)*(n:ℝ) ≤ m at hlow
  change (2*twin*divFactor n-eps)*(n:ℝ) ≤ m at hfull
  have hnsmall : (n:ℝ) ≤ 2*m := by
    have half : 1/2 ≤ 1-eps := by norm_num [eps]
    linarith only [(mul_le_mul_of_nonneg_right half hn0).trans hlow]
  have hm : 0 ≤ m := by linarith
  have hE' := hE.trans (mul_le_mul_of_nonneg_left hX' (by norm_num : 0 ≤ eps))
  have herr : |T 1 n-m| ≤ errSum X n := by
    simpa only [Nat.cast_one,div_one,errSum,m] using
      (single_le_sum (s := mods X) (f := fun r => |T r n-m/r|)
        (fun r _ => abs_nonneg _) (one_mem_mods (by omega : 0 < X)))
  change T 1 n ≤ P n*L + eps*n at hpp
  have hP : (1-4*eps)*m ≤ P n*L := by
    have hh := (neg_abs_le (T 1 n-m))
    linear_combination hh + herr + hE' + hpp + 2*eps*hnsmall
  have hraw := (raw_semiprime hn2 hXn.le (hcut X hXn.le)).trans
    (add_le_add hedge (main_sum_upper hn2 hm))
  have hW' := mul_le_mul_of_nonneg_left hW hm
  change (1-3*eps)*Qsmall X n*L ≤ eps*n + (m*W n lo beta + 2*errSum X n) at hraw
  have hQr : (1-3*eps)*(Qsmall X n*L) ≤ (1-J+16*eps)*m := by
    linear_combination hraw + hW' + 2*hE' + 3*eps*hnsmall
  have hcoef : 1-J+16*eps ≤ (1-3*eps)*(1-J+24*eps) := by
    unfold eps
    linarith only [J_range.1]
  have hQ : Qsmall X n*L ≤ (1-J+24*eps)*m := by
    apply le_of_mul_le_mul_left (a := 1-3*eps) _ (by norm_num)
    exact hQr.trans ((mul_le_mul_of_nonneg_right hcoef hm).trans_eq (by ring))
  have hH : 2*(H n*L) ≤ (1+2*eps)*m := by
    have hcancel : H n*L = twin*divFactor n*n := div_mul_cancel₀ _ hL.ne'
    rw [hcancel]
    linear_combination hfull + eps*hnsmall
  have hpos : 0 ≤ J-(1/100000)/2 := by linarith only [J_range.1]
  have hnum : (J-(1/100000)/2)*(1+2*eps) ≤ J-28*eps := by
    unfold eps
    linarith only [J_range.2]
  have hctl : (2*J-1/100000)*(H n*L) ≤ (J-28*eps)*m := by
    linear_combination (mul_le_mul_of_nonneg_left hH hpos) + (mul_le_mul_of_nonneg_right hnum hm)
  apply le_of_mul_le_mul_right (a := L) _ hL
  linear_combination hQ + hP + hctl

end
end BalancedRoughProof

open Finset Filter BalancedRoughProof

theorem Conjectures.Goldbach.BalancedRoughSmallFactorException : (by
  classical
  exact
    let eta : ℝ := 1 / (1 + Real.exp 1)
    let kappa : ℝ := 27 / 50000
    let tau : ℝ := 1 / 100000
    let J : ℝ := Real.log ((25027 : ℝ) / 24973)
    let C₂ : ℝ := ∏' ell : Nat.Primes, if 2 < ell.1 then 1 - 1 / ((ell.1 : ℝ) - 1)^2 else 1
    let H : ℕ → ℝ := fun N =>
      C₂ * (∏ ell ∈ N.primeFactors.filter (fun ell => 2 < ell),
        ((ell : ℝ) - 1) / ((ell : ℝ) - 2)) * (N : ℝ) / (Real.log (N : ℝ))^2
    let R : ℕ → ℕ := fun X => ⌊(X : ℝ)^(1 / 2 - kappa)⌋₊
    let P : ℕ → ℝ := fun N => (((Finset.range (N + 1)).filter (fun p => p.Prime ∧ Nat.Prime (N - p))).card : ℝ)
    let Qsmall : ℕ → ℕ → ℝ := fun X N => (((Finset.range (N + 1)).filter (fun p =>
      p.Prime ∧ ∃ r q : ℕ, Nat.Prime r ∧ Nat.Prime q ∧ r ≤ q ∧ r * q = N - p ∧
        (r : ℝ) ≥ ((N - p : ℕ) : ℝ)^eta ∧ r ≤ R X)).card : ℝ)
    ∃ delta C : ℝ, 0 < delta ∧ delta < 1 ∧ 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (((Finset.Ioc X (2 * X)).filter (fun N => Even N ∧
        Qsmall X N - P N + 2 * J * H N > tau * H N)).card : ℝ) ≤ C * (X : ℝ)^(1 - delta)) := by
  classical
  obtain ⟨C,hC,hcount⟩ := exceptional_count
  refine ⟨27/100000,C,by norm_num,by norm_num,hC,?_⟩
  apply eventually_atTop.mp
  filter_upwards [hcount,good_estimate] with X hcard hgood
  refine (Nat.cast_le.mpr (card_le_card ?_)).trans hcard
  intro n hn
  change n ∈ (win X).filter (fun n => Even n ∧
    Qsmall X n - P n + 2*J*H n > (1/100000)*H n) at hn
  obtain ⟨hnw,he,hgt⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hnw,lt_of_not_ge (fun h => hgt.not_ge (hgood n hnw he h))⟩
