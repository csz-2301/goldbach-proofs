import Conjectures.Goldbach.ArcMajorFloor

-- Arc model: u5n, ArcMajorFloor. Binary subset sums: l1ssandra, BlueLinnikFiveShiftSecondMoment.

open Finset Filter MeasureTheory GoldbachMajorArc
open scoped Topology BigOperators ComplexConjugate

noncomputable section
namespace ShortFiveMajor

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma phase_re (x : ℝ) : (phase x).re = Real.cos (2 * Real.pi * x) := by
  simp [phase, Complex.exp_re]

lemma coefficient_real (q m : ℕ) : ∃ r : ℝ, coefficient q m = (r : ℂ) := by
  induction q using Nat.recOnPosPrimePosCoprime with
  | zero => exact ⟨0, by simp [coefficient]⟩
  | one => exact ⟨1, by simp [coefficient_one]⟩
  | prime_pow p k hp hk =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero => exact ⟨localCoefficient p m, by simpa using coefficient_prime hp m⟩
      | succ j => exact ⟨0, by simpa using coefficient_higher_power hp j m⟩
  | coprime a b ha hb hab ia ib =>
    obtain ⟨r, hr⟩ := ia
    obtain ⟨s, hs⟩ := ib
    exact ⟨r * s, by rw [coefficient_mul (by omega) (by omega) hab, hr, hs,
      Complex.ofReal_mul]⟩

lemma coefficient_im (q m : ℕ) : (coefficient q m).im = 0 := by
  obtain ⟨r, hr⟩ := coefficient_real q m
  simp [hr]

def shiftedIntegrand (n d : ℕ) (t : ℝ) : ℂ :=
  integrand n t * phase ((d : ℝ) * t)

def shiftedModelPoint (n d q a : ℕ) (β : ℝ) : ℂ :=
  modelPoint n q a β * phase ((d : ℝ) * (center q a + β))

def shiftedMajor (n d : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (arcs n).indicator (shiftedIntegrand n d) t

def shiftedPiece (n d q a : ℕ) : ℂ :=
  ∫ β in leftEnd n q a..rightEnd n q a,
    shiftedIntegrand n d (center q a + β)

def shiftedMass (n d : ℕ) (b : ℝ) : ℝ :=
  ∫ β in -b..b, ‖kernel n β‖ ^ 2 * (phase ((d : ℝ) * β)).re

lemma shifted_point_error (n d q a : ℕ) (β : ℝ) :
    ‖shiftedIntegrand n d (center q a + β) - shiftedModelPoint n d q a β‖ =
      modelError n q a β := by
  rw [shiftedIntegrand, shiftedModelPoint, ← sub_mul, norm_mul, norm_phase, mul_one]
  rfl

lemma shifted_model_factor {n d : ℕ} (hd : d ≤ n) (q a : ℕ) (β : ℝ) :
    shiftedModelPoint n d q a β =
      (unitMean q a ^ 2 * phase (-((n - d : ℕ) : ℝ) * center q a)) *
        ((‖kernel n β‖ ^ 2 : ℝ) : ℂ) * phase ((d : ℝ) * β) := by
  have ht : phase (-(n : ℝ) * (center q a + β)) *
      phase ((d : ℝ) * (center q a + β)) =
      phase (-((n - d : ℕ) : ℝ) * center q a) *
        (phase (-(n : ℝ) * β) * phase ((d : ℝ) * β)) := by
    rw [← phase_add, ← phase_add, ← phase_add, Nat.cast_sub hd]
    congr 1
    ring
  calc
    _ = (unitMean q a) ^ 2 * (kernel n β) ^ 2 *
        (phase (-(n : ℝ) * (center q a + β)) *
          phase ((d : ℝ) * (center q a + β))) := by
      unfold shiftedModelPoint modelPoint
      ring
    _ = _ := by
      rw [ht, ← kernel_square_twist]
      ring

def PhaseSafe (n d : ℕ) : Prop :=
  ∀ β : ℝ, |β| ≤ width n 1 → 1 / 2 ≤ (phase ((d : ℝ) * β)).re

lemma phase_safe_of_scale {n d : ℕ}
    (hscale : 2 * Real.pi * (d : ℝ) * width n 1 ≤ 1) : PhaseSafe n d := by
  intro β hβ
  have ha : |2 * Real.pi * ((d : ℝ) * β)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), abs_mul,
      abs_of_nonneg (Nat.cast_nonneg d)]
    have h := mul_le_mul_of_nonneg_left hβ
      (by positivity : 0 ≤ 2 * Real.pi * (d : ℝ))
    nlinarith
  have hs : (2 * Real.pi * ((d : ℝ) * β)) ^ 2 ≤ 1 := by
    nlinarith [abs_le.mp ha]
  rw [phase_re]
  linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * ((d : ℝ) * β))]

lemma continuous_mass (n d : ℕ) :
    Continuous (fun β : ℝ => ‖kernel n β‖ ^ 2 * (phase ((d : ℝ) * β)).re) := by
  unfold kernel phase
  fun_prop

lemma width_le_first (n q : ℕ) : width n q ≤ width n 1 := by
  by_cases hq : q = 0
  · simp only [hq, width, Nat.cast_zero, Nat.cast_one, zero_mul, div_zero, one_mul]
    positivity
  · have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have heq : width n q = width n 1 / (q : ℝ) := by unfold width; simp; ring
    rw [heq]
    exact div_le_self (width_nonneg _ _) hq'

lemma shifted_mass_nonneg {n d : ℕ} (hs : PhaseSafe n d) {b : ℝ}
    (hb : 0 ≤ b) (hbf : b ≤ width n 1) : 0 ≤ shiftedMass n d b := by
  apply intervalIntegral.integral_nonneg (by linarith)
  intro β hβ
  have hp := hs β ((abs_le.mpr ⟨hβ.1, hβ.2⟩).trans hbf)
  exact mul_nonneg (sq_nonneg _) (by linarith)

lemma shifted_mass_mono {n d : ℕ} (hs : PhaseSafe n d) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ width n 1) :
    shiftedMass n d u ≤ shiftedMass n d v := by
  let f := fun β : ℝ => ‖kernel n β‖ ^ 2 * (phase ((d : ℝ) * β)).re
  have hc : Continuous f := continuous_mass n d
  have hl : 0 ≤ ∫ β in -v..-u, f β := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro β hβ
    have hp := hs β ((abs_le.mpr ⟨hβ.1, by linarith [hβ.2]⟩).trans hv)
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hr : 0 ≤ ∫ β in u..v, f β := by
    apply intervalIntegral.integral_nonneg huv
    intro β hβ
    have hp := hs β ((abs_le.mpr ⟨by linarith [hβ.1], hβ.2⟩).trans hv)
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-v) (-u)) (hc.intervalIntegrable (-u) u)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-v) u) (hc.intervalIntegrable u v)
  change (∫ β in -u..u, f β) ≤ ∫ β in -v..v, f β
  linarith

lemma shifted_mass_floor {n d : ℕ} (hs : PhaseSafe n d) {b : ℝ}
    (hb : 0 ≤ b) (hbf : b ≤ width n 1) :
    kernelMass n b / 2 ≤ shiftedMass n d b := by
  have hc : Continuous (fun β : ℝ => ‖kernel n β‖ ^ 2) := by
    unfold kernel phase
    fun_prop
  calc
    _ = ∫ β in -b..b, ‖kernel n β‖ ^ 2 * (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_mul_const]
      unfold kernelMass
      ring
    _ ≤ _ := intervalIntegral.integral_mono_on (by linarith)
      ((hc.mul_const _).intervalIntegrable _ _)
      ((continuous_mass n d).intervalIntegrable _ _) fun β hβ =>
        mul_le_mul_of_nonneg_left
          (hs β ((abs_le.mpr ⟨hβ.1, hβ.2⟩).trans hbf)) (sq_nonneg _)

def complexMass (n d : ℕ) (l u : ℝ) : ℂ :=
  ∫ β in l..u, ((‖kernel n β‖ ^ 2 : ℝ) : ℂ) * phase ((d : ℝ) * β)

lemma continuous_complex_mass (n d : ℕ) :
    Continuous (fun β : ℝ => ((‖kernel n β‖ ^ 2 : ℝ) : ℂ) * phase ((d : ℝ) * β)) := by
  unfold kernel phase
  fun_prop

lemma complex_mass_re (n d : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    (complexMass n d (-b) b).re = shiftedMass n d b := by
  unfold complexMass shiftedMass
  rw [intervalIntegral.integral_of_le (by linarith : -b ≤ b),
    intervalIntegral.integral_of_le (by linarith : -b ≤ b)]
  have hi : Integrable
      (fun β : ℝ => ((‖kernel n β‖ ^ 2 : ℝ) : ℂ) * phase ((d : ℝ) * β))
      (volume.restrict (Set.Ioc (-b) b)) :=
    (continuous_complex_mass n d).integrableOn_Ioc
  have hh := (integral_re hi).symm
  change (∫ β in Set.Ioc (-b) b,
    ((‖kernel n β‖ ^ 2 : ℝ) : ℂ) * phase ((d : ℝ) * β)).re =
    ∫ β in Set.Ioc (-b) b,
      (((‖kernel n β‖ ^ 2 : ℝ) : ℂ) * phase ((d : ℝ) * β)).re at hh
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using hh

def shiftedModelPiece (n d q a : ℕ) : ℂ :=
  (unitMean q a ^ 2 * phase (-((n - d : ℕ) : ℝ) * center q a)) *
    complexMass n d (leftEnd n q a) (rightEnd n q a)

lemma shifted_model_piece_eq {n d : ℕ} (hd : d ≤ n) (q a : ℕ) :
    (∫ β in leftEnd n q a..rightEnd n q a, shiftedModelPoint n d q a β) =
      shiftedModelPiece n d q a := by
  simp_rw [shifted_model_factor hd]
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  unfold shiftedModelPiece complexMass
  ring

set_option maxHeartbeats 2000000 in
lemma shifted_piece_error {n d q a : ℕ} (hd : d ≤ n) (hq : 0 < q) (ha : a ≤ q) :
    ‖shiftedPiece n d q a - shiftedModelPiece n d q a‖ ≤
      ∫ β in -(width n q)..width n q, modelError n q a β := by
  have hi : Continuous (fun β => shiftedIntegrand n d (center q a + β)) := by
    unfold shiftedIntegrand integrand primeSum phase
    fun_prop
  have hm : Continuous (shiftedModelPoint n d q a) := by
    unfold shiftedModelPoint modelPoint kernel phase
    fun_prop
  have ⟨hl, hord, hr⟩ := clipped_order (n := n) hq ha
  rw [shiftedPiece, ← shifted_model_piece_eq hd q a, ← intervalIntegral.integral_sub
    (hi.intervalIntegrable _ _) (hm.intervalIntegrable _ _)]
  apply (intervalIntegral.norm_integral_le_integral_norm hord).trans
  simp_rw [shifted_point_error]
  have hc : Continuous (modelError n q a) := by
    unfold modelError integrand primeSum kernel phase
    fun_prop
  exact intervalIntegral.integral_mono_interval hl hord hr
    (Eventually.of_forall fun _ => norm_nonneg _) (hc.intervalIntegrable _ _)

lemma shifted_arc_indicator_sum {n : ℕ} (hn : 2 * (cutoff n) ^ 2 < n) (d : ℕ) (t : ℝ) :
    (arcs n).indicator (shiftedIntegrand n d) t =
      ∑ q ∈ Icc 1 (cutoff n), ∑ a ∈ numerators q,
        (window n q a).indicator (shiftedIntegrand n d) t := by
  classical
  have hI (s : Set ℝ) : s.indicator (shiftedIntegrand n d) t =
      s.indicator (integrand n) t * phase ((d : ℝ) * t) := by
    by_cases ht : t ∈ s <;> simp [Set.indicator, ht, shiftedIntegrand]
  simp_rw [hI, arc_indicator_sum hn, sum_mul]

lemma shifted_major_split {n : ℕ} (hn : 2 * (cutoff n) ^ 2 < n) (d : ℕ) :
    shiftedMajor n d =
      ∑ q ∈ Icc 1 (cutoff n), ∑ a ∈ numerators q, shiftedPiece n d q a := by
  have hc : Continuous (shiftedIntegrand n d) := by
    unfold shiftedIntegrand integrand primeSum phase
    fun_prop
  have hI (q a : ℕ) : IntervalIntegrable
      ((window n q a).indicator (shiftedIntegrand n d)) volume 0 1 :=
    ⟨(hc.intervalIntegrable 0 1).1.indicator measurableSet_Icc,
      (hc.intervalIntegrable 0 1).2.indicator measurableSet_Icc⟩
  unfold shiftedMajor
  simp_rw [shifted_arc_indicator_sum hn d]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro q hq
    rw [intervalIntegral.integral_finsetSum (fun a _ => hI q a)]
    exact sum_congr rfl fun a ha => indicator_clipped (mem_Icc.mp hq).1
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ha).1)) _
  · intro q _
    exact ⟨integrable_finsetSum _ (fun a _ => (hI q a).1),
      integrable_finsetSum _ (fun a _ => (hI q a).2)⟩

lemma interior_order {q a : ℕ} (hq : 1 < q) (ha : a ∈ numerators q) :
    0 < a ∧ a < q := by
  obtain ⟨h, hc⟩ := mem_filter.mp ha
  have hle : a ≤ q := Nat.le_of_lt_succ (mem_range.mp h)
  have ha0 : a ≠ 0 := by rintro rfl; simp [Nat.Coprime] at hc; omega
  have hne : a ≠ q := by rintro rfl; simp [Nat.Coprime] at hc; omega
  omega

lemma uncut {n q a : ℕ} (hn : 2 * (cutoff n) ^ 2 < n)
    (hq : 1 < q) (ha : a ∈ numerators q) :
    leftEnd n q a = -(width n q) ∧ rightEnd n q a = width n q := by
  obtain ⟨ha₁, haq⟩ := interior_order hq ha
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hw := width_le_unit hn (by omega : 0 < q)
  have hc₁ : 1 / (q : ℝ) ≤ center q a :=
    div_le_div_of_nonneg_right (by exact_mod_cast ha₁) hq'.le
  have hc₂ : center q a + 1 / q ≤ 1 := by
    rw [center, ← add_div, div_le_one hq']
    exact_mod_cast (Nat.succ_le_of_lt haq)
  unfold leftEnd rightEnd
  rw [max_eq_left (by linarith), min_eq_left (by linarith)]
  constructor <;> ring

lemma phase_neg_nat (m : ℕ) : phase (-(m : ℝ)) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I (-(m : ℤ)) using 2
  push_cast
  ring

lemma shifted_endpoint_models {n : ℕ} (hn : 2 * (cutoff n) ^ 2 < n) (d : ℕ) :
    (∑ a ∈ numerators 1, shiftedModelPiece n d 1 a) =
      complexMass n d (-(width n 1)) (width n 1) := by
  let w := width n 1
  have hw : 0 ≤ w := width_nonneg _ _
  have hw1 : w ≤ 1 := by simpa [w] using width_le_unit hn (by decide : 0 < 1)
  have h0 : leftEnd n 1 0 = 0 ∧ rightEnd n 1 0 = w := by
    change max (0 / (1 : ℝ) - w) 0 - 0 / 1 = 0 ∧
      min (0 / 1 + w) 1 - 0 / 1 = w
    simp [hw, hw1]
  have h1 : leftEnd n 1 1 = -w ∧ rightEnd n 1 1 = 0 := by
    change max (1 / (1 : ℝ) - w) 0 - 1 / 1 = -w ∧
      min (1 / 1 + w) 1 - 1 / 1 = 0
    rw [one_div_one, max_eq_left (by linarith), min_eq_right (by linarith)]
    constructor <;> ring
  have hu (a : ℕ) : unitMean 1 a = 1 := by
    rw [unitMean_eq_ram (by simp), ram_one]
    simp
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_complex_mass n d).intervalIntegrable (μ := volume) (-w) 0)
    ((continuous_complex_mass n d).intervalIntegrable 0 w)
  have hnSet : numerators 1 = {0, 1} := by decide
  rw [hnSet]
  simp only [sum_insert (by decide : (0 : ℕ) ∉ {1}), sum_singleton,
    shiftedModelPiece, h0.1, h0.2, h1.1, h1.2, hu, center, Nat.cast_zero,
    Nat.cast_one, div_one, mul_zero, mul_one, one_pow, one_mul, phase_neg_nat]
  have hz : phase 0 = 1 := by simp [phase]
  rw [hz, one_mul, add_comm]
  exact hadd

lemma shifted_model_by_denominator {n q : ℕ} (hn : 2 * (cutoff n) ^ 2 < n)
    (hq : 0 < q) (d : ℕ) :
    (∑ a ∈ numerators q, shiftedModelPiece n d q a) =
      coefficient q (n - d) * complexMass n d (-(width n q)) (width n q) := by
  rcases eq_or_lt_of_le (show 1 ≤ q by omega) with h | h
  · subst q
    rw [coefficient_one, one_mul]
    exact shifted_endpoint_models hn d
  · have hs : numerators q = (range q).filter (fun a => a.Coprime q) := by
      ext a
      constructor
      · intro ha
        exact mem_filter.mpr ⟨mem_range.mpr (interior_order h ha).2, (mem_filter.mp ha).2⟩
      · intro ha
        exact mem_filter.mpr ⟨mem_range.mpr
          (by have := mem_range.mp (mem_filter.mp ha).1; omega), (mem_filter.mp ha).2⟩
    rw [← sum_centers_eq_coefficient, ← hs, sum_mul]
    apply sum_congr rfl
    intro a ha
    obtain ⟨hl, hr⟩ := uncut hn h ha
    simp only [shiftedModelPiece, hl, hr, center]

def modeledShift (n d : ℕ) : ℂ :=
  ∑ q ∈ Icc 1 (cutoff n), coefficient q (n - d) *
    complexMass n d (-(width n q)) (width n q)

lemma shifted_major_error {n d : ℕ} (hn : 2 * (cutoff n) ^ 2 < n) (hd : d ≤ n) :
    ‖shiftedMajor n d - modeledShift n d‖ ≤ totalArcError n := by
  have hm : modeledShift n d =
      ∑ q ∈ Icc 1 (cutoff n), ∑ a ∈ numerators q, shiftedModelPiece n d q a :=
    sum_congr rfl fun q hq => (shifted_model_by_denominator hn (mem_Icc.mp hq).1 d).symm
  rw [shifted_major_split hn, hm, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  unfold totalArcError
  apply sum_le_sum
  intro q hq
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ a ∈ numerators q,
        ∫ β in -(width n q)..width n q, modelError n q a β :=
      sum_le_sum fun a ha => shifted_piece_error hd (mem_Icc.mp hq).1
        (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ha).1))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ =>
      intervalIntegral.integral_nonneg (by linarith [width_nonneg n q]) fun _ _ => norm_nonneg _

lemma modeled_shift_re (n d : ℕ) :
    (modeledShift n d).re = ∑ q ∈ Icc 1 (cutoff n),
      (coefficient q (n - d)).re * shiftedMass n d (width n q) := by
  rw [modeledShift, Complex.re_sum]
  apply sum_congr rfl
  intro q hq
  rw [Complex.mul_re, coefficient_im, zero_mul, sub_zero,
    complex_mass_re n d _ (width_nonneg n q)]

lemma modeled_shift_floor {n d : ℕ} (hn : 0 < n) (he : Even (n - d))
    (hs : PhaseSafe n d) : (n : ℝ) / 144 ≤ (modeledShift n d).re := by
  let W := fun q : ℕ => if q ≤ cutoff n then shiftedMass n d (width n q) else 0
  have hw0 : ∀ q, 0 ≤ W q := by
    intro q
    dsimp only [W]
    split_ifs
    · exact shifted_mass_nonneg hs (width_nonneg _ _) (width_le_first _ _)
    · exact le_rfl
  have hmono : ∀ i j : ℕ, 0 < i → i ≤ j → W j ≤ W i := by
    intro i j hi hij
    by_cases hj : j ≤ cutoff n
    · simp only [W, ite_eq_left hj, ite_eq_left (hij.trans hj)]
      apply shifted_mass_mono hs (width_nonneg _ _) ?_ (width_le_first _ _)
      have hnr : (0 : ℝ) < n := by exact_mod_cast hn
      have hir : (0 : ℝ) < i := by exact_mod_cast hi
      unfold width
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hir hnr)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hnr.le)
    · rw [show W j = 0 by simp [W, hj]]
      exact hw0 i
  have hcut : ∀ q, cutoff n < q → W q = 0 := by
    intro q hq
    simp [W, not_le.mpr hq]
  have har := arithmetic_floor he W hw0 hmono hcut
  have hr : (modeledShift n d).re =
      ∑ q ∈ Icc 1 (cutoff n), (coefficient q (n - d)).re * W q := by
    rw [modeled_shift_re]
    apply sum_congr rfl
    intro q hq
    simp only [W, ite_eq_left (mem_Icc.mp hq).2]
  rw [← hr] at har
  have hQ : (1 : ℝ) ≤ cutoff n := by exact_mod_cast cutoff_positive n
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hwidth : 1 / (6 * (n : ℝ)) ≤ width n 1 := by
    rw [width, Nat.cast_one, one_mul]
    apply (div_le_div_iff₀ (by positivity) hnr).mpr
    nlinarith only [hnr, mul_nonneg (sub_nonneg.mpr hQ) hnr.le]
  have hmass := kernelMass_floor hn hwidth
  have hhalf := shifted_mass_floor hs (width_nonneg n 1) le_rfl
  rw [show W 1 = shiftedMass n d (width n 1) by simp [W, cutoff_positive n]] at har
  linarith

lemma shifted_major_floor {n d : ℕ} (hn : 2 * (cutoff n) ^ 2 < n)
    (hd : d ≤ n) (he : Even (n - d)) (hs : PhaseSafe n d)
    (herr : totalArcError n ≤ (n : ℝ) / 288) :
    (n : ℝ) / 288 ≤ (shiftedMajor n d).re := by
  have hp := modeled_shift_floor (show 0 < n by omega) he hs
  have hdiff := Complex.re_le_norm (modeledShift n d - shiftedMajor n d)
  rw [Complex.sub_re, norm_sub_rev] at hdiff
  linarith [shifted_major_error hn hd]

lemma eventually_cutoff_small :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 64 * (cutoff n : ℝ) ^ 2 < (n : ℝ) := by
  have h : Tendsto (fun n : ℕ => (Real.log n) ^ 4 / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast, Real.rpow_ofNat, Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop (4 : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    h.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 16384)] with n hn hl
  refine ⟨hn, ?_⟩
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl' := (div_lt_iff₀ hnr).mp hl
  have hb := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (cutoff n))
    (cutoff_le_log_sq hn) 2
  nlinarith only [hb, hl']

lemma phase_safe_of_square {n d : ℕ} (hn : 0 < n)
    (hq : 64 * (cutoff n : ℝ) ^ 2 < (n : ℝ)) (hd : d ^ 2 ≤ n) : PhaseSafe n d := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hdr : (d : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hd
  have hprod : (8 * (d : ℝ) * cutoff n) ^ 2 ≤
      64 * (n : ℝ) * (cutoff n : ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hdr (sq_nonneg (cutoff n : ℝ))]
  have hlt : 64 * (n : ℝ) * (cutoff n : ℝ) ^ 2 < (n : ℝ) ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_left hq hnr]
  have hsquare := hprod.trans_lt hlt
  have h8 : 8 * (d : ℝ) * cutoff n < (n : ℝ) :=
    (sq_lt_sq₀ (by positivity) hnr.le).mp hsquare
  have hpi : 2 * Real.pi ≤ (8 : ℝ) := by linarith [Real.pi_lt_four]
  have hsmall : 2 * Real.pi * (d : ℝ) * cutoff n ≤ (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hpi
      (mul_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg (cutoff n)))
    nlinarith only [h, h8]
  apply phase_safe_of_scale
  rw [width, Nat.cast_one, one_mul, ← mul_div_assoc]
  exact (div_le_one hnr).mpr hsmall

lemma eventually_uniform_major : ∀ᶠ n : ℕ in atTop,
    ∀ d : ℕ, d ^ 2 ≤ n → Even (n - d) → (n : ℝ) / 288 ≤ (shiftedMajor n d).re := by
  have hsmall := totalArcError_sublinear.eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 288)
  filter_upwards [eventually_cutoff_small, cutoff_separated, hsmall] with n hn hsep herr
  intro d hd he
  have hnr : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdn : d ≤ n := by
    by_cases hzero : d = 0
    · omega
    · have h1 : 1 ≤ d := by omega
      have hm := Nat.mul_le_mul_left d h1
      exact (show d ≤ d ^ 2 by simpa [pow_two] using hm).trans hd
  apply shifted_major_floor hsep hdn he (phase_safe_of_square (by omega) hn.2 hd)
  nlinarith [(div_lt_iff₀ hnr).mp herr]

lemma pow2_sum_lt (m : ℕ) (S : Finset ℕ) (hS : ∀ j ∈ S, j < m) :
    (∑ j ∈ S, (2 : ℕ) ^ j) < 2 ^ m := by
  have hgeom : ∀ n : ℕ, (∑ j ∈ range n, (2 : ℕ) ^ j) + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      omega
  have hsub : S ⊆ range m := fun j hj => mem_range.mpr (hS j hj)
  have hle : (∑ j ∈ S, (2 : ℕ) ^ j) ≤ ∑ j ∈ range m, (2 : ℕ) ^ j :=
    sum_le_sum_of_subset hsub
  have hm := hgeom m
  omega

lemma pow2_sum_inj : Function.Injective (fun J : Finset ℕ => ∑ j ∈ J, (2 : ℕ) ^ j) := by
  classical
  intro A B hab
  dsimp only at hab
  by_contra hne
  have hsd : (symmDiff A B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hne (symmDiff_eq_bot.mp hemp)
  let m := (symmDiff A B).max' hsd
  have hm_mem : m ∈ symmDiff A B := max'_mem _ hsd
  have hgt_eq : A.filter (fun j => m < j) = B.filter (fun j => m < j) := by
    ext j
    simp only [mem_filter]
    constructor
    · rintro ⟨hjA, hmj⟩
      refine ⟨?_, hmj⟩
      by_contra hjB
      have hsdj : j ∈ symmDiff A B := mem_symmDiff.mpr (Or.inl ⟨hjA, hjB⟩)
      have := le_max' (symmDiff A B) j hsdj
      omega
    · rintro ⟨hjB, hmj⟩
      refine ⟨?_, hmj⟩
      by_contra hjA
      have hsdj : j ∈ symmDiff A B := mem_symmDiff.mpr (Or.inr ⟨hjB, hjA⟩)
      have := le_max' (symmDiff A B) j hsdj
      omega
  have hsplitA := (sum_filter_add_sum_filter_not A (fun j => m < j) (fun j => (2 : ℕ) ^ j)).symm
  have hsplitB := (sum_filter_add_sum_filter_not B (fun j => m < j) (fun j => (2 : ℕ) ^ j)).symm
  rw [hsplitA, hsplitB, hgt_eq] at hab
  have hle_eq : (∑ j ∈ A.filter (fun j => ¬ m < j), (2 : ℕ) ^ j) =
      ∑ j ∈ B.filter (fun j => ¬ m < j), (2 : ℕ) ^ j :=
    Nat.add_left_cancel hab
  rcases mem_symmDiff.mp hm_mem with ⟨hmA, hmB⟩ | ⟨hmB, hmA⟩
  · have hge : 2 ^ m ≤ ∑ j ∈ A.filter (fun j => ¬ m < j), (2 : ℕ) ^ j :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hmA, Nat.not_lt.mpr le_rfl⟩)
    have hlt : (∑ j ∈ B.filter (fun j => ¬ m < j), (2 : ℕ) ^ j) < 2 ^ m :=
      pow2_sum_lt m _ (fun j hj => by
        obtain ⟨hjB, hjle⟩ := mem_filter.mp hj
        have : j ≠ m := fun h => hmB (h ▸ hjB)
        omega)
    omega
  · have hge : 2 ^ m ≤ ∑ j ∈ B.filter (fun j => ¬ m < j), (2 : ℕ) ^ j :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hmB, Nat.not_lt.mpr le_rfl⟩)
    have hlt : (∑ j ∈ A.filter (fun j => ¬ m < j), (2 : ℕ) ^ j) < 2 ^ m :=
      pow2_sum_lt m _ (fun j hj => by
        obtain ⟨hjA, hjle⟩ := mem_filter.mp hj
        have : j ≠ m := fun h => hmA (h ▸ hjA)
        omega)
    omega

def shiftSet (L : ℕ) : Finset ℕ :=
  ((Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, (2 : ℕ) ^ j)

lemma shift_card (L : ℕ) : (shiftSet L).card = L.choose 5 := by
  rw [shiftSet, card_image_of_injective _ pow2_sum_inj, card_powersetCard]
  simp

lemma shift_bound {L d : ℕ} (hd : d ∈ shiftSet L) : d ≤ 5 * 2 ^ L := by
  obtain ⟨J, hJ, rfl⟩ := mem_image.mp hd
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hJ
  calc
    _ ≤ ∑ _j ∈ J, (2 : ℕ) ^ L := by
      apply sum_le_sum
      intro j hj
      gcongr
      exact (mem_Icc.mp (hsub hj)).2
    _ = _ := by simp [hcard, mul_comm]

lemma shift_even {L d : ℕ} (hd : d ∈ shiftSet L) : Even d := by
  obtain ⟨J, hJ, rfl⟩ := mem_image.mp hd
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hJ
  apply even_iff_two_dvd.mpr
  apply Finset.dvd_sum
  intro j hj
  have hjpos : 0 < j := (mem_Icc.mp (hsub hj)).1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hjpos)
  rw [pow_succ]
  exact dvd_mul_left _ _

lemma shift_square {n L d : ℕ} (hn : 0 < n) (hL : 1 ≤ L)
    (hlog : 20 * L ≤ Nat.log 2 n) (hd : d ∈ shiftSet L) : d ^ 2 ≤ n := by
  have hbound := shift_bound hd
  have h18 : (25 : ℕ) ≤ 2 ^ (18 * L) := by
    calc
      25 ≤ (2 : ℕ) ^ 18 := by norm_num
      _ ≤ _ := by gcongr; omega
  calc
    d ^ 2 ≤ (5 * 2 ^ L) ^ 2 := by gcongr
    _ = 25 * 2 ^ (2 * L) := by rw [mul_pow, ← pow_mul, mul_comm L 2]; norm_num
    _ ≤ 2 ^ (18 * L) * 2 ^ (2 * L) := Nat.mul_le_mul_right _ h18
    _ = 2 ^ (20 * L) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ Nat.log 2 n := by gcongr
    _ ≤ n := Nat.pow_log_le_self 2 (by omega)

lemma eventually_length_large : ∀ᶠ n : ℕ in atTop, 10 ≤ Nat.log 2 n / 20 := by
  filter_upwards [eventually_ge_atTop ((2 : ℕ) ^ 200)] with n hn
  have hn0 : n ≠ 0 := by
    have : 0 < (2 : ℕ) ^ 200 := by positivity
    omega
  have hh : 200 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) hn0).mpr hn
  omega

lemma shift_card_lower {L : ℕ} (hL : 10 ≤ L) :
    (L : ℝ) ^ 5 / 3840 ≤ ((shiftSet L).card : ℝ) := by
  rw [shift_card]
  have hr : (10 : ℝ) ≤ L := by exact_mod_cast hL
  have h1 : (0 : ℝ) ≤ L - 1 := by linarith
  have h2 : (0 : ℝ) ≤ L - 2 := by linarith
  have h3 : (0 : ℝ) ≤ L - 3 := by linarith
  have h4 : (0 : ℝ) ≤ L - 4 := by linarith
  have hh := congrArg (fun x : ℕ => (x : ℝ))
    (Nat.descFactorial_eq_factorial_mul_choose L 5)
  norm_num only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero,
    mul_one, Nat.factorial, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_sub (by omega : 2 ≤ L),
    Nat.cast_sub (by omega : 3 ≤ L), Nat.cast_sub (by omega : 4 ≤ L)] at hh
  have hp : ((L : ℝ) / 2) ^ 5 ≤
      ((L : ℝ) - 4) * ((L : ℝ) - 3) * ((L : ℝ) - 2) * ((L : ℝ) - 1) * (L : ℝ) := by
    calc
      _ = ((L : ℝ) / 2) * ((L : ℝ) / 2) * ((L : ℝ) / 2) *
          ((L : ℝ) / 2) * ((L : ℝ) / 2) := by ring
      _ ≤ _ := by gcongr <;> first | positivity | linarith
  nlinarith only [hp, hh]

lemma sum_major_eq (n : ℕ) (D : Finset ℕ) :
    (∫ t in (0 : ℝ)..1, (arcs n).indicator
      (fun t => primeSum n t ^ 2 * (∑ d ∈ D, phase ((d : ℝ) * t)) *
        phase (-(n : ℝ) * t)) t) = ∑ d ∈ D, shiftedMajor n d := by
  classical
  have hpoint (t : ℝ) : (arcs n).indicator
      (fun t => primeSum n t ^ 2 * (∑ d ∈ D, phase ((d : ℝ) * t)) *
        phase (-(n : ℝ) * t)) t =
      ∑ d ∈ D, (arcs n).indicator (shiftedIntegrand n d) t := by
    by_cases ht : t ∈ arcs n
    · simp only [Set.indicator_of_mem ht]
      rw [mul_sum, sum_mul]
      apply sum_congr rfl
      intro d hd
      unfold shiftedIntegrand integrand
      ring
    · simp only [Set.indicator_of_notMem ht, sum_const_zero]
  have hA : MeasurableSet (arcs n) := by
    unfold arcs
    measurability
  have hI (d : ℕ) : IntervalIntegrable
      ((arcs n).indicator (shiftedIntegrand n d)) volume 0 1 := by
    have hc : Continuous (shiftedIntegrand n d) := by
      unfold shiftedIntegrand integrand primeSum phase
      fun_prop
    exact ⟨(hc.intervalIntegrable 0 1).1.indicator hA,
      (hc.intervalIntegrable 0 1).2.indicator hA⟩
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun d _ => hI d)]
  rfl

end ShortFiveMajor

open ShortFiveMajor

theorem Conjectures.Goldbach.BlueLinnikFiveShortMajorMass : (by
  classical
  exact
    let E := fun x : ℝ => Complex.exp (((2*Real.pi*x:ℝ):ℂ)*Complex.I)
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
    let L := Nat.log 2 n / 20
    let D := ((Finset.Icc 1 L).powersetCard 5).image (fun J => ∑ j ∈ J, 2^j)
    let S := fun t : ℝ => ∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, (Real.log p:ℂ)*E ((p:ℝ)*t)
    let G := fun t : ℝ => ∑ d ∈ D.filter (fun d => d < n), E ((d:ℝ)*t)
    let Q := Nat.log 2 (n+2)^2
    let A := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧ |t-(a:ℝ)/q| ≤ (Q:ℝ)/(q*(n:ℝ))}
    c*(n:ℝ)*(L:ℝ)^5 ≤ (intervalIntegral (A.indicator (fun t => (S t)^2*G t*E (-(n:ℝ)*t))) 0 1 MeasureTheory.volume).re) := by
  dsimp only
  have h := eventually_uniform_major.and eventually_length_large
  obtain ⟨T, hT⟩ := eventually_atTop.mp h
  refine ⟨(1 / 1105920 : ℝ), by positivity, max 4 T, le_max_left 4 T, ?_⟩
  intro n hn he
  let L := Nat.log 2 n / 20
  obtain ⟨hU, hL⟩ := hT n ((le_max_right 4 T).trans hn)
  have hn4 : 4 ≤ n := (le_max_left 4 T).trans hn
  have hsquare : ∀ d ∈ shiftSet L, d ^ 2 ≤ n := by
    intro d hd
    exact shift_square (by omega) (by dsimp [L]; omega) (by dsimp [L]; omega) hd
  have hlt : ∀ d ∈ shiftSet L, d < n := by
    intro d hd
    by_contra hnot
    have hnd : n ≤ d := by omega
    have hsq : n ^ 2 ≤ d ^ 2 := by gcongr
    nlinarith [hsquare d hd]
  have hfilter : (shiftSet L).filter (fun d => d < n) = shiftSet L :=
    filter_eq_self.mpr hlt
  have hcard := shift_card_lower (show 10 ≤ L from hL)
  have hS (t : ℝ) : (∑ p ∈ (range (n + 1)).filter Nat.Prime,
      (Real.log (p : ℝ) : ℂ) * phase ((p : ℝ) * t)) = primeSum n t := by
    rw [primeSum, sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases hprime : p.Prime <;> simp [primeWeight, hprime]
  change (1 / 1105920 : ℝ) * (n : ℝ) * (L : ℝ) ^ 5 ≤
    (∫ t in (0 : ℝ)..1, (arcs n).indicator
      (fun t => (∑ p ∈ (range (n + 1)).filter Nat.Prime,
        (Real.log (p : ℝ) : ℂ) * phase ((p : ℝ) * t)) ^ 2 *
        (∑ d ∈ (shiftSet L).filter (fun d => d < n), phase ((d : ℝ) * t)) *
        phase (-(n : ℝ) * t)) t).re
  simp_rw [hS]
  rw [sum_major_eq, hfilter, Complex.re_sum]
  calc
    _ = ((n : ℝ) / 288) * ((L : ℝ) ^ 5 / 3840) := by ring
    _ ≤ ((n : ℝ) / 288) * ((shiftSet L).card : ℝ) :=
      mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = ∑ _d ∈ shiftSet L, (n : ℝ) / 288 := by simp; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      have hpar : Even (n - d) := by
        obtain ⟨a, ha⟩ := he
        obtain ⟨b, hb⟩ := shift_even hd
        refine ⟨a - b, ?_⟩
        have := hlt d hd
        omega
      exact hU d (hsquare d hd) hpar

