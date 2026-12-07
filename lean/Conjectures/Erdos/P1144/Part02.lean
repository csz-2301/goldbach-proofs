import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Bound
import Mathlib.Tactic.GCongr
import Conjectures.Erdos.P1144.Part01
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Sups
import Mathlib.NumberTheory.SmoothNumbers

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperCandidateNegativeTail.lean.
section

open MeasureTheory Set

namespace Erdos.Problem1144










theorem candidate_integrable_weighted_negativePart
    {τ : Type*} [MeasurableSpace τ] {μ : Measure τ}
    {a w : τ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hwa : Integrable (fun t ↦ w t * a t) μ) :
    Integrable (fun t ↦ w t * max (-a t) 0) μ := by
  convert hwa.neg.real_toNNReal using 1
  ext t
  simp only [Real.coe_toNNReal', Pi.neg_apply]
  by_cases ha : 0 ≤ a t
  · rw [max_eq_right (neg_nonpos.mpr ha), mul_zero,
      max_eq_right (neg_nonpos.mpr (mul_nonneg (hw t) ha))]
  · rw [max_eq_left (by linarith : 0 ≤ -a t),
      max_eq_left (by nlinarith [hw t] : 0 ≤ -(w t * a t))]
    ring



theorem candidate_weighted_negativePart_le
    {τ : Type*} [MeasurableSpace τ] {μ : Measure τ}
    {a w : τ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ t, 0 ≤ w t) (hwi : Integrable w μ)
    (hwa : Integrable (fun t ↦ w t * a t) μ)
    (ha : ∀ᵐ t ∂μ, a t ≤ M)
    (htransform : 0 ≤ ∫ t, w t * a t ∂μ) :
    (∫ t, w t * max (-a t) 0 ∂μ) ≤ M * ∫ t, w t ∂μ := by
  have hn := candidate_integrable_weighted_negativePart hw hwa
  have hp := hwa.real_toNNReal
  have hdecomp := integral_eq_integral_pos_part_sub_integral_neg_part hwa
  have hneg : (∫ t, (Real.toNNReal (-(w t * a t)) : ℝ) ∂μ) =
      ∫ t, w t * max (-a t) 0 ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [Real.coe_toNNReal']
    by_cases ha : 0 ≤ a t
    · rw [max_eq_right (neg_nonpos.mpr (mul_nonneg (hw t) ha)),
        max_eq_right (neg_nonpos.mpr ha), mul_zero]
    · rw [max_eq_left (by nlinarith [hw t] : 0 ≤ -(w t * a t)),
        max_eq_left (by linarith : 0 ≤ -a t)]
      ring
  have hpos : (∫ t, (Real.toNNReal (w t * a t) : ℝ) ∂μ) ≤
      M * ∫ t, w t ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_ae hp (hwi.const_mul M) ?_
    filter_upwards [ha] with t ht
    simp only [Real.coe_toNNReal']
    exact max_le (by nlinarith [hw t]) (mul_nonneg hM (hw t))
  rw [hneg] at hdecomp
  linarith



theorem candidate_negativeTail_measure_le_of_weighted_budget
    {τ : Type*} [MeasurableSpace τ] {μ ν : Measure τ} [IsFiniteMeasure ν]
    {a w : τ → ℝ} {b c B : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hw : ∀ t, 0 ≤ w t)
    (hwa : Integrable (fun t ↦ w t * a t) μ)
    (hν : ν ≤ μ) (hwindow : ∀ᵐ t ∂ν, c ≤ w t)
    (hbudget : (∫ t, w t * max (-a t) 0 ∂μ) ≤ B) :
    ν.real {t | a t < -b} ≤ B / (b * c) := by
  have hneg := candidate_integrable_weighted_negativePart hw hwa
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := ν)
    (f := fun t ↦ w t * max (-a t) 0)
    (ae_of_all _ fun t ↦ mul_nonneg (hw t) (le_max_right _ _))
    (hneg.mono_measure hν) (b * c)
  have hsub : ∀ᵐ t ∂ν, t ∈ {t | a t < -b} →
      t ∈ {t | b * c ≤ w t * max (-a t) 0} := by
    filter_upwards [hwindow] with t hwt ht
    change a t < -b at ht
    have hm : b ≤ max (-a t) 0 := le_trans (by linarith) (le_max_left _ _)
    calc
      b * c ≤ max (-a t) 0 * w t := mul_le_mul hm hwt hc.le
        (le_max_right _ _)
      _ = w t * max (-a t) 0 := mul_comm _ _
  have hint : (∫ t, w t * max (-a t) 0 ∂ν) ≤ B :=
    (integral_mono_measure hν
      (ae_of_all _ fun t ↦ mul_nonneg (hw t) (le_max_right _ _)) hneg).trans hbudget
  apply (le_div_iff₀ (mul_pos hb hc)).mpr
  calc
    ν.real {t | a t < -b} * (b * c) ≤
        (b * c) * ν.real {t | b * c ≤ w t * max (-a t) 0} := by
      have hm : ν.real {t | a t < -b} ≤
          ν.real {t | b * c ≤ w t * max (-a t) 0} :=
        ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae hsub)
      nlinarith [mul_pos hb hc]
    _ ≤ B := hmarkov.trans hint

private theorem candidate_integral_tail_indicator
    {τ : Type*} [MeasurableSpace τ] {ν : Measure τ}
    {a : τ → ℝ} {b : ℝ} (ha : Measurable a) :
    (∫ t, (if a t < -b then (1 : ℝ) else 0) ∂ν) =
      ν.real {t | a t < -b} := by
  simpa only [Set.indicator, Set.mem_setOf_eq, smul_eq_mul, mul_one] using
    (integral_indicator_const (μ := ν) (1 : ℝ)
      (measurableSet_lt ha measurable_const))



theorem candidate_integral_negativeTail_eq_occupation
    {Ω τ : Type*} [MeasurableSpace Ω] [MeasurableSpace τ]
    {Q : Measure Ω} {ν : Measure τ} [IsFiniteMeasure Q] [IsFiniteMeasure ν]
    {a : Ω × τ → ℝ} {b : ℝ} (ha : Measurable a) :
    (∫ t, Q.real {ω | a (ω, t) < -b} ∂ν) =
      ∫ ω, ν.real {t | a (ω, t) < -b} ∂Q := by
  have hi : Integrable (fun z : Ω × τ ↦ if a z < -b then (1 : ℝ) else 0)
      (Q.prod ν) := by
    let E : Set (Ω × τ) := {z | a z < -b}
    have hE : MeasurableSet E := measurableSet_lt ha measurable_const
    apply ((integrable_const (μ := Q.prod ν) (1 : ℝ)).indicator hE).congr
    apply ae_of_all
    intro z
    by_cases hz : a z < -b
    · have hzE : z ∈ E := hz
      rw [Set.indicator_of_mem hzE]
      exact (ite_eq_left hz).symm
    · have hzE : z ∉ E := hz
      rw [Set.indicator_of_notMem hzE]
      exact (ite_eq_right hz).symm
  have hf := integral_integral_swap (f := fun ω t ↦
    if a (ω, t) < -b then (1 : ℝ) else 0) hi
  have hl : ∀ ω, (∫ t, (if a (ω, t) < -b then (1 : ℝ) else 0) ∂ν) =
      ν.real {t | a (ω, t) < -b} := fun ω ↦
    candidate_integral_tail_indicator (ha.comp measurable_prodMk_left)
  have hr : ∀ t, (∫ ω, (if a (ω, t) < -b then (1 : ℝ) else 0) ∂Q) =
      Q.real {ω | a (ω, t) < -b} := fun t ↦
    candidate_integral_tail_indicator (ha.comp measurable_prodMk_right)
  simp_rw [hl, hr] at hf
  exact hf.symm

theorem candidate_integrable_negativeTail_occupation
    {Ω τ : Type*} [MeasurableSpace Ω] [MeasurableSpace τ]
    {Q : Measure Ω} {ν : Measure τ} [IsFiniteMeasure Q] [IsFiniteMeasure ν]
    {a : Ω × τ → ℝ} {b : ℝ} (ha : Measurable a) :
    Integrable (fun ω ↦ ν.real {t | a (ω, t) < -b}) Q := by
  have hi : Integrable (fun z : Ω × τ ↦ if a z < -b then (1 : ℝ) else 0)
      (Q.prod ν) := by
    let E : Set (Ω × τ) := {z | a z < -b}
    have hE : MeasurableSet E := measurableSet_lt ha measurable_const
    apply ((integrable_const (μ := Q.prod ν) (1 : ℝ)).indicator hE).congr
    apply ae_of_all
    intro z
    by_cases hz : a z < -b
    · have hzE : z ∈ E := hz
      rw [Set.indicator_of_mem hzE]
      exact (ite_eq_left hz).symm
    · have hzE : z ∉ E := hz
      rw [Set.indicator_of_notMem hzE]
      exact (ite_eq_right hz).symm
  have hl : ∀ ω, (∫ t, (if a (ω, t) < -b then (1 : ℝ) else 0) ∂ν) =
      ν.real {t | a (ω, t) < -b} := fun ω ↦
    candidate_integral_tail_indicator (ha.comp measurable_prodMk_left)
  have h := hi.integral_prod_left
  simp_rw [hl] at h
  exact h



theorem candidate_integrable_negativeTail_probability
    {Ω τ : Type*} [MeasurableSpace Ω] [MeasurableSpace τ]
    {Q : Measure Ω} {ν : Measure τ} [IsFiniteMeasure Q] [IsFiniteMeasure ν]
    {a : Ω × τ → ℝ} {b : ℝ} (ha : Measurable a) :
    Integrable (fun t ↦ Q.real {ω | a (ω, t) < -b}) ν := by
  have hi : Integrable (fun z : Ω × τ ↦ if a z < -b then (1 : ℝ) else 0)
      (Q.prod ν) := by
    let E : Set (Ω × τ) := {z | a z < -b}
    have hE : MeasurableSet E := measurableSet_lt ha measurable_const
    apply ((integrable_const (μ := Q.prod ν) (1 : ℝ)).indicator hE).congr
    apply ae_of_all
    intro z
    by_cases hz : a z < -b
    · have hzE : z ∈ E := hz
      rw [Set.indicator_of_mem hzE]
      exact (ite_eq_left hz).symm
    · have hzE : z ∉ E := hz
      rw [Set.indicator_of_notMem hzE]
      exact (ite_eq_right hz).symm
  have hr : ∀ t, (∫ ω, (if a (ω, t) < -b then (1 : ℝ) else 0) ∂Q) =
      Q.real {ω | a (ω, t) < -b} := fun t ↦
    candidate_integral_tail_indicator (ha.comp measurable_prodMk_right)
  have h := hi.integral_prod_right
  simp_rw [hr] at h
  exact h




theorem candidate_integral_negativeTail_le_of_ae_occupation
    {Ω τ : Type*} [MeasurableSpace Ω] [MeasurableSpace τ]
    {Q : Measure Ω} {ν : Measure τ} [IsProbabilityMeasure Q] [IsFiniteMeasure ν]
    {a : Ω × τ → ℝ} {b B : ℝ} {E : Set Ω}
    (ha : Measurable a) (hE : MeasurableSet E) (hB : 0 ≤ B)
    (hbudget : ∀ᵐ ω ∂Q, ω ∈ E → ν.real {t | a (ω, t) < -b} ≤ B) :
    (∫ t, Q.real {ω | a (ω, t) < -b} ∂ν) ≤
      Q.real Eᶜ * ν.real Set.univ + B := by
  rw [candidate_integral_negativeTail_eq_occupation ha]
  have hdom : ∀ᵐ ω ∂Q, ν.real {t | a (ω, t) < -b} ≤
      Eᶜ.indicator (fun _ ↦ ν.real Set.univ) ω + B := by
    filter_upwards [hbudget] with ω hωbudget
    by_cases hω : ω ∈ E
    · simpa [hω] using hωbudget hω
    · have hmass : ν.real {t | a (ω, t) < -b} ≤ ν.real Set.univ :=
        measureReal_mono (Set.subset_univ _)
      simpa [hω] using hmass.trans (le_add_of_nonneg_right hB)
  have hbound := integral_mono_ae
    (candidate_integrable_negativeTail_occupation (Q := Q) (ν := ν) (b := b) ha)
    (((integrable_const (μ := Q) (ν.real Set.univ)).indicator hE.compl).add
      (integrable_const (μ := Q) B)) hdom
  simpa only [Pi.add_apply,
    integral_add ((integrable_const (μ := Q) (ν.real Set.univ)).indicator hE.compl)
      (integrable_const (μ := Q) B), integral_indicator_const _ hE.compl,
    integral_const, probReal_univ, smul_eq_mul, one_mul] using hbound



theorem candidate_integral_negativeTail_le_of_occupation
    {Ω τ : Type*} [MeasurableSpace Ω] [MeasurableSpace τ]
    {Q : Measure Ω} {ν : Measure τ} [IsProbabilityMeasure Q] [IsFiniteMeasure ν]
    {a : Ω × τ → ℝ} {b B : ℝ} {E : Set Ω}
    (ha : Measurable a) (hE : MeasurableSet E) (hB : 0 ≤ B)
    (hbudget : ∀ ω ∈ E, ν.real {t | a (ω, t) < -b} ≤ B) :
    (∫ t, Q.real {ω | a (ω, t) < -b} ∂ν) ≤
      Q.real Eᶜ * ν.real Set.univ + B := by
  exact candidate_integral_negativeTail_le_of_ae_occupation ha hE hB
    (ae_of_all _ hbudget)




theorem candidate_integral_negativeTail_le_of_ae_positive_weighted_transform
    {Ω τ : Type*} [MeasurableSpace Ω] [MeasurableSpace τ]
    {Q : Measure Ω} {μ ν : Measure τ} [IsProbabilityMeasure Q] [IsFiniteMeasure ν]
    {a : Ω × τ → ℝ} {w : τ → ℝ} {M b c : ℝ} {E : Set Ω}
    (ha : Measurable a) (hE : MeasurableSet E)
    (hM : 0 ≤ M) (hb : 0 < b) (hc : 0 < c)
    (hw : ∀ t, 0 ≤ w t) (hwi : Integrable w μ)
    (hν : ν ≤ μ) (hwindow : ∀ᵐ t ∂ν, c ≤ w t)
    (hpaths : ∀ᵐ ω ∂Q, ω ∈ E →
      Integrable (fun t ↦ w t * a (ω, t)) μ ∧
      (∀ᵐ t ∂μ, a (ω, t) ≤ M) ∧
      0 ≤ ∫ t, w t * a (ω, t) ∂μ) :
    (∫ t, Q.real {ω | a (ω, t) < -b} ∂ν) ≤
      Q.real Eᶜ * ν.real Set.univ + (M * ∫ t, w t ∂μ) / (b * c) := by
  apply candidate_integral_negativeTail_le_of_ae_occupation ha hE
    (div_nonneg (mul_nonneg hM (integral_nonneg hw)) (mul_pos hb hc).le)
  filter_upwards [hpaths] with ω hωpaths
  intro hω
  obtain ⟨hweighted, hupper, hpositive⟩ := hωpaths hω
  exact candidate_negativeTail_measure_le_of_weighted_budget hb hc hw
    hweighted hν hwindow
    (candidate_weighted_negativePart_le hM hw hwi hweighted
      hupper hpositive)




theorem candidate_integral_negativeTail_le_of_positive_weighted_transform
    {Ω τ : Type*} [MeasurableSpace Ω] [MeasurableSpace τ]
    {Q : Measure Ω} {μ ν : Measure τ} [IsProbabilityMeasure Q] [IsFiniteMeasure ν]
    {a : Ω × τ → ℝ} {w : τ → ℝ} {M b c : ℝ} {E : Set Ω}
    (ha : Measurable a) (hE : MeasurableSet E)
    (hM : 0 ≤ M) (hb : 0 < b) (hc : 0 < c)
    (hw : ∀ t, 0 ≤ w t) (hwi : Integrable w μ)
    (hν : ν ≤ μ) (hwindow : ∀ᵐ t ∂ν, c ≤ w t)
    (hweighted : ∀ ω ∈ E, Integrable (fun t ↦ w t * a (ω, t)) μ)
    (hupper : ∀ ω ∈ E, ∀ᵐ t ∂μ, a (ω, t) ≤ M)
    (hpositive : ∀ ω ∈ E, 0 ≤ ∫ t, w t * a (ω, t) ∂μ) :
    (∫ t, Q.real {ω | a (ω, t) < -b} ∂ν) ≤
      Q.real Eᶜ * ν.real Set.univ + (M * ∫ t, w t ∂μ) / (b * c) := by
  apply candidate_integral_negativeTail_le_of_ae_positive_weighted_transform
    ha hE hM hb hc hw hwi hν hwindow
  exact ae_of_all _ fun ω hω ↦ ⟨hweighted ω hω, hupper ω hω, hpositive ω hω⟩


theorem candidate_integral_exp_weight {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ in Set.Ioi 0, Real.exp (-t / T)) = T := by
  have h := integral_exp_mul_Ioi (a := -T⁻¹) (neg_lt_zero.mpr (inv_pos.mpr hT)) 0
  simpa [div_eq_mul_inv, mul_comm] using h





theorem candidate_integral_negativeTail_exp_window_le_of_ae
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {a : Ω × ℝ → ℝ} {E : Set Ω} {M b T α β : ℝ}
    (ha : Measurable a) (hE : MeasurableSet E)
    (hM : 0 ≤ M) (hb : 0 < b) (hT : 0 < T) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hpaths : ∀ᵐ ω ∂Q, ω ∈ E →
      IntegrableOn (fun t ↦ Real.exp (-t / T) * a (ω, t)) (Set.Ioi 0) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioi 0), a (ω, t) ≤ M) ∧
      0 ≤ ∫ t in Set.Ioi 0, Real.exp (-t / T) * a (ω, t)) :
    (∫ t in Set.Ioc (α * T) (β * T), Q.real {ω | a (ω, t) < -b}) ≤
      Q.real Eᶜ * (β - α) * T + Real.exp β * M * T / b := by
  have hwi : IntegrableOn (fun t : ℝ ↦ Real.exp (-t / T)) (Set.Ioi 0) := by
    simpa [div_eq_mul_inv, mul_comm] using
      (integrableOn_exp_mul_Ioi (a := -T⁻¹) (neg_lt_zero.mpr (inv_pos.mpr hT)) 0)
  have hν : volume.restrict (Set.Ioc (α * T) (β * T)) ≤
      volume.restrict (Set.Ioi (0 : ℝ)) := by
    apply Measure.restrict_mono _ le_rfl
    intro t ht
    exact lt_of_le_of_lt (mul_nonneg hα hT.le) ht.1
  have hwindow : ∀ᵐ t ∂volume.restrict (Set.Ioc (α * T) (β * T)),
      Real.exp (-β) ≤ Real.exp (-t / T) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    apply Real.exp_le_exp.mpr
    exact (le_div_iff₀ hT).mpr (by nlinarith [ht.2])
  have h := candidate_integral_negativeTail_le_of_ae_positive_weighted_transform (Q := Q) (b := b)
    (μ := volume.restrict (Set.Ioi 0))
    (ν := volume.restrict (Set.Ioc (α * T) (β * T)))
    ha hE hM hb (Real.exp_pos (-β)) (fun t ↦ (Real.exp_pos _).le)
    hwi hν hwindow hpaths
  rw [candidate_integral_exp_weight hT, measureReal_restrict_apply_univ,
    Real.volume_real_Ioc_of_le (mul_le_mul_of_nonneg_right hαβ hT.le)] at h
  convert h using 1
  rw [Real.exp_neg]
  field_simp




theorem candidate_integral_negativeTail_exp_window_le
    {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {a : Ω × ℝ → ℝ} {E : Set Ω} {M b T α β : ℝ}
    (ha : Measurable a) (hE : MeasurableSet E)
    (hM : 0 ≤ M) (hb : 0 < b) (hT : 0 < T) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hweighted : ∀ ω ∈ E, IntegrableOn (fun t ↦ Real.exp (-t / T) * a (ω, t))
      (Set.Ioi 0))
    (hupper : ∀ ω ∈ E, ∀ᵐ t ∂volume.restrict (Set.Ioi 0), a (ω, t) ≤ M)
    (hpositive : ∀ ω ∈ E, 0 ≤ ∫ t in Set.Ioi 0, Real.exp (-t / T) * a (ω, t)) :
    (∫ t in Set.Ioc (α * T) (β * T), Q.real {ω | a (ω, t) < -b}) ≤
      Q.real Eᶜ * (β - α) * T + Real.exp β * M * T / b := by
  apply candidate_integral_negativeTail_exp_window_le_of_ae ha hE hM hb hT hα hαβ
  exact ae_of_all _ fun ω hω ↦ ⟨hweighted ω hω, hupper ω hω, hpositive ω hω⟩

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGridAveraging.lean.
section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144










theorem candidate_intervalIntegrable_gridCell
    {F : ℝ → ℝ} {a h : ℝ} {n i : ℕ} (hh : 0 ≤ h) (hi : i < n)
    (hF : IntervalIntegrable F volume a (a + (n : ℝ) * h)) :
    IntervalIntegrable F volume (a + (i : ℝ) * h) (a + ((i + 1 : ℕ) : ℝ) * h) := by
  have hin : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  apply hF.mono_set
  rw [Set.uIcc_of_le (by push_cast; nlinarith),
    Set.uIcc_of_le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hh))]
  intro t ht
  rcases ht with ⟨htl, htr⟩
  push_cast at htr
  constructor <;> nlinarith [show (0 : ℝ) ≤ i from Nat.cast_nonneg i]



theorem candidate_integral_shifted_grid_sum
    {F : ℝ → ℝ} {a h : ℝ} {m : ℕ} (hh : 0 ≤ h)
    (hF : IntervalIntegrable F volume a (a + (m : ℝ) * h)) :
    (∫ s in (0 : ℝ)..h, ∑ i ∈ Finset.range m, F (a + (i : ℝ) * h + s)) =
      ∫ t in a..a + (m : ℝ) * h, F t := by
  have hi : ∀ i ∈ Finset.range m,
      IntervalIntegrable (fun s ↦ F (a + (i : ℝ) * h + s)) volume 0 h := by
    intro i hi
    have hc := candidate_intervalIntegrable_gridCell hh (Finset.mem_range.mp hi) hF
    have ht := hc.comp_add_left (a + (i : ℝ) * h)
    convert ht using 1 <;> push_cast <;> ring
  rw [intervalIntegral.integral_finsetSum hi]
  have heq : ∀ i : ℕ, (∫ s in (0 : ℝ)..h, F (a + (i : ℝ) * h + s)) =
      ∫ t in (a + (i : ℝ) * h)..(a + ((i + 1 : ℕ) : ℝ) * h), F t := by
    intro i
    rw [intervalIntegral.integral_comp_add_left]
    congr 1 <;> push_cast <;> ring
  simp_rw [heq]
  simpa using intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ ↦ a + (i : ℝ) * h) (n := m)
    (fun i hi ↦ candidate_intervalIntegrable_gridCell hh hi hF)




theorem candidate_exists_shift_grid_average_le
    {F : ℝ → ℝ} {a h : ℝ} {m : ℕ} (hh : 0 < h) (hm : 0 < m)
    (hF : IntervalIntegrable F volume a (a + (m : ℝ) * h)) :
    ∃ s ∈ Set.Ioc (0 : ℝ) h,
      (∑ i ∈ Finset.range m, F (a + (i : ℝ) * h + s)) / (m : ℝ) ≤
        (∫ t in a..a + (m : ℝ) * h, F t) / ((m : ℝ) * h) := by
  have hi : ∀ i ∈ Finset.range m,
      IntervalIntegrable (fun s ↦ F (a + (i : ℝ) * h + s)) volume 0 h := by
    intro i hi
    have hc := candidate_intervalIntegrable_gridCell hh.le (Finset.mem_range.mp hi) hF
    have ht := hc.comp_add_left (a + (i : ℝ) * h)
    convert ht using 1 <;> push_cast <;> ring
  have hsum : IntervalIntegrable
      (fun s ↦ ∑ i ∈ Finset.range m, F (a + (i : ℝ) * h + s)) volume 0 h := by
    convert IntervalIntegrable.sum (Finset.range m) hi using 1
    ext s
    simp
  obtain ⟨s, hs, hav⟩ := exists_le_setAverage
    (μ := volume) (s := Set.Ioc (0 : ℝ) h)
    (by simpa [Real.volume_Ioc] using hh) (by simp [Real.volume_Ioc]) hsum.1
  refine ⟨s, hs, ?_⟩
  rw [setAverage_eq, Real.volume_real_Ioc_of_le hh.le, sub_zero,
    ← intervalIntegral.integral_of_le hh.le,
    candidate_integral_shifted_grid_sum hh.le hF, smul_eq_mul] at hav
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  calc
    (∑ i ∈ Finset.range m, F (a + (i : ℝ) * h + s)) / (m : ℝ) ≤
        (h⁻¹ * ∫ t in a..a + (m : ℝ) * h, F t) / (m : ℝ) :=
      div_le_div_of_nonneg_right hav hmR.le
    _ = (∫ t in a..a + (m : ℝ) * h, F t) / ((m : ℝ) * h) := by field_simp



theorem candidate_exists_block_integral_le
    {F : ℝ → ℝ} {a ℓ : ℝ} {n : ℕ} (hℓ : 0 ≤ ℓ) (hn : 0 < n)
    (hF : IntervalIntegrable F volume a (a + (n : ℝ) * ℓ)) :
    ∃ k < n, (∫ t in (a + (k : ℝ) * ℓ)..(a + ((k + 1 : ℕ) : ℝ) * ℓ), F t) ≤
      (∫ t in a..a + (n : ℝ) * ℓ, F t) / (n : ℝ) := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ ↦ a + (k : ℝ) * ℓ) (n := n)
    (fun k hk ↦ candidate_intervalIntegrable_gridCell hℓ hk hF)
  have hle : (∑ k ∈ Finset.range n,
      ∫ t in (a + (k : ℝ) * ℓ)..(a + ((k + 1 : ℕ) : ℝ) * ℓ), F t) ≤
      ∑ _k ∈ Finset.range n, (∫ t in a..a + (n : ℝ) * ℓ, F t) / (n : ℝ) := by
    rw [hsum]
    simp only [Nat.cast_zero, zero_mul, add_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    exact le_rfl
  obtain ⟨k, hk, hval⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_range_iff.mpr hn.ne') hle
  exact ⟨k, Finset.mem_range.mp hk, hval⟩





theorem candidate_exists_block_shift_grid_average_le
    {F : ℝ → ℝ} {a b h : ℝ} {n m : ℕ}
    (hh : 0 < h) (hn : 0 < n) (hm : 0 < m)
    (hcover : a + (n : ℝ) * ((m : ℝ) * h) ≤ b)
    (hF : IntervalIntegrable F volume a b)
    (hnonneg : ∀ᵐ t ∂volume.restrict (Set.Ioc a b), 0 ≤ F t) :
    ∃ k < n, ∃ s ∈ Set.Ioc (0 : ℝ) h,
      (∑ i ∈ Finset.range m, F (a + (k : ℝ) * ((m : ℝ) * h) + (i : ℝ) * h + s)) /
        (m : ℝ) ≤ (∫ t in a..b, F t) / ((n : ℝ) * (m : ℝ) * h) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hℓ : 0 < (m : ℝ) * h := mul_pos hmR hh
  have hacover : a ≤ a + (n : ℝ) * ((m : ℝ) * h) :=
    le_add_of_nonneg_right (mul_pos hnR hℓ).le
  have hcovered : IntervalIntegrable F volume a (a + (n : ℝ) * ((m : ℝ) * h)) := by
    apply hF.mono_set
    rw [Set.uIcc_of_le hacover, Set.uIcc_of_le (hacover.trans hcover)]
    exact Set.Icc_subset_Icc le_rfl hcover
  obtain ⟨k, hk, hkval⟩ := candidate_exists_block_integral_le hℓ.le hn hcovered
  have hkint := candidate_intervalIntegrable_gridCell hℓ.le hk hcovered
  have hkend : a + ((k + 1 : ℕ) : ℝ) * ((m : ℝ) * h) =
      (a + (k : ℝ) * ((m : ℝ) * h)) + (m : ℝ) * h := by push_cast; ring
  rw [hkend] at hkint hkval
  obtain ⟨s, hs, hsval⟩ := candidate_exists_shift_grid_average_le hh hm hkint
  refine ⟨k, hk, s, hs, hsval.trans ?_⟩
  calc
    (∫ t in (a + (k : ℝ) * ((m : ℝ) * h))..
        ((a + (k : ℝ) * ((m : ℝ) * h)) + (m : ℝ) * h), F t) / ((m : ℝ) * h) ≤
        ((∫ t in a..a + (n : ℝ) * ((m : ℝ) * h), F t) / (n : ℝ)) /
          ((m : ℝ) * h) := div_le_div_of_nonneg_right hkval hℓ.le
    _ = (∫ t in a..a + (n : ℝ) * ((m : ℝ) * h), F t) /
        ((n : ℝ) * (m : ℝ) * h) := by rw [div_div, mul_assoc]
    _ ≤ (∫ t in a..b, F t) / ((n : ℝ) * (m : ℝ) * h) :=
      div_le_div_of_nonneg_right
        (intervalIntegral.integral_mono_interval le_rfl hacover hcover hnonneg hF)
        (mul_pos (mul_pos hnR hmR) hh).le



theorem candidate_grid_point_mem_window
    {a b h s : ℝ} {n m k i : ℕ} (hh : 0 ≤ h)
    (hcover : a + (n : ℝ) * ((m : ℝ) * h) ≤ b)
    (hk : k < n) (hi : i < m) (hs : s ∈ Set.Ioc (0 : ℝ) h) :
    a + (k : ℝ) * ((m : ℝ) * h) + (i : ℝ) * h + s ∈ Set.Ioc a b := by
  have hkR : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hiR : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
  have hmnonneg : 0 ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh
  have hkpos : 0 ≤ (k : ℝ) * ((m : ℝ) * h) :=
    mul_nonneg (Nat.cast_nonneg k) hmnonneg
  have hipos : 0 ≤ (i : ℝ) * h := mul_nonneg (Nat.cast_nonneg i) hh
  have hkbound := mul_le_mul_of_nonneg_right hkR hmnonneg
  have hibound := mul_le_mul_of_nonneg_right hiR hh
  constructor
  · linarith [hs.1]
  · nlinarith [hs.2]

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianLowerTail.lean.
section

open MeasureTheory ProbabilityTheory Set

namespace Erdos.Problem1144


theorem candidate_gaussianPDFReal_antitone_nonneg {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : gaussianPDFReal 0 1 y ≤ gaussianPDFReal 0 1 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith



theorem candidate_gaussianReal_tail_ge_pdf (x : ℝ) (hx : 0 ≤ x) :
    gaussianPDFReal 0 1 (x + 1) ≤ (gaussianReal 0 1).real (Ioi x) := by
  have hi : IntegrableOn (gaussianPDFReal 0 1) (Ioc x (x + 1)) :=
    (integrable_gaussianPDFReal 0 1).restrict
  calc
    gaussianPDFReal 0 1 (x + 1) =
        ∫ y in Ioc x (x + 1), gaussianPDFReal 0 1 (x + 1) := by
      rw [integral_const, measureReal_restrict_apply_univ,
        Real.volume_real_Ioc_of_le (by linarith)]
      simp
    _ ≤ ∫ y in Ioc x (x + 1), gaussianPDFReal 0 1 y := by
      apply integral_mono_ae (integrable_const _) hi
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact candidate_gaussianPDFReal_antitone_nonneg (hx.trans hy.1.le) hy.2
    _ = (gaussianReal 0 1).real (Ioc x (x + 1)) := by
      rw [measureReal_def, gaussianReal_apply_eq_integral 0 (by norm_num),
        ENNReal.toReal_ofReal (integral_nonneg fun y ↦ gaussianPDFReal_nonneg 0 1 y)]
    _ ≤ (gaussianReal 0 1).real (Ioi x) := measureReal_mono fun _ hy ↦ hy.1



theorem candidate_gaussianReal_Iic_pow_le_exp (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    ((gaussianReal 0 1).real (Iic x)) ^ m ≤
      Real.exp (-(m : ℝ) * gaussianPDFReal 0 1 (x + 1)) := by
  have hsum : (gaussianReal 0 1).real (Iic x) + (gaussianReal 0 1).real (Ioi x) = 1 := by
    simpa only [compl_Iic, probReal_univ] using
      (measureReal_add_measureReal_compl (μ := gaussianReal 0 1) (s := Iic x) measurableSet_Iic)
  have hbase : (gaussianReal 0 1).real (Iic x) ≤
      Real.exp (-gaussianPDFReal 0 1 (x + 1)) := by
    have ht := candidate_gaussianReal_tail_ge_pdf x hx
    have he := Real.add_one_le_exp (-gaussianPDFReal 0 1 (x + 1))
    linarith
  have h := pow_le_pow_left₀ (show 0 ≤ (gaussianReal 0 1).real (Iic x) from measureReal_nonneg)
    hbase m
  simpa only [← Real.exp_nat_mul, mul_neg, neg_mul] using h

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianSlepianSmoothingScalar.lean.
section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Erdos.Problem1144



noncomputable def candidateSlepianCutoff (K ε x : ℝ) : ℝ :=
  Real.smoothTransition ((K - x) / ε + 1)

theorem candidate_slepianCutoff_contDiff (K ε : ℝ) {r : ℕ∞} :
    ContDiff ℝ r (candidateSlepianCutoff K ε) := by
  unfold candidateSlepianCutoff
  fun_prop

theorem candidate_slepianCutoff_nonneg (K ε x : ℝ) :
    0 ≤ candidateSlepianCutoff K ε x := Real.smoothTransition.nonneg _

theorem candidate_slepianCutoff_le_one (K ε x : ℝ) :
    candidateSlepianCutoff K ε x ≤ 1 := Real.smoothTransition.le_one _

theorem candidate_slepianCutoff_one {K ε x : ℝ} (hε : 0 < ε) (hx : x ≤ K) :
    candidateSlepianCutoff K ε x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h := div_nonneg (sub_nonneg.mpr hx) hε.le
  linarith

theorem candidate_slepianCutoff_zero {K ε x : ℝ} (hε : 0 < ε) (hx : K + ε ≤ x) :
    candidateSlepianCutoff K ε x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h : (K - x) / ε ≤ -1 := (div_le_iff₀ hε).mpr (by linarith)
  linarith

theorem candidate_slepianCutoff_antitone (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Antitone (candidateSlepianCutoff K ε) := by
  intro x y hxy
  apply Real.smoothTransition.monotone
  exact add_le_add (div_le_div_of_nonneg_right (sub_le_sub_left hxy K) hε.le) le_rfl

theorem candidate_slepianCutoff_deriv_nonpos (K : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    deriv (candidateSlepianCutoff K ε) x ≤ 0 :=
  (candidate_slepianCutoff_antitone K hε).deriv_nonpos


theorem candidate_slepianCutoff_deriv_hasCompactSupport (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (deriv (candidateSlepianCutoff K ε)) := by
  apply HasCompactSupport.intro (K := Icc K (K + ε)) isCompact_Icc
  intro x hx
  have hx' : x < K ∨ K + ε < x := by
    simpa only [mem_Icc, not_and_or, not_le] using hx
  rcases hx' with hx | hx
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hx] with y hy
    exact candidate_slepianCutoff_one hε hy.le
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hx] with y hy
    exact candidate_slepianCutoff_zero hε hy.le



theorem candidate_slepianCutoff_derivative_bounds (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ,
      ‖deriv (candidateSlepianCutoff K ε) x‖ ≤ B ∧
      ‖deriv (deriv (candidateSlepianCutoff K ε)) x‖ ≤ B := by
  have hc := candidate_slepianCutoff_deriv_hasCompactSupport K hε
  have hd : ContDiff ℝ 2 (candidateSlepianCutoff K ε) := candidate_slepianCutoff_contDiff K ε
  have hd' : ContDiff ℝ 1 (deriv (candidateSlepianCutoff K ε)) := hd.deriv'
  obtain ⟨B₁, hB₁⟩ := hc.exists_bound_of_continuous (hd.continuous_deriv (by norm_num))
  obtain ⟨B₂, hB₂⟩ := hc.deriv.exists_bound_of_continuous (hd'.continuous_deriv (by norm_num))
  refine ⟨max 0 (max B₁ B₂), le_max_left _ _, fun x ↦ ⟨?_, ?_⟩⟩
  · exact (hB₁ x).trans ((le_max_left B₁ B₂).trans (le_max_right _ _))
  · exact (hB₂ x).trans ((le_max_right B₁ B₂).trans (le_max_right _ _))



theorem candidate_slepianCutoff_eventually_eq (K x : ℝ) :
    ∀ᶠ n : ℕ in atTop, candidateSlepianCutoff K (((n : ℝ) + 1)⁻¹) x =
      if x ≤ K then 1 else 0 := by
  have hε (n : ℕ) : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
  by_cases hx : x ≤ K
  · exact Eventually.of_forall fun n ↦ by
      rw [if_pos hx]
      exact candidate_slepianCutoff_one (hε n) hx
  · have hx' : 0 < x - K := sub_pos.mpr (lt_of_not_ge hx)
    have he : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp
          (tendsto_add_atTop_nat 1)
    filter_upwards [(tendsto_order.mp he).2 (x - K) hx'] with n hn
    rw [if_neg hx]
    exact candidate_slepianCutoff_zero (hε n) (by linarith)

theorem candidate_slepianCutoff_tendsto (K x : ℝ) :
    Tendsto (fun n : ℕ ↦ candidateSlepianCutoff K (((n : ℝ) + 1)⁻¹) x) atTop
      (𝓝 (if x ≤ K then 1 else 0)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [candidate_slepianCutoff_eventually_eq K x] with n hn
  exact hn.symm



theorem candidate_slepianCutoff_product_tendsto {ι : Type*} [Fintype ι]
    (K : ℝ) (x : ι → ℝ) :
    Tendsto (fun n : ℕ ↦ ∏ i, candidateSlepianCutoff K (((n : ℝ) + 1)⁻¹) (x i)) atTop
      (𝓝 (if ∀ i, x i ≤ K then 1 else 0)) := by
  classical
  have he : ∀ᶠ n : ℕ in atTop, ∀ i : ι,
      candidateSlepianCutoff K (((n : ℝ) + 1)⁻¹) (x i) = if x i ≤ K then 1 else 0 :=
    eventually_all.mpr fun i ↦ candidate_slepianCutoff_eventually_eq K (x i)
  have hp : (∏ i : ι, if x i ≤ K then (1 : ℝ) else 0) =
      if ∀ i, x i ≤ K then 1 else 0 := by
    by_cases hx : ∀ i, x i ≤ K
    · simp [hx]
    · rw [if_neg hx]
      push_neg at hx
      obtain ⟨i, hi⟩ := hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (not_le.mpr hi))
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with n hn
  simpa only [hn] using hp.symm




theorem candidate_integral_slepianCutoff_product_tendsto
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : ι → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (K : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ ω, ∏ i, candidateSlepianCutoff K (((n : ℝ) + 1)⁻¹) (X i ω) ∂μ)
      atTop (𝓝 (μ.real {ω | ∀ i, X i ω ≤ K})) := by
  classical
  let E : Set Ω := {ω | ∀ i, X i ω ≤ K}
  have hE : MeasurableSet E := by
    simp only [E, setOf_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le (hX i) measurable_const
  have hlim (ω : Ω) :
      Tendsto (fun n : ℕ ↦ ∏ i, candidateSlepianCutoff K (((n : ℝ) + 1)⁻¹) (X i ω))
        atTop (𝓝 (E.indicator (fun _ ↦ (1 : ℝ)) ω)) := by
    simpa only [E, indicator_apply, mem_setOf_eq] using
      candidate_slepianCutoff_product_tendsto K (fun i ↦ X i ω)
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ : Ω ↦ (1 : ℝ))
    (fun n ↦ (Finset.measurable_prod _ fun i _ ↦
      ((candidate_slepianCutoff_contDiff K (((n : ℝ) + 1)⁻¹) (r := 0)).continuous.measurable.comp
        (hX i))).aestronglyMeasurable)
    (integrable_const (μ := μ) 1)
    (fun n ↦ ae_of_all _ fun ω ↦ ?_)
    (ae_of_all _ hlim)
  · simpa only [Function.comp_def, integral_indicator_const (1 : ℝ) hE, smul_eq_mul, mul_one] using h
  dsimp only [Function.comp_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
    candidate_slepianCutoff_nonneg K _ (X i ω))]
  exact Finset.prod_le_one₀ (fun i _ ↦ candidate_slepianCutoff_nonneg K _ (X i ω))
    (fun i _ ↦ candidate_slepianCutoff_le_one K _ (X i ω))

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianSlepianIBP.lean.
section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace Erdos.Problem1144



theorem candidate_hasDerivAt_standardGaussianPDF (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  unfold gaussianPDFReal
  simp only [NNReal.coe_one, sub_zero, mul_one]
  have h := ((((hasDerivAt_id x).pow 2).neg.div_const 2).exp).const_mul
    ((Real.sqrt (2 * Real.pi))⁻¹)
  convert h using 1 <;> simp [Pi.pow_apply, Pi.neg_apply] <;> ring

private theorem candidate_integrable_id_mul_standardGaussianPDF :
    Integrable (fun x : ℝ => x * gaussianPDFReal 0 1 x) := by
  have h := (integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).const_mul
    ((Real.sqrt (2 * Real.pi))⁻¹)
  convert h using 1
  ext x
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  rw [show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]
  ring




theorem candidate_standardGaussian_integration_by_parts
    {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hm : Measurable f')
    {B C : ℝ} (hB : ∀ x, |f x| ≤ B) (hC : ∀ x, |f' x| ≤ C) :
    (∫ x : ℝ, x * f x ∂gaussianReal 0 1) =
      ∫ x : ℝ, f' x ∂gaussianReal 0 1 := by
  have hfm : AEStronglyMeasurable f volume :=
    (continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)).aestronglyMeasurable
  have hbf : ∀ᵐ x : ℝ, ‖f x‖ ≤ B := ae_of_all _ fun x => by simpa using hB x
  have hbd : ∀ᵐ x : ℝ, ‖f' x‖ ≤ C := ae_of_all _ fun x => by simpa using hC x
  have h0 : Integrable (fun x => f x * gaussianPDFReal 0 1 x) :=
    (integrable_gaussianPDFReal 0 1).bdd_mul hfm hbf
  have h1 : Integrable (fun x => f' x * gaussianPDFReal 0 1 x) :=
    (integrable_gaussianPDFReal 0 1).bdd_mul hm.aestronglyMeasurable hbd
  have h2 : Integrable (fun x => f x * (-x * gaussianPDFReal 0 1 x)) := by
    have h := candidate_integrable_id_mul_standardGaussianPDF.neg.bdd_mul hfm hbf
    simpa only [Pi.neg_apply, neg_mul] using h
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hf x) (fun x _ => candidate_hasDerivAt_standardGaussianPDF x) h2 h1 h0
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : NNReal) ≠ 0)]
  simp only [smul_eq_mul]
  have he : (fun x => f x * (-x * gaussianPDFReal 0 1 x)) =
      (fun x => -(gaussianPDFReal 0 1 x * (x * f x))) := by ext x; ring
  rw [he, integral_neg] at h
  have he' : (fun x => f' x * gaussianPDFReal 0 1 x) =
      (fun x => gaussianPDFReal 0 1 x * f' x) := by ext x; ring
  rw [he'] at h
  linarith


theorem candidate_standardGaussian_integration_by_parts_contDiff
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {B C : ℝ}
    (hB : ∀ x, |f x| ≤ B) (hC : ∀ x, |deriv f x| ≤ C) :
    (∫ x : ℝ, x * f x ∂gaussianReal 0 1) =
      ∫ x : ℝ, deriv f x ∂gaussianReal 0 1 :=
  candidate_standardGaussian_integration_by_parts
    (fun x => (hf.differentiable (by norm_num)).differentiableAt.hasDerivAt)
    hf.continuous_deriv_one.measurable hB hC

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem520/External/PNT/MellinCalculus.lean.
section

-- Adapted from PrimeNumberTheoremAnd tag v4.36.0.
-- https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/releases/tag/v4.36.0




open scoped ContDiff



theorem MeasureTheory.setIntegral_integral_swap {α : Type*} {β : Type*} {E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : MeasureTheory.Measure α}
    {ν : MeasureTheory.Measure β} [NormedAddCommGroup E]
    [MeasureTheory.SigmaFinite ν] [NormedSpace ℝ E] [MeasureTheory.SigmaFinite μ]
    (f : α → β → E) {s : Set α} {t : Set β}
    (hf : IntegrableOn (f.uncurry) (s ×ˢ t) (μ.prod ν)) :
    (∫ (x : α) in s, ∫ (y : β) in t, f x y ∂ν ∂μ)
      = ∫ (y : β) in t, ∫ (x : α) in s, f x y ∂μ ∂ν := by
  apply integral_integral_swap
  convert hf.integrable
  exact Measure.prod_restrict s t




open Complex Topology Filter Real MeasureTheory Set

variable {𝕂 : Type*} [RCLike 𝕂]

lemma MeasureTheory.integral_comp_mul_right_I0i_haar
    (f : ℝ → 𝕂) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (y * a) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  have := integral_comp_mul_right_Ioi (fun y ↦ f y / y) 0 ha
  simp only [RCLike.ofReal_mul, zero_mul, eq_inv_smul_iff₀ (ne_of_gt ha)] at this
  rw [← integral_smul] at this
  rw [← this, setIntegral_congr_fun (by simp)]
  intro _ _
  simp only [RCLike.real_smul_eq_coe_mul]
  rw [mul_comm (a : 𝕂), div_mul, mul_div_assoc, div_self ?_, mul_one]
  exact (RCLike.ofReal_ne_zero).mpr <| ne_of_gt ha

lemma MeasureTheory.integral_comp_mul_right_I0i_haar_real
    (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (y * a) / y = ∫ (y : ℝ) in Ioi 0, f y / y :=
  MeasureTheory.integral_comp_mul_right_I0i_haar f ha

lemma MeasureTheory.integral_comp_mul_left_I0i_haar
    (f : ℝ → 𝕂) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (a * y) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  convert integral_comp_mul_right_I0i_haar f ha using 5; ring


lemma MeasureTheory.integral_comp_rpow_I0i_haar_real (f : ℝ → ℝ) {p : ℝ} (hp : p ≠ 0) :
    ∫ (y : ℝ) in Ioi 0, |p| * f (y ^ p) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  rw [← integral_comp_rpow_Ioi (fun y ↦ f y / y) hp, setIntegral_congr_fun (by simp)]
  intro y hy
  have ypos : 0 < y := mem_Ioi.mp hy
  simp only [rpow_sub_one ypos.ne', smul_eq_mul]
  field_simp

lemma MeasureTheory.integral_comp_inv_I0i_haar (f : ℝ → 𝕂) :
    ∫ (y : ℝ) in Ioi 0, f (1 / y) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  have := integral_comp_rpow_Ioi (fun y ↦ f y / y) (p := -1) (by simp)
  rw [← this, setIntegral_congr_fun (by simp)]
  intro y hy
  have : (y : 𝕂) ≠ 0 := (RCLike.ofReal_ne_zero).mpr <| LT.lt.ne' hy
  simp only [abs_neg, abs_one, rpow_neg_one, map_inv₀, div_inv_eq_mul,
    RCLike.real_smul_eq_coe_mul, RCLike.algebraMap_eq_ofReal]
  ring_nf
  simp [field]

lemma MeasureTheory.integral_comp_div_I0i_haar
    (f : ℝ → 𝕂) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (a / y) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  calc
    _ = ∫ (y : ℝ) in Ioi 0, f (a * y) / y := ?_
    _ = _ := integral_comp_mul_left_I0i_haar f ha
  convert (integral_comp_inv_I0i_haar fun y ↦ f (a * (1 / y))).symm using 4
  · rw [mul_one_div]
  · rw [one_div_one_div]

theorem Complex.ofReal_rpow {x : ℝ} (h : x > 0) (y : ℝ) :
    (((x : ℝ) ^ (y : ℝ)) : ℝ) = (x : ℂ) ^ (y : ℂ) := by
  rw [rpow_def_of_pos h, ofReal_exp, ofReal_mul, Complex.ofReal_log h.le,
    Complex.cpow_def_of_ne_zero]
  simp only [ne_eq, ofReal_eq_zero, ne_of_gt h, not_false_eq_true]

@[simp]
lemma Function.support_abs {α : Type*} (f : α → 𝕂) :
    (fun x ↦ ‖f x‖).support = f.support := by
  simp only [support, ne_eq]; simp_rw [norm_ne_zero_iff]

@[simp]
lemma Function.support_ofReal {f : ℝ → ℝ} :
    (fun x ↦ ((f x) : ℂ)).support = f.support := by
  apply Function.support_comp_eq (g := ofReal); simp

lemma Function.support_mul_subset_of_subset {s : Set ℝ} {f g : ℝ → 𝕂}
    (fSupp : f.support ⊆ s) : (f * g).support ⊆ s := by
  simp_rw [support_mul', inter_subset, subset_union_of_subset_right fSupp]

lemma Function.support_of_along_fiber_subset_subset {α β M : Type*} [Zero M]
    {f : α × β → M} {s : Set α} {t : Set β}
    (hx : ∀ (y : β), (fun x ↦ f (x, y)).support ⊆ s)
    (hy : ∀ (x : α), (fun y ↦ f (x, y)).support ⊆ t) :
    f.support ⊆ s ×ˢ t := by
  intro ⟨x, y⟩ hxy
  constructor
  · exact hx y (by simp only [Function.mem_support, ne_eq] at hxy ⊢; exact hxy)
  · exact hy x (by simp only [Function.mem_support, ne_eq] at hxy ⊢; exact hxy)

lemma Function.support_deriv_subset_Icc {a b : ℝ} {f : ℝ → 𝕂}
    (fSupp : f.support ⊆ Set.Icc a b) :
    (deriv f).support ⊆ Set.Icc a b := by
    have := support_deriv_subset (f := fun x ↦ f x)
    dsimp [tsupport] at this
    have := subset_trans this <| closure_mono fSupp
    rwa [closure_Icc] at this

lemma IntervalIntegral.integral_eq_integral_of_support_subset_Icc {a b : ℝ} {μ : Measure ℝ}
    [NullSingletonClass μ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (h : f.support ⊆ Icc a b) :
    ∫ x in a..b, f x ∂μ = ∫ x, f x ∂μ := by
  rcases le_total a b with hab | hab
  · rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc, indicator_eq_self.2 h]
  · by_cases hab2 : b = a
    · rw [hab2] at h ⊢
      simp only [intervalIntegral.integral_same]
      simp only [Icc_self] at h
      have : ∫ (x : ℝ), f x ∂μ = ∫ (x : ℝ) in {a}, f x ∂μ := by
        rw [ ← integral_indicator (by simp), indicator_eq_self.2 h]
      rw [this, integral_singleton]; simp [Measure.real]
    · rw [Icc_eq_empty_iff.mpr <| by exact fun x ↦ hab2 <| le_antisymm hab x, subset_empty_iff,
          Function.support_eq_empty_iff] at h; simp [h]

lemma SetIntegral.integral_eq_integral_inter_of_support_subset {μ : Measure ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : Set ℝ} {f : ℝ → E} (h : f.support ⊆ t) (ht : MeasurableSet t) :
    ∫ x in s, f x ∂μ = ∫ x in s ∩ t, f x ∂μ := by
  rw [← setIntegral_indicator ht, indicator_eq_self.2 h]

lemma SetIntegral.integral_eq_integral_inter_of_support_subset_Icc {a b} {μ : Measure ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} {f : ℝ → E} (h : f.support ⊆ Icc a b) (hs : Icc a b ⊆ s) :
    ∫ x in s, f x ∂μ = ∫ x in Icc a b, f x ∂μ := by
  rw [SetIntegral.integral_eq_integral_inter_of_support_subset h measurableSet_Icc,
      inter_eq_self_of_subset_right hs]

lemma intervalIntegral.norm_integral_le_of_norm_le_const' {a b C : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hab : a ≤ b) (h : ∀ x ∈ (Icc a b), ‖f x‖ ≤ C) :
    ‖∫ x in a..b, f x‖ ≤ C * |b - a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  exact fun x hx ↦ h x <| mem_Icc_of_Ioc <| uIoc_of_le hab ▸ hx

lemma Filter.TendstoAtZero_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂) (ha : 0 < a)
    (fSupp : f.support ⊆ Set.Icc a b) :
    Tendsto f (𝓝[>]0) (𝓝 0) := by
  apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
  filter_upwards [Ioo_mem_nhdsGT ha] with c hc; replace hc := (mem_Ioo.mp hc).2
  have h : c ∉ Icc a b := fun h ↦ by linarith [mem_Icc.mp h]
  convert mt (Function.support_subset_iff.mp fSupp c) h; simp

lemma Filter.TendstoAtTop_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂)
    (fSupp : f.support ⊆ Set.Icc a b) :
    Tendsto f atTop (𝓝 0) := by
  apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
  filter_upwards [Ioi_mem_atTop b] with c hc; rw [mem_Ioi] at hc
  have h : c ∉ Icc a b := fun h ↦ by linarith [mem_Icc.mp h]
  convert mt (Function.support_subset_iff.mp fSupp c) h; simp

lemma Filter.BigO_zero_atZero_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂) (ha : 0 < a)
    (fSupp : f.support ⊆ Set.Icc a b) :
    f =O[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
  refine Eventually.isBigO ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < a)] with c hc
  refine norm_le_zero_iff.mpr <| Function.support_subset_iff'.mp fSupp c ?_
  exact fun h ↦ by linarith [mem_Icc.mp h, (mem_Ioo.mp hc).2]

lemma Filter.BigO_zero_atTop_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂)
    (fSupp : f.support ⊆ Set.Icc a b) :
    f =O[atTop] fun _ ↦ (0 : ℝ) := by
  refine Eventually.isBigO ?_
  filter_upwards [Ioi_mem_atTop b] with c hc; replace hc := mem_Ioi.mp hc
  refine norm_le_zero_iff.mpr <| Function.support_subset_iff'.mp fSupp c ?_
  exact fun h ↦ by linarith [mem_Icc.mp h]

lemma deriv.ofReal_comp' {f : ℝ → ℝ} :
    deriv (fun x : ℝ ↦ (f x : ℂ)) = (fun x ↦ ((deriv f) x : ℂ)) :=
  funext fun _ ↦ deriv.ofReal_comp

lemma deriv.comp_ofReal' {e : ℂ → ℂ} (hf : Differentiable ℂ e) :
    deriv (fun x : ℝ ↦ e x) = fun (x : ℝ) ↦ deriv e x :=
  funext fun _ ↦ deriv.comp_ofReal (hf.differentiableAt)




lemma PartialIntegration (f g : ℝ → ℂ)
    (fDiff : DifferentiableOn ℝ f (Ioi 0))
    (gDiff : DifferentiableOn ℝ g (Ioi 0))
    (fDerivgInt : IntegrableOn (f * deriv g) (Ioi 0))
    (gDerivfInt : IntegrableOn (deriv f * g) (Ioi 0))
    (lim_at_zero : Tendsto (f * g) (𝓝[>] 0) (𝓝 0))
    (lim_at_inf : Tendsto (f * g) atTop (𝓝 0)) :
    ∫ x in Ioi 0, f x * deriv g x = -∫ x in Ioi 0, deriv f x * g x := by
  simpa using integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ))
    (fun x hx ↦ fDiff.hasDerivAt (Ioi_mem_nhds hx))
    (fun x hx ↦ gDiff.hasDerivAt (Ioi_mem_nhds hx))
    fDerivgInt gDerivfInt lim_at_zero lim_at_inf


lemma PartialIntegration_of_support_in_Icc {a b : ℝ} (f g : ℝ → ℂ) (ha : 0 < a)
    (h : a ≤ b)
    (fSupp : f.support ⊆ Set.Icc a b)
    (fDiff : DifferentiableOn ℝ f (Ioi 0))
    (gDiff : DifferentiableOn ℝ g (Ioi 0))
    (fderivCont : ContinuousOn (deriv f) (Ioi 0))
    (gderivCont : ContinuousOn (deriv g) (Ioi 0)) :
    ∫ x in Ioi 0, f x * deriv g x = -∫ x in Ioi 0, deriv f x * g x := by
  have Icc_sub : Icc a b ⊆ Ioi 0 := (Icc_subset_Ioi_iff h).mpr ha
  have fderivSupp := Function.support_deriv_subset_Icc fSupp
  have fgSupp : (f * g).support ⊆ Icc a b := Function.support_mul_subset_of_subset fSupp
  have fDerivgInt : IntegrableOn (f * deriv g) (Ioi 0) := by
    apply (integrableOn_iff_integrable_of_support_subset <|
           Function.support_mul_subset_of_subset fSupp).mp
    exact fDiff.continuousOn.mono Icc_sub |>.mul (gderivCont.mono Icc_sub) |>.integrableOn_Icc
  have gDerivfInt : IntegrableOn (deriv f * g) (Ioi 0) := by
    apply (integrableOn_iff_integrable_of_support_subset <|
           Function.support_mul_subset_of_subset fderivSupp).mp
    exact fderivCont.mono Icc_sub |>.mul (gDiff.continuousOn.mono Icc_sub) |>.integrableOn_Icc
  have lim_at_zero : Tendsto (f * g) (𝓝[>]0) (𝓝 0) :=
    TendstoAtZero_of_support_in_Icc (f * g) ha fgSupp
  have lim_at_inf : Tendsto (f * g) atTop (𝓝 0) := TendstoAtTop_of_support_in_Icc (f * g) fgSupp
  apply PartialIntegration f g fDiff gDiff fDerivgInt gDerivfInt lim_at_zero lim_at_inf








noncomputable def MellinConvolution (f g : ℝ → 𝕂) (x : ℝ) : 𝕂 :=
  ∫ y in Ioi 0, f y * g (x / y) / y



lemma MellinConvolutionSymmetric (f g : ℝ → 𝕂) {x : ℝ} (xpos : 0 < x) :
    MellinConvolution f g x = MellinConvolution g f x := by
  unfold MellinConvolution
  calc
    _ = ∫ y in Ioi 0, f (y * x) * g (1 / y) / y := ?_
    _ = _ := ?_
  · rw [← integral_comp_mul_right_I0i_haar (fun y ↦ f y * g (x / y)) xpos]
    simp [div_mul_cancel_right₀ <| ne_of_gt xpos]
  · convert (integral_comp_inv_I0i_haar fun y ↦ f (y * x) * g (1 / y)).symm using 3
    rw [one_div_one_div, mul_comm, mul_comm_div, one_mul]

open Pointwise in
lemma support_MellinConvolution_subsets {f g : ℝ → 𝕂} {A B : Set ℝ} (hf : f.support ⊆ A)
    (hg : g.support ⊆ B) : (MellinConvolution f g).support ⊆ A * B := by
  rw [Function.support_subset_iff'] at hf hg ⊢
  intro x hx
  unfold MellinConvolution
  simp only [Set.mem_mul, not_exists, not_and] at hx
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (by measurability)]
  intro y hy
  simp only [mem_Ioi] at hy
  simp only [Pi.zero_apply, div_eq_zero_iff, mul_eq_zero, map_eq_zero]
  left
  by_cases hyA : y ∈ A
  · right
    apply hg
    intro hxyB
    apply hx _ hyA _ hxyB
    field_simp
  · left
    apply hf _ hyA

open Pointwise in
lemma support_MellinConvolution (f g : ℝ → 𝕂) :
    (MellinConvolution f g).support ⊆ f.support * g.support :=
  support_MellinConvolution_subsets subset_rfl subset_rfl



lemma MellinConvolutionTransform (f g : ℝ → ℂ) (s : ℂ)
    (hf : IntegrableOn (fun x y ↦ f y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)).uncurry
      (Ioi 0 ×ˢ Ioi 0)) :
    mellin (MellinConvolution f g) s = mellin f s * mellin g s := by
  dsimp [mellin, MellinConvolution]
  set f₁ : ℝ × ℝ → ℂ :=
    fun ⟨x, y⟩ ↦ f y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)
  calc
    _ = ∫ (x : ℝ) in Ioi 0, ∫ (y : ℝ) in Ioi 0, f₁ (x, y) := ?_
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0, f₁ (x, y) :=
        setIntegral_integral_swap _ hf
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0,
        f y * g (x / y) / ↑y * ↑x ^ (s - 1) := rfl
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0,
        f y * g (x * y / y) / ↑y * ↑(x * y) ^ (s - 1) * y := ?_
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0,
        f y * ↑y ^ (s - 1) * (g x * ↑x ^ (s - 1)) := ?_
    _ = ∫ (y : ℝ) in Ioi 0,
        f y * ↑y ^ (s - 1) * ∫ (x : ℝ) in Ioi 0, g x * ↑x ^ (s - 1) := ?_
    _ = _ := integral_mul_const _ _
  <;> try (rw [setIntegral_congr_fun (by simp)]; intro y hy; simp only [ofReal_mul])
  · simp only [integral_mul_const, f₁, mul_comm]
  · simp only [integral_mul_const]
    have := integral_comp_mul_right_Ioi
      (fun x ↦ f y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)) 0 hy
    have y_ne_zeroℂ : (y : ℂ) ≠ 0 := slitPlane_ne_zero (Or.inl hy)
    field_simp at this ⊢
    simp only [ofReal_mul, one_div, mul_zero, real_smul, ofReal_inv, field] at this ⊢
    rw [← this]
    field_simp
    congr with x
    ring_nf
  · rw [setIntegral_congr_fun (by simp)]
    intro x hx
    have y_ne_zeroℝ : y ≠ 0 := ne_of_gt (mem_Ioi.mp hy)
    have y_ne_zeroℂ : (y : ℂ) ≠ 0 := by exact_mod_cast y_ne_zeroℝ
    field_simp
    rw [mul_cpow_ofReal_nonneg hy.le hx.le]
    ring
  · apply integral_const_mul
  · congr <;> ext <;> ring



lemma mem_within_strip (σ₁ σ₂ : ℝ) :
    {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₂} ∈
      𝓟 {s | σ₁ ≤ s.re ∧ s.re ≤ σ₂} :=
  mem_principal_self _

lemma MellinOfPsi_aux {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2)
    {s : ℂ} (hs : s ≠ 0) :
    ∫ (x : ℝ) in Ioi 0, (ν x) * (x : ℂ) ^ (s - 1) =
    - (1 / s) * ∫ (x : ℝ) in Ioi 0, (deriv ν x) * (x : ℂ) ^ s := by
  let g (s : ℂ) := fun (x : ℝ)  ↦ x ^ s / s
  have gderiv {s : ℂ} (hs : s ≠ 0) {x: ℝ} (hx : x ∈ Ioi 0) :
      deriv (g s) x = x ^ (s - 1) := by
    have := HasDerivAt.cpow_const (c := s) (hasDerivAt_id (x : ℂ)) (Or.inl hx)
    simp_rw [mul_one, id_eq] at this
    rw [deriv_div_const, deriv.comp_ofReal (e := fun x ↦ x ^ s)]
    · rw [this.deriv, mul_div_right_comm, div_self hs, one_mul]
    · apply hasDerivAt_deriv_iff.mp
      simp only [this.deriv, this]
  calc
    _ =  ∫ (x : ℝ) in Ioi 0, ↑(ν x) * deriv (@g s) x := ?_
    _ = -∫ (x : ℝ) in Ioi 0, deriv (fun x ↦ ↑(ν x)) x * @g s x := ?_
    _ = -∫ (x : ℝ) in Ioi 0, deriv ν x * @g s x := ?_
    _ = -∫ (x : ℝ) in Ioi 0, deriv ν x * x ^ s / s := by simp only [mul_div, g]
    _ = _ := ?_
  · rw [setIntegral_congr_fun (by simp)]
    intro _ hx
    simp only [gderiv hs hx]
  · apply PartialIntegration_of_support_in_Icc (ν ·) (g s)
      (a := 1 / 2) (b := 2) (by norm_num) (by norm_num)
    · simpa only [Function.support_subset_iff, ne_eq, ofReal_eq_zero]
    · exact (Differentiable.ofReal_comp_iff.mpr
        (diffν.differentiable (by norm_num))).differentiableOn
    · refine DifferentiableOn.div_const ?_ s
      intro a ha
      refine DifferentiableAt.comp_ofReal (e := fun x ↦ x ^ s) ?_ |>.differentiableWithinAt
      apply differentiableAt_fun_id.cpow (differentiableAt_const s) <| by exact Or.inl ha
    · simp only [deriv.ofReal_comp']
      exact continuous_ofReal.comp (diffν.continuous_deriv (by norm_num)) |>.continuousOn
    · apply ContinuousOn.congr (f := fun (x : ℝ) ↦ (x : ℂ) ^ (s - 1)) ?_
        fun x hx ↦ gderiv hs hx
      exact Continuous.continuousOn (by continuity) |>.cpow continuousOn_const (by simp)
  · congr; funext; congr
    apply (hasDerivAt_deriv_iff.mpr ?_).ofReal_comp.deriv
    exact diffν.contDiffAt.differentiableAt (by norm_num)
  · simp only [neg_mul, neg_inj]
    conv => lhs; rhs; intro; rw [← mul_one_div, mul_comm]
    rw [integral_const_mul]





lemma MellinOfPsi {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2) :
    ∃ C > 0, ∀ (σ₁ : ℝ) (_ : 0 < σ₁) (s : ℂ) (_ : σ₁ ≤ s.re) (_ : s.re ≤ 2),
    ‖mellin (fun x ↦ (ν x : ℂ)) s‖ ≤ C * ‖s‖⁻¹ := by
  let f := fun (x : ℝ) ↦ ‖deriv ν x‖
  have cont : ContinuousOn f (Icc (1 / 2) 2) :=
    (Continuous.comp (by continuity) <| diffν.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨a, _, max⟩ := isCompact_Icc.exists_isMaxOn (f := f) (by norm_num) cont
  let σ₂ : ℝ := 2
  let C : ℝ := f a * 2 ^ σ₂ * (3 / 2)
  have mainBnd : ∀ (σ₁ : ℝ), 0 < σ₁ → ∀ (s : ℂ), σ₁ ≤ s.re → s.re ≤ 2 →
      ‖mellin (fun x ↦ (ν x : ℂ)) s‖ ≤ C * ‖s‖⁻¹ := by
    intro σ₁ σ₁pos s hs₁ hs₂
    have s_ne_zero: s ≠ 0 := fun h ↦ by linarith [zero_re ▸ h ▸ hs₁]
    simp only [mellin, f, MellinOfPsi_aux diffν suppν s_ne_zero, norm_mul, smul_eq_mul, mul_comm]
    gcongr
    · simp
    calc
      _ ≤ ∫ (x : ℝ) in Ioi 0, ‖(deriv ν x * (x : ℂ) ^ s)‖ := ?_
      _ = ∫ (x : ℝ) in Icc (1 / 2) 2, ‖(deriv ν x * (x : ℂ) ^ s)‖ := ?_
      _ ≤ ‖∫ (x : ℝ) in Icc (1 / 2) 2, ‖(deriv ν x * (x : ℂ) ^ s)‖‖ :=
          le_abs_self _
      _ ≤ _ := ?_
    · simp_rw [norm_integral_le_integral_norm]
    · apply SetIntegral.integral_eq_integral_inter_of_support_subset_Icc
      · simp only [Function.support_abs, Function.support_mul, Function.support_ofReal]
        apply subset_trans (by apply inter_subset_left) <| Function.support_deriv_subset_Icc suppν
      · exact (Icc_subset_Ioi_iff (by norm_num)).mpr (by norm_num)
    · have := intervalIntegral.norm_integral_le_of_norm_le_const' (C := f a * 2 ^ σ₂)
        (f := fun x ↦ f x * ‖(x : ℂ) ^ s‖) (a := (1 / 2 : ℝ)) ( b := 2) (by norm_num) ?_
      · simp only [Real.norm_eq_abs, norm_real, norm_mul] at this ⊢
        rwa [(by norm_num: |(2 : ℝ) - 1 / 2| = 3 / 2),
            intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc] at this
      · intro x hx;
        have f_bound := isMaxOn_iff.mp max x hx
        have pow_bound : ‖(x : ℂ) ^ s‖ ≤ 2 ^ σ₂ := by
          rw [norm_cpow_eq_rpow_re_of_pos (by linarith [mem_Icc.mp hx])]
          have xpos : 0 ≤ x := by linarith [(mem_Icc.mp hx).1]
          have h := rpow_le_rpow xpos (mem_Icc.mp hx).2 (by linarith : 0 ≤ s.re)
          exact le_trans h <| rpow_le_rpow_of_exponent_le (by norm_num) hs₂
        convert! mul_le_mul f_bound pow_bound (norm_nonneg _) ?_ using 1 <;> simp [f]
  have Cnonneg : 0 ≤ C := by
    have hh := mainBnd 1 (by norm_num) ((3 : ℂ) / 2) (by norm_num) (by norm_num)
    have hhh : 0 ≤ ‖mellin (fun x ↦ (ν x : ℂ)) ((3 : ℂ) / 2)‖ := by positivity
    have hhhh : 0 < ‖(3 : ℂ) / 2‖⁻¹ := by norm_num
    have := hhh.trans hh
    exact (mul_nonneg_iff_of_pos_right hhhh).mp this
  by_cases CeqZero : C = 0
  · refine ⟨1, by linarith, ?_⟩
    intro ε εpos s hs₁ hs₂
    have := mainBnd ε εpos s hs₁ hs₂
    rw [CeqZero, zero_mul] at this
    have : 0 ≤ 1 * ‖s‖⁻¹ := by positivity
    linarith
  · exact ⟨C, lt_of_le_of_ne Cnonneg fun a ↦ CeqZero (id (Eq.symm a)), mainBnd⟩






noncomputable def DeltaSpike (ν : ℝ → ℝ) (ε : ℝ) : ℝ → ℝ :=
  fun x ↦ ν (x ^ (1 / ε)) / ε




lemma DeltaSpikeMass {ν : ℝ → ℝ} (mass_one : ∫ x in Ioi 0, ν x / x = 1) {ε : ℝ}
    (εpos : 0 < ε) : ∫ x in Ioi 0, ((DeltaSpike ν ε) x) / x = 1 :=
  calc
    _ = ∫ (x : ℝ) in Ioi 0, (|1/ε| * x ^ (1 / ε - 1)) •
      ((fun z ↦ (ν z) / z) (x ^ (1 / ε))) := by
      apply setIntegral_congr_ae measurableSet_Ioi
      filter_upwards with x hx
      simp only [smul_eq_mul, abs_of_pos (one_div_pos.mpr εpos)]
      symm; calc
        _ = (ν (x ^ (1 / ε)) / x ^ (1 / ε)) * x ^ (1 / ε - 1) * (1 / ε) := by ring
        _ = _ := by rw [rpow_sub hx, rpow_one]
        _ = (ν (x ^ (1 / ε)) / x ^ (1 / ε) * x ^ (1 / ε) / x) * (1/ ε) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ (ne_of_gt (rpow_pos_of_pos hx (1/ε)))]
        _ = (ν (x ^ (1 / ε)) / ε / x) := by ring
    _ = 1 := by
      rw [integral_comp_rpow_Ioi (fun z ↦ (ν z) / z), ← mass_one]
      simp only [ne_eq, div_eq_zero_iff, one_ne_zero, εpos.ne', or_self, not_false_eq_true]



lemma DeltaSpikeSupport_aux {ν : ℝ → ℝ} {ε : ℝ} (εpos : 0 < ε)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    (fun x ↦ if x < 0 then 0 else DeltaSpike ν ε x).support ⊆ Icc (2 ^ (-ε)) (2 ^ ε) := by
  unfold DeltaSpike
  simp only [one_div, Function.support_subset_iff, ne_eq, ite_eq_left_iff, not_lt, div_eq_zero_iff,
    not_forall, exists_prop, mem_Icc, and_imp]
  intro x hx h; push Not at h
  have := suppν <| Function.mem_support.mpr h.1
  simp only [one_div, mem_Icc] at this
  have hl := (le_rpow_inv_iff_of_pos (by norm_num) hx εpos).mp this.1
  rw [inv_rpow (by norm_num) ε, ← rpow_neg (by norm_num)] at hl
  refine ⟨hl, (rpow_inv_le_iff_of_pos ?_ (by norm_num) εpos).mp this.2⟩
  linarith [(by apply rpow_nonneg (by norm_num) : 0 ≤ (2 : ℝ) ^ (-ε))]

lemma DeltaSpikeSupport' {ν : ℝ → ℝ} {ε x : ℝ} (εpos : 0 < ε) (xnonneg : 0 ≤ x)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    DeltaSpike ν ε x ≠ 0 → x ∈ Icc (2 ^ (-ε)) (2 ^ ε) := by
  intro h
  have : (fun x ↦ if x < 0 then 0 else DeltaSpike ν ε x) x = DeltaSpike ν ε x := by
    simp [xnonneg]
  rw [← this] at h
  exact (Function.support_subset_iff.mp <| DeltaSpikeSupport_aux εpos suppν) _ h

lemma DeltaSpikeSupport {ν : ℝ → ℝ} {ε x : ℝ} (εpos : 0 < ε) (xnonneg : 0 ≤ x)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    x ∉ Icc (2 ^ (-ε)) (2 ^ ε) → DeltaSpike ν ε x = 0 := by
  contrapose!; exact DeltaSpikeSupport' εpos xnonneg suppν

lemma DeltaSpikeContinuous {ν : ℝ → ℝ} {ε : ℝ} (εpos : 0 < ε)
    (diffν : ContDiff ℝ 1 ν) : Continuous (fun x ↦ DeltaSpike ν ε x) := by
  apply diffν.continuous.comp (g := ν) _ |>.div_const
  exact continuous_id.rpow_const fun _ ↦ Or.inr <| div_nonneg (by norm_num) εpos.le

lemma DeltaSpikeOfRealContinuous {ν : ℝ → ℝ} {ε : ℝ} (εpos : 0 < ε)
    (diffν : ContDiff ℝ 1 ν) : Continuous (fun x ↦ (DeltaSpike ν ε x : ℂ)) :=
  continuous_ofReal.comp <| DeltaSpikeContinuous εpos diffν



theorem MellinOfDeltaSpike (ν : ℝ → ℝ) {ε : ℝ} (εpos : ε > 0) (s : ℂ) :
    mellin (fun x ↦ (DeltaSpike ν ε x : ℂ)) s = mellin (fun x ↦ (ν x : ℂ)) (ε * s) := by
  unfold DeltaSpike
  push_cast
  rw [mellin_div_const, mellin_comp_rpow (fun x ↦ (ν x : ℂ)), abs_of_nonneg (by positivity)]
  simp only [one_div, inv_inv, ofReal_inv, div_inv_eq_mul, real_smul]
  rw [mul_div_cancel_left₀ _ (ne_zero_of_re_pos εpos)]
  ring_nf






lemma MellinOfDeltaSpikeAt1 (ν : ℝ → ℝ) {ε : ℝ} (εpos : ε > 0) :
    mellin (fun x ↦ (DeltaSpike ν ε x : ℂ)) 1 = mellin (fun x ↦ (ν x : ℂ)) ε := by
  convert MellinOfDeltaSpike ν εpos 1; simp [mul_one]




lemma MellinOfDeltaSpikeAt1_asymp {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2)
    (mass_one : ∫ x in Set.Ioi 0, ν x / x = 1) :
    (fun (ε : ℝ) ↦ (mellin (fun x ↦ (ν x : ℂ)) ε) - 1) =O[𝓝[>]0] id := by
  have diff : DifferentiableWithinAt ℝ
      (fun (ε : ℝ) ↦ mellin (fun x ↦ (ν x : ℂ)) ε - 1) (Ioi 0) 0 := by
    apply DifferentiableAt.differentiableWithinAt
    simp only [(differentiableAt_const _).fun_sub_iff_left]
    refine DifferentiableAt.comp_ofReal ?_
    refine mellin_differentiableAt_of_isBigO_rpow (a := 1) (b := -1) ?_ ?_ (by simp) ?_ (by simp)
    · apply (Continuous.continuousOn ?_).locallyIntegrableOn (by simp)
      have := diffν.continuous; continuity
    · apply Asymptotics.IsBigO.trans_le (g' := fun _ ↦ (0 : ℝ)) ?_ (by simp)
      apply BigO_zero_atTop_of_support_in_Icc (a := 1 / 2) (b := 2)
      rwa [ν.support_ofReal]
    · apply Asymptotics.IsBigO.trans_le (g' := fun _ ↦ (0 : ℝ)) ?_ (by simp)
      apply BigO_zero_atZero_of_support_in_Icc (a := 1 / 2) (b := 2) (ha := (by norm_num))
      rwa [ν.support_ofReal]
  have := ofReal_zero ▸ diff.isBigO_sub
  simp only [sub_sub_sub_cancel_right, sub_zero] at this
  convert! this using 1
  simp only [mellin, zero_sub, cpow_neg_one, smul_eq_mul]
  funext ε
  congr 1
  symm
  calc (∫ (t : ℝ) in Ioi 0, (↑t)⁻¹ * ↑(ν t) : ℂ)
      = ∫ (t : ℝ) in Ioi 0, ((ν t / t : ℝ) : ℂ) :=
        integral_congr_ae (Filter.Eventually.of_forall fun t => by push_cast; ring)
    _ = ((∫ t in Ioi 0, ν t / t : ℝ) : ℂ) := integral_ofReal
    _ = 1 := by rw [mass_one, ofReal_one]





lemma MellinOf1 (s : ℂ) (h : s.re > 0) :
    mellin ((fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0)) s = 1 / s := by
  convert (hasMellin_one_Ioc h).right
  congr





noncomputable def Smooth1 (ν : ℝ → ℝ) (ε : ℝ) : ℝ → ℝ :=
  MellinConvolution (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) (DeltaSpike ν ε)



lemma Smooth1_def_ite {ν : ℝ → ℝ} {ε x : ℝ} (xpos : 0 < x) :
    Smooth1 ν ε x = MellinConvolution (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0)
      (fun x ↦ if x < 0 then 0 else DeltaSpike ν ε x) x := by
  unfold Smooth1
  rw [MellinConvolutionSymmetric _ _ xpos]
  conv => lhs; rw [MellinConvolutionSymmetric _ _ xpos]
  unfold MellinConvolution
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi]
  simp +contextual only [mem_Ioi, true_and, ite_mul, one_mul, zero_mul, RCLike.ofReal_real_eq_id,
    id_eq, mul_ite, mul_zero]
  intro y ypos
  rw [eq_comm, ite_eq_right (by push Not; positivity)]











lemma Smooth1Properties_estimate {ε : ℝ} (εpos : 0 < ε) :
    (1 - 2 ^ (-ε)) / ε < Real.log 2 := by
  apply (div_lt_iff₀' εpos).mpr
  have : 1 - 1 / (2 : ℝ) ^ ε = ((2 : ℝ) ^ ε - 1) / (2 : ℝ) ^ ε := by
    rw [sub_div, div_self (by positivity)]
  rw [← Real.log_rpow (by norm_num), rpow_neg (by norm_num), inv_eq_one_div (2 ^ ε), this]
  set c := (2 : ℝ) ^ ε
  have hc : 1 < c := by
    rw [← rpow_zero (2 : ℝ)]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num) εpos
  apply (div_lt_iff₀' (by positivity)).mpr <| lt_sub_iff_add_lt'.mp ?_
  let f := (fun x ↦ x * Real.log x - x)
  rw [(by simp [f] : -1 = f 1), (by simp [f] : c * Real.log c - c = f c)]
  have mono: StrictMonoOn f <| Ici 1 := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
    · apply continuousOn_id.mul (continuousOn_id.log ?_) |>.sub continuousOn_id
      intro x hx; simp only [mem_Ici] at hx; simp only [id_eq, ne_eq]; linarith
    · intro x hx; simp only [nonempty_Iio, interior_Ici', mem_Ioi] at hx
      dsimp only [f]
      rw [deriv_fun_sub, deriv_fun_mul, Real.deriv_log, deriv_id'', one_mul, mul_inv_cancel₀]
      · simp [log_pos hx]
      · linarith
      · simp only [differentiableAt_fun_id]
      · simp only [differentiableAt_log_iff, ne_eq]; linarith
      · exact differentiableAt_fun_id.mul <| differentiableAt_fun_id.log (by linarith)
      · simp only [differentiableAt_fun_id]
  exact mono (by rw [mem_Ici]) (mem_Ici.mpr <| le_of_lt hc) hc





lemma Smooth1Properties_below_aux {x ε : ℝ} (hx : x ≤ 1 - Real.log 2 * ε) (εpos : 0 < ε) :
    x < 2 ^ (-ε) := by
  calc
    x ≤ 1 - Real.log 2 * ε := hx
    _ < 2 ^ (-ε) := ?_
  rw [sub_lt_iff_lt_add, add_comm, ← sub_lt_iff_lt_add]
  exact (div_lt_iff₀ εpos).mp <| Smooth1Properties_estimate εpos


lemma Smooth1Properties_below {ν : ℝ → ℝ} (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    ∃ (c : ℝ), 0 < c ∧ c = Real.log 2 ∧
      ∀ (ε x) (_ : 0 < ε), 0 < x → x ≤ 1 - c * ε → Smooth1 ν ε x = 1 := by
  set c := Real.log 2; use c
  refine ⟨log_pos (by norm_num), rfl, ?_⟩
  intro ε x εpos xpos hx
  have hx2 := Smooth1Properties_below_aux hx εpos
  rewrite [← DeltaSpikeMass mass_one εpos]
  unfold Smooth1 MellinConvolution
  calc
    _ = ∫ (y : ℝ) in Ioi 0,
        indicator (Ioc 0 1) (fun y ↦ DeltaSpike ν ε (x / y) / ↑y) y := ?_
    _ = ∫ (y : ℝ) in Ioi 0, DeltaSpike ν ε (x / y) / y := ?_
    _ = _ := integral_comp_div_I0i_haar (fun y ↦ DeltaSpike ν ε y) xpos
  · rw [setIntegral_congr_fun (by simp)]
    intro y hy
    by_cases h : y ≤ 1 <;> simp [indicator, mem_Ioi.mp hy, h]
  · rw [setIntegral_congr_fun (by simp)]
    intro y hy
    have : y ≠ 0 := by
      rintro rfl
      simp at hy
    simp only [indicator_apply_eq_self, mem_Ioc, not_and, not_le, div_eq_zero_iff, this, or_false]
    intro hy2; replace hy2 := hy2 <| mem_Ioi.mp hy
    apply DeltaSpikeSupport εpos ?_ suppν
    · simp only [mem_Icc, not_and, not_le]; intro
      linarith [(by apply (div_lt_iff₀ (by linarith)).mpr; nlinarith : x / y < 2 ^ (-ε))]
    · rw [le_div_iff₀ (by linarith), zero_mul]; exact xpos.le



lemma Smooth1Properties_above_aux {x ε : ℝ} (hx : 1 + (2 * Real.log 2) * ε ≤ x)
    (hε : ε ∈ Ioo 0 1) :
    2 ^ ε < x := by
  calc
    x ≥ 1 + (2 * Real.log 2) * ε := hx
    _ > 2 ^ ε := ?_
  refine lt_add_of_sub_left_lt <| (div_lt_iff₀ hε.1).mp ?_
  calc
    2 * Real.log 2 > 2 * (1 - 2 ^ (-ε)) / ε := ?_
    _ > 2 ^ ε * (1 - 2 ^ (-ε)) / ε := ?_
    _ = (2 ^ ε - 1) / ε := ?_
  · field_simp
    exact Smooth1Properties_estimate hε.1
  · have : (2 : ℝ) ^ ε < 2 := by
      have h := rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hε.2
      rwa [Real.rpow_one] at h
    have pos: 0 < (1 - 2 ^ (-ε)) / ε := by
      refine div_pos ?_ hε.1
      rw [sub_pos]
      have h := rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) (neg_lt_zero.mpr hε.1)
      rwa [Real.rpow_zero] at h
    have := (mul_lt_mul_iff_left₀ pos).mpr this
    ring_nf at this ⊢
    exact this
  · have : (2 : ℝ) ^ ε * (2 : ℝ) ^ (-ε) = (2 : ℝ) ^ (ε - ε) := by
      rw [← rpow_add (by norm_num), add_neg_cancel, sub_self]
    conv => lhs; lhs; ring_nf; rhs; simp [this]

lemma Smooth1Properties_above_aux2 {x y ε : ℝ} (hε : ε ∈ Ioo 0 1) (hy : y ∈ Ioc 0 1)
  (hx2 : 2 ^ ε < x) :
    2 < (x / y) ^ (1 / ε) := by
  obtain ⟨εpos, ε1⟩ := hε
  obtain ⟨ypos, y1⟩ := hy
  calc
    _ > (2 ^ ε / y) ^ (1 / ε) := ?_
    _ = 2 / y ^ (1 / ε) := ?_
    _ ≥ 2 / y := ?_
    _ ≥ 2 := ?_
  · rw [gt_iff_lt, div_rpow, div_rpow, lt_div_iff₀, mul_comm_div, div_self, mul_one]
    <;> try positivity
    · exact rpow_lt_rpow (by positivity) hx2 (by positivity)
    · exact LT.lt.le <| lt_trans (by positivity) hx2
  · rw [div_rpow, ← rpow_mul, mul_div_cancel₀ 1 <| ne_of_gt εpos, rpow_one] <;> positivity
  · have : y ^ (1 / ε) ≤ y := by
      nth_rewrite 2 [← rpow_one y]
      exact rpow_le_rpow_of_exponent_ge ypos y1 (by linarith [one_lt_one_div εpos ε1])
    have pos : 0 < y ^ (1 / ε) := rpow_pos_of_pos ypos _
    rw [ge_iff_le, div_le_iff₀, div_mul_eq_mul_div, le_div_iff₀', mul_comm] <;> linarith
  · rw [ge_iff_le, le_div_iff₀ <| ypos]; exact (mul_le_iff_le_one_right zero_lt_two).mpr y1


lemma Smooth1Properties_above {ν : ℝ → ℝ} (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    ∃ (c : ℝ), 0 < c ∧ c = 2 * Real.log 2 ∧
      ∀ (ε x) (_ : ε ∈ Ioo 0 1), 1 + c * ε ≤ x → Smooth1 ν ε x = 0 := by
  set c := 2 * Real.log 2; use c
  constructor
  · simp only [c, zero_lt_two, mul_pos_iff_of_pos_left]; exact log_pos (by norm_num)
  constructor
  · rfl
  intro ε x hε hx
  have hx2 := Smooth1Properties_above_aux hx hε
  unfold Smooth1 MellinConvolution
  simp only [ite_mul, one_mul, zero_mul, RCLike.ofReal_real_eq_id, id_eq]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  have ypos := mem_Ioi.mp hy
  by_cases y1 : y ≤ 1
  swap
  · simp [ypos, y1]
  simp only [mem_Ioi.mp hy, y1, and_self, ↓reduceIte, div_eq_zero_iff]; left
  apply DeltaSpikeSupport hε.1 ?_ suppν
  on_goal 1 =>
    simp only [mem_Icc, not_and, not_le]
  on_goal 2 =>
    suffices h : 2 ^ ε < x / y by
      linarith [(by apply rpow_pos_of_pos (by norm_num) : 0 < (2 : ℝ) ^ ε)]
  all_goals
  try intro
  have : x / y = ((x / y) ^ (1 / ε)) ^ ε := by
    rw [← rpow_mul]
    simp only [one_div, inv_mul_cancel₀ (ne_of_gt hε.1), rpow_one]
    apply div_nonneg_iff.mpr; left;
    exact ⟨(le_trans (rpow_pos_of_pos (by norm_num) ε).le) hx2.le, ypos.le⟩
  rw [this]
  refine rpow_lt_rpow (by norm_num) ?_ hε.1
  exact Smooth1Properties_above_aux2 hε ⟨ypos, y1⟩ hx2


lemma DeltaSpikeNonNeg_of_NonNeg {ν : ℝ → ℝ} (νnonneg : ∀ x > 0, 0 ≤ ν x)
     {x ε : ℝ} (xpos : 0 < x) (εpos : 0 < ε) :
    0 ≤ DeltaSpike ν ε x := by
  dsimp [DeltaSpike]
  have : 0 < x ^ (1 / ε) := by positivity
  have : 0 ≤ ν (x ^ (1 / ε)) := νnonneg _ this
  positivity

lemma MellinConvNonNeg_of_NonNeg {f g : ℝ → ℝ} (f_nonneg : ∀ x > 0, 0 ≤ f x)
    (g_nonneg : ∀ x > 0, 0 ≤ g x) {x : ℝ} (xpos : 0 < x) :
    0 ≤ MellinConvolution f g x := by
  dsimp [MellinConvolution]
  apply MeasureTheory.setIntegral_nonneg
  · exact measurableSet_Ioi
  · intro y ypos; simp only [mem_Ioi] at ypos
    have : 0 ≤ f y := f_nonneg _ ypos
    have : 0 < x / y := by positivity
    have : 0 ≤ g (x / y) := g_nonneg _ this
    positivity



lemma Smooth1Nonneg {ν : ℝ → ℝ} (νnonneg : ∀ x > 0, 0 ≤ ν x) {ε x : ℝ}
    (xpos : 0 < x) (εpos : 0 < ε) : 0 ≤ Smooth1 ν ε x := by
  dsimp [Smooth1]
  apply MellinConvNonNeg_of_NonNeg ?_ ?_ xpos
  · intro y hy; by_cases h : y ≤ 1 <;> simp [h, hy]
  · intro y ypos; exact DeltaSpikeNonNeg_of_NonNeg νnonneg ypos εpos


lemma Smooth1LeOne_aux {x ε : ℝ} {ν : ℝ → ℝ} (xpos : 0 < x) (εpos : 0 < ε)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    ∫ (y : ℝ) in Ioi 0, ν ((x / y) ^ (1 / ε)) / ε / y = 1 := by
    calc
      _ = ∫ (y : ℝ) in Ioi 0, (ν (y ^ (1 / ε)) / ε) / y := ?_
      _ = ∫ (y : ℝ) in Ioi 0, ν y / y := ?_
      _ = 1 := mass_one
    · have := integral_comp_div_I0i_haar (fun y ↦ ν ((x / y) ^ (1 / ε)) / ε) xpos
      convert! this.symm using 1
      congr; funext y; congr; field_simp [mul_comm]
    · have := integral_comp_rpow_I0i_haar_real (fun y ↦ ν y) (one_div_ne_zero εpos.ne')
      rw [← this, abs_of_pos <| one_div_pos.mpr εpos]
      field_simp



lemma Smooth1LeOne {ν : ℝ → ℝ} (νnonneg : ∀ x > 0, 0 ≤ ν x)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) {ε : ℝ} (εpos : 0 < ε) {x : ℝ} (xpos : 0 < x) :
    Smooth1 ν ε x ≤ 1 := by
  unfold Smooth1 MellinConvolution DeltaSpike
  have := Smooth1LeOne_aux xpos εpos mass_one
  calc
    _ = ∫ (y : ℝ) in Ioi 0,
        (fun y ↦ if y ∈ Ioc 0 1 then 1 else 0) y * (ν ((x / y) ^ (1 / ε)) / ε / y) := ?_
    _ ≤ ∫ (y : ℝ) in Ioi 0, (ν ((x / y) ^ (1 / ε)) / ε) / y := ?_
    _ = 1 := this
  · rw [setIntegral_congr_fun (by simp)]
    simp only [ite_mul, one_mul, zero_mul, RCLike.ofReal_real_eq_id, id_eq, mem_Ioc]
    intro y hy; aesop
  · refine setIntegral_mono_on ?_ (integrable_of_integral_eq_one this) (by simp) ?_
    · refine integrable_of_integral_eq_one this |>.bdd_mul ?_
        (ae_of_all _ <| by aesop)
      have : (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) =
          indicator (Ioc 0 1) (1 : ℝ → ℝ) := by
        aesop
      simp only [mem_Ioc, this, measurableSet_Ioc, aestronglyMeasurable_indicator_iff]
      exact aestronglyMeasurable_one
    · simp only [ite_mul, one_mul, zero_mul]
      intro y hy
      by_cases h : y ≤ 1
      · aesop
      field_simp
      simp only [mem_Ioc, h, and_false, ↓reduceIte, one_div, mul_zero]
      simp only [mem_Ioi] at hy
      apply div_nonneg
      · apply νnonneg; exact rpow_pos_of_pos (div_pos xpos <| mem_Ioi.mp hy) _
      · positivity





set_option maxHeartbeats 1700000 in
lemma MellinOfSmooth1a {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2)
    {ε : ℝ} (εpos : 0 < ε) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) s =
      s⁻¹ * mellin (fun x ↦ (ν x : ℂ)) (ε * s) := by
  let f' : ℝ → ℂ := fun x ↦ DeltaSpike ν ε x
  let f : ℝ → ℂ := fun x ↦ DeltaSpike ν ε x / x
  let g : ℝ → ℂ := fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0
  let F : ℝ × ℝ → ℂ := Function.uncurry fun x y ↦ f y * g (x / y) * (x : ℂ) ^ (s - 1)
  let S := {⟨x, y⟩ : ℝ × ℝ | 0 < x  ∧ x ≤ y ∧ 2 ^ (-ε) ≤ y ∧ y ≤ 2 ^ ε}
  let F' : ℝ × ℝ → ℂ := piecewise S (fun ⟨x, y⟩ ↦ f y * (x : ℂ) ^ (s - 1))
     (fun _ ↦ 0)
  let Tx := Ioc 0 ((2 : ℝ) ^ ε)
  let Ty := Icc ((2 : ℝ) ^ (-ε)) ((2 : ℝ) ^ ε)

  have Seq : S = (Tx ×ˢ Ty) ∩ {(x, y) : ℝ × ℝ | x ≤ y} := by
    ext ⟨x, y⟩; constructor
    · exact fun h ↦ ⟨⟨⟨h.1, le_trans h.2.1 h.2.2.2⟩, ⟨h.2.2.1, h.2.2.2⟩⟩, h.2.1⟩
    · exact fun h ↦  ⟨h.1.1.1, ⟨h.2, h.1.2.1, h.1.2.2⟩⟩
  have SsubI : S ⊆ Ioi 0 ×ˢ Ioi 0 :=
    fun z hz ↦ ⟨hz.1, lt_of_lt_of_le (by apply rpow_pos_of_pos; norm_num) hz.2.2.1⟩
  have SsubT: S ⊆ Tx ×ˢ Ty := by simp_rw [Seq, inter_subset_left]
  have Smeas : MeasurableSet S := by
    rw [Seq]; apply MeasurableSet.inter ?_ <| measurableSet_le measurable_fst measurable_snd
    simp [measurableSet_prod, Tx, Ty]

  have int_F: IntegrableOn F (Ioi 0 ×ˢ Ioi 0) := by
    apply IntegrableOn.congr_fun (f := F') ?_ ?_ (by simp [measurableSet_prod]); swap
    · simp only [F, F', f, g, mul_ite, mul_one, mul_zero]
      intro ⟨x, y⟩ hz
      by_cases hS : ⟨x, y⟩ ∈ S <;> simp only [hS, piecewise]
      <;> simp only [mem_prod, mem_Ioi, mem_ofPred_eq, not_and, not_le, S] at hz hS
      · simp [div_pos hz.1 hz.2, (div_le_one hz.2).mpr hS.2.1]
      · by_cases hxy : x / y ≤ 1
        swap
        · simp [hxy]
        have hy : y ∉ Icc (2 ^ (-ε)) (2 ^ ε) := by
          simp only [mem_Icc, not_and, not_le]; exact hS hz.1 <| (div_le_one hz.2).mp hxy
        simp [DeltaSpikeSupport εpos hz.2.le suppν hy]
    · apply Integrable.piecewise Smeas.nullMeasurableSet ?_ integrableOn_zero
      simp only [IntegrableOn, Measure.restrict_restrict_of_subset SsubI]
      apply MeasureTheory.Integrable.mono_measure ?_
      · apply MeasureTheory.Measure.restrict_mono SsubT le_rfl
      have : volume.restrict (Tx ×ˢ Ty) = (volume.restrict Tx).prod (volume.restrict Ty) := by
        rw [Measure.prod_restrict, MeasureTheory.Measure.volume_eq_prod]
      erw [this]; conv => lhs; intro; rw [mul_comm]
      apply MeasureTheory.Integrable.mul_prod (f := fun x ↦ (x : ℂ) ^ (s - 1))
        (μ := Measure.restrict volume Tx)
      · simp only [Tx]
        rw [← IntegrableOn, integrableOn_Ioc_iff_integrableOn_Ioo,
          intervalIntegral.integrableOn_Ioo_cpow_iff]
        · simp [hs]
        · apply rpow_pos_of_pos (by norm_num)
      · apply (ContinuousOn.div ?_ ?_ ?_).integrableOn_compact isCompact_Icc
        · exact (DeltaSpikeOfRealContinuous εpos diffν).continuousOn
        · exact continuous_ofReal.continuousOn
        · intro x hx; simp only [mem_Icc] at hx; simp only [ofReal_ne_zero]
          linarith [(by apply rpow_pos_of_pos (by norm_num) : (0 : ℝ) < 2 ^ (-ε))]

  have hInt : IntegrableOn
      (fun (x y : ℝ) ↦ f' y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)).uncurry
      (Ioi 0 ×ˢ Ioi 0) := by
    refine int_F.congr_fun ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
    rintro ⟨x, y⟩ _
    change (f' y / (y : ℂ)) * g (x / y) * (x : ℂ) ^ (s - 1) =
      f' y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)
    rw [div_mul_eq_mul_div]
  have H : mellin (MellinConvolution g f') s = mellin (MellinConvolution f' g) s := by
    unfold mellin
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact congrArg (fun z : ℂ ↦ (x : ℂ) ^ (s - 1) • z)
      (MellinConvolutionSymmetric g f' (mem_Ioi.mp hx))
  have hsmooth : (fun x ↦ (Smooth1 ν ε x : ℂ)) = MellinConvolution g f' := by
    funext x
    let h : ℝ → ℝ := fun y ↦ (if 0 < y ∧ y ≤ 1 then 1 else 0) * DeltaSpike ν ε (x / y) / y
    change ((∫ y in Ioi (0 : ℝ), h y : ℝ) : ℂ) =
      ∫ y in Ioi (0 : ℝ), g y * f' (x / y) / y
    calc
      _ = ∫ y in Ioi (0 : ℝ), (h y : ℂ) :=
        (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Ioi (0 : ℝ))) (f := h)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with y
        by_cases hy : 0 < y ∧ y ≤ 1 <;> simp [h, g, f', hy]
  have h1 : mellin g s = 1 / s := MellinOf1 s hs
  have h2 : mellin f' s = mellin (fun x ↦ (ν x : ℂ)) (ε * s) :=
    MellinOfDeltaSpike ν εpos s
  rw [hsmooth, H, MellinConvolutionTransform f' g s hInt, h1, h2, one_div, mul_comm]



lemma MellinOfSmooth1b {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2) :
    ∃ (C : ℝ) (_ : 0 < C), ∀ (σ₁ : ℝ) (_ : 0 < σ₁)
    (s) (_ : σ₁ ≤ s.re) (_ : s.re ≤ 2) (ε : ℝ) (_ : 0 < ε) (_ : ε < 1),
    ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ ≤ C * (ε * ‖s‖ ^ 2)⁻¹ := by
  obtain ⟨C, Cpos, hC⟩ := MellinOfPsi diffν suppν
  refine ⟨C, Cpos, ?_⟩
  intro σ₁ σ₁pos s hs1 hs2 ε εpos ε_lt_one
  rw [MellinOfSmooth1a diffν suppν εpos <| lt_of_le_of_lt' hs1 σ₁pos]
  have hh1 : ε * σ₁ ≤ (ε * s).re := by
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hh2 : (ε * s).re ≤ 2 := by
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith
  calc
    ‖s⁻¹ * mellin (fun x ↦ (ν x : ℂ)) (ε * s)‖ =
        ‖s⁻¹‖ * ‖mellin (fun x ↦ (ν x : ℂ)) (ε * s)‖ := by simp
    _                        ≤ ‖s⁻¹‖ * (C * (ε * ‖s‖)⁻¹) := by
      gcongr
      convert! hC (ε * σ₁) (by positivity) (ε * s) hh1 hh2
      simp [abs_eq_self.mpr εpos.le]
    _                        = C * (ε * ‖s‖ ^ 2)⁻¹ := by
      simp only [norm_inv, mul_inv_rev]
      ring





lemma MellinOfSmooth1c {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    (fun ε ↦ mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 - 1) =O[𝓝[>]0] id := by
  have h := MellinOfDeltaSpikeAt1_asymp diffν suppν mass_one
  rw [Asymptotics.isBigO_iff] at h ⊢
  obtain ⟨c, hc⟩ := h
  use c
  filter_upwards [hc, Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < 1)] with ε hε hε'
  rw [MellinOfSmooth1a diffν suppν hε'.1 (s := 1) (by norm_num)]
  simp only [inv_one, mul_one, one_mul, id_eq, Real.norm_eq_abs]
  exact hε




lemma Smooth1ContinuousAt {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : SmoothingF.support ⊆ Icc (1 / 2) 2)
    {ε : ℝ} (εpos : 0 < ε) {y : ℝ} (ypos : 0 < y) :
    ContinuousAt (fun x ↦ Smooth1 SmoothingF ε x) y := by
  apply ContinuousAt.congr
    (f := (fun x ↦ MellinConvolution (DeltaSpike SmoothingF ε)
      (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) x)) _
  · filter_upwards [lt_mem_nhds ypos] with x hx
    apply MellinConvolutionSymmetric _ _ hx
  apply continuousAt_of_dominated (bound := (fun x ↦ 2 ^ ε * DeltaSpike SmoothingF ε x))
  · filter_upwards [lt_mem_nhds ypos] with x hx
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · apply Measurable.mul
      · exact Continuous.measurable <| DeltaSpikeContinuous εpos diffSmoothingF
      · apply Measurable.ite _ (by fun_prop) (by fun_prop)
        apply MeasurableSet.congr (s := Ici x) (by measurability)
        ext a
        constructor
        · intro ha
          have apos : 0 < a := lt_of_lt_of_le hx ha
          constructor
          · exact div_pos hx apos
          · exact (div_le_one apos).mpr ha
        · intro ha
          have : 0 < a := (div_pos_iff_of_pos_left hx).mp ha.1
          exact (div_le_one this).mp ha.2
    · fun_prop
  · filter_upwards [lt_mem_nhds ypos] with x hx
    filter_upwards [ae_restrict_mem (by measurability)] with t ht
    simp only [mul_ite, mul_one, mul_zero, RCLike.ofReal_real_eq_id, id_eq, norm_div, norm_eq_abs]
    by_cases! h : DeltaSpike SmoothingF ε t = 0
    · simp [h]
    have := DeltaSpikeSupport' εpos ht.le suppSmoothingF h
    have dsnonneg : 0 ≤ DeltaSpike SmoothingF ε t := by
      apply DeltaSpikeNonNeg_of_NonNeg <;> assumption
    calc
      _ ≤ |DeltaSpike SmoothingF ε t| / |t| := by
        gcongr
        · split_ifs with h
          · apply le_refl
          · exact dsnonneg
      _ ≤ _ := by
        rw [abs_of_nonneg dsnonneg, mul_comm, div_eq_mul_one_div, abs_of_pos ht]
        gcongr
        apply (one_div_le ht (by bound)).mpr
        · convert this.1 using 1
          rw [div_eq_iff (by positivity), ← rpow_add (by norm_num), neg_add_cancel, rpow_zero]
  · apply Integrable.const_mul
    apply (integrable_indicator_iff (by measurability)).mp
    apply (integrableOn_iff_integrable_of_support_subset (s := Icc (2 ^ (-ε)) (2 ^ ε)) _).mp
    · apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply ContinuousOn.congr  (f := DeltaSpike SmoothingF ε)
      · apply Continuous.continuousOn
        apply DeltaSpikeContinuous<;> assumption
      · intro x hx
        have : x ∈ Ioi 0 := by
          apply mem_Ioi.mpr
          apply lt_of_lt_of_le (by bound) hx.1
        rw [indicator, ite_eq_left this]
    · unfold indicator
      simp_rw [mem_Ioi]
      apply Function.support_subset_iff.mpr
      simp only [ne_eq, ite_eq_right_iff, Classical.not_imp, mem_Icc, and_imp]
      intro x hx
      apply DeltaSpikeSupport' εpos hx.le suppSmoothingF
  · have : ∀ᵐ (a : ℝ) ∂volume.restrict (Ioi 0), a ≠ y := by
      apply ae_iff.mpr
      simp
    filter_upwards [ae_restrict_mem (by measurability), this] with x hx hx2
    simp only [mem_Ioi] at hx
    apply ContinuousAt.div_const
    apply ContinuousAt.mul (by fun_prop)
    have : (fun x_1 ↦ if 0 < x_1 / x ∧ x_1 / x ≤ 1 then 1 else 0) =
        (Ioc 0 x).indicator (fun _ ↦ (1 : ℝ)) := by
      ext t
      unfold indicator
      simp [div_pos_iff_of_pos_right, div_le_one₀, hx]
    change ContinuousAt (fun t ↦ if 0 < t / x ∧ t / x ≤ 1 then (1 : ℝ) else 0) y
    rw [this]
    apply ContinuousOn.continuousAt_indicator (by fun_prop)
    simp [frontier_Ioc hx, ypos.ne', hx2.symm]




lemma Smooth1MellinConvergent {Ψ : ℝ → ℝ} {ε : ℝ} (diffΨ : ContDiff ℝ 1 Ψ)
    (suppΨ : Ψ.support ⊆ Icc (1 / 2) 2) (hε : ε ∈ Ioo 0 1)
    (Ψnonneg : ∀ x > 0, 0 ≤ Ψ x) (mass_one : ∫ x in Ioi 0, Ψ x / x = 1)
    {s : ℂ} (hs : 0 < s.re) : MellinConvergent (fun x ↦ (Smooth1 Ψ ε x : ℂ)) s := by
  apply mellinConvergent_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
  · apply ContinuousOn.locallyIntegrableOn _ (by measurability)
    apply continuousOn_of_forall_continuousAt
    exact fun x hx ↦ Smooth1ContinuousAt diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
  · rw [Asymptotics.isBigO_iff]
    use 1
    obtain ⟨c, cpos, ceq, hc⟩ := Smooth1Properties_above suppΨ
    filter_upwards [eventually_ge_atTop (1 + c * ε)] with x hx
    rw [hc _ _ hε hx]
    simp only [ofReal_zero, norm_zero, neg_mul, one_mul, norm_eq_abs, abs_exp]
    bound
  · rw [Asymptotics.isBigO_iff]
    use 1
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp only [norm_real, norm_eq_abs, neg_zero, rpow_zero, one_mem, CStarRing.norm_of_mem_unitary,
      mul_one]
    rw [abs_of_nonneg <| Smooth1Nonneg Ψnonneg hx hε.1]
    exact Smooth1LeOne Ψnonneg mass_one hε.1 hx

lemma Smooth1MellinDifferentiable {Ψ : ℝ → ℝ} {ε : ℝ} (diffΨ : ContDiff ℝ 1 Ψ)
    (suppΨ : Ψ.support ⊆ Icc (1 / 2) 2) (hε : ε ∈ Ioo 0 1)
    (Ψnonneg : ∀ x > 0, 0 ≤ Ψ x) (mass_one : ∫ x in Ioi 0, Ψ x / x = 1)
    {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin (fun x ↦ (Smooth1 Ψ ε x : ℂ))) s := by
  apply mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
  · apply ContinuousOn.locallyIntegrableOn _ (by measurability)
    apply continuousOn_of_forall_continuousAt
    exact fun x hx ↦ Smooth1ContinuousAt diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
  · rw [Asymptotics.isBigO_iff]
    use 1
    obtain ⟨c, cpos, ceq, hc⟩ := Smooth1Properties_above suppΨ
    filter_upwards [eventually_ge_atTop (1 + c * ε)] with x hx
    rw [hc _ _ hε hx]
    simp only [ofReal_zero, norm_zero, neg_mul, one_mul, norm_eq_abs, abs_exp]
    bound
  · rw [Asymptotics.isBigO_iff]
    use 1
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp only [norm_real, norm_eq_abs, neg_zero, rpow_zero, one_mem, CStarRing.norm_of_mem_unitary,
      mul_one]
    rw [abs_of_nonneg <| Smooth1Nonneg Ψnonneg hx hε.1]
    exact Smooth1LeOne Ψnonneg mass_one hε.1 hx

end

-- Adapted from Erdos/Problem520/External/PNT/Fourier.lean.
section

-- Adapted from PrimeNumberTheoremAnd tag v4.36.0.
-- https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/releases/tag/v4.36.0




open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

section lemmas

@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp (by simp)

@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

noncomputable def e (u : ℝ) : ℝ →ᵇ ℂ where
  toFun v := 𝐞 (-v * u)
  map_bounded' :=
    ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simp [Circle.norm_coe, one_add_one_eq_two])⟩

@[simp] lemma e_apply (u : ℝ) (v : ℝ) : e u v = 𝐞 (-v * u) := rfl

theorem hasDerivAt_e {u x : ℝ} : HasDerivAt (e u) (-2 * π * u * I * e u x) x := by
  have l2 : HasDerivAt (fun v => -v * u) (-u) x := by
    simpa only [neg_mul_comm] using hasDerivAt_mul_const (-u)
  convert! (hasDerivAt_fourierChar (-x * u)).scomp x l2 using 1
  change _ = ((-u : ℝ) : ℂ) * _ 
  simp ; ring

lemma fourierIntegral_deriv_aux2 (e : ℝ →ᵇ ℂ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (⇑e * f) :=
  hf.bdd_mul e.continuous.aestronglyMeasurable (ae_of_all _ e.norm_coe_le_norm)

@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]

@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x

@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x

@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u

end lemmas

theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv



lemma tendsto_intervalIntegral_zero_of_uniform_norm_bound
    {f : ℝ → ℝ → ℂ} {lo hi : ℝ} {B : ℝ → ℝ}
    (hB : Filter.Tendsto (fun T : ℝ => B T * |hi - lo|) Filter.atTop (nhds 0))
    (hf : ∀ᶠ T in Filter.atTop, ∀ x ∈ Set.uIoc lo hi, ‖f T x‖ ≤ B T) :
    Filter.Tendsto (fun T : ℝ => ∫ x in lo..hi, f T x) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun T => norm_nonneg _) ?_ hB
  filter_upwards [hf] with T hT
  exact intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => hT x hx)


lemma tendsto_const_mul_log_add_two_div_add_two_atTop (K : ℝ) :
    Filter.Tendsto (fun T : ℝ => K * (Real.log (T + 2) / (T + 2)))
      Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num : (1 : ℝ) ≠ 0))
  have hshift : Filter.Tendsto (fun T : ℝ => Real.log (T + 2) / (T + 2))
      Filter.atTop (nhds 0) := by
    have := h0.comp (tendsto_atTop_add_const_right Filter.atTop 2 tendsto_id)
    simpa [Function.comp_def] using this
  simpa using hshift.const_mul K



lemma norm_fourier_le_integral_deriv_div
    (g : ℝ → ℂ) (hg : Integrable g) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) {w : ℝ} (hw : w ≠ 0) :
    ‖𝓕 g w‖ ≤ (∫ x, ‖deriv g x‖ ∂volume) / ((2 * Real.pi) * |w|) := by
  have hmul :
      𝓕 (deriv g) w = (2 * Real.pi * Complex.I * (w : ℂ)) * 𝓕 g w := by
    have h := congrFun (Real.fourier_deriv hg hdiff hg') w
    simpa [smul_eq_mul, mul_assoc] using h
  have h_fourier :
      ‖𝓕 (deriv g) w‖ ≤ ∫ x, ‖deriv g x‖ ∂volume := by
    exact VectorFourier.norm_fourierIntegral_le_integral_norm 𝐞 volume (innerₗ ℝ)
      (deriv g) w
  have hleft :
      ((2 * Real.pi) * |w|) * ‖𝓕 g w‖ =
        ‖(2 * Real.pi * Complex.I * (w : ℂ)) * 𝓕 g w‖ := by
    have htwopi : ‖(2 * ↑Real.pi : ℂ)‖ = 2 * Real.pi := by
      rw [norm_mul, Complex.norm_two, Complex.norm_of_nonneg Real.pi_pos.le]
    have hwc : ‖(w : ℂ)‖ = |w| := by rw [norm_real, Real.norm_eq_abs]
    rw [norm_mul, norm_mul, norm_mul, htwopi, norm_I, hwc]
    ring
  have hmain : ((2 * Real.pi) * |w|) * ‖𝓕 g w‖ ≤ ∫ x, ‖deriv g x‖ ∂volume := by
    rw [hleft, ← hmul]
    exact h_fourier
  have hpos : 0 < (2 * Real.pi) * |w| := by
    positivity
  exact (le_div_iff₀ hpos).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmain)



lemma norm_oscillatory_integral_le_integral_deriv_div
    (g : ℝ → ℂ) (hg : Integrable g) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) {T : ℝ} (hT : 0 < T) :
    ‖∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume‖ ≤
      (∫ x, ‖deriv g x‖ ∂volume) / T := by
  have hw : -T / (2 * Real.pi) ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr hT.ne') (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hfourier := norm_fourier_le_integral_deriv_div g hg hdiff hg' hw
  have heq :
      (∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume) =
        𝓕 g (-T / (2 * Real.pi)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with y
    rw [smul_eq_mul]
    rw [mul_comm (g y)]
    congr 1
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [heq]
  refine hfourier.trans_eq ?_
  congr 1
  have hden : (2 * Real.pi) * |-T / (2 * Real.pi)| = T := by
    have htwopi_pos : 0 < 2 * Real.pi := by positivity
    have hneg : -T / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hT) htwopi_pos
    rw [abs_of_neg hneg]
    field_simp [Real.pi_ne_zero]
  rw [hden]



lemma norm_oscillatory_integral_le_integral_deriv_div_abs
    (g : ℝ → ℂ) (hg : Integrable g) (hdiff : Differentiable ℝ g)
    (hg' : Integrable (deriv g)) {T : ℝ} (hT : T ≠ 0) :
    ‖∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume‖ ≤
      (∫ x, ‖deriv g x‖ ∂volume) / |T| := by
  have hw : -T / (2 * Real.pi) ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr hT) (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hfourier := norm_fourier_le_integral_deriv_div g hg hdiff hg' hw
  have heq :
      (∫ y, g y * exp ((T : ℂ) * Complex.I * (y : ℂ)) ∂volume) =
        𝓕 g (-T / (2 * Real.pi)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with y
    rw [smul_eq_mul]
    rw [mul_comm (g y)]
    congr 1
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [heq]
  refine hfourier.trans_eq ?_
  congr 1
  have hden : (2 * Real.pi) * |-T / (2 * Real.pi)| = |T| := by
    have htwopi_pos : 0 < 2 * Real.pi := by positivity
    rw [abs_div, abs_neg, abs_of_pos htwopi_pos]
    field_simp [Real.pi_ne_zero]
  rw [hden]

end

-- Adapted from Erdos/Problem520/External/PNT/ResidueCalcOnRectangles.lean.
section

open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}

noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)

noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)

noncomputable def HIntegral' (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    (1 / (2 * π * I)) • HIntegral f x₁ x₂ y

noncomputable def VIntegral' (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    (1 / (2 * π * I)) • VIntegral f x y₁ y₂

lemma HIntegral_symm :
    HIntegral f x₁ x₂ y = -HIntegral f x₂ x₁ y := integral_symm _ _

lemma VIntegral_symm :
    VIntegral f x y₁ y₂ = -VIntegral f x y₂ y₁ := by
  simp_rw [VIntegral, integral_symm y₁ y₂, smul_neg, neg_neg]




noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im



noncomputable abbrev RectangleIntegral' (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • RectangleIntegral f z w



noncomputable def UpperUIntegral (f : ℂ → E) (σ σ' T : ℝ) : E :=
    HIntegral f σ σ' T +
    I • (∫ y : ℝ in Ici T, f (σ' + y * I)) -
    I • (∫ y : ℝ in Ici T, f (σ + y * I))



noncomputable def LowerUIntegral (f : ℂ → E) (σ σ' T : ℝ) : E :=
    HIntegral f σ σ' (-T) -
    I • (∫ y : ℝ in Iic (-T), f (σ' + y * I)) +
    I • (∫ y : ℝ in Iic (-T), f (σ + y * I))



noncomputable def VerticalIntegral (f : ℂ → E) (σ : ℝ) : E :=
    I • ∫ t : ℝ, f (σ + t * I)


noncomputable abbrev VerticalIntegral' (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * π * I)) • VerticalIntegral f σ

lemma verticalIntegral_split_three (a b : ℝ)
    (hf : Integrable (fun t : ℝ ↦ f (σ + t * I))) :
    VerticalIntegral f σ =
      I • (∫ t in Iic a, f (σ + t * I)) + VIntegral f σ a b +
      I • ∫ t in Ici b, f (σ + t * I) := by
  simp_rw [VerticalIntegral, VIntegral, ← smul_add]
  congr
  rw [← integral_Iic_sub_Iic hf.restrict hf.restrict, add_sub_cancel,
    integral_Iic_eq_integral_Iio, integral_Iio_add_Ici hf.restrict hf.restrict]


lemma DiffVertRect_eq_UpperLowerUs {σ σ' T : ℝ}
    (f_int_σ : Integrable (fun (t : ℝ) ↦ f (σ + t * I)))
    (f_int_σ' : Integrable (fun (t : ℝ) ↦ f (σ' + t * I))) :
    VerticalIntegral f σ' - VerticalIntegral f σ -
      RectangleIntegral f (σ - I * T) (σ' + I * T) =
    UpperUIntegral f σ σ' T - LowerUIntegral f σ σ' T := by
  rw [verticalIntegral_split_three (-T) T f_int_σ, verticalIntegral_split_three (-T) T f_int_σ']
  simp only [RectangleIntegral, UpperUIntegral, LowerUIntegral]
  simp only [sub_re, mul_re, I_re, add_re, ofReal_re, I_im, ofReal_im, sub_im, mul_im, add_im]
  ring_nf
  abel



abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s


theorem existsDifferentiableOn_of_bddAbove [CompleteSpace E]
    {s : Set ℂ} {c : ℂ} (hc : s ∈ nhds c)
    (hd : HolomorphicOn f (s \ {c}))
    (hb : BddAbove (norm ∘ f '' (s \ {c}))) :
    ∃ (g : ℂ → E),
      HolomorphicOn g s ∧ Set.EqOn f g (s \ {c}) :=
  ⟨Function.update f c (limUnder (𝓝[{c}ᶜ] c) f),
    differentiableOn_update_limUnder_of_bddAbove hc hd hb,
    fun z hz ↦ if h : z = c then (hz.2 h).elim
      else by simp [h]⟩


theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : HolomorphicOn f U)
    (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)

theorem RectangleIntegral_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral f z w = RectangleIntegral g z w := by
  unfold RectangleIntegral VIntegral
  congrm ?_ - ?_ + I • ?_ - I • ?_
  all_goals refine integral_congr fun _ _ ↦ h ?_
  · exact Or.inl <| Or.inl <| Or.inl ⟨by simpa, by simp⟩
  · exact Or.inl <| Or.inr ⟨by simpa, by simp⟩
  · exact Or.inr ⟨by simp, by simpa⟩
  · exact Or.inl <| Or.inl <| Or.inr ⟨by simp, by simpa⟩

theorem RectangleIntegral'_congr (h : Set.EqOn f g (RectangleBorder z w)) :
    RectangleIntegral' f z w = RectangleIntegral' g z w := by
  rw [RectangleIntegral', RectangleIntegral_congr h]

theorem rectangleIntegral_symm (f : ℂ → E) (z w : ℂ) :
    RectangleIntegral f z w = RectangleIntegral f w z := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, intervalIntegral.integral_symm w.re,
    intervalIntegral.integral_symm w.im, sub_neg_eq_add, smul_neg, sub_neg_eq_add,
    ← sub_eq_add_neg, neg_add_eq_sub, sub_add_eq_add_sub]

theorem rectangleIntegral_symm_re (f : ℂ → E) (z w : ℂ) :
    RectangleIntegral f (w.re + z.im * I) (z.re + w.im * I) = -RectangleIntegral f z w := by
  simp only [RectangleIntegral, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    mul_one, sub_self, add_zero, add_im, mul_im, zero_add, neg_sub, ← sub_eq_zero, sub_zero]
  rw [HIntegral_symm (y := z.im), HIntegral_symm (y := w.im)]
  abel

def RectangleBorderIntegrable (f : ℂ → E) (z w : ℂ) : Prop :=
    IntervalIntegrable (fun x => f (x + z.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun x => f (x + w.im * I)) volume z.re w.re ∧
    IntervalIntegrable (fun y => f (w.re + y * I)) volume z.im w.im ∧
    IntervalIntegrable (fun y => f (z.re + y * I)) volume z.im w.im

theorem RectangleBorderIntegrable.add {f g : ℂ → E}
    (hf : RectangleBorderIntegrable f z w) (hg : RectangleBorderIntegrable g z w) :
    RectangleIntegral (f + g) z w = RectangleIntegral f z w + RectangleIntegral g z w := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  have h₁ := intervalIntegral.integral_add hf.1 hg.1
  have h₂ := intervalIntegral.integral_add hf.2.1 hg.2.1
  have h₃ := intervalIntegral.integral_add hf.2.2.1 hg.2.2.1
  have h₄ := intervalIntegral.integral_add hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  module

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorder_integrable (hf : ContinuousOn f (RectangleBorder z w)) :
    RectangleBorderIntegrable f z w :=
  ⟨(hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_im z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_right_re z w)).intervalIntegrable,
    (hf.comp (by fun_prop) (mapsTo_rectangleBorder_left_re z w)).intervalIntegrable⟩

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderIntegrable (hf : ContinuousOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w :=
  ContinuousOn.rectangleBorder_integrable (hf.mono (rectangleBorder_subset_rectangle z w))

omit [NormedSpace ℂ E] in
theorem ContinuousOn.rectangleBorderNoPIntegrable
    (hf : ContinuousOn f (Rectangle z w \ {p})) (pNotOnBorder : p ∉ RectangleBorder z w) :
    RectangleBorderIntegrable f z w := by
  refine ContinuousOn.rectangleBorder_integrable (hf.mono (Set.subset_diff.mpr ?_))
  exact ⟨rectangleBorder_subset_rectangle z w, disjoint_singleton_right.mpr pNotOnBorder⟩

theorem HolomorphicOn.rectangleBorderIntegrable'
    (hf : HolomorphicOn f (Rectangle z w \ {p})) (hp : Rectangle z w ∈ nhds p) :
    RectangleBorderIntegrable f z w :=
  hf.continuousOn.rectangleBorderNoPIntegrable (not_mem_rectangleBorder_of_rectangle_mem_nhds hp)

theorem HolomorphicOn.rectangleBorderIntegrable (hf : HolomorphicOn f (Rectangle z w)) :
    RectangleBorderIntegrable f z w := hf.continuousOn.rectangleBorderIntegrable








lemma RectangleIntegralHSplit {a x₀ x₁ y₀ y₁ : ℝ}
    (f_int_x₀_a_bot : IntervalIntegrable (fun x => f (↑x + ↑y₀ * I)) volume x₀ a)
    (f_int_a_x₁_bot : IntervalIntegrable (fun x => f (↑x + ↑y₀ * I)) volume a x₁)
    (f_int_x₀_a_top : IntervalIntegrable (fun x => f (↑x + ↑y₁ * I)) volume x₀ a)
    (f_int_a_x₁_top : IntervalIntegrable (fun x => f (↑x + ↑y₁ * I)) volume a x₁) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (a + y₁ * I) +
      RectangleIntegral f (a + y₀ * I) (x₁ + y₁ * I) := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  simp only [mul_one, mul_zero, add_zero, zero_add, sub_self,
    Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero]
  have h₁ := integral_add_adjacent_intervals f_int_x₀_a_bot f_int_a_x₁_bot
  have h₂ := integral_add_adjacent_intervals f_int_x₀_a_top f_int_a_x₁_top
  linear_combination (norm := abel) - h₁ + h₂

lemma RectangleIntegralHSplit' {a x₀ x₁ y₀ y₁ : ℝ}
    (ha : a ∈ [[x₀, x₁]])
    (hf : RectangleBorderIntegrable f (↑x₀ + ↑y₀ * I) (↑x₁ + ↑y₁ * I)) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (a + y₁ * I) +
      RectangleIntegral f (a + y₀ * I) (x₁ + y₁ * I) :=
  RectangleIntegralHSplit
    (IntervalIntegrable.mono (by simpa using hf.1) (uIcc_subset_uIcc left_mem_uIcc ha) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.1) (uIcc_subset_uIcc ha right_mem_uIcc) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.1) (uIcc_subset_uIcc left_mem_uIcc ha) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.1) (uIcc_subset_uIcc ha right_mem_uIcc) le_rfl)

lemma RectangleIntegralVSplit {b x₀ x₁ y₀ y₁ : ℝ}
    (f_int_y₀_b_left : IntervalIntegrable (fun y => f (x₀ + y * I)) volume y₀ b)
    (f_int_b_y₁_left : IntervalIntegrable (fun y => f (x₀ + y * I)) volume b y₁)
    (f_int_y₀_b_right : IntervalIntegrable (fun y => f (x₁ + y * I)) volume y₀ b)
    (f_int_b_y₁_right : IntervalIntegrable (fun y => f (x₁ + y * I)) volume b y₁) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (x₁ + b * I) +
      RectangleIntegral f (x₀ + b * I) (x₁ + y₁ * I) := by
  dsimp [RectangleIntegral, HIntegral, VIntegral]
  simp only [mul_one, mul_zero, add_zero, zero_add, sub_self,
    Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero]
  have h₁ := integral_add_adjacent_intervals f_int_y₀_b_left f_int_b_y₁_left
  have h₂ := integral_add_adjacent_intervals f_int_y₀_b_right f_int_b_y₁_right
  rw [← h₁, ← h₂]
  module

lemma RectangleIntegralVSplit' {b x₀ x₁ y₀ y₁ : ℝ}
    (hb : b ∈ [[y₀, y₁]])
    (hf : RectangleBorderIntegrable f (↑x₀ + ↑y₀ * I) (↑x₁ + ↑y₁ * I)) :
    RectangleIntegral f (x₀ + y₀ * I) (x₁ + y₁ * I) =
      RectangleIntegral f (x₀ + y₀ * I) (x₁ + b * I) +
      RectangleIntegral f (x₀ + b * I) (x₁ + y₁ * I) :=
  RectangleIntegralVSplit
    (IntervalIntegrable.mono (by simpa using hf.2.2.2) (uIcc_subset_uIcc left_mem_uIcc hb) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.2) (uIcc_subset_uIcc hb right_mem_uIcc) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.1) (uIcc_subset_uIcc left_mem_uIcc hb) le_rfl)
    (IntervalIntegrable.mono (by simpa using hf.2.2.1) (uIcc_subset_uIcc hb right_mem_uIcc) le_rfl)

lemma RectanglePullToNhdOfPole' [CompleteSpace E] {z₀ z₁ z₂ z₃ p : ℂ}
    (h_orientation : z₀.re ≤ z₃.re ∧ z₀.im ≤ z₃.im ∧
      z₁.re ≤ z₂.re ∧ z₁.im ≤ z₂.im)
    (hp : Rectangle z₁ z₂ ∈ 𝓝 p) (hz : Rectangle z₁ z₂ ⊆ Rectangle z₀ z₃)
    (fHolo : HolomorphicOn f (Rectangle z₀ z₃ \ {p})) :
    RectangleIntegral f z₀ z₃ = RectangleIntegral f z₁ z₂ := by
  obtain ⟨hz₀_re, hz₀_im, hz₁_re, hz₁_im⟩ := h_orientation
  have := rect_subset_iff.mp hz
  rw [Rectangle, uIcc_of_le hz₀_re, uIcc_of_le hz₀_im] at this
  obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := this
  obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ :=
    (uIoo_of_le hz₁_re) ▸ (uIoo_of_le hz₁_im) ▸ rectangle_mem_nhds_iff.mp hp
  obtain ⟨_, _, _, _⟩ := show
      p.re < z₂.re ∧ p.re < z₃.re ∧ p.im < z₂.im ∧ p.im < z₃.im from
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨_, _, _, _⟩ := show
      z₀.re < p.re ∧ z₁.re < p.re ∧ z₀.im < p.im ∧ z₁.im < p.im from
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have fCont := fHolo.continuousOn
  have hbot : RectangleBorderIntegrable f (↑z₀.re + ↑z₀.im * I)
      (↑z₃.re + ↑z₃.im * I) := ?_
  have htop : RectangleBorderIntegrable f (↑z₀.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₃.im * I) := ?_
  have hleft : RectangleBorderIntegrable f (↑z₀.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₂.im * I) := ?_
  have hright : RectangleBorderIntegrable f (↑z₁.re + ↑z₁.im * I)
      (↑z₃.re + ↑z₂.im * I) := ?_
  all_goals try {
    refine ContinuousOn.rectangleBorder_integrable
      (fCont.mono (rectangleBorder_subset_punctured_rect ?_ ?_))
    · simp_all
    · simpa using ⟨by linarith, by linarith, by linarith, by linarith⟩
  }
  have hbot' : z₁.im ∈ [[z₀.im, z₃.im]] := ?_
  have htop' : z₂.im ∈ [[z₁.im, z₃.im]] := ?_
  have hleft' : z₁.re ∈ [[z₀.re, z₃.re]] := ?_
  have hright' : z₂.re ∈ [[z₁.re, z₃.re]] := ?_
  all_goals try {
    rw [Set.uIcc_of_le]
    constructor
    all_goals assumption
  }
  have hbot'' : Rectangle (↑z₀.re + ↑z₀.im * I) (↑z₃.re + ↑z₁.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have htop'' : Rectangle (↑z₀.re + ↑z₂.im * I) (↑z₃.re + ↑z₃.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have hleft'' : Rectangle (↑z₀.re + ↑z₁.im * I) (↑z₁.re + ↑z₂.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  have hright'' : Rectangle (↑z₂.re + ↑z₁.im * I) (↑z₃.re + ↑z₂.im * I) ⊆
    Rectangle z₀ z₃ \ {p} := ?_
  all_goals try { apply rectangle_subset_punctured_rect <;> simp_all }
  have h₁ := RectangleIntegralVSplit' hbot' hbot
  have h₂ := fHolo.vanishesOnRectangle hbot''
  have h₃ := RectangleIntegralVSplit' htop' htop
  have h₄ := fHolo.vanishesOnRectangle htop''
  have h₅ := RectangleIntegralHSplit' hleft' hleft
  have h₆ := fHolo.vanishesOnRectangle hleft''
  have h₇ := RectangleIntegralHSplit' hright' hright
  have h₈ := fHolo.vanishesOnRectangle hright''
  simp only [re_add_im] at *
  linear_combination (norm := abel) h₁ + h₂ + h₃ + h₄ + h₅ + h₆ + h₇ + h₈







lemma RectanglePullToNhdOfPole [CompleteSpace E] {z w p : ℂ}
    (zRe_lt_wRe : z.re ≤ w.re) (zIm_lt_wIm : z.im ≤ w.im)
    (hp : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p})) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0,
      RectangleIntegral f z w = RectangleIntegral f (-c - I * c + p) (c + I * c + p) := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, SmallSquareInRectangle hp]
  intro c ⟨cpos, _⟩ hc
  simp_rw [mul_comm I]
  exact RectanglePullToNhdOfPole' (by simp_all [cpos.le])
    (square_mem_nhds p (ne_of_gt cpos)) hc fHolo

lemma RectanglePullToNhdOfPole'' [CompleteSpace E] {z w p : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p})) :
    ∀ᶠ (c : ℝ) in 𝓝[>]0,
      RectangleIntegral' f z w = RectangleIntegral' f (-c - I * c + p) (c + I * c + p) := by
  filter_upwards [RectanglePullToNhdOfPole zRe_le_wRe zIm_le_wIm pInRectInterior fHolo] with c h
  simp_rw [RectangleIntegral', h]

theorem ResidueTheoremAtOrigin_aux1c (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (y + I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem ResidueTheoremAtOrigin_aux1c' (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (y - I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem ResidueTheoremAtOrigin_aux2c (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (1 + y * I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem ResidueTheoremAtOrigin_aux2c' (a b : ℝ) :
    let f : ℝ → ℂ := fun y => (-1 + y * I)⁻¹
    IntervalIntegrable f volume a b :=
  (ContinuousOn.inv₀ (by fun_prop)
    (by simp [Complex.ext_iff])).intervalIntegrable

theorem RectangleIntegral.const_smul (f : ℂ → E) (z w c : ℂ) :
    RectangleIntegral (fun s => c • f s) z w = c • RectangleIntegral f z w := by
  simp [RectangleIntegral, HIntegral, VIntegral, smul_add, smul_sub, smul_smul, mul_comm]

theorem RectangleIntegral.const_mul' (f : ℂ → E) (z w c : ℂ) :
    RectangleIntegral' (fun s => c • f s) z w = c • RectangleIntegral' f z w := by
  simp [RectangleIntegral', RectangleIntegral.const_smul, smul_smul]
  ring_nf

theorem RectangleIntegral.translate (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral (fun s => f (s - p)) z w = RectangleIntegral f (z - p) (w - p) := by
  simp_rw [RectangleIntegral, HIntegral, VIntegral, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]

theorem RectangleIntegral.translate' (f : ℂ → E) (z w p : ℂ) :
    RectangleIntegral' (fun s => f (s - p)) z w = RectangleIntegral' f (z - p) (w - p) := by
  simp_rw [RectangleIntegral', RectangleIntegral.translate]

lemma Complex.inv_re_add_im : (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [Complex.inv_def, div_eq_mul_inv]
  congr <;> simp [conj_ofReal, normSq] <;> ring

lemma sq_add_sq_ne_zero (hy : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  linarith [sq_nonneg x, sq_pos_iff.mpr hy]

lemma continuous_self_div_sq_add_sq (hy : y ≠ 0) :
    Continuous fun x => x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add continuous_const) (fun _ => sq_add_sq_ne_zero hy)

lemma integral_self_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
    Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := Real.log (x ^ 2 + y ^ 2) / 2
  have e1 {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have e2 {x} : HasDerivAt f (x / (x ^ 2 + y ^ 2)) x := by
    convert (e1.log (sq_add_sq_ne_zero hy)).div_const 2 using 1
    field_simp
  have e3 : deriv f = fun x => x / (x ^ 2 + y ^ 2) := funext (fun _ => e2.deriv)
  have e4 : Continuous (deriv f) := by simpa only [e3] using continuous_self_div_sq_add_sq hy
  simp_rw [← e2.deriv]
  exact integral_deriv_eq_sub (fun _ _ => e2.differentiableAt) (e4.intervalIntegrable _ _)

lemma integral_const_div_sq_add_sq (hy : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = Real.arctan (x₂ / y) - Real.arctan (x₁ / y) := by
  nth_rewrite 1 [← div_mul_cancel₀ x₁ hy, ← div_mul_cancel₀ x₂ hy]
  simp_rw [← mul_integral_comp_mul_right, ← intervalIntegral.integral_const_mul,
    ← integral_one_div_one_add_sq]
  exact integral_congr fun x _ => by
    field_simp
    ring

set_option maxHeartbeats 1800000 in
lemma integral_const_div_self_add_im (hy : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
    A * (Real.log (x₂ ^ 2 + y ^ 2) / 2 - Real.log (x₁ ^ 2 + y ^ 2) / 2) -
    A * I * (Real.arctan (x₂ / y) - Real.arctan (x₁ / y)) := by
  have e1 {x : ℝ} : A / (x + y * I) = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    ring_nf
    simp_rw [inv_re_add_im]
    ring
  have e2 : IntervalIntegrable (fun x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact continuous_const.mul (continuous_ofReal.comp (continuous_self_div_sq_add_sq hy))
  have e3 : IntervalIntegrable (fun x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    have hden : Continuous (fun x : ℝ ↦ (x : ℂ) ^ 2 + (y : ℂ) ^ 2) :=
      (continuous_ofReal.pow 2).add continuous_const
    have hnum : Continuous (fun _ : ℝ ↦ A * I * (y : ℂ)) := continuous_const
    have hne (x : ℝ) : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (sq_add_sq_ne_zero hy : x ^ 2 + y ^ 2 ≠ 0)
    exact hnum.div hden hne
  simp_rw [integral_congr (fun _ _ => e1), integral_sub e2 e3, mul_div_assoc]
  norm_cast
  simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_self_div_sq_add_sq hy, integral_const_div_sq_add_sq hy]

lemma integral_const_div_re_add_self (hx : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
    A / I * (Real.log (y₂ ^ 2 + (-x) ^ 2) / 2 - Real.log (y₁ ^ 2 + (-x) ^ 2) / 2) -
    A / I * I * (Real.arctan (y₂ / -x) - Real.arctan (y₁ / -x)) := by
  have l1 {y : ℝ} : A / (x + y * I) = A / I / (y + ↑(-x) * I) := by
    have e1 : x + y * I ≠ 0 := by
      contrapose! hx
      simpa using congr_arg re hx
    have e2 : y + I * ↑(-x) ≠ 0 := by
      contrapose! hx
      simpa using congr_arg im hx
    field_simp [*]
    push_cast
    ring_nf
    simp
  have l2 : -x ≠ 0 := by rwa [neg_ne_zero]
  simp_rw [l1, integral_const_div_self_add_im l2]

lemma ResidueTheoremAtOrigin' {z w c : ℂ}
    (h1 : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (h4 : 0 < w.im) :
    RectangleIntegral (fun s => c / s) z w = 2 * I * π * c := by
  simp only [RectangleIntegral, HIntegral, VIntegral, smul_eq_mul]
  rw [integral_const_div_re_add_self h1.ne, integral_const_div_re_add_self h3.ne.symm]
  rw [integral_const_div_self_add_im h2.ne, integral_const_div_self_add_im h4.ne.symm]
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := arctan_inv_of_neg <| mul_neg_of_neg_of_pos h1 <| inv_pos.mpr h4
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := arctan_inv_of_pos <| mul_pos_of_neg_of_neg h1 <| inv_lt_zero.mpr h2
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr h4
  ring_nf
  simp only [one_div, inv_I, mul_neg, neg_mul, I_sq, neg_neg, arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring_nf
  simp only [I_sq, ofReal_sub, ofReal_mul, ofReal_ofNat, ofReal_div, ofReal_neg, ofReal_one]
  ring_nf

theorem ResidueTheoremInRectangle
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) :
    RectangleIntegral' (fun s => c / (s - p)) z w = c := by
  simp only [rectangle_mem_nhds_iff, uIoo_of_le zRe_le_wRe, uIoo_of_le zIm_le_wIm,
    mem_reProdIm, mem_Ioo] at pInRectInterior
  rw [RectangleIntegral.translate', RectangleIntegral']
  have : 1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c := by
    field_simp
  rwa [ResidueTheoremAtOrigin']
  all_goals simp [*]


lemma ResidueTheoremAtOrigin :
    RectangleIntegral' (fun s ↦ 1 / s) (-1 - I) (1 + I) = 1 := by
  rw [RectangleIntegral', ResidueTheoremAtOrigin']
  all_goals simp [field]


set_option maxHeartbeats 1800000 in
lemma ResidueTheoremOnRectangleWithSimplePole {f g : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (gHolo : HolomorphicOn g (Rectangle z w))
    (principalPart : Set.EqOn (f - fun s ↦ A / (s - p)) g (Rectangle z w \ {p})) :
    RectangleIntegral' f z w = A := by
  have principalPart' : Set.EqOn f (g + (fun s ↦ A / (s - p))) (Rectangle z w \ {p}) :=
    fun s hs => by rw [Pi.add_apply, ← principalPart hs, Pi.sub_apply, sub_add_cancel]
  have : Set.EqOn f (g + (fun s ↦ A / (s - p))) (RectangleBorder z w) :=
    principalPart'.mono <| Set.subset_diff.mpr
      ⟨rectangleBorder_subset_rectangle z w,
        disjoint_singleton_right.mpr
          (not_mem_rectangleBorder_of_rectangle_mem_nhds pInRectInterior)⟩
  rw [RectangleIntegral'_congr this]
  have t1 : RectangleBorderIntegrable g z w :=
    gHolo.rectangleBorderIntegrable
  have t2 : HolomorphicOn (fun s ↦ A / (s - p)) (Rectangle z w \ {p}) := by
    apply DifferentiableOn.mono (t := {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact fun x hx => by
          rw [sub_ne_zero]
          exact hx
    · rintro s ⟨_, hs⟩
      exact hs
  have t3 : RectangleBorderIntegrable (fun s ↦ A / (s - p)) z w :=
    HolomorphicOn.rectangleBorderIntegrable' t2 pInRectInterior
  rw [RectangleIntegral', RectangleBorderIntegrable.add t1 t3, smul_add]
  rw [gHolo.vanishesOnRectangle (by rfl), smul_zero, zero_add]
  exact ResidueTheoremInRectangle zRe_le_wRe zIm_le_wIm pInRectInterior

lemma IsBigO_to_BddAbove {f : ℂ → ℂ} {p : ℂ}
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p, BddAbove (norm ∘ f '' (U \ {p})) := by
  simp only [isBigO_iff, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary, mul_one] at f_near_p
  obtain ⟨c, hc⟩ := f_near_p
  dsimp [Filter.Eventually, nhdsWithin] at hc
  rw [mem_inf_principal'] at hc
  obtain ⟨U, hU, ⟨U_is_open, p_in_U⟩⟩ := mem_nhds_iff.mp hc
  use U
  constructor
  · exact IsOpen.mem_nhds U_is_open p_in_U
  · refine bddAbove_def.mpr ?_
    use c
    intro y hy
    simp only [Function.comp_apply, mem_image, mem_diff, mem_singleton_iff] at hy
    obtain ⟨x, ⟨x_in_U, x_not_p⟩, fxy⟩ := hy
    rw [← fxy]
    simpa [x_not_p] using hU x_in_U

theorem BddAbove_on_rectangle_of_bdd_near {z w p : ℂ} {f : ℂ → ℂ}
    (f_cont : ContinuousOn f (Rectangle z w \ {p}))
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    BddAbove (norm ∘ f '' (Rectangle z w \ {p})) := by
  obtain ⟨V, V_in_nhds, V_prop⟩ := IsBigO_to_BddAbove f_near_p
  rw [mem_nhds_iff] at V_in_nhds
  obtain ⟨W, W_subset, W_open, p_in_W⟩ := V_in_nhds
  set U := Rectangle z w
  have : U \ {p} = (U \ W) ∪ ((U ∩ W) \ {p}) := by
    ext x
    simp only [mem_diff, mem_singleton_iff, mem_union, mem_inter_iff]
    constructor
    · intro ⟨xu, x_not_p⟩
      tauto
    · intro h
      rcases h with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
      · refine ⟨h1, ?_⟩
        intro h
        rw [← h] at p_in_W
        exact h2 p_in_W
      · tauto
  rw [this, image_union]
  apply BddAbove.union
  · apply IsCompact.bddAbove_image
    · apply IsCompact.diff _ W_open
      exact IsCompact.reProdIm isCompact_uIcc isCompact_uIcc
    · apply f_cont.norm.mono
      apply diff_subset_diff_right
      simpa
  · exact V_prop.mono
      (image_mono <| diff_subset_diff_left <| subset_trans inter_subset_right W_subset)

set_option maxHeartbeats 1800000 in
theorem ResidueTheoremOnRectangleWithSimplePole' {f : ℂ → ℂ} {z w p A : ℂ}
    (zRe_le_wRe : z.re ≤ w.re) (zIm_le_wIm : z.im ≤ w.im)
    (pInRectInterior : Rectangle z w ∈ 𝓝 p) (fHolo : HolomorphicOn f (Rectangle z w \ {p}))
    (near_p : (f - (fun s ↦ A / (s - p))) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    RectangleIntegral' f z w = A := by
  set g := f - (fun s ↦ A / (s - p))
  have gHolo : HolomorphicOn g (Rectangle z w \ {p}) := by
    apply DifferentiableOn.sub fHolo
    intro s hs
    have : s - p ≠ 0 := sub_ne_zero.mpr hs.2
    exact  DifferentiableWithinAt.div (by fun_prop) (by fun_prop) this
  have := BddAbove_on_rectangle_of_bdd_near gHolo.continuousOn near_p
  obtain ⟨h, ⟨hHolo, hEq⟩⟩ := existsDifferentiableOn_of_bddAbove pInRectInterior gHolo this
  exact ResidueTheoremOnRectangleWithSimplePole zRe_le_wRe zIm_le_wIm pInRectInterior hHolo hEq

end

-- Adapted from Erdos/Problem520/External/PNT/SmoothExistence.lean.
section

open MeasureTheory Set Real
open scoped ContDiff

lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]




lemma SmoothExistence :
    ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
    ν.support ⊆ Icc (1 / 2) 2 ∧ ∫ x in Ici 0, ν x / x = 1 := by
  suffices h : ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
      ν.support ⊆ Set.Icc (1 / 2) 2 ∧ 0 < ∫ x in Set.Ici 0, ν x / x by
    obtain ⟨ν, hν, hνnonneg, hνsupp, hνpos⟩ := h
    let c := (∫ x in Ici 0, ν x / x)
    use fun y ↦ ν y / c
    refine ⟨hν.div_const c, fun y ↦ div_nonneg (hνnonneg y) (le_of_lt hνpos), ?_, ?_⟩
    · rw [Function.support_div, Function.support_const (ne_of_lt hνpos).symm, inter_univ]
      convert hνsupp
    · simp only [div_right_comm _ c _, integral_div c, div_self <| ne_of_gt hνpos, c]
  have := smooth_urysohn_support_Ioo (a := 1 / 2) (b := 1) (c := 3 / 2) (d := 2)
    (by linarith) (by linarith)
  obtain ⟨ν, hνContDiff, _, hν0, hν1, hνSupport⟩ := this
  use ν, hνContDiff
  unfold indicator at hν0 hν1
  simp only [mem_Icc, Pi.one_apply, Pi.le_def, mem_Ioo] at hν0 hν1
  simp only [hνSupport, subset_def, mem_Ioo, mem_Icc, and_imp]
  split_ands
  · exact fun x ↦ le_trans (by simp [apply_ite]) (hν0 x)
  · exact fun y hy hy' ↦ ⟨by linarith, by linarith⟩
  · rw [integral_pos_iff_support_of_nonneg]
    · simp only [Function.support_div, measurableSet_Ici, Measure.restrict_apply',
        hνSupport, Function.support_id']
      have : (Ioo (1 / 2 : ℝ) 2 ∩ {0}ᶜ ∩ Ici 0) = Ioo (1 / 2) 2 := by
        ext x
        simp only [one_div, mem_inter_iff, mem_Ioo, mem_compl_iff, mem_singleton_iff, mem_Ici]
        bound
      simp only [this, volume_Ioo, ENNReal.ofReal_pos, sub_pos, gt_iff_lt]
      linarith
    · simp_rw [Pi.le_def, Pi.zero_apply]
      intro y
      by_cases h : y ∈ Function.support ν
      · apply div_nonneg <| le_trans (by simp [apply_ite]) (hν0 y)
        rw [hνSupport, mem_Ioo] at h
        linarith [h.left]
      · simp only [Function.mem_support, ne_eq, not_not] at h
        simp [h]
    · have : (fun x ↦ ν x / x).support ⊆ Icc (1 / 2) 2 := by
        rw [Function.support_div, hνSupport]
        exact (inter_subset_left).trans Ioo_subset_Icc_self
      apply (integrableOn_iff_integrable_of_support_subset this).mp
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply hνContDiff.continuous.continuousOn.div continuousOn_id ?_
      simp only [mem_Icc, ne_eq, and_imp, id_eq]
      intros; linarith

end

-- Adapted from Erdos/Problem520/AdaptiveHoeffding.lean.
section

open Finset
open scoped BigOperators

namespace Erdos.Problem520

def coinSign (b : Bool) : ℝ := if b then 1 else -1

inductive AdaptiveRademacherTree : ℕ → Type
  | nil : AdaptiveRademacherTree 0
  | node {n : ℕ} (c : ℝ) (next : Bool → AdaptiveRademacherTree n) :
      AdaptiveRademacherTree (n + 1)

def adaptiveSum : {n : ℕ} → AdaptiveRademacherTree n → (Fin n → Bool) → ℝ
  | 0, .nil, _ => 0
  | _ + 1, .node c next, omega =>
      c * coinSign (omega 0) + adaptiveSum (next (omega 0)) (Fin.tail omega)

def adaptiveSquareSum : {n : ℕ} → AdaptiveRademacherTree n → (Fin n → Bool) → ℝ
  | 0, .nil, _ => 0
  | _ + 1, .node c next, omega =>
      c ^ 2 + adaptiveSquareSum (next (omega 0)) (Fin.tail omega)



abbrev PredictableCoefficients (n : ℕ) :=
  (k : Fin n) → (Fin k → Bool) → ℝ



def treeOfPredictable : (n : ℕ) →
    PredictableCoefficients n → AdaptiveRademacherTree n
  | 0, _ => .nil
  | n + 1, coeff => .node (coeff 0 Fin.elim0) (fun b =>
      treeOfPredictable n (fun k past => coeff k.succ (Fin.cons b past)))

def finPast {n : ℕ} (omega : Fin n → Bool) (k : Fin n) : Fin k → Bool :=
  fun i => omega ⟨i, i.isLt.trans k.isLt⟩

lemma finPast_zero {n : ℕ} (omega : Fin (n + 1) → Bool) :
    finPast omega 0 = Fin.elim0 := by
  funext i
  exact Fin.elim0 i

lemma finPast_succ {n : ℕ} (omega : Fin (n + 1) → Bool) (k : Fin n) :
    Fin.cons (omega 0) (finPast (Fin.tail omega) k) =
      finPast omega k.succ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

noncomputable def predictableSum {n : ℕ} (coeff : PredictableCoefficients n)
    (omega : Fin n → Bool) : ℝ :=
  ∑ k, coeff k (finPast omega k) * coinSign (omega k)

noncomputable def predictableSquareSum {n : ℕ}
    (coeff : PredictableCoefficients n) (omega : Fin n → Bool) : ℝ :=
  ∑ k, (coeff k (finPast omega k)) ^ 2

theorem adaptiveSum_treeOfPredictable {n : ℕ}
    (coeff : PredictableCoefficients n) (omega : Fin n → Bool) :
    adaptiveSum (treeOfPredictable n coeff) omega =
      predictableSum coeff omega := by
  induction n with
  | zero => simp [treeOfPredictable, adaptiveSum, predictableSum]
  | succ n ih =>
      rw [predictableSum, Fin.sum_univ_succ]
      simp only [treeOfPredictable, adaptiveSum]
      rw [ih]
      congr 1
      · rw [finPast_zero]
      · unfold predictableSum
        apply Finset.sum_congr rfl
        intro k hk
        change coeff k.succ (Fin.cons (omega 0) (finPast (Fin.tail omega) k)) *
          coinSign (omega k.succ) = _
        rw [finPast_succ]

theorem adaptiveSquareSum_treeOfPredictable {n : ℕ}
    (coeff : PredictableCoefficients n) (omega : Fin n → Bool) :
    adaptiveSquareSum (treeOfPredictable n coeff) omega =
      predictableSquareSum coeff omega := by
  induction n with
  | zero => simp [treeOfPredictable, adaptiveSquareSum, predictableSquareSum]
  | succ n ih =>
      rw [predictableSquareSum, Fin.sum_univ_succ]
      simp only [treeOfPredictable, adaptiveSquareSum]
      rw [ih]
      congr 1
      · rw [finPast_zero]
      · unfold predictableSquareSum
        apply Finset.sum_congr rfl
        intro k hk
        change coeff k.succ (Fin.cons (omega 0) (finPast (Fin.tail omega) k)) ^ 2 = _
        rw [finPast_succ]

lemma fintypeAverage_const_mul {ι : Type*} [Fintype ι]
    (c : ℝ) (g : ι → ℝ) :
    fintypeAverage (fun i => c * g i) = c * fintypeAverage g := by
  unfold fintypeAverage
  change (∑ i, c * g i) / (Fintype.card ι : ℝ) =
    c * ((∑ i, g i) / (Fintype.card ι : ℝ))
  rw [← Finset.mul_sum]
  ring

lemma fintypeAverage_add {ι : Type*} [Fintype ι]
    (f g : ι → ℝ) :
    fintypeAverage (fun i => f i + g i) =
      fintypeAverage f + fintypeAverage g := by
  unfold fintypeAverage
  rw [Finset.sum_add_distrib]
  ring

lemma fintypeAverage_const_mul_div {ι : Type*} [Fintype ι]
    (c d : ℝ) (g : ι → ℝ) :
    fintypeAverage (fun i => c * g i / d) = c / d * fintypeAverage g := by
  unfold fintypeAverage
  change (∑ i, c * g i / d) / (Fintype.card ι : ℝ) =
    c / d * ((∑ i, g i) / (Fintype.card ι : ℝ))
  rw [← Finset.sum_div, ← Finset.mul_sum]
  ring

theorem adaptive_mgf_le_one {n : ℕ} (A : AdaptiveRademacherTree n) (t : ℝ) :
    fintypeAverage (fun omega : Fin n → Bool =>
      Real.exp (t * adaptiveSum A omega -
        t ^ 2 / 2 * adaptiveSquareSum A omega)) ≤ 1 := by
  induction A with
  | nil => simp [fintypeAverage, adaptiveSum, adaptiveSquareSum]
  | @node n c next ih =>
      rw [fintypeAverage_fin_succ]
      have hfalse (omega : Fin n → Bool) :
          Real.exp (t * adaptiveSum (.node c next) (Fin.cons false omega) -
              t ^ 2 / 2 * adaptiveSquareSum (.node c next) (Fin.cons false omega)) =
            Real.exp (-t * c - t ^ 2 * c ^ 2 / 2) *
              Real.exp (t * adaptiveSum (next false) omega -
                t ^ 2 / 2 * adaptiveSquareSum (next false) omega) := by
        rw [← Real.exp_add]
        congr 1
        simp [adaptiveSum, adaptiveSquareSum, coinSign]
        ring
      have htrue (omega : Fin n → Bool) :
          Real.exp (t * adaptiveSum (.node c next) (Fin.cons true omega) -
              t ^ 2 / 2 * adaptiveSquareSum (.node c next) (Fin.cons true omega)) =
            Real.exp (t * c - t ^ 2 * c ^ 2 / 2) *
              Real.exp (t * adaptiveSum (next true) omega -
                t ^ 2 / 2 * adaptiveSquareSum (next true) omega) := by
        rw [← Real.exp_add]
        congr 1
        simp [adaptiveSum, adaptiveSquareSum, coinSign]
        ring
      simp_rw [hfalse, htrue, add_div]
      rw [fintypeAverage_add]
      rw [fintypeAverage_const_mul_div,
        fintypeAverage_const_mul_div]
      have ihfalse := ih false
      have ihtrue := ih true
      calc
        Real.exp (-t * c - t ^ 2 * c ^ 2 / 2) / 2 *
              fintypeAverage (fun omega : Fin n → Bool =>
                Real.exp (t * adaptiveSum (next false) omega -
                  t ^ 2 / 2 * adaptiveSquareSum (next false) omega)) +
            Real.exp (t * c - t ^ 2 * c ^ 2 / 2) / 2 *
              fintypeAverage (fun omega : Fin n → Bool =>
                Real.exp (t * adaptiveSum (next true) omega -
                  t ^ 2 / 2 * adaptiveSquareSum (next true) omega))
            ≤ Real.exp (-t * c - t ^ 2 * c ^ 2 / 2) / 2 +
                Real.exp (t * c - t ^ 2 * c ^ 2 / 2) / 2 := by
              apply add_le_add
              · have hc : 0 ≤ Real.exp (-t * c - t ^ 2 * c ^ 2 / 2) / 2 :=
                  div_nonneg (Real.exp_pos _).le (by norm_num)
                simpa using mul_le_mul_of_nonneg_left ihfalse hc
              · have hc : 0 ≤ Real.exp (t * c - t ^ 2 * c ^ 2 / 2) / 2 :=
                  div_nonneg (Real.exp_pos _).le (by norm_num)
                simpa using mul_le_mul_of_nonneg_left ihtrue hc
        _ = Real.exp (-(t ^ 2 * c ^ 2 / 2)) * Real.cosh (t * c) := by
              rw [Real.cosh_eq]
              rw [show -t * c - t ^ 2 * c ^ 2 / 2 =
                  -(t ^ 2 * c ^ 2 / 2) + -(t * c) by ring,
                show t * c - t ^ 2 * c ^ 2 / 2 =
                  -(t ^ 2 * c ^ 2 / 2) + t * c by ring,
                Real.exp_add, Real.exp_add]
              ring
        _ ≤ Real.exp (-(t ^ 2 * c ^ 2 / 2)) *
              Real.exp ((t * c) ^ 2 / 2) := by
              gcongr
              exact Real.cosh_le_exp_half_sq _
        _ = 1 := by
              rw [← Real.exp_add]
              convert Real.exp_zero using 1
              ring

theorem adaptive_oneSidedTail_average_le {n : ℕ}
    (A : AdaptiveRademacherTree n) {u T sigma : ℝ}
    (hu : 0 ≤ u) (hT : 0 < T) (hsigma : sigma ^ 2 = 1) :
    fintypeAverage (fun omega : Fin n → Bool =>
      if u ≤ sigma * adaptiveSum A omega ∧
          adaptiveSquareSum A omega ≤ T then (1 : ℝ) else 0) ≤
      Real.exp (-u ^ 2 / (2 * T)) := by
  let t : ℝ := (u / T) * sigma
  let c : ℝ := Real.exp (-u ^ 2 / (2 * T))
  let Z : (Fin n → Bool) → ℝ := fun omega =>
    Real.exp (t * adaptiveSum A omega -
      t ^ 2 / 2 * adaptiveSquareSum A omega)
  have htbase : 0 ≤ u / T := div_nonneg hu hT.le
  have ht_sq : t ^ 2 = (u / T) ^ 2 := by
    dsimp [t]
    rw [mul_pow, hsigma, mul_one]
  have hpoint (omega : Fin n → Bool) :
      (if u ≤ sigma * adaptiveSum A omega ∧
          adaptiveSquareSum A omega ≤ T then (1 : ℝ) else 0) ≤
        c * Z omega := by
    split_ifs with hgood
    · rcases hgood with ⟨hsum, hsq⟩
      have hsum' : (u / T) * u ≤ t * adaptiveSum A omega := by
        dsimp [t]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hsum htbase
      have hqcoef : 0 ≤ t ^ 2 / 2 := by positivity
      have hq : -(t ^ 2 / 2) * T ≤
          -(t ^ 2 / 2) * adaptiveSquareSum A omega := by
        exact mul_le_mul_of_nonpos_left hsq (neg_nonpos.mpr hqcoef)
      have hexponent :
          0 ≤ -u ^ 2 / (2 * T) +
            (t * adaptiveSum A omega -
              t ^ 2 / 2 * adaptiveSquareSum A omega) := by
        calc
          0 = -u ^ 2 / (2 * T) + (u / T) * u -
              ((u / T) ^ 2 / 2) * T := by
                field_simp
                ring
          _ ≤ -u ^ 2 / (2 * T) + t * adaptiveSum A omega -
              (t ^ 2 / 2) * T := by
                rw [ht_sq]
                linarith
          _ ≤ -u ^ 2 / (2 * T) + t * adaptiveSum A omega -
              (t ^ 2 / 2) * adaptiveSquareSum A omega := by
                linarith
          _ = -u ^ 2 / (2 * T) +
              (t * adaptiveSum A omega -
                t ^ 2 / 2 * adaptiveSquareSum A omega) := by ring
      change 1 ≤ Real.exp (-u ^ 2 / (2 * T)) *
        Real.exp (t * adaptiveSum A omega -
          t ^ 2 / 2 * adaptiveSquareSum A omega)
      rw [← Real.exp_add, ← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      simpa [sub_eq_add_neg, add_assoc] using hexponent
    · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  calc
    fintypeAverage (fun omega : Fin n → Bool =>
        if u ≤ sigma * adaptiveSum A omega ∧
            adaptiveSquareSum A omega ≤ T then (1 : ℝ) else 0)
        ≤ fintypeAverage (fun omega => c * Z omega) :=
          fintypeAverage_mono hpoint
    _ = c * fintypeAverage Z := fintypeAverage_const_mul c Z
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left
      (by simpa [Z] using adaptive_mgf_le_one A t) (Real.exp_pos _).le
    _ = Real.exp (-u ^ 2 / (2 * T)) := by simp [c]

theorem adaptive_absTail_average_le {n : ℕ}
    (A : AdaptiveRademacherTree n) {u T : ℝ}
    (hu : 0 ≤ u) (hT : 0 < T) :
    fintypeAverage (fun omega : Fin n → Bool =>
      if u ≤ |adaptiveSum A omega| ∧
          adaptiveSquareSum A omega ≤ T then (1 : ℝ) else 0) ≤
      2 * Real.exp (-u ^ 2 / (2 * T)) := by
  let upper : (Fin n → Bool) → ℝ := fun omega =>
    if u ≤ adaptiveSum A omega ∧ adaptiveSquareSum A omega ≤ T then 1 else 0
  let lower : (Fin n → Bool) → ℝ := fun omega =>
    if u ≤ -adaptiveSum A omega ∧ adaptiveSquareSum A omega ≤ T then 1 else 0
  have hpoint (omega : Fin n → Bool) :
      (if u ≤ |adaptiveSum A omega| ∧ adaptiveSquareSum A omega ≤ T
          then (1 : ℝ) else 0) ≤ upper omega + lower omega := by
    dsimp [upper, lower]
    by_cases habs : u ≤ |adaptiveSum A omega|
    · by_cases hsq : adaptiveSquareSum A omega ≤ T
      · simp only [habs, hsq, and_self, if_true]
        rw [le_abs] at habs
        rcases habs with hpos | hneg
        · by_cases hlower : u ≤ -adaptiveSum A omega
          <;> simp [hpos, hlower]
        · by_cases hupper : u ≤ adaptiveSum A omega
          <;> simp [hupper, hneg]
      · simp [hsq]
    · simp only [habs, false_and, if_false]
      split_ifs <;> norm_num
  calc
    fintypeAverage (fun omega : Fin n → Bool =>
        if u ≤ |adaptiveSum A omega| ∧
            adaptiveSquareSum A omega ≤ T then (1 : ℝ) else 0)
        ≤ fintypeAverage (fun omega => upper omega + lower omega) :=
          fintypeAverage_mono hpoint
    _ = fintypeAverage upper + fintypeAverage lower :=
      fintypeAverage_add upper lower
    _ ≤ Real.exp (-u ^ 2 / (2 * T)) +
        Real.exp (-u ^ 2 / (2 * T)) := by
      apply add_le_add
      · simpa [upper] using
          (adaptive_oneSidedTail_average_le A hu hT
            (sigma := (1 : ℝ)) (by norm_num))
      · simpa [lower] using
          (adaptive_oneSidedTail_average_le A hu hT
            (sigma := (-1 : ℝ)) (by norm_num))
    _ = 2 * Real.exp (-u ^ 2 / (2 * T)) := by ring



theorem predictable_absTail_average_le {n : ℕ}
    (coeff : PredictableCoefficients n) {u T : ℝ}
    (hu : 0 ≤ u) (hT : 0 < T) :
    fintypeAverage (fun omega : Fin n → Bool =>
      if u ≤ |predictableSum coeff omega| ∧
          predictableSquareSum coeff omega ≤ T then (1 : ℝ) else 0) ≤
      2 * Real.exp (-u ^ 2 / (2 * T)) := by
  simpa only [adaptiveSum_treeOfPredictable,
    adaptiveSquareSum_treeOfPredictable] using
      adaptive_absTail_average_le (treeOfPredictable n coeff) hu hT

end Erdos.Problem520

end

-- Adapted from Erdos/Problem520/FreshExpansion.lean.
section

open Finset
open scoped BigOperators

namespace Erdos
namespace Problem520


def freshPrimes (a b : ℕ) : Finset ℕ :=
  (b + 1).primesBelow.filter fun p => a < p

theorem mem_freshPrimes {a b p : ℕ} :
    p ∈ freshPrimes a b ↔ p.Prime ∧ a < p ∧ p ≤ b := by
  simp [freshPrimes, Nat.mem_primesBelow,
    and_comm, and_left_comm, and_assoc]

theorem primesBelow_succ_eq_union_freshPrimes {a b : ℕ} (hab : a ≤ b) :
    (b + 1).primesBelow = (a + 1).primesBelow ∪ freshPrimes a b := by
  ext p
  simp only [Nat.mem_primesBelow, mem_freshPrimes, Finset.mem_union]
  constructor
  · rintro ⟨hpb, hp⟩
    by_cases hpa : p < a + 1
    · exact Or.inl ⟨hpa, hp⟩
    · exact Or.inr ⟨hp, by omega, by omega⟩
  · rintro (⟨hpa, hp⟩ | ⟨hp, _hap, hpb⟩)
    · exact ⟨lt_of_lt_of_le hpa (Nat.add_le_add_right hab 1), hp⟩
    · exact ⟨by omega, hp⟩

theorem primesBelow_succ_disjoint_freshPrimes (a b : ℕ) :
    Disjoint (a + 1).primesBelow (freshPrimes a b) := by
  rw [Finset.disjoint_left]
  intro p hpold hpfresh
  have hold := (Nat.mem_primesBelow.mp hpold).1
  have hfresh := (mem_freshPrimes.mp hpfresh).2.1
  omega

theorem freshPrimes_pred_self {p : ℕ} (hp : 0 < p) :
    freshPrimes (p - 1) p = if p.Prime then {p} else ∅ := by
  classical
  split_ifs with hprime
  · ext q
    simp only [mem_freshPrimes, Finset.mem_singleton]
    constructor
    · rintro ⟨_hqprime, hlow, hhigh⟩
      omega
    · rintro rfl
      exact ⟨hprime, by omega, le_rfl⟩
  · ext q
    simp only [mem_freshPrimes, Finset.notMem_empty, iff_false]
    rintro ⟨hqprime, hlow, hhigh⟩
    have : q = p := by omega
    exact hprime (this ▸ hqprime)


def freshProduct (S : Finset ℕ) : ℕ :=
  ∏ p ∈ S, p

@[simp] theorem freshProduct_empty : freshProduct ∅ = 1 := by
  simp [freshProduct]

@[simp] theorem freshProduct_singleton (p : ℕ) : freshProduct {p} = p := by
  simp [freshProduct]

theorem freshProduct_squarefree {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (freshProduct S) := by
  unfold freshProduct
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hS p hp) (hS q hq)).2 hpq)
  · intro p hp
    exact (hS p hp).squarefree

theorem freshProduct_primeFactors {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    (freshProduct S).primeFactors = S := by
  exact Nat.primeFactors_prod hS


def freshCharacter (omega : Omega) (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, ε omega p

@[simp] theorem freshCharacter_empty (omega : Omega) :
    freshCharacter omega ∅ = 1 := by simp [freshCharacter]

@[simp] theorem freshCharacter_singleton (omega : Omega) (p : ℕ) :
    freshCharacter omega {p} = ε omega p := by simp [freshCharacter]

@[simp] theorem f_freshProduct (omega : Omega) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    f omega (freshProduct S) = freshCharacter omega S := by
  rw [f_eq_prod_primeFactors_of_squarefree omega (freshProduct_squarefree hS),
    freshProduct_primeFactors hS]
  rfl


noncomputable def Ψ (omega : Omega) (z y : ℕ) : ℝ :=
  ∑ n ∈ Nat.smoothNumbersUpTo z (y + 1), f omega n


noncomputable def Ψ' (omega : Omega) (z p : ℕ) : ℝ :=
  ∑ n ∈ Nat.smoothNumbersUpTo z p, f omega n




def squarefreeSmoothSets (z y : ℕ) : Finset (Finset ℕ) :=
  ((y + 1).primesBelow.powerset).filter fun S => freshProduct S ≤ z

theorem mem_squarefreeSmoothSets {z y : ℕ} {S : Finset ℕ} :
    S ∈ squarefreeSmoothSets z y ↔
      S ⊆ (y + 1).primesBelow ∧ freshProduct S ≤ z := by
  simp [squarefreeSmoothSets]



def freshOldPairs (z a b : ℕ) : Finset (Σ _ : Finset ℕ, Finset ℕ) :=
  (freshPrimes a b).powerset.sigma fun S =>
    squarefreeSmoothSets (z / freshProduct S) a

theorem mem_freshOldPairs {z a b : ℕ} {x : Σ _ : Finset ℕ, Finset ℕ} :
    x ∈ freshOldPairs z a b ↔
      x.1 ⊆ freshPrimes a b ∧
      x.2 ⊆ (a + 1).primesBelow ∧
      freshProduct x.2 ≤ z / freshProduct x.1 := by
  simp [freshOldPairs, Finset.mem_sigma, mem_squarefreeSmoothSets]

theorem freshProduct_pos_of_primes {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    0 < freshProduct S := by
  exact Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun p hp =>
    (hS p hp).ne_zero



theorem sum_freshOldPairs_eq_sum_squarefreeSmoothSets
    (omega : Omega) (z : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (∑ x ∈ freshOldPairs z a b,
        freshCharacter omega x.1 * freshCharacter omega x.2) =
      ∑ U ∈ squarefreeSmoothSets z b, freshCharacter omega U := by
  classical
  let old : Finset ℕ := (a + 1).primesBelow
  let new : Finset ℕ := freshPrimes a b
  have holdnew : Disjoint old new := by
    simpa [old, new] using primesBelow_succ_disjoint_freshPrimes a b
  exact Finset.sum_bij
    (fun x _hx => x.1 ∪ x.2)
    (fun x hx => by
      rw [mem_freshOldPairs] at hx
      rw [mem_squarefreeSmoothSets]
      have hdisj : Disjoint x.1 x.2 :=
        holdnew.symm.mono hx.1 hx.2.1
      constructor
      · rw [primesBelow_succ_eq_union_freshPrimes hab]
        rw [Finset.union_comm]
        exact Finset.union_subset_union hx.2.1 hx.1
      · have hprime : ∀ p ∈ x.1, p.Prime := fun p hp =>
          (mem_freshPrimes.mp (hx.1 hp)).1
        have hpos := freshProduct_pos_of_primes hprime
        have hmul : freshProduct x.2 * freshProduct x.1 ≤ z :=
          (Nat.le_div_iff_mul_le hpos).mp hx.2.2
        simpa [freshProduct, Finset.prod_union hdisj, Nat.mul_comm] using hmul)
    (fun x₁ hx₁ x₂ hx₂ hEq => by
      rw [mem_freshOldPairs] at hx₁ hx₂
      change x₁.1 ⊆ new ∧ x₁.2 ⊆ old ∧
        freshProduct x₁.2 ≤ z / freshProduct x₁.1 at hx₁
      change x₂.1 ⊆ new ∧ x₂.2 ⊆ old ∧
        freshProduct x₂.2 ≤ z / freshProduct x₂.1 at hx₂
      have hEq' : x₁.1 ∪ x₁.2 = x₂.1 ∪ x₂.2 := by
        simpa only using hEq
      have hfirst : x₁.1 = x₂.1 := by
        ext p
        constructor
        · intro hp
          have hpnew : p ∈ new := hx₁.1 hp
          have hpunion : p ∈ x₂.1 ∪ x₂.2 := by
            rw [← hEq']
            exact Finset.mem_union_left _ hp
          rcases Finset.mem_union.mp hpunion with hp' | hp'
          · exact hp'
          · exact (Finset.disjoint_left.mp holdnew (hx₂.2.1 hp') hpnew).elim
        · intro hp
          have hpnew : p ∈ new := hx₂.1 hp
          have hpunion : p ∈ x₁.1 ∪ x₁.2 := by
            rw [hEq']
            exact Finset.mem_union_left _ hp
          rcases Finset.mem_union.mp hpunion with hp' | hp'
          · exact hp'
          · exact (Finset.disjoint_left.mp holdnew (hx₁.2.1 hp') hpnew).elim
      have hsecond : x₁.2 = x₂.2 := by
        ext p
        constructor
        · intro hp
          have hpold : p ∈ old := hx₁.2.1 hp
          have hpunion : p ∈ x₂.1 ∪ x₂.2 := by
            rw [← hEq']
            exact Finset.mem_union_right _ hp
          rcases Finset.mem_union.mp hpunion with hp' | hp'
          · exact (Finset.disjoint_left.mp holdnew hpold (hx₂.1 hp')).elim
          · exact hp'
        · intro hp
          have hpold : p ∈ old := hx₂.2.1 hp
          have hpunion : p ∈ x₁.1 ∪ x₁.2 := by
            rw [hEq']
            exact Finset.mem_union_right _ hp
          rcases Finset.mem_union.mp hpunion with hp' | hp'
          · exact (Finset.disjoint_left.mp holdnew hpold (hx₁.1 hp')).elim
          · exact hp'
      cases x₁ with
      | mk S₁ T₁ =>
          cases x₂ with
          | mk S₂ T₂ =>
              simp only at hfirst hsecond
              cases hfirst
              cases hsecond
              rfl)
    (fun U hU => by
      rw [mem_squarefreeSmoothSets] at hU
      let S := U ∩ new
      let T := U ∩ old
      have hUeq : S ∪ T = U := by
        ext p
        simp only [S, T, Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
        · intro hp
          have hpall := hU.1 hp
          rw [primesBelow_succ_eq_union_freshPrimes hab] at hpall
          rcases Finset.mem_union.mp hpall with hpold | hpnew
          · exact Or.inr ⟨hp, hpold⟩
          · exact Or.inl ⟨hp, hpnew⟩
      have hSsub : S ⊆ new := Finset.inter_subset_right
      have hTsub : T ⊆ old := Finset.inter_subset_right
      have hdisj : Disjoint S T := holdnew.symm.mono hSsub hTsub
      have hprime : ∀ p ∈ S, p.Prime := fun p hp =>
        (mem_freshPrimes.mp (hSsub hp)).1
      have hpos := freshProduct_pos_of_primes hprime
      refine ⟨⟨S, T⟩, ?_, hUeq⟩
      rw [mem_freshOldPairs]
      refine ⟨hSsub, hTsub, (Nat.le_div_iff_mul_le hpos).mpr ?_⟩
      have hprod : freshProduct (S ∪ T) ≤ z := by
        rw [hUeq]
        exact hU.2
      simpa [freshProduct, Finset.prod_union hdisj, Nat.mul_comm] using hprod)
    (fun x hx => by
      rw [mem_freshOldPairs] at hx
      have hdisj : Disjoint x.1 x.2 :=
        holdnew.symm.mono hx.1 hx.2.1
      simp only [freshCharacter]
      exact (Finset.prod_union hdisj).symm)



theorem Ψ_eq_sum_squarefreeSmoothSets (omega : Omega) (z y : ℕ) :
    Ψ omega z y =
      ∑ S ∈ squarefreeSmoothSets z y, freshCharacter omega S := by
  classical
  unfold Ψ
  rw [← Finset.sum_filter_of_ne (p := Squarefree) (fun n _hn hfn => by
    by_contra hn
    exact hfn (f_eq_zero_of_not_squarefree omega hn))]
  exact Finset.sum_bij
    (fun n _hn => n.primeFactors)
    (fun n hn => by
      rw [Finset.mem_filter] at hn
      rw [mem_squarefreeSmoothSets]
      have hsmooth := (Nat.mem_smoothNumbersUpTo.mp hn.1).2
      exact ⟨Nat.primeFactors_subset_of_mem_smoothNumbers hsmooth,
        by simpa [freshProduct, Nat.prod_primeFactors_of_squarefree hn.2] using
          (Nat.mem_smoothNumbersUpTo.mp hn.1).1⟩)
    (fun n₁ hn₁ n₂ hn₂ hEq => by
      rw [Finset.mem_filter] at hn₁ hn₂
      calc
        n₁ = freshProduct n₁.primeFactors := by
          simp [freshProduct, Nat.prod_primeFactors_of_squarefree hn₁.2]
        _ = freshProduct n₂.primeFactors := congrArg freshProduct hEq
        _ = n₂ := by
          simp [freshProduct, Nat.prod_primeFactors_of_squarefree hn₂.2])
    (fun S hS => by
      rw [mem_squarefreeSmoothSets] at hS
      have hprime : ∀ p ∈ S, p.Prime := fun p hp =>
        Nat.prime_of_mem_primesBelow (hS.1 hp)
      refine ⟨freshProduct S, ?_, ?_⟩
      · rw [Finset.mem_filter, Nat.mem_smoothNumbersUpTo]
        refine ⟨⟨hS.2, ?_⟩, freshProduct_squarefree hprime⟩
        exact Nat.mem_smoothNumbers_of_primeFactors_subset
          (by
            exact Finset.prod_ne_zero_iff.mpr fun p hp =>
              (hprime p hp).ne_zero)
          (by
            rw [freshProduct_primeFactors hprime]
            exact hS.1.trans (Finset.filter_subset _ _))
      · exact freshProduct_primeFactors hprime)
    (fun n hn => by
      rw [Finset.mem_filter] at hn
      exact f_eq_prod_primeFactors_of_squarefree omega hn.2)

theorem Ψ'_eq_Ψ_pred (omega : Omega) (z : ℕ) {p : ℕ} (hp : 0 < p) :
    Ψ' omega z p = Ψ omega z (p - 1) := by
  simp only [Ψ', Ψ, Nat.sub_add_cancel hp]


noncomputable def freshCoefficient
    (omega : Omega) (z a : ℕ) (S : Finset ℕ) : ℝ :=
  Ψ omega (z / freshProduct S) a


noncomputable def freshWalshExpansion
    (omega : Omega) (z a b : ℕ) : ℝ :=
  ∑ S ∈ (freshPrimes a b).powerset,
    freshCharacter omega S * freshCoefficient omega z a S



theorem Ψ_eq_freshWalshExpansion
    (omega : Omega) (z : ℕ) {a b : ℕ} (hab : a ≤ b) :
    Ψ omega z b = freshWalshExpansion omega z a b := by
  rw [Ψ_eq_sum_squarefreeSmoothSets]
  symm
  unfold freshWalshExpansion freshCoefficient
  simp_rw [Ψ_eq_sum_squarefreeSmoothSets, Finset.mul_sum]
  rw [Finset.sum_sigma']
  exact sum_freshOldPairs_eq_sum_squarefreeSmoothSets omega z hab



theorem Ψ_prime_recurrence (omega : Omega) (z : ℕ) {p : ℕ}
    (hp : 0 < p) (hprime : p.Prime) :
    Ψ omega z p =
      Ψ omega z (p - 1) + ε omega p * Ψ omega (z / p) (p - 1) := by
  rw [Ψ_eq_freshWalshExpansion omega z (Nat.pred_le p)]
  unfold freshWalshExpansion freshCoefficient
  simp only [Nat.pred_eq_sub_one]
  rw [freshPrimes_pred_self hp, if_pos hprime]
  rw [show ({p} : Finset ℕ) = insert p ∅ by simp,
    Finset.sum_powerset_insert (s := ∅) (by simp)]
  simp


theorem Ψ_nonprime_recurrence (omega : Omega) (z : ℕ) {p : ℕ}
    (hp : 0 < p) (hprime : ¬p.Prime) :
    Ψ omega z p = Ψ omega z (p - 1) := by
  rw [Ψ_eq_freshWalshExpansion omega z (Nat.pred_le p)]
  unfold freshWalshExpansion freshCoefficient
  simp only [Nat.pred_eq_sub_one]
  rw [freshPrimes_pred_self hp, if_neg hprime]
  simp

theorem Ψ_recurrence (omega : Omega) (z : ℕ) {p : ℕ} (hp : 0 < p) :
    Ψ omega z p = Ψ omega z (p - 1) +
      if p.Prime then ε omega p * Ψ omega (z / p) (p - 1) else 0 := by
  by_cases hprime : p.Prime
  · simp only [if_pos hprime]
    exact Ψ_prime_recurrence omega z hp hprime
  · simp only [if_neg hprime, add_zero]
    exact Ψ_nonprime_recurrence omega z hp hprime

end Problem520
end Erdos

end
