import Conjectures.Erdos.P1144.Part28
import Conjectures.Erdos.P1144.Part17
import Conjectures.Erdos.P1144.Part27
import Conjectures.Erdos.P1144.Part26
import Conjectures.Erdos.P1144.Part24
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Conjectures.Erdos.P1144.MathlibCompat

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem520/HarperGaussianLogBallot.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem520

noncomputable section





















abbrev GaussianMovingStep := ℝ≥0 × ℝ


def gaussianMovingWalkSurvives :
    (steps : List GaussianMovingStep) →
      ℝ → (Fin steps.length → ℝ) → Prop
  | [], _x, _omega => True
  | step :: steps, x, omega =>
      omega 0 ≤ x + step.2 ∧
        gaussianMovingWalkSurvives steps (x + step.2 - omega 0)
          (fun i ↦ omega i.succ)


def gaussianMovingWalkSurvivalSet
    (steps : List GaussianMovingStep) (x : ℝ) :
    Set (Fin steps.length → ℝ) :=
  {omega | gaussianMovingWalkSurvives steps x omega}


def gaussianMovingWalkMeasure (steps : List GaussianMovingStep) :
    Measure (Fin steps.length → ℝ) :=
  Measure.pi fun i ↦ gaussianReal 0 (steps.get i).1

instance (steps : List GaussianMovingStep) :
    IsProbabilityMeasure (gaussianMovingWalkMeasure steps) := by
  unfold gaussianMovingWalkMeasure
  infer_instance


def gaussianMovingWalkTerminalDistance
    (steps : List GaussianMovingStep) (x : ℝ)
    (omega : Fin steps.length → ℝ) : ℝ :=
  x + (steps.map Prod.snd).sum - ∑ i, omega i


def gaussianMovingWalkKilledPayoff
    (f : ℝ → ℝ) : (steps : List GaussianMovingStep) →
      ℝ → (Fin steps.length → ℝ) → ℝ
  | [], x, _omega => f x
  | step :: steps, x, omega =>
      if omega 0 ≤ x + step.2 then
        gaussianMovingWalkKilledPayoff f steps
          (x + step.2 - omega 0) (fun i ↦ omega i.succ)
      else 0


noncomputable def gaussianMovingKilledExpectation :
    (steps : List GaussianMovingStep) → (ℝ → ℝ) → ℝ → ℝ
  | [], f, x => f x
  | step :: steps, f, x =>
      ∫ z in Iic (x + step.2),
        gaussianMovingKilledExpectation steps f (x + step.2 - z)
        ∂gaussianReal 0 step.1

@[simp] theorem gaussianMovingKilledExpectation_nil
    (f : ℝ → ℝ) (x : ℝ) :
    gaussianMovingKilledExpectation [] f x = f x := rfl

@[simp] theorem gaussianMovingKilledExpectation_cons
    (step : GaussianMovingStep) (steps : List GaussianMovingStep)
    (f : ℝ → ℝ) (x : ℝ) :
    gaussianMovingKilledExpectation (step :: steps) f x =
      ∫ z in Iic (x + step.2),
        gaussianMovingKilledExpectation steps f (x + step.2 - z)
        ∂gaussianReal 0 step.1 := rfl

theorem gaussianMovingKilledExpectation_append
    (us vs : List GaussianMovingStep) (f : ℝ → ℝ) (x : ℝ) :
    gaussianMovingKilledExpectation (us ++ vs) f x =
      gaussianMovingKilledExpectation us
        (gaussianMovingKilledExpectation vs f) x := by
  induction us generalizing x with
  | nil => simp
  | cons u us ih =>
      simp only [List.cons_append, gaussianMovingKilledExpectation_cons]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z ↦ ih (x + u.2 - z)

theorem measurableSet_gaussianMovingWalkSurvives_joint
    (steps : List GaussianMovingStep) :
    MeasurableSet {p : ℝ × (Fin steps.length → ℝ) |
      gaussianMovingWalkSurvives steps p.1 p.2} := by
  induction steps with
  | nil => simp [gaussianMovingWalkSurvives]
  | cons step steps ih =>
      simp only [gaussianMovingWalkSurvives]
      have hhead : Measurable
          (fun p : ℝ × (Fin (step :: steps).length → ℝ) ↦ p.2 0) :=
        (measurable_pi_apply 0).comp measurable_snd
      have htail : Measurable
          (fun p : ℝ × (Fin (step :: steps).length → ℝ) ↦
            fun i : Fin steps.length ↦ p.2 i.succ) :=
        Measurable.of_eval fun i ↦
          (measurable_pi_apply i.succ).comp measurable_snd
      change MeasurableSet ({p : ℝ × (Fin (step :: steps).length → ℝ) |
        p.2 0 ≤ p.1 + step.2} ∩ {p |
        gaussianMovingWalkSurvives steps (p.1 + step.2 - p.2 0) (fun i => p.2 i.succ)})
      apply MeasurableSet.inter
      · exact measurableSet_le hhead (measurable_fst.add measurable_const)
      · exact ih.preimage
          (((measurable_fst.add measurable_const).sub hhead).prodMk htail)

theorem measurableSet_gaussianMovingWalkSurvivalSet
    (steps : List GaussianMovingStep) (x : ℝ) :
    MeasurableSet (gaussianMovingWalkSurvivalSet steps x) := by
  exact (measurableSet_gaussianMovingWalkSurvives_joint steps).preimage
    (measurable_const.prodMk measurable_id)

theorem measurable_gaussianMovingWalkKilledPayoff_joint
    {f : ℝ → ℝ} (hf : Measurable f) (steps : List GaussianMovingStep) :
    Measurable (fun p : ℝ × (Fin steps.length → ℝ) ↦
      gaussianMovingWalkKilledPayoff f steps p.1 p.2) := by
  induction steps with
  | nil =>
      exact hf.comp measurable_fst
  | cons step steps ih =>
      simp only [gaussianMovingWalkKilledPayoff]
      have hhead : Measurable
          (fun p : ℝ × (Fin (step :: steps).length → ℝ) ↦ p.2 0) :=
        (measurable_pi_apply 0).comp measurable_snd
      have htail : Measurable
          (fun p : ℝ × (Fin (step :: steps).length → ℝ) ↦
            fun i : Fin steps.length ↦ p.2 i.succ) :=
        Measurable.of_eval fun i ↦
          (measurable_pi_apply i.succ).comp measurable_snd
      apply Measurable.ite
      · exact measurableSet_le hhead (measurable_fst.add measurable_const)
      · exact ih.comp
          (((measurable_fst.add measurable_const).sub hhead).prodMk htail)
      · exact measurable_const

theorem measurable_gaussianMovingWalkKilledPayoff
    {f : ℝ → ℝ} (hf : Measurable f)
    (steps : List GaussianMovingStep) (x : ℝ) :
    Measurable (gaussianMovingWalkKilledPayoff f steps x) := by
  exact (measurable_gaussianMovingWalkKilledPayoff_joint hf steps).comp
    (measurable_const.prodMk measurable_id)

theorem gaussianMovingWalkKilledPayoff_eq_of_survives
    (f : ℝ → ℝ) (steps : List GaussianMovingStep) (x : ℝ)
    (omega : Fin steps.length → ℝ)
    (h : gaussianMovingWalkSurvives steps x omega) :
    gaussianMovingWalkKilledPayoff f steps x omega =
      f (gaussianMovingWalkTerminalDistance steps x omega) := by
  induction steps generalizing x with
  | nil => simp [gaussianMovingWalkKilledPayoff,
      gaussianMovingWalkTerminalDistance]
  | cons step steps ih =>
      rw [gaussianMovingWalkKilledPayoff, if_pos h.1,
        ih (x + step.2 - omega 0) (fun i ↦ omega i.succ) h.2]
      have hsum : (∑ i : Fin (step :: steps).length, omega i) =
          omega 0 + ∑ i : Fin steps.length, omega i.succ := by
        change (∑ i : Fin (steps.length + 1), omega i) = _
        exact Fin.sum_univ_succ omega
      simp only [gaussianMovingWalkTerminalDistance, List.map_cons,
        List.sum_cons]
      rw [hsum]
      ring

theorem gaussianMovingWalkKilledPayoff_eq_zero_of_not_survives
    (f : ℝ → ℝ) (steps : List GaussianMovingStep) (x : ℝ)
    (omega : Fin steps.length → ℝ)
    (h : ¬ gaussianMovingWalkSurvives steps x omega) :
    gaussianMovingWalkKilledPayoff f steps x omega = 0 := by
  induction steps generalizing x with
  | nil => exact (h trivial).elim
  | cons step steps ih =>
      rw [gaussianMovingWalkKilledPayoff]
      by_cases hfirst : omega 0 ≤ x + step.2
      · rw [if_pos hfirst]
        exact ih (x + step.2 - omega 0) (fun i ↦ omega i.succ)
          (fun htail ↦ h ⟨hfirst, htail⟩)
      · rw [if_neg hfirst]

theorem gaussianMovingWalkTerminalDistance_nonneg_of_survives
    (steps : List GaussianMovingStep) (x : ℝ)
    (omega : Fin steps.length → ℝ) (hx : 0 ≤ x)
    (hd : ∀ step ∈ steps, 0 ≤ step.2)
    (h : gaussianMovingWalkSurvives steps x omega) :
    0 ≤ gaussianMovingWalkTerminalDistance steps x omega := by
  induction steps generalizing x with
  | nil => simpa [gaussianMovingWalkTerminalDistance] using hx
  | cons step steps ih =>
      have hstep : 0 ≤ step.2 := hd step (by simp)
      have htail : ∀ u ∈ steps, 0 ≤ u.2 := by
        intro u hu
        exact hd u (by simp [hu])
      have hrec := ih (x + step.2 - omega 0)
        (fun i ↦ omega i.succ) (sub_nonneg.mpr h.1) htail h.2
      have hsum : (∑ i : Fin (step :: steps).length, omega i) =
          omega 0 + ∑ i : Fin steps.length, omega i.succ := by
        change (∑ i : Fin (steps.length + 1), omega i) = _
        exact Fin.sum_univ_succ omega
      simp only [gaussianMovingWalkTerminalDistance, List.map_cons,
        List.sum_cons] at hrec ⊢
      rw [hsum]
      linarith

theorem abs_gaussianMovingWalkTerminalDistance_le
    (steps : List GaussianMovingStep) (x : ℝ)
    (omega : Fin steps.length → ℝ) :
    |gaussianMovingWalkTerminalDistance steps x omega| ≤
      |x| + |(steps.map Prod.snd).sum| + ∑ i, |omega i| := by
  unfold gaussianMovingWalkTerminalDistance
  calc
    |x + (steps.map Prod.snd).sum - ∑ i, omega i| ≤
        |x + (steps.map Prod.snd).sum| + |∑ i, omega i| :=
      abs_sub _ _
    _ ≤ (|x| + |(steps.map Prod.snd).sum|) + |∑ i, omega i| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ |x| + |(steps.map Prod.snd).sum| + ∑ i, |omega i| := by
      gcongr
      exact Finset.abs_sum_le_sum_abs _ _

theorem norm_gaussianMovingWalkKilledPayoff_le
    {f : ℝ → ℝ} {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hf : ∀ y, ‖f y‖ ≤ A * |y| + C)
    (steps : List GaussianMovingStep) (x : ℝ)
    (omega : Fin steps.length → ℝ) :
    ‖gaussianMovingWalkKilledPayoff f steps x omega‖ ≤
      A * (|x| + |(steps.map Prod.snd).sum| + ∑ i, |omega i|) + C := by
  by_cases h : gaussianMovingWalkSurvives steps x omega
  · rw [gaussianMovingWalkKilledPayoff_eq_of_survives f steps x omega h]
    have hmul := mul_le_mul_of_nonneg_left
      (abs_gaussianMovingWalkTerminalDistance_le steps x omega) hA
    exact (hf _).trans (by linarith)
  · rw [gaussianMovingWalkKilledPayoff_eq_zero_of_not_survives
      f steps x omega h, norm_zero]
    positivity

private theorem integrable_id_gaussianReal_movingVariance (v : ℝ≥0) :
    Integrable (fun z : ℝ ↦ z) (gaussianReal 0 v) :=
  memLp_one_iff_integrable.mp
    (memLp_id_gaussianReal' (μ := 0) (v := v) 1 (by norm_num))

theorem integrable_gaussianMovingWalkKilledPayoff
    {f : ℝ → ℝ} (hmeas : Measurable f)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hf : ∀ y, ‖f y‖ ≤ A * |y| + C)
    (steps : List GaussianMovingStep) (x : ℝ) :
    Integrable (gaussianMovingWalkKilledPayoff f steps x)
      (gaussianMovingWalkMeasure steps) := by
  have heval (i : Fin steps.length) :
      Integrable (fun omega : Fin steps.length → ℝ ↦ omega i)
        (gaussianMovingWalkMeasure steps) := by
    unfold gaussianMovingWalkMeasure
    exact integrable_eval
      (integrable_id_gaussianReal_movingVariance (steps.get i).1)
  have habs (i : Fin steps.length) :
      Integrable (fun omega : Fin steps.length → ℝ ↦ |omega i|)
        (gaussianMovingWalkMeasure steps) := by
    simpa only [Real.norm_eq_abs] using (heval i).norm
  have hmajorant : Integrable
      (fun omega : Fin steps.length → ℝ ↦
        A * (|x| + |(steps.map Prod.snd).sum| + ∑ i, |omega i|) + C)
      (gaussianMovingWalkMeasure steps) := by
    fun_prop
  exact hmajorant.mono'
    (measurable_gaussianMovingWalkKilledPayoff hmeas steps x).aestronglyMeasurable
    (Filter.Eventually.of_forall
      (norm_gaussianMovingWalkKilledPayoff_le hA hC hf steps x))



theorem integral_gaussianMovingWalkKilledPayoff_eq
    {f : ℝ → ℝ} (hmeas : Measurable f)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hf : ∀ y, ‖f y‖ ≤ A * |y| + C)
    (steps : List GaussianMovingStep) (x : ℝ) :
    (∫ omega : Fin steps.length → ℝ,
        gaussianMovingWalkKilledPayoff f steps x omega
        ∂gaussianMovingWalkMeasure steps) =
      gaussianMovingKilledExpectation steps f x := by
  induction steps generalizing x with
  | nil =>
      simp [gaussianMovingWalkKilledPayoff,
        gaussianMovingKilledExpectation, gaussianMovingWalkMeasure]
  | cons step steps ih =>
      change (∫ omega : Fin (steps.length + 1) → ℝ,
          gaussianMovingWalkKilledPayoff f (step :: steps) x omega
          ∂gaussianMovingWalkMeasure (step :: steps)) =
        gaussianMovingKilledExpectation (step :: steps) f x
      let gamma : Measure ℝ := gaussianReal 0 step.1
      let Ptail : Measure (Fin steps.length → ℝ) :=
        gaussianMovingWalkMeasure steps
      let e := MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (steps.length + 1) ↦ ℝ) 0
      have hmp0 :=
        (measurePreserving_piFinSuccAbove
          (fun i : Fin (steps.length + 1) ↦
            gaussianReal 0 ((step :: steps).get i).1) 0).symm
      have hmp : MeasurePreserving e.symm
          (gamma.prod Ptail) (gaussianMovingWalkMeasure (step :: steps)) := by
        simp only [gaussianMovingWalkMeasure, List.length_cons, List.get_eq_getElem,
          Fin.zero_succAbove, Fin.val_zero, Fin.val_succ,
          List.getElem_cons_zero, List.getElem_cons_succ] at hmp0
        exact hmp0
      have he_symm (p : ℝ × (Fin steps.length → ℝ)) :
          e.symm p = Fin.cons p.1 p.2 := by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv]
        · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv, Fin.zero_succAbove]
      have hint : Integrable
          (fun p : ℝ × (Fin steps.length → ℝ) ↦
            gaussianMovingWalkKilledPayoff f (step :: steps) x (e.symm p))
          (gamma.prod Ptail) := by
        exact hmp.integrable_comp_of_integrable
          (by simpa only [List.length_cons] using
            (integrable_gaussianMovingWalkKilledPayoff
              (f := f) (A := A) (C := C)
              hmeas hA hC hf (step :: steps) x))
      rw [← hmp.integral_comp']
      rw [integral_prod _ hint]
      simp_rw [he_symm]
      simp only [Fin.cons_zero, Fin.cons_succ,
        gaussianMovingWalkKilledPayoff]
      rw [gaussianMovingKilledExpectation_cons]
      rw [← integral_indicator measurableSet_Iic]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun z ↦ by
        by_cases hz : z ≤ x + step.2
        · simp only [hz, if_true, Set.mem_Iic, Set.indicator_of_mem]
          simpa only [Ptail] using ih (x + step.2 - z)
        · have hnot : z ∉ Iic (x + step.2) := hz
          simp only [hz, if_false, integral_zero,
            Set.indicator_of_notMem hnot]

theorem measurable_gaussianMovingKilledExpectation
    {f : ℝ → ℝ} (hmeas : Measurable f)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hf : ∀ y, ‖f y‖ ≤ A * |y| + C)
    (steps : List GaussianMovingStep) :
    Measurable (gaussianMovingKilledExpectation steps f) := by
  have hjoint := measurable_gaussianMovingWalkKilledPayoff_joint hmeas steps
  have hintMeas : Measurable (fun x : ℝ ↦
      ∫ omega : Fin steps.length → ℝ,
        gaussianMovingWalkKilledPayoff f steps x omega
        ∂gaussianMovingWalkMeasure steps) :=
    hjoint.stronglyMeasurable.integral_prod_right.measurable
  convert hintMeas using 1
  funext x
  exact (integral_gaussianMovingWalkKilledPayoff_eq
    hmeas hA hC hf steps x).symm




noncomputable def gaussianMovingWalkSurvivalProbability
    (steps : List GaussianMovingStep) (x : ℝ) : ℝ :=
  gaussianMovingKilledExpectation steps (fun _ ↦ 1) x

theorem measurable_gaussianMovingWalkSurvivalProbability
    (steps : List GaussianMovingStep) :
    Measurable (gaussianMovingWalkSurvivalProbability steps) := by
  unfold gaussianMovingWalkSurvivalProbability
  apply measurable_gaussianMovingKilledExpectation
    (f := fun _ : ℝ ↦ (1 : ℝ)) measurable_const
    (A := 0) (C := 1) (by norm_num) (by norm_num)
  intro y
  norm_num

theorem gaussianMovingWalkSurvivalProbability_eq_measureReal
    (steps : List GaussianMovingStep) (x : ℝ) :
    gaussianMovingWalkSurvivalProbability steps x =
      (gaussianMovingWalkMeasure steps).real
        (gaussianMovingWalkSurvivalSet steps x) := by
  have heq := integral_gaussianMovingWalkKilledPayoff_eq
    (f := fun _ : ℝ ↦ (1 : ℝ)) measurable_const
    (A := 0) (C := 1) (by norm_num) (by norm_num)
    (fun y ↦ by norm_num) steps x
  rw [gaussianMovingWalkSurvivalProbability, ← heq]
  calc
    (∫ omega : Fin steps.length → ℝ,
        gaussianMovingWalkKilledPayoff (fun _ : ℝ ↦ (1 : ℝ))
          steps x omega ∂gaussianMovingWalkMeasure steps) =
        ∫ _omega in gaussianMovingWalkSurvivalSet steps x, (1 : ℝ)
          ∂gaussianMovingWalkMeasure steps := by
      rw [← integral_indicator
        (measurableSet_gaussianMovingWalkSurvivalSet steps x)]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun omega ↦ by
        by_cases h : gaussianMovingWalkSurvives steps x omega
        · have hmem : omega ∈ gaussianMovingWalkSurvivalSet steps x := h
          rw [gaussianMovingWalkKilledPayoff_eq_of_survives
            (fun _ : ℝ ↦ (1 : ℝ)) steps x omega h,
            Set.indicator_of_mem hmem]
        · have hmem : omega ∉ gaussianMovingWalkSurvivalSet steps x := h
          rw [gaussianMovingWalkKilledPayoff_eq_zero_of_not_survives
            (fun _ : ℝ ↦ (1 : ℝ)) steps x omega h,
            Set.indicator_of_notMem hmem]
    _ = (gaussianMovingWalkMeasure steps).real
        (gaussianMovingWalkSurvivalSet steps x) := by simp

theorem gaussianMovingWalkSurvivalProbability_nonneg_le_one
    (steps : List GaussianMovingStep) (x : ℝ) :
    0 ≤ gaussianMovingWalkSurvivalProbability steps x ∧
      gaussianMovingWalkSurvivalProbability steps x ≤ 1 := by
  rw [gaussianMovingWalkSurvivalProbability_eq_measureReal]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩


noncomputable def gaussianMovingWalkAffineMoment
    (steps : List GaussianMovingStep) (x : ℝ) : ℝ :=
  gaussianMovingKilledExpectation steps (fun y ↦ y + 2) x

private theorem norm_add_two_le (y : ℝ) :
    ‖y + 2‖ ≤ 1 * |y| + 2 := by
  rw [Real.norm_eq_abs, one_mul]
  simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
    abs_add_le y 2

theorem measurable_gaussianMovingWalkAffineMoment
    (steps : List GaussianMovingStep) :
    Measurable (gaussianMovingWalkAffineMoment steps) := by
  unfold gaussianMovingWalkAffineMoment
  exact measurable_gaussianMovingKilledExpectation
    (f := fun y : ℝ ↦ y + 2) (by fun_prop)
    (A := 1) (C := 2) (by norm_num) (by norm_num)
    norm_add_two_le steps

theorem integralOn_gaussianMovingWalkSurvival_terminal_eq
    (steps : List GaussianMovingStep) (x : ℝ) :
    (∫ omega in gaussianMovingWalkSurvivalSet steps x,
        (gaussianMovingWalkTerminalDistance steps x omega + 2)
        ∂gaussianMovingWalkMeasure steps) =
      gaussianMovingWalkAffineMoment steps x := by
  have heq := integral_gaussianMovingWalkKilledPayoff_eq
    (f := fun y : ℝ ↦ y + 2) (by fun_prop)
    (A := 1) (C := 2) (by norm_num) (by norm_num)
    norm_add_two_le steps x
  rw [gaussianMovingWalkAffineMoment, ← heq]
  rw [← integral_indicator
    (measurableSet_gaussianMovingWalkSurvivalSet steps x)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun omega ↦ by
    by_cases h : gaussianMovingWalkSurvives steps x omega
    · have hmem : omega ∈ gaussianMovingWalkSurvivalSet steps x := h
      rw [Set.indicator_of_mem hmem,
        gaussianMovingWalkKilledPayoff_eq_of_survives
          (fun y : ℝ ↦ y + 2) steps x omega h]
    · have hmem : omega ∉ gaussianMovingWalkSurvivalSet steps x := h
      rw [Set.indicator_of_notMem hmem,
        gaussianMovingWalkKilledPayoff_eq_zero_of_not_survives
          (fun y : ℝ ↦ y + 2) steps x omega h]

theorem gaussianMovingWalkAffineMoment_nonneg
    (steps : List GaussianMovingStep) {x : ℝ} (hx : 0 ≤ x)
    (hd : ∀ step ∈ steps, 0 ≤ step.2) :
    0 ≤ gaussianMovingWalkAffineMoment steps x := by
  rw [← integralOn_gaussianMovingWalkSurvival_terminal_eq]
  apply integral_nonneg_of_ae
  exact (ae_restrict_mem
    (measurableSet_gaussianMovingWalkSurvivalSet steps x)).mono
      fun omega hmem ↦ by
        have hD := gaussianMovingWalkTerminalDistance_nonneg_of_survives
          steps x omega hx hd hmem
        exact add_nonneg hD (by norm_num)



theorem gaussianMovingWalkAffineMoment_le_totalIncrement
    (steps : List GaussianMovingStep) {x : ℝ} (hx : 0 ≤ x)
    (hd : ∀ step ∈ steps, 0 ≤ step.2)
    (hvar : ∀ step ∈ steps,
      step.1 ≠ 0 ∧ Real.sqrt (step.1 : ℝ) ≤ 1) :
    gaussianMovingWalkAffineMoment steps x ≤
      x + (steps.map Prod.snd).sum + 2 := by
  induction steps generalizing x with
  | nil => simp [gaussianMovingWalkAffineMoment,
      gaussianMovingKilledExpectation]
  | cons step steps ih =>
      have hd0 : 0 ≤ step.2 := hd step (by simp)
      have hdtail : ∀ u ∈ steps, 0 ≤ u.2 := by
        intro u hu
        exact hd u (by simp [hu])
      have hv0 : step.1 ≠ 0 := (hvar step (by simp)).1
      have hvone : Real.sqrt (step.1 : ℝ) ≤ 1 :=
        (hvar step (by simp)).2
      have hvtail : ∀ u ∈ steps,
          u.1 ≠ 0 ∧ Real.sqrt (u.1 : ℝ) ≤ 1 := by
        intro u hu
        exact hvar u (by simp [hu])
      let X : ℝ := x + step.2
      let L : ℝ := ((steps.map Prod.snd).sum + 2) / 2
      have hX : 0 ≤ X := by dsimp [X]; positivity
      have hsum0 : 0 ≤ (steps.map Prod.snd).sum := by
        apply List.sum_nonneg
        intro d hdmem
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hdmem
        exact hdtail u hu
      have hL : 1 ≤ L := by dsimp [L]; linarith
      have hvL : Real.sqrt (step.1 : ℝ) ≤ L := hvone.trans hL
      have hnonneg : 0 ≤ᵐ[(gaussianReal 0 step.1).restrict (Iic X)]
          fun z ↦ gaussianMovingWalkAffineMoment steps (X - z) := by
        exact (ae_restrict_mem measurableSet_Iic).mono fun z hz ↦
          gaussianMovingWalkAffineMoment_nonneg steps
            (sub_nonneg.mpr hz) hdtail
      have hle : (fun z ↦ gaussianMovingWalkAffineMoment steps (X - z)) ≤ᵐ[
          (gaussianReal 0 step.1).restrict (Iic X)]
          fun z ↦ X - z + 2 * L := by
        exact (ae_restrict_mem measurableSet_Iic).mono fun z hz ↦ by
          have htail := ih (x := X - z) (sub_nonneg.mpr hz) hdtail hvtail
          dsimp only [L]
          linarith
      have hright : IntegrableOn (fun z ↦ X - z + 2 * L) (Iic X)
          (gaussianReal 0 step.1) := by
        exact (((integrable_const X).sub
          (integrable_id_gaussianReal_movingVariance step.1)).add
            (integrable_const (2 * L))).integrableOn
      unfold gaussianMovingWalkAffineMoment
      rw [gaussianMovingKilledExpectation_cons]
      calc
        (∫ z in Iic (x + step.2),
            gaussianMovingKilledExpectation steps (fun y ↦ y + 2)
              (x + step.2 - z) ∂gaussianReal 0 step.1) =
            ∫ z in Iic X,
              gaussianMovingWalkAffineMoment steps (X - z)
              ∂gaussianReal 0 step.1 := by rfl
        _ ≤ ∫ z in Iic X, (X - z + 2 * L)
              ∂gaussianReal 0 step.1 :=
          integral_mono_of_nonneg hnonneg hright hle
        _ ≤ X + 2 * L :=
          integral_Iic_gaussianReal_barrierPotential_le_of_sqrt_le
            hv0 hX hvL
        _ = x + ((step :: steps).map Prod.snd).sum + 2 := by
          simp only [List.map_cons, List.sum_cons]
          dsimp only [X, L]
          ring



theorem integralOn_gaussianMovingWalkSurvival_eq_killedExpectation
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ y, ‖f y‖ ≤ C) (steps : List GaussianMovingStep) (x : ℝ) :
    (∫ omega in gaussianMovingWalkSurvivalSet steps x,
        f (gaussianMovingWalkTerminalDistance steps x omega)
        ∂gaussianMovingWalkMeasure steps) =
      gaussianMovingKilledExpectation steps f x := by
  have heq := integral_gaussianMovingWalkKilledPayoff_eq
    (f := f) hf (A := 0) (C := C) (by norm_num) hC0
    (fun y ↦ by simpa using hC y) steps x
  rw [← heq]
  rw [← integral_indicator
    (measurableSet_gaussianMovingWalkSurvivalSet steps x)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun omega ↦ by
    by_cases h : gaussianMovingWalkSurvives steps x omega
    · have hmem : omega ∈ gaussianMovingWalkSurvivalSet steps x := h
      rw [Set.indicator_of_mem hmem,
        gaussianMovingWalkKilledPayoff_eq_of_survives f steps x omega h]
    · have hmem : omega ∉ gaussianMovingWalkSurvivalSet steps x := h
      rw [Set.indicator_of_notMem hmem,
        gaussianMovingWalkKilledPayoff_eq_zero_of_not_survives
          f steps x omega h]

theorem gaussianMovingWalkSurvivalProbability_append_eq_integralOn
    (us vs : List GaussianMovingStep) (x : ℝ) :
    gaussianMovingWalkSurvivalProbability (us ++ vs) x =
      ∫ omega in gaussianMovingWalkSurvivalSet us x,
        gaussianMovingWalkSurvivalProbability vs
          (gaussianMovingWalkTerminalDistance us x omega)
        ∂gaussianMovingWalkMeasure us := by
  rw [gaussianMovingWalkSurvivalProbability,
    gaussianMovingKilledExpectation_append]
  symm
  apply integralOn_gaussianMovingWalkSurvival_eq_killedExpectation
    (measurable_gaussianMovingWalkSurvivalProbability vs)
    (C := 1) (by norm_num)
  intro y
  rw [Real.norm_eq_abs, abs_of_nonneg
    (gaussianMovingWalkSurvivalProbability_nonneg_le_one vs y).1]
  exact (gaussianMovingWalkSurvivalProbability_nonneg_le_one vs y).2



theorem gaussianMovingWalkSurvives_to_flat
    (steps : List GaussianMovingStep) (x : ℝ)
    (omega : Fin steps.length → ℝ)
    (hd : ∀ step ∈ steps, 0 ≤ step.2)
    (h : gaussianMovingWalkSurvives steps x omega) :
    gaussianWalkSurvives steps.length
      (x + (steps.map Prod.snd).sum) omega := by
  induction steps generalizing x with
  | nil => trivial
  | cons step steps ih =>
      have hd0 : 0 ≤ step.2 := hd step (by simp)
      have hdtail : ∀ u ∈ steps, 0 ≤ u.2 := by
        intro u hu
        exact hd u (by simp [hu])
      have hsum0 : 0 ≤ (steps.map Prod.snd).sum := by
        apply List.sum_nonneg
        intro d hdmem
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hdmem
        exact hdtail u hu
      simp only [List.length_cons, gaussianWalkSurvives]
      constructor
      · simp only [List.map_cons, List.sum_cons]
        linarith [h.1]
      · have htail := ih (x + step.2 - omega 0)
          (fun i ↦ omega i.succ) hdtail h.2
        convert htail using 1 <;>
          simp only [List.map_cons, List.sum_cons] <;> ring

theorem gaussianMovingWalkSurvivalProbability_le_flat
    (steps : List GaussianMovingStep) (hne : steps ≠ [])
    {x : ℝ} (hx : 0 ≤ x)
    (hd : ∀ step ∈ steps, 0 ≤ step.2)
    (hlower : ∀ step ∈ steps, (1 / 4 : ℝ≥0) ≤ step.1)
    (hupper : ∀ step ∈ steps, Real.sqrt (step.1 : ℝ) ≤ 1) :
    gaussianMovingWalkSurvivalProbability steps x ≤
      64 * (x + (steps.map Prod.snd).sum + 2) /
        Real.sqrt (steps.length : ℝ) := by
  rw [gaussianMovingWalkSurvivalProbability_eq_measureReal]
  have hsum0 : 0 ≤ (steps.map Prod.snd).sum := by
    apply List.sum_nonneg
    intro d hdmem
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hdmem
    exact hd u hu
  calc
    (gaussianMovingWalkMeasure steps).real
        (gaussianMovingWalkSurvivalSet steps x) ≤
        (gaussianMovingWalkMeasure steps).real
          (gaussianWalkSurvivalSet steps.length
            (x + (steps.map Prod.snd).sum)) := by
      refine measureReal_mono ?_ (measure_ne_top
        (gaussianMovingWalkMeasure steps) _)
      intro omega homega
      exact gaussianMovingWalkSurvives_to_flat steps x omega hd homega
    _ ≤ 64 * (x + (steps.map Prod.snd).sum + 2) /
          Real.sqrt (steps.length : ℝ) := by
      unfold gaussianMovingWalkMeasure
      have hmain :=
        gaussianVarianceWalk_probability_le_fin_of_lower_of_sqrt_le
          (1 / 4 : ℝ≥0) (by norm_num) steps.length
          (List.length_pos_of_ne_nil hne) (fun i ↦ (steps.get i).1)
          (x := x + (steps.map Prod.snd).sum) (by positivity)
          (fun i ↦ hlower (steps.get i) (List.get_mem steps i))
          (fun i ↦ hupper (steps.get i) (List.get_mem steps i))
      convert hmain using 1 <;> norm_num




theorem gaussianMovingWalkAffineMoment_append_le
    (us vs : List GaussianMovingStep) {x : ℝ} (hx : 0 ≤ x)
    (hdu : ∀ step ∈ us, 0 ≤ step.2)
    (hdv : ∀ step ∈ vs, 0 ≤ step.2)
    (hvaru : ∀ step ∈ us,
      step.1 ≠ 0 ∧ Real.sqrt (step.1 : ℝ) ≤ 1)
    (hvarv : ∀ step ∈ vs,
      step.1 ≠ 0 ∧ Real.sqrt (step.1 : ℝ) ≤ 1) :
    gaussianMovingWalkAffineMoment (us ++ vs) x ≤
      gaussianMovingWalkAffineMoment us x +
        (vs.map Prod.snd).sum *
          gaussianMovingWalkSurvivalProbability us x := by
  induction us generalizing x with
  | nil =>
      have hmain := gaussianMovingWalkAffineMoment_le_totalIncrement
        vs hx hdv hvarv
      convert hmain using 1 <;>
        simp [gaussianMovingWalkAffineMoment,
          gaussianMovingWalkSurvivalProbability,
          gaussianMovingKilledExpectation] <;> ring
  | cons u us ih =>
      have hdu0 : 0 ≤ u.2 := hdu u (by simp)
      have hdutail : ∀ step ∈ us, 0 ≤ step.2 := by
        intro step hstep
        exact hdu step (by simp [hstep])
      have hvarutail : ∀ step ∈ us,
          step.1 ≠ 0 ∧ Real.sqrt (step.1 : ℝ) ≤ 1 := by
        intro step hstep
        exact hvaru step (by simp [hstep])
      let X : ℝ := x + u.2
      let D : ℝ := (vs.map Prod.snd).sum
      have hX : 0 ≤ X := by dsimp only [X]; positivity
      have hD : 0 ≤ D := by
        dsimp only [D]
        apply List.sum_nonneg
        intro d hdmem
        obtain ⟨step, hstep, rfl⟩ := List.mem_map.mp hdmem
        exact hdv step hstep
      have hdappend : ∀ step ∈ us ++ vs, 0 ≤ step.2 := by
        simpa only [List.forall_mem_append] using ⟨hdutail, hdv⟩
      have hvarappend : ∀ step ∈ us ++ vs,
          step.1 ≠ 0 ∧ Real.sqrt (step.1 : ℝ) ≤ 1 := by
        simpa only [List.forall_mem_append] using ⟨hvarutail, hvarv⟩
      have hleftNonneg : 0 ≤ᵐ[(gaussianReal 0 u.1).restrict (Iic X)]
          fun z ↦ gaussianMovingWalkAffineMoment (us ++ vs) (X - z) := by
        exact (ae_restrict_mem measurableSet_Iic).mono fun z hz ↦
          gaussianMovingWalkAffineMoment_nonneg (us ++ vs)
            (sub_nonneg.mpr hz) hdappend
      have hle :
          (fun z ↦ gaussianMovingWalkAffineMoment (us ++ vs) (X - z))
            ≤ᵐ[(gaussianReal 0 u.1).restrict (Iic X)]
          fun z ↦ gaussianMovingWalkAffineMoment us (X - z) +
            D * gaussianMovingWalkSurvivalProbability us (X - z) := by
        exact (ae_restrict_mem measurableSet_Iic).mono fun z hz ↦ by
          simpa only [D] using ih (x := X - z) (sub_nonneg.mpr hz)
            hdutail hvarutail
      have hM : IntegrableOn
          (fun z ↦ gaussianMovingWalkAffineMoment us (X - z))
          (Iic X) (gaussianReal 0 u.1) := by
        have hmajor : IntegrableOn
            (fun z ↦ X - z + (us.map Prod.snd).sum + 2)
            (Iic X) (gaussianReal 0 u.1) := by
          have hfull : Integrable
              (fun z ↦ X - z + (us.map Prod.snd).sum + 2)
              (gaussianReal 0 u.1) := by
            have hfull' := ((integrable_const X).sub
              (integrable_id_gaussianReal_movingVariance u.1)).add
                (integrable_const ((us.map Prod.snd).sum + 2))
            convert hfull' using 1
            funext z
            simp only [Pi.add_apply, Pi.sub_apply]
            ring
          exact hfull.integrableOn
        refine hmajor.mono'
          ((measurable_gaussianMovingWalkAffineMoment us).comp
            (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
        exact (ae_restrict_mem measurableSet_Iic).mono fun z hz ↦ by
          have hnonneg := gaussianMovingWalkAffineMoment_nonneg us
            (sub_nonneg.mpr hz) hdutail
          rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
          exact gaussianMovingWalkAffineMoment_le_totalIncrement us
            (sub_nonneg.mpr hz) hdutail hvarutail
      have hP : IntegrableOn
          (fun z ↦ gaussianMovingWalkSurvivalProbability us (X - z))
          (Iic X) (gaussianReal 0 u.1) := by
        refine (integrable_const (1 : ℝ)).integrableOn.mono'
          ((measurable_gaussianMovingWalkSurvivalProbability us).comp
            (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
        exact Filter.Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg
            (gaussianMovingWalkSurvivalProbability_nonneg_le_one us
              (X - z)).1]
          exact (gaussianMovingWalkSurvivalProbability_nonneg_le_one us
            (X - z)).2
      have hDP : IntegrableOn
          (fun z ↦ D * gaussianMovingWalkSurvivalProbability us (X - z))
          (Iic X) (gaussianReal 0 u.1) := hP.const_mul D
      calc
        gaussianMovingWalkAffineMoment ((u :: us) ++ vs) x =
            ∫ z in Iic X,
              gaussianMovingWalkAffineMoment (us ++ vs) (X - z)
              ∂gaussianReal 0 u.1 := by rfl
        _ ≤ ∫ z in Iic X,
              (gaussianMovingWalkAffineMoment us (X - z) +
                D * gaussianMovingWalkSurvivalProbability us (X - z))
              ∂gaussianReal 0 u.1 :=
          integral_mono_of_nonneg hleftNonneg (hM.add hDP) hle
        _ = gaussianMovingWalkAffineMoment (u :: us) x +
              D * gaussianMovingWalkSurvivalProbability (u :: us) x := by
          rw [integral_add hM hDP, integral_const_mul]
          rfl
        _ = gaussianMovingWalkAffineMoment (u :: us) x +
              (vs.map Prod.snd).sum *
                gaussianMovingWalkSurvivalProbability (u :: us) x := by
          rfl

theorem integrable_gaussianMovingWalkTerminalDistance
    (steps : List GaussianMovingStep) (x : ℝ) :
    Integrable (gaussianMovingWalkTerminalDistance steps x)
      (gaussianMovingWalkMeasure steps) := by
  have heval (i : Fin steps.length) :
      Integrable (fun omega : Fin steps.length → ℝ ↦ omega i)
        (gaussianMovingWalkMeasure steps) := by
    unfold gaussianMovingWalkMeasure
    exact integrable_eval
      (integrable_id_gaussianReal_movingVariance (steps.get i).1)
  have hsum : Integrable (fun omega : Fin steps.length → ℝ ↦
      ∑ i, omega i) (gaussianMovingWalkMeasure steps) := by
    simpa only [Finset.sum_apply] using
      (integrable_finsetSum Finset.univ (fun i _hi ↦ heval i))
  unfold gaussianMovingWalkTerminalDistance
  exact (integrable_const (x + (steps.map Prod.snd).sum)).sub hsum



theorem gaussianMovingWalkSurvivalProbability_append_le_affine
    (us vs : List GaussianMovingStep) (hvne : vs ≠ [])
    {x : ℝ} (hx : 0 ≤ x)
    (hdu : ∀ step ∈ us, 0 ≤ step.2)
    (hdv : ∀ step ∈ vs, 0 ≤ step.2)
    (hlower : ∀ step ∈ vs, (1 / 4 : ℝ≥0) ≤ step.1)
    (hupper : ∀ step ∈ vs, Real.sqrt (step.1 : ℝ) ≤ 1) :
    gaussianMovingWalkSurvivalProbability (us ++ vs) x ≤
      (64 / Real.sqrt (vs.length : ℝ)) *
        (gaussianMovingWalkAffineMoment us x +
          (vs.map Prod.snd).sum *
            gaussianMovingWalkSurvivalProbability us x) := by
  let D : ℝ := (vs.map Prod.snd).sum
  let c : ℝ := 64 / Real.sqrt (vs.length : ℝ)
  have hD : 0 ≤ D := by
    dsimp only [D]
    apply List.sum_nonneg
    intro d hdmem
    obtain ⟨step, hstep, rfl⟩ := List.mem_map.mp hdmem
    exact hdv step hstep
  have hsqrt : 0 < Real.sqrt (vs.length : ℝ) := by
    apply Real.sqrt_pos.2
    exact_mod_cast List.length_pos_of_ne_nil hvne
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  rw [gaussianMovingWalkSurvivalProbability_append_eq_integralOn]
  have hleft : 0 ≤ᵐ[
      (gaussianMovingWalkMeasure us).restrict
        (gaussianMovingWalkSurvivalSet us x)]
      fun omega ↦ gaussianMovingWalkSurvivalProbability vs
        (gaussianMovingWalkTerminalDistance us x omega) := by
    exact Filter.Eventually.of_forall fun omega ↦
      (gaussianMovingWalkSurvivalProbability_nonneg_le_one vs _).1
  have hright : IntegrableOn
      (fun omega ↦ c *
        (gaussianMovingWalkTerminalDistance us x omega + 2 + D))
      (gaussianMovingWalkSurvivalSet us x)
      (gaussianMovingWalkMeasure us) := by
    exact (((integrable_gaussianMovingWalkTerminalDistance us x).add
      (integrable_const 2)).add (integrable_const D)).const_mul c |>.integrableOn
  have hpoint :
      (fun omega ↦ gaussianMovingWalkSurvivalProbability vs
          (gaussianMovingWalkTerminalDistance us x omega)) ≤ᵐ[
        (gaussianMovingWalkMeasure us).restrict
          (gaussianMovingWalkSurvivalSet us x)]
      fun omega ↦ c *
        (gaussianMovingWalkTerminalDistance us x omega + 2 + D) := by
    exact (ae_restrict_mem
      (measurableSet_gaussianMovingWalkSurvivalSet us x)).mono
        fun omega homega ↦ by
          have hterminal :=
            gaussianMovingWalkTerminalDistance_nonneg_of_survives
              us x omega hx hdu homega
          have htail := gaussianMovingWalkSurvivalProbability_le_flat
            vs hvne hterminal hdv hlower hupper
          dsimp only [c, D]
          convert htail using 1 <;> ring
  calc
    (∫ omega in gaussianMovingWalkSurvivalSet us x,
        gaussianMovingWalkSurvivalProbability vs
          (gaussianMovingWalkTerminalDistance us x omega)
        ∂gaussianMovingWalkMeasure us) ≤
        ∫ omega in gaussianMovingWalkSurvivalSet us x,
          c * (gaussianMovingWalkTerminalDistance us x omega + 2 + D)
          ∂gaussianMovingWalkMeasure us :=
      integral_mono_of_nonneg hleft hright hpoint
    _ = c * (gaussianMovingWalkAffineMoment us x +
          D * gaussianMovingWalkSurvivalProbability us x) := by
      rw [integral_const_mul]
      rw [show (fun omega ↦
          gaussianMovingWalkTerminalDistance us x omega + 2 + D) =
          (fun omega ↦ gaussianMovingWalkTerminalDistance us x omega + 2) +
            (fun _omega ↦ D) by funext omega; simp]
      change c * (∫ omega in gaussianMovingWalkSurvivalSet us x,
        (gaussianMovingWalkTerminalDistance us x omega + 2) + D
        ∂gaussianMovingWalkMeasure us) = _
      rw [integral_add]
      · rw [integralOn_gaussianMovingWalkSurvival_terminal_eq]
        rw [setIntegral_const]
        rw [← gaussianMovingWalkSurvivalProbability_eq_measureReal]
        simp only [smul_eq_mul]
        ring
      · exact ((integrable_gaussianMovingWalkTerminalDistance us x).add
          (integrable_const 2)).integrableOn
      · exact (integrable_const D).integrableOn
    _ = (64 / Real.sqrt (vs.length : ℝ)) *
        (gaussianMovingWalkAffineMoment us x +
          (vs.map Prod.snd).sum *
            gaussianMovingWalkSurvivalProbability us x) := by rfl




def harperPositiveLogIncrement (j : ℕ) : ℝ :=
  8 * Real.log ((j + 2 : ℕ) : ℝ) -
    8 * Real.log ((j + 1 : ℕ) : ℝ)

theorem harperPositiveLogIncrement_nonneg (j : ℕ) :
    0 ≤ harperPositiveLogIncrement j := by
  unfold harperPositiveLogIncrement
  have hlog : Real.log ((j + 1 : ℕ) : ℝ) ≤
      Real.log ((j + 2 : ℕ) : ℝ) := by
    apply Real.log_le_log
    · positivity
    · exact_mod_cast (by omega : j + 1 ≤ j + 2)
  linarith



def harperPositiveLogSteps (variance : ℕ → ℝ≥0)
    (start length : ℕ) : List GaussianMovingStep :=
  (List.range' start length).map
    (fun j ↦ (variance j, harperPositiveLogIncrement j))

@[simp] theorem harperPositiveLogSteps_length
    (variance : ℕ → ℝ≥0) (start length : ℕ) :
    (harperPositiveLogSteps variance start length).length = length := by
  simp [harperPositiveLogSteps]

@[simp] theorem harperPositiveLogSteps_zero
    (variance : ℕ → ℝ≥0) (start : ℕ) :
    harperPositiveLogSteps variance start 0 = [] := by
  simp [harperPositiveLogSteps]

theorem harperPositiveLogSteps_succ
    (variance : ℕ → ℝ≥0) (start length : ℕ) :
    harperPositiveLogSteps variance start (length + 1) =
      (variance start, harperPositiveLogIncrement start) ::
        harperPositiveLogSteps variance (start + 1) length := by
  simp [harperPositiveLogSteps, List.range'_succ]

theorem harperPositiveLogSteps_append
    (variance : ℕ → ℝ≥0) (start m n : ℕ) :
    harperPositiveLogSteps variance start (m + n) =
      harperPositiveLogSteps variance start m ++
        harperPositiveLogSteps variance (start + m) n := by
  unfold harperPositiveLogSteps
  rw [← List.map_append]
  have hr := List.range'_append
    (s := start) (m := m) (n := n) (step := 1)
  simpa only [one_mul] using congrArg
    (List.map (fun j ↦ (variance j, harperPositiveLogIncrement j))) hr.symm

theorem sum_harperPositiveLogSteps_snd
    (variance : ℕ → ℝ≥0) (start length : ℕ) :
    ((harperPositiveLogSteps variance start length).map Prod.snd).sum =
      8 * (Real.log ((start + length + 1 : ℕ) : ℝ) -
        Real.log ((start + 1 : ℕ) : ℝ)) := by
  induction length generalizing start with
  | zero => simp
  | succ length ih =>
      rw [harperPositiveLogSteps_succ]
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      unfold harperPositiveLogIncrement
      congr 1
      push_cast
      ring

theorem harperPositiveLogSteps_snd_nonneg
    (variance : ℕ → ℝ≥0) (start length : ℕ) :
    ∀ step ∈ harperPositiveLogSteps variance start length,
      0 ≤ step.2 := by
  intro step hstep
  unfold harperPositiveLogSteps at hstep
  obtain ⟨j, _hj, rfl⟩ := List.mem_map.mp hstep
  exact harperPositiveLogIncrement_nonneg j

theorem harperPositiveLogSteps_variance_bounds
    (variance : ℕ → ℝ≥0)
    (hlower : ∀ j, (1 / 4 : ℝ≥0) ≤ variance j)
    (hupper : ∀ j, variance j ≤ (1 : ℝ≥0))
    (start length : ℕ) :
    (∀ step ∈ harperPositiveLogSteps variance start length,
      (1 / 4 : ℝ≥0) ≤ step.1) ∧
    (∀ step ∈ harperPositiveLogSteps variance start length,
      step.1 ≤ (1 : ℝ≥0)) := by
  constructor <;> intro step hstep <;>
    unfold harperPositiveLogSteps at hstep <;>
    obtain ⟨j, _hj, rfl⟩ := List.mem_map.mp hstep
  · exact hlower j
  · exact hupper j

theorem harperPositiveLogSteps_variance_regular
    (variance : ℕ → ℝ≥0)
    (hlower : ∀ j, (1 / 4 : ℝ≥0) ≤ variance j)
    (hupper : ∀ j, variance j ≤ (1 : ℝ≥0))
    (start length : ℕ) :
    ∀ step ∈ harperPositiveLogSteps variance start length,
      step.1 ≠ 0 ∧ Real.sqrt (step.1 : ℝ) ≤ 1 := by
  intro step hstep
  have hb := harperPositiveLogSteps_variance_bounds
    variance hlower hupper start length
  constructor
  · intro hzero
    have := hb.1 step hstep
    rw [hzero] at this
    norm_num at this
  · apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · have hu : (step.1 : ℝ) ≤ (1 : ℝ) := by
        exact_mod_cast hb.2 step hstep
      linarith

private theorem real_log_two_le_one : Real.log (2 : ℝ) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  convert h using 1 <;> norm_num


theorem sum_harperPositiveLogSteps_snd_doubling_le
    (variance : ℕ → ℝ≥0) (m : ℕ) :
    ((harperPositiveLogSteps variance m m).map Prod.snd).sum ≤ 8 := by
  rw [sum_harperPositiveLogSteps_snd]
  have hnat : m + m + 1 ≤ 2 * (m + 1) := by omega
  have hcast : ((m + m + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  have hlog : Real.log ((m + m + 1 : ℕ) : ℝ) ≤
      Real.log ((2 : ℝ) * ((m + 1 : ℕ) : ℝ)) :=
    Real.log_le_log (by positivity) hcast
  rw [Real.log_mul (by norm_num) (by positivity)] at hlog
  nlinarith [real_log_two_le_one]



theorem sum_harperPositiveLogSteps_snd_quadruping_le
    (variance : ℕ → ℝ≥0) (start length : ℕ)
    (hlength : length ≤ 3 * start + 3) :
    ((harperPositiveLogSteps variance start length).map Prod.snd).sum ≤ 24 := by
  rw [sum_harperPositiveLogSteps_snd]
  have hnat : start + length + 1 ≤ 4 * (start + 1) := by omega
  have hcast : ((start + length + 1 : ℕ) : ℝ) ≤
      (4 : ℝ) * ((start + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  have hlog : Real.log ((start + length + 1 : ℕ) : ℝ) ≤
      Real.log ((4 : ℝ) * ((start + 1 : ℕ) : ℝ)) :=
    Real.log_le_log (by positivity) hcast
  rw [Real.log_mul (by norm_num) (by positivity)] at hlog
  have hlog4 := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < 4 by norm_num)
  norm_num at hlog4
  nlinarith

theorem sum_harperPositiveLogSteps_snd_pow_two_le
    (variance : ℕ → ℝ≥0) (k : ℕ) :
    ((harperPositiveLogSteps variance 0 (2 ^ k)).map Prod.snd).sum ≤
      8 * (k + 1 : ℕ) := by
  rw [sum_harperPositiveLogSteps_snd]
  simp only [zero_add, Nat.cast_add, Nat.cast_one, Real.log_one, sub_zero]
  have hnat : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
    rw [pow_succ]
    have hmpos : 0 < 2 ^ k := pow_pos (by norm_num : (0 : ℕ) < 2) k
    omega
  have hcast : (((2 ^ k + 1 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (k + 1) := by
    exact_mod_cast hnat
  have hlog : Real.log (((2 ^ k + 1 : ℕ) : ℝ)) ≤
      Real.log ((2 : ℝ) ^ (k + 1)) :=
    Real.log_le_log (by positivity) hcast
  rw [Real.log_pow] at hlog
  have hk0 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left real_log_two_le_one hk0
  have hlog' : Real.log (((2 ^ k : ℕ) : ℝ) + 1) ≤
      (k : ℝ) + 1 := by
    calc
      Real.log (((2 ^ k : ℕ) : ℝ) + 1) =
          Real.log (((2 ^ k + 1 : ℕ) : ℝ)) := by push_cast; rfl
      _ ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 := hlog
      _ ≤ ((k + 1 : ℕ) : ℝ) * 1 := hmul
      _ = (k : ℝ) + 1 := by push_cast; ring
  nlinarith

private theorem one_div_sqrt_two_pow_le_four_fifths_pow (k : ℕ) :
    1 / Real.sqrt (((2 ^ k : ℕ) : ℝ)) ≤ (4 / 5 : ℝ) ^ k := by
  have hbase : (0 : ℝ) ≤ (5 / 4 : ℝ) ^ k := by positivity
  have hrad : (0 : ℝ) ≤ (((2 ^ k : ℕ) : ℝ)) := by positivity
  have hsq : ((5 / 4 : ℝ) ^ k) ^ 2 ≤
      (((2 ^ k : ℕ) : ℝ)) := by
    calc
      ((5 / 4 : ℝ) ^ k) ^ 2 = (25 / 16 : ℝ) ^ k := by
        rw [pow_two, ← mul_pow]
        congr 1
        norm_num
      _ ≤ (2 : ℝ) ^ k :=
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 25 / 16)
          (by norm_num : (25 / 16 : ℝ) ≤ 2) k
      _ = (((2 ^ k : ℕ) : ℝ)) := by norm_num
  have hsqrt : (5 / 4 : ℝ) ^ k ≤
      Real.sqrt (((2 ^ k : ℕ) : ℝ)) :=
    (Real.le_sqrt hbase hrad).2 hsq
  have hdiv := one_div_le_one_div_of_le
    (by positivity : (0 : ℝ) < (5 / 4 : ℝ) ^ k) hsqrt
  calc
    1 / Real.sqrt (((2 ^ k : ℕ) : ℝ)) ≤
        1 / ((5 / 4 : ℝ) ^ k) := hdiv
    _ = (4 / 5 : ℝ) ^ k := by
      rw [one_div, ← inv_pow]
      congr 1
      norm_num

private theorem natSucc_mul_four_fifths_pow_le (k : ℕ) :
    (((k + 1 : ℕ) : ℝ)) * (4 / 5 : ℝ) ^ k ≤
      8 * (9 / 10 : ℝ) ^ k := by
  have hbern := one_add_mul_le_pow
    (a := (1 / 8 : ℝ)) (by norm_num : (-2 : ℝ) ≤ 1 / 8) k
  have hk : (((k + 1 : ℕ) : ℝ)) ≤
      8 * (9 / 8 : ℝ) ^ k := by
    push_cast
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hk
    (show 0 ≤ (4 / 5 : ℝ) ^ k by positivity)
  calc
    (((k + 1 : ℕ) : ℝ)) * (4 / 5 : ℝ) ^ k ≤
        (8 * (9 / 8 : ℝ) ^ k) * (4 / 5 : ℝ) ^ k := hmul
    _ = 8 * (9 / 10 : ℝ) ^ k := by
      rw [mul_assoc, ← mul_pow]
      norm_num

private theorem sum_nine_tenths_pow_le_sub (k : ℕ) :
    ∑ j ∈ Finset.range k, (9 / 10 : ℝ) ^ j ≤
      10 * (1 - (9 / 10 : ℝ) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      calc
        (∑ j ∈ Finset.range k, (9 / 10 : ℝ) ^ j) +
            (9 / 10 : ℝ) ^ k ≤
            10 * (1 - (9 / 10 : ℝ) ^ k) +
              (9 / 10 : ℝ) ^ k := by nlinarith [ih]
        _ = 10 * (1 - (9 / 10 : ℝ) ^ (k + 1)) := by
          rw [pow_succ]
          ring

private theorem sum_nine_tenths_pow_le (k : ℕ) :
    ∑ j ∈ Finset.range k, (9 / 10 : ℝ) ^ j ≤ 10 := by
  have h := sum_nine_tenths_pow_le_sub k
  have hp : 0 ≤ (9 / 10 : ℝ) ^ k := by positivity
  linarith

private theorem dyadic_log_ballot_summand_le
    {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (x + 8 * ((k + 1 : ℕ) : ℝ) + 2) /
        Real.sqrt (((2 ^ k : ℕ) : ℝ)) ≤
      (x + 66) * (9 / 10 : ℝ) ^ k := by
  have hnum : 0 ≤ x + 8 * ((k + 1 : ℕ) : ℝ) + 2 := by positivity
  have hinv := one_div_sqrt_two_pow_le_four_fifths_pow k
  have hfirst := mul_le_mul_of_nonneg_left hinv hnum
  have hbase : (4 / 5 : ℝ) ^ k ≤ (9 / 10 : ℝ) ^ k :=
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 5)
      (by norm_num : (4 / 5 : ℝ) ≤ 9 / 10) k
  have hxbase := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ x + 2)
  have hkbase := natSucc_mul_four_fifths_pow_le k
  calc
    (x + 8 * ((k + 1 : ℕ) : ℝ) + 2) /
        Real.sqrt (((2 ^ k : ℕ) : ℝ)) =
        (x + 8 * ((k + 1 : ℕ) : ℝ) + 2) *
          (1 / Real.sqrt (((2 ^ k : ℕ) : ℝ))) := by ring
    _ ≤ (x + 8 * ((k + 1 : ℕ) : ℝ) + 2) *
          (4 / 5 : ℝ) ^ k := hfirst
    _ = (x + 2) * (4 / 5 : ℝ) ^ k +
          8 * (((k + 1 : ℕ) : ℝ) * (4 / 5 : ℝ) ^ k) := by ring
    _ ≤ (x + 2) * (9 / 10 : ℝ) ^ k +
          8 * (8 * (9 / 10 : ℝ) ^ k) := by gcongr
    _ = (x + 66) * (9 / 10 : ℝ) ^ k := by ring

private theorem sum_dyadic_log_ballot_summand_le
    {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    ∑ j ∈ Finset.range k,
        (x + 8 * ((j + 1 : ℕ) : ℝ) + 2) /
          Real.sqrt (((2 ^ j : ℕ) : ℝ)) ≤
      10 * (x + 66) := by
  calc
    (∑ j ∈ Finset.range k,
        (x + 8 * ((j + 1 : ℕ) : ℝ) + 2) /
          Real.sqrt (((2 ^ j : ℕ) : ℝ))) ≤
        ∑ j ∈ Finset.range k,
          (x + 66) * (9 / 10 : ℝ) ^ j := by
      apply Finset.sum_le_sum
      intro j hj
      exact dyadic_log_ballot_summand_le hx j
    _ = (x + 66) *
        (∑ j ∈ Finset.range k, (9 / 10 : ℝ) ^ j) := by
      rw [Finset.mul_sum]
    _ ≤ (x + 66) * 10 := by
      exact mul_le_mul_of_nonneg_left (sum_nine_tenths_pow_le k) (by linarith)
    _ = 10 * (x + 66) := by ring



theorem harperPositiveLogSteps_affineMoment_pow_two_le_sum
    (variance : ℕ → ℝ≥0)
    (hlower : ∀ j, (1 / 4 : ℝ≥0) ≤ variance j)
    (hupper : ∀ j, variance j ≤ (1 : ℝ≥0))
    {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    gaussianMovingWalkAffineMoment
        (harperPositiveLogSteps variance 0 (2 ^ k)) x ≤
      x + 10 + 512 *
        (∑ j ∈ Finset.range k,
          (x + 8 * ((j + 1 : ℕ) : ℝ) + 2) /
            Real.sqrt (((2 ^ j : ℕ) : ℝ))) := by
  induction k with
  | zero =>
      have hmain := gaussianMovingWalkAffineMoment_le_totalIncrement
        (harperPositiveLogSteps variance 0 (2 ^ 0)) hx
        (harperPositiveLogSteps_snd_nonneg variance 0 (2 ^ 0))
        (harperPositiveLogSteps_variance_regular
          variance hlower hupper 0 (2 ^ 0))
      have hsum := sum_harperPositiveLogSteps_snd_pow_two_le variance 0
      norm_num at hmain hsum ⊢
      linarith
  | succ k ih =>
      let m : ℕ := 2 ^ k
      let us := harperPositiveLogSteps variance 0 m
      let vs := harperPositiveLogSteps variance m m
      have hmpos : 0 < m := by dsimp only [m]; positivity
      have husne : us ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        simp only [us, harperPositiveLogSteps_length, List.length_nil] at hlen
        omega
      have hdus := harperPositiveLogSteps_snd_nonneg variance 0 m
      have hdvs := harperPositiveLogSteps_snd_nonneg variance m m
      have hregus := harperPositiveLogSteps_variance_regular
        variance hlower hupper 0 m
      have hregvs := harperPositiveLogSteps_variance_regular
        variance hlower hupper m m
      have hbvs := harperPositiveLogSteps_variance_bounds
        variance hlower hupper m m
      have hsplit : harperPositiveLogSteps variance 0 (2 ^ (k + 1)) =
          us ++ vs := by
        rw [show 2 ^ (k + 1) = m + m by
          dsimp only [m]; rw [pow_succ]; omega]
        simpa only [us, vs, zero_add] using
          harperPositiveLogSteps_append variance 0 m m
      have happ := gaussianMovingWalkAffineMoment_append_le
        us vs hx hdus hdvs hregus hregvs
      have hD : (vs.map Prod.snd).sum ≤ 8 := by
        exact sum_harperPositiveLogSteps_snd_doubling_le variance m
      have hD0 : 0 ≤ (vs.map Prod.snd).sum := by
        apply List.sum_nonneg
        intro d hdmem
        obtain ⟨step, hstep, rfl⟩ := List.mem_map.mp hdmem
        exact hdvs step hstep
      have hP0 := gaussianMovingWalkSurvivalProbability_le_flat
        us husne hx hdus
        (harperPositiveLogSteps_variance_bounds
          variance hlower hupper 0 m).1
        (fun step hstep ↦
          (harperPositiveLogSteps_variance_regular
            variance hlower hupper 0 m step hstep).2)
      have hsumus : (us.map Prod.snd).sum ≤
          8 * ((k + 1 : ℕ) : ℝ) := by
        simpa only [us, m] using
          sum_harperPositiveLogSteps_snd_pow_two_le variance k
      have hsqrt0 : 0 ≤ Real.sqrt ((m : ℕ) : ℝ) := Real.sqrt_nonneg _
      have hP : gaussianMovingWalkSurvivalProbability us x ≤
          64 * (x + 8 * ((k + 1 : ℕ) : ℝ) + 2) /
            Real.sqrt (((2 ^ k : ℕ) : ℝ)) := by
        calc
          gaussianMovingWalkSurvivalProbability us x ≤
              64 * (x + (us.map Prod.snd).sum + 2) /
                Real.sqrt (us.length : ℝ) := hP0
          _ ≤ 64 * (x + 8 * ((k + 1 : ℕ) : ℝ) + 2) /
                Real.sqrt (us.length : ℝ) := by
            apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
            gcongr
          _ = 64 * (x + 8 * ((k + 1 : ℕ) : ℝ) + 2) /
                Real.sqrt (((2 ^ k : ℕ) : ℝ)) := by
            simp only [us, harperPositiveLogSteps_length, m]
      have hPnonneg :=
        (gaussianMovingWalkSurvivalProbability_nonneg_le_one us x).1
      have hincrement :
          (vs.map Prod.snd).sum *
              gaussianMovingWalkSurvivalProbability us x ≤
            512 * ((x + 8 * ((k + 1 : ℕ) : ℝ) + 2) /
              Real.sqrt (((2 ^ k : ℕ) : ℝ))) := by
        calc
          (vs.map Prod.snd).sum *
              gaussianMovingWalkSurvivalProbability us x ≤
              8 * gaussianMovingWalkSurvivalProbability us x :=
            mul_le_mul_of_nonneg_right hD hPnonneg
          _ ≤ 8 * (64 * (x + 8 * ((k + 1 : ℕ) : ℝ) + 2) /
                Real.sqrt (((2 ^ k : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hP (by norm_num)
          _ = 512 * ((x + 8 * ((k + 1 : ℕ) : ℝ) + 2) /
                Real.sqrt (((2 ^ k : ℕ) : ℝ))) := by ring
      rw [hsplit]
      calc
        gaussianMovingWalkAffineMoment (us ++ vs) x ≤
            gaussianMovingWalkAffineMoment us x +
              (vs.map Prod.snd).sum *
                gaussianMovingWalkSurvivalProbability us x := happ
        _ ≤ (x + 10 + 512 *
              (∑ j ∈ Finset.range k,
                (x + 8 * ((j + 1 : ℕ) : ℝ) + 2) /
                  Real.sqrt (((2 ^ j : ℕ) : ℝ)))) +
              512 * ((x + 8 * ((k + 1 : ℕ) : ℝ) + 2) /
                Real.sqrt (((2 ^ k : ℕ) : ℝ))) := by
          gcongr
        _ = x + 10 + 512 *
              (∑ j ∈ Finset.range (k + 1),
                (x + 8 * ((j + 1 : ℕ) : ℝ) + 2) /
                  Real.sqrt (((2 ^ j : ℕ) : ℝ))) := by
          rw [Finset.sum_range_succ]
          ring

theorem harperPositiveLogSteps_affineMoment_pow_two_le
    (variance : ℕ → ℝ≥0)
    (hlower : ∀ j, (1 / 4 : ℝ≥0) ≤ variance j)
    (hupper : ∀ j, variance j ≤ (1 : ℝ≥0))
    {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    gaussianMovingWalkAffineMoment
        (harperPositiveLogSteps variance 0 (2 ^ k)) x ≤
      338000 * (x + 1) := by
  have hmain := harperPositiveLogSteps_affineMoment_pow_two_le_sum
    variance hlower hupper hx k
  have hsum := sum_dyadic_log_ballot_summand_le hx k
  have hsum0 : 0 ≤
      ∑ j ∈ Finset.range k,
        (x + 8 * ((j + 1 : ℕ) : ℝ) + 2) /
          Real.sqrt (((2 ^ j : ℕ) : ℝ)) := by
    apply Finset.sum_nonneg
    intro j hj
    positivity
  calc
    gaussianMovingWalkAffineMoment
        (harperPositiveLogSteps variance 0 (2 ^ k)) x ≤
        x + 10 + 512 *
          (∑ j ∈ Finset.range k,
            (x + 8 * ((j + 1 : ℕ) : ℝ) + 2) /
              Real.sqrt (((2 ^ j : ℕ) : ℝ))) := hmain
    _ ≤ x + 10 + 512 * (10 * (x + 66)) := by gcongr
    _ ≤ 338000 * (x + 1) := by nlinarith



theorem harperPositiveLogSteps_probability_le
    (variance : ℕ → ℝ≥0)
    (hlower : ∀ j, (1 / 4 : ℝ≥0) ≤ variance j)
    (hupper : ∀ j, variance j ≤ (1 : ℝ≥0))
    (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    gaussianMovingWalkSurvivalProbability
        (harperPositiveLogSteps variance 0 n) x ≤
      44000000 * (x + 1) / Real.sqrt (n : ℝ) := by
  by_cases hn1 : n = 1
  · subst n
    have hP := (gaussianMovingWalkSurvivalProbability_nonneg_le_one
      (harperPositiveLogSteps variance 0 1) x).2
    norm_num
    nlinarith
  · have hn2 : 2 ≤ n := by omega
    let k : ℕ := Nat.log 2 n
    have hk1 : 1 ≤ k := by
      dsimp only [k]
      exact Nat.le_log_of_pow_le Nat.one_lt_two hn2
    let m : ℕ := 2 ^ (k - 1)
    let ell : ℕ := n - m
    have hmpos : 0 < m := by dsimp only [m]; positivity
    have hpowLower : 2 ^ k ≤ n := by
      dsimp only [k]
      exact Nat.pow_log_le_self 2 (by omega)
    have htwom : 2 * m = 2 ^ k := by
      dsimp only [m]
      calc
        2 * 2 ^ (k - 1) = 2 ^ (k - 1) * 2 := by omega
        _ = 2 ^ ((k - 1) + 1) := (pow_succ 2 (k - 1)).symm
        _ = 2 ^ k := by congr 1; omega
    have hmle : m ≤ n := by omega
    have hm_lt_n : m < n := by omega
    have hellpos : 0 < ell := by dsimp only [ell]; omega
    have hellne : harperPositiveLogSteps variance m ell ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [harperPositiveLogSteps_length, List.length_nil] at hlen
      omega
    have hpowUpper0 := Nat.lt_pow_succ_log_self Nat.one_lt_two n
    have hpowUpper : n < 4 * m := by
      have heq : 2 ^ (Nat.log 2 n).succ = 4 * m := by
        change 2 ^ (k + 1) = 4 * m
        dsimp only [m]
        rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
        norm_num [Nat.mul_comm]
      rwa [heq] at hpowUpper0
    have hell_le : ell ≤ 3 * m + 3 := by dsimp only [ell]; omega
    have hn_le_twoell : n ≤ 2 * ell := by dsimp only [ell]; omega
    let us := harperPositiveLogSteps variance 0 m
    let vs := harperPositiveLogSteps variance m ell
    have hsplit : harperPositiveLogSteps variance 0 n = us ++ vs := by
      rw [show n = m + ell by dsimp only [ell]; omega]
      simpa only [us, vs, zero_add] using
        harperPositiveLogSteps_append variance 0 m ell
    have hdus := harperPositiveLogSteps_snd_nonneg variance 0 m
    have hdvs := harperPositiveLogSteps_snd_nonneg variance m ell
    have hbvs := harperPositiveLogSteps_variance_bounds
      variance hlower hupper m ell
    have hlast := gaussianMovingWalkSurvivalProbability_append_le_affine
      us vs (by simpa only [vs] using hellne) hx hdus hdvs hbvs.1
        (fun step hstep ↦
          (harperPositiveLogSteps_variance_regular
            variance hlower hupper m ell step hstep).2)
    have hM : gaussianMovingWalkAffineMoment us x ≤
        338000 * (x + 1) := by
      simpa only [us, m] using
        harperPositiveLogSteps_affineMoment_pow_two_le
          variance hlower hupper hx (k - 1)
    have hD : (vs.map Prod.snd).sum ≤ 24 := by
      simpa only [vs] using
        sum_harperPositiveLogSteps_snd_quadruping_le
          variance m ell hell_le
    have hP0 :=
      (gaussianMovingWalkSurvivalProbability_nonneg_le_one us x).1
    have hP1 :=
      (gaussianMovingWalkSurvivalProbability_nonneg_le_one us x).2
    have hD0 : 0 ≤ (vs.map Prod.snd).sum := by
      apply List.sum_nonneg
      intro d hdmem
      obtain ⟨step, hstep, rfl⟩ := List.mem_map.mp hdmem
      exact hdvs step hstep
    have hinner0 : 0 ≤ gaussianMovingWalkAffineMoment us x +
        (vs.map Prod.snd).sum *
          gaussianMovingWalkSurvivalProbability us x := by
      exact add_nonneg
        (gaussianMovingWalkAffineMoment_nonneg us hx hdus)
        (mul_nonneg hD0 hP0)
    have hinner : gaussianMovingWalkAffineMoment us x +
          (vs.map Prod.snd).sum *
            gaussianMovingWalkSurvivalProbability us x ≤
        338024 * (x + 1) := by
      calc
        gaussianMovingWalkAffineMoment us x +
            (vs.map Prod.snd).sum *
              gaussianMovingWalkSurvivalProbability us x ≤
            338000 * (x + 1) + 24 * 1 := by gcongr
        _ ≤ 338024 * (x + 1) := by nlinarith
    have hsqrtnpos : 0 < Real.sqrt (n : ℝ) := by
      apply Real.sqrt_pos.2
      exact_mod_cast hn
    have hsqrtellpos : 0 < Real.sqrt (ell : ℝ) := by
      apply Real.sqrt_pos.2
      exact_mod_cast hellpos
    have hsqrtcomp : Real.sqrt (n : ℝ) ≤
        2 * Real.sqrt (ell : ℝ) := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).1
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ))]
      rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (ell : ℝ))]
      norm_num
      exact_mod_cast (hn_le_twoell.trans (by omega : 2 * ell ≤ 4 * ell))
    have hinvcomp : 1 / Real.sqrt (ell : ℝ) ≤
        2 / Real.sqrt (n : ℝ) := by
      have hrecip := one_div_le_one_div_of_le hsqrtnpos hsqrtcomp
      calc
        1 / Real.sqrt (ell : ℝ) =
            2 * (1 / (2 * Real.sqrt (ell : ℝ))) := by
          field_simp
        _ ≤ 2 * (1 / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hrecip (by norm_num)
        _ = 2 / Real.sqrt (n : ℝ) := by ring
    rw [hsplit]
    calc
      gaussianMovingWalkSurvivalProbability (us ++ vs) x ≤
          (64 / Real.sqrt (vs.length : ℝ)) *
            (gaussianMovingWalkAffineMoment us x +
              (vs.map Prod.snd).sum *
                gaussianMovingWalkSurvivalProbability us x) := hlast
      _ = (64 * (1 / Real.sqrt (ell : ℝ))) *
            (gaussianMovingWalkAffineMoment us x +
              (vs.map Prod.snd).sum *
                gaussianMovingWalkSurvivalProbability us x) := by
        simp only [vs, harperPositiveLogSteps_length]
        ring
      _ ≤ (64 * (2 / Real.sqrt (n : ℝ))) *
            (gaussianMovingWalkAffineMoment us x +
              (vs.map Prod.snd).sum *
                gaussianMovingWalkSurvivalProbability us x) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hinvcomp (by norm_num)) hinner0
      _ ≤ (64 * (2 / Real.sqrt (n : ℝ))) *
            (338024 * (x + 1)) := by
        exact mul_le_mul_of_nonneg_left hinner (by positivity)
      _ ≤ 44000000 * (x + 1) / Real.sqrt (n : ℝ) := by
        have hx1 : 0 ≤ x + 1 := by linarith
        field_simp
        nlinarith



def gaussianMovingWalkAbsoluteBarrier
    (steps : List GaussianMovingStep) (B : ℝ) : Fin steps.length → ℝ :=
  fun i ↦ B + ((steps.take (i.val + 1)).map Prod.snd).sum

@[simp] theorem gaussianMovingWalkAbsoluteBarrier_cons_zero
    (step : GaussianMovingStep) (steps : List GaussianMovingStep) (B : ℝ) :
    gaussianMovingWalkAbsoluteBarrier (step :: steps) B 0 = B + step.2 := by
  simp [gaussianMovingWalkAbsoluteBarrier]

@[simp] theorem gaussianMovingWalkAbsoluteBarrier_cons_succ
    (step : GaussianMovingStep) (steps : List GaussianMovingStep) (B : ℝ)
    (i : Fin steps.length) :
    gaussianMovingWalkAbsoluteBarrier (step :: steps) B i.succ =
      gaussianMovingWalkAbsoluteBarrier steps (B + step.2) i := by
  simp [gaussianMovingWalkAbsoluteBarrier, List.take_succ_cons]
  ring



theorem gaussianMovingWalkSurvives_iff_absoluteBarrier
    (steps : List GaussianMovingStep) (s x : ℝ)
    (omega : Fin steps.length → ℝ) :
    gaussianMovingWalkSurvives steps x omega ↔
      gaussianWalkTimeBarrierSurvives steps.length s
        (gaussianMovingWalkAbsoluteBarrier steps (s + x)) omega := by
  induction steps generalizing s x with
  | nil =>
      simp [gaussianMovingWalkSurvives, gaussianWalkTimeBarrierSurvives]
  | cons step steps ih =>
      simp only [List.length_cons, gaussianMovingWalkSurvives,
        gaussianWalkTimeBarrierSurvives,
        gaussianMovingWalkAbsoluteBarrier_cons_zero,
        gaussianMovingWalkAbsoluteBarrier_cons_succ]
      rw [ih (s + omega 0) (x + step.2 - omega 0)]
      constructor <;> rintro ⟨hfirst, htail⟩
      · constructor
        · linarith
        · convert htail using 1 <;> ring
      · constructor
        · linarith
        · convert htail using 1 <;> ring

theorem harperPositiveLogSteps_take
    (variance : ℕ → ℝ≥0) (start length k : ℕ) (hk : k ≤ length) :
    (harperPositiveLogSteps variance start length).take k =
      harperPositiveLogSteps variance start k := by
  have hsplit :
      harperPositiveLogSteps variance start length =
        harperPositiveLogSteps variance start k ++
          harperPositiveLogSteps variance (start + k) (length - k) := by
    have happ := harperPositiveLogSteps_append variance start k (length - k)
    simpa only [Nat.add_sub_of_le hk] using happ
  rw [hsplit]
  simpa only [harperPositiveLogSteps_length] using
    (List.take_left (l₁ := harperPositiveLogSteps variance start k)
      (l₂ := harperPositiveLogSteps variance (start + k) (length - k)))

theorem harperPositiveLogSteps_absoluteBarrier
    (variance : ℕ → ℝ≥0) (start length : ℕ) (s x : ℝ)
    (i : Fin (harperPositiveLogSteps variance start length).length) :
    gaussianMovingWalkAbsoluteBarrier
        (harperPositiveLogSteps variance start length) (s + x) i =
      s + x + 8 *
        (Real.log ((start + i.val + 2 : ℕ) : ℝ) -
          Real.log ((start + 1 : ℕ) : ℝ)) := by
  unfold gaussianMovingWalkAbsoluteBarrier
  rw [harperPositiveLogSteps_take variance start length (i.val + 1)]
  · rw [sum_harperPositiveLogSteps_snd]
    congr 2
  · simpa only [harperPositiveLogSteps_length, Nat.add_one_le_iff] using i.isLt

theorem harperPositiveLogSteps_survives_iff_timeBarrier
    (variance : ℕ → ℝ≥0) (start n : ℕ) (s x : ℝ)
    (omega : Fin n → ℝ) :
    gaussianMovingWalkSurvives
        (harperPositiveLogSteps variance start n) x
        (fun i ↦ omega
          (finCongr (harperPositiveLogSteps_length variance start n) i)) ↔
      gaussianWalkTimeBarrierSurvives n s
        (fun i ↦ s + x + 8 *
          (Real.log ((start + i.val + 2 : ℕ) : ℝ) -
            Real.log ((start + 1 : ℕ) : ℝ))) omega := by
  rw [gaussianMovingWalkSurvives_iff_absoluteBarrier]
  let hlen := harperPositiveLogSteps_length variance start n
  let b := gaussianMovingWalkAbsoluteBarrier
    (harperPositiveLogSteps variance start n) (s + x)
  let eta : Fin (harperPositiveLogSteps variance start n).length → ℝ :=
    fun i ↦ omega (finCongr hlen i)
  have hreindex := gaussianWalkTimeBarrierSurvives_reindex_finCongr
    hlen s b eta
  rw [← hreindex]
  have hb : (fun j ↦ b ((finCongr hlen).symm j)) =
      (fun i ↦ s + x + 8 *
        (Real.log ((start + i.val + 2 : ℕ) : ℝ) -
          Real.log ((start + 1 : ℕ) : ℝ))) := by
    funext i
    simp only [b]
    rw [harperPositiveLogSteps_absoluteBarrier]
    simp only [finCongr_symm_apply_coe]
  have heta : (fun j ↦ eta ((finCongr hlen).symm j)) = omega := by
    funext i
    simp [eta, hlen]
  rw [hb, heta]



def harperExtendFinVariance {n : ℕ} (variance : Fin n → ℝ≥0) : ℕ → ℝ≥0 :=
  fun j ↦ if hj : j < n then variance ⟨j, hj⟩ else 1 / 4

@[simp] theorem harperExtendFinVariance_apply_fin
    {n : ℕ} (variance : Fin n → ℝ≥0) (i : Fin n) :
    harperExtendFinVariance variance i.val = variance i := by
  simp only [harperExtendFinVariance, dif_pos i.isLt]



theorem gaussianVarianceWalk_quarter_one_positiveLogBarrier_probability_le_fin
    (n : ℕ) (hn : 0 < n) (variance : Fin n → ℝ≥0)
    {x : ℝ} (hx : 0 ≤ x)
    (hlower : ∀ i, (1 / 4 : ℝ≥0) ≤ variance i)
    (hupper : ∀ i, variance i ≤ (1 : ℝ≥0)) :
    (Measure.pi (fun i : Fin n ↦ gaussianReal 0 (variance i))).real
        (gaussianWalkTimeBarrierSet n 0
          (fun i ↦ x + 8 * Real.log ((i.val + 2 : ℕ) : ℝ))) ≤
      44000000 * (x + 1) / Real.sqrt (n : ℝ) := by
  let varianceNat := harperExtendFinVariance variance
  let steps := harperPositiveLogSteps varianceNat 0 n
  have hlowerNat : ∀ j, (1 / 4 : ℝ≥0) ≤ varianceNat j := by
    intro j
    by_cases hj : j < n
    · simpa only [varianceNat, harperExtendFinVariance, dif_pos hj] using
        hlower ⟨j, hj⟩
    · simp [varianceNat, harperExtendFinVariance, hj]
  have hupperNat : ∀ j, varianceNat j ≤ (1 : ℝ≥0) := by
    intro j
    by_cases hj : j < n
    · simpa only [varianceNat, harperExtendFinVariance, dif_pos hj] using
        hupper ⟨j, hj⟩
    · simp [varianceNat, harperExtendFinVariance, hj]
  have hmain := harperPositiveLogSteps_probability_le
    varianceNat hlowerNat hupperNat n hn hx
  rw [gaussianMovingWalkSurvivalProbability_eq_measureReal] at hmain
  have hlen : steps.length = n := by
    simp only [steps, harperPositiveLogSteps_length]
  let e : Fin steps.length ≃ Fin n := finCongr hlen
  let E : (Fin steps.length → ℝ) ≃ᵐ (Fin n → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e
  have hcoord (i : Fin steps.length) : (steps.get i).1 = variance (e i) := by
    rw [List.get_eq_getElem]
    simp only [steps, harperPositiveLogSteps, List.getElem_map,
      List.getElem_range', zero_add, one_mul, varianceNat]
    change harperExtendFinVariance variance (e i).val = variance (e i)
    exact harperExtendFinVariance_apply_fin variance (e i)
  have hsource : gaussianMovingWalkMeasure steps =
      Measure.pi (fun i : Fin steps.length ↦
        gaussianReal 0 (variance (e i))) := by
    unfold gaussianMovingWalkMeasure
    congr 1
    funext i
    rw [hcoord]
  have hmp := measurePreserving_piCongrLeft
    (μ := fun i : Fin n ↦ gaussianReal 0 (variance i)) e
  have hE (omega : Fin steps.length → ℝ) :
      E omega = fun j ↦ omega (e.symm j) := by
    funext j
    obtain ⟨i, rfl⟩ := e.surjective j
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) e)
      omega (e i) = omega i
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin n ↦ ℝ) e omega i
  have hpre : E ⁻¹' gaussianWalkTimeBarrierSet n 0
        (fun i ↦ x + 8 * Real.log ((i.val + 2 : ℕ) : ℝ)) =
      gaussianMovingWalkSurvivalSet steps x := by
    ext omega
    simp only [Set.mem_preimage, gaussianWalkTimeBarrierSet,
      gaussianMovingWalkSurvivalSet, mem_setOf_eq]
    rw [hE]
    have hbridge := harperPositiveLogSteps_survives_iff_timeBarrier
      varianceNat 0 n 0 x (fun j ↦ omega (e.symm j))
    norm_num only [Nat.cast_one, Real.log_one, sub_zero] at hbridge
    simpa only [steps, e, zero_add, Nat.zero_add,
      Equiv.symm_apply_apply] using hbridge.symm
  have htransport :
      (Measure.pi (fun i : Fin n ↦ gaussianReal 0 (variance i))).real
          (gaussianWalkTimeBarrierSet n 0
            (fun i ↦ x + 8 * Real.log ((i.val + 2 : ℕ) : ℝ))) =
        (gaussianMovingWalkMeasure steps).real
          (gaussianMovingWalkSurvivalSet steps x) := by
    rw [← hmp.map_eq]
    rw [map_measureReal_apply E.measurable
      (measurableSet_gaussianWalkTimeBarrierSet n 0 _)]
    rw [hpre, hsource]
  rw [htransport]
  simpa only [steps] using hmain




end
end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceGrowingHeight.lean.
section

open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace Erdos.Problem1144

noncomputable section











def candidateCovarianceHeightWindow (start : ℕ) : ℝ :=
  Real.exp ((Real.log (Problem520.harperBlockEndpoint start : ℝ)) ^ ((1 : ℝ) / 20))

private theorem eventually_weighted_theta_scalar_le {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      Real.exp (L ^ ((1 : ℝ) / 20)) *
        (C * Real.exp (-c * L ^ ((1 : ℝ) / 10)) + 4 * L / Real.exp (L / 2)) ≤
      (C + 1) / L ^ 2 := by
  have hfirst := candidate_tendsto_rpow_mul_exp_rpow_sub (2 : ℝ)
    (a := (1 : ℝ) / 10) (ν := (1 : ℝ) / 20) (by norm_num) (by norm_num) hc
  have hsecond := (candidate_tendsto_rpow_mul_exp_rpow_sub (3 : ℝ)
    (a := (1 : ℝ)) (ν := (1 : ℝ) / 20) (c := (1 : ℝ) / 2)
    (by norm_num) (by norm_num) (by norm_num)).const_mul 4
  filter_upwards [(tendsto_order.mp hfirst).2 1 (by norm_num),
    (tendsto_order.mp hsecond).2 1 (by norm_num), eventually_gt_atTop (0 : ℝ)]
    with L hfirst hsecond hL
  norm_num only [Real.rpow_ofNat, Real.rpow_one] at hfirst hsecond
  apply (le_div_iff₀ (sq_pos_of_pos hL)).2
  calc
    _ = C * (L ^ 2 * Real.exp (L ^ ((1 : ℝ) / 20) - c * L ^ ((1 : ℝ) / 10))) +
        4 * (L ^ 3 * Real.exp (L ^ ((1 : ℝ) / 20) - (1 / 2 : ℝ) * L)) := by
      rw [Real.exp_sub, Real.exp_sub, neg_mul, Real.exp_neg]
      rw [show L / 2 = (1 / 2 : ℝ) * L by ring]
      ring
    _ ≤ C * 1 + 1 := add_le_add (mul_le_mul_of_nonneg_left hfirst.le hC) hsecond.le
    _ = _ := by ring



theorem candidate_eventually_heightWindow_mul_theta_le
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∀ᶠ j : ℕ in atTop,
      candidateCovarianceHeightWindow j * Problem520.harperScheduledThetaEnvelope c C j ≤
        (C + 1) * Problem520.invLog (Problem520.harperBlockEndpoint j) ^ 2 := by
  have hL : Tendsto (fun j : ℕ => Real.log (Problem520.harperBlockEndpoint j : ℝ))
      atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp Problem520.strictMono_harperBlockEndpoint.tendsto_atTop)
  filter_upwards [hL.eventually (eventually_weighted_theta_scalar_le hc hC)] with j hj
  have hB : (0 : ℝ) < Problem520.harperBlockEndpoint j := by
    exact_mod_cast Problem520.harperBlockEndpoint_pos j
  have hsqrt : Real.sqrt (Problem520.harperBlockEndpoint j : ℝ) =
      Real.exp (Real.log (Problem520.harperBlockEndpoint j : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hB]
    congr 1
    ring
  rw [candidateCovarianceHeightWindow, Problem520.harperScheduledThetaEnvelope,
    Problem520.harperBlockEndpoint_succ, Problem520.mediumThetaBlockDelta_square_eq, hsqrt]
  convert hj using 1 <;> unfold Problem520.invLog <;> ring



theorem candidateCovarianceHeightWindow_monotone : Monotone candidateCovarianceHeightWindow := by
  intro i j hij
  unfold candidateCovarianceHeightWindow
  apply Real.exp_le_exp.mpr
  apply Real.rpow_le_rpow
    (Problem520.one_le_log_harperBlockEndpoint i |>.trans' (by norm_num)) _ (by norm_num)
  exact Real.log_le_log (by exact_mod_cast Problem520.harperBlockEndpoint_pos i)
    (by exact_mod_cast Problem520.monotone_harperBlockEndpoint hij)



theorem candidate_exists_growingHeight_oscillation_bound :
    ∃ K ≥ 0, ∃ J : ℕ, ∀ start j M y : ℕ, J ≤ start → start ≤ j →
      (M : ℝ) ≤ candidateCovarianceHeightWindow start →
      Problem520.harperBlockEndpoint (j + 1) ≤ y →
      ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M →
      |Problem520.harperScheduledOscillationMass y j (2 * t)| ≤
        (1 / 2 : ℝ) ^ j + K * (1 / 2 : ℝ) ^ (2 * j) := by
  obtain ⟨c, hc, C, hC, Jo, ho⟩ := Problem520.exists_harperScheduledMovingHeightOscillationBounds
  obtain ⟨Jt, ht⟩ := Filter.eventually_atTop.mp (candidate_eventually_heightWindow_mul_theta_le hc hC.le)
  refine ⟨5 * (C + 1), by positivity, max Jo Jt, ?_⟩
  intro start j M y hstart hsj hM hy t htlo hthi
  have hbound := ho M j y (by omega) hy (2 * t) (by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith) (by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left hthi (by norm_num))
  have hwin := hM.trans (candidateCovarianceHeightWindow_monotone hsj)
  have hwinOne : 1 ≤ candidateCovarianceHeightWindow j := by
    unfold candidateCovarianceHeightWindow
    apply Real.one_le_exp
    positivity
  have hcoef : 3 + 2 * (M : ℝ) ≤ 5 * candidateCovarianceHeightWindow j := by linarith
  have htheta := ht j (by omega)
  have hinv := Problem520.invLog_harperBlockEndpoint_le_geometric j
  have hinv0 := (Problem520.invLog_harperBlockEndpoint_pos j).le
  calc
    _ ≤ Problem520.harperScheduledOscillationEnvelope M c C j := hbound
    _ = Problem520.invLog (Problem520.harperBlockEndpoint j) +
        (3 + 2 * (M : ℝ)) * Problem520.harperScheduledThetaEnvelope c C j := rfl
    _ ≤ (1 / 2 : ℝ) ^ j + 5 *
        (candidateCovarianceHeightWindow j * Problem520.harperScheduledThetaEnvelope c C j) := by
      exact add_le_add hinv (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef
          (Problem520.harperScheduledThetaEnvelope_nonneg hC.le j))
    _ ≤ (1 / 2 : ℝ) ^ j + 5 * ((C + 1) *
        Problem520.invLog (Problem520.harperBlockEndpoint j) ^ 2) := by gcongr
    _ ≤ (1 / 2 : ℝ) ^ j + 5 * ((C + 1) * ((1 / 2 : ℝ) ^ j) ^ 2) := by gcongr
    _ = _ := by rw [← pow_mul, Nat.mul_comm j 2]; ring




end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem520/HarperMovingHeightCumulative.lean.
section

open Set Function Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators

noncomputable section

namespace Erdos
namespace Problem520













theorem harperScheduledDiagonalCorrection_le_twice_squareMass
    (y j : ℕ) (t : ℝ) :
    harperScheduledDiagonalCorrection y j t ≤
      2 * harperScheduledSquareMass y j := by
  unfold harperScheduledDiagonalCorrection harperScheduledSquareMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hp0 : (0 : ℝ) < p.1 := by
    exact_mod_cast (Nat.prime_of_mem_primesBelow p.property).pos
  have hnum :
      1 + Real.cos (2 * (t * Real.log (p.1 : ℝ))) ≤ 2 := by
    linarith [Real.cos_le_one (2 * (t * Real.log (p.1 : ℝ)))]
  have hden0 : (0 : ℝ) < (p.1 : ℝ) * (p.1 : ℝ) := mul_pos hp0 hp0
  have hden : (p.1 : ℝ) * (p.1 : ℝ) ≤
      (p.1 : ℝ) * (p.1 + 1) := by
    nlinarith
  calc
    (1 + Real.cos (2 * (t * Real.log (p.1 : ℝ)))) /
          ((p.1 : ℝ) * (p.1 + 1)) ≤
        2 / ((p.1 : ℝ) * (p.1 + 1)) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ 2 / ((p.1 : ℝ) * (p.1 : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) hden0 hden
    _ = 2 * (p.1 : ℝ)⁻¹ ^ 2 := by field_simp




theorem exists_harperScheduledMovingHeightDiagonalMainMeanErrorBounds :
    ∃ c₀ > 0, ∃ C₀ > 0, ∃ c > 0, ∃ C > 0, ∃ J : ℕ,
      ∀ M j y : ℕ,
        J + Nat.clog 2 (M + 1) ≤ j →
          harperBlockEndpoint (j + 1) ≤ y →
            ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M →
              |harperScheduledReciprocalMass y j - Real.log 2| ≤
                  harperScheduledReciprocalEnvelope c₀ C₀ j ∧
                |harperLogMainBlockMean y
                      (harperScheduledPrimeBlock y j) t t - Real.log 2| ≤
                  harperScheduledReciprocalEnvelope c₀ C₀ j +
                    (1 / 2 : ℝ) *
                      harperScheduledOscillationEnvelope M c C j +
                    2 * harperScheduledSquareEnvelope j := by
  obtain ⟨c₀, hc₀, C₀, hC₀, Jbase, hbase⟩ :=
    exists_harperScheduledSummableBlockErrorBounds 1
  obtain ⟨c, hc, C, hC, Josc, hosc⟩ :=
    exists_harperScheduledMovingHeightOscillationBounds
  let J := max Jbase Josc
  refine ⟨c₀, hc₀, C₀, hC₀, c, hc, C, hC, J, ?_⟩
  intro M j y hj hy t htLower htUpper
  have hbase' := hbase j (by omega) y hy
  have hrec := hbase'.1
  have hsquare := hbase'.2.2
  have hosc' :
      |harperScheduledOscillationMass y j (2 * t)| ≤
        harperScheduledOscillationEnvelope M c C j := by
    apply hosc M j y (by omega) hy
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left htUpper (by norm_num)
  let reciprocalMass : ℝ := harperScheduledReciprocalMass y j
  let oscillatoryMass : ℝ := harperScheduledOscillationMass y j (2 * t)
  let correction : ℝ := harperScheduledDiagonalCorrection y j t
  have hcorrection0 : 0 ≤ correction := by
    exact harperScheduledDiagonalCorrection_nonneg y j t
  have hcorrection : correction ≤
      2 * harperScheduledSquareEnvelope j := by
    calc
      correction ≤ 2 * harperScheduledSquareMass y j :=
        harperScheduledDiagonalCorrection_le_twice_squareMass y j t
      _ ≤ 2 * harperScheduledSquareEnvelope j :=
        mul_le_mul_of_nonneg_left hsquare (by norm_num)
  have hmeanIdentity :
      harperLogMainBlockMean y
          (harperScheduledPrimeBlock y j) t t =
        reciprocalMass + (1 / 2 : ℝ) * oscillatoryMass - correction := by
    simpa only [reciprocalMass, oscillatoryMass, correction,
      harperScheduledReciprocalMass, harperScheduledOscillationMass,
      harperScheduledDiagonalCorrection] using
        harperScheduledDiagonalMainMean_eq y j t
  refine ⟨hrec, ?_⟩
  rw [hmeanIdentity]
  calc
    |reciprocalMass + (1 / 2 : ℝ) * oscillatoryMass - correction -
          Real.log 2| =
        |(reciprocalMass - Real.log 2) +
          (1 / 2 : ℝ) * oscillatoryMass - correction| := by
      congr 1
      ring
    _ ≤ |reciprocalMass - Real.log 2| +
          |(1 / 2 : ℝ) * oscillatoryMass| + |correction| := by
      calc
        |(reciprocalMass - Real.log 2) +
            (1 / 2 : ℝ) * oscillatoryMass - correction| ≤
            |(reciprocalMass - Real.log 2) +
              (1 / 2 : ℝ) * oscillatoryMass| + |correction| :=
          abs_sub _ _
        _ ≤ |reciprocalMass - Real.log 2| +
              |(1 / 2 : ℝ) * oscillatoryMass| + |correction| :=
          (add_le_add) (abs_add_le _ _) le_rfl
    _ = |reciprocalMass - Real.log 2| +
          (1 / 2 : ℝ) * |oscillatoryMass| + correction := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg hcorrection0]
    _ ≤ harperScheduledReciprocalEnvelope c₀ C₀ j +
          (1 / 2 : ℝ) *
            harperScheduledOscillationEnvelope M c C j +
          2 * harperScheduledSquareEnvelope j := by
      dsimp only [reciprocalMass, oscillatoryMass]
      exact add_le_add
        (add_le_add hrec
          (mul_le_mul_of_nonneg_left hosc' (by norm_num))) hcorrection






theorem
    exists_harperScheduledMovingHeightCumulativeMainMean_close_of_scale_sum :
    ∃ c₀ > 0, ∃ C₀ > 0, ∃ c > 0, ∃ C > 0, ∃ J : ℕ,
      ∀ M start n y : ℕ,
        J + Nat.clog 2 (M + 1) ≤ start →
          harperBlockEndpoint (start + n) ≤ y →
            ∀ t : ℝ, ∀ u : Fin n → ℝ, ∀ delta : Fin n → ℝ,
              ∀ D : ℝ,
                1 ≤ |t| → |t| ≤ M →
                  (∀ i, 0 ≤ delta i) →
                  (∀ i, |u i - t| *
                    Real.log (harperBlockEndpoint
                      (start + (i : ℕ) + 1) : ℝ) ≤ delta i) →
                  (∀ k : Fin n, ∑ i ∈ Finset.Iic k, delta i ≤ D) →
                    ∀ k : Fin n,
                      |(∑ i ∈ Finset.Iic k,
                          harperScheduledReciprocalMass y
                            (start + (i : ℕ))) -
                          ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤
                            harperScheduledErrorTail
                              (harperScheduledReciprocalEnvelope c₀ C₀)
                              start ∧
                        |(∑ i ∈ Finset.Iic k,
                            harperScheduledMainMeanVectorVarying
                              y start n t u i) -
                            ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤
                          harperScheduledErrorTail
                              (harperScheduledReciprocalEnvelope c₀ C₀)
                              start +
                            (1 / 2 : ℝ) *
                              harperScheduledErrorTail
                                (harperScheduledOscillationEnvelope M c C)
                                start +
                            2 * harperScheduledErrorTail
                                harperScheduledSquareEnvelope start +
                            (9 / 2 : ℝ) * D := by
  obtain ⟨c₀, hc₀, C₀, hC₀, c, hc, C, hC, Jdiag, hdiag⟩ :=
    exists_harperScheduledMovingHeightDiagonalMainMeanErrorBounds
  obtain ⟨Jperturb, hperturb⟩ :=
    exists_harperScheduledMovingHeightMainMeanPerturbation
  let J := max Jdiag Jperturb
  refine ⟨c₀, hc₀, C₀, hC₀, c, hc, C, hC, J, ?_⟩
  intro M start n y hstart hy t u delta D htLower htUpper
    hdelta hscale hdeltaSum k
  have hyi : ∀ i : Fin n,
      harperBlockEndpoint (start + (i : ℕ) + 1) ≤ y := by
    intro i
    exact (monotone_harperBlockEndpoint (by omega)).trans hy
  have hdiagPoint : ∀ i : Fin n,
      |harperLogMainBlockMean y
            (harperScheduledPrimeBlock y (start + (i : ℕ))) t t -
          Real.log 2| ≤
        harperScheduledReciprocalEnvelope c₀ C₀
            (start + (i : ℕ)) +
          (1 / 2 : ℝ) *
            harperScheduledOscillationEnvelope M c C
              (start + (i : ℕ)) +
          2 * harperScheduledSquareEnvelope (start + (i : ℕ)) := by
    intro i
    exact (hdiag M (start + (i : ℕ)) y (by omega) (hyi i) t
      htLower htUpper).2
  have hrecPoint : ∀ i : Fin n,
      |harperScheduledReciprocalMass y (start + (i : ℕ)) -
          Real.log 2| ≤
        harperScheduledReciprocalEnvelope c₀ C₀
          (start + (i : ℕ)) := by
    intro i
    exact (hdiag M (start + (i : ℕ)) y (by omega) (hyi i) t
      htLower htUpper).1
  have hperturbPoint : ∀ i : Fin n,
      |harperScheduledMainMeanVectorVarying y start n t u i -
          harperLogMainBlockMean y
            (harperScheduledPrimeBlock y (start + (i : ℕ))) t t| ≤
        (9 / 2 : ℝ) * delta i := by
    intro i
    simpa only [harperScheduledMainMeanVectorVarying] using
      hperturb M (start + (i : ℕ)) y (by omega) (hyi i)
        t (u i) (delta i) (hdelta i) (hscale i)
  have hrecPrefix :
      (∑ i ∈ Finset.Iic k,
          harperScheduledReciprocalEnvelope c₀ C₀
            (start + (i : ℕ))) ≤
        harperScheduledErrorTail
          (harperScheduledReciprocalEnvelope c₀ C₀) start := by
    calc
      (∑ i ∈ Finset.Iic k,
          harperScheduledReciprocalEnvelope c₀ C₀
            (start + (i : ℕ))) ≤
          ∑ i : Fin n, harperScheduledReciprocalEnvelope c₀ C₀
            (start + (i : ℕ)) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Iic k).subset_univ
          (fun i _hi _hnot ↦
            harperScheduledReciprocalEnvelope_nonneg hC₀.le _)
      _ ≤ harperScheduledErrorTail
          (harperScheduledReciprocalEnvelope c₀ C₀) start :=
        sum_fin_le_harperScheduledErrorTail
          (harperScheduledReciprocalEnvelope_nonneg hC₀.le)
          (summable_harperScheduledReciprocalEnvelope hc₀ hC₀.le)
          start n
  have hreciprocalPrefix :
      |(∑ i ∈ Finset.Iic k,
          harperScheduledReciprocalMass y (start + (i : ℕ))) -
          ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤
        harperScheduledErrorTail
          (harperScheduledReciprocalEnvelope c₀ C₀) start := by
    have hreindex :
        (∑ i ∈ Finset.Iic k,
            harperScheduledReciprocalMass y (start + (i : ℕ))) -
            ((k.val + 1 : ℕ) : ℝ) * Real.log 2 =
          ∑ i ∈ Finset.Iic k,
            (harperScheduledReciprocalMass y (start + (i : ℕ)) -
              Real.log 2) := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, Fin.card_Iic]
    rw [hreindex]
    calc
      |∑ i ∈ Finset.Iic k,
          (harperScheduledReciprocalMass y (start + (i : ℕ)) -
            Real.log 2)| ≤
          ∑ i ∈ Finset.Iic k,
            |harperScheduledReciprocalMass y (start + (i : ℕ)) -
              Real.log 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Iic k,
          harperScheduledReciprocalEnvelope c₀ C₀
            (start + (i : ℕ)) :=
        Finset.sum_le_sum fun i _hi ↦ hrecPoint i
      _ ≤ harperScheduledErrorTail
          (harperScheduledReciprocalEnvelope c₀ C₀) start := hrecPrefix
  have hoscPrefix :
      (∑ i ∈ Finset.Iic k,
          harperScheduledOscillationEnvelope M c C
            (start + (i : ℕ))) ≤
        harperScheduledErrorTail
          (harperScheduledOscillationEnvelope M c C) start := by
    calc
      (∑ i ∈ Finset.Iic k,
          harperScheduledOscillationEnvelope M c C
            (start + (i : ℕ))) ≤
          ∑ i : Fin n, harperScheduledOscillationEnvelope M c C
            (start + (i : ℕ)) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Iic k).subset_univ
          (fun i _hi _hnot ↦
            harperScheduledOscillationEnvelope_nonneg M hC.le _)
      _ ≤ harperScheduledErrorTail
          (harperScheduledOscillationEnvelope M c C) start :=
        sum_fin_le_harperScheduledErrorTail
          (harperScheduledOscillationEnvelope_nonneg M hC.le)
          (summable_harperScheduledOscillationEnvelope M hc hC.le)
          start n
  have hsquarePrefix :
      (∑ i ∈ Finset.Iic k,
          harperScheduledSquareEnvelope (start + (i : ℕ))) ≤
        harperScheduledErrorTail harperScheduledSquareEnvelope start := by
    calc
      (∑ i ∈ Finset.Iic k,
          harperScheduledSquareEnvelope (start + (i : ℕ))) ≤
          ∑ i : Fin n,
            harperScheduledSquareEnvelope (start + (i : ℕ)) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Iic k).subset_univ
          (fun i _hi _hnot ↦ harperScheduledSquareEnvelope_nonneg _)
      _ ≤ harperScheduledErrorTail harperScheduledSquareEnvelope start :=
        sum_fin_le_harperScheduledErrorTail
          harperScheduledSquareEnvelope_nonneg
          summable_harperScheduledSquareEnvelope start n
  have hdiagPrefix :
      |(∑ i ∈ Finset.Iic k,
          harperLogMainBlockMean y
            (harperScheduledPrimeBlock y (start + (i : ℕ))) t t) -
          ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤
        harperScheduledErrorTail
            (harperScheduledReciprocalEnvelope c₀ C₀) start +
          (1 / 2 : ℝ) * harperScheduledErrorTail
            (harperScheduledOscillationEnvelope M c C) start +
          2 * harperScheduledErrorTail
            harperScheduledSquareEnvelope start := by
    have hreindex :
        (∑ i ∈ Finset.Iic k,
            harperLogMainBlockMean y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t t) -
            ((k.val + 1 : ℕ) : ℝ) * Real.log 2 =
          ∑ i ∈ Finset.Iic k,
            (harperLogMainBlockMean y
                (harperScheduledPrimeBlock y (start + (i : ℕ))) t t -
              Real.log 2) := by
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, nsmul_eq_mul, Fin.card_Iic]
    rw [hreindex]
    calc
      |∑ i ∈ Finset.Iic k,
          (harperLogMainBlockMean y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t t -
            Real.log 2)| ≤
          ∑ i ∈ Finset.Iic k,
            |harperLogMainBlockMean y
                (harperScheduledPrimeBlock y (start + (i : ℕ))) t t -
              Real.log 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Iic k,
          (harperScheduledReciprocalEnvelope c₀ C₀
              (start + (i : ℕ)) +
            (1 / 2 : ℝ) *
              harperScheduledOscillationEnvelope M c C
                (start + (i : ℕ)) +
            2 * harperScheduledSquareEnvelope
              (start + (i : ℕ))) :=
        Finset.sum_le_sum fun i _hi ↦ hdiagPoint i
      _ = (∑ i ∈ Finset.Iic k,
              harperScheduledReciprocalEnvelope c₀ C₀
                (start + (i : ℕ))) +
            (1 / 2 : ℝ) *
              (∑ i ∈ Finset.Iic k,
                harperScheduledOscillationEnvelope M c C
                  (start + (i : ℕ))) +
            2 * (∑ i ∈ Finset.Iic k,
              harperScheduledSquareEnvelope (start + (i : ℕ))) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ harperScheduledErrorTail
              (harperScheduledReciprocalEnvelope c₀ C₀) start +
            (1 / 2 : ℝ) * harperScheduledErrorTail
              (harperScheduledOscillationEnvelope M c C) start +
            2 * harperScheduledErrorTail
              harperScheduledSquareEnvelope start := by
        exact add_le_add
          (add_le_add hrecPrefix
            (mul_le_mul_of_nonneg_left hoscPrefix (by norm_num)))
          (mul_le_mul_of_nonneg_left hsquarePrefix (by norm_num))
  have hperturbPrefix :
      |(∑ i ∈ Finset.Iic k,
          harperScheduledMainMeanVectorVarying y start n t u i) -
          ∑ i ∈ Finset.Iic k,
            harperLogMainBlockMean y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t t| ≤
        (9 / 2 : ℝ) * D := by
    calc
      |(∑ i ∈ Finset.Iic k,
          harperScheduledMainMeanVectorVarying y start n t u i) -
          ∑ i ∈ Finset.Iic k,
            harperLogMainBlockMean y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t t| =
        |∑ i ∈ Finset.Iic k,
          (harperScheduledMainMeanVectorVarying y start n t u i -
            harperLogMainBlockMean y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t t)| := by
        rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ Finset.Iic k,
          |harperScheduledMainMeanVectorVarying y start n t u i -
            harperLogMainBlockMean y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t t| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Iic k, (9 / 2 : ℝ) * delta i :=
        Finset.sum_le_sum fun i _hi ↦ hperturbPoint i
      _ = (9 / 2 : ℝ) * (∑ i ∈ Finset.Iic k, delta i) := by
        rw [Finset.mul_sum]
      _ ≤ (9 / 2 : ℝ) * D :=
        mul_le_mul_of_nonneg_left (hdeltaSum k) (by norm_num)
  refine ⟨hreciprocalPrefix, ?_⟩
  calc
    |(∑ i ∈ Finset.Iic k,
        harperScheduledMainMeanVectorVarying y start n t u i) -
        ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤
      |(∑ i ∈ Finset.Iic k,
          harperScheduledMainMeanVectorVarying y start n t u i) -
          ∑ i ∈ Finset.Iic k,
            harperLogMainBlockMean y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t t| +
        |(∑ i ∈ Finset.Iic k,
            harperLogMainBlockMean y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t t) -
          ((k.val + 1 : ℕ) : ℝ) * Real.log 2| := by
      have htriangle := abs_add_le
        ((∑ i ∈ Finset.Iic k,
            harperScheduledMainMeanVectorVarying y start n t u i) -
          ∑ i ∈ Finset.Iic k,
            harperLogMainBlockMean y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t t)
        ((∑ i ∈ Finset.Iic k,
            harperLogMainBlockMean y
              (harperScheduledPrimeBlock y (start + (i : ℕ))) t t) -
          ((k.val + 1 : ℕ) : ℝ) * Real.log 2)
      convert htriangle using 1 <;> ring
    _ ≤ (9 / 2 : ℝ) * D +
        (harperScheduledErrorTail
            (harperScheduledReciprocalEnvelope c₀ C₀) start +
          (1 / 2 : ℝ) * harperScheduledErrorTail
            (harperScheduledOscillationEnvelope M c C) start +
          2 * harperScheduledErrorTail
            harperScheduledSquareEnvelope start) :=
      (add_le_add) hperturbPrefix hdiagPrefix
    _ = harperScheduledErrorTail
            (harperScheduledReciprocalEnvelope c₀ C₀) start +
          (1 / 2 : ℝ) * harperScheduledErrorTail
            (harperScheduledOscillationEnvelope M c C) start +
          2 * harperScheduledErrorTail
            harperScheduledSquareEnvelope start +
          (9 / 2 : ℝ) * D := by ring


end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperRankinBlockLaw.lean.
section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Erdos
namespace Problem1144

noncomputable section











noncomputable def harperRankinCenteredLinearBlockLaw
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u : ℝ) : Measure ℝ :=
  Measure.map (harperRankinCenteredLinearPrimeBlockSum y S a t u)
    (harperRankinTiltedCubeLaw y a t)

instance harperRankinCenteredLinearBlockLaw_isProbabilityMeasure
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u : ℝ) :
    IsProbabilityMeasure (harperRankinCenteredLinearBlockLaw y S a t u) := by
  unfold harperRankinCenteredLinearBlockLaw
  exact Measure.isProbabilityMeasure_map
    (measurable_of_finite _).aemeasurable


noncomputable def harperRankinLinearBlockVarianceNNReal
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u : ℝ) : NNReal :=
  ⟨harperRankinLinearBlockVariance y S a t u,
    harperRankinLinearBlockVariance_nonneg y S a t u⟩

@[simp] theorem coe_harperRankinLinearBlockVarianceNNReal
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u : ℝ) :
    (harperRankinLinearBlockVarianceNNReal y S a t u : ℝ) =
      harperRankinLinearBlockVariance y S a t u := rfl


noncomputable def harperRankinGaussianBlockLaw
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u : ℝ) : Measure ℝ :=
  gaussianReal 0 (harperRankinLinearBlockVarianceNNReal y S a t u)

instance harperRankinGaussianBlockLaw_isProbabilityMeasure
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u : ℝ) :
    IsProbabilityMeasure (harperRankinGaussianBlockLaw y S a t u) := by
  unfold harperRankinGaussianBlockLaw
  infer_instance



theorem charFun_harperRankinCenteredLinearBlockLaw
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u v : ℝ) :
    charFun (harperRankinCenteredLinearBlockLaw y S a t u) v =
      harperRankinTiltedLinearPrimeBlockCharacteristic y S a t u v := by
  rw [charFun_apply_real]
  unfold harperRankinCenteredLinearBlockLaw
  rw [integral_map (measurable_of_finite _).aemeasurable (by fun_prop)]
  unfold harperRankinTiltedLinearPrimeBlockCharacteristic
    harperRankinCharacteristicBlockExponent
  apply integral_congr_ae
  exact ae_of_all _ fun eta ↦ by
    push_cast
    rfl


theorem charFun_harperRankinGaussianBlockLaw
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u v : ℝ) :
    charFun (harperRankinGaussianBlockLaw y S a t u) v =
      Complex.exp
        (-((v ^ 2 * harperRankinLinearBlockVariance y S a t u / 2 : ℝ) : ℂ)) := by
  unfold harperRankinGaussianBlockLaw
  rw [charFun_gaussianReal]
  simp only [coe_harperRankinLinearBlockVarianceNNReal,
    mul_zero, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  push_cast
  ring_nf




theorem integrable_id_harperRankinCenteredLinearBlockLaw
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u : ℝ) :
    Integrable id (harperRankinCenteredLinearBlockLaw y S a t u) := by
  unfold harperRankinCenteredLinearBlockLaw
  rw [integrable_map_measure (by fun_prop)
    (measurable_of_finite _).aemeasurable]
  exact Integrable.of_finite

theorem integrable_id_harperRankinGaussianBlockLaw
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u : ℝ) :
    Integrable id (harperRankinGaussianBlockLaw y S a t u) := by
  unfold harperRankinGaussianBlockLaw
  exact IsGaussian.integrable_id



theorem harperRankinCenteredLinearBlock_fejerSmoothedCDFIdentity
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u : ℝ) {T : ℝ} (hT : 0 < T) :
    Problem520.HarperFejerSmoothedCDFIdentity
      (harperRankinCenteredLinearBlockLaw y S a t u)
      (harperRankinGaussianBlockLaw y S a t u) T := by
  exact Problem520.harperFejerSmoothedCDFIdentity_of_integrable_id
    (harperRankinCenteredLinearBlockLaw y S a t u)
    (harperRankinGaussianBlockLaw y S a t u)
    (integrable_id_harperRankinCenteredLinearBlockLaw y S a t u)
    (integrable_id_harperRankinGaussianBlockLaw y S a t u) hT




noncomputable def harperRankinBlockGaussianQuarticBudget
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u : ℝ) : ℝ :=
  ∑ p ∈ S, (harperRankinCenteredLinearPrimeVariance p.1 a t u / 2) ^ 2


theorem sum_harperRankinPrimeGaussianQuadratic_sq_eq_quartic
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t u v : ℝ) :
    (∑ p ∈ S, harperRankinPrimeGaussianQuadratic p.1 a t u v ^ 2) =
      harperRankinBlockGaussianQuarticBudget y S a t u * |v| ^ 4 := by
  unfold harperRankinPrimeGaussianQuadratic
    harperRankinBlockGaussianQuarticBudget
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← sq_abs v]
  ring

theorem harperRankinCenteredLinearPrimeVariance_div_two_sq_le_cubicScale
    {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 ≤ a) (t u : ℝ) :
    (harperRankinCenteredLinearPrimeVariance p a t u / 2) ^ 2 ≤
      (1 / 4 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
  have hvar0 := harperRankinCenteredLinearPrimeVariance_nonneg p a t u
  have hvar := harperRankinCenteredLinearPrimeVariance_le_inv hp ha t u
  have hsquare := pow_le_pow_left₀ hvar0 hvar 2
  have hpR : (0 : ℝ) < (p : ℝ) := by positivity
  have hsqrtPos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.2 hpR
  have hsqrtSq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) :=
    Real.sq_sqrt hpR.le
  have hinv : (p : ℝ)⁻¹ ^ 2 ≤
      (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
    rw [show (p : ℝ)⁻¹ ^ 2 = (Real.sqrt (p : ℝ))⁻¹ ^ 4 by
      rw [← hsqrtSq, inv_pow, ← pow_mul]
      norm_num]
    have hsqrtInvLe : (Real.sqrt (p : ℝ))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hsqrtPos]
      exact Real.one_le_sqrt.mpr (by exact_mod_cast hp)
    calc
      (Real.sqrt (p : ℝ))⁻¹ ^ 4 =
          (Real.sqrt (p : ℝ))⁻¹ ^ 3 *
            (Real.sqrt (p : ℝ))⁻¹ := by ring
      _ ≤ (Real.sqrt (p : ℝ))⁻¹ ^ 3 * 1 :=
        mul_le_mul_of_nonneg_left hsqrtInvLe (by positivity)
      _ = (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by ring
  calc
    (harperRankinCenteredLinearPrimeVariance p a t u / 2) ^ 2 =
        (1 / 4 : ℝ) *
          harperRankinCenteredLinearPrimeVariance p a t u ^ 2 := by ring
    _ ≤ (1 / 4 : ℝ) * (p : ℝ)⁻¹ ^ 2 := by gcongr
    _ ≤ (1 / 4 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by gcongr



theorem harperRankinBlockGaussianQuarticBudget_scheduled_le
    (y j : ℕ) {a : ℝ} (ha : 0 ≤ a) (t u : ℝ) :
    harperRankinBlockGaussianQuarticBudget y
        (Problem520.harperScheduledPrimeBlock y j) a t u ≤
      (1 / 2 : ℝ) *
        (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ := by
  let S := Problem520.harperScheduledPrimeBlock y j
  unfold harperRankinBlockGaussianQuarticBudget
  calc
    (∑ p ∈ S,
        (harperRankinCenteredLinearPrimeVariance p.1 a t u / 2) ^ 2) ≤
        ∑ p ∈ S, (1 / 4 : ℝ) *
          (Real.sqrt (p.1 : ℝ))⁻¹ ^ 3 := by
      apply Finset.sum_le_sum
      intro p hpS
      exact harperRankinCenteredLinearPrimeVariance_div_two_sq_le_cubicScale
        (by
          have := Problem520.sixteen_le_prime_of_mem_harperScheduledPrimeBlock hpS
          omega) ha t u
    _ = (3 / 8 : ℝ) * Problem520.harperBlockCubicRemainder y S := by
      unfold Problem520.harperBlockCubicRemainder
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hpS
      ring
    _ ≤ (3 / 8 : ℝ) *
        ((4 / 3 : ℝ) *
          (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹) := by
      gcongr
      exact Problem520.harperBlockCubicRemainder_scheduled_le y j
    _ = (1 / 2 : ℝ) *
        (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ := by ring

end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem520/HarperDirectMomentRecursion.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Erdos
namespace Problem520


















theorem rpow_le_harperTwoThird_add_self
    {z q : ℝ} (hz : 0 ≤ z)
    (hqLower : harperTwoThird ≤ q) (hqUpper : q ≤ 1) :
    z ^ q ≤ z ^ harperTwoThird + z := by
  rcases hz.eq_or_lt with rfl | hzPos
  · have htwo : 0 < harperTwoThird := by norm_num [harperTwoThird]
    have hq : 0 < q := htwo.trans_le hqLower
    simp [Real.zero_rpow hq.ne', Real.zero_rpow htwo.ne']
  by_cases hzOne : z ≤ 1
  · have hpow : z ^ q ≤ z ^ harperTwoThird :=
      Real.rpow_le_rpow_of_exponent_ge hzPos hzOne hqLower
    exact hpow.trans (le_add_of_nonneg_right hz)
  · have hzGe : 1 ≤ z := le_of_not_ge hzOne
    have hpow : z ^ q ≤ z ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hzGe hqUpper
    rw [Real.rpow_one] at hpow
    exact hpow.trans (le_add_of_nonneg_left (Real.rpow_nonneg hz _))



theorem integral_rpow_twoThird_le_of_harperDyadicRecurrences
    {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν]
    (Z : α → ℝ) {N C Kbad A T : ℝ} {L : ℕ}
    (hN : 0 < N) (hKbad : 0 ≤ Kbad)
    (hC : Real.log (4 * max 1 Kbad) ≤ C)
    (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hZ : Integrable Z ν) (hZnonneg : ∀ omega, 0 ≤ Z omega)
    (hrec : ∀ m, m < L →
      (∫ omega,
          Z omega ^ harperDyadicMomentExponent m ∂ν) ≤
        A * harperDyadicMomentWeight N m +
          (Kbad * Real.exp
              (-2 * C / harperDyadicMomentGap m)) ^
                harperDyadicBadHolderExponent m *
            (∫ omega,
                Z omega ^ harperDyadicMomentExponent (m + 1) ∂ν) ^
              (harperDyadicMomentExponent m /
                harperDyadicMomentExponent (m + 1)))
    (hfirst : (∫ omega, Z omega ∂ν) ≤ T)
    (hstop : harperDyadicMomentGap L * N ≤ 2) :
    (∫ omega, Z omega ^ harperTwoThird ∂ν) ≤
      harperDyadicMomentWeight N 0 *
        (2 * (A + 2 * max 1 Kbad * Real.exp (-C)) +
          2 * max 1 T) := by
  let M : ℕ → ℝ := fun m ↦
    ∫ omega, Z omega ^ harperDyadicMomentExponent m ∂ν
  let theta : ℕ → ℝ := fun m ↦
    harperDyadicMomentExponent m /
      harperDyadicMomentExponent (m + 1)
  let badCoefficient : ℕ → ℝ := fun m ↦
    (Kbad * Real.exp (-2 * C / harperDyadicMomentGap m)) ^
      harperDyadicBadHolderExponent m
  let rho : ℝ := 2 * max 1 Kbad * Real.exp (-C)
  let B : ℝ := 2 * max 1 T
  have hC0 : 0 ≤ C := by
    have harg : 1 ≤ 4 * max 1 Kbad := by
      have hmax : 1 ≤ max 1 Kbad := le_max_left _ _
      nlinarith
    have hlog0 : 0 ≤ Real.log (4 * max 1 Kbad) :=
      Real.log_nonneg harg
    linarith
  have hq0 (m : ℕ) : 0 < harperDyadicMomentExponent m :=
    harperDyadicMomentExponent_pos m
  have hq1 (m : ℕ) : harperDyadicMomentExponent m ≤ 1 :=
    (harperDyadicMomentExponent_lt_one m).le
  have hM0 : ∀ m, m ≤ L → 0 ≤ M m := by
    intro m hm
    exact integral_nonneg fun omega ↦
      Real.rpow_nonneg (hZnonneg omega) _
  have htheta0 : ∀ m, m < L → 0 ≤ theta m := by
    intro m hm
    exact div_nonneg (hq0 m).le (hq0 (m + 1)).le
  have htheta1 : ∀ m, m < L → theta m ≤ 1 := by
    intro m hm
    exact (div_le_one (hq0 (m + 1))).2
      (harperDyadicMomentExponent_strictMono
        (Nat.lt_succ_self m)).le
  have hbadCoefficient0 : ∀ m, m < L →
      0 ≤ badCoefficient m := by
    intro m hm
    exact Real.rpow_nonneg
      (mul_nonneg hKbad (Real.exp_pos _).le) _
  have hrecM : ∀ m, m < L →
      M m ≤ A * harperDyadicMomentWeight N m +
        badCoefficient m * (M (m + 1)) ^ theta m := by
    intro m hm
    simpa only [M, theta, badCoefficient] using hrec m hm
  have htransfer : ∀ m, m < L →
      badCoefficient m *
          harperDyadicMomentWeight N (m + 1) ^ theta m ≤
        rho * harperDyadicMomentWeight N m := by
    intro m hm
    exact harperDyadicBadWeight_transfer_with_prefactor
      hN hC0 hKbad m
  have hJensen : M L ≤ (∫ omega, Z omega ∂ν) ^
      harperDyadicMomentExponent L := by
    have h := integralOn_rpow_le_rpow_integralOn_of_le_one
      (ν := ν) (Z := Z) (G := Set.univ)
      (q := harperDyadicMomentExponent L)
      MeasurableSet.univ (hq0 L) (hq1 L) hZ hZnonneg
    simpa only [M, Measure.restrict_univ] using h
  have hintegral0 : 0 ≤ ∫ omega, Z omega ∂ν :=
    integral_nonneg hZnonneg
  have hterminalT : M L ≤ max 1 T := by
    calc
      M L ≤ (∫ omega, Z omega ∂ν) ^
          harperDyadicMomentExponent L := hJensen
      _ ≤ T ^ harperDyadicMomentExponent L :=
        Real.rpow_le_rpow hintegral0 hfirst (hq0 L).le
      _ ≤ max 1 T :=
        rpow_le_max_one_self hT (hq0 L).le (hq1 L)
  have hterminalWeight : 1 ≤
      2 * harperDyadicMomentWeight N L :=
    one_le_two_mul_harperDyadicMomentWeight_of_paper_stop hN hstop
  have hbase : M L ≤ B * harperDyadicMomentWeight N L := by
    have hmax0 : 0 ≤ max 1 T :=
      le_trans (by norm_num) (le_max_left _ _)
    calc
      M L ≤ max 1 T := hterminalT
      _ ≤ max 1 T *
          (2 * harperDyadicMomentWeight N L) :=
        (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hterminalWeight hmax0)
      _ = B * harperDyadicMomentWeight N L := by
        dsimp only [B]
        ring
  have hweighted := finite_weighted_fractional_contraction_recursion
    M (harperDyadicMomentWeight N) theta badCoefficient
      hA (by dsimp only [rho]; positivity)
      (by dsimp only [rho]; exact
        two_mul_max_mul_exp_neg_le_half hC)
      (fun m hm ↦ harperDyadicMomentWeight_pos hN m)
      hM0 htheta0 htheta1 hbadCoefficient0 hrecM htransfer
      hbase (by dsimp only [B]; positivity)
  simpa only [M, rho, B,
    harperDyadicMomentExponent_zero] using hweighted









theorem
    integral_rpow_twoThird_le_of_harperDyadicRecurrences_preserving_first
    {alpha : Type*} [MeasurableSpace alpha] {nu : Measure alpha}
    [IsProbabilityMeasure nu]
    (Z : alpha → ℝ) {N C Kbad A T : ℝ} {L : ℕ}
    (hN : 0 < N) (hKbad : 0 ≤ Kbad)
    (hC : Real.log (4 * max 1 Kbad) ≤ C)
    (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hZ : Integrable Z nu) (hZnonneg : ∀ omega, 0 ≤ Z omega)
    (hrec : ∀ m, m < L →
      (∫ omega,
          Z omega ^ harperDyadicMomentExponent m ∂nu) ≤
        A * harperDyadicMomentWeight N m +
          (Kbad * Real.exp
              (-2 * C / harperDyadicMomentGap m)) ^
                harperDyadicBadHolderExponent m *
            (∫ omega,
                Z omega ^ harperDyadicMomentExponent (m + 1) ∂nu) ^
              (harperDyadicMomentExponent m /
                harperDyadicMomentExponent (m + 1)))
    (hfirst : (∫ omega, Z omega ∂nu) ≤ T)
    (hstop : harperDyadicMomentGap L * N ≤ 2) :
    (∫ omega, Z omega ^ harperTwoThird ∂nu) ≤
      harperDyadicMomentWeight N 0 *
        (2 * (A + 2 * max 1 Kbad * Real.exp (-C)) +
          2 * (T ^ harperTwoThird + T)) := by
  let M : ℕ → ℝ := fun m ↦
    ∫ omega, Z omega ^ harperDyadicMomentExponent m ∂nu
  let theta : ℕ → ℝ := fun m ↦
    harperDyadicMomentExponent m /
      harperDyadicMomentExponent (m + 1)
  let badCoefficient : ℕ → ℝ := fun m ↦
    (Kbad * Real.exp (-2 * C / harperDyadicMomentGap m)) ^
      harperDyadicBadHolderExponent m
  let rho : ℝ := 2 * max 1 Kbad * Real.exp (-C)
  let B : ℝ := 2 * (T ^ harperTwoThird + T)
  have hC0 : 0 ≤ C := by
    have harg : 1 ≤ 4 * max 1 Kbad := by
      have hmax : 1 ≤ max 1 Kbad := le_max_left _ _
      nlinarith
    have hlog0 : 0 ≤ Real.log (4 * max 1 Kbad) :=
      Real.log_nonneg harg
    linarith
  have hq0 (m : ℕ) : 0 < harperDyadicMomentExponent m :=
    harperDyadicMomentExponent_pos m
  have hq1 (m : ℕ) : harperDyadicMomentExponent m ≤ 1 :=
    (harperDyadicMomentExponent_lt_one m).le
  have hqLower (m : ℕ) :
      harperTwoThird ≤ harperDyadicMomentExponent m := by
    rw [← harperDyadicMomentExponent_zero]
    exact harperDyadicMomentExponent_strictMono.monotone (Nat.zero_le m)
  have hM0 : ∀ m, m ≤ L → 0 ≤ M m := by
    intro m hm
    exact integral_nonneg fun omega ↦
      Real.rpow_nonneg (hZnonneg omega) _
  have htheta0 : ∀ m, m < L → 0 ≤ theta m := by
    intro m hm
    exact div_nonneg (hq0 m).le (hq0 (m + 1)).le
  have htheta1 : ∀ m, m < L → theta m ≤ 1 := by
    intro m hm
    exact (div_le_one (hq0 (m + 1))).2
      (harperDyadicMomentExponent_strictMono
        (Nat.lt_succ_self m)).le
  have hbadCoefficient0 : ∀ m, m < L →
      0 ≤ badCoefficient m := by
    intro m hm
    exact Real.rpow_nonneg
      (mul_nonneg hKbad (Real.exp_pos _).le) _
  have hrecM : ∀ m, m < L →
      M m ≤ A * harperDyadicMomentWeight N m +
        badCoefficient m * (M (m + 1)) ^ theta m := by
    intro m hm
    simpa only [M, theta, badCoefficient] using hrec m hm
  have htransfer : ∀ m, m < L →
      badCoefficient m *
          harperDyadicMomentWeight N (m + 1) ^ theta m ≤
        rho * harperDyadicMomentWeight N m := by
    intro m hm
    exact harperDyadicBadWeight_transfer_with_prefactor
      hN hC0 hKbad m
  have hJensen : M L ≤ (∫ omega, Z omega ∂nu) ^
      harperDyadicMomentExponent L := by
    have h := integralOn_rpow_le_rpow_integralOn_of_le_one
      (ν := nu) (Z := Z) (G := Set.univ)
      (q := harperDyadicMomentExponent L)
      MeasurableSet.univ (hq0 L) (hq1 L) hZ hZnonneg
    simpa only [M, Measure.restrict_univ] using h
  have hintegral0 : 0 ≤ ∫ omega, Z omega ∂nu :=
    integral_nonneg hZnonneg
  have hterminalT :
      M L ≤ T ^ harperTwoThird + T := by
    calc
      M L ≤ (∫ omega, Z omega ∂nu) ^
          harperDyadicMomentExponent L := hJensen
      _ ≤ T ^ harperDyadicMomentExponent L :=
        Real.rpow_le_rpow hintegral0 hfirst (hq0 L).le
      _ ≤ T ^ harperTwoThird + T :=
        rpow_le_harperTwoThird_add_self hT (hqLower L) (hq1 L)
  have hterminalWeight : 1 ≤
      2 * harperDyadicMomentWeight N L :=
    one_le_two_mul_harperDyadicMomentWeight_of_paper_stop hN hstop
  have hterminal0 : 0 ≤ T ^ harperTwoThird + T :=
    (add_nonneg) (Real.rpow_nonneg hT _) hT
  have hbase : M L ≤ B * harperDyadicMomentWeight N L := by
    calc
      M L ≤ T ^ harperTwoThird + T := hterminalT
      _ ≤ (T ^ harperTwoThird + T) *
          (2 * harperDyadicMomentWeight N L) :=
        (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hterminalWeight hterminal0)
      _ = B * harperDyadicMomentWeight N L := by
        dsimp only [B]
        ring
  have hweighted := finite_weighted_fractional_contraction_recursion
    M (harperDyadicMomentWeight N) theta badCoefficient
      hA (by dsimp only [rho]; positivity)
      (by dsimp only [rho]; exact
        two_mul_max_mul_exp_neg_le_half hC)
      (fun m hm ↦ harperDyadicMomentWeight_pos hN m)
      hM0 htheta0 htheta1 hbadCoefficient0 hrecM htransfer
      hbase (by dsimp only [B]; positivity)
  simpa only [M, rho, B,
    harperDyadicMomentExponent_zero] using hweighted

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperCentralBandBarrier.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal

namespace Erdos
namespace Problem520

noncomputable section












theorem exists_harperScheduledCentralBandCDFDistance_le_strong :
    ∃ J : ℕ, ∀ d j y : ℕ, J + d ≤ j →
      harperBlockEndpoint (j + 1) ≤ y →
        ∀ t : ℝ,
          (1 / 2 : ℝ) ^ (d + 1) < |t| →
          |t| ≤ (1 / 2 : ℝ) ^ d →
            ∀ u : ℝ,
              |u - t| *
                  Real.log (harperBlockEndpoint (j + 1) : ℝ) ≤
                    (1 / 64 : ℝ) →
                harperCDFDistance
                    (harperCenteredLinearBlockLaw y
                      (harperScheduledPrimeBlock y j) t u)
                    (harperGaussianBlockLaw y
                      (harperScheduledPrimeBlock y j) t u) ≤
                  130 / harperScheduledStrongComparisonFrequency j := by
  obtain ⟨J, hJ⟩ :=
    exists_harperScheduledCentralBandOffDiagonalVariance_quarter_half
  refine ⟨J, ?_⟩
  intro d j y hj hy t htLower htUpper u hscale
  exact harperScheduledOffDiagonalCDFDistance_le_strong_of_variance_quarter
    (hJ d j y hj hy t htLower htUpper u hscale).1



theorem exists_harperScheduledCentralBandRelativeIntervalProbability_le_one_add_width_mul_gaussian :
    ∃ J : ℕ, ∀ d j y : ℕ, J + d ≤ j →
      harperBlockEndpoint (j + 1) ≤ y →
        ∀ t : ℝ,
          (1 / 2 : ℝ) ^ (d + 1) < |t| →
          |t| ≤ (1 / 2 : ℝ) ^ d →
            ∀ u : ℝ,
              |u - t| *
                  Real.log (harperBlockEndpoint (j + 1) : ℝ) ≤
                    (1 / 64 : ℝ) →
                ∀ a : ℝ,
                  |a| + 1 ≤ (1 / 4 : ℝ) *
                    Real.sqrt (((2 ^ j : ℕ) : ℝ)) →
                  (harperCenteredLinearBlockLaw y
                    (harperScheduledPrimeBlock y j) t u).real
                      (Ioc a (a + harperScheduledRelativeIntervalWidth j)) ≤
                    (1 + harperScheduledRelativeIntervalWidth j) *
                      (harperGaussianBlockLaw y
                        (harperScheduledPrimeBlock y j) t u).real
                          (Ioc a
                            (a + harperScheduledRelativeIntervalWidth j)) := by
  obtain ⟨Jvar, hJvar⟩ :=
    exists_harperScheduledCentralBandOffDiagonalVariance_quarter_half
  obtain ⟨Jcell, hJcell⟩ := Filter.eventually_atTop.1
    eventually_harperScheduledOffDiagonalRelativeIntervalProbability_le_one_add_width_mul_gaussian_of_variance
  refine ⟨max Jvar Jcell, ?_⟩
  intro d j y hj hy t htLower htUpper u hscale a ha
  have hvar := hJvar d j y (by omega) hy t htLower htUpper u hscale
  exact hJcell j (by omega) y t u a hvar.1 hvar.2 ha



theorem exists_harperScheduledCentralBandVarianceVector_quarter_half :
    ∃ J : ℕ, ∀ d start : ℕ, J + d ≤ start → ∀ n y : ℕ,
      harperBlockEndpoint (start + n) ≤ y →
        ∀ t : ℝ,
          (1 / 2 : ℝ) ^ (d + 1) < |t| →
          |t| ≤ (1 / 2 : ℝ) ^ d →
            ∀ u : Fin n → ℝ,
              (∀ i : Fin n,
                |u i - t| *
                    Real.log (harperBlockEndpoint
                      (start + (i : ℕ) + 1) : ℝ) ≤ (1 / 64 : ℝ)) →
                ∀ i : Fin n,
                  (1 / 4 : ℝ) <
                      harperLinearBlockVariance y
                        (harperScheduledPrimeBlock y
                          (start + (i : ℕ))) t (u i) ∧
                    harperLinearBlockVariance y
                      (harperScheduledPrimeBlock y
                        (start + (i : ℕ))) t (u i) < (1 / 2 : ℝ) := by
  obtain ⟨J, hJ⟩ :=
    exists_harperScheduledCentralBandOffDiagonalVariance_quarter_half
  refine ⟨J, ?_⟩
  intro d start hstart n y hy t htLower htUpper u hscale i
  have hindex : J + d ≤ start + (i : ℕ) := by omega
  have hendpoint :
      harperBlockEndpoint (start + (i : ℕ) + 1) ≤ y := by
    exact (monotone_harperBlockEndpoint (by omega)).trans hy
  exact hJ d (start + (i : ℕ)) y hindex hendpoint
    t htLower htUpper (u i) (hscale i)


theorem exists_harperScheduledCentralBandModerateBoxBarrierProbability_le_exp_two_mul_gaussian :
    ∃ J : ℕ, ∀ d start : ℕ, J + d ≤ start → ∀ n y : ℕ,
      harperBlockEndpoint (start + n) ≤ y →
        ∀ t : ℝ,
          (1 / 2 : ℝ) ^ (d + 1) < |t| →
          |t| ≤ (1 / 2 : ℝ) ^ d →
            ∀ u : Fin n → ℝ,
              (∀ i : Fin n,
                |u i - t| *
                    Real.log (harperBlockEndpoint
                      (start + (i : ℕ) + 1) : ℝ) ≤ (1 / 64 : ℝ)) →
                ∀ lower upper : Fin n → ℝ,
                  (Measure.pi (fun i : Fin n ↦
                    harperCenteredLinearBlockLaw y
                      (harperScheduledPrimeBlock y
                        (start + (i : ℕ))) t (u i))).real
                      (harperPartialSumBarrierSet lower upper ∩
                        harperCoordinateBox
                          (harperScheduledModerateRadius start n)) ≤
                    Real.exp 2 *
                      (Measure.pi (fun i : Fin n ↦
                        harperGaussianBlockLaw y
                          (harperScheduledPrimeBlock y
                            (start + (i : ℕ))) t (u i))).real
                        (harperExpandedPartialSumBarrierSet lower upper
                          (harperScheduledRelativeCellWidth start n)) := by
  obtain ⟨Jvar, hJvar⟩ :=
    exists_harperScheduledCentralBandVarianceVector_quarter_half
  obtain ⟨Jslice, hJslice⟩ := Filter.eventually_atTop.1
    eventually_harperScheduledOffDiagonalModerateBoxBarrierProbability_le_exp_two_mul_gaussian_of_variance
  refine ⟨max Jvar Jslice, ?_⟩
  intro d start hstart n y hy t htLower htUpper u hscale lower upper
  have hvar := hJvar d start (by omega) n y hy t htLower htUpper u hscale
  exact hJslice start (by omega) n y t u hvar lower upper



theorem exists_harperScheduledCentralBandGaussianWalk_expandedReverseLogBarrier_probability_le :
    ∃ J : ℕ, ∀ d start : ℕ, J + d ≤ start →
      ∀ n : ℕ, 0 < n → ∀ y : ℕ,
        harperBlockEndpoint (start + n) ≤ y →
          ∀ t : ℝ,
            (1 / 2 : ℝ) ^ (d + 1) < |t| →
            |t| ≤ (1 / 2 : ℝ) ^ d →
              ∀ u : Fin n → ℝ,
                (∀ i : Fin n,
                  |u i - t| *
                      Real.log (harperBlockEndpoint
                        (start + (i : ℕ) + 1) : ℝ) ≤ (1 / 64 : ℝ)) →
                  ∀ x c : ℝ, 0 ≤ x → 0 ≤ c → ∀ lower : Fin n → ℝ,
                    (harperScheduledOffDiagonalGaussianProductMeasure
                      y start n t u).real
                        (harperExpandedPartialSumBarrierSet lower
                          (harperNormalizedReverseLogBarrier n x c)
                          (harperScheduledRelativeCellWidth start n)) ≤
                      64 * (x + 4) / Real.sqrt (n : ℝ) := by
  obtain ⟨J, hJ⟩ :=
    exists_harperScheduledCentralBandVarianceVector_quarter_half
  refine ⟨J, ?_⟩
  intro d start hstart n hn y hy t htLower htUpper u hscale
    x c hx hc lower
  have hvar := hJ d start hstart n y hy t htLower htUpper u hscale
  exact
    harperScheduledOffDiagonalGaussianWalk_expandedReverseLogBarrier_probability_le_of_variance
      hn t u hvar hx hc lower


end
end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperMovingHeightPositiveLogCells.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal

namespace Erdos.Problem520















theorem
    exists_harperScheduledMovingHeightRelativeIntervalProbability_le_one_add_width_mul_gaussian :
    ∃ J : ℕ, ∀ M j y : ℕ,
      J + Nat.clog 2 (M + 1) ≤ j →
        harperBlockEndpoint (j + 1) ≤ y →
          ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M → ∀ u : ℝ,
            |u - t| *
                Real.log (harperBlockEndpoint (j + 1) : ℝ) ≤
                  (1 / 64 : ℝ) →
              ∀ a : ℝ,
                |a| + 1 ≤ (1 / 4 : ℝ) *
                  Real.sqrt (((2 ^ j : ℕ) : ℝ)) →
                (harperCenteredLinearBlockLaw y
                    (harperScheduledPrimeBlock y j) t u).real
                      (Ioc a
                        (a + harperScheduledRelativeIntervalWidth j)) ≤
                  (1 + harperScheduledRelativeIntervalWidth j) *
                    (harperGaussianBlockLaw y
                      (harperScheduledPrimeBlock y j) t u).real
                        (Ioc a
                          (a + harperScheduledRelativeIntervalWidth j)) := by
  obtain ⟨Jvar, hJvar⟩ :=
    exists_harperScheduledMovingHeightOffDiagonalVariance_quarter_half
  obtain ⟨Jcell, hJcell⟩ := Filter.eventually_atTop.1
    eventually_harperScheduledOffDiagonalRelativeIntervalProbability_le_one_add_width_mul_gaussian_of_variance
  refine ⟨max Jvar Jcell, ?_⟩
  intro M j y hj hy t htLower htUpper u hscale a ha
  have hvar := hJvar M j y (by omega) hy t htLower htUpper u hscale
  exact hJcell j (by omega) y t u a hvar.1 hvar.2 ha



theorem exists_harperScheduledMovingHeightVarianceVector_quarter_half :
    ∃ J : ℕ, ∀ M start n y : ℕ,
      J + Nat.clog 2 (M + 1) ≤ start →
        harperBlockEndpoint (start + n) ≤ y →
          ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M → ∀ u : Fin n → ℝ,
            (∀ i : Fin n,
              |u i - t| *
                  Real.log (harperBlockEndpoint
                    (start + (i : ℕ) + 1) : ℝ) ≤ (1 / 64 : ℝ)) →
              ∀ i : Fin n,
                (1 / 4 : ℝ) <
                    harperLinearBlockVariance y
                      (harperScheduledPrimeBlock y
                        (start + (i : ℕ))) t (u i) ∧
                  harperLinearBlockVariance y
                    (harperScheduledPrimeBlock y
                      (start + (i : ℕ))) t (u i) < (1 / 2 : ℝ) := by
  obtain ⟨J, hJ⟩ :=
    exists_harperScheduledMovingHeightOffDiagonalVariance_quarter_half
  refine ⟨J, ?_⟩
  intro M start n y hstart hy t htLower htUpper u hscale i
  have hindex : J + Nat.clog 2 (M + 1) ≤ start + (i : ℕ) := by
    omega
  have hendpoint :
      harperBlockEndpoint (start + (i : ℕ) + 1) ≤ y := by
    exact (monotone_harperBlockEndpoint (by omega)).trans hy
  exact hJ M (start + (i : ℕ)) y hindex hendpoint
    t htLower htUpper (u i) (hscale i)





theorem
    exists_harperScheduledMovingHeightGlobalCellProbability_le_gaussianMixture :
    ∃ J : ℕ, ∀ M j y : ℕ,
      J + Nat.clog 2 (M + 1) ≤ j →
        harperBlockEndpoint (j + 1) ≤ y →
          ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M → ∀ u : ℝ,
            |u - t| *
                Real.log (harperBlockEndpoint (j + 1) : ℝ) ≤
                  (1 / 64 : ℝ) →
              ∀ a : ℝ,
                (harperCenteredLinearBlockLaw y
                    (harperScheduledPrimeBlock y j) t u).real
                      (Ioc a
                        (a + harperScheduledRelativeIntervalWidth j)) ≤
                  (1 + harperScheduledRelativeIntervalWidth j) *
                      (harperGaussianBlockLaw y
                        (harperScheduledPrimeBlock y j) t u).real
                          (Ioc a
                            (a + harperScheduledRelativeIntervalWidth j)) +
                    harperScheduledRelativeIntervalWidth j *
                      (gaussianReal 0 (1 : ℝ≥0)).real
                        (Ioc a
                          (a + harperScheduledRelativeIntervalWidth j)) := by
  obtain ⟨Jmoderate, hJmoderate⟩ :=
    exists_harperScheduledMovingHeightRelativeIntervalProbability_le_one_add_width_mul_gaussian
  obtain ⟨Jvar, hJvar⟩ :=
    exists_harperScheduledMovingHeightOffDiagonalVariance_quarter_half
  obtain ⟨Jbudget, hJbudget⟩ := Filter.eventually_atTop.1
    eventually_scheduledOutsideCell_exponential_budget
  let J : ℕ := max (max Jmoderate Jvar) (max Jbudget 16)
  refine ⟨J, ?_⟩
  intro M j y hj hy t htLower htUpper u hscale a
  have hJj : J ≤ j := by omega
  have hjModerate :
      Jmoderate + Nat.clog 2 (M + 1) ≤ j := by
    dsimp [J] at hJj
    omega
  have hjVar : Jvar + Nat.clog 2 (M + 1) ≤ j := by
    dsimp [J] at hJj
    omega
  have hjBudget : Jbudget ≤ j := by
    dsimp [J] at hJj
    omega
  have hj16 : 16 ≤ j := by
    dsimp [J] at hJj
    omega
  by_cases ha : |a| + 1 ≤ (1 / 4 : ℝ) *
      Real.sqrt (((2 ^ j : ℕ) : ℝ))
  · have hmain := hJmoderate M j y hjModerate hy t
      htLower htUpper u hscale a ha
    exact hmain.trans (le_add_of_nonneg_right
      (mul_nonneg (harperScheduledRelativeIntervalWidth_pos j).le
        measureReal_nonneg))
  · have ha' : (1 / 4 : ℝ) *
        Real.sqrt (((2 ^ j : ℕ) : ℝ)) < |a| + 1 :=
      lt_of_not_ge ha
    have hvar := hJvar M j y hjVar hy t htLower htUpper u hscale
    have houtside :=
      harperScheduledOutsideCellProbability_le_width_mul_gaussianOne_of_variance
        hj16 t u a hvar.1 hvar.2 ha'
          (hJbudget j hjBudget a ha')
    exact houtside.trans (le_add_of_nonneg_left
      (mul_nonneg
        (by linarith [harperScheduledRelativeIntervalWidth_pos j] :
          0 ≤ 1 + harperScheduledRelativeIntervalWidth j)
        measureReal_nonneg))

end Erdos.Problem520

end
