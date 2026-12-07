import Conjectures.Erdos.P1144.Part06
import Mathlib.NumberTheory.AbelSummation
import Conjectures.Erdos.P1144.Part07
import Conjectures.Erdos.P1144.Part05
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.NumberTheory.EulerProduct.Basic
import Conjectures.Erdos.P1144.Part01
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.BigOperators.Pi

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem520/HarperOscillatoryPrime.lean.
section

open Set Function Filter Finset MeasureTheory
open scoped Chebyshev BigOperators Interval

noncomputable section

namespace Erdos
namespace Problem520

noncomputable def oscKernel (tau x : ℝ) : ℝ :=
  Real.cos (tau * Real.log x) / x

noncomputable def oscKernelDeriv (tau x : ℝ) : ℝ :=
  -(tau * Real.sin (tau * Real.log x) + Real.cos (tau * Real.log x)) / x ^ 2

theorem hasDerivAt_oscKernel (tau : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (oscKernel tau) (oscKernelDeriv tau x) x := by
  unfold oscKernel oscKernelDeriv
  convert
    ((Real.hasDerivAt_cos (tau * Real.log x)).comp x
      ((Real.hasDerivAt_log hx).const_mul tau)).div
        (hasDerivAt_id x) hx using 1 <;>
    (first | rfl | (try simp only [Function.comp_apply, id_eq]) <;> field_simp [hx] <;> ring)

theorem deriv_oscKernel (tau : ℝ) {x : ℝ} (hx : x ≠ 0) :
    deriv (oscKernel tau) x = oscKernelDeriv tau x :=
  (hasDerivAt_oscKernel tau hx).deriv

theorem abs_oscKernel_le_inv {tau x : ℝ} (hx : 0 < x) :
    |oscKernel tau x| ≤ x⁻¹ := by
  rw [oscKernel, abs_div, abs_of_pos hx]
  rw [div_le_iff₀ hx]
  simpa [hx.ne'] using (Real.abs_cos_le_one (tau * Real.log x))

theorem abs_oscKernelDeriv_le {tau x : ℝ} (hx : 0 < x) :
    |oscKernelDeriv tau x| ≤ (1 + |tau|) / x ^ 2 := by
  rw [oscKernelDeriv, abs_div, abs_neg, abs_pow, abs_of_pos hx]
  have htri := abs_add_le
    (tau * Real.sin (tau * Real.log x))
    (Real.cos (tau * Real.log x))
  calc
    |tau * Real.sin (tau * Real.log x) + Real.cos (tau * Real.log x)| / x ^ 2 ≤
        (|tau * Real.sin (tau * Real.log x)| +
          |Real.cos (tau * Real.log x)|) / x ^ 2 := by gcongr
    _ ≤ (|tau| * 1 + 1) / x ^ 2 := by
      gcongr
      · rw [abs_mul]
        gcongr
        exact Real.abs_sin_le_one _
      · exact Real.abs_cos_le_one _
    _ = (1 + |tau|) / x ^ 2 := by ring

noncomputable def oscPrimitive (tau x : ℝ) : ℝ :=
  Real.sin (tau * Real.log x) / tau

theorem hasDerivAt_oscPrimitive {tau x : ℝ} (htau : tau ≠ 0) (hx : x ≠ 0) :
    HasDerivAt (oscPrimitive tau) (oscKernel tau x) x := by
  unfold oscPrimitive oscKernel
  convert
    (((Real.hasDerivAt_sin (tau * Real.log x)).comp x
      ((Real.hasDerivAt_log hx).const_mul tau)).div_const tau) using 1 <;>
    (first | rfl | (try simp only [Function.comp_apply]) <;> field_simp [htau, hx] <;> ring)

theorem integral_oscKernel {A B tau : ℝ}
    (hA : 0 < A) (hB : 0 < B) (htau : tau ≠ 0) :
    (∫ x in A..B, oscKernel tau x) =
      oscPrimitive tau B - oscPrimitive tau A := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    exact hasDerivAt_oscPrimitive htau
      (ne_of_gt (lt_of_lt_of_le (lt_min hA hB) hx.1))
  · apply ContinuousOn.intervalIntegrable
    intro x hx
    exact (hasDerivAt_oscKernel tau
      (ne_of_gt (lt_of_lt_of_le (lt_min hA hB) hx.1))).continuousAt.continuousWithinAt

theorem abs_integral_oscKernel_le {A B tau : ℝ}
    (hA : 0 < A) (hB : 0 < B) (htau : tau ≠ 0) :
    |(∫ x in A..B, oscKernel tau x)| ≤ 2 / |tau| := by
  rw [integral_oscKernel hA hB htau, oscPrimitive, oscPrimitive,
    abs_sub_comm, ← sub_div, abs_div]
  have htauAbs : 0 < |tau| := abs_pos.mpr htau
  apply (div_le_div_iff_of_pos_right htauAbs).2
  calc
    |Real.sin (tau * Real.log A) - Real.sin (tau * Real.log B)| ≤
        |Real.sin (tau * Real.log A)| + |Real.sin (tau * Real.log B)| :=
      abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    _ = 2 := by norm_num

noncomputable def primeLogCoeff (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) else 0

theorem sum_primeLogCoeff_Icc (x : ℝ) :
    ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, primeLogCoeff n = Chebyshev.theta x := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  simp [primeLogCoeff]

theorem sum_primeLogCoeff_Icc_nat (N : ℕ) :
    ∑ n ∈ Finset.Icc 0 N, primeLogCoeff n = Chebyshev.theta N := by
  simpa using sum_primeLogCoeff_Icc (N : ℝ)

noncomputable def thetaError (x : ℝ) : ℝ :=
  Chebyshev.theta x - x

set_option maxHeartbeats 800000 in

theorem weightedPrimeOscillation_abel_identity
    {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) (tau : ℝ) :
    (∑ n ∈ Finset.Ioc A B, oscKernel tau n * primeLogCoeff n) =
      (∫ x in (A : ℝ)..B, oscKernel tau x) +
        oscKernel tau B * thetaError B -
        oscKernel tau A * thetaError A -
        ∫ x in (A : ℝ)..B, oscKernelDeriv tau x * thetaError x := by
  have hAreal : (0 : ℝ) < A := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hA)
  have hBreal : (0 : ℝ) < B := hAreal.trans_le (by exact_mod_cast hAB)
  have hABreal : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hdiff : ∀ x ∈ Set.Icc (A : ℝ) B,
      DifferentiableAt ℝ (oscKernel tau) x := by
    intro x hx
    exact (hasDerivAt_oscKernel tau
      (ne_of_gt (hAreal.trans_le hx.1))).differentiableAt
  have hderivEq : ∀ x ∈ Set.Icc (A : ℝ) B,
      deriv (oscKernel tau) x = oscKernelDeriv tau x := by
    intro x hx
    exact deriv_oscKernel tau (ne_of_gt (hAreal.trans_le hx.1))
  have hDcont : ContinuousOn (oscKernelDeriv tau) (Set.Icc (A : ℝ) B) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    unfold oscKernelDeriv
    have hx0 : x ≠ 0 := ne_of_gt (hAreal.trans_le hx.1)
    fun_prop (disch := positivity)
  have hfint : IntegrableOn (deriv (oscKernel tau)) (Set.Icc (A : ℝ) B) := by
    exact hDcont.integrableOn_Icc.congr_fun
      (fun x hx ↦ (hderivEq x hx).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul'
    primeLogCoeff hAB hdiff hfint
  rw [sum_primeLogCoeff_Icc_nat, sum_primeLogCoeff_Icc_nat] at habel
  simp_rw [sum_primeLogCoeff_Icc] at habel
  rw [← intervalIntegral.integral_of_le hABreal] at habel
  have hthetaInt : IntegrableOn
      (fun x : ℝ ↦ oscKernelDeriv tau x * Chebyshev.theta x)
      (Set.Icc (A : ℝ) B) := by
    have hbase := integrableOn_mul_sum_Icc (m := 0) primeLogCoeff
      (show (0 : ℝ) ≤ A by positivity) hfint
    exact hbase.congr_fun (fun x hx ↦ by
      dsimp only
      rw [hderivEq x hx, sum_primeLogCoeff_Icc]) measurableSet_Icc
  have hxInt : IntegrableOn
      (fun x : ℝ ↦ oscKernelDeriv tau x * x)
      (Set.Icc (A : ℝ) B) := by
    exact (hDcont.mul continuousOn_id).integrableOn_Icc
  have herrInt : IntegrableOn
      (fun x : ℝ ↦ oscKernelDeriv tau x * thetaError x)
      (Set.Icc (A : ℝ) B) := by
    have hsub := hthetaInt.sub hxInt
    exact hsub.congr_fun (fun x hx ↦ by
      change oscKernelDeriv tau x * Chebyshev.theta x -
          oscKernelDeriv tau x * x = oscKernelDeriv tau x * thetaError x
      unfold thetaError
      ring) measurableSet_Icc
  have hkernelInt : IntegrableOn (oscKernel tau) (Set.Icc (A : ℝ) B) := by
    apply ContinuousOn.integrableOn_Icc
    intro x hx
    exact (hasDerivAt_oscKernel tau
      (ne_of_gt (hAreal.trans_le hx.1))).continuousAt.continuousWithinAt
  have hDinterval : IntervalIntegrable (oscKernelDeriv tau) volume (A : ℝ) B := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hABreal]
    exact hDcont.integrableOn_Icc
  have hxInterval : IntervalIntegrable
      (fun x : ℝ ↦ oscKernelDeriv tau x * x) volume (A : ℝ) B := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hABreal]
    exact hxInt
  have herrInterval : IntervalIntegrable
      (fun x : ℝ ↦ oscKernelDeriv tau x * thetaError x)
      volume (A : ℝ) B := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hABreal]
    exact herrInt
  have hkernelInterval : IntervalIntegrable (oscKernel tau) volume (A : ℝ) B := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hABreal]
    exact hkernelInt
  have hibp :
      (∫ x in (A : ℝ)..B,
          oscKernelDeriv tau x * x + oscKernel tau x) =
        oscKernel tau B * B - oscKernel tau A * A := by
    have hibp' := intervalIntegral.integral_deriv_mul_eq_sub
      (a := (A : ℝ)) (b := (B : ℝ))
      (u := oscKernel tau) (v := fun x : ℝ ↦ x)
      (u' := oscKernelDeriv tau) (v' := fun _ : ℝ ↦ 1)
      (fun x hx ↦ hasDerivAt_oscKernel tau
        (ne_of_gt (lt_of_lt_of_le (lt_min hAreal hBreal) hx.1)))
      (fun x _ ↦ hasDerivAt_id x)
      hDinterval continuousOn_const.intervalIntegrable
    simpa only [mul_one] using hibp'
  have hsplit :
      (∫ x in (A : ℝ)..B, oscKernelDeriv tau x * Chebyshev.theta x) =
        (∫ x in (A : ℝ)..B, oscKernelDeriv tau x * x) +
          ∫ x in (A : ℝ)..B, oscKernelDeriv tau x * thetaError x := by
    rw [← intervalIntegral.integral_add hxInterval herrInterval]
    apply intervalIntegral.integral_congr
    intro x hx
    unfold thetaError
    ring
  have hderivIntegral :
      (∫ x in (A : ℝ)..B, deriv (oscKernel tau) x * Chebyshev.theta x) =
        ∫ x in (A : ℝ)..B, oscKernelDeriv tau x * Chebyshev.theta x := by
    apply intervalIntegral.integral_congr
    intro x hx
    change deriv (oscKernel tau) x * Chebyshev.theta x =
      oscKernelDeriv tau x * Chebyshev.theta x
    rw [hderivEq x (by
      simpa [Set.uIcc_of_le hABreal] using hx)]
  rw [hderivIntegral] at habel
  rw [hsplit] at habel
  rw [intervalIntegral.integral_add hxInterval hkernelInterval] at hibp
  rw [habel]
  unfold thetaError
  linarith

set_option maxHeartbeats 800000 in

theorem abs_weightedPrimeOscillation_le_of_thetaError
    {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) {tau delta : ℝ}
    (htau : tau ≠ 0)
    (herror : ∀ x ∈ Set.Icc (A : ℝ) B,
      |thetaError x| ≤ delta * x) :
    |∑ n ∈ Finset.Ioc A B, oscKernel tau n * primeLogCoeff n| ≤
      2 / |tau| + 2 * delta +
        delta * (1 + |tau|) * Real.log ((B : ℝ) / A) := by
  have hAreal : (0 : ℝ) < A := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hA)
  have hBreal : (0 : ℝ) < B := hAreal.trans_le (by exact_mod_cast hAB)
  have hABreal : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hA_mem : (A : ℝ) ∈ Set.Icc (A : ℝ) B := ⟨le_rfl, hABreal⟩
  have hB_mem : (B : ℝ) ∈ Set.Icc (A : ℝ) B := ⟨hABreal, le_rfl⟩
  have hboundA : |oscKernel tau A * thetaError A| ≤ delta := by
    rw [abs_mul]
    calc
      |oscKernel tau A| * |thetaError A| ≤
          (A : ℝ)⁻¹ * (delta * A) :=
        mul_le_mul (abs_oscKernel_le_inv hAreal) (herror A hA_mem)
          (abs_nonneg _) (by positivity)
      _ = delta := by field_simp
  have hboundB : |oscKernel tau B * thetaError B| ≤ delta := by
    rw [abs_mul]
    calc
      |oscKernel tau B| * |thetaError B| ≤
          (B : ℝ)⁻¹ * (delta * B) :=
        mul_le_mul (abs_oscKernel_le_inv hBreal) (herror B hB_mem)
          (abs_nonneg _) (by positivity)
      _ = delta := by field_simp
  have hgInt : IntervalIntegrable
      (fun x : ℝ ↦ delta * (1 + |tau|) / x) volume (A : ℝ) B := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hx0 : x ≠ 0 := ne_of_gt
      (lt_of_lt_of_le (lt_min hAreal hBreal) hx.1)
    exact continuousAt_const.div continuousAt_id hx0
  have hpoint : ∀ x ∈ Set.Ioc (A : ℝ) B,
      |oscKernelDeriv tau x * thetaError x| ≤
        delta * (1 + |tau|) / x := by
    intro x hx
    have hxpos : 0 < x := hAreal.trans hx.1
    have hxIcc : x ∈ Set.Icc (A : ℝ) B := ⟨hx.1.le, hx.2⟩
    rw [abs_mul]
    calc
      |oscKernelDeriv tau x| * |thetaError x| ≤
          ((1 + |tau|) / x ^ 2) * (delta * x) :=
        mul_le_mul (abs_oscKernelDeriv_le hxpos) (herror x hxIcc)
          (abs_nonneg _) (by positivity)
      _ = delta * (1 + |tau|) / x := by field_simp
  have hinterr :
      |∫ x in (A : ℝ)..B, oscKernelDeriv tau x * thetaError x| ≤
        delta * (1 + |tau|) * Real.log ((B : ℝ) / A) := by
    have hnorm :
        ‖∫ x in (A : ℝ)..B, oscKernelDeriv tau x * thetaError x‖ ≤
          ∫ x in (A : ℝ)..B, delta * (1 + |tau|) / x :=
      intervalIntegral.norm_integral_le_of_norm_le
      (μ := volume) hABreal
      (Filter.Eventually.of_forall fun x ↦ by
        intro hx
        simpa only [Real.norm_eq_abs] using hpoint x hx)
      hgInt
    simp only [div_eq_mul_inv] at hnorm
    rw [intervalIntegral.integral_const_mul,
      integral_inv_of_pos hAreal hBreal] at hnorm
    simpa [div_eq_mul_inv, mul_assoc] using hnorm
  rw [weightedPrimeOscillation_abel_identity hA hAB tau]
  have hmain := abs_integral_oscKernel_le hAreal hBreal htau
  have htri :
      |(∫ x in (A : ℝ)..B, oscKernel tau x) +
          oscKernel tau B * thetaError B -
          oscKernel tau A * thetaError A -
          ∫ x in (A : ℝ)..B, oscKernelDeriv tau x * thetaError x| ≤
        |(∫ x in (A : ℝ)..B, oscKernel tau x)| +
          |oscKernel tau B * thetaError B| +
          |oscKernel tau A * thetaError A| +
          |∫ x in (A : ℝ)..B, oscKernelDeriv tau x * thetaError x| := by
    calc
      |(∫ x in (A : ℝ)..B, oscKernel tau x) +
          oscKernel tau B * thetaError B -
          oscKernel tau A * thetaError A -
          ∫ x in (A : ℝ)..B, oscKernelDeriv tau x * thetaError x| ≤
        |(∫ x in (A : ℝ)..B, oscKernel tau x) +
          oscKernel tau B * thetaError B -
          oscKernel tau A * thetaError A| +
          |∫ x in (A : ℝ)..B, oscKernelDeriv tau x * thetaError x| := abs_sub _ _
      _ ≤ (|(∫ x in (A : ℝ)..B, oscKernel tau x) +
          oscKernel tau B * thetaError B| +
          |oscKernel tau A * thetaError A|) +
          |∫ x in (A : ℝ)..B, oscKernelDeriv tau x * thetaError x| := by
        gcongr
        exact abs_sub _ _
      _ ≤ ((|(∫ x in (A : ℝ)..B, oscKernel tau x)| +
          |oscKernel tau B * thetaError B|) +
          |oscKernel tau A * thetaError A|) +
          |∫ x in (A : ℝ)..B, oscKernelDeriv tau x * thetaError x| := by
        gcongr
        exact abs_add_le _ _
      _ = _ := by ring
  exact htri.trans (by linarith)

noncomputable def blockWeightedCoeff (A : ℕ) (tau : ℝ) (n : ℕ) : ℝ :=
  if A < n then oscKernel tau n * primeLogCoeff n else 0

theorem sum_blockWeightedCoeff_Icc (A : ℕ) (tau : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 0 N, blockWeightedCoeff A tau n =
      ∑ n ∈ Finset.Ioc A N, oscKernel tau n * primeLogCoeff n := by
  calc
    (∑ n ∈ Finset.Icc 0 N, blockWeightedCoeff A tau n) =
        ∑ n ∈ Finset.Ioc A N, blockWeightedCoeff A tau n := by
      symm
      apply Finset.sum_subset
      · intro n hn
        have hn' := Finset.mem_Ioc.mp hn
        exact Finset.mem_Icc.mpr ⟨Nat.zero_le n, hn'.2⟩
      · intro n hnIcc hnNot
        have hnIcc' := Finset.mem_Icc.mp hnIcc
        have hnle : n ≤ A := by
          by_contra h
          exact hnNot (Finset.mem_Ioc.mpr ⟨Nat.lt_of_not_ge h, hnIcc'.2⟩)
        simp [blockWeightedCoeff, Nat.not_lt.mpr hnle]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn' := Finset.mem_Ioc.mp hn
      simp [blockWeightedCoeff, hn'.1]

theorem invLog_mul_blockWeightedCoeff_sum_eq_primeOscillation
    {A B : ℕ} (tau : ℝ) :
    (∑ n ∈ Finset.Ioc A B,
        (Real.log (n : ℝ))⁻¹ * blockWeightedCoeff A tau n) =
      ∑ n ∈ (Finset.Ioc A B).filter Nat.Prime, oscKernel tau n := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Finset.mem_Ioc.mp hn
  rw [blockWeightedCoeff, if_pos hn'.1, primeLogCoeff]
  by_cases hp : n.Prime
  · simp only [hp, if_true]
    have hlog : Real.log (n : ℝ) ≠ 0 := ne_of_gt <|
      Real.log_pos (by exact_mod_cast hp.one_lt)
    field_simp [hlog]
  · simp [hp]

noncomputable def invLog (x : ℝ) : ℝ := (Real.log x)⁻¹

noncomputable def invLogDeriv (x : ℝ) : ℝ :=
  -x⁻¹ / Real.log x ^ 2

theorem hasDerivAt_invLog {x : ℝ} (hx : x ≠ 0) (hlog : Real.log x ≠ 0) :
    HasDerivAt invLog (invLogDeriv x) x := by
  unfold invLog invLogDeriv
  convert (Real.hasDerivAt_log hx).inv hlog using 1

theorem deriv_invLog {x : ℝ} (hx : x ≠ 0) (hlog : Real.log x ≠ 0) :
    deriv invLog x = invLogDeriv x :=
  (hasDerivAt_invLog hx hlog).deriv

theorem neg_invLogDeriv_eq {x : ℝ} (hx : 0 < x) :
    -invLogDeriv x = 1 / (x * Real.log x ^ 2) := by
  unfold invLogDeriv
  field_simp

theorem invLog_pos {x : ℝ} (hx : 1 < x) : 0 < invLog x := by
  unfold invLog
  exact inv_pos.mpr (Real.log_pos hx)

set_option maxHeartbeats 800000 in

theorem abs_primeOscillation_le_of_weightedPartial
    {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) {tau K : ℝ}
    (hpartial : ∀ x ∈ Set.Icc (A : ℝ) B,
      |∑ n ∈ Finset.Ioc A ⌊x⌋₊,
          oscKernel tau n * primeLogCoeff n| ≤ K) :
    |∑ n ∈ (Finset.Ioc A B).filter Nat.Prime, oscKernel tau n| ≤
      K * invLog A := by
  have hAreal : (1 : ℝ) < A := by exact_mod_cast hA
  have hApos : (0 : ℝ) < A := zero_lt_one.trans hAreal
  have hBreal : (1 : ℝ) < B := hAreal.trans_le (by exact_mod_cast hAB)
  have hBpos : (0 : ℝ) < B := zero_lt_one.trans hBreal
  have hABreal : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hdiff : ∀ x ∈ Set.Icc (A : ℝ) B,
      DifferentiableAt ℝ invLog x := by
    intro x hx
    have hx1 : 1 < x := hAreal.trans_le hx.1
    exact (hasDerivAt_invLog (ne_of_gt (zero_lt_one.trans hx1))
      (ne_of_gt (Real.log_pos hx1))).differentiableAt
  have hderivEq : ∀ x ∈ Set.Icc (A : ℝ) B,
      deriv invLog x = invLogDeriv x := by
    intro x hx
    have hx1 : 1 < x := hAreal.trans_le hx.1
    exact deriv_invLog (ne_of_gt (zero_lt_one.trans hx1))
      (ne_of_gt (Real.log_pos hx1))
  have hDcont : ContinuousOn invLogDeriv (Set.Icc (A : ℝ) B) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hx1 : 1 < x := hAreal.trans_le hx.1
    have hx0 : x ≠ 0 := ne_of_gt (zero_lt_one.trans hx1)
    have hlog : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx1)
    unfold invLogDeriv
    exact (continuousAt_id.inv₀ hx0).neg.div
      ((Real.continuousAt_log hx0).pow 2) (pow_ne_zero 2 hlog)
  have hfint : IntegrableOn (deriv invLog) (Set.Icc (A : ℝ) B) :=
    hDcont.integrableOn_Icc.congr_fun
      (fun x hx ↦ (hderivEq x hx).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul'
    (blockWeightedCoeff A tau) hAB hdiff hfint
  simp_rw [sum_blockWeightedCoeff_Icc] at habel
  rw [← intervalIntegral.integral_of_le hABreal] at habel
  have hderivIntegral :
      (∫ x in (A : ℝ)..B, deriv invLog x *
          ∑ n ∈ Finset.Ioc A ⌊x⌋₊,
            oscKernel tau n * primeLogCoeff n) =
        ∫ x in (A : ℝ)..B, invLogDeriv x *
          ∑ n ∈ Finset.Ioc A ⌊x⌋₊,
            oscKernel tau n * primeLogCoeff n := by
    apply intervalIntegral.integral_congr
    intro x hx
    change deriv invLog x * _ = invLogDeriv x * _
    rw [hderivEq x (by simpa [Set.uIcc_of_le hABreal] using hx)]
  rw [hderivIntegral] at habel
  have hQB :
      |∑ n ∈ Finset.Ioc A B, oscKernel tau n * primeLogCoeff n| ≤ K := by
    simpa using hpartial (B : ℝ) ⟨hABreal, le_rfl⟩
  have hgInt : IntervalIntegrable
      (fun x : ℝ ↦ K / (x * Real.log x ^ 2)) volume (A : ℝ) B := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hx1 : 1 < x := lt_of_lt_of_le (lt_min hAreal hBreal) hx.1
    have hx0 : x ≠ 0 := ne_of_gt (zero_lt_one.trans hx1)
    have hlog : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx1)
    exact continuousAt_const.div
      (continuousAt_id.mul ((Real.continuousAt_log hx0).pow 2))
      (mul_ne_zero hx0 (pow_ne_zero 2 hlog))
  have hpoint : ∀ x ∈ Set.Ioc (A : ℝ) B,
      |invLogDeriv x *
          ∑ n ∈ Finset.Ioc A ⌊x⌋₊,
            oscKernel tau n * primeLogCoeff n| ≤
        K / (x * Real.log x ^ 2) := by
    intro x hx
    have hx1 : 1 < x := hAreal.trans hx.1
    have hxpos : 0 < x := zero_lt_one.trans hx1
    have hxIcc : x ∈ Set.Icc (A : ℝ) B := ⟨hx.1.le, hx.2⟩
    have hQ := hpartial x hxIcc
    have hlog : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx1)
    have hdenpos : 0 < x * Real.log x ^ 2 :=
      mul_pos hxpos (sq_pos_of_ne_zero hlog)
    have hDneg : invLogDeriv x ≤ 0 := by
      rw [← neg_nonneg]
      rw [neg_invLogDeriv_eq hxpos]
      positivity
    rw [abs_mul, abs_of_nonpos hDneg, neg_invLogDeriv_eq hxpos]
    calc
      (1 / (x * Real.log x ^ 2)) *
          |∑ n ∈ Finset.Ioc A ⌊x⌋₊,
            oscKernel tau n * primeLogCoeff n| ≤
          (1 / (x * Real.log x ^ 2)) * K := by
        gcongr
      _ = K / (x * Real.log x ^ 2) := by ring
  have hnegDInt : IntervalIntegrable (fun x : ℝ ↦ -invLogDeriv x)
      volume (A : ℝ) B := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hABreal]
    exact hDcont.neg.integrableOn_Icc
  have hnegDeval :
      (∫ x in (A : ℝ)..B, -invLogDeriv x) = invLog A - invLog B := by
    have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (A : ℝ)) (b := (B : ℝ))
      (f := fun x ↦ -invLog x) (f' := fun x ↦ -invLogDeriv x)
      (fun x hx ↦ by
        have hx1 : 1 < x := lt_of_lt_of_le (lt_min hAreal hBreal) hx.1
        exact (hasDerivAt_invLog (ne_of_gt (zero_lt_one.trans hx1))
          (ne_of_gt (Real.log_pos hx1))).neg)
      hnegDInt
    simpa [sub_eq_add_neg, add_comm] using hfund
  have hgeval :
      (∫ x in (A : ℝ)..B, K / (x * Real.log x ^ 2)) =
        K * (invLog A - invLog B) := by
    calc
      (∫ x in (A : ℝ)..B, K / (x * Real.log x ^ 2)) =
          ∫ x in (A : ℝ)..B, K * (-invLogDeriv x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        have hxpos : 0 < x := zero_lt_one.trans <|
          lt_of_lt_of_le (lt_min hAreal hBreal) hx.1
        change K / (x * Real.log x ^ 2) = K * (-invLogDeriv x)
        rw [neg_invLogDeriv_eq hxpos]
        ring
      _ = K * (∫ x in (A : ℝ)..B, -invLogDeriv x) := by
        rw [intervalIntegral.integral_const_mul]
      _ = _ := by rw [hnegDeval]
  have hinterr :
      |∫ x in (A : ℝ)..B, invLogDeriv x *
          ∑ n ∈ Finset.Ioc A ⌊x⌋₊,
            oscKernel tau n * primeLogCoeff n| ≤
        K * (invLog A - invLog B) := by
    have hnorm :
        ‖∫ x in (A : ℝ)..B, invLogDeriv x *
            ∑ n ∈ Finset.Ioc A ⌊x⌋₊,
              oscKernel tau n * primeLogCoeff n‖ ≤
          ∫ x in (A : ℝ)..B, K / (x * Real.log x ^ 2) :=
      intervalIntegral.norm_integral_le_of_norm_le
        (μ := volume) hABreal
        (Filter.Eventually.of_forall fun x ↦ by
          intro hx
          simpa only [Real.norm_eq_abs] using hpoint x hx)
        hgInt
    rw [Real.norm_eq_abs, hgeval] at hnorm
    exact hnorm
  rw [← invLog_mul_blockWeightedCoeff_sum_eq_primeOscillation
    tau]
  change |∑ n ∈ Finset.Ioc A B,
    invLog n * blockWeightedCoeff A tau n| ≤ K * invLog A
  rw [habel]
  simp only [Finset.Ioc_self, Finset.sum_empty, mul_zero, sub_zero]
  have hlogB : 0 < invLog B := invLog_pos hBreal
  calc
    |invLog B *
        ∑ n ∈ Finset.Ioc A B, oscKernel tau n * primeLogCoeff n -
        ∫ x in (A : ℝ)..B, invLogDeriv x *
          ∑ n ∈ Finset.Ioc A ⌊x⌋₊,
            oscKernel tau n * primeLogCoeff n| ≤
        |invLog B *
          ∑ n ∈ Finset.Ioc A B, oscKernel tau n * primeLogCoeff n| +
          |∫ x in (A : ℝ)..B, invLogDeriv x *
            ∑ n ∈ Finset.Ioc A ⌊x⌋₊,
              oscKernel tau n * primeLogCoeff n| := abs_sub _ _
    _ ≤ invLog B * K + K * (invLog A - invLog B) := by
      gcongr
      rw [abs_mul, abs_of_pos hlogB]
      gcongr
    _ = K * invLog A := by ring

set_option maxHeartbeats 800000 in

theorem abs_primeOscillation_le_of_thetaError
    {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) {tau delta : ℝ}
    (htau : tau ≠ 0) (hdelta : 0 ≤ delta)
    (herror : ∀ x ∈ Set.Icc (A : ℝ) B,
      |thetaError x| ≤ delta * x) :
    |∑ n ∈ (Finset.Ioc A B).filter Nat.Prime, oscKernel tau n| ≤
      (2 / |tau| + 2 * delta +
        delta * (1 + |tau|) * Real.log ((B : ℝ) / A)) * invLog A := by
  let K : ℝ := 2 / |tau| + 2 * delta +
    delta * (1 + |tau|) * Real.log ((B : ℝ) / A)
  have hApos : (0 : ℝ) < A := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hA)
  have hBpos : (0 : ℝ) < B := hApos.trans_le (by exact_mod_cast hAB)
  have hratioOne : (1 : ℝ) ≤ (B : ℝ) / A := by
    rw [le_div_iff₀ hApos]
    simpa using (show (A : ℝ) ≤ B by exact_mod_cast hAB)
  have hlognonneg : 0 ≤ Real.log ((B : ℝ) / A) :=
    Real.log_nonneg hratioOne
  apply abs_primeOscillation_le_of_weightedPartial hA hAB
  intro x hx
  have hxnonneg : (0 : ℝ) ≤ x := hApos.le.trans hx.1
  have hAN : A ≤ ⌊x⌋₊ := Nat.le_floor hx.1
  have hNB : ⌊x⌋₊ ≤ B := by
    simpa using Nat.floor_le_floor hx.2
  have herrorN : ∀ y ∈ Set.Icc (A : ℝ) (⌊x⌋₊ : ℝ),
      |thetaError y| ≤ delta * y := by
    intro y hy
    apply herror y
    exact ⟨hy.1, hy.2.trans (by exact_mod_cast hNB)⟩
  have hweighted := abs_weightedPrimeOscillation_le_of_thetaError
    (show 1 ≤ A by omega) hAN htau herrorN
  apply hweighted.trans
  have hratio : ((⌊x⌋₊ : ℝ) / A) ≤ (B : ℝ) / A := by
    exact div_le_div_of_nonneg_right (by exact_mod_cast hNB) hApos.le
  have hleftpos : 0 < ((⌊x⌋₊ : ℝ) / A) := by
    apply div_pos _ hApos
    exact hApos.trans_le (by exact_mod_cast hAN)
  have hrightpos : 0 < ((B : ℝ) / A) := by positivity
  have hlog : Real.log ((⌊x⌋₊ : ℝ) / A) ≤
      Real.log ((B : ℝ) / A) :=
    Real.strictMonoOn_log.monotoneOn hleftpos hrightpos hratio
  gcongr

theorem exists_mediumThetaError :
    ∃ c > 0, ∃ C > 0, ∃ X₀ : ℝ, 2 ≤ X₀ ∧
      ∀ x ≥ X₀,
        |thetaError x| ≤
          (C * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10)) +
            2 * Real.log x / Real.sqrt x) * x := by
  obtain ⟨c, hc, hpnt⟩ := MediumPNT
  obtain ⟨C, hC, hbig⟩ := hpnt.exists_pos
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hbig.bound
  refine ⟨c, hc, C, hC, max X 2, le_max_right _ _, ?_⟩
  intro x hx
  have hxX : X ≤ x := (le_max_left X 2).trans hx
  have hx2 : 2 ≤ x := (le_max_right X 2).trans hx
  have hxpos : 0 < x := zero_lt_two.trans_le hx2
  have hpsiRaw := hX x hxX
  have hpsi : |Chebyshev.psi x - x| ≤
      C * (x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) := by
    simpa [Pi.sub_apply, Real.norm_eq_abs, abs_of_pos hxpos,
      abs_of_pos (Real.exp_pos _)] using hpsiRaw
  have hpsitheta := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log
    (show 1 ≤ x by linarith)
  have htri : |thetaError x| ≤
      |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := by
    unfold thetaError
    have := abs_add_le (Chebyshev.theta x - Chebyshev.psi x)
      (Chebyshev.psi x - x)
    rw [abs_sub_comm (Chebyshev.theta x) (Chebyshev.psi x)] at this
    convert this using 1 <;> ring
  have hsqrtpos : 0 < Real.sqrt x := Real.sqrt_pos.2 hxpos
  calc
    |thetaError x| ≤
        |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := htri
    _ ≤ C * (x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) +
        2 * Real.sqrt x * Real.log x := add_le_add hpsi hpsitheta
    _ = (C * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10)) +
          2 * Real.log x / Real.sqrt x) * x := by
      field_simp [hsqrtpos.ne']
      ring_nf
      rw [Real.sq_sqrt hxpos.le]

noncomputable def mediumThetaBlockDelta (c C : ℝ) (A B : ℕ) : ℝ :=
  C * Real.exp (-c * Real.log (A : ℝ) ^ ((1 : ℝ) / 10)) +
    2 * Real.log (B : ℝ) / Real.sqrt A

set_option maxHeartbeats 800000 in

theorem thetaError_le_mediumThetaBlockDelta
    {c C X₀ : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    (htheta : ∀ x ≥ X₀,
      |thetaError x| ≤
        (C * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10)) +
          2 * Real.log x / Real.sqrt x) * x)
    {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) (hX₀ : X₀ ≤ A)
    {x : ℝ} (hx : x ∈ Set.Icc (A : ℝ) B) :
    |thetaError x| ≤ mediumThetaBlockDelta c C A B * x := by
  have hApos : (0 : ℝ) < A := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hA)
  have hAone : (1 : ℝ) < A := by exact_mod_cast hA
  have hBpos : (0 : ℝ) < B := hApos.trans_le (by exact_mod_cast hAB)
  have hxpos : 0 < x := hApos.trans_le hx.1
  have hxone : 1 < x := hAone.trans_le hx.1
  have hthetaX := htheta x (hX₀.trans hx.1)
  apply hthetaX.trans
  apply mul_le_mul_of_nonneg_right _ hxpos.le
  have hlogAx : Real.log (A : ℝ) ≤ Real.log x :=
    Real.strictMonoOn_log.monotoneOn hApos hxpos hx.1
  have hlogA0 : 0 ≤ Real.log (A : ℝ) := Real.log_nonneg hAone.le
  have hrpow : Real.log (A : ℝ) ^ ((1 : ℝ) / 10) ≤
      Real.log x ^ ((1 : ℝ) / 10) :=
    Real.rpow_le_rpow hlogA0 hlogAx (by norm_num)
  have hexp : Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10)) ≤
      Real.exp (-c * Real.log (A : ℝ) ^ ((1 : ℝ) / 10)) := by
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left hrpow (neg_nonpos.mpr hc.le)
  have hlogxB : Real.log x ≤ Real.log (B : ℝ) :=
    Real.strictMonoOn_log.monotoneOn hxpos hBpos hx.2
  have hsqrtApos : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.2 hApos
  have hsqrtAx : Real.sqrt (A : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx.1
  have hlogB0 : 0 ≤ Real.log (B : ℝ) := by
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
  have hdiv : Real.log x / Real.sqrt x ≤
      Real.log (B : ℝ) / Real.sqrt A :=
    div_le_div₀ hlogB0 hlogxB hsqrtApos hsqrtAx
  unfold mediumThetaBlockDelta
  have hdiv2 := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2)
  exact add_le_add (mul_le_mul_of_nonneg_left hexp hC)
    (by simpa [mul_div_assoc] using hdiv2)

theorem exists_mediumPNT_primeOscillation_bound :
    ∃ c > 0, ∃ C > 0, ∃ X₀ : ℝ, 2 ≤ X₀ ∧
      ∀ (A B : ℕ), X₀ ≤ A → 2 ≤ A → A ≤ B →
        ∀ tau : ℝ, tau ≠ 0 →
          |∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
              Real.cos (tau * Real.log (p : ℝ)) / p| ≤
            (2 / |tau| + 2 * mediumThetaBlockDelta c C A B +
              mediumThetaBlockDelta c C A B * (1 + |tau|) *
                Real.log ((B : ℝ) / A)) * invLog A := by
  obtain ⟨c, hc, C, hC, X₀, hX₀two, htheta⟩ := exists_mediumThetaError
  refine ⟨c, hc, C, hC, X₀, hX₀two, ?_⟩
  intro A B hX₀A hA hAB tau htau
  have hdelta : 0 ≤ mediumThetaBlockDelta c C A B := by
    unfold mediumThetaBlockDelta
    have hApos : (0 : ℝ) < A := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_two hA)
    have hlogB : 0 ≤ Real.log (B : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
    have hsqrtA : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.2 hApos
    positivity
  have h := abs_primeOscillation_le_of_thetaError
    hA hAB htau hdelta
    (fun x hx ↦ thetaError_le_mediumThetaBlockDelta
      hc hC.le htheta hA hAB hX₀A hx)
  simpa only [oscKernel] using h

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/SmoothContribution.lean.
section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem520
















def smoothContributionBad (z y : ℕ) (threshold : ℝ) : Set Omega :=
  {omega | threshold < |Ψ omega z y|}






theorem measureReal_smoothContributionBad_le
    (z y : ℕ) {threshold : ℝ} (hthreshold : 0 < threshold) :
    μ.real (smoothContributionBad z y threshold) ≤
      (Nat.smoothNumbersUpTo z (y + 1)).card / threshold ^ 2 := by
  let W : Omega → ℝ := fun omega => |Ψ omega z y| ^ 2
  have hWnonneg : 0 ≤ᵐ[μ] W := ae_of_all μ fun _ => sq_nonneg _
  have hWint : Integrable W μ := by
    simpa only [W, Real.norm_eq_abs] using
      (memLp_two_Ψ z y).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hmarkov :=
    mul_meas_ge_le_integral_of_nonneg (μ := μ) hWnonneg hWint
      (threshold ^ 2)
  have hsubset :
      smoothContributionBad z y threshold ⊆
        {omega | threshold ^ 2 ≤ W omega} := by
    intro omega homega
    change threshold < |Ψ omega z y| at homega
    exact le_of_lt ((sq_lt_sq₀ hthreshold.le (abs_nonneg _)).mpr homega)
  have hmoment : (∫ omega, W omega ∂μ) ≤
      (Nat.smoothNumbersUpTo z (y + 1)).card := by
    simpa only [W] using integral_sq_Ψ_le_smoothNumbersUpTo_card z y
  have hmul :
      threshold ^ 2 * μ.real (smoothContributionBad z y threshold) ≤
        (Nat.smoothNumbersUpTo z (y + 1)).card :=
    calc
      threshold ^ 2 * μ.real (smoothContributionBad z y threshold)
          ≤ threshold ^ 2 * μ.real {omega | threshold ^ 2 ≤ W omega} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsubset) (sq_nonneg _)
      _ ≤ ∫ omega, W omega ∂μ := hmarkov
      _ ≤ (Nat.smoothNumbersUpTo z (y + 1)).card := hmoment
  apply (le_div_iff₀ (sq_pos_of_pos hthreshold)).mpr
  rw [mul_comm]
  exact hmul





def smoothContributionFailure
    (tests : ℕ → Finset ℕ) (z : ℕ → ℕ → ℕ) (cutoff : ℕ → ℕ)
    (threshold : ℕ → ℝ) (ell : ℕ) : Set Omega :=
  {omega |
    ∃ r ∈ tests ell,
      threshold ell < |Ψ omega (z ell r) (cutoff ell)|}



noncomputable def smoothContributionSecondMomentBudget
    (tests : ℕ → Finset ℕ) (z : ℕ → ℕ → ℕ) (cutoff : ℕ → ℕ)
    (threshold : ℕ → ℝ) (ell : ℕ) : ℝ :=
  ∑ r ∈ tests ell,
    (Nat.smoothNumbersUpTo (z ell r) (cutoff ell + 1)).card /
      threshold ell ^ 2



theorem measureReal_smoothContributionFailure_le
    (tests : ℕ → Finset ℕ) (z : ℕ → ℕ → ℕ) (cutoff : ℕ → ℕ)
    (threshold : ℕ → ℝ) (hthreshold : ∀ ell, 0 < threshold ell)
    (ell : ℕ) :
    μ.real (smoothContributionFailure tests z cutoff threshold ell) ≤
      smoothContributionSecondMomentBudget tests z cutoff threshold ell := by
  let point : ℕ → Set Omega := fun r =>
    smoothContributionBad (z ell r) (cutoff ell) (threshold ell)
  have hfailure :
      smoothContributionFailure tests z cutoff threshold ell =
        ⋃ r ∈ tests ell, point r := by
    ext omega
    simp only [smoothContributionFailure, point, smoothContributionBad,
      Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
  rw [hfailure]
  calc
    μ.real (⋃ r ∈ tests ell, point r)
        ≤ ∑ r ∈ tests ell, μ.real (point r) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ r ∈ tests ell,
        (Nat.smoothNumbersUpTo (z ell r) (cutoff ell + 1)).card /
          threshold ell ^ 2 := by
      gcongr with r hr
      exact measureReal_smoothContributionBad_le
        (z ell r) (cutoff ell) (hthreshold ell)
    _ = smoothContributionSecondMomentBudget tests z cutoff threshold ell := rfl



theorem summable_measureReal_smoothContributionFailure
    (tests : ℕ → Finset ℕ) (z : ℕ → ℕ → ℕ) (cutoff : ℕ → ℕ)
    (threshold : ℕ → ℝ) (hthreshold : ∀ ell, 0 < threshold ell)
    (hbudget : Summable fun ell =>
      smoothContributionSecondMomentBudget tests z cutoff threshold ell) :
    Summable fun ell =>
      μ.real (smoothContributionFailure tests z cutoff threshold ell) := by
  apply Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) _ hbudget
  intro ell
  exact measureReal_smoothContributionFailure_le
    tests z cutoff threshold hthreshold ell




theorem ae_eventually_smoothContribution_le_of_summable_budget
    (tests : ℕ → Finset ℕ) (z : ℕ → ℕ → ℕ) (cutoff : ℕ → ℕ)
    (threshold : ℕ → ℝ) (hthreshold : ∀ ell, 0 < threshold ell)
    (hbudget : Summable fun ell =>
      smoothContributionSecondMomentBudget tests z cutoff threshold ell) :
    ∀ᵐ omega ∂μ, ∀ᶠ ell : ℕ in atTop,
      ∀ r ∈ tests ell,
        |Ψ omega (z ell r) (cutoff ell)| ≤ threshold ell := by
  have hsummable := summable_measureReal_smoothContributionFailure
    tests z cutoff threshold hthreshold hbudget
  have hbc : ∀ᵐ omega ∂μ, ∀ᶠ ell : ℕ in atTop,
      omega ∉ smoothContributionFailure tests z cutoff threshold ell := by
    apply ae_eventually_notMem
    have heq :
        (fun ell => μ (smoothContributionFailure tests z cutoff threshold ell)) =
          (fun ell => ENNReal.ofReal
            (μ.real (smoothContributionFailure tests z cutoff threshold ell))) := by
      funext ell
      exact (ofReal_measureReal
        (μ := μ)
        (s := smoothContributionFailure tests z cutoff threshold ell)).symm
    rw [heq]
    exact hsummable.tsum_ofReal_ne_top
  filter_upwards [hbc] with omega homega
  filter_upwards [homega] with ell hell
  intro r hr
  by_contra hnot
  exact hell ⟨r, hr, lt_of_not_ge hnot⟩












private noncomputable def smoothRankinWeight (sigma : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-sigma)
  map_one' := by simp
  map_mul' m n := by
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]

private def smoothUpToEmbedding (z y : ℕ) :
    {n // n ∈ Nat.smoothNumbersUpTo z y} ↪ y.smoothNumbers where
  toFun n := ⟨n.1, (Nat.mem_smoothNumbersUpTo.mp n.2).2⟩
  inj' a b h := by
    apply Subtype.ext
    exact congrArg (fun x : y.smoothNumbers => (x : ℕ)) h

private def smoothSubtypeFinset (z y : ℕ) : Finset y.smoothNumbers :=
  (Nat.smoothNumbersUpTo z y).attach.map (smoothUpToEmbedding z y)

@[simp] private theorem card_smoothSubtypeFinset (z y : ℕ) :
    (smoothSubtypeFinset z y).card =
      (Nat.smoothNumbersUpTo z y).card := by
  simp [smoothSubtypeFinset]

private theorem mem_smoothSubtypeFinset {z y : ℕ} {m : y.smoothNumbers} :
    m ∈ smoothSubtypeFinset z y ↔ m.1 ≤ z := by
  constructor
  · intro hm
    rw [smoothSubtypeFinset, Finset.mem_map] at hm
    rcases hm with ⟨a, _ha, hma⟩
    rw [← hma]
    exact (Nat.mem_smoothNumbersUpTo.mp a.2).1
  · intro hm
    rw [smoothSubtypeFinset, Finset.mem_map]
    let a : {n // n ∈ Nat.smoothNumbersUpTo z y} :=
      ⟨m.1, Nat.mem_smoothNumbersUpTo.mpr ⟨hm, m.2⟩⟩
    refine ⟨a, Finset.mem_attach _ _, ?_⟩
    apply Subtype.ext
    rfl




theorem card_smoothNumbersUpTo_le_rankinProduct
    {sigma : ℝ} (hsigma : 0 < sigma) (z y : ℕ) :
    ((Nat.smoothNumbersUpTo z y).card : ℝ) ≤
      (z : ℝ) ^ sigma *
        ∏ p ∈ y.primesBelow, (1 - (p : ℝ) ^ (-sigma))⁻¹ := by
  by_cases hz : z = 0
  · subst z
    have hempty : Nat.smoothNumbersUpTo 0 y = ∅ := by
      ext n
      simp only [Nat.mem_smoothNumbersUpTo, Finset.notMem_empty, iff_false]
      rintro ⟨hn, hsmooth⟩
      exact hsmooth.1 (Nat.eq_zero_of_le_zero hn)
    rw [hempty]
    simp [Real.zero_rpow hsigma.ne']
  have hzpos : 0 < z := Nat.pos_of_ne_zero hz
  have heuler :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := smoothRankinWeight sigma)
      (fun {p} hp => by
        change |(p : ℝ) ^ (-sigma)| < 1
        have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
        rw [abs_of_pos (Real.rpow_pos_of_pos hp0 _)]
        rw [Real.rpow_neg hp0.le]
        exact inv_lt_one_of_one_lt₀
          (Real.one_lt_rpow (by exact_mod_cast hp.one_lt) hsigma)) y
  have hpoint (m : y.smoothNumbers) (hm : m ∈ smoothSubtypeFinset z y) :
      (1 : ℝ) ≤ (z : ℝ) ^ sigma * smoothRankinWeight sigma m := by
    have hmpos : 0 < (m : ℕ) := Nat.pos_of_ne_zero m.property.1
    have hmposR : 0 < (m : ℝ) := by exact_mod_cast hmpos
    have hmz : (m : ℝ) ≤ (z : ℝ) := by
      exact_mod_cast (mem_smoothSubtypeFinset.mp hm)
    have hpowers : (m : ℝ) ^ sigma ≤ (z : ℝ) ^ sigma :=
      Real.rpow_le_rpow hmposR.le hmz hsigma.le
    change 1 ≤ (z : ℝ) ^ sigma * (m : ℝ) ^ (-sigma)
    rw [Real.rpow_neg hmposR.le]
    calc
      (1 : ℝ) = (m : ℝ) ^ sigma * ((m : ℝ) ^ sigma)⁻¹ := by
        exact (mul_inv_cancel₀ (Real.rpow_pos_of_pos hmposR sigma).ne').symm
      _ ≤ (z : ℝ) ^ sigma * ((m : ℝ) ^ sigma)⁻¹ :=
        mul_le_mul_of_nonneg_right hpowers
          (inv_nonneg.mpr (Real.rpow_nonneg hmposR.le _))
  calc
    ((Nat.smoothNumbersUpTo z y).card : ℝ)
        = ∑ _m ∈ smoothSubtypeFinset z y, (1 : ℝ) := by simp
    _ ≤ ∑ m ∈ smoothSubtypeFinset z y,
        (z : ℝ) ^ sigma * smoothRankinWeight sigma m := by
      gcongr with m hm
      exact hpoint m hm
    _ = (z : ℝ) ^ sigma *
        ∑ m ∈ smoothSubtypeFinset z y, smoothRankinWeight sigma m := by
      rw [Finset.mul_sum]
    _ ≤ (z : ℝ) ^ sigma *
        ∑' m : y.smoothNumbers, smoothRankinWeight sigma m := by
      gcongr
      exact heuler.2.summable.sum_le_tsum (smoothSubtypeFinset z y)
        (fun _m _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ = (z : ℝ) ^ sigma *
        ∏ p ∈ y.primesBelow, (1 - (p : ℝ) ^ (-sigma))⁻¹ := by
      rw [heuler.2.tsum_eq]
      simp [smoothRankinWeight]



noncomputable def smoothContributionRankinBudget
    (tests : ℕ → Finset ℕ) (z : ℕ → ℕ → ℕ) (cutoff : ℕ → ℕ)
    (threshold sigma : ℕ → ℝ) (ell : ℕ) : ℝ :=
  ∑ r ∈ tests ell,
    ((z ell r : ℝ) ^ sigma ell *
      ∏ p ∈ (cutoff ell + 1).primesBelow,
        (1 - (p : ℝ) ^ (-sigma ell))⁻¹) /
      threshold ell ^ 2

theorem smoothContributionSecondMomentBudget_le_rankin
    (tests : ℕ → Finset ℕ) (z : ℕ → ℕ → ℕ) (cutoff : ℕ → ℕ)
    (threshold sigma : ℕ → ℝ) (hsigma : ∀ ell, 0 < sigma ell)
    (ell : ℕ) :
    smoothContributionSecondMomentBudget tests z cutoff threshold ell ≤
      smoothContributionRankinBudget tests z cutoff threshold sigma ell := by
  unfold smoothContributionSecondMomentBudget smoothContributionRankinBudget
  gcongr with r hr
  exact card_smoothNumbersUpTo_le_rankinProduct
    (hsigma ell) (z ell r) (cutoff ell + 1)





theorem ae_eventually_smoothContribution_le_of_rankin
    (tests : ℕ → Finset ℕ) (z : ℕ → ℕ → ℕ) (cutoff : ℕ → ℕ)
    (threshold sigma : ℕ → ℝ)
    (hthreshold : ∀ ell, 0 < threshold ell)
    (hsigma : ∀ ell, 0 < sigma ell)
    (hsummable : Summable fun ell =>
      smoothContributionRankinBudget tests z cutoff threshold sigma ell) :
    ∀ᵐ omega ∂μ, ∀ᶠ ell : ℕ in atTop,
      ∀ r ∈ tests ell,
        |Ψ omega (z ell r) (cutoff ell)| ≤ threshold ell := by
  apply ae_eventually_smoothContribution_le_of_summable_budget
    tests z cutoff threshold hthreshold
  apply Summable.of_nonneg_of_le
  · intro ell
    unfold smoothContributionSecondMomentBudget
    positivity
  · intro ell
    exact smoothContributionSecondMomentBudget_le_rankin
      tests z cutoff threshold sigma hsigma ell
  · exact hsummable











noncomputable def smoothContributionUniformBudget
    (tests : ℕ → Finset ℕ) (cardinalityBound threshold : ℕ → ℝ)
    (ell : ℕ) : ℝ :=
  (tests ell).card * cardinalityBound ell / threshold ell ^ 2

theorem smoothContributionSecondMomentBudget_le_uniform
    (tests : ℕ → Finset ℕ) (z : ℕ → ℕ → ℕ) (cutoff : ℕ → ℕ)
    (threshold cardinalityBound : ℕ → ℝ)
    (hcard : ∀ ell r, r ∈ tests ell →
      ((Nat.smoothNumbersUpTo (z ell r) (cutoff ell + 1)).card : ℝ) ≤
        cardinalityBound ell)
    (ell : ℕ) :
    smoothContributionSecondMomentBudget tests z cutoff threshold ell ≤
      smoothContributionUniformBudget tests cardinalityBound threshold ell := by
  unfold smoothContributionSecondMomentBudget smoothContributionUniformBudget
  calc
    (∑ r ∈ tests ell,
        (Nat.smoothNumbersUpTo (z ell r) (cutoff ell + 1)).card /
          threshold ell ^ 2)
        ≤ ∑ _r ∈ tests ell,
            cardinalityBound ell / threshold ell ^ 2 := by
      gcongr with r hr
      exact hcard ell r hr
    _ = (tests ell).card * cardinalityBound ell / threshold ell ^ 2 := by
      simp [mul_div_assoc]



theorem ae_eventually_smoothContribution_le_of_uniform_cardinality
    (tests : ℕ → Finset ℕ) (z : ℕ → ℕ → ℕ) (cutoff : ℕ → ℕ)
    (threshold cardinalityBound : ℕ → ℝ)
    (hthreshold : ∀ ell, 0 < threshold ell)
    (hcard : ∀ ell r, r ∈ tests ell →
      ((Nat.smoothNumbersUpTo (z ell r) (cutoff ell + 1)).card : ℝ) ≤
        cardinalityBound ell)
    (hsummable : Summable fun ell =>
      smoothContributionUniformBudget tests cardinalityBound threshold ell) :
    ∀ᵐ omega ∂μ, ∀ᶠ ell : ℕ in atTop,
      ∀ r ∈ tests ell,
        |Ψ omega (z ell r) (cutoff ell)| ≤ threshold ell := by
  apply ae_eventually_smoothContribution_le_of_summable_budget
    tests z cutoff threshold hthreshold
  apply Summable.of_nonneg_of_le
  · intro ell
    unfold smoothContributionSecondMomentBudget
    positivity
  · intro ell
    exact smoothContributionSecondMomentBudget_le_uniform
      tests z cutoff threshold cardinalityBound hcard ell
  · exact hsummable

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/Equation16.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem520















theorem integral_Lp_integral_le
    {Z Ω' : Type*} [MeasurableSpace Z] [MeasurableSpace Ω']
    {ν : Measure Z} {μ' : Measure Ω'} [SFinite ν] [SFinite μ']
    {F : Z → Ω' → ℝ}
    (hF : Measurable (fun x : Z × Ω' ↦ F x.1 x.2))
    (hF_nonneg : ∀ z ω, 0 ≤ F z ω)
    {p : ℝ} (hp : 1 ≤ p)
    (h_integrable_inner : ∀ ω, Integrable (fun z ↦ F z ω) ν)
    (h_integrable_outer : Integrable
      (fun ω ↦ (∫ z, F z ω ∂ν) ^ p) μ')
    (h_integrable_slice : ∀ z, Integrable (fun ω ↦ F z ω ^ p) μ')
    (h_integrable_rhs : Integrable
      (fun z ↦ (∫ ω, F z ω ^ p ∂μ') ^ (1 / p)) ν) :
    (∫ ω, (∫ z, F z ω ∂ν) ^ p ∂μ') ^ (1 / p) ≤
      ∫ z, (∫ ω, F z ω ^ p ∂μ') ^ (1 / p) ∂ν := by
  let G : Z → Ω' → ℝ≥0∞ := fun z ω ↦ ENNReal.ofReal (F z ω)
  let A : Ω' → ℝ := fun ω ↦ ∫ z, F z ω ∂ν
  let B : Z → ℝ := fun z ↦ ∫ ω, F z ω ^ p ∂μ'
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hG : Measurable (fun x : Z × Ω' ↦ G x.1 x.2) := by
    exact ENNReal.measurable_ofReal.comp hF
  have hA_nonneg (ω : Ω') : 0 ≤ A ω :=
    integral_nonneg fun z ↦ hF_nonneg z ω
  have hB_nonneg (z : Z) : 0 ≤ B z :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (hF_nonneg z ω) p
  have hinner (ω : Ω') :
      (∫⁻ z, G z ω ∂ν) = ENNReal.ofReal (A ω) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal (h_integrable_inner ω)
      (ae_of_all ν fun z ↦ hF_nonneg z ω)
  have hslice (z : Z) :
      (∫⁻ ω, G z ω ^ p ∂μ') = ENNReal.ofReal (B z) := by
    calc
      (∫⁻ ω, G z ω ^ p ∂μ') =
          ∫⁻ ω, ENNReal.ofReal (F z ω ^ p) ∂μ' := by
        apply lintegral_congr
        intro ω
        exact ENNReal.ofReal_rpow_of_nonneg (hF_nonneg z ω) hp0
      _ = ENNReal.ofReal (∫ ω, F z ω ^ p ∂μ') :=
        (ofReal_integral_eq_lintegral_ofReal (h_integrable_slice z)
          (ae_of_all μ' fun ω ↦ Real.rpow_nonneg (hF_nonneg z ω) p)).symm
      _ = ENNReal.ofReal (B z) := rfl
  have hleft :
      (∫⁻ ω, (∫⁻ z, G z ω ∂ν) ^ p ∂μ') =
        ENNReal.ofReal (∫ ω, A ω ^ p ∂μ') := by
    calc
      (∫⁻ ω, (∫⁻ z, G z ω ∂ν) ^ p ∂μ') =
          ∫⁻ ω, ENNReal.ofReal (A ω ^ p) ∂μ' := by
        apply lintegral_congr
        intro ω
        rw [hinner]
        exact ENNReal.ofReal_rpow_of_nonneg (hA_nonneg ω) hp0
      _ = ENNReal.ofReal (∫ ω, A ω ^ p ∂μ') :=
        (ofReal_integral_eq_lintegral_ofReal h_integrable_outer
          (ae_of_all μ' fun ω ↦ Real.rpow_nonneg (hA_nonneg ω) p)).symm
  have hright :
      (∫⁻ z, (∫⁻ ω, G z ω ^ p ∂μ') ^ (1 / p) ∂ν) =
        ENNReal.ofReal (∫ z, B z ^ (1 / p) ∂ν) := by
    calc
      (∫⁻ z, (∫⁻ ω, G z ω ^ p ∂μ') ^ (1 / p) ∂ν) =
          ∫⁻ z, ENNReal.ofReal (B z ^ (1 / p)) ∂ν := by
        apply lintegral_congr
        intro z
        rw [hslice]
        exact ENNReal.ofReal_rpow_of_nonneg (hB_nonneg z) (by positivity)
      _ = ENNReal.ofReal (∫ z, B z ^ (1 / p) ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal h_integrable_rhs
          (ae_of_all ν fun z ↦ Real.rpow_nonneg (hB_nonneg z) (1 / p))).symm
  have hmink := IntegralMinkowski.lintegral_Lp_lintegral_le hG hp (by
    rw [hleft]
    exact ENNReal.ofReal_ne_top)
  rw [hleft, hright] at hmink
  rw [ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (hA_nonneg ω) p)
    (by positivity)] at hmink
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun z ↦ Real.rpow_nonneg (hB_nonneg z) (1 / p))).mp hmink


theorem integral_natLp_integral_le
    {Z Ω' : Type*} [MeasurableSpace Z] [MeasurableSpace Ω']
    {ν : Measure Z} {μ' : Measure Ω'} [SFinite ν] [SFinite μ']
    {F : Z → Ω' → ℝ}
    (hF : Measurable (fun x : Z × Ω' ↦ F x.1 x.2))
    (hF_nonneg : ∀ z ω, 0 ≤ F z ω)
    (r : ℕ) (hr : 1 ≤ r)
    (h_integrable_inner : ∀ ω, Integrable (fun z ↦ F z ω) ν)
    (h_integrable_outer : Integrable
      (fun ω ↦ (∫ z, F z ω ∂ν) ^ r) μ')
    (h_integrable_slice : ∀ z, Integrable (fun ω ↦ F z ω ^ r) μ')
    (h_integrable_rhs : Integrable
      (fun z ↦ (∫ ω, F z ω ^ r ∂μ') ^ (1 / (r : ℝ))) ν) :
    (∫ ω, (∫ z, F z ω ∂ν) ^ r ∂μ') ^ (1 / (r : ℝ)) ≤
      ∫ z, (∫ ω, F z ω ^ r ∂μ') ^ (1 / (r : ℝ)) ∂ν := by
  have hout : Integrable
      (fun ω ↦ (∫ z, F z ω ∂ν) ^ (r : ℝ)) μ' := by
    simpa only [Real.rpow_natCast] using h_integrable_outer
  have hslice : ∀ z, Integrable (fun ω ↦ F z ω ^ (r : ℝ)) μ' := by
    intro z
    simpa only [Real.rpow_natCast] using h_integrable_slice z
  have hrhs : Integrable
      (fun z ↦ (∫ ω, F z ω ^ (r : ℝ) ∂μ') ^ (1 / (r : ℝ))) ν := by
    simpa only [Real.rpow_natCast] using h_integrable_rhs
  simpa only [Real.rpow_natCast] using
    integral_Lp_integral_le hF hF_nonneg
      (show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr)
      h_integrable_inner hout hslice hrhs

private theorem Ψ_eq_of_eq_on_primesBelow {omega omega' : Omega}
    {z a : ℕ}
    (h : ∀ p ∈ (a + 1).primesBelow, omega p = omega' p) :
    Ψ omega z a = Ψ omega' z a := by
  classical
  simp_rw [Ψ_eq_sum_squarefreeSmoothSets]
  apply Finset.sum_congr rfl
  intro S hS
  unfold freshCharacter
  apply Finset.prod_congr rfl
  intro p hp
  have hpold : p ∈ (a + 1).primesBelow :=
    (mem_squarefreeSmoothSets.mp hS).1 hp
  simp only [ε, h p hpold]


theorem Ψ_spliceFresh_old {a b z : ℕ} (old : Omega)
    (v : FreshCube a b) :
    Ψ (spliceFresh old v) z a = Ψ old z a := by
  apply Ψ_eq_of_eq_on_primesBelow
  intro p hpold
  have hpfresh : p ∉ freshPrimes a b := fun hpfresh =>
    Finset.disjoint_left.mp (primesBelow_succ_disjoint_freshPrimes a b)
      hpold hpfresh
  exact spliceFresh_of_not_mem old v hpfresh



theorem frozenSmoothTerminal_eq_freshFiberExpansion {a b : ℕ}
    (old : Omega) (z : ℕ) (hab : a ≤ b) (v : FreshCube a b) :
    frozenSmoothTerminal (a := a) (b := b) old z v =
      freshFiberExpansion old z a b v := by
  rw [frozenSmoothTerminal_eq_freshWalshExpansion old z hab]
  unfold freshWalshExpansion freshFiberExpansion powersetWalshEval
  apply Finset.sum_congr rfl
  intro S hS
  have hSsub : S ⊆ freshPrimes a b := Finset.mem_powerset.mp hS
  have hcharacter : finsetFiberCharacter (freshPrimes a b) v S =
      freshCharacter (spliceFresh old v) S := by
    unfold finsetFiberCharacter freshCharacter
    apply Finset.prod_congr rfl
    intro p hp
    rw [dif_pos (hSsub hp)]
    change (if v ⟨p, hSsub hp⟩ then (1 : ℝ) else -1) =
      (if spliceFresh old v p then (1 : ℝ) else -1)
    rw [spliceFresh_of_mem old v (hSsub hp)]
  rw [hcharacter]
  unfold freshCoefficient
  rw [Ψ_spliceFresh_old]
  ring



theorem spliceFresh_eq_updateFinset {a b : ℕ} (old : Omega)
    (v : FreshCube a b) :
    spliceFresh old v = Function.updateFinset old (freshPrimes a b) v := by
  funext p
  by_cases hp : p ∈ freshPrimes a b
  · simp [spliceFresh, Function.updateFinset, hp]
  · simp [spliceFresh, Function.updateFinset, hp]


private theorem finset_sup'_pow_of_nonneg {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (n : ℕ) :
    (s.sup' hs f) ^ n = s.sup' hs (fun i ↦ f i ^ n) := by
  let g : ℝ → ℝ := fun x ↦ (max x 0) ^ n
  have hg_sup : ∀ x y : ℝ, g (x ⊔ y) = g x ⊔ g y := by
    intro x y
    rcases le_total x y with hxy | hyx
    · have hm : max x 0 ≤ max y 0 := max_le_max_right 0 hxy
      simp only [g, max_eq_right hxy]
      rw [max_eq_right (pow_le_pow_left₀ (by positivity) hm n)]
    · have hm : max y 0 ≤ max x 0 := max_le_max_right 0 hyx
      simp only [g, max_eq_left hyx]
      rw [max_eq_left (pow_le_pow_left₀ (by positivity) hm n)]
  have hsup_nonneg : 0 ≤ s.sup' hs f := by
    rcases hs with ⟨i, hi⟩
    exact (hf i hi).trans (Finset.le_sup' f hi)
  calc
    (s.sup' hs f) ^ n = g (s.sup' hs f) := by
      simp [g, max_eq_left hsup_nonneg]
    _ = s.sup' hs (g ∘ f) :=
      Finset.comp_sup'_eq_sup'_comp hs g hg_sup
    _ = s.sup' hs (fun i ↦ f i ^ n) := by
      apply Finset.sup'_congr hs rfl
      intro i hi
      simp [g, hf i hi]



theorem finiteRunningMax_abs_pow_sq_eq
    {Ω' : Type*} (X : ℕ → Ω' → ℝ) (n r : ℕ) (v : Ω') :
    finiteRunningMax (fun k v ↦ |X k v| ^ r) n v ^ 2 =
      finiteRunningMax (fun k v ↦ |X k v| ^ 2) n v ^ r := by
  unfold finiteRunningMax
  rw [finset_sup'_pow_of_nonneg _ _ _
      (fun k _ ↦ pow_nonneg (abs_nonneg _) _) 2,
    finset_sup'_pow_of_nonneg _ _ _
      (fun k _ ↦ pow_nonneg (abs_nonneg _) _) r]
  apply Finset.sup'_congr Finset.nonempty_range_add_one rfl
  intro k hk
  rw [← pow_mul, ← pow_mul]
  congr 1
  omega





noncomputable def frozenSmoothPathMaxSq {a b : ℕ}
    (old : Omega) (z : ℕ) (v : FreshCube a b) : ℝ :=
  finiteRunningMax
    (fun k v ↦ |frozenSmoothPath (a := a) (b := b) old z k v| ^ 2) b v


noncomputable def frozenSmoothPathMaxMoment {a b : ℕ}
    (old : Omega) (z r : ℕ) : ℝ :=
  (∫ v, frozenSmoothPathMaxSq (a := a) (b := b) old z v ^ r
      ∂freshCubeLaw a b) ^ (1 / (r : ℝ))


noncomputable def frozenSmoothTerminalMoment {a b : ℕ}
    (old : Omega) (z r : ℕ) : ℝ :=
  (∫ v, |frozenSmoothTerminal (a := a) (b := b) old z v| ^ (2 * r)
      ∂freshCubeLaw a b) ^ (1 / (r : ℝ))

theorem frozenSmoothPathMaxMoment_nonneg {a b : ℕ}
    (old : Omega) (z r : ℕ) :
    0 ≤ frozenSmoothPathMaxMoment (a := a) (b := b) old z r := by
  unfold frozenSmoothPathMaxMoment
  apply Real.rpow_nonneg
  exact integral_nonneg fun v ↦ pow_nonneg
    (by
      unfold frozenSmoothPathMaxSq finiteRunningMax
      exact (pow_nonneg (abs_nonneg (frozenSmoothPath old z 0 v)) 2).trans (Finset.le_sup'
        (fun k ↦ |frozenSmoothPath old z k v| ^ 2)
        (Finset.mem_range.mpr (Nat.zero_lt_succ b)))) _

theorem frozenSmoothTerminalMoment_nonneg {a b : ℕ}
    (old : Omega) (z r : ℕ) :
    0 ≤ frozenSmoothTerminalMoment (a := a) (b := b) old z r := by
  unfold frozenSmoothTerminalMoment
  apply Real.rpow_nonneg
  exact integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _


theorem frozenSmoothPathMaxMoment_le_terminal {a b : ℕ}
    (old : Omega) (z r : ℕ) (hab : a ≤ b) (hr : 1 ≤ r) :
    frozenSmoothPathMaxMoment (a := a) (b := b) old z r ≤
      4 * frozenSmoothTerminalMoment (a := a) (b := b) old z r := by
  let A : ℝ := ∫ v, frozenSmoothPathMaxSq (a := a) (b := b) old z v ^ r
      ∂freshCubeLaw a b
  let B : ℝ := ∫ v, |frozenSmoothTerminal (a := a) (b := b) old z v| ^ (2 * r)
      ∂freshCubeLaw a b
  have hA : 0 ≤ A := integral_nonneg fun v ↦ pow_nonneg
    (by
      unfold frozenSmoothPathMaxSq finiteRunningMax
      exact (pow_nonneg (abs_nonneg (frozenSmoothPath old z 0 v)) 2).trans (Finset.le_sup'
        (fun k ↦ |frozenSmoothPath old z k v| ^ 2)
        (Finset.mem_range.mpr (Nat.zero_lt_succ b)))) _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _
  have hraw : A ≤ 4 * B := by
    have h := frozenSmoothPath_evenMoment_le old z r hab
    simpa only [A, B, frozenSmoothPathMaxSq,
      finiteRunningMax_abs_pow_sq_eq] using h
  have hrReal : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  have hexp : 0 ≤ 1 / (r : ℝ) := by positivity
  have hroot : A ^ (1 / (r : ℝ)) ≤ (4 * B) ^ (1 / (r : ℝ)) :=
    Real.rpow_le_rpow hA hraw hexp
  have hquarter : (4 : ℝ) ^ (1 / (r : ℝ)) ≤ 4 := by
    apply Real.rpow_le_self_of_one_le (by norm_num)
    exact (div_le_one hrReal).2 (by exact_mod_cast hr)
  change A ^ (1 / (r : ℝ)) ≤ 4 * B ^ (1 / (r : ℝ))
  calc
    A ^ (1 / (r : ℝ)) ≤ (4 * B) ^ (1 / (r : ℝ)) := hroot
    _ = 4 ^ (1 / (r : ℝ)) * B ^ (1 / (r : ℝ)) :=
      Real.mul_rpow (by norm_num) hB
    _ ≤ 4 * B ^ (1 / (r : ℝ)) :=
      mul_le_mul_of_nonneg_right hquarter (Real.rpow_nonneg hB _)



theorem frozenSmoothTerminalMoment_le_bonami {a b : ℕ}
    (old : Omega) (z r : ℕ) (hab : a ≤ b) (hr : 1 ≤ r) :
    frozenSmoothTerminalMoment (a := a) (b := b) old z r ≤
      ∑ S ∈ (freshPrimes a b).powerset,
        ((2 * r - 1 : ℕ) : ℝ) ^ S.card *
          freshCoefficient old z a S ^ 2 := by
  have hbon := freshFiberExpansion_bonami_integral r hr old z a b
  unfold frozenSmoothTerminalMoment
  have hint :
      (∫ v, |frozenSmoothTerminal (a := a) (b := b) old z v| ^ (2 * r)
          ∂freshCubeLaw a b) =
        ∫ v, |freshFiberExpansion old z a b v| ^ (2 * r)
          ∂Measure.pi (fun _ : freshPrimes a b ↦ coin) := by
    unfold freshCubeLaw
    apply integral_congr_ae
    exact ae_of_all _ fun v ↦ by
      change |frozenSmoothTerminal old z v| ^ (2 * r) =
        |freshFiberExpansion old z a b v| ^ (2 * r)
      rw [frozenSmoothTerminal_eq_freshFiberExpansion old z hab v]
  rw [hint]
  exact hbon




theorem frozenSmoothPathMaxMoment_le_bonami {a b : ℕ}
    (old : Omega) (z r : ℕ) (hab : a ≤ b) (hr : 1 ≤ r) :
    frozenSmoothPathMaxMoment (a := a) (b := b) old z r ≤
      4 * ∑ S ∈ (freshPrimes a b).powerset,
        ((2 * r - 1 : ℕ) : ℝ) ^ S.card *
          freshCoefficient old z a S ^ 2 := by
  exact (frozenSmoothPathMaxMoment_le_terminal old z r hab hr).trans
    (mul_le_mul_of_nonneg_left
      (frozenSmoothTerminalMoment_le_bonami old z r hab hr) (by norm_num))




noncomputable def realFrozenSmoothPathMaxSq {a b : ℕ}
    (old : Omega) (z : ℝ) (v : FreshCube a b) : ℝ :=
  frozenSmoothPathMaxSq (a := a) (b := b) old ⌊z⌋₊ v


noncomputable def realFrozenSmoothPathMaxMoment {a b : ℕ}
    (old : Omega) (z : ℝ) (r : ℕ) : ℝ :=
  frozenSmoothPathMaxMoment (a := a) (b := b) old ⌊z⌋₊ r


noncomputable def realFrozenSmoothTerminalMoment {a b : ℕ}
    (old : Omega) (z : ℝ) (r : ℕ) : ℝ :=
  frozenSmoothTerminalMoment (a := a) (b := b) old ⌊z⌋₊ r

theorem realFrozenSmoothPathMaxMoment_le_terminal {a b : ℕ}
    (old : Omega) (z : ℝ) (r : ℕ) (hab : a ≤ b) (hr : 1 ≤ r) :
    realFrozenSmoothPathMaxMoment (a := a) (b := b) old z r ≤
      4 * realFrozenSmoothTerminalMoment (a := a) (b := b) old z r := by
  exact frozenSmoothPathMaxMoment_le_terminal old ⌊z⌋₊ r hab hr

theorem realFrozenSmoothTerminalMoment_le_bonami {a b : ℕ}
    (old : Omega) (z : ℝ) (r : ℕ) (hab : a ≤ b) (hr : 1 ≤ r) :
    realFrozenSmoothTerminalMoment (a := a) (b := b) old z r ≤
      ∑ S ∈ (freshPrimes a b).powerset,
        ((2 * r - 1 : ℕ) : ℝ) ^ S.card *
          realFreshCoefficient old z a S ^ 2 := by
  have h := frozenSmoothTerminalMoment_le_bonami old ⌊z⌋₊ r hab hr
  simpa only [realFrozenSmoothTerminalMoment,
    realFreshCoefficient_eq_freshCoefficient_floor] using h

theorem realFrozenSmoothPathMaxMoment_le_bonami {a b : ℕ}
    (old : Omega) (z : ℝ) (r : ℕ) (hab : a ≤ b) (hr : 1 ≤ r) :
    realFrozenSmoothPathMaxMoment (a := a) (b := b) old z r ≤
      4 * ∑ S ∈ (freshPrimes a b).powerset,
        ((2 * r - 1 : ℕ) : ℝ) ^ S.card *
          realFreshCoefficient old z a S ^ 2 := by
  exact (realFrozenSmoothPathMaxMoment_le_terminal old z r hab hr).trans
    (mul_le_mul_of_nonneg_left
      (realFrozenSmoothTerminalMoment_le_bonami old z r hab hr) (by norm_num))



noncomputable def realSmoothBlockMaxSq (a b : ℕ) (omega : Omega) (z : ℝ) : ℝ :=
  finiteRunningMax
    (fun k omega ↦ |ΨReal omega z (freshCutoff a b k)| ^ 2) b omega




noncomputable def realSmoothBlockEnergy (a b : ℕ) (omega : Omega) : ℝ :=
  (Real.log (b : ℝ))⁻¹ *
    ∫ z in Ioi (0 : ℝ), realSmoothBlockMaxSq a b omega z / z ^ 2



noncomputable def realFrozenSmoothBlockEnergy {a b : ℕ}
    (old : Omega) (v : FreshCube a b) : ℝ :=
  (Real.log (b : ℝ))⁻¹ *
    ∫ z in Ioi (0 : ℝ), realFrozenSmoothPathMaxSq old z v / z ^ 2


noncomputable def realFrozenSmoothBlockMomentRoot {a b : ℕ}
    (old : Omega) (r : ℕ) : ℝ :=
  (∫ v, realFrozenSmoothBlockEnergy (a := a) (b := b) old v ^ r
      ∂freshCubeLaw a b) ^ (1 / (r : ℝ))

theorem realFrozenSmoothPathMaxSq_nonneg {a b : ℕ}
    (old : Omega) (z : ℝ) (v : FreshCube a b) :
    0 ≤ realFrozenSmoothPathMaxSq old z v := by
  unfold realFrozenSmoothPathMaxSq frozenSmoothPathMaxSq finiteRunningMax
  exact (pow_nonneg
    (abs_nonneg (frozenSmoothPath old ⌊z⌋₊ 0 v)) 2).trans
      (Finset.le_sup'
        (fun k ↦ |frozenSmoothPath old ⌊z⌋₊ k v| ^ 2)
        (Finset.mem_range.mpr (Nat.zero_lt_succ b)))

theorem measurable_realFrozenSmoothPathMaxSq_cutoff {a b : ℕ}
    (old : Omega) (v : FreshCube a b) :
    Measurable fun z : ℝ ↦ realFrozenSmoothPathMaxSq old z v := by
  have hmeas : Measurable ((Finset.range (b + 1)).sup'
      Finset.nonempty_range_add_one (fun k z ↦
        |ΨReal (spliceFresh old v) z (freshCutoff a b k)| ^ 2)) := by
    apply Finset.measurable_sup' Finset.nonempty_range_add_one
    intro k hk
    exact ((measurable_ΨReal_cutoff (spliceFresh old v)
      (freshCutoff a b k)).norm.pow_const 2)
  convert hmeas using 1
  funext z
  unfold realFrozenSmoothPathMaxSq frozenSmoothPathMaxSq finiteRunningMax
  rw [Finset.sup'_apply]
  rfl

theorem measurable_realFrozenSmoothPathMaxSq_joint {a b : ℕ}
    (old : Omega) :
    Measurable fun x : ℝ × FreshCube a b ↦
      realFrozenSmoothPathMaxSq old x.1 x.2 := by
  apply measurable_from_prod_countable_left
  intro v
  exact measurable_realFrozenSmoothPathMaxSq_cutoff old v


private theorem integral_pow_const_mul_root
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    (c : ℝ) (hc : 0 ≤ c) (g : Ω' → ℝ) (hg : ∀ ω, 0 ≤ g ω)
    (r : ℕ) (hr : 1 ≤ r) :
    (∫ ω, (c * g ω) ^ r ∂μ') ^ (1 / (r : ℝ)) =
      c * (∫ ω, g ω ^ r ∂μ') ^ (1 / (r : ℝ)) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  have hcPow : 0 ≤ c ^ r := pow_nonneg hc r
  have hInt : 0 ≤ ∫ ω, g ω ^ r ∂μ' :=
    integral_nonneg fun ω ↦ pow_nonneg (hg ω) r
  simp_rw [mul_pow]
  rw [integral_const_mul]
  rw [Real.mul_rpow hcPow hInt]
  have hroot : (c ^ r) ^ (1 / (r : ℝ)) = c := by
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hc]
    have hmul : (r : ℝ) * (1 / (r : ℝ)) = 1 := by
      field_simp
    rw [hmul]
    exact Real.rpow_one c
  rw [hroot]



theorem realFrozenSmoothKernelMomentRoot {a b : ℕ}
    (old : Omega) (z : ℝ) (r : ℕ) (hz : 0 < z) (hr : 1 ≤ r) :
    (∫ v, (realFrozenSmoothPathMaxSq old z v / z ^ 2) ^ r
        ∂freshCubeLaw a b) ^ (1 / (r : ℝ)) =
      realFrozenSmoothPathMaxMoment (a := a) (b := b) old z r / z ^ 2 := by
  have hzsq : 0 < z ^ 2 := sq_pos_of_pos hz
  calc
    (∫ v, (realFrozenSmoothPathMaxSq old z v / z ^ 2) ^ r
        ∂freshCubeLaw a b) ^ (1 / (r : ℝ)) =
      (∫ v, ((z ^ 2)⁻¹ * realFrozenSmoothPathMaxSq old z v) ^ r
        ∂freshCubeLaw a b) ^ (1 / (r : ℝ)) := by
          congr 2
          funext v
          rw [inv_mul_eq_div]
    _ = (z ^ 2)⁻¹ *
        (∫ v, realFrozenSmoothPathMaxSq old z v ^ r
          ∂freshCubeLaw a b) ^ (1 / (r : ℝ)) :=
      integral_pow_const_mul_root (z ^ 2)⁻¹ (inv_nonneg.mpr hzsq.le)
        (realFrozenSmoothPathMaxSq old z) (realFrozenSmoothPathMaxSq_nonneg old z)
        r hr
    _ = realFrozenSmoothPathMaxMoment (a := a) (b := b) old z r / z ^ 2 := by
      unfold realFrozenSmoothPathMaxMoment frozenSmoothPathMaxMoment
        realFrozenSmoothPathMaxSq
      rw [inv_mul_eq_div]




theorem realFrozenSmoothBlock_minkowski {a b : ℕ}
    (old : Omega) (r : ℕ) (hr : 1 ≤ r)
    (hlog : 0 < Real.log (b : ℝ))
    (hkernel_integrable : ∀ v : FreshCube a b, IntegrableOn
      (fun z : ℝ ↦ realFrozenSmoothPathMaxSq old z v / z ^ 2)
      (Ioi (0 : ℝ)))
    (hmax_integrable : IntegrableOn
      (fun z : ℝ ↦ realFrozenSmoothPathMaxMoment
        (a := a) (b := b) old z r / z ^ 2)
      (Ioi (0 : ℝ))) :
    realFrozenSmoothBlockMomentRoot (a := a) (b := b) old r ≤
      (Real.log (b : ℝ))⁻¹ *
        ∫ z in Ioi (0 : ℝ),
          realFrozenSmoothPathMaxMoment
            (a := a) (b := b) old z r / z ^ 2 := by
  let kernel : ℝ → FreshCube a b → ℝ := fun z v ↦
    realFrozenSmoothPathMaxSq old z v / z ^ 2
  let inner : FreshCube a b → ℝ := fun v ↦
    ∫ z in Ioi (0 : ℝ), kernel z v
  have hkernel_joint : Measurable fun x : ℝ × FreshCube a b ↦
      kernel x.1 x.2 := by
    exact (measurable_realFrozenSmoothPathMaxSq_joint old).div
      (measurable_fst.pow_const 2)
  have hkernel_nonneg : ∀ z v, 0 ≤ kernel z v := by
    intro z v
    exact div_nonneg (realFrozenSmoothPathMaxSq_nonneg old z v) (sq_nonneg z)
  have hrhs : Integrable
      (fun z ↦ (∫ v, kernel z v ^ r ∂freshCubeLaw a b) ^
        (1 / (r : ℝ)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    apply hmax_integrable.congr
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun z hz ↦ by
      exact (realFrozenSmoothKernelMomentRoot
        (a := a) (b := b) old z r hz hr).symm
  have hmink :
      (∫ v, inner v ^ r ∂freshCubeLaw a b) ^ (1 / (r : ℝ)) ≤
        ∫ z in Ioi (0 : ℝ),
          (∫ v, kernel z v ^ r ∂freshCubeLaw a b) ^
            (1 / (r : ℝ)) := by
    exact integral_natLp_integral_le
      (ν := volume.restrict (Ioi (0 : ℝ)))
      (μ' := freshCubeLaw a b) hkernel_joint hkernel_nonneg r hr
      hkernel_integrable Integrable.of_finite (fun _ ↦ Integrable.of_finite) hrhs
  have hrhs_eq :
      (∫ z in Ioi (0 : ℝ),
          (∫ v, kernel z v ^ r ∂freshCubeLaw a b) ^
            (1 / (r : ℝ))) =
        ∫ z in Ioi (0 : ℝ),
          realFrozenSmoothPathMaxMoment
            (a := a) (b := b) old z r / z ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    exact realFrozenSmoothKernelMomentRoot (a := a) (b := b) old z r hz hr
  rw [hrhs_eq] at hmink
  have hc : 0 ≤ (Real.log (b : ℝ))⁻¹ := inv_nonneg.mpr hlog.le
  have hinner_nonneg (v : FreshCube a b) : 0 ≤ inner v := by
    exact integral_nonneg fun z ↦ hkernel_nonneg z v
  have hroot_eq :
      realFrozenSmoothBlockMomentRoot (a := a) (b := b) old r =
        (Real.log (b : ℝ))⁻¹ *
          (∫ v, inner v ^ r ∂freshCubeLaw a b) ^ (1 / (r : ℝ)) := by
    unfold realFrozenSmoothBlockMomentRoot realFrozenSmoothBlockEnergy
    change (∫ v, ((Real.log (b : ℝ))⁻¹ * inner v) ^ r
      ∂freshCubeLaw a b) ^ (1 / (r : ℝ)) = _
    exact integral_pow_const_mul_root _ hc inner hinner_nonneg r hr
  rw [hroot_eq]
  exact mul_le_mul_of_nonneg_left hmink hc





private theorem integrableOn_Ioi_of_zero_below_one_of_bound_inv_sq
    (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (_hC : 0 ≤ C)
    (hzero : ∀ z, 0 < z → z < 1 → f z = 0)
    (hbound : ∀ z, 1 < z → |f z| ≤ C / z ^ 2) :
    IntegrableOn f (Ioi (0 : ℝ)) := by
  have hnear : IntegrableOn f (Ioc (0 : ℝ) 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo' (μ := volume) (by simp)]
    have heq : EqOn f 0 (Ioo (0 : ℝ) 1) := by
      intro z hz
      exact hzero z hz.1 hz.2
    exact (integrableOn_zero (μ := volume) (s := Ioo (0 : ℝ) 1)).congr_fun
      heq.symm measurableSet_Ioo
  have hfarMajor : IntegrableOn
      (fun z : ℝ ↦ C * z ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
  have hfar : IntegrableOn f (Ioi (1 : ℝ)) := by
    refine Integrable.mono' hfarMajor hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 < z := zero_lt_one.trans hz
    calc
      ‖f z‖ = |f z| := Real.norm_eq_abs _
      _ ≤ C / z ^ 2 := hbound z hz
      _ = C * z ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
          Real.rpow_neg hz0.le, Real.rpow_two]
        ring
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  exact hnear.union hfar

private theorem Ψ_zero_natCutoff (omega : Omega) (y : ℕ) :
    Ψ omega 0 y = 0 := by
  have hempty : Nat.smoothNumbersUpTo 0 (y + 1) = ∅ := by
    ext n
    simp only [Nat.mem_smoothNumbersUpTo, Finset.notMem_empty, iff_false]
    rintro ⟨hn, hsmooth⟩
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    exact (Nat.ne_zero_of_mem_smoothNumbers hsmooth) rfl
  unfold Ψ
  rw [hempty]
  simp

theorem ΨReal_eq_zero_of_lt_one (omega : Omega) (z : ℝ) (y : ℕ)
    (hz : z < 1) :
    ΨReal omega z y = 0 := by
  unfold ΨReal
  rw [Nat.floor_eq_zero.mpr hz]
  exact Ψ_zero_natCutoff omega y



theorem abs_ΨReal_le_powerset_card_of_le (omega : Omega) (z : ℝ)
    {c b : ℕ} (hcb : c ≤ b) :
    |ΨReal omega z c| ≤ (((b + 1).primesBelow.powerset.card : ℕ) : ℝ) := by
  have hsub : squarefreeSmoothSets ⌊z⌋₊ c ⊆
      (b + 1).primesBelow.powerset := by
    intro S hS
    rw [Finset.mem_powerset]
    intro p hp
    have hpc := (mem_squarefreeSmoothSets.mp hS).1 hp
    have hpinfo := Nat.mem_primesBelow.mp hpc
    exact Nat.mem_primesBelow.mpr
      ⟨lt_of_lt_of_le hpinfo.1 (Nat.add_le_add_right hcb 1), hpinfo.2⟩
  have hcard := Finset.card_le_card hsub
  calc
    |ΨReal omega z c| = ‖Ψ omega ⌊z⌋₊ c‖ := by
      rw [ΨReal, Real.norm_eq_abs]
    _ ≤ (squarefreeSmoothSets ⌊z⌋₊ c).card :=
      norm_Ψ_le_card omega ⌊z⌋₊ c
    _ ≤ (((b + 1).primesBelow.powerset.card : ℕ) : ℝ) := by
      exact_mod_cast hcard

theorem realFrozenSmoothPathMaxSq_eq_zero_of_lt_one {a b : ℕ}
    (old : Omega) (v : FreshCube a b) {z : ℝ} (hz : z < 1) :
    realFrozenSmoothPathMaxSq old z v = 0 := by
  unfold realFrozenSmoothPathMaxSq frozenSmoothPathMaxSq finiteRunningMax
  calc
    (Finset.range (b + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ |frozenSmoothPath old ⌊z⌋₊ k v| ^ 2) =
      (Finset.range (b + 1)).sup' Finset.nonempty_range_add_one
        (fun _ ↦ (0 : ℝ)) := by
          apply Finset.sup'_congr Finset.nonempty_range_add_one rfl
          intro k hk
          change |ΨReal (spliceFresh old v) z (freshCutoff a b k)| ^ 2 = 0
          rw [ΨReal_eq_zero_of_lt_one _ _ _ hz]
          norm_num
    _ = 0 := Finset.sup'_const Finset.nonempty_range_add_one 0

theorem realFrozenSmoothPathMaxSq_le_uniform {a b : ℕ}
    (old : Omega) (v : FreshCube a b) (z : ℝ) (hab : a ≤ b) :
    realFrozenSmoothPathMaxSq old z v ≤
      ((((b + 1).primesBelow.powerset.card : ℕ) : ℝ)) ^ 2 := by
  unfold realFrozenSmoothPathMaxSq frozenSmoothPathMaxSq finiteRunningMax
  apply Finset.sup'_le
  intro k hk
  change |ΨReal (spliceFresh old v) z (freshCutoff a b k)| ^ 2 ≤ _
  exact pow_le_pow_left₀ (abs_nonneg _)
    (abs_ΨReal_le_powerset_card_of_le _ _ (freshCutoff_le hab)) 2


theorem integrableOn_realFrozenSmoothPathMaxSq_div_sq {a b : ℕ}
    (old : Omega) (v : FreshCube a b) (hab : a ≤ b) :
    IntegrableOn
      (fun z : ℝ ↦ realFrozenSmoothPathMaxSq old z v / z ^ 2)
      (Ioi (0 : ℝ)) := by
  let C : ℝ := ((((b + 1).primesBelow.powerset.card : ℕ) : ℝ)) ^ 2
  apply integrableOn_Ioi_of_zero_below_one_of_bound_inv_sq
    (fun z : ℝ ↦ realFrozenSmoothPathMaxSq old z v / z ^ 2)
    ((measurable_realFrozenSmoothPathMaxSq_cutoff old v).div
      (measurable_id.pow_const 2)) C (by positivity)
  · intro z hz0 hz1
    rw [realFrozenSmoothPathMaxSq_eq_zero_of_lt_one old v hz1]
    simp
  · intro z hz
    rw [abs_of_nonneg (div_nonneg
      (realFrozenSmoothPathMaxSq_nonneg old z v) (sq_nonneg z))]
    exact div_le_div_of_nonneg_right
      (by simpa only [C] using realFrozenSmoothPathMaxSq_le_uniform old v z hab)
      (sq_nonneg z)

theorem measurable_realFrozenSmoothPathMaxMoment_cutoff {a b : ℕ}
    (old : Omega) (r : ℕ) :
    Measurable fun z : ℝ ↦
      realFrozenSmoothPathMaxMoment (a := a) (b := b) old z r := by
  let J : ℝ → ℝ := fun z ↦
    ∫ v, realFrozenSmoothPathMaxSq old z v ^ r ∂freshCubeLaw a b
  have hJ : Measurable J := by
    have heq : J = fun z ↦ fintypeAverage
        (fun v : FreshCube a b ↦ realFrozenSmoothPathMaxSq old z v ^ r) := by
      funext z
      unfold J freshCubeLaw
      rw [integral_coin_eq_fintypeAverage]
    rw [heq]
    unfold fintypeAverage
    apply Measurable.div_const
    exact Finset.measurable_fun_sum Finset.univ fun v hv ↦
      (measurable_realFrozenSmoothPathMaxSq_cutoff old v).pow_const r
  change Measurable fun z : ℝ ↦ J z ^ (1 / (r : ℝ))
  exact hJ.pow measurable_const

theorem realFrozenSmoothPathMaxMoment_nonneg_real {a b : ℕ}
    (old : Omega) (z : ℝ) (r : ℕ) :
    0 ≤ realFrozenSmoothPathMaxMoment (a := a) (b := b) old z r := by
  exact frozenSmoothPathMaxMoment_nonneg old ⌊z⌋₊ r

theorem realFrozenSmoothPathMaxMoment_eq_zero_of_lt_one {a b : ℕ}
    (old : Omega) {z : ℝ} (r : ℕ) (hr : 1 ≤ r) (hz : z < 1) :
    realFrozenSmoothPathMaxMoment (a := a) (b := b) old z r = 0 := by
  unfold realFrozenSmoothPathMaxMoment frozenSmoothPathMaxMoment
  have hzero : ∀ v : FreshCube a b,
      frozenSmoothPathMaxSq old ⌊z⌋₊ v = 0 := by
    intro v
    exact realFrozenSmoothPathMaxSq_eq_zero_of_lt_one old v hz
  simp_rw [hzero]
  have hrpos : 0 < r := lt_of_lt_of_le Nat.zero_lt_one hr
  have hrRealNe : (r : ℝ) ≠ 0 := by exact_mod_cast hrpos.ne'
  rw [zero_pow hrpos.ne', integral_zero]
  exact Real.zero_rpow (one_div_ne_zero hrRealNe)

theorem realFrozenSmoothPathMaxMoment_le_uniform {a b : ℕ}
    (old : Omega) (z : ℝ) (r : ℕ) (hab : a ≤ b) (hr : 1 ≤ r) :
    realFrozenSmoothPathMaxMoment (a := a) (b := b) old z r ≤
      ((((b + 1).primesBelow.powerset.card : ℕ) : ℝ)) ^ 2 := by
  let C : ℝ := ((((b + 1).primesBelow.powerset.card : ℕ) : ℝ)) ^ 2
  let J : ℝ := ∫ v, realFrozenSmoothPathMaxSq old z v ^ r
    ∂freshCubeLaw a b
  have hC : 0 ≤ C := by positivity
  have hJ : 0 ≤ J := integral_nonneg fun v ↦
    pow_nonneg (realFrozenSmoothPathMaxSq_nonneg old z v) r
  have hle : J ≤ C ^ r := by
    calc
      J ≤ ∫ _v : FreshCube a b, C ^ r ∂freshCubeLaw a b := by
        apply integral_mono Integrable.of_finite Integrable.of_finite
        intro v
        exact pow_le_pow_left₀ (realFrozenSmoothPathMaxSq_nonneg old z v)
          (by simpa only [C] using
            realFrozenSmoothPathMaxSq_le_uniform old v z hab) r
      _ = C ^ r := by simp
  have hroot := Real.rpow_le_rpow hJ hle (by positivity : 0 ≤ 1 / (r : ℝ))
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  have hCr : (C ^ r) ^ (1 / (r : ℝ)) = C := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hC]
    have hmul : (r : ℝ) * (1 / (r : ℝ)) = 1 := by field_simp
    rw [hmul, Real.rpow_one]
  unfold realFrozenSmoothPathMaxMoment frozenSmoothPathMaxMoment
  change J ^ (1 / (r : ℝ)) ≤ C
  exact hroot.trans_eq hCr



theorem integrableOn_realFrozenSmoothPathMaxMoment_div_sq_uniform {a b : ℕ}
    (old : Omega) (r : ℕ) (hab : a ≤ b) (hr : 1 ≤ r) :
    IntegrableOn
      (fun z : ℝ ↦ realFrozenSmoothPathMaxMoment
        (a := a) (b := b) old z r / z ^ 2)
      (Ioi (0 : ℝ)) := by
  let C : ℝ := ((((b + 1).primesBelow.powerset.card : ℕ) : ℝ)) ^ 2
  apply integrableOn_Ioi_of_zero_below_one_of_bound_inv_sq
    (fun z : ℝ ↦ realFrozenSmoothPathMaxMoment
      (a := a) (b := b) old z r / z ^ 2)
    ((measurable_realFrozenSmoothPathMaxMoment_cutoff old r).div
      (measurable_id.pow_const 2)) C (by positivity)
  · intro z hz0 hz1
    rw [realFrozenSmoothPathMaxMoment_eq_zero_of_lt_one old r hr hz1]
    simp
  · intro z hz
    rw [abs_of_nonneg (div_nonneg
      (realFrozenSmoothPathMaxMoment_nonneg_real old z r) (sq_nonneg z))]
    exact div_le_div_of_nonneg_right
      (by simpa only [C] using
        realFrozenSmoothPathMaxMoment_le_uniform old z r hab hr)
      (sq_nonneg z)

theorem realSmoothBlockMaxSq_spliceFresh {a b : ℕ}
    (old : Omega) (v : FreshCube a b) (z : ℝ) :
    realSmoothBlockMaxSq a b (spliceFresh old v) z =
      realFrozenSmoothPathMaxSq old z v := by
  rfl

theorem realSmoothBlockEnergy_spliceFresh {a b : ℕ}
    (old : Omega) (v : FreshCube a b) :
    realSmoothBlockEnergy a b (spliceFresh old v) =
      realFrozenSmoothBlockEnergy old v := by
  rfl



theorem finiteCoinFiberIntegral_realSmoothBlockEnergy_pow {a b r : ℕ}
    (old : Omega) :
    finiteCoinFiberIntegral (freshPrimes a b)
        (fun omega ↦ realSmoothBlockEnergy a b omega ^ r) old =
      ∫ v, realFrozenSmoothBlockEnergy (a := a) (b := b) old v ^ r
        ∂freshCubeLaw a b := by
  unfold finiteCoinFiberIntegral freshCubeLaw
  apply integral_congr_ae
  exact ae_of_all _ fun v ↦ by
    change realSmoothBlockEnergy a b
        (Function.updateFinset old (freshPrimes a b) v) ^ r =
      realFrozenSmoothBlockEnergy old v ^ r
    rw [← spliceFresh_eq_updateFinset old v,
      realSmoothBlockEnergy_spliceFresh]





theorem condExp_realSmoothBlockEnergy_pow_ae_eq_fiber {a b r : ℕ}
    (hdep : StronglyMeasurable[Filtration.piFinset
      ((a + 1).primesBelow ∪ freshPrimes a b)]
        (fun omega ↦ realSmoothBlockEnergy a b omega ^ r)) :
    μ[(fun omega ↦ realSmoothBlockEnergy a b omega ^ r) |
        Filtration.piFinset ((a + 1).primesBelow)] =ᵐ[μ]
      fun old ↦ ∫ v,
        realFrozenSmoothBlockEnergy (a := a) (b := b) old v ^ r
          ∂freshCubeLaw a b := by
  have hfiber := freshPrimeFiberIntegral_ae_eq_condExp (a := a) (b := b) hdep
  filter_upwards [hfiber] with old hold
  rw [← hold]
  exact finiteCoinFiberIntegral_realSmoothBlockEnergy_pow old







theorem realFrozenSmoothBlockMomentRoot_le
    {ell r a b : ℕ} (hell : 0 < ell) (hr : 2 ≤ r)
    (old : Omega) {I Cparseval Crecip : ℝ}
    (hab : a ≤ b) (hlog : 0 < Real.log (b : ℝ))
    (hI : 0 ≤ I) (hCparseval : 0 ≤ Cparseval)
    (hCrecip : 0 ≤ Crecip)
    (hkernel_integrable : ∀ v : FreshCube a b, IntegrableOn
      (fun z : ℝ ↦ realFrozenSmoothPathMaxSq old z v / z ^ 2)
      (Ioi (0 : ℝ)))
    (hmax_integrable : IntegrableOn
      (fun z : ℝ ↦ realFrozenSmoothPathMaxMoment
        (a := a) (b := b) old z r / z ^ 2)
      (Ioi (0 : ℝ)))
    (hcoeff_integrable : ∀ S ∈ (freshPrimes a b).powerset,
      IntegrableOn
        (fun z : ℝ ↦ |ΨReal old (z / (freshProduct S : ℝ)) a| ^ 2 / z ^ 2)
        (Ioi (0 : ℝ)))
    (hparseval :
      (∫ w in Ioi (0 : ℝ), |ΨReal old w a| ^ 2 / w ^ 2) /
          Real.log (b : ℝ) ≤ Cparseval * I)
    (hrecip : freshReciprocalSum a b ≤ Crecip / ell) :
    let C := max (4 * Cparseval) (2 * Crecip)
    realFrozenSmoothBlockMomentRoot (a := a) (b := b) old r ≤
      C * Real.exp (C * r / ell) * I := by
  have hminkowski := realFrozenSmoothBlock_minkowski old r (by omega)
    hlog hkernel_integrable hmax_integrable
  refine thinMoment_analytic_assembly_of_dilations
    (ell := ell) (r := r) (a := a) (b := b)
    (momentRoot := realFrozenSmoothBlockMomentRoot
      (a := a) (b := b) old r)
    (maxMoment := fun z ↦ realFrozenSmoothPathMaxMoment
      (a := a) (b := b) old z r)
    (terminalMoment := fun z ↦ realFrozenSmoothTerminalMoment
      (a := a) (b := b) old z r)
    (baseSq := fun w ↦ |ΨReal old w a| ^ 2)
    hell hr hlog hI hCparseval hCrecip hminkowski ?_ ?_
      hmax_integrable hcoeff_integrable hparseval hrecip
  · intro z hz
    exact realFrozenSmoothPathMaxMoment_le_terminal old z r hab (by omega)
  · intro z hz
    simpa only [realFreshCoefficient, sq_abs] using
      realFrozenSmoothTerminalMoment_le_bonami old z r hab (by omega)











theorem conditional_realSmoothBlockMoment_le
    {ell r a b : ℕ} (hell : 0 < ell) (hr : 2 ≤ r)
    (Iold : Omega → ℝ) {Cparseval Crecip : ℝ}
    (hab : a ≤ b) (hlog : 0 < Real.log (b : ℝ))
    (hCparseval : 0 ≤ Cparseval) (hCrecip : 0 ≤ Crecip)
    (hI_nonneg : ∀ old, 0 ≤ Iold old)
    (hdep : StronglyMeasurable[Filtration.piFinset
      ((a + 1).primesBelow ∪ freshPrimes a b)]
        (fun omega ↦ realSmoothBlockEnergy a b omega ^ r))
    (hkernel_integrable : ∀ old (v : FreshCube a b), IntegrableOn
      (fun z : ℝ ↦ realFrozenSmoothPathMaxSq old z v / z ^ 2)
      (Ioi (0 : ℝ)))
    (hmax_integrable : ∀ old, IntegrableOn
      (fun z : ℝ ↦ realFrozenSmoothPathMaxMoment
        (a := a) (b := b) old z r / z ^ 2)
      (Ioi (0 : ℝ)))
    (hcoeff_integrable : ∀ old S,
      S ∈ (freshPrimes a b).powerset →
      IntegrableOn
        (fun z : ℝ ↦ |ΨReal old (z / (freshProduct S : ℝ)) a| ^ 2 / z ^ 2)
        (Ioi (0 : ℝ)))
    (hparseval : ∀ old,
      (∫ w in Ioi (0 : ℝ), |ΨReal old w a| ^ 2 / w ^ 2) /
          Real.log (b : ℝ) ≤ Cparseval * Iold old)
    (hrecip : freshReciprocalSum a b ≤ Crecip / ell) :
    let C := max (4 * Cparseval) (2 * Crecip)
    ∀ᵐ old ∂μ,
      (μ[(fun omega ↦ realSmoothBlockEnergy a b omega ^ r) |
          Filtration.piFinset ((a + 1).primesBelow)] old) ^
            (1 / (r : ℝ)) ≤
        C * Real.exp (C * r / ell) * Iold old := by
  let C := max (4 * Cparseval) (2 * Crecip)
  have hfiber := condExp_realSmoothBlockEnergy_pow_ae_eq_fiber hdep
  filter_upwards [hfiber] with old hold
  rw [hold]
  exact realFrozenSmoothBlockMomentRoot_le hell hr old hab hlog
    (hI_nonneg old) hCparseval hCrecip (hkernel_integrable old)
    (hmax_integrable old) (hcoeff_integrable old) (hparseval old) hrecip






theorem conditional_realSmoothBlockMoment_le_autoIntegrable
    {ell r a b : ℕ} (hell : 0 < ell) (hr : 2 ≤ r)
    (Iold : Omega → ℝ) {Cparseval Crecip : ℝ}
    (hab : a ≤ b) (hlog : 0 < Real.log (b : ℝ))
    (hCparseval : 0 ≤ Cparseval) (hCrecip : 0 ≤ Crecip)
    (hI_nonneg : ∀ old, 0 ≤ Iold old)
    (hdep : StronglyMeasurable[Filtration.piFinset
      ((a + 1).primesBelow ∪ freshPrimes a b)]
        (fun omega ↦ realSmoothBlockEnergy a b omega ^ r))
    (hcoeff_integrable : ∀ old S,
      S ∈ (freshPrimes a b).powerset →
      IntegrableOn
        (fun z : ℝ ↦ |ΨReal old (z / (freshProduct S : ℝ)) a| ^ 2 / z ^ 2)
        (Ioi (0 : ℝ)))
    (hparseval : ∀ old,
      (∫ w in Ioi (0 : ℝ), |ΨReal old w a| ^ 2 / w ^ 2) /
          Real.log (b : ℝ) ≤ Cparseval * Iold old)
    (hrecip : freshReciprocalSum a b ≤ Crecip / ell) :
    let C := max (4 * Cparseval) (2 * Crecip)
    ∀ᵐ old ∂μ,
      (μ[(fun omega ↦ realSmoothBlockEnergy a b omega ^ r) |
          Filtration.piFinset ((a + 1).primesBelow)] old) ^
            (1 / (r : ℝ)) ≤
        C * Real.exp (C * r / ell) * Iold old := by
  exact conditional_realSmoothBlockMoment_le hell hr Iold hab hlog
    hCparseval hCrecip hI_nonneg hdep
    (fun old v ↦ integrableOn_realFrozenSmoothPathMaxSq_div_sq old v hab)
    (fun old ↦ integrableOn_realFrozenSmoothPathMaxMoment_div_sq_uniform
      old r hab (by omega))
    hcoeff_integrable hparseval hrecip

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/ThinScheduleChebyshev.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators Nat.Prime Interval

namespace Erdos
namespace Problem520











def PrimeCountingUpperBound (C : ℝ) (N : ℕ) : Prop :=
  ∀ x : ℝ, (N : ℝ) ≤ x →
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C * x / Real.log x



theorem exists_primeCountingUpperBound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ PrimeCountingUpperBound C N := by
  let C : ℝ := Real.log 4 + 1
  have hC : 0 < C := by
    dsimp [C]
    have : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hev := Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨A, hA⟩ := hev
  let N : ℕ := max 2 ⌈A⌉₊
  refine ⟨C, hC, N, le_max_left _ _, ?_⟩
  intro x hx
  apply hA
  have hceil : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
  exact hceil.trans ((Nat.cast_le.mpr (le_max_right 2 ⌈A⌉₊)).trans hx)



private noncomputable def primeIndicator (n : ℕ) : ℝ :=
  if n.Prime then 1 else 0

private theorem sum_primeIndicator_Icc (n : ℕ) :
    ∑ k ∈ Icc 0 n, primeIndicator k = (Nat.primeCounting n : ℝ) := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [← Finset.sum_boole (p := Nat.Prime)]
  simp only [primeIndicator, Nat.range_succ_eq_Icc_zero]


theorem freshReciprocalSum_eq_primeCounting_integral
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    freshReciprocalSum a b =
      (Nat.primeCounting b : ℝ) / b - (Nat.primeCounting a : ℝ) / a +
        ∫ t in Ioc (a : ℝ) b, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2 := by
  classical
  let c : ℕ → ℝ := primeIndicator
  let f : ℝ → ℝ := fun x ↦ x⁻¹
  have hdiff : ∀ t ∈ Icc (a : ℝ) b, DifferentiableAt ℝ f t := by
    intro t ht
    exact differentiableAt_inv (ne_of_gt (lt_of_lt_of_le (by exact_mod_cast ha) ht.1))
  have hint : IntegrableOn (deriv f) (Icc (a : ℝ) b) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ -(t ^ 2)⁻¹) (Icc (a : ℝ) b) := by
      apply ContinuousOn.neg
      apply ContinuousOn.inv₀ (continuousOn_pow 2)
      intro t ht hzero
      have htpos : 0 < t := lt_of_lt_of_le (by exact_mod_cast ha) ht.1
      exact (pow_ne_zero 2 htpos.ne') hzero
    have heq : deriv f = fun t : ℝ ↦ -(t ^ 2)⁻¹ := by
      funext t
      dsimp [f]
      exact deriv_inv
    rw [heq]
    exact hcont.integrableOn_Icc (μ := volume)
  have habel := sum_mul_eq_sub_sub_integral_mul' c hab hdiff hint
  simp only [c, f, sum_primeIndicator_Icc] at habel
  have hi :
      (∫ t in Ioc (a : ℝ) b,
          deriv (fun x : ℝ ↦ x⁻¹) t * (Nat.primeCounting ⌊t⌋₊ : ℝ)) =
        -∫ t in Ioc (a : ℝ) b,
          (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2 := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with t
    rw [deriv_inv]
    ring
  rw [hi] at habel
  calc
    freshReciprocalSum a b =
        ∑ p ∈ Ioc a b, (p : ℝ)⁻¹ * primeIndicator p := by
      rw [freshReciprocalSum]
      have hfin : freshPrimes a b = (Finset.Ioc a b).filter Nat.Prime := by
        ext p
        simp [mem_freshPrimes, and_comm]
      rw [hfin, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hprime : p.Prime <;> simp [primeIndicator, hprime]
    _ = (Nat.primeCounting b : ℝ) / b - (Nat.primeCounting a : ℝ) / a +
          ∫ t in Ioc (a : ℝ) b, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2 := by
      simpa only [div_eq_mul_inv, mul_comm, sub_neg_eq_add] using habel




theorem freshReciprocalSum_le_of_primeCountingUpperBound
    {C : ℝ} {N a b : ℕ}
    (hC : 0 ≤ C) (hP : PrimeCountingUpperBound C N)
    (hNa : N ≤ a) (ha : 2 ≤ a) (hab : a ≤ b) :
    freshReciprocalSum a b ≤
      C * (logLogNat b - logLogNat a) + 2 * C / Real.log (a : ℝ) := by
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have haPos : 0 < (a : ℝ) := by positivity
  have hbPos : 0 < (b : ℝ) := haPos.trans_le habR
  have hlogA : 0 < Real.log (a : ℝ) := Real.log_pos (by linarith)
  have hlogB : 0 < Real.log (b : ℝ) :=
    hlogA.trans_le (Real.log_le_log haPos habR)
  have hEq := freshReciprocalSum_eq_primeCounting_integral (a := a) (b := b)
    (by omega) hab
  have hboundary :
      (Nat.primeCounting b : ℝ) / b ≤ C / Real.log (b : ℝ) := by
    calc
      (Nat.primeCounting b : ℝ) / b ≤
          (C * (b : ℝ) / Real.log (b : ℝ)) / b := by
        apply div_le_div_of_nonneg_right
        · have hb := hP (b : ℝ) (by exact_mod_cast hNa.trans hab)
          simpa using hb
        · positivity
      _ = C / Real.log (b : ℝ) := by field_simp
  let c : ℕ → ℝ := primeIndicator
  have hgCont : ContinuousOn (fun t : ℝ ↦ -(t ^ 2)⁻¹) (Icc (a : ℝ) b) := by
    apply ContinuousOn.neg
    apply ContinuousOn.inv₀ (continuousOn_pow 2)
    intro t ht
    exact pow_ne_zero 2 (ne_of_gt (haPos.trans_le ht.1))
  have hgInt : IntegrableOn (fun t : ℝ ↦ -(t ^ 2)⁻¹) (Icc (a : ℝ) b) :=
    hgCont.integrableOn_Icc
  have hmulInt := integrableOn_mul_sum_Icc (m := 0) c haPos.le hgInt
  have hnegInt : IntegrableOn
      (fun t : ℝ ↦ -(Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2)
      (Icc (a : ℝ) b) := by
    apply hmulInt.congr_fun
    · intro t ht
      simp only [c, sum_primeIndicator_Icc]
      ring
    · exact measurableSet_Icc
  have hleftInt : IntegrableOn
      (fun t : ℝ ↦ (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2)
      (Icc (a : ℝ) b) := by
    apply hnegInt.neg.congr_fun
    · intro t ht
      simp only [Pi.neg_apply]
      ring
    · exact measurableSet_Icc
  have hlogCont : ContinuousOn (fun t : ℝ ↦ Real.log t)
      (Icc (a : ℝ) b) := by
    apply Real.continuousOn_log.mono
    intro t ht
    simp only [mem_compl_iff, mem_singleton_iff]
    exact ne_of_gt (haPos.trans_le ht.1)
  have hrightCont : ContinuousOn
      (fun t : ℝ ↦ C / (t * Real.log t)) (Icc (a : ℝ) b) := by
    apply ContinuousOn.div continuousOn_const
      (continuousOn_id.mul hlogCont)
    intro t ht
    exact mul_ne_zero (ne_of_gt (haPos.trans_le ht.1))
      (ne_of_gt (hlogA.trans_le (Real.log_le_log haPos (ht.1))))
  have hrightInt : IntegrableOn
      (fun t : ℝ ↦ C / (t * Real.log t)) (Icc (a : ℝ) b) :=
    hrightCont.integrableOn_Icc
  have hintegral :
      (∫ t in Ioc (a : ℝ) b,
          (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2) ≤
        ∫ t in Ioc (a : ℝ) b, C / (t * Real.log t) := by
    apply setIntegral_mono_on
    · exact hleftInt.mono_set Ioc_subset_Icc_self
    · exact hrightInt.mono_set Ioc_subset_Icc_self
    · exact measurableSet_Ioc
    · intro t ht
      have htA : (a : ℝ) ≤ t := ht.1.le
      have htPos : 0 < t := haPos.trans_le htA
      have hlogT : 0 < Real.log t := hlogA.trans_le (Real.log_le_log haPos htA)
      calc
        (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2 ≤
            (C * t / Real.log t) / t ^ 2 := by
          have hNt : (N : ℝ) ≤ t := by
            exact (by exact_mod_cast hNa : (N : ℝ) ≤ (a : ℝ)).trans htA
          exact div_le_div_of_nonneg_right
            (hP t hNt) (sq_nonneg t)
        _ = C / (t * Real.log t) := by field_simp
  have hloglogIntegral :
      (∫ t in Ioc (a : ℝ) b, C / (t * Real.log t)) =
        C * (logLogNat b - logLogNat a) := by
    rw [← intervalIntegral.integral_of_le habR]
    have hderiv : ∀ t ∈ uIcc (a : ℝ) b,
        HasDerivAt (fun x : ℝ ↦ Real.log (Real.log x))
          (1 / (t * Real.log t)) t := by
      intro t ht
      rw [uIcc_of_le habR] at ht
      have htPos : 0 < t := haPos.trans_le ht.1
      have hlogT : 0 < Real.log t := hlogA.trans_le (Real.log_le_log haPos ht.1)
      convert (Real.hasDerivAt_log htPos.ne').log hlogT.ne' using 1 <;> field_simp
    have honeCont : ContinuousOn (fun t : ℝ ↦ 1 / (t * Real.log t))
        (Icc (a : ℝ) b) := by
      apply ContinuousOn.div continuousOn_const
        (continuousOn_id.mul hlogCont)
      intro t ht
      exact mul_ne_zero (ne_of_gt (haPos.trans_le ht.1))
        (ne_of_gt (hlogA.trans_le (Real.log_le_log haPos ht.1)))
    have honeContU : ContinuousOn (fun t : ℝ ↦ 1 / (t * Real.log t))
        (uIcc (a : ℝ) b) := by
      simpa [uIcc_of_le habR] using honeCont
    have hbase := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      honeContU.intervalIntegrable
    rw [show (fun t : ℝ ↦ C / (t * Real.log t)) =
        fun t ↦ C * (1 / (t * Real.log t)) by funext t; ring,
      intervalIntegral.integral_const_mul, hbase]
    rfl
  rw [hloglogIntegral] at hintegral
  rw [hEq]
  have hpaNonneg : 0 ≤ (Nat.primeCounting a : ℝ) / a := by positivity
  have hlogMono : Real.log (a : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log haPos habR
  have herror : C / Real.log (b : ℝ) ≤ C / Real.log (a : ℝ) := by
    exact div_le_div_of_nonneg_left hC hlogA hlogMono
  calc
    (Nat.primeCounting b : ℝ) / b - (Nat.primeCounting a : ℝ) / a +
          ∫ t in Ioc (a : ℝ) b, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t ^ 2
        ≤ C / Real.log (b : ℝ) + C * (logLogNat b - logLogNat a) := by
      linarith
    _ ≤ C / Real.log (a : ℝ) + C * (logLogNat b - logLogNat a) := by
      linarith
    _ ≤ C * (logLogNat b - logLogNat a) + 2 * C / Real.log (a : ℝ) := by
      have : 0 ≤ C / Real.log (a : ℝ) := div_nonneg hC hlogA.le
      have heq : 2 * C / Real.log (a : ℝ) =
          2 * (C / Real.log (a : ℝ)) := by ring
      rw [heq]
      linarith






theorem freshReciprocalSum_le_three_mul_div_of_primeCountingUpperBound
    {C : ℝ} {N a b ell : ℕ}
    (hC : 0 ≤ C) (hP : PrimeCountingUpperBound C N)
    (hNa : N ≤ a) (ha : 2 ≤ a) (hab : a ≤ b) (hell : 0 < ell)
    (hwidth : logLogNat b - logLogNat a ≤ 1 / (ell : ℝ))
    (hlarge : (ell : ℝ) ≤ Real.log (a : ℝ)) :
    freshReciprocalSum a b ≤ 3 * C / (ell : ℝ) := by
  have hellR : 0 < (ell : ℝ) := by exact_mod_cast hell
  have hlogA : 0 < Real.log (a : ℝ) := hellR.trans_le hlarge
  have hwidth' :
      C * (logLogNat b - logLogNat a) ≤ C * (1 / (ell : ℝ)) :=
    mul_le_mul_of_nonneg_left hwidth hC
  have herror : 2 * C / Real.log (a : ℝ) ≤ 2 * C / (ell : ℝ) := by
    exact div_le_div_of_nonneg_left (by positivity) hellR hlarge
  calc
    freshReciprocalSum a b ≤
        C * (logLogNat b - logLogNat a) + 2 * C / Real.log (a : ℝ) :=
      freshReciprocalSum_le_of_primeCountingUpperBound hC hP hNa ha hab
    _ ≤ C * (1 / (ell : ℝ)) + 2 * C / (ell : ℝ) :=
      (add_le_add) hwidth' herror
    _ = 3 * C / (ell : ℝ) := by ring




theorem exists_unconditional_thinBlockReciprocalBound :
    ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ {a b ell : ℕ}, N ≤ a → 2 ≤ a → a ≤ b → 0 < ell →
        logLogNat b - logLogNat a ≤ 1 / (ell : ℝ) →
        (ell : ℝ) ≤ Real.log (a : ℝ) →
        freshReciprocalSum a b ≤ A / (ell : ℝ) := by
  obtain ⟨C, hC, N, hN, hP⟩ := exists_primeCountingUpperBound
  refine ⟨3 * C, mul_pos (by norm_num) hC, N, hN, ?_⟩
  intro a b ell hNa ha hab hell hwidth hlarge
  exact freshReciprocalSum_le_three_mul_div_of_primeCountingUpperBound
    hC.le hP hNa ha hab hell hwidth hlarge

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/LargestPrimeTestUnion.lean.
section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Erdos
namespace Problem520














def largestPrimeStoppedFailure
    (tests : ℕ → Finset ℕ) (x a b : ℕ → ℕ → ℕ)
    (u T : ℕ → ℕ → ℝ) (ell : ℕ) : Set Omega :=
  {omega |
    ∃ r ∈ tests ell,
      u ell r ≤ |largestPrimeMain omega (x ell r) (a ell r) (b ell r)| ∧
        largestPrimeQuadraticVariation omega
          (x ell r) (a ell r) (b ell r) ≤ T ell r}


noncomputable def largestPrimeStoppedBudget
    (tests : ℕ → Finset ℕ) (u T : ℕ → ℕ → ℝ) (ell : ℕ) : ℝ :=
  ∑ r ∈ tests ell,
    2 * Real.exp (-(u ell r) ^ 2 / (2 * T ell r))


theorem measureReal_largestPrimeStoppedFailure_le
    (tests : ℕ → Finset ℕ) (x a b : ℕ → ℕ → ℕ)
    (u T : ℕ → ℕ → ℝ)
    (hu : ∀ ell r, r ∈ tests ell → 0 ≤ u ell r)
    (hT : ∀ ell r, r ∈ tests ell → 0 < T ell r)
    (ell : ℕ) :
    μ.real (largestPrimeStoppedFailure tests x a b u T ell) ≤
      largestPrimeStoppedBudget tests u T ell := by
  let point : ℕ → Set Omega := fun r =>
    {omega |
      u ell r ≤
          |largestPrimeMain omega (x ell r) (a ell r) (b ell r)| ∧
        largestPrimeQuadraticVariation omega
          (x ell r) (a ell r) (b ell r) ≤ T ell r}
  have hfailure :
      largestPrimeStoppedFailure tests x a b u T ell =
        ⋃ r ∈ tests ell, point r := by
    ext omega
    simp only [largestPrimeStoppedFailure, point, Set.mem_setOf_eq,
      Set.mem_iUnion, exists_prop]
  rw [hfailure]
  calc
    μ.real (⋃ r ∈ tests ell, point r)
        ≤ ∑ r ∈ tests ell, μ.real (point r) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ r ∈ tests ell,
        2 * Real.exp (-(u ell r) ^ 2 / (2 * T ell r)) := by
      gcongr with r hr
      exact largestPrime_stoppedTail_measureReal_le
        (x ell r) (a ell r) (b ell r) (hu ell r hr) (hT ell r hr)
    _ = largestPrimeStoppedBudget tests u T ell := rfl



theorem ae_eventually_not_largestPrimeStoppedFailure_of_summable
    (tests : ℕ → Finset ℕ) (x a b : ℕ → ℕ → ℕ)
    (u T : ℕ → ℕ → ℝ)
    (hu : ∀ ell r, r ∈ tests ell → 0 ≤ u ell r)
    (hT : ∀ ell r, r ∈ tests ell → 0 < T ell r)
    (hbudget : Summable fun ell =>
      largestPrimeStoppedBudget tests u T ell) :
    ∀ᵐ omega ∂μ, ∀ᶠ ell : ℕ in atTop,
      omega ∉ largestPrimeStoppedFailure tests x a b u T ell := by
  apply ae_eventually_notMem
  have hreal : Summable fun ell =>
      μ.real (largestPrimeStoppedFailure tests x a b u T ell) := by
    apply Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) _ hbudget
    intro ell
    exact measureReal_largestPrimeStoppedFailure_le
      tests x a b u T hu hT ell
  have heq :
      (fun ell => μ (largestPrimeStoppedFailure tests x a b u T ell)) =
        fun ell => ENNReal.ofReal
          (μ.real (largestPrimeStoppedFailure tests x a b u T ell)) := by
    funext ell
    exact (ofReal_measureReal
      (μ := μ)
      (s := largestPrimeStoppedFailure tests x a b u T ell)).symm
  rw [heq]
  exact hreal.tsum_ofReal_ne_top



theorem largestPrimeStoppedBudget_le_card_mul
    (tests : ℕ → Finset ℕ) (u T : ℕ → ℕ → ℝ)
    (q : ℕ → ℝ)
    (hq : ∀ ell r, r ∈ tests ell →
      2 * Real.exp (-(u ell r) ^ 2 / (2 * T ell r)) ≤ q ell)
    (ell : ℕ) :
    largestPrimeStoppedBudget tests u T ell ≤
      (tests ell).card * q ell := by
  unfold largestPrimeStoppedBudget
  calc
    (∑ r ∈ tests ell,
        2 * Real.exp (-(u ell r) ^ 2 / (2 * T ell r)))
        ≤ ∑ _r ∈ tests ell, q ell := by
      gcongr with r hr
      exact hq ell r hr
    _ = (tests ell).card * q ell := by simp



theorem ae_eventually_not_largestPrimeStoppedFailure_of_uniform
    (tests : ℕ → Finset ℕ) (x a b : ℕ → ℕ → ℕ)
    (u T : ℕ → ℕ → ℝ) (q : ℕ → ℝ)
    (hu : ∀ ell r, r ∈ tests ell → 0 ≤ u ell r)
    (hT : ∀ ell r, r ∈ tests ell → 0 < T ell r)
    (hq : ∀ ell r, r ∈ tests ell →
      2 * Real.exp (-(u ell r) ^ 2 / (2 * T ell r)) ≤ q ell)
    (hsummable : Summable fun ell => (tests ell).card * q ell) :
    ∀ᵐ omega ∂μ, ∀ᶠ ell : ℕ in atTop,
      omega ∉ largestPrimeStoppedFailure tests x a b u T ell := by
  apply ae_eventually_not_largestPrimeStoppedFailure_of_summable
    tests x a b u T hu hT
  apply Summable.of_nonneg_of_le
  · intro ell
    unfold largestPrimeStoppedBudget
    positivity
  · intro ell
    exact largestPrimeStoppedBudget_le_card_mul tests u T q hq ell
  · exact hsummable



theorem largestPrimeMain_lt_of_not_stoppedFailure
    (tests : ℕ → Finset ℕ) (x a b : ℕ → ℕ → ℕ)
    (u T : ℕ → ℕ → ℝ) {omega : Omega} {ell r : ℕ}
    (hgood : omega ∉ largestPrimeStoppedFailure tests x a b u T ell)
    (hr : r ∈ tests ell)
    (hqv : largestPrimeQuadraticVariation omega
      (x ell r) (a ell r) (b ell r) ≤ T ell r) :
    |largestPrimeMain omega (x ell r) (a ell r) (b ell r)| < u ell r := by
  by_contra hnot
  apply hgood
  exact ⟨r, hr, le_of_not_gt hnot, hqv⟩



theorem ae_eventually_largestPrimeMain_lt_of_qv_and_summable
    (tests : ℕ → Finset ℕ) (x a b : ℕ → ℕ → ℕ)
    (u T : ℕ → ℕ → ℝ)
    (hu : ∀ ell r, r ∈ tests ell → 0 ≤ u ell r)
    (hT : ∀ ell r, r ∈ tests ell → 0 < T ell r)
    (hbudget : Summable fun ell =>
      largestPrimeStoppedBudget tests u T ell)
    (hqv : ∀ᵐ omega ∂μ, ∀ᶠ ell : ℕ in atTop,
      ∀ r ∈ tests ell,
        largestPrimeQuadraticVariation omega
          (x ell r) (a ell r) (b ell r) ≤ T ell r) :
    ∀ᵐ omega ∂μ, ∀ᶠ ell : ℕ in atTop,
      ∀ r ∈ tests ell,
        |largestPrimeMain omega
          (x ell r) (a ell r) (b ell r)| < u ell r := by
  have hstop :=
    ae_eventually_not_largestPrimeStoppedFailure_of_summable
      tests x a b u T hu hT hbudget
  filter_upwards [hstop, hqv] with omega hstopOmega hqvOmega
  filter_upwards [hstopOmega, hqvOmega] with ell hstopEll hqvEll
  intro r hr
  exact largestPrimeMain_lt_of_not_stoppedFailure
    tests x a b u T hstopEll hr (hqvEll r hr)

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/Targets.lean.
section

open MeasureTheory Filter

namespace Erdos
namespace Problem1144






noncomputable def normSum (omega : Omega) (N : ℕ) : ℝ :=
  S omega (N + 1) / Real.sqrt (((N + 1 : ℕ) : ℝ))


theorem measurable_normSum (N : ℕ) :
    Measurable fun omega : Omega => normSum omega N := by
  unfold normSum
  exact (measurable_S (N + 1)).div_const _


theorem abs_normSum_le_sqrt (omega : Omega) (N : ℕ) :
    |normSum omega N| ≤ Real.sqrt (((N + 1 : ℕ) : ℝ)) := by
  rw [normSum, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsqrt_pos : 0 < Real.sqrt (((N + 1 : ℕ) : ℝ)) :=
    Real.sqrt_pos_of_pos (by positivity)
  rw [div_le_iff₀ hsqrt_pos]
  have hS := abs_S_le omega (N + 1)
  rw [← pow_two, Real.sq_sqrt (by positivity)]
  exact hS


def SquareTarget : Prop :=
  ∀ᵐ omega ∂mu, ∀ A : ℝ, ∃ᶠ r : ℕ in atTop, A ≤ Y omega r


def Erdos1144 : Prop :=
  ∀ᵐ omega ∂mu, ∀ A : ℝ, ∃ᶠ N : ℕ in atTop, A ≤ normSum omega N


theorem sqrt_sq_nat_succ (r : ℕ) :
    Real.sqrt ((((r + 1) ^ 2 : ℕ) : ℝ)) = (((r + 1 : ℕ) : ℝ)) := by
  rw [Nat.cast_pow]
  exact Real.sqrt_sq (by positivity)






theorem erdos1144_of_squareTarget_pointwise
  (omega : Omega) :
  (∀ A : ℝ, ∃ᶠ r : ℕ in atTop, A ≤ Y omega r) →
    ∀ A : ℝ, ∃ᶠ N : ℕ in atTop, A ≤ normSum omega N := by
  intro h A
  rw [Filter.Frequently]
  intro hbad
  have hsubseq_tendsto :
      Tendsto (fun r : ℕ => (r + 1) ^ 2 - 1) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [] with r
    have hle : r + 1 ≤ (r + 1) ^ 2 :=
      Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (r + 1)
    exact Nat.le_sub_of_add_le hle
  have hbad_subseq : ∀ᶠ r : ℕ in atTop,
      ¬ A ≤ normSum omega ((r + 1) ^ 2 - 1) :=
    hsubseq_tendsto.eventually hbad
  have hbad_square : ∀ᶠ r : ℕ in atTop, ¬ A ≤ Y omega r := by
    filter_upwards [hbad_subseq] with r hr
    have hsq_pos : 0 < (r + 1) ^ 2 := by positivity
    have hsucc :
        ((r + 1) ^ 2 - 1) + 1 = (r + 1) ^ 2 :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt hsq_pos)
    have hnorm :
        normSum omega ((r + 1) ^ 2 - 1) = Y omega r := by
      rw [normSum, Y, hsucc, sqrt_sq_nat_succ]
    simpa [hnorm] using hr
  have hAfreq := h A
  rw [Filter.Frequently] at hAfreq
  exact hAfreq hbad_square


theorem erdos1144_of_squareTarget (h : SquareTarget) : Erdos1144 :=
  h.mono fun omega homega => erdos1144_of_squareTarget_pointwise omega homega

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/Orthogonality.lean.
section

open MeasureTheory
open scoped BigOperators

namespace Erdos
namespace Problem1144


noncomputable def squareIndicator (n : ℕ) : ℝ := by
  classical
  exact if IsSquare n then 1 else 0

@[simp] theorem squareIndicator_nonneg (n : ℕ) :
    0 ≤ squareIndicator n := by
  unfold squareIndicator
  by_cases hsq : IsSquare n <;> simp [hsq]

@[simp] theorem squareIndicator_le_one (n : ℕ) :
    squareIndicator n ≤ 1 := by
  unfold squareIndicator
  by_cases hsq : IsSquare n <;> simp [hsq]






noncomputable def coordChar (P : Finset ℕ) (k : ℕ → ℕ) (omega : Omega) : ℝ :=
  ∏ p ∈ P, eps omega p ^ k p


theorem measurable_coordChar (P : Finset ℕ) (k : ℕ → ℕ) :
    Measurable fun omega : Omega => coordChar P k omega := by
  unfold coordChar
  exact Finset.measurable_prod _ fun p _ => (measurable_eps p).pow_const _



theorem integral_boolSign_pi_char (P : Finset ℕ) (k : ℕ → ℕ) :
    ∫ x : (p : P) → Bool, (∏ p : P, boolSign (x p) ^ k p)
        ∂Measure.pi (fun _ : P => coin)
      =
    ∏ p : P, (if Even (k p) then (1 : ℝ) else 0) := by
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (p : P) (b : Bool) => boolSign b ^ k p)
    (μ := fun _ : P => coin)]
  exact Finset.prod_congr rfl fun p _ => by
    simpa using integral_boolSign_pow (k p)


theorem integral_coordChar (P : Finset ℕ) (k : ℕ → ℕ) :
    ∫ omega, coordChar P k omega ∂mu
      =
    ∏ p : P, (if Even (k p) then (1 : ℝ) else 0) := by
  let F : ((p : P) → Bool) → ℝ :=
    fun x => ∏ p : P, boolSign (x p) ^ k p
  have hF :
      AEStronglyMeasurable F (Measure.pi (fun _ : P => coin)) := by
    exact (measurable_of_finite F).aestronglyMeasurable
  have hrestrict :=
    integral_restrict_infinitePi
      (μ := fun _ : ℕ => coin)
      (s := P)
      (f := F)
      hF
  have hleft :
      (fun omega : Omega => F (P.restrict omega))
        =
      (fun omega : Omega => coordChar P k omega) := by
    funext omega
    change
      (∏ x ∈ P.attach, boolSign (omega ↑x) ^ k ↑x)
        =
      (∏ x ∈ P, boolSign (omega x) ^ k x)
    exact Finset.prod_attach P fun p => boolSign (omega p) ^ k p
  rw [← hleft]
  simpa [mu, F] using hrestrict.trans (integral_boolSign_pi_char P k)


theorem integral_coordChar_of_exists_odd
    (P : Finset ℕ) (k : ℕ → ℕ)
    (hodd : ∃ p, p ∈ P ∧ Odd (k p)) :
    ∫ omega, coordChar P k omega ∂mu = 0 := by
  rw [integral_coordChar]
  rcases hodd with ⟨p, hp, hkp⟩
  have hknot : ¬ Even (k p) := Nat.not_even_iff_odd.mpr hkp
  exact
    Finset.prod_eq_zero
      (s := Finset.univ)
      (i := ⟨p, hp⟩)
      (by simp)
      (by simp [hknot])


theorem integral_coordChar_of_forall_even
    (P : Finset ℕ) (k : ℕ → ℕ)
    (heven : ∀ p, p ∈ P → Even (k p)) :
    ∫ omega, coordChar P k omega ∂mu = 1 := by
  rw [integral_coordChar]
  exact Finset.prod_eq_one fun p _ => by
    simp [heven p p.property]



noncomputable def prodFPrimeMultiset {α : Type*}
    (I : Finset α) (n : α → ℕ) : Multiset ℕ :=
  I.val.bind fun i => (sfKernel (n i)).val


noncomputable def prodFSupport {α : Type*}
    (I : Finset α) (n : α → ℕ) : Finset ℕ :=
  (prodFPrimeMultiset I n).toFinset


noncomputable def prodFExponent {α : Type*}
    (I : Finset α) (n : α → ℕ) (p : ℕ) : ℕ :=
  (prodFPrimeMultiset I n).count p



theorem prodFExponent_eq_card_filter
    {α : Type*} (I : Finset α) (n : α → ℕ) (p : ℕ) :
    prodFExponent I n p
      =
    (I.filter fun i => p ∈ sfKernel (n i)).card := by
  classical
  have hcount :
      ∀ i, Multiset.count p (sfKernel (n i)).val =
        if p ∈ sfKernel (n i) then 1 else 0 := fun i =>
    Multiset.count_eq_of_nodup (sfKernel (n i)).nodup
  simp [prodFExponent, prodFPrimeMultiset, Multiset.count_bind, hcount]



theorem mem_prodFSupport_iff
    {α : Type*} (I : Finset α) (n : α → ℕ) (p : ℕ) :
    p ∈ prodFSupport I n ↔ 0 < prodFExponent I n p := by
  classical
  rw [prodFSupport, prodFExponent, Multiset.mem_toFinset]
  exact (Multiset.count_pos (a := p) (s := prodFPrimeMultiset I n)).symm


theorem factorization_prod_apply
    {α : Type*} (I : Finset α) (n : α → ℕ)
    (hpos : ∀ i, i ∈ I → 0 < n i) (p : ℕ) :
    (∏ i ∈ I, n i).factorization p
      =
    ∑ i ∈ I, (n i).factorization p := by
  classical
  have hne : ∀ i ∈ I, n i ≠ 0 := fun i hi => (hpos i hi).ne'
  have h := congrArg (fun q : ℕ →₀ ℕ => q p)
    (Nat.factorization_prod (S := I) (g := n) hne)
  simpa using h


theorem factorization_even_of_isSquare
    {n : ℕ} (hn : n ≠ 0) (hsq : IsSquare n) (p : ℕ) :
    Even (n.factorization p) := by
  rcases hsq with ⟨r, hr⟩
  have hr_ne : r ≠ 0 := by
    intro h0
    apply hn
    rw [hr, h0, zero_mul]
  rw [hr]
  have hfac : (r * r).factorization p = (r.factorization + r.factorization) p := by
    simpa using
      (congrArg (fun q : ℕ →₀ ℕ => q p)
        (Nat.factorization_mul hr_ne hr_ne))
  rw [hfac]
  simp [Finsupp.add_apply]



theorem isSquare_of_forall_factorization_even
    {n : ℕ} (hn : n ≠ 0) (heven : ∀ p, Even (n.factorization p)) :
    IsSquare n := by
  let half : ℕ →₀ ℕ := n.factorization.mapRange (fun k => k / 2) (by simp)
  let r : ℕ := half.prod fun p e => p ^ e
  have hhalf_support : ∀ p ∈ half.support, Nat.Prime p := by
    intro p hp
    have hp' : p ∈ n.factorization.support := by
      exact Finsupp.support_mapRange hp
    rw [Nat.support_factorization] at hp'
    exact Nat.prime_of_mem_primeFactors hp'
  have hrfac : r.factorization = half := by
    simpa [r] using Nat.prod_pow_factorization_eq_self hhalf_support
  have hr_ne : r ≠ 0 := by
    dsimp [r]
    exact half.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (hhalf_support p hp).ne_zero
  have hrrfac : (r * r).factorization = n.factorization := by
    rw [Nat.factorization_mul hr_ne hr_ne, hrfac]
    ext p
    simp [half, Finsupp.mapRange_apply]
    simpa [two_mul] using Nat.two_mul_div_two_of_even (heven p)
  have hEq : r * r = n :=
    Nat.eq_of_factorization_eq (mul_ne_zero hr_ne hr_ne) hn fun p => by
      exact congrFun (congrArg DFunLike.coe hrrfac) p
  exact ⟨r, hEq.symm⟩



theorem mem_sfKernel_iff_odd_factorization (n p : ℕ) :
    p ∈ sfKernel n ↔ Odd (n.factorization p) := by
  constructor
  · intro hp
    rw [sfKernel, Finset.mem_filter] at hp
    exact Nat.not_even_iff_odd.mp (Nat.not_even_iff.mpr hp.2)
  · intro hp
    have hne : n.factorization p ≠ 0 := by
      intro hzero
      rw [hzero] at hp
      exact Nat.not_odd_zero hp
    have hmem : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hne
    rw [Nat.support_factorization] at hmem
    rw [sfKernel, Finset.mem_filter]
    exact ⟨hmem, Nat.not_even_iff.mp (Nat.not_even_iff_odd.mpr hp)⟩



theorem f_prime (omega : Omega) {p : ℕ} (hp : p.Prime) :
    f omega p = eps omega p := by
  rw [f]
  have hsf : sfKernel p = {p} := by
    ext q
    rw [Finset.mem_singleton, mem_sfKernel_iff_odd_factorization, hp.factorization]
    by_cases hq : q = p
    · subst hq
      simp
    · simpa [Finsupp.single_eq_of_ne hq] using hq
  simp [hsf]



theorem even_prodFExponent_iff_even_factorization_sum
    {α : Type*} (I : Finset α) (n : α → ℕ) (p : ℕ) :
    Even (prodFExponent I n p)
      ↔
    Even (∑ i ∈ I, (n i).factorization p) := by
  classical
  rw [prodFExponent_eq_card_filter]
  have hfilter :
      (I.filter fun i => p ∈ sfKernel (n i))
        =
      (I.filter fun i => Odd ((n i).factorization p)) := by
    ext i
    simp [mem_sfKernel_iff_odd_factorization]
  rw [hfilter]
  exact (Finset.even_sum_iff_even_card_odd
    (s := I) (f := fun i => (n i).factorization p)).symm



theorem prod_f_eq_coordChar
    {α : Type*} (I : Finset α) (n : α → ℕ) (omega : Omega) :
    (∏ i ∈ I, f omega (n i))
      =
    coordChar (prodFSupport I n) (prodFExponent I n) omega := by
  classical
  let m : Multiset ℕ := prodFPrimeMultiset I n
  calc
    (∏ i ∈ I, f omega (n i))
        = (m.map fun p => eps omega p).prod := by
          simp [m, prodFPrimeMultiset, f, Multiset.map_bind, Multiset.prod_bind]
    _ = ∏ p ∈ m.toFinset, eps omega p ^ m.count p := by
          rw [Finset.prod_multiset_map_count]
    _ = coordChar (prodFSupport I n) (prodFExponent I n) omega := by
          simp [coordChar, prodFSupport, prodFExponent, m]


theorem prod_parity_indicator (P : Finset ℕ) (k : ℕ → ℕ) :
    (∏ p : P, (if Even (k p) then (1 : ℝ) else 0))
      =
    if (∀ p, p ∈ P → Even (k p)) then 1 else 0 := by
  by_cases hpar : ∀ p, p ∈ P → Even (k p)
  · rw [if_pos hpar]
    exact Finset.prod_eq_one fun p _ => by
      simp [hpar p p.property]
  · rw [if_neg hpar]
    push Not at hpar
    rcases hpar with ⟨p, hp, hp_odd_exp⟩
    exact
      Finset.prod_eq_zero
        (s := Finset.univ)
        (i := ⟨p, hp⟩)
        (by simp)
        (by simp [hp_odd_exp])







theorem isSquare_prod_iff_prodFParity
  {α : Type*}
  (I : Finset α)
  (n : α → ℕ)
  (hpos : ∀ i, i ∈ I → 0 < n i) :
  IsSquare (∏ i ∈ I, n i)
    ↔
  ∀ p, p ∈ prodFSupport I n → Even (prodFExponent I n p) := by
  classical
  have hprod_ne : (∏ i ∈ I, n i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => (hpos i hi).ne'
  constructor
  · intro hsq p _hp
    have hval := factorization_even_of_isSquare hprod_ne hsq p
    rw [factorization_prod_apply I n hpos p] at hval
    exact (even_prodFExponent_iff_even_factorization_sum I n p).mpr hval
  · intro hpar
    refine isSquare_of_forall_factorization_even hprod_ne fun p => ?_
    rw [factorization_prod_apply I n hpos p]
    refine (even_prodFExponent_iff_even_factorization_sum I n p).mp ?_
    by_cases hp : p ∈ prodFSupport I n
    · exact hpar p hp
    · have hnot_pos : ¬ 0 < prodFExponent I n p := by
        intro hpos_exp
        exact hp ((mem_prodFSupport_iff I n p).mpr hpos_exp)
      have hzero : prodFExponent I n p = 0 := Nat.eq_zero_of_not_pos hnot_pos
      rw [hzero]
      exact Even.zero



theorem squareIndicator_eq_prodFParity
  {α : Type*}
  (I : Finset α)
  (n : α → ℕ)
  (hpos : ∀ i, i ∈ I → 0 < n i) :
  squareIndicator (∏ i ∈ I, n i)
    =
  if (∀ p, p ∈ prodFSupport I n → Even (prodFExponent I n p)) then 1 else 0
    := by
  classical
  have hiff := isSquare_prod_iff_prodFParity I n hpos
  by_cases hsq : IsSquare (∏ i ∈ I, n i)
  · rw [squareIndicator, if_pos hsq, if_pos (hiff.mp hsq)]
  · have hnot :
        ¬ ∀ p, p ∈ prodFSupport I n → Even (prodFExponent I n p) := by
      intro hpar
      exact hsq (hiff.mpr hpar)
    rw [squareIndicator, if_neg hsq, if_neg hnot]



theorem integral_prod_f_indexed
  {α : Type*}
  (I : Finset α)
  (n : α → ℕ)
  (hpos : ∀ i, i ∈ I → 0 < n i) :
  ∫ omega, (∏ i ∈ I, f omega (n i)) ∂mu =
    squareIndicator (∏ i ∈ I, n i) := by
  have hfun :
      (fun omega : Omega => ∏ i ∈ I, f omega (n i))
        =
      fun omega : Omega => coordChar (prodFSupport I n) (prodFExponent I n) omega := by
    funext omega
    exact prod_f_eq_coordChar I n omega
  rw [hfun, integral_coordChar, squareIndicator_eq_prodFParity I n hpos,
    prod_parity_indicator]


theorem integral_prod_f
  (ns : Finset ℕ)
  (hpos : ∀ n, n ∈ ns → 0 < n) :
  ∫ omega, (∏ n ∈ ns, f omega n) ∂mu =
    squareIndicator (∏ n ∈ ns, n) :=
  integral_prod_f_indexed ns id hpos

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianSlepianCovariance.lean.
section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Erdos.Problem1144

noncomputable section



theorem candidate_bilinear_coordinate_expansion {m : ℕ}
    (H : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) →L[ℝ] ℝ) (v w : Fin m → ℝ) :
    H v w = ∑ i, ∑ j, v i * w j * H (Pi.single i 1) (Pi.single j 1) := by
  classical
  conv_lhs => rw [pi_eq_sum_univ' v, pi_eq_sum_univ' w]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring



theorem candidate_hessian_trace_eq_covariance {n m : ℕ}
    (H : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) →L[ℝ] ℝ)
    (a : Fin n → Fin m → ℝ) :
    (∑ p, H (a p) (a p)) = ∑ i, ∑ j,
      (∑ p, a p i * a p j) * H (Pi.single i 1) (Pi.single j 1) := by
  calc
    (∑ p, H (a p) (a p)) = ∑ p, ∑ i, ∑ j,
        a p i * a p j * H (Pi.single i 1) (Pi.single j 1) :=
      Finset.sum_congr rfl fun p _ => candidate_bilinear_coordinate_expansion H _ _
    _ = _ := ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_mul]




theorem candidate_gaussianSlepian_covariance_smooth {n m : ℕ}
    {f : (Fin m → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) {C₀ C₁ C₂ : ℝ}
    (hC₀ : ∀ x, ‖f x‖ ≤ C₀) (hC₁ : ∀ x, ‖fderiv ℝ f x‖ ≤ C₁)
    (hC₂ : ∀ x, ‖candidateGaussianHessian f x‖ ≤ C₂)
    (a b : Fin (n + 1) → Fin m → ℝ)
    (hdiag : ∀ i, (∑ p, a p i * a p i) = ∑ p, b p i * b p i)
    (hcov : ∀ i j, i ≠ j → (∑ p, a p i * a p j) ≤ ∑ p, b p i * b p j)
    (hmixed : ∀ x i j, i ≠ j →
      0 ≤ candidateGaussianHessian f x (Pi.single i 1) (Pi.single j 1)) :
    (∫ z, f (candidateGaussianColumns a z) ∂candidatePiGaussian (n + 1)) ≤
      ∫ z, f (candidateGaussianColumns b z) ∂candidatePiGaussian (n + 1) := by
  apply candidate_gaussianSlepian_smoothComparison hf hC₀ hC₁ hC₂ a b
  intro x
  rw [candidate_hessian_trace_eq_covariance, candidate_hessian_trace_eq_covariance]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases h : i = j
  · subst j
    rw [hdiag]
  · exact mul_le_mul_of_nonneg_right (hcov i j h) (hmixed x i j h)

end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyTwoHeightOscillation.lean.
section

open Finset Filter
open scoped BigOperators Topology

namespace Erdos.Problem1144

private theorem candidate_sum_Ioc_weighted_by_parts
    (f w : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    (∑ k ∈ Finset.Ioc A B, w k * f k) =
      w (B + 1) * (∑ k ∈ Finset.Ioc A B, f k) +
        ∑ k ∈ Finset.Ioc A B, (w k - w (k + 1)) * (∑ i ∈ Finset.Ioc A k, f i) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
    simp only [Finset.sum_Ioc_succ_top hAB]
    rw [ih]
    ring

private theorem candidate_sum_Ioc_weight_differences
    (w : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    w (B + 1) + (∑ k ∈ Finset.Ioc A B, (w k - w (k + 1))) = w (A + 1) := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
    rw [Finset.sum_Ioc_succ_top hAB]
    linarith

private theorem candidate_abs_weighted_sum_le_partial_bound
    (f w : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) {K : ℝ}
    (hK : 0 ≤ K) (hpartial : ∀ N ∈ Finset.Icc A B, |∑ k ∈ Finset.Ioc A N, f k| ≤ K)
    (hw : 0 ≤ w (B + 1)) (hfirst : w (A + 1) ≤ 1)
    (hmono : ∀ k ∈ Finset.Ioc A B, w (k + 1) ≤ w k) :
    |∑ k ∈ Finset.Ioc A B, w k * f k| ≤ K := by
  rw [candidate_sum_Ioc_weighted_by_parts f w hAB]
  calc
    _ ≤ |w (B + 1) * (∑ k ∈ Finset.Ioc A B, f k)| +
        ∑ k ∈ Finset.Ioc A B, |(w k - w (k + 1)) * (∑ i ∈ Finset.Ioc A k, f i)| :=
      (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ w (B + 1) * K + ∑ k ∈ Finset.Ioc A B, (w k - w (k + 1)) * K := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg hw]
        exact mul_le_mul_of_nonneg_left (hpartial B (by simp [hAB])) hw
      · apply Finset.sum_le_sum
        intro k hk
        have hnonneg := sub_nonneg.mpr (hmono k hk)
        rw [abs_mul, abs_of_nonneg hnonneg]
        exact mul_le_mul_of_nonneg_left
          (hpartial k (by rcases Finset.mem_Ioc.mp hk with ⟨hAk, hkB⟩; simp [hAk.le, hkB])) hnonneg
    _ = w (A + 1) * K := by
      rw [← Finset.sum_mul, ← add_mul, candidate_sum_Ioc_weight_differences w hAB]
    _ ≤ K := mul_le_of_le_one_left hK hfirst



theorem candidate_rankinPrimeOscillation_le_of_critical_partials
    {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) {a τ K : ℝ} (ha : 0 ≤ a)
    (hK : 0 ≤ K)
    (hpartial : ∀ N ∈ Finset.Icc A B,
      |∑ p ∈ (Finset.Ioc A N).filter Nat.Prime,
        Real.cos (τ * Real.log (p : ℝ)) / p| ≤ K) :
    |∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
      Real.cos (τ * Real.log (p : ℝ)) / p * (p : ℝ) ^ (-a)| ≤ K := by
  let f : ℕ → ℝ := fun p => if p.Prime then Real.cos (τ * Real.log (p : ℝ)) / p else 0
  let w : ℕ → ℝ := fun p => (p : ℝ) ^ (-a)
  have hbound := candidate_abs_weighted_sum_le_partial_bound f w hAB hK
    (fun N hN => by simpa only [f, ← Finset.sum_filter] using hpartial N hN)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ A + 1 by omega))
      (neg_nonpos.mpr ha))
    (fun k hk => Real.rpow_le_rpow_of_nonpos
      (by exact_mod_cast (show 0 < k by have := (Finset.mem_Ioc.mp hk).1; omega))
      (by exact_mod_cast Nat.le_succ k) (neg_nonpos.mpr ha))
  convert hbound using 1
  rw [Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  dsimp only [f, w]
  split_ifs <;> ring



theorem candidate_rankinPrimeOscillation_le_of_thetaError
    {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) {a τ δ : ℝ}
    (ha : 0 ≤ a) (hτ : τ ≠ 0) (hδ : 0 ≤ δ)
    (herror : ∀ x ∈ Set.Icc (A : ℝ) B, |Problem520.thetaError x| ≤ δ * x) :
    |∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
      Real.cos (τ * Real.log (p : ℝ)) / p * (p : ℝ) ^ (-a)| ≤
      (2 / |τ| + 2 * δ + δ * (1 + |τ|) * Real.log ((B : ℝ) / A)) *
        Problem520.invLog A := by
  have hAp : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  have hratio : 1 ≤ (B : ℝ) / A := (le_div_iff₀ hAp).mpr (by simpa using (show (A : ℝ) ≤ B by exact_mod_cast hAB))
  apply candidate_rankinPrimeOscillation_le_of_critical_partials (by omega) hAB ha
  · have hlog := Real.log_nonneg hratio
    have hinv := (Problem520.invLog_pos (x := (A : ℝ)) (by exact_mod_cast (show 1 < A by omega))).le
    positivity
  · intro N hN
    obtain ⟨hAN, hNB⟩ := Finset.mem_Icc.mp hN
    have h := Problem520.abs_primeOscillation_le_of_thetaError hA hAN hτ hδ
      (fun x hx => herror x ⟨hx.1, hx.2.trans (by exact_mod_cast hNB)⟩)
    refine h.trans ?_
    have hNp : (0 : ℝ) < N := hAp.trans_le (by exact_mod_cast hAN)
    have hlog : Real.log ((N : ℝ) / A) ≤ Real.log ((B : ℝ) / A) :=
      Real.log_le_log (div_pos hNp hAp)
        (div_le_div_of_nonneg_right (by exact_mod_cast hNB) hAp.le)
    have hinv := (Problem520.invLog_pos (x := (A : ℝ)) (by exact_mod_cast (show 1 < A by omega))).le
    gcongr



theorem candidate_exists_mediumPNT_rankinPrimeOscillation_bound :
    ∃ c > 0, ∃ C > 0, ∃ X₀ : ℝ, 2 ≤ X₀ ∧
      ∀ A B : ℕ, X₀ ≤ A → 2 ≤ A → A ≤ B →
        ∀ a τ : ℝ, 0 ≤ a → τ ≠ 0 →
          |∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
            Real.cos (τ * Real.log (p : ℝ)) / p * (p : ℝ) ^ (-a)| ≤
            (2 / |τ| + 2 * Problem520.mediumThetaBlockDelta c C A B +
              Problem520.mediumThetaBlockDelta c C A B * (1 + |τ|) *
                Real.log ((B : ℝ) / A)) * Problem520.invLog A := by
  obtain ⟨c, hc, C, hC, X₀, hX₀, htheta⟩ := Problem520.exists_mediumThetaError
  refine ⟨c, hc, C, hC, X₀, hX₀, ?_⟩
  intro A B hX₀A hA hAB a τ ha hτ
  have hδ : 0 ≤ Problem520.mediumThetaBlockDelta c C A B := by
    unfold Problem520.mediumThetaBlockDelta
    have hAp : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
    have hlog : 0 ≤ Real.log (B : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ B by omega))
    positivity
  exact candidate_rankinPrimeOscillation_le_of_thetaError hA hAB ha hτ hδ
    (fun x hx => Problem520.thetaError_le_mediumThetaBlockDelta
      hc hC.le htheta hA hAB hX₀A hx)

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem520/Equation16Helpers.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520











private theorem smoothSum_eq_of_eq_on_primesBelow
    {omega omega' : Omega} {z y : ℕ}
    (h : ∀ p ∈ (y + 1).primesBelow, omega p = omega' p) :
    Ψ omega z y = Ψ omega' z y := by
  classical
  simp_rw [Ψ_eq_sum_squarefreeSmoothSets]
  apply Finset.sum_congr rfl
  intro S hS
  unfold freshCharacter
  apply Finset.prod_congr rfl
  intro p hp
  have hpold : p ∈ (y + 1).primesBelow :=
    (mem_squarefreeSmoothSets.mp hS).1 hp
  simp only [ε, h p hpold]



private theorem mem_old_union_fresh_of_mem_primesBelow_freshCutoff
    {a b k p : ℕ} (hab : a ≤ b)
    (hp : p ∈ (freshCutoff a b k + 1).primesBelow) :
    p ∈ (a + 1).primesBelow ∪ freshPrimes a b := by
  have hpinfo := Nat.mem_primesBelow.mp hp
  have hple : p ≤ freshCutoff a b k := Nat.le_of_lt_succ hpinfo.1
  have hpb : p ≤ b := hple.trans (freshCutoff_le hab)
  by_cases hpa : p ≤ a
  · exact Finset.mem_union_left _ <|
      Nat.mem_primesBelow.mpr ⟨by omega, hpinfo.2⟩
  · exact Finset.mem_union_right _ <|
      mem_freshPrimes.mpr ⟨hpinfo.2, Nat.lt_of_not_ge hpa, hpb⟩



private theorem ΨReal_freshCutoff_eq_of_eq_on_old_union_fresh
    {omega omega' : Omega} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ p ∈ (a + 1).primesBelow ∪ freshPrimes a b,
      omega p = omega' p)
    (z : ℝ) (k : ℕ) :
    ΨReal omega z (freshCutoff a b k) =
      ΨReal omega' z (freshCutoff a b k) := by
  unfold ΨReal
  apply smoothSum_eq_of_eq_on_primesBelow
  intro p hp
  exact h p (mem_old_union_fresh_of_mem_primesBelow_freshCutoff hab hp)



private theorem realSmoothBlockMaxSq_eq_of_eq_on_old_union_fresh
    {omega omega' : Omega} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ p ∈ (a + 1).primesBelow ∪ freshPrimes a b,
      omega p = omega' p)
    (z : ℝ) :
    realSmoothBlockMaxSq a b omega z =
      realSmoothBlockMaxSq a b omega' z := by
  unfold realSmoothBlockMaxSq finiteRunningMax
  apply Finset.sup'_congr
    (show (Finset.range (b + 1)).Nonempty from
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ b)⟩) rfl
  intro k hk
  change |ΨReal omega z (freshCutoff a b k)| ^ 2 =
    |ΨReal omega' z (freshCutoff a b k)| ^ 2
  rw [ΨReal_freshCutoff_eq_of_eq_on_old_union_fresh hab h z k]



theorem realSmoothBlockEnergy_eq_of_eq_on_old_union_fresh
    {omega omega' : Omega} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ p ∈ (a + 1).primesBelow ∪ freshPrimes a b,
      omega p = omega' p) :
    realSmoothBlockEnergy a b omega =
      realSmoothBlockEnergy a b omega' := by
  unfold realSmoothBlockEnergy
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z hz
  change realSmoothBlockMaxSq a b omega z / z ^ 2 =
    realSmoothBlockMaxSq a b omega' z / z ^ 2
  rw [realSmoothBlockMaxSq_eq_of_eq_on_old_union_fresh hab h z]





theorem stronglyMeasurable_realSmoothBlockEnergy_pow
    {a b r : ℕ} (hab : a ≤ b) :
    StronglyMeasurable[Filtration.piFinset
      ((a + 1).primesBelow ∪ freshPrimes a b)]
        (fun omega : Omega ↦ realSmoothBlockEnergy a b omega ^ r) := by
  classical
  let s : Finset ℕ := (a + 1).primesBelow ∪ freshPrimes a b
  let base : Omega := fun _ ↦ false
  let G : (s → Bool) → ℝ := fun eta ↦
    realSmoothBlockEnergy a b (Function.updateFinset base s eta) ^ r
  have hG : StronglyMeasurable G :=
    (measurable_of_finite G).stronglyMeasurable
  have hcomp : StronglyMeasurable[Filtration.piFinset s]
      (fun omega : Omega ↦ G (s.restrict omega)) :=
    hG.comp_measurable (measurable_restrict_piFinset s)
  have heq : (fun omega : Omega ↦ realSmoothBlockEnergy a b omega ^ r) =
      fun omega : Omega ↦ G (s.restrict omega) := by
    funext omega
    change realSmoothBlockEnergy a b omega ^ r =
      realSmoothBlockEnergy a b
        (Function.updateFinset base s (s.restrict omega)) ^ r
    congr 1
    apply realSmoothBlockEnergy_eq_of_eq_on_old_union_fresh hab
    intro p hp
    change p ∈ s at hp
    simp [Function.updateFinset, hp]
  change StronglyMeasurable[Filtration.piFinset s]
    (fun omega : Omega ↦ realSmoothBlockEnergy a b omega ^ r)
  rw [heq]
  exact hcomp



theorem integrable_realSmoothBlockEnergy_pow
    {a b r : ℕ} (hab : a ≤ b) :
    Integrable (fun omega : Omega ↦ realSmoothBlockEnergy a b omega ^ r) μ :=
  integrable_of_stronglyMeasurable_piFinset
    (stronglyMeasurable_realSmoothBlockEnergy_pow (r := r) hab)



private theorem smoothSum_zero_cutoff (omega : Omega) (y : ℕ) :
    Ψ omega 0 y = 0 := by
  have hempty : Nat.smoothNumbersUpTo 0 (y + 1) = ∅ := by
    ext n
    simp only [Nat.mem_smoothNumbersUpTo, Finset.notMem_empty, iff_false]
    rintro ⟨hn, hsmooth⟩
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    exact (Nat.ne_zero_of_mem_smoothNumbers hsmooth) rfl
  unfold Ψ
  rw [hempty]
  simp




theorem abs_ΨReal_le_powerset_card (old : Omega) (z : ℝ) (a : ℕ) :
    |ΨReal old z a| ≤ (((a + 1).primesBelow.powerset.card : ℕ) : ℝ) := by
  have hcard : (squarefreeSmoothSets ⌊z⌋₊ a).card ≤
      ((a + 1).primesBelow.powerset).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  calc
    |ΨReal old z a| = ‖Ψ old ⌊z⌋₊ a‖ := by
      rw [ΨReal, Real.norm_eq_abs]
    _ ≤ (squarefreeSmoothSets ⌊z⌋₊ a).card :=
      norm_Ψ_le_card old ⌊z⌋₊ a
    _ ≤ (((a + 1).primesBelow.powerset.card : ℕ) : ℝ) := by
      exact_mod_cast hcard




theorem integrableOn_ΨReal_sq_div_sq (old : Omega) (a : ℕ) :
    IntegrableOn (fun z : ℝ ↦ |ΨReal old z a| ^ 2 / z ^ 2)
      (Ioi (0 : ℝ)) := by
  let F : ℝ → ℝ := fun z ↦ |ΨReal old z a| ^ 2 / z ^ 2
  let C : ℝ := (((a + 1).primesBelow.powerset.card : ℕ) : ℝ)
  have hnear : IntegrableOn F (Ioc (0 : ℝ) 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo' (μ := volume) (by simp)]
    have hzero : EqOn F 0 (Ioo (0 : ℝ) 1) := by
      intro z hz
      have hfloor : ⌊z⌋₊ = 0 := Nat.floor_eq_zero.mpr hz.2
      change F z = 0
      simp [F, ΨReal, hfloor, smoothSum_zero_cutoff]
    exact (integrableOn_zero (μ := volume) (s := Ioo (0 : ℝ) 1)).congr_fun
      hzero.symm measurableSet_Ioo
  have hfarMajor : IntegrableOn
      (fun z : ℝ ↦ C ^ 2 * z ^ (-2 : ℝ)) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
  have hFmeas : AEStronglyMeasurable F
      (volume.restrict (Ioi (1 : ℝ))) := by
    apply Measurable.aestronglyMeasurable
    exact (((measurable_ΨReal_cutoff old a).abs.pow_const 2).div
      (measurable_id.pow_const 2)).stronglyMeasurable.measurable
  have hfar : IntegrableOn F (Ioi (1 : ℝ)) := by
    refine Integrable.mono' hfarMajor hFmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hzmem
    have hPsi : |ΨReal old z a| ≤ C := by
      simpa only [C] using abs_ΨReal_le_powerset_card old z a
    have hC : 0 ≤ C := by positivity
    have hz : 0 < z := zero_lt_one.trans hzmem
    rw [Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg (sq_nonneg _) (sq_nonneg _))]
    calc
      F z ≤ C ^ 2 / z ^ 2 := by
        unfold F
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hPsi 2) (sq_nonneg z)
      _ = C ^ 2 * z ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num,
          Real.rpow_neg hz.le, Real.rpow_two]
        ring
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  exact hnear.union hfar





theorem integrableOn_realFreshCoefficient_sq_div_sq
    (old : Omega) {a b : ℕ} {S : Finset ℕ}
    (hS : S ∈ (freshPrimes a b).powerset)
    (hbase : IntegrableOn
      (fun w : ℝ ↦ |ΨReal old w a| ^ 2 / w ^ 2) (Ioi (0 : ℝ))) :
    IntegrableOn
      (fun z : ℝ ↦
        |ΨReal old (z / (freshProduct S : ℝ)) a| ^ 2 / z ^ 2)
      (Ioi (0 : ℝ)) := by
  have hSsub : S ⊆ freshPrimes a b := Finset.mem_powerset.mp hS
  have hprime : ∀ p ∈ S, p.Prime := by
    intro p hp
    exact (mem_freshPrimes.mp (hSsub hp)).1
  have hdNat : 0 < freshProduct S := freshProduct_pos_of_primes hprime
  have hd : 0 < (freshProduct S : ℝ) := by exact_mod_cast hdNat
  let d : ℝ := freshProduct S
  let g : ℝ → ℝ := fun w ↦ |ΨReal old w a| ^ 2 / w ^ 2
  have hcomp : IntegrableOn (fun z : ℝ ↦ g (z * d⁻¹)) (Ioi (0 : ℝ)) := by
    exact (integrableOn_Ioi_comp_mul_right_iff g 0 (inv_pos.mpr hd)).2 <| by
      simpa only [g, zero_mul] using hbase
  have hscaled : IntegrableOn
      (fun z : ℝ ↦ d⁻¹ ^ 2 * g (z * d⁻¹)) (Ioi (0 : ℝ)) :=
    hcomp.const_mul _
  refine hscaled.congr_fun ?_ measurableSet_Ioi
  intro z hz
  have hz0 : z ≠ 0 := ne_of_gt hz
  dsimp only [d, g]
  rw [div_eq_mul_inv]
  field_simp [hd.ne', hz0]



theorem integrableOn_realFreshCoefficient_sq_div_sq_of_mem
    (old : Omega) {a b : ℕ} {S : Finset ℕ}
    (hS : S ∈ (freshPrimes a b).powerset) :
    IntegrableOn
      (fun z : ℝ ↦
        |ΨReal old (z / (freshProduct S : ℝ)) a| ^ 2 / z ^ 2)
      (Ioi (0 : ℝ)) :=
  integrableOn_realFreshCoefficient_sq_div_sq old hS
    (integrableOn_ΨReal_sq_div_sq old a)



theorem measurable_realFrozenSmoothPathMaxMoment
    {a b : ℕ} (old : Omega) (r : ℕ) :
    Measurable fun z : ℝ ↦
      realFrozenSmoothPathMaxMoment (a := a) (b := b) old z r := by
  unfold realFrozenSmoothPathMaxMoment
  exact (measurable_of_countable fun n : ℕ ↦
    frozenSmoothPathMaxMoment (a := a) (b := b) old n r).comp
      Nat.measurable_floor


theorem realFrozenSmoothPathMaxMoment_nonneg
    {a b : ℕ} (old : Omega) (z : ℝ) (r : ℕ) :
    0 ≤ realFrozenSmoothPathMaxMoment (a := a) (b := b) old z r :=
  frozenSmoothPathMaxMoment_nonneg old ⌊z⌋₊ r




theorem integrableOn_realFrozenSmoothPathMaxMoment_div_sq_via_bonami
    {a b r : ℕ} (old : Omega) (hab : a ≤ b) (hr : 1 ≤ r) :
    IntegrableOn
      (fun z : ℝ ↦
        realFrozenSmoothPathMaxMoment (a := a) (b := b) old z r / z ^ 2)
      (Ioi (0 : ℝ)) := by
  let P := (freshPrimes a b).powerset
  let weight : Finset ℕ → ℝ := fun S ↦
    ((2 * r - 1 : ℕ) : ℝ) ^ S.card
  let majorant : ℝ → ℝ := fun z ↦
    4 * ∑ S ∈ P, weight S *
      (|ΨReal old (z / (freshProduct S : ℝ)) a| ^ 2 / z ^ 2)
  have hmajorant : IntegrableOn majorant (Ioi (0 : ℝ)) := by
    apply Integrable.const_mul
    apply integrable_finsetSum P
    intro S hS
    apply Integrable.const_mul
    exact integrableOn_realFreshCoefficient_sq_div_sq_of_mem old hS
  have htargetMeas : AEStronglyMeasurable
      (fun z : ℝ ↦
        realFrozenSmoothPathMaxMoment (a := a) (b := b) old z r / z ^ 2)
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((measurable_realFrozenSmoothPathMaxMoment old r).div
      (measurable_id.pow_const 2)).aestronglyMeasurable
  refine Integrable.mono' hmajorant htargetMeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
  rw [Real.norm_eq_abs, abs_of_nonneg
    (div_nonneg (realFrozenSmoothPathMaxMoment_nonneg old z r) hz2)]
  have hbon := realFrozenSmoothPathMaxMoment_le_bonami old z r hab hr
  calc
    realFrozenSmoothPathMaxMoment (a := a) (b := b) old z r / z ^ 2
        ≤ (4 * ∑ S ∈ P, weight S *
            |ΨReal old (z / (freshProduct S : ℝ)) a| ^ 2) / z ^ 2 := by
          apply div_le_div_of_nonneg_right _ hz2
          simp only [P, weight, sq_abs]
          exact hbon
    _ = majorant z := by
      simp only [majorant, div_eq_mul_inv]
      calc
        (4 * ∑ S ∈ P, weight S *
            |ΨReal old (z / (freshProduct S : ℝ)) a| ^ 2) * (z ^ 2)⁻¹ =
            4 * ((∑ S ∈ P, weight S *
              |ΨReal old (z / (freshProduct S : ℝ)) a| ^ 2) *
                (z ^ 2)⁻¹) := by ring
        _ = 4 * ∑ S ∈ P,
            (weight S * |ΨReal old
              (z / (freshProduct S : ℝ)) a| ^ 2) * (z ^ 2)⁻¹ := by
          rw [Finset.sum_mul]
        _ = 4 * ∑ S ∈ P, weight S *
            (|ΨReal old (z / (freshProduct S : ℝ)) a| ^ 2 *
              (z ^ 2)⁻¹) := by
          congr 1
          apply Finset.sum_congr rfl
          intro S hS
          ring











theorem concreteEquation16
    {ell r a b : ℕ} (hell : 0 < ell) (hr : 2 ≤ r)
    (Iold : Omega → ℝ) {Cparseval Crecip : ℝ}
    (hab : a ≤ b) (hlog : 0 < Real.log (b : ℝ))
    (hCparseval : 0 ≤ Cparseval) (hCrecip : 0 ≤ Crecip)
    (hI_nonneg : ∀ old, 0 ≤ Iold old)
    (hparseval : ∀ old,
      (∫ w in Ioi (0 : ℝ), |ΨReal old w a| ^ 2 / w ^ 2) /
          Real.log (b : ℝ) ≤ Cparseval * Iold old)
    (hrecip : freshReciprocalSum a b ≤ Crecip / ell) :
    Integrable (fun omega ↦ realSmoothBlockEnergy a b omega ^ r) μ ∧
      (let C := max (4 * Cparseval) (2 * Crecip)
       ∀ᵐ old ∂μ,
        (μ[(fun omega ↦ realSmoothBlockEnergy a b omega ^ r) |
            Filtration.piFinset ((a + 1).primesBelow)] old) ^
              (1 / (r : ℝ)) ≤
          C * Real.exp (C * r / ell) * Iold old) := by
  constructor
  · exact integrable_realSmoothBlockEnergy_pow (r := r) hab
  · exact conditional_realSmoothBlockMoment_le hell hr Iold hab hlog
      hCparseval hCrecip hI_nonneg
      (stronglyMeasurable_realSmoothBlockEnergy_pow (r := r) hab)
      (fun old v ↦ integrableOn_realFrozenSmoothPathMaxSq_div_sq old v hab)
      (fun old ↦ integrableOn_realFrozenSmoothPathMaxMoment_div_sq_via_bonami
        old hab (by omega))
      (fun old S hS ↦ integrableOn_realFreshCoefficient_sq_div_sq_of_mem old hS)
      hparseval hrecip

end Problem520
end Erdos

end
