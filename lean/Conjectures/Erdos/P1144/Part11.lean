import Conjectures.Erdos.P1144.Part10
import Conjectures.Erdos.P1144.Part05
import Conjectures.Erdos.P1144.Part03
import Conjectures.Erdos.P1144.Part08
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Conjectures.Erdos.P1144.Part09
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Field

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem520/HarperEulerProduct.lean.
section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Erdos
namespace Problem520


















noncomputable def harperEulerFactor
    (omega : Omega) (p : ℕ) (t : ℝ) : ℝ :=
  (1 + ε omega p * Real.cos (t * Real.log (p : ℝ)) /
      Real.sqrt (p : ℝ)) ^ 2 +
    (ε omega p * Real.sin (t * Real.log (p : ℝ)) /
      Real.sqrt (p : ℝ)) ^ 2

theorem harperEulerFactor_nonneg (omega : Omega) (p : ℕ) (t : ℝ) :
    0 ≤ harperEulerFactor omega p t := by
  unfold harperEulerFactor
  positivity


theorem harperEulerFactor_eq
    (omega : Omega) {p : ℕ} (hp : 0 < p) (t : ℝ) :
    harperEulerFactor omega p t =
      1 + (p : ℝ)⁻¹ +
        2 * ε omega p * Real.cos (t * Real.log (p : ℝ)) /
          Real.sqrt (p : ℝ) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hsqrt : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.2 hpR).ne'
  have hsqrtSq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) :=
    Real.sq_sqrt hpR.le
  have htrig :
      Real.sin (t * Real.log (p : ℝ)) ^ 2 +
        Real.cos (t * Real.log (p : ℝ)) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have heps : ε omega p ^ 2 = 1 := ε_sq omega p
  have hinv : (p : ℝ)⁻¹ = (Real.sqrt (p : ℝ))⁻¹ ^ 2 := by
    calc
      (p : ℝ)⁻¹ = (Real.sqrt (p : ℝ) ^ 2)⁻¹ :=
        congrArg (fun x : ℝ ↦ x⁻¹) hsqrtSq.symm
      _ = (Real.sqrt (p : ℝ))⁻¹ ^ 2 := by rw [inv_pow]
  unfold harperEulerFactor
  rw [hinv]
  field_simp [hsqrt]
  nlinarith [hsqrtSq]

theorem stronglyMeasurable_harperEulerFactor (p : ℕ) (t : ℝ) :
    StronglyMeasurable (fun omega : Omega ↦ harperEulerFactor omega p t) := by
  unfold harperEulerFactor
  have heps : StronglyMeasurable (fun omega : Omega ↦ ε omega p) :=
    (measurable_ε p).stronglyMeasurable
  have hreal : StronglyMeasurable (fun omega : Omega ↦
      ε omega p * Real.cos (t * Real.log (p : ℝ)) /
        Real.sqrt (p : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_assoc] using
      heps.mul_const
        (Real.cos (t * Real.log (p : ℝ)) * (Real.sqrt (p : ℝ))⁻¹)
  have himag : StronglyMeasurable (fun omega : Omega ↦
      ε omega p * Real.sin (t * Real.log (p : ℝ)) /
        Real.sqrt (p : ℝ)) := by
    simpa only [div_eq_mul_inv, mul_assoc] using
      heps.mul_const
        (Real.sin (t * Real.log (p : ℝ)) * (Real.sqrt (p : ℝ))⁻¹)
  exact ((stronglyMeasurable_const.add hreal).pow 2).add (himag.pow 2)




theorem integral_harperEulerFactor
    {p : ℕ} (hp : 0 < p) (t : ℝ) :
    (∫ omega, harperEulerFactor omega p t ∂μ) = 1 + (p : ℝ)⁻¹ := by
  have heq : (fun omega : Omega ↦ harperEulerFactor omega p t) =
      fun omega ↦
        (1 + (p : ℝ)⁻¹) +
          (2 * Real.cos (t * Real.log (p : ℝ)) /
            Real.sqrt (p : ℝ)) * ε omega p := by
    funext omega
    rw [harperEulerFactor_eq omega hp]
    ring
  have hc : Integrable (fun _ : Omega ↦ 1 + (p : ℝ)⁻¹) μ :=
    integrable_const _
  have hepsInt : Integrable (fun omega : Omega ↦
      (2 * Real.cos (t * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) *
        ε omega p) μ :=
    (integrable_ε p).const_mul _
  rw [heq, integral_add hc hepsInt, integral_const, integral_const_mul,
    integral_ε]
  simp


noncomputable def harperEulerDensity
    (y : ℕ) (omega : Omega) (t : ℝ) : ℝ :=
  ∏ p ∈ (y + 1).primesBelow, harperEulerFactor omega p t

theorem harperEulerDensity_nonneg (y : ℕ) (omega : Omega) (t : ℝ) :
    0 ≤ harperEulerDensity y omega t := by
  unfold harperEulerDensity
  exact Finset.prod_nonneg fun p hp ↦ harperEulerFactor_nonneg omega p t

theorem stronglyMeasurable_harperEulerDensity (y : ℕ) (t : ℝ) :
    StronglyMeasurable (fun omega : Omega ↦ harperEulerDensity y omega t) := by
  unfold harperEulerDensity
  exact Finset.stronglyMeasurable_fun_prod _ fun p _ ↦
    stronglyMeasurable_harperEulerFactor p t



theorem harperEulerDensity_eq_of_eq_on_primesBelow
    {y : ℕ} {omega omega' : Omega}
    (h : ∀ p ∈ (y + 1).primesBelow, omega p = omega' p) (t : ℝ) :
    harperEulerDensity y omega t = harperEulerDensity y omega' t := by
  unfold harperEulerDensity
  apply Finset.prod_congr rfl
  intro p hp
  unfold harperEulerFactor ε
  rw [h p hp]


theorem stronglyMeasurable_harperEulerDensity_piFinset (y : ℕ) (t : ℝ) :
    StronglyMeasurable[Filtration.piFinset ((y + 1).primesBelow)]
      (fun omega : Omega ↦ harperEulerDensity y omega t) := by
  classical
  let s : Finset ℕ := (y + 1).primesBelow
  let base : Omega := fun _ ↦ false
  let G : (s → Bool) → ℝ := fun eta ↦
    harperEulerDensity y (Function.updateFinset base s eta) t
  have hG : StronglyMeasurable G :=
    (measurable_of_finite G).stronglyMeasurable
  have hcomp : StronglyMeasurable[Filtration.piFinset s]
      (fun omega : Omega ↦ G (s.restrict omega)) :=
    hG.comp_measurable (measurable_restrict_piFinset s)
  have heq : (fun omega : Omega ↦ harperEulerDensity y omega t) =
      fun omega : Omega ↦ G (s.restrict omega) := by
    funext omega
    apply harperEulerDensity_eq_of_eq_on_primesBelow
    intro p hp
    change p ∈ s at hp
    simp [Function.updateFinset, hp]
  change StronglyMeasurable[Filtration.piFinset s]
    (fun omega : Omega ↦ harperEulerDensity y omega t)
  rw [heq]
  exact hcomp


theorem integrable_harperEulerDensity (y : ℕ) (t : ℝ) :
    Integrable (fun omega : Omega ↦ harperEulerDensity y omega t) μ :=
  integrable_of_stronglyMeasurable_piFinset
    (stronglyMeasurable_harperEulerDensity_piFinset y t)


theorem integral_harperEulerDensity (y : ℕ) (t : ℝ) :
    (∫ omega, harperEulerDensity y omega t ∂μ) =
      primeEnergyNormalizer y := by
  let P : Finset ℕ := (y + 1).primesBelow
  let X : P → Omega → ℝ := fun p omega ↦
    harperEulerFactor omega p.1 t
  have hbase : iIndepFun
      (fun p : P ↦ fun omega : Omega ↦ ε omega p.1) μ := by
    exact iIndepFun.precomp (g := fun p : P ↦ p.1)
      Subtype.val_injective iIndepFun_ε
  have hX : iIndepFun X μ := by
    have hcomp := hbase.comp
      (fun p (x : ℝ) ↦
        (1 + x * Real.cos (t * Real.log (p.1 : ℝ)) /
            Real.sqrt (p.1 : ℝ)) ^ 2 +
          (x * Real.sin (t * Real.log (p.1 : ℝ)) /
            Real.sqrt (p.1 : ℝ)) ^ 2)
      (fun _ ↦ by fun_prop)
    exact hcomp
  have hprod := hX.integral_fun_prod_eq_prod_integral
    (fun p ↦ (stronglyMeasurable_harperEulerFactor p.1 t).aestronglyMeasurable)
  unfold harperEulerDensity primeEnergyNormalizer
  calc
    (∫ omega, ∏ p ∈ P, harperEulerFactor omega p t ∂μ) =
        ∫ omega, ∏ p : P, X p omega ∂μ := by
      congr 1
      funext omega
      exact (Finset.prod_coe_sort P (fun p ↦ harperEulerFactor omega p t)).symm
    _ = ∏ p : P, ∫ omega, X p omega ∂μ := hprod
    _ = ∏ p : P, (1 + (p.1 : ℝ)⁻¹) := by
      apply Finset.prod_congr rfl
      intro p _hp
      exact integral_harperEulerFactor
        (Nat.Prime.pos (Nat.prime_of_mem_primesBelow p.property)) t
    _ = ∏ p ∈ P, (1 + (p : ℝ)⁻¹) :=
      Finset.prod_coe_sort P (fun p ↦ 1 + (p : ℝ)⁻¹)


noncomputable def normalizedHarperEulerDensity
    (y : ℕ) (omega : Omega) (t : ℝ) : ℝ :=
  harperEulerDensity y omega t / primeEnergyNormalizer y

theorem normalizedHarperEulerDensity_nonneg
    (y : ℕ) (omega : Omega) (t : ℝ) :
    0 ≤ normalizedHarperEulerDensity y omega t := by
  exact div_nonneg (harperEulerDensity_nonneg y omega t)
    (primeEnergyNormalizer_pos y).le


theorem integrable_normalizedHarperEulerDensity (y : ℕ) (t : ℝ) :
    Integrable
      (fun omega : Omega ↦ normalizedHarperEulerDensity y omega t) μ := by
  unfold normalizedHarperEulerDensity
  exact (integrable_harperEulerDensity y t).div_const _


end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/ExactEnergySmall.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Erdos
namespace Problem520















noncomputable def scheduledPrimeEnergyFiltration
    (y : ℕ → ℕ) (hy : Monotone y) :
    Filtration ℕ (inferInstance : MeasurableSpace Omega) where
  seq j := primeEnergyFiltration (y j)
  mono' _i _j hij := primeEnergyFiltration.mono (hy hij)
  le' j := primeEnergyFiltration.le (y j)

@[simp] theorem scheduledPrimeEnergyFiltration_apply
    (y : ℕ → ℕ) (hy : Monotone y) (j : ℕ) :
    scheduledPrimeEnergyFiltration y hy j = primeEnergyFiltration (y j) := rfl


noncomputable def scheduledExactNormalizedEnergy
    (y : ℕ → ℕ) (j : ℕ) (omega : Omega) : ℝ :=
  exactNormalizedEnergy omega (y j)






section FractionalMoment

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {ν : Measure Ω}




theorem integrable_rpow_of_integrable_nonneg
    [IsFiniteMeasure ν] {W : Ω → ℝ} (hW : Integrable W ν)
    (hWnonneg : ∀ omega, 0 ≤ W omega) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Integrable (fun omega => W omega ^ q) ν := by
  have hnormone : Integrable (fun omega => ‖W omega‖ ^ (1 : ℝ)) ν := by
    simpa using hW.norm
  have hnormq := integrable_norm_rpow_of_le hW.aestronglyMeasurable
    hq0 zero_le_one hq1 hnormone
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hWnonneg _)] using hnormq

variable {𝒜 : Filtration ℕ m0} {X : ℕ → Ω → ℝ}


end FractionalMoment





noncomputable def caichInitialEnergyThreshold
    (ell K : ℕ) (T1 : ℝ) : ℝ :=
  T1 ^ ((1 : ℝ) / 4) / (ell : ℝ) ^ ((K : ℝ) / 2)


noncomputable def caichMaximalEnergyThreshold
    (ell K : ℕ) (T1 : ℝ) : ℝ :=
  T1 ^ ((1 : ℝ) / 2) / (ell : ℝ) ^ ((K : ℝ) / 2)


noncomputable def caichInitialEnergyMomentBudget
    (ell K : ℕ) (C : ℝ) : ℝ :=
  C / (ell : ℝ) ^ ((K : ℝ) / 3)






end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/MertensProduct.lean.
section

open Finset MeasureTheory
open scoped BigOperators
open ArithmeticFunction

namespace Erdos
namespace Problem520
















theorem primeEnergyNormalizer_le_exp_primeReciprocalPrefix (y : ℕ) :
    primeEnergyNormalizer y ≤ Real.exp (primeReciprocalPrefix y) := by
  unfold primeEnergyNormalizer primeReciprocalPrefix
  exact Real.prod_one_add_le_exp_sum _ fun p => by positivity








theorem logSum_eq_mangoldtDivisorSum (y : ℕ) :
    (∑ n ∈ Finset.Ioc 0 y, Real.log (n : ℝ)) =
      ∑ d ∈ Finset.Ioc 0 y, Λ d * (y / d : ℕ) := by
  simp_rw [← vonMangoldt_sum]
  calc
    (∑ n ∈ Finset.Ioc 0 y, ∑ d ∈ n.divisors, Λ d) =
        ∑ n ∈ Finset.Ioc 0 y,
          ∑ d ∈ Finset.Ioc 0 y, if d ∣ n then Λ d else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      calc
        (∑ d ∈ n.divisors, Λ d) =
            ∑ d ∈ n.divisors, if d ∣ n then Λ d else 0 := by
          apply Finset.sum_congr rfl
          intro d hd
          simp [Nat.dvd_of_mem_divisors hd]
        _ = ∑ d ∈ Finset.Ioc 0 y, if d ∣ n then Λ d else 0 := by
          apply Finset.sum_subset
          · intro d hd
            have hdvd := Nat.dvd_of_mem_divisors hd
            have hdpos := Nat.pos_of_mem_divisors hd
            have hdn := Nat.le_of_dvd (Finset.mem_Ioc.mp hn).1 hdvd
            exact Finset.mem_Ioc.mpr
              ⟨hdpos, hdn.trans (Finset.mem_Ioc.mp hn).2⟩
          · intro d _hdI hdnot
            have hndiv : ¬ d ∣ n := by
              intro hdvd
              apply hdnot
              exact Nat.mem_divisors.mpr
                ⟨hdvd, (Finset.mem_Ioc.mp hn).1.ne'⟩
            simp [hndiv]
    _ = ∑ d ∈ Finset.Ioc 0 y,
          ∑ n ∈ Finset.Ioc 0 y, if d ∣ n then Λ d else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ d ∈ Finset.Ioc 0 y, Λ d * (y / d : ℕ) := by
      apply Finset.sum_congr rfl
      intro d _hd
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [Nat.Ioc_filter_dvd_card_eq_div]
      simp [mul_comm]


noncomputable def mangoldtReciprocalPrefix (y : ℕ) : ℝ :=
  ∑ d ∈ Finset.Ioc 0 y, Λ d / (d : ℝ)




theorem mangoldtReciprocalPrefix_le_log_add_const {y : ℕ} (hy : 1 ≤ y) :
    mangoldtReciprocalPrefix y ≤
      Real.log (y : ℝ) + (Real.log 4 + 4) := by
  have hypos : 0 < y := by omega
  have hterm (d : ℕ) (hd : d ∈ Finset.Ioc 0 y) :
      (y : ℝ) * (Λ d / (d : ℝ)) ≤ Λ d * ((y / d : ℕ) + 1) := by
    have hdpos : 0 < d := (Finset.mem_Ioc.mp hd).1
    have hquot : (y : ℝ) / (d : ℝ) ≤ (y / d : ℕ) + 1 := by
      rw [div_le_iff₀ (by exact_mod_cast hdpos)]
      norm_cast
      have hmod := Nat.mod_lt y hdpos
      have hdecomp := Nat.div_add_mod y d
      calc
        y = d * (y / d) + y % d := hdecomp.symm
        _ ≤ d * (y / d) + d := Nat.add_le_add_left hmod.le _
        _ = (y / d + 1) * d := by rw [add_mul, one_mul, mul_comm d]
    calc
      (y : ℝ) * (Λ d / (d : ℝ)) =
          Λ d * ((y : ℝ) / (d : ℝ)) := by ring
      _ ≤ Λ d * ((y / d : ℕ) + 1) :=
        mul_le_mul_of_nonneg_left hquot vonMangoldt_nonneg
  have hsum :
      (y : ℝ) * mangoldtReciprocalPrefix y ≤
        (∑ d ∈ Finset.Ioc 0 y, Λ d * (y / d : ℕ)) +
          ∑ d ∈ Finset.Ioc 0 y, Λ d := by
    unfold mangoldtReciprocalPrefix
    rw [Finset.mul_sum]
    calc
      (∑ d ∈ Finset.Ioc 0 y, (y : ℝ) * (Λ d / (d : ℝ))) ≤
          ∑ d ∈ Finset.Ioc 0 y, Λ d * ((y / d : ℕ) + 1) := by
        exact Finset.sum_le_sum fun d hd => hterm d hd
      _ = (∑ d ∈ Finset.Ioc 0 y, Λ d * (y / d : ℕ)) +
          ∑ d ∈ Finset.Ioc 0 y, Λ d := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro d _hd
        ring
  have hlogsum :
      (∑ n ∈ Finset.Ioc 0 y, Real.log (n : ℝ)) ≤
        (y : ℝ) * Real.log (y : ℝ) := by
    calc
      (∑ n ∈ Finset.Ioc 0 y, Real.log (n : ℝ)) ≤
          ∑ _n ∈ Finset.Ioc 0 y, Real.log (y : ℝ) := by
        apply Finset.sum_le_sum
        intro n hn
        have hnpos : (0 : ℝ) < n := by
          exact_mod_cast (Finset.mem_Ioc.mp hn).1
        have hny : (n : ℝ) ≤ y := by
          exact_mod_cast (Finset.mem_Ioc.mp hn).2
        exact Real.log_le_log hnpos hny
      _ = (y : ℝ) * Real.log (y : ℝ) := by simp
  have hpsi :
      (∑ d ∈ Finset.Ioc 0 y, Λ d) ≤
        (Real.log 4 + 4) * (y : ℝ) := by
    have h := Chebyshev.psi_le_const_mul_self
      (x := (y : ℝ)) (by positivity)
    simpa [Chebyshev.psi] using h
  have hmul :
      (y : ℝ) * mangoldtReciprocalPrefix y ≤
        (y : ℝ) *
          (Real.log (y : ℝ) + (Real.log 4 + 4)) := by
    calc
      (y : ℝ) * mangoldtReciprocalPrefix y ≤
          (∑ d ∈ Finset.Ioc 0 y, Λ d * (y / d : ℕ)) +
            ∑ d ∈ Finset.Ioc 0 y, Λ d := hsum
      _ = (∑ n ∈ Finset.Ioc 0 y, Real.log (n : ℝ)) +
            ∑ d ∈ Finset.Ioc 0 y, Λ d := by
        rw [logSum_eq_mangoldtDivisorSum]
      _ ≤ (y : ℝ) * Real.log (y : ℝ) +
            (Real.log 4 + 4) * (y : ℝ) := add_le_add hlogsum hpsi
      _ = (y : ℝ) *
          (Real.log (y : ℝ) + (Real.log 4 + 4)) := by ring
  have hyposR : (0 : ℝ) < y := by exact_mod_cast hypos
  exact (mul_le_mul_iff_of_pos_left hyposR).mp hmul


noncomputable def weightedPrimeReciprocalPrefix (y : ℕ) : ℝ :=
  ∑ p ∈ (y + 1).primesBelow, Real.log (p : ℝ) / (p : ℝ)

theorem weightedPrimeReciprocalPrefix_le_mangoldt (y : ℕ) :
    weightedPrimeReciprocalPrefix y ≤ mangoldtReciprocalPrefix y := by
  classical
  have hset :
      (y + 1).primesBelow = (Finset.Ioc 0 y).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesBelow, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hpy, hp⟩
      exact ⟨⟨hp.pos, Nat.lt_succ_iff.mp (by simpa using hpy)⟩, hp⟩
    · rintro ⟨⟨_hp0, hpy⟩, hp⟩
      exact ⟨by simpa using Nat.lt_succ_of_le hpy, hp⟩
  unfold weightedPrimeReciprocalPrefix mangoldtReciprocalPrefix
  rw [hset, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro n _hn
  by_cases hp : n.Prime
  · simp [hp, vonMangoldt_apply_prime hp]
  · simp only [hp, if_false]
    exact div_nonneg vonMangoldt_nonneg (by positivity)

theorem weightedPrimeReciprocalPrefix_le_log_add_const
    {y : ℕ} (hy : 1 ≤ y) :
    weightedPrimeReciprocalPrefix y ≤
      Real.log (y : ℝ) + (Real.log 4 + 4) :=
  (weightedPrimeReciprocalPrefix_le_mangoldt y).trans
    (mangoldtReciprocalPrefix_le_log_add_const hy)

private noncomputable def weightedPrimeTerm (n : ℕ) : ℝ :=
  if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0

private theorem sum_weightedPrimeTerm_Icc (y : ℕ) :
    (∑ n ∈ Finset.Icc 0 y, weightedPrimeTerm n) =
      weightedPrimeReciprocalPrefix y := by
  classical
  have hset :
      (y + 1).primesBelow = (Finset.Ioc 0 y).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesBelow, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hpy, hp⟩
      exact ⟨⟨hp.pos, Nat.lt_succ_iff.mp (by simpa using hpy)⟩, hp⟩
    · rintro ⟨⟨_hp0, hpy⟩, hp⟩
      exact ⟨by simpa using Nat.lt_succ_of_le hpy, hp⟩
  rw [weightedPrimeReciprocalPrefix, hset, Finset.sum_filter]
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le y), Finset.sum_cons]
  simp only [weightedPrimeTerm, Nat.not_prime_zero, if_false, zero_add]

private theorem sum_inv_prime_Icc (y : ℕ) :
    (∑ n ∈ Finset.Icc 0 y,
        (Real.log (n : ℝ))⁻¹ * weightedPrimeTerm n) =
      primeReciprocalPrefix y := by
  classical
  have hset :
      (y + 1).primesBelow = (Finset.Ioc 0 y).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesBelow, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hpy, hp⟩
      exact ⟨⟨hp.pos, Nat.lt_succ_iff.mp (by simpa using hpy)⟩, hp⟩
    · rintro ⟨⟨_hp0, hpy⟩, hp⟩
      exact ⟨by simpa using Nat.lt_succ_of_le hpy, hp⟩
  rw [primeReciprocalPrefix, hset, Finset.sum_filter]
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le y), Finset.sum_cons]
  simp only [weightedPrimeTerm, Nat.not_prime_zero, if_false, mul_zero, zero_add]
  apply Finset.sum_congr rfl
  intro n _hn
  by_cases hp : n.Prime
  · have hlog : Real.log (n : ℝ) ≠ 0 :=
      Real.log_ne_zero_of_pos_of_ne_one
        (by exact_mod_cast hp.pos) (by exact_mod_cast hp.ne_one)
    simp [hp, hlog, div_eq_mul_inv, mul_comm]
  · simp [hp]



theorem primeReciprocalPrefix_eq_weighted_integral (y : ℕ) :
    primeReciprocalPrefix y =
      weightedPrimeReciprocalPrefix y / Real.log (y : ℝ) +
        ∫ t in Set.Ioc (2 : ℝ) y,
          weightedPrimeReciprocalPrefix ⌊t⌋₊ / (t * Real.log t ^ 2) := by
  let f : ℝ → ℝ := fun t => (Real.log t)⁻¹
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) y, DifferentiableAt ℝ f t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 := by
      apply Real.log_ne_zero_of_pos_of_ne_one <;> linarith [ht.1]
    dsimp [f]
    exact (Real.differentiableAt_log ht0).inv hlogt
  have hint : IntegrableOn (deriv f) (Set.Icc (2 : ℝ) y) := by
    have hcont : ContinuousOn (fun t : ℝ => -(t * Real.log t ^ 2)⁻¹)
        (Set.Icc (2 : ℝ) y) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := by
        apply Real.log_ne_zero_of_pos_of_ne_one <;> linarith [ht.1]
      exact (((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀
        (mul_ne_zero ht0 (pow_ne_zero 2 hlogt))).neg).continuousWithinAt
    have heq : deriv f = fun t : ℝ => -(t * Real.log t ^ 2)⁻¹ := by
      funext t
      dsimp [f]
      rw [Real.deriv_inv_log]
      simp [div_eq_mul_inv, mul_inv_rev, mul_comm]
    rw [heq]
    exact hcont.integrableOn_Icc
  have hab := sum_mul_eq_sub_integral_mul₁ weightedPrimeTerm
    (by simp [weightedPrimeTerm]) (by simp [weightedPrimeTerm]) (y : ℝ)
    hdiff hint
  rw [Nat.floor_natCast] at hab
  rw [sum_inv_prime_Icc, sum_weightedPrimeTerm_Icc] at hab
  rw [hab]
  simp only [f, div_eq_mul_inv]
  have hi :
      (∫ t in Set.Ioc (2 : ℝ) y,
          deriv (fun t => (Real.log t)⁻¹) t *
            ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, weightedPrimeTerm k) =
        -∫ t in Set.Ioc (2 : ℝ) y,
          weightedPrimeReciprocalPrefix ⌊t⌋₊ *
            (t * Real.log t ^ 2)⁻¹ := by
    calc
      _ = ∫ t in Set.Ioc (2 : ℝ) y,
          -(weightedPrimeReciprocalPrefix ⌊t⌋₊ *
            (t * Real.log t ^ 2)⁻¹) := by
        apply integral_congr_ae
        filter_upwards with t
        rw [Real.deriv_inv_log, sum_weightedPrimeTerm_Icc]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ = _ := by rw [integral_neg]
  rw [hi]
  ring



theorem primeReciprocalPrefix_le_logLog_add_const
    {y : ℕ} (hy : 2 ≤ y) :
    primeReciprocalPrefix y ≤
      logLogNat y +
        (1 - Real.log (Real.log 2) +
          2 * (Real.log 4 + 4) / Real.log 2) := by
  let K : ℝ := Real.log 4 + 4
  have hK : 0 ≤ K := by
    dsimp [K]
    have : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
    linarith
  have hyR : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogy : 0 < Real.log (y : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hyR)
  have hboundary :
      weightedPrimeReciprocalPrefix y / Real.log (y : ℝ) ≤
        1 + K / Real.log 2 := by
    have hweighted :
        weightedPrimeReciprocalPrefix y ≤ Real.log (y : ℝ) + K := by
      simpa [K] using weightedPrimeReciprocalPrefix_le_log_add_const
        (show 1 ≤ y by omega)
    calc
      weightedPrimeReciprocalPrefix y / Real.log (y : ℝ) ≤
          (Real.log (y : ℝ) + K) / Real.log (y : ℝ) :=
        div_le_div_of_nonneg_right hweighted hlogy.le
      _ = 1 + K / Real.log (y : ℝ) := by field_simp
      _ ≤ 1 + K / Real.log 2 := by gcongr
  let g : ℝ → ℝ := fun t =>
    weightedPrimeReciprocalPrefix ⌊t⌋₊ / (t * Real.log t ^ 2)
  let G : ℝ → ℝ := fun t =>
    1 / (t * Real.log t) + K / (t * Real.log t ^ 2)
  have hgInt : IntegrableOn g (Set.Icc (2 : ℝ) y) := by
    have hdenCont : ContinuousOn (fun t : ℝ => (t * Real.log t ^ 2)⁻¹)
        (Set.Icc (2 : ℝ) y) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := by
        apply Real.log_ne_zero_of_pos_of_ne_one <;> linarith [ht.1]
      exact ((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀
        (mul_ne_zero ht0 (pow_ne_zero 2 hlogt))).continuousWithinAt
    have hbase := integrableOn_mul_sum_Icc (m := 0) weightedPrimeTerm
      (show (0 : ℝ) ≤ 2 by norm_num) hdenCont.integrableOn_Icc
    apply hbase.congr_fun
    · intro t _ht
      dsimp [g]
      rw [← sum_weightedPrimeTerm_Icc]
      ring
    · exact measurableSet_Icc
  have hGCont : ContinuousOn G (Set.Icc (2 : ℝ) y) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 := by
      apply Real.log_ne_zero_of_pos_of_ne_one <;> linarith [ht.1]
    dsimp [G]
    have hlogcont := Real.continuousAt_log ht0
    have hden1 : t * Real.log t ≠ 0 := mul_ne_zero ht0 hlogt
    have hden2 : t * Real.log t ^ 2 ≠ 0 :=
      mul_ne_zero ht0 (pow_ne_zero 2 hlogt)
    exact ((continuousAt_const.div (continuousAt_id.mul hlogcont) hden1).add
      (continuousAt_const.div
        (continuousAt_id.mul (hlogcont.pow 2)) hden2)).continuousWithinAt
  have hpoint : ∀ t ∈ Set.Ioc (2 : ℝ) y, g t ≤ G t := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hfloor : 1 ≤ ⌊t⌋₊ := by
      exact (Nat.one_le_floor_iff t).2 (by linarith [ht.1])
    have hweighted := weightedPrimeReciprocalPrefix_le_log_add_const hfloor
    have hfloorle : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith [ht.1])
    have hfloorpos : (0 : ℝ) < ⌊t⌋₊ := by exact_mod_cast hfloor
    have hnum : weightedPrimeReciprocalPrefix ⌊t⌋₊ ≤ Real.log t + K := by
      calc
        weightedPrimeReciprocalPrefix ⌊t⌋₊ ≤
            Real.log (⌊t⌋₊ : ℝ) + (Real.log 4 + 4) := hweighted
        _ ≤ Real.log t + K := by
          dsimp [K]
          gcongr
    dsimp [g, G]
    calc
      weightedPrimeReciprocalPrefix ⌊t⌋₊ / (t * Real.log t ^ 2) ≤
          (Real.log t + K) / (t * Real.log t ^ 2) := by
        exact div_le_div_of_nonneg_right hnum (by positivity)
      _ = 1 / (t * Real.log t) + K / (t * Real.log t ^ 2) := by
        field_simp
  have hintegral :
      (∫ t in Set.Ioc (2 : ℝ) y, g t) ≤
        ∫ t in Set.Ioc (2 : ℝ) y, G t := by
    apply setIntegral_mono_on
    · exact hgInt.mono_set Set.Ioc_subset_Icc_self
    · exact hGCont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    · exact measurableSet_Ioc
    · exact hpoint
  have hGIntegral :
      (∫ t in Set.Ioc (2 : ℝ) y, G t) =
        logLogNat y - Real.log (Real.log 2) +
          K / Real.log 2 - K / Real.log (y : ℝ) := by
    rw [← intervalIntegral.integral_of_le hyR]
    have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) y,
        HasDerivAt
          (fun x : ℝ => Real.log (Real.log x) - K / Real.log x)
          (G t) t := by
      intro t ht
      rw [Set.uIcc_of_le hyR] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := by
        apply Real.log_ne_zero_of_pos_of_ne_one <;> linarith [ht.1]
      dsimp [G]
      convert (Real.hasDerivAt_log ht0).log hlogt |>.sub
        ((hasDerivAt_const t K).div (Real.hasDerivAt_log ht0) hlogt) using 1 <;>
        field_simp <;> ring
    have hGContU : ContinuousOn G (Set.uIcc (2 : ℝ) y) := by
      simpa [Set.uIcc_of_le hyR] using hGCont
    have hbase := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      hGContU.intervalIntegrable
    rw [hbase]
    unfold logLogNat
    ring
  rw [hGIntegral] at hintegral
  have hdrop :
      logLogNat y - Real.log (Real.log 2) +
          K / Real.log 2 - K / Real.log (y : ℝ) ≤
        logLogNat y - Real.log (Real.log 2) + K / Real.log 2 := by
    have : 0 ≤ K / Real.log (y : ℝ) := div_nonneg hK hlogy.le
    linarith
  rw [primeReciprocalPrefix_eq_weighted_integral]
  change weightedPrimeReciprocalPrefix y / Real.log (y : ℝ) +
      (∫ t in Set.Ioc (2 : ℝ) y, g t) ≤ _
  calc
    weightedPrimeReciprocalPrefix y / Real.log (y : ℝ) +
        (∫ t in Set.Ioc (2 : ℝ) y, g t) ≤
      (1 + K / Real.log 2) +
        (logLogNat y - Real.log (Real.log 2) + K / Real.log 2) :=
      (add_le_add) hboundary (hintegral.trans hdrop)
    _ = logLogNat y +
        (1 - Real.log (Real.log 2) +
          2 * (Real.log 4 + 4) / Real.log 2) := by
      dsimp [K]
      ring


theorem primeEnergyNormalizer_le_mertensConstant_mul_log
    {y : ℕ} (hy : 2 ≤ y) :
    primeEnergyNormalizer y ≤
      Real.exp
          (1 - Real.log (Real.log 2) +
            2 * (Real.log 4 + 4) / Real.log 2) *
        Real.log (y : ℝ) := by
  have hprefix := primeReciprocalPrefix_le_logLog_add_const hy
  have hlogy : 0 < Real.log (y : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < y by omega)
  calc
    primeEnergyNormalizer y ≤ Real.exp (primeReciprocalPrefix y) :=
      primeEnergyNormalizer_le_exp_primeReciprocalPrefix y
    _ ≤ Real.exp
        (logLogNat y +
          (1 - Real.log (Real.log 2) +
            2 * (Real.log 4 + 4) / Real.log 2)) :=
      Real.exp_le_exp.mpr hprefix
    _ = Real.exp
          (1 - Real.log (Real.log 2) +
            2 * (Real.log 4 + 4) / Real.log 2) *
        Real.log (y : ℝ) := by
      rw [Real.exp_add]
      unfold logLogNat
      rw [Real.exp_log hlogy]
      ring






noncomputable def reciprocalNatMonoidHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' m n := by simp [Nat.cast_mul, mul_inv_rev, mul_comm]

private def harmonicSmoothEmbedding (y : ℕ) :
    {n // n ∈ Finset.Icc 1 y} ↪ (y + 1).smoothNumbers where
  toFun n := ⟨n.1, Nat.mem_smoothNumbers_of_lt
    (Finset.mem_Icc.mp n.2).1
    (Nat.lt_succ_of_le (Finset.mem_Icc.mp n.2).2)⟩
  inj' a b h := by
    apply Subtype.ext
    exact congrArg (fun x : (y + 1).smoothNumbers => (x : ℕ)) h

private def harmonicSmoothFinset (y : ℕ) :
    Finset (y + 1).smoothNumbers :=
  (Finset.Icc 1 y).attach.map (harmonicSmoothEmbedding y)



theorem harmonic_le_geometricPrimeProduct (y : ℕ) :
    (harmonic y : ℝ) ≤
      ∏ p ∈ (y + 1).primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ := by
  have heuler :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := reciprocalNatMonoidHom)
      (fun {p} hp => by
        change |(p : ℝ)⁻¹| < 1
        rw [abs_of_pos (inv_pos.mpr (by exact_mod_cast hp.pos))]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) (y + 1)
  have hfin :
      (∑ m ∈ harmonicSmoothFinset y, reciprocalNatMonoidHom m) ≤
        ∑' m : (y + 1).smoothNumbers, reciprocalNatMonoidHom m := by
    exact heuler.1.of_norm.sum_le_tsum (harmonicSmoothFinset y)
      (fun m _hm => by
        change 0 ≤ ((m : ℕ) : ℝ)⁻¹
        positivity)
  rw [heuler.2.tsum_eq] at hfin
  calc
    (harmonic y : ℝ) =
        ∑ n ∈ Finset.Icc 1 y, (n : ℝ)⁻¹ := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ = ∑ m ∈ harmonicSmoothFinset y,
        reciprocalNatMonoidHom m := by
      unfold harmonicSmoothFinset
      rw [Finset.sum_map]
      rw [← Finset.sum_attach]
      rfl
    _ ≤ _ := hfin



theorem prod_one_sub_inv_sq_Icc (y : ℕ) (hy : 1 ≤ y) :
    (∏ n ∈ Finset.Icc 2 y, (1 - ((n : ℝ)⁻¹) ^ 2)) =
      ((y + 1 : ℕ) : ℝ) / ((2 * y : ℕ) : ℝ) := by
  induction y with
  | zero => omega
  | succ y ih =>
      by_cases hy1 : y = 0
      · subst y
        norm_num
      · have hypos : 0 < y := Nat.pos_of_ne_zero hy1
        rw [Finset.prod_Icc_succ_top (by omega), ih (by omega)]
        have hyR : (y : ℝ) ≠ 0 := by exact_mod_cast hy1
        have hysR : ((y + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp
        ring



theorem half_le_squareLossPrimeProduct {y : ℕ} (hy : 2 ≤ y) :
    (1 / 2 : ℝ) ≤
      ∏ p ∈ (y + 1).primesBelow, (1 - ((p : ℝ)⁻¹) ^ 2) := by
  have hsubset : (y + 1).primesBelow ⊆ Finset.Icc 2 y := by
    intro p hp
    have hmem := Nat.mem_primesBelow.mp hp
    exact Finset.mem_Icc.mpr
      ⟨hmem.2.two_le, Nat.lt_succ_iff.mp hmem.1⟩
  have hprod :
      (∏ n ∈ Finset.Icc 2 y, (1 - ((n : ℝ)⁻¹) ^ 2)) ≤
        ∏ p ∈ (y + 1).primesBelow, (1 - ((p : ℝ)⁻¹) ^ 2) := by
    exact Finset.prod_le_prod_of_subset_of_le_one₀ hsubset
      (fun n hn => by
        have hn2 : (2 : ℝ) ≤ n := by
          exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hinv : ((n : ℝ)⁻¹) ^ 2 ≤ 1 := by
          have hinv1 : (n : ℝ)⁻¹ ≤ 1 :=
            (inv_le_one₀ (by linarith : (0 : ℝ) < n)).2 (by linarith)
          nlinarith [mul_self_le_mul_self
            (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹) hinv1]
        linarith)
      (fun n _hn _hnot => by
        have := sq_nonneg ((n : ℝ)⁻¹)
        linarith)
  rw [prod_one_sub_inv_sq_Icc y (by omega)] at hprod
  calc
    (1 / 2 : ℝ) ≤
        ((y + 1 : ℕ) : ℝ) / ((2 * y : ℕ) : ℝ) := by
      have hypos : (0 : ℝ) < y := by positivity
      push_cast
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    _ ≤ _ := hprod



theorem primeEnergyNormalizer_eq_squareLoss_mul_geometric (y : ℕ) :
    primeEnergyNormalizer y =
      (∏ p ∈ (y + 1).primesBelow, (1 - ((p : ℝ)⁻¹) ^ 2)) *
        ∏ p ∈ (y + 1).primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ := by
  unfold primeEnergyNormalizer
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hpone : (p : ℝ) ≠ 1 := by
    exact_mod_cast (Nat.Prime.ne_one (Nat.prime_of_mem_primesBelow hp))
  have hden : 1 - (p : ℝ)⁻¹ ≠ 0 := by
    intro h
    have hinv : (p : ℝ)⁻¹ = 1 := (sub_eq_zero.mp h).symm
    apply hpone
    calc
      (p : ℝ) = ((p : ℝ)⁻¹)⁻¹ := (inv_inv _).symm
      _ = 1 := by rw [hinv, inv_one]
  symm
  rw [← div_eq_mul_inv]
  apply (div_eq_iff hden).2
  ring


theorem half_mul_log_le_primeEnergyNormalizer {y : ℕ} (hy : 2 ≤ y) :
    (1 / 2 : ℝ) * Real.log (y : ℝ) ≤ primeEnergyNormalizer y := by
  have hA := half_le_squareLossPrimeProduct hy
  have hB : Real.log (y : ℝ) ≤
      ∏ p ∈ (y + 1).primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ := by
    calc
      Real.log (y : ℝ) ≤ Real.log ((y + 1 : ℕ) : ℝ) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast Nat.le_succ y
      _ ≤ (harmonic y : ℝ) := log_add_one_le_harmonic y
      _ ≤ _ := harmonic_le_geometricPrimeProduct y
  rw [primeEnergyNormalizer_eq_squareLoss_mul_geometric]
  exact mul_le_mul hA hB
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))) (by linarith)



end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/AlignedIntegerGeometry.lean.
section

open Filter Finset MeasureTheory Set
open scoped BigOperators Topology

namespace Erdos
namespace Problem520




























def alignedOuterExponent (K ell : ℕ) : ℕ := 2 ^ (ell ^ K)


def alignedOuterEndpoint (K ell : ℕ) : ℕ :=
  2 ^ alignedOuterExponent K ell


def alignedThinBlockCount (K ell : ℕ) : ℕ := ell ^ (K + 1)


def ceilThinStep (ell E : ℕ) : ℕ := E + E ⌈/⌉ ell


def ceilThinGrow (ell E : ℕ) : ℕ → ℕ
  | 0 => E
  | j + 1 => ceilThinStep ell (ceilThinGrow ell E j)


def alignedThinExponent (K ell j : ℕ) : ℕ :=
  ceilThinGrow ell (alignedOuterExponent K (ell - 2)) j


def alignedThinEndpoint (K ell j : ℕ) : ℕ :=
  2 ^ alignedThinExponent K ell j

@[simp] theorem ceilThinGrow_zero (ell E : ℕ) :
    ceilThinGrow ell E 0 = E := rfl

@[simp] theorem ceilThinGrow_succ (ell E j : ℕ) :
    ceilThinGrow ell E (j + 1) =
      ceilThinStep ell (ceilThinGrow ell E j) := rfl



























@[simp] theorem alignedThinExponent_zero (K ell : ℕ) :
    alignedThinExponent K ell 0 = alignedOuterExponent K (ell - 2) := rfl

@[simp] theorem alignedThinEndpoint_zero (K ell : ℕ) :
    alignedThinEndpoint K ell 0 = alignedOuterEndpoint K (ell - 2) := rfl

























noncomputable def alignedCaichBlockLevel (K n : ℕ) : ℝ :=
  Real.sqrt
      ((n : ℝ) ^ 10 / ((n : ℝ) * Real.log (n : ℝ))) /
    (n : ℝ) ^ ((K : ℝ) / 2)








def alignedScheduleShift (N : ℕ) : ℕ := max 5 N



def shiftedAlignedThinBlockCount (K S ell : ℕ) : ℕ :=
  if ell = 0 then 0 else alignedThinBlockCount K (ell + S)












noncomputable def alignedRootExpTestPoint (m i : ℕ) : ℕ :=
  Nat.floor (Real.exp ((i : ℝ) ^ (1 / (m : ℝ))))



def alignedRootExpTestIndexBound (K m ell : ℕ) : ℕ :=
  (2 * alignedOuterExponent K ell) ^ m




noncomputable def alignedRootExpTests (K m ell : ℕ) : Finset ℕ :=
  if ell < 5 then ∅
  else
    (Finset.range (alignedRootExpTestIndexBound K m ell + 1)).filter
      (fun i =>
        alignedOuterEndpoint K (ell - 1) < alignedRootExpTestPoint m i ∧
          alignedRootExpTestPoint m i ≤ alignedOuterEndpoint K ell)



















end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/CaichInitialSmoothing.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators Interval

namespace Erdos
namespace Problem520












noncomputable def caichStrictSmoothReal
    (omega : Omega) (z : ℝ) (p : ℕ) : ℝ :=
  ΨReal omega z (p - 1)





theorem abs_caichStrictSmoothReal_le
    (omega : Omega) (z : ℝ) (p : ℕ) :
    |caichStrictSmoothReal omega z p| ≤
      ((((p - 1 + 1).primesBelow.powerset.card : ℕ) : ℝ)) := by
  exact abs_ΨReal_le_powerset_card omega z (p - 1)


noncomputable def caichShortPrimeAverage
    (X : ℝ) (p : ℕ) (F : ℝ → ℝ) : ℝ :=
  (X / (p : ℝ)) *
    ∫ t in (p : ℝ)..(p : ℝ) * (1 + 1 / X), F t


theorem caichShortPrimeAverage_nonneg
    {X : ℝ} (hX : 0 < X) {p : ℕ} (hp : 0 < p)
    (F : ℝ → ℝ) (hF : ∀ t, 0 ≤ F t) :
    0 ≤ caichShortPrimeAverage X p F := by
  unfold caichShortPrimeAverage
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hpq : (p : ℝ) ≤ (p : ℝ) * (1 + 1 / X) := by
    have hinv : 0 ≤ 1 / X := by positivity
    nlinarith
  exact mul_nonneg (div_nonneg hX.le hpR.le)
    (intervalIntegral.integral_nonneg hpq fun t _ht ↦ hF t)




noncomputable def caichInitialSmoothedMain
    (X : ℝ) (omega : Omega) (x a b : ℕ) : ℝ :=
  ∑ p ∈ freshPrimes a b,
    caichShortPrimeAverage X p
      (fun t ↦ |caichStrictSmoothReal omega ((x : ℝ) / t) p| ^ 2)


noncomputable def caichInitialSmoothingError
    (X : ℝ) (omega : Omega) (x a b : ℕ) : ℝ :=
  ∑ p ∈ freshPrimes a b,
    caichShortPrimeAverage X p
      (fun t ↦
        |Ψ' omega (x / p) p -
          caichStrictSmoothReal omega ((x : ℝ) / t) p| ^ 2)


theorem caichInitialSmoothingError_nonneg
    {X : ℝ} (hX : 0 < X) (omega : Omega) (x a b : ℕ) :
    0 ≤ caichInitialSmoothingError X omega x a b := by
  unfold caichInitialSmoothingError
  exact Finset.sum_nonneg fun p hp ↦
    caichShortPrimeAverage_nonneg hX
      (mem_freshPrimes.mp hp).1.pos _ (fun t ↦ sq_nonneg _)



end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperProcess.lean.
section

open MeasureTheory
open scoped BigOperators

namespace Erdos
namespace Problem1144




noncomputable def cutoffNormSum (omega : Omega) (N : ℕ) : ℝ :=
  S omega N / Real.sqrt (N : ℝ)



theorem normSum_eq_cutoffNormSum_succ (omega : Omega) (N : ℕ) :
    normSum omega N = cutoffNormSum omega (N + 1) := by
  rfl


noncomputable def smoothProcess (omega : Omega) (X N : ℕ) : ℝ :=
  smoothSum omega X N / Real.sqrt (N : ℝ)


noncomputable def smoothPairCount (X N : ℕ) : ℝ :=
  by
    classical
    exact
      ∑ a ∈ (Finset.Icc 1 N).filter (fun n => IsXSmooth X n),
        ∑ b ∈ (Finset.Icc 1 N).filter (fun n => IsXSmooth X n),
          squareIndicator (a * b)



noncomputable def smoothSquarePairSet (X N : ℕ) :
    Finset (Sigma fun _a : ℕ => ℕ) :=
  by
    classical
    let S := (Finset.Icc 1 N).filter (fun n => IsXSmooth X n)
    exact S.sigma fun a => S.filter fun b => IsSquare (a * b)



noncomputable def smoothSquareKernelSet (X B : ℕ) : Finset ℕ :=
  by
    classical
    exact (Finset.Icc 1 B).filter fun d => Squarefree d ∧ IsXSmooth X d



noncomputable def smoothSquareKernelWeight (X B : ℕ) : ℝ :=
  ∑ d ∈ smoothSquareKernelSet X B, (d : ℝ)⁻¹



noncomputable def smoothKernelTripleSet (X N : ℕ) :
    Finset (Sigma fun _d : ℕ => ℕ × ℕ) :=
  by
    classical
    exact
      (smoothSquareKernelSet X N).sigma fun d =>
        (Finset.Icc 1 (Nat.sqrt (N / d))).product
          (Finset.Icc 1 (Nat.sqrt (N / d)))


def smoothKernelTripleToPair (t : Sigma fun _d : ℕ => ℕ × ℕ) :
    Sigma fun _a : ℕ => ℕ :=
  ⟨t.2.1 ^ 2 * t.1, t.2.2 ^ 2 * t.1⟩




theorem smoothPairCount_eq_card_smoothSquarePairSet (X N : ℕ) :
    smoothPairCount X N = (smoothSquarePairSet X N).card := by
  classical
  unfold smoothPairCount smoothSquarePairSet squareIndicator
  simp




theorem odd_factorization_sq_mul_squarefree_iff_dvd
    {n d u p : ℕ} (hu : u ≠ 0) (hd : Squarefree d)
    (h : u ^ 2 * d = n) (hp : p.Prime) :
    Odd (n.factorization p) ↔ p ∣ d := by
  have hd_ne : d ≠ 0 := hd.ne_zero
  have hfac :
      n.factorization p = 2 * u.factorization p + d.factorization p := by
    rw [← h]
    have hmul :=
      congrArg (fun q : ℕ →₀ ℕ => q p)
        (Nat.factorization_mul (pow_ne_zero 2 hu) hd_ne)
    simpa [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply,
      two_mul] using hmul
  constructor
  · intro hodd
    by_contra hnot
    have hd0 : d.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hnot
    rw [hfac, hd0, add_zero] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) ⟨u.factorization p, by ring⟩
  · intro hpd
    have hd1 : d.factorization p = 1 :=
      Nat.factorization_eq_one_of_squarefree hd hp hpd
    rw [hfac, hd1]
    exact ⟨u.factorization p, by ring⟩



theorem squarefree_parts_eq_of_mul_square
    {a b da db ua ub : ℕ}
    (hua : ua ≠ 0) (hub : ub ≠ 0)
    (hda : Squarefree da) (hdb : Squarefree db)
    (ha : ua ^ 2 * da = a) (hb : ub ^ 2 * db = b)
    (hsq : IsSquare (a * b)) :
    da = db := by
  have ha_ne : a ≠ 0 := by
    rw [← ha]
    exact mul_ne_zero (pow_ne_zero 2 hua) hda.ne_zero
  have hb_ne : b ≠ 0 := by
    rw [← hb]
    exact mul_ne_zero (pow_ne_zero 2 hub) hdb.ne_zero
  rw [Nat.Squarefree.ext_iff hda hdb]
  intro p hp
  have hfac_mul :
      (a * b).factorization p =
        a.factorization p + b.factorization p := by
    have h :=
      congrArg (fun q : ℕ →₀ ℕ => q p)
        (Nat.factorization_mul ha_ne hb_ne)
    simpa [Finsupp.add_apply] using h
  have heven_sum : Even (a.factorization p + b.factorization p) := by
    have heven := factorization_even_of_isSquare
      (mul_ne_zero ha_ne hb_ne) hsq p
    simpa [hfac_mul] using heven
  have hodd_iff : Odd (a.factorization p) ↔ Odd (b.factorization p) :=
    Nat.even_add'.mp heven_sum
  constructor
  · intro hpda
    have haodd : Odd (a.factorization p) :=
      (odd_factorization_sq_mul_squarefree_iff_dvd hua hda ha hp).mpr hpda
    exact
      (odd_factorization_sq_mul_squarefree_iff_dvd hub hdb hb hp).mp
        (hodd_iff.mp haodd)
  · intro hpdb
    have hbodd : Odd (b.factorization p) :=
      (odd_factorization_sq_mul_squarefree_iff_dvd hub hdb hb hp).mpr hpdb
    exact
      (odd_factorization_sq_mul_squarefree_iff_dvd hua hda ha hp).mp
        (hodd_iff.mpr hbodd)



theorem exists_common_squarefree_kernel_of_mul_square
    {a b : ℕ} (ha_pos : 0 < a) (hb_pos : 0 < b)
    (hsq : IsSquare (a * b)) :
    ∃ d u v : ℕ, Squarefree d ∧ 0 < u ∧ 0 < v ∧
      u ^ 2 * d = a ∧ v ^ 2 * d = b := by
  rcases Nat.sq_mul_squarefree_of_pos ha_pos with
    ⟨da, ua, hda_pos, hua_pos, ha, hda⟩
  rcases Nat.sq_mul_squarefree_of_pos hb_pos with
    ⟨db, ub, _hdb_pos, hub_pos, hb, hdb⟩
  have hdeq : da = db :=
    squarefree_parts_eq_of_mul_square
      hua_pos.ne' hub_pos.ne' hda hdb ha hb hsq
  exact ⟨db, ua, ub, hdb, hua_pos, hub_pos, by simpa [hdeq] using ha, hb⟩



theorem exists_smoothSquareKernel_param_of_smooth_pair_square
    {X N a b : ℕ}
    (haIcc : a ∈ Finset.Icc 1 N) (ha_smooth : IsXSmooth X a)
    (hbIcc : b ∈ Finset.Icc 1 N) (_hb_smooth : IsXSmooth X b)
    (hsq : IsSquare (a * b)) :
    ∃ d ∈ smoothSquareKernelSet X N, ∃ u v : ℕ,
      u ^ 2 * d = a ∧ v ^ 2 * d = b := by
  classical
  have ha_pos : 0 < a := (Finset.mem_Icc.mp haIcc).1
  have ha_le : a ≤ N := (Finset.mem_Icc.mp haIcc).2
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hbIcc).1
  rcases exists_common_squarefree_kernel_of_mul_square
      ha_pos hb_pos hsq with
    ⟨d, u, v, hd_sqfree, _hu_pos, _hv_pos, hdu, hdv⟩
  have hd_dvd_a : d ∣ a := ⟨u ^ 2, by rw [mul_comm, hdu]⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sqfree.ne_zero
  have hd_le_N : d ≤ N :=
    (Nat.le_of_dvd ha_pos hd_dvd_a).trans ha_le
  have hd_smooth : IsXSmooth X d := by
    intro p hp_mem
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem
    have hpa : p ∣ a := hpd.trans hd_dvd_a
    have hp_mem_a : p ∈ a.primeFactors :=
      hp_prime.mem_primeFactors hpa ha_pos.ne'
    exact ha_smooth p hp_mem_a
  refine ⟨d, ?_, u, v, hdu, hdv⟩
  unfold smoothSquareKernelSet
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hd_pos, hd_le_N⟩, hd_sqfree, hd_smooth⟩


theorem smoothKernelTripleToPair_surjOn_smoothSquarePairSet (X N : ℕ) :
    Set.SurjOn smoothKernelTripleToPair
      (smoothKernelTripleSet X N : Set (Sigma fun _d : ℕ => ℕ × ℕ))
      (smoothSquarePairSet X N : Set (Sigma fun _a : ℕ => ℕ)) := by
  classical
  intro y hy
  rcases y with ⟨a, b⟩
  unfold smoothSquarePairSet at hy
  simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter] at hy
  rcases hy with ⟨haS, hbS, hsq⟩
  rcases haS with ⟨haIcc, ha_smooth⟩
  rcases hbS with ⟨hbIcc, hb_smooth⟩
  rcases exists_smoothSquareKernel_param_of_smooth_pair_square
      haIcc ha_smooth hbIcc hb_smooth hsq with
    ⟨d, hdKernel, u, v, hdu, hdv⟩
  have ha_le : a ≤ N := (Finset.mem_Icc.mp haIcc).2
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hbIcc).2
  have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hdKernel).1).1
  have hu2_le_div : u ^ 2 ≤ N / d := by
    rw [Nat.le_div_iff_mul_le hd_pos]
    exact hdu ▸ ha_le
  have hv2_le_div : v ^ 2 ≤ N / d := by
    rw [Nat.le_div_iff_mul_le hd_pos]
    exact hdv ▸ hb_le
  have hu_mem : u ∈ Finset.Icc 1 (Nat.sqrt (N / d)) := by
    rw [Finset.mem_Icc]
    constructor
    · have hu_pos : 0 < u := by
        by_contra hu0
        have : a = 0 := by
          rw [← hdu, Nat.eq_zero_of_not_pos hu0]
          simp
        have ha_pos : 0 < a :=
          lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp haIcc).1
        exact (ne_of_gt ha_pos) this
      exact Nat.succ_le_of_lt hu_pos
    · exact Nat.le_sqrt'.mpr hu2_le_div
  have hv_mem : v ∈ Finset.Icc 1 (Nat.sqrt (N / d)) := by
    rw [Finset.mem_Icc]
    constructor
    · have hv_pos : 0 < v := by
        by_contra hv0
        have : b = 0 := by
          rw [← hdv, Nat.eq_zero_of_not_pos hv0]
          simp
        have hb_pos : 0 < b :=
          lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hbIcc).1
        exact (ne_of_gt hb_pos) this
      exact Nat.succ_le_of_lt hv_pos
    · exact Nat.le_sqrt'.mpr hv2_le_div
  refine ⟨⟨d, (u, v)⟩, ?_, ?_⟩
  · unfold smoothKernelTripleSet
    simp only [Finset.mem_coe, Finset.mem_sigma]
    exact ⟨hdKernel, Finset.mem_product.mpr ⟨hu_mem, hv_mem⟩⟩
  · ext <;> simp [smoothKernelTripleToPair, hdu, hdv]



theorem smoothPairCount_le_card_smoothKernelTripleSet (X N : ℕ) :
    smoothPairCount X N ≤ (smoothKernelTripleSet X N).card := by
  rw [smoothPairCount_eq_card_smoothSquarePairSet]
  exact_mod_cast
    Finset.card_le_card_of_surjOn smoothKernelTripleToPair
      (smoothKernelTripleToPair_surjOn_smoothSquarePairSet X N)



theorem card_smoothKernelTripleSet_le_mul_smoothSquareKernelWeight
    (X N : ℕ) :
    ((smoothKernelTripleSet X N).card : ℝ) ≤
      (N : ℝ) * smoothSquareKernelWeight X N := by
  classical
  unfold smoothKernelTripleSet smoothSquareKernelWeight
  rw [Finset.card_sigma]
  calc
    ((∑ x ∈ smoothSquareKernelSet X N,
        ((Finset.Icc 1 (N / x).sqrt).product
          (Finset.Icc 1 (N / x).sqrt)).card : ℕ) : ℝ)
        =
        ∑ x ∈ smoothSquareKernelSet X N,
          (((Finset.Icc 1 (N / x).sqrt).product
            (Finset.Icc 1 (N / x).sqrt)).card : ℝ) := by
          simp
    _ ≤
        ∑ x ∈ smoothSquareKernelSet X N,
          (N : ℝ) / (x : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          calc
            (((Finset.Icc 1 (N / x).sqrt).product
              (Finset.Icc 1 (N / x).sqrt)).card : ℝ)
                =
                ((Nat.sqrt (N / x)) ^ 2 : ℕ) := by
                  simp [Finset.card_product, pow_two]
            _ ≤ ((N / x : ℕ) : ℝ) := by
                  exact_mod_cast Nat.sqrt_le' (N / x)
            _ ≤ (N : ℝ) / (x : ℝ) := by
                  exact Nat.cast_div_le
    _ =
        (N : ℝ) *
          ∑ x ∈ smoothSquareKernelSet X N, (x : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [div_eq_mul_inv]


theorem smoothPairCount_le_mul_smoothSquareKernelWeight
    (X N : ℕ) :
    smoothPairCount X N ≤ (N : ℝ) * smoothSquareKernelWeight X N :=
  (smoothPairCount_le_card_smoothKernelTripleSet X N).trans
    (card_smoothKernelTripleSet_le_mul_smoothSquareKernelWeight X N)


noncomputable def largePrimeProcess (omega : Omega) (X N : ℕ) : ℝ :=
  largePrimeContribution omega X N / Real.sqrt (N : ℝ)




noncomputable def largePrimeCoeff
    (omega : Omega) (_X N p : ℕ) : ℝ :=
  S omega (N / p) / Real.sqrt (N : ℝ)


noncomputable def largePrimeVariance
    (omega : Omega) (X N : ℕ) : ℝ :=
  ∑ p ∈ largePrimeInterval X N, (largePrimeCoeff omega X N p) ^ 2


noncomputable def largePrimeCovariance
    (omega : Omega) (X M N : ℕ) : ℝ :=
  ∑ p ∈ largePrimeInterval X M ∩ largePrimeInterval X N,
    largePrimeCoeff omega X M p * largePrimeCoeff omega X N p



theorem cutoffNormSum_eq_smoothProcess_add_largePrimeProcess
    (omega : Omega) {X N : ℕ} (hN : N < X ^ 2) :
    cutoffNormSum omega N =
      smoothProcess omega X N + largePrimeProcess omega X N := by
  unfold cutoffNormSum smoothProcess largePrimeProcess
  rw [S_eq_smoothSum_add_largePrimeContribution omega hN]
  ring


theorem largePrimeProcess_eq_sum_coeff
    (omega : Omega) (X N : ℕ) :
    largePrimeProcess omega X N =
      ∑ p ∈ largePrimeInterval X N,
        eps omega p * largePrimeCoeff omega X N p := by
  unfold largePrimeProcess largePrimeContribution largePrimeCoeff
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _hp => ?_
  ring







theorem smoothSum_eq_S_of_forall_smooth
    (omega : Omega) {X N : ℕ}
    (h : ∀ n ∈ Finset.Icc 1 N, IsXSmooth X n) :
    smoothSum omega X N = S omega N := by
  classical
  unfold smoothSum S
  rw [Finset.filter_true_of_mem h]










theorem quotient_cutoff_lt_of_lt_mul_of_largePrimeInterval
    {X Y N p : ℕ} (hN : N < X * Y)
    (hp : p ∈ largePrimeInterval X N) :
    N / p < Y := by
  rcases (mem_largePrimeInterval (X := X) (N := N) (p := p)).mp hp with
    ⟨_hp_prime, hXp, _hpN⟩
  have hYpos : 0 < Y := by
    by_contra hY
    have hYzero : Y = 0 := Nat.eq_zero_of_not_pos hY
    simp [hYzero] at hN
  by_contra hquot
  have hYle : Y ≤ N / p := le_of_not_gt hquot
  have hYp_le : Y * p ≤ N := Nat.mul_le_of_le_div p Y N hYle
  have hXY_lt : X * Y < p * Y := Nat.mul_lt_mul_of_pos_right hXp hYpos
  have hpY_le : p * Y ≤ N := by simpa [Nat.mul_comm] using hYp_le
  omega





theorem S_div_eq_smoothSum_of_lt_mul_of_largePrimeInterval
    (omega : Omega) {X Y N p : ℕ} (hN : N < X * Y)
    (hp : p ∈ largePrimeInterval X N) :
    S omega (N / p) = smoothSum omega Y (N / p) := by
  have hquot : N / p < Y :=
    quotient_cutoff_lt_of_lt_mul_of_largePrimeInterval hN hp
  exact
    (smoothSum_eq_S_of_forall_smooth
      (omega := omega) (X := Y) (N := N / p) (by
        intro m hm
        exact isXSmooth_of_lt
          ((Finset.mem_Icc.mp hm).2.trans_lt hquot))).symm



theorem largePrimeCoeff_eq_smallerSmoothSum
    (omega : Omega) {X Y N p : ℕ} (hN : N < X * Y)
    (hp : p ∈ largePrimeInterval X N) :
    largePrimeCoeff omega X N p =
      smoothSum omega Y (N / p) / Real.sqrt (N : ℝ) := by
  unfold largePrimeCoeff
  rw [S_div_eq_smoothSum_of_lt_mul_of_largePrimeInterval omega hN hp]










theorem integrable_f_mul_f (a b : ℕ) :
    Integrable (fun omega : Omega => f omega a * f omega b) mu := by
  refine Integrable.of_bound ?_ 1 ?_
  · exact ((measurable_f a).mul (measurable_f b)).aestronglyMeasurable
  · exact ae_of_all _ fun omega => by
      simp [abs_f]


theorem integral_f_mul_f_eq_squareIndicator
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∫ omega, f omega a * f omega b ∂mu =
      squareIndicator (a * b) := by
  let idx : Bool → ℕ := fun t => if t then a else b
  have hpos : ∀ t, t ∈ (Finset.univ : Finset Bool) → 0 < idx t := by
    intro t _ht
    cases t
    · exact hb
    · exact ha
  have h := integral_prod_f_indexed
    (I := (Finset.univ : Finset Bool)) (n := idx) hpos
  have hfun :
      (fun omega : Omega => f omega a * f omega b)
        =
      (fun omega : Omega => ∏ t, f omega (idx t)) := by
    funext omega
    simp [idx]
  have hprod : (∏ t ∈ (Finset.univ : Finset Bool), idx t) = a * b := by
    simp [idx]
  rw [hfun, h, hprod]


theorem integrable_S_sq (N : ℕ) :
    Integrable (fun omega : Omega => (S omega N) ^ 2) mu := by
  refine
    Integrable.of_bound
      ((measurable_S N).pow_const 2).aestronglyMeasurable
      ((N : ℝ) ^ 2) ?_
  exact ae_of_all _ fun omega => by
    have hS := abs_S_le omega N
    rw [Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg (S omega N))]
    have hSsq : (S omega N) ^ 2 = |S omega N| ^ 2 := by
      rw [sq_abs]
    rw [hSsq]
    exact pow_le_pow_left₀ (abs_nonneg _) hS 2


theorem integrable_S_mul_S (M N : ℕ) :
    Integrable (fun omega : Omega => S omega M * S omega N) mu := by
  refine
    Integrable.of_bound
      ((measurable_S M).mul (measurable_S N)).aestronglyMeasurable
      ((M : ℝ) * (N : ℝ)) ?_
  exact ae_of_all _ fun omega => by
    have hM := abs_S_le omega M
    have hN := abs_S_le omega N
    rw [Real.norm_eq_abs, abs_mul]
    exact
      mul_le_mul hM hN (abs_nonneg _) (by exact_mod_cast Nat.zero_le M)


theorem integral_smoothSum_sq_eq_smoothPairCount (X N : ℕ) :
    ∫ omega, (smoothSum omega X N) ^ 2 ∂mu =
      smoothPairCount X N := by
  classical
  unfold smoothSum smoothPairCount
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro b hb
      have ha_pos : 0 < a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hb_pos : 0 < b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      exact integral_f_mul_f_eq_squareIndicator ha_pos hb_pos
    · intro b _hb
      exact integrable_f_mul_f a b
  · intro a _ha
    exact
      integrable_finsetSum
        ((Finset.Icc 1 N).filter (fun n => IsXSmooth X n))
        fun b _hb => integrable_f_mul_f a b


theorem integrable_smoothSum_sq (X N : ℕ) :
    Integrable (fun omega : Omega => (smoothSum omega X N) ^ 2) mu := by
  classical
  unfold smoothSum
  simp_rw [pow_two, Finset.sum_mul_sum]
  exact
    integrable_finsetSum
      ((Finset.Icc 1 N).filter (fun n => IsXSmooth X n))
      fun a _ha =>
        integrable_finsetSum
          ((Finset.Icc 1 N).filter (fun n => IsXSmooth X n))
          fun b _hb => integrable_f_mul_f a b


theorem integrable_smoothProcess_sq (X N : ℕ) :
    Integrable (fun omega : Omega => (smoothProcess omega X N) ^ 2) mu := by
  refine
    ((integrable_smoothSum_sq X N).div_const
      ((Real.sqrt (N : ℝ)) ^ 2)).congr ?_
  exact ae_of_all _ fun omega => by
    change
      (smoothSum omega X N) ^ 2 / (Real.sqrt (N : ℝ)) ^ 2 =
        (smoothProcess omega X N) ^ 2
    unfold smoothProcess
    ring


theorem integral_smoothProcess_sq_eq_smoothPairCount_div (X N : ℕ) :
    ∫ omega, (smoothProcess omega X N) ^ 2 ∂mu =
      smoothPairCount X N / (Real.sqrt (N : ℝ)) ^ 2 := by
  calc
    ∫ omega, (smoothProcess omega X N) ^ 2 ∂mu
        =
        ∫ omega,
          (smoothSum omega X N) ^ 2 / (Real.sqrt (N : ℝ)) ^ 2 ∂mu := by
          apply integral_congr_ae
          exact ae_of_all _ fun omega => by
            unfold smoothProcess
            ring
    _ =
        (∫ omega, (smoothSum omega X N) ^ 2 ∂mu) /
          (Real.sqrt (N : ℝ)) ^ 2 := by
          rw [integral_div]
    _ = smoothPairCount X N / (Real.sqrt (N : ℝ)) ^ 2 := by
          rw [integral_smoothSum_sq_eq_smoothPairCount]



theorem measure_smoothProcess_lt_neg_le_second
    {X N : ℕ} {B : ℝ} (hB : 0 < B) :
    mu {omega | smoothProcess omega X N < -B} ≤
      ENNReal.ofReal
        ((smoothPairCount X N / (Real.sqrt (N : ℝ)) ^ 2) / B ^ 2) := by
  let E : Set Omega := {omega | smoothProcess omega X N < -B}
  let T : Set Omega := {omega | B ^ 2 ≤ (smoothProcess omega X N) ^ 2}
  have hsubset : E ⊆ T := by
    intro omega hlt
    have hlt' : smoothProcess omega X N < -B := by
      simpa [E] using hlt
    have hleabs : B ≤ |smoothProcess omega X N| := by
      rw [le_abs]
      right
      linarith
    have hpow : B ^ 2 ≤ |smoothProcess omega X N| ^ 2 :=
      pow_le_pow_left₀ hB.le hleabs 2
    rw [← abs_pow] at hpow
    simpa [T,
      abs_of_nonneg
        (by positivity : 0 ≤ (smoothProcess omega X N) ^ 2)] using hpow
  have hnonneg :
      0 ≤ᵐ[mu] fun omega => (smoothProcess omega X N) ^ 2 :=
    ae_of_all _ fun omega => by positivity
  have hmarkov :=
    mul_meas_ge_le_integral_of_nonneg (μ := mu)
      (f := fun omega => (smoothProcess omega X N) ^ 2)
      hnonneg (integrable_smoothProcess_sq X N) (B ^ 2)
  have hTreal :
      mu.real T ≤
        (smoothPairCount X N / (Real.sqrt (N : ℝ)) ^ 2) / B ^ 2 := by
    have hmul :
        B ^ 2 * mu.real T ≤
          smoothPairCount X N / (Real.sqrt (N : ℝ)) ^ 2 := by
      calc
        B ^ 2 * mu.real T
            ≤ ∫ omega, (smoothProcess omega X N) ^ 2 ∂mu := by
              simpa [T] using hmarkov
        _ = smoothPairCount X N / (Real.sqrt (N : ℝ)) ^ 2 := by
              rw [integral_smoothProcess_sq_eq_smoothPairCount_div]
    rw [le_div_iff₀ (pow_pos hB 2)]
    exact by simpa [mul_comm] using hmul
  have hEreal :
      mu.real E ≤
        (smoothPairCount X N / (Real.sqrt (N : ℝ)) ^ 2) / B ^ 2 :=
    (measureReal_mono hsubset).trans hTreal
  rw [← ofReal_measureReal (μ := mu) (s := E)]
  exact ENNReal.ofReal_le_ofReal hEreal


























theorem normSum_ge_of_largePrimeProcess_ge_of_smoothProcess_ge
    (omega : Omega) {X N : ℕ} {M buffer : ℝ}
    (hN : N + 1 < X ^ 2)
    (hLarge : M + buffer ≤ largePrimeProcess omega X (N + 1))
    (hSmooth : -buffer ≤ smoothProcess omega X (N + 1)) :
    M ≤ normSum omega N := by
  rw [normSum_eq_cutoffNormSum_succ,
    cutoffNormSum_eq_smoothProcess_add_largePrimeProcess omega hN]
  linarith


theorem blockSuccess_of_largePrimeProcess_ge_of_smoothProcess_ge
    (lo hi cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (omega : Omega) (j N : ℕ)
    (hmem : N ∈ Finset.Icc (lo j) (hi j))
    (hN : N + 1 < (cut j) ^ 2)
    (hLarge :
      M j + buffer j ≤ largePrimeProcess omega (cut j) (N + 1))
    (hSmooth :
      -buffer j ≤ smoothProcess omega (cut j) (N + 1)) :
    blockSuccess lo hi M omega j := by
  exact
    ⟨N, hmem,
      normSum_ge_of_largePrimeProcess_ge_of_smoothProcess_ge
        (omega := omega) (X := cut j) (N := N)
        (M := M j) (buffer := buffer j) hN hLarge hSmooth⟩




theorem measurable_smoothProcess (X N : ℕ) :
    Measurable fun omega : Omega => smoothProcess omega X N := by
  classical
  unfold smoothProcess smoothSum
  exact
    (Finset.measurable_sum _ fun n _hn => measurable_f n).div_const _


theorem measurable_largePrimeContribution (X N : ℕ) :
    Measurable fun omega : Omega => largePrimeContribution omega X N := by
  unfold largePrimeContribution
  exact
    Finset.measurable_sum _ fun p _hp =>
      (measurable_eps p).mul (measurable_S (N / p))


theorem measurable_largePrimeProcess (X N : ℕ) :
    Measurable fun omega : Omega => largePrimeProcess omega X N := by
  unfold largePrimeProcess
  exact (measurable_largePrimeContribution X N).div_const _



end Problem1144
end Erdos

end
