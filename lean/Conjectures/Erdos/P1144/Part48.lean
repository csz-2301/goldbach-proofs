import Conjectures.Erdos.P1144.Part47
import Conjectures.Erdos.P1144.Part36
import Mathlib.NumberTheory.Harmonic.Bounds
import Conjectures.Erdos.P1144.Part24
import Conjectures.Erdos.P1144.MathlibCompat
import Conjectures.Erdos.P1144.Part03
import Conjectures.Erdos.P1144.Part42
import Conjectures.Erdos.P1144.Part19

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperCandidateSpectralRegionMoments.lean.
section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section


def candidateFiniteSpectralRegionEnergy (y : ℕ) (σ : ℝ) (S : Set ℝ)
    (ω : Problem520.Omega) : ℝ :=
  σ * ∫ t in S, candidateCompleteZetaWeight σ t *
    harperRankinEulerDensity y (2 * σ) ω t

theorem candidateFiniteSpectralRegionEnergy_nonneg (y : ℕ) {σ : ℝ}
    (hσ : 0 ≤ σ) (S : Set ℝ) (ω : Problem520.Omega) :
    0 ≤ candidateFiniteSpectralRegionEnergy y σ S ω :=
  mul_nonneg hσ (integral_nonneg fun t =>
    mul_nonneg (candidateCompleteZetaWeight_nonneg σ t)
      (harperRankinEulerDensity_nonneg y (2 * σ) ω t))

theorem candidate_integrable_finiteSpectralRegionEnergy_rpow
    (y : ℕ) (σ q : ℝ) (S : Set ℝ) :
    Integrable (fun ω => candidateFiniteSpectralRegionEnergy y σ S ω ^ q)
      Problem520.μ :=
  candidate_integrable_euler_functional y (2 * σ)
    (fun f => (σ * ∫ t in S, candidateCompleteZetaWeight σ t * f t) ^ q)

theorem candidate_integrable_finiteSpectralRegionEnergy
    (y : ℕ) (σ : ℝ) (S : Set ℝ) :
    Integrable (candidateFiniteSpectralRegionEnergy y σ S) Problem520.μ :=
  candidate_integrable_euler_functional y (2 * σ)
    (fun f => σ * ∫ t in S, candidateCompleteZetaWeight σ t * f t)


theorem candidate_integral_finiteSpectralRegionEnergy (y : ℕ) {σ : ℝ}
    (hσ : σ ∈ Ioc (0 : ℝ) (1 / 2)) {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ ω, candidateFiniteSpectralRegionEnergy y σ S ω ∂Problem520.μ) =
      σ * ((∫ t in S, candidateCompleteZetaWeight σ t) *
        harperRankinPrimeEnergyNormalizer y (2 * σ)) := by
  have hi := (candidate_integrable_complete_zeta_weight hσ).indicator hS
  have he (ω : Problem520.Omega) :
      (∫ t in S, candidateCompleteZetaWeight σ t *
          harperRankinEulerDensity y (2 * σ) ω t) =
        ∫ t, S.indicator (candidateCompleteZetaWeight σ) t *
          harperRankinEulerDensity y (2 * σ) ω t := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      by_cases ht : t ∈ S <;> simp [ht]
  unfold candidateFiniteSpectralRegionEnergy
  simp_rw [he]
  rw [integral_const_mul, candidate_integral_weight_mul_euler y (2 * σ) hi,
    integral_indicator hS]



theorem candidate_exists_finiteSpectralRegion_high_moment {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Ioc (0 : ℝ) (1 / 2), ∀ y : ℕ,
      (∫ ω, candidateFiniteSpectralRegionEnergy y σ {t | η ≤ |t|} ω ^
        (1 / 8 : ℝ) ∂Problem520.μ) ≤ C := by
  obtain ⟨C, hC, hb⟩ := candidate_complete_zeta_weight_high_integral_bounded hη
  refine ⟨C ^ (1 / 8 : ℝ), Real.rpow_nonneg hC _, ?_⟩
  intro σ hσ y
  have hσpos := hσ.1
  let S : Set ℝ := {t | η ≤ |t|}
  have hS : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have hi := candidate_integrable_finiteSpectralRegionEnergy y σ S
  have hip := candidate_integrable_finiteSpectralRegionEnergy_rpow y σ (1 / 8 : ℝ) S
  have hj := (Real.concaveOn_rpow (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num : (1 / 8 : ℝ) ≤ 1)).le_map_integral
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 8)).continuousOn
    isClosed_Ici (ae_of_all Problem520.μ
      (candidateFiniteSpectralRegionEnergy_nonneg y hσ.1.le S)) hi hip
  apply hj.trans
  apply Real.rpow_le_rpow
    (integral_nonneg (candidateFiniteSpectralRegionEnergy_nonneg y hσ.1.le S))
    _ (by norm_num)
  rw [candidate_integral_finiteSpectralRegionEnergy y hσ hS]
  have hnorm := candidate_rankinNormalizer_upper y (by positivity : 0 < 2 * σ)
  have hn0 := (harperRankinPrimeEnergyNormalizer_pos y (2 * σ)).le
  have hw0 : 0 ≤ ∫ t in S, candidateCompleteZetaWeight σ t :=
    integral_nonneg (candidateCompleteZetaWeight_nonneg σ)
  calc
    _ ≤ σ * (C * (1 + 1 / (2 * σ))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (hb σ hσ).2 hnorm hn0 hC) hσpos.le
    _ = C * (σ + 1 / 2) := by field_simp [hσpos.ne']
    _ ≤ C := by nlinarith [hσ.2]



theorem candidate_finiteSpectralRegion_interval_moment_le
    {σ U u v B : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) (1 / 2))
    (hU : 0 < U) (hU1 : U ≤ 1 / 4) (hσU : σ ≤ U)
    (huv : u ≤ v) (hlen : v - u ≤ U)
    (hwindow : ∀ t ∈ Icc u v, |t| ≤ 2 * U) (hB : 0 ≤ B)
    (hweight : ∀ t ∈ Icc u v,
      σ * candidateCompleteZetaWeight σ t ≤ B * (2 * σ / U ^ 2))
    {y : ℕ} (hy : ⌊Real.exp (1 / (2 * U))⌋₊ ≤ y) :
    (∫ ω, candidateFiniteSpectralRegionEnergy y σ (Icc u v) ω ^
      (1 / 8 : ℝ) ∂Problem520.μ) ≤
        B ^ (1 / 8 : ℝ) * candidateEulerIntervalMomentConstant * U ^ (1 / 16 : ℝ) := by
  have hσpos := hσ.1
  have hpoint (ω : Problem520.Omega) :
      candidateFiniteSpectralRegionEnergy y σ (Icc u v) ω ≤
        B * (2 * σ / U ^ 2 * candidateShiftedEulerIntervalEnergy y (2 * σ) u v ω) := by
    unfold candidateFiniteSpectralRegionEnergy candidateShiftedEulerIntervalEnergy
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    have hc := candidate_continuous_shifted_euler_density y (2 * σ) ω
    apply setIntegral_mono_on
      (((continuous_candidateCompleteZetaWeight hσ.1).mul hc).const_mul σ).integrableOn_Icc
      ((hc.const_mul (2 * σ / U ^ 2)).const_mul B).integrableOn_Icc
      measurableSet_Icc
    intro t ht
    change σ * (candidateCompleteZetaWeight σ t *
      harperRankinEulerDensity y (2 * σ) ω t) ≤ _
    nlinarith [mul_le_mul_of_nonneg_right (hweight t ht)
      (harperRankinEulerDensity_nonneg y (2 * σ) ω t)]
  have hscalar : 0 ≤ 2 * σ / U ^ 2 := by positivity
  have hpow (ω : Problem520.Omega) :
      candidateFiniteSpectralRegionEnergy y σ (Icc u v) ω ^ (1 / 8 : ℝ) ≤
        B ^ (1 / 8 : ℝ) *
          (2 * σ / U ^ 2 * candidateShiftedEulerIntervalEnergy y (2 * σ) u v ω) ^
            (1 / 8 : ℝ) := by
    rw [← Real.mul_rpow hB (mul_nonneg hscalar
      (candidate_shifted_euler_interval_nonneg y (2 * σ) u v ω))]
    exact Real.rpow_le_rpow
      (candidateFiniteSpectralRegionEnergy_nonneg y hσ.1.le _ ω) (hpoint ω) (by norm_num)
  have hiR := candidate_integrable_euler_functional y (2 * σ)
    (fun f => B ^ (1 / 8 : ℝ) *
      (2 * σ / U ^ 2 * ∫ t in Icc u v, f t) ^ (1 / 8 : ℝ))
  have hiL := candidate_integrable_finiteSpectralRegionEnergy_rpow y σ (1 / 8 : ℝ) (Icc u v)
  refine (integral_mono hiL hiR hpow).trans ?_
  rw [integral_const_mul]
  have hb := candidate_integral_shifted_euler_interval_scaled_le hU hU1
    (by positivity : 0 < 2 * σ) (by linarith : 2 * σ ≤ 2 * U)
    huv hlen hwindow hy
  exact (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hB _)).trans_eq (by ring)



theorem candidate_exists_finiteSpectralRegion_small_moment :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Ioc (0 : ℝ) (1 / 8),
      ∀ U ∈ Ioc (0 : ℝ) (1 / 4), σ ≤ U → ∀ u v : ℝ,
      u ≤ v → v - u ≤ U → (∀ t ∈ Icc u v, |t| ≤ 2 * U) →
      (∀ t ∈ Icc u v, U ≤ 4 * (σ + |t|)) → ∀ y : ℕ,
      ⌊Real.exp (1 / (2 * U))⌋₊ ≤ y →
      (∫ ω, candidateFiniteSpectralRegionEnergy y σ (Icc u v) ω ^
        (1 / 8 : ℝ) ∂Problem520.μ) ≤ C * U ^ (1 / 16 : ℝ) := by
  obtain ⟨C, hC, hb⟩ := candidate_complete_zeta_weight_central_upper
  have hCI : 0 ≤ candidateEulerIntervalMomentConstant := by
    have hc := candidateRankinNormalizerConstant_pos
    unfold candidateEulerIntervalMomentConstant
    positivity
  refine ⟨(8 * C) ^ (1 / 8 : ℝ) * candidateEulerIntervalMomentConstant,
    mul_nonneg (Real.rpow_nonneg (by positivity) _) hCI, ?_⟩
  intro σ hσ U hU hσU u v huv hlen hwindow hsep y hy
  have hσ' : σ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hσ.1, by linarith [hσ.2]⟩
  apply candidate_finiteSpectralRegion_interval_moment_le hσ' hU.1 hU.2 hσU
    huv hlen hwindow (by positivity) _ hy
  intro t ht
  have hd : 0 < σ + |t| := add_pos_of_pos_of_nonneg hσ.1 (abs_nonneg t)
  have hw := hb σ hσ' t (by linarith [hwindow t ht, hU.2])
  have hs : U ^ 2 ≤ 16 * (σ + |t|) ^ 2 := by
    nlinarith [hsep t ht, sq_nonneg (4 * (σ + |t|) - U)]
  have hd' : C / (σ + |t|) ^ 2 ≤ 16 * C / U ^ 2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hd) (sq_pos_of_pos hU.1)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hs hC.le]
  calc
    _ ≤ σ * (16 * C / U ^ 2) := mul_le_mul_of_nonneg_left (hw.trans hd') hσ.1.le
    _ = (8 * C) * (2 * σ / U ^ 2) := by ring

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateWhiteCrossingProbability.lean.
section

open MeasureTheory ProbabilityTheory

namespace Erdos.Problem1144



theorem candidate_integrable_comparisonWhiteCrossing
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Measure Omega) [IsProbabilityMeasure Q] (sf : Bool) (u : ι → ℝ)
    {T : ℝ} (hT : 0 < T) (J : Omega → Finset ι)
    (hJ : ∀ i, MeasurableSet {ω | i ∈ J ω}) (K : ℝ) :
    Integrable (candidateComparisonWhiteCrossing sf u T J K) Q := by
  exact candidate_integrable_gaussian_selected_probability Q
    (candidate_measurable_random_gram volume
      (fun i ω => candidateComparisonWhite sf ω (u i) T)
      (fun i => measurable_candidateComparisonWhite sf (u i) T))
    (fun ω => candidateWeightedGram_posSemidef volume
      (fun i => candidateComparisonWhite sf ω (u i) T) (fun _ => 1)
      (fun i j => by
        have hi := candidate_memLp_comparisonWhite sf ω (u i) hT
        have hj := candidate_memLp_comparisonWhite sf ω (u j) hT
        simp only [one_mul]; exact hi.integrable_mul hj)
      (ae_of_all _ fun _ => Or.inl zero_le_one)) J hJ K



theorem candidate_integral_comparisonWhiteCrossing_antitone
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Measure Omega) [IsProbabilityMeasure Q] (sf : Bool) (u : ι → ℝ)
    {T : ℝ} (hT : 0 < T) (J : Omega → Finset ι)
    (hJ : ∀ i, MeasurableSet {ω | i ∈ J ω}) {K L : ℝ} (hKL : K ≤ L) :
    (∫ ω, candidateComparisonWhiteCrossing sf u T J L ω ∂Q) ≤
      ∫ ω, candidateComparisonWhiteCrossing sf u T J K ω ∂Q := by
  apply integral_mono (candidate_integrable_comparisonWhiteCrossing Q sf u hT J hJ L)
    (candidate_integrable_comparisonWhiteCrossing Q sf u hT J hJ K)
  intro ω
  exact measureReal_mono fun _ ⟨i, hi, hx⟩ => ⟨i, hi, hKL.trans_lt hx⟩

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidatePrimeWhiteComparisonLaws.lean.
section

open MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped BigOperators

namespace Erdos.Problem1144



theorem candidate_sum_primeWhiteIndex {T h : ℝ} (hh : 0 ≤ h) (n : ℕ) (F : ℕ → ℝ) :
    (∑ q : candidatePrimeWhiteIndex T h n, F q.2.val) =
      ∑ p ∈ (Finset.Ioc ⌊Real.exp T⌋₊ ⌊Real.exp (T + (n : ℝ) * h)⌋₊).filter Nat.Prime,
        F p := by
  change (∑ q : Sigma (fun j : Fin n ↦ ↥(candidateLogPrimeBin (T + (j : ℝ) * h) h)), _) = _
  rw [Fintype.sum_sigma]
  simp_rw [Finset.sum_coe_sort _ F]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    ∑ p ∈ candidateLogPrimeBin (T + (j : ℝ) * h) h, F p) n]
  rw [← candidateLogPrimeBin_union hh n]
  symm
  apply Finset.sum_biUnion
  intro j _ k _ hjk
  exact candidateLogPrimeBin_disjoint hh hjk




theorem candidate_comparison_prime_covariance_eq {ι : Type*} (sf : Bool) (ω : Omega)
    (t : ι → ℝ) (T : ℝ) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    candidateWeightedGram Measure.count (fun i ↦ candidateComparisonPrime sf ω (t i) T h n)
      (fun _ ↦ 1) = fun i k ↦
      ∑ p ∈ (Finset.Ioc ⌊Real.exp T⌋₊ ⌊Real.exp (T + (n : ℝ) * h)⌋₊).filter Nat.Prime,
        (candidateComparisonProcess sf ω (t i - Real.log (p : ℝ)) / Real.sqrt p) *
        (candidateComparisonProcess sf ω (t k - Real.log (p : ℝ)) / Real.sqrt p) := by
  ext i k
  simp only [candidateWeightedGram, one_mul, integral_count, candidateComparisonPrime_eq]
  exact candidate_sum_primeWhiteIndex hh n (fun p : ℕ ↦
    (candidateComparisonProcess sf ω (t i - Real.log (p : ℝ)) / Real.sqrt p) *
    (candidateComparisonProcess sf ω (t k - Real.log (p : ℝ)) / Real.sqrt p))





end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperRankinTwoHeightCharacteristic.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section









noncomputable def harperRankinTwoHeightProjectedPrimeBlockSum
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t s v w : ℝ) (eta : Problem520.HarperPrimeCube y) : ℝ :=
  ∑ p ∈ S,
    harperRankinTwoHeightProjectedPrimeIncrement p.1 a t s v w (eta p)

noncomputable def harperRankinTwoHeightProjectedCubeCharacteristic
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s v w : ℝ) : ℂ :=
  ∫ eta, Complex.exp
      (((harperRankinTwoHeightProjectedPrimeBlockSum
        y S a t s v w eta : ℝ) : ℂ) * Complex.I)
    ∂harperRankinTwoHeightCubeLaw y a ha t s

theorem integral_harperRankinTwoHeightCube_eval_complex
    (y : ℕ) (a : ℝ) (ha : 0 ≤ a) (t s : ℝ)
    (p : Problem520.HarperPrimeIndex y) (g : Bool → ℂ) :
    (∫ eta, g (eta p) ∂harperRankinTwoHeightCubeLaw y a ha t s) =
      ∫ b, g b ∂harperRankinTwoHeightCoin p.1
        (Nat.prime_of_mem_primesBelow p.property) a ha t s := by
  have hmp := measurePreserving_harperRankinTwoHeightCube_eval
    y a ha t s p
  calc
    (∫ eta, g (eta p) ∂harperRankinTwoHeightCubeLaw y a ha t s) =
        ∫ b, g b ∂Measure.map
          (fun eta : Problem520.HarperPrimeCube y ↦ eta p)
          (harperRankinTwoHeightCubeLaw y a ha t s) := by
      symm
      exact integral_map hmp.measurable.aemeasurable
        (measurable_of_finite g).aestronglyMeasurable
    _ = _ := by rw [hmp.map_eq]

noncomputable def harperRankinTwoHeightProjectedBlockCharacteristic
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s v w : ℝ) : ℂ :=
  ∏ p ∈ S, harperRankinTwoHeightProjectedPrimeCharacteristic p.1
    (Nat.prime_of_mem_primesBelow p.property) a ha t s v w

theorem harperRankinTwoHeightProjectedCubeCharacteristic_eq_block
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s v w : ℝ) :
    harperRankinTwoHeightProjectedCubeCharacteristic
        y S a ha t s v w =
      harperRankinTwoHeightProjectedBlockCharacteristic
        y S a ha t s v w := by
  let coord : S → Problem520.HarperPrimeCube y → Bool :=
    fun p eta ↦ eta p.1
  let g : (p : S) → Bool → ℂ := fun p b ↦
    Complex.exp
      (((harperRankinTwoHeightProjectedPrimeIncrement
        p.1.1 a t s v w b : ℝ) : ℂ) * Complex.I)
  have hcoord : iIndepFun coord
      (harperRankinTwoHeightCubeLaw y a ha t s) := by
    exact iIndepFun.precomp Subtype.val_injective
      (iIndepFun_harperRankinTwoHeightCube_coordinates y a ha t s)
  have hfunctions : iIndepFun
      (fun p : S ↦ g p ∘ coord p)
      (harperRankinTwoHeightCubeLaw y a ha t s) :=
    hcoord.comp g (fun _ ↦ measurable_of_finite _)
  have hprod := hfunctions.integral_fun_prod_eq_prod_integral
    (fun p ↦ (measurable_of_finite (g p ∘ coord p)).aestronglyMeasurable)
  calc
    harperRankinTwoHeightProjectedCubeCharacteristic
        y S a ha t s v w =
        ∫ eta, ∏ p ∈ S, Complex.exp
          (((harperRankinTwoHeightProjectedPrimeIncrement
            p.1 a t s v w (eta p) : ℝ) : ℂ) * Complex.I)
          ∂harperRankinTwoHeightCubeLaw y a ha t s := by
      unfold harperRankinTwoHeightProjectedCubeCharacteristic
        harperRankinTwoHeightProjectedPrimeBlockSum
      apply integral_congr_ae
      exact ae_of_all _ fun eta ↦ by
        change
          Complex.exp
              (((∑ p ∈ S,
                harperRankinTwoHeightProjectedPrimeIncrement
                  p.1 a t s v w (eta p) : ℝ) : ℂ) * Complex.I) =
            ∏ p ∈ S, Complex.exp
              (((harperRankinTwoHeightProjectedPrimeIncrement
                p.1 a t s v w (eta p) : ℝ) : ℂ) * Complex.I)
        rw [← Complex.exp_sum]
        congr 1
        push_cast
        rw [Finset.sum_mul]
    _ = ∫ eta, ∏ p : S, Complex.exp
          (((harperRankinTwoHeightProjectedPrimeIncrement
            p.1.1 a t s v w (eta p.1) : ℝ) : ℂ) * Complex.I)
          ∂harperRankinTwoHeightCubeLaw y a ha t s := by
      congr 1
      funext eta
      exact (Finset.prod_coe_sort S (fun p ↦ Complex.exp
        (((harperRankinTwoHeightProjectedPrimeIncrement
          p.1 a t s v w (eta p) : ℝ) : ℂ) * Complex.I))).symm
    _ = ∏ p : S, ∫ eta, Complex.exp
          (((harperRankinTwoHeightProjectedPrimeIncrement
            p.1.1 a t s v w (eta p.1) : ℝ) : ℂ) * Complex.I)
          ∂harperRankinTwoHeightCubeLaw y a ha t s := by
      simpa only [g, coord, Function.comp_apply] using hprod
    _ = ∏ p : S,
        harperRankinTwoHeightProjectedPrimeCharacteristic p.1.1
          (Nat.prime_of_mem_primesBelow p.1.property)
          a ha t s v w := by
      apply Finset.prod_congr rfl
      intro p hpS
      exact integral_harperRankinTwoHeightCube_eval_complex
        y a ha t s p.1 (fun b ↦ Complex.exp
          (((harperRankinTwoHeightProjectedPrimeIncrement
            p.1.1 a t s v w b : ℝ) : ℂ) * Complex.I))
    _ = harperRankinTwoHeightProjectedBlockCharacteristic
        y S a ha t s v w := by
      unfold harperRankinTwoHeightProjectedBlockCharacteristic
      exact Finset.prod_coe_sort S (fun p ↦
        harperRankinTwoHeightProjectedPrimeCharacteristic p.1
          (Nat.prime_of_mem_primesBelow p.property) a ha t s v w)

noncomputable def harperRankinTwoHeightProjectedBlockVariance
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s v w : ℝ) : ℝ :=
  ∑ p ∈ S, harperRankinTwoHeightProjectedPrimeVariance p.1
    (Nat.prime_of_mem_primesBelow p.property) a ha t s v w

theorem harperRankinTwoHeightProjectedBlockVariance_nonneg
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s v w : ℝ) :
    0 ≤ harperRankinTwoHeightProjectedBlockVariance
      y S a ha t s v w := by
  unfold harperRankinTwoHeightProjectedBlockVariance
  exact Finset.sum_nonneg fun p hpS ↦
    harperRankinTwoHeightProjectedPrimeVariance_nonneg p.1
      (Nat.prime_of_mem_primesBelow p.property) a ha t s v w



theorem norm_harperRankinTwoHeightProjectedBlockCharacteristic_sub_gaussian_le
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s v w : ℝ)
    (hsmall : ∀ p ∈ S,
      2 * (|v| + |w|) * (Real.sqrt (p.1 : ℝ))⁻¹ ≤ 1)
    (hquad : ∀ p ∈ S,
      harperRankinTwoHeightProjectedPrimeVariance p.1
          (Nat.prime_of_mem_primesBelow p.property) a ha t s v w / 2 ≤
        1 / 2) :
    ‖harperRankinTwoHeightProjectedBlockCharacteristic
          y S a ha t s v w -
        Complex.exp
          (-((harperRankinTwoHeightProjectedBlockVariance
            y S a ha t s v w / 2 : ℝ) : ℂ))‖ ≤
      (∑ p ∈ S,
        (2 * (|v| + |w|) *
          (Real.sqrt (p.1 : ℝ))⁻¹) ^ 3) +
      ∑ p ∈ S,
        (harperRankinTwoHeightProjectedPrimeVariance p.1
          (Nat.prime_of_mem_primesBelow p.property) a ha t s v w / 2) ^ 2 := by
  let phi : Problem520.HarperPrimeIndex y → ℂ := fun p ↦
    harperRankinTwoHeightProjectedPrimeCharacteristic p.1
      (Nat.prime_of_mem_primesBelow p.property) a ha t s v w
  let q : Problem520.HarperPrimeIndex y → ℝ := fun p ↦
    harperRankinTwoHeightProjectedPrimeVariance p.1
      (Nat.prime_of_mem_primesBelow p.property) a ha t s v w / 2
  let linear : Problem520.HarperPrimeIndex y → ℂ := fun p ↦
    1 - (q p : ℂ)
  let gaussian : Problem520.HarperPrimeIndex y → ℂ := fun p ↦
    Complex.exp (-(q p : ℂ))
  have hphi : ∀ p ∈ S, ‖phi p‖ ≤ 1 := by
    intro p hpS
    exact norm_harperRankinTwoHeightProjectedPrimeCharacteristic_le_one
      p.1 (Nat.prime_of_mem_primesBelow p.property) a ha t s v w
  have hqNonneg : ∀ p, 0 ≤ q p := by
    intro p
    exact div_nonneg
      (harperRankinTwoHeightProjectedPrimeVariance_nonneg p.1
        (Nat.prime_of_mem_primesBelow p.property) a ha t s v w)
      (by norm_num)
  have hlinear : ∀ p ∈ S, ‖linear p‖ ≤ 1 := by
    intro p hpS
    have hqle : q p ≤ 1 := (hquad p hpS).trans (by norm_num)
    change ‖(1 : ℂ) - (q p : ℂ)‖ ≤ 1
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hqle)]
    linarith [hqNonneg p]
  have hgaussian : ∀ p ∈ S, ‖gaussian p‖ ≤ 1 := by
    intro p hpS
    change ‖Complex.exp (-(q p : ℂ))‖ ≤ 1
    rw [Complex.norm_exp]
    simp only [Complex.neg_re, Complex.ofReal_re]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hqNonneg p))
  have hfirst := Problem520.norm_prod_sub_prod_le_sum_norm_sub
    S phi linear hphi hlinear
  have hsecond := Problem520.norm_prod_sub_prod_le_sum_norm_sub
    S linear gaussian hlinear hgaussian
  have hfirstBound :
      ‖(∏ p ∈ S, phi p) - ∏ p ∈ S, linear p‖ ≤
        ∑ p ∈ S,
          (2 * (|v| + |w|) *
            (Real.sqrt (p.1 : ℝ))⁻¹) ^ 3 := by
    exact hfirst.trans (Finset.sum_le_sum fun p hpS ↦ by
      simpa only [phi, linear, q] using
        norm_harperRankinTwoHeightProjectedPrimeCharacteristic_sub_quadratic_le
          (Nat.prime_of_mem_primesBelow p.property) ha t s v w
          (hsmall p hpS))
  have hsecondBound :
      ‖(∏ p ∈ S, linear p) - ∏ p ∈ S, gaussian p‖ ≤
        ∑ p ∈ S, (q p) ^ 2 := by
    exact hsecond.trans (Finset.sum_le_sum fun p hpS ↦ by
      simpa only [linear, gaussian] using
        Problem520.norm_one_sub_sub_exp_neg_le_sq
          (hqNonneg p) ((hquad p hpS).trans (by norm_num)))
  have hprodGaussian :
      (∏ p ∈ S, gaussian p) =
        Complex.exp
          (-((harperRankinTwoHeightProjectedBlockVariance
            y S a ha t s v w / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    unfold harperRankinTwoHeightProjectedBlockVariance
    dsimp only [gaussian, q]
    push_cast
    rw [Finset.sum_neg_distrib, Finset.sum_div]
  change
    ‖(∏ p ∈ S, phi p) -
        Complex.exp
          (-((harperRankinTwoHeightProjectedBlockVariance
            y S a ha t s v w / 2 : ℝ) : ℂ))‖ ≤ _
  rw [← hprodGaussian]
  calc
    ‖(∏ p ∈ S, phi p) - ∏ p ∈ S, gaussian p‖ ≤
        ‖(∏ p ∈ S, phi p) - ∏ p ∈ S, linear p‖ +
          ‖(∏ p ∈ S, linear p) - ∏ p ∈ S, gaussian p‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (∑ p ∈ S,
          (2 * (|v| + |w|) *
            (Real.sqrt (p.1 : ℝ))⁻¹) ^ 3) +
        ∑ p ∈ S, (q p) ^ 2 :=
      (add_le_add) hfirstBound hsecondBound
    _ = _ := by rfl

theorem norm_harperRankinTwoHeightProjectedCubeCharacteristic_sub_gaussian_le
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s v w : ℝ)
    (hsmall : ∀ p ∈ S,
      2 * (|v| + |w|) * (Real.sqrt (p.1 : ℝ))⁻¹ ≤ 1)
    (hquad : ∀ p ∈ S,
      harperRankinTwoHeightProjectedPrimeVariance p.1
          (Nat.prime_of_mem_primesBelow p.property) a ha t s v w / 2 ≤
        1 / 2) :
    ‖harperRankinTwoHeightProjectedCubeCharacteristic
          y S a ha t s v w -
        Complex.exp
          (-((harperRankinTwoHeightProjectedBlockVariance
            y S a ha t s v w / 2 : ℝ) : ℂ))‖ ≤
      (∑ p ∈ S,
        (2 * (|v| + |w|) *
          (Real.sqrt (p.1 : ℝ))⁻¹) ^ 3) +
      ∑ p ∈ S,
        (harperRankinTwoHeightProjectedPrimeVariance p.1
          (Nat.prime_of_mem_primesBelow p.property) a ha t s v w / 2) ^ 2 := by
  rw [harperRankinTwoHeightProjectedCubeCharacteristic_eq_block]
  exact
    norm_harperRankinTwoHeightProjectedBlockCharacteristic_sub_gaussian_le
      y S a ha t s v w hsmall hquad



theorem norm_harperRankinTwoHeightScheduledProjectedCubeCharacteristic_sub_gaussian_le
    (y j : ℕ) (a : ℝ) (ha : 0 ≤ a) (t s v w : ℝ)
    (hfrequency :
      2 * (|v| + |w|) ≤
        Real.sqrt (Problem520.harperBlockEndpoint j : ℝ)) :
    ‖harperRankinTwoHeightProjectedCubeCharacteristic y
          (Problem520.harperScheduledPrimeBlock y j)
          a ha t s v w -
        Complex.exp
          (-((harperRankinTwoHeightProjectedBlockVariance y
            (Problem520.harperScheduledPrimeBlock y j)
            a ha t s v w / 2 : ℝ) : ℂ))‖ ≤
      (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ *
        (16 * (|v| + |w|) ^ 3 +
          2 * (|v| + |w|) ^ 4) := by
  let S := Problem520.harperScheduledPrimeBlock y j
  let R : ℝ := |v| + |w|
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hsmall : ∀ p ∈ S,
      2 * R * (Real.sqrt (p.1 : ℝ))⁻¹ ≤ 1 := by
    intro p hpS
    have hpPos : (0 : ℝ) < p.1 := by
      exact_mod_cast (Nat.prime_of_mem_primesBelow p.property).pos
    have hsqrtPos : 0 < Real.sqrt (p.1 : ℝ) := Real.sqrt_pos.2 hpPos
    have hpA : (Problem520.harperBlockEndpoint j : ℝ) ≤ p.1 := by
      exact_mod_cast
        ((Problem520.mem_harperScheduledPrimeBlock p).mp hpS).1.le
    have hsqrtOrder :
        Real.sqrt (Problem520.harperBlockEndpoint j : ℝ) ≤
          Real.sqrt (p.1 : ℝ) := Real.sqrt_le_sqrt hpA
    have hnum : 2 * R ≤ Real.sqrt (p.1 : ℝ) :=
      hfrequency.trans hsqrtOrder
    rw [mul_inv_le_iff₀ hsqrtPos]
    simpa only [one_mul] using hnum
  have hquad : ∀ p ∈ S,
      harperRankinTwoHeightProjectedPrimeVariance p.1
          (Nat.prime_of_mem_primesBelow p.property) a ha t s v w / 2 ≤
        1 / 2 := by
    intro p hpS
    let B : ℝ := 2 * R * (Real.sqrt (p.1 : ℝ))⁻¹
    have hB0 : 0 ≤ B := by dsimp only [B]; positivity
    have hB1 : B ≤ 1 := hsmall p hpS
    have hvar :=
      harperRankinTwoHeightProjectedPrimeVariance_le_envelope
        (Nat.prime_of_mem_primesBelow p.property) ha t s v w
    have hBsq : B ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - B)]
    have hvarB :
        harperRankinTwoHeightProjectedPrimeVariance p.1
            (Nat.prime_of_mem_primesBelow p.property) a ha t s v w ≤
          B ^ 2 := by
      simpa only [B, R] using hvar
    nlinarith
  have hbase :=
    norm_harperRankinTwoHeightProjectedCubeCharacteristic_sub_gaussian_le
      y S a ha t s v w
      (by simpa only [R] using hsmall) hquad
  have hcubicEq :
      (∑ p ∈ S,
        (2 * R * (Real.sqrt (p.1 : ℝ))⁻¹) ^ 3) =
        12 * R ^ 3 * Problem520.harperBlockCubicRemainder y S := by
    unfold Problem520.harperBlockCubicRemainder
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hpS
    ring
  have hquarticPoint : ∀ p ∈ S,
      (harperRankinTwoHeightProjectedPrimeVariance p.1
          (Nat.prime_of_mem_primesBelow p.property) a ha t s v w / 2) ^ 2 ≤
        R ^ 4 * (Real.sqrt (p.1 : ℝ))⁻¹ ^ 3 := by
    intro p hpS
    let z : ℝ := (Real.sqrt (p.1 : ℝ))⁻¹
    let q : ℝ := harperRankinTwoHeightProjectedPrimeVariance p.1
      (Nat.prime_of_mem_primesBelow p.property) a ha t s v w / 2
    have hpPrime := Nat.prime_of_mem_primesBelow p.property
    have hp16 : 16 ≤ p.1 :=
      Problem520.sixteen_le_prime_of_mem_harperScheduledPrimeBlock hpS
    have hpPos : (0 : ℝ) < p.1 := by exact_mod_cast hpPrime.pos
    have hsqrtPos : 0 < Real.sqrt (p.1 : ℝ) := Real.sqrt_pos.2 hpPos
    have hz0 : 0 ≤ z := by dsimp only [z]; positivity
    have hsqrtFour : (4 : ℝ) ≤ Real.sqrt (p.1 : ℝ) := by
      have h16 : (16 : ℝ) ≤ p.1 := by exact_mod_cast hp16
      have h := Real.sqrt_le_sqrt h16
      norm_num at h ⊢
      exact h
    have hzQuarter : z ≤ (1 / 4 : ℝ) := by
      dsimp only [z]
      simpa only [one_div] using
        (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
          hsqrtFour)
    have hq0 : 0 ≤ q := by
      dsimp only [q]
      exact div_nonneg
        (harperRankinTwoHeightProjectedPrimeVariance_nonneg p.1 hpPrime
          a ha t s v w) (by norm_num)
    have hvar :=
      harperRankinTwoHeightProjectedPrimeVariance_le_envelope
        hpPrime ha t s v w
    have hqle : q ≤ 2 * R ^ 2 * z ^ 2 := by
      dsimp only [q, z, R] at hvar ⊢
      nlinarith
    have hqSq := pow_le_pow_left₀ hq0 hqle 2
    calc
      q ^ 2 ≤ (2 * R ^ 2 * z ^ 2) ^ 2 := hqSq
      _ = R ^ 4 * z ^ 3 * (4 * z) := by ring
      _ ≤ R ^ 4 * z ^ 3 * 1 := by
        gcongr
        nlinarith
      _ = R ^ 4 * z ^ 3 := by ring
  have hquartic :
      (∑ p ∈ S,
        (harperRankinTwoHeightProjectedPrimeVariance p.1
          (Nat.prime_of_mem_primesBelow p.property) a ha t s v w / 2) ^ 2) ≤
        (3 / 2 : ℝ) * R ^ 4 *
          Problem520.harperBlockCubicRemainder y S := by
    calc
      (∑ p ∈ S,
          (harperRankinTwoHeightProjectedPrimeVariance p.1
            (Nat.prime_of_mem_primesBelow p.property)
              a ha t s v w / 2) ^ 2) ≤
          ∑ p ∈ S,
            R ^ 4 * (Real.sqrt (p.1 : ℝ))⁻¹ ^ 3 :=
        Finset.sum_le_sum hquarticPoint
      _ = (3 / 2 : ℝ) * R ^ 4 *
          Problem520.harperBlockCubicRemainder y S := by
        unfold Problem520.harperBlockCubicRemainder
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hpS
        ring
  have hremainder := Problem520.harperBlockCubicRemainder_scheduled_le y j
  change
    ‖harperRankinTwoHeightProjectedCubeCharacteristic
          y S a ha t s v w -
        Complex.exp
          (-((harperRankinTwoHeightProjectedBlockVariance
            y S a ha t s v w / 2 : ℝ) : ℂ))‖ ≤ _
  calc
    _ ≤ (∑ p ∈ S,
          (2 * R * (Real.sqrt (p.1 : ℝ))⁻¹) ^ 3) +
        ∑ p ∈ S,
          (harperRankinTwoHeightProjectedPrimeVariance p.1
            (Nat.prime_of_mem_primesBelow p.property)
              a ha t s v w / 2) ^ 2 := by
      simpa only [R] using hbase
    _ ≤ 12 * R ^ 3 * Problem520.harperBlockCubicRemainder y S +
        (3 / 2 : ℝ) * R ^ 4 *
          Problem520.harperBlockCubicRemainder y S := by
      rw [hcubicEq]
      gcongr
    _ ≤ 12 * R ^ 3 *
          ((4 / 3 : ℝ) *
            (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹) +
        (3 / 2 : ℝ) * R ^ 4 *
          ((4 / 3 : ℝ) *
            (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹) := by
      gcongr
    _ = (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ *
        (16 * R ^ 3 + 2 * R ^ 4) := by ring
    _ = _ := by rfl


end


end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateStationaryThreshold.lean.
section

open Filter
open scoped Topology

namespace Erdos.Problem1144




theorem candidate_eventually_stationary_white_threshold_le_loglog_power
    {C κ β K : ℝ} (hC : 0 < C) (hκ : 0 < κ) (hβ : 0 < β) (hK : 0 ≤ K) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ T : ℝ in atTop,
      (((Real.sqrt (β * Real.exp (2 * (candidateScheduleW κ T / T) *
        candidateScheduleD κ T)) * K + 1) /
          Real.sqrt (1 / (candidateScheduleW κ T *
            (C * Real.log (2 * Real.log T ^ 2 + 4) ^ 7) ^ 2)) + 1) /
              Real.exp (-(β - 1))) ≤ A * Real.log (1 + Real.log T) ^ 8 := by
  let B := Real.sqrt (β * Real.exp 2)
  let R := C * (κ + 1) * 4 ^ 7
  let A := ((B * K + 1) * R + 1) / Real.exp (-(β - 1))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hR : 0 < R := by dsimp only [R]; positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  have hL : Tendsto (fun T : ℝ => Real.log (1 + Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left atTop 1 Real.tendsto_log_atTop)
  refine ⟨A, hA, ?_⟩
  filter_upwards [(candidateScheduleW_tendsto hκ).eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 3, hL.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with T hW1 hq3 hL1 hT
  let W := candidateScheduleW κ T
  let q := Real.log T
  let L := Real.log (1 + Real.log T)
  let H := Real.log (2 * Real.log T ^ 2 + 4)
  have hW : 0 < W := zero_lt_one.trans_le hW1
  have hq : 0 < q := by dsimp only [q]; linarith
  have hLn : 0 ≤ L := zero_le_one.trans hL1
  have hHn : 0 ≤ H := Real.log_nonneg (by nlinarith [sq_nonneg q])
  have hlog : Real.log q ≤ L := Real.log_le_log hq (by dsimp only [L, q]; linarith)
  have hWL : W ≤ κ * L := mul_le_mul_of_nonneg_left hlog hκ.le
  have hsW : Real.sqrt W ≤ (κ + 1) * L := by
    have hh : Real.sqrt W ≤ W + 1 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity, by nlinarith [sq_nonneg W]⟩
    nlinarith
  have hH : H ≤ 4 * L := by
    have hq2 : 6 ≤ q ^ 2 := by dsimp only [q]; nlinarith
    have hpoly : 2 * q ^ 2 + 4 ≤ q ^ 4 := by
      nlinarith [mul_nonneg (sq_nonneg q) (show 0 ≤ q ^ 2 - 6 by linarith)]
    have hh := Real.log_le_log (by positivity : 0 < 2 * q ^ 2 + 4) hpoly
    rw [Real.log_pow] at hh
    change H ≤ 4 * L
    norm_num only [Nat.cast_ofNat] at hh
    linarith
  have hsched : 2 * (W / T) * candidateScheduleD κ T = 2 / W := by
    dsimp only [candidateScheduleD]
    change 2 * (W / T) * (T / W ^ 2) = 2 / W
    field_simp
  have he : Real.exp (2 * (W / T) * candidateScheduleD κ T) ≤ Real.exp 2 := by
    rw [hsched]
    apply Real.exp_le_exp.mpr
    exact (div_le_iff₀ hW).mpr (by linarith)
  have hsLam : Real.sqrt (β * Real.exp (2 * (W / T) * candidateScheduleD κ T)) ≤ B :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he hβ.le)
  have hsC : 1 / Real.sqrt (1 / (W * (C * H ^ 7) ^ 2)) =
      Real.sqrt W * (C * H ^ 7) := by
    simp only [one_div, Real.sqrt_inv, inv_inv]
    rw [Real.sqrt_mul hW.le, Real.sqrt_sq (by positivity : 0 ≤ C * H ^ 7)]
  have hscale : 1 / Real.sqrt (1 / (W * (C * H ^ 7) ^ 2)) ≤ R * L ^ 8 := by
    rw [hsC]
    calc
      _ ≤ ((κ + 1) * L) * (C * (4 * L) ^ 7) := by gcongr
      _ = R * L ^ 8 := by dsimp only [R]; ring
  have hroot : 0 ≤ 1 / Real.sqrt (1 / (W * (C * H ^ 7) ^ 2)) := by positivity
  have hnum : 0 ≤ B * K + 1 := by positivity
  have hp : 1 ≤ L ^ 8 := one_le_pow₀ hL1
  change (((Real.sqrt (β * Real.exp (2 * (W / T) * candidateScheduleD κ T)) * K + 1) /
    Real.sqrt (1 / (W * (C * H ^ 7) ^ 2)) + 1) / Real.exp (-(β - 1))) ≤ A * L ^ 8
  have hn := mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right hsLam hK) le_rfl)
    hscale hroot hnum
  rw [mul_one_div] at hn
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have hcancel : (A * L ^ 8) * Real.exp (-(β - 1)) =
      ((B * K + 1) * R + 1) * L ^ 8 := by dsimp only [A]; field_simp
  rw [hcancel]
  nlinarith

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateScheduleWhiteTime.lean.
section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos.Problem1144
noncomputable section


def candidateScheduleWhiteTime (κ T : ℝ) : ℝ := T / candidateScheduleW κ T

private theorem eventually_weight_time {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ T : ℝ in atTop, 0 < T ∧ 1 ≤ candidateScheduleW κ T :=
  (eventually_gt_atTop 0).and ((candidateScheduleW_tendsto hκ).eventually_ge_atTop 1)


theorem candidateScheduleWhiteTime_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (candidateScheduleWhiteTime κ) atTop atTop := by
  apply tendsto_atTop_mono' _ ?_ (candidateScheduleD_tendsto hκ)
  filter_upwards [eventually_weight_time hκ] with T h
  unfold candidateScheduleD candidateScheduleWhiteTime
  exact div_le_div_of_nonneg_left h.1.le (by linarith) (by nlinarith [sq_nonneg (candidateScheduleW κ T - 1)])



theorem candidateScheduleWhiteTime_eventually_bounds {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ T : ℝ in atTop, 0 < candidateScheduleWhiteTime κ T ∧
      candidateScheduleWhiteTime κ T ≤ T := by
  filter_upwards [eventually_weight_time hκ] with T h
  exact ⟨div_pos h.1 (by linarith), div_le_self h.1.le h.2⟩


theorem candidateScheduleD_div_whiteTime {κ T : ℝ}
    (hT : T ≠ 0) (hW : candidateScheduleW κ T ≠ 0) :
    candidateScheduleD κ T / candidateScheduleWhiteTime κ T =
      1 / candidateScheduleW κ T := by
  unfold candidateScheduleD candidateScheduleWhiteTime
  field_simp



theorem candidateScheduleL_div_whiteTime_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun T => candidateScheduleL κ T / candidateScheduleWhiteTime κ T)
      atTop (𝓝 0) := by
  have hl := tendsto_inv_atTop_zero.comp (candidateScheduleW_tendsto hκ)
  apply squeeze_zero' _ _ hl
  · filter_upwards [candidateScheduleWhiteTime_eventually_bounds hκ] with T h
    exact div_nonneg (by unfold candidateScheduleL; positivity) h.1.le
  · filter_upwards [eventually_weight_time hκ] with T h
    have hW : 0 < candidateScheduleW κ T := by linarith [h.2]
    have hD : 0 ≤ candidateScheduleD κ T := div_nonneg h.1.le (sq_nonneg _)
    have hf := Nat.floor_le (show 0 ≤ candidateScheduleD κ T / (2 * Real.pi) by positivity)
    have hL : candidateScheduleL κ T ≤ candidateScheduleD κ T :=
      (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hf
    have hh := div_le_div_of_nonneg_right hL (div_pos h.1 hW).le
    change candidateScheduleL κ T / candidateScheduleWhiteTime κ T ≤
      candidateScheduleD κ T / candidateScheduleWhiteTime κ T at hh
    rw [candidateScheduleD_div_whiteTime h.1.ne' hW.ne'] at hh
    simpa only [one_div, Function.comp_def] using hh



theorem candidateScheduleM_div_whiteTime_tendsto {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun T => (candidateScheduleM κ T : ℝ) / candidateScheduleWhiteTime κ T)
      atTop (𝓝 0) := by
  have hh := (candidateScheduleL_div_whiteTime_tendsto hκ).div_const (2 * Real.pi)
  simp only [zero_div] at hh
  convert hh using 1
  funext T
  unfold candidateScheduleL
  field_simp



theorem candidateScheduleM_eventually_le_whiteTime {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ T : ℝ in atTop, (candidateScheduleM κ T : ℝ) ≤ candidateScheduleWhiteTime κ T := by
  filter_upwards [candidateScheduleWhiteTime_eventually_bounds hκ,
    (candidateScheduleM_div_whiteTime_tendsto hκ).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with T h hsmall
  exact le_of_lt ((div_lt_iff₀ h.1).mp hsmall |>.trans_eq (one_mul _))



theorem candidateSchedule_retained_card_ge_whiteTime_rpow
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∀ᶠ T : ℝ in atTop,
      ∀ (A : Omega → Fin (candidateScheduleM κ T) → ℝ) (b : ℝ) (ω : Omega),
      2 * candidateScheduleWhiteTime κ T ^ ((9 : ℝ) / 10) ≤
        (candidateRetainedIndices A b ρ ω).card := by
  have hs := ((candidateScheduleM_div_rpow_tendsto (a := (9 : ℝ) / 10) hκ
    (by norm_num)).const_mul_atTop hρ).eventually_ge_atTop 2
  filter_upwards [hs, candidateScheduleWhiteTime_eventually_bounds hκ] with T hsize hV
  intro A b ω
  have hT : 0 < T := hV.1.trans_le hV.2
  have hh : 2 * T ^ ((9 : ℝ) / 10) ≤ ρ * (candidateScheduleM κ T : ℝ) := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hT _)).mp
    simpa only [mul_div_assoc] using hsize
  have hret := candidateRetainedIndices_card_lower A b ρ hρ1 ω
  simp only [Fintype.card_fin] at hret
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hV.1.le hV.2 (by norm_num : (0 : ℝ) ≤ 9 / 10))
    (by norm_num : (0 : ℝ) ≤ 2)).trans (hh.trans hret)



theorem candidateSchedule_translated_grid_mem_whiteTime_window
    {κ α β : ℝ} (hκ : 0 < κ) (hαβ : α < β) :
    ∀ᶠ T : ℝ in atTop, ∀ i : Fin (candidateScheduleM κ T),
      α * candidateScheduleWhiteTime κ T + (i : ℝ) * (2 * Real.pi) ∈
        Icc (α * candidateScheduleWhiteTime κ T) (β * candidateScheduleWhiteTime κ T) := by
  filter_upwards [candidateScheduleWhiteTime_eventually_bounds hκ,
    (candidateScheduleL_div_whiteTime_tendsto hκ).eventually
      (gt_mem_nhds (sub_pos.mpr hαβ))] with T hV hsmall
  intro i
  have hwidth := (div_lt_iff₀ hV.1).mp hsmall
  have hi : (i : ℝ) ≤ candidateScheduleM κ T := by exact_mod_cast i.isLt.le
  have hgap : (i : ℝ) * (2 * Real.pi) ≤ candidateScheduleL κ T :=
    mul_le_mul_of_nonneg_right hi (by positivity)
  have hgap0 : 0 ≤ (i : ℝ) * (2 * Real.pi) := by positivity
  constructor <;> linarith

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceResonanceLabels.lean.
section

open Finset Set MeasureTheory
open scoped BigOperators Classical

namespace Erdos.Problem1144
noncomputable section



def candidateCovarianceResonanceLabels (n : ℕ) (M e : ℝ) : Finset ℤ :=
  Finset.Icc ⌈-((n : ℝ) * M + e)⌉ ⌊(n : ℝ) * M + e⌋



theorem candidate_mem_resonanceLabels_iff (n : ℕ) (M e : ℝ) (m : ℤ) :
    m ∈ candidateCovarianceResonanceLabels n M e ↔
      |(m : ℝ)| ≤ (n : ℝ) * M + e := by
  simp only [candidateCovarianceResonanceLabels, Finset.mem_Icc,
    Int.ceil_le, Int.le_floor, abs_le]



theorem candidate_card_resonanceLabels (n : ℕ) (M e : ℝ)
    (hM : 0 ≤ M) (he : 0 ≤ e) :
    (candidateCovarianceResonanceLabels n M e).card =
      2 * ⌊(n : ℝ) * M + e⌋.toNat + 1 := by
  have hR : 0 ≤ (n : ℝ) * M + e := by positivity
  have hf : 0 ≤ ⌊(n : ℝ) * M + e⌋ := Int.floor_nonneg.mpr hR
  rw [candidateCovarianceResonanceLabels, Int.ceil_neg, Int.card_Icc]
  omega



theorem candidate_card_resonanceLabels_le (n : ℕ) (M e : ℝ)
    (hM : 0 ≤ M) (he : 0 ≤ e) :
    ((candidateCovarianceResonanceLabels n M e).card : ℝ) ≤
      2 * ((n : ℝ) * M + e) + 1 := by
  have hf : 0 ≤ ⌊(n : ℝ) * M + e⌋ := Int.floor_nonneg.mpr (by positivity)
  have hcast : (⌊(n : ℝ) * M + e⌋.toNat : ℝ) = (⌊(n : ℝ) * M + e⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hf
  rw [candidate_card_resonanceLabels n M e hM he]
  push_cast
  rw [hcast]
  linarith [Int.floor_le ((n : ℝ) * M + e)]



end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceResonanceLayers.lean.
section

open Finset Set MeasureTheory
open scoped BigOperators Classical

namespace Erdos.Problem1144
noncomputable section

private theorem le_one_add_threshold_count (N : ℕ) (z : ℝ) (hz : z ≤ N) :
    z ≤ 1 + ∑ j ∈ Finset.range N, if ((j + 1 : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0 := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero] at hz
    simpa using (show z ≤ 1 by linarith)
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases hsmall : z ≤ (N : ℝ)
    · have hb := ih hsmall
      split_ifs <;> linarith
    · have hNz : (N : ℝ) < z := lt_of_not_ge hsmall
      have hsum : (∑ j ∈ Finset.range N,
          if ((j + 1 : ℕ) : ℝ) ≤ z then (1 : ℝ) else 0) = N := by
        have hterm (j : ℕ) (hj : j ∈ Finset.range N) : ((j + 1 : ℕ) : ℝ) ≤ z := by
          have hjN : j + 1 ≤ N := by exact Nat.succ_le_iff.mpr (Finset.mem_range.mp hj)
          exact (by exact_mod_cast hjN : ((j + 1 : ℕ) : ℝ) ≤ N).trans hNz.le
        simp only [Finset.sum_congr rfl (fun j hj => if_pos (hterm j hj)),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [hsum]
      push_cast at hz ⊢
      split_ifs <;> linarith

theorem candidateIntegerDistance_le_half (x : ℝ) :
    candidateIntegerDistance x ≤ 1 / 2 := abs_sub_round x



theorem candidate_rowFourierSum_norm_le_resonance_layers (N : ℕ) (x : ℝ) :
    ‖candidateRowFourierSum N (-(2 * Real.pi)) x‖ ≤
      1 + ∑ j ∈ Finset.range N,
        if candidateIntegerDistance x ≤ 1 / (2 * ((j + 1 : ℕ) : ℝ)) then (1 : ℝ) else 0 := by
  let z := ‖candidateRowFourierSum N (-(2 * Real.pi)) x‖
  have hz : z ≤ N := candidate_rowFourierSum_norm_le_card N _ x
  have hcount := le_one_add_threshold_count N z hz
  apply hcount.trans
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j hj
  by_cases hzj : ((j + 1 : ℕ) : ℝ) ≤ z
  · have hcell : candidateIntegerDistance x ≤ 1 / (2 * ((j + 1 : ℕ) : ℝ)) := by
      by_cases hd : candidateIntegerDistance x = 0
      · rw [hd]
        positivity
      · have hd0 : 0 < candidateIntegerDistance x :=
          lt_of_le_of_ne (candidateIntegerDistance_nonneg x) (Ne.symm hd)
        have hrecip := (candidate_rowFourierSum_norm_le_neg_integerDistance N x hd0).trans
          (min_le_right _ _)
        have hmul := (le_div_iff₀ (by positivity : 0 < 2 * candidateIntegerDistance x)).mp
          (hzj.trans hrecip)
        apply (le_div_iff₀ (by positivity : 0 < 2 * ((j + 1 : ℕ) : ℝ))).mpr
        nlinarith
    simp only [hzj, hcell, if_true]
    exact le_rfl
  · simp only [hzj, if_false]
    split_ifs <;> norm_num

theorem candidate_integrable_mul_rowFourierSum_norm
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N : ℕ)
    (X : Ω → ℝ) (hX : Measurable X) (f : Ω → ℝ) (hf : Integrable f μ) :
    Integrable (fun ω => f ω * ‖candidateRowFourierSum N (-(2 * Real.pi)) (X ω)‖) μ := by
  have hm : Measurable (fun ω => ‖candidateRowFourierSum N (-(2 * Real.pi)) (X ω)‖) := by
    unfold candidateRowFourierSum candidateCovariancePhase
    fun_prop
  apply hf.mul_bdd (c := (N : ℝ)) hm.aestronglyMeasurable
  filter_upwards [] with ω
  simpa only [Real.norm_eq_abs, abs_norm] using
    candidate_rowFourierSum_norm_le_card N (-(2 * Real.pi)) (X ω)



theorem candidate_integral_rowFourierSum_le_resonance_layers
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N : ℕ)
    (X : Ω → ℝ) (hX : Measurable X) (f : Ω → ℝ) (hf : Integrable f μ)
    (hf0 : ∀ ω, 0 ≤ f ω) :
    (∫ ω, f ω * ‖candidateRowFourierSum N (-(2 * Real.pi)) (X ω)‖ ∂μ) ≤
      (∫ ω, f ω ∂μ) + ∑ j ∈ Finset.range N,
        ∫ ω in {ω | candidateIntegerDistance (X ω) ≤ 1 / (2 * ((j + 1 : ℕ) : ℝ))},
          f ω ∂μ := by
  let S : ℕ → Set Ω := fun j =>
    {ω | candidateIntegerDistance (X ω) ≤ 1 / (2 * ((j + 1 : ℕ) : ℝ))}
  have hS (j : ℕ) : MeasurableSet (S j) := measurableSet_le
    (candidateIntegerDistance_lipschitz.continuous.measurable.comp hX) measurable_const
  have hI (j : ℕ) : Integrable ((S j).indicator f) μ := hf.indicator (hS j)
  have hp (ω : Ω) :
      f ω * ‖candidateRowFourierSum N (-(2 * Real.pi)) (X ω)‖ ≤
        f ω + ∑ j ∈ Finset.range N, (S j).indicator f ω := by
    have h := mul_le_mul_of_nonneg_left
      (candidate_rowFourierSum_norm_le_resonance_layers N (X ω)) (hf0 ω)
    apply h.trans_eq
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hω : ω ∈ S j
    · rw [Set.indicator_of_mem hω]
      have hmem : candidateIntegerDistance (X ω) ≤ 1 / (2 * ((j + 1 : ℕ) : ℝ)) := hω
      rw [if_pos hmem, mul_one]
    · rw [Set.indicator_of_notMem hω]
      have hmem : ¬candidateIntegerDistance (X ω) ≤ 1 / (2 * ((j + 1 : ℕ) : ℝ)) := hω
      rw [if_neg hmem, mul_zero]
  calc
    _ ≤ ∫ ω, f ω + ∑ j ∈ Finset.range N, (S j).indicator f ω ∂μ :=
      integral_mono (candidate_integrable_mul_rowFourierSum_norm μ N X hX f hf)
        (hf.add (integrable_finsetSum _ (fun j _ => hI j))) hp
    _ = _ := by
      rw [integral_add hf (integrable_finsetSum _ (fun j _ => hI j)),
        integral_finsetSum _ (fun j _ => hI j)]
      congr 1
      exact Finset.sum_congr rfl fun j hj => integral_indicator (hS j)



end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovariancePerronAngular.lean.
section

open MeasureTheory Set FourierTransform
open scoped Topology

namespace Erdos.Problem1144

private theorem scaled_band_mem (H ξ : ℝ) :
    ξ ∈ Icc (-(H / (2 * Real.pi))) (H / (2 * Real.pi)) ↔
      2 * Real.pi * ξ ∈ Icc (-H) H := by
  simp only [mem_Icc, ← neg_div, div_le_iff₀ (by positivity : 0 < 2 * Real.pi),
    le_div_iff₀ (by positivity : 0 < 2 * Real.pi), mul_comm ξ]



theorem candidate_bandInverse_eq_fourierInv (A : ℝ → ℂ) (H u : ℝ) :
    candidateCovarianceBandInverse A H u =
      (𝓕⁻ (fun ξ => (Icc (-H) H).indicator A (2 * Real.pi * ξ))) u := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq]
  simp only [mul_neg, neg_neg, Circle.smul_def, smul_eq_mul]
  let g : ℝ → ℂ := fun τ =>
    (Icc (-H) H).indicator (fun τ => A τ * candidateCovariancePhase (u * τ)) τ
  have he (ξ : ℝ) :
      (Real.fourierChar (ξ * u) : ℂ) * (Icc (-H) H).indicator A (2 * Real.pi * ξ) =
        g (2 * Real.pi * ξ) := by
    by_cases hξ : 2 * Real.pi * ξ ∈ Icc (-H) H
    · simp only [g, indicator_of_mem hξ, Real.fourierChar_apply, candidateCovariancePhase]
      have hp : 2 * Real.pi * (ξ * u) = u * (2 * Real.pi * ξ) := by ring
      rw [hp]
      ring
    · simp [g, hξ]
  simp_rw [he]
  rw [Measure.integral_comp_mul_left,
    abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  simp only [g, integral_indicator measurableSet_Icc]
  change (2 * Real.pi : ℂ)⁻¹ * _ = ((2 * Real.pi)⁻¹ : ℝ) • _
  rw [Complex.real_smul]
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]


theorem candidate_angular_tail_integral (F : ℝ → ℝ) (H : ℝ) :
    (∫ ξ in (Icc (-(H / (2 * Real.pi))) (H / (2 * Real.pi)))ᶜ,
      F (2 * Real.pi * ξ)) =
      (2 * Real.pi)⁻¹ * ∫ τ in (Icc (-H) H)ᶜ, F τ := by
  rw [← integral_indicator measurableSet_Icc.compl,
    ← integral_indicator measurableSet_Icc.compl]
  have he (ξ : ℝ) :
      (Icc (-(H / (2 * Real.pi))) (H / (2 * Real.pi)))ᶜ.indicator
        (fun ξ => F (2 * Real.pi * ξ)) ξ =
      (Icc (-H) H)ᶜ.indicator F (2 * Real.pi * ξ) := by
    by_cases hξ : ξ ∈ Icc (-(H / (2 * Real.pi))) (H / (2 * Real.pi))
    · simp [hξ, (scaled_band_mem H ξ).mp hξ]
    · simp [hξ, (scaled_band_mem H ξ).not.mp hξ]
  simp_rw [he]
  rw [Measure.integral_comp_mul_left,
    abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), smul_eq_mul]



theorem candidate_finiteEuler_angular_cutoff_error_eq (Y : ℕ) (ω : Omega) (H : ℝ) :
    (∫ x, ‖candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H x -
      candidateEulerLogProcess Y ω x‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ τ in (Icc (-H) H)ᶜ,
        ‖candidateEulerAngularApprox Y 0 ω τ‖ ^ 2 := by
  have he : (fun x => candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H x) =
      𝓕⁻ ((Icc (-(H / (2 * Real.pi))) (H / (2 * Real.pi))).indicator
        (fun ξ => candidateEulerAngularApprox Y 0 ω (2 * Real.pi * ξ))) := by
    funext x
    rw [candidate_bandInverse_eq_fourierInv]
    have hg : (fun ξ => (Icc (-H) H).indicator
        (candidateEulerAngularApprox Y 0 ω) (2 * Real.pi * ξ)) =
        (Icc (-(H / (2 * Real.pi))) (H / (2 * Real.pi))).indicator
          (fun ξ => candidateEulerAngularApprox Y 0 ω (2 * Real.pi * ξ)) := by
      funext ξ
      by_cases hξ : ξ ∈ Icc (-(H / (2 * Real.pi))) (H / (2 * Real.pi))
      · simp [hξ, (scaled_band_mem H ξ).mp hξ]
      · simp [hξ, (scaled_band_mem H ξ).not.mp hξ]
    rw [hg]
  simp_rw [congrFun he]
  rw [candidate_finiteEuler_hard_cutoff_error_eq]
  exact candidate_angular_tail_integral (fun τ => ‖candidateEulerAngularApprox Y 0 ω τ‖ ^ 2) H



theorem candidate_memLp_two_finiteEuler_bandInverse (Y : ℕ) (ω : Omega) (H : ℝ) :
    MemLp (candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H) 2 := by
  let f := candidateEulerLogProcess Y ω
  let S := Icc (-(H / (2 * Real.pi))) (H / (2 * Real.pi))
  have hf := candidate_integrable_eulerLogProcess Y ω
  have hf₂ := candidate_memLp_two_eulerLogProcess Y ω
  have hc : Continuous (𝓕 f) := by
    change Continuous (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ) f)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hf
  have hgi : Integrable (S.indicator (𝓕 f)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hc.integrableOn_Icc
  have hg₂ : MemLp (S.indicator (𝓕 f)) 2 :=
    (candidate_literal_fourier_memLp_two hf hf₂).indicator measurableSet_Icc.nullMeasurableSet
  have he : candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H =
      (𝓕⁻ (S.indicator (𝓕 f)) : ℝ → ℂ) := by
    funext x
    rw [candidate_bandInverse_eq_fourierInv]
    have hg : (fun ξ => (Icc (-H) H).indicator
        (candidateEulerAngularApprox Y 0 ω) (2 * Real.pi * ξ)) = S.indicator (𝓕 f) := by
      funext ξ
      have hF := candidate_eulerLogProcess_fourier_eq Y ω (2 * Real.pi * ξ)
      have hF' : (𝓕 f) ξ = candidateEulerAngularApprox Y 0 ω (2 * Real.pi * ξ) := by
        simpa only [mul_div_cancel_left₀ ξ (by positivity : 2 * Real.pi ≠ 0)] using hF
      by_cases hξ : ξ ∈ S
      · have hξ' := (scaled_band_mem H ξ).mp hξ
        simp [hξ, hξ', hF']
      · have hξ' := (scaled_band_mem H ξ).not.mp hξ
        simp [hξ, hξ']
    rw [hg]
  rw [he]
  exact (memLp_congr_ae (candidate_literal_fourierInv_eq_L2_ae hgi hg₂)).mpr
    (Lp.memLp (𝓕⁻ hg₂.toLp))


theorem candidate_integrable_finiteEuler_cutoff_error_sq (Y : ℕ) (ω : Omega) (H : ℝ) :
    Integrable (fun x =>
      ‖candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H x -
        candidateEulerLogProcess Y ω x‖ ^ 2) := by
  change Integrable (fun x =>
    ‖(candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H -
      candidateEulerLogProcess Y ω) x‖ ^ 2)
  exact ((candidate_memLp_two_finiteEuler_bandInverse Y ω H).sub
    (candidate_memLp_two_eulerLogProcess Y ω)).integrable_norm_pow (by decide : 2 ≠ 0)


theorem candidate_measurable_finiteEuler_bandInverse (Y : ℕ) (H : ℝ) :
    Measurable (fun z : Omega × ℝ =>
      candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 z.1) H z.2) := by
  have hA : Measurable (fun z : (Omega × ℝ) × ℝ =>
      candidateEulerAngularApprox Y 0 z.1.1 z.2) := by
    simp_rw [candidateEulerAngularApprox_eq_sum]
    apply Finset.measurable_sum
    intro n hn
    have hg : Measurable (fun z : (Omega × ℝ) × ℝ => gSquarefree z.1.1 n) :=
      (measurable_gSquarefree n).comp measurable_fst.fst
    unfold candidateEulerDirichletCoefficient
    fun_prop
  have hp : Measurable (fun z : (Omega × ℝ) × ℝ =>
      candidateCovariancePhase (z.1.2 * z.2)) := by
    unfold candidateCovariancePhase
    fun_prop
  have hi := StronglyMeasurable.integral_prod_right
    (f := fun (z : Omega × ℝ) τ =>
      candidateEulerAngularApprox Y 0 z.1 τ * candidateCovariancePhase (z.2 * τ))
    (ν := volume.restrict (Icc (-H) H)) (hA.mul hp).stronglyMeasurable
  change Measurable (fun z : Omega × ℝ => (2 * Real.pi : ℂ)⁻¹ *
    ∫ τ in Icc (-H) H,
      candidateEulerAngularApprox Y 0 z.1 τ * candidateCovariancePhase (z.2 * τ))
  exact hi.measurable.const_mul _

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceKernelMass.lean.
section

open MeasureTheory Set
open scoped Interval

namespace Erdos.Problem1144
noncomputable section


def candidateCovarianceLocalKernelMass (T B d : ℝ) : ℝ :=
  ∫ h in Icc (-d) d, ‖candidateCovarianceWhiteKernel T B h‖



theorem candidate_whiteKernel_norm_le_reciprocal
    {T B : ℝ} (hT : 0 < T) (hTB : T ≤ B) (h : ℝ) :
    ‖candidateCovarianceWhiteKernel T B h‖ ≤
      (Real.log (B / T) + 2) / (1 + T * |h|) := by
  have h₁ := candidate_whiteKernel_norm_le_log hT hTB h
  have h₂ : ‖candidateCovarianceWhiteKernel T B h‖ * (T * |h|) ≤ 2 := by
    by_cases hh : h = 0
    · simp [hh]
    · exact (le_div_iff₀ (mul_pos hT (abs_pos.mpr hh))).mp
        (candidate_whiteKernel_norm_le_inverse_gap hT hTB hh)
  apply (le_div_iff₀ (by positivity : 0 < 1 + T * |h|)).mpr
  nlinarith

private theorem reciprocal_integral {T d : ℝ} (hT : 0 < T) (hd : 0 ≤ d) :
    (∫ h in Icc (-d) d, (1 + T * |h|)⁻¹) = 2 * Real.log (1 + T * d) / T := by
  let f := fun h : ℝ => (1 + T * |h|)⁻¹
  have hc : Continuous f := by
    have hden : Continuous (fun h : ℝ => 1 + T * |h|) :=
      continuous_const.add (continuous_const.mul continuous_abs)
    exact hden.inv₀ (fun h => by positivity)
  have hp : (∫ h in (0 : ℝ)..d, (1 + T * h)⁻¹) = Real.log (1 + T * d) / T := by
    have hder (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) d) :
        HasDerivAt (fun t => Real.log (1 + T * t) / T) ((1 + T * x)⁻¹) x := by
      have hx0 : 0 ≤ x := (uIcc_of_le hd ▸ hx).1
      have hxpos : 0 < 1 + T * x := by positivity
      convert (((hasDerivAt_const x (1 : ℝ)).add
        ((hasDerivAt_id x).const_mul T)).log hxpos.ne').div_const T using 1 <;>
        dsimp <;> field_simp <;> ring
    have hi : IntervalIntegrable (fun x : ℝ => (1 + T * x)⁻¹) volume 0 d := by
      apply ContinuousOn.intervalIntegrable
      have hden : ContinuousOn (fun x : ℝ => 1 + T * x) (uIcc 0 d) :=
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      exact hden.inv₀ (fun x hx => by
        have hx0 : 0 ≤ x := (uIcc_of_le hd ▸ hx).1
        change 1 + T * x ≠ 0
        positivity)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi
    simpa using he
  have hp' : (∫ h in (0 : ℝ)..d, f h) = Real.log (1 + T * d) / T := by
    rw [← hp]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx0 : 0 ≤ x := (uIcc_of_le hd ▸ hx).1
    simp only [f, abs_of_nonneg hx0]
  have hn : (∫ h in (-d)..(0 : ℝ), f h) = ∫ h in (0 : ℝ)..d, f h := by
    have he := intervalIntegral.integral_comp_neg (f := f) (a := (0 : ℝ)) (b := d)
    simpa only [f, abs_neg, neg_zero] using he.symm
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -d ≤ d)]
  change (∫ h in (-d)..d, f h) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-d) 0) (hc.intervalIntegrable 0 d), hn, hp']
  ring

theorem candidate_integrable_local_whiteKernel_norm {T B : ℝ}
    (hT : 0 < T) (hTB : T ≤ B) (d : ℝ) :
    IntegrableOn (fun h => ‖candidateCovarianceWhiteKernel T B h‖) (Icc (-d) d) := by
  apply (integrable_const (Real.log (B / T))).mono'
    (candidate_measurable_whiteKernel T B).norm.aestronglyMeasurable
  exact ae_of_all _ fun h => by
    rw [Real.norm_eq_abs, abs_norm]
    exact candidate_whiteKernel_norm_le_log hT hTB h

theorem candidateCovarianceLocalKernelMass_nonneg (T B d : ℝ) :
    0 ≤ candidateCovarianceLocalKernelMass T B d := integral_nonneg fun _ => norm_nonneg _



theorem candidate_local_whiteKernel_mass_le {T B d : ℝ}
    (hT : 0 < T) (hTB : T ≤ B) (hd : 0 ≤ d) :
    candidateCovarianceLocalKernelMass T B d ≤
      2 * (Real.log (B / T) + 2) * Real.log (1 + T * d) / T := by
  have hi : IntegrableOn (fun h : ℝ => (Real.log (B / T) + 2) / (1 + T * |h|))
      (Icc (-d) d) := by
    apply ContinuousOn.integrableOn_Icc
    exact continuous_const.continuousOn.div
      (continuous_const.add (continuous_const.mul continuous_abs)).continuousOn
      (fun x hx => by
        change 1 + T * |x| ≠ 0
        positivity)
  calc
    _ ≤ ∫ h in Icc (-d) d, (Real.log (B / T) + 2) / (1 + T * |h|) :=
      integral_mono (candidate_integrable_local_whiteKernel_norm hT hTB d) hi
        (candidate_whiteKernel_norm_le_reciprocal hT hTB)
    _ = _ := by
      simp_rw [div_eq_mul_inv]
      rw [integral_const_mul, reciprocal_integral hT hd]
      ring



theorem candidate_integral_local_whiteKernel_row_le {T B : ℝ}
    (hT : 0 < T) (hTB : T ≤ B) (d t : ℝ) (S : Set ℝ) :
    (∫ v in S, (Icc (-d) d).indicator
      (fun h => ‖candidateCovarianceWhiteKernel T B h‖) (t - v)) ≤
      candidateCovarianceLocalKernelMass T B d := by
  have hi : Integrable ((Icc (-d) d).indicator
      (fun h => ‖candidateCovarianceWhiteKernel T B h‖)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (candidate_integrable_local_whiteKernel_norm hT hTB d)
  calc
    _ ≤ ∫ v, (Icc (-d) d).indicator
        (fun h => ‖candidateCovarianceWhiteKernel T B h‖) (t - v) :=
      setIntegral_le_integral (hi.comp_sub_left t)
        (ae_of_all _ fun _ => indicator_nonneg (fun h _ => norm_nonneg _) _)
    _ = _ := by
      rw [integral_sub_left_eq_self, integral_indicator measurableSet_Icc]
      rfl

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateStationaryTailVariance.lean.
section

open MeasureTheory Set

namespace Erdos.Problem1144


noncomputable def candidateCompleteStationaryTailVariance (ω : Omega) (c T W : ℝ) : ℝ :=
  (1 / T) * ∫ t in Ioi (c * T), Real.exp (-2 * W * t / T) *
    harperCandidateLogProcess ω t ^ 2


noncomputable def candidateStationarySquareErrorVariance (ω : Omega) (c T W : ℝ) : ℝ :=
  (2 / T) * ∫ t in Ioi (c * T), Real.exp (-2 * W * t / T) *
    candidateLogSquareError ω t ^ 2



theorem candidateStationarySquareErrorVariance_nonneg
    (ω : Omega) (c W : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ candidateStationarySquareErrorVariance ω c T W := by
  unfold candidateStationarySquareErrorVariance
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

private theorem candidate_squareError_tail_product_integrable
    (c : ℝ) {T W : ℝ} (hT : 0 < T) (hW : 0 < W) :
    Integrable (fun z : ℝ × Omega => Real.exp (-2 * W * z.1 / T) *
      candidateLogSquareError z.2 z.1 ^ 2) ((volume.restrict (Ioi (c * T))).prod mu) := by
  have hm : Measurable fun z : ℝ × Omega => Real.exp (-2 * W * z.1 / T) *
      candidateLogSquareError z.2 z.1 ^ 2 :=
    (by fun_prop : Measurable fun z : ℝ × Omega => Real.exp (-2 * W * z.1 / T)).mul
      ((measurable_candidateLogSquareError.comp measurable_swap).pow_const 2)
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun t => (candidate_integrable_logSquareError_sq t).const_mul (Real.exp (-2 * W * t / T))
  · have he : IntegrableOn (fun t => Real.exp (-2 * W * t / T)) (Ioi (c * T)) := by
      simpa only [div_mul_eq_mul_div] using
        integrableOn_exp_mul_Ioi (a := -2 * W / T) (div_neg_of_neg_of_pos (by nlinarith) hT) (c * T)
    apply he.mono' hm.norm.aestronglyMeasurable.integral_prod_right'
    filter_upwards [] with t
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
      integral_const_mul]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (candidate_integral_logSquareError_sq_le_one t)



theorem candidate_integral_stationarySquareErrorVariance_le
    (c : ℝ) {T W : ℝ} (hT : 0 < T) (hW : 0 < W) :
    Integrable (fun ω => candidateStationarySquareErrorVariance ω c T W) mu ∧
      (∫ ω, candidateStationarySquareErrorVariance ω c T W ∂mu) ≤
        Real.exp (-2 * c * W) / W := by
  have hp := candidate_squareError_tail_product_integrable c hT hW
  refine ⟨hp.integral_prod_right.const_mul _, ?_⟩
  unfold candidateStationarySquareErrorVariance
  rw [integral_const_mul, ← integral_integral_swap hp]
  have he : IntegrableOn (fun t => Real.exp (-2 * W * t / T)) (Ioi (c * T)) := by
    simpa only [div_mul_eq_mul_div] using
      integrableOn_exp_mul_Ioi (a := -2 * W / T) (div_neg_of_neg_of_pos (by nlinarith) hT) (c * T)
  have hle := integral_mono_ae hp.integral_prod_left he
    (by filter_upwards [] with t
        rw [integral_const_mul]
        exact mul_le_of_le_one_right (Real.exp_pos _).le
          (candidate_integral_logSquareError_sq_le_one t))
  apply (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 / T)).trans_eq
  have hexp : (fun t : ℝ => Real.exp (-2 * W * t / T)) =
      (fun t => Real.exp ((-2 * W / T) * t)) := by funext t; congr 1; ring
  rw [hexp, integral_exp_mul_Ioi (div_neg_of_neg_of_pos (by nlinarith) hT)]
  have hphase : (-2 * W / T) * (c * T) = -2 * c * W := by field_simp
  rw [hphase]
  field_simp


theorem candidateCylinderLaw_integral_stationarySquareErrorVariance_le
    (s : Finset ℕ) (η : s → Bool) (c : ℝ) {T W : ℝ}
    (hT : 0 < T) (hW : 0 < W) :
    Integrable (fun ω => candidateStationarySquareErrorVariance ω c T W)
      (candidateCylinderLaw s η) ∧
    (∫ ω, candidateStationarySquareErrorVariance ω c T W ∂candidateCylinderLaw s η) ≤
      Real.exp (-2 * c * W) / (W * mu.real (candidateCylinder s η)) := by
  have hi := candidate_integral_stationarySquareErrorVariance_le c hT hW
  have h := candidateCylinderLaw_integral_nonneg_le s η hi.1
    (fun ω => candidateStationarySquareErrorVariance_nonneg ω c W hT.le)
  refine ⟨h.1, h.2.trans ?_⟩
  simpa only [div_div] using div_le_div_of_nonneg_right hi.2
    (measureReal_nonneg (μ := mu) (s := candidateCylinder s η))



theorem candidateCylinderLaw_ae_stationaryTailVariance_le_of_weighted_bound
    (s : Finset ℕ) (η : s → Bool) {c T W K : ℝ}
    (hc : 0 ≤ c) (hT : 1 ≤ T) (hj : 1 ≤ Real.log T)
    (hW : 1 ≤ W) (hK : 0 ≤ K) :
    ∀ᵐ ω ∂candidateCylinderLaw s η, CandidateWeightedLogBound ω K →
      candidateCompleteStationaryTailVariance ω c T W ≤
        2 * K ^ 2 * candidateStationaryTailConstant c * Real.log T ^ 2 *
          Real.exp (-2 * c * W) / W + candidateStationarySquareErrorVariance ω c T W := by
  have hTpos : 0 < T := by linarith
  have hWpos : 0 < W := by linarith
  have herr : ∀ᵐ ω ∂candidateCylinderLaw s η, IntegrableOn
      (fun t => Real.exp (-2 * W * t / T) * candidateLogSquareError ω t ^ 2)
      (Ioi (c * T)) := ProbabilityTheory.cond_absolutelyContinuous.ae_le
        (candidate_squareError_tail_product_integrable c hTpos hWpos).prod_left_ae
  have hpaths := candidateCylinderLaw_ae_damped_L1_L2 s η (div_pos hWpos hTpos)
  filter_upwards [herr, hpaths] with ω he hpath
  intro hR
  have ha : IntegrableOn (fun t => Real.exp (-2 * W * t / T) *
      harperCandidateLogProcess ω t ^ 2) (Ioi (c * T)) := by
    have h := (memLp_two_iff_integrable_sq hpath.1.2.aestronglyMeasurable).mp hpath.1.2
    convert h.integrableOn using 1
    funext t
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have hl := candidate_stationary_log_square_tail_bound hc hT hj hW
  have hu := (hl.1.const_mul (2 * K ^ 2)).add (he.const_mul 2)
  have hbound := integral_mono_ae ha hu
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 ≤ t := (mul_nonneg hc hTpos.le).trans ht.le
        have h := mul_le_mul_of_nonneg_left
          (candidateLogProcess_sq_le_of_weighted_bound hK hR ht0)
          (Real.exp_pos (-2 * W * t / T)).le
        convert h using 1 <;> dsimp only [Pi.add_apply] <;> ring)
  simp only [Pi.add_apply] at hbound
  rw [integral_add (hl.1.const_mul (2 * K ^ 2)) (he.const_mul 2),
    integral_const_mul, integral_const_mul] at hbound
  have hscaled := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 1 / T)
  have hlog := mul_le_mul_of_nonneg_left hl.2 (by positivity : 0 ≤ 2 * K ^ 2)
  unfold candidateCompleteStationaryTailVariance candidateStationarySquareErrorVariance
  linear_combination hscaled + hlog

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateSpectralDyadicCover.lean.
section

open MeasureTheory Set Filter
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section


def candidateSpectralDyadicRadius (j : ℕ) : ℝ := (1 / 8) * (1 / 2 : ℝ) ^ j

theorem candidateSpectralDyadicRadius_pos (j : ℕ) :
    0 < candidateSpectralDyadicRadius j := by unfold candidateSpectralDyadicRadius; positivity

theorem candidateSpectralDyadicRadius_succ (j : ℕ) :
    candidateSpectralDyadicRadius (j + 1) = candidateSpectralDyadicRadius j / 2 := by
  unfold candidateSpectralDyadicRadius
  rw [pow_succ]
  ring

theorem candidateSpectralDyadicRadius_antitone : Antitone candidateSpectralDyadicRadius := by
  apply antitone_nat_of_succ_le
  intro j
  rw [candidateSpectralDyadicRadius_succ]
  linarith [candidateSpectralDyadicRadius_pos j]

theorem candidateSpectralDyadicRadius_le (j : ℕ) :
    candidateSpectralDyadicRadius j ≤ 1 / 8 := by
  simpa [candidateSpectralDyadicRadius] using
    candidateSpectralDyadicRadius_antitone (Nat.zero_le j)

theorem candidate_exists_spectral_dyadic_radius {σ : ℝ}
    (hσ : σ ∈ Ioc (0 : ℝ) (1 / 8)) :
    ∃ n : ℕ, candidateSpectralDyadicRadius n / 2 < σ ∧
      σ ≤ candidateSpectralDyadicRadius n := by
  obtain ⟨n, hnlo, hnhi⟩ := exists_nat_pow_near_of_lt_one
    (by linarith [hσ.1] : 0 < 8 * σ) (by linarith [hσ.2] : 8 * σ ≤ 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, ?_, ?_⟩ <;> unfold candidateSpectralDyadicRadius
  · rw [pow_succ] at hnlo
    linarith
  · linarith



theorem candidate_summable_spectral_dyadic_radius :
    Summable fun j => candidateSpectralDyadicRadius j ^ (1 / 16 : ℝ) := by
  have h : Summable fun j : ℕ => ((1 / 2 : ℝ) ^ (1 / 16 : ℝ)) ^ j :=
    summable_geometric_of_lt_one (by positivity)
      (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
  convert h.mul_left ((1 / 8 : ℝ) ^ (1 / 16 : ℝ)) using 1
  ext j
  rw [candidateSpectralDyadicRadius,
    Real.mul_rpow (by norm_num) (pow_nonneg (by norm_num) _),
    Real.rpow_pow_comm (by norm_num)]

private theorem integral_cover_le {f : ℝ → ℝ} (hi : Integrable f)
    (hf : ∀ t, 0 ≤ f t) {A B C : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hcover : A ⊆ B ∪ C) :
    (∫ t in A, f t) ≤ (∫ t in B, f t) + ∫ t in C, f t := by
  rw [← integral_indicator hA, ← integral_indicator hB, ← integral_indicator hC,
    ← integral_add (hi.indicator hB) (hi.indicator hC)]
  apply integral_mono (hi.indicator hA) ((hi.indicator hB).add (hi.indicator hC))
  intro t
  change A.indicator f t ≤ B.indicator f t + C.indicator f t
  have hb : 0 ≤ B.indicator f t := Set.indicator_nonneg (fun x _ => hf x) t
  have hc : 0 ≤ C.indicator f t := Set.indicator_nonneg (fun x _ => hf x) t
  by_cases ht : t ∈ A
  · rw [Set.indicator_of_mem ht]
    rcases hcover ht with htB | htC
    · rw [Set.indicator_of_mem htB]
      linarith
    · rw [Set.indicator_of_mem htC]
      linarith
  · rw [Set.indicator_of_notMem ht]
    linarith

private theorem integral_symmetric_split {f : ℝ → ℝ} (hi : Integrable f)
    (hf : ∀ t, 0 ≤ f t) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ t in Icc (-b) b, f t) ≤
      (∫ t in Icc (-a) a, f t) +
        ((∫ t in Icc a b, f t) + ∫ t in Icc (-b) (-a), f t) := by
  have h1 := integral_cover_le hi hf measurableSet_Icc measurableSet_Icc measurableSet_Icc
    (A := Icc (-b) b) (B := Icc (-b) (-a)) (C := Icc (-a) b) (by
      intro t ht
      by_cases ht' : t ≤ -a
      · exact Or.inl ⟨ht.1, ht'⟩
      · exact Or.inr ⟨le_of_lt (lt_of_not_ge ht'), ht.2⟩)
  have h2 := integral_cover_le hi hf measurableSet_Icc measurableSet_Icc measurableSet_Icc
    (A := Icc (-a) b) (B := Icc (-a) a) (C := Icc a b) (by
      intro t ht
      by_cases ht' : t ≤ a
      · exact Or.inl ⟨ht.1, ht'⟩
      · exact Or.inr ⟨le_of_lt (lt_of_not_ge ht'), ht.2⟩)
  linarith



theorem candidate_finiteSpectralEnergy_le_dyadic_cover (y n : ℕ) {σ : ℝ}
    (hσ : σ ∈ Ioc (0 : ℝ) (1 / 2)) (ω : Problem520.Omega) :
    candidateFiniteSpectralEnergy y σ ω ≤
      candidateFiniteSpectralRegionEnergy y σ {t | (1 / 8 : ℝ) ≤ |t|} ω +
      candidateFiniteSpectralRegionEnergy y σ
        (Icc (-candidateSpectralDyadicRadius n) (candidateSpectralDyadicRadius n)) ω +
      ∑ j ∈ Finset.range n,
        (candidateFiniteSpectralRegionEnergy y σ
          (Icc (candidateSpectralDyadicRadius (j + 1)) (candidateSpectralDyadicRadius j)) ω +
         candidateFiniteSpectralRegionEnergy y σ
          (Icc (-candidateSpectralDyadicRadius j) (-candidateSpectralDyadicRadius (j + 1))) ω) := by
  let f : ℝ → ℝ := fun t => candidateCompleteZetaWeight σ t *
    harperRankinEulerDensity y (2 * σ) ω t
  have hi : Integrable f := candidate_integrable_weight_mul_euler y (2 * σ) ω
    (candidate_integrable_complete_zeta_weight hσ)
  have hf (t : ℝ) : 0 ≤ f t := mul_nonneg (candidateCompleteZetaWeight_nonneg σ t)
    (harperRankinEulerDensity_nonneg y (2 * σ) ω t)
  have hd : ∀ k : ℕ, (∫ t in Icc (-(1 / 8 : ℝ)) (1 / 8), f t) ≤
      (∫ t in Icc (-candidateSpectralDyadicRadius k) (candidateSpectralDyadicRadius k), f t) +
      ∑ j ∈ Finset.range k,
        ((∫ t in Icc (candidateSpectralDyadicRadius (j + 1)) (candidateSpectralDyadicRadius j), f t) +
         ∫ t in Icc (-candidateSpectralDyadicRadius j) (-candidateSpectralDyadicRadius (j + 1)), f t) := by
    intro k
    induction k with
    | zero => simp [candidateSpectralDyadicRadius]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hs := integral_symmetric_split hi hf (candidateSpectralDyadicRadius_pos (k + 1)).le
        (candidateSpectralDyadicRadius_antitone (Nat.le_succ k))
      linarith
  have hh := integral_cover_le hi hf MeasurableSet.univ
    (measurableSet_le measurable_const (by fun_prop)) measurableSet_Icc
    (A := univ) (B := {t | (1 / 8 : ℝ) ≤ |t|}) (C := Icc (-(1 / 8 : ℝ)) (1 / 8)) (by
      intro t _
      by_cases ht : (1 / 8 : ℝ) ≤ |t|
      · exact Or.inl ht
      · exact Or.inr (abs_le.mp (le_of_lt (lt_of_not_ge ht))))
  rw [setIntegral_univ] at hh
  have h := mul_le_mul_of_nonneg_left (hh.trans (add_le_add le_rfl (hd n))) hσ.1.le
  simpa only [candidateFiniteSpectralEnergy, candidateFiniteSpectralRegionEnergy,
    mul_add, Finset.mul_sum, f, add_assoc] using h

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidatePrimeWhiteComparisonRates.lean.
section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace Erdos.Problem1144

theorem candidate_eventually_scaled_comparisonPrimeEnergy_lt (sf : Bool)
    (D q : ℝ) {ν ε : ℝ} (hD : 0 ≤ D) (hν : 0 < ν) (hνPNT : ν < 1 / 10)
    (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, ∀ n : ℕ,
      t - T ≤ D * T → (n : ℝ) * Real.exp (-(T ^ ν)) ≤ D * T →
      T ^ q * (∫ ω, candidateComparisonPrimeEnergy sf ω t T (Real.exp (-(T ^ ν))) n ∂mu) < ε := by
  cases sf
  · exact candidate_eventually_scaled_primeStepEnergy_lt D q hD hν hνPNT hε
  · exact candidate_eventually_scaled_squarefreePrimeStepEnergy_lt D q hD hν hνPNT hε

theorem candidate_eventually_scaled_comparisonWhiteError_lt (sf : Bool)
    (D q : ℝ) {ν ε : ℝ} (hD : 0 ≤ D) (hν : 0 < ν) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, ∀ n : ℕ,
      t - T ≤ D * T → (n : ℝ) * Real.exp (-(T ^ ν)) ≤ D * T →
      t ≤ T + (n : ℝ) * Real.exp (-(T ^ ν)) →
      T ^ q * (∫ ω, candidateComparisonWhiteError sf ω t T (Real.exp (-(T ^ ν))) n ∂mu) < ε := by
  cases sf
  · filter_upwards [eventually_gt_atTop (0 : ℝ),
      candidate_eventually_scaled_whiteStepSquare_lt D q hD hν hε] with T hT h
    intro t n ht hn hc
    change T ^ q * (∫ ω, (∫ x, (candidateCompleteWhiteStepKernel ω t T
      (Real.exp (-(T ^ ν))) n x - candidateCompleteWhiteKernel ω t T x) ^ 2) ∂mu) < ε
    simp_rw [sub_sq_comm, candidate_completeWhiteKernel_step_error_eq _ hT (Real.exp_pos _).le hc]
    exact h t n ht hn
  · filter_upwards [eventually_gt_atTop (0 : ℝ),
      candidate_eventually_scaled_squarefreeWhiteStepSquare_lt D q hD hν hε] with T hT h
    intro t n ht hn hc
    change T ^ q * (∫ ω, (∫ x, (candidateSquarefreeWhiteStepKernel ω t T
      (Real.exp (-(T ^ ν))) n x - candidateSquarefreeWhiteKernel ω t T x) ^ 2) ∂mu) < ε
    simp_rw [sub_sq_comm, candidate_squarefreeWhiteKernel_step_error_eq _ hT (Real.exp_pos _).le hc]
    exact h t n ht hn

theorem candidate_eventually_scaled_comparisonMassError_lt (sf : Bool)
    (D q : ℝ) {ν ε : ℝ} (hD : 0 ≤ D) (hν : ν < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, ∀ n : ℕ,
      t - T ≤ D * T → (n : ℝ) * Real.exp (-(T ^ ν)) ≤ D * T →
      T ^ q * (∫ ω, candidateComparisonMassError sf ω t T (Real.exp (-(T ^ ν))) n ∂mu) < ε := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    candidate_eventually_scaled_prime_normalization_sum_lt D q hD hν hε] with T hT he
  intro t n ht hn
  let h := Real.exp (-(T ^ ν))
  have hh : 0 ≤ h := (Real.exp_pos _).le
  have hL : 0 ≤ D * T + 1 := by positivity
  have hb : (∫ ω, candidateComparisonMassError sf ω t T h n ∂mu) ≤
      ∑ j ∈ Finset.range n, (Real.sqrt (candidateComparisonBinMass T h j) - Real.sqrt h) ^ 2 *
        ((2 + D * T) / T) := by
    unfold candidateComparisonMassError
    rw [integral_finsetSum _ (fun j _ ↦
      (candidate_integrable_comparisonEndpoint_sq sf t T h j).const_mul _)]
    simp_rw [integral_const_mul]
    apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    convert candidate_integral_comparisonEndpoint_sq_le sf hT hh hL
      (show t - T ≤ D * T + 1 by linarith) j using 1 <;> ring
  apply (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hT.le q)).trans_lt
  exact he n hn



theorem candidate_eventually_scaled_comparison_error_lt (sf : Bool)
    (D q : ℝ) {ν ε : ℝ} (hD : 0 ≤ D) (hν : 0 < ν) (hνPNT : ν < 1 / 10)
    (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, ∀ n : ℕ,
      t - T ≤ D * T → (n : ℝ) * Real.exp (-(T ^ ν)) ≤ D * T →
      t ≤ T + (n : ℝ) * Real.exp (-(T ^ ν)) →
      T ^ q * (∫ ω, (candidateComparisonPrimeEnergy sf ω t T (Real.exp (-(T ^ ν))) n +
        candidateComparisonMassError sf ω t T (Real.exp (-(T ^ ν))) n +
        candidateComparisonWhiteError sf ω t T (Real.exp (-(T ^ ν))) n) ∂mu) < ε := by
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    candidate_eventually_scaled_comparisonPrimeEnergy_lt sf D q hD hν hνPNT hε3,
    candidate_eventually_scaled_comparisonMassError_lt sf D q hD hνPNT hε3,
    candidate_eventually_scaled_comparisonWhiteError_lt sf D q hD hν hε3] with T hT hP hM hW
  intro t n ht hn hc
  have hiP := candidate_integrable_comparisonPrimeEnergy sf t T (Real.exp (-(T ^ ν))) n
  have hiM := candidate_integrable_comparisonMassError sf t T (Real.exp (-(T ^ ν))) n
  have hiW := candidate_integrable_comparisonWhiteError sf hT (Real.exp_pos _).le hc
  have h1 := hP t n ht hn
  have h2 := hM t n ht hn
  have h3 := hW t n ht hn hc
  have hiPM : Integrable (fun ω ↦ candidateComparisonPrimeEnergy sf ω t T (Real.exp (-(T ^ ν))) n +
      candidateComparisonMassError sf ω t T (Real.exp (-(T ^ ν))) n) mu := hiP.add hiM
  rw [integral_add hiPM hiW, integral_add hiP hiM]
  nlinarith





theorem candidate_eventually_prime_white_selected_crossing_le
    (sf : Bool) (s : Finset ℕ) (η : s → Bool) (D q : ℝ) {ν ε ρ : ℝ}
    (hD : 0 ≤ D) (hν : 0 < ν) (hνPNT : ν < 1 / 10) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∀ᶠ T : ℝ in atTop, ∀ n m : ℕ, ∀ t : Fin m → ℝ,
      (m : ℝ) ≤ T ^ q →
      (n : ℝ) * Real.exp (-(T ^ ν)) ≤ D * T →
      (∀ i, t i - T ≤ D * T) →
      (∀ i, t i ≤ T + (n : ℝ) * Real.exp (-(T ^ ν))) →
      ∀ (J : Omega → Finset (Fin m)), (∀ i, MeasurableSet {ω | i ∈ J ω}) → ∀ K : ℝ,
      (∫ ω, candidateComparisonWhiteCrossing sf t T J (K + 3 * ε) ω
        ∂candidateCylinderLaw s η) ≤
      (∫ ω, candidateComparisonPrimeCrossing sf t T (Real.exp (-(T ^ ν))) n J K ω
        ∂candidateCylinderLaw s η) + ρ := by
  have hp : 0 < mu.real (candidateCylinder s η) :=
    ENNReal.toReal_pos (mu_candidateCylinder_ne_zero s η) (measure_ne_top _ _)
  let B := ρ * (mu.real (candidateCylinder s η) * ε ^ 2)
  have hB : 0 < B := by dsimp only [B]; positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    candidate_eventually_scaled_comparison_error_lt sf D q hD hν hνPNT hB] with T hT he
  intro n m t hm hn ht hc J hJ K
  let h := Real.exp (-(T ^ ν))
  have hh : 0 ≤ h := (Real.exp_pos _).le
  have hr : 0 < T ^ q := Real.rpow_pos_of_pos hT q
  have hbound : (∫ ω, candidateComparisonTotalError sf t T h n ω ∂mu) ≤ B := by
    unfold candidateComparisonTotalError
    have hi (i : Fin m) : Integrable (fun ω ↦
        candidateComparisonPrimeEnergy sf ω (t i) T h n +
        candidateComparisonMassError sf ω (t i) T h n +
        candidateComparisonWhiteError sf ω (t i) T h n) mu :=
      ((candidate_integrable_comparisonPrimeEnergy sf (t i) T h n).add
        (candidate_integrable_comparisonMassError sf (t i) T h n)).add
          (candidate_integrable_comparisonWhiteError sf hT hh (hc i))
    rw [integral_finsetSum _ (fun i _ ↦ hi i)]
    calc
      _ ≤ ∑ _i : Fin m, B / T ^ q := by
        apply Finset.sum_le_sum
        intro i _
        exact (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using (he (t i) n (ht i) hn (hc i)).le)
      _ = (m : ℝ) * (B / T ^ q) := by simp
      _ ≤ T ^ q * (B / T ^ q) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = B := mul_div_cancel₀ _ hr.ne'
  have hb := candidate_prime_white_selected_crossing_le sf s η t hT hh hc J hJ K hε
  apply hb.trans
  apply add_le_add le_rfl
  apply (div_le_iff₀ (mul_pos hp (sq_pos_of_pos hε))).mpr
  exact hbound



theorem candidate_eventually_prime_white_ceil_selected_crossing_le
    (sf : Bool) (s : Finset ℕ) (η : s → Bool) (β q : ℝ) {ν ε ρ : ℝ}
    (hβ : 1 ≤ β) (hν : 0 < ν) (hνPNT : ν < 1 / 10) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∀ᶠ T : ℝ in atTop, ∀ m : ℕ, ∀ t : Fin m → ℝ,
      (m : ℝ) ≤ T ^ q → (∀ i, t i ≤ β * T) →
      ∀ (J : Omega → Finset (Fin m)), (∀ i, MeasurableSet {ω | i ∈ J ω}) → ∀ K : ℝ,
      (∫ ω, candidateComparisonWhiteCrossing sf t T J (K + 3 * ε) ω
        ∂candidateCylinderLaw s η) ≤
      (∫ ω, candidateComparisonPrimeCrossing sf t T (Real.exp (-(T ^ ν)))
        ⌈((β - 1) * T) / Real.exp (-(T ^ ν))⌉₊ J K ω ∂candidateCylinderLaw s η) + ρ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    candidate_eventually_prime_white_selected_crossing_le sf s η β q
      (by linarith) hν hνPNT hε hρ] with T hT he
  intro m t hm ht J hJ K
  have hδ : 0 < Real.exp (-(T ^ ν)) := Real.exp_pos _
  have hδ1 : Real.exp (-(T ^ ν)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (by linarith) _))
  have hc := candidate_macroscopic_ceil_bin_coverage hβ hT hδ hδ1
  exact he _ m t hm hc.2 (fun i ↦ by linarith [ht i])
    (fun i ↦ (ht i).trans hc.1) J hJ K


end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperRankinTwoHeightVectorLaw.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section





noncomputable def harperRankinTwoHeightPrimeBlockVector
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t s : ℝ) (eta : Problem520.HarperPrimeCube y) : ℝ × ℝ :=
  (∑ p ∈ S, harperRankinTwoHeightPrimeFluctuation p.1 a t s t (eta p),
    ∑ p ∈ S, harperRankinTwoHeightPrimeFluctuation p.1 a t s s (eta p))

theorem harperTwoHeightProjection_rankinBlockVector
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t s v w : ℝ) (eta : Problem520.HarperPrimeCube y) :
    harperTwoHeightProjection v w
        (harperRankinTwoHeightPrimeBlockVector y S a t s eta) =
      harperRankinTwoHeightProjectedPrimeBlockSum y S a t s v w eta := by
  simp only [harperTwoHeightProjection_apply,
    harperRankinTwoHeightPrimeBlockVector,
    harperRankinTwoHeightProjectedPrimeBlockSum,
    harperRankinTwoHeightProjectedPrimeIncrement]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

noncomputable def harperRankinTwoHeightPrimeBlockVectorLaw
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s : ℝ) : Measure (ℝ × ℝ) :=
  Measure.map (harperRankinTwoHeightPrimeBlockVector y S a t s)
    (harperRankinTwoHeightCubeLaw y a ha t s)

instance harperRankinTwoHeightPrimeBlockVectorLaw_isProbabilityMeasure
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s : ℝ) :
    IsProbabilityMeasure
      (harperRankinTwoHeightPrimeBlockVectorLaw y S a ha t s) := by
  unfold harperRankinTwoHeightPrimeBlockVectorLaw
  exact Measure.isProbabilityMeasure_map
    (measurable_of_finite _).aemeasurable

theorem charFunDual_harperRankinTwoHeightPrimeBlockVectorLaw
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s v w : ℝ) :
    charFunDual (harperRankinTwoHeightPrimeBlockVectorLaw
        y S a ha t s) (harperTwoHeightProjection v w) =
      harperRankinTwoHeightProjectedCubeCharacteristic
        y S a ha t s v w := by
  rw [charFunDual_apply]
  unfold harperRankinTwoHeightPrimeBlockVectorLaw
  rw [integral_map (measurable_of_finite _).aemeasurable (by fun_prop)]
  unfold harperRankinTwoHeightProjectedCubeCharacteristic
  apply integral_congr_ae
  exact ae_of_all _ fun eta ↦ by
    change
      Complex.exp
          (((harperTwoHeightProjection v w
            (harperRankinTwoHeightPrimeBlockVector y S a t s eta) : ℝ) :
              ℂ) * Complex.I) =
        Complex.exp
          (((harperRankinTwoHeightProjectedPrimeBlockSum
            y S a t s v w eta : ℝ) : ℂ) * Complex.I)
    rw [harperTwoHeightProjection_rankinBlockVector]

theorem norm_charFunDual_harperRankinTwoHeightScheduledVectorLaw_sub_gaussian_le
    (y j : ℕ) (a : ℝ) (ha : 0 ≤ a) (t s v w : ℝ)
    (hfrequency :
      2 * (|v| + |w|) ≤
        Real.sqrt (Problem520.harperBlockEndpoint j : ℝ)) :
    ‖charFunDual
          (harperRankinTwoHeightPrimeBlockVectorLaw y
            (Problem520.harperScheduledPrimeBlock y j)
            a ha t s)
          (harperTwoHeightProjection v w) -
        Complex.exp
          (-((harperRankinTwoHeightProjectedBlockVariance y
            (Problem520.harperScheduledPrimeBlock y j)
            a ha t s v w / 2 : ℝ) : ℂ))‖ ≤
      (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ *
        (16 * (|v| + |w|) ^ 3 +
          2 * (|v| + |w|) ^ 4) := by
  rw [charFunDual_harperRankinTwoHeightPrimeBlockVectorLaw]
  exact
    norm_harperRankinTwoHeightScheduledProjectedCubeCharacteristic_sub_gaussian_le
      y j a ha t s v w hfrequency


end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateScheduleWhiteTimeLogs.lean.
section

open Set Filter
open scoped Topology

namespace Erdos.Problem1144
noncomputable section



theorem candidateScheduleWhiteTime_eventually_sqrt_bounds
    {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ T : ℝ in atTop, 0 < T ∧
      Real.sqrt T ≤ candidateScheduleWhiteTime κ T ∧
      candidateScheduleWhiteTime κ T ≤ T := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (candidateScheduleW_tendsto hκ).eventually_ge_atTop 1,
    (candidateScheduleW_sq_div_tendsto hκ).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with T hT hW hsmall
  have hW0 : 0 < candidateScheduleW κ T := by linarith
  have hWsq : candidateScheduleW κ T ^ 2 ≤ T :=
    le_of_lt (by simpa using (div_lt_iff₀ hT).mp hsmall)
  have hsW := Real.le_sqrt_of_sq_le hWsq
  refine ⟨hT, ?_, div_le_self hT.le hW⟩
  apply (le_div_iff₀ hW0).mpr
  calc
    Real.sqrt T * candidateScheduleW κ T ≤ Real.sqrt T * Real.sqrt T :=
      mul_le_mul_of_nonneg_left hsW (Real.sqrt_nonneg T)
    _ = T := Real.mul_self_sqrt hT.le


theorem candidateScheduleWhiteTime_eventually_log_bounds
    {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ T : ℝ in atTop,
      Real.log T / 2 ≤ Real.log (candidateScheduleWhiteTime κ T) ∧
      Real.log (candidateScheduleWhiteTime κ T) ≤ Real.log T := by
  filter_upwards [candidateScheduleWhiteTime_eventually_sqrt_bounds hκ] with T h
  have hs := Real.sqrt_pos.2 h.1
  have hV := hs.trans_le h.2.1
  refine ⟨?_, Real.log_le_log hV h.2.2⟩
  simpa only [Real.log_sqrt h.1.le] using Real.log_le_log hs h.2.1



theorem candidateScheduleWhiteTime_eventually_log_scale_comparison
    {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ T : ℝ in atTop,
      Real.log (1 + Real.log T) ≤
          2 * Real.log (1 + Real.log (candidateScheduleWhiteTime κ T)) ∧
      Real.log (Real.log T) ≤
          2 * Real.log (1 + Real.log (candidateScheduleWhiteTime κ T)) ∧
      Real.log (2 * Real.log T ^ 2 + 4) ≤
          3 * Real.log (1 + Real.log (candidateScheduleWhiteTime κ T)) := by
  filter_upwards [candidateScheduleWhiteTime_eventually_log_bounds hκ,
    Real.tendsto_log_atTop.eventually_ge_atTop 32] with T h hq
  let q := Real.log T
  let x := Real.log (candidateScheduleWhiteTime κ T)
  have hqx : q ≤ 2 * x := by dsimp [q, x]; linarith [h.1]
  have hx : 16 ≤ x := by dsimp [q, x] at *; linarith [h.1]
  have hx0 : 0 ≤ x := by linarith
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hx1 : 0 < 1 + x := by positivity
  have hp2 : 1 + q ≤ (1 + x) ^ 2 := by nlinarith [sq_nonneg x]
  have hfirst : Real.log (1 + q) ≤ 2 * Real.log (1 + x) := by
    have hh := Real.log_le_log (by positivity : 0 < 1 + q) hp2
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hq2 : q ^ 2 ≤ 4 * x ^ 2 := by
    have hh : q ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ hq0.le hqx 2
    nlinarith
  have hp3 : 2 * q ^ 2 + 4 ≤ (1 + x) ^ 3 := by
    nlinarith [mul_nonneg (show 0 ≤ x - 16 by linarith) (sq_nonneg x)]
  have hlast : Real.log (2 * q ^ 2 + 4) ≤ 3 * Real.log (1 + x) := by
    have hh := Real.log_le_log (by positivity : 0 < 2 * q ^ 2 + 4) hp3
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  exact ⟨hfirst, (Real.log_le_log hq0 (by linarith : q ≤ 1 + q)).trans hfirst,
    hlast⟩


end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceResonanceAveraging.lean.
section

open MeasureTheory Set Finset
open scoped BigOperators

namespace Erdos.Problem1144




theorem candidate_integral_ae_bounded_resonance_le_sum
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (hXm : Measurable X) (R e : ℝ)
    (hR : ∀ᵐ ω ∂μ, |X ω| ≤ R)
    (f : Ω → ℝ) (hf : Integrable f μ) (hf0 : ∀ ω, 0 ≤ f ω) :
    (∫ ω in {ω | candidateIntegerDistance (X ω) ≤ e}, f ω ∂μ) ≤
      ∑ m ∈ candidateCovarianceResonanceLabels 1 R e,
        ∫ ω in {ω | |X ω - (m : ℝ)| ≤ e}, f ω ∂μ := by
  classical
  let E := {ω | candidateIntegerDistance (X ω) ≤ e}
  let C := fun m : ℤ => {ω | |X ω - (m : ℝ)| ≤ e}
  let L := candidateCovarianceResonanceLabels 1 R e
  have hE : MeasurableSet E := measurableSet_le
    (candidateIntegerDistance_lipschitz.continuous.measurable.comp hXm) measurable_const
  have hC (m : ℤ) : MeasurableSet (C m) :=
    measurableSet_le (hXm.sub_const _).abs measurable_const
  have hCi (m : ℤ) : Integrable ((C m).indicator f) μ := hf.indicator (hC m)
  have hC0 (m : ℤ) (ω : Ω) : 0 ≤ (C m).indicator f ω :=
    indicator_nonneg (fun x _ => hf0 x) ω
  have hpoint : ∀ᵐ ω ∂μ, E.indicator f ω ≤ ∑ m ∈ L, (C m).indicator f ω := by
    filter_upwards [hR] with ω hωR
    by_cases hω : ω ∈ E
    · obtain ⟨m, hm⟩ := (candidateIntegerDistance_le_iff (X ω) e).mp hω
      have hmL : m ∈ L := by
        rw [candidate_mem_resonanceLabels_iff]
        simp only [Nat.cast_one, one_mul]
        calc
          |(m : ℝ)| = |X ω - (X ω - (m : ℝ))| := by ring_nf
          _ ≤ |X ω| + |X ω - (m : ℝ)| := abs_sub _ _
          _ ≤ R + e := add_le_add hωR hm
      rw [indicator_of_mem hω]
      calc
        f ω = (C m).indicator f ω :=
          (indicator_of_mem (show ω ∈ C m from hm) f).symm
        _ ≤ ∑ j ∈ L, (C j).indicator f ω :=
          Finset.single_le_sum (fun j _ => hC0 j ω) hmL
    · rw [indicator_of_notMem hω]
      exact Finset.sum_nonneg fun m _ => hC0 m ω
  change (∫ ω in E, f ω ∂μ) ≤ ∑ m ∈ L, ∫ ω in C m, f ω ∂μ
  rw [← integral_indicator hE]
  calc
    _ ≤ ∫ ω, ∑ m ∈ L, (C m).indicator f ω ∂μ :=
      integral_mono_ae (hf.indicator hE) (integrable_finsetSum L fun m _ => hCi m) hpoint
    _ = ∑ m ∈ L, ∫ ω, (C m).indicator f ω ∂μ :=
      integral_finsetSum L fun m _ => hCi m
    _ = _ := Finset.sum_congr rfl fun m _ => integral_indicator (hC m)

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovariancePerronTail.lean.
section

open MeasureTheory Set
open scoped Topology

namespace Erdos.Problem1144



theorem candidate_criticalEuler_norm_sq_eq_density (Y : ℕ) (ω : Omega) (τ : ℝ) :
    ‖candidateEulerAngularApprox Y 0 ω τ‖ ^ 2 =
      harperRankinEulerDensity Y 0 ω (-τ) / ((1 / 2 : ℝ) ^ 2 + τ ^ 2) := by
  rw [candidateEulerAngularApprox, norm_div, div_pow,
    harperRankinEulerDensity_eq_normSq_dirichletPolynomial _ _ _ _ (by norm_num)]
  simp only [mul_zero, zero_add, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add]
  ring


theorem candidate_integral_criticalEuler_norm_sq (Y : ℕ) (τ : ℝ) :
    (∫ ω, ‖candidateEulerAngularApprox Y 0 ω τ‖ ^ 2 ∂mu) =
      harperRankinPrimeEnergyNormalizer Y 0 / ((1 / 2 : ℝ) ^ 2 + τ ^ 2) := by
  simp_rw [candidate_criticalEuler_norm_sq_eq_density]
  rw [integral_div]
  exact congrArg (fun z : ℝ => z / ((1 / 2 : ℝ) ^ 2 + τ ^ 2))
    (candidate_integral_shifted_euler_density Y 0 (-τ))

private theorem critical_second_moment_tail_le (Y : ℕ) {H τ : ℝ}
    (hH : 0 < H) (hτ : H < |τ|) :
    (∫ ω, ‖candidateEulerAngularApprox Y 0 ω τ‖ ^ 2 ∂mu) ≤
      harperRankinPrimeEnergyNormalizer Y 0 * (1 / τ ^ 2) := by
  rw [candidate_integral_criticalEuler_norm_sq, mul_one_div]
  apply div_le_div_of_nonneg_left (harperRankinPrimeEnergyNormalizer_pos Y 0).le _
    (by nlinarith)
  exact sq_pos_of_ne_zero (by intro h; simp only [h, abs_zero] at hτ; linarith)


theorem candidate_integrable_criticalEuler_tail_product (Y : ℕ) {H : ℝ} (hH : 0 < H) :
    Integrable (fun z : ℝ × Omega => ‖candidateEulerAngularApprox Y 0 z.2 z.1‖ ^ 2)
      ((volume.restrict {τ : ℝ | H < |τ|}).prod mu) := by
  have hf : Measurable (fun z : ℝ × Omega =>
      ‖candidateEulerAngularApprox Y 0 z.2 z.1‖ ^ 2) :=
    ((measurable_candidateEulerAngularApprox Y 0).comp measurable_swap).norm.pow_const 2
  apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun τ => candidate_integrable_eulerAngularApprox_sq Y 0 τ
  · apply ((candidate_inv_sq_absolute_tail hH).1.const_mul
      (harperRankinPrimeEnergyNormalizer Y 0)).mono'
      hf.norm.aestronglyMeasurable.integral_prod_right'
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_id.abs)] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Real.norm_eq_abs, abs_pow, abs_norm]
    exact critical_second_moment_tail_le Y hH hτ



theorem candidate_integral_criticalEuler_tail_le (Y : ℕ) {H : ℝ} (hH : 0 < H) :
    (∫ ω, (∫ τ in {τ : ℝ | H < |τ|},
      ‖candidateEulerAngularApprox Y 0 ω τ‖ ^ 2) ∂mu) ≤
      2 * harperRankinPrimeEnergyNormalizer Y 0 / H := by
  have hi := candidate_integrable_criticalEuler_tail_product Y hH
  rw [← integral_integral_swap (f := fun τ ω =>
    ‖candidateEulerAngularApprox Y 0 ω τ‖ ^ 2) hi]
  have hb : ∀ᵐ τ ∂volume.restrict {τ : ℝ | H < |τ|},
      (∫ ω, ‖candidateEulerAngularApprox Y 0 ω τ‖ ^ 2 ∂mu) ≤
        harperRankinPrimeEnergyNormalizer Y 0 * (1 / τ ^ 2) := by
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_id.abs)] with τ hτ
    exact critical_second_moment_tail_le Y hH hτ
  have h := integral_mono_ae hi.integral_prod_left
    ((candidate_inv_sq_absolute_tail hH).1.const_mul (harperRankinPrimeEnergyNormalizer Y 0)) hb
  rw [integral_const_mul, (candidate_inv_sq_absolute_tail hH).2] at h
  convert h using 1 <;> ring

private theorem band_compl_eq (H : ℝ) :
    (Icc (-H) H)ᶜ = {τ : ℝ | H < |τ|} := by
  ext τ
  simp only [mem_compl_iff, mem_Icc, mem_setOf_eq, ← abs_le, not_le]


theorem candidate_integrable_mean_finiteEuler_cutoff_error (Y : ℕ) {H : ℝ} (hH : 0 < H) :
    Integrable (fun ω => ∫ x,
      ‖candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H x -
        candidateEulerLogProcess Y ω x‖ ^ 2) mu := by
  simp_rw [candidate_finiteEuler_angular_cutoff_error_eq, band_compl_eq]
  exact (candidate_integrable_criticalEuler_tail_product Y hH).integral_prod_right.const_mul _



theorem candidate_integral_finiteEuler_cutoff_error_le (Y : ℕ) {H : ℝ} (hH : 0 < H) :
    (∫ ω, (∫ x,
      ‖candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H x -
        candidateEulerLogProcess Y ω x‖ ^ 2) ∂mu) ≤
      harperRankinPrimeEnergyNormalizer Y 0 / (Real.pi * H) := by
  simp_rw [candidate_finiteEuler_angular_cutoff_error_eq, band_compl_eq]
  rw [integral_const_mul]
  have h := mul_le_mul_of_nonneg_left (candidate_integral_criticalEuler_tail_le Y hH)
    (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
  convert h using 1 <;> ring



theorem candidate_critical_rankinNormalizer_eq (Y : ℕ) :
    harperRankinPrimeEnergyNormalizer Y 0 = Problem520.primeEnergyNormalizer Y := by
  unfold harperRankinPrimeEnergyNormalizer Problem520.primeEnergyNormalizer
  apply Finset.prod_congr rfl
  intro p hp
  exact harperRankinEulerNormalizer_zero (Nat.prime_of_mem_primesBelow hp).pos

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceFarGapIntegral.lean.
section

open MeasureTheory Set

namespace Erdos.Problem1144
noncomputable section


def candidateCovarianceFarFrequencyDomain (M d : ℝ) : Set (ℝ × ℝ) :=
  {z | |z.1| ≤ M ∧ |z.2| ≤ M ∧ d ≤ |z.1 - z.2|}

theorem candidate_measurableSet_farFrequencyDomain (M d : ℝ) :
    MeasurableSet (candidateCovarianceFarFrequencyDomain M d) := by
  unfold candidateCovarianceFarFrequencyDomain
  exact (measurableSet_le measurable_fst.abs measurable_const).inter
    ((measurableSet_le measurable_snd.abs measurable_const).inter
      (measurableSet_le measurable_const (measurable_fst.sub measurable_snd).abs))



theorem candidate_integrableOn_far_gapKernel (start stop : ℕ)
    {T B : ℝ} (hT : 0 < T) (hTB : T ≤ B) (M d : ℝ) :
    IntegrableOn (fun z : ℝ × ℝ =>
      Real.sqrt (candidateCovarianceGapEnvelope start stop |z.1 - z.2|) *
        Real.sqrt (candidateCovarianceGapEnvelope start stop |z.1 + z.2|) *
        ‖candidateCovarianceWhiteKernel T B (z.1 - z.2)‖)
      (candidateCovarianceFarFrequencyDomain M d) (volume.prod volume) := by
  let L := Real.log (Problem520.harperBlockEndpoint stop : ℝ)
  let Q := Icc (-M) M ×ˢ Icc (-M) M
  have hL : 0 ≤ L := (Problem520.one_le_log_harperBlockEndpoint stop).trans' (by norm_num)
  have hQ : (volume.prod volume) Q ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_ne_top
  have hi : IntegrableOn (fun _z : ℝ × ℝ => L * Real.log (B / T)) Q
      (volume.prod volume) := integrableOn_const hQ
  have hm : Measurable (fun z : ℝ × ℝ =>
      Real.sqrt (candidateCovarianceGapEnvelope start stop |z.1 - z.2|) *
        Real.sqrt (candidateCovarianceGapEnvelope start stop |z.1 + z.2|) *
        ‖candidateCovarianceWhiteKernel T B (z.1 - z.2)‖) := by
    have hG := (candidate_continuous_gapEnvelope start stop).measurable
    have hK := candidate_measurable_whiteKernel T B
    fun_prop
  apply IntegrableOn.mono_set (s := candidateCovarianceFarFrequencyDomain M d) (t := Q) ?_
    (fun z hz => ⟨abs_le.mp hz.1, abs_le.mp hz.2.1⟩)
  apply hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (Real.sqrt L * Real.sqrt L) *
        ‖candidateCovarianceWhiteKernel T B (z.1 - z.2)‖ := by
      gcongr <;> exact candidate_gapEnvelope_le_top start stop _
    _ = L * ‖candidateCovarianceWhiteKernel T B (z.1 - z.2)‖ := by
      rw [Real.mul_self_sqrt hL]
    _ ≤ _ := mul_le_mul_of_nonneg_left (candidate_whiteKernel_norm_le_log hT hTB _) hL




theorem candidate_integral_far_gapKernel_le (start stop : ℕ)
    {T B M d : ℝ} (hT : 0 < T) (hTB : T ≤ B) (hM : 0 ≤ M) (hd : 0 < d) :
    let A := Real.log (Problem520.harperBlockEndpoint start : ℝ)
    let L := Real.log (Problem520.harperBlockEndpoint stop : ℝ)
    let U := A * (2 * M) + 3 * Real.log (1 + L * (2 * M))
    (∫ z in candidateCovarianceFarFrequencyDomain M d,
      Real.sqrt (candidateCovarianceGapEnvelope start stop |z.1 - z.2|) *
        Real.sqrt (candidateCovarianceGapEnvelope start stop |z.1 + z.2|) *
        ‖candidateCovarianceWhiteKernel T B (z.1 - z.2)‖ ∂volume.prod volume) ≤
      Real.sqrt (A + 2 / d) *
        (2 * (Real.log (B / T) + 2) * Real.log (1 + T * (2 * M)) / T) *
        (Real.sqrt (2 * M) * Real.sqrt U) := by
  let A := Real.log (Problem520.harperBlockEndpoint start : ℝ)
  let L := Real.log (Problem520.harperBlockEndpoint stop : ℝ)
  let R := 2 * M
  let U := A * R + 3 * Real.log (1 + L * R)
  let G := candidateCovarianceGapEnvelope start stop
  let q := Real.sqrt (A + 2 / d)
  let S := candidateCovarianceFarFrequencyDomain M d
  let f := (Icc (-R) R).indicator (fun u => ‖candidateCovarianceWhiteKernel T B u‖)
  let g := (Icc (-R) R).indicator (fun v => Real.sqrt (G |v|))
  let P := fun z : ℝ × ℝ => f (z.1 - z.2) * g (z.1 + z.2)
  let F := fun z : ℝ × ℝ => Real.sqrt (G |z.1 - z.2|) *
    Real.sqrt (G |z.1 + z.2|) * ‖candidateCovarianceWhiteKernel T B (z.1 - z.2)‖
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hf : Integrable f :=
    (candidate_integrable_local_whiteKernel_norm hT hTB R).integrable_indicator measurableSet_Icc
  have hc : Continuous (fun v : ℝ => Real.sqrt (G |v|)) :=
    ((candidate_continuous_gapEnvelope start stop).comp continuous_abs).sqrt
  have hg : Integrable g := hc.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hP : Integrable P (volume.prod volume) := candidate_integrable_sumDifference_product hf hg
  have hP0 (z : ℝ × ℝ) : 0 ≤ P z := mul_nonneg
    (indicator_nonneg (fun _ _ => norm_nonneg _) _)
    (indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) _)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hpoint (z : ℝ × ℝ) (hz : z ∈ S) : F z ≤ q * P z := by
    have hdiff : |z.1 - z.2| ≤ R := (abs_sub _ _).trans (by dsimp [R]; linarith [hz.1, hz.2.1])
    have hsum : |z.1 + z.2| ≤ R := (abs_add_le _ _).trans (by dsimp [R]; linarith [hz.1, hz.2.1])
    have hG : G |z.1 - z.2| ≤ A + 2 / d :=
      (candidate_gapEnvelope_le_reciprocal start stop (hd.trans_le hz.2.2)).trans
        (add_le_add (le_refl A)
          (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hd hz.2.2))
    dsimp only [P, f, g]
    rw [indicator_of_mem (show z.1 - z.2 ∈ Icc (-R) R from abs_le.mp hdiff),
      indicator_of_mem (show z.1 + z.2 ∈ Icc (-R) R from abs_le.mp hsum)]
    dsimp only [F, q]
    calc
      _ ≤ Real.sqrt (A + 2 / d) * Real.sqrt (G |z.1 + z.2|) *
          ‖candidateCovarianceWhiteKernel T B (z.1 - z.2)‖ := by
        gcongr
      _ = _ := by ring
  have hFmeas : Measurable F := by
    have hGc := (candidate_continuous_gapEnvelope start stop).measurable
    have hK := candidate_measurable_whiteKernel T B
    dsimp only [F, G]
    fun_prop
  have hSi := candidate_measurableSet_farFrequencyDomain M d
  have hFi : IntegrableOn F S (volume.prod volume) := by
    apply (hP.const_mul q).integrableOn.mono' hFmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hSi] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [F]; positivity)]
    exact hpoint z hz
  have hint : (∫ z in S, F z ∂volume.prod volume) ≤
      q * ((1 / 2 : ℝ) * candidateCovarianceLocalKernelMass T B R *
        ∫ v in Icc (-R) R, Real.sqrt (G |v|)) := by
    calc
      _ ≤ ∫ z in S, q * P z ∂volume.prod volume := integral_mono_ae hFi
        (hP.const_mul q).integrableOn ((ae_restrict_mem hSi).mono fun z hz => hpoint z hz)
      _ ≤ ∫ z, q * P z ∂volume.prod volume := setIntegral_le_integral (hP.const_mul q)
        (ae_of_all _ fun z => mul_nonneg hq (hP0 z))
      _ = _ := by
        rw [integral_const_mul, candidate_integral_sumDifference_product]
        dsimp only [f, g, candidateCovarianceLocalKernelMass]
        rw [integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc]
  have hmass := candidate_integral_sqrt_gapEnvelope_abs_le start stop hR
  change (∫ v in Icc (-R) R, Real.sqrt (G |v|)) ≤ 2 * (Real.sqrt R * Real.sqrt U) at hmass
  have hlast : (∫ z in S, F z ∂volume.prod volume) ≤
      q * candidateCovarianceLocalKernelMass T B R * (Real.sqrt R * Real.sqrt U) := by
    calc
      _ ≤ q * ((1 / 2 : ℝ) * candidateCovarianceLocalKernelMass T B R *
          (2 * (Real.sqrt R * Real.sqrt U))) := hint.trans (by
        gcongr
        exact mul_nonneg (by norm_num) (candidateCovarianceLocalKernelMass_nonneg T B R))
      _ = _ := by ring
  dsimp only
  exact hlast.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (candidate_local_whiteKernel_mass_le hT hTB hR) hq)
    (mul_nonneg (Real.sqrt_nonneg R) (Real.sqrt_nonneg U)))

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateStationaryTailGaussian.lean.
section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal Topology

namespace Erdos.Problem1144




theorem candidate_gaussian_maximum_on_event_le
    {Ω Ξ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    [Fintype ι] [Nonempty ι]
    {Q : Measure Ω} {P : Measure Ξ} [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {E : Set Ω} (hE : MeasurableSet E) {X : ι → Ω × Ξ → ℝ}
    {σ : Ω → ι → ℝ≥0} {V : Ω → ℝ} {A r : ℝ}
    (hXm : ∀ i, Measurable (X i))
    (hX : ∀ ω i, P.map (fun ξ => X i (ω, ξ)) = gaussianReal 0 (σ ω i))
    (hA : 0 ≤ A) (hV : ∀ ω, 0 ≤ V ω) (hVi : Integrable V Q)
    (hσ : ∀ᵐ ω ∂Q, ω ∈ E → ∀ i, (σ ω i : ℝ) ≤ A + V ω) (hr : 0 < r) :
    (Q.prod P).real {z | z.1 ∈ E ∧ ∃ i, r ≤ |X i z|} ≤
      4 * Real.log (2 * Fintype.card ι) * (A + ∫ ω, V ω ∂Q) / r ^ 2 +
        1 / (2 * Fintype.card ι) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hl : 0 < Real.log (2 * Fintype.card ι) := Real.log_pos (by linarith)
  let v : ℝ≥0 := ⟨r ^ 2 / (4 * Real.log (2 * Fintype.card ι)), by positivity⟩
  have hvval : (v : ℝ) = r ^ 2 / (4 * Real.log (2 * Fintype.card ι)) := rfl
  have hv : 0 < (v : ℝ) := div_pos (sq_pos_of_pos hr) (mul_pos (by norm_num) hl)
  let b : ℝ := 2 * Fintype.card ι * Real.exp (-r ^ 2 / (2 * v))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let F : Set (Ω × Ξ) := {z | z.1 ∈ E ∧ ∃ i, r ≤ |X i z|}
  have hF : MeasurableSet F := by
    change MeasurableSet ((Prod.fst ⁻¹' E) ∩ {z | ∃ i, r ≤ |X i z|})
    apply (hE.preimage measurable_fst).inter
    change MeasurableSet {z | ∃ i, r ≤ |X i z|}
    simp only [setOf_exists]
    exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const (hXm i).abs
  have hi : Integrable (F.indicator (fun _ => (1 : ℝ))) (Q.prod P) :=
    (integrable_const _).indicator hF
  have hfiber (ω : Ω) : (∫ ξ, F.indicator (fun _ => (1 : ℝ)) (ω, ξ) ∂P) =
      P.real {ξ | (ω, ξ) ∈ F} := by
    let fiber : Set Ξ := (fun ξ : Ξ => (ω, ξ)) ⁻¹' F
    have hmeasFiber : MeasurableSet fiber :=
      hF.preimage (measurable_const.prodMk measurable_id)
    change (∫ ξ, fiber.indicator (fun _ => (1 : ℝ)) ξ ∂P) = P.real fiber
    simpa only [smul_eq_mul, mul_one] using
      integral_indicator_const (μ := P) (1 : ℝ) hmeasFiber
  have hpoint : ∀ᵐ ω ∂Q,
      (∫ ξ, F.indicator (fun _ => (1 : ℝ)) (ω, ξ) ∂P) ≤ (A + V ω) / v + b := by
    filter_upwards [hσ] with ω hω
    rw [hfiber]
    by_cases hωE : ω ∈ E
    · have hf : {ξ | (ω, ξ) ∈ F} = {ξ | ∃ i, r ≤ |X i (ω, ξ)|} := by
        ext ξ
        simp [F, hωE]
      rw [hf]
      by_cases hs : A + V ω ≤ v
      · exact (candidate_gaussian_maximum_tail_le
          (fun i ↦ ⟨((hXm i).comp (measurable_const.prodMk measurable_id)).aemeasurable,
            hX ω i⟩)
          (fun i => show σ ω i ≤ v from (hω hωE i).trans hs) hr.le).trans
            (le_add_of_nonneg_left (div_nonneg (add_nonneg hA (hV ω)) hv.le))
      · exact (measureReal_le_one (μ := P)).trans
          ((one_le_div hv).mpr (le_of_not_ge hs) |>.trans (le_add_of_nonneg_right hb))
    · have hempty : {ξ | (ω, ξ) ∈ F} = ∅ := by ext ξ; simp [F, hωE]
      rw [hempty, measureReal_empty]
      exact add_nonneg (div_nonneg (add_nonneg hA (hV ω)) hv.le) hb
  have hint := integral_mono_ae hi.integral_prod_left
    (((integrable_const A).add hVi).div_const (v : ℝ) |>.add (integrable_const b)) hpoint
  have hprob : (Q.prod P).real F = ∫ ω, ∫ ξ,
      F.indicator (fun _ => (1 : ℝ)) (ω, ξ) ∂P ∂Q := by
    rw [← integral_prod _ hi]
    simpa using (integral_indicator_const (μ := Q.prod P) (1 : ℝ) hF).symm
  rw [← hprob] at hint
  simp only [Pi.add_apply] at hint
  have hAi : Integrable (fun ω => A + V ω) Q := (integrable_const A).add hVi
  rw [integral_add (hAi.div_const (v : ℝ)) (integrable_const b), integral_div] at hint
  have hsum : (∫ ω, A + V ω ∂Q) = A + ∫ ω, V ω ∂Q := by
    calc
      _ = (∫ _ω, A ∂Q) + ∫ ω, V ω ∂Q := integral_add (integrable_const A) hVi
      _ = _ := by simp
  rw [hsum] at hint
  simp only [integral_const, probReal_univ, one_smul] at hint
  have he : -r ^ 2 / (2 * (v : ℝ)) = -(2 * Real.log (2 * Fintype.card ι)) := by
    rw [hvval]
    field_simp
    ring
  dsimp [b] at hint
  rw [he, Real.exp_neg,
    show 2 * Real.log (2 * Fintype.card ι) =
      Real.log (2 * Fintype.card ι) + Real.log (2 * Fintype.card ι) by ring,
    Real.exp_add, Real.exp_log (by positivity)] at hint
  convert hint using 1
  rw [hvval]
  field_simp



theorem candidate_stationary_gaussian_maximum_on_weighted_event_le
    {Ξ ι : Type*} [MeasurableSpace Ξ] [Fintype ι] [Nonempty ι]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    (s : Finset ℕ) (η : s → Bool) {E : Set Omega} (hE : MeasurableSet E)
    {X : ι → Omega × Ξ → ℝ} {σ : Omega → ι → ℝ≥0}
    {c T W K r : ℝ} (hc : 0 ≤ c) (hT : 1 ≤ T) (hj : 1 ≤ Real.log T)
    (hW : 1 ≤ W) (hK : 0 ≤ K) (hr : 0 < r)
    (hR : ∀ᵐ ω ∂candidateCylinderLaw s η, ω ∈ E → CandidateWeightedLogBound ω K)
    (hXm : ∀ i, Measurable (X i))
    (hX : ∀ ω i, P.map (fun ξ => X i (ω, ξ)) = gaussianReal 0 (σ ω i))
    (hσ : ∀ᵐ ω ∂candidateCylinderLaw s η, ∀ i,
      (σ ω i : ℝ) ≤ candidateCompleteStationaryTailVariance ω c T W) :
    ((candidateCylinderLaw s η).prod P).real {z | z.1 ∈ E ∧ ∃ i, r ≤ |X i z|} ≤
      4 * Real.log (2 * Fintype.card ι) *
        (2 * K ^ 2 * candidateStationaryTailConstant c * Real.log T ^ 2 *
          Real.exp (-2 * c * W) / W +
          Real.exp (-2 * c * W) / (W * mu.real (candidateCylinder s η))) / r ^ 2 +
        1 / (2 * Fintype.card ι) := by
  have hTpos : 0 < T := by linarith
  have hWpos : 0 < W := by linarith
  have he := candidateCylinderLaw_integral_stationarySquareErrorVariance_le s η c hTpos hWpos
  have h := candidate_gaussian_maximum_on_event_le hE hXm hX
    (A := 2 * K ^ 2 * candidateStationaryTailConstant c * Real.log T ^ 2 *
      Real.exp (-2 * c * W) / W)
    (V := fun ω => candidateStationarySquareErrorVariance ω c T W)
    (by unfold candidateStationaryTailConstant; positivity)
    (fun ω => candidateStationarySquareErrorVariance_nonneg ω c W hTpos.le) he.1
    (by filter_upwards [hR, hσ,
          candidateCylinderLaw_ae_stationaryTailVariance_le_of_weighted_bound
            s η hc hT hj hW hK] with ω hωR hωσ hωtail
        intro hωE i
        exact (hωσ i).trans (hωtail (hωR hωE))) hr
  apply h.trans
  have hl : 0 ≤ Real.log (2 * Fintype.card ι) := Real.log_nonneg (by
    have hn : 0 < Fintype.card ι := Fintype.card_pos
    exact_mod_cast (by omega : 1 ≤ 2 * Fintype.card ι))
  gcongr
  exact he.2

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateStationaryTailCovariance.lean.
section

open MeasureTheory Set

namespace Erdos.Problem1144



noncomputable def candidateStationaryExtensionCovariance {ι : Type*}
    (ω : Omega) (u : ι → ℝ) (T W : ℝ) : Matrix ι ι ℝ :=
  candidateWeightedGram (volume.restrict (Iio T))
    (fun i v => harperCandidateLogProcess ω (u i - v) *
      Real.exp (-(W / T) * (u i - v))) (fun _ => 1 / T)

private theorem candidate_integral_sub_left_Iio (f : ℝ → ℝ) (u T : ℝ) :
    (∫ v in Iio T, f (u - v)) = ∫ t in Ioi (u - T), f t := by
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi]
  have h := integral_sub_left_eq_self ((Ioi (u - T)).indicator f) volume u
  convert h using 1
  congr 1
  funext v
  by_cases hv : v < T
  · have hu : u - T < u - v := by linarith
    simp [hv, hu]
  · have hu : ¬u - T < u - v := by linarith
    simp [hv, hu]



theorem candidateStationaryExtensionCovariance_diag {ι : Type*}
    (ω : Omega) (u : ι → ℝ) (T W : ℝ) (i : ι) :
    candidateStationaryExtensionCovariance ω u T W i i =
      (1 / T) * ∫ t in Ioi (u i - T), Real.exp (-2 * W * t / T) *
        harperCandidateLogProcess ω t ^ 2 := by
  unfold candidateStationaryExtensionCovariance candidateWeightedGram
  rw [← integral_const_mul]
  have he (t : ℝ) : Real.exp (-(W / T) * t) ^ 2 = Real.exp (-2 * W * t / T) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hform : (fun v : ℝ => (1 / T) *
      (harperCandidateLogProcess ω (u i - v) * Real.exp (-(W / T) * (u i - v))) *
      (harperCandidateLogProcess ω (u i - v) * Real.exp (-(W / T) * (u i - v)))) =
      (fun v => (1 / T) * (Real.exp (-2 * W * (u i - v) / T) *
        harperCandidateLogProcess ω (u i - v) ^ 2)) := by
    funext v
    rw [show (1 / T) *
        (harperCandidateLogProcess ω (u i - v) * Real.exp (-(W / T) * (u i - v))) *
        (harperCandidateLogProcess ω (u i - v) * Real.exp (-(W / T) * (u i - v))) =
        (1 / T) * harperCandidateLogProcess ω (u i - v) ^ 2 *
          Real.exp (-(W / T) * (u i - v)) ^ 2 by ring, he]
    ring
  rw [hform, integral_const_mul, integral_const_mul]
  congr 1
  exact candidate_integral_sub_left_Iio
    (fun t => Real.exp (-2 * W * t / T) * harperCandidateLogProcess ω t ^ 2) (u i) T



theorem candidateCylinderLaw_ae_stationaryExtension_diag_le
    (s : Finset ℕ) (η : s → Bool) {c T W : ℝ} (hT : 0 < T) (hW : 0 < W) :
    ∀ᵐ ω ∂candidateCylinderLaw s η, ∀ (m : ℕ) (u : Fin m → ℝ),
      (∀ i, (1 + c) * T ≤ u i) → ∀ i,
        candidateStationaryExtensionCovariance ω u T W i i ≤
          candidateCompleteStationaryTailVariance ω c T W := by
  filter_upwards [candidateCylinderLaw_ae_damped_L1_L2 s η (div_pos hW hT)] with ω hω
  have ha : Integrable (fun t => Real.exp (-2 * W * t / T) *
      harperCandidateLogProcess ω t ^ 2) := by
    have h := (memLp_two_iff_integrable_sq hω.1.2.aestronglyMeasurable).mp hω.1.2
    convert h using 1
    funext t
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  intro m u hu i
  rw [candidateStationaryExtensionCovariance_diag]
  unfold candidateCompleteStationaryTailVariance
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply setIntegral_mono_set ha.integrableOn
    (ae_of_all _ fun _ => by positivity)
  have hbound : c * T ≤ u i - T := by nlinarith [hu i]
  exact ae_of_all _ fun t ht => lt_of_le_of_lt hbound ht

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateFiniteSpectralMoment.lean.
section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Erdos.Problem1144
noncomputable section

private theorem sum_eighth_le {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i) ^ (1 / 8 : ℝ) ≤ ∑ i ∈ s, a i ^ (1 / 8 : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (Real.rpow_add_le_add_rpow (ha i (by simp))
      (Finset.sum_nonneg fun j hj => ha j (by simp [hj])) (by norm_num) (by norm_num)).trans ?_
    exact add_le_add le_rfl (ih fun j hj => ha j (by simp [hj]))

private theorem split_eighth_le (A B : ℝ) (P N : ℕ → ℝ) (n : ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : ∀ j, 0 ≤ P j) (hN : ∀ j, 0 ≤ N j) :
    (A + B + ∑ j ∈ Finset.range n, (P j + N j)) ^ (1 / 8 : ℝ) ≤
      A ^ (1 / 8 : ℝ) + B ^ (1 / 8 : ℝ) +
        ∑ j ∈ Finset.range n, (P j ^ (1 / 8 : ℝ) + N j ^ (1 / 8 : ℝ)) := by
  refine (Real.rpow_add_le_add_rpow (add_nonneg hA hB)
    (Finset.sum_nonneg fun j _ => add_nonneg (hP j) (hN j))
    (by norm_num) (by norm_num)).trans ?_
  apply add_le_add
  · exact Real.rpow_add_le_add_rpow hA hB (by norm_num) (by norm_num)
  · refine (sum_eighth_le _ _ (fun j _ => add_nonneg (hP j) (hN j))).trans ?_
    exact Finset.sum_le_sum fun j _ =>
      Real.rpow_add_le_add_rpow (hP j) (hN j) (by norm_num) (by norm_num)



theorem candidate_finiteSpectralEnergy_moment_le_dyadic (y n : ℕ) {σ : ℝ}
    (hσ : σ ∈ Ioc (0 : ℝ) (1 / 2)) :
    (∫ ω, candidateFiniteSpectralEnergy y σ ω ^ (1 / 8 : ℝ) ∂Problem520.μ) ≤
      (∫ ω, candidateFiniteSpectralRegionEnergy y σ {t | (1 / 8 : ℝ) ≤ |t|} ω ^
        (1 / 8 : ℝ) ∂Problem520.μ) +
      (∫ ω, candidateFiniteSpectralRegionEnergy y σ
        (Icc (-candidateSpectralDyadicRadius n) (candidateSpectralDyadicRadius n)) ω ^
        (1 / 8 : ℝ) ∂Problem520.μ) +
      ∑ j ∈ Finset.range n,
        ((∫ ω, candidateFiniteSpectralRegionEnergy y σ
          (Icc (candidateSpectralDyadicRadius (j + 1)) (candidateSpectralDyadicRadius j)) ω ^
          (1 / 8 : ℝ) ∂Problem520.μ) +
         ∫ ω, candidateFiniteSpectralRegionEnergy y σ
          (Icc (-candidateSpectralDyadicRadius j) (-candidateSpectralDyadicRadius (j + 1))) ω ^
          (1 / 8 : ℝ) ∂Problem520.μ) := by
  let H := candidateFiniteSpectralRegionEnergy y σ {t | (1 / 8 : ℝ) ≤ |t|}
  let A := candidateFiniteSpectralRegionEnergy y σ
    (Icc (-candidateSpectralDyadicRadius n) (candidateSpectralDyadicRadius n))
  let P (j : ℕ) := candidateFiniteSpectralRegionEnergy y σ
    (Icc (candidateSpectralDyadicRadius (j + 1)) (candidateSpectralDyadicRadius j))
  let N (j : ℕ) := candidateFiniteSpectralRegionEnergy y σ
    (Icc (-candidateSpectralDyadicRadius j) (-candidateSpectralDyadicRadius (j + 1)))
  have hH := candidate_integrable_finiteSpectralRegionEnergy_rpow y σ (1 / 8 : ℝ)
    {t | (1 / 8 : ℝ) ≤ |t|}
  have hA := candidate_integrable_finiteSpectralRegionEnergy_rpow y σ (1 / 8 : ℝ)
    (Icc (-candidateSpectralDyadicRadius n) (candidateSpectralDyadicRadius n))
  have hP (j : ℕ) : Integrable (fun ω => P j ω ^ (1 / 8 : ℝ)) Problem520.μ :=
    candidate_integrable_finiteSpectralRegionEnergy_rpow y σ (1 / 8 : ℝ) _
  have hN (j : ℕ) : Integrable (fun ω => N j ω ^ (1 / 8 : ℝ)) Problem520.μ :=
    candidate_integrable_finiteSpectralRegionEnergy_rpow y σ (1 / 8 : ℝ) _
  have hPN (j : ℕ) : Integrable
      (fun ω => P j ω ^ (1 / 8 : ℝ) + N j ω ^ (1 / 8 : ℝ)) Problem520.μ :=
    (hP j).add (hN j)
  have hS : Integrable (fun ω => ∑ j ∈ Finset.range n,
      (P j ω ^ (1 / 8 : ℝ) + N j ω ^ (1 / 8 : ℝ))) Problem520.μ :=
    integrable_finsetSum (Finset.range n) (fun j _ => hPN j)
  have hHA : Integrable (fun ω => H ω ^ (1 / 8 : ℝ) + A ω ^ (1 / 8 : ℝ))
      Problem520.μ := hH.add hA
  have hp (ω : Problem520.Omega) : candidateFiniteSpectralEnergy y σ ω ^ (1 / 8 : ℝ) ≤
      H ω ^ (1 / 8 : ℝ) + A ω ^ (1 / 8 : ℝ) +
        ∑ j ∈ Finset.range n, (P j ω ^ (1 / 8 : ℝ) + N j ω ^ (1 / 8 : ℝ)) := by
    refine (Real.rpow_le_rpow (candidateFiniteSpectralEnergy_nonneg y hσ.1.le ω)
      (candidate_finiteSpectralEnergy_le_dyadic_cover y n hσ ω) (by norm_num)).trans ?_
    exact split_eighth_le (H ω) (A ω) (fun j => P j ω) (fun j => N j ω) n
      (candidateFiniteSpectralRegionEnergy_nonneg y hσ.1.le _ ω)
      (candidateFiniteSpectralRegionEnergy_nonneg y hσ.1.le _ ω)
      (fun j => candidateFiniteSpectralRegionEnergy_nonneg y hσ.1.le _ ω)
      (fun j => candidateFiniteSpectralRegionEnergy_nonneg y hσ.1.le _ ω)
  have h := integral_mono (candidate_integrable_finiteSpectralEnergy_rpow y σ (1 / 8 : ℝ))
    (hHA.add hS) hp
  simp only [Pi.add_apply] at h
  rw [integral_add hHA hS, integral_add hH hA,
    integral_finsetSum _ (fun j _ => hPN j)] at h
  simp_rw [integral_add (hP _) (hN _)] at h
  exact h




theorem candidate_exists_finiteSpectralEnergy_uniform_eighth_moment :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ Ioc (0 : ℝ) (1 / 8),
      ∀ᶠ y : ℕ in atTop,
        (∫ ω, candidateFiniteSpectralEnergy y σ ω ^ (1 / 8 : ℝ) ∂Problem520.μ) ≤ C := by
  obtain ⟨CH, hCH, hhigh⟩ := candidate_exists_finiteSpectralRegion_high_moment
    (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨CL, hCL, hlocal⟩ := candidate_exists_finiteSpectralRegion_small_moment
  let R := candidateSpectralDyadicRadius
  let S := ∑' j : ℕ, R j ^ (1 / 16 : ℝ)
  have hS0 : 0 ≤ S := tsum_nonneg fun j => Real.rpow_nonneg (candidateSpectralDyadicRadius_pos j).le _
  refine ⟨CH + CL + 2 * CL * S, by positivity, ?_⟩
  intro σ hσ
  obtain ⟨n, hnlo, hnhi⟩ := candidate_exists_spectral_dyadic_radius hσ
  have hσ' : σ ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hσ.1, by linarith [hσ.2]⟩
  have hrn := candidateSpectralDyadicRadius_pos n
  have hsize := candidateSpectralDyadicRadius_le n
  filter_upwards [eventually_ge_atTop (⌊Real.exp (1 / (2 * R n))⌋₊)] with y hy
  have hcut {U : ℝ} (hU : R n ≤ U) : ⌊Real.exp (1 / (2 * U))⌋₊ ≤ y := by
    apply le_trans _ hy
    apply Nat.floor_le_floor
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_left (by norm_num) (by dsimp [R]; positivity)
      (by linarith)
  have hcenter : (∫ ω, candidateFiniteSpectralRegionEnergy y σ
      (Icc (-R n) (R n)) ω ^ (1 / 8 : ℝ) ∂Problem520.μ) ≤ CL := by
    have h := hlocal σ hσ (2 * R n) ⟨by dsimp [R]; positivity, by dsimp [R]; linarith⟩
      (by dsimp [R]; linarith) (-R n) (R n) (by dsimp [R]; linarith)
      (by ring_nf; exact le_rfl)
      (fun t ht => (abs_le.mpr ht).trans (by dsimp [R]; linarith))
      (fun t _ => by dsimp [R]; linarith [abs_nonneg t]) y
      (hcut (by dsimp [R]; linarith))
    refine h.trans ?_
    have hp : (2 * R n) ^ (1 / 16 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by dsimp [R]; positivity) (by dsimp [R]; linarith) (by norm_num)
    nlinarith
  have hband (j : ℕ) (hj : j ∈ Finset.range n) :
      (∫ ω, candidateFiniteSpectralRegionEnergy y σ (Icc (R (j + 1)) (R j)) ω ^
        (1 / 8 : ℝ) ∂Problem520.μ) +
      (∫ ω, candidateFiniteSpectralRegionEnergy y σ (Icc (-R j) (-R (j + 1))) ω ^
        (1 / 8 : ℝ) ∂Problem520.μ) ≤ 2 * CL * R j ^ (1 / 16 : ℝ) := by
    have hjn : j + 1 ≤ n := by simpa using (Finset.mem_range.mp hj)
    have hm : R n ≤ R (j + 1) := candidateSpectralDyadicRadius_antitone hjn
    have hp := candidateSpectralDyadicRadius_pos (j + 1)
    have hu := candidateSpectralDyadicRadius_le (j + 1)
    have hs : R j = 2 * R (j + 1) := by
      have he := candidateSpectralDyadicRadius_succ j
      dsimp [R]
      linarith
    have hs0 : 0 < R (j + 1) := hp
    have H := hlocal σ hσ (R (j + 1)) ⟨hp, by linarith⟩ (hnhi.trans hm)
    have hpos := H (R (j + 1)) (R j) (by rw [hs]; linarith) (by rw [hs]; linarith)
      (fun t ht => by rw [abs_of_nonneg (hs0.le.trans ht.1)]; linarith [ht.2])
      (fun t ht => by rw [abs_of_nonneg (hs0.le.trans ht.1)]; linarith [ht.1, hσ.1])
      y (hcut hm)
    have hneg := H (-R j) (-R (j + 1)) (by rw [hs]; linarith) (by rw [hs]; linarith)
      (fun t ht => by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1])
      (fun t ht => by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2, hσ.1])
      y (hcut hm)
    have hpmon := Real.rpow_le_rpow hp.le
      (candidateSpectralDyadicRadius_antitone (Nat.le_succ j)) (by norm_num : (0 : ℝ) ≤ 1 / 16)
    nlinarith [mul_le_mul_of_nonneg_left hpmon hCL]
  have hsum : (∑ j ∈ Finset.range n, 2 * CL * R j ^ (1 / 16 : ℝ)) ≤ 2 * CL * S := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact candidate_summable_spectral_dyadic_radius.sum_le_tsum _
      (fun j _ => Real.rpow_nonneg (candidateSpectralDyadicRadius_pos j).le _)
  have h := candidate_finiteSpectralEnergy_moment_le_dyadic y n hσ'
  exact h.trans (add_le_add (add_le_add (hhigh σ hσ' y) hcenter)
    ((Finset.sum_le_sum hband).trans hsum))

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateScheduledPrimeLaw.lean.
section

open MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped BigOperators

namespace Erdos.Problem1144



theorem candidate_complete_comparison_coefficient (ω : Omega) (t : ℝ)
    {p : ℕ} (hp : 0 < p) :
    candidateComparisonProcess false ω (t - Real.log p) / Real.sqrt p =
      S ω (⌊Real.exp t⌋₊ / p) / Real.exp (t / 2) := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hcut : ⌊Real.exp (t - Real.log p)⌋₊ = ⌊Real.exp t⌋₊ / p := by
    rw [Real.exp_sub, Real.exp_log hpR, Nat.floor_div_natCast]
  change harperCandidateLogProcess ω (t - Real.log p) / Real.sqrt p = _
  rw [harperCandidateLogProcess_eq_quotient, hcut,
    show (t - Real.log (p : ℝ)) / 2 = t / 2 - Real.log p / 2 by ring,
    Real.exp_sub, Real.exp_half (Real.log p), Real.exp_log hpR]
  field_simp



theorem candidate_complete_comparison_prime_covariance_eq_fresh
    {m n : ℕ} (ω : Omega) (u : Fin m → ℝ) (q : Fin n → ℕ)
    (hq : Function.Injective q) (T : ℝ) {h : ℝ} (hh : 0 ≤ h) (b : ℕ)
    (hcover : ∀ i, u i ≤ T + (b : ℝ) * h)
    (himage : Finset.univ.image q =
      candidateGridFreshPrimes ⌊Real.exp T⌋₊ (fun i => ⌊Real.exp (u i)⌋₊)) :
    let c : Matrix (Fin m) (Fin n) ℝ :=
      fun i p => S ω (⌊Real.exp (u i)⌋₊ / q p) / Real.exp (u i / 2)
    candidateWeightedGram Measure.count
      (fun i => candidateComparisonPrime false ω (u i) T h b) (fun _ => 1) =
      c * cᴴ := by
  classical
  dsimp only
  let P := candidateGridFreshPrimes ⌊Real.exp T⌋₊ (fun i => ⌊Real.exp (u i)⌋₊)
  let R := (Finset.Ioc ⌊Real.exp T⌋₊ ⌊Real.exp (T + (b : ℝ) * h)⌋₊).filter Nat.Prime
  have hPR : P ⊆ R := by
    intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hprime, hlow, hu⟩ := mem_largePrimeInterval.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨hlow, hu.trans (Nat.floor_mono (Real.exp_le_exp.mpr (hcover i)))⟩, hprime⟩
  rw [candidate_comparison_prime_covariance_eq false ω u T hh b]
  ext i j
  change (∑ p ∈ R, _) = _
  calc
    _ = ∑ p ∈ P,
        (candidateComparisonProcess false ω (u i - Real.log (p : ℝ)) / Real.sqrt p) *
        (candidateComparisonProcess false ω (u j - Real.log (p : ℝ)) / Real.sqrt p) := by
      symm
      apply Finset.sum_subset hPR
      intro p hp hpP
      obtain ⟨hpR, hpPrime⟩ := Finset.mem_filter.mp hp
      have hlow := (Finset.mem_Ioc.mp hpR).1
      have hi : ⌊Real.exp (u i)⌋₊ < p := by
        by_contra hn
        exact hpP (largePrimeInterval_subset_candidateGridFreshPrimes _ _ i
          (mem_largePrimeInterval.mpr ⟨hpPrime, hlow, Nat.le_of_not_gt hn⟩))
      rw [candidate_complete_comparison_coefficient ω (u i) hpPrime.pos]
      simp [Nat.div_eq_of_lt hi, S]
    _ = ∑ p ∈ P,
        (S ω (⌊Real.exp (u i)⌋₊ / p) / Real.exp (u i / 2)) *
        (S ω (⌊Real.exp (u j)⌋₊ / p) / Real.exp (u j / 2)) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hpPrime := (Finset.mem_filter.mp (hPR hp)).2
      rw [candidate_complete_comparison_coefficient ω (u i) hpPrime.pos,
        candidate_complete_comparison_coefficient ω (u j) hpPrime.pos]
    _ = _ := by
      rw [show P = Finset.univ.image q from himage.symm, Finset.sum_image]
      · rfl
      · exact fun _ _ _ _ he => hq he



theorem candidate_complete_comparison_prime_crossing_eq_fresh
    {m n : ℕ} (ω : Omega) (u : Fin m → ℝ) (q : Fin n → ℕ)
    (hq : Function.Injective q) (T : ℝ) {h : ℝ} (hh : 0 ≤ h) (b : ℕ)
    (hcover : ∀ i, u i ≤ T + (b : ℝ) * h)
    (himage : Finset.univ.image q =
      candidateGridFreshPrimes ⌊Real.exp T⌋₊ (fun i => ⌊Real.exp (u i)⌋₊))
    (J : Omega → Finset (Fin m)) (K : ℝ) :
    candidateComparisonPrimeCrossing false u T h b J K ω =
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).real
        {g | ∃ i ∈ J ω, K < |∑ p,
          (S ω (⌊Real.exp (u i)⌋₊ / q p) / Real.exp (u i / 2)) * g p|} := by
  have hs : MeasurableSet {x : EuclideanSpace ℝ (Fin m) | ∃ i ∈ J ω, K < |x i|} := by
    simp only [setOf_exists]
    apply MeasurableSet.iUnion
    intro i
    exact (if hi : i ∈ J ω then by
      simpa only [hi, true_and] using
        (measurableSet_lt (measurable_const : Measurable (fun _ : EuclideanSpace ℝ (Fin m) => K))
          (show Measurable (fun x : EuclideanSpace ℝ (Fin m) => |x i|) by fun_prop))
      else by simp only [hi, false_and, setOf_false, MeasurableSet.empty])
  unfold candidateComparisonPrimeCrossing
  rw [candidate_complete_comparison_prime_covariance_eq_fresh ω u q hq T hh b hcover himage]
  exact ((candidate_measurePreserving_pi_gaussian_linear
    (fun i p => S ω (⌊Real.exp (u i)⌋₊ / q p) / Real.exp (u i / 2))).measureReal_preimage
      hs.nullMeasurableSet).symm

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperRankinTwoHeightBlockIndependence.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section





theorem iIndepFun_harperRankinTwoHeightScheduledBlockVectors
    (y start n : ℕ) (a : ℝ) (ha : 0 ≤ a) (t s : ℝ) :
    iIndepFun
      (fun j : Fin n ↦ fun eta : Problem520.HarperPrimeCube y ↦
        harperRankinTwoHeightPrimeBlockVector y
          (Problem520.harperScheduledPrimeBlock y (start + j.val))
          a t s eta)
      (harperRankinTwoHeightCubeLaw y a ha t s) := by
  let block : Fin n → Finset (Problem520.HarperPrimeIndex y) :=
    fun j ↦ Problem520.harperScheduledPrimeBlock y (start + j.val)
  let κ : Fin n → Type _ :=
    fun j ↦ {p : Problem520.HarperPrimeIndex y // p ∈ block j}
  let embed : (q : (j : Fin n) × κ j) →
      Problem520.HarperPrimeIndex y := fun q ↦ q.2.1
  have hembed : Function.Injective embed := by
    rintro ⟨i, p⟩ ⟨j, q⟩ hpq
    change p.1 = q.1 at hpq
    by_cases hij : i = j
    · subst j
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hpq))
    · exfalso
      have hdisj : Disjoint (block i) (block j) := by
        dsimp only [block]
        apply Problem520.disjoint_harperScheduledPrimeBlock y
        intro hindex
        apply hij
        apply Fin.ext
        omega
      apply (Finset.disjoint_left.mp hdisj) p.2
      rw [hpq]
      exact q.2
  have hflat : iIndepFun
      (fun q : (j : Fin n) × κ j ↦
        fun eta : Problem520.HarperPrimeCube y ↦ eta (embed q))
      (harperRankinTwoHeightCubeLaw y a ha t s) :=
    (iIndepFun_harperRankinTwoHeightCube_coordinates y a ha t s).precomp
      hembed
  have hgroup : iIndepFun
      (fun j : Fin n ↦ fun eta : Problem520.HarperPrimeCube y ↦
        fun p : κ j ↦ eta p.1)
      (harperRankinTwoHeightCubeLaw y a ha t s) := by
    exact Problem520.iIndepFun_piCurry_of_iIndepFun
      (fun q : (j : Fin n) × κ j ↦
        fun eta : Problem520.HarperPrimeCube y ↦ eta (embed q))
      (fun _q ↦ measurable_of_finite _) hflat
  let blockVector : (j : Fin n) → (κ j → Bool) → ℝ × ℝ :=
    fun j z ↦
      (∑ p : κ j,
          harperRankinTwoHeightPrimeFluctuation
            p.1.1 a t s t (z p),
        ∑ p : κ j,
          harperRankinTwoHeightPrimeFluctuation
            p.1.1 a t s s (z p))
  have hcomp := hgroup.comp blockVector
    (fun _j ↦ measurable_of_finite _)
  apply hcomp.congr
  intro j
  exact ae_of_all (harperRankinTwoHeightCubeLaw y a ha t s) fun eta ↦ by
    unfold blockVector harperRankinTwoHeightPrimeBlockVector
    change
      (∑ p : κ j,
          harperRankinTwoHeightPrimeFluctuation
            p.1.1 a t s t (eta p.1),
        ∑ p : κ j,
          harperRankinTwoHeightPrimeFluctuation
            p.1.1 a t s s (eta p.1)) =
      (∑ p ∈ Problem520.harperScheduledPrimeBlock y (start + j.val),
          harperRankinTwoHeightPrimeFluctuation
            p.1 a t s t (eta p),
        ∑ p ∈ Problem520.harperScheduledPrimeBlock y (start + j.val),
          harperRankinTwoHeightPrimeFluctuation
            p.1 a t s s (eta p))
    apply Prod.ext
    · exact Finset.sum_coe_sort
        (Problem520.harperScheduledPrimeBlock y (start + j.val))
        (fun p ↦ harperRankinTwoHeightPrimeFluctuation
          p.1 a t s t (eta p))
    · exact Finset.sum_coe_sort
        (Problem520.harperScheduledPrimeBlock y (start + j.val))
        (fun p ↦ harperRankinTwoHeightPrimeFluctuation
          p.1 a t s s (eta p))

theorem map_harperRankinTwoHeightScheduledBlockVectors_eq_pi
    (y start n : ℕ) (a : ℝ) (ha : 0 ≤ a) (t s : ℝ) :
    Measure.map
        (fun eta : Problem520.HarperPrimeCube y ↦ fun j : Fin n ↦
          harperRankinTwoHeightPrimeBlockVector y
            (Problem520.harperScheduledPrimeBlock y (start + j.val))
            a t s eta)
        (harperRankinTwoHeightCubeLaw y a ha t s) =
      Measure.pi (fun j : Fin n ↦
        harperRankinTwoHeightPrimeBlockVectorLaw y
          (Problem520.harperScheduledPrimeBlock y (start + j.val))
          a ha t s) := by
  have hmeas : ∀ j : Fin n, Measurable
      (fun eta : Problem520.HarperPrimeCube y ↦
        harperRankinTwoHeightPrimeBlockVector y
          (Problem520.harperScheduledPrimeBlock y (start + j.val))
          a t s eta) := fun _j ↦ measurable_of_finite _
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun j ↦ (hmeas j).aemeasurable)).mp
      (iIndepFun_harperRankinTwoHeightScheduledBlockVectors
        y start n a ha t s)
  simpa only [harperRankinTwoHeightPrimeBlockVectorLaw] using h

theorem harperRankinTwoHeightCubeLaw_real_preimage_scheduledBlockVectors_eq_pi
    (y start n : ℕ) (a : ℝ) (ha : 0 ≤ a) (t s : ℝ)
    (A : Set (Fin n → ℝ × ℝ)) (hA : MeasurableSet A) :
    (harperRankinTwoHeightCubeLaw y a ha t s).real
        ((fun eta : Problem520.HarperPrimeCube y ↦ fun j : Fin n ↦
          harperRankinTwoHeightPrimeBlockVector y
            (Problem520.harperScheduledPrimeBlock y (start + j.val))
              a t s eta) ⁻¹' A) =
      (Measure.pi (fun j : Fin n ↦
        harperRankinTwoHeightPrimeBlockVectorLaw y
          (Problem520.harperScheduledPrimeBlock y (start + j.val))
            a ha t s)).real A := by
  let F : Problem520.HarperPrimeCube y → Fin n → ℝ × ℝ :=
    fun eta j ↦ harperRankinTwoHeightPrimeBlockVector y
      (Problem520.harperScheduledPrimeBlock y (start + j.val))
      a t s eta
  have hF : Measurable F :=
    measurable_pi_iff.mpr fun _j ↦ measurable_of_finite _
  have hmap := map_measureReal_apply
    (μ := harperRankinTwoHeightCubeLaw y a ha t s) hF hA
  rw [map_harperRankinTwoHeightScheduledBlockVectors_eq_pi] at hmap
  simpa only [F] using hmap.symm


end
end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateScheduleBlockWhiteGeometry.lean.
section

open Set Filter
open scoped Topology

namespace Erdos.Problem1144
noncomputable section



theorem candidateSchedulePoint_eq_white_translate
    (α κ T : ℝ) (k i : ℕ) (shift : ℝ) :
    candidateSchedulePoint α κ T k i shift =
      (α * candidateScheduleWhiteTime κ T + (i : ℝ) * (2 * Real.pi)) +
        (α * T + (k : ℝ) * candidateScheduleL κ T + shift -
          α * candidateScheduleWhiteTime κ T) := by
  unfold candidateSchedulePoint
  ring

private theorem rounded_length_le_width {κ T : ℝ} (hT : 0 ≤ T) :
    candidateScheduleL κ T ≤ candidateScheduleD κ T := by
  have hD : 0 ≤ candidateScheduleD κ T := div_nonneg hT (sq_nonneg _)
  have hf := Nat.floor_le (div_nonneg hD (by positivity : 0 ≤ 2 * Real.pi))
  exact (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hf




theorem candidateSchedule_eventually_block_white_geometry
    {α β κ : ℝ} (hκ : 0 < κ) (hαβ : α < β) :
    ∀ᶠ T : ℝ in atTop,
      ∀ k < candidateScheduleN α β κ T,
      ∀ shift ∈ Ioc (0 : ℝ) (2 * Real.pi),
      let t0 := α * T + (k : ℝ) * candidateScheduleL κ T + shift
      let b := t0 - α * candidateScheduleWhiteTime κ T
      ∀ i : Fin (candidateScheduleM κ T),
        candidateSchedulePoint α κ T k i shift =
            (α * candidateScheduleWhiteTime κ T + (i : ℝ) * (2 * Real.pi)) + b ∧
        candidateSchedulePoint α κ T k i shift ∈ Icc t0 (t0 + candidateScheduleD κ T) ∧
        candidateSchedulePoint α κ T k i shift ∈ Icc (α * T) (β * T) ∧
        α * candidateScheduleWhiteTime κ T + (i : ℝ) * (2 * Real.pi) ∈
          Icc (α * candidateScheduleWhiteTime κ T) (β * candidateScheduleWhiteTime κ T) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    candidateSchedule_translated_grid_mem_whiteTime_window hκ hαβ] with T hT hv
  intro k hk shift hs t0 b i
  refine ⟨candidateSchedulePoint_eq_white_translate α κ T k i shift, ?_, ?_, hv i⟩
  · have hstep0 : 0 ≤ (i : ℝ) * (2 * Real.pi) := by positivity
    have hi : (i : ℝ) ≤ (candidateScheduleM κ T : ℝ) := by
      exact_mod_cast i.isLt.le
    have hstep : (i : ℝ) * (2 * Real.pi) ≤ candidateScheduleD κ T :=
      (mul_le_mul_of_nonneg_right hi (by positivity)).trans (rounded_length_le_width hT)
    dsimp [candidateSchedulePoint, t0]
    constructor <;> linarith
  · exact Ioc_subset_Icc_self (candidate_grid_point_mem_window (by positivity)
      (candidateSchedule_cover hαβ.le hT) hk i.isLt hs)

end
end Erdos.Problem1144

end
