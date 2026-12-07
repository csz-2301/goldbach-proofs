import Conjectures.Erdos.P1144.Part18
import Conjectures.Erdos.P1144.Part16
import Conjectures.Erdos.P1144.Part19
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Conjectures.Erdos.P1144.Part17
import Conjectures.Erdos.P1144.Part20
import Conjectures.Erdos.P1144.Part09
import Conjectures.Erdos.P1144.Part01

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem520/HarperRestrictedVerticalSet.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem520












noncomputable def normalizedHarperEulerSetMass
    (y : Nat) (I : Set Real) (omega : Omega) : Real :=
  ∫ t in I, normalizedHarperEulerDensity y omega t



noncomputable def harperEulerSetEnergy
    (y : Nat) (I : Set Real) (omega : Omega) : Real :=
  (∫ t in I, harperEulerDensity y omega t) / Real.log (y : Real)

theorem harperEulerSetEnergy_eq_normalizer_mul_normalizedSetMass
    (y : Nat) (I : Set Real) (omega : Omega) :
    harperEulerSetEnergy y I omega =
      (primeEnergyNormalizer y / Real.log (y : Real)) *
        normalizedHarperEulerSetMass y I omega := by
  have hZ : primeEnergyNormalizer y ≠ 0 :=
    (primeEnergyNormalizer_pos y).ne'
  have hdensity :
      (fun t => harperEulerDensity y omega t) =
        fun t => primeEnergyNormalizer y *
          normalizedHarperEulerDensity y omega t := by
    funext t
    unfold normalizedHarperEulerDensity
    field_simp
  unfold harperEulerSetEnergy normalizedHarperEulerSetMass
  rw [hdensity, integral_const_mul]
  ring

theorem harperEulerSetEnergy_nonneg
    {y : Nat} (hy : 1 < y) {I : Set Real} (hI : MeasurableSet I)
    (omega : Omega) :
    0 ≤ harperEulerSetEnergy y I omega := by
  unfold harperEulerSetEnergy
  apply div_nonneg
  · exact setIntegral_nonneg hI fun t _ht =>
      harperEulerDensity_nonneg y omega t
  · exact (Real.log_pos (by exact_mod_cast hy)).le

theorem integrable_harperEulerDensity_prod_restrict
    (y : Nat) {I : Set Real} (hI : MeasurableSet I)
    (hIfinite : volume I ≠ ∞) :
    Integrable
      (fun w : Real × Omega => harperEulerDensity y w.2 w.1)
      ((volume.restrict I).prod μ) := by
  letI : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.2 hIfinite
  apply Integrable.of_bound
    (measurable_harperEulerDensity_joint y).aestronglyMeasurable
    (harperEulerDensityUniformBound y)
  exact ae_of_all _ fun w => by
    rw [Real.norm_eq_abs,
      abs_of_nonneg (harperEulerDensity_nonneg y w.2 w.1)]
    exact harperEulerDensity_le_uniformBound y w.2 w.1

theorem integrable_harperEulerSetEnergy
    (y : Nat) {I : Set Real} (hI : MeasurableSet I)
    (hIfinite : volume I ≠ ∞) :
    Integrable (harperEulerSetEnergy y I) μ := by
  let nu : Measure Real := volume.restrict I
  let F : Real × Omega -> Real := fun w =>
    harperEulerDensity y w.2 w.1
  have hF : Integrable F (nu.prod μ) := by
    simpa only [nu, F] using
      integrable_harperEulerDensity_prod_restrict y hI hIfinite
  have hinner : Integrable (fun omega => ∫ t, F (t, omega) ∂nu) μ :=
    hF.integral_prod_right
  exact hinner.div_const (Real.log (y : Real))




theorem integral_normalizedHarperEulerSetMass_restrict_le
    (y : Nat) {I : Set Real} (hI : MeasurableSet I)
    (hIfinite : volume I ≠ ∞)
    {G : Set Omega} (hG : MeasurableSet G)
    (A : Real -> Set (HarperPrimeCube y)) (H : Real)
    (hcontain : ∀ t ∈ I,
      G ⊆ harperPrimeRestriction y ⁻¹' A t)
    (hprob : ∀ t ∈ I,
      (harperTiltedCubeLaw y t).real (A t) ≤ H) :
    (∫ omega in G,
      normalizedHarperEulerSetMass y I omega ∂μ) ≤
      volume.real I * H := by
  let nu : Measure Real := volume.restrict I
  let F : Real × Omega -> Real := fun w =>
    normalizedHarperEulerDensity y w.2 w.1
  let S : Set (Real × Omega) := Set.univ ×ˢ G
  let FG : Real × Omega -> Real := S.indicator F
  have hF : Integrable F (nu.prod μ) := by
    have hEuler := integrable_harperEulerDensity_prod_restrict y hI hIfinite
    simpa only [F, nu, normalizedHarperEulerDensity] using
      hEuler.div_const (primeEnergyNormalizer y)
  have hS : MeasurableSet S :=
    MeasurableSet.prod (MeasurableSet.univ :
      MeasurableSet (Set.univ : Set Real)) hG
  have hFG : Integrable FG (nu.prod μ) := hF.indicator hS
  have hleft :
      (∫ omega, ∫ t, FG (t, omega) ∂nu ∂μ) =
        ∫ omega in G,
          normalizedHarperEulerSetMass y I omega ∂μ := by
    rw [← integral_indicator hG]
    apply integral_congr_ae
    exact ae_of_all μ fun omega => by
      by_cases homega : omega ∈ G
      · simp [FG, S, F, homega, normalizedHarperEulerSetMass, nu]
      · simp [FG, S, F, homega, normalizedHarperEulerSetMass, nu]
  have hright (t : Real) :
      (∫ omega, FG (t, omega) ∂μ) =
        ∫ omega in G, normalizedHarperEulerDensity y omega t ∂μ := by
    rw [← integral_indicator hG]
    apply integral_congr_ae
    exact ae_of_all μ fun omega => by
      by_cases homega : omega ∈ G
      · simp [FG, S, F, Set.indicator_of_mem, homega]
      · simp [FG, S, F, Set.indicator_of_notMem, homega]
  have hswap :
      (∫ omega, ∫ t, FG (t, omega) ∂nu ∂μ) =
        ∫ t, ∫ omega, FG (t, omega) ∂μ ∂nu :=
    (integral_prod_symm FG hFG).symm.trans (integral_prod FG hFG)
  have hfubini :
      (∫ omega in G,
          normalizedHarperEulerSetMass y I omega ∂μ) =
        ∫ t, (∫ omega in G,
          normalizedHarperEulerDensity y omega t ∂μ) ∂nu := by
    calc
      (∫ omega in G,
          normalizedHarperEulerSetMass y I omega ∂μ) =
          ∫ omega, ∫ t, FG (t, omega) ∂nu ∂μ := hleft.symm
      _ = ∫ t, ∫ omega, FG (t, omega) ∂μ ∂nu := hswap
      _ = ∫ t, (∫ omega in G,
          normalizedHarperEulerDensity y omega t ∂μ) ∂nu := by
        apply integral_congr_ae
        exact ae_of_all nu hright
  have hinner (t : Real) (ht : t ∈ I) :
      (∫ omega in G, normalizedHarperEulerDensity y omega t ∂μ) ≤ H := by
    have hint : IntegrableOn
        (fun omega => normalizedHarperEulerDensity y omega t)
        (harperPrimeRestriction y ⁻¹' A t) μ :=
      (integrable_normalizedHarperEulerDensity y t).integrableOn
    have hnonneg : 0 ≤ᵐ[μ.restrict
        (harperPrimeRestriction y ⁻¹' A t)]
        fun omega => normalizedHarperEulerDensity y omega t :=
      Eventually.of_forall fun omega =>
        normalizedHarperEulerDensity_nonneg y omega t
    have hsubset : G ≤ᶠ[ae μ]
        (harperPrimeRestriction y ⁻¹' A t) :=
      Eventually.of_forall fun omega homega => hcontain t ht homega
    calc
      (∫ omega in G,
          normalizedHarperEulerDensity y omega t ∂μ) ≤
          ∫ omega in harperPrimeRestriction y ⁻¹' A t,
            normalizedHarperEulerDensity y omega t ∂μ :=
        setIntegral_mono_set hint hnonneg hsubset
      _ = (harperTiltedCubeLaw y t).real (A t) :=
        (harperTiltedCubeLaw_real_apply_eq_omega y t (A t)).symm
      _ ≤ H := hprob t ht
  have houterInt : Integrable
      (fun t => ∫ omega in G,
        normalizedHarperEulerDensity y omega t ∂μ) nu := by
    have heq :
        (fun t => ∫ omega, FG (t, omega) ∂μ) =
          fun t => ∫ omega in G,
            normalizedHarperEulerDensity y omega t ∂μ := by
      funext t
      exact hright t
    rw [← heq]
    exact hFG.integral_prod_left
  have hbound : ∀ᵐ t ∂nu,
      (∫ omega in G,
        normalizedHarperEulerDensity y omega t ∂μ) ≤ H :=
    (ae_restrict_mem hI).mono fun t ht => hinner t ht
  have hconst : Integrable (fun _t : Real => H) nu := by
    exact (integrableOn_const (μ := volume) (s := I) (C := H) hIfinite)
  rw [hfubini]
  calc
    (∫ t, (∫ omega in G,
        normalizedHarperEulerDensity y omega t ∂μ) ∂nu) ≤
        ∫ _t, H ∂nu :=
      integral_mono_ae houterInt hconst hbound
    _ = volume.real I * H := by
      rw [integral_const]
      simp only [nu, measureReal_restrict_apply MeasurableSet.univ,
        Set.univ_inter, smul_eq_mul]


theorem integral_harperEulerSetEnergy_restrict_le_explicitMertens
    {y : Nat} (hy : 2 ≤ y) {I : Set Real} (hI : MeasurableSet I)
    (hIfinite : volume I ≠ ∞)
    {G : Set Omega} (hG : MeasurableSet G)
    (A : Real -> Set (HarperPrimeCube y)) (H : Real) (hH : 0 ≤ H)
    (hcontain : ∀ t ∈ I,
      G ⊆ harperPrimeRestriction y ⁻¹' A t)
    (hprob : ∀ t ∈ I,
      (harperTiltedCubeLaw y t).real (A t) ≤ H) :
    (∫ omega in G, harperEulerSetEnergy y I omega ∂μ) ≤
      harperExplicitMertensConstant * (volume.real I * H) := by
  have hlog : 0 < Real.log (y : Real) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < y by omega)
  have hcoeffNonneg :
      0 ≤ primeEnergyNormalizer y / Real.log (y : Real) :=
    div_nonneg (primeEnergyNormalizer_pos y).le hlog.le
  have hcoeff : primeEnergyNormalizer y / Real.log (y : Real) ≤
      harperExplicitMertensConstant := by
    apply (div_le_iff₀ hlog).2
    simpa only [harperExplicitMertensConstant] using
      primeEnergyNormalizer_le_mertensConstant_mul_log hy
  have hmass := integral_normalizedHarperEulerSetMass_restrict_le
    y hI hIfinite hG A H hcontain hprob
  have hvolNonneg : 0 ≤ volume.real I := measureReal_nonneg
  have henergy :
      (∫ omega in G, harperEulerSetEnergy y I omega ∂μ) =
        (primeEnergyNormalizer y / Real.log (y : Real)) *
          ∫ omega in G,
            normalizedHarperEulerSetMass y I omega ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all (μ.restrict G) fun omega =>
      harperEulerSetEnergy_eq_normalizer_mul_normalizedSetMass
        y I omega
  rw [henergy]
  calc
    (primeEnergyNormalizer y / Real.log (y : Real)) *
        (∫ omega in G,
          normalizedHarperEulerSetMass y I omega ∂μ) ≤
        (primeEnergyNormalizer y / Real.log (y : Real)) *
          (volume.real I * H) :=
      mul_le_mul_of_nonneg_left hmass hcoeffNonneg
    _ ≤ harperExplicitMertensConstant * (volume.real I * H) :=
      mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hvolNonneg hH)



theorem integral_harperEulerSetEnergy_le_explicitMertens_mul_volume
    {y : Nat} (hy : 2 ≤ y) {I : Set Real} (hI : MeasurableSet I)
    (hIfinite : volume I ≠ ∞) :
    (∫ omega, harperEulerSetEnergy y I omega ∂μ) ≤
      harperExplicitMertensConstant * volume.real I := by
  have h := integral_harperEulerSetEnergy_restrict_le_explicitMertens
    hy hI hIfinite (G := Set.univ) MeasurableSet.univ
    (fun _t => Set.univ) 1 (by norm_num)
    (fun _t _ht _omega _homega => Set.mem_univ _)
    (fun t _ht =>
      (probReal_univ :
        (harperTiltedCubeLaw y t).real Set.univ = 1).le)
  simpa only [Measure.restrict_univ, mul_one] using h



theorem integral_harperEulerSetEnergy_twoThird_le
    {y : Nat} (hy : 2 ≤ y) {I : Set Real} (hI : MeasurableSet I)
    (hIfinite : volume I ≠ ∞) :
    (∫ omega,
      harperEulerSetEnergy y I omega ^ harperTwoThird ∂μ) ≤
      (harperExplicitMertensConstant * volume.real I) ^
        harperTwoThird := by
  have hy1 : 1 < y := by omega
  have hZ := integrable_harperEulerSetEnergy y hI hIfinite
  have hnonneg : ∀ omega, 0 ≤ harperEulerSetEnergy y I omega :=
    harperEulerSetEnergy_nonneg hy1 hI
  have hJ := integral_rpow_twoThird_le_rpow_integral hZ hnonneg
  have hmean :=
    integral_harperEulerSetEnergy_le_explicitMertens_mul_volume
      hy hI hIfinite
  have hmean0 : 0 ≤ ∫ omega, harperEulerSetEnergy y I omega ∂μ :=
    integral_nonneg hnonneg
  exact hJ.trans (Real.rpow_le_rpow hmean0 hmean
    (by norm_num [harperTwoThird]))

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianLinear.lean.
section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators RealInnerProductSpace

namespace Erdos.Problem1144


noncomputable def candidateGaussianLinear {ι P : Type*} [Fintype ι] [Fintype P]
    (c : Matrix ι P ℝ) : EuclideanSpace ℝ P →L[ℝ] EuclideanSpace ℝ ι where
  toFun x := toLp 2 (fun i => ∑ p, c i p * x p)
  map_add' x y := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by ext i; simp [Finset.mul_sum, mul_left_comm]
  cont := Continuous.comp' (by fun_prop) (continuous_pi (by dsimp; fun_prop))

@[simp] theorem candidateGaussianLinear_apply {ι P : Type*} [Fintype ι] [Fintype P]
    (c : Matrix ι P ℝ) (x : EuclideanSpace ℝ P) (i : ι) :
    candidateGaussianLinear c x i = ∑ p, c i p * x p := rfl


theorem candidate_gaussian_linear_covariance {ι P : Type*} [Fintype ι] [Fintype P]
    [DecidableEq P] (c : Matrix ι P ℝ) (i j : ι) :
    cov[fun x => ∑ p, c i p * x p, fun x => ∑ p, c j p * x p;
      multivariateGaussian (0 : EuclideanSpace ℝ P) 1] = ∑ p, c i p * c j p := by
  have hi (p : P) := (candidate_gaussian_eval_memLp_two (Matrix.PosSemidef.one :
    (1 : Matrix P P ℝ).PosSemidef) p).const_mul (c i p)
  have hj (p : P) := (candidate_gaussian_eval_memLp_two (Matrix.PosSemidef.one :
    (1 : Matrix P P ℝ).PosSemidef) p).const_mul (c j p)
  rw [covariance_fun_sum_fun_sum hi hj]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_eval_multivariateGaussian Matrix.PosSemidef.one]
  simp [Matrix.one_apply, mul_ite]



theorem candidate_measurePreserving_gaussian_linear
    {ι P : Type*} [Fintype ι] [Fintype P] [DecidableEq ι] [DecidableEq P]
    (c : Matrix ι P ℝ) :
    MeasurePreserving (candidateGaussianLinear c)
      (multivariateGaussian (0 : EuclideanSpace ℝ P) 1)
      (multivariateGaussian 0 (c * cᴴ)) where
  measurable := by fun_prop
  map_eq := by
    apply IsGaussian.ext
    · simp only [id_eq, integral_id_multivariateGaussian]
      rw [ContinuousLinearMap.integral_id_map, integral_id_multivariateGaussian]
      · simp
      · exact IsGaussian.integrable_id
    rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov, covariance_map]
    · have he (i : ι) : (fun x => ⟪(EuclideanSpace.basisFun ι ℝ).toBasis i, x⟫) ∘
          candidateGaussianLinear c = fun x => ∑ p, c i p * x p := by
        ext x
        change ⟪EuclideanSpace.basisFun ι ℝ i, candidateGaussianLinear c x⟫ = _
        exact EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := ι) (candidateGaussianLinear c x) i
      simp_rw [he, candidate_gaussian_linear_covariance,
        covarianceBilin_multivariateGaussian (posSemidef_self_mul_conjTranspose c)]
      simp [Matrix.mul_apply]
    any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
    · fun_prop
    · exact IsGaussian.memLp_two_id



theorem candidate_finite_gram_eq_mul_conjTranspose
    {ι P : Type*} [Fintype P] [MeasurableSpace P] [MeasurableSingletonClass P]
    (c : Matrix ι P ℝ) :
    candidateWeightedGram (Measure.count : Measure P) c (fun _ => 1) = c * cᴴ := by
  ext i j
  simp [candidateWeightedGram, Matrix.mul_apply]



theorem candidate_measurePreserving_pi_gaussian_linear
    {ι P : Type*} [Fintype ι] [Fintype P] [DecidableEq ι] [DecidableEq P]
    (c : Matrix ι P ℝ) :
    MeasurePreserving (fun x : P → ℝ => toLp 2 (fun i => ∑ p, c i p * x p))
      (Measure.pi (fun _ : P => gaussianReal 0 1))
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) (c * cᴴ)) := by
  have hto : MeasurePreserving (toLp 2 : (P → ℝ) → EuclideanSpace ℝ P)
      (Measure.pi (fun _ : P => gaussianReal 0 1))
      (multivariateGaussian 0 (1 : Matrix P P ℝ)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [map_pi_eq_stdGaussian, multivariateGaussian_zero_one]
  exact (candidate_measurePreserving_gaussian_linear c).comp hto



theorem candidate_gaussian_bin_gram_eq
    {ι B : Type*} {P : B → Type*} [Fintype B] [∀ j, Fintype (P j)]
    (b : ι → B → ℝ) (w : (j : B) → P j → ℝ) (hw : ∀ j p, 0 ≤ w j p) :
    let c : Matrix ι (Sigma P) ℝ := fun i q => b i q.1 * Real.sqrt (w q.1 q.2)
    let d : Matrix ι B ℝ := fun i j => b i j * Real.sqrt (∑ p, w j p)
    c * cᴴ = d * dᴴ := by
  dsimp only
  apply Matrix.ext
  intro i k
  change (∑ q : Sigma P, (b i q.1 * Real.sqrt (w q.1 q.2)) *
      star (b k q.1 * Real.sqrt (w q.1 q.2))) =
    ∑ j : B, (b i j * Real.sqrt (∑ p, w j p)) *
      star (b k j * Real.sqrt (∑ p, w j p))
  simp only [star_trivial, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  have hmass : 0 ≤ ∑ p, w j p := Finset.sum_nonneg fun p _ => hw j p
  calc
    _ = ∑ p, b i j * b k j * w j p := by
      apply Finset.sum_congr rfl
      intro p _
      calc
        _ = b i j * b k j * (Real.sqrt (w j p)) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (hw j p)]
    _ = b i j * b k j * ∑ p, w j p := (Finset.mul_sum _ _ _).symm
    _ = _ := by
      calc
        _ = b i j * b k j * (Real.sqrt (∑ p, w j p)) ^ 2 := by rw [Real.sq_sqrt hmass]
        _ = _ := by ring

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianNormalization.lean.
section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace

namespace Erdos.Problem1144

noncomputable section


def candidateGaussianDiagonal {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι where
  toFun x := toLp 2 (fun i => r i * x i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' a x := by ext i; simp [mul_left_comm]
  cont := Continuous.comp' (by fun_prop) (continuous_pi (by dsimp; fun_prop))

@[simp] theorem candidateGaussianDiagonal_apply {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    candidateGaussianDiagonal r x i = r i * x i := rfl

theorem candidateCovarianceDiagonal_posSemidef {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (r : ι → ℝ) :
    (candidateCovarianceDiagonal r A).PosSemidef := by
  convert hA.mul_mul_conjTranspose_same (Matrix.diagonal r) using 1
  ext i j
  simp [candidateCovarianceDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]



theorem candidate_measurePreserving_gaussian_diagonal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (r : ι → ℝ) :
    MeasurePreserving (candidateGaussianDiagonal r) (multivariateGaussian 0 A)
      (multivariateGaussian 0 (candidateCovarianceDiagonal r A)) where
  measurable := by fun_prop
  map_eq := by
    apply IsGaussian.ext
    · simp only [id_eq, integral_id_multivariateGaussian]
      rw [ContinuousLinearMap.integral_id_map, integral_id_multivariateGaussian]
      · simp
      · exact IsGaussian.integrable_id
    rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j => ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov, covariance_map]
    · have he (i : ι) : (fun x => ⟪(EuclideanSpace.basisFun ι ℝ).toBasis i, x⟫) ∘
          candidateGaussianDiagonal r = fun x => r i * x i := by
        ext x
        change ⟪EuclideanSpace.basisFun ι ℝ i, candidateGaussianDiagonal r x⟫ = _
        exact EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := ι)
          (candidateGaussianDiagonal r x) i
      simp_rw [he, covariance_const_mul_left, covariance_const_mul_right,
        covariance_eval_multivariateGaussian hA,
        covarianceBilin_multivariateGaussian (candidateCovarianceDiagonal_posSemidef hA r)]
      simp [candidateCovarianceDiagonal, mul_assoc, mul_comm, mul_left_comm]
    any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
    · fun_prop
    · exact IsGaussian.memLp_two_id

end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateTranslationWhiteStep.lean.
section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144










noncomputable def candidateWhiteStepSecondMoment (t y x : ℝ) : ℝ :=
  ∫ ω, (harperCandidateLogProcess ω (t - x) / Real.sqrt x -
    harperCandidateLogProcess ω (t - y) / Real.sqrt y) ^ 2 ∂mu

theorem candidateWhiteStepSecondMoment_nonneg (t y x : ℝ) :
    0 ≤ candidateWhiteStepSecondMoment t y x := integral_nonneg fun _ ↦ sq_nonneg _

theorem measurable_candidateWhiteStepSquare (t y : ℝ) :
    Measurable (fun z : ℝ × Omega ↦
      (harperCandidateLogProcess z.2 (t - z.1) / Real.sqrt z.1 -
        harperCandidateLogProcess z.2 (t - y) / Real.sqrt y) ^ 2) := by
  have hvariable : Measurable (fun z : ℝ × Omega ↦
      harperCandidateLogProcess z.2 (t - z.1) / Real.sqrt z.1) :=
    (measurable_harperCandidateLogProcess.comp
      (measurable_snd.prodMk (measurable_const.sub measurable_fst))).div
        (Real.continuous_sqrt.measurable.comp measurable_fst)
  have hconstant : Measurable (fun z : ℝ × Omega ↦
      harperCandidateLogProcess z.2 (t - y) / Real.sqrt y) :=
    (measurable_harperCandidateLogProcess.comp
      (measurable_snd.prodMk measurable_const)).div_const _
  exact (hvariable.sub hconstant).pow_const 2

theorem measurable_candidateWhiteStepSecondMoment (t y : ℝ) :
    Measurable (candidateWhiteStepSecondMoment t y) :=
  (measurable_candidateWhiteStepSquare t y).stronglyMeasurable.integral_prod_right.measurable



theorem candidateWhiteStepSecondMoment_le_bin
    {t T z h L x : ℝ} (hT : 0 < T) (hTz : T ≤ z) (_hh : 0 ≤ h)
    (htL : t - z ≤ L) (hL : 0 ≤ L) (hx : x ∈ Icc z (z + h)) :
    candidateWhiteStepSecondMoment t (z + h) x ≤
      (4 / T) * candidateLogWindowSecondMoment (t - (z + h)) (t - z) +
        (h ^ 2 / T + 2 * h ^ 2 / T ^ 3) * (1 + L) := by
  have he := candidate_logCoefficient_difference_sq_le_window hT
    (hTz.trans hx.1) hx.2 (by linarith [hx.1] : (z + h) - x ≤ h)
    (le_refl (t - (z + h))) (by linarith [hx.2] : t - (z + h) ≤ t - x)
    (by linarith [hx.1] : t - x ≤ t - z) htL hL
  rw [show (t - z) - (t - (z + h)) = h by ring] at he
  exact he

theorem candidate_integrableOn_whiteStepSecondMoment
    {t T z h L : ℝ} (hT : 0 < T) (hTz : T ≤ z) (hh : 0 ≤ h)
    (htL : t - z ≤ L) (hL : 0 ≤ L) :
    IntegrableOn (candidateWhiteStepSecondMoment t (z + h)) (Ioc z (z + h)) := by
  refine (integrable_const (μ := volume.restrict (Ioc z (z + h)))
    ((4 / T) * candidateLogWindowSecondMoment (t - (z + h)) (t - z) +
      (h ^ 2 / T + 2 * h ^ 2 / T ^ 3) * (1 + L))).mono'
        (measurable_candidateWhiteStepSecondMoment t (z + h)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (candidateWhiteStepSecondMoment_nonneg _ _ _)]
  exact candidateWhiteStepSecondMoment_le_bin hT hTz hh htL hL ⟨hx.1.le, hx.2⟩


theorem candidate_integral_whiteStepSecondMoment_le_bin
    {t T z h L : ℝ} (hT : 0 < T) (hTz : T ≤ z) (hh : 0 ≤ h)
    (htL : t - z ≤ L) (hL : 0 ≤ L) :
    (∫ x in Ioc z (z + h), candidateWhiteStepSecondMoment t (z + h) x) ≤
      h * ((4 / T) * candidateLogWindowSecondMoment (t - (z + h)) (t - z) +
        (h ^ 2 / T + 2 * h ^ 2 / T ^ 3) * (1 + L)) := by
  have hi := integral_mono_ae (candidate_integrableOn_whiteStepSecondMoment hT hTz hh htL hL)
    (integrable_const (μ := volume.restrict (Ioc z (z + h)))
      ((4 / T) * candidateLogWindowSecondMoment (t - (z + h)) (t - z) +
        (h ^ 2 / T + 2 * h ^ 2 / T ^ 3) * (1 + L)))
    (show ∀ᵐ x ∂volume.restrict (Ioc z (z + h)),
      candidateWhiteStepSecondMoment t (z + h) x ≤ _ from by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact candidateWhiteStepSecondMoment_le_bin hT hTz hh htL hL ⟨hx.1.le, hx.2⟩)
  simpa only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
    Real.volume_real_Ioc_of_le (by linarith : z ≤ z + h), add_sub_cancel_left] using hi



theorem candidate_sum_integral_whiteStepSecondMoment_le
    {t T h L : ℝ} {n : ℕ} (hT : 0 < T) (hh : 0 ≤ h)
    (htL : t - T + h ≤ L) (hL : 0 ≤ L) :
    (∑ j ∈ Finset.range n, ∫ x in Ioc (T + (j : ℝ) * h) (T + (j : ℝ) * h + h),
      candidateWhiteStepSecondMoment t (T + (j : ℝ) * h + h) x) ≤
      (4 / T) * h * (1 + (n : ℝ) * h * Real.exp h) * (1 + L) +
        (h ^ 2 / T + 2 * h ^ 2 / T ^ 3) * ((n : ℝ) * h) * (1 + L) := by
  let a := t - T - (n : ℝ) * h
  let F : ℕ → ℝ := fun j ↦ candidateLogWindowSecondMoment
    (a + (j : ℝ) * h) (a + ((j + 1 : ℕ) : ℝ) * h)
  let I : ℕ → ℝ := fun j ↦ candidateLogWindowSecondMoment
    (t - (T + (j : ℝ) * h + h)) (t - (T + (j : ℝ) * h))
  let R := (h ^ 2 / T + 2 * h ^ 2 / T ^ 3) * (1 + L)
  have hbin (j : ℕ) :
      (∫ x in Ioc (T + (j : ℝ) * h) (T + (j : ℝ) * h + h),
        candidateWhiteStepSecondMoment t (T + (j : ℝ) * h + h) x) ≤
          h * ((4 / T) * I j + R) := by
    have hjh : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh
    exact candidate_integral_whiteStepSecondMoment_le_bin hT (by linarith) hh (by linarith) hL
  have hreflect : (∑ j ∈ Finset.range n, I j) = ∑ j ∈ Finset.range n, F j := by
    calc
      _ = ∑ j ∈ Finset.range n, F (n - 1 - j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjn : n - 1 - j + j + 1 = n := by have := Finset.mem_range.mp hj; omega
        have hjR : ((n - 1 - j : ℕ) : ℝ) + (j : ℝ) + 1 = (n : ℝ) := by
          exact_mod_cast hjn
        dsimp only [I, F]
        congr 1 <;> dsimp only [a] <;> push_cast <;> nlinarith
      _ = _ := Finset.sum_range_reflect F n
  have hcover : a + ((n + 1 : ℕ) : ℝ) * h ≤ L := by
    dsimp only [a]
    push_cast
    linarith
  have hd := candidate_sum_logWindowSecondMoment_le_mesh hh hL hcover
  have hd' : h * (∑ j ∈ Finset.range n, F j) ≤
      h * (1 + (n : ℝ) * h * Real.exp h) * (1 + L) := by
    simpa only [Nat.cast_one, one_mul] using hd
  have hsum := Finset.sum_le_sum (s := Finset.range n) (fun j _ ↦ hbin j)
  have heq : (∑ j ∈ Finset.range n, h * ((4 / T) * I j + R)) =
      (4 / T) * (h * ∑ j ∈ Finset.range n, F j) + R * ((n : ℝ) * h) := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, hreflect]
    ring
  rw [heq] at hsum
  have hm := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ 4 / T)
  dsimp only [R] at hsum
  nlinarith


theorem candidate_integrable_whiteStepSquare_product
    {t T z h L : ℝ} (hT : 0 < T) (hTz : T ≤ z) (hh : 0 ≤ h)
    (htL : t - z ≤ L) (hL : 0 ≤ L) :
    Integrable (fun q : ℝ × Omega ↦
      (harperCandidateLogProcess q.2 (t - q.1) / Real.sqrt q.1 -
        harperCandidateLogProcess q.2 (t - (z + h)) / Real.sqrt (z + h)) ^ 2)
      ((volume.restrict (Ioc z (z + h))).prod mu) := by
  apply (integrable_prod_iff
    (measurable_candidateWhiteStepSquare t (z + h)).aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun x ↦
      candidate_integrable_logCoefficient_difference_sq x (z + h) (t - x) (t - (z + h))
  · simp only [Real.norm_eq_abs, abs_pow, sq_abs]
    exact candidate_integrableOn_whiteStepSecondMoment hT hTz hh htL hL



theorem candidate_integral_whiteStepSquare_swap
    {t T z h L : ℝ} (hT : 0 < T) (hTz : T ≤ z) (hh : 0 ≤ h)
    (htL : t - z ≤ L) (hL : 0 ≤ L) :
    (∫ ω, (∫ x in Ioc z (z + h),
      (harperCandidateLogProcess ω (t - x) / Real.sqrt x -
        harperCandidateLogProcess ω (t - (z + h)) / Real.sqrt (z + h)) ^ 2) ∂mu) =
      ∫ x in Ioc z (z + h), candidateWhiteStepSecondMoment t (z + h) x := by
  exact (integral_integral_swap
    (candidate_integrable_whiteStepSquare_product hT hTz hh htL hL)).symm



theorem candidate_integral_sum_whiteStepSquare_le
    {t T h L : ℝ} {n : ℕ} (hT : 0 < T) (hh : 0 ≤ h)
    (htL : t - T + h ≤ L) (hL : 0 ≤ L) :
    (∫ ω, (∑ j ∈ Finset.range n,
      ∫ x in Ioc (T + (j : ℝ) * h) (T + (j : ℝ) * h + h),
        (harperCandidateLogProcess ω (t - x) / Real.sqrt x -
          harperCandidateLogProcess ω (t - (T + (j : ℝ) * h + h)) /
            Real.sqrt (T + (j : ℝ) * h + h)) ^ 2) ∂mu) ≤
      (4 / T) * h * (1 + (n : ℝ) * h * Real.exp h) * (1 + L) +
        (h ^ 2 / T + 2 * h ^ 2 / T ^ 3) * ((n : ℝ) * h) * (1 + L) := by
  have hTj (j : ℕ) : T ≤ T + (j : ℝ) * h :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh)
  have htj (j : ℕ) : t - (T + (j : ℝ) * h) ≤ L := by
    have hj := hTj j
    linarith
  rw [integral_finsetSum]
  · simp_rw [candidate_integral_whiteStepSquare_swap hT (hTj _) hh (htj _) hL]
    exact candidate_sum_integral_whiteStepSecondMoment_le hT hh htL hL
  · intro j _
    exact (candidate_integrable_whiteStepSquare_product
      hT (hTj j) hh (htj j) hL).integral_prod_right

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidatePrimeNormalization.lean.
section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144



theorem candidate_sqrt_mass_difference_sq_le {m d r : ℝ}
    (hm : 0 ≤ m) (hd : 0 < d) (hr : |m / d - 1| ≤ r) :
    (Real.sqrt m - Real.sqrt d) ^ 2 ≤ d * r ^ 2 := by
  have hr0 : 0 ≤ r := (abs_nonneg _).trans hr
  have hm2 := Real.sq_sqrt hm
  have hd2 := Real.sq_sqrt hd.le
  have hden : 0 < Real.sqrt m + Real.sqrt d :=
    (add_pos_of_nonneg_of_pos) (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hd)
  have hprod : (Real.sqrt m - Real.sqrt d) * (Real.sqrt m + Real.sqrt d) = m - d := by
    nlinarith
  have he : m - d = d * (m / d - 1) := by field_simp
  have hab : |m - d| ≤ d * r := by
    rw [he, abs_mul, abs_of_pos hd]
    exact mul_le_mul_of_nonneg_left hr hd.le
  have hs : |Real.sqrt m - Real.sqrt d| ≤ Real.sqrt d * r := by
    apply (mul_le_mul_iff_left₀ hden).mp
    rw [← abs_of_pos hden, ← abs_mul, hprod]
    calc
      _ ≤ d * r := hab
      _ ≤ (Real.sqrt d * r) * |Real.sqrt m + Real.sqrt d| := by
        rw [abs_of_pos hden]
        nlinarith [mul_nonneg (Real.sqrt_nonneg m) (mul_nonneg (Real.sqrt_nonneg d) hr0)]
  have hs2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
  simpa only [sq_abs, mul_pow, hd2] using hs2



theorem candidate_integral_logCoefficient_sq_le {T y u L : ℝ}
    (hT : 0 < T) (hTy : T ≤ y) (hL : 0 ≤ L) (hu : u ≤ L) :
    (∫ ω, (harperCandidateLogProcess ω u / Real.sqrt y) ^ 2 ∂mu) ≤ (1 + L) / T := by
  have hy : 0 < y := hT.trans_le hTy
  simp_rw [div_pow, integral_div, Real.sq_sqrt hy.le]
  have h := candidateLogSecondMoment_le_of_le hL hu
  exact div_le_div₀ (by positivity) h hT hTy



theorem candidate_prime_bin_mass_pos_of_relative_error {m d r : ℝ}
    (hd : 0 < d) (hr : r < 1) (hm : |m / d - 1| ≤ r) : 0 < m := by
  have hl := (abs_le.mp hm).1
  have hp : 0 < m / d := by linarith
  exact (div_pos_iff.mp hp).resolve_right (by intro h; linarith [h.2]) |>.1


end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/AbsoluteTail.lean.
section

open MeasureTheory Filter
open scoped ENNReal

namespace Erdos
namespace Problem1144











def clearCoordinatePrefix (n : ℕ) (omega : Omega) : Omega :=
  fun i => if i < n then false else omega i



def truePrefixCoordinates (n : ℕ) (omega : Omega) : Finset ℕ :=
  (Finset.range n).filter fun i => omega i




theorem f_freshSignFlip_singleton (p : ℕ) (omega : Omega) (m : ℕ) :
    f (freshSignFlip {p} omega) m =
      if p ∈ sfKernel m then -f omega m else f omega m := by
  classical
  rw [f, f]
  by_cases hp : p ∈ sfKernel m
  · rw [if_pos hp, ← Finset.mul_prod_erase (sfKernel m)
      (fun q => eps (freshSignFlip {p} omega) q) hp,
      eps_freshSignFlip_of_mem {p} omega (by simp)]
    have hrest :
        ∏ q ∈ (sfKernel m).erase p, eps (freshSignFlip {p} omega) q =
          ∏ q ∈ (sfKernel m).erase p, eps omega q := by
      apply Finset.prod_congr rfl
      intro q hq
      exact eps_freshSignFlip_of_notMem {p} omega
        (by simpa using Finset.ne_of_mem_erase hq)
    rw [hrest, ← Finset.mul_prod_erase (sfKernel m) (eps omega) hp]
    ring
  · rw [if_neg hp]
    apply Finset.prod_congr rfl
    intro q hq
    have hqp : q ≠ p := by
      intro h
      subst q
      exact hp hq
    exact eps_freshSignFlip_of_notMem {p} omega
      (by simpa using hqp)


theorem sum_dvd_div_eq_sum_Icc_div
    (g : ℕ → ℝ) (N p : ℕ) (hp : 0 < p) :
    (∑ n ∈ Finset.Icc 1 N,
      if p ∣ n then g (n / p) else 0) =
        ∑ m ∈ Finset.Icc 1 (N / p), g m := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_bij
    (fun n _hn => n / p)
    (fun n hn => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_Icc]
      have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn.1.1
      have hp_le_n : p ≤ n := Nat.le_of_dvd hn_pos hn.2
      exact ⟨Nat.succ_le_of_lt (Nat.div_pos hp_le_n hp),
        Nat.div_le_div_right hn.1.2⟩)
    (fun n₁ hn₁ n₂ hn₂ heq => by
      rw [Finset.mem_filter] at hn₁ hn₂
      have hmul₁ : p * (n₁ / p) = n₁ := Nat.mul_div_cancel' hn₁.2
      have hmul₂ : p * (n₂ / p) = n₂ := Nat.mul_div_cancel' hn₂.2
      calc
        n₁ = p * (n₁ / p) := hmul₁.symm
        _ = p * (n₂ / p) := congrArg (p * ·) heq
        _ = n₂ := hmul₂)
    (fun m hm => by
      rw [Finset.mem_Icc] at hm
      let n := p * m
      have hn_le : n ≤ N := by
        dsimp [n]
        simpa [mul_comm] using (Nat.le_div_iff_mul_le hp).mp hm.2
      have hn_pos : 0 < n := mul_pos hp (lt_of_lt_of_le zero_lt_one hm.1)
      refine ⟨n, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.succ_le_of_lt hn_pos, hn_le⟩, dvd_mul_right p m⟩
      · dsimp [n]
        exact Nat.mul_div_cancel_left m hp)
    (fun _n _hn => rfl)



theorem oneCoordinateFlip_coefficient_recurrence
    (p : ℕ) (hp : p.Prime) (omega : Omega) {n : ℕ} (hn : 0 < n) :
    f (freshSignFlip {p} omega) n + eps omega p *
        (if p ∣ n then f (freshSignFlip {p} omega) (n / p) else 0) =
      f omega n - eps omega p *
        (if p ∣ n then f omega (n / p) else 0) := by
  classical
  by_cases hpn : p ∣ n
  · have hp_le_n : p ≤ n := Nat.le_of_dvd hn hpn
    have hq_pos : 0 < n / p := Nat.div_pos hp_le_n hp.pos
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
    have hflip :
        f (freshSignFlip {p} omega) n =
          eps (freshSignFlip {p} omega) p *
            f (freshSignFlip {p} omega) (n / p) := by
      calc
        f (freshSignFlip {p} omega) n =
            f (freshSignFlip {p} omega) (p * (n / p)) :=
          congrArg (f (freshSignFlip {p} omega)) hmul.symm
        _ = _ := f_prime_mul (freshSignFlip {p} omega) hp hq_pos
    have horiginal :
        f omega n = eps omega p * f omega (n / p) := by
      calc
        f omega n = f omega (p * (n / p)) :=
          congrArg (f omega) hmul.symm
        _ = _ := f_prime_mul omega hp hq_pos
    have heps :
        eps (freshSignFlip {p} omega) p = -eps omega p :=
      eps_freshSignFlip_of_mem {p} omega (by simp)
    simp only [hpn, ↓reduceIte]
    rw [hflip, horiginal, heps]
    ring
  · have hpnotmem : p ∉ sfKernel n := not_mem_sfKernel_of_not_dvd hpn
    simp [hpn, f_freshSignFlip_singleton, hpnotmem]





def SqrtBoundedPartialSums (omega : Omega) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    |S omega N| ≤ C * Real.sqrt (N : ℝ)






@[simp] theorem freshSignFlip_freshSignFlip
    (s : Finset ℕ) (omega : Omega) :
    freshSignFlip s (freshSignFlip s omega) = omega := by
  funext p
  by_cases hp : p ∈ s <;> cases homega : omega p <;>
    simp [freshSignFlip, hp, homega]




theorem prime_of_mem_sfKernel {m p : ℕ} (hp : p ∈ sfKernel m) :
    p.Prime := by
  exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1


theorem f_freshSignFlip_singleton_of_not_prime
    (p : ℕ) (hp : ¬ p.Prime) (omega : Omega) (m : ℕ) :
    f (freshSignFlip {p} omega) m = f omega m := by
  rw [f_freshSignFlip_singleton, if_neg]
  exact fun hmem => hp (prime_of_mem_sfKernel hmem)




theorem freshSignFlip_insert_of_notMem
    (p : ℕ) (s : Finset ℕ) (hp : p ∉ s) (omega : Omega) :
    freshSignFlip (insert p s) omega =
      freshSignFlip {p} (freshSignFlip s omega) := by
  funext q
  by_cases hqp : q = p
  · subst q
    cases homega : omega p <;> simp [freshSignFlip, hp, homega]
  · by_cases hqs : q ∈ s <;>
      cases homega : omega q <;>
      simp [freshSignFlip, hqp, hqs, homega]






def absErdos1144Event : Set Omega :=
  {omega | absErdos1144Point omega}





structure AbsErdos1144MeasureZeroOne where
  measure_zero_or_one :
    mu absErdos1144Event = 0 ∨ mu absErdos1144Event = 1











structure PositiveProbabilityAbsBlockOmega where
  X : ℕ → ℕ
  Y : ℕ → ℕ
  M : ℕ → ℝ
  lower : ℝ≥0∞
  lower_ne_zero : lower ≠ 0
  X_tendsto : Tendsto X atTop atTop
  M_tendsto : Tendsto M atTop atTop
  prob_success :
    ∀ j, lower ≤ mu {omega : Omega | absBlockSuccess X Y M omega j}




theorem endpointAbsScreenFailureEvent_compl_subset_absBlockSuccess
    (lo hi : ℕ → ℕ) (M : ℕ → ℝ)
    (indexSet : ℕ → Finset ℕ) (a b : ℕ → ℕ → ℕ) (j : ℕ)
    (hendpoints :
      ∀ r, r ∈ indexSet j →
        a j r ∈ Finset.Icc (lo j) (hi j) ∧
          b j r ∈ Finset.Icc (lo j) (hi j)) :
    (endpointAbsScreenFailureEvent indexSet a b M j)ᶜ ⊆
      {omega : Omega | absBlockSuccess lo hi M omega j} := by
  rw [endpointAbsScreenFailureEvent_compl_eq_exists_pairSuccess]
  intro omega homega
  rcases homega with ⟨r, hr, hpair⟩
  rcases hendpoints r hr with ⟨ha, hb⟩
  exact endpointAbsPairSuccess_subset_absBlockSuccess
    lo hi M (a j r) (b j r) j ha hb hpair




structure PositiveProbabilityEndpointSeparationAbsScreenCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  M : ℕ → ℝ
  indexSet : ℕ → Finset ℕ
  a : ℕ → ℕ → ℕ
  b : ℕ → ℕ → ℕ
  lower : ℝ≥0∞
  lower_ne_zero : lower ≠ 0
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  endpoints_in_block :
    ∀ j r, r ∈ indexSet j →
      a j r ∈ Finset.Icc (lo j) (hi j) ∧
        b j r ∈ Finset.Icc (lo j) (hi j)
  prob_screen_success :
    ∀ j, lower ≤
      mu ((endpointAbsScreenFailureEvent indexSet a b M j)ᶜ)


noncomputable def positiveProbabilityAbsBlockOmega_of_endpointScreen
    (h : PositiveProbabilityEndpointSeparationAbsScreenCertificate) :
    PositiveProbabilityAbsBlockOmega where
  X := h.lo
  Y := h.hi
  M := h.M
  lower := h.lower
  lower_ne_zero := h.lower_ne_zero
  X_tendsto := h.lo_tendsto_atTop
  M_tendsto := h.M_tendsto_atTop
  prob_success := by
    intro j
    exact (h.prob_screen_success j).trans (measure_mono
      (endpointAbsScreenFailureEvent_compl_subset_absBlockSuccess
        h.lo h.hi h.M h.indexSet h.a h.b j
        (fun r hr => h.endpoints_in_block j r hr)))


end Problem1144
end Erdos

end
