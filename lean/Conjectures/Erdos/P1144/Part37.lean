import Conjectures.Erdos.P1144.Part36
import Conjectures.Erdos.P1144.Part24
import Conjectures.Erdos.P1144.Part30
import Conjectures.Erdos.P1144.Part14
import Conjectures.Erdos.P1144.Part29
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Conjectures.Erdos.P1144.MathlibCompat
import Conjectures.Erdos.P1144.Part28
import Conjectures.Erdos.P1144.Part34
import Conjectures.Erdos.P1144.Part35
import Conjectures.Erdos.P1144.Part31
import Conjectures.Erdos.P1144.Part16
import Conjectures.Erdos.P1144.Part27
import Mathlib.MeasureTheory.Integral.Prod

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperTwoHeightBlockIndependence.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section













theorem iIndepFun_harperTwoHeightScheduledBlockVectors
    (y start n : Nat) (t s : Real) :
    iIndepFun
      (fun j : Fin n ↦ fun eta : Problem520.HarperPrimeCube y ↦
        harperTwoHeightPrimeBlockVector y
          (Problem520.harperScheduledPrimeBlock y (start + j.val)) t s eta)
      (harperTwoHeightCubeLaw y t s) := by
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
      (harperTwoHeightCubeLaw y t s) :=
    (iIndepFun_harperTwoHeightCube_coordinates y t s).precomp hembed
  have hgroup : iIndepFun
      (fun j : Fin n ↦ fun eta : Problem520.HarperPrimeCube y ↦
        fun p : κ j ↦ eta p.1)
      (harperTwoHeightCubeLaw y t s) := by
    exact Problem520.iIndepFun_piCurry_of_iIndepFun
      (fun q : (j : Fin n) × κ j ↦
        fun eta : Problem520.HarperPrimeCube y ↦ eta (embed q))
      (fun _q ↦ measurable_of_finite _) hflat
  let blockVector : (j : Fin n) → (κ j → Bool) → Real × Real :=
    fun j z ↦
      (∑ p : κ j,
          harperTwoHeightPrimeFluctuation p.1.1 t s t (z p),
        ∑ p : κ j,
          harperTwoHeightPrimeFluctuation p.1.1 t s s (z p))
  have hcomp := hgroup.comp blockVector
    (fun _j ↦ measurable_of_finite _)
  apply hcomp.congr
  intro j
  exact ae_of_all (harperTwoHeightCubeLaw y t s) fun eta ↦ by
    unfold blockVector harperTwoHeightPrimeBlockVector
    change
      (∑ p : κ j,
          harperTwoHeightPrimeFluctuation p.1.1 t s t (eta p.1),
        ∑ p : κ j,
          harperTwoHeightPrimeFluctuation p.1.1 t s s (eta p.1)) =
      (∑ p ∈ Problem520.harperScheduledPrimeBlock y (start + j.val),
          harperTwoHeightPrimeFluctuation p.1 t s t (eta p),
        ∑ p ∈ Problem520.harperScheduledPrimeBlock y (start + j.val),
          harperTwoHeightPrimeFluctuation p.1 t s s (eta p))
    apply Prod.ext
    · exact Finset.sum_coe_sort
        (Problem520.harperScheduledPrimeBlock y (start + j.val))
        (fun p ↦ harperTwoHeightPrimeFluctuation p.1 t s t (eta p))
    · exact Finset.sum_coe_sort
        (Problem520.harperScheduledPrimeBlock y (start + j.val))
        (fun p ↦ harperTwoHeightPrimeFluctuation p.1 t s s (eta p))



theorem map_harperTwoHeightScheduledBlockVectors_eq_pi
    (y start n : Nat) (t s : Real) :
    Measure.map
        (fun eta : Problem520.HarperPrimeCube y ↦ fun j : Fin n ↦
          harperTwoHeightPrimeBlockVector y
            (Problem520.harperScheduledPrimeBlock y (start + j.val)) t s eta)
        (harperTwoHeightCubeLaw y t s) =
      Measure.pi (fun j : Fin n ↦
        harperTwoHeightPrimeBlockVectorLaw y
          (Problem520.harperScheduledPrimeBlock y (start + j.val)) t s) := by
  have hmeas : ∀ j : Fin n, Measurable
      (fun eta : Problem520.HarperPrimeCube y ↦
        harperTwoHeightPrimeBlockVector y
          (Problem520.harperScheduledPrimeBlock y (start + j.val)) t s eta) :=
    fun _j ↦ measurable_of_finite _
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun j ↦ (hmeas j).aemeasurable)).mp
      (iIndepFun_harperTwoHeightScheduledBlockVectors y start n t s)
  simpa only [harperTwoHeightPrimeBlockVectorLaw] using h



theorem harperTwoHeightCubeLaw_real_preimage_scheduledBlockVectors_eq_pi
    (y start n : Nat) (t s : Real)
    (A : Set (Fin n → Real × Real)) (hA : MeasurableSet A) :
    (harperTwoHeightCubeLaw y t s).real
        ((fun eta : Problem520.HarperPrimeCube y ↦ fun j : Fin n ↦
          harperTwoHeightPrimeBlockVector y
            (Problem520.harperScheduledPrimeBlock y (start + j.val))
              t s eta) ⁻¹' A) =
      (Measure.pi (fun j : Fin n ↦
        harperTwoHeightPrimeBlockVectorLaw y
          (Problem520.harperScheduledPrimeBlock y (start + j.val)) t s)).real
        A := by
  let F : Problem520.HarperPrimeCube y → Fin n → Real × Real :=
    fun eta j ↦
      harperTwoHeightPrimeBlockVector y
        (Problem520.harperScheduledPrimeBlock y (start + j.val)) t s eta
  have hF : Measurable F :=
    measurable_pi_iff.mpr fun _j ↦ measurable_of_finite _
  have hmap := map_measureReal_apply
    (μ := harperTwoHeightCubeLaw y t s)
    hF hA
  rw [map_harperTwoHeightScheduledBlockVectors_eq_pi] at hmap
  simpa only [F] using hmap.symm


end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceBarrierTailTilted.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144

noncomputable section





















end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceBarrierDeletionGaussian.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144

noncomputable section




theorem candidate_gaussianWalkTerminalNear_probability_le_unequal_thirds
    (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) (v : Fin (m + (n + m)) → ℝ≥0)
    (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (hlo : ∀ i, (1 / 4 : ℝ≥0) ≤ v i) (hhi : ∀ i, v i ≤ (1 / 2 : ℝ≥0)) :
    (Measure.pi (fun i : Fin (m + (n + m)) => gaussianReal 0 (v i))).real
      (gaussianWalkTerminalNearSet (m + (n + m)) x r) ≤
        8192 * (x + 2) * (r + 2) * r / (Real.sqrt (m : ℝ)) ^ 3 := by
  let V : ℝ≥0 := ∑ i : Fin n, v (Fin.natAdd m (Fin.castAdd m i))
  have hVnn : (m : ℝ≥0) * (1 / 4) ≤ V := by
    calc
      _ ≤ (n : ℝ≥0) * (1 / 4) := by exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (by positivity)
      _ = ∑ _i : Fin n, (1 / 4 : ℝ≥0) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hlo _
  have hVR : (m : ℝ) * (1 / 4) ≤ (V : ℝ) := by exact_mod_cast hVnn
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hVpos : (0 : ℝ) < V := by linarith
  have hv : V ≠ 0 := by exact_mod_cast hVpos.ne'
  have hsM : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hmR
  have hsV : 0 < Real.sqrt (V : ℝ) := Real.sqrt_pos.2 hVpos
  have hsqrt : Real.sqrt (m : ℝ) / 2 ≤ Real.sqrt (V : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, Real.sq_sqrt hmR.le]
    norm_num
    linarith
  have hquot : r / Real.sqrt (V : ℝ) ≤ 2 * r / Real.sqrt (m : ℝ) := by
    apply (div_le_div_iff₀ hsV hsM).2
    nlinarith [mul_le_mul_of_nonneg_left hsqrt hr]
  have h := candidate_gaussianWalkTerminalNear_probability_le_three_blocks
    m n m hm hm v hv x r hx hr hlo hhi
  calc
    _ ≤ (64 * (x + 2) / Real.sqrt (m : ℝ)) *
        (64 * (r + 2) / Real.sqrt (m : ℝ)) * (r / Real.sqrt (V : ℝ)) := h
    _ ≤ (64 * (x + 2) / Real.sqrt (m : ℝ)) *
        (64 * (r + 2) / Real.sqrt (m : ℝ)) * (2 * r / Real.sqrt (m : ℝ)) := by
      exact mul_le_mul_of_nonneg_left hquot (by positivity)
    _ = _ := by ring





theorem candidate_gaussianWalkTerminalNear_probability_le_all_lengths
    (n : ℕ) (hn : 3 ≤ n) (v : Fin n → ℝ≥0)
    (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (hlo : ∀ i, (1 / 4 : ℝ≥0) ≤ v i) (hhi : ∀ i, v i ≤ (1 / 2 : ℝ≥0)) :
    (Measure.pi (fun i : Fin n => gaussianReal 0 (v i))).real
      (gaussianWalkTerminalNearSet n x r) ≤
        8192 * (x + 2) * (r + 2) * r / (Real.sqrt ((n / 3 : ℕ) : ℝ)) ^ 3 := by
  let m := n / 3
  let k := n - (m + m)
  have hm : 0 < m := by dsimp [m]; omega
  have hmk : m ≤ k := by dsimp [m, k]; omega
  have heq : n = m + (k + m) := by dsimp [m, k]; omega
  have h : ∀ (N : ℕ) (hN : N = m + (k + m)) (w : Fin N → ℝ≥0),
      (∀ i, (1 / 4 : ℝ≥0) ≤ w i) → (∀ i, w i ≤ (1 / 2 : ℝ≥0)) →
      (Measure.pi (fun i : Fin N => gaussianReal 0 (w i))).real
        (gaussianWalkTerminalNearSet N x r) ≤
        8192 * (x + 2) * (r + 2) * r / (Real.sqrt (m : ℝ)) ^ 3 := by
    intro N hN w hwlo hwhi
    subst N
    exact candidate_gaussianWalkTerminalNear_probability_le_unequal_thirds
      m k hm hmk w x r hx hr hwlo hwhi
  exact h n heq v hlo hhi


private theorem partialSum_before_split (m q : ℕ) (hm : 0 < m)
    (ω : Fin (m + q) → ℝ) :
    Problem520.harperPathPartialSum ω ⟨m - 1, by omega⟩ =
      ∑ i, (harperFinSplit ω).1 i := by
  have heq : Finset.Iic (⟨m - 1, by omega⟩ : Fin (m + q)) =
      Finset.univ.map (Fin.castAddEmb q) := by
    ext i
    simp only [Finset.mem_Iic, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · intro hi
      have hiv : i.val < m := by
        have hi' : i.val ≤ m - 1 := Fin.le_iff_val_le_val.mp hi
        omega
      exact ⟨⟨i.val, hiv⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      apply Fin.le_iff_val_le_val.mpr
      simp only [Fin.castAddEmb_apply, Fin.val_castAdd]
      omega
  unfold Problem520.harperPathPartialSum
  rw [heq, Finset.sum_map]
  rfl




theorem candidate_gaussian_internalBarrier_probability_le
    (m q : ℕ) (hm : 3 ≤ m) (hq : 0 < q) (v : Fin (m + q) → ℝ≥0)
    (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (lower upper : Fin (m + q) → ℝ)
    (hupper : ∀ i, upper i ≤ x)
    (hpinch : ∀ i, i.val + 1 = m → x - r ≤ lower i)
    (hlo : ∀ i, (1 / 4 : ℝ≥0) ≤ v i) (hhi : ∀ i, v i ≤ (1 / 2 : ℝ≥0)) :
    (Measure.pi (fun i : Fin (m + q) => gaussianReal 0 (v i))).real
      (Problem520.harperPartialSumBarrierSet lower upper) ≤
        (8192 * (x + 2) * (r + 2) * r /
          (Real.sqrt ((m / 3 : ℕ) : ℝ)) ^ 3) *
        (64 * (r + 2) / Real.sqrt (q : ℝ)) := by
  let A := gaussianWalkTerminalNearSet m x r
  let B := Problem520.gaussianWalkSurvivalSet q r
  have hA : MeasurableSet A := measurableSet_gaussianWalkTerminalNearSet m hx
  have hB : MeasurableSet B := Problem520.measurableSet_gaussianWalkSurvivalSet q hr
  have hsubset : Problem520.harperPartialSumBarrierSet lower upper ⊆
      harperFinSplit ⁻¹' (A ×ˢ B) := by
    intro ω hω
    have hu : Problem520.gaussianWalkSurvives (m + q) x ω := by
      apply (gaussianWalkSurvives_iff_harperPathPartialSum_le _ _ _).2
      intro i
      exact ((Problem520.mem_harperPartialSumBarrierSet.mp hω i).2).trans (hupper i)
    have hp := (Problem520.mem_harperPartialSumBarrierSet.mp hω
      (⟨m - 1, by omega⟩ : Fin (m + q))).1
    have hlow := hpinch (⟨m - 1, by omega⟩ : Fin (m + q)) (by simp; omega)
    rw [partialSum_before_split m q (by omega) ω] at hp
    have hnear : x - (∑ i, (harperFinSplit ω).1 i) ≤ r := by linarith
    refine ⟨⟨?_, hnear⟩, ?_⟩
    · apply (gaussianWalkSurvives_iff_harperPathPartialSum_le m x _).2
      intro k
      have hmap : (Finset.Iic k).map (Fin.castAddEmb q) =
          Finset.Iic (Fin.castAdd q k) := by
        ext i
        simp only [Finset.mem_map, Finset.mem_Iic, Fin.castAddEmb_apply]
        constructor
        · rintro ⟨j, hj, rfl⟩
          exact_mod_cast hj
        · intro hi
          have hiv : i.val < m := lt_of_le_of_lt (by exact_mod_cast hi) k.isLt
          exact ⟨⟨i.val, hiv⟩, by exact_mod_cast hi, Fin.ext rfl⟩
      have hfull := (gaussianWalkSurvives_iff_harperPathPartialSum_le _ _ _).1 hu
        (Fin.castAdd q k)
      unfold Problem520.harperPathPartialSum at hfull ⊢
      rw [← hmap, Finset.sum_map] at hfull
      exact hfull
    · apply (gaussianWalkSurvives_iff_harperPathPartialSum_le q r _).2
      intro k
      exact ((gaussianWalkSurvives_iff_harperPathPartialSum_le _ _ _).1
        (gaussianWalkSurvives_snd_of_harperFinSplit x ω hu) k).trans hnear
  have hsplit := measurePreserving_harperFinSplit m q v
  have hmap := map_measureReal_apply
    (μ := Measure.pi fun i : Fin (m + q) => gaussianReal 0 (v i))
    hsplit.measurable (hA.prod hB)
  rw [hsplit.map_eq] at hmap
  refine (measureReal_mono hsubset).trans ?_
  rw [← hmap, measureReal_prod_prod]
  exact mul_le_mul
    (candidate_gaussianWalkTerminalNear_probability_le_all_lengths m hm
      (fun i => v (Fin.castAdd q i)) x r hx hr (fun i => hlo _) (fun i => hhi _))
    (Problem520.gaussianVarianceWalk_quarter_half_probability_le_fin q hq
      (fun i => v (Fin.natAdd m i)) hr (fun i => hlo _) (fun i => hhi _))
    (measureReal_nonneg) (by positivity)

end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperTwoHeightGaussianLaw.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Erdos
namespace Problem1144

noncomputable section












noncomputable def harperTwoHeightCenteredSignVariance
    (p : Nat) (hp : p.Prime) (t s : Real) : Real :=
  ∫ b, (Problem520.cubeSign b - harperTwoHeightTiltBias p t s) ^ (2 : Nat)
    ∂harperTwoHeightCoin p hp t s

theorem harperTwoHeightCenteredSignVariance_nonneg
    (p : Nat) (hp : p.Prime) (t s : Real) :
    0 ≤ harperTwoHeightCenteredSignVariance p hp t s := by
  unfold harperTwoHeightCenteredSignVariance
  exact integral_nonneg fun b ↦ sq_nonneg _


noncomputable def harperTwoHeightPrimeCoefficient (p : Nat) (u : Real) : Real :=
  Real.cos (u * Real.log (p : Real)) / Real.sqrt (p : Real)



noncomputable def harperTwoHeightPrimeCoefficientVector
    (p : Nat) (t s : Real) (i : Bool) : Real :=
  if i then harperTwoHeightPrimeCoefficient p s
  else harperTwoHeightPrimeCoefficient p t



noncomputable def harperTwoHeightBlockCovarianceMatrix
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) : Matrix Bool Bool Real :=
  ∑ p ∈ S,
    harperTwoHeightCenteredSignVariance p.1
        (Nat.prime_of_mem_primesBelow p.property) t s •
      Matrix.vecMulVec
        (harperTwoHeightPrimeCoefficientVector p.1 t s)
        (harperTwoHeightPrimeCoefficientVector p.1 t s)

theorem harperTwoHeightBlockCovarianceMatrix_posSemidef
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) :
    (harperTwoHeightBlockCovarianceMatrix y S t s).PosSemidef := by
  classical
  unfold harperTwoHeightBlockCovarianceMatrix
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact Matrix.PosSemidef.zero
  | @insert p S hp ih =>
      rw [Finset.sum_insert hp]
      exact ((Matrix.posSemidef_vecMulVec_self_star
        (harperTwoHeightPrimeCoefficientVector p.1 t s)).smul
          (harperTwoHeightCenteredSignVariance_nonneg p.1
            (Nat.prime_of_mem_primesBelow p.property) t s)).add ih



theorem harperTwoHeightProjectedPrimeVariance_eq
    (p : Nat) (hp : p.Prime) (t s v w : Real) :
    harperTwoHeightProjectedPrimeVariance p hp t s v w =
      harperTwoHeightCenteredSignVariance p hp t s *
        (v * harperTwoHeightPrimeCoefficient p t +
          w * harperTwoHeightPrimeCoefficient p s) ^ (2 : Nat) := by
  unfold harperTwoHeightProjectedPrimeVariance
    harperTwoHeightProjectedPrimeIncrement
    harperTwoHeightPrimeFluctuation
    harperTwoHeightPrimeCoefficient
    harperTwoHeightCenteredSignVariance
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact ae_of_all _ fun b ↦ by ring



theorem harperTwoHeightBlockCovarianceMatrix_quadratic
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s v w : Real) :
    let z : EuclideanSpace Real Bool :=
      toLp 2 (fun i : Bool ↦ if i then w else v)
    z ⬝ᵥ harperTwoHeightBlockCovarianceMatrix y S t s *ᵥ z =
      harperTwoHeightProjectedBlockVariance y S t s v w := by
  classical
  dsimp only
  unfold harperTwoHeightBlockCovarianceMatrix
    harperTwoHeightProjectedBlockVariance
  rw [Matrix.sum_mulVec, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro p hpS
  rw [harperTwoHeightProjectedPrimeVariance_eq]
  simp [dotProduct, mulVec, Matrix.vecMulVec,
    harperTwoHeightPrimeCoefficientVector]
  ring



noncomputable def harperTwoHeightGaussianEuclideanLaw
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) : Measure (EuclideanSpace Real Bool) :=
  multivariateGaussian 0 (harperTwoHeightBlockCovarianceMatrix y S t s)

instance harperTwoHeightGaussianEuclideanLaw_isProbabilityMeasure
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) :
    IsProbabilityMeasure (harperTwoHeightGaussianEuclideanLaw y S t s) := by
  unfold harperTwoHeightGaussianEuclideanLaw
  infer_instance



noncomputable def harperTwoHeightGaussianLaw
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) : Measure (Real × Real) :=
  Measure.map (fun x : EuclideanSpace Real Bool ↦ (x false, x true))
    (harperTwoHeightGaussianEuclideanLaw y S t s)

instance harperTwoHeightGaussianLaw_isProbabilityMeasure
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) :
    IsProbabilityMeasure (harperTwoHeightGaussianLaw y S t s) := by
  unfold harperTwoHeightGaussianLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem charFun_harperTwoHeightGaussianEuclideanLaw
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s v w : Real) :
    let z : EuclideanSpace Real Bool :=
      toLp 2 (fun i : Bool ↦ if i then w else v)
    charFun (harperTwoHeightGaussianEuclideanLaw y S t s) z =
      Complex.exp
        (-((harperTwoHeightProjectedBlockVariance y S t s v w / 2 :
          Real) : Complex)) := by
  dsimp only
  unfold harperTwoHeightGaussianEuclideanLaw
  rw [charFun_multivariateGaussian
    (harperTwoHeightBlockCovarianceMatrix_posSemidef y S t s)]
  rw [harperTwoHeightBlockCovarianceMatrix_quadratic]
  simp



theorem harperBivariateCharacteristic_harperTwoHeightGaussianLaw
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s v w : Real) :
    harperBivariateCharacteristic
        (harperTwoHeightGaussianLaw y S t s) (v, w) =
      Complex.exp
        (-((harperTwoHeightProjectedBlockVariance y S t s v w / 2 :
          Real) : Complex)) := by
  let z : EuclideanSpace Real Bool :=
    toLp 2 (fun i : Bool ↦ if i then w else v)
  calc
    harperBivariateCharacteristic
        (harperTwoHeightGaussianLaw y S t s) (v, w) =
        charFun (harperTwoHeightGaussianEuclideanLaw y S t s) z := by
      rw [harperBivariateCharacteristic, charFunDual_apply]
      unfold harperTwoHeightGaussianLaw
      rw [integral_map (by fun_prop) (by fun_prop), charFun_apply]
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by
        simp [z, harperTwoHeightProjection_apply, PiLp.inner_apply]
        congr 1
        ring
    _ = _ := charFun_harperTwoHeightGaussianEuclideanLaw y S t s v w


theorem harperBivariateCharacteristic_scheduledTwoHeightGaussianLaw
    (y j : Nat) (t s : Real) (z : Real × Real) :
    harperBivariateCharacteristic
        (harperTwoHeightGaussianLaw y
          (Problem520.harperScheduledPrimeBlock y j) t s) z =
      harperScheduledTwoHeightGaussianCharacteristic y j t s z := by
  rw [← Prod.eta z]
  exact harperBivariateCharacteristic_harperTwoHeightGaussianLaw
    y (Problem520.harperScheduledPrimeBlock y j) t s z.1 z.2




theorem abs_harperScheduledTwoHeightSmoothRectangle_sub_gaussianLaw_le
    (y j : Nat) (t s T a b c d : Real)
    (hT : 0 ≤ T)
    (hfrequency :
      4 * T ≤ Real.sqrt (Problem520.harperBlockEndpoint j : Real))
    (hidentity : HarperBivariateFejerRectangleIdentity
      (harperTwoHeightPrimeBlockVectorLaw y
        (Problem520.harperScheduledPrimeBlock y j) t s)
      (harperTwoHeightGaussianLaw y
        (Problem520.harperScheduledPrimeBlock y j) t s) T) :
    |harperBivariateSmoothRectangle
          (Problem520.harperFejerMeasureScaled T)
          (harperTwoHeightPrimeBlockVectorLaw y
            (Problem520.harperScheduledPrimeBlock y j) t s) a b c d -
        harperBivariateSmoothRectangle
          (Problem520.harperFejerMeasureScaled T)
          (harperTwoHeightGaussianLaw y
            (Problem520.harperScheduledPrimeBlock y j) t s) a b c d| ≤
      (2 * Real.pi)⁻¹ ^ (2 : Nat) * |b - a| * |d - c| *
        (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
          (512 * T ^ (5 : Nat) + 128 * T ^ (6 : Nat)) := by
  exact abs_harperScheduledTwoHeightSmoothRectangle_sub_gaussian_le
    y j t s
    (harperTwoHeightGaussianLaw y
      (Problem520.harperScheduledPrimeBlock y j) t s)
    T a b c d hT hfrequency
    (harperBivariateCharacteristic_scheduledTwoHeightGaussianLaw y j t s)
    hidentity

end
end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceBarrierDeletionEuler.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144

noncomputable section












def candidateEulerPrefixLog (y start n : ℕ) (t : ℝ)
    (η : Problem520.HarperPrimeCube y) : ℝ :=
  (1 / 2 : ℝ) * Real.log
    (∏ p ∈ Problem520.harperScheduledPrimeRangeFrom y start n,
      Problem520.harperCoordinateFactor p.1 t (η p)) - (n : ℝ) * Real.log 2




def candidateEulerInternalBarrierEvent (y start n j : ℕ) (t x r : ℝ) :
    Set (Problem520.HarperPrimeCube y) :=
  {η | (∀ k : Fin n, candidateEulerPrefixLog y start (k.val + 1) t η ≤ x) ∧
    x - r ≤ candidateEulerPrefixLog y start j t η}


theorem candidateEulerPrefixLog_eq (y start n : ℕ) (t : ℝ)
    (η : Problem520.HarperPrimeCube y) :
    candidateEulerPrefixLog y start n t η =
      Problem520.harperLogBlockSum y
        (Problem520.harperScheduledPrimeRangeFrom y start n) t η -
          (n : ℝ) * Real.log 2 := by
  unfold candidateEulerPrefixLog
  rw [Problem520.log_harperEulerBlockEnergy_eq_two_mul_logBlockSum]
  ring

private theorem taylorAllowance_le_one (start : ℕ) :
    (4 / 3 : ℝ) * (Real.sqrt (Problem520.harperBlockEndpoint start : ℝ))⁻¹ ≤ 1 := by
  have he : (16 : ℝ) ≤ Problem520.harperBlockEndpoint start := by
    exact_mod_cast Problem520.harperBlockEndpoint_ge_sixteen start
  have hs : (4 : ℝ) ≤ Real.sqrt (Problem520.harperBlockEndpoint start : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact Problem520.harperBlockEndpoint_ge_sixteen start
  have hpos : 0 < Real.sqrt (Problem520.harperBlockEndpoint start : ℝ) := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  linarith

private theorem prefixLog_close_of_drift (y start n : ℕ) (t D : ℝ)
    (hD : ∀ k : Fin n,
      |Problem520.harperLogMainBlockMean y
        (Problem520.harperScheduledPrimeRangeFrom y start (k.val + 1)) t t -
          ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤ D)
    (η : Problem520.HarperPrimeCube y) (k : Fin n) :
    |candidateEulerPrefixLog y start (k.val + 1) t η -
      Problem520.harperPathPartialSum
        (Problem520.harperScheduledCenteredBlockVectorVarying y start n t (fun _ => t) η) k| ≤
      D + 1 := by
  have hTaylor := (Problem520.abs_harperLogRangeFrom_sub_centered_add_mean_le
    y start (k.val + 1) t t η).trans (taylorAllowance_le_one start)
  rw [harper1144_centeredRangeFrom_eq_pathPartialSum y start n t η k] at hTaylor
  rw [candidateEulerPrefixLog_eq]
  have hd := hD k
  rw [abs_le] at hTaylor hd ⊢
  constructor <;> linarith [hTaylor.1, hTaylor.2, hd.1, hd.2]




theorem candidate_exists_eulerPrefixLog_centered_close :
    ∃ C ≥ 0, ∃ J : ℕ,
      (∀ M start n y : ℕ, J + Nat.clog 2 (M + 1) ≤ start →
        Problem520.harperBlockEndpoint (start + n) ≤ y →
        ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M →
        ∀ η : Problem520.HarperPrimeCube y, ∀ k : Fin n,
          |candidateEulerPrefixLog y start (k.val + 1) t η -
            Problem520.harperPathPartialSum
              (Problem520.harperScheduledCenteredBlockVectorVarying y start n t (fun _ => t) η) k| ≤ C) ∧
      (∀ d start n y : ℕ, J + d ≤ start →
        Problem520.harperBlockEndpoint (start + n) ≤ y →
        ∀ t : ℝ, (1 / 2 : ℝ) ^ (d + 1) < |t| → |t| ≤ (1 / 2 : ℝ) ^ d →
        ∀ η : Problem520.HarperPrimeCube y, ∀ k : Fin n,
          |candidateEulerPrefixLog y start (k.val + 1) t η -
            Problem520.harperPathPartialSum
              (Problem520.harperScheduledCenteredBlockVectorVarying y start n t (fun _ => t) η) k| ≤ C) := by
  obtain ⟨E, hE, D, hD, J, hnoncentral, hcentral⟩ :=
    Problem520.exists_harperScheduledMovingAndCentralVerticalCumulativeUniformConstants
  obtain ⟨Jclose, hclose⟩ := exists_harperScheduledVerticalCumulativeDrift_diagonal_close
  refine ⟨D + 9 / 64 + 1, by positivity, max J Jclose, ?_, ?_⟩
  · intro M start n y hstart hy t htlo hthi η k
    apply prefixLog_close_of_drift y start n t (D + 9 / 64) ?_ η k
    intro i
    have hd := (hnoncentral M start n y (by omega) hy t htlo hthi i).2
    have hc := hclose start n y (by omega) hy t i
    rw [abs_le] at hd hc ⊢
    constructor <;> linarith [hd.1, hd.2, hc.1, hc.2]
  · intro d start n y hstart hy t htlo hthi η k
    apply prefixLog_close_of_drift y start n t (D + 9 / 64) ?_ η k
    intro i
    have hd := (hcentral d start n y (by omega) hy t htlo hthi i).2
    have hc := hclose start n y (by omega) hy t i
    rw [abs_le] at hd hc ⊢
    constructor <;> linarith [hd.1, hd.2, hc.1, hc.2]




theorem candidateEulerPrefixLog_eq_full_density_ratio
    (y start n : ℕ) (hy : Problem520.harperBlockEndpoint (start + n) ≤ y)
    (ω : Problem520.Omega) (t : ℝ) :
    candidateEulerPrefixLog y start n t (Problem520.harperPrimeRestriction y ω) =
      (1 / 2 : ℝ) *
        (Real.log (Problem520.harperEulerDensity (Problem520.harperBlockEndpoint (start + n)) ω t) -
          Real.log (Problem520.harperEulerDensity (Problem520.harperBlockEndpoint start) ω t)) -
      (n : ℝ) * Real.log 2 := by
  classical
  let b := Problem520.harperBlockEndpoint start
  let c := Problem520.harperBlockEndpoint (start + n)
  have hbc : b ≤ c := Problem520.monotone_harperBlockEndpoint (by omega)
  let S : Finset (Problem520.HarperPrimeIndex y) := Finset.univ.filter (fun p => p.1 ≤ b)
  let T : Finset (Problem520.HarperPrimeIndex y) := Finset.univ.filter (fun p => p.1 ≤ c)
  have hST : S ⊆ T := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.trans hbc⟩
  have hrange : Problem520.harperScheduledPrimeRangeFrom y start n = T \ S := by
    ext p
    simp only [Problem520.mem_harperScheduledPrimeRangeFrom, T, S, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    exact and_comm
  have hfactor (p : Problem520.HarperPrimeIndex y) :
      Problem520.harperCoordinateFactor p.1 t (Problem520.harperPrimeRestriction y ω p) =
        Problem520.harperEulerFactor ω p.1 t := by
    cases hω : ω p.1 <;>
      simp [Problem520.harperCoordinateFactor, Problem520.harperEulerFactor,
        Problem520.harperPrimeRestriction, Problem520.ε, hω]
  have hprod : (∏ p ∈ Problem520.harperScheduledPrimeRangeFrom y start n,
      Problem520.harperCoordinateFactor p.1 t (Problem520.harperPrimeRestriction y ω p)) *
      Problem520.harperEulerDensity b ω t = Problem520.harperEulerDensity c ω t := by
    rw [candidate_eulerDensity_eq_primeCube_prefix y b (hbc.trans hy),
      candidate_eulerDensity_eq_primeCube_prefix y c hy, hrange]
    simpa only [hfactor] using
      (Finset.prod_sdiff (f := fun p : Problem520.HarperPrimeIndex y =>
        Problem520.harperEulerFactor ω p.1 t) hST)
  have hlog := congrArg Real.log hprod
  rw [Real.log_mul (Finset.prod_pos (fun p hp => by
    rw [hfactor]
    exact Problem520.harperEulerFactor_pos ω (Nat.prime_of_mem_primesBelow p.property) t)).ne'
    (Problem520.harperEulerDensity_pos b ω t).ne'] at hlog
  unfold candidateEulerPrefixLog
  change _ = (1 / 2 : ℝ) *
    (Real.log (Problem520.harperEulerDensity c ω t) -
      Real.log (Problem520.harperEulerDensity b ω t)) - (n : ℝ) * Real.log 2
  linarith

end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceBarrierDeletionTilted.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144

noncomputable section







theorem candidate_gaussianExpanded_internalBarrier_probability_le
    (start m q : ℕ) (hm : 3 ≤ m) (hq : 0 < q) (v : Fin (m + q) → ℝ≥0)
    (x r : ℝ) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (lower upper : Fin (m + q) → ℝ)
    (hupper : ∀ i, upper i ≤ x)
    (hpinch : ∀ i, i.val + 1 = m → x - r ≤ lower i)
    (hlo : ∀ i, (1 / 4 : ℝ≥0) ≤ v i) (hhi : ∀ i, v i ≤ (1 / 2 : ℝ≥0)) :
    (Measure.pi (fun i : Fin (m + q) => gaussianReal 0 (v i))).real
      (Problem520.harperExpandedPartialSumBarrierSet lower upper
        (Problem520.harperScheduledRelativeCellWidth start (m + q))) ≤
      (8192 * (x + 4) * (r + 6) * (r + 4) /
        (Real.sqrt ((m / 3 : ℕ) : ℝ)) ^ 3) *
      (64 * (r + 6) / Real.sqrt (q : ℝ)) := by
  have hwidth := Problem520.harperCumulativeScheduledRelativeCellWidth_le_two start (m + q)
  have h := candidate_gaussian_internalBarrier_probability_le m q hm hq v
    (x + 2) (r + 4) (by linarith) (by linarith)
    (fun i => lower i - Problem520.harperCumulativeCellWidth
      (Problem520.harperScheduledRelativeCellWidth start (m + q)) i)
    (fun i => upper i + Problem520.harperCumulativeCellWidth
      (Problem520.harperScheduledRelativeCellWidth start (m + q)) i)
    (fun i => by linarith [hupper i, hwidth i])
    (fun i hi => by linarith [hpinch i hi, hwidth i]) hlo hhi
  convert h using 1 <;> congr 1 <;> ring




theorem candidate_exists_centralBand_tilted_internalBarrier_probability_le :
    ∃ J : ℕ, ∀ d start : ℕ, J + d ≤ start → ∀ m q : ℕ, 3 ≤ m → 0 < q → ∀ y : ℕ,
      Problem520.harperBlockEndpoint (start + (m + q)) ≤ y →
      ∀ t : ℝ, (1 / 2 : ℝ) ^ (d + 1) < |t| → |t| ≤ (1 / 2 : ℝ) ^ d →
      ∀ u : Fin (m + q) → ℝ,
      (∀ i, |u i - t| * Real.log
        (Problem520.harperBlockEndpoint (start + i.val + 1) : ℝ) ≤ (1 / 64 : ℝ)) →
      ∀ x r : ℝ, 0 ≤ x → 0 ≤ r → ∀ lower upper : Fin (m + q) → ℝ,
      (∀ i, upper i ≤ x) →
      (∀ i, i.val + 1 = m → x - r ≤ lower i) →
      (Problem520.harperTiltedCubeLaw y t).real
        ((Problem520.harperScheduledCenteredBlockVectorVarying y start (m + q) t u) ⁻¹'
          Problem520.harperPartialSumBarrierSet lower upper) ≤
        Real.exp 2 * (8192 * (x + 4) * (r + 6) * (r + 4) /
          (Real.sqrt ((m / 3 : ℕ) : ℝ)) ^ 3 * (64 * (r + 6) / Real.sqrt (q : ℝ))) + 64 * (1 / 2 : ℝ) ^ start := by
  obtain ⟨Jc, hJc⟩ :=
    Problem520.exists_harperScheduledCentralBandModerateBoxBarrierProbability_le_exp_two_mul_gaussian
  obtain ⟨Jv, hJv⟩ := Problem520.exists_harperScheduledCentralBandVarianceVector_quarter_half
  refine ⟨max 8 (max Jc Jv), ?_⟩
  intro d start hstart m q hm hq y hy t htlo hthi u hu x r hx hr lower upper hupper hterminal
  have hc : Jc + d ≤ start := by omega
  have hv : Jv + d ≤ start := by omega
  have h8 : 8 ≤ start := by omega
  let N := m + q
  let path := Problem520.harperScheduledCenteredBlockVectorVarying y start N t u
  let barrier := Problem520.harperPartialSumBarrierSet lower upper
  let box := Problem520.harperCoordinateBox (Problem520.harperScheduledModerateRadius start N)
  let V := Problem520.harperScheduledOffDiagonalGaussianVariance y start N t u
  let b := (8192 * (x + 4) * (r + 6) * (r + 4) / (Real.sqrt ((m / 3 : ℕ) : ℝ)) ^ 3) * (64 * (r + 6) / Real.sqrt (q : ℝ))
  have hvar := hJv d start hv N y hy t htlo hthi u hu
  have hgauss :
      (Measure.pi (fun i : Fin N => Problem520.harperGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t (u i))).real
        (Problem520.harperExpandedPartialSumBarrierSet lower upper
          (Problem520.harperScheduledRelativeCellWidth start N)) ≤ b := by
    apply candidate_gaussianExpanded_internalBarrier_probability_le start m q hm hq V x r hx hr
      lower upper hupper hterminal
    · intro i
      exact_mod_cast (hvar i).1.le
    · intro i
      exact_mod_cast (hvar i).2.le
  have hmod : (Problem520.harperTiltedCubeLaw y t).real
      (path ⁻¹' (barrier ∩ box)) ≤ Real.exp 2 * b := by
    rw [Problem520.harperTiltedCubeLaw_real_preimage_centeredBlockVectorVarying_eq_pi
      y start N t u (barrier ∩ box)
      ((Problem520.measurableSet_harperPartialSumBarrierSet lower upper).inter
        (Problem520.measurableSet_harperCoordinateBox _))]
    exact (hJc d start hc N y hy t htlo hthi u hu lower upper).trans
      (mul_le_mul_of_nonneg_left hgauss (Real.exp_pos 2).le)
  have htail := Problem520.harperTiltedCubeLaw_real_preimage_moderateBox_compl_le
    t u h8 (fun i => (hvar i).2.le)
  have hsubset : path ⁻¹' barrier ⊆ path ⁻¹' (barrier ∩ box) ∪ path ⁻¹' boxᶜ := by
    intro η hη
    by_cases hbox : path η ∈ box
    · exact Or.inl ⟨hη, hbox⟩
    · exact Or.inr hbox
  calc
    _ ≤ (Problem520.harperTiltedCubeLaw y t).real
        (path ⁻¹' (barrier ∩ box) ∪ path ⁻¹' boxᶜ) := measureReal_mono hsubset
    _ ≤ (Problem520.harperTiltedCubeLaw y t).real (path ⁻¹' (barrier ∩ box)) +
        (Problem520.harperTiltedCubeLaw y t).real (path ⁻¹' boxᶜ) := measureReal_union_le _ _
    _ ≤ _ := add_le_add hmod htail


end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperTwoHeightCovariance.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Matrix Filter Topology
open scoped BigOperators

namespace Erdos
namespace Problem1144

noncomputable section













theorem harperTwoHeightCenteredSignVariance_eq_one_sub_sq
    (p : Nat) (hp : p.Prime) (t s : Real) :
    harperTwoHeightCenteredSignVariance p hp t s =
      1 - harperTwoHeightTiltBias p t s ^ (2 : Nat) := by
  unfold harperTwoHeightCenteredSignVariance
  rw [integral_harperTwoHeightCoin]
  have hsum := harperTwoHeightCoinWeight_false_add_true hp t s
  unfold harperTwoHeightTiltBias
  simp only [Problem520.cubeSign, Bool.false_eq_true, if_false, if_true]
  nlinarith

theorem harperTwoHeightCenteredSignVariance_le_one
    (p : Nat) (hp : p.Prime) (t s : Real) :
    harperTwoHeightCenteredSignVariance p hp t s ≤ 1 := by
  rw [harperTwoHeightCenteredSignVariance_eq_one_sub_sq]
  exact sub_le_self _ (sq_nonneg _)




theorem abs_harperTwoHeightTiltBias_le_sixteen_inv_sqrt
    {p : Nat} (hp : p.Prime) (hp16 : 16 ≤ p) (t s : Real) :
    |harperTwoHeightTiltBias p t s| ≤
      16 * (Real.sqrt (p : Real))⁻¹ := by
  let x : Real := p
  let A : Real := 1 + x⁻¹
  let M : Real := harperTwoHeightPrimeNormalizer p t s
  let ct : Real := Real.cos (t * Real.log x)
  let cs : Real := Real.cos (s * Real.log x)
  have hx : 0 < x := by dsimp [x]; exact_mod_cast hp.pos
  have hx16 : (16 : Real) ≤ x := by dsimp [x]; exact_mod_cast hp16
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hinv0 : 0 ≤ x⁻¹ := by positivity
  have hinv16 : x⁻¹ ≤ (1 / 16 : Real) := by
    have h := one_div_le_one_div_of_le
      (a := (16 : Real)) (b := x) (by norm_num) hx16
    simpa only [one_div] using h
  have hA0 : 0 < A := by dsimp [A]; positivity
  have hAone : 1 ≤ A := by dsimp [A]; linarith
  have hAtwo : A ≤ 2 := by dsimp [A]; linarith
  have hctcs : -1 ≤ ct * cs := by
    have habs : |ct * cs| ≤ 1 := by
      calc
        |ct * cs| = |ct| * |cs| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _)
          (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    exact (abs_le.mp habs).1
  have hMformula : M = A ^ (2 : Nat) + 4 * ct * cs * x⁻¹ := by
    dsimp only [M]
    rw [harperTwoHeightPrimeNormalizer_eq_correlation hp]
  have hcross : -(4 * x⁻¹) ≤ 4 * ct * cs * x⁻¹ := by
    have := mul_le_mul_of_nonneg_right hctcs hinv0
    nlinarith
  have hMlower : (3 / 4 : Real) ≤ M := by
    rw [hMformula]
    have hAsq : 1 ≤ A ^ (2 : Nat) := by nlinarith
    nlinarith
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) hMlower
  have hsum :
      |2 * ct / Real.sqrt x + 2 * cs / Real.sqrt x| ≤
        4 * (Real.sqrt x)⁻¹ := by
    have hct : |2 * ct / Real.sqrt x| ≤
        2 * (Real.sqrt x)⁻¹ := by
      calc
        |2 * ct / Real.sqrt x| = |2 * ct| / Real.sqrt x := by
          rw [abs_div, abs_of_pos hsqrt]
        _ ≤ 2 / Real.sqrt x := by
          apply div_le_div_of_nonneg_right _ hsqrt.le
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Real) ≤ 2)]
          nlinarith [Real.abs_cos_le_one (t * Real.log x)]
        _ = 2 * (Real.sqrt x)⁻¹ := by rw [div_eq_mul_inv]
    have hcs : |2 * cs / Real.sqrt x| ≤
        2 * (Real.sqrt x)⁻¹ := by
      calc
        |2 * cs / Real.sqrt x| = |2 * cs| / Real.sqrt x := by
          rw [abs_div, abs_of_pos hsqrt]
        _ ≤ 2 / Real.sqrt x := by
          apply div_le_div_of_nonneg_right _ hsqrt.le
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Real) ≤ 2)]
          nlinarith [Real.abs_cos_le_one (s * Real.log x)]
        _ = 2 * (Real.sqrt x)⁻¹ := by rw [div_eq_mul_inv]
    calc
      |2 * ct / Real.sqrt x + 2 * cs / Real.sqrt x| ≤
          |2 * ct / Real.sqrt x| + |2 * cs / Real.sqrt x| :=
        abs_add_le _ _
      _ ≤ 2 * (Real.sqrt x)⁻¹ + 2 * (Real.sqrt x)⁻¹ :=
        (add_le_add) hct hcs
      _ = 4 * (Real.sqrt x)⁻¹ := by ring
  have hnum :
      |A * (2 * ct / Real.sqrt x + 2 * cs / Real.sqrt x)| ≤
        8 * (Real.sqrt x)⁻¹ := by
    rw [abs_mul, abs_of_pos hA0]
    calc
      A * |2 * ct / Real.sqrt x + 2 * cs / Real.sqrt x| ≤
          A * (4 * (Real.sqrt x)⁻¹) :=
        mul_le_mul_of_nonneg_left hsum hA0.le
      _ ≤ 2 * (4 * (Real.sqrt x)⁻¹) :=
        mul_le_mul_of_nonneg_right hAtwo (by positivity)
      _ = 8 * (Real.sqrt x)⁻¹ := by ring
  rw [harperTwoHeightTiltBias_eq hp]
  change |A * (2 * ct / Real.sqrt x + 2 * cs / Real.sqrt x) / M| ≤ _
  rw [abs_div, abs_of_pos hM]
  apply (div_le_iff₀ hM).2
  have hinvsqrt : 0 ≤ (Real.sqrt x)⁻¹ := by positivity
  calc
    |A * (2 * ct / Real.sqrt x + 2 * cs / Real.sqrt x)| ≤
        8 * (Real.sqrt x)⁻¹ := hnum
    _ ≤ (16 * (Real.sqrt x)⁻¹) * M := by nlinarith

theorem harperTwoHeightTiltBias_sq_le_twoFiftySix_inv
    {p : Nat} (hp : p.Prime) (hp16 : 16 ≤ p) (t s : Real) :
    harperTwoHeightTiltBias p t s ^ (2 : Nat) ≤
      256 * (p : Real)⁻¹ := by
  have habs := abs_harperTwoHeightTiltBias_le_sixteen_inv_sqrt
    hp hp16 t s
  have hsqrt0 : 0 ≤ Real.sqrt (p : Real) := Real.sqrt_nonneg _
  have hsqrtSq : Real.sqrt (p : Real) ^ (2 : Nat) = (p : Real) :=
    Real.sq_sqrt (by exact_mod_cast hp.pos.le)
  have hsq := pow_le_pow_left₀ (abs_nonneg _)
    (by simpa using habs) 2
  rw [sq_abs] at hsq
  calc
    harperTwoHeightTiltBias p t s ^ (2 : Nat) ≤
        (16 * (Real.sqrt (p : Real))⁻¹) ^ (2 : Nat) := hsq
    _ = 256 * (p : Real)⁻¹ := by
      rw [mul_pow, inv_pow, hsqrtSq]
      norm_num



noncomputable def harperTwoHeightBlockCoordinateCovariance
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s u v : Real) : Real :=
  ∑ p ∈ S,
    harperTwoHeightCenteredSignVariance p.1
        (Nat.prime_of_mem_primesBelow p.property) t s *
      harperTwoHeightPrimeCoefficient p.1 u *
      harperTwoHeightPrimeCoefficient p.1 v

theorem harperTwoHeightBlockCovarianceMatrix_apply
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s : Real) (i k : Bool) :
    harperTwoHeightBlockCovarianceMatrix y S t s i k =
      harperTwoHeightBlockCoordinateCovariance y S t s
        (if i then s else t) (if k then s else t) := by
  classical
  unfold harperTwoHeightBlockCovarianceMatrix
    harperTwoHeightBlockCoordinateCovariance
    harperTwoHeightPrimeCoefficientVector
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro p hpS
  cases i <;> cases k <;> simp [Matrix.vecMulVec, mul_assoc]



theorem harperTwoHeightProjectedBlockVariance_eq_coordinateCovariance
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s v w : Real) :
    harperTwoHeightProjectedBlockVariance y S t s v w =
      v ^ (2 : Nat) *
          harperTwoHeightBlockCoordinateCovariance y S t s t t +
        2 * v * w *
          harperTwoHeightBlockCoordinateCovariance y S t s t s +
        w ^ (2 : Nat) *
          harperTwoHeightBlockCoordinateCovariance y S t s s s := by
  classical
  unfold harperTwoHeightProjectedBlockVariance
    harperTwoHeightBlockCoordinateCovariance
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hpS
  rw [harperTwoHeightProjectedPrimeVariance_eq]
  ring




theorem harperTwoHeightProjectedBlockVariance_ge_eighth_of_marginals_covariance
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s v w : Real)
    (ht : (1 / 4 : Real) ≤
      harperTwoHeightBlockCoordinateCovariance y S t s t t)
    (hs : (1 / 4 : Real) ≤
      harperTwoHeightBlockCoordinateCovariance y S t s s s)
    (hcov : |harperTwoHeightBlockCoordinateCovariance y S t s t s| ≤
      (1 / 8 : Real)) :
    (1 / 8 : Real) * (v ^ (2 : Nat) + w ^ (2 : Nat)) ≤
      harperTwoHeightProjectedBlockVariance y S t s v w := by
  let q := harperTwoHeightBlockCoordinateCovariance y S t s t s
  have hamgm : 2 * |v| * |w| ≤ v ^ (2 : Nat) + w ^ (2 : Nat) := by
    nlinarith [sq_nonneg (|v| - |w|), sq_abs v, sq_abs w]
  have hcrossAbs : |2 * v * w * q| ≤
      (1 / 8 : Real) * (v ^ (2 : Nat) + w ^ (2 : Nat)) := by
    calc
      |2 * v * w * q| = (2 * |v| * |w|) * |q| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : Real) < 2)]
      _ ≤ (2 * |v| * |w|) * (1 / 8 : Real) := by
        gcongr
      _ ≤ (v ^ (2 : Nat) + w ^ (2 : Nat)) * (1 / 8 : Real) := by
        gcongr
      _ = (1 / 8 : Real) * (v ^ (2 : Nat) + w ^ (2 : Nat)) := by ring
  have hcross := neg_le_of_abs_le hcrossAbs
  have ht' : (1 / 4 : Real) * v ^ (2 : Nat) ≤
      v ^ (2 : Nat) *
        harperTwoHeightBlockCoordinateCovariance y S t s t t := by
    nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg v)]
  have hs' : (1 / 4 : Real) * w ^ (2 : Nat) ≤
      w ^ (2 : Nat) *
        harperTwoHeightBlockCoordinateCovariance y S t s s s := by
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg w)]
  rw [harperTwoHeightProjectedBlockVariance_eq_coordinateCovariance]
  dsimp only [q] at hcross
  nlinarith

theorem harperTwoHeightPrimeCoefficient_mul
    {p : Nat} (hp : 0 < p) (u v : Real) :
    harperTwoHeightPrimeCoefficient p u *
        harperTwoHeightPrimeCoefficient p v =
      Real.cos (u * Real.log (p : Real)) *
        Real.cos (v * Real.log (p : Real)) * (p : Real)⁻¹ := by
  have hpR : (0 : Real) < p := by exact_mod_cast hp
  have hsqrtSq : Real.sqrt (p : Real) ^ (2 : Nat) = (p : Real) :=
    Real.sq_sqrt hpR.le
  unfold harperTwoHeightPrimeCoefficient
  field_simp [(Real.sqrt_pos.2 hpR).ne']
  rw [hsqrtSq]
  ring



theorem abs_harperTwoHeightPrimeCoordinateCovariance_sub_cosine_le
    {p : Nat} (hp : p.Prime) (hp16 : 16 ≤ p)
    (t s u v : Real) :
    |harperTwoHeightCenteredSignVariance p hp t s *
          harperTwoHeightPrimeCoefficient p u *
          harperTwoHeightPrimeCoefficient p v -
        Real.cos (u * Real.log (p : Real)) *
          Real.cos (v * Real.log (p : Real)) * (p : Real)⁻¹| ≤
      256 * (p : Real)⁻¹ ^ (2 : Nat) := by
  have hpR : (0 : Real) < p := by exact_mod_cast hp.pos
  rw [harperTwoHeightCenteredSignVariance_eq_one_sub_sq, mul_assoc,
    harperTwoHeightPrimeCoefficient_mul hp.pos]
  let q := harperTwoHeightTiltBias p t s
  let c := Real.cos (u * Real.log (p : Real)) *
    Real.cos (v * Real.log (p : Real))
  have hc : |c| ≤ 1 := by
    dsimp [c]
    rw [abs_mul]
    calc
      |Real.cos (u * Real.log (p : Real))| *
          |Real.cos (v * Real.log (p : Real))| ≤ 1 * 1 :=
        mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
          (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hq := harperTwoHeightTiltBias_sq_le_twoFiftySix_inv
    hp hp16 t s
  have hq0 : 0 ≤ q ^ (2 : Nat) := sq_nonneg _
  have hinv0 : 0 ≤ (p : Real)⁻¹ := by positivity
  change |(1 - q ^ (2 : Nat)) * (c * (p : Real)⁻¹) -
      c * (p : Real)⁻¹| ≤ _
  rw [show (1 - q ^ (2 : Nat)) * (c * (p : Real)⁻¹) -
      c * (p : Real)⁻¹ = -(q ^ (2 : Nat) * c * (p : Real)⁻¹) by ring,
    abs_neg, abs_mul, abs_mul, abs_of_nonneg hq0,
    abs_of_pos (inv_pos.mpr hpR)]
  calc
    q ^ (2 : Nat) * |c| * (p : Real)⁻¹ ≤
        (256 * (p : Real)⁻¹) * 1 * (p : Real)⁻¹ := by gcongr
    _ = 256 * (p : Real)⁻¹ ^ (2 : Nat) := by ring



theorem abs_harperTwoHeightBlockCoordinateCovariance_sub_cosineSum_le
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (h16 : ∀ p ∈ S, 16 ≤ p.1) (t s u v : Real) :
    |harperTwoHeightBlockCoordinateCovariance y S t s u v -
        ∑ p ∈ S,
          Real.cos (u * Real.log (p.1 : Real)) *
            Real.cos (v * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹| ≤
      256 * ∑ p ∈ S, (p.1 : Real)⁻¹ ^ (2 : Nat) := by
  unfold harperTwoHeightBlockCoordinateCovariance
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ p ∈ S,
        (harperTwoHeightCenteredSignVariance p.1
              (Nat.prime_of_mem_primesBelow p.property) t s *
            harperTwoHeightPrimeCoefficient p.1 u *
            harperTwoHeightPrimeCoefficient p.1 v -
          Real.cos (u * Real.log (p.1 : Real)) *
            Real.cos (v * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹)| ≤
        ∑ p ∈ S,
          |harperTwoHeightCenteredSignVariance p.1
                (Nat.prime_of_mem_primesBelow p.property) t s *
              harperTwoHeightPrimeCoefficient p.1 u *
              harperTwoHeightPrimeCoefficient p.1 v -
            Real.cos (u * Real.log (p.1 : Real)) *
              Real.cos (v * Real.log (p.1 : Real)) *
                (p.1 : Real)⁻¹| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, 256 * (p.1 : Real)⁻¹ ^ (2 : Nat) := by
      exact Finset.sum_le_sum fun p hpS ↦
        abs_harperTwoHeightPrimeCoordinateCovariance_sub_cosine_le
          (Nat.prime_of_mem_primesBelow p.property) (h16 p hpS) t s u v
    _ = 256 * ∑ p ∈ S, (p.1 : Real)⁻¹ ^ (2 : Nat) := by
      rw [Finset.mul_sum]

theorem cosine_mul_cosine_eq_half_difference_add_sum
    (u v L : Real) :
    Real.cos (u * L) * Real.cos (v * L) =
      (1 / 2 : Real) *
        (Real.cos ((u - v) * L) + Real.cos ((u + v) * L)) := by
  rw [show (u - v) * L = u * L - v * L by ring,
    show (u + v) * L = u * L + v * L by ring]
  rw [Real.cos_sub, Real.cos_add]
  ring


theorem sum_scheduled_cosine_mul_cosine_eq
    (y j : Nat) (u v : Real) :
    (∑ p ∈ Problem520.harperScheduledPrimeBlock y j,
        Real.cos (u * Real.log (p.1 : Real)) *
          Real.cos (v * Real.log (p.1 : Real)) * (p.1 : Real)⁻¹) =
      (1 / 2 : Real) *
        (Problem520.harperScheduledOscillationMass y j (u - v) +
          Problem520.harperScheduledOscillationMass y j (u + v)) := by
  unfold Problem520.harperScheduledOscillationMass
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hpS
  rw [cosine_mul_cosine_eq_half_difference_add_sum]
  ring



theorem abs_harperTwoHeightScheduledCoordinateCovariance_sub_kernels_le
    (y j : Nat) (t s u v : Real) :
    |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y j) t s u v -
        (1 / 2 : Real) *
          (Problem520.harperScheduledOscillationMass y j (u - v) +
            Problem520.harperScheduledOscillationMass y j (u + v))| ≤
      256 * Problem520.harperScheduledSquareMass y j := by
  rw [← sum_scheduled_cosine_mul_cosine_eq]
  simpa only [Problem520.harperScheduledSquareMass] using
    abs_harperTwoHeightBlockCoordinateCovariance_sub_cosineSum_le
      y (Problem520.harperScheduledPrimeBlock y j)
      (fun p hpS ↦ Problem520.sixteen_le_prime_of_mem_harperScheduledPrimeBlock
        hpS) t s u v



noncomputable def harperScheduledRawOscillationEnvelope
    (c C : Real) (j : Nat) (tau : Real) : Real :=
  (2 / |tau| +
      2 * Problem520.mediumThetaBlockDelta c C
        (Problem520.harperBlockEndpoint j)
        (Problem520.harperBlockEndpoint (j + 1)) +
      Problem520.mediumThetaBlockDelta c C
        (Problem520.harperBlockEndpoint j)
        (Problem520.harperBlockEndpoint (j + 1)) *
        (1 + |tau|) *
        Real.log ((Problem520.harperBlockEndpoint (j + 1) : Real) /
          Problem520.harperBlockEndpoint j)) *
    Problem520.invLog (Problem520.harperBlockEndpoint j)



theorem abs_harperTwoHeightScheduledCoordinateCovariance_le_of_oscillation
    (y j : Nat) (t s u v Bdiff Bsum : Real)
    (hdiff :
      |Problem520.harperScheduledOscillationMass y j (u - v)| ≤ Bdiff)
    (hsum :
      |Problem520.harperScheduledOscillationMass y j (u + v)| ≤ Bsum) :
    |harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y j) t s u v| ≤
      (1 / 2 : Real) * (Bdiff + Bsum) +
        256 * Problem520.harperScheduledSquareMass y j := by
  let K : Real := (1 / 2 : Real) *
    (Problem520.harperScheduledOscillationMass y j (u - v) +
      Problem520.harperScheduledOscillationMass y j (u + v))
  let R : Real := 256 * Problem520.harperScheduledSquareMass y j
  have happrox :
      |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y j) t s u v - K| ≤ R := by
    simpa only [K, R] using
      abs_harperTwoHeightScheduledCoordinateCovariance_sub_kernels_le
        y j t s u v
  have hK : |K| ≤ (1 / 2 : Real) * (Bdiff + Bsum) := by
    dsimp only [K]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Real) ≤ 1 / 2)]
    calc
      (1 / 2 : Real) *
          |Problem520.harperScheduledOscillationMass y j (u - v) +
            Problem520.harperScheduledOscillationMass y j (u + v)| ≤
        (1 / 2 : Real) *
          (|Problem520.harperScheduledOscillationMass y j (u - v)| +
            |Problem520.harperScheduledOscillationMass y j (u + v)|) := by
              gcongr
              exact abs_add_le _ _
      _ ≤ (1 / 2 : Real) * (Bdiff + Bsum) := by gcongr
  calc
    |harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y j) t s u v| =
      |(harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y j) t s u v - K) + K| := by
            congr 1
            ring
    _ ≤ |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y j) t s u v - K| +
        |K| := abs_add_le _ _
    _ ≤ R + (1 / 2 : Real) * (Bdiff + Bsum) := add_le_add happrox hK
    _ = (1 / 2 : Real) * (Bdiff + Bsum) +
        256 * Problem520.harperScheduledSquareMass y j := by
          dsimp only [R]
          ring




theorem exists_harperTwoHeightScheduledCovariance_rawPNT_bound :
    ∃ c > 0, ∃ C > 0, ∃ J : Nat,
      ∀ j : Nat, J ≤ j → ∀ y : Nat,
        Problem520.harperBlockEndpoint (j + 1) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand, t ≠ s →
              |harperTwoHeightBlockCoordinateCovariance y
                  (Problem520.harperScheduledPrimeBlock y j) t s t s| ≤
                (1 / 2 : Real) *
                  (harperScheduledRawOscillationEnvelope c C j (t - s) +
                    harperScheduledRawOscillationEnvelope c C j (t + s)) +
                  256 * Problem520.harperScheduledSquareMass y j := by
  obtain ⟨c, hc, C, hC, J, hPNT⟩ :=
    Problem520.exists_mediumPNT_harperScheduledPrimeOscillation_bound
  refine ⟨c, hc, C, hC, J, ?_⟩
  intro j hj y hy t ht s hs hts
  have hdiff : t - s ≠ 0 := sub_ne_zero.mpr hts
  have hsum : t + s ≠ 0 := by
    change (1 / 3 : Real) ≤ t ∧ t ≤ 1 / 2 at ht
    change (1 / 3 : Real) ≤ s ∧ s ≤ 1 / 2 at hs
    linarith
  have hdiffBound := hPNT j hj y hy (t - s) hdiff
  have hsumBound := hPNT j hj y hy (t + s) hsum
  apply abs_harperTwoHeightScheduledCoordinateCovariance_le_of_oscillation
    y j t s t s
  · exact hdiffBound
  · exact hsumBound

@[simp] theorem harperScheduledOscillationMass_zero
    (y j : Nat) :
    Problem520.harperScheduledOscillationMass y j 0 =
      Problem520.harperScheduledReciprocalMass y j := by
  unfold Problem520.harperScheduledOscillationMass
    Problem520.harperScheduledReciprocalMass
  apply Finset.sum_congr rfl
  intro p hpS
  simp


theorem abs_harperTwoHeightScheduledCoordinateVariance_sub_main_le
    (y j : Nat) (t s u : Real) :
    |harperTwoHeightBlockCoordinateCovariance y
          (Problem520.harperScheduledPrimeBlock y j) t s u u -
        (1 / 2 : Real) *
          (Problem520.harperScheduledReciprocalMass y j +
            Problem520.harperScheduledOscillationMass y j (2 * u))| ≤
      256 * Problem520.harperScheduledSquareMass y j := by
  have h :=
    abs_harperTwoHeightScheduledCoordinateCovariance_sub_kernels_le
      y j t s u u
  rw [sub_self, harperScheduledOscillationMass_zero,
    show u + u = 2 * u by ring] at h
  exact h




theorem harperTwoHeightScheduledCoordinateVariance_lower
    (y j : Nat) (t s u : Real) :
    (1 / 2 : Real) *
        (Problem520.harperScheduledReciprocalMass y j -
          |Problem520.harperScheduledOscillationMass y j (2 * u)|) -
        256 * Problem520.harperScheduledSquareMass y j ≤
      harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y j) t s u u := by
  have h := neg_le_of_abs_le
    (abs_harperTwoHeightScheduledCoordinateVariance_sub_main_le
      y j t s u)
  have hosc := neg_abs_le
    (Problem520.harperScheduledOscillationMass y j (2 * u))
  linarith

theorem harperTwoHeightBlockCoordinateVariance_nonneg
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s u : Real) :
    0 ≤ harperTwoHeightBlockCoordinateCovariance y S t s u u := by
  unfold harperTwoHeightBlockCoordinateCovariance
  apply Finset.sum_nonneg
  intro p hpS
  have hvar := harperTwoHeightCenteredSignVariance_nonneg p.1
    (Nat.prime_of_mem_primesBelow p.property) t s
  nlinarith [sq_nonneg (harperTwoHeightPrimeCoefficient p.1 u)]

theorem harperTwoHeightBlockCoordinateVariance_le_reciprocalMass
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (t s u : Real) :
    harperTwoHeightBlockCoordinateCovariance y S t s u u ≤
      ∑ p ∈ S, (p.1 : Real)⁻¹ := by
  unfold harperTwoHeightBlockCoordinateCovariance
  apply Finset.sum_le_sum
  intro p hpS
  have hpPrime := Nat.prime_of_mem_primesBelow p.property
  have hpR : (0 : Real) < p.1 := by exact_mod_cast hpPrime.pos
  have hvar0 := harperTwoHeightCenteredSignVariance_nonneg p.1
    hpPrime t s
  have hvar1 := harperTwoHeightCenteredSignVariance_le_one p.1
    hpPrime t s
  have hcoeff := harperTwoHeightPrimeCoefficient_mul hpPrime.pos u u
  have hcosSq : Real.cos (u * Real.log (p.1 : Real)) ^ (2 : Nat) ≤ 1 := by
    nlinarith [Real.neg_one_le_cos (u * Real.log (p.1 : Real)),
      Real.cos_le_one (u * Real.log (p.1 : Real))]
  have hinv0 : 0 ≤ (p.1 : Real)⁻¹ := by positivity
  rw [mul_assoc, show harperTwoHeightPrimeCoefficient p.1 u *
      harperTwoHeightPrimeCoefficient p.1 u =
        Real.cos (u * Real.log (p.1 : Real)) ^ (2 : Nat) *
          (p.1 : Real)⁻¹ by simpa only [pow_two] using hcoeff]
  have hcoeff0 : 0 ≤ Real.cos (u * Real.log (p.1 : Real)) ^ (2 : Nat) *
      (p.1 : Real)⁻¹ := mul_nonneg (sq_nonneg _) hinv0
  calc
    harperTwoHeightCenteredSignVariance p.1 hpPrime t s *
          (Real.cos (u * Real.log (p.1 : Real)) ^ (2 : Nat) *
            (p.1 : Real)⁻¹) ≤
        1 * (Real.cos (u * Real.log (p.1 : Real)) ^ (2 : Nat) *
          (p.1 : Real)⁻¹) :=
      mul_le_mul_of_nonneg_right hvar1 hcoeff0
    _ ≤ 1 * (1 * (p.1 : Real)⁻¹) := by gcongr
    _ = (p.1 : Real)⁻¹ := by ring

theorem harperTwoHeightScheduledCoordinateVariance_upper
    (y j : Nat) (t s u : Real) :
    harperTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y j) t s u u ≤
      Problem520.harperScheduledReciprocalMass y j := by
  simpa only [Problem520.harperScheduledReciprocalMass] using
    harperTwoHeightBlockCoordinateVariance_le_reciprocalMass y
      (Problem520.harperScheduledPrimeBlock y j) t s u




theorem exists_eventually_harperTwoHeightScheduledCoordinateVariance_quarter_one :
    ∃ J : Nat, ∀ j : Nat, J ≤ j → ∀ y : Nat,
      Problem520.harperBlockEndpoint (j + 1) ≤ y →
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            ∀ u ∈ harperLowerVerticalBand,
              (1 / 4 : Real) <
                  harperTwoHeightBlockCoordinateCovariance y
                    (Problem520.harperScheduledPrimeBlock y j) t s u u ∧
                harperTwoHeightBlockCoordinateCovariance y
                    (Problem520.harperScheduledPrimeBlock y j) t s u u < 1 := by
  obtain ⟨Jmass, hmass⟩ :=
    Problem520.exists_eventually_harperScheduledPrimeBlock_inv_close_log_two
      (by norm_num : (0 : Real) < 1 / 1000)
  obtain ⟨Josc, hosc⟩ :=
    Problem520.exists_harperScheduledCentralBandOscillation_le_milli
  obtain ⟨c, hc, C, hC, Jerr, herr⟩ :=
    Problem520.exists_harperScheduledSummableBlockErrorBounds 1
  have hsquareTendsto : Tendsto Problem520.harperScheduledSquareEnvelope
      Filter.atTop (nhds 0) :=
    Problem520.summable_harperScheduledSquareEnvelope.tendsto_atTop_zero
  have hsquareEventually : ∀ᶠ j : Nat in Filter.atTop,
      Problem520.harperScheduledSquareEnvelope j <
        (1 / 256000 : Real) :=
    (tendsto_order.mp hsquareTendsto).2 _ (by norm_num)
  obtain ⟨Jsquare, hsquare⟩ := Filter.eventually_atTop.1 hsquareEventually
  refine ⟨max Jmass (max (Josc + 1) (max Jerr Jsquare)), ?_⟩
  intro j hj y hy t ht s hs u hu
  have hjmass : Jmass ≤ j := by omega
  have hjosc : Josc + 1 ≤ j := by omega
  have hjerr : Jerr ≤ j := by omega
  have hjsquare : Jsquare ≤ j := by omega
  have huBand : (1 / 3 : Real) ≤ u ∧ u ≤ 1 / 2 := hu
  have hu0 : 0 ≤ u := by linarith [huBand.1]
  have huabs : |u| = u := abs_of_nonneg hu0
  have huLower : (1 / 2 : Real) ^ (1 + 1) < |u| := by
    rw [huabs]
    norm_num
    linarith [huBand.1]
  have huUpper : |u| ≤ (1 / 2 : Real) ^ (1 : Nat) := by
    rw [huabs]
    norm_num
    exact huBand.2
  have hmassj := hmass j hjmass y hy
  change |Problem520.harperScheduledReciprocalMass y j - Real.log 2| <
    (1 / 1000 : Real) at hmassj
  have hoscj := hosc 1 j y hjosc hy u huLower huUpper
  have hsquarej : Problem520.harperScheduledSquareMass y j ≤
      Problem520.harperScheduledSquareEnvelope j :=
    (herr j hjerr y hy).2.2
  have hsquareSmall :
      256 * Problem520.harperScheduledSquareMass y j <
        (1 / 1000 : Real) := by
    have hsquare0 : 0 ≤ Problem520.harperScheduledSquareMass y j := by
      unfold Problem520.harperScheduledSquareMass
      positivity
    have hsmall := hsquare j hjsquare
    nlinarith
  have hlower := harperTwoHeightScheduledCoordinateVariance_lower
    y j t s u
  have hupper := harperTwoHeightScheduledCoordinateVariance_upper
    y j t s u
  have hmassLower := neg_lt_of_abs_lt hmassj
  have hmassUpper := lt_of_abs_lt hmassj
  have hoscNonneg : 0 ≤
      |Problem520.harperScheduledOscillationMass y j (2 * u)| :=
    abs_nonneg _
  constructor <;>
    nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]




theorem exists_eventually_harperTwoHeightScheduledCoordinateVariance_third_threeEighths :
    ∃ J : Nat, ∀ j : Nat, J ≤ j → ∀ y : Nat,
      Problem520.harperBlockEndpoint (j + 1) ≤ y →
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            ∀ u ∈ harperLowerVerticalBand,
              (1 / 3 : Real) <
                  harperTwoHeightBlockCoordinateCovariance y
                    (Problem520.harperScheduledPrimeBlock y j) t s u u ∧
                harperTwoHeightBlockCoordinateCovariance y
                    (Problem520.harperScheduledPrimeBlock y j) t s u u <
                  (3 / 8 : Real) := by
  obtain ⟨Jmass, hmass⟩ :=
    Problem520.exists_eventually_harperScheduledPrimeBlock_inv_close_log_two
      (by norm_num : (0 : Real) < 1 / 1000)
  obtain ⟨Josc, hosc⟩ :=
    Problem520.exists_harperScheduledCentralBandOscillation_le_milli
  obtain ⟨c, hc, C, hC, Jerr, herr⟩ :=
    Problem520.exists_harperScheduledSummableBlockErrorBounds 1
  have hsquareTendsto : Tendsto Problem520.harperScheduledSquareEnvelope
      Filter.atTop (nhds 0) :=
    Problem520.summable_harperScheduledSquareEnvelope.tendsto_atTop_zero
  have hsquareEventually : ∀ᶠ j : Nat in Filter.atTop,
      Problem520.harperScheduledSquareEnvelope j <
        (1 / 256000 : Real) :=
    (tendsto_order.mp hsquareTendsto).2 _ (by norm_num)
  obtain ⟨Jsquare, hsquare⟩ := Filter.eventually_atTop.1 hsquareEventually
  refine ⟨max Jmass (max (Josc + 1) (max Jerr Jsquare)), ?_⟩
  intro j hj y hy t ht s hs u hu
  have hjmass : Jmass ≤ j := by omega
  have hjosc : Josc + 1 ≤ j := by omega
  have hjerr : Jerr ≤ j := by omega
  have hjsquare : Jsquare ≤ j := by omega
  have huBand : (1 / 3 : Real) ≤ u ∧ u ≤ 1 / 2 := hu
  have hu0 : 0 ≤ u := by linarith [huBand.1]
  have huabs : |u| = u := abs_of_nonneg hu0
  have huLower : (1 / 2 : Real) ^ (1 + 1) < |u| := by
    rw [huabs]
    norm_num
    linarith [huBand.1]
  have huUpper : |u| ≤ (1 / 2 : Real) ^ (1 : Nat) := by
    rw [huabs]
    norm_num
    exact huBand.2
  have hmassj := hmass j hjmass y hy
  change |Problem520.harperScheduledReciprocalMass y j - Real.log 2| <
    (1 / 1000 : Real) at hmassj
  have hoscj := hosc 1 j y hjosc hy u huLower huUpper
  have hsquarej : Problem520.harperScheduledSquareMass y j ≤
      Problem520.harperScheduledSquareEnvelope j :=
    (herr j hjerr y hy).2.2
  have hsquareSmall :
      256 * Problem520.harperScheduledSquareMass y j <
        (1 / 1000 : Real) := by
    have hsquare0 : 0 ≤ Problem520.harperScheduledSquareMass y j := by
      unfold Problem520.harperScheduledSquareMass
      positivity
    have hsmall := hsquare j hjsquare
    nlinarith
  have happrox :=
    abs_harperTwoHeightScheduledCoordinateVariance_sub_main_le
      y j t s u
  have hmassLower := neg_lt_of_abs_lt hmassj
  have hmassUpper := lt_of_abs_lt hmassj
  have hoscBounds := abs_le.mp hoscj
  have happroxBounds := abs_le.mp happrox
  constructor <;>
    nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]





theorem exists_harperTwoHeightScheduledCovariance_dyadicShell_bound :
    ∃ c > 0, ∃ C > 0, ∃ J : Nat,
      ∀ r j y : Nat, J + (r + 1) ≤ j →
        Problem520.harperBlockEndpoint (j + 1) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : Real) ^ (r + 1) < |t - s| →
                |harperTwoHeightBlockCoordinateCovariance y
                    (Problem520.harperScheduledPrimeBlock y j) t s t s| ≤
                  (1 / 2 : Real) *
                    (Problem520.harperScheduledDyadicOscillationEnvelope
                        (r + 1) c C j +
                      Problem520.harperScheduledDyadicOscillationEnvelope
                        1 c C j) +
                    256 * Problem520.harperScheduledSquareMass y j := by
  obtain ⟨c, hc, C, hC, J, hosc⟩ :=
    Problem520.exists_harperScheduledDyadicOscillationBounds
  refine ⟨c, hc, C, hC, J, ?_⟩
  intro r j y hj hy t ht s hs hsep
  have htBand : (1 / 3 : Real) ≤ t ∧ t ≤ 1 / 2 := ht
  have hsBand : (1 / 3 : Real) ≤ s ∧ s ≤ 1 / 2 := hs
  let udiff : Real := (t - s) / 2
  let usum : Real := (t + s) / 2
  have hudiffLower :
      (1 / 2 : Real) ^ ((r + 1) + 1) < |udiff| := by
    calc
      (1 / 2 : Real) ^ ((r + 1) + 1) =
          (1 / 2 : Real) ^ (r + 1) / 2 := by
        rw [pow_succ]
        ring
      _ < |t - s| / 2 := div_lt_div_of_pos_right hsep (by norm_num)
      _ = |udiff| := by
        dsimp only [udiff]
        rw [abs_div, abs_of_pos (by norm_num : (0 : Real) < 2)]
  have hdiffAbs : |t - s| ≤ (1 / 6 : Real) := by
    rw [abs_le]
    constructor <;> linarith
  have hudiffUpper : |udiff| ≤ 1 := by
    dsimp only [udiff]
    rw [abs_div, abs_of_pos (by norm_num : (0 : Real) < 2)]
    linarith
  have husumPos : 0 < usum := by
    dsimp only [usum]
    linarith
  have husumLower : (1 / 2 : Real) ^ (1 + 1) < |usum| := by
    rw [abs_of_pos husumPos]
    dsimp only [usum]
    norm_num
    linarith
  have husumUpper : |usum| ≤ 1 := by
    rw [abs_of_pos husumPos]
    dsimp only [usum]
    linarith
  have hjSum : J + 1 ≤ j := by omega
  have hdiffBound := hosc (r + 1) j y hj hy udiff udiff
    hudiffLower hudiffUpper (by simp)
  have hsumBound := hosc 1 j y hjSum hy usum usum
    husumLower husumUpper (by simp)
  apply abs_harperTwoHeightScheduledCoordinateCovariance_le_of_oscillation
    y j t s t s
  · simpa only [udiff, show 2 * ((t - s) / 2) = t - s by ring] using
      hdiffBound
  · simpa only [usum, show 2 * ((t + s) / 2) = t + s by ring] using
      hsumBound

theorem harperScheduledDyadicOscillationEnvelope_le_geometric
    {c C : Real} {d j : Nat} (hdj : d ≤ j) :
    Problem520.harperScheduledDyadicOscillationEnvelope d c C j ≤
      4 * (1 / 2 : Real) ^ (j - d) +
        7 * Problem520.harperScheduledThetaEnvelope c C j := by
  unfold Problem520.harperScheduledDyadicOscillationEnvelope
  exact add_le_add
    (Problem520.harperScheduledDyadicBoundary_le_geometric hdj) le_rfl


private theorem geometricCovarianceBudget {a b e s u v r : ℝ}
    (hraw : r ≤ (1 / 2 : ℝ) * (u + v) + 256 * s)
    (hu : u ≤ 4 * a + 7 * e) (hv : v ≤ 4 * b + 7 * e) :
    r ≤ 2 * a + 2 * b + 7 * e + 256 * s := by
  linarith

set_option maxHeartbeats 600000 in
theorem exists_harperTwoHeightScheduledCovariance_postCoherence_geometric :
    ∃ c > 0, ∃ C > 0, ∃ J : Nat,
      ∀ r j y : Nat, J + (r + 1) ≤ j →
        Problem520.harperBlockEndpoint (j + 1) ≤ y →
          ∀ t ∈ harperLowerVerticalBand,
            ∀ s ∈ harperLowerVerticalBand,
              (1 / 2 : Real) ^ (r + 1) < |t - s| →
                |harperTwoHeightBlockCoordinateCovariance y
                    (Problem520.harperScheduledPrimeBlock y j) t s t s| ≤
                  2 * (1 / 2 : Real) ^ (j - (r + 1)) +
                    2 * (1 / 2 : Real) ^ (j - 1) +
                    7 * Problem520.harperScheduledThetaEnvelope c C j +
                    256 * Problem520.harperScheduledSquareMass y j := by
  obtain ⟨c, hc, C, hC, J, hcov⟩ :=
    exists_harperTwoHeightScheduledCovariance_dyadicShell_bound
  refine ⟨c, hc, C, hC, J, ?_⟩
  intro r j y hj hy t ht s hs hsep
  have hrj : r + 1 ≤ j := by omega
  have h1j : 1 ≤ j := by omega
  have hraw := hcov r j y hj hy t ht s hs hsep
  have hdiff := harperScheduledDyadicOscillationEnvelope_le_geometric
    (c := c) (C := C) hrj
  have hsum := harperScheduledDyadicOscillationEnvelope_le_geometric
    (c := c) (C := C) h1j
  exact geometricCovarianceBudget hraw hdiff hsum




theorem exists_eventually_harperTwoHeightScheduledCovariance_postCoherence_small
    {ε : Real} (hε : 0 < ε) :
    ∃ J : Nat, ∀ r j y : Nat, J + (r + 1) ≤ j →
      Problem520.harperBlockEndpoint (j + 1) ≤ y →
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (r + 1) < |t - s| →
              |harperTwoHeightBlockCoordinateCovariance y
                  (Problem520.harperScheduledPrimeBlock y j) t s t s| < ε := by
  obtain ⟨c, hc, C, hC, Jcov, hcov⟩ :=
    exists_harperTwoHeightScheduledCovariance_postCoherence_geometric
  obtain ⟨c', hc', C', hC', Jerr, herr⟩ :=
    Problem520.exists_harperScheduledSummableBlockErrorBounds 1
  have hgeomTendsto : Tendsto
      (fun k : Nat ↦ 2 * (1 / 2 : Real) ^ k) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : Real) ≤ 1 / 2)
        (by norm_num : (1 / 2 : Real) < 1))
  have hthetaTendsto : Tendsto
      (Problem520.harperScheduledThetaEnvelope c C) atTop (nhds 0) :=
    (Problem520.summable_harperScheduledThetaEnvelope hc hC.le).tendsto_atTop_zero
  have hsquareTendsto : Tendsto Problem520.harperScheduledSquareEnvelope
      atTop (nhds 0) :=
    Problem520.summable_harperScheduledSquareEnvelope.tendsto_atTop_zero
  have hgeomEventually : ∀ᶠ k : Nat in atTop,
      2 * (1 / 2 : Real) ^ k < ε / 4 :=
    (tendsto_order.mp hgeomTendsto).2 _ (by linarith)
  have hthetaEventually : ∀ᶠ k : Nat in atTop,
      Problem520.harperScheduledThetaEnvelope c C k < ε / 28 :=
    (tendsto_order.mp hthetaTendsto).2 _ (by linarith)
  have hsquareEventually : ∀ᶠ k : Nat in atTop,
      Problem520.harperScheduledSquareEnvelope k < ε / 1024 :=
    (tendsto_order.mp hsquareTendsto).2 _ (by linarith)
  obtain ⟨Jgeom, hgeom⟩ := Filter.eventually_atTop.1 hgeomEventually
  obtain ⟨Jtheta, htheta⟩ := Filter.eventually_atTop.1 hthetaEventually
  obtain ⟨Jsquare, hsquare⟩ := Filter.eventually_atTop.1 hsquareEventually
  let J := max Jcov (max Jerr (max Jgeom (max Jtheta Jsquare)))
  refine ⟨J, ?_⟩
  intro r j y hj hy t ht s hs hsep
  have hJcov : Jcov + (r + 1) ≤ j := by
    have : Jcov ≤ J := le_max_left _ _
    omega
  have hJerr : Jerr ≤ j := by
    have : Jerr ≤ J := (le_max_left Jerr _).trans (le_max_right Jcov _)
    omega
  have hJgeomDiff : Jgeom ≤ j - (r + 1) := by
    have : Jgeom ≤ J :=
      (le_max_left Jgeom _).trans
        ((le_max_right Jerr _).trans (le_max_right Jcov _))
    omega
  have hJgeomSum : Jgeom ≤ j - 1 := by
    have : Jgeom ≤ J :=
      (le_max_left Jgeom _).trans
        ((le_max_right Jerr _).trans (le_max_right Jcov _))
    omega
  have hJtheta : Jtheta ≤ j := by
    have : Jtheta ≤ J :=
      ((le_max_left Jtheta Jsquare).trans (le_max_right Jgeom _)).trans
        ((le_max_right Jerr _).trans (le_max_right Jcov _))
    omega
  have hJsquare : Jsquare ≤ j := by
    have : Jsquare ≤ J :=
      ((le_max_right Jtheta Jsquare).trans (le_max_right Jgeom _)).trans
        ((le_max_right Jerr _).trans (le_max_right Jcov _))
    omega
  have hraw := hcov r j y hJcov hy t ht s hs hsep
  have hgeomDiff := hgeom (j - (r + 1)) hJgeomDiff
  have hgeomSum := hgeom (j - 1) hJgeomSum
  have hthetaSmall := htheta j hJtheta
  have hsquareBound : Problem520.harperScheduledSquareMass y j ≤
      Problem520.harperScheduledSquareEnvelope j :=
    (herr j hJerr y hy).2.2
  have hsquareSmall := hsquare j hJsquare
  nlinarith





theorem exists_eventually_harperTwoHeightScheduledProjectedVariance_eighth :
    ∃ J : Nat, ∀ r j y : Nat, J + (r + 1) ≤ j →
      Problem520.harperBlockEndpoint (j + 1) ≤ y →
        ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (r + 1) < |t - s| →
              ∀ v w : Real,
                (1 / 8 : Real) * (v ^ (2 : Nat) + w ^ (2 : Nat)) ≤
                  harperTwoHeightProjectedBlockVariance y
                    (Problem520.harperScheduledPrimeBlock y j) t s v w := by
  obtain ⟨Jvar, hvar⟩ :=
    exists_eventually_harperTwoHeightScheduledCoordinateVariance_quarter_one
  obtain ⟨Jcov, hcov⟩ :=
    exists_eventually_harperTwoHeightScheduledCovariance_postCoherence_small
      (by norm_num : (0 : Real) < 1 / 8)
  refine ⟨max Jvar Jcov, ?_⟩
  intro r j y hj hy t ht s hs hsep v w
  have hjvar : Jvar ≤ j := by
    have : Jvar ≤ max Jvar Jcov := le_max_left _ _
    omega
  have hjcov : Jcov + (r + 1) ≤ j := by
    have : Jcov ≤ max Jvar Jcov := le_max_right _ _
    omega
  have htt := (hvar j hjvar y hy t ht s hs t ht).1
  have hss := (hvar j hjvar y hy t ht s hs s hs).1
  have hts := (hcov r j y hjcov hy t ht s hs hsep).le
  exact harperTwoHeightProjectedBlockVariance_ge_eighth_of_marginals_covariance
    y (Problem520.harperScheduledPrimeBlock y j) t s v w htt.le hss.le hts


end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperBivariateFejerInversion.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section










theorem measurable_harperFejerIntervalMultiplier
    (T a b : Real) :
    Measurable (harperFejerIntervalMultiplier T a b) := by
  unfold harperFejerIntervalMultiplier
  apply Measurable.ite (measurableSet_singleton 0)
    measurable_const
  exact ((((Complex.measurable_exp.comp (by fun_prop)).sub
    (Complex.measurable_exp.comp (by fun_prop))).mul
      (Complex.continuous_ofReal.measurable.comp
        (Problem520.continuous_harperFejerTriangle.measurable.comp
          (by fun_prop)))).div (by fun_prop))


noncomputable def harperFejerTranslatedIntervalIntegrand
    (T a b x v : Real) : Complex :=
  Complex.exp (((v * x : Real) : Complex) * Complex.I) *
    harperFejerIntervalMultiplier T a b v





theorem cdf_harperFejerMeasureScaled_translatedInterval_eq_fourier
    {T : Real} (hT : 0 < T) (a b x : Real) :
    (((cdf (Problem520.harperFejerMeasureScaled T) (b - x) -
        cdf (Problem520.harperFejerMeasureScaled T) (a - x) : Real) :
          Complex)) =
      ((((2 * Real.pi : Real)⁻¹ : Real) : Complex) *
        ∫ v in Icc (-T) T,
          harperFejerTranslatedIntervalIntegrand T a b x v) := by
  rw [Problem520.cdf_harperFejerMeasureScaled_sub_eq_fourier hT]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (volume.ae_ne 0)] with v hv
  rw [if_neg hv]
  unfold harperFejerTranslatedIntervalIntegrand
    harperFejerIntervalMultiplier
  rw [if_neg hv]
  have hbphase :
      Complex.exp (((-v * (b - x) : Real) : Complex) * Complex.I) =
        Complex.exp (((v * x : Real) : Complex) * Complex.I) *
          Complex.exp (((-v * b : Real) : Complex) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have haphase :
      Complex.exp (((-v * (a - x) : Real) : Complex) * Complex.I) =
        Complex.exp (((v * x : Real) : Complex) * Complex.I) *
          Complex.exp (((-v * a : Real) : Complex) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hbphase, haphase]
  ring


noncomputable def harperBivariateSpatialRectangleIntegrand
    (T a b c d : Real) (x z : Real × Real) : Complex :=
  Complex.exp
      ((((z.1 * x.1 + z.2 * x.2 : Real) : Complex) * Complex.I)) *
    harperFejerIntervalMultiplier T a b z.1 *
      harperFejerIntervalMultiplier T c d z.2

theorem measurable_harperBivariateSpatialRectangleIntegrand
    (T a b c d : Real) :
    Measurable (Function.uncurry
      (harperBivariateSpatialRectangleIntegrand T a b c d)) := by
  exact (((Complex.measurable_exp.comp (by fun_prop)).mul
    ((measurable_harperFejerIntervalMultiplier T a b).comp
      measurable_snd.fst)).mul
        ((measurable_harperFejerIntervalMultiplier T c d).comp
          measurable_snd.snd))

theorem norm_harperBivariateSpatialRectangleIntegrand_le
    (T a b c d : Real) (x z : Real × Real) :
    ‖harperBivariateSpatialRectangleIntegrand T a b c d x z‖ ≤
      |b - a| * |d - c| := by
  unfold harperBivariateSpatialRectangleIntegrand
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact mul_le_mul
    (norm_harperFejerIntervalMultiplier_le T a b z.1)
    (norm_harperFejerIntervalMultiplier_le T c d z.2)
    (norm_nonneg _) (abs_nonneg _)



theorem cdf_harperFejerMeasureScaled_translatedRectangle_eq_fourier
    {T : Real} (hT : 0 < T) (a b c d : Real) (x : Real × Real) :
    ((((cdf (Problem520.harperFejerMeasureScaled T) (b - x.1) -
          cdf (Problem520.harperFejerMeasureScaled T) (a - x.1)) *
        (cdf (Problem520.harperFejerMeasureScaled T) (d - x.2) -
          cdf (Problem520.harperFejerMeasureScaled T) (c - x.2)) : Real) :
            Complex)) =
      ((((2 * Real.pi : Real)⁻¹ : Real) : Complex) ^ (2 : Nat)) *
        ∫ z in Icc (-T) T ×ˢ Icc (-T) T,
          harperBivariateSpatialRectangleIntegrand T a b c d x z := by
  let q : Complex := (((2 * Real.pi : Real)⁻¹ : Real) : Complex)
  let f : Real → Complex :=
    harperFejerTranslatedIntervalIntegrand T a b x.1
  let g : Real → Complex :=
    harperFejerTranslatedIntervalIntegrand T c d x.2
  have hf := cdf_harperFejerMeasureScaled_translatedInterval_eq_fourier
    hT a b x.1
  have hg := cdf_harperFejerMeasureScaled_translatedInterval_eq_fourier
    hT c d x.2
  rw [Complex.ofReal_mul, hf, hg]
  change (q * ∫ v in Icc (-T) T, f v) *
      (q * ∫ w in Icc (-T) T, g w) = _
  calc
    _ = q ^ (2 : Nat) *
        ((∫ v in Icc (-T) T, f v) * ∫ w in Icc (-T) T, g w) := by
      ring
    _ = q ^ (2 : Nat) *
        ∫ z in Icc (-T) T ×ˢ Icc (-T) T,
          f z.1 * g z.2 := by
      congr 1
      simpa only [Measure.volume_eq_prod] using
        (setIntegral_prod_mul (μ := volume) (ν := volume)
          f g (Icc (-T) T) (Icc (-T) T)).symm
    _ = q ^ (2 : Nat) *
        ∫ z in Icc (-T) T ×ˢ Icc (-T) T,
          harperBivariateSpatialRectangleIntegrand T a b c d x z := by
      apply congrArg (fun z : ℂ => ((((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) ^ (2 : ℕ)) * z)
      apply integral_congr_ae
      filter_upwards with z
      unfold f g harperFejerTranslatedIntervalIntegrand
        harperBivariateSpatialRectangleIntegrand
      have hexp :
          Complex.exp (((z.1 * x.1 : Real) : Complex) * Complex.I) *
              Complex.exp (((z.2 * x.2 : Real) : Complex) * Complex.I) =
            Complex.exp
              ((((z.1 * x.1 + z.2 * x.2 : Real) : Complex) *
                Complex.I)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [show
          Complex.exp (((z.1 * x.1 : Real) : Complex) * Complex.I) *
                harperFejerIntervalMultiplier T a b z.1 *
              (Complex.exp (((z.2 * x.2 : Real) : Complex) * Complex.I) *
                harperFejerIntervalMultiplier T c d z.2) =
            (Complex.exp (((z.1 * x.1 : Real) : Complex) * Complex.I) *
              Complex.exp (((z.2 * x.2 : Real) : Complex) * Complex.I)) *
                harperFejerIntervalMultiplier T a b z.1 *
                  harperFejerIntervalMultiplier T c d z.2 by ring,
        hexp]
    _ = _ := by rfl

theorem integral_harperBivariateSpatialRectangleIntegrand
    (mu : Measure (Real × Real))
    (T a b c d : Real) (z : Real × Real) :
    (∫ x, harperBivariateSpatialRectangleIntegrand T a b c d x z ∂mu) =
      harperBivariateCharacteristic mu z *
        harperFejerIntervalMultiplier T a b z.1 *
          harperFejerIntervalMultiplier T c d z.2 := by
  let phase : (Real × Real) → Complex := fun x ↦
    Complex.exp
      ((((z.1 * x.1 + z.2 * x.2 : Real) : Complex) * Complex.I))
  let m₁ := harperFejerIntervalMultiplier T a b z.1
  let m₂ := harperFejerIntervalMultiplier T c d z.2
  have hphase : (∫ x, phase x ∂mu) = harperBivariateCharacteristic mu z := by
    unfold harperBivariateCharacteristic
    rw [charFunDual_apply]
    apply integral_congr_ae
    filter_upwards with x
    rw [harperTwoHeightProjection_apply]
  change (∫ x, (phase x * m₁) * m₂ ∂mu) =
    harperBivariateCharacteristic mu z * m₁ * m₂
  calc
    _ = (∫ x, phase x * m₁ ∂mu) * m₂ :=
      integral_mul_const m₂ (fun x ↦ phase x * m₁)
    _ = ((∫ x, phase x ∂mu) * m₁) * m₂ :=
      congrArg (fun u : Complex ↦ u * m₂)
        (integral_mul_const m₁ phase)
    _ = _ := by rw [hphase]




theorem integrable_harperBivariateSpatialRectangleIntegrand
    (mu : Measure (Real × Real)) [IsProbabilityMeasure mu]
    (T a b c d : Real) :
    Integrable (Function.uncurry
      (harperBivariateSpatialRectangleIntegrand T a b c d))
      (mu.prod (volume.restrict (Icc (-T) T ×ˢ Icc (-T) T))) := by
  let box : Set (Real × Real) := Icc (-T) T ×ˢ Icc (-T) T
  have hbox : volume box < ∞ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  letI : IsFiniteMeasure (volume.restrict box) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hbox⟩
  let M : Real := |b - a| * |d - c|
  change Integrable (Function.uncurry
      (harperBivariateSpatialRectangleIntegrand T a b c d))
    (mu.prod (volume.restrict box))
  have hconst : Integrable
      (fun _ : (Real × Real) × (Real × Real) ↦ M)
      (mu.prod (volume.restrict box)) := integrable_const M
  refine hconst.mono'
      (measurable_harperBivariateSpatialRectangleIntegrand
        T a b c d).aestronglyMeasurable ?_
  filter_upwards with q
  have hbound := norm_harperBivariateSpatialRectangleIntegrand_le
    T a b c d q.1 q.2
  exact hbound


theorem harperBivariateSmoothRectangle_eq_fourier
    (mu : Measure (Real × Real)) [IsProbabilityMeasure mu]
    {T : Real} (hT : 0 < T) (a b c d : Real) :
    (((harperBivariateSmoothRectangle
      (Problem520.harperFejerMeasureScaled T) mu a b c d : Real) :
        Complex)) =
      ((((2 * Real.pi : Real)⁻¹ : Real) : Complex) ^ (2 : Nat)) *
        ∫ z in Icc (-T) T ×ˢ Icc (-T) T,
          harperBivariateCharacteristic mu z *
            harperFejerIntervalMultiplier T a b z.1 *
              harperFejerIntervalMultiplier T c d z.2 := by
  let q : Complex := (((2 * Real.pi : Real)⁻¹ : Real) : Complex)
  let box : Set (Real × Real) := Icc (-T) T ×ˢ Icc (-T) T
  let F : (Real × Real) → (Real × Real) → Complex :=
    harperBivariateSpatialRectangleIntegrand T a b c d
  have hFint : Integrable (Function.uncurry F)
      (mu.prod (volume.restrict box)) := by
    exact integrable_harperBivariateSpatialRectangleIntegrand
      mu T a b c d
  have hswap :
      (∫ x, ∫ z in box, F x z ∂volume ∂mu) =
        ∫ z in box, ∫ x, F x z ∂mu ∂volume := by
    exact integral_integral_swap hFint
  unfold harperBivariateSmoothRectangle
  rw [show
      (((∫ x,
        (cdf (Problem520.harperFejerMeasureScaled T) (b - x.1) -
          cdf (Problem520.harperFejerMeasureScaled T) (a - x.1)) *
        (cdf (Problem520.harperFejerMeasureScaled T) (d - x.2) -
          cdf (Problem520.harperFejerMeasureScaled T) (c - x.2))
          ∂mu : Real) : Complex)) =
        ∫ x,
          ((((cdf (Problem520.harperFejerMeasureScaled T) (b - x.1) -
            cdf (Problem520.harperFejerMeasureScaled T) (a - x.1)) *
          (cdf (Problem520.harperFejerMeasureScaled T) (d - x.2) -
            cdf (Problem520.harperFejerMeasureScaled T) (c - x.2)) :
              Real) : Complex)) ∂mu by
        exact (@integral_ofReal (Real × Real) _ mu Complex _
          (fun x ↦
            (cdf (Problem520.harperFejerMeasureScaled T) (b - x.1) -
              cdf (Problem520.harperFejerMeasureScaled T) (a - x.1)) *
            (cdf (Problem520.harperFejerMeasureScaled T) (d - x.2) -
              cdf (Problem520.harperFejerMeasureScaled T)
                (c - x.2)))).symm]
  calc
    _ = ∫ x, q ^ (2 : Nat) * ∫ z in box, F x z ∂volume ∂mu := by
      apply integral_congr_ae
      filter_upwards with x
      simpa only [q, box, F] using
        cdf_harperFejerMeasureScaled_translatedRectangle_eq_fourier
          hT a b c d x
    _ = q ^ (2 : Nat) *
        (∫ x, ∫ z in box, F x z ∂volume ∂mu) := by
      exact integral_const_mul (q ^ (2 : Nat))
        (fun x ↦ ∫ z in box, F x z ∂volume)
    _ = q ^ (2 : Nat) *
        (∫ z in box, ∫ x, F x z ∂mu ∂volume) := by rw [hswap]
    _ = q ^ (2 : Nat) *
        ∫ z in box,
          harperBivariateCharacteristic mu z *
            harperFejerIntervalMultiplier T a b z.1 *
              harperFejerIntervalMultiplier T c d z.2 ∂volume := by
      apply congrArg (fun z : ℂ => ((((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) ^ (2 : ℕ)) * z)
      apply integral_congr_ae
      filter_upwards with z
      exact integral_harperBivariateSpatialRectangleIntegrand
        mu T a b c d z
    _ = _ := by rfl




theorem harperBivariateFejerRectangleIdentity_of_pos
    (mu nu : Measure (Real × Real))
    [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    {T : Real} (hT : 0 < T) :
    HarperBivariateFejerRectangleIdentity mu nu T := by
  intro a b c d
  let box : Set (Real × Real) := Icc (-T) T ×ˢ Icc (-T) T
  let fmu : (Real × Real) → Complex := fun z ↦
    harperBivariateCharacteristic mu z *
      harperFejerIntervalMultiplier T a b z.1 *
        harperFejerIntervalMultiplier T c d z.2
  let fnu : (Real × Real) → Complex := fun z ↦
    harperBivariateCharacteristic nu z *
      harperFejerIntervalMultiplier T a b z.1 *
        harperFejerIntervalMultiplier T c d z.2
  have hmuSpatial := integrable_harperBivariateSpatialRectangleIntegrand
    mu T a b c d
  have hnuSpatial := integrable_harperBivariateSpatialRectangleIntegrand
    nu T a b c d
  have hmuFreq : Integrable fmu (volume.restrict box) := by
    apply hmuSpatial.integral_prod_right.congr
    exact ae_of_all _ fun z ↦
      integral_harperBivariateSpatialRectangleIntegrand
        mu T a b c d z
  have hnuFreq : Integrable fnu (volume.restrict box) := by
    apply hnuSpatial.integral_prod_right.congr
    exact ae_of_all _ fun z ↦
      integral_harperBivariateSpatialRectangleIntegrand
        nu T a b c d z
  have hmu := harperBivariateSmoothRectangle_eq_fourier
    mu hT a b c d
  have hnu := harperBivariateSmoothRectangle_eq_fourier
    nu hT a b c d
  rw [show
      (((harperBivariateSmoothRectangle
          (Problem520.harperFejerMeasureScaled T) mu a b c d -
        harperBivariateSmoothRectangle
          (Problem520.harperFejerMeasureScaled T) nu a b c d : Real) :
            Complex)) =
        ((harperBivariateSmoothRectangle
          (Problem520.harperFejerMeasureScaled T) mu a b c d : Real) :
            Complex) -
        ((harperBivariateSmoothRectangle
          (Problem520.harperFejerMeasureScaled T) nu a b c d : Real) :
            Complex) by push_cast; rfl]
  rw [hmu, hnu]
  calc
    _ = ((((2 * Real.pi : Real)⁻¹ : Real) : Complex) ^ (2 : Nat)) *
        ((∫ z in box, fmu z) - ∫ z in box, fnu z) := by
      dsimp only [box, fmu, fnu]
      ring
    _ = ((((2 * Real.pi : Real)⁻¹ : Real) : Complex) ^ (2 : Nat)) *
        ∫ z in box, fmu z - fnu z := by
      rw [integral_sub hmuFreq hnuFreq]
    _ = ((((2 * Real.pi : Real)⁻¹ : Real) : Complex) ^ (2 : Nat)) *
        ∫ z in box,
          harperBivariateFejerRectangleIntegrand
            (harperBivariateCharacteristic mu)
            (harperBivariateCharacteristic nu) T a b c d z := by
      apply congrArg (fun z : ℂ => ((((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) ^ (2 : ℕ)) * z)
      apply integral_congr_ae
      filter_upwards with z
      unfold fmu fnu harperBivariateFejerRectangleIntegrand
      ring
    _ = _ := by rfl


theorem harperScheduledTwoHeightFejerRectangleIdentity
    (y j : Nat) (t s : Real) {T : Real} (hT : 0 < T) :
    HarperBivariateFejerRectangleIdentity
      (harperTwoHeightPrimeBlockVectorLaw y
        (Problem520.harperScheduledPrimeBlock y j) t s)
      (harperTwoHeightGaussianLaw y
        (Problem520.harperScheduledPrimeBlock y j) t s) T :=
  harperBivariateFejerRectangleIdentity_of_pos _ _ hT




theorem abs_harperScheduledTwoHeightSmoothRectangle_sub_gaussianLaw_le_unconditional
    (y j : Nat) (t s T a b c d : Real)
    (hT : 0 < T)
    (hfrequency :
      4 * T ≤ Real.sqrt (Problem520.harperBlockEndpoint j : Real)) :
    |harperBivariateSmoothRectangle
          (Problem520.harperFejerMeasureScaled T)
          (harperTwoHeightPrimeBlockVectorLaw y
            (Problem520.harperScheduledPrimeBlock y j) t s) a b c d -
        harperBivariateSmoothRectangle
          (Problem520.harperFejerMeasureScaled T)
          (harperTwoHeightGaussianLaw y
            (Problem520.harperScheduledPrimeBlock y j) t s) a b c d| ≤
      (2 * Real.pi)⁻¹ ^ (2 : Nat) * |b - a| * |d - c| *
        (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
          (512 * T ^ (5 : Nat) + 128 * T ^ (6 : Nat)) := by
  exact abs_harperScheduledTwoHeightSmoothRectangle_sub_gaussianLaw_le
    y j t s T a b c d hT.le hfrequency
    (harperScheduledTwoHeightFejerRectangleIdentity y j t s hT)

end
end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceBarrierDeletion.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144

noncomputable section











def candidateEulerDeletionPrefactor (C x r : ℝ) : ℝ :=
  Real.exp 2 * 524288 * (x + C + 4) * (r + 2 * C + 6) ^ 2 * (r + 2 * C + 4)



def candidateEulerStrongBarrierDeletionEvent (y start N : ℕ)
    (t x r : ℝ) (s : Finset ℕ) : Set (Problem520.HarperPrimeCube y) :=
  {η | (∀ k : Fin N, candidateEulerPrefixLog y start (k.val + 1) t η ≤ x) ∧
    ∃ j ∈ s, x - r ≤ candidateEulerPrefixLog y start j t η}

private theorem euler_internalBarrier_subset
    (y start N j : ℕ) (t x r C : ℝ)
    (hclose : ∀ η : Problem520.HarperPrimeCube y, ∀ k : Fin N,
      |candidateEulerPrefixLog y start (k.val + 1) t η -
        Problem520.harperPathPartialSum
          (Problem520.harperScheduledCenteredBlockVectorVarying y start N t (fun _ => t) η) k| ≤ C) :
    ∃ lower : Fin N → ℝ,
      (∀ k, k.val + 1 = j → (x + C) - (r + 2 * C) ≤ lower k) ∧
      candidateEulerInternalBarrierEvent y start N j t x r ⊆
        (Problem520.harperScheduledCenteredBlockVectorVarying y start N t (fun _ => t)) ⁻¹'
          Problem520.harperPartialSumBarrierSet lower (fun _ => x + C) := by
  classical
  let path := Problem520.harperScheduledCenteredBlockVectorVarying y start N t (fun _ => t)
  let L : Fin N → ℝ := fun k =>
    -∑ η : Problem520.HarperPrimeCube y, |Problem520.harperPathPartialSum (path η) k|
  let lower : Fin N → ℝ := fun k => if k.val + 1 = j then x - r - C else L k
  refine ⟨lower, ?_, ?_⟩
  · intro k hk
    dsimp [lower]
    rw [if_pos hk]
    linarith
  · intro η hη
    apply Problem520.mem_harperPartialSumBarrierSet.mpr
    intro k
    have hc := abs_le.mp (hclose η k)
    have hu := hη.1 k
    refine ⟨?_, by linarith [hc.1]⟩
    dsimp [lower]
    split_ifs with hk
    · have hl := hη.2
      rw [hk] at hc
      linarith [hc.2]
    · have habs : |Problem520.harperPathPartialSum (path η) k| ≤
          ∑ ζ : Problem520.HarperPrimeCube y, |Problem520.harperPathPartialSum (path ζ) k| :=
        Finset.single_le_sum (f := fun ζ : Problem520.HarperPrimeCube y =>
          |Problem520.harperPathPartialSum (path ζ) k|)
          (fun ζ _ => abs_nonneg _) (Finset.mem_univ η)
      dsimp [L]
      exact (neg_le_neg habs).trans (neg_abs_le _)




theorem candidate_exists_centralBand_euler_internalBarrier_probability_le :
    ∃ C ≥ 0, ∃ J : ℕ, ∀ d start : ℕ, J + d ≤ start →
      ∀ m q : ℕ, 3 ≤ m → 0 < q → ∀ y : ℕ,
      Problem520.harperBlockEndpoint (start + (m + q)) ≤ y →
      ∀ t : ℝ, (1 / 2 : ℝ) ^ (d + 1) < |t| → |t| ≤ (1 / 2 : ℝ) ^ d →
      ∀ x r : ℝ, 0 ≤ x → 0 ≤ r →
      (Problem520.harperTiltedCubeLaw y t).real
        (candidateEulerInternalBarrierEvent y start (m + q) m t x r) ≤
      candidateEulerDeletionPrefactor C x r /
        ((Real.sqrt ((m / 3 : ℕ) : ℝ)) ^ 3 * Real.sqrt (q : ℝ)) +
          64 * (1 / 2 : ℝ) ^ start := by
  obtain ⟨C, hC, Jc, _, hc⟩ := candidate_exists_eulerPrefixLog_centered_close
  obtain ⟨Jp, hp⟩ := candidate_exists_centralBand_tilted_internalBarrier_probability_le
  refine ⟨C, hC, max Jc Jp, ?_⟩
  intro d start hstart m q hm hq y hy t htlo hthi x r hx hr
  obtain ⟨lower, hlower, hsubset⟩ := euler_internalBarrier_subset
    y start (m + q) m t x r C (hc d start (m + q) y (by omega) hy t htlo hthi)
  have h := hp d start (by omega) m q hm hq y hy t htlo hthi (fun _ => t)
    (by intro i; simp) (x + C) (r + 2 * C) (by positivity) (by positivity)
    lower (fun _ => x + C) (fun _ => le_rfl) hlower
  refine (measureReal_mono hsubset).trans ?_
  convert h using 1 <;> unfold candidateEulerDeletionPrefactor <;> ring




theorem candidate_sum_inverse_sqrt_succ_le (n : ℕ) :
    (∑ k ∈ Finset.range n, 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
      2 * Real.sqrt (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hpos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := by positivity
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
    have hsq' := Real.sq_sqrt (show (0 : ℝ) ≤ (n + 1 : ℕ) by positivity)
    have hstep : 2 * Real.sqrt (n : ℝ) +
        1 / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      apply (le_sub_iff_add_le').mp
      apply (div_le_iff₀ hpos).2
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
      nlinarith [hcast, sq_nonneg (Real.sqrt (n : ℝ) - Real.sqrt ((n + 1 : ℕ) : ℝ))]
    exact (add_le_add ih le_rfl).trans hstep

private theorem sum_suffix_inverse_sqrt_le (N : ℕ) (s : Finset ℕ)
    (hs : ∀ j ∈ s, j < N) :
    (∑ j ∈ s, 1 / Real.sqrt ((N - j : ℕ) : ℝ)) ≤ 2 * Real.sqrt (N : ℝ) := by
  classical
  let f : ℕ → ℕ := fun j => N - j - 1
  have hf : Set.InjOn f (s : Set ℕ) := by
    intro j hj k hk heq
    have hjN := hs j hj
    have hkN := hs k hk
    dsimp [f] at heq
    omega
  have hsub : s.image f ⊆ Finset.range N := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    have hjN := hs j hj
    simp only [Finset.mem_range]
    dsimp [f]
    omega
  calc
    _ = ∑ k ∈ s.image f, 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_image hf]
      apply Finset.sum_congr rfl
      intro j hj
      have hjN := hs j hj
      have heq : f j + 1 = N - j := by dsimp [f]; omega
      rw [heq]
    _ ≤ ∑ k ∈ Finset.range N, 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := candidate_sum_inverse_sqrt_succ_le N




theorem candidate_sum_internalBarrier_kernel_le
    (N a : ℕ) (ha : 3 ≤ a) (s : Finset ℕ)
    (hs : ∀ j ∈ s, a ≤ j ∧ j < N) :
    (∑ j ∈ s, 1 /
      ((Real.sqrt ((j / 3 : ℕ) : ℝ)) ^ 3 * Real.sqrt ((N - j : ℕ) : ℝ))) ≤
      2 * Real.sqrt (N : ℝ) / (Real.sqrt ((a / 3 : ℕ) : ℝ)) ^ 3 := by
  have haR : (0 : ℝ) < (a / 3 : ℕ) := by exact_mod_cast (show 0 < a / 3 by omega)
  have hsa : 0 < (Real.sqrt ((a / 3 : ℕ) : ℝ)) ^ 3 := by positivity
  calc
    _ ≤ ∑ j ∈ s, 1 /
        ((Real.sqrt ((a / 3 : ℕ) : ℝ)) ^ 3 * Real.sqrt ((N - j : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hqR : (0 : ℝ) < (N - j : ℕ) := by exact_mod_cast (show 0 < N - j by have := (hs j hj).2; omega)
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      gcongr
      exact (hs j hj).1
    _ = (1 / (Real.sqrt ((a / 3 : ℕ) : ℝ)) ^ 3) *
        ∑ j ∈ s, 1 / Real.sqrt ((N - j : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ (1 / (Real.sqrt ((a / 3 : ℕ) : ℝ)) ^ 3) * (2 * Real.sqrt (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_suffix_inverse_sqrt_le N s (fun j hj => (hs j hj).2))
        (by positivity)
    _ = _ := by ring

private theorem deletion_probability_le
    (y start N a : ℕ) (ha : 3 ≤ a) (s : Finset ℕ)
    (hs : ∀ j ∈ s, a ≤ j ∧ j < N) (t x r C : ℝ)
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (hp : ∀ j ∈ s,
      (Problem520.harperTiltedCubeLaw y t).real
        (candidateEulerInternalBarrierEvent y start N j t x r) ≤
      candidateEulerDeletionPrefactor C x r /
        ((Real.sqrt ((j / 3 : ℕ) : ℝ)) ^ 3 * Real.sqrt ((N - j : ℕ) : ℝ)) +
          64 * (1 / 2 : ℝ) ^ start) :
    (Problem520.harperTiltedCubeLaw y t).real
      (candidateEulerStrongBarrierDeletionEvent y start N t x r s) ≤
      candidateEulerDeletionPrefactor C x r *
        (2 * Real.sqrt (N : ℝ) / (Real.sqrt ((a / 3 : ℕ) : ℝ)) ^ 3) +
      (s.card : ℝ) * (64 * (1 / 2 : ℝ) ^ start) := by
  classical
  have hsubset : candidateEulerStrongBarrierDeletionEvent y start N t x r s ⊆
      ⋃ j ∈ s, candidateEulerInternalBarrierEvent y start N j t x r := by
    intro η hη
    obtain ⟨j, hj, hlarge⟩ := hη.2
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hη.1, hlarge⟩⟩
  have hP : 0 ≤ candidateEulerDeletionPrefactor C x r := by
    unfold candidateEulerDeletionPrefactor
    positivity
  calc
    _ ≤ (Problem520.harperTiltedCubeLaw y t).real
        (⋃ j ∈ s, candidateEulerInternalBarrierEvent y start N j t x r) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ ∑ j ∈ s, (Problem520.harperTiltedCubeLaw y t).real
        (candidateEulerInternalBarrierEvent y start N j t x r) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ s, (candidateEulerDeletionPrefactor C x r /
        ((Real.sqrt ((j / 3 : ℕ) : ℝ)) ^ 3 * Real.sqrt ((N - j : ℕ) : ℝ)) +
          64 * (1 / 2 : ℝ) ^ start) := Finset.sum_le_sum hp
    _ = candidateEulerDeletionPrefactor C x r *
        (∑ j ∈ s, 1 /
          ((Real.sqrt ((j / 3 : ℕ) : ℝ)) ^ 3 * Real.sqrt ((N - j : ℕ) : ℝ))) +
        (s.card : ℝ) * (64 * (1 / 2 : ℝ) ^ start) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        ring
      · simp
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (candidate_sum_internalBarrier_kernel_le N a ha s hs) hP) le_rfl





theorem candidate_exists_centralBand_eulerWeighted_strongBarrier_deletion_le :
    ∃ C ≥ 0, ∃ J : ℕ, ∀ d start : ℕ, J + d ≤ start →
      ∀ N a : ℕ, 3 ≤ a → ∀ s : Finset ℕ,
      (∀ j ∈ s, a ≤ j ∧ j < N) → ∀ y : ℕ,
      Problem520.harperBlockEndpoint (start + N) ≤ y →
      ∀ t : ℝ, (1 / 2 : ℝ) ^ (d + 1) < |t| → |t| ≤ (1 / 2 : ℝ) ^ d →
      ∀ x r : ℝ, 0 ≤ x → 0 ≤ r →
      (∫ ω in Problem520.harperPrimeRestriction y ⁻¹'
        candidateEulerStrongBarrierDeletionEvent y start N t x r s,
        Problem520.harperEulerDensity y ω t ∂Problem520.μ) ≤
      Problem520.primeEnergyNormalizer y *
        (candidateEulerDeletionPrefactor C x r *
          (2 * Real.sqrt (N : ℝ) / (Real.sqrt ((a / 3 : ℕ) : ℝ)) ^ 3) +
          (s.card : ℝ) * (64 * (1 / 2 : ℝ) ^ start)) := by
  obtain ⟨C, hC, J, hp⟩ := candidate_exists_centralBand_euler_internalBarrier_probability_le
  refine ⟨C, hC, J, ?_⟩
  intro d start hstart N a ha s hs y hy t htlo hthi x r hx hr
  have hprob := deletion_probability_le y start N a ha s hs t x r C hC hx hr
    (fun j hj => by
      have hjN := (hs j hj).2
      have hN : j + (N - j) = N := Nat.add_sub_of_le hjN.le
      have h := hp d start hstart j (N - j) (by have := (hs j hj).1; omega)
        (by omega) y (by simpa only [hN] using hy) t htlo hthi x r hx hr
      simpa only [hN] using h)
  have hdensity : (fun ω => Problem520.harperEulerDensity y ω t) =
      fun ω => Problem520.primeEnergyNormalizer y *
        Problem520.normalizedHarperEulerDensity y ω t := by
    funext ω
    unfold Problem520.normalizedHarperEulerDensity
    exact (mul_div_cancel₀ _ (Problem520.primeEnergyNormalizer_pos y).ne').symm
  rw [hdensity, integral_const_mul, ← Problem520.harperTiltedCubeLaw_real_apply_eq_omega]
  exact mul_le_mul_of_nonneg_left hprob (Problem520.primeEnergyNormalizer_pos y).le




def candidateFullEulerStrongBarrierDeletionEvent (start N : ℕ)
    (t U L bLo bHi : ℝ) (s : Finset ℕ) : Set Problem520.Omega :=
  {ω | bLo ≤ (1 / 2 : ℝ) * Real.log
      (Problem520.harperEulerDensity (Problem520.harperBlockEndpoint start) ω t) ∧
    (1 / 2 : ℝ) * Real.log
      (Problem520.harperEulerDensity (Problem520.harperBlockEndpoint start) ω t) ≤ bHi ∧
    (∀ k : Fin N, (1 / 2 : ℝ) * Real.log
      (Problem520.harperEulerDensity (Problem520.harperBlockEndpoint (start + (k.val + 1))) ω t) -
      ((k.val + 1 : ℕ) : ℝ) * Real.log 2 ≤ U) ∧
    ∃ j ∈ s, L ≤ (1 / 2 : ℝ) * Real.log
      (Problem520.harperEulerDensity (Problem520.harperBlockEndpoint (start + j)) ω t) -
      (j : ℝ) * Real.log 2}




theorem candidate_fullEuler_deletion_subset_range
    (y start N : ℕ) (hy : Problem520.harperBlockEndpoint (start + N) ≤ y)
    (t U L bLo bHi : ℝ) (s : Finset ℕ) (hs : ∀ j ∈ s, j ≤ N) :
    candidateFullEulerStrongBarrierDeletionEvent start N t U L bLo bHi s ⊆
      Problem520.harperPrimeRestriction y ⁻¹'
        candidateEulerStrongBarrierDeletionEvent y start N t
          (U - bLo) ((U - bLo) - (L - bHi)) s := by
  intro ω hω
  obtain ⟨hbLo, hbHi, hweak, j, hj, hstrong⟩ := hω
  refine ⟨?_, j, hj, ?_⟩
  · intro k
    rw [candidateEulerPrefixLog_eq_full_density_ratio y start (k.val + 1)
      ((Problem520.monotone_harperBlockEndpoint (by omega)).trans hy)]
    have hk := hweak k
    linarith
  · rw [candidateEulerPrefixLog_eq_full_density_ratio y start j
      ((Problem520.monotone_harperBlockEndpoint (by have := hs j hj; omega)).trans hy)]
    linarith




theorem candidate_fullEuler_deletion_mass_le_range
    (y start N : ℕ) (hy : Problem520.harperBlockEndpoint (start + N) ≤ y)
    (t U L bLo bHi : ℝ) (s : Finset ℕ) (hs : ∀ j ∈ s, j ≤ N) :
    (∫ ω in candidateFullEulerStrongBarrierDeletionEvent start N t U L bLo bHi s,
      Problem520.harperEulerDensity y ω t ∂Problem520.μ) ≤
    (∫ ω in Problem520.harperPrimeRestriction y ⁻¹'
      candidateEulerStrongBarrierDeletionEvent y start N t
        (U - bLo) ((U - bLo) - (L - bHi)) s,
      Problem520.harperEulerDensity y ω t ∂Problem520.μ) := by
  exact setIntegral_mono_set (Problem520.integrable_harperEulerDensity y t).integrableOn
    (Filter.Eventually.of_forall fun ω => (Problem520.harperEulerDensity_pos y ω t).le)
    (Filter.Eventually.of_forall (candidate_fullEuler_deletion_subset_range
      y start N hy t U L bLo bHi s hs))

end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperBivariateFejerUnsmoothing.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem1144

noncomputable section












theorem harperFejerMeasureScaled_tail_le_two_div
    {T r : Real} (hT : 0 < T) (hr : 2 ≤ r) :
    (Problem520.harperFejerMeasureScaled T).real
        {x : Real | r / T < |x|} ≤ 2 / r := by
  have hset : (T⁻¹ * ·) ⁻¹' {x : Real | r / T < |x|} =
      {x : Real | r < |x|} := by
    ext x
    simp only [preimage_setOf_eq, mem_setOf_eq]
    rw [show T⁻¹ * x = x / T by field_simp, abs_div, abs_of_pos hT,
      div_lt_div_iff_of_pos_right hT]
  rw [Problem520.harperFejerMeasureScaled,
    map_measureReal_apply (by fun_prop)
      (measurableSet_lt measurable_const measurable_abs), hset]
  exact Problem520.harperFejerMeasure_tail_le_two_div hr


theorem cdf_sub_eq_measureReal_Ioc
    (kappa : Measure Real) [IsProbabilityMeasure kappa]
    {a b : Real} (hab : a ≤ b) :
    cdf kappa b - cdf kappa a = kappa.real (Ioc a b) := by
  rw [cdf_eq_real, cdf_eq_real]
  have hsub : Iic a ⊆ Iic b := Iic_subset_Iic.mpr hab
  rw [← measureReal_diff hsub measurableSet_Iic]
  congr 1
  ext x
  simp only [mem_diff, Set.mem_Iic, Set.mem_Ioc]
  constructor
  · rintro ⟨hxb, hna⟩
    exact ⟨lt_of_not_ge hna, hxb⟩
  · rintro ⟨hax, hxb⟩
    exact ⟨hxb, not_le.mpr hax⟩



theorem cdf_product_eq_measureReal_translatedRectangle
    (kappa : Measure Real) [IsProbabilityMeasure kappa]
    {a b c d : Real} (hab : a ≤ b) (hcd : c ≤ d)
    (x : Real × Real) :
    (cdf kappa (b - x.1) - cdf kappa (a - x.1)) *
        (cdf kappa (d - x.2) - cdf kappa (c - x.2)) =
      (kappa.prod kappa).real
        (Ioc (a - x.1) (b - x.1) ×ˢ
          Ioc (c - x.2) (d - x.2)) := by
  rw [cdf_sub_eq_measureReal_Ioc kappa (by linarith),
    cdf_sub_eq_measureReal_Ioc kappa (by linarith),
    measureReal_prod_prod]



theorem one_sub_le_measureReal_Icc_of_tail_le
    (kappa : Measure Real) [IsProbabilityMeasure kappa]
    {delta alpha : Real}
    (htail : kappa.real {u : Real | delta < |u|} ≤ alpha) :
    1 - alpha ≤ kappa.real (Icc (-delta) delta) := by
  have hcompl : (Icc (-delta) delta)ᶜ = {u : Real | delta < |u|} := by
    ext u
    simp only [mem_compl_iff, Set.mem_Icc, mem_setOf_eq]
    rw [← abs_le, not_le]
  rw [← hcompl, measureReal_compl measurableSet_Icc,
    probReal_univ] at htail
  linarith



theorem centralSquare_subset_expandedTranslatedRectangle
    {a b c d delta : Real} {x : Real × Real}
    (hx : x ∈ Ioc a b ×ˢ Ioc c d) :
    Icc (-delta) delta ×ˢ Icc (-delta) delta ⊆
      Ioc (a - delta - x.1) (b + delta - x.1) ×ˢ
        Ioc (c - delta - x.2) (d + delta - x.2) := by
  intro u hu
  constructor
  · constructor <;> linarith [hx.1.1, hx.1.2, hu.1.1, hu.1.2]
  · constructor <;> linarith [hx.2.1, hx.2.2, hu.2.1, hu.2.2]


theorem one_sub_sq_le_expanded_cdf_product
    (kappa : Measure Real) [IsProbabilityMeasure kappa]
    {a b c d delta alpha : Real}
    (hab : a ≤ b) (hcd : c ≤ d) (hdelta : 0 ≤ delta)
    (halpha1 : alpha ≤ 1)
    (htail : kappa.real {u : Real | delta < |u|} ≤ alpha)
    {x : Real × Real} (hx : x ∈ Ioc a b ×ˢ Ioc c d) :
    (1 - alpha) ^ (2 : Nat) ≤
      (cdf kappa (b + delta - x.1) -
        cdf kappa (a - delta - x.1)) *
      (cdf kappa (d + delta - x.2) -
        cdf kappa (c - delta - x.2)) := by
  rw [cdf_product_eq_measureReal_translatedRectangle kappa
    (by linarith) (by linarith)]
  have hgood := one_sub_le_measureReal_Icc_of_tail_le
    kappa htail
  have hmono :
      (kappa.prod kappa).real
          (Icc (-delta) delta ×ˢ Icc (-delta) delta) ≤
        (kappa.prod kappa).real
          (Ioc (a - delta - x.1) (b + delta - x.1) ×ˢ
            Ioc (c - delta - x.2) (d + delta - x.2)) :=
    measureReal_mono
      (centralSquare_subset_expandedTranslatedRectangle hx)
  rw [measureReal_prod_prod] at hmono
  have hone : 0 ≤ 1 - alpha := by linarith
  calc
    (1 - alpha) ^ (2 : Nat) = (1 - alpha) * (1 - alpha) := by ring
    _ ≤ kappa.real (Icc (-delta) delta) *
        kappa.real (Icc (-delta) delta) := by
      gcongr
    _ ≤ _ := hmono




theorem integrable_bivariateCdfProduct
    (kappa : Measure Real) [IsProbabilityMeasure kappa]
    (mu : Measure (Real × Real)) [IsProbabilityMeasure mu]
    {a b c d : Real} (hab : a ≤ b) (hcd : c ≤ d) :
    Integrable (fun x : Real × Real ↦
      (cdf kappa (b - x.1) - cdf kappa (a - x.1)) *
        (cdf kappa (d - x.2) - cdf kappa (c - x.2))) mu := by
  let F : Real × Real → Real := fun x ↦
    (cdf kappa (b - x.1) - cdf kappa (a - x.1)) *
      (cdf kappa (d - x.2) - cdf kappa (c - x.2))
  have hFmeas : Measurable F := by
    exact (((monotone_cdf kappa).measurable.comp (by fun_prop)).sub
      ((monotone_cdf kappa).measurable.comp (by fun_prop))).mul
        (((monotone_cdf kappa).measurable.comp (by fun_prop)).sub
          ((monotone_cdf kappa).measurable.comp (by fun_prop)))
  have hF0 (x : Real × Real) : 0 ≤ F x := by
    apply mul_nonneg
    · exact sub_nonneg.mpr ((monotone_cdf kappa) (by linarith))
    · exact sub_nonneg.mpr ((monotone_cdf kappa) (by linarith))
  have hF1 (x : Real × Real) : F x ≤ 1 := by
    have h₁0 : 0 ≤ cdf kappa (b - x.1) - cdf kappa (a - x.1) := by
      exact sub_nonneg.mpr ((monotone_cdf kappa) (by linarith))
    have h₁1 : cdf kappa (b - x.1) - cdf kappa (a - x.1) ≤ 1 := by
      linarith [cdf_nonneg kappa (a - x.1), cdf_le_one kappa (b - x.1)]
    have h₂0 : 0 ≤ cdf kappa (d - x.2) - cdf kappa (c - x.2) := by
      exact sub_nonneg.mpr ((monotone_cdf kappa) (by linarith))
    have h₂1 : cdf kappa (d - x.2) - cdf kappa (c - x.2) ≤ 1 := by
      linarith [cdf_nonneg kappa (c - x.2), cdf_le_one kappa (d - x.2)]
    dsimp only [F]
    nlinarith
  change Integrable F mu
  refine (integrable_const (μ := mu) (1 : Real)).mono'
    hFmeas.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (hF0 x)]
  exact hF1 x



theorem one_sub_sq_mul_rectangleMass_le_smoothExpanded
    (kappa : Measure Real) [IsProbabilityMeasure kappa]
    (mu : Measure (Real × Real)) [IsProbabilityMeasure mu]
    {a b c d delta alpha : Real}
    (hab : a ≤ b) (hcd : c ≤ d) (hdelta : 0 ≤ delta)
    (halpha1 : alpha ≤ 1)
    (htail : kappa.real {u : Real | delta < |u|} ≤ alpha) :
    (1 - alpha) ^ (2 : Nat) *
        mu.real (Ioc a b ×ˢ Ioc c d) ≤
      harperBivariateSmoothRectangle kappa mu
        (a - delta) (b + delta) (c - delta) (d + delta) := by
  let F : Real × Real → Real := fun x ↦
    (cdf kappa (b + delta - x.1) -
      cdf kappa (a - delta - x.1)) *
    (cdf kappa (d + delta - x.2) -
      cdf kappa (c - delta - x.2))
  have hFint : Integrable F mu := by
    exact integrable_bivariateCdfProduct kappa mu
      (by linarith) (by linarith)
  have hF0 : ∀ x, 0 ≤ F x := by
    intro x
    apply mul_nonneg <;>
      exact sub_nonneg.mpr ((monotone_cdf kappa) (by linarith))
  calc
    (1 - alpha) ^ (2 : Nat) *
        mu.real (Ioc a b ×ˢ Ioc c d) ≤
        ∫ x in Ioc a b ×ˢ Ioc c d, F x ∂mu := by
      apply setIntegral_ge_of_const_le_real
        (measurableSet_Ioc.prod measurableSet_Ioc)
        (by finiteness)
      · intro x hx
        exact one_sub_sq_le_expanded_cdf_product kappa
          hab hcd hdelta halpha1 htail hx
      · exact hFint.integrableOn
    _ ≤ ∫ x, F x ∂mu :=
      setIntegral_le_integral hFint (ae_of_all _ hF0)
    _ = harperBivariateSmoothRectangle kappa mu
        (a - delta) (b + delta) (c - delta) (d + delta) := by
      rfl




theorem measureReal_translatedIoc_le_tail_of_not_mem_expanded
    (kappa : Measure Real) [IsFiniteMeasure kappa]
    {a b x delta alpha : Real} (hdelta : 0 ≤ delta)
    (htail : kappa.real {u : Real | delta < |u|} ≤ alpha)
    (hx : x ∉ Ioc (a - delta) (b + delta)) :
    kappa.real (Ioc (a - x) (b - x)) ≤ alpha := by
  have hcases : x ≤ a - delta ∨ b + delta < x := by
    simpa only [Set.mem_Ioc, not_and_or, not_lt, not_le] using hx
  apply (measureReal_mono (μ := kappa) ?_).trans htail
  intro u hu
  simp only [Set.mem_Ioc] at hu
  simp only [mem_setOf_eq]
  rcases hcases with hleft | hright
  · have hu0 : 0 ≤ u := by linarith [hu.1]
    rw [abs_of_nonneg hu0]
    linarith [hu.1]
  · have hu0 : u < 0 := by linarith [hu.2]
    rw [abs_of_neg hu0]
    linarith [hu.2]


theorem cdf_product_le_expandedRectangleIndicator_add_tail
    (kappa : Measure Real) [IsProbabilityMeasure kappa]
    {a b c d delta alpha : Real}
    (hab : a ≤ b) (hcd : c ≤ d) (hdelta : 0 ≤ delta)
    (halpha0 : 0 ≤ alpha)
    (htail : kappa.real {u : Real | delta < |u|} ≤ alpha)
    (x : Real × Real) :
    (cdf kappa (b - x.1) - cdf kappa (a - x.1)) *
        (cdf kappa (d - x.2) - cdf kappa (c - x.2)) ≤
      (Ioc (a - delta) (b + delta) ×ˢ
        Ioc (c - delta) (d + delta)).indicator (fun _ ↦ (1 : Real)) x +
          alpha := by
  rw [cdf_product_eq_measureReal_translatedRectangle kappa hab hcd]
  rw [measureReal_prod_prod]
  let q₁ := kappa.real (Ioc (a - x.1) (b - x.1))
  let q₂ := kappa.real (Ioc (c - x.2) (d - x.2))
  have hq₁0 : 0 ≤ q₁ := measureReal_nonneg
  have hq₂0 : 0 ≤ q₂ := measureReal_nonneg
  have hq₁1 : q₁ ≤ 1 := by
    dsimp only [q₁]
    simpa only [probReal_univ] using
      (measureReal_mono (μ := kappa)
        (show Ioc (a - x.1) (b - x.1) ⊆ (Set.univ) from
        subset_univ _))
  have hq₂1 : q₂ ≤ 1 := by
    dsimp only [q₂]
    simpa only [probReal_univ] using
      (measureReal_mono (μ := kappa)
        (show Ioc (c - x.2) (d - x.2) ⊆ (Set.univ) from
        subset_univ _))
  by_cases hx : x ∈ Ioc (a - delta) (b + delta) ×ˢ
      Ioc (c - delta) (d + delta)
  · rw [Set.indicator_of_mem hx]
    dsimp only [q₁, q₂] at hq₁0 hq₂0 hq₁1 hq₂1 ⊢
    nlinarith
  · rw [Set.indicator_of_notMem hx, zero_add]
    have hcoord :
        x.1 ∉ Ioc (a - delta) (b + delta) ∨
          x.2 ∉ Ioc (c - delta) (d + delta) := by
      simpa only [Set.mem_prod, not_and_or] using hx
    rcases hcoord with hx₁ | hx₂
    · have hq₁a : q₁ ≤ alpha :=
        measureReal_translatedIoc_le_tail_of_not_mem_expanded
          kappa hdelta htail hx₁
      dsimp only [q₁, q₂] at hq₁0 hq₂0 hq₁1 hq₂1 hq₁a ⊢
      nlinarith
    · have hq₂a : q₂ ≤ alpha :=
        measureReal_translatedIoc_le_tail_of_not_mem_expanded
          kappa hdelta htail hx₂
      dsimp only [q₁, q₂] at hq₁0 hq₂0 hq₁1 hq₂1 hq₂a ⊢
      nlinarith



theorem smoothRectangle_le_expandedRectangleMass_add_tail
    (kappa : Measure Real) [IsProbabilityMeasure kappa]
    (mu : Measure (Real × Real)) [IsProbabilityMeasure mu]
    {a b c d delta alpha : Real}
    (hab : a ≤ b) (hcd : c ≤ d) (hdelta : 0 ≤ delta)
    (halpha0 : 0 ≤ alpha)
    (htail : kappa.real {u : Real | delta < |u|} ≤ alpha) :
    harperBivariateSmoothRectangle kappa mu a b c d ≤
      mu.real (Ioc (a - delta) (b + delta) ×ˢ
        Ioc (c - delta) (d + delta)) + alpha := by
  let R : Set (Real × Real) :=
    Ioc (a - delta) (b + delta) ×ˢ Ioc (c - delta) (d + delta)
  let F : Real × Real → Real := fun x ↦
    (cdf kappa (b - x.1) - cdf kappa (a - x.1)) *
      (cdf kappa (d - x.2) - cdf kappa (c - x.2))
  let G : Real × Real → Real := fun x ↦
    R.indicator (fun _ ↦ (1 : Real)) x + alpha
  have hFint : Integrable F mu :=
    integrable_bivariateCdfProduct kappa mu hab hcd
  have hR : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioc
  have hGint : Integrable G mu := by
    exact ((integrable_const (μ := mu) (1 : Real)).indicator hR).add
      (integrable_const (μ := mu) alpha)
  have hpoint : ∀ x, F x ≤ G x := by
    intro x
    exact cdf_product_le_expandedRectangleIndicator_add_tail
      kappa hab hcd hdelta halpha0 htail x
  change (∫ x, F x ∂mu) ≤ _
  calc
    (∫ x, F x ∂mu) ≤ ∫ x, G x ∂mu :=
      integral_mono hFint hGint hpoint
    _ = mu.real R + alpha := by
      unfold G
      rw [integral_add
        ((integrable_const (μ := mu) (1 : Real)).indicator hR)
        (integrable_const (μ := mu) alpha),
        integral_indicator hR, setIntegral_const, integral_const,
        probReal_univ, smul_eq_mul, mul_one, one_smul]
    _ = _ := by rfl




theorem harperScheduledTwoHeightRectangleMass_le_gaussianExpanded
    (y j : Nat) (t s T : Real)
    {a b c d delta alpha : Real}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hT : 0 < T)
    (hfrequency :
      4 * T ≤ Real.sqrt (Problem520.harperBlockEndpoint j : Real))
    (hdelta : 0 ≤ delta) (halpha0 : 0 ≤ alpha)
    (halpha1 : alpha ≤ 1)
    (htail : (Problem520.harperFejerMeasureScaled T).real
      {u : Real | delta < |u|} ≤ alpha) :
    (1 - alpha) ^ (2 : Nat) *
        (harperTwoHeightPrimeBlockVectorLaw y
          (Problem520.harperScheduledPrimeBlock y j) t s).real
            (Ioc a b ×ˢ Ioc c d) ≤
      (harperTwoHeightGaussianLaw y
        (Problem520.harperScheduledPrimeBlock y j) t s).real
          (Ioc (a - 2 * delta) (b + 2 * delta) ×ˢ
            Ioc (c - 2 * delta) (d + 2 * delta)) +
        alpha +
        (2 * Real.pi)⁻¹ ^ (2 : Nat) *
          |(b + delta) - (a - delta)| *
          |(d + delta) - (c - delta)| *
          (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
            (512 * T ^ (5 : Nat) + 128 * T ^ (6 : Nat)) := by
  let kappa := Problem520.harperFejerMeasureScaled T
  let mu := harperTwoHeightPrimeBlockVectorLaw y
    (Problem520.harperScheduledPrimeBlock y j) t s
  let nu := harperTwoHeightGaussianLaw y
    (Problem520.harperScheduledPrimeBlock y j) t s
  let E : Real :=
    (2 * Real.pi)⁻¹ ^ (2 : Nat) *
      |(b + delta) - (a - delta)| *
      |(d + delta) - (c - delta)| *
      (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
        (512 * T ^ (5 : Nat) + 128 * T ^ (6 : Nat))
  have hlower := one_sub_sq_mul_rectangleMass_le_smoothExpanded
    kappa mu hab hcd hdelta halpha1 htail
  have hsmooth :=
    abs_harperScheduledTwoHeightSmoothRectangle_sub_gaussianLaw_le_unconditional
      y j t s T (a - delta) (b + delta) (c - delta) (d + delta)
      hT hfrequency
  have hsmoothOne :
      harperBivariateSmoothRectangle kappa mu
          (a - delta) (b + delta) (c - delta) (d + delta) ≤
        harperBivariateSmoothRectangle kappa nu
          (a - delta) (b + delta) (c - delta) (d + delta) + E := by
    have habs := le_abs_self
      (harperBivariateSmoothRectangle kappa mu
          (a - delta) (b + delta) (c - delta) (d + delta) -
        harperBivariateSmoothRectangle kappa nu
          (a - delta) (b + delta) (c - delta) (d + delta))
    have hle := habs.trans (by simpa only [kappa, mu, nu, E] using hsmooth)
    linarith
  have hupper := smoothRectangle_le_expandedRectangleMass_add_tail
    kappa nu
      (a := a - delta) (b := b + delta)
      (c := c - delta) (d := d + delta)
      (delta := delta) (alpha := alpha)
      (by linarith) (by linarith) hdelta halpha0 htail
  change (1 - alpha) ^ (2 : Nat) * mu.real (Ioc a b ×ˢ Ioc c d) ≤ _
  calc
    _ ≤ harperBivariateSmoothRectangle kappa mu
        (a - delta) (b + delta) (c - delta) (d + delta) := hlower
    _ ≤ harperBivariateSmoothRectangle kappa nu
        (a - delta) (b + delta) (c - delta) (d + delta) + E := hsmoothOne
    _ ≤ nu.real
          (Ioc ((a - delta) - delta) ((b + delta) + delta) ×ˢ
            Ioc ((c - delta) - delta) ((d + delta) + delta)) +
          alpha + E := by
      simpa only [add_comm, add_left_comm, add_assoc] using
        (add_le_add_right) hupper E
    _ = nu.real
          (Ioc (a - 2 * delta) (b + 2 * delta) ×ˢ
            Ioc (c - 2 * delta) (d + 2 * delta)) + alpha + E := by
      ring_nf
    _ = _ := by rfl



theorem harperScheduledTwoHeightRectangleMass_le_gaussianExpanded_explicit
    (y j : Nat) (t s T r : Real)
    {a b c d : Real} (hab : a ≤ b) (hcd : c ≤ d)
    (hT : 0 < T) (hr : 2 ≤ r)
    (hfrequency :
      4 * T ≤ Real.sqrt (Problem520.harperBlockEndpoint j : Real)) :
    (1 - 2 / r) ^ (2 : Nat) *
        (harperTwoHeightPrimeBlockVectorLaw y
          (Problem520.harperScheduledPrimeBlock y j) t s).real
            (Ioc a b ×ˢ Ioc c d) ≤
      (harperTwoHeightGaussianLaw y
        (Problem520.harperScheduledPrimeBlock y j) t s).real
          (Ioc (a - 2 * (r / T)) (b + 2 * (r / T)) ×ˢ
            Ioc (c - 2 * (r / T)) (d + 2 * (r / T))) +
        2 / r +
        (2 * Real.pi)⁻¹ ^ (2 : Nat) *
          |(b + r / T) - (a - r / T)| *
          |(d + r / T) - (c - r / T)| *
          (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
            (512 * T ^ (5 : Nat) + 128 * T ^ (6 : Nat)) := by
  apply harperScheduledTwoHeightRectangleMass_le_gaussianExpanded
    y j t s T hab hcd hT hfrequency
  · positivity
  · positivity
  · rw [div_le_one (by positivity : (0 : Real) < r)]
    linarith
  · simpa only using harperFejerMeasureScaled_tail_le_two_div hT hr

end
end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceGrowingHeightDeletion.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144

noncomputable section






theorem candidate_exists_growingHeight_tilted_internalBarrier_probability_le :
    ∃ J : ℕ, ∀ start M : ℕ, J ≤ start →
      (M : ℝ) ≤ candidateCovarianceHeightWindow start → ∀ m q : ℕ, 3 ≤ m → 0 < q → ∀ y : ℕ,
      Problem520.harperBlockEndpoint (start + (m + q)) ≤ y →
      ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M →
      ∀ u : Fin (m + q) → ℝ,
      (∀ i, |u i - t| * Real.log
        (Problem520.harperBlockEndpoint (start + i.val + 1) : ℝ) ≤ (1 / 64 : ℝ)) →
      ∀ x r : ℝ, 0 ≤ x → 0 ≤ r → ∀ lower upper : Fin (m + q) → ℝ,
      (∀ i, upper i ≤ x) →
      (∀ i, i.val + 1 = m → x - r ≤ lower i) →
      (Problem520.harperTiltedCubeLaw y t).real
        ((Problem520.harperScheduledCenteredBlockVectorVarying y start (m + q) t u) ⁻¹'
          Problem520.harperPartialSumBarrierSet lower upper) ≤
        Real.exp 2 * (8192 * (x + 4) * (r + 6) * (r + 4) /
          (Real.sqrt ((m / 3 : ℕ) : ℝ)) ^ 3 * (64 * (r + 6) / Real.sqrt (q : ℝ))) + 64 * (1 / 2 : ℝ) ^ start := by
  obtain ⟨Jc, hJc⟩ := Filter.eventually_atTop.mp
    Problem520.eventually_harperScheduledOffDiagonalModerateBoxBarrierProbability_le_exp_two_mul_gaussian_of_variance
  obtain ⟨Jv, hJv⟩ := candidate_exists_growingHeight_variance_quarter_half
  refine ⟨max 8 (max Jc Jv), ?_⟩
  intro start M hstart hM m q hm hq y hy t htlo hthi u hu x r hx hr lower upper hupper hterminal
  have hc : Jc ≤ start := by omega
  have hv : Jv ≤ start := by omega
  have h8 : 8 ≤ start := by omega
  let N := m + q
  let path := Problem520.harperScheduledCenteredBlockVectorVarying y start N t u
  let barrier := Problem520.harperPartialSumBarrierSet lower upper
  let box := Problem520.harperCoordinateBox (Problem520.harperScheduledModerateRadius start N)
  let V := Problem520.harperScheduledOffDiagonalGaussianVariance y start N t u
  let b := (8192 * (x + 4) * (r + 6) * (r + 4) / (Real.sqrt ((m / 3 : ℕ) : ℝ)) ^ 3) * (64 * (r + 6) / Real.sqrt (q : ℝ))
  have hvar (i : Fin N) := hJv start (start + i.val) M y hv (by omega) hM
    ((Problem520.monotone_harperBlockEndpoint (by dsimp [N] at *; omega)).trans hy)
    t htlo hthi (u i) (hu i)
  have hgauss :
      (Measure.pi (fun i : Fin N => Problem520.harperGaussianBlockLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) t (u i))).real
        (Problem520.harperExpandedPartialSumBarrierSet lower upper
          (Problem520.harperScheduledRelativeCellWidth start N)) ≤ b := by
    apply candidate_gaussianExpanded_internalBarrier_probability_le start m q hm hq V x r hx hr
      lower upper hupper hterminal
    · intro i
      exact_mod_cast (hvar i).1.le
    · intro i
      exact_mod_cast (hvar i).2.le
  have hmod : (Problem520.harperTiltedCubeLaw y t).real
      (path ⁻¹' (barrier ∩ box)) ≤ Real.exp 2 * b := by
    rw [Problem520.harperTiltedCubeLaw_real_preimage_centeredBlockVectorVarying_eq_pi
      y start N t u (barrier ∩ box)
      ((Problem520.measurableSet_harperPartialSumBarrierSet lower upper).inter
        (Problem520.measurableSet_harperCoordinateBox _))]
    exact (hJc start hc N y t u hvar lower upper).trans
      (mul_le_mul_of_nonneg_left hgauss (Real.exp_pos 2).le)
  have htail := Problem520.harperTiltedCubeLaw_real_preimage_moderateBox_compl_le
    t u h8 (fun i => (hvar i).2.le)
  have hsubset : path ⁻¹' barrier ⊆ path ⁻¹' (barrier ∩ box) ∪ path ⁻¹' boxᶜ := by
    intro η hη
    by_cases hbox : path η ∈ box
    · exact Or.inl ⟨hη, hbox⟩
    · exact Or.inr hbox
  calc
    _ ≤ (Problem520.harperTiltedCubeLaw y t).real
        (path ⁻¹' (barrier ∩ box) ∪ path ⁻¹' boxᶜ) := measureReal_mono hsubset
    _ ≤ (Problem520.harperTiltedCubeLaw y t).real (path ⁻¹' (barrier ∩ box)) +
        (Problem520.harperTiltedCubeLaw y t).real (path ⁻¹' boxᶜ) := measureReal_union_le _ _
    _ ≤ _ := add_le_add hmod htail


private theorem growingHeight_taylorAllowance_le_one (start : ℕ) :
    (4 / 3 : ℝ) * (Real.sqrt (Problem520.harperBlockEndpoint start : ℝ))⁻¹ ≤ 1 := by
  have he : (16 : ℝ) ≤ Problem520.harperBlockEndpoint start := by
    exact_mod_cast Problem520.harperBlockEndpoint_ge_sixteen start
  have hs : (4 : ℝ) ≤ Real.sqrt (Problem520.harperBlockEndpoint start : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact Problem520.harperBlockEndpoint_ge_sixteen start
  have hpos : 0 < Real.sqrt (Problem520.harperBlockEndpoint start : ℝ) := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  linarith

private theorem growingHeight_prefixLog_close_of_drift (y start n : ℕ) (t D : ℝ)
    (hD : ∀ k : Fin n,
      |Problem520.harperLogMainBlockMean y
        (Problem520.harperScheduledPrimeRangeFrom y start (k.val + 1)) t t -
          ((k.val + 1 : ℕ) : ℝ) * Real.log 2| ≤ D)
    (η : Problem520.HarperPrimeCube y) (k : Fin n) :
    |candidateEulerPrefixLog y start (k.val + 1) t η -
      Problem520.harperPathPartialSum
        (Problem520.harperScheduledCenteredBlockVectorVarying y start n t (fun _ => t) η) k| ≤
      D + 1 := by
  have hTaylor := (Problem520.abs_harperLogRangeFrom_sub_centered_add_mean_le
    y start (k.val + 1) t t η).trans (growingHeight_taylorAllowance_le_one start)
  rw [harper1144_centeredRangeFrom_eq_pathPartialSum y start n t η k] at hTaylor
  rw [candidateEulerPrefixLog_eq]
  have hd := hD k
  rw [abs_le] at hTaylor hd ⊢
  constructor <;> linarith [hTaylor.1, hTaylor.2, hd.1, hd.2]

private theorem growingHeight_euler_internalBarrier_subset
    (y start N j : ℕ) (t x r C : ℝ)
    (hclose : ∀ η : Problem520.HarperPrimeCube y, ∀ k : Fin N,
      |candidateEulerPrefixLog y start (k.val + 1) t η -
        Problem520.harperPathPartialSum
          (Problem520.harperScheduledCenteredBlockVectorVarying y start N t (fun _ => t) η) k| ≤ C) :
    ∃ lower : Fin N → ℝ,
      (∀ k, k.val + 1 = j → (x + C) - (r + 2 * C) ≤ lower k) ∧
      candidateEulerInternalBarrierEvent y start N j t x r ⊆
        (Problem520.harperScheduledCenteredBlockVectorVarying y start N t (fun _ => t)) ⁻¹'
          Problem520.harperPartialSumBarrierSet lower (fun _ => x + C) := by
  classical
  let path := Problem520.harperScheduledCenteredBlockVectorVarying y start N t (fun _ => t)
  let L : Fin N → ℝ := fun k =>
    -∑ η : Problem520.HarperPrimeCube y, |Problem520.harperPathPartialSum (path η) k|
  let lower : Fin N → ℝ := fun k => if k.val + 1 = j then x - r - C else L k
  refine ⟨lower, ?_, ?_⟩
  · intro k hk
    dsimp [lower]
    rw [if_pos hk]
    linarith
  · intro η hη
    apply Problem520.mem_harperPartialSumBarrierSet.mpr
    intro k
    have hc := abs_le.mp (hclose η k)
    have hu := hη.1 k
    refine ⟨?_, by linarith [hc.1]⟩
    dsimp [lower]
    split_ifs with hk
    · have hl := hη.2
      rw [hk] at hc
      linarith [hc.2]
    · have habs : |Problem520.harperPathPartialSum (path η) k| ≤
          ∑ ζ : Problem520.HarperPrimeCube y, |Problem520.harperPathPartialSum (path ζ) k| :=
        Finset.single_le_sum (f := fun ζ : Problem520.HarperPrimeCube y =>
          |Problem520.harperPathPartialSum (path ζ) k|)
          (fun ζ _ => abs_nonneg _) (Finset.mem_univ η)
      dsimp [L]
      exact (neg_le_neg habs).trans (neg_abs_le _)




theorem candidate_exists_growingHeight_eulerPrefixLog_centered_close :
    ∃ C ≥ 0, ∃ J : ℕ, ∀ start n M y : ℕ, J ≤ start →
      (M : ℝ) ≤ candidateCovarianceHeightWindow start →
      Problem520.harperBlockEndpoint (start + n) ≤ y →
      ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M →
      ∀ η : Problem520.HarperPrimeCube y, ∀ k : Fin n,
      |candidateEulerPrefixLog y start (k.val + 1) t η -
        Problem520.harperPathPartialSum
          (Problem520.harperScheduledCenteredBlockVectorVarying y start n t (fun _ => t) η) k| ≤ C := by
  obtain ⟨D, hD, J, hJ⟩ := candidate_exists_growingHeight_diagonalDrift_close
  refine ⟨D + 1, by positivity, J, ?_⟩
  intro start n M y hstart hM hy t htlo hthi η k
  exact growingHeight_prefixLog_close_of_drift y start n t D (fun i => hJ start (i.val + 1) M y
    hstart hM ((Problem520.monotone_harperBlockEndpoint (by omega)).trans hy) t htlo hthi) η k


theorem candidate_exists_growingHeight_euler_internalBarrier_probability_le :
    ∃ C ≥ 0, ∃ J : ℕ, ∀ start M : ℕ, J ≤ start →
      (M : ℝ) ≤ candidateCovarianceHeightWindow start →
      ∀ m q : ℕ, 3 ≤ m → 0 < q → ∀ y : ℕ,
      Problem520.harperBlockEndpoint (start + (m + q)) ≤ y →
      ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M → ∀ x r : ℝ, 0 ≤ x → 0 ≤ r →
      (Problem520.harperTiltedCubeLaw y t).real
        (candidateEulerInternalBarrierEvent y start (m + q) m t x r) ≤
      candidateEulerDeletionPrefactor C x r /
        ((Real.sqrt ((m / 3 : ℕ) : ℝ)) ^ 3 * Real.sqrt (q : ℝ)) +
          64 * (1 / 2 : ℝ) ^ start := by
  obtain ⟨C, hC, Jc, hc⟩ := candidate_exists_growingHeight_eulerPrefixLog_centered_close
  obtain ⟨Jp, hp⟩ := candidate_exists_growingHeight_tilted_internalBarrier_probability_le
  refine ⟨C, hC, max Jc Jp, ?_⟩
  intro start M hstart hM m q hm hq y hy t htlo hthi x r hx hr
  obtain ⟨lower, hlower, hsubset⟩ := growingHeight_euler_internalBarrier_subset y start (m + q) m t x r C
    (hc start (m + q) M y (by omega) hM hy t htlo hthi)
  have h := hp start M (by omega) hM m q hm hq y hy t htlo hthi (fun _ => t)
    (by intro i; simp) (x + C) (r + 2 * C) (by positivity) (by positivity)
    lower (fun _ => x + C) (fun _ => le_rfl) hlower
  refine (measureReal_mono hsubset).trans ?_
  convert h using 1 <;> unfold candidateEulerDeletionPrefactor <;> ring

private theorem growingHeight_deletion_probability_le
    (y start N a : ℕ) (ha : 3 ≤ a) (s : Finset ℕ)
    (hs : ∀ j ∈ s, a ≤ j ∧ j < N) (t x r C : ℝ)
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hr : 0 ≤ r)
    (hp : ∀ j ∈ s,
      (Problem520.harperTiltedCubeLaw y t).real
        (candidateEulerInternalBarrierEvent y start N j t x r) ≤
      candidateEulerDeletionPrefactor C x r /
        ((Real.sqrt ((j / 3 : ℕ) : ℝ)) ^ 3 * Real.sqrt ((N - j : ℕ) : ℝ)) +
          64 * (1 / 2 : ℝ) ^ start) :
    (Problem520.harperTiltedCubeLaw y t).real
      (candidateEulerStrongBarrierDeletionEvent y start N t x r s) ≤
      candidateEulerDeletionPrefactor C x r *
        (2 * Real.sqrt (N : ℝ) / (Real.sqrt ((a / 3 : ℕ) : ℝ)) ^ 3) +
      (s.card : ℝ) * (64 * (1 / 2 : ℝ) ^ start) := by
  classical
  have hsubset : candidateEulerStrongBarrierDeletionEvent y start N t x r s ⊆
      ⋃ j ∈ s, candidateEulerInternalBarrierEvent y start N j t x r := by
    intro η hη
    obtain ⟨j, hj, hlarge⟩ := hη.2
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hη.1, hlarge⟩⟩
  have hP : 0 ≤ candidateEulerDeletionPrefactor C x r := by
    unfold candidateEulerDeletionPrefactor
    positivity
  calc
    _ ≤ (Problem520.harperTiltedCubeLaw y t).real
        (⋃ j ∈ s, candidateEulerInternalBarrierEvent y start N j t x r) :=
      measureReal_mono hsubset (measure_ne_top _ _)
    _ ≤ ∑ j ∈ s, (Problem520.harperTiltedCubeLaw y t).real
        (candidateEulerInternalBarrierEvent y start N j t x r) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ s, (candidateEulerDeletionPrefactor C x r /
        ((Real.sqrt ((j / 3 : ℕ) : ℝ)) ^ 3 * Real.sqrt ((N - j : ℕ) : ℝ)) +
          64 * (1 / 2 : ℝ) ^ start) := Finset.sum_le_sum hp
    _ = candidateEulerDeletionPrefactor C x r *
        (∑ j ∈ s, 1 /
          ((Real.sqrt ((j / 3 : ℕ) : ℝ)) ^ 3 * Real.sqrt ((N - j : ℕ) : ℝ))) +
        (s.card : ℝ) * (64 * (1 / 2 : ℝ) ^ start) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        ring
      · simp
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (candidate_sum_internalBarrier_kernel_le N a ha s hs) hP) le_rfl





theorem candidate_exists_growingHeight_eulerWeighted_strongBarrier_deletion_le :
    ∃ C ≥ 0, ∃ J : ℕ, ∀ start M : ℕ, J ≤ start →
      (M : ℝ) ≤ candidateCovarianceHeightWindow start →
      ∀ N a : ℕ, 3 ≤ a → ∀ s : Finset ℕ,
      (∀ j ∈ s, a ≤ j ∧ j < N) → ∀ y : ℕ,
      Problem520.harperBlockEndpoint (start + N) ≤ y →
      ∀ t : ℝ, 1 ≤ |t| → |t| ≤ M → ∀ x r : ℝ, 0 ≤ x → 0 ≤ r →
      (∫ ω in Problem520.harperPrimeRestriction y ⁻¹'
        candidateEulerStrongBarrierDeletionEvent y start N t x r s,
        Problem520.harperEulerDensity y ω t ∂Problem520.μ) ≤
      Problem520.primeEnergyNormalizer y *
        (candidateEulerDeletionPrefactor C x r *
          (2 * Real.sqrt (N : ℝ) / (Real.sqrt ((a / 3 : ℕ) : ℝ)) ^ 3) +
          (s.card : ℝ) * (64 * (1 / 2 : ℝ) ^ start)) := by
  obtain ⟨C, hC, J, hp⟩ := candidate_exists_growingHeight_euler_internalBarrier_probability_le
  refine ⟨C, hC, J, ?_⟩
  intro start M hstart hM N a ha s hs y hy t htlo hthi x r hx hr
  have hprob := growingHeight_deletion_probability_le y start N a ha s hs t x r C hC hx hr
    (fun j hj => by
      have hjN := (hs j hj).2
      have hN : j + (N - j) = N := Nat.add_sub_of_le hjN.le
      have h := hp start M hstart hM j (N - j) (by have := (hs j hj).1; omega)
        (by omega) y (by simpa only [hN] using hy) t htlo hthi x r hx hr
      simpa only [hN] using h)
  have hdensity : (fun ω => Problem520.harperEulerDensity y ω t) =
      fun ω => Problem520.primeEnergyNormalizer y *
        Problem520.normalizedHarperEulerDensity y ω t := by
    funext ω
    unfold Problem520.normalizedHarperEulerDensity
    exact (mul_div_cancel₀ _ (Problem520.primeEnergyNormalizer_pos y).ne').symm
  rw [hdensity, integral_const_mul, ← Problem520.harperTiltedCubeLaw_real_apply_eq_omega]
  exact mul_le_mul_of_nonneg_left hprob (Problem520.primeEnergyNormalizer_pos y).le

end

end Erdos.Problem1144

end
