import Conjectures.Erdos.P1144.Part24
import Conjectures.Erdos.P1144.Part18
import Conjectures.Erdos.P1144.Part01
import Conjectures.Erdos.P1144.Part17
import Conjectures.Erdos.P1144.Part22
import Conjectures.Erdos.P1144.Part21
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Interval.Set.Union

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem520/HarperScheduledGaussianBarrier.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem520

noncomputable section

noncomputable def harperScheduledGaussianVariance
    (y start n : ℕ) (t : ℝ) (i : Fin n) : ℝ≥0 :=
  harperLinearBlockVarianceNNReal y
    (harperScheduledPrimeBlock y (start + i.val)) t t

noncomputable def harperScheduledGaussianProductMeasure
    (y start n : ℕ) (t : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i ↦ gaussianReal 0
    (harperScheduledGaussianVariance y start n t i)

instance harperScheduledGaussianProductMeasure_isProbabilityMeasure
    (y start n : ℕ) (t : ℝ) :
    IsProbabilityMeasure (harperScheduledGaussianProductMeasure y start n t) := by
  unfold harperScheduledGaussianProductMeasure
  infer_instance





end
end Erdos.Problem520

end

-- Adapted from Erdos/Problem520/HarperDyadicEnergyAssembly.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520










theorem integrableOn_harperEulerDensity_harperSignedDyadicBand
    (y : Nat) (omega : Omega) (positive : Bool) (d : Nat) :
    IntegrableOn (fun t : Real => harperEulerDensity y omega t)
      (harperSignedDyadicBand positive d) := by
  have hcont := continuous_harperEulerDensity_vertical y omega
  cases positive with
  | false =>
      exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ico_subset_Icc_self
  | true =>
      exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioc_subset_Icc_self

theorem integrableOn_harperEulerDensity_harperDyadicCore
    (y : Nat) (omega : Omega) (m : Nat) :
    IntegrableOn (fun t : Real => harperEulerDensity y omega t)
      (harperDyadicCore m) := by
  exact (continuous_harperEulerDensity_vertical y omega).continuousOn
    |>.integrableOn_compact isCompact_Icc

theorem disjoint_harperNegativeDyadicBand_harperDyadicCore_succ
    (d : Nat) :
    Disjoint (harperSignedDyadicBand false d)
      (harperDyadicCore (d + 1)) := by
  rw [Set.disjoint_left]
  intro t htBand htCore
  simp only [harperSignedDyadicBand, Bool.false_eq_true, if_false,
    Set.mem_Ico] at htBand
  simp only [harperDyadicCore, Set.mem_Icc] at htCore
  rw [harperDyadicRadius_succ] at htBand htCore
  linarith

theorem disjoint_harperNegativeBand_union_core_harperPositiveBand
    (d : Nat) :
    Disjoint
      (harperSignedDyadicBand false d ∪ harperDyadicCore (d + 1))
      (harperSignedDyadicBand true d) := by
  rw [Set.disjoint_left]
  intro t htLeft htPos
  rcases htLeft with htNeg | htCore
  · simp only [harperSignedDyadicBand, Bool.false_eq_true, if_false,
      Set.mem_Ico] at htNeg
    simp only [harperSignedDyadicBand, if_true, Set.mem_Ioc] at htPos
    rw [harperDyadicRadius_succ] at htNeg htPos
    linarith
  · simp only [harperDyadicCore, Set.mem_Icc] at htCore
    simp only [harperSignedDyadicBand, if_true, Set.mem_Ioc] at htPos
    rw [harperDyadicRadius_succ] at htCore htPos
    linarith


theorem harperEulerSetEnergy_dyadicCore_split
    (y d : Nat) (omega : Omega) :
    harperEulerSetEnergy y (harperDyadicCore d) omega =
      harperEulerSetEnergy y (harperSignedDyadicBand false d) omega +
        harperEulerSetEnergy y (harperDyadicCore (d + 1)) omega +
          harperEulerSetEnergy y
            (harperSignedDyadicBand true d) omega := by
  have hneg :=
    integrableOn_harperEulerDensity_harperSignedDyadicBand
      y omega false d
  have hcore := integrableOn_harperEulerDensity_harperDyadicCore
    y omega (d + 1)
  have hpos :=
    integrableOn_harperEulerDensity_harperSignedDyadicBand
      y omega true d
  unfold harperEulerSetEnergy
  rw [harperDyadicCore_split d,
    setIntegral_union
      (disjoint_harperNegativeBand_union_core_harperPositiveBand d)
      (measurableSet_harperSignedDyadicBand true d)
      (hneg.union hcore) hpos,
    setIntegral_union
      (disjoint_harperNegativeDyadicBand_harperDyadicCore_succ d)
      (measurableSet_harperDyadicCore (d + 1)) hneg hcore]
  ring


theorem harperEulerSetEnergy_dyadic_decomposition
    (y m : Nat) (omega : Omega) :
    harperEulerSetEnergy y (harperDyadicCore 0) omega =
      harperEulerSetEnergy y (harperDyadicCore m) omega +
        ∑ d ∈ Finset.range m,
          (harperEulerSetEnergy y
              (harperSignedDyadicBand false d) omega +
            harperEulerSetEnergy y
              (harperSignedDyadicBand true d) omega) := by
  induction m with
  | zero => simp
  | succ m ih =>
      calc
        harperEulerSetEnergy y (harperDyadicCore 0) omega =
            harperEulerSetEnergy y (harperDyadicCore m) omega +
              ∑ d ∈ Finset.range m,
                (harperEulerSetEnergy y
                    (harperSignedDyadicBand false d) omega +
                  harperEulerSetEnergy y
                    (harperSignedDyadicBand true d) omega) := ih
        _ = (harperEulerSetEnergy y
                (harperSignedDyadicBand false m) omega +
              harperEulerSetEnergy y (harperDyadicCore (m + 1)) omega +
              harperEulerSetEnergy y
                (harperSignedDyadicBand true m) omega) +
              ∑ d ∈ Finset.range m,
                (harperEulerSetEnergy y
                    (harperSignedDyadicBand false d) omega +
                  harperEulerSetEnergy y
                    (harperSignedDyadicBand true d) omega) := by
          rw [harperEulerSetEnergy_dyadicCore_split]
        _ = harperEulerSetEnergy y (harperDyadicCore (m + 1)) omega +
              ∑ d ∈ Finset.range (m + 1),
                (harperEulerSetEnergy y
                    (harperSignedDyadicBand false d) omega +
                  harperEulerSetEnergy y
                    (harperSignedDyadicBand true d) omega) := by
          rw [Finset.sum_range_succ]
          ring





theorem integral_harperEulerSetEnergy_clogCore_twoThird_le
    {y n : Nat} (hy : 2 ≤ y) (hn : 1 ≤ n) :
    (∫ omega,
      harperEulerSetEnergy y (harperDyadicCore (Nat.clog 2 n)) omega ^
        harperTwoThird ∂μ) ≤
      (harperExplicitMertensConstant / (n : Real)) ^
        harperTwoThird := by
  have hJ := integral_harperEulerSetEnergy_twoThird_le hy
    (measurableSet_harperDyadicCore (Nat.clog 2 n))
    (harperDyadicCore_finite (Nat.clog 2 n))
  have hvolume := volume_real_harperDyadicCore_clog_le_inv hn
  have hbase :
      harperExplicitMertensConstant *
          volume.real (harperDyadicCore (Nat.clog 2 n)) ≤
        harperExplicitMertensConstant / (n : Real) := by
    calc
      harperExplicitMertensConstant *
          volume.real (harperDyadicCore (Nat.clog 2 n)) ≤
          harperExplicitMertensConstant * (1 / (n : Real)) :=
        mul_le_mul_of_nonneg_left hvolume
          harperExplicitMertensConstant_pos.le
      _ = harperExplicitMertensConstant / (n : Real) := by ring
  exact hJ.trans (Real.rpow_le_rpow
    (mul_nonneg harperExplicitMertensConstant_pos.le measureReal_nonneg)
    hbase (by norm_num [harperTwoThird]))



theorem integral_harperEulerSetEnergy_core_zero_twoThird_le
    {y m : Nat} (hy : 2 ≤ y)
    {coreBudget : Real} {bandBudget : Bool → Nat → Real}
    (hcore :
      (∫ omega,
        harperEulerSetEnergy y (harperDyadicCore m) omega ^
          harperTwoThird ∂μ) ≤ coreBudget)
    (hband : ∀ positive d, d < m →
      (∫ omega,
        harperEulerSetEnergy y (harperSignedDyadicBand positive d) omega ^
          harperTwoThird ∂μ) ≤ bandBudget positive d) :
    (∫ omega,
      harperEulerSetEnergy y (harperDyadicCore 0) omega ^
        harperTwoThird ∂μ) ≤
      coreBudget + ∑ d ∈ Finset.range m,
        (bandBudget false d + bandBudget true d) := by
  have hy1 : 1 < y := by omega
  let core : Omega → Real := fun omega =>
    harperEulerSetEnergy y (harperDyadicCore m) omega
  let pair : Nat → Omega → Real := fun d omega =>
    harperEulerSetEnergy y (harperSignedDyadicBand false d) omega +
      harperEulerSetEnergy y (harperSignedDyadicBand true d) omega
  have hcoreNonneg : ∀ omega, 0 ≤ core omega := fun omega =>
    harperEulerSetEnergy_nonneg hy1
      (measurableSet_harperDyadicCore m) omega
  have hbandNonneg : ∀ positive d omega,
      0 ≤ harperEulerSetEnergy y
        (harperSignedDyadicBand positive d) omega :=
    fun positive d omega => harperEulerSetEnergy_nonneg hy1
      (measurableSet_harperSignedDyadicBand positive d) omega
  have hpairNonneg : ∀ d omega, 0 ≤ pair d omega := fun d omega =>
    (add_nonneg) (hbandNonneg false d omega) (hbandNonneg true d omega)
  have hpointwise (omega : Omega) :
      harperEulerSetEnergy y (harperDyadicCore 0) omega ^
          harperTwoThird ≤
        core omega ^ harperTwoThird +
          ∑ d ∈ Finset.range m, pair d omega ^ harperTwoThird := by
    rw [harperEulerSetEnergy_dyadic_decomposition y m omega]
    refine (Real.rpow_add_le_add_rpow
      (hcoreNonneg omega)
      (Finset.sum_nonneg fun d hd => hpairNonneg d omega)
      (by norm_num [harperTwoThird])
      (by norm_num [harperTwoThird])).trans ?_
    exact add_le_add (le_refl _)
      (finset_sum_rpow_twoThird_le (Finset.range m)
        (fun d => pair d omega)
        (fun d hd => hpairNonneg d omega))
  have hcoreInt : Integrable (fun omega => core omega ^ harperTwoThird) μ := by
    apply integrable_rpow_of_integrable_nonneg
      (integrable_harperEulerSetEnergy y
        (measurableSet_harperDyadicCore m)
        (harperDyadicCore_finite m)) hcoreNonneg
    · norm_num [harperTwoThird]
    · norm_num [harperTwoThird]
  have hpairInt : ∀ d, d ∈ Finset.range m →
      Integrable (fun omega => pair d omega ^ harperTwoThird) μ := by
    intro d hd
    have hneg := integrable_harperEulerSetEnergy y
      (measurableSet_harperSignedDyadicBand false d)
      (harperSignedDyadicBand_finite false d)
    have hpos := integrable_harperEulerSetEnergy y
      (measurableSet_harperSignedDyadicBand true d)
      (harperSignedDyadicBand_finite true d)
    apply integrable_rpow_of_integrable_nonneg (hneg.add hpos)
      (hpairNonneg d)
    · norm_num [harperTwoThird]
    · norm_num [harperTwoThird]
  have hrightInt : Integrable (fun omega =>
      core omega ^ harperTwoThird +
        ∑ d ∈ Finset.range m, pair d omega ^ harperTwoThird) μ :=
    hcoreInt.add (integrable_finsetSum (Finset.range m) hpairInt)
  calc
    (∫ omega,
        harperEulerSetEnergy y (harperDyadicCore 0) omega ^
          harperTwoThird ∂μ) ≤
        ∫ omega, (core omega ^ harperTwoThird +
          ∑ d ∈ Finset.range m, pair d omega ^ harperTwoThird) ∂μ := by
      apply integral_mono_of_nonneg
      · exact ae_of_all μ fun omega => Real.rpow_nonneg
          (harperEulerSetEnergy_nonneg hy1
            (measurableSet_harperDyadicCore 0) omega) _
      · exact hrightInt
      · exact ae_of_all μ hpointwise
    _ = (∫ omega, core omega ^ harperTwoThird ∂μ) +
        ∑ d ∈ Finset.range m,
          ∫ omega, pair d omega ^ harperTwoThird ∂μ := by
      rw [integral_add hcoreInt
        (integrable_finsetSum (Finset.range m) hpairInt),
        integral_finsetSum (Finset.range m) hpairInt]
    _ ≤ coreBudget + ∑ d ∈ Finset.range m,
        (bandBudget false d + bandBudget true d) := by
      apply add_le_add hcore
      apply Finset.sum_le_sum
      intro d hd
      have hpairPow (omega : Omega) :
          pair d omega ^ harperTwoThird ≤
            harperEulerSetEnergy y
                (harperSignedDyadicBand false d) omega ^ harperTwoThird +
              harperEulerSetEnergy y
                (harperSignedDyadicBand true d) omega ^ harperTwoThird := by
        exact Real.rpow_add_le_add_rpow
          (hbandNonneg false d omega) (hbandNonneg true d omega)
          (by norm_num [harperTwoThird]) (by norm_num [harperTwoThird])
      have hnegInt : Integrable (fun omega =>
          harperEulerSetEnergy y
            (harperSignedDyadicBand false d) omega ^ harperTwoThird) μ := by
        apply integrable_rpow_of_integrable_nonneg
          (integrable_harperEulerSetEnergy y
            (measurableSet_harperSignedDyadicBand false d)
            (harperSignedDyadicBand_finite false d))
          (hbandNonneg false d)
        · norm_num [harperTwoThird]
        · norm_num [harperTwoThird]
      have hposInt : Integrable (fun omega =>
          harperEulerSetEnergy y
            (harperSignedDyadicBand true d) omega ^ harperTwoThird) μ := by
        apply integrable_rpow_of_integrable_nonneg
          (integrable_harperEulerSetEnergy y
            (measurableSet_harperSignedDyadicBand true d)
            (harperSignedDyadicBand_finite true d))
          (hbandNonneg true d)
        · norm_num [harperTwoThird]
        · norm_num [harperTwoThird]
      calc
        (∫ omega, pair d omega ^ harperTwoThird ∂μ) ≤
            (∫ omega,
              harperEulerSetEnergy y
                (harperSignedDyadicBand false d) omega ^ harperTwoThird +
              harperEulerSetEnergy y
                (harperSignedDyadicBand true d) omega ^ harperTwoThird ∂μ) :=
          integral_mono (hpairInt d hd) (hnegInt.add hposInt) hpairPow
        _ = (∫ omega,
              harperEulerSetEnergy y
                (harperSignedDyadicBand false d) omega ^ harperTwoThird ∂μ) +
            ∫ omega,
              harperEulerSetEnergy y
                (harperSignedDyadicBand true d) omega ^ harperTwoThird ∂μ := by
          rw [integral_add hnegInt hposInt]
        _ ≤ bandBudget false d + bandBudget true d :=
          (add_le_add) (hband false d (Finset.mem_range.mp hd))
            (hband true d (Finset.mem_range.mp hd))

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianGramMaxima.lean.
section

open MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped BigOperators NNReal

namespace Erdos.Problem1144

/-- A difference in the actual Gaussian Gram law is centered Gaussian with
variance equal to the squared distance between its kernels. -/
theorem candidate_gaussian_gram_difference_map
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace V]
    (ν : Measure V) (f : ι → V → ℝ) (hf : ∀ i, MemLp (f i) 2 ν) (i j : ι) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (candidateWeightedGram ν f (fun _ => 1))).map (fun x => x i - x j) =
      gaussianReal 0 (∫ v, (f i v - f j v) ^ 2 ∂ν).toNNReal := by
  let A := candidateWeightedGram ν f (fun _ => 1)
  have hA : A.PosSemidef := candidateWeightedGram_posSemidef ν f (fun _ => 1)
    (fun i j => by simp only [one_mul]; exact (hf i).integrable_mul (hf j))
    (ae_of_all _ fun _ => Or.inl zero_le_one)
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i - EuclideanSpace.proj j
  have hL : (fun x : EuclideanSpace ℝ ι => x i - x j) = L := rfl
  rw [hL, IsGaussian.map_eq_gaussianReal]
  have hm : (∫ x, L x ∂multivariateGaussian (0 : EuclideanSpace ℝ ι) A) = 0 := by
    rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian]
    exact map_zero L
  change gaussianReal _ _ = _
  rw [hm, variance_eq_integral (show AEMeasurable L (multivariateGaussian 0 A) from
    L.measurable.aemeasurable), hm]
  simp only [sub_zero]
  congr 1
  congr 1
  exact candidate_gaussian_gram_difference_secondMoment ν f hf i j

/-- A common kernel-error bound gives an exponential maximum-error estimate
for the literal joint Gram Gaussian; no independence of coordinates is needed. -/
theorem candidate_gaussian_gram_coupling_exponential_le
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace V]
    (ν : Measure V) (f g : ι → V → ℝ)
    (hf : ∀ i, MemLp (f i) 2 ν) (hg : ∀ i, MemLp (g i) 2 ν)
    {v : ℝ≥0} (hvar : ∀ i, (∫ t, (f i t - g i t) ^ 2 ∂ν) ≤ v)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
      (candidateWeightedGram ν (Sum.elim f g) (fun _ => 1))).real
        {x | ∃ i, ε ≤ |x (Sum.inl i) - x (Sum.inr i)|} ≤
      2 * Fintype.card ι * Real.exp (-ε ^ 2 / (2 * v)) := by
  have hF (i : ι ⊕ ι) : MemLp (Sum.elim f g i) 2 ν := by
    cases i with
    | inl i => exact hf i
    | inr i => exact hg i
  exact candidate_gaussian_maximum_tail_le
    (fun i => ⟨(by fun_prop), candidate_gaussian_gram_difference_map ν (Sum.elim f g) hF
      (Sum.inl i) (Sum.inr i)⟩)
    (fun i => Real.toNNReal_le_iff_le_coe.mpr (hvar i)) hε

/-- Selected maxima transfer between two Gram laws with the Gaussian
exponential cost of their common kernel-error variance. -/
theorem candidate_gaussian_gram_selected_crossing_exponential_le
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace V]
    (ν : Measure V) (f g : ι → V → ℝ)
    (hf : ∀ i, MemLp (f i) 2 ν) (hg : ∀ i, MemLp (g i) 2 ν)
    {v : ℝ≥0} (hvar : ∀ i, (∫ t, (f i t - g i t) ^ 2 ∂ν) ≤ v)
    (J : Finset ι) (K : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (candidateWeightedGram ν g (fun _ => 1))).real {x | ∃ i ∈ J, K + ε < |x i|} ≤
    (multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (candidateWeightedGram ν f (fun _ => 1))).real {x | ∃ i ∈ J, K < |x i|} +
      2 * Fintype.card ι * Real.exp (-ε ^ 2 / (2 * v)) := by
  let F := Sum.elim f g
  have hF (i : ι ⊕ ι) : MemLp (F i) 2 ν := by
    cases i with
    | inl i => exact hf i
    | inr i => exact hg i
  let A := candidateWeightedGram ν F (fun _ => 1)
  have hA : A.PosSemidef := candidateWeightedGram_posSemidef ν F (fun _ => 1)
    (fun i j => by simp only [one_mul]; exact (hF i).integrable_mul (hF j))
    (ae_of_all _ fun _ => Or.inl zero_le_one)
  let Γ := multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι)) A
  have hmeas (c : ℝ) : MeasurableSet {x : EuclideanSpace ℝ ι | ∃ i ∈ J, c < |x i|} := by
    rw [show {x : EuclideanSpace ℝ ι | ∃ i ∈ J, c < |x i|} =
      ⋃ i ∈ J, {x | c < |x i|} by ext; simp]
    exact Finset.measurableSet_biUnion J fun i _ =>
      measurableSet_lt measurable_const (by fun_prop)
  have hprob (e : ι → ι ⊕ ι) (c : ℝ) :
      Γ.real {x | ∃ i ∈ J, c < |x (e i)|} =
        (multivariateGaussian (0 : EuclideanSpace ℝ ι) (A.submatrix e e)).real
          {x | ∃ i ∈ J, c < |x i|} := by
    have hmap := candidate_measurePreserving_gaussian_coordinates hA e
    change _ = ((multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (A.submatrix e e)) {x | ∃ i ∈ J, c < |x i|}).toReal
    rw [← hmap.map_eq, Measure.map_apply hmap.measurable (hmeas c)]
    rfl
  have hcover : {x : EuclideanSpace ℝ (ι ⊕ ι) | ∃ i ∈ J, K + ε < |x (Sum.inr i)|} ⊆
      {x | ∃ i ∈ J, K < |x (Sum.inl i)|} ∪
        {x | ∃ i, ε ≤ |x (Sum.inl i) - x (Sum.inr i)|} := by
    rintro x ⟨i, hi, hx⟩
    by_cases he : ε ≤ |x (Sum.inl i) - x (Sum.inr i)|
    · exact Or.inr ⟨i, he⟩
    · left
      refine ⟨i, hi, ?_⟩
      have htri := abs_sub_le (x (Sum.inr i)) (x (Sum.inl i)) 0
      rw [sub_zero, sub_zero, abs_sub_comm (x (Sum.inr i))] at htri
      linarith
  have h := (measureReal_mono (μ := Γ) hcover).trans (measureReal_union_le _ _)
  rw [hprob Sum.inr (K + ε), hprob Sum.inl K] at h
  exact h.trans (add_le_add (le_refl _)
    (candidate_gaussian_gram_coupling_exponential_le ν f g hf hg hvar hε))

/-- Averaged selected maxima pay only the logarithm of the grid cardinality
for a common random kernel-error variance. The kernels and selector may depend
on the same environment, and the conclusion concerns their actual Gram laws. -/
theorem candidate_integral_gaussian_gram_selected_crossing_log_variance_on_le
    {Ω V ι : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (ν : Measure V) [SFinite ν]
    (f g : ι → Ω → V → ℝ)
    (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (hf2 : ∀ ω i, MemLp (f i ω) 2 ν) (hg2 : ∀ ω i, MemLp (g i ω) 2 ν)
    (J : Ω → Finset ι) (hJ : ∀ i, MeasurableSet {ω | i ∈ J ω})
    (D : Set Ω) (hD : MeasurableSet D)
    (E : Ω → ℝ) (hE : Integrable E Q) (hE0 : ∀ ω, 0 ≤ E ω)
    (hvar : ∀ ω ∈ D, ∀ i, (∫ t, (f i ω t - g i ω t) ^ 2 ∂ν) ≤ E ω)
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ ω, (multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (candidateWeightedGram ν (fun i t => g i ω t) (fun _ => 1))).real
        {x | ∃ i ∈ J ω, K + ε < |x i|} ∂Q) ≤
    (∫ ω, (multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (candidateWeightedGram ν (fun i t => f i ω t) (fun _ => 1))).real
        {x | ∃ i ∈ J ω, K < |x i|} ∂Q) + Q.real Dᶜ +
      4 * Real.log (2 * Fintype.card ι) * (∫ ω, E ω ∂Q) / ε ^ 2 +
        1 / (2 * Fintype.card ι) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hl : 0 < Real.log (2 * Fintype.card ι) := Real.log_pos (by linarith)
  let v : ℝ≥0 := ⟨ε ^ 2 / (4 * Real.log (2 * Fintype.card ι)), by positivity⟩
  have hv : (0 : ℝ) < v := by change 0 < ε ^ 2 / (4 * Real.log (2 * Fintype.card ι)); positivity
  let c := 2 * (Fintype.card ι : ℝ) * Real.exp (-ε ^ 2 / (2 * v))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let F := fun ω => (multivariateGaussian (0 : EuclideanSpace ℝ ι)
    (candidateWeightedGram ν (fun i t => f i ω t) (fun _ => 1))).real
      {x | ∃ i ∈ J ω, K < |x i|}
  let G := fun ω => (multivariateGaussian (0 : EuclideanSpace ℝ ι)
    (candidateWeightedGram ν (fun i t => g i ω t) (fun _ => 1))).real
      {x | ∃ i ∈ J ω, K + ε < |x i|}
  have hFpos (ω : Ω) : (candidateWeightedGram ν (fun i t => f i ω t)
      (fun _ => 1)).PosSemidef := candidateWeightedGram_posSemidef ν _ _
    (fun i j => by simp only [one_mul]; exact (hf2 ω i).integrable_mul (hf2 ω j))
    (ae_of_all _ fun _ => Or.inl zero_le_one)
  have hGpos (ω : Ω) : (candidateWeightedGram ν (fun i t => g i ω t)
      (fun _ => 1)).PosSemidef := candidateWeightedGram_posSemidef ν _ _
    (fun i j => by simp only [one_mul]; exact (hg2 ω i).integrable_mul (hg2 ω j))
    (ae_of_all _ fun _ => Or.inl zero_le_one)
  have hiF : Integrable F Q := candidate_integrable_gaussian_selected_probability Q
    (candidate_measurable_random_gram ν f hf) hFpos J hJ K
  have hiG : Integrable G Q := candidate_integrable_gaussian_selected_probability Q
    (candidate_measurable_random_gram ν g hg) hGpos J hJ (K + ε)
  let bad := Dᶜ.indicator (fun _ => (1 : ℝ))
  have hibad : Integrable bad Q := (integrable_const _).indicator hD.compl
  have hpoint (ω : Ω) : G ω ≤ F ω + bad ω + E ω / v + c := by
    have hEdiv : 0 ≤ E ω / v := div_nonneg (hE0 ω) hv.le
    have hF0 : 0 ≤ F ω := measureReal_nonneg
    by_cases hωD : ω ∈ D
    · have hbad : bad ω = 0 := by simp [bad, hωD]
      rw [hbad, add_zero]
      by_cases hω : E ω ≤ v
      · have hh := candidate_gaussian_gram_selected_crossing_exponential_le ν
          (fun i t => f i ω t) (fun i t => g i ω t) (hf2 ω) (hg2 ω)
          (fun i => (hvar ω hωD i).trans hω) (J ω) K hε.le
        change G ω ≤ F ω + c at hh
        linarith
      · have hh : G ω ≤ 1 := measureReal_le_one
        have hrat : 1 ≤ E ω / v := (one_le_div hv).mpr (le_of_not_ge hω)
        linarith
    · have hbad : bad ω = 1 := by simp [bad, hωD]
      rw [hbad]
      have hh : G ω ≤ 1 := measureReal_le_one
      linarith
  have hint := integral_mono hiG (((hiF.add hibad).add (hE.div_const (v : ℝ))).add
    (integrable_const c)) hpoint
  simp only [Pi.add_apply] at hint
  rw [integral_add (show Integrable (fun ω => F ω + bad ω + E ω / v) Q from
      (hiF.add hibad).add (hE.div_const (v : ℝ))) (integrable_const c),
    integral_add (show Integrable (fun ω => F ω + bad ω) Q from hiF.add hibad)
      (hE.div_const (v : ℝ)), integral_add hiF hibad, integral_div, integral_const,
    probReal_univ, one_smul] at hint
  have hbadint : (∫ ω, bad ω ∂Q) = Q.real Dᶜ := by
    simpa [bad] using integral_indicator_const (μ := Q) (1 : ℝ) hD.compl
  rw [hbadint] at hint
  have he : -ε ^ 2 / (2 * (v : ℝ)) = -(2 * Real.log (2 * Fintype.card ι)) := by
    change -ε ^ 2 / (2 * (ε ^ 2 / (4 * Real.log (2 * Fintype.card ι)))) = _
    field_simp [hε.ne', hl.ne']
    ring
  have hceq : c = 1 / (2 * Fintype.card ι) := by
    dsimp [c]
    rw [he, Real.exp_neg,
      show 2 * Real.log (2 * Fintype.card ι) =
        Real.log (2 * Fintype.card ι) + Real.log (2 * Fintype.card ι) by ring,
      Real.exp_add, Real.exp_log (by positivity)]
    field_simp
  rw [hceq] at hint
  have hveq : (∫ ω, E ω ∂Q) / (v : ℝ) =
      4 * Real.log (2 * Fintype.card ι) * (∫ ω, E ω ∂Q) / ε ^ 2 := by
    change (∫ ω, E ω ∂Q) / (ε ^ 2 / (4 * Real.log (2 * Fintype.card ι))) = _
    field_simp
  rw [hveq] at hint
  exact hint

/-- Averaged selected maxima pay only the logarithm of the grid cardinality
for a common random kernel-error variance. The kernels and selector may depend
on the same environment, and the conclusion concerns their actual Gram laws. -/
theorem candidate_integral_gaussian_gram_selected_crossing_log_variance_le
    {Ω V ι : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (ν : Measure V) [SFinite ν]
    (f g : ι → Ω → V → ℝ)
    (hf : ∀ i, Measurable (Function.uncurry (f i)))
    (hg : ∀ i, Measurable (Function.uncurry (g i)))
    (hf2 : ∀ ω i, MemLp (f i ω) 2 ν) (hg2 : ∀ ω i, MemLp (g i ω) 2 ν)
    (J : Ω → Finset ι) (hJ : ∀ i, MeasurableSet {ω | i ∈ J ω})
    (E : Ω → ℝ) (hE : Integrable E Q) (hE0 : ∀ ω, 0 ≤ E ω)
    (hvar : ∀ ω i, (∫ t, (f i ω t - g i ω t) ^ 2 ∂ν) ≤ E ω)
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ ω, (multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (candidateWeightedGram ν (fun i t => g i ω t) (fun _ => 1))).real
        {x | ∃ i ∈ J ω, K + ε < |x i|} ∂Q) ≤
    (∫ ω, (multivariateGaussian (0 : EuclideanSpace ℝ ι)
      (candidateWeightedGram ν (fun i t => f i ω t) (fun _ => 1))).real
        {x | ∃ i ∈ J ω, K < |x i|} ∂Q) +
      4 * Real.log (2 * Fintype.card ι) * (∫ ω, E ω ∂Q) / ε ^ 2 +
        1 / (2 * Fintype.card ι) := by
  have h := candidate_integral_gaussian_gram_selected_crossing_log_variance_on_le
    Q ν f g hf hg hf2 hg2 J hJ Set.univ MeasurableSet.univ E hE hE0
    (fun ω _ i => hvar ω i) K hε
  simpa only [Set.compl_univ, measureReal_empty, add_zero] using h

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateTranslationPrimeBins.lean.
section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Erdos.Problem1144










noncomputable def candidateLogPrimeBin (z h : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊Real.exp z⌋₊ ⌊Real.exp (z + h)⌋₊).filter Nat.Prime

theorem candidate_mem_logPrimeBin_log_bounds {z h : ℝ} {p : ℕ}
    (hp : p ∈ candidateLogPrimeBin z h) :
    Nat.Prime p ∧ z < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ z + h := by
  obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpL, hpR⟩ := Finset.mem_Ioc.mp hpI
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpP.pos
  have hL : Real.exp z < p := by
    have hc : (⌊Real.exp z⌋₊ : ℝ) + 1 ≤ p := by exact_mod_cast hpL
    exact (Nat.lt_floor_add_one (Real.exp z)).trans_le hc
  have hR : (p : ℝ) ≤ Real.exp (z + h) :=
    (by exact_mod_cast hpR : (p : ℝ) ≤ ⌊Real.exp (z + h)⌋₊).trans
      (Nat.floor_le (Real.exp_pos _).le)
  exact ⟨hpP, (Real.lt_log_iff_exp_lt hp0).mpr hL, (Real.log_le_iff_le_exp hp0).mpr hR⟩

theorem candidate_logPrimeBin_weight_nonneg {z h : ℝ} {p : ℕ}
    (hp : p ∈ candidateLogPrimeBin z h) : 0 ≤ Real.log (p : ℝ) / p := by
  have hpP := (candidate_mem_logPrimeBin_log_bounds hp).1
  apply div_nonneg (Real.log_nonneg _) (Nat.cast_nonneg p)
  exact_mod_cast hpP.one_le







noncomputable def candidatePrimeStepEnergy (ω : Omega) (t T h : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, ∑ p ∈ candidateLogPrimeBin (T + (j : ℝ) * h) h,
    (Real.log (p : ℝ) / p) *
      (harperCandidateLogProcess ω (t - Real.log (p : ℝ)) / Real.sqrt (Real.log (p : ℝ)) -
        harperCandidateLogProcess ω (t - (T + (j : ℝ) * h + h)) /
          Real.sqrt (T + (j : ℝ) * h + h)) ^ 2


theorem candidate_integrable_primeStepEnergy (t T h : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ candidatePrimeStepEnergy ω t T h n) mu := by
  apply integrable_finsetSum
  intro j _
  apply integrable_finsetSum
  intro p _
  exact (candidate_integrable_logCoefficient_difference_sq
    (Real.log (p : ℝ)) (T + (j : ℝ) * h + h)
    (t - Real.log (p : ℝ)) (t - (T + (j : ℝ) * h + h))).const_mul _

theorem candidate_integral_primeStepEnergy_eq_sum (t T h : ℝ) (n : ℕ) :
    (∫ ω, candidatePrimeStepEnergy ω t T h n ∂mu) =
      ∑ j ∈ Finset.range n, ∑ p ∈ candidateLogPrimeBin (T + (j : ℝ) * h) h,
        (Real.log (p : ℝ) / p) *
          (∫ ω, (harperCandidateLogProcess ω (t - Real.log (p : ℝ)) /
            Real.sqrt (Real.log (p : ℝ)) -
              harperCandidateLogProcess ω (t - (T + (j : ℝ) * h + h)) /
                Real.sqrt (T + (j : ℝ) * h + h)) ^ 2 ∂mu) := by
  unfold candidatePrimeStepEnergy
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · intro p _
      exact (candidate_integrable_logCoefficient_difference_sq _ _ _ _).const_mul _
  · intro j _
    exact integrable_finsetSum _ fun p _ ↦
      (candidate_integrable_logCoefficient_difference_sq _ _ _ _).const_mul _


theorem candidate_integral_primeStepEnergy_le_of_mass
    {t T h L C : ℝ} {n : ℕ} (hT : 0 < T) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (htL : t - T + h ≤ L) (hC : 0 ≤ C)
    (hmass : ∀ j ∈ Finset.range n,
      Problem520.weightedPrimeReciprocalBlock ⌊Real.exp (T + (j : ℝ) * h)⌋₊
        ⌊Real.exp (T + (j : ℝ) * h + h)⌋₊ ≤ C * h) :
    (∫ ω, candidatePrimeStepEnergy ω t T h n ∂mu) ≤
      C * ((4 / T) * h * (1 + (n : ℝ) * h * Real.exp h) * (1 + L) +
        (h ^ 2 / T + 2 * h ^ 2 / T ^ 3) * ((n : ℝ) * h) * (1 + L)) := by
  let r : ℕ → ℕ := fun j ↦ n - 1 - j
  let z : ℕ → ℝ := fun j ↦ T + (r j : ℝ) * h
  let a := t - T - (n : ℝ) * h
  have hr (j : ℕ) (hj : j ∈ Finset.range n) : r j ∈ Finset.range n := by
    dsimp only [r]
    apply Finset.mem_range.mpr
    have := Finset.mem_range.mp hj
    omega
  have hcast (j : ℕ) (hj : j ∈ Finset.range n) : (r j : ℝ) + (j : ℝ) + 1 = (n : ℝ) := by
    have hnat : r j + j + 1 = n := by dsimp only [r]; have := Finset.mem_range.mp hj; omega
    exact_mod_cast hnat
  have heq (j : ℕ) (hj : j ∈ Finset.range n) :
      a + (j : ℝ) * h = t - (z j + h) ∧
        a + ((j + 1 : ℕ) : ℝ) * h = t - z j := by
    have hc := hcast j hj
    dsimp only [a, z]
    push_cast
    constructor <;> nlinarith
  have hcover : a + ((n + 1 : ℕ) : ℝ) * h ≤ L := by
    dsimp only [a]
    push_cast
    linarith
  have hbound := candidate_sum_weighted_logCoefficient_difference_sq_le
    (fun j ↦ candidateLogPrimeBin (z j) h)
    (fun _ p ↦ Real.log (p : ℝ) / p)
    (fun _ p ↦ Real.log (p : ℝ)) (fun j _ ↦ z j + h)
    (fun j _ ↦ t - (z j + h)) (fun _ p ↦ t - Real.log (p : ℝ))
    (a := a) (L := L) (h := h) (C := C) (T := T) (d := h) (n := n) (k := 1)
    hh hL hT hC hcover
    (fun _ _ _ hp ↦ candidate_logPrimeBin_weight_nonneg hp)
    (by intro j hj; exact hmass (r j) (hr j hj))
    (by intro j hj p hp
        have hlog := (candidate_mem_logPrimeBin_log_bounds hp).2.1
        have hn := mul_nonneg (Nat.cast_nonneg (r j)) hh
        dsimp only [z] at hlog
        linarith)
    (fun _ _ _ hp ↦ (candidate_mem_logPrimeBin_log_bounds hp).2.2)
    (by intro j hj p hp; have hb := (candidate_mem_logPrimeBin_log_bounds hp).2.1; linarith)
    (by intro j hj p hp; exact (heq j hj).1.le)
    (by intro j hj p hp; have hb := (candidate_mem_logPrimeBin_log_bounds hp).2.2; linarith)
    (by intro j hj p hp
        have hb := (candidate_mem_logPrimeBin_log_bounds hp).2.1
        rw [(heq j hj).2]
        linarith)
  simp only [Nat.cast_one, one_mul, mul_one] at hbound
  rw [candidate_integral_primeStepEnergy_eq_sum]
  have hreflect := Finset.sum_range_reflect
    (fun j ↦ ∑ p ∈ candidateLogPrimeBin (T + (j : ℝ) * h) h,
      (Real.log (p : ℝ) / p) *
        (∫ ω, (harperCandidateLogProcess ω (t - Real.log (p : ℝ)) /
          Real.sqrt (Real.log (p : ℝ)) -
            harperCandidateLogProcess ω (t - (T + (j : ℝ) * h + h)) /
              Real.sqrt (T + (j : ℝ) * h + h)) ^ 2 ∂mu)) n
  change _ ≤ _ at hbound
  dsimp only [z, r] at hbound
  rw [hreflect] at hbound
  exact hbound



theorem candidate_logPrimeBin_mass_le_two_mul {z h : ℝ} (hh : 0 < h)
    (herr : |Problem520.weightedPrimeReciprocalBlock
      ⌊Real.exp z⌋₊ ⌊Real.exp (z + h)⌋₊ / h - 1| ≤ 1) :
    Problem520.weightedPrimeReciprocalBlock
      ⌊Real.exp z⌋₊ ⌊Real.exp (z + h)⌋₊ ≤ 2 * h := by
  have he := (abs_le.mp herr).2
  exact (div_le_iff₀ hh).mp (by linarith)



theorem candidate_integral_primeStepEnergy_le
    {t T h L : ℝ} {n : ℕ} (hT : 0 < T) (hh : 0 < h) (hL : 0 ≤ L)
    (htL : t - T + h ≤ L)
    (herr : ∀ j ∈ Finset.range n,
      |Problem520.weightedPrimeReciprocalBlock ⌊Real.exp (T + (j : ℝ) * h)⌋₊
        ⌊Real.exp (T + (j : ℝ) * h + h)⌋₊ / h - 1| ≤ 1) :
    (∫ ω, candidatePrimeStepEnergy ω t T h n ∂mu) ≤
      2 * ((4 / T) * h * (1 + (n : ℝ) * h * Real.exp h) * (1 + L) +
        (h ^ 2 / T + 2 * h ^ 2 / T ^ 3) * ((n : ℝ) * h) * (1 + L)) := by
  exact candidate_integral_primeStepEnergy_le_of_mass hT hh.le hL htL (by norm_num)
    (fun j hj ↦ candidate_logPrimeBin_mass_le_two_mul hh (herr j hj))




theorem candidate_eventually_scaled_primeStepEnergy_lt
    (D q : ℝ) {ν ε : ℝ} (hD : 0 ≤ D) (hν : 0 < ν) (hνPNT : ν < 1 / 10)
    (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, ∀ n : ℕ,
      t - T ≤ D * T → (n : ℝ) * Real.exp (-(T ^ ν)) ≤ D * T →
      T ^ q * (∫ ω, candidatePrimeStepEnergy ω t T (Real.exp (-(T ^ ν))) n ∂mu) < ε := by
  let C := 2 * ((D + 2) * (4 * (D + 1) * Real.exp 1 + 3 * D))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hrate : Tendsto (fun T : ℝ ↦ C * (T ^ (q + 2) * Real.exp (-(T ^ ν))))
      atTop (𝓝 0) := by simpa using (candidate_tendsto_rpow_mul_mesh (q + 2) hν).const_mul C
  have hpnt := candidate_eventually_log_prime_bin_relative_error (D + 1) 0 hνPNT
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_order.mp hrate).2 ε hε, hpnt] with T hT hrateT hpntT
  intro t n ht hn
  let h := Real.exp (-(T ^ ν))
  have hh : 0 < h := Real.exp_pos _
  have hh1 : h ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (by linarith : 0 ≤ T) ν))
  have hT0 : 0 < T := by linarith
  have herr (j : ℕ) (hj : j ∈ Finset.range n) :
      |Problem520.weightedPrimeReciprocalBlock ⌊Real.exp (T + (j : ℝ) * h)⌋₊
        ⌊Real.exp (T + (j : ℝ) * h + h)⌋₊ / h - 1| ≤ 1 := by
    have hjR : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le
    have hjh := mul_le_mul_of_nonneg_right hjR hh.le
    have hm := hpntT (T + (j : ℝ) * h)
      ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh.le), by linarith⟩
    simpa only [Real.rpow_zero, one_mul] using hm.le
  have hfinite := candidate_integral_primeStepEnergy_le (t := t) (T := T) (h := h)
    (L := D * T + 1) (n := n) hT0 hh (by positivity) (by linarith) herr
  have hpoly := candidate_whiteStep_bound_le_polynomial hT hh.le hh1 hD
    (mul_nonneg (Nat.cast_nonneg n) hh.le) hn
  have hbound := hfinite.trans (mul_le_mul_of_nonneg_left hpoly (by norm_num : (0 : ℝ) ≤ 2))
  have hm := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hT0.le q)
  apply hm.trans_lt
  have heq : T ^ q * (2 * ((D + 2) * (4 * (D + 1) * Real.exp 1 + 3 * D) * h * T ^ 2)) =
      C * (T ^ (q + 2) * h) := by
    rw [Real.rpow_add hT0, Real.rpow_two]
    dsimp only [C]
    ring
  rw [heq]
  exact hrateT

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperMiddlePrimeScreen.lean.
section

open scoped BigOperators

namespace Erdos
namespace Problem1144
















abbrev MiddleScreenWorld (s : Finset ℕ) := (q : {q // q ∈ s}) → Bool



def middleScreenOverwrite
    (s : Finset ℕ) (eta : MiddleScreenWorld s) (omega : Omega) : Omega :=
  fun p ↦ if hp : p ∈ s then eta ⟨p, hp⟩ else omega p


def middleScreenWorldFlip
    {s : Finset ℕ} (q : {q // q ∈ s}) (eta : MiddleScreenWorld s) :
    MiddleScreenWorld s :=
  Function.update eta q (!eta q)

@[simp] theorem middleScreenWorldFlip_apply_self
    {s : Finset ℕ} (q : {q // q ∈ s}) (eta : MiddleScreenWorld s) :
    middleScreenWorldFlip q eta q = !eta q := by
  simp [middleScreenWorldFlip]

theorem middleScreenWorldFlip_involutive
    {s : Finset ℕ} (q : {q // q ∈ s}) :
    Function.Involutive (middleScreenWorldFlip q) := by
  intro eta
  funext r
  by_cases hrq : r = q
  · subst r
    simp [middleScreenWorldFlip]
  · simp [middleScreenWorldFlip, hrq]



theorem middleScreenOverwrite_worldFlip
    (s : Finset ℕ) (q : {q // q ∈ s})
    (eta : MiddleScreenWorld s) (omega : Omega) :
    middleScreenOverwrite s (middleScreenWorldFlip q eta) omega =
      freshSignFlip {q.1} (middleScreenOverwrite s eta omega) := by
  funext p
  by_cases hpq : p = q.1
  · subst p
    simp [middleScreenOverwrite, middleScreenWorldFlip, freshSignFlip,
      q.property]
  · by_cases hps : p ∈ s
    · have hsub : (⟨p, hps⟩ : {q // q ∈ s}) ≠ q := by
        intro h
        exact hpq (congrArg Subtype.val h)
      simp [middleScreenOverwrite, middleScreenWorldFlip, freshSignFlip,
        hps, hpq, hsub]
    · simp [middleScreenOverwrite, freshSignFlip, hps, hpq]


def middleScreenWorldFlipEquiv
    {s : Finset ℕ} (q : {q // q ∈ s}) :
    MiddleScreenWorld s ≃ MiddleScreenWorld s where
  toFun := middleScreenWorldFlip q
  invFun := middleScreenWorldFlip q
  left_inv := middleScreenWorldFlip_involutive q
  right_inv := middleScreenWorldFlip_involutive q



theorem sum_middleScreenWorld_gSquarefree_eq_zero_of_not_disjoint
    (s : Finset ℕ) (omega : Omega) {n : ℕ}
    (hn : Squarefree n) (hmeet : ¬ Disjoint s (sfKernel n)) :
    (∑ eta : MiddleScreenWorld s,
      gSquarefree (middleScreenOverwrite s eta omega) n) = 0 := by
  classical
  obtain ⟨q, hqs, hqker⟩ := Finset.not_disjoint_iff.mp hmeet
  let qsub : {q // q ∈ s} := ⟨q, hqs⟩
  let F : MiddleScreenWorld s → ℝ := fun eta ↦
    gSquarefree (middleScreenOverwrite s eta omega) n
  have hneg (eta : MiddleScreenWorld s) :
      F (middleScreenWorldFlip qsub eta) = -F eta := by
    simp only [F, gSquarefree_of_squarefree _ hn]
    rw [middleScreenOverwrite_worldFlip,
      f_freshSignFlip_singleton q (middleScreenOverwrite s eta omega) n,
      if_pos hqker]
  have hperm := (middleScreenWorldFlipEquiv qsub).sum_comp F
  have hsumNeg :
      (∑ eta : MiddleScreenWorld s,
          F ((middleScreenWorldFlipEquiv qsub) eta)) =
        -(∑ eta : MiddleScreenWorld s, F eta) := by
    calc
      (∑ eta : MiddleScreenWorld s,
          F ((middleScreenWorldFlipEquiv qsub) eta)) =
          ∑ eta : MiddleScreenWorld s, -F eta := by
            apply Finset.sum_congr rfl
            intro eta _heta
            exact hneg eta
      _ = -(∑ eta : MiddleScreenWorld s, F eta) :=
        by simp only [Finset.sum_neg_distrib]
  rw [hsumNeg] at hperm
  have : (∑ eta : MiddleScreenWorld s, F eta) = 0 := by linarith
  exact this



theorem gSquarefree_middleScreenOverwrite_eq_of_disjoint
    (s : Finset ℕ) (eta : MiddleScreenWorld s) (omega : Omega) {n : ℕ}
    (hdisj : Disjoint s (sfKernel n)) :
    gSquarefree (middleScreenOverwrite s eta omega) n =
      gSquarefree omega n := by
  classical
  by_cases hn : Squarefree n
  · simp only [gSquarefree_of_squarefree _ hn]
    unfold f
    apply Finset.prod_congr rfl
    intro q hq
    have hqNot : q ∉ s := by
      intro hqs
      exact (Finset.disjoint_left.mp hdisj hqs) hq
    simp [eps, middleScreenOverwrite, hqNot]
  · simp [gSquarefree_of_not_squarefree _ hn]


theorem sum_middleScreenWorld_gSquarefree
    (s : Finset ℕ) (omega : Omega) (n : ℕ) :
    (∑ eta : MiddleScreenWorld s,
      gSquarefree (middleScreenOverwrite s eta omega) n) =
      if Disjoint s (sfKernel n) then
        (2 ^ s.card : ℕ) * gSquarefree omega n
      else 0 := by
  classical
  by_cases hdisj : Disjoint s (sfKernel n)
  · rw [if_pos hdisj]
    simp_rw [gSquarefree_middleScreenOverwrite_eq_of_disjoint
      s _ omega hdisj]
    simp
  · rw [if_neg hdisj]
    by_cases hn : Squarefree n
    · exact sum_middleScreenWorld_gSquarefree_eq_zero_of_not_disjoint
        s omega hn hdisj
    · simp [gSquarefree_of_not_squarefree _ hn]


noncomputable def middlePrimeCoordinates (Y X : ℕ) : Finset ℕ :=
  (Finset.Ioc Y X).filter Nat.Prime

theorem mem_middlePrimeCoordinates {Y X p : ℕ} :
    p ∈ middlePrimeCoordinates Y X ↔ Y < p ∧ p ≤ X ∧ Nat.Prime p := by
  simp [middlePrimeCoordinates, and_assoc]


noncomputable def squarefreeSmoothCriticalSum
    (omega : Omega) (X N : ℕ) : ℝ := by
  classical
  exact
    ∑ n ∈ Finset.Icc 1 N,
      if IsXSmooth X n then
        gSquarefree omega n / Real.sqrt (n : ℝ)
      else 0



theorem disjoint_middlePrimeCoordinates_sfKernel_iff
    {Y X n : ℕ} (hn : Squarefree n) (hX : IsXSmooth X n) :
    Disjoint (middlePrimeCoordinates Y X) (sfKernel n) ↔
      IsXSmooth Y n := by
  constructor
  · intro hdisj p hpFactors
    have hpPrime : Nat.Prime p := Nat.prime_of_mem_primeFactors hpFactors
    have hpX : p ≤ X := hX p hpFactors
    by_contra hpY
    have hYp : Y < p := lt_of_not_ge hpY
    have hpMiddle : p ∈ middlePrimeCoordinates Y X :=
      mem_middlePrimeCoordinates.mpr ⟨hYp, hpX, hpPrime⟩
    have hpKernel : p ∈ sfKernel n :=
      (mem_sfKernel_iff_dvd_of_squarefree hn hpPrime).mpr
        (Nat.dvd_of_mem_primeFactors hpFactors)
    exact (Finset.disjoint_left.mp hdisj hpMiddle) hpKernel
  · intro hY
    rw [Finset.disjoint_left]
    intro p hpMiddle hpKernel
    have hpFactors : p ∈ n.primeFactors :=
      sfKernel_subset_primeFactors n hpKernel
    have hpLeY : p ≤ Y := hY p hpFactors
    exact (not_lt_of_ge hpLeY) (mem_middlePrimeCoordinates.mp hpMiddle).1



theorem mem_sfKernel_of_prime_dvd_of_lt_sq
    {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hpn : p ∣ n)
    (hnlt : n < p ^ 2) :
    p ∈ sfKernel n := by
  have hfacPos : 0 < n.factorization p :=
    hp.factorization_pos_of_dvd hn.ne' hpn
  have hfacLe : n.factorization p ≤ 1 := by
    by_contra hnot
    have htwo : 2 ≤ n.factorization p := by omega
    have hpSqDvd : p ^ 2 ∣ n :=
      (hp.pow_dvd_iff_le_factorization hn.ne').2 htwo
    have hpSqLe : p ^ 2 ≤ n := Nat.le_of_dvd hn hpSqDvd
    omega
  have hfac : n.factorization p = 1 := by omega
  rw [mem_sfKernel_iff_odd_factorization, hfac]
  simp




theorem disjoint_middlePrimeCoordinates_sfKernel_iff_of_lt_square
    {Y X N n : ℕ} (hN : N < Y ^ 2)
    (hnIcc : n ∈ Finset.Icc 1 N) (hnX : IsXSmooth X n) :
    Disjoint (middlePrimeCoordinates Y X) (sfKernel n) ↔
      IsXSmooth Y n := by
  constructor
  · intro hdisj p hpFactors
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpFactors
    have hpX : p ≤ X := hnX p hpFactors
    by_contra hpY
    have hYp : Y < p := lt_of_not_ge hpY
    have hpMiddle : p ∈ middlePrimeCoordinates Y X :=
      mem_middlePrimeCoordinates.mpr ⟨hYp, hpX, hpPrime⟩
    have hnPos : 0 < n :=
      lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hnIcc).1
    have hnLe : n ≤ N := (Finset.mem_Icc.mp hnIcc).2
    have hYSqPSq : Y ^ 2 < p ^ 2 :=
      Nat.pow_lt_pow_left hYp (by norm_num)
    have hnPSq : n < p ^ 2 := hnLe.trans_lt (hN.trans hYSqPSq)
    have hpKernel : p ∈ sfKernel n :=
      mem_sfKernel_of_prime_dvd_of_lt_sq hpPrime hnPos
        (Nat.dvd_of_mem_primeFactors hpFactors) hnPSq
    exact (Finset.disjoint_left.mp hdisj hpMiddle) hpKernel
  · intro hnY
    exact disjoint_sfKernel_of_isXSmooth_of_above hnY
      (middlePrimeCoordinates Y X) fun q hq ↦
        (mem_middlePrimeCoordinates.mp hq).1




theorem f_freshSignFlip_middlePrimeCoordinates_eq_neg
    (omega : Omega) {L X N n : ℕ} (hN : N < L ^ 2)
    (hnIcc : n ∈ Finset.Icc 1 N) (hnSq : Squarefree n)
    (hnX : IsXSmooth X n) (hnL : ¬ IsXSmooth L n) :
    f (freshSignFlip (middlePrimeCoordinates L X) omega) n =
      -f omega n := by
  classical
  have hn0 : n ≠ 0 :=
    Nat.ne_of_gt (lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hnIcc).1)
  obtain ⟨p, hpPrime, hLp, hpn⟩ :=
    (not_isXSmooth_iff_exists_large_prime_of_ne_zero L n hn0).mp hnL
  have hpFactors : p ∈ n.primeFactors := hpPrime.mem_primeFactors hpn hn0
  have hpX : p ≤ X := hnX p hpFactors
  have hpMiddle : p ∈ middlePrimeCoordinates L X :=
    mem_middlePrimeCoordinates.mpr ⟨hLp, hpX, hpPrime⟩
  have hpKernel : p ∈ sfKernel n :=
    (mem_sfKernel_iff_dvd_of_squarefree hnSq hpPrime).mpr hpn
  unfold f
  rw [← Finset.mul_prod_erase (sfKernel n)
      (fun q ↦ eps (freshSignFlip (middlePrimeCoordinates L X) omega) q)
      hpKernel,
    eps_freshSignFlip_of_mem _ omega hpMiddle]
  have hrest :
      ∏ q ∈ (sfKernel n).erase p,
          eps (freshSignFlip (middlePrimeCoordinates L X) omega) q =
        ∏ q ∈ (sfKernel n).erase p, eps omega q := by
    apply Finset.prod_congr rfl
    intro q hq
    have hqNe : q ≠ p := Finset.ne_of_mem_erase hq
    have hqNot : q ∉ middlePrimeCoordinates L X := by
      intro hqMiddle
      have hqData := mem_middlePrimeCoordinates.mp hqMiddle
      have hqKernel : q ∈ sfKernel n := Finset.mem_of_mem_erase hq
      have hqDvd : q ∣ n :=
        (mem_sfKernel_iff_dvd_of_squarefree hnSq hqData.2.2).mp hqKernel
      have hpq : p = q :=
        large_prime_unique_of_lt_square hN hnIcc hpPrime hLp hpn
          hqData.2.2 hqData.1 hqDvd
      exact hqNe hpq.symm
    exact eps_freshSignFlip_of_notMem _ omega hqNot
  rw [hrest, ← Finset.mul_prod_erase (sfKernel n) (eps omega) hpKernel]
  ring



noncomputable def squarefreeCriticalPrimeBand
    (omega : Omega) (L X N : ℕ) : ℝ :=
  squarefreeSmoothCriticalSum omega X N -
    squarefreeSmoothCriticalSum omega L N


noncomputable def squarefreeCriticalPrimeBandSet
    (L X N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun n =>
    Squarefree n ∧ IsXSmooth X n ∧ ¬ IsXSmooth L n







theorem trackBSquarefreeFreshProductSet_middlePrimeCoordinates
    {L X N : ℕ} (hN : N < L ^ 2) :
    trackBSquarefreeFreshProductSet (middlePrimeCoordinates L X) N =
      squarefreeCriticalPrimeBandSet L X N := by
  classical
  ext n
  constructor
  · intro hn
    rcases mem_trackBSquarefreeFreshProductSet.mp hn with ⟨a, ha, rfl⟩
    rcases a with ⟨p, m⟩
    rcases mem_trackBSquarefreeFreshPairs.mp ha with ⟨hpFresh, hm⟩
    have hpData := mem_middlePrimeCoordinates.mp hpFresh
    have hpPrime : Nat.Prime p := hpData.2.2
    have hmData := mem_trackBSquarefreeFreshCoeffSupport.mp hm
    have hmPos : 0 < m := lt_of_lt_of_le zero_lt_one hmData.1
    have hpmPos : 0 < p * m := Nat.mul_pos hpPrime.pos hmPos
    have hpmIcc : p * m ∈ Finset.Icc 1 N :=
      Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hpmPos, hmData.2.2.2.2.2⟩
    have hpmSq : Squarefree (p * m) :=
      trackBSquarefreeFreshProductSet_squarefree
        (fun q hq => (mem_middlePrimeCoordinates.mp hq).2.2) hn
    have hmSmooth : IsXSmooth L m :=
      isXSmooth_of_le_div_large hN hpData.1 hmData.2.1
    have hpmSmooth : IsXSmooth X (p * m) := by
      intro q hqFactors
      have hqPrime : Nat.Prime q := Nat.prime_of_mem_primeFactors hqFactors
      have hqDvd : q ∣ p * m := Nat.dvd_of_mem_primeFactors hqFactors
      rcases hqPrime.dvd_mul.mp hqDvd with hqp | hqm
      · have hqpEq : q = p :=
          ((hpPrime.dvd_iff_eq hqPrime.ne_one).mp hqp).symm
        simpa [hqpEq] using hpData.2.1
      · have hmNe : m ≠ 0 := hmPos.ne'
        have hqmFactors : q ∈ m.primeFactors :=
          hqPrime.mem_primeFactors hqm hmNe
        exact (hmSmooth q hqmFactors).trans
          (hpData.1.le.trans hpData.2.1)
    have hpmNotSmooth : ¬ IsXSmooth L (p * m) := by
      rw [not_isXSmooth_iff_exists_large_prime_of_ne_zero L (p * m)
        hpmPos.ne']
      exact ⟨p, hpPrime, hpData.1, dvd_mul_right p m⟩
    exact Finset.mem_filter.mpr
      ⟨hpmIcc, hpmSq, hpmSmooth, hpmNotSmooth⟩
  · intro hn
    rcases Finset.mem_filter.mp hn with
      ⟨hnIcc, hnSq, hnSmooth, hnNotSmooth⟩
    have hnPos : 0 < n :=
      lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hnIcc).1
    obtain ⟨p, hpPrime, hLp, hpn⟩ :=
      (not_isXSmooth_iff_exists_large_prime_of_ne_zero L n hnPos.ne').mp
        hnNotSmooth
    have hpFactors : p ∈ n.primeFactors :=
      hpPrime.mem_primeFactors hpn hnPos.ne'
    have hpX : p ≤ X := hnSmooth p hpFactors
    let m : ℕ := n / p
    have hpFresh : p ∈ middlePrimeCoordinates L X :=
      mem_middlePrimeCoordinates.mpr ⟨hLp, hpX, hpPrime⟩
    have hpLeN : p ≤ n := Nat.le_of_dvd hnPos hpn
    have hmPos : 0 < m := Nat.div_pos hpLeN hpPrime.pos
    have hmLe : m ≤ N / p :=
      Nat.div_le_div_right (Finset.mem_Icc.mp hnIcc).2
    have hmDvd : m ∣ n := Nat.div_dvd_of_dvd hpn
    have hmSq : Squarefree m := hnSq.squarefree_of_dvd hmDvd
    have hpmEq : p * m = n := by
      dsimp [m]
      exact Nat.mul_div_cancel' hpn
    have hpNotDvdM : ¬ p ∣ m := by
      intro hpDvdM
      have hppDvd : p * p ∣ n := by
        rw [← hpmEq]
        exact Nat.mul_dvd_mul_left p hpDvdM
      exact (Nat.squarefree_iff_prime_squarefree.mp hnSq p hpPrime) hppDvd
    have hmNoFresh :
        trackBNoFreshFactor (middlePrimeCoordinates L X) m := by
      rw [trackBNoFreshFactor, Finset.disjoint_left]
      intro q hqKernel hqFresh
      have hqFactors : q ∈ m.primeFactors :=
        sfKernel_subset_primeFactors m hqKernel
      have hqLeM : q ≤ m := Nat.le_of_mem_primeFactors hqFactors
      have hmLtL : m < L := quotient_lt_X_of_le_div_large hN hLp hmLe
      exact (not_lt_of_ge hqLeM)
        (hmLtL.trans (mem_middlePrimeCoordinates.mp hqFresh).1)
    have hpmLe : p * m ≤ N := by
      simpa [hpmEq] using (Finset.mem_Icc.mp hnIcc).2
    have hmSupport :
        m ∈ trackBSquarefreeFreshCoeffSupport
          (middlePrimeCoordinates L X) N p :=
      mem_trackBSquarefreeFreshCoeffSupport.mpr
        ⟨Nat.succ_le_of_lt hmPos, hmLe, hmSq, hpNotDvdM,
          hmNoFresh, hpmLe⟩
    rw [mem_trackBSquarefreeFreshProductSet]
    exact ⟨⟨p, m⟩,
      mem_trackBSquarefreeFreshPairs.mpr ⟨hpFresh, hmSupport⟩, hpmEq⟩


theorem squarefreeCriticalPrimeBand_eq_squarefreeWeightedSum
    (omega : Omega) {L X N : ℕ} (hLX : L ≤ X) :
    squarefreeCriticalPrimeBand omega L X N =
      squarefreeWeightedSum (squarefreeCriticalPrimeBandSet L X N)
        (fun n => (Real.sqrt (n : ℝ))⁻¹) omega := by
  classical
  unfold squarefreeCriticalPrimeBand squarefreeSmoothCriticalSum
    squarefreeWeightedSum squarefreeCriticalPrimeBandSet
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _hnIcc
  by_cases hnSq : Squarefree n
  · by_cases hnX : IsXSmooth X n
    · by_cases hnL : IsXSmooth L n
      · simp [hnSq, hnX, hnL, div_eq_mul_inv]
      · simp [hnSq, hnX, hnL, div_eq_mul_inv, mul_comm]
    · have hnL : ¬ IsXSmooth L n := by
        intro h
        exact hnX (fun p hp => (h p hp).trans hLX)
      simp [hnSq, hnX, hnL]
  · simp [hnSq, gSquarefree_of_not_squarefree]



theorem squarefreeCriticalPrimeBand_eq_trackBLinearPrimeCoreRaw
    (omega : Omega) {L X N : ℕ} (hLX : L ≤ X) (hN : N < L ^ 2) :
    squarefreeCriticalPrimeBand omega L X N =
      trackBLinearPrimeCoreRaw
        (fun _j _N => middlePrimeCoordinates L X)
        (trackBSquarefreeFreshLinearCoeff
          (fun _j _N => middlePrimeCoordinates L X)) omega 0 N := by
  rw [trackBLinearPrimeCoreRaw_sqfreeFreshCoeff_eq_squarefreeWeightedSum]
  · rw [trackBSquarefreeFreshProductSet_middlePrimeCoordinates hN]
    exact squarefreeCriticalPrimeBand_eq_squarefreeWeightedSum omega hLX
  · intro p hp
    exact (mem_middlePrimeCoordinates.mp hp).2.2





theorem measureReal_squarefreeCriticalPrimeBand_large_lower_of_varianceThreshold
    {L X N : ℕ} (hLX : L ≤ X) (hN : N < L ^ 2)
    (U delta : ℝ)
    (hdelta : delta ≤
      mu.real
        (trackBSquarefreeFreshVarianceThresholdEvent
          (middlePrimeCoordinates L X) N U)) :
    delta / 12 ≤
      mu.real {omega | U ≤ |squarefreeCriticalPrimeBand omega L X N|} := by
  have hcore :=
    measureReal_trackBSquarefreeFreshCoreLarge_lower_of_varianceThreshold
      (middlePrimeCoordinates L X) N U delta hdelta
  have hevent :
      trackBSquarefreeFreshCoreLargeEvent
          (middlePrimeCoordinates L X) N U =
        {omega | U ≤ |squarefreeCriticalPrimeBand omega L X N|} := by
    ext omega
    simp only [trackBSquarefreeFreshCoreLargeEvent, Set.mem_setOf_eq]
    rw [squarefreeCriticalPrimeBand_eq_trackBLinearPrimeCoreRaw omega hLX hN]
  rwa [hevent] at hcore



theorem squarefreeCriticalPrimeBand_freshSignFlip_eq_neg
    (omega : Omega) {L X N : ℕ} (hLX : L ≤ X) (hN : N < L ^ 2) :
    squarefreeCriticalPrimeBand
        (freshSignFlip (middlePrimeCoordinates L X) omega) L X N =
      -squarefreeCriticalPrimeBand omega L X N := by
  classical
  unfold squarefreeCriticalPrimeBand squarefreeSmoothCriticalSum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n hnIcc
  by_cases hnL : IsXSmooth L n
  · have hnX : IsXSmooth X n := by
      intro p hp
      exact (hnL p hp).trans hLX
    simp [hnL, hnX]
  · by_cases hnX : IsXSmooth X n
    · simp only [hnL, hnX, if_false, if_true, sub_zero]
      by_cases hnSq : Squarefree n
      · rw [gSquarefree_of_squarefree _ hnSq,
          gSquarefree_of_squarefree _ hnSq,
          f_freshSignFlip_middlePrimeCoordinates_eq_neg
            omega hN hnIcc hnSq hnX hnL]
        ring
      · simp [gSquarefree_of_not_squarefree _ hnSq]
    · simp [hnL, hnX]



theorem squarefreeSmoothCriticalSum_freshSignFlip_middlePrimeCoordinates
    (omega : Omega) (L X N : ℕ) :
    squarefreeSmoothCriticalSum
        (freshSignFlip (middlePrimeCoordinates L X) omega) L N =
      squarefreeSmoothCriticalSum omega L N := by
  classical
  unfold squarefreeSmoothCriticalSum
  apply Finset.sum_congr rfl
  intro n _hnIcc
  by_cases hnL : IsXSmooth L n
  · simp only [hnL, if_true]
    by_cases hnSq : Squarefree n
    · rw [gSquarefree_of_squarefree _ hnSq,
        gSquarefree_of_squarefree _ hnSq]
      apply congrArg (fun z : ℝ ↦ z / Real.sqrt (n : ℝ))
      apply f_freshSignFlip_eq_of_disjoint_sfKernel
      rw [Finset.disjoint_left]
      intro p hpMiddle hpKernel
      have hpFactors : p ∈ n.primeFactors :=
        sfKernel_subset_primeFactors n hpKernel
      exact (not_lt_of_ge (hnL p hpFactors))
        (mem_middlePrimeCoordinates.mp hpMiddle).1
    · simp [gSquarefree_of_not_squarefree _ hnSq]
  · simp [hnL]


theorem measureReal_squarefreeCriticalPrimeBand_reflection
    {L X N : ℕ} (hLX : L ≤ X) (hN : N < L ^ 2) (U : ℝ) :
    mu.real
        (shiftedFreshLargeEvent
          (fun omega ↦ squarefreeSmoothCriticalSum omega L N)
          (fun omega ↦ squarefreeCriticalPrimeBand omega L X N) U) =
      mu.real
        (shiftedFreshReflectedLargeEvent
          (fun omega ↦ squarefreeSmoothCriticalSum omega L N)
          (fun omega ↦ squarefreeCriticalPrimeBand omega L X N) U) := by
  apply measureReal_shiftedFreshLarge_eq_reflected_of_measurePreserving
    (fun omega ↦ squarefreeSmoothCriticalSum omega L N)
    (fun omega ↦ squarefreeCriticalPrimeBand omega L X N)
    U (freshSignFlip (middlePrimeCoordinates L X))
    (measurePreserving_freshSignFlip (middlePrimeCoordinates L X))
  · intro omega
    exact squarefreeSmoothCriticalSum_freshSignFlip_middlePrimeCoordinates
      omega L X N
  · intro omega
    exact squarefreeCriticalPrimeBand_freshSignFlip_eq_neg omega hLX hN




theorem measureReal_squarefreeSmoothCriticalSum_large_lower_of_primeBand
    {L X N : ℕ} (hLX : L ≤ X) (hN : N < L ^ 2) (U p : ℝ)
    (hband : p ≤ mu.real
      {omega | U ≤ |squarefreeCriticalPrimeBand omega L X N|}) :
    p / 2 ≤ mu.real
      {omega | U ≤ |squarefreeSmoothCriticalSum omega X N|} := by
  let A : Omega → ℝ := fun omega ↦ squarefreeSmoothCriticalSum omega L N
  let Z : Omega → ℝ := fun omega ↦ squarefreeCriticalPrimeBand omega L X N
  have hreflect :
      mu.real (shiftedFreshLargeEvent A Z U) =
        mu.real (shiftedFreshReflectedLargeEvent A Z U) := by
    simpa only [A, Z] using
      measureReal_squarefreeCriticalPrimeBand_reflection hLX hN U
  have hlower := measureReal_shiftedFreshLarge_lower_of_freshLarge
    A Z U p hreflect (by simpa [freshLargeEvent, Z] using hband)
  simpa [shiftedFreshLargeEvent, A, Z, squarefreeCriticalPrimeBand,
    sub_eq_add_neg, add_sub_cancel_left] using hlower



theorem sum_middleScreenWorld_squarefreeSmoothCriticalSum
    (omega : Omega) {Y X N : ℕ} (hYX : Y ≤ X) :
    (∑ eta : MiddleScreenWorld (middlePrimeCoordinates Y X),
      squarefreeSmoothCriticalSum
        (middleScreenOverwrite (middlePrimeCoordinates Y X) eta omega) X N) =
      (2 ^ (middlePrimeCoordinates Y X).card : ℕ) *
        squarefreeSmoothCriticalSum omega Y N := by
  classical
  let s := middlePrimeCoordinates Y X
  let scale : ℝ := (2 ^ s.card : ℕ)
  unfold squarefreeSmoothCriticalSum
  calc
    (∑ eta : MiddleScreenWorld s,
        ∑ n ∈ Finset.Icc 1 N,
          if IsXSmooth X n then
            gSquarefree (middleScreenOverwrite s eta omega) n /
              Real.sqrt (n : ℝ)
          else 0) =
        ∑ n ∈ Finset.Icc 1 N,
          ∑ eta : MiddleScreenWorld s,
            if IsXSmooth X n then
              gSquarefree (middleScreenOverwrite s eta omega) n /
                Real.sqrt (n : ℝ)
            else 0 := by
              rw [Finset.sum_comm]
    _ = ∑ n ∈ Finset.Icc 1 N,
          scale *
            (if IsXSmooth Y n then
              gSquarefree omega n / Real.sqrt (n : ℝ)
            else 0) := by
      apply Finset.sum_congr rfl
      intro n _hnIcc
      by_cases hnX : IsXSmooth X n
      · simp only [hnX, if_true]
        rw [← Finset.sum_div,
          sum_middleScreenWorld_gSquarefree]
        by_cases hnsq : Squarefree n
        · have hiff : Disjoint s (sfKernel n) ↔ IsXSmooth Y n := by
            simpa only [s] using
              disjoint_middlePrimeCoordinates_sfKernel_iff hnsq hnX
          by_cases hnY : IsXSmooth Y n
          · have hdisj : Disjoint s (sfKernel n) := hiff.mpr hnY
            simp only [hdisj, if_true, hnY, scale]
            ring
          · have hmeet : ¬ Disjoint s (sfKernel n) := by
              exact fun hdisj => hnY (hiff.mp hdisj)
            simp [hmeet, hnY]
        · simp [gSquarefree_of_not_squarefree _ hnsq]
      · have hnY : ¬ IsXSmooth Y n := by
          intro hY
          apply hnX
          intro p hp
          exact (hY p hp).trans hYX
        simp [hnX, hnY]
    _ = (2 ^ s.card : ℕ) *
          ∑ n ∈ Finset.Icc 1 N,
            if IsXSmooth Y n then
              gSquarefree omega n / Real.sqrt (n : ℝ)
            else 0 := by
      rw [Finset.mul_sum]



theorem sup_sum_le_sum_sup_middleScreen
    {I : Type*} (cloud : Finset I) (hcloud : cloud.Nonempty)
    (s : Finset ℕ) (F : I → MiddleScreenWorld s → ℝ) :
    cloud.sup' hcloud (fun i ↦ ∑ eta, F i eta) ≤
      ∑ eta, cloud.sup' hcloud (fun i ↦ F i eta) := by
  apply Finset.sup'_le hcloud
  intro i hi
  exact Finset.sum_le_sum fun eta _heta ↦ Finset.le_sup' (fun j ↦ F j eta) hi




theorem squarefreeSmoothCriticalSum_sup_le_sum_screenSup
    (cloud : Finset ℕ) (hcloud : cloud.Nonempty)
    (omega : Omega) {Y X : ℕ} (hYX : Y ≤ X) :
    cloud.sup' hcloud (fun N ↦
        (2 ^ (middlePrimeCoordinates Y X).card : ℕ) *
          squarefreeSmoothCriticalSum omega Y N) ≤
      ∑ eta : MiddleScreenWorld (middlePrimeCoordinates Y X),
        cloud.sup' hcloud (fun N ↦
          squarefreeSmoothCriticalSum
            (middleScreenOverwrite (middlePrimeCoordinates Y X) eta omega) X N) := by
  let s := middlePrimeCoordinates Y X
  have hconvex := sup_sum_le_sum_sup_middleScreen cloud hcloud s
    (fun N eta ↦ squarefreeSmoothCriticalSum
      (middleScreenOverwrite s eta omega) X N)
  have hfiber (N : ℕ) :
      (∑ eta : MiddleScreenWorld s,
        squarefreeSmoothCriticalSum (middleScreenOverwrite s eta omega) X N) =
        (2 ^ s.card : ℕ) * squarefreeSmoothCriticalSum omega Y N := by
    simpa only [s] using
      sum_middleScreenWorld_squarefreeSmoothCriticalSum omega hYX
  simpa only [hfiber] using hconvex







theorem f_middleScreenOverwrite_eq_of_disjoint
    (s : Finset ℕ) (eta : MiddleScreenWorld s) (omega : Omega) (n : ℕ)
    (hdisj : Disjoint s (sfKernel n)) :
    f (middleScreenOverwrite s eta omega) n = f omega n := by
  classical
  unfold f
  apply Finset.prod_congr rfl
  intro q hq
  have hqNot : q ∉ s := by
    intro hqs
    exact (Finset.disjoint_left.mp hdisj hqs) hq
  simp [eps, middleScreenOverwrite, hqNot]



theorem sum_middleScreenWorld_f_eq_zero_of_not_disjoint
    (s : Finset ℕ) (omega : Omega) {n : ℕ}
    (hmeet : ¬ Disjoint s (sfKernel n)) :
    (∑ eta : MiddleScreenWorld s,
      f (middleScreenOverwrite s eta omega) n) = 0 := by
  classical
  obtain ⟨q, hqs, hqker⟩ := Finset.not_disjoint_iff.mp hmeet
  let qsub : {q // q ∈ s} := ⟨q, hqs⟩
  let F : MiddleScreenWorld s → ℝ := fun eta ↦
    f (middleScreenOverwrite s eta omega) n
  have hneg (eta : MiddleScreenWorld s) :
      F (middleScreenWorldFlip qsub eta) = -F eta := by
    unfold F f
    rw [middleScreenOverwrite_worldFlip,
      ← Finset.mul_prod_erase (sfKernel n)
        (fun p ↦ eps (freshSignFlip {q} (middleScreenOverwrite s eta omega)) p)
        hqker,
      eps_freshSignFlip_of_mem {q} (middleScreenOverwrite s eta omega) (by simp)]
    have hrest :
        ∏ p ∈ (sfKernel n).erase q,
            eps (freshSignFlip {q} (middleScreenOverwrite s eta omega)) p =
          ∏ p ∈ (sfKernel n).erase q,
            eps (middleScreenOverwrite s eta omega) p := by
      apply Finset.prod_congr rfl
      intro p hp
      exact eps_freshSignFlip_of_notMem {q}
        (middleScreenOverwrite s eta omega)
        (by simpa using Finset.ne_of_mem_erase hp)
    rw [hrest,
      ← Finset.mul_prod_erase (sfKernel n)
        (fun p ↦ eps (middleScreenOverwrite s eta omega) p) hqker]
    ring
  have hperm := (middleScreenWorldFlipEquiv qsub).sum_comp F
  have hsumNeg :
      (∑ eta : MiddleScreenWorld s,
          F ((middleScreenWorldFlipEquiv qsub) eta)) =
        -(∑ eta : MiddleScreenWorld s, F eta) := by
    calc
      (∑ eta : MiddleScreenWorld s,
          F ((middleScreenWorldFlipEquiv qsub) eta)) =
          ∑ eta : MiddleScreenWorld s, -F eta := by
            apply Finset.sum_congr rfl
            intro eta _heta
            exact hneg eta
      _ = -(∑ eta : MiddleScreenWorld s, F eta) := by
        simp only [Finset.sum_neg_distrib]
  rw [hsumNeg] at hperm
  change (∑ eta : MiddleScreenWorld s,
    f (middleScreenOverwrite s eta omega) n) = 0
  change (∑ eta : MiddleScreenWorld s, F eta) = 0
  linarith




theorem sum_middleScreenWorld_f
    (s : Finset ℕ) (omega : Omega) (n : ℕ) :
    (∑ eta : MiddleScreenWorld s,
      f (middleScreenOverwrite s eta omega) n) =
      if Disjoint s (sfKernel n) then
        (2 ^ s.card : ℕ) * f omega n
      else 0 := by
  classical
  by_cases hdisj : Disjoint s (sfKernel n)
  · rw [if_pos hdisj]
    simp_rw [f_middleScreenOverwrite_eq_of_disjoint s _ omega n hdisj]
    simp
  · rw [if_neg hdisj]
    exact sum_middleScreenWorld_f_eq_zero_of_not_disjoint s omega hdisj




noncomputable def completeMiddleScreenResidualSum
    (omega : Omega) (Y X N : ℕ) : ℝ := by
  classical
  exact
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => IsXSmooth X n),
      if Disjoint (middlePrimeCoordinates Y X) (sfKernel n) then
        f omega n
      else 0


noncomputable def completeMiddleScreenResidualProcess
    (omega : Omega) (Y X N : ℕ) : ℝ :=
  completeMiddleScreenResidualSum omega Y X N / Real.sqrt (N : ℝ)




theorem sum_middleScreenWorld_smoothSum
    (omega : Omega) (Y X N : ℕ) :
    (∑ eta : MiddleScreenWorld (middlePrimeCoordinates Y X),
      smoothSum
        (middleScreenOverwrite (middlePrimeCoordinates Y X) eta omega) X N) =
      (2 ^ (middlePrimeCoordinates Y X).card : ℕ) *
        completeMiddleScreenResidualSum omega Y X N := by
  classical
  let s := middlePrimeCoordinates Y X
  unfold smoothSum completeMiddleScreenResidualSum
  calc
    (∑ eta : MiddleScreenWorld s,
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => IsXSmooth X n),
          f (middleScreenOverwrite s eta omega) n) =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => IsXSmooth X n),
        ∑ eta : MiddleScreenWorld s,
          f (middleScreenOverwrite s eta omega) n := by
            rw [Finset.sum_comm]
    _ = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => IsXSmooth X n),
          (2 ^ s.card : ℕ) *
            (if Disjoint s (sfKernel n) then f omega n else 0) := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [sum_middleScreenWorld_f]
      split <;> simp_all
    _ = (2 ^ s.card : ℕ) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => IsXSmooth X n),
          if Disjoint s (sfKernel n) then f omega n else 0 := by
      rw [Finset.mul_sum]




theorem completeMiddleScreenResidualSum_eq_smoothSum_of_lt_square
    (omega : Omega) {Y X N : ℕ} (hYX : Y ≤ X) (hN : N < Y ^ 2) :
    completeMiddleScreenResidualSum omega Y X N =
      smoothSum omega Y N := by
  classical
  unfold completeMiddleScreenResidualSum smoothSum
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hnIcc
  by_cases hnX : IsXSmooth X n
  · have hiff :=
      disjoint_middlePrimeCoordinates_sfKernel_iff_of_lt_square
        hN hnIcc hnX
    by_cases hnY : IsXSmooth Y n
    · have hdisj := hiff.mpr hnY
      simp [hnX, hnY, hdisj]
    · have hmeet : ¬ Disjoint (middlePrimeCoordinates Y X) (sfKernel n) :=
        fun hdisj ↦ hnY (hiff.mp hdisj)
      simp [hnX, hnY, hmeet]
  · have hnY : ¬ IsXSmooth Y n := by
      intro hY
      apply hnX
      intro p hp
      exact (hY p hp).trans hYX
    simp [hnX, hnY]


theorem sum_middleScreenWorld_smoothSum_eq_smaller_of_lt_square
    (omega : Omega) {Y X N : ℕ} (hYX : Y ≤ X) (hN : N < Y ^ 2) :
    (∑ eta : MiddleScreenWorld (middlePrimeCoordinates Y X),
      smoothSum
        (middleScreenOverwrite (middlePrimeCoordinates Y X) eta omega) X N) =
      (2 ^ (middlePrimeCoordinates Y X).card : ℕ) *
        smoothSum omega Y N := by
  rw [sum_middleScreenWorld_smoothSum,
    completeMiddleScreenResidualSum_eq_smoothSum_of_lt_square omega hYX hN]





theorem card_mul_smoothSum_sq_le_sum_middleScreenWorld_smoothSum_sq
    (omega : Omega) {Y X N : ℕ} (hYX : Y ≤ X) (hN : N < Y ^ 2) :
    ((2 ^ (middlePrimeCoordinates Y X).card : ℕ) : ℝ) *
        smoothSum omega Y N ^ 2 ≤
      ∑ eta : MiddleScreenWorld (middlePrimeCoordinates Y X),
        smoothSum
          (middleScreenOverwrite (middlePrimeCoordinates Y X) eta omega) X N ^ 2 := by
  classical
  let s := middlePrimeCoordinates Y X
  let scale : ℝ := (2 ^ s.card : ℕ)
  let F : MiddleScreenWorld s → ℝ := fun eta ↦
    smoothSum (middleScreenOverwrite s eta omega) X N
  have hsum : (∑ eta : MiddleScreenWorld s, F eta) =
      scale * smoothSum omega Y N := by
    simpa only [s, scale, F] using
      sum_middleScreenWorld_smoothSum_eq_smaller_of_lt_square
        omega hYX hN
  have hcard : (((Finset.univ : Finset (MiddleScreenWorld s)).card : ℕ) : ℝ) =
      scale := by
    simp [scale, s]
  have hcauchyRaw :=
    sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset (MiddleScreenWorld s))) (f := F)
  have hcauchy :
      (scale * smoothSum omega Y N) ^ 2 ≤
        scale * ∑ eta : MiddleScreenWorld s, F eta ^ 2 := by
    simpa only [hsum, hcard] using hcauchyRaw
  have hscale : 0 < scale := by dsimp [scale]; positivity
  have hmul :
      scale * (scale * smoothSum omega Y N ^ 2) ≤
        scale * ∑ eta : MiddleScreenWorld s, F eta ^ 2 := by
    calc
      scale * (scale * smoothSum omega Y N ^ 2) =
          (scale * smoothSum omega Y N) ^ 2 := by ring
      _ ≤ scale * ∑ eta : MiddleScreenWorld s, F eta ^ 2 := hcauchy
  have hcancel := le_of_mul_le_mul_left hmul hscale
  simpa only [s, scale, F] using hcancel





theorem card_mul_sum_weight_mul_smoothSum_sq_le_sum_middleScreenWorld
    (omega : Omega) {Y X : ℕ} (hYX : Y ≤ X)
    (T : Finset ℕ) (weight : ℕ → ℝ)
    (hweight : ∀ N ∈ T, 0 ≤ weight N)
    (hsubsquare : ∀ N ∈ T, N < Y ^ 2) :
    ((2 ^ (middlePrimeCoordinates Y X).card : ℕ) : ℝ) *
        (∑ N ∈ T, weight N * smoothSum omega Y N ^ 2) ≤
      ∑ eta : MiddleScreenWorld (middlePrimeCoordinates Y X),
        ∑ N ∈ T, weight N *
          smoothSum
            (middleScreenOverwrite
              (middlePrimeCoordinates Y X) eta omega) X N ^ 2 := by
  classical
  let s := middlePrimeCoordinates Y X
  let scale : ℝ := (2 ^ s.card : ℕ)
  let F : MiddleScreenWorld s → ℕ → ℝ := fun eta N ↦
    smoothSum (middleScreenOverwrite s eta omega) X N
  calc
    scale * (∑ N ∈ T, weight N * smoothSum omega Y N ^ 2) =
        ∑ N ∈ T, weight N * (scale * smoothSum omega Y N ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro N hN
      ring
    _ ≤ ∑ N ∈ T, weight N * ∑ eta : MiddleScreenWorld s, F eta N ^ 2 := by
      apply Finset.sum_le_sum
      intro N hN
      apply mul_le_mul_of_nonneg_left _ (hweight N hN)
      simpa only [s, scale, F] using
        card_mul_smoothSum_sq_le_sum_middleScreenWorld_smoothSum_sq
          omega hYX (hsubsquare N hN)
    _ = ∑ eta : MiddleScreenWorld s,
          ∑ N ∈ T, weight N * F eta N ^ 2 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ eta : MiddleScreenWorld (middlePrimeCoordinates Y X),
          ∑ N ∈ T, weight N *
            smoothSum
              (middleScreenOverwrite
                (middlePrimeCoordinates Y X) eta omega) X N ^ 2 := by
      rfl



theorem smoothSum_middleScreenOverwrite_eq
    (Y X N : ℕ)
    (eta : MiddleScreenWorld (middlePrimeCoordinates Y X))
    (omega : Omega) :
    smoothSum (middleScreenOverwrite (middlePrimeCoordinates Y X) eta omega) Y N =
      smoothSum omega Y N := by
  classical
  unfold smoothSum
  apply Finset.sum_congr rfl
  intro n hn
  have hnSmooth : IsXSmooth Y n := (Finset.mem_filter.mp hn).2
  apply f_middleScreenOverwrite_eq_of_disjoint
  rw [Finset.disjoint_left]
  intro p hpMiddle hpKernel
  have hpFactors : p ∈ n.primeFactors := sfKernel_subset_primeFactors n hpKernel
  exact (not_lt_of_ge (hnSmooth p hpFactors))
    (mem_middlePrimeCoordinates.mp hpMiddle).1




theorem largePrimeProcess_middleScreenOverwrite_eq
    {Y X N : ℕ}
    (eta : MiddleScreenWorld (middlePrimeCoordinates Y X))
    (omega : Omega) (hN : N < X * Y) :
    largePrimeProcess
        (middleScreenOverwrite (middlePrimeCoordinates Y X) eta omega) X N =
      largePrimeProcess omega X N := by
  classical
  rw [largePrimeProcess_eq_sum_coeff, largePrimeProcess_eq_sum_coeff]
  apply Finset.sum_congr rfl
  intro p hp
  have hpData := mem_largePrimeInterval.mp hp
  have hpNotMiddle : p ∉ middlePrimeCoordinates Y X := by
    intro hpMiddle
    exact (not_lt_of_ge (mem_middlePrimeCoordinates.mp hpMiddle).2.1)
      hpData.2.1
  have hcoeffOverwrite :=
    largePrimeCoeff_eq_smallerSmoothSum
      (middleScreenOverwrite (middlePrimeCoordinates Y X) eta omega) hN hp
  have hcoeff := largePrimeCoeff_eq_smallerSmoothSum omega hN hp
  rw [hcoeffOverwrite, hcoeff,
    smoothSum_middleScreenOverwrite_eq Y X (N / p) eta omega]
  simp [eps, middleScreenOverwrite, hpNotMiddle]





theorem sum_middleScreenWorld_cutoffNormSum
    (omega : Omega) {Y X N : ℕ} (hYX : Y ≤ X) (hN : N < X * Y) :
    (∑ eta : MiddleScreenWorld (middlePrimeCoordinates Y X),
      cutoffNormSum
        (middleScreenOverwrite (middlePrimeCoordinates Y X) eta omega) N) =
      (2 ^ (middlePrimeCoordinates Y X).card : ℕ) *
        (completeMiddleScreenResidualProcess omega Y X N +
          largePrimeProcess omega X N) := by
  classical
  let s := middlePrimeCoordinates Y X
  have hN2 : N < X ^ 2 := by
    exact lt_of_lt_of_le hN (by
      simpa [pow_two] using Nat.mul_le_mul_left X hYX)
  simp_rw [cutoffNormSum_eq_smoothProcess_add_largePrimeProcess _ hN2]
  rw [Finset.sum_add_distrib]
  have hold :
      (∑ eta : MiddleScreenWorld s,
          smoothProcess (middleScreenOverwrite s eta omega) X N) =
        (2 ^ s.card : ℕ) * completeMiddleScreenResidualProcess omega Y X N := by
    unfold smoothProcess completeMiddleScreenResidualProcess
    rw [← Finset.sum_div]
    rw [show
      (∑ eta : MiddleScreenWorld s,
        smoothSum (middleScreenOverwrite s eta omega) X N) =
          (2 ^ s.card : ℕ) * completeMiddleScreenResidualSum omega Y X N by
      simpa only [s] using sum_middleScreenWorld_smoothSum omega Y X N]
    ring
  have hfresh :
      (∑ eta : MiddleScreenWorld s,
          largePrimeProcess (middleScreenOverwrite s eta omega) X N) =
        (2 ^ s.card : ℕ) * largePrimeProcess omega X N := by
    calc
      (∑ eta : MiddleScreenWorld s,
          largePrimeProcess (middleScreenOverwrite s eta omega) X N) =
          ∑ _eta : MiddleScreenWorld s, largePrimeProcess omega X N := by
            apply Finset.sum_congr rfl
            intro eta _heta
            simpa only [s] using
              largePrimeProcess_middleScreenOverwrite_eq eta omega hN
      _ = (2 ^ s.card : ℕ) * largePrimeProcess omega X N := by simp
  rw [hold, hfresh]
  ring

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem520/HarperFejerSmoothing.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators Interval

namespace Erdos
namespace Problem520













noncomputable def harperFejerCDFInversionIntegrand
    (phi psi : ℝ → ℂ) (T x t : ℝ) : ℂ :=
  if t = 0 then 0 else
    Complex.exp (((-t * x : ℝ) : ℂ) * Complex.I) *
      (phi t - psi t) * (harperFejerTriangle (T⁻¹ * t) : ℂ) /
        (-((t : ℂ) * Complex.I))





def HarperFejerSmoothedCDFIdentity
    (mu nu : Measure ℝ) (T : ℝ) : Prop :=
  ∀ x : ℝ,
    (((harperSmooth (harperFejerMeasureScaled T) (cdf mu) x -
        harperSmooth (harperFejerMeasureScaled T) (cdf nu) x : ℝ) : ℂ)) =
      (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) *
        ∫ t in Icc (-T) T,
          harperFejerCDFInversionIntegrand (charFun mu) (charFun nu) T x t

theorem norm_harperFejerCDFInversionIntegrand_le
    (phi psi : ℝ → ℂ) (T x t : ℝ) :
    ‖harperFejerCDFInversionIntegrand phi psi T x t‖ ≤
      harperEsseenIntegrand phi psi t := by
  by_cases ht : t = 0
  · subst t
    simp [harperFejerCDFInversionIntegrand, harperEsseenIntegrand]
  · have htAbs : 0 < |t| := abs_pos.mpr ht
    have htri0 : 0 ≤ harperFejerTriangle (T⁻¹ * t) :=
      harperFejerTriangle_nonneg _
    have htri1 : harperFejerTriangle (T⁻¹ * t) ≤ 1 :=
      harperFejerTriangle_le_one _
    rw [harperFejerCDFInversionIntegrand, if_neg ht,
      harperEsseenIntegrand, if_neg ht, norm_div, norm_mul, norm_mul,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg htri0, norm_neg, norm_mul,
      Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, mul_one]
    rw [div_le_div_iff_of_pos_right htAbs]
    calc
      1 * ‖phi t - psi t‖ * harperFejerTriangle (T⁻¹ * t) ≤
          ‖phi t - psi t‖ * 1 := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_left htri1 (norm_nonneg (phi t - psi t))
      _ = ‖phi t - psi t‖ := by ring



theorem integrableOn_harperEsseenIntegrand_of_cubic_quartic
    {phi psi : ℝ → ℂ} {A B T : ℝ}
    (hphi : Continuous phi) (hpsi : Continuous psi)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hphipsi : ∀ t, |t| ≤ T →
      ‖phi t - psi t‖ ≤ A * |t| ^ 3 + B * |t| ^ 4) :
    IntegrableOn (harperEsseenIntegrand phi psi) (Icc (-T) T) := by
  let C : ℝ := A * T ^ 2 + B * T ^ 3
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hpoint : ∀ t ∈ Icc (-T) T,
      harperEsseenIntegrand phi psi t ≤ C := by
    intro t ht
    have htAbs : |t| ≤ T := by
      rw [abs_le]
      exact ⟨by linarith [ht.1], ht.2⟩
    calc
      harperEsseenIntegrand phi psi t ≤
          A * |t| ^ 2 + B * |t| ^ 3 :=
        harperEsseenIntegrand_le_of_cubic_quartic htAbs
          (hphipsi t htAbs)
      _ ≤ A * T ^ 2 + B * T ^ 3 := by gcongr
      _ = C := rfl
  rw [IntegrableOn]
  exact (integrable_const (μ := volume.restrict (Icc (-T) T)) C).mono'
    (measurable_harperEsseenIntegrand hphi.measurable hpsi.measurable).aestronglyMeasurable.restrict
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs,
        abs_of_nonneg (harperEsseenIntegrand_nonneg phi psi t)]
      exact hpoint t ht)



theorem abs_harperSmooth_fejer_sub_le_of_identity
    (mu nu : Measure ℝ) (T : ℝ)
    (hidentity : HarperFejerSmoothedCDFIdentity mu nu T)
    (hInt : IntegrableOn
      (harperEsseenIntegrand (charFun mu) (charFun nu)) (Icc (-T) T))
    (x : ℝ) :
    |harperSmooth (harperFejerMeasureScaled T) (cdf mu) x -
        harperSmooth (harperFejerMeasureScaled T) (cdf nu) x| ≤
      (2 * Real.pi)⁻¹ *
        harperEsseenIntegral (charFun mu) (charFun nu) T := by
  have hnorm :
      ‖∫ t in Icc (-T) T,
          harperFejerCDFInversionIntegrand
            (charFun mu) (charFun nu) T x t‖ ≤
        ∫ t in Icc (-T) T,
          harperEsseenIntegrand (charFun mu) (charFun nu) t := by
    apply norm_integral_le_of_norm_le hInt
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact norm_harperFejerCDFInversionIntegrand_le
      (charFun mu) (charFun nu) T x t
  have hcoef : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
  have hid := hidentity x
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  rw [hid,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcoef]
  unfold harperEsseenIntegral
  exact mul_le_mul_of_nonneg_left hnorm hcoef





theorem norm_charFun_harperScheduledBlockLaw_sub_gaussian_le_explicit
    (y j : ℕ) (t u T v : ℝ) (hv : |v| ≤ T)
    (hfrequency : 2 * T ≤ Real.sqrt (harperBlockEndpoint j : ℝ)) :
    ‖charFun (harperCenteredLinearBlockLaw y
          (harperScheduledPrimeBlock y j) t u) v -
        charFun (harperGaussianBlockLaw y
          (harperScheduledPrimeBlock y j) t u) v‖ ≤
      (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ *
        (16 * |v| ^ 3 + (1 / 2 : ℝ) * |v| ^ 4) := by
  have hsmall : ∀ p ∈ harperScheduledPrimeBlock y j,
      |v| * (2 * (Real.sqrt (p.1 : ℝ))⁻¹) ≤ 1 := by
    intro p hp
    have hpA := (mem_harperScheduledPrimeBlock p).mp hp |>.1
    have hp0 : 0 < p.1 := by
      have := sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp
      omega
    have hpR : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp0
    have hsqrtp : 0 < Real.sqrt (p.1 : ℝ) := Real.sqrt_pos.2 hpR
    have hsqrtMono : Real.sqrt (harperBlockEndpoint j : ℝ) ≤
        Real.sqrt (p.1 : ℝ) := by
      exact Real.sqrt_le_sqrt (by exact_mod_cast hpA.le)
    have htwo : 2 * |v| ≤ Real.sqrt (p.1 : ℝ) := by
      calc
        2 * |v| ≤ 2 * T := mul_le_mul_of_nonneg_left hv (by norm_num)
        _ ≤ Real.sqrt (harperBlockEndpoint j : ℝ) := hfrequency
        _ ≤ Real.sqrt (p.1 : ℝ) := hsqrtMono
    rw [show |v| * (2 * (Real.sqrt (p.1 : ℝ))⁻¹) =
        (2 * |v|) / Real.sqrt (p.1 : ℝ) by ring]
    exact (div_le_one hsqrtp).2 htwo
  have hquad : ∀ p ∈ harperScheduledPrimeBlock y j,
      harperPrimeGaussianQuadratic p.1 t u v ≤ 1 / 2 := by
    intro p hp
    have hpA := (mem_harperScheduledPrimeBlock p).mp hp |>.1
    have hp0 : 0 < p.1 := by
      have := sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp
      omega
    have hpR : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp0
    have hsqrtp : 0 < Real.sqrt (p.1 : ℝ) := Real.sqrt_pos.2 hpR
    have hsqrtMono : Real.sqrt (harperBlockEndpoint j : ℝ) ≤
        Real.sqrt (p.1 : ℝ) := by
      exact Real.sqrt_le_sqrt (by exact_mod_cast hpA.le)
    have hvroot : |v| ≤ Real.sqrt (p.1 : ℝ) := by
      calc
        |v| ≤ T := hv
        _ ≤ 2 * T := by
          have : 0 ≤ T := (abs_nonneg v).trans hv
          linarith
        _ ≤ Real.sqrt (harperBlockEndpoint j : ℝ) := hfrequency
        _ ≤ Real.sqrt (p.1 : ℝ) := hsqrtMono
    have hvSq : v ^ 2 ≤ (p.1 : ℝ) := by
      rw [← Real.sq_sqrt hpR.le, ← sq_abs v]
      exact pow_le_pow_left₀ (abs_nonneg v) hvroot 2
    have hvar := harperCenteredLinearPrimeVariance_le_inv hp0 t u
    unfold harperPrimeGaussianQuadratic
    calc
      v ^ 2 * harperCenteredLinearPrimeVariance p.1 t u / 2 ≤
          v ^ 2 * (p.1 : ℝ)⁻¹ / 2 := by gcongr
      _ ≤ 1 / 2 := by
        rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
        rw [mul_inv_le_iff₀ hpR]
        simpa using hvSq
  have hbase :=
    norm_charFun_harperScheduledBlockLaw_sub_gaussian_le
      y j t u v hsmall hquad
  have hbudget := harperBlockGaussianQuarticBudget_scheduled_le y j t u
  calc
    ‖charFun (harperCenteredLinearBlockLaw y
          (harperScheduledPrimeBlock y j) t u) v -
        charFun (harperGaussianBlockLaw y
          (harperScheduledPrimeBlock y j) t u) v‖ ≤
      (16 * (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹) * |v| ^ 3 +
        harperBlockGaussianQuarticBudget y
          (harperScheduledPrimeBlock y j) t u * |v| ^ 4 := hbase
    _ ≤ (16 * (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹) * |v| ^ 3 +
        ((1 / 2 : ℝ) *
          (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹) * |v| ^ 4 := by
      gcongr
    _ = (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ *
        (16 * |v| ^ 3 + (1 / 2 : ℝ) * |v| ^ 4) := by ring

theorem integrableOn_harperScheduledBlockLawEsseenIntegrand
    (y j : ℕ) (t u T : ℝ) (hT : 0 ≤ T)
    (hfrequency : 2 * T ≤ Real.sqrt (harperBlockEndpoint j : ℝ)) :
    IntegrableOn
      (harperEsseenIntegrand
        (charFun (harperCenteredLinearBlockLaw y
          (harperScheduledPrimeBlock y j) t u))
        (charFun (harperGaussianBlockLaw y
          (harperScheduledPrimeBlock y j) t u)))
      (Icc (-T) T) := by
  refine integrableOn_harperEsseenIntegrand_of_cubic_quartic
      continuous_charFun continuous_charFun
      (A := 16 * (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹)
      (B := (1 / 2 : ℝ) *
        (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹) ?_ ?_ hT ?_
  · exact mul_nonneg (by norm_num)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  · exact mul_nonneg (by norm_num)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
  · intro v hv
    have h := norm_charFun_harperScheduledBlockLaw_sub_gaussian_le_explicit
      y j t u T v hv hfrequency
    calc
      ‖charFun (harperCenteredLinearBlockLaw y
            (harperScheduledPrimeBlock y j) t u) v -
          charFun (harperGaussianBlockLaw y
            (harperScheduledPrimeBlock y j) t u) v‖ ≤
        (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ *
          (16 * |v| ^ 3 + (1 / 2 : ℝ) * |v| ^ 4) := h
      _ = (16 * (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹) * |v| ^ 3 +
          ((1 / 2 : ℝ) *
            (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹) * |v| ^ 4 := by ring



theorem abs_harperScheduledBlockSmooth_sub_gaussian_le_of_identity
    (y j : ℕ) (t u T : ℝ) (hT : 0 ≤ T)
    (hfrequency : 2 * T ≤ Real.sqrt (harperBlockEndpoint j : ℝ))
    (hidentity : HarperFejerSmoothedCDFIdentity
      (harperCenteredLinearBlockLaw y
        (harperScheduledPrimeBlock y j) t u)
      (harperGaussianBlockLaw y
        (harperScheduledPrimeBlock y j) t u) T)
    (x : ℝ) :
    |harperSmooth (harperFejerMeasureScaled T)
          (cdf (harperCenteredLinearBlockLaw y
            (harperScheduledPrimeBlock y j) t u)) x -
        harperSmooth (harperFejerMeasureScaled T)
          (cdf (harperGaussianBlockLaw y
            (harperScheduledPrimeBlock y j) t u)) x| ≤
      (2 * Real.pi)⁻¹ *
        (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ *
          (32 * T ^ 3 + T ^ 4) := by
  let mu := harperCenteredLinearBlockLaw y
    (harperScheduledPrimeBlock y j) t u
  let nu := harperGaussianBlockLaw y
    (harperScheduledPrimeBlock y j) t u
  have hInt : IntegrableOn
      (harperEsseenIntegrand (charFun mu) (charFun nu))
      (Icc (-T) T) := by
    dsimp [mu, nu]
    exact integrableOn_harperScheduledBlockLawEsseenIntegrand
      y j t u T hT hfrequency
  have hsmooth := abs_harperSmooth_fejer_sub_le_of_identity
    mu nu T (by simpa [mu, nu] using hidentity) hInt x
  have hEsseen :
      harperEsseenIntegral (charFun mu) (charFun nu) T ≤
        (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ *
          (32 * T ^ 3 + T ^ 4) := by
    dsimp [mu, nu]
    have hphi : charFun (harperCenteredLinearBlockLaw y
        (harperScheduledPrimeBlock y j) t u) =
        fun v ↦ harperTiltedLinearPrimeBlockCharacteristic y
          (harperScheduledPrimeBlock y j) t u v := by
      funext v
      exact charFun_harperCenteredLinearBlockLaw y
        (harperScheduledPrimeBlock y j) t u v
    have hpsi : charFun (harperGaussianBlockLaw y
        (harperScheduledPrimeBlock y j) t u) =
        fun v ↦ Complex.exp
          (-((v ^ 2 * harperLinearBlockVariance y
            (harperScheduledPrimeBlock y j) t u / 2 : ℝ) : ℂ)) := by
      funext v
      exact charFun_harperGaussianBlockLaw y
        (harperScheduledPrimeBlock y j) t u v
    rw [hphi, hpsi]
    exact harperScheduledBlockEsseenIntegral_le_explicit
      y j t u T hT hfrequency
  change |harperSmooth (harperFejerMeasureScaled T) (cdf mu) x -
      harperSmooth (harperFejerMeasureScaled T) (cdf nu) x| ≤ _
  exact hsmooth.trans (by
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hEsseen (by positivity : 0 ≤ (2 * Real.pi)⁻¹))



theorem harperCDFDistance_scheduledBlock_le_of_fejer_identity
    (y j : ℕ) (t u T : ℝ) (hT : 0 < T)
    (hfrequency : 2 * T ≤ Real.sqrt (harperBlockEndpoint j : ℝ))
    (hvariance : harperLinearBlockVarianceNNReal y
      (harperScheduledPrimeBlock y j) t u ≠ 0)
    (hidentity : HarperFejerSmoothedCDFIdentity
      (harperCenteredLinearBlockLaw y
        (harperScheduledPrimeBlock y j) t u)
      (harperGaussianBlockLaw y
        (harperScheduledPrimeBlock y j) t u) T) :
    harperCDFDistance
        (harperCenteredLinearBlockLaw y
          (harperScheduledPrimeBlock y j) t u)
        (harperGaussianBlockLaw y
          (harperScheduledPrimeBlock y j) t u) ≤
      2 * ((2 * Real.pi)⁻¹ *
          (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ *
            (32 * T ^ 3 + T ^ 4) +
        16 * (Real.sqrt
          (harperLinearBlockVarianceNNReal y
            (harperScheduledPrimeBlock y j) t u : ℝ))⁻¹ / T) := by
  let mu := harperCenteredLinearBlockLaw y
    (harperScheduledPrimeBlock y j) t u
  let nu := harperGaussianBlockLaw y
    (harperScheduledPrimeBlock y j) t u
  let M : ℝ := (Real.sqrt
    (harperLinearBlockVarianceNNReal y
      (harperScheduledPrimeBlock y j) t u : ℝ))⁻¹
  let epsilon : ℝ := (2 * Real.pi)⁻¹ *
    (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ *
      (32 * T ^ 3 + T ^ 4)
  have hLip : ∀ x z, |cdf nu x - cdf nu z| ≤ M * |x - z| := by
    intro x z
    dsimp [nu, M, harperGaussianBlockLaw]
    exact abs_cdf_gaussianReal_sub_le_inv_sqrt 0 hvariance x z
  have hsmooth : ∀ x,
      |harperSmooth (harperFejerMeasureScaled T) (cdf mu) x -
        harperSmooth (harperFejerMeasureScaled T) (cdf nu) x| ≤ epsilon := by
    intro x
    dsimp [mu, nu, epsilon]
    exact abs_harperScheduledBlockSmooth_sub_gaussian_le_of_identity
      y j t u T hT.le hfrequency hidentity x
  have hbase := harperCDFDistance_le_of_smooth_le
    mu nu (harperFejerMeasureScaled T)
    (M := M) (δ := 8 / T) (α := (1 / 4 : ℝ)) (ε := epsilon)
    hLip (by dsimp [M]; positivity) (by positivity) (by norm_num)
    (harperFejerMeasureScaled_tail_le_quarter hT) hsmooth
  change harperCDFDistance mu nu ≤ _
  calc
    harperCDFDistance mu nu ≤
        (epsilon + 2 * M * (8 / T)) / (1 - 2 * (1 / 4 : ℝ)) := hbase
    _ = 2 * (epsilon + 16 * M / T) := by ring
    _ = 2 * ((2 * Real.pi)⁻¹ *
          (Real.sqrt (harperBlockEndpoint j : ℝ))⁻¹ *
            (32 * T ^ 3 + T ^ 4) +
        16 * (Real.sqrt
          (harperLinearBlockVarianceNNReal y
            (harperScheduledPrimeBlock y j) t u : ℝ))⁻¹ / T) := rfl

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperConsecutiveBlocks.lean.
section

open Finset
open scoped BigOperators

namespace Erdos
namespace Problem520









theorem exists_harperBlock_bracket_from_iff (start n m : ℕ) :
    (∃ k < n, harperBlockEndpoint (start + k) < m ∧
        m ≤ harperBlockEndpoint (start + k + 1)) ↔
      harperBlockEndpoint start < m ∧
        m ≤ harperBlockEndpoint (start + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      constructor
      · rintro ⟨k, hk, hklo, hkhi⟩
        by_cases hkn : k < n
        · have hprev := ih.mp ⟨k, hkn, hklo, hkhi⟩
          exact ⟨hprev.1, hprev.2.trans
            (monotone_harperBlockEndpoint (by omega))⟩
        · have hkeq : k = n := by omega
          subst k
          have hmono : harperBlockEndpoint start ≤
              harperBlockEndpoint (start + n) :=
            monotone_harperBlockEndpoint (by omega)
          exact ⟨hmono.trans_lt hklo, by simpa [Nat.add_assoc] using hkhi⟩
      · rintro ⟨hstart, htop⟩
        by_cases hm : m ≤ harperBlockEndpoint (start + n)
        · obtain ⟨k, hk, hklo, hkhi⟩ := ih.mpr ⟨hstart, hm⟩
          exact ⟨k, by omega, hklo, hkhi⟩
        · refine ⟨n, by omega, Nat.lt_of_not_ge hm, ?_⟩
          simpa [Nat.add_assoc] using htop


def harperScheduledPrimeRangeFrom (y start n : ℕ) :
    Finset (HarperPrimeIndex y) :=
  (Finset.range n).biUnion
    (fun k ↦ harperScheduledPrimeBlock y (start + k))

@[simp] theorem mem_harperScheduledPrimeRangeFrom
    {y start n : ℕ} (p : HarperPrimeIndex y) :
    p ∈ harperScheduledPrimeRangeFrom y start n ↔
      harperBlockEndpoint start < p.1 ∧
        p.1 ≤ harperBlockEndpoint (start + n) := by
  rw [harperScheduledPrimeRangeFrom]
  simp only [Finset.mem_biUnion, Finset.mem_range,
    mem_harperScheduledPrimeBlock]
  exact exists_harperBlock_bracket_from_iff start n p.1


theorem pairwiseDisjoint_harperScheduledPrimeBlock_add
    (y start n : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ)
      (fun k ↦ harperScheduledPrimeBlock y (start + k)) := by
  intro i hi j hj hij
  apply disjoint_harperScheduledPrimeBlock y
  omega



theorem sum_harperCenteredLinearPrimeBlockSum_eq_rangeFrom
    (y start n : ℕ) (t u : ℝ) (eta : HarperPrimeCube y) :
    (∑ k ∈ Finset.range n,
        harperCenteredLinearPrimeBlockSum y
          (harperScheduledPrimeBlock y (start + k)) t u eta) =
      harperCenteredLinearPrimeBlockSum y
        (harperScheduledPrimeRangeFrom y start n) t u eta := by
  have h := Finset.sum_biUnion
    (f := fun p : HarperPrimeIndex y ↦
      harperCenteredLinearPrimeIncrement p.1 t u (eta p))
    (pairwiseDisjoint_harperScheduledPrimeBlock_add y start n)
  simpa only [harperScheduledPrimeRangeFrom,
    harperCenteredLinearPrimeBlockSum] using h.symm


theorem sum_harperLogMainBlockMean_eq_rangeFrom
    (y start n : ℕ) (t u : ℝ) :
    (∑ k ∈ Finset.range n,
        harperLogMainBlockMean y
          (harperScheduledPrimeBlock y (start + k)) t u) =
      harperLogMainBlockMean y
        (harperScheduledPrimeRangeFrom y start n) t u := by
  have h := Finset.sum_biUnion
    (f := fun p : HarperPrimeIndex y ↦
      harperLinearPrimeMean p.1 t u - harperPrimeSecondHarmonic p.1 u)
    (pairwiseDisjoint_harperScheduledPrimeBlock_add y start n)
  simpa only [harperScheduledPrimeRangeFrom,
    harperLogMainBlockMean] using h.symm



theorem harperBlockCubicRemainder_rangeFrom_le
    (y start n : ℕ) :
    harperBlockCubicRemainder y
        (harperScheduledPrimeRangeFrom y start n) ≤
      (4 / 3 : ℝ) *
        (Real.sqrt (harperBlockEndpoint start : ℝ))⁻¹ := by
  let S := harperScheduledPrimeRangeFrom y start n
  let e : HarperPrimeIndex y ↪ ℕ := Function.Embedding.subtype _
  let A := harperBlockEndpoint start
  let B := harperBlockEndpoint (start + n)
  have hsubset : S.map e ⊆ Finset.Ioc A B := by
    intro m hm
    rw [Finset.mem_map] at hm
    obtain ⟨p, hp, rfl⟩ := hm
    exact Finset.mem_Ioc.mpr ((mem_harperScheduledPrimeRangeFrom p).mp hp)
  have hsum :
      (∑ m ∈ S.map e, (Real.sqrt (m : ℝ))⁻¹ ^ 3) ≤
        ∑ m ∈ Finset.Ioc A B, (Real.sqrt (m : ℝ))⁻¹ ^ 3 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro m hmB hmS
    positivity
  have hA : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr
    (harperBlockEndpoint_pos start).ne'
  have hAB : A ≤ B := monotone_harperBlockEndpoint (by omega)
  have htail := sum_Ioc_harperCubicScale_le_inv_sqrt hA hAB
  unfold harperBlockCubicRemainder
  calc
    (∑ p ∈ S, (2 / 3 : ℝ) *
        (Real.sqrt (p.1 : ℝ))⁻¹ ^ 3) =
        ∑ m ∈ S.map e, (2 / 3 : ℝ) *
          (Real.sqrt (m : ℝ))⁻¹ ^ 3 := by
      rw [Finset.sum_map]
      rfl
    _ = (2 / 3 : ℝ) *
        ∑ m ∈ S.map e, (Real.sqrt (m : ℝ))⁻¹ ^ 3 := by
      rw [Finset.mul_sum]
    _ ≤ (2 / 3 : ℝ) *
        ∑ m ∈ Finset.Ioc A B, (Real.sqrt (m : ℝ))⁻¹ ^ 3 := by
      gcongr
    _ ≤ (2 / 3 : ℝ) *
        (2 * (Real.sqrt (A : ℝ))⁻¹) := by
      gcongr
    _ = (4 / 3 : ℝ) *
        (Real.sqrt (harperBlockEndpoint start : ℝ))⁻¹ := by
      dsimp [A]
      ring





theorem harperLogMainBlockSum_eq_centered_add_mean
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (t u : ℝ) (eta : HarperPrimeCube y) :
    harperLogMainBlockSum y S u eta =
      harperCenteredLinearPrimeBlockSum y S t u eta +
        harperLogMainBlockMean y S t u := by
  unfold harperLogMainBlockSum harperCenteredLinearPrimeBlockSum
    harperLogMainBlockMean harperCoordinateLogMain
    harperCenteredLinearPrimeIncrement harperLinearPrimeMean
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  ring



theorem abs_harperLogBlockSum_sub_centered_add_mean_le
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (h4 : ∀ p ∈ S, 4 ≤ p.1) (t u : ℝ) (eta : HarperPrimeCube y) :
    |harperLogBlockSum y S u eta -
        (harperCenteredLinearPrimeBlockSum y S t u eta +
          harperLogMainBlockMean y S t u)| ≤
      harperBlockCubicRemainder y S := by
  rw [← harperLogMainBlockSum_eq_centered_add_mean]
  exact abs_harperLogBlockSum_sub_main_le y S h4 u eta



theorem abs_harperLogRangeFrom_sub_centered_add_mean_le
    (y start n : ℕ) (t u : ℝ) (eta : HarperPrimeCube y) :
    |harperLogBlockSum y (harperScheduledPrimeRangeFrom y start n) u eta -
        (harperCenteredLinearPrimeBlockSum y
            (harperScheduledPrimeRangeFrom y start n) t u eta +
          harperLogMainBlockMean y
            (harperScheduledPrimeRangeFrom y start n) t u)| ≤
      (4 / 3 : ℝ) *
        (Real.sqrt (harperBlockEndpoint start : ℝ))⁻¹ := by
  exact (abs_harperLogBlockSum_sub_centered_add_mean_le y
    (harperScheduledPrimeRangeFrom y start n)
    (fun p hp ↦ by
      have hmem := (mem_harperScheduledPrimeRangeFrom p).mp hp
      have hbase := harperBlockEndpoint_ge_sixteen start
      omega)
    t u eta).trans (harperBlockCubicRemainder_rangeFrom_le y start n)

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperFejerCharacteristicSwap.lean.
section

open MeasureTheory ProbabilityTheory

namespace Erdos
namespace Problem520












theorem integral_prod_exp_neg_translate_sub_eq_charFun_sub
    (mu nu : Measure ℝ) [IsProbabilityMeasure mu]
    [IsProbabilityMeasure nu] (t x : ℝ) :
    (∫ p : ℝ × ℝ,
        (Complex.exp (((-t * (x - p.1) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-t * (x - p.2) : ℝ) : ℂ) * Complex.I))
        ∂(mu.prod nu)) =
      Complex.exp (((-t * x : ℝ) : ℂ) * Complex.I) *
        (charFun mu t - charFun nu t) := by
  let phase : ℂ := Complex.exp (((-t * x : ℝ) : ℂ) * Complex.I)
  let emu : ℝ → ℂ := fun z ↦
    Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I)
  have hphase (z : ℝ) :
      Complex.exp (((-t * (x - z) : ℝ) : ℂ) * Complex.I) =
        phase * emu z := by
    rw [show phase * emu z = Complex.exp
        (((( -t * x : ℝ) : ℂ) * Complex.I) +
          (((t * z : ℝ) : ℂ) * Complex.I)) by
      simp only [phase, emu, ← Complex.ofReal_mul, Complex.exp_add]]
    congr 1
    push_cast
    ring
  have hmuInt : Integrable emu mu := by
    refine (integrable_const (μ := mu) (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards with z
    simp only [emu, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, le_refl]
  have hnuInt : Integrable emu nu := by
    refine (integrable_const (μ := nu) (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards with z
    simp only [emu, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, le_refl]
  have hfst :
      (∫ p : ℝ × ℝ, emu p.1 ∂(mu.prod nu)) = ∫ z, emu z ∂mu := by
    simpa only [probReal_univ, one_smul] using
      (integral_fun_fst (μ := mu) (ν := nu) emu)
  have hsnd :
      (∫ p : ℝ × ℝ, emu p.2 ∂(mu.prod nu)) = ∫ z, emu z ∂nu := by
    simpa only [probReal_univ, one_smul] using
      (integral_fun_snd (μ := mu) (ν := nu) emu)
  calc
    (∫ p : ℝ × ℝ,
        (Complex.exp (((-t * (x - p.1) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-t * (x - p.2) : ℝ) : ℂ) * Complex.I))
        ∂(mu.prod nu)) =
        ∫ p : ℝ × ℝ, phase * emu p.1 - phase * emu p.2
          ∂(mu.prod nu) := by
      apply integral_congr_ae
      filter_upwards with p
      rw [hphase p.1, hphase p.2]
    _ = phase * (∫ p : ℝ × ℝ, emu p.1 ∂(mu.prod nu)) -
          phase * (∫ p : ℝ × ℝ, emu p.2 ∂(mu.prod nu)) := by
      rw [integral_sub ((hmuInt.comp_fst nu).const_mul phase)
        ((hnuInt.comp_snd mu).const_mul phase)]
      apply congrArg₂ (fun a b : ℂ ↦ a - b)
      · exact integral_const_mul phase (fun p : ℝ × ℝ ↦ emu p.1)
      · exact integral_const_mul phase (fun p : ℝ × ℝ ↦ emu p.2)
    _ = phase * ((∫ z, emu z ∂mu) - ∫ z, emu z ∂nu) := by
      rw [hfst, hsnd]
      ring
    _ = Complex.exp (((-t * x : ℝ) : ℂ) * Complex.I) *
          (charFun mu t - charFun nu t) := by
      simp only [phase, emu, charFun_apply_real]

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperCentralUnitAssembly.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators ENNReal

namespace Erdos
namespace Problem520












noncomputable def harperOuterCentralBand
    (positive : Bool) : Set ℝ :=
  if positive then Ioc (1 / 2 : ℝ) 1
  else Ico (-1 : ℝ) (-(1 / 2 : ℝ))


def harperCentralUnitSet : Set ℝ := Icc (-1) 1

theorem measurableSet_harperOuterCentralBand (positive : Bool) :
    MeasurableSet (harperOuterCentralBand positive) := by
  cases positive <;> simp [harperOuterCentralBand]

theorem harperOuterCentralBand_finite (positive : Bool) :
    volume (harperOuterCentralBand positive) ≠ ∞ := by
  cases positive <;>
    simp [harperOuterCentralBand, Real.volume_Ioc, Real.volume_Ico]

theorem measurableSet_harperCentralUnitSet :
    MeasurableSet harperCentralUnitSet := measurableSet_Icc

theorem harperCentralUnitSet_finite :
    volume harperCentralUnitSet ≠ ∞ := by
  simp [harperCentralUnitSet, Real.volume_Icc]

theorem abs_bounds_of_mem_harperOuterCentralBand
    (positive : Bool) {t : ℝ}
    (ht : t ∈ harperOuterCentralBand positive) :
    (1 / 2 : ℝ) < |t| ∧ |t| ≤ 1 := by
  cases positive with
  | false =>
      simp only [harperOuterCentralBand, Bool.false_eq_true, if_false,
        Set.mem_Ico] at ht
      have htneg : t < 0 := ht.2.trans (by norm_num)
      rw [abs_of_neg htneg]
      constructor <;> linarith
  | true =>
      simp only [harperOuterCentralBand, if_true, Set.mem_Ioc] at ht
      have htpos : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans ht.1
      rwa [abs_of_pos htpos]

theorem disjoint_harperOuterCentralBand_false_core :
    Disjoint (harperOuterCentralBand false) (harperDyadicCore 0) := by
  rw [Set.disjoint_left]
  intro t htOuter htCore
  simp only [harperOuterCentralBand, Bool.false_eq_true, if_false,
    Set.mem_Ico] at htOuter
  simp only [harperDyadicCore, Set.mem_Icc, harperDyadicRadius] at htCore
  norm_num at htCore
  linarith

theorem disjoint_harperOuterCentralBand_false_union_core_true :
    Disjoint
      (harperOuterCentralBand false ∪ harperDyadicCore 0)
      (harperOuterCentralBand true) := by
  rw [Set.disjoint_left]
  intro t htLeft htRight
  rcases htLeft with htOuter | htCore
  · simp only [harperOuterCentralBand, Bool.false_eq_true, if_false,
      if_true, Set.mem_Ico, Set.mem_Ioc] at htOuter htRight
    linarith
  · simp only [harperDyadicCore, Set.mem_Icc, harperDyadicRadius] at htCore
    simp only [harperOuterCentralBand, if_true, Set.mem_Ioc] at htRight
    norm_num at htCore
    linarith

theorem harperCentralUnitSet_split :
    harperCentralUnitSet =
      (harperOuterCentralBand false ∪ harperDyadicCore 0) ∪
        harperOuterCentralBand true := by
  ext t
  simp only [harperCentralUnitSet, harperOuterCentralBand,
    Bool.false_eq_true, if_false, if_true, harperDyadicCore,
    harperDyadicRadius, Set.mem_Icc, Set.mem_Ico, Set.mem_Ioc,
    Set.mem_union]
  norm_num
  constructor
  · intro ht
    by_cases hleft : t < -(1 / 2 : ℝ)
    · exact Or.inl (Or.inl ⟨ht.1, hleft⟩)
    by_cases hright : t ≤ (1 / 2 : ℝ)
    · exact Or.inl (Or.inr ⟨by linarith, hright⟩)
    · exact Or.inr ⟨by linarith, ht.2⟩
  · rintro ((ht | ht) | ht)
    · exact ⟨ht.1, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, ht.2⟩

theorem harperEulerSetEnergy_centralUnit_split
    (y : ℕ) (omega : Omega) :
    harperEulerSetEnergy y harperCentralUnitSet omega =
      harperEulerSetEnergy y (harperOuterCentralBand false) omega +
        harperEulerSetEnergy y (harperDyadicCore 0) omega +
          harperEulerSetEnergy y (harperOuterCentralBand true) omega := by
  have hfalse : IntegrableOn
      (fun t : ℝ ↦ harperEulerDensity y omega t)
      (harperOuterCentralBand false) := by
    have hIcc : IntegrableOn
        (fun t : ℝ ↦ harperEulerDensity y omega t) (Icc (-1) 1) :=
      (continuous_harperEulerDensity_vertical y omega).continuousOn
        |>.integrableOn_compact isCompact_Icc
    exact hIcc.mono_set (by
      intro t ht
      simp only [harperOuterCentralBand, Bool.false_eq_true, if_false,
        Set.mem_Ico] at ht
      exact ⟨ht.1, by linarith [ht.2]⟩)
  have hcore :=
    integrableOn_harperEulerDensity_harperDyadicCore y omega 0
  have htrue : IntegrableOn
      (fun t : ℝ ↦ harperEulerDensity y omega t)
      (harperOuterCentralBand true) := by
    have hIcc : IntegrableOn
        (fun t : ℝ ↦ harperEulerDensity y omega t) (Icc (-1) 1) :=
      (continuous_harperEulerDensity_vertical y omega).continuousOn
        |>.integrableOn_compact isCompact_Icc
    exact hIcc.mono_set (by
      intro t ht
      simp only [harperOuterCentralBand, if_true, Set.mem_Ioc] at ht
      exact ⟨by linarith [ht.1], ht.2⟩)
  unfold harperEulerSetEnergy at ⊢
  rw [harperCentralUnitSet_split,
    setIntegral_union
      disjoint_harperOuterCentralBand_false_union_core_true
      (measurableSet_harperOuterCentralBand true)
      (hfalse.union hcore) htrue,
    setIntegral_union disjoint_harperOuterCentralBand_false_core
      (measurableSet_harperDyadicCore 0) hfalse hcore]
  ring



theorem harperEulerLocalEnergy_eq_setEnergy
    (y : ℕ) (positive : Bool) (shell : ℕ) (omega : Omega) :
    harperEulerLocalEnergy y positive shell omega =
      harperEulerSetEnergy y
        (harperEulerUnitInterval positive shell) omega := by
  rfl

theorem harperEulerUnitInterval_zero_subset_centralUnit
    (positive : Bool) :
    harperEulerUnitInterval positive 0 ⊆ harperCentralUnitSet := by
  intro t ht
  cases positive with
  | false =>
      simp only [harperEulerUnitInterval, Bool.false_eq_true, if_false,
        Set.mem_Ioc] at ht
      simp only [harperCentralUnitSet, Set.mem_Icc]
      norm_num at ht ⊢
      exact ⟨by linarith, by linarith⟩
  | true =>
      simp only [harperEulerUnitInterval, if_true, Set.mem_Ico] at ht
      simp only [harperCentralUnitSet, Set.mem_Icc]
      norm_num at ht ⊢
      exact ⟨by linarith, by linarith⟩



theorem harperEulerLocalEnergy_zero_le_centralUnit
    {y : ℕ} (hy : 1 < y) (positive : Bool) (omega : Omega) :
    harperEulerLocalEnergy y positive 0 omega ≤
      harperEulerSetEnergy y harperCentralUnitSet omega := by
  rw [harperEulerLocalEnergy_eq_setEnergy]
  unfold harperEulerSetEnergy
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast hy)
  apply (div_le_div_iff_of_pos_right hlog).2
  apply setIntegral_mono_set
    ((continuous_harperEulerDensity_vertical y omega).continuousOn
      |>.integrableOn_compact isCompact_Icc)
  · exact Filter.Eventually.of_forall fun t ↦
      harperEulerDensity_nonneg y omega t
  · exact Filter.Eventually.of_forall fun t ht ↦
      harperEulerUnitInterval_zero_subset_centralUnit positive ht

private theorem integrable_harperEulerSetEnergy_twoThird
    {y : ℕ} (hy : 1 < y) {I : Set ℝ}
    (hI : MeasurableSet I) (hIfinite : volume I ≠ ∞) :
    Integrable (fun omega ↦
      harperEulerSetEnergy y I omega ^ harperTwoThird) μ := by
  apply integrable_rpow_of_integrable_nonneg
    (integrable_harperEulerSetEnergy y hI hIfinite)
  · exact harperEulerSetEnergy_nonneg hy hI
  · norm_num [harperTwoThird]
  · norm_num [harperTwoThird]



theorem integral_harperEulerSetEnergy_centralUnit_twoThird_le
    {y : ℕ} (hy : 2 ≤ y)
    {outerBudget : Bool → ℝ} {coreBudget : ℝ}
    (houter : ∀ positive,
      (∫ omega,
        harperEulerSetEnergy y (harperOuterCentralBand positive) omega ^
          harperTwoThird ∂μ) ≤ outerBudget positive)
    (hcore :
      (∫ omega,
        harperEulerSetEnergy y (harperDyadicCore 0) omega ^
          harperTwoThird ∂μ) ≤ coreBudget) :
    (∫ omega,
      harperEulerSetEnergy y harperCentralUnitSet omega ^
        harperTwoThird ∂μ) ≤
      outerBudget false + coreBudget + outerBudget true := by
  have hy1 : 1 < y := by omega
  have hnonnegOuter : ∀ positive omega,
      0 ≤ harperEulerSetEnergy y
        (harperOuterCentralBand positive) omega :=
    fun positive ↦ harperEulerSetEnergy_nonneg hy1
      (measurableSet_harperOuterCentralBand positive)
  have hnonnegCore : ∀ omega,
      0 ≤ harperEulerSetEnergy y (harperDyadicCore 0) omega :=
    harperEulerSetEnergy_nonneg hy1 (measurableSet_harperDyadicCore 0)
  have hpointwise (omega : Omega) :
      harperEulerSetEnergy y harperCentralUnitSet omega ^ harperTwoThird ≤
        harperEulerSetEnergy y (harperOuterCentralBand false) omega ^
            harperTwoThird +
          harperEulerSetEnergy y (harperDyadicCore 0) omega ^
            harperTwoThird +
          harperEulerSetEnergy y (harperOuterCentralBand true) omega ^
            harperTwoThird := by
    rw [harperEulerSetEnergy_centralUnit_split]
    have hfirst := Real.rpow_add_le_add_rpow (p := harperTwoThird)
      (hnonnegOuter false omega) (hnonnegCore omega)
      (by norm_num [harperTwoThird]) (by norm_num [harperTwoThird])
    have hsecond := Real.rpow_add_le_add_rpow (p := harperTwoThird)
      (add_nonneg (hnonnegOuter false omega) (hnonnegCore omega))
      (hnonnegOuter true omega)
      (by norm_num [harperTwoThird]) (by norm_num [harperTwoThird])
    exact hsecond.trans (add_le_add hfirst (le_refl
      (harperEulerSetEnergy y (harperOuterCentralBand true) omega ^
        harperTwoThird)))
  have hcentralInt := integrable_harperEulerSetEnergy_twoThird hy1
    measurableSet_harperCentralUnitSet harperCentralUnitSet_finite
  have hfalseInt := integrable_harperEulerSetEnergy_twoThird hy1
    (measurableSet_harperOuterCentralBand false)
    (harperOuterCentralBand_finite false)
  have hcoreInt := integrable_harperEulerSetEnergy_twoThird hy1
    (measurableSet_harperDyadicCore 0) (harperDyadicCore_finite 0)
  have htrueInt := integrable_harperEulerSetEnergy_twoThird hy1
    (measurableSet_harperOuterCentralBand true)
    (harperOuterCentralBand_finite true)
  calc
    (∫ omega,
        harperEulerSetEnergy y harperCentralUnitSet omega ^
          harperTwoThird ∂μ) ≤
        ∫ omega,
          (harperEulerSetEnergy y (harperOuterCentralBand false) omega ^
              harperTwoThird +
            harperEulerSetEnergy y (harperDyadicCore 0) omega ^
              harperTwoThird) +
            harperEulerSetEnergy y (harperOuterCentralBand true) omega ^
              harperTwoThird ∂μ :=
      integral_mono hcentralInt ((hfalseInt.add hcoreInt).add htrueInt)
        hpointwise
    _ = (∫ omega,
          (harperEulerSetEnergy y (harperOuterCentralBand false) omega ^
              harperTwoThird +
            harperEulerSetEnergy y (harperDyadicCore 0) omega ^
              harperTwoThird) ∂μ) +
        ∫ omega,
          harperEulerSetEnergy y (harperOuterCentralBand true) omega ^
            harperTwoThird ∂μ := by
      exact integral_add (hfalseInt.add hcoreInt) htrueInt
    _ = ((∫ omega,
          harperEulerSetEnergy y (harperOuterCentralBand false) omega ^
            harperTwoThird ∂μ) +
        ∫ omega,
          harperEulerSetEnergy y (harperDyadicCore 0) omega ^
            harperTwoThird ∂μ) +
        ∫ omega,
          harperEulerSetEnergy y (harperOuterCentralBand true) omega ^
            harperTwoThird ∂μ := by
      rw [integral_add hfalseInt hcoreInt]
    _ ≤ outerBudget false + coreBudget + outerBudget true :=
      (add_le_add) (add_le_add (houter false) hcore) (houter true)



theorem integral_harperEulerLocalEnergy_zero_twoThird_le_of_centralUnit
    {y : ℕ} (hy : 2 ≤ y) {B : ℝ}
    (hcentral :
      (∫ omega,
        harperEulerSetEnergy y harperCentralUnitSet omega ^
          harperTwoThird ∂μ) ≤ B) (positive : Bool) :
    (∫ omega,
      harperEulerLocalEnergy y positive 0 omega ^ harperTwoThird ∂μ) ≤
      B := by
  have hy1 : 1 < y := by omega
  have hlocalInt := integrable_harperEulerLocalEnergy_twoThird hy1 positive 0
  have hcentralInt := integrable_harperEulerSetEnergy_twoThird hy1
    measurableSet_harperCentralUnitSet harperCentralUnitSet_finite
  calc
    (∫ omega,
        harperEulerLocalEnergy y positive 0 omega ^ harperTwoThird ∂μ) ≤
        ∫ omega,
          harperEulerSetEnergy y harperCentralUnitSet omega ^
            harperTwoThird ∂μ := by
      apply integral_mono hlocalInt hcentralInt
      intro omega
      exact Real.rpow_le_rpow
        (harperEulerLocalEnergy_nonneg hy1 positive 0 omega)
        (harperEulerLocalEnergy_zero_le_centralUnit hy1 positive omega)
        (by norm_num [harperTwoThird])
    _ ≤ B := hcentral

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateTranslationBinPartition.lean.
section

open MeasureTheory Set Filter
open scoped BigOperators

namespace Erdos.Problem1144









def candidateWholeLogBin (T h : ℝ) (j : ℕ) : Set ℝ :=
  Ioc (T + (j : ℝ) * h) (T + ((j + 1 : ℕ) : ℝ) * h)

theorem candidateWholeLogBin_eq (T h : ℝ) (j : ℕ) :
    candidateWholeLogBin T h j = Ioc (T + (j : ℝ) * h) (T + (j : ℝ) * h + h) := by
  unfold candidateWholeLogBin
  congr 1
  push_cast
  ring

theorem measurableSet_candidateWholeLogBin (T h : ℝ) (j : ℕ) :
    MeasurableSet (candidateWholeLogBin T h j) := measurableSet_Ioc

theorem candidateWholeLogBin_disjoint {T h : ℝ} (hh : 0 ≤ h) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (candidateWholeLogBin T h j) (candidateWholeLogBin T h k) := by
  rcases lt_or_gt_of_ne hjk with hjk | hkj
  · apply Ioc_disjoint_Ioc_of_le
    have hc : ((j + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hjk
    have hm := mul_le_mul_of_nonneg_right hc hh
    linarith
  · apply Disjoint.symm
    apply Ioc_disjoint_Ioc_of_le
    have hc : ((k + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hkj
    have hm := mul_le_mul_of_nonneg_right hc hh
    linarith

theorem candidateWholeLogBin_union {T h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    (⋃ j ∈ Finset.range n, candidateWholeLogBin T h j) = Ioc T (T + (n : ℝ) * h) := by
  apply Subset.antisymm
  · apply iUnion_subset
    intro j
    apply iUnion_subset
    intro hj
    have hjn : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Finset.mem_range.mp hj
    apply Ioc_subset_Ioc
    · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh)
    · have hm := mul_le_mul_of_nonneg_right hjn hh
      linarith
  · simpa only [candidateWholeLogBin, Nat.cast_zero, zero_mul, add_zero] using
      Ioc_subset_biUnion_Ioc n (fun j ↦ T + (j : ℝ) * h)

theorem candidateWholeLogBin_volume {T h : ℝ} (hh : 0 ≤ h) (j : ℕ) :
    volume.real (candidateWholeLogBin T h j) = h := by
  rw [candidateWholeLogBin_eq, Real.volume_real_Ioc_of_le (by linarith)]
  ring


theorem candidate_ceil_bin_coverage {D h : ℝ} (hD : 0 ≤ D) (hh : 0 < h) :
    D ≤ (⌈D / h⌉₊ : ℝ) * h ∧ (⌈D / h⌉₊ : ℝ) * h < D + h := by
  constructor
  · exact (div_le_iff₀ hh).mp (Nat.le_ceil (D / h))
  · have he := Nat.ceil_lt_add_one (div_nonneg hD hh.le)
    have hm := mul_lt_mul_of_pos_right he hh
    simpa only [add_mul, div_mul_cancel₀ D hh.ne', one_mul] using hm



theorem candidate_macroscopic_ceil_bin_coverage {β T h : ℝ}
    (hβ : 1 ≤ β) (hT : 1 ≤ T) (hh : 0 < h) (hh1 : h ≤ 1) :
    β * T ≤ T + (⌈((β - 1) * T) / h⌉₊ : ℝ) * h ∧
      (⌈((β - 1) * T) / h⌉₊ : ℝ) * h ≤ β * T := by
  have hD : 0 ≤ (β - 1) * T := mul_nonneg (sub_nonneg.mpr hβ) (by linarith)
  have hc := candidate_ceil_bin_coverage hD hh
  constructor <;> linarith [hc.1, hc.2]


theorem candidate_mem_logPrimeBin_iff {z h : ℝ} {p : ℕ} :
    p ∈ candidateLogPrimeBin z h ↔
      Nat.Prime p ∧ z < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ z + h := by
  constructor
  · exact candidate_mem_logPrimeBin_log_bounds
  · rintro ⟨hp, hleft, hright⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hp⟩
    · exact (Nat.floor_lt (Real.exp_pos _).le).mpr ((Real.lt_log_iff_exp_lt hp0).mp hleft)
    · exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr ((Real.log_le_iff_le_exp hp0).mp hright)

theorem candidateLogPrimeBin_disjoint {T h : ℝ} (hh : 0 ≤ h) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (candidateLogPrimeBin (T + (j : ℝ) * h) h)
      (candidateLogPrimeBin (T + (k : ℝ) * h) h) := by
  apply Finset.disjoint_left.mpr
  intro p hpj hpk
  have hj := (candidate_mem_logPrimeBin_log_bounds hpj).2
  have hk := (candidate_mem_logPrimeBin_log_bounds hpk).2
  have hdis := candidateWholeLogBin_disjoint (T := T) hh hjk
  rw [candidateWholeLogBin_eq, candidateWholeLogBin_eq] at hdis
  exact Set.disjoint_left.mp hdis hj hk



theorem candidateLogPrimeBin_union {T h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    (Finset.range n).biUnion (fun j ↦ candidateLogPrimeBin (T + (j : ℝ) * h) h) =
      (Finset.Ioc ⌊Real.exp T⌋₊ ⌊Real.exp (T + (n : ℝ) * h)⌋₊).filter Nat.Prime := by
  change _ = candidateLogPrimeBin T ((n : ℝ) * h)
  ext p
  rw [Finset.mem_biUnion, candidate_mem_logPrimeBin_iff]
  constructor
  · rintro ⟨j, hj, hp⟩
    have hp' := candidate_mem_logPrimeBin_log_bounds hp
    have hmem : Real.log (p : ℝ) ∈ ⋃ j ∈ Finset.range n, candidateWholeLogBin T h j := by
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj,
        by rw [candidateWholeLogBin_eq]; exact hp'.2⟩⟩
    rw [candidateWholeLogBin_union hh n] at hmem
    exact ⟨hp'.1, hmem⟩
  · rintro ⟨hpP, hpL, hpR⟩
    have hmem : Real.log (p : ℝ) ∈ ⋃ j ∈ Finset.range n, candidateWholeLogBin T h j := by
      rw [candidateWholeLogBin_union hh n]
      exact ⟨hpL, hpR⟩
    obtain ⟨j, hmem⟩ := mem_iUnion.mp hmem
    obtain ⟨hj, hpj⟩ := mem_iUnion.mp hmem
    rw [candidateWholeLogBin_eq] at hpj
    exact ⟨j, hj, candidate_mem_logPrimeBin_iff.mpr ⟨hpP, hpj⟩⟩



noncomputable def candidateWholeBinStep (T h : ℝ) (n : ℕ) (b : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, (candidateWholeLogBin T h j).indicator (fun _ ↦ b j) x

theorem measurable_candidateWholeBinStep (T h : ℝ) (n : ℕ) (b : ℕ → ℝ) :
    Measurable (candidateWholeBinStep T h n b) := by
  apply Finset.measurable_sum
  intro j _
  exact measurable_const.indicator (measurableSet_candidateWholeLogBin T h j)

theorem candidate_integrable_wholeBinStep (T h : ℝ) (n : ℕ) (b : ℕ → ℝ) :
    Integrable (candidateWholeBinStep T h n b) := by
  apply integrable_finsetSum
  intro j _
  apply (integrable_indicator_iff (measurableSet_candidateWholeLogBin T h j)).mpr
  exact integrableOn_const (by simp [candidateWholeLogBin])

theorem candidateWholeBinStep_eq_of_mem {T h : ℝ} {n j : ℕ} {x : ℝ}
    (hh : 0 ≤ h) (hj : j ∈ Finset.range n) (hx : x ∈ candidateWholeLogBin T h j)
    (b : ℕ → ℝ) : candidateWholeBinStep T h n b x = b j := by
  unfold candidateWholeBinStep
  rw [Finset.sum_eq_single j]
  · exact Set.indicator_of_mem hx _
  · intro k _ hkj
    have hnot : x ∉ candidateWholeLogBin T h k := fun hk ↦
      Set.disjoint_left.mp (candidateWholeLogBin_disjoint hh hkj) hk hx
    exact Set.indicator_of_notMem hnot _
  · exact fun hn ↦ (hn hj).elim

theorem candidateWholeBinStep_eq_zero_of_not_mem {T h : ℝ} {n : ℕ} {x : ℝ}
    (hx : x ∉ ⋃ j ∈ Finset.range n, candidateWholeLogBin T h j) (b : ℕ → ℝ) :
    candidateWholeBinStep T h n b x = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  exact Set.indicator_of_notMem (fun hxj ↦ hx (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, hxj⟩⟩)) _

theorem candidateWholeBinStep_mul {T h : ℝ} (hh : 0 ≤ h) (n : ℕ) (b c : ℕ → ℝ) (x : ℝ) :
    candidateWholeBinStep T h n b x * candidateWholeBinStep T h n c x =
      candidateWholeBinStep T h n (fun j ↦ b j * c j) x := by
  by_cases hx : x ∈ ⋃ j ∈ Finset.range n, candidateWholeLogBin T h j
  · obtain ⟨j, hx⟩ := mem_iUnion.mp hx
    obtain ⟨hj, hxj⟩ := mem_iUnion.mp hx
    simp only [candidateWholeBinStep_eq_of_mem hh hj hxj]
  · simp only [candidateWholeBinStep_eq_zero_of_not_mem hx, mul_zero]

theorem candidate_integral_wholeBinStep {T h : ℝ} (hh : 0 ≤ h) (n : ℕ) (b : ℕ → ℝ) :
    (∫ x, candidateWholeBinStep T h n b x) = ∑ j ∈ Finset.range n, h * b j := by
  unfold candidateWholeBinStep
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_indicator_const _ (measurableSet_candidateWholeLogBin T h j),
      candidateWholeLogBin_volume hh, smul_eq_mul]
  · intro j _
    exact (integrable_indicator_iff (measurableSet_candidateWholeLogBin T h j)).mpr
      (integrableOn_const (by simp [candidateWholeLogBin]))

theorem candidate_integrable_wholeBinStep_mul {T h : ℝ} (hh : 0 ≤ h)
    (n : ℕ) (b c : ℕ → ℝ) :
    Integrable (fun x ↦ candidateWholeBinStep T h n b x * candidateWholeBinStep T h n c x) := by
  simp_rw [candidateWholeBinStep_mul hh]
  exact candidate_integrable_wholeBinStep T h n (fun j ↦ b j * c j)



theorem candidate_integral_wholeBinStep_mul {T h : ℝ} (hh : 0 ≤ h)
    (n : ℕ) (b c : ℕ → ℝ) :
    (∫ x, candidateWholeBinStep T h n b x * candidateWholeBinStep T h n c x) =
      ∑ j ∈ Finset.range n, h * b j * c j := by
  simp_rw [candidateWholeBinStep_mul hh]
  simpa only [mul_assoc] using candidate_integral_wholeBinStep hh n (fun j ↦ b j * c j)

theorem candidate_memLp_wholeBinStep_two {T h : ℝ} (hh : 0 ≤ h) (n : ℕ) (b : ℕ → ℝ) :
    MemLp (candidateWholeBinStep T h n b) 2 volume := by
  apply (memLp_two_iff_integrable_sq
    (measurable_candidateWholeBinStep T h n b).aestronglyMeasurable).mpr
  simpa only [pow_two] using candidate_integrable_wholeBinStep_mul hh n b b




theorem candidate_wholeBinStep_gram_eq {ι : Type*} {T h : ℝ}
    (hh : 0 ≤ h) (n : ℕ) (b : ι → ℕ → ℝ) :
    candidateWeightedGram volume (fun i ↦ candidateWholeBinStep T h n (b i)) (fun _ ↦ 1) =
      fun i k ↦ ∑ j ∈ Finset.range n, h * b i j * b k j := by
  funext i k
  simp only [candidateWeightedGram, one_mul]
  exact candidate_integral_wholeBinStep_mul hh n (b i) (b k)



theorem candidate_integral_sq_sub_wholeBinStep {T h : ℝ} (hh : 0 ≤ h) (n : ℕ)
    (f : ℝ → ℝ) (c : ℕ → ℝ) (hf : MemLp f 2 volume)
    (hsupport : ∀ x, x ∉ Ioc T (T + (n : ℝ) * h) → f x = 0) :
    (∫ x, (f x - candidateWholeBinStep T h n c x) ^ 2) =
      ∑ j ∈ Finset.range n, ∫ x in candidateWholeLogBin T h j, (f x - c j) ^ 2 := by
  have hE : Integrable (fun x ↦ (f x - candidateWholeBinStep T h n c x) ^ 2) :=
    (hf.sub (candidate_memLp_wholeBinStep_two hh n c)).integrable_sq
  have hzero : ∀ x, x ∉ Ioc T (T + (n : ℝ) * h) →
      (f x - candidateWholeBinStep T h n c x) ^ 2 = 0 := by
    intro x hx
    have hx' : x ∉ ⋃ j ∈ Finset.range n, candidateWholeLogBin T h j := by
      rwa [candidateWholeLogBin_union hh n]
    rw [hsupport x hx, candidateWholeBinStep_eq_zero_of_not_mem hx' c]
    norm_num
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← candidateWholeLogBin_union hh n]
  rw [integral_biUnion_finset (Finset.range n)
    (fun j _ ↦ measurableSet_candidateWholeLogBin T h j)
    (fun _ _ _ _ hjk ↦ candidateWholeLogBin_disjoint hh hjk)
    (fun _ _ ↦ hE.integrableOn)]
  apply Finset.sum_congr rfl
  intro j hj
  apply setIntegral_congr_fun (measurableSet_candidateWholeLogBin T h j)
  intro x hx
  dsimp only
  rw [candidateWholeBinStep_eq_of_mem hh hj hx c]

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem520/HarperScheduledCDF.lean.
section

open Finset MeasureTheory ProbabilityTheory Set

namespace Erdos
namespace Problem520










noncomputable def harperScheduledComparisonFrequency (j : ℕ) : ℝ :=
  (2 : ℝ) ^ j








theorem fejer_coefficient_le_one : (2 * Real.pi)⁻¹ ≤ (1 : ℝ) := by
  apply inv_le_one_of_one_le₀
  nlinarith [Real.pi_gt_three]




end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperBlockPath.lean.
section

open Finset MeasureTheory ProbabilityTheory Set

namespace Erdos
namespace Problem520









noncomputable def harperScheduledCenteredBlockVector
    (y start n : ℕ) (t u : ℝ) :
    HarperPrimeCube y → (Fin n → ℝ) :=
  fun eta j ↦ harperCenteredLinearPrimeBlockSum y
    (harperScheduledPrimeBlock y (start + (j : ℕ))) t u eta

def harperScheduledCenteredBlockSurvivalSet
    (y start n : ℕ) (t u x : ℝ) : Set (HarperPrimeCube y) :=
  {eta | gaussianWalkSurvives n x
    (harperScheduledCenteredBlockVector y start n t u eta)}






theorem sum_harperScheduledCenteredBlockVector_eq_rangeFrom
    (y start n : ℕ) (t u : ℝ) (eta : HarperPrimeCube y) :
    (∑ j : Fin n, harperScheduledCenteredBlockVector y start n t u eta j) =
      harperCenteredLinearPrimeBlockSum y
        (harperScheduledPrimeRangeFrom y start n) t u eta := by
  unfold harperScheduledCenteredBlockVector
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ harperCenteredLinearPrimeBlockSum y
      (harperScheduledPrimeBlock y (start + k)) t u eta) n]
  exact sum_harperCenteredLinearPrimeBlockSum_eq_rangeFrom
    y start n t u eta

end Problem520
end Erdos

end
