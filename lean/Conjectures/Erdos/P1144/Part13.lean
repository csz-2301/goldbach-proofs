import Conjectures.Erdos.P1144.Part10
import Conjectures.Erdos.P1144.Part07
import Conjectures.Erdos.P1144.Part11
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Order.Lattice
import Mathlib.MeasureTheory.Order.Group.Lattice
import Conjectures.Erdos.P1144.Part12

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperTrackBFiniteBlock.lean.
section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem1144

















































noncomputable def squarefreeWeightedSum
    (S : Finset ℕ) (w : ℕ → ℝ) (omega : Omega) : ℝ :=
  ∑ n ∈ S, w n * gSquarefree omega n


theorem integrable_gSquarefree_mul_gSquarefree (a b : ℕ) :
    Integrable
      (fun omega : Omega => gSquarefree omega a * gSquarefree omega b) mu := by
  by_cases ha : Squarefree a <;> by_cases hb : Squarefree b
  · simpa [gSquarefree, ha, hb] using integrable_f_mul_f a b
  · simp [gSquarefree, hb]
  · simp [gSquarefree, ha]
  · simp [gSquarefree, ha, hb]



theorem integral_gSquarefree_mul_gSquarefree_eq
    {a b : ℕ} (ha_pos : 0 < a) (hb_pos : 0 < b) :
    ∫ omega, gSquarefree omega a * gSquarefree omega b ∂mu =
      (if Squarefree a ∧ Squarefree b then squareIndicator (a * b) else 0) := by
  by_cases ha : Squarefree a <;> by_cases hb : Squarefree b
  · simp [gSquarefree, ha, hb, integral_f_mul_f_eq_squareIndicator ha_pos hb_pos]
  · simp [gSquarefree, hb]
  · simp [gSquarefree, ha]
  · simp [gSquarefree, ha, hb]



theorem integrable_squarefreeWeightedSum_sq
    (S : Finset ℕ) (w : ℕ → ℝ) :
    Integrable (fun omega : Omega => (squarefreeWeightedSum S w omega) ^ 2) mu := by
  classical
  unfold squarefreeWeightedSum
  simp_rw [pow_two, Finset.sum_mul_sum]
  exact
    integrable_finsetSum S fun a _ha =>
      integrable_finsetSum S fun b _hb =>
        ((integrable_gSquarefree_mul_gSquarefree a b).const_mul (w a * w b)).congr
          (ae_of_all _ fun omega => by ring)


theorem integral_squarefreeWeightedSum_sq_eq
    (S : Finset ℕ) (w : ℕ → ℝ)
    (hpos : ∀ n, n ∈ S → 0 < n) :
    ∫ omega, (squarefreeWeightedSum S w omega) ^ 2 ∂mu =
      ∑ a ∈ S, ∑ b ∈ S,
        w a * w b *
          (if Squarefree a ∧ Squarefree b then squareIndicator (a * b) else 0) := by
  classical
  unfold squarefreeWeightedSum
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro a ha
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl ?_
      intro b hb
      have ha_pos : 0 < a := hpos a ha
      have hb_pos : 0 < b := hpos b hb
      calc
        ∫ omega, (w a * gSquarefree omega a) * (w b * gSquarefree omega b) ∂mu
            =
          w a * w b *
            ∫ omega, gSquarefree omega a * gSquarefree omega b ∂mu := by
              rw [← integral_const_mul]
              congr 1
              funext omega
              ring
        _ =
          w a * w b *
            (if Squarefree a ∧ Squarefree b then squareIndicator (a * b) else 0) := by
              rw [integral_gSquarefree_mul_gSquarefree_eq ha_pos hb_pos]
    · intro b _hb
      exact
        ((integrable_gSquarefree_mul_gSquarefree a b).const_mul
          (w a * w b)).congr
          (ae_of_all _ fun omega => by ring)
  · intro a _ha
    exact
      integrable_finsetSum S fun b _hb =>
        ((integrable_gSquarefree_mul_gSquarefree a b).const_mul
          (w a * w b)).congr
          (ae_of_all _ fun omega => by ring)


theorem eq_of_squarefree_mul_isSquare
    {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (_ha_pos : 0 < a) (_hb_pos : 0 < b)
    (hsq : IsSquare (a * b)) :
    a = b := by
  have h :=
    squarefree_parts_eq_of_mul_square
      (a := a) (b := b) (da := a) (db := b) (ua := 1) (ub := 1)
      (by norm_num) (by norm_num) ha hb (by simp) (by simp) hsq
  exact h



theorem squareIndicator_mul_squarefree_eq_ite
    {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (ha_pos : 0 < a) (hb_pos : 0 < b) :
    squareIndicator (a * b) = if a = b then 1 else 0 := by
  classical
  rw [squareIndicator]
  by_cases hsq : IsSquare (a * b)
  · rw [if_pos hsq,
      if_pos (eq_of_squarefree_mul_isSquare ha hb ha_pos hb_pos hsq)]
  · have hne : a ≠ b := by
      intro hab
      apply hsq
      subst hab
      exact ⟨a, by ring⟩
    rw [if_neg hsq, if_neg hne]





theorem integral_squarefreeWeightedSum_sq_eq_diag
    (S : Finset ℕ) (w : ℕ → ℝ)
    (hpos : ∀ n, n ∈ S → 0 < n)
    (hsf : ∀ n, n ∈ S → Squarefree n) :
    ∫ omega, (squarefreeWeightedSum S w omega) ^ 2 ∂mu =
      ∑ n ∈ S, (w n) ^ 2 := by
  classical
  rw [integral_squarefreeWeightedSum_sq_eq S w hpos]
  refine Finset.sum_congr rfl ?_
  intro a ha
  have ha_pos : 0 < a := hpos a ha
  have ha_sf : Squarefree a := hsf a ha
  calc
    ∑ b ∈ S, w a * w b *
        (if Squarefree a ∧ Squarefree b then squareIndicator (a * b) else 0)
        =
      ∑ b ∈ S, if a = b then w a * w b else 0 := by
        refine Finset.sum_congr rfl ?_
        intro b hb
        have hb_pos : 0 < b := hpos b hb
        have hb_sf : Squarefree b := hsf b hb
        rw [if_pos ⟨ha_sf, hb_sf⟩,
          squareIndicator_mul_squarefree_eq_ite ha_sf hb_sf ha_pos hb_pos]
        by_cases hab : a = b <;> simp [hab]
    _ = w a * w a := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro b hb hba
          have hab : a ≠ b := fun h => hba h.symm
          simp [hab]
        · intro ha_not
          exact False.elim (ha_not ha)
    _ = (w a) ^ 2 := by
        ring



















structure TrackBFiniteCoreParameters where
  K : ℕ
  Lambda : ℕ → ℝ
  ell : ℕ → ℝ
  theta : ℕ → ℝ
  rho : ℕ → ℝ
  eta : ℕ → ℝ
  V : ℕ → ℝ
  degree : ℕ → ℕ


noncomputable def trackBFiniteCoreBlockBudget
    (errProduct errBoundary errFlat errDegree errMOO errGaussian :
      ℕ → ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  errProduct j + errBoundary j + errFlat j + errDegree j +
    errMOO j + errGaussian j












abbrev TrackBFiniteBadEvents := Fin 6 → ℕ → Set Omega


def trackBFiniteCoreBadUnion
    (bad : TrackBFiniteBadEvents) (j : ℕ) : Set Omega :=
  ⋃ i : Fin 6, bad i j




abbrev TrackBFiniteErrorBudget := Fin 6 → ℕ → ℝ≥0∞


noncomputable def trackBFiniteCoreIndexedBudget
    (err : TrackBFiniteErrorBudget) (j : ℕ) : ℝ≥0∞ :=
  ∑ i : Fin 6, err i j


def trackBFiniteErrorBudgetOf
    (errProduct errBoundary errFlat errDegree errMOO errGaussian :
      ℕ → ℝ≥0∞) : TrackBFiniteErrorBudget
  | ⟨0, _⟩ => errProduct
  | ⟨1, _⟩ => errBoundary
  | ⟨2, _⟩ => errFlat
  | ⟨3, _⟩ => errDegree
  | ⟨4, _⟩ => errMOO
  | ⟨5, _⟩ => errGaussian

theorem trackBFiniteCoreIndexedBudget_of_named
    (errProduct errBoundary errFlat errDegree errMOO errGaussian :
      ℕ → ℝ≥0∞) (j : ℕ) :
    trackBFiniteCoreIndexedBudget
        (trackBFiniteErrorBudgetOf errProduct errBoundary errFlat errDegree
          errMOO errGaussian) j =
      trackBFiniteCoreBlockBudget errProduct errBoundary errFlat errDegree
        errMOO errGaussian j := by
  simp [trackBFiniteCoreIndexedBudget, trackBFiniteErrorBudgetOf,
    trackBFiniteCoreBlockBudget, Fin.sum_univ_six]


theorem measure_trackBFiniteCoreBadUnion_le_indexedBudget
    (bad : TrackBFiniteBadEvents) (err : TrackBFiniteErrorBudget)
    (hprob : ∀ i j, mu (bad i j) ≤ err i j) (j : ℕ) :
    mu (trackBFiniteCoreBadUnion bad j) ≤
      trackBFiniteCoreIndexedBudget err j := by
  classical
  unfold trackBFiniteCoreBadUnion trackBFiniteCoreIndexedBudget
  calc
    mu (⋃ i : Fin 6, bad i j)
        ≤ ∑ i : Fin 6, mu (bad i j) := by
          rw [show (⋃ i : Fin 6, bad i j) =
              ⋃ i ∈ (Finset.univ : Finset (Fin 6)), bad i j by
            ext omega
            simp]
          simpa using
            MeasureTheory.measure_biUnion_finset_le
              (Finset.univ : Finset (Fin 6)) (fun i => bad i j)
    _ ≤ ∑ i : Fin 6, err i j :=
          Finset.sum_le_sum fun i _hi => hprob i j



theorem measure_trackBSquarefreeBlockFailure_le_finiteCoreBudget
    (endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ) (B : ℕ → ℝ)
    (bad : TrackBFiniteBadEvents)
    (errProduct errBoundary errFlat errDegree errMOO errGaussian :
      ℕ → ℝ≥0∞)
    (hsubset :
      ∀ j,
        trackBSquarefreeBlockFailure 0 endpoint mesh B j ⊆
          trackBFiniteCoreBadUnion bad j)
    (hprob :
      ∀ i j,
        mu (bad i j) ≤
          trackBFiniteErrorBudgetOf errProduct errBoundary errFlat errDegree
            errMOO errGaussian i j)
    (j : ℕ) :
    mu (trackBSquarefreeBlockFailure 0 endpoint mesh B j) ≤
      trackBFiniteCoreBlockBudget errProduct errBoundary errFlat errDegree
        errMOO errGaussian j := by
  calc
    mu (trackBSquarefreeBlockFailure 0 endpoint mesh B j)
        ≤ mu (trackBFiniteCoreBadUnion bad j) :=
          measure_mono (hsubset j)
    _ ≤
        trackBFiniteCoreIndexedBudget
          (trackBFiniteErrorBudgetOf errProduct errBoundary errFlat errDegree
            errMOO errGaussian) j :=
          measure_trackBFiniteCoreBadUnion_le_indexedBudget bad
            (trackBFiniteErrorBudgetOf errProduct errBoundary errFlat errDegree
              errMOO errGaussian) hprob j
    _ =
        trackBFiniteCoreBlockBudget errProduct errBoundary errFlat errDegree
          errMOO errGaussian j :=
          trackBFiniteCoreIndexedBudget_of_named errProduct errBoundary
            errFlat errDegree errMOO errGaussian j


















def trackBTwoSidedMeshAbove
    (mesh : ℕ → ℕ) (threshold : ℕ → ℝ)
    (W : Fin 2 → ℕ → ℕ → Omega → ℝ) (j : ℕ) : Set Omega :=
  {omega |
    ∃ side : Fin 2, ∃ r ∈ Finset.Icc 1 (mesh j),
      threshold j < W side j r omega}


noncomputable def trackBTwoSidedMeshFirstMomentBudget
    (mesh : ℕ → ℕ) (threshold : ℕ → ℝ)
    (upper : Fin 2 → ℕ → ℕ → ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∑ side : Fin 2, ∑ r ∈ Finset.Icc 1 (mesh j),
    ENNReal.ofReal (upper side j r / threshold j)



theorem measure_nonneg_gt_le_first
    (W : Omega → ℝ) (A V : ℝ)
    (hA : 0 < A)
    (hint : Integrable W mu)
    (hnonneg : 0 ≤ᵐ[mu] W)
    (hmean : (∫ omega, W omega ∂mu) ≤ V) :
    mu {omega | A < W omega} ≤ ENNReal.ofReal (V / A) := by
  let T : Set Omega := {omega | A ≤ W omega}
  have hsubset : {omega | A < W omega} ⊆ T := by
    intro omega hlt
    exact le_of_lt (show A < W omega from hlt)
  have hmarkov :=
    mul_meas_ge_le_integral_of_nonneg (μ := mu)
      (f := W) hnonneg hint A
  have hTreal : mu.real T ≤ V / A := by
    have hmul : A * mu.real T ≤ V :=
      le_trans hmarkov hmean
    rw [le_div_iff₀ hA]
    simpa [mul_comm] using hmul
  have hEreal : mu.real {omega | A < W omega} ≤ V / A :=
    (measureReal_mono hsubset).trans hTreal
  rw [← ofReal_measureReal (μ := mu) (s := {omega | A < W omega})]
  exact ENNReal.ofReal_le_ofReal hEreal


theorem measure_trackBTwoSidedMeshAbove_le_firstMomentBudget
    (mesh : ℕ → ℕ) (threshold : ℕ → ℝ)
    (W : Fin 2 → ℕ → ℕ → Omega → ℝ)
    (upper : Fin 2 → ℕ → ℕ → ℝ)
    (hthreshold : ∀ j, 0 < threshold j)
    (hint :
      ∀ side j r, r ∈ Finset.Icc 1 (mesh j) →
        Integrable (fun omega => W side j r omega) mu)
    (hnonneg :
      ∀ side j r, r ∈ Finset.Icc 1 (mesh j) →
        0 ≤ᵐ[mu] fun omega => W side j r omega)
    (hmean :
      ∀ side j r, r ∈ Finset.Icc 1 (mesh j) →
        (∫ omega, W side j r omega ∂mu) ≤ upper side j r)
    (j : ℕ) :
    mu (trackBTwoSidedMeshAbove mesh threshold W j) ≤
      trackBTwoSidedMeshFirstMomentBudget mesh threshold upper j := by
  classical
  let s : Finset ℕ := Finset.Icc 1 (mesh j)
  let point : Fin 2 → ℕ → Set Omega := fun side r =>
    {omega | threshold j < W side j r omega}
  have hrewrite :
      trackBTwoSidedMeshAbove mesh threshold W j =
        ⋃ side : Fin 2, ⋃ r ∈ s, point side r := by
    ext omega
    constructor
    · intro h
      rcases h with ⟨side, r, hr, hlt⟩
      exact Set.mem_iUnion.mpr
        ⟨side, Set.mem_iUnion₂.mpr ⟨r, hr, hlt⟩⟩
    · intro h
      rcases Set.mem_iUnion.mp h with ⟨side, hside⟩
      rcases Set.mem_iUnion₂.mp hside with ⟨r, hr, hlt⟩
      exact ⟨side, r, hr, hlt⟩
  calc
    mu (trackBTwoSidedMeshAbove mesh threshold W j)
        = mu (⋃ side : Fin 2, ⋃ r ∈ s, point side r) := by
          rw [hrewrite]
    _ ≤ ∑ side : Fin 2, mu (⋃ r ∈ s, point side r) := by
          rw [show (⋃ side : Fin 2, ⋃ r ∈ s, point side r) =
              ⋃ side ∈ (Finset.univ : Finset (Fin 2)),
                ⋃ r ∈ s, point side r by
            ext omega
            simp]
          simpa using
            MeasureTheory.measure_biUnion_finset_le
              (Finset.univ : Finset (Fin 2))
              (fun side => ⋃ r ∈ s, point side r)
    _ ≤ ∑ side : Fin 2, ∑ r ∈ s, mu (point side r) := by
          exact Finset.sum_le_sum fun side _hside =>
            MeasureTheory.measure_biUnion_finset_le s (point side)
    _ ≤
        ∑ side : Fin 2, ∑ r ∈ s,
          ENNReal.ofReal (upper side j r / threshold j) := by
          refine Finset.sum_le_sum fun side _hside => ?_
          refine Finset.sum_le_sum fun r hr => ?_
          exact measure_nonneg_gt_le_first
            (W := fun omega => W side j r omega)
            (A := threshold j)
            (V := upper side j r)
            (hthreshold j)
            (hint side j r hr)
            (hnonneg side j r hr)
            (hmean side j r hr)
    _ =
        trackBTwoSidedMeshFirstMomentBudget mesh threshold upper j := by
          rfl



noncomputable def trackBMeshPartialSum
    (Z : ℕ → ℕ → Omega → ℝ) (j m : ℕ) (omega : Omega) : ℝ :=
  ∑ r ∈ Finset.Icc 1 m, Z j r omega



def trackBMeshPartialSumDeviation
    (mesh : ℕ → ℕ) (threshold : ℕ → ℝ)
    (Z : ℕ → ℕ → Omega → ℝ) (j : ℕ) : Set Omega :=
  {omega |
    ∃ m ∈ Finset.Icc 1 (mesh j),
      threshold j < |trackBMeshPartialSum Z j m omega|}


noncomputable def trackBMeshPartialSumSecondMomentBudget
    (mesh : ℕ → ℕ) (threshold : ℕ → ℝ)
    (partialSecond : ℕ → ℕ → ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∑ m ∈ Finset.Icc 1 (mesh j),
    ENNReal.ofReal (partialSecond j m / (threshold j) ^ 2)


theorem measure_trackBMeshPartialSumDeviation_le_secondMomentBudget
    (mesh : ℕ → ℕ) (threshold : ℕ → ℝ)
    (Z : ℕ → ℕ → Omega → ℝ)
    (partialSecond : ℕ → ℕ → ℝ)
    (hthreshold : ∀ j, 0 < threshold j)
    (hint :
      ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
        Integrable
          (fun omega => (trackBMeshPartialSum Z j m omega) ^ 2) mu)
    (hsecond :
      ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
        (∫ omega, (trackBMeshPartialSum Z j m omega) ^ 2 ∂mu) ≤
          partialSecond j m)
    (j : ℕ) :
    mu (trackBMeshPartialSumDeviation mesh threshold Z j) ≤
      trackBMeshPartialSumSecondMomentBudget mesh threshold partialSecond j := by
  classical
  let s : Finset ℕ := Finset.Icc 1 (mesh j)
  let point : ℕ → Set Omega := fun m =>
    {omega | threshold j < |trackBMeshPartialSum Z j m omega|}
  have hsubset :
      trackBMeshPartialSumDeviation mesh threshold Z j ⊆
        ⋃ m ∈ s, point m := by
    intro omega hdev
    rcases hdev with ⟨m, hm, hbad⟩
    exact Set.mem_iUnion₂.mpr ⟨m, hm, hbad⟩
  calc
    mu (trackBMeshPartialSumDeviation mesh threshold Z j)
        ≤ mu (⋃ m ∈ s, point m) :=
          measure_mono hsubset
    _ ≤ ∑ m ∈ s, mu (point m) :=
          MeasureTheory.measure_biUnion_finset_le s point
    _ ≤
        ∑ m ∈ s,
          ENNReal.ofReal (partialSecond j m / (threshold j) ^ 2) := by
          exact Finset.sum_le_sum fun m hm =>
            measure_abs_error_gt_le_second
              (E := fun omega => trackBMeshPartialSum Z j m omega)
              (A := threshold j)
              (V := partialSecond j m)
              (hthreshold j)
              (hint j m hm)
              (hsecond j m hm)
    _ =
        trackBMeshPartialSumSecondMomentBudget mesh threshold
          partialSecond j := by
          rfl



noncomputable def trackBFiniteCoreToCompleteBudget
    (endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ) (A : ℕ → ℝ)
    (errorSecond : ℕ → ℕ → ℝ)
    (errProduct errBoundary errFlat errDegree errMOO errGaussian :
      ℕ → ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  trackBFiniteCoreBlockBudget errProduct errBoundary errFlat errDegree
      errMOO errGaussian j +
    trackBGridSecondMomentBudget endpoint mesh A errorSecond j











structure TrackBFiniteCoreToCompleteCertificate where
  params : TrackBFiniteCoreParameters
  endpoint : ℕ → ℕ → ℕ
  mesh : ℕ → ℕ
  level : ℕ → ℝ
  B : ℕ → ℝ
  A : ℕ → ℝ
  errorSecond : ℕ → ℕ → ℝ
  errProduct : ℕ → ℝ≥0∞
  errBoundary : ℕ → ℝ≥0∞
  errFlat : ℕ → ℝ≥0∞
  errDegree : ℕ → ℝ≥0∞
  errMOO : ℕ → ℝ≥0∞
  errGaussian : ℕ → ℝ≥0∞
  B_pos : ∀ j, 0 < B j
  A_pos : ∀ j, 0 < A j
  A_le_quarter_B : ∀ j, A j ≤ B j / 4
  level_le_half_B : ∀ j, level j ≤ B j / 2
  endpoint_tendsto_atTop :
    ∀ N0 : ℕ, ∀ᶠ j in atTop,
      ∀ m, m ∈ Finset.Icc 1 (mesh j) → N0 ≤ endpoint j m
  level_tendsto_atTop : Tendsto level atTop atTop
  B_tendsto_atTop : Tendsto B atTop atTop
  error_second_integrable :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      Integrable
        (fun omega => (trackBError omega (endpoint j m)) ^ 2) mu
  error_second_upper :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      (∫ omega, (trackBError omega (endpoint j m)) ^ 2 ∂mu) ≤
        errorSecond j m
  fail_summable :
    (∑' j,
      trackBFiniteCoreToCompleteBudget endpoint mesh A errorSecond
        errProduct errBoundary errFlat errDegree errMOO errGaussian j) ≠ ⊤
  prob_squarefree_block_fail :
    ∀ j,
      mu (trackBSquarefreeBlockFailure 0 endpoint mesh B j) ≤
        trackBFiniteCoreBlockBudget errProduct errBoundary errFlat errDegree
          errMOO errGaussian j




structure TrackBFiniteCoreEventCertificate extends
    TrackBFiniteCoreToCompleteCertificate where
  bad : TrackBFiniteBadEvents
  squarefree_failure_subset_bad :
    ∀ j,
      trackBSquarefreeBlockFailure 0 endpoint mesh B j ⊆
        trackBFiniteCoreBadUnion bad j
  bad_prob :
    ∀ i j,
      mu (bad i j) ≤
        trackBFiniteErrorBudgetOf errProduct errBoundary errFlat errDegree
          errMOO errGaussian i j



noncomputable def trackBFiniteCoreToCompleteCertificate_of_eventCertificate
    (h : TrackBFiniteCoreEventCertificate) :
    TrackBFiniteCoreToCompleteCertificate where
  params := h.params
  endpoint := h.endpoint
  mesh := h.mesh
  level := h.level
  B := h.B
  A := h.A
  errorSecond := h.errorSecond
  errProduct := h.errProduct
  errBoundary := h.errBoundary
  errFlat := h.errFlat
  errDegree := h.errDegree
  errMOO := h.errMOO
  errGaussian := h.errGaussian
  B_pos := h.B_pos
  A_pos := h.A_pos
  A_le_quarter_B := h.A_le_quarter_B
  level_le_half_B := h.level_le_half_B
  endpoint_tendsto_atTop := h.endpoint_tendsto_atTop
  level_tendsto_atTop := h.level_tendsto_atTop
  B_tendsto_atTop := h.B_tendsto_atTop
  error_second_integrable := h.error_second_integrable
  error_second_upper := h.error_second_upper
  fail_summable := h.fail_summable
  prob_squarefree_block_fail :=
    measure_trackBSquarefreeBlockFailure_le_finiteCoreBudget
      h.endpoint h.mesh h.B h.bad h.errProduct h.errBoundary h.errFlat
      h.errDegree h.errMOO h.errGaussian h.squarefree_failure_subset_bad
      h.bad_prob




noncomputable def trackBSecondMomentCertificate_of_finiteCoreToComplete
    (h : TrackBFiniteCoreToCompleteCertificate) :
    TrackBSecondMomentCertificate where
  base := 0
  endpoint := h.endpoint
  mesh := h.mesh
  level := h.level
  B := h.B
  A := h.A
  failBrownian := trackBFiniteCoreBlockBudget h.errProduct h.errBoundary
    h.errFlat h.errDegree h.errMOO h.errGaussian
  errorSecond := h.errorSecond
  B_pos := h.B_pos
  A_pos := h.A_pos
  A_le_quarter_B := h.A_le_quarter_B
  level_le_half_B := h.level_le_half_B
  endpoint_tendsto_atTop := h.endpoint_tendsto_atTop
  level_tendsto_atTop := h.level_tendsto_atTop
  B_tendsto_atTop := h.B_tendsto_atTop
  error_second_integrable := h.error_second_integrable
  error_second_upper := h.error_second_upper
  fail_summable := by
    simpa [trackBFiniteCoreToCompleteBudget] using h.fail_summable
  prob_brownian_fail := h.prob_squarefree_block_fail
















structure TrackBDirectProbabilityInput (err : ℕ → ℝ≥0∞) where
  bad : ℕ → Set Omega
  prob : ∀ j, mu (bad j) ≤ err j


def TrackBDirectProbabilityInput.mono
    {err err' : ℕ → ℝ≥0∞}
    (h : TrackBDirectProbabilityInput err)
    (hle : ∀ j, err j ≤ err' j) :
    TrackBDirectProbabilityInput err' where
  bad := h.bad
  prob := fun j => (h.prob j).trans (hle j)









structure TrackBRoughCoreGaussianReplacementCertificate
    (errRG : ℕ → ℝ≥0∞) where
  bad : ℕ → Set Omega
  prob : ∀ j, mu (bad j) ≤ errRG j







structure TrackBPrefixMartingaleReplacementCertificate
    (errRG : ℕ → ℝ≥0∞) where
  bad : ℕ → Set Omega
  prob : ∀ j, mu (bad j) ≤ errRG j



def TrackBPrefixMartingaleReplacementCertificate.toRoughCoreGaussianReplacement
    {errRG : ℕ → ℝ≥0∞}
    (h : TrackBPrefixMartingaleReplacementCertificate errRG) :
    TrackBRoughCoreGaussianReplacementCertificate errRG where
  bad := h.bad
  prob := h.prob



def TrackBPrefixMartingaleReplacementCertificate.toDirectProbabilityInput
    {errRG : ℕ → ℝ≥0∞}
    (h : TrackBPrefixMartingaleReplacementCertificate errRG) :
    TrackBDirectProbabilityInput errRG where
  bad := h.bad
  prob := h.prob



def TrackBRoughCoreGaussianReplacementCertificate.toDirectProbabilityInput
    {errRG : ℕ → ℝ≥0∞}
    (h : TrackBRoughCoreGaussianReplacementCertificate errRG) :
    TrackBDirectProbabilityInput errRG where
  bad := h.bad
  prob := h.prob



noncomputable def trackBGaussianCrossingBudget
    (etaTerm meshTerm varianceTerm : ℕ → ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  etaTerm j + meshTerm j + varianceTerm j














structure TrackBGaussianCrossingCertificate
    (etaTerm meshTerm varianceTerm : ℕ → ℝ≥0∞) where
  bad : ℕ → Set Omega
  prob :
    ∀ j, mu (bad j) ≤
      trackBGaussianCrossingBudget etaTerm meshTerm varianceTerm j



def TrackBGaussianCrossingCertificate.toDirectProbabilityInput
    {etaTerm meshTerm varianceTerm : ℕ → ℝ≥0∞}
    (h : TrackBGaussianCrossingCertificate etaTerm meshTerm varianceTerm) :
    TrackBDirectProbabilityInput
      (trackBGaussianCrossingBudget etaTerm meshTerm varianceTerm) where
  bad := h.bad
  prob := h.prob





noncomputable def TrackBGaussianCrossingCertificate.toDirectProbabilityInputAs
    {etaTerm meshTerm varianceTerm errGaussian : ℕ → ℝ≥0∞}
    (h : TrackBGaussianCrossingCertificate etaTerm meshTerm varianceTerm)
    (herr :
      errGaussian = trackBGaussianCrossingBudget etaTerm meshTerm varianceTerm) :
    TrackBDirectProbabilityInput errGaussian where
  bad := h.bad
  prob := by
    intro j
    rw [herr]
    exact h.prob j



noncomputable def TrackBGaussianCrossingCertificate.toDirectProbabilityInputLe
    {etaTerm meshTerm varianceTerm errGaussian : ℕ → ℝ≥0∞}
    (h : TrackBGaussianCrossingCertificate etaTerm meshTerm varianceTerm)
    (hle :
      ∀ j,
        trackBGaussianCrossingBudget etaTerm meshTerm varianceTerm j ≤
          errGaussian j) :
    TrackBDirectProbabilityInput errGaussian :=
  h.toDirectProbabilityInput.mono hle















def trackBSmallPrimeProductBad
    (fullProduct truncatedProduct : ℕ → Omega → ℝ)
    (lower upper truncTolerance : ℕ → ℝ) (j : ℕ) : Set Omega :=
  {omega | (fullProduct j omega) ^ 2 < lower j} ∪
    {omega | upper j < (fullProduct j omega) ^ 2} ∪
      {omega | truncTolerance j <
        |fullProduct j omega - truncatedProduct j omega|}


noncomputable def trackBSmallPrimeProductBudget
    (errLower errUpper errTrunc : ℕ → ℝ≥0∞) (j : ℕ) : ℝ≥0∞ :=
  errLower j + errUpper j + errTrunc j



theorem measure_trackBSmallPrimeProductBad_le
    (fullProduct truncatedProduct : ℕ → Omega → ℝ)
    (lower upper truncTolerance : ℕ → ℝ)
    (errLower errUpper errTrunc : ℕ → ℝ≥0∞)
    (hLower :
      ∀ j,
        mu {omega | (fullProduct j omega) ^ 2 < lower j} ≤ errLower j)
    (hUpper :
      ∀ j,
        mu {omega | upper j < (fullProduct j omega) ^ 2} ≤ errUpper j)
    (hTrunc :
      ∀ j,
        mu {omega | truncTolerance j <
          |fullProduct j omega - truncatedProduct j omega|} ≤ errTrunc j)
    (j : ℕ) :
    mu (trackBSmallPrimeProductBad fullProduct truncatedProduct lower upper
      truncTolerance j) ≤
      trackBSmallPrimeProductBudget errLower errUpper errTrunc j := by
  let A : Set Omega := {omega | (fullProduct j omega) ^ 2 < lower j}
  let B : Set Omega := {omega | upper j < (fullProduct j omega) ^ 2}
  let C : Set Omega :=
    {omega | truncTolerance j <
      |fullProduct j omega - truncatedProduct j omega|}
  calc
    mu (trackBSmallPrimeProductBad fullProduct truncatedProduct lower upper
        truncTolerance j)
        = mu (A ∪ B ∪ C) := by
          rfl
    _ = mu (A ∪ (B ∪ C)) := by
          rw [Set.union_assoc]
    _ ≤ mu A + mu (B ∪ C) :=
          measure_union_le A (B ∪ C)
    _ ≤ errLower j + (errUpper j + errTrunc j) := by
          exact add_le_add (hLower j)
            ((measure_union_le B C).trans
              (add_le_add (hUpper j) (hTrunc j)))
    _ =
        trackBSmallPrimeProductBudget errLower errUpper errTrunc j := by
          simp [trackBSmallPrimeProductBudget, add_assoc]



structure TrackBSmallPrimeProductCertificate (errProduct : ℕ → ℝ≥0∞) where
  fullProduct : ℕ → Omega → ℝ
  truncatedProduct : ℕ → Omega → ℝ
  lower : ℕ → ℝ
  upper : ℕ → ℝ
  truncTolerance : ℕ → ℝ
  errLower : ℕ → ℝ≥0∞
  errUpper : ℕ → ℝ≥0∞
  errTrunc : ℕ → ℝ≥0∞
  lower_prob :
    ∀ j,
      mu {omega | (fullProduct j omega) ^ 2 < lower j} ≤ errLower j
  upper_prob :
    ∀ j,
      mu {omega | upper j < (fullProduct j omega) ^ 2} ≤ errUpper j
  trunc_prob :
    ∀ j,
      mu {omega | truncTolerance j <
        |fullProduct j omega - truncatedProduct j omega|} ≤ errTrunc j
  budget_le :
    ∀ j,
      trackBSmallPrimeProductBudget errLower errUpper errTrunc j ≤
        errProduct j



noncomputable def TrackBSmallPrimeProductCertificate.toDirectProbabilityInput
    {errProduct : ℕ → ℝ≥0∞}
    (h : TrackBSmallPrimeProductCertificate errProduct) :
    TrackBDirectProbabilityInput errProduct where
  bad := trackBSmallPrimeProductBad h.fullProduct h.truncatedProduct
    h.lower h.upper h.truncTolerance
  prob := by
    intro j
    exact
      (measure_trackBSmallPrimeProductBad_le h.fullProduct h.truncatedProduct
        h.lower h.upper h.truncTolerance h.errLower h.errUpper h.errTrunc
        h.lower_prob h.upper_prob h.trunc_prob j).trans
        (h.budget_le j)


noncomputable def TrackBSmallPrimeProductCertificate.mono
    {errProduct errProduct' : ℕ → ℝ≥0∞}
    (h : TrackBSmallPrimeProductCertificate errProduct)
    (hle : ∀ j, errProduct j ≤ errProduct' j) :
    TrackBSmallPrimeProductCertificate errProduct' where
  fullProduct := h.fullProduct
  truncatedProduct := h.truncatedProduct
  lower := h.lower
  upper := h.upper
  truncTolerance := h.truncTolerance
  errLower := h.errLower
  errUpper := h.errUpper
  errTrunc := h.errTrunc
  lower_prob := h.lower_prob
  upper_prob := h.upper_prob
  trunc_prob := h.trunc_prob
  budget_le := fun j => (h.budget_le j).trans (hle j)




structure TrackBBoundaryMomentInput
    (mesh : ℕ → ℕ) (errBoundary : ℕ → ℝ≥0∞) where
  threshold : ℕ → ℝ
  energy : Fin 2 → ℕ → ℕ → Omega → ℝ
  upper : Fin 2 → ℕ → ℕ → ℝ
  threshold_pos : ∀ j, 0 < threshold j
  integrable :
    ∀ side j r, r ∈ Finset.Icc 1 (mesh j) →
      Integrable (fun omega => energy side j r omega) mu
  nonneg :
    ∀ side j r, r ∈ Finset.Icc 1 (mesh j) →
      0 ≤ᵐ[mu] fun omega => energy side j r omega
  mean :
    ∀ side j r, r ∈ Finset.Icc 1 (mesh j) →
      (∫ omega, energy side j r omega ∂mu) ≤ upper side j r
  budget_le :
    ∀ j,
      trackBTwoSidedMeshFirstMomentBudget mesh threshold upper j ≤
        errBoundary j


noncomputable def TrackBBoundaryMomentInput.mono
    {mesh : ℕ → ℕ} {errBoundary errBoundary' : ℕ → ℝ≥0∞}
    (h : TrackBBoundaryMomentInput mesh errBoundary)
    (hle : ∀ j, errBoundary j ≤ errBoundary' j) :
    TrackBBoundaryMomentInput mesh errBoundary' where
  threshold := h.threshold
  energy := h.energy
  upper := h.upper
  threshold_pos := h.threshold_pos
  integrable := h.integrable
  nonneg := h.nonneg
  mean := h.mean
  budget_le := fun j => (h.budget_le j).trans (hle j)



structure TrackBPartialSecondMomentInput
    (mesh : ℕ → ℕ) (err : ℕ → ℝ≥0∞) where
  threshold : ℕ → ℝ
  tail : ℕ → ℕ → Omega → ℝ
  partialSecond : ℕ → ℕ → ℝ
  threshold_pos : ∀ j, 0 < threshold j
  integrable :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      Integrable
        (fun omega => (trackBMeshPartialSum tail j m omega) ^ 2) mu
  second :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      (∫ omega, (trackBMeshPartialSum tail j m omega) ^ 2 ∂mu) ≤
        partialSecond j m
  budget_le :
    ∀ j,
      trackBMeshPartialSumSecondMomentBudget mesh threshold partialSecond j ≤
        err j


noncomputable def TrackBPartialSecondMomentInput.mono
    {mesh : ℕ → ℕ} {err err' : ℕ → ℝ≥0∞}
    (h : TrackBPartialSecondMomentInput mesh err)
    (hle : ∀ j, err j ≤ err' j) :
    TrackBPartialSecondMomentInput mesh err' where
  threshold := h.threshold
  tail := h.tail
  partialSecond := h.partialSecond
  threshold_pos := h.threshold_pos
  integrable := h.integrable
  second := h.second
  budget_le := fun j => (h.budget_le j).trans (hle j)





structure TrackBSquarefreeTailSecondMomentCertificate
    (mesh : ℕ → ℕ) (err : ℕ → ℝ≥0∞) where
  threshold : ℕ → ℝ
  tail : ℕ → ℕ → Omega → ℝ
  support : ℕ → ℕ → Finset ℕ
  weight : ℕ → ℕ → ℕ → ℝ
  partialSecond : ℕ → ℕ → ℝ
  threshold_pos : ∀ j, 0 < threshold j
  repr :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      ∀ omega,
        trackBMeshPartialSum tail j m omega =
          squarefreeWeightedSum (support j m) (weight j m) omega
  support_pos :
    ∀ j m n, m ∈ Finset.Icc 1 (mesh j) → n ∈ support j m → 0 < n
  support_squarefree :
    ∀ j m n, m ∈ Finset.Icc 1 (mesh j) → n ∈ support j m →
      Squarefree n
  coeff_second_le :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      (∑ n ∈ support j m, (weight j m n) ^ 2) ≤ partialSecond j m
  budget_le :
    ∀ j,
      trackBMeshPartialSumSecondMomentBudget mesh threshold partialSecond j ≤
        err j


noncomputable def TrackBSquarefreeTailSecondMomentCertificate.mono
    {mesh : ℕ → ℕ} {err err' : ℕ → ℝ≥0∞}
    (h : TrackBSquarefreeTailSecondMomentCertificate mesh err)
    (hle : ∀ j, err j ≤ err' j) :
    TrackBSquarefreeTailSecondMomentCertificate mesh err' where
  threshold := h.threshold
  tail := h.tail
  support := h.support
  weight := h.weight
  partialSecond := h.partialSecond
  threshold_pos := h.threshold_pos
  repr := h.repr
  support_pos := h.support_pos
  support_squarefree := h.support_squarefree
  coeff_second_le := h.coeff_second_le
  budget_le := fun j => (h.budget_le j).trans (hle j)



noncomputable def
    TrackBSquarefreeTailSecondMomentCertificate.toPartialSecondMomentInput
    {mesh : ℕ → ℕ} {err : ℕ → ℝ≥0∞}
    (h : TrackBSquarefreeTailSecondMomentCertificate mesh err) :
    TrackBPartialSecondMomentInput mesh err where
  threshold := h.threshold
  tail := h.tail
  partialSecond := h.partialSecond
  threshold_pos := h.threshold_pos
  integrable := by
    intro j m hm
    have hfun :
        (fun omega : Omega => (trackBMeshPartialSum h.tail j m omega) ^ 2)
          =
        (fun omega : Omega =>
          (squarefreeWeightedSum (h.support j m) (h.weight j m) omega) ^ 2) := by
      funext omega
      rw [h.repr j m hm omega]
    rw [hfun]
    exact integrable_squarefreeWeightedSum_sq (h.support j m) (h.weight j m)
  second := by
    intro j m hm
    have hfun :
        (fun omega : Omega => (trackBMeshPartialSum h.tail j m omega) ^ 2)
          =
        (fun omega : Omega =>
          (squarefreeWeightedSum (h.support j m) (h.weight j m) omega) ^ 2) := by
      funext omega
      rw [h.repr j m hm omega]
    rw [hfun]
    calc
      ∫ omega,
          (squarefreeWeightedSum (h.support j m) (h.weight j m) omega) ^ 2 ∂mu
          =
          ∑ n ∈ h.support j m, (h.weight j m n) ^ 2 := by
            exact
              integral_squarefreeWeightedSum_sq_eq_diag
                (h.support j m) (h.weight j m)
                (fun n hn => h.support_pos j m n hm hn)
                (fun n hn => h.support_squarefree j m n hm hn)
      _ ≤ h.partialSecond j m := h.coeff_second_le j m hm
  budget_le := h.budget_le













structure TrackBGridErrorSquarefreeMomentInput
    (endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ)
    (errorSecond : ℕ → ℕ → ℝ) where
  support : ℕ → ℕ → Finset ℕ
  weight : ℕ → ℕ → ℕ → ℝ
  repr :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      ∀ omega,
        trackBError omega (endpoint j m) =
          squarefreeWeightedSum (support j m) (weight j m) omega
  support_pos :
    ∀ j m n, m ∈ Finset.Icc 1 (mesh j) → n ∈ support j m → 0 < n
  support_squarefree :
    ∀ j m n, m ∈ Finset.Icc 1 (mesh j) → n ∈ support j m →
      Squarefree n
  coeff_second_le :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      (∑ n ∈ support j m, (weight j m n) ^ 2) ≤ errorSecond j m

















structure TrackBGridErrorPointwiseMomentInput
    (endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ) where
  support : ℕ → ℕ → Finset ℕ
  weight : ℕ → ℕ → ℕ → ℝ
  repr :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      ∀ omega,
        trackBError omega (endpoint j m) =
          squarefreeWeightedSum (support j m) (weight j m) omega
  support_pos :
    ∀ j m n, m ∈ Finset.Icc 1 (mesh j) → n ∈ support j m → 0 < n
  support_squarefree :
    ∀ j m n, m ∈ Finset.Icc 1 (mesh j) → n ∈ support j m →
      Squarefree n
  support_card_le :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      ((support j m).card : ℝ) ≤ ((endpoint j m + 1 : ℕ) : ℝ)
  coeff_abs_le :
    ∀ j m n, m ∈ Finset.Icc 1 (mesh j) → n ∈ support j m →
      |weight j m n| ≤ (Real.sqrt (((endpoint j m + 1 : ℕ) : ℝ)))⁻¹


theorem TrackBGridErrorPointwiseMomentInput.coeff_second_le_one
    {endpoint : ℕ → ℕ → ℕ} {mesh : ℕ → ℕ}
    (h : TrackBGridErrorPointwiseMomentInput endpoint mesh) :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      (∑ n ∈ h.support j m, (h.weight j m n) ^ 2) ≤ 1 := by
  intro j m hm
  let N : ℕ := endpoint j m + 1
  have hN_pos_nat : 0 < N := by
    dsimp [N]
    exact Nat.succ_pos _
  have hN_pos_real : 0 < ((N : ℕ) : ℝ) := by exact_mod_cast hN_pos_nat
  have hsqrt_pos : 0 < Real.sqrt (((N : ℕ) : ℝ)) :=
    Real.sqrt_pos_of_pos hN_pos_real
  have hterm :
      ∀ n ∈ h.support j m,
        (h.weight j m n) ^ 2 ≤
          (Real.sqrt (((N : ℕ) : ℝ)))⁻¹ ^ 2 := by
    intro n hn
    have habs :
        |h.weight j m n| ≤
          (Real.sqrt (((N : ℕ) : ℝ)))⁻¹ := by
      simpa [N] using h.coeff_abs_le j m n hm hn
    have hinv_nonneg :
        0 ≤ (Real.sqrt (((N : ℕ) : ℝ)))⁻¹ :=
      inv_nonneg.mpr (Real.sqrt_nonneg _)
    exact sq_le_sq.mpr (by simpa [abs_of_nonneg hinv_nonneg] using habs)
  calc
    (∑ n ∈ h.support j m, (h.weight j m n) ^ 2)
        ≤
      ∑ n ∈ h.support j m,
        (Real.sqrt (((N : ℕ) : ℝ)))⁻¹ ^ 2 := by
        exact Finset.sum_le_sum fun n hn => hterm n hn
    _ =
      ((h.support j m).card : ℝ) *
        (Real.sqrt (((N : ℕ) : ℝ)))⁻¹ ^ 2 := by
        simp
    _ ≤
      ((N : ℕ) : ℝ) *
        (Real.sqrt (((N : ℕ) : ℝ)))⁻¹ ^ 2 := by
        have hcard :
            ((h.support j m).card : ℝ) ≤ ((N : ℕ) : ℝ) := by
          simpa [N] using h.support_card_le j m hm
        exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = 1 := by
        rw [show (Real.sqrt (((N : ℕ) : ℝ)))⁻¹ ^ 2 =
            ((Real.sqrt (((N : ℕ) : ℝ)) ^ 2)⁻¹) by
            rw [inv_pow]]
        rw [Real.sq_sqrt (le_of_lt hN_pos_real)]
        field_simp [hN_pos_real.ne']



def TrackBGridErrorPointwiseMomentInput.toSquarefreeMomentInput
    {endpoint : ℕ → ℕ → ℕ} {mesh : ℕ → ℕ}
    (h : TrackBGridErrorPointwiseMomentInput endpoint mesh) :
    TrackBGridErrorSquarefreeMomentInput endpoint mesh (fun _ _ => 1) where
  support := h.support
  weight := h.weight
  repr := h.repr
  support_pos := h.support_pos
  support_squarefree := h.support_squarefree
  coeff_second_le := h.coeff_second_le_one



noncomputable def trackBGridErrorCanonicalSupport (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (N + 1)).filter Squarefree












noncomputable def trackBGridErrorCanonicalWeight (N d : ℕ) : ℝ :=
  ((Nat.sqrt ((N + 1) / d) : ℕ) : ℝ) /
      Real.sqrt (((N + 1 : ℕ) : ℝ)) -
    (Real.sqrt ((d : ℕ) : ℝ))⁻¹



noncomputable def trackBCompleteCanonicalWeight (N d : ℕ) : ℝ :=
  ((Nat.sqrt ((N + 1) / d) : ℕ) : ℝ) /
    Real.sqrt (((N + 1 : ℕ) : ℝ))












noncomputable def trackBCompleteCanonicalUnnormalizedWeight
    (n d : ℕ) : ℝ :=
  ((Nat.sqrt (n / d) : ℕ) : ℝ)










theorem canonicalUnnormalizedWeightedSum_eq_squareMultiplierCount
    (omega : Omega) (n : ℕ) :
    squarefreeWeightedSum ((Finset.Icc 1 n).filter Squarefree)
        (trackBCompleteCanonicalUnnormalizedWeight n) omega =
      ∑ d ∈ Finset.Icc 1 n,
        ∑ _k ∈ (Finset.Icc 1 n).filter (fun k => k ^ 2 * d ≤ n),
          gSquarefree omega d := by
  classical
  unfold squarefreeWeightedSum trackBCompleteCanonicalUnnormalizedWeight
  calc
    (∑ d ∈ (Finset.Icc 1 n).filter Squarefree,
        ((Nat.sqrt (n / d) : ℕ) : ℝ) * gSquarefree omega d)
        =
      ∑ d ∈ Finset.Icc 1 n,
        ((Nat.sqrt (n / d) : ℕ) : ℝ) * gSquarefree omega d := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro d hd
        by_cases hsf : Squarefree d
        · simp [hsf]
        · simp [hsf, gSquarefree]
    _ =
      ∑ d ∈ Finset.Icc 1 n,
        (( ((Finset.Icc 1 n).filter fun k => k ^ 2 * d ≤ n).card : ℕ) : ℝ) *
          gSquarefree omega d := by
        refine Finset.sum_congr rfl ?_
        intro d hd
        have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
        rw [card_square_multipliers_le n d hdpos]
    _ =
      ∑ d ∈ Finset.Icc 1 n,
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k ^ 2 * d ≤ n),
          gSquarefree omega d := by
        refine Finset.sum_congr rfl ?_
        intro d hd
        simp [mul_comm]








theorem S_eq_canonicalUnnormalized_of_squareSmoothing
    (omega : Omega) (n : ℕ) :
    S omega n =
      squarefreeWeightedSum ((Finset.Icc 1 n).filter Squarefree)
        (trackBCompleteCanonicalUnnormalizedWeight n) omega := by
  rw [S_eq_squareSmoothing omega n]
  rw [sum_GSquarefree_div_sq_eq_squareMultiplierCount omega n]
  exact (canonicalUnnormalizedWeightedSum_eq_squareMultiplierCount omega n).symm








theorem normSum_eq_canonicalWeightedSum_of_S_eq_unnormalized
    (omega : Omega) (N : ℕ)
    (hS :
      S omega (N + 1) =
        squarefreeWeightedSum (trackBGridErrorCanonicalSupport N)
          (trackBCompleteCanonicalUnnormalizedWeight (N + 1)) omega) :
    normSum omega N =
      squarefreeWeightedSum (trackBGridErrorCanonicalSupport N)
        (trackBCompleteCanonicalWeight N) omega := by
  classical
  unfold normSum
  rw [hS]
  unfold squarefreeWeightedSum trackBCompleteCanonicalWeight
    trackBCompleteCanonicalUnnormalizedWeight
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro d _hd
  ring

theorem trackBGridErrorCanonicalWeight_le_zero_aux
    {n d : ℕ} (hnpos : 0 < n) (hdpos : 0 < d) :
    ((Nat.sqrt (n / d) : ℝ) / Real.sqrt ((n : ℕ) : ℝ) -
        (Real.sqrt ((d : ℕ) : ℝ))⁻¹) ≤ 0 := by
  let k := Nat.sqrt (n / d)
  have hnR : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast hnpos
  have hdR : 0 < ((d : ℕ) : ℝ) := by exact_mod_cast hdpos
  have hsn : 0 < Real.sqrt ((n : ℕ) : ℝ) := Real.sqrt_pos_of_pos hnR
  have hsd : 0 < Real.sqrt ((d : ℕ) : ℝ) := Real.sqrt_pos_of_pos hdR
  have hnat : d * k ^ 2 ≤ n := by
    dsimp [k]
    calc
      d * (Nat.sqrt (n / d)) ^ 2 ≤ d * (n / d) := by
        exact Nat.mul_le_mul_left d (Nat.sqrt_le' (n / d))
      _ = (n / d) * d := by ring
      _ ≤ n := Nat.div_mul_le_self n d
  have hsq :
      ((k : ℝ) * Real.sqrt ((d : ℕ) : ℝ)) ^ 2 ≤
        (Real.sqrt ((n : ℕ) : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hdR),
      Real.sq_sqrt (le_of_lt hnR)]
    have hnat_comm : k ^ 2 * d ≤ n := by
      simpa [Nat.mul_comm] using hnat
    exact_mod_cast hnat_comm
  have hmul :
      (k : ℝ) * Real.sqrt ((d : ℕ) : ℝ) ≤
        Real.sqrt ((n : ℕ) : ℝ) := by
    have habs := sq_le_sq.mp hsq
    simpa [abs_of_nonneg
        (mul_nonneg (by positivity) (Real.sqrt_nonneg _)),
      abs_of_nonneg (Real.sqrt_nonneg _)] using habs
  have hdiv1 :
      (k : ℝ) ≤ Real.sqrt ((n : ℕ) : ℝ) /
        Real.sqrt ((d : ℕ) : ℝ) := by
    rw [le_div_iff₀ hsd]
    simpa [mul_comm] using hmul
  have hdiv :
      (k : ℝ) / Real.sqrt ((n : ℕ) : ℝ) ≤
        (Real.sqrt ((d : ℕ) : ℝ))⁻¹ := by
    calc
      (k : ℝ) / Real.sqrt ((n : ℕ) : ℝ) ≤
          (Real.sqrt ((n : ℕ) : ℝ) / Real.sqrt ((d : ℕ) : ℝ)) /
            Real.sqrt ((n : ℕ) : ℝ) := by
        exact div_le_div_of_nonneg_right hdiv1 (le_of_lt hsn)
      _ = (Real.sqrt ((d : ℕ) : ℝ))⁻¹ := by
        field_simp [hsn.ne', hsd.ne']
  linarith

theorem trackBGridErrorCanonicalWeight_ge_neg_aux
    {n d : ℕ} (hnpos : 0 < n) (hdpos : 0 < d) :
    - (Real.sqrt ((n : ℕ) : ℝ))⁻¹ ≤
      ((Nat.sqrt (n / d) : ℝ) / Real.sqrt ((n : ℕ) : ℝ) -
        (Real.sqrt ((d : ℕ) : ℝ))⁻¹) := by
  let k := Nat.sqrt (n / d)
  have hnR : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast hnpos
  have hdR : 0 < ((d : ℕ) : ℝ) := by exact_mod_cast hdpos
  have hsn : 0 < Real.sqrt ((n : ℕ) : ℝ) := Real.sqrt_pos_of_pos hnR
  have hsd : 0 < Real.sqrt ((d : ℕ) : ℝ) := Real.sqrt_pos_of_pos hdR
  have hnat : n ≤ d * (k + 1) ^ 2 := by
    dsimp [k]
    have hmod : n % d < d := Nat.mod_lt n hdpos
    have hlt : n < d * (n / d + 1) := by
      calc
        n = n % d + d * (n / d) := by rw [Nat.mod_add_div]
        _ < d + d * (n / d) := Nat.add_lt_add_right hmod _
        _ = d * (n / d + 1) := by ring
    have hq :
        n / d + 1 ≤ (Nat.sqrt (n / d) + 1) ^ 2 :=
      Nat.succ_le_succ_sqrt' (n / d)
    have hle :
        d * (n / d + 1) ≤
          d * (Nat.sqrt (n / d) + 1) ^ 2 := by
      exact Nat.mul_le_mul_left d hq
    exact le_trans (le_of_lt hlt) hle
  have hsq :
      (Real.sqrt ((n : ℕ) : ℝ)) ^ 2 ≤
        (((k + 1 : ℕ) : ℝ) * Real.sqrt ((d : ℕ) : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt hnR),
      Real.sq_sqrt (le_of_lt hdR)]
    norm_num
    have hnat_comm : n ≤ (k + 1) ^ 2 * d := by
      simpa [Nat.mul_comm] using hnat
    exact_mod_cast hnat_comm
  have hmul :
      Real.sqrt ((n : ℕ) : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) * Real.sqrt ((d : ℕ) : ℝ) := by
    have habs := sq_le_sq.mp hsq
    have hk1_nonneg : 0 ≤ ((k : ℝ) + 1) := by positivity
    have hcast : (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 := by
      norm_num
    rw [hcast]
    rw [hcast] at habs
    simpa [abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (mul_nonneg hk1_nonneg (Real.sqrt_nonneg _)),
      abs_of_nonneg hk1_nonneg] using habs
  have hdiv :
      (Real.sqrt ((d : ℕ) : ℝ))⁻¹ ≤
        (((k + 1 : ℕ) : ℝ)) / Real.sqrt ((n : ℕ) : ℝ) := by
    rw [le_div_iff₀ hsn]
    rw [inv_mul_eq_div]
    rw [div_le_iff₀ hsd]
    simpa [mul_comm] using hmul
  have hone :
      (((k + 1 : ℕ) : ℝ) / Real.sqrt ((n : ℕ) : ℝ)) =
        (k : ℝ) / Real.sqrt ((n : ℕ) : ℝ) +
          (Real.sqrt ((n : ℕ) : ℝ))⁻¹ := by
    norm_num [Nat.cast_add, add_div, one_div]
  rw [hone] at hdiv
  linarith



theorem trackBGridErrorCanonicalWeight_abs_le
    {N d : ℕ} (hdpos : 0 < d) :
    |trackBGridErrorCanonicalWeight N d| ≤
      (Real.sqrt (((N + 1 : ℕ) : ℝ)))⁻¹ := by
  unfold trackBGridErrorCanonicalWeight
  let n : ℕ := N + 1
  have hnpos : 0 < n := by
    dsimp [n]
    exact Nat.succ_pos _
  have hle0 :=
    trackBGridErrorCanonicalWeight_le_zero_aux
      (n := n) (d := d) hnpos hdpos
  have hge :=
    trackBGridErrorCanonicalWeight_ge_neg_aux
      (n := n) (d := d) hnpos hdpos
  dsimp [n] at hle0 hge
  rw [abs_of_nonpos hle0]
  linarith

theorem trackBGridErrorCanonicalSupport_pos
    {N d : ℕ} (hd : d ∈ trackBGridErrorCanonicalSupport N) :
    0 < d := by
  rw [trackBGridErrorCanonicalSupport, Finset.mem_filter, Finset.mem_Icc] at hd
  exact hd.1.1

theorem trackBGridErrorCanonicalSupport_squarefree
    {N d : ℕ} (hd : d ∈ trackBGridErrorCanonicalSupport N) :
    Squarefree d := by
  rw [trackBGridErrorCanonicalSupport, Finset.mem_filter] at hd
  exact hd.2

theorem trackBGridErrorCanonicalSupport_card_le (N : ℕ) :
    ((trackBGridErrorCanonicalSupport N).card : ℝ) ≤
      (((N + 1 : ℕ) : ℝ)) := by
  have hcard_nat :
      (trackBGridErrorCanonicalSupport N).card ≤ N + 1 := by
    calc
      (trackBGridErrorCanonicalSupport N).card
          ≤ (Finset.Icc 1 (N + 1)).card := by
          exact Finset.card_filter_le _ _
      _ = N + 1 := by
          simp
  exact_mod_cast hcard_nat



theorem squarefreeCriticalSum_eq_canonicalWeightedSum (omega : Omega) (N : ℕ) :
    squarefreeCriticalSum omega N =
      squarefreeWeightedSum (trackBGridErrorCanonicalSupport N)
        (fun d => (Real.sqrt ((d : ℕ) : ℝ))⁻¹) omega := by
  classical
  unfold squarefreeCriticalSum squarefreeWeightedSum
    trackBGridErrorCanonicalSupport
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro d hd
  by_cases hsf : Squarefree d
  · simp [hsf, div_eq_mul_inv, mul_comm]
  · simp [hsf]



theorem trackBError_eq_canonicalWeightedSum_of_normSum_eq
    (omega : Omega) (N : ℕ)
    (hcomplete :
      normSum omega N =
        squarefreeWeightedSum (trackBGridErrorCanonicalSupport N)
          (trackBCompleteCanonicalWeight N) omega) :
    trackBError omega N =
      squarefreeWeightedSum (trackBGridErrorCanonicalSupport N)
        (trackBGridErrorCanonicalWeight N) omega := by
  classical
  rw [trackBError, hcomplete,
    squarefreeCriticalSum_eq_canonicalWeightedSum omega N]
  unfold squarefreeWeightedSum trackBGridErrorCanonicalWeight
    trackBCompleteCanonicalWeight
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro d hd
  ring





structure TrackBGridErrorCanonicalMomentInput
    (endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ) where
  repr :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      ∀ omega,
        trackBError omega (endpoint j m) =
          squarefreeWeightedSum
            (trackBGridErrorCanonicalSupport (endpoint j m))
            (trackBGridErrorCanonicalWeight (endpoint j m)) omega
  coeff_abs_le :
    ∀ j m d, m ∈ Finset.Icc 1 (mesh j) →
      d ∈ trackBGridErrorCanonicalSupport (endpoint j m) →
        |trackBGridErrorCanonicalWeight (endpoint j m) d| ≤
          (Real.sqrt (((endpoint j m + 1 : ℕ) : ℝ)))⁻¹



noncomputable def TrackBGridErrorCanonicalMomentInput.toPointwiseMomentInput
    {endpoint : ℕ → ℕ → ℕ} {mesh : ℕ → ℕ}
    (h : TrackBGridErrorCanonicalMomentInput endpoint mesh) :
    TrackBGridErrorPointwiseMomentInput endpoint mesh where
  support j m := trackBGridErrorCanonicalSupport (endpoint j m)
  weight j m := trackBGridErrorCanonicalWeight (endpoint j m)
  repr := h.repr
  support_pos := by
    intro j m n _hm hn
    exact trackBGridErrorCanonicalSupport_pos hn
  support_squarefree := by
    intro j m n _hm hn
    exact trackBGridErrorCanonicalSupport_squarefree hn
  support_card_le := by
    intro j m _hm
    exact trackBGridErrorCanonicalSupport_card_le (endpoint j m)
  coeff_abs_le := h.coeff_abs_le



noncomputable def TrackBGridErrorCanonicalMomentInput.toSquarefreeMomentInput
    {endpoint : ℕ → ℕ → ℕ} {mesh : ℕ → ℕ}
    (h : TrackBGridErrorCanonicalMomentInput endpoint mesh) :
    TrackBGridErrorSquarefreeMomentInput endpoint mesh (fun _ _ => 1) :=
  h.toPointwiseMomentInput.toSquarefreeMomentInput



structure TrackBGridErrorCanonicalRepresentationInput
    (endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ) where
  repr :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      ∀ omega,
        trackBError omega (endpoint j m) =
          squarefreeWeightedSum
            (trackBGridErrorCanonicalSupport (endpoint j m))
            (trackBGridErrorCanonicalWeight (endpoint j m)) omega



structure TrackBCompleteCanonicalExpansionInput
    (endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ) where
  norm_repr :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      ∀ omega,
        normSum omega (endpoint j m) =
          squarefreeWeightedSum
            (trackBGridErrorCanonicalSupport (endpoint j m))
            (trackBCompleteCanonicalWeight (endpoint j m)) omega



structure TrackBCompleteCanonicalUnnormalizedExpansionInput
    (endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ) where
  sum_repr :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      ∀ omega,
        S omega (endpoint j m + 1) =
          squarefreeWeightedSum
            (trackBGridErrorCanonicalSupport (endpoint j m))
            (trackBCompleteCanonicalUnnormalizedWeight (endpoint j m + 1))
            omega



noncomputable def
    TrackBCompleteCanonicalUnnormalizedExpansionInput.toExpansionInput
    {endpoint : ℕ → ℕ → ℕ} {mesh : ℕ → ℕ}
    (h : TrackBCompleteCanonicalUnnormalizedExpansionInput endpoint mesh) :
    TrackBCompleteCanonicalExpansionInput endpoint mesh where
  norm_repr := by
    intro j m hm omega
    exact
      normSum_eq_canonicalWeightedSum_of_S_eq_unnormalized omega
        (endpoint j m) (h.sum_repr j m hm omega)



structure TrackBCompleteCanonicalUnnormalizedExpansionAll where
  sum_repr_all :
    ∀ omega N,
      S omega N =
        squarefreeWeightedSum ((Finset.Icc 1 N).filter Squarefree)
          (trackBCompleteCanonicalUnnormalizedWeight N) omega



noncomputable def trackBCompleteCanonicalUnnormalizedExpansionAll_of_squareSmoothing :
    TrackBCompleteCanonicalUnnormalizedExpansionAll where
  sum_repr_all := S_eq_canonicalUnnormalized_of_squareSmoothing



noncomputable def TrackBCompleteCanonicalUnnormalizedExpansionAll.toGridInput
    (h : TrackBCompleteCanonicalUnnormalizedExpansionAll)
    (endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ) :
    TrackBCompleteCanonicalUnnormalizedExpansionInput endpoint mesh where
  sum_repr := by
    intro j m _hm omega
    simpa [trackBGridErrorCanonicalSupport] using
      h.sum_repr_all omega (endpoint j m + 1)



noncomputable def trackBCompleteCanonicalExpansionInput_of_squareSmoothing
    (endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ) :
    TrackBCompleteCanonicalExpansionInput endpoint mesh :=
  (trackBCompleteCanonicalUnnormalizedExpansionAll_of_squareSmoothing
    |>.toGridInput endpoint mesh).toExpansionInput



noncomputable def TrackBCompleteCanonicalExpansionInput.toErrorRepresentationInput
    {endpoint : ℕ → ℕ → ℕ} {mesh : ℕ → ℕ}
    (h : TrackBCompleteCanonicalExpansionInput endpoint mesh) :
    TrackBGridErrorCanonicalRepresentationInput endpoint mesh where
  repr := by
    intro j m hm omega
    exact
      trackBError_eq_canonicalWeightedSum_of_normSum_eq omega
        (endpoint j m) (h.norm_repr j m hm omega)



noncomputable def TrackBGridErrorCanonicalRepresentationInput.toCanonicalMomentInput
    {endpoint : ℕ → ℕ → ℕ} {mesh : ℕ → ℕ}
    (h : TrackBGridErrorCanonicalRepresentationInput endpoint mesh) :
    TrackBGridErrorCanonicalMomentInput endpoint mesh where
  repr := h.repr
  coeff_abs_le := by
    intro j m d _hm hd
    exact
      trackBGridErrorCanonicalWeight_abs_le
        (trackBGridErrorCanonicalSupport_pos hd)



noncomputable def TrackBGridErrorCanonicalRepresentationInput.toSquarefreeMomentInput
    {endpoint : ℕ → ℕ → ℕ} {mesh : ℕ → ℕ}
    (h : TrackBGridErrorCanonicalRepresentationInput endpoint mesh) :
    TrackBGridErrorSquarefreeMomentInput endpoint mesh (fun _ _ => 1) :=
  h.toCanonicalMomentInput.toSquarefreeMomentInput



noncomputable def trackBGridErrorCanonicalRepresentationInput_of_squareSmoothing
    (endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ) :
    TrackBGridErrorCanonicalRepresentationInput endpoint mesh :=
  (trackBCompleteCanonicalExpansionInput_of_squareSmoothing endpoint mesh)
    |>.toErrorRepresentationInput



noncomputable def trackBGridErrorSquarefreeMomentInput_of_squareSmoothing
    (endpoint : ℕ → ℕ → ℕ) (mesh : ℕ → ℕ) :
    TrackBGridErrorSquarefreeMomentInput endpoint mesh (fun _ _ => 1) :=
  (trackBGridErrorCanonicalRepresentationInput_of_squareSmoothing endpoint mesh)
    |>.toSquarefreeMomentInput












structure TrackBRoughReciprocalMassInput (mesh : ℕ → ℕ) where
  mass : ℕ → ℕ → ℝ
  lower : ℕ → ℕ → ℝ
  upper : ℕ → ℕ → ℝ
  lower_le_mass :
    ∀ j r, r ∈ Finset.Icc 1 (mesh j) → lower j r ≤ mass j r
  mass_le_upper :
    ∀ j r, r ∈ Finset.Icc 1 (mesh j) → mass j r ≤ upper j r


noncomputable def trackBRoughReciprocalMassOn (S : Finset ℕ) : ℝ :=
  ∑ b ∈ S, ((b : ℝ)⁻¹)



@[simp] theorem trackBRoughReciprocalMassOn_empty :
    trackBRoughReciprocalMassOn ∅ = 0 := by
  simp [trackBRoughReciprocalMassOn]




theorem trackBRoughReciprocalMassOn_le_card_mul_inv
    {S : Finset ℕ} {L : ℕ} (hLpos : 0 < L)
    (hL : ∀ b, b ∈ S → L ≤ b) :
    trackBRoughReciprocalMassOn S ≤ (S.card : ℝ) * ((L : ℝ)⁻¹) := by
  unfold trackBRoughReciprocalMassOn
  calc
    ∑ b ∈ S, ((b : ℝ)⁻¹)
        ≤ ∑ b ∈ S, ((L : ℝ)⁻¹) := by
          refine Finset.sum_le_sum ?_
          intro b hb
          have hLr : 0 < (L : ℝ) := by exact_mod_cast hLpos
          have hle : (L : ℝ) ≤ (b : ℝ) := by exact_mod_cast hL b hb
          exact inv_anti₀ hLr hle
    _ = (S.card : ℝ) * ((L : ℝ)⁻¹) := by
          simp [mul_comm]



theorem card_mul_inv_le_trackBRoughReciprocalMassOn
    {S : Finset ℕ} {U : ℕ} (hpos : ∀ b, b ∈ S → 0 < b)
    (hU : ∀ b, b ∈ S → b ≤ U) :
    (S.card : ℝ) * ((U : ℝ)⁻¹) ≤
      trackBRoughReciprocalMassOn S := by
  unfold trackBRoughReciprocalMassOn
  calc
    (S.card : ℝ) * ((U : ℝ)⁻¹)
        = ∑ b ∈ S, ((U : ℝ)⁻¹) := by
          simp [mul_comm]
    _ ≤ ∑ b ∈ S, ((b : ℝ)⁻¹) := by
          refine Finset.sum_le_sum ?_
          intro b hb
          have hbpos : 0 < (b : ℝ) := by exact_mod_cast hpos b hb
          have hle : (b : ℝ) ≤ (U : ℝ) := by exact_mod_cast hU b hb
          exact inv_anti₀ hbpos hle


def IsYRough (y n : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ n → y < p







noncomputable def trackBRoughIntervalSet
    (lo hi y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc (lo + 1) hi).filter fun b =>
    Squarefree b ∧ IsYRough y b

theorem mem_trackBRoughIntervalSet
    {lo hi y b : ℕ} :
    b ∈ trackBRoughIntervalSet lo hi y ↔
      lo < b ∧ b ≤ hi ∧ Squarefree b ∧ IsYRough y b := by
  classical
  unfold trackBRoughIntervalSet
  rw [Finset.mem_filter]
  constructor
  · intro h
    rcases h with ⟨hbIcc, hsf, hrough⟩
    rcases Finset.mem_Icc.mp hbIcc with ⟨hlo, hhi⟩
    exact ⟨Nat.lt_of_succ_le hlo, hhi, hsf, hrough⟩
  · rintro ⟨hlo, hhi, hsf, hrough⟩
    exact ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hlo, hhi⟩, hsf, hrough⟩



theorem trackBRoughIntervalSet_bounds
    {lo hi y b : ℕ} (hb : b ∈ trackBRoughIntervalSet lo hi y) :
    lo < b ∧ b ≤ hi := by
  rw [mem_trackBRoughIntervalSet] at hb
  exact ⟨hb.1, hb.2.1⟩



theorem trackBRoughIntervalMass_le_card_mul_inv_succ_lo
    (lo hi y : ℕ) :
    trackBRoughReciprocalMassOn (trackBRoughIntervalSet lo hi y) ≤
      ((trackBRoughIntervalSet lo hi y).card : ℝ) *
        (((lo + 1 : ℕ) : ℝ)⁻¹) := by
  exact
    trackBRoughReciprocalMassOn_le_card_mul_inv
      (Nat.succ_pos lo)
      (fun b hb => Nat.succ_le_of_lt
        (trackBRoughIntervalSet_bounds hb).1)

theorem card_mul_inv_hi_le_trackBRoughIntervalMass
    (lo hi y : ℕ) :
    ((trackBRoughIntervalSet lo hi y).card : ℝ) * (((hi : ℕ) : ℝ)⁻¹) ≤
      trackBRoughReciprocalMassOn (trackBRoughIntervalSet lo hi y) := by
  exact
    card_mul_inv_le_trackBRoughReciprocalMassOn
      (fun b hb => lt_of_le_of_lt (Nat.zero_le lo)
        (trackBRoughIntervalSet_bounds hb).1)
      (fun b hb => (trackBRoughIntervalSet_bounds hb).2)


structure TrackBRoughReciprocalMassSetCertificate (mesh : ℕ → ℕ) where
  bSet : ℕ → ℕ → Finset ℕ
  lower : ℕ → ℕ → ℝ
  upper : ℕ → ℕ → ℝ
  lower_le_mass :
    ∀ j r, r ∈ Finset.Icc 1 (mesh j) →
      lower j r ≤ trackBRoughReciprocalMassOn (bSet j r)
  mass_le_upper :
    ∀ j r, r ∈ Finset.Icc 1 (mesh j) →
      trackBRoughReciprocalMassOn (bSet j r) ≤ upper j r



noncomputable def TrackBRoughReciprocalMassSetCertificate.toInput
    {mesh : ℕ → ℕ}
    (h : TrackBRoughReciprocalMassSetCertificate mesh) :
    TrackBRoughReciprocalMassInput mesh where
  mass := fun j r => trackBRoughReciprocalMassOn (h.bSet j r)
  lower := h.lower
  upper := h.upper
  lower_le_mass := h.lower_le_mass
  mass_le_upper := h.mass_le_upper




structure TrackBRoughIntervalMassCertificate (mesh : ℕ → ℕ) where
  lo : ℕ → ℕ → ℕ
  hi : ℕ → ℕ → ℕ
  y : ℕ → ℕ
  lower : ℕ → ℕ → ℝ
  upper : ℕ → ℕ → ℝ
  lower_le_mass :
    ∀ j r, r ∈ Finset.Icc 1 (mesh j) →
      lower j r ≤
        trackBRoughReciprocalMassOn
          (trackBRoughIntervalSet (lo j r) (hi j r) (y j))
  mass_le_upper :
    ∀ j r, r ∈ Finset.Icc 1 (mesh j) →
      trackBRoughReciprocalMassOn
          (trackBRoughIntervalSet (lo j r) (hi j r) (y j)) ≤
        upper j r



noncomputable def TrackBRoughIntervalMassCertificate.toSetCertificate
    {mesh : ℕ → ℕ}
    (h : TrackBRoughIntervalMassCertificate mesh) :
    TrackBRoughReciprocalMassSetCertificate mesh where
  bSet := fun j r => trackBRoughIntervalSet (h.lo j r) (h.hi j r) (h.y j)
  lower := h.lower
  upper := h.upper
  lower_le_mass := h.lower_le_mass
  mass_le_upper := h.mass_le_upper



noncomputable def TrackBRoughIntervalMassCertificate.toInput
    {mesh : ℕ → ℕ}
    (h : TrackBRoughIntervalMassCertificate mesh) :
    TrackBRoughReciprocalMassInput mesh :=
  h.toSetCertificate.toInput






structure TrackBRoughIntervalCardinalityCertificate (mesh : ℕ → ℕ) where
  lo : ℕ → ℕ → ℕ
  hi : ℕ → ℕ → ℕ
  y : ℕ → ℕ
  lowerCard : ℕ → ℕ → ℝ
  upperCard : ℕ → ℕ → ℝ
  lower_le_card :
    ∀ j r, r ∈ Finset.Icc 1 (mesh j) →
      lowerCard j r ≤
        ((trackBRoughIntervalSet (lo j r) (hi j r) (y j)).card : ℝ)
  card_le_upper :
    ∀ j r, r ∈ Finset.Icc 1 (mesh j) →
      ((trackBRoughIntervalSet (lo j r) (hi j r) (y j)).card : ℝ) ≤
        upperCard j r




noncomputable def TrackBRoughIntervalCardinalityCertificate.toMassCertificate
    {mesh : ℕ → ℕ}
    (h : TrackBRoughIntervalCardinalityCertificate mesh) :
    TrackBRoughIntervalMassCertificate mesh where
  lo := h.lo
  hi := h.hi
  y := h.y
  lower := fun j r => h.lowerCard j r * (((h.hi j r : ℕ) : ℝ)⁻¹)
  upper := fun j r => h.upperCard j r * ((((h.lo j r + 1 : ℕ) : ℝ))⁻¹)
  lower_le_mass := by
    intro j r hr
    calc
      h.lowerCard j r * (((h.hi j r : ℕ) : ℝ)⁻¹)
          ≤
        ((trackBRoughIntervalSet (h.lo j r) (h.hi j r) (h.y j)).card : ℝ) *
          (((h.hi j r : ℕ) : ℝ)⁻¹) := by
          exact mul_le_mul_of_nonneg_right (h.lower_le_card j r hr)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ ≤
        trackBRoughReciprocalMassOn
          (trackBRoughIntervalSet (h.lo j r) (h.hi j r) (h.y j)) := by
          exact card_mul_inv_hi_le_trackBRoughIntervalMass
            (h.lo j r) (h.hi j r) (h.y j)
  mass_le_upper := by
    intro j r hr
    calc
      trackBRoughReciprocalMassOn
          (trackBRoughIntervalSet (h.lo j r) (h.hi j r) (h.y j))
          ≤
        ((trackBRoughIntervalSet (h.lo j r) (h.hi j r) (h.y j)).card : ℝ) *
          ((((h.lo j r + 1 : ℕ) : ℝ))⁻¹) := by
          exact trackBRoughIntervalMass_le_card_mul_inv_succ_lo
            (h.lo j r) (h.hi j r) (h.y j)
      _ ≤ h.upperCard j r * ((((h.lo j r + 1 : ℕ) : ℝ))⁻¹) := by
          exact mul_le_mul_of_nonneg_right (h.card_le_upper j r hr)
            (inv_nonneg.mpr (Nat.cast_nonneg _))




noncomputable def TrackBRoughIntervalCardinalityCertificate.toInput
    {mesh : ℕ → ℕ}
    (h : TrackBRoughIntervalCardinalityCertificate mesh) :
    TrackBRoughReciprocalMassInput mesh :=
  h.toMassCertificate.toInput



def trackBFiniteBadEventsOf
    (mesh : ℕ → ℕ)
    (productBad mooBad gaussianBad : ℕ → Set Omega)
    (boundaryThreshold flatThreshold degreeThreshold : ℕ → ℝ)
    (boundaryEnergy : Fin 2 → ℕ → ℕ → Omega → ℝ)
    (flatTail degreeTail : ℕ → ℕ → Omega → ℝ) :
    TrackBFiniteBadEvents
  | ⟨0, _⟩, j => productBad j
  | ⟨1, _⟩, j =>
      trackBTwoSidedMeshAbove mesh boundaryThreshold boundaryEnergy j
  | ⟨2, _⟩, j =>
      trackBMeshPartialSumDeviation mesh flatThreshold flatTail j
  | ⟨3, _⟩, j =>
      trackBMeshPartialSumDeviation mesh degreeThreshold degreeTail j
  | ⟨4, _⟩, j => mooBad j
  | ⟨5, _⟩, j => gaussianBad j
















structure TrackBFiniteCoreComponentCertificate extends
    TrackBFiniteCoreToCompleteCertificate where
  productBad : ℕ → Set Omega
  mooBad : ℕ → Set Omega
  gaussianBad : ℕ → Set Omega
  boundaryThreshold : ℕ → ℝ
  flatThreshold : ℕ → ℝ
  degreeThreshold : ℕ → ℝ
  boundaryEnergy : Fin 2 → ℕ → ℕ → Omega → ℝ
  boundaryUpper : Fin 2 → ℕ → ℕ → ℝ
  flatTail : ℕ → ℕ → Omega → ℝ
  flatPartialSecond : ℕ → ℕ → ℝ
  degreeTail : ℕ → ℕ → Omega → ℝ
  degreePartialSecond : ℕ → ℕ → ℝ
  product_prob : ∀ j, mu (productBad j) ≤ errProduct j
  moo_prob : ∀ j, mu (mooBad j) ≤ errMOO j
  gaussian_prob : ∀ j, mu (gaussianBad j) ≤ errGaussian j
  boundary_threshold_pos : ∀ j, 0 < boundaryThreshold j
  boundary_integrable :
    ∀ side j r, r ∈ Finset.Icc 1 (mesh j) →
      Integrable (fun omega => boundaryEnergy side j r omega) mu
  boundary_nonneg :
    ∀ side j r, r ∈ Finset.Icc 1 (mesh j) →
      0 ≤ᵐ[mu] fun omega => boundaryEnergy side j r omega
  boundary_mean :
    ∀ side j r, r ∈ Finset.Icc 1 (mesh j) →
      (∫ omega, boundaryEnergy side j r omega ∂mu) ≤
        boundaryUpper side j r
  boundary_budget_le :
    ∀ j,
      trackBTwoSidedMeshFirstMomentBudget mesh boundaryThreshold
        boundaryUpper j ≤ errBoundary j
  flat_threshold_pos : ∀ j, 0 < flatThreshold j
  flat_integrable :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      Integrable
        (fun omega => (trackBMeshPartialSum flatTail j m omega) ^ 2) mu
  flat_second :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      (∫ omega, (trackBMeshPartialSum flatTail j m omega) ^ 2 ∂mu) ≤
        flatPartialSecond j m
  flat_budget_le :
    ∀ j,
      trackBMeshPartialSumSecondMomentBudget mesh flatThreshold
        flatPartialSecond j ≤ errFlat j
  degree_threshold_pos : ∀ j, 0 < degreeThreshold j
  degree_integrable :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      Integrable
        (fun omega => (trackBMeshPartialSum degreeTail j m omega) ^ 2) mu
  degree_second :
    ∀ j m, m ∈ Finset.Icc 1 (mesh j) →
      (∫ omega, (trackBMeshPartialSum degreeTail j m omega) ^ 2 ∂mu) ≤
        degreePartialSecond j m
  degree_budget_le :
    ∀ j,
      trackBMeshPartialSumSecondMomentBudget mesh degreeThreshold
        degreePartialSecond j ≤ errDegree j
  squarefree_failure_subset_bad :
    ∀ j,
      trackBSquarefreeBlockFailure 0 endpoint mesh B j ⊆
        trackBFiniteCoreBadUnion
          (trackBFiniteBadEventsOf mesh productBad mooBad gaussianBad
            boundaryThreshold flatThreshold degreeThreshold boundaryEnergy
            flatTail degreeTail) j



theorem TrackBFiniteCoreComponentCertificate.bad_prob
    (h : TrackBFiniteCoreComponentCertificate) :
    ∀ i j,
      mu
          (trackBFiniteBadEventsOf h.mesh h.productBad h.mooBad h.gaussianBad
            h.boundaryThreshold h.flatThreshold h.degreeThreshold
            h.boundaryEnergy h.flatTail h.degreeTail i j) ≤
        trackBFiniteErrorBudgetOf h.errProduct h.errBoundary h.errFlat
          h.errDegree h.errMOO h.errGaussian i j := by
  intro i j
  fin_cases i
  · simpa [trackBFiniteBadEventsOf, trackBFiniteErrorBudgetOf] using
      h.product_prob j
  · simpa [trackBFiniteBadEventsOf, trackBFiniteErrorBudgetOf] using
      (measure_trackBTwoSidedMeshAbove_le_firstMomentBudget h.mesh
        h.boundaryThreshold h.boundaryEnergy h.boundaryUpper
        h.boundary_threshold_pos h.boundary_integrable h.boundary_nonneg
        h.boundary_mean j).trans (h.boundary_budget_le j)
  · simpa [trackBFiniteBadEventsOf, trackBFiniteErrorBudgetOf] using
      (measure_trackBMeshPartialSumDeviation_le_secondMomentBudget h.mesh
        h.flatThreshold h.flatTail h.flatPartialSecond
        h.flat_threshold_pos h.flat_integrable h.flat_second j).trans
        (h.flat_budget_le j)
  · simpa [trackBFiniteBadEventsOf, trackBFiniteErrorBudgetOf] using
      (measure_trackBMeshPartialSumDeviation_le_secondMomentBudget h.mesh
        h.degreeThreshold h.degreeTail h.degreePartialSecond
        h.degree_threshold_pos h.degree_integrable h.degree_second j).trans
        (h.degree_budget_le j)
  · simpa [trackBFiniteBadEventsOf, trackBFiniteErrorBudgetOf] using
      h.moo_prob j
  · simpa [trackBFiniteBadEventsOf, trackBFiniteErrorBudgetOf] using
      h.gaussian_prob j



noncomputable def trackBFiniteCoreEventCertificate_of_componentCertificate
    (h : TrackBFiniteCoreComponentCertificate) :
    TrackBFiniteCoreEventCertificate where
  params := h.params
  endpoint := h.endpoint
  mesh := h.mesh
  level := h.level
  B := h.B
  A := h.A
  errorSecond := h.errorSecond
  errProduct := h.errProduct
  errBoundary := h.errBoundary
  errFlat := h.errFlat
  errDegree := h.errDegree
  errMOO := h.errMOO
  errGaussian := h.errGaussian
  B_pos := h.B_pos
  A_pos := h.A_pos
  A_le_quarter_B := h.A_le_quarter_B
  level_le_half_B := h.level_le_half_B
  endpoint_tendsto_atTop := h.endpoint_tendsto_atTop
  level_tendsto_atTop := h.level_tendsto_atTop
  B_tendsto_atTop := h.B_tendsto_atTop
  error_second_integrable := h.error_second_integrable
  error_second_upper := h.error_second_upper
  fail_summable := h.fail_summable
  prob_squarefree_block_fail := h.prob_squarefree_block_fail
  bad :=
    trackBFiniteBadEventsOf h.mesh h.productBad h.mooBad h.gaussianBad
      h.boundaryThreshold h.flatThreshold h.degreeThreshold h.boundaryEnergy
      h.flatTail h.degreeTail
  squarefree_failure_subset_bad := h.squarefree_failure_subset_bad
  bad_prob := h.bad_prob






















structure TrackBFiniteAnalyticCertificate extends
    TrackBFiniteCoreToCompleteCertificate where
  product : TrackBDirectProbabilityInput errProduct
  roughMass : TrackBRoughReciprocalMassInput mesh
  boundary : TrackBBoundaryMomentInput mesh errBoundary
  flat : TrackBPartialSecondMomentInput mesh errFlat
  degreeTailInput : TrackBPartialSecondMomentInput mesh errDegree
  moo : TrackBDirectProbabilityInput errMOO
  gaussian : TrackBDirectProbabilityInput errGaussian
  squarefree_failure_subset_bad :
    ∀ j,
      trackBSquarefreeBlockFailure 0 endpoint mesh B j ⊆
        trackBFiniteCoreBadUnion
          (trackBFiniteBadEventsOf mesh product.bad moo.bad gaussian.bad
            boundary.threshold flat.threshold degreeTailInput.threshold
            boundary.energy flat.tail degreeTailInput.tail) j



noncomputable def trackBFiniteCoreComponentCertificate_of_analyticCertificate
    (h : TrackBFiniteAnalyticCertificate) :
    TrackBFiniteCoreComponentCertificate where
  toTrackBFiniteCoreToCompleteCertificate :=
    h.toTrackBFiniteCoreToCompleteCertificate
  productBad := h.product.bad
  mooBad := h.moo.bad
  gaussianBad := h.gaussian.bad
  boundaryThreshold := h.boundary.threshold
  flatThreshold := h.flat.threshold
  degreeThreshold := h.degreeTailInput.threshold
  boundaryEnergy := h.boundary.energy
  boundaryUpper := h.boundary.upper
  flatTail := h.flat.tail
  flatPartialSecond := h.flat.partialSecond
  degreeTail := h.degreeTailInput.tail
  degreePartialSecond := h.degreeTailInput.partialSecond
  product_prob := h.product.prob
  moo_prob := h.moo.prob
  gaussian_prob := h.gaussian.prob
  boundary_threshold_pos := h.boundary.threshold_pos
  boundary_integrable := h.boundary.integrable
  boundary_nonneg := h.boundary.nonneg
  boundary_mean := h.boundary.mean
  boundary_budget_le := h.boundary.budget_le
  flat_threshold_pos := h.flat.threshold_pos
  flat_integrable := h.flat.integrable
  flat_second := h.flat.second
  flat_budget_le := h.flat.budget_le
  degree_threshold_pos := h.degreeTailInput.threshold_pos
  degree_integrable := h.degreeTailInput.integrable
  degree_second := h.degreeTailInput.second
  degree_budget_le := h.degreeTailInput.budget_le
  squarefree_failure_subset_bad := h.squarefree_failure_subset_bad












structure TrackBFiniteAnalyticPiecesCertificate extends
    TrackBFiniteCoreToCompleteCertificate where
  productPiece : TrackBSmallPrimeProductCertificate errProduct
  roughMassPiece : TrackBRoughReciprocalMassSetCertificate mesh
  boundary : TrackBBoundaryMomentInput mesh errBoundary
  flatPiece : TrackBSquarefreeTailSecondMomentCertificate mesh errFlat
  degreePiece : TrackBSquarefreeTailSecondMomentCertificate mesh errDegree
  moo : TrackBDirectProbabilityInput errMOO
  gaussian : TrackBDirectProbabilityInput errGaussian
  squarefree_failure_subset_bad :
    ∀ j,
      trackBSquarefreeBlockFailure 0 endpoint mesh B j ⊆
        trackBFiniteCoreBadUnion
          (trackBFiniteBadEventsOf mesh
            (trackBSmallPrimeProductBad productPiece.fullProduct
              productPiece.truncatedProduct productPiece.lower
              productPiece.upper productPiece.truncTolerance)
            moo.bad gaussian.bad boundary.threshold flatPiece.threshold
            degreePiece.threshold boundary.energy flatPiece.tail
            degreePiece.tail) j


noncomputable def trackBFiniteAnalyticCertificate_of_piecesCertificate
    (h : TrackBFiniteAnalyticPiecesCertificate) :
    TrackBFiniteAnalyticCertificate where
  toTrackBFiniteCoreToCompleteCertificate :=
    h.toTrackBFiniteCoreToCompleteCertificate
  product := h.productPiece.toDirectProbabilityInput
  roughMass := h.roughMassPiece.toInput
  boundary := h.boundary
  flat := h.flatPiece.toPartialSecondMomentInput
  degreeTailInput := h.degreePiece.toPartialSecondMomentInput
  moo := h.moo
  gaussian := h.gaussian
  squarefree_failure_subset_bad := h.squarefree_failure_subset_bad




















structure TrackBFiniteConcretePiecesCertificate
    (etaTerm meshTerm varianceTerm : ℕ → ℝ≥0∞) extends
    TrackBFiniteCoreToCompleteCertificate where
  gaussian_budget_le :
    ∀ j,
      trackBGaussianCrossingBudget etaTerm meshTerm varianceTerm j ≤
        errGaussian j
  productPiece : TrackBSmallPrimeProductCertificate errProduct
  roughInterval : TrackBRoughIntervalMassCertificate mesh
  boundary : TrackBBoundaryMomentInput mesh errBoundary
  flatPiece : TrackBSquarefreeTailSecondMomentCertificate mesh errFlat
  degreePiece : TrackBSquarefreeTailSecondMomentCertificate mesh errDegree
  prefixMartingale : TrackBPrefixMartingaleReplacementCertificate errMOO
  gaussianCrossing :
    TrackBGaussianCrossingCertificate etaTerm meshTerm varianceTerm
  squarefree_failure_subset_bad :
    ∀ j,
      trackBSquarefreeBlockFailure 0 endpoint mesh B j ⊆
        trackBFiniteCoreBadUnion
          (trackBFiniteBadEventsOf mesh
            (trackBSmallPrimeProductBad productPiece.fullProduct
              productPiece.truncatedProduct productPiece.lower
              productPiece.upper productPiece.truncTolerance)
            prefixMartingale.bad gaussianCrossing.bad boundary.threshold
            flatPiece.threshold degreePiece.threshold boundary.energy
            flatPiece.tail degreePiece.tail) j



noncomputable def trackBFiniteAnalyticPiecesCertificate_of_concretePieces
    {etaTerm meshTerm varianceTerm : ℕ → ℝ≥0∞}
    (h : TrackBFiniteConcretePiecesCertificate etaTerm meshTerm varianceTerm) :
    TrackBFiniteAnalyticPiecesCertificate where
  toTrackBFiniteCoreToCompleteCertificate :=
    h.toTrackBFiniteCoreToCompleteCertificate
  productPiece := h.productPiece
  roughMassPiece := h.roughInterval.toSetCertificate
  boundary := h.boundary
  flatPiece := h.flatPiece
  degreePiece := h.degreePiece
  moo := h.prefixMartingale.toDirectProbabilityInput
  gaussian :=
    h.gaussianCrossing.toDirectProbabilityInputLe h.gaussian_budget_le
  squarefree_failure_subset_bad := h.squarefree_failure_subset_bad






structure TrackBFiniteConcreteCardinalityPiecesCertificate
    (etaTerm meshTerm varianceTerm : ℕ → ℝ≥0∞) extends
    TrackBFiniteCoreToCompleteCertificate where
  gaussian_budget_le :
    ∀ j,
      trackBGaussianCrossingBudget etaTerm meshTerm varianceTerm j ≤
        errGaussian j
  productPiece : TrackBSmallPrimeProductCertificate errProduct
  roughCardinality : TrackBRoughIntervalCardinalityCertificate mesh
  boundary : TrackBBoundaryMomentInput mesh errBoundary
  flatPiece : TrackBSquarefreeTailSecondMomentCertificate mesh errFlat
  degreePiece : TrackBSquarefreeTailSecondMomentCertificate mesh errDegree
  prefixMartingale : TrackBPrefixMartingaleReplacementCertificate errMOO
  gaussianCrossing :
    TrackBGaussianCrossingCertificate etaTerm meshTerm varianceTerm
  squarefree_failure_subset_bad :
    ∀ j,
      trackBSquarefreeBlockFailure 0 endpoint mesh B j ⊆
        trackBFiniteCoreBadUnion
          (trackBFiniteBadEventsOf mesh
            (trackBSmallPrimeProductBad productPiece.fullProduct
              productPiece.truncatedProduct productPiece.lower
              productPiece.upper productPiece.truncTolerance)
            prefixMartingale.bad gaussianCrossing.bad boundary.threshold
            flatPiece.threshold degreePiece.threshold boundary.energy
            flatPiece.tail degreePiece.tail) j



noncomputable def trackBFiniteConcretePiecesCertificate_of_cardinalityPieces
    {etaTerm meshTerm varianceTerm : ℕ → ℝ≥0∞}
    (h :
      TrackBFiniteConcreteCardinalityPiecesCertificate
        etaTerm meshTerm varianceTerm) :
    TrackBFiniteConcretePiecesCertificate etaTerm meshTerm varianceTerm where
  toTrackBFiniteCoreToCompleteCertificate :=
    h.toTrackBFiniteCoreToCompleteCertificate
  gaussian_budget_le := h.gaussian_budget_le
  productPiece := h.productPiece
  roughInterval := h.roughCardinality.toMassCertificate
  boundary := h.boundary
  flatPiece := h.flatPiece
  degreePiece := h.degreePiece
  prefixMartingale := h.prefixMartingale
  gaussianCrossing := h.gaussianCrossing
  squarefree_failure_subset_bad := h.squarefree_failure_subset_bad


end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianReplacement.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos.Problem1144



theorem candidate_cubic_taylor_bound
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {C : ℝ}
    (hC : ∀ x, |iteratedDeriv 3 f x| ≤ C) (x : ℝ) :
    |f x - (f 0 + deriv f 0 * x + (iteratedDeriv 2 f 0 / 2) * x ^ 2)| ≤
      C * |x| ^ 3 / 6 := by
  by_cases hx : x = 0
  · simp [hx]
  have hx' : (0 : ℝ) ≠ x := Ne.symm hx
  have huniq : UniqueDiffOn ℝ (uIcc (0 : ℝ) x) :=
    uniqueDiffOn_Icc (by simpa only [min_lt_max] using hx')
  obtain ⟨z, _, hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 2) hx' hf.contDiffOn
  have hpoly : taylorWithinEval f 2 (uIcc (0 : ℝ) x) 0 x =
      f 0 + deriv f 0 * x + (iteratedDeriv 2 f 0 / 2) * x ^ 2 := by
    rw [taylorWithinEval_succ f 1, taylorWithinEval_succ f 0, taylor_within_zero_eval]
    norm_num only [Nat.reduceAdd]
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq
        (hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).contDiffAt (left_mem_uIcc),
      iteratedDerivWithin_eq_iteratedDeriv huniq
        (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).contDiffAt (left_mem_uIcc)]
    simp only [iteratedDeriv_one, smul_eq_mul]
    norm_num
    ring
  rw [hpoly] at hz
  rw [hz, abs_div, abs_mul, abs_pow]
  norm_num
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hC z) (pow_nonneg (abs_nonneg x) 3)) (by norm_num)



theorem candidate_integrable_gaussian_abs_cube :
    Integrable (fun x : ℝ => |x| ^ 3) (gaussianReal 0 1) := by
  have h : MemLp (id : ℝ → ℝ) (3 : ENNReal) (gaussianReal 0 1) :=
    memLp_id_gaussianReal (3 : NNReal)
  simpa only [Real.norm_eq_abs, id_eq] using h.integrable_norm_pow (by norm_num : 3 ≠ 0)




theorem candidate_rademacher_gaussian_smooth_replacement
    {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {C D : ℝ}
    (hC : ∀ x, |iteratedDeriv 3 f x| ≤ C) (hD : ∀ x, |f x| ≤ D) :
    |(f 1 + f (-1)) / 2 - ∫ x, f x ∂gaussianReal 0 1| ≤
      (C / 6) * (1 + ∫ x : ℝ, |x| ^ 3 ∂gaussianReal 0 1) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let P : ℝ → ℝ := fun x => f 0 + deriv f 0 * x + (iteratedDeriv 2 f 0 / 2) * x ^ 2
  have hfi : Integrable f γ := Integrable.of_bound hf.continuous.measurable.aestronglyMeasurable
    D (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hD x)
  have hxi : Integrable (fun x : ℝ => x) γ := by
    have h : MemLp (id : ℝ → ℝ) 1 γ := memLp_id_gaussianReal (1 : NNReal)
    exact h.integrable (by norm_num)
  have hx2i : Integrable (fun x : ℝ => x ^ 2) γ := by
    exact (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp
      (memLp_id_gaussianReal (2 : NNReal))
  have hPi : Integrable P γ :=
    ((integrable_const _).add (hxi.const_mul _)).add (hx2i.const_mul _)
  have hxmean : (∫ x : ℝ, x ∂γ) = 0 := integral_id_gaussianReal
  have hxsecond : (∫ x : ℝ, x ^ 2 ∂γ) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (X := fun x : ℝ => x) measurable_id.aemeasurable,
      integral_id_gaussianReal] at h
    simpa only [sub_zero, NNReal.coe_one] using h
  have hPmean : (∫ x, P x ∂γ) = f 0 + iteratedDeriv 2 f 0 / 2 := by
    dsimp only [P]
    rw [integral_add (f := fun x => f 0 + deriv f 0 * x)
        (g := fun x => (iteratedDeriv 2 f 0 / 2) * x ^ 2)
        ((integrable_const _).add (hxi.const_mul _)) (hx2i.const_mul _),
      integral_add (f := fun _ => f 0) (g := fun x => deriv f 0 * x)
        (integrable_const _) (hxi.const_mul _), integral_const,
      integral_const_mul, integral_const_mul, hxmean, hxsecond]
    simp
  have hR : |(f 1 + f (-1)) / 2 - (∫ x, P x ∂γ)| ≤ C / 6 := by
    have hp : (P 1 + P (-1)) / 2 = ∫ x, P x ∂γ := by rw [hPmean]; dsimp [P]; ring
    have h1 := candidate_cubic_taylor_bound hf hC 1
    have hn := candidate_cubic_taylor_bound hf hC (-1)
    change |f 1 - P 1| ≤ C * |(1 : ℝ)| ^ 3 / 6 at h1
    change |f (-1) - P (-1)| ≤ C * |(-1 : ℝ)| ^ 3 / 6 at hn
    norm_num at h1 hn
    rw [← hp]
    calc
      _ = |(f 1 - P 1) + (f (-1) - P (-1))| / 2 := by
        have he : (f 1 + f (-1)) / 2 - (P 1 + P (-1)) / 2 =
            ((f 1 - P 1) + (f (-1) - P (-1))) / 2 := by ring
        rw [he, abs_div]
        norm_num
      _ ≤ (|f 1 - P 1| + |f (-1) - P (-1)|) / 2 :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      _ ≤ C / 6 := by linarith
  have hG : |(∫ x, f x ∂γ) - ∫ x, P x ∂γ| ≤
      (C / 6) * ∫ x : ℝ, |x| ^ 3 ∂γ := by
    rw [← integral_sub hfi hPi]
    calc
      _ ≤ ∫ x, |f x - P x| ∂γ := abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, (C / 6) * |x| ^ 3 ∂γ := by
        apply integral_mono (hfi.sub hPi).abs
          (candidate_integrable_gaussian_abs_cube.const_mul _)
        intro x
        exact (candidate_cubic_taylor_bound hf hC x).trans_eq (by ring)
      _ = _ := integral_const_mul _ _
  have h := abs_sub_le ((f 1 + f (-1)) / 2) (∫ x, P x ∂γ) (∫ x, f x ∂γ)
  rw [abs_sub_comm (∫ x, P x ∂γ)] at h
  dsimp only [γ] at hR hG h
  nlinarith

private theorem candidate_inverse_cube_step {x : ℝ} (hx : 1 ≤ x) :
    1 / (x + 1) ^ 3 + 1 / (x + 1) ^ 2 ≤ 1 / x ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hx1 : 0 < x + 1 := by linarith
  field_simp
  nlinarith [sq_nonneg x]



theorem candidate_sum_inverse_cube_tail {X N : ℕ} (hX : 1 ≤ X) :
    (∑ p ∈ Finset.Icc (X + 1) N, 1 / (p : ℝ) ^ 3) ≤ 1 / (X : ℝ) ^ 2 := by
  by_cases hXN : X ≤ N
  · have hstrong : (∑ p ∈ Finset.Icc (X + 1) N, 1 / (p : ℝ) ^ 3) ≤
        1 / (X : ℝ) ^ 2 - 1 / (N : ℝ) ^ 2 := by
      induction N, hXN using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
          rw [Finset.sum_Icc_succ_top (by omega)]
          have hs := candidate_inverse_cube_step
            (show (1 : ℝ) ≤ n by exact_mod_cast hX.trans hn)
          simp only [Nat.cast_add, Nat.cast_one]
          linarith
    exact hstrong.trans (sub_le_self _ (by positivity))
  · have hempty : Finset.Icc (X + 1) N = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simp only [hempty, Finset.sum_empty]
    positivity



theorem candidate_log_fresh_coefficient_abs_le
    (omega : Omega) (t : ℝ) {p : ℕ} (hp : 0 < p) :
    |S omega (⌊Real.exp t⌋₊ / p) / Real.exp (t / 2)| ≤ Real.exp (t / 2) / p := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  rw [abs_div, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ ((⌊Real.exp t⌋₊ / p : ℕ) : ℝ) / Real.exp (t / 2) :=
      div_le_div_of_nonneg_right (abs_S_le omega _) (Real.exp_pos _).le
    _ ≤ ((⌊Real.exp t⌋₊ : ℝ) / p) / Real.exp (t / 2) :=
      div_le_div_of_nonneg_right Nat.cast_div_le (Real.exp_pos _).le
    _ ≤ (Real.exp t / p) / Real.exp (t / 2) :=
      div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le) hp0.le)
        (Real.exp_pos _).le
    _ = Real.exp (t / 2) / p := by
      have hsq : Real.exp t = Real.exp (t / 2) ^ 2 := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      rw [hsq]
      field_simp



theorem candidate_log_fresh_cubic_coefficient_budget
    {ι : Type*} [Fintype ι] (omega : Omega) (u : ι → ℝ)
    {X N : ℕ} (hX : 1 ≤ X) (P : Finset ℕ)
    (hP : P ⊆ Finset.Icc (X + 1) N) {U : ℝ} (hU : ∀ i, u i ≤ U) :
    (∑ p ∈ P, (∑ i, |S omega (⌊Real.exp (u i)⌋₊ / p) / Real.exp (u i / 2)|) ^ 3) ≤
      (Fintype.card ι : ℝ) ^ 3 * Real.exp (3 * U / 2) / (X : ℝ) ^ 2 := by
  classical
  have hcoeff {p : ℕ} (hp : p ∈ P) :
      (∑ i, |S omega (⌊Real.exp (u i)⌋₊ / p) / Real.exp (u i / 2)|) ≤
        (Fintype.card ι : ℝ) * Real.exp (U / 2) / p := by
    have hp0 : 0 < p := by have := (Finset.mem_Icc.mp (hP hp)).1; omega
    calc
      _ ≤ ∑ _i : ι, Real.exp (U / 2) / p := by
        apply Finset.sum_le_sum
        intro i _
        exact (candidate_log_fresh_coefficient_abs_le omega (u i) hp0).trans
          (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hU i]))
            (Nat.cast_nonneg p))
      _ = _ := by simp; ring
  have htail : (∑ p ∈ P, 1 / (p : ℝ) ^ 3) ≤ 1 / (X : ℝ) ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => by positivity)).trans
      (candidate_sum_inverse_cube_tail hX)
  have he : Real.exp (U / 2) ^ 3 = Real.exp (3 * U / 2) := by
    rw [pow_succ, pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ ≤ ∑ p ∈ P, ((Fintype.card ι : ℝ) * Real.exp (U / 2) / p) ^ 3 := by
      apply Finset.sum_le_sum
      intro p hp
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hcoeff hp) 3
    _ = ((Fintype.card ι : ℝ) ^ 3 * Real.exp (3 * U / 2)) *
        ∑ p ∈ P, 1 / (p : ℝ) ^ 3 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [div_pow, mul_pow, he]
      ring
    _ ≤ ((Fintype.card ι : ℝ) ^ 3 * Real.exp (3 * U / 2)) * (1 / (X : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    _ = _ := by ring




theorem candidate_log_fresh_cubic_coefficient_budget_exp
    {ι : Type*} [Fintype ι] (omega : Omega) (u : ι → ℝ)
    {T β : ℝ} (hT : Real.log 2 ≤ T) {N : ℕ} (P : Finset ℕ)
    (hP : P ⊆ Finset.Icc (⌊Real.exp T⌋₊ + 1) N) (hU : ∀ i, u i ≤ β * T) :
    (∑ p ∈ P, (∑ i, |S omega (⌊Real.exp (u i)⌋₊ / p) / Real.exp (u i / 2)|) ^ 3) ≤
      4 * (Fintype.card ι : ℝ) ^ 3 * Real.exp ((3 * β / 2 - 2) * T) := by
  have heT : 2 ≤ Real.exp T := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hT
  have hfloor : Real.exp T / 2 ≤ (⌊Real.exp T⌋₊ : ℝ) := by
    have h := Nat.sub_one_lt_floor (Real.exp T)
    linarith
  have hX : 1 ≤ ⌊Real.exp T⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hbudget := candidate_log_fresh_cubic_coefficient_budget omega u hX P hP hU
  have heq : Real.exp (3 * (β * T) / 2) / (Real.exp T / 2) ^ 2 =
      4 * Real.exp ((3 * β / 2 - 2) * T) := by
    have hdiff : Real.exp ((3 * β / 2 - 2) * T) =
        Real.exp (3 * (β * T) / 2) / Real.exp T ^ 2 := by
      rw [pow_two, ← Real.exp_add, ← Real.exp_sub]
      congr 1
      ring
    rw [hdiff]
    ring
  calc
    _ ≤ (Fintype.card ι : ℝ) ^ 3 * Real.exp (3 * (β * T) / 2) /
        (⌊Real.exp T⌋₊ : ℝ) ^ 2 := hbudget
    _ ≤ (Fintype.card ι : ℝ) ^ 3 * Real.exp (3 * (β * T) / 2) /
        (Real.exp T / 2) ^ 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) hfloor 2
    _ = _ := by rw [mul_div_assoc, heq]; ring



theorem candidate_polynomial_cubic_budget_tendsto_zero
    {β : ℝ} (hβ : β < 4 / 3) (d : ℕ) :
    Filter.Tendsto (fun T : ℝ => T ^ d * Real.exp ((3 * β / 2 - 2) * T))
      Filter.atTop (nhds 0) := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (d : ℝ) (2 - 3 * β / 2) (by linarith)
  convert h using 1
  ext T
  rw [Real.rpow_natCast]
  congr 2
  ring

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperProcessBlock.lean.
section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem1144



def largePrimeBlockSuccess
    (lo hi cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (omega : Omega) (j : ℕ) : Prop :=
  ∃ N ∈ Finset.Icc (lo j) (hi j),
    M j + buffer j ≤ largePrimeProcess omega (cut j) (N + 1)


def largePrimeBlockFailure
    (lo hi cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (j : ℕ) : Set Omega :=
  {omega | ¬ largePrimeBlockSuccess lo hi cut M buffer omega j}




def smoothBlockGood
    (lo hi cut : ℕ → ℕ) (buffer : ℕ → ℝ)
    (omega : Omega) (j : ℕ) : Prop :=
  ∀ N ∈ Finset.Icc (lo j) (hi j),
    -buffer j ≤ smoothProcess omega (cut j) (N + 1)


def smoothBlockBad
    (lo hi cut : ℕ → ℕ) (buffer : ℕ → ℝ)
    (j : ℕ) : Set Omega :=
  {omega | ¬ smoothBlockGood lo hi cut buffer omega j}


noncomputable def largePrimeBlockMax
    (lo hi cut : ℕ → ℕ) (omega : Omega) (j : ℕ) : ℝ :=
  let block := Finset.Icc (lo j) (hi j)
  if h : block.Nonempty then
    block.sup' h fun N => largePrimeProcess omega (cut j) (N + 1)
  else 0









def largePrimeTestSuccess
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (omega : Omega) (j : ℕ) : Prop :=
  ∃ N ∈ testSet j,
    M j + buffer j ≤ largePrimeProcess omega (cut j) (N + 1)


def largePrimeTestFailure
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (j : ℕ) : Set Omega :=
  {omega | ¬ largePrimeTestSuccess testSet cut M buffer omega j}


def smoothTestGood
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ) (buffer : ℕ → ℝ)
    (omega : Omega) (j : ℕ) : Prop :=
  ∀ N ∈ testSet j,
    -buffer j ≤ smoothProcess omega (cut j) (N + 1)


def smoothTestBad
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ) (buffer : ℕ → ℝ)
    (j : ℕ) : Set Omega :=
  {omega | ¬ smoothTestGood testSet cut buffer omega j}



noncomputable def largePrimeTestMax
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (omega : Omega) (j : ℕ) : ℝ :=
  if h : (testSet j).Nonempty then
    (testSet j).sup' h fun N => largePrimeProcess omega (cut j) (N + 1)
  else 0






theorem smoothTestBad_eq_iUnion
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (buffer : ℕ → ℝ) (j : ℕ) :
    smoothTestBad testSet cut buffer j =
      ⋃ N ∈ testSet j,
        {omega : Omega | smoothProcess omega (cut j) (N + 1) < -buffer j} := by
  ext omega
  simp only [smoothTestBad, smoothTestGood, Set.mem_setOf_eq, Set.mem_iUnion,
    not_forall, not_le]




def largePrimeVarianceFloorGood
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (varianceFloor : ℕ → ℝ) (j : ℕ) : Set Omega :=
  {omega | ∀ N ∈ testSet j,
    varianceFloor j ≤ largePrimeVariance omega (cut j) (N + 1)}



def largePrimeCovarianceCeilGood
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (covarianceCeil : ℕ → ℝ) (j : ℕ) : Set Omega :=
  {omega | ∀ M ∈ testSet j, ∀ N ∈ testSet j, M ≠ N →
    |largePrimeCovariance omega (cut j) (M + 1) (N + 1)| ≤
      covarianceCeil j}




def largePrimeGeometryGood
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (varianceFloor covarianceCeil : ℕ → ℝ) (j : ℕ) : Set Omega :=
  largePrimeVarianceFloorGood testSet cut varianceFloor j ∩
    largePrimeCovarianceCeilGood testSet cut covarianceCeil j







theorem measure_largePrimeTestFailure_le_geometry_split
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (varianceFloor covarianceCeil : ℕ → ℝ) (j : ℕ)
    (failGeometry failProcess : ℝ≥0∞)
    (hgeom :
      mu
        ((largePrimeGeometryGood
          testSet cut varianceFloor covarianceCeil j)ᶜ) ≤ failGeometry)
    (hprocess :
      mu
        (largePrimeTestFailure testSet cut M buffer j ∩
          largePrimeGeometryGood testSet cut varianceFloor covarianceCeil j)
          ≤ failProcess) :
    mu (largePrimeTestFailure testSet cut M buffer j) ≤
      failGeometry + failProcess := by
  let G := largePrimeGeometryGood testSet cut varianceFloor covarianceCeil j
  let F := largePrimeTestFailure testSet cut M buffer j
  have hsubset : F ⊆ Gᶜ ∪ (F ∩ G) := by
    intro omega hF
    by_cases hG : omega ∈ G
    · right
      exact ⟨hF, hG⟩
    · left
      exact hG
  calc
    mu F ≤ mu (Gᶜ ∪ (F ∩ G)) := measure_mono hsubset
    _ ≤ mu Gᶜ + mu (F ∩ G) := measure_union_le _ _
    _ ≤ failGeometry + failProcess := add_le_add hgeom hprocess



noncomputable def smoothSecondMomentMeshBudget
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (buffer : ℕ → ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∑ N ∈ testSet j,
    ENNReal.ofReal
      ((smoothPairCount (cut j) (N + 1) /
          (Real.sqrt (((N + 1 : ℕ) : ℝ))) ^ 2) /
        (buffer j) ^ 2)




noncomputable def smoothKernelMeshBudget
    (testSet : ℕ → Finset ℕ) (buffer : ℕ → ℝ)
    (D : ℕ → ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∑ _N ∈ testSet j,
    ENNReal.ofReal (D j / (buffer j) ^ 2)



noncomputable def smoothFiniteKernelMeshBudget
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (buffer : ℕ → ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∑ N ∈ testSet j,
    ENNReal.ofReal
      (smoothSquareKernelWeight (cut j) (N + 1) / (buffer j) ^ 2)





theorem smoothSecondMomentMeshBudget_le_finiteKernelMeshBudget
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (buffer : ℕ → ℝ) (j : ℕ) :
    smoothSecondMomentMeshBudget testSet cut buffer j ≤
      smoothFiniteKernelMeshBudget testSet cut buffer j := by
  classical
  unfold smoothSecondMomentMeshBudget smoothFiniteKernelMeshBudget
  refine Finset.sum_le_sum fun N hN => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hNpos : 0 < (((N + 1 : ℕ) : ℝ)) := by positivity
  have hsqrt_sq :
      (Real.sqrt (((N + 1 : ℕ) : ℝ))) ^ 2 =
        (((N + 1 : ℕ) : ℝ)) := by
    rw [Real.sq_sqrt]
    positivity
  have hdiv :
      smoothPairCount (cut j) (N + 1) /
          (Real.sqrt (((N + 1 : ℕ) : ℝ))) ^ 2
        ≤ smoothSquareKernelWeight (cut j) (N + 1) := by
    rw [hsqrt_sq]
    rw [div_le_iff₀ hNpos]
    simpa [mul_comm] using
      smoothPairCount_le_mul_smoothSquareKernelWeight (cut j) (N + 1)
  exact div_le_div_of_nonneg_right hdiv (sq_nonneg (buffer j))



theorem measure_smoothTestBad_le_sum_second
    (testSet : ℕ → Finset ℕ) (cut : ℕ → ℕ)
    (buffer : ℕ → ℝ) (j : ℕ)
    (hbuffer : 0 < buffer j) :
    mu (smoothTestBad testSet cut buffer j) ≤
      smoothSecondMomentMeshBudget testSet cut buffer j := by
  unfold smoothSecondMomentMeshBudget
  rw [smoothTestBad_eq_iUnion]
  calc
    mu
        (⋃ N ∈ testSet j,
          {omega : Omega |
            smoothProcess omega (cut j) (N + 1) < -buffer j})
        ≤
        ∑ N ∈ testSet j,
          mu
            {omega : Omega |
              smoothProcess omega (cut j) (N + 1) < -buffer j} := by
          exact
            measure_biUnion_finset_le (testSet j)
              (fun N : ℕ =>
                {omega : Omega |
                  smoothProcess omega (cut j) (N + 1) < -buffer j})
    _ ≤
        ∑ N ∈ testSet j,
          ENNReal.ofReal
            ((smoothPairCount (cut j) (N + 1) /
                (Real.sqrt (((N + 1 : ℕ) : ℝ))) ^ 2) /
              (buffer j) ^ 2) := by
          refine Finset.sum_le_sum fun N _hN => ?_
          exact
            measure_smoothProcess_lt_neg_le_second
              (X := cut j) (N := N + 1) (B := buffer j) hbuffer



theorem blockSuccess_of_largePrimeBlockSuccess_of_smoothBlockGood
    (lo hi cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (omega : Omega) (j : ℕ)
    (block_in_range :
      ∀ N, N ∈ Finset.Icc (lo j) (hi j) → N + 1 < (cut j) ^ 2)
    (hLarge : largePrimeBlockSuccess lo hi cut M buffer omega j)
    (hSmooth : smoothBlockGood lo hi cut buffer omega j) :
    blockSuccess lo hi M omega j := by
  rcases hLarge with ⟨N, hN, hLargeN⟩
  exact
    blockSuccess_of_largePrimeProcess_ge_of_smoothProcess_ge
      lo hi cut M buffer omega j N hN (block_in_range N hN)
      hLargeN (hSmooth N hN)



theorem blockFailure_subset_largePrimeFailure_union_smoothBad
    (lo hi cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (j : ℕ)
    (block_in_range :
      ∀ N, N ∈ Finset.Icc (lo j) (hi j) → N + 1 < (cut j) ^ 2) :
    blockFailure lo hi M j ⊆
      largePrimeBlockFailure lo hi cut M buffer j ∪
        smoothBlockBad lo hi cut buffer j := by
  intro omega hfail
  by_cases hLarge : largePrimeBlockSuccess lo hi cut M buffer omega j
  · right
    intro hSmooth
    exact
      hfail
        (blockSuccess_of_largePrimeBlockSuccess_of_smoothBlockGood
          lo hi cut M buffer omega j block_in_range hLarge hSmooth)
  · left
    exact hLarge



theorem blockSuccess_of_largePrimeTestSuccess_of_smoothTestGood
    (lo hi cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (testSet : ℕ → Finset ℕ)
    (omega : Omega) (j : ℕ)
    (testSet_in_block :
      ∀ N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j))
    (testSet_in_range :
      ∀ N, N ∈ testSet j → N + 1 < (cut j) ^ 2)
    (hLarge : largePrimeTestSuccess testSet cut M buffer omega j)
    (hSmooth : smoothTestGood testSet cut buffer omega j) :
    blockSuccess lo hi M omega j := by
  rcases hLarge with ⟨N, hN, hLargeN⟩
  exact
    blockSuccess_of_largePrimeProcess_ge_of_smoothProcess_ge
      lo hi cut M buffer omega j N
      (testSet_in_block N hN)
      (testSet_in_range N hN)
      hLargeN
      (hSmooth N hN)



theorem blockFailure_subset_largePrimeTestFailure_union_smoothTestBad
    (lo hi cut : ℕ → ℕ) (M buffer : ℕ → ℝ)
    (testSet : ℕ → Finset ℕ) (j : ℕ)
    (testSet_in_block :
      ∀ N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j))
    (testSet_in_range :
      ∀ N, N ∈ testSet j → N + 1 < (cut j) ^ 2) :
    blockFailure lo hi M j ⊆
      largePrimeTestFailure testSet cut M buffer j ∪
        smoothTestBad testSet cut buffer j := by
  intro omega hfail
  by_cases hLarge : largePrimeTestSuccess testSet cut M buffer omega j
  · right
    intro hSmooth
    exact
      hfail
        (blockSuccess_of_largePrimeTestSuccess_of_smoothTestGood
          lo hi cut M buffer testSet omega j
          testSet_in_block testSet_in_range hLarge hSmooth)
  · left
    exact hLarge







structure HarperProcessBlockCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  cut : ℕ → ℕ
  M : ℕ → ℝ
  buffer : ℕ → ℝ
  failLarge : ℕ → ℝ≥0∞
  failSmooth : ℕ → ℝ≥0∞
  block_in_range :
    ∀ j N, N ∈ Finset.Icc (lo j) (hi j) → N + 1 < (cut j) ^ 2
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  fail_summable :
    (∑' j, (failLarge j + failSmooth j)) ≠ ⊤
  prob_large_fail :
    ∀ j,
      mu (largePrimeBlockFailure lo hi cut M buffer j) ≤ failLarge j
  prob_smooth_bad :
    ∀ j,
      mu (smoothBlockBad lo hi cut buffer j) ≤ failSmooth j



noncomputable def positiveBlockOmega_of_harperProcessBlockCertificate
    (h : HarperProcessBlockCertificate) :
    PositiveBlockOmega where
  X := h.lo
  Y := h.hi
  M := h.M
  fail := fun j => h.failLarge j + h.failSmooth j
  X_tendsto := h.lo_tendsto_atTop
  M_tendsto := h.M_tendsto_atTop
  fail_summable := h.fail_summable
  prob_fail := by
    intro j
    calc
      mu (blockFailure h.lo h.hi h.M j)
          ≤ mu
              (largePrimeBlockFailure h.lo h.hi h.cut h.M h.buffer j ∪
                smoothBlockBad h.lo h.hi h.cut h.buffer j) := by
            exact
              measure_mono
                (blockFailure_subset_largePrimeFailure_union_smoothBad
                  h.lo h.hi h.cut h.M h.buffer j (h.block_in_range j))
      _ ≤
          mu (largePrimeBlockFailure h.lo h.hi h.cut h.M h.buffer j) +
            mu (smoothBlockBad h.lo h.hi h.cut h.buffer j) :=
            measure_union_le _ _
      _ ≤ h.failLarge j + h.failSmooth j :=
            (add_le_add) (h.prob_large_fail j) (h.prob_smooth_bad j)







structure HarperTestPointBlockCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  cut : ℕ → ℕ
  M : ℕ → ℝ
  buffer : ℕ → ℝ
  testSet : ℕ → Finset ℕ
  failLarge : ℕ → ℝ≥0∞
  failSmooth : ℕ → ℝ≥0∞
  testSet_nonempty : ∀ j, (testSet j).Nonempty
  testSet_in_block :
    ∀ j N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j)
  testSet_in_range :
    ∀ j N, N ∈ testSet j → N + 1 < (cut j) ^ 2
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  fail_summable :
    (∑' j, (failLarge j + failSmooth j)) ≠ ⊤
  prob_large_fail :
    ∀ j,
      mu (largePrimeTestFailure testSet cut M buffer j) ≤ failLarge j
  prob_smooth_bad :
    ∀ j,
      mu (smoothTestBad testSet cut buffer j) ≤ failSmooth j




structure HarperTestPointSecondMomentCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  cut : ℕ → ℕ
  M : ℕ → ℝ
  buffer : ℕ → ℝ
  testSet : ℕ → Finset ℕ
  failLarge : ℕ → ℝ≥0∞
  failSmooth : ℕ → ℝ≥0∞
  testSet_nonempty : ∀ j, (testSet j).Nonempty
  testSet_in_block :
    ∀ j N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j)
  testSet_in_range :
    ∀ j N, N ∈ testSet j → N + 1 < (cut j) ^ 2
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  buffer_pos : ∀ j, 0 < buffer j
  fail_summable :
    (∑' j, (failLarge j + failSmooth j)) ≠ ⊤
  prob_large_fail :
    ∀ j,
      mu (largePrimeTestFailure testSet cut M buffer j) ≤ failLarge j
  smooth_second_bound :
    ∀ j,
      smoothSecondMomentMeshBudget testSet cut buffer j ≤ failSmooth j











structure HarperGeometrySecondMomentCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  cut : ℕ → ℕ
  M : ℕ → ℝ
  buffer : ℕ → ℝ
  testSet : ℕ → Finset ℕ
  varianceFloor : ℕ → ℝ
  covarianceCeil : ℕ → ℝ
  failGeometry : ℕ → ℝ≥0∞
  failProcess : ℕ → ℝ≥0∞
  failSmooth : ℕ → ℝ≥0∞
  testSet_nonempty : ∀ j, (testSet j).Nonempty
  testSet_in_block :
    ∀ j N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j)
  testSet_in_range :
    ∀ j N, N ∈ testSet j → N + 1 < (cut j) ^ 2
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  buffer_pos : ∀ j, 0 < buffer j
  fail_summable :
    (∑' j, ((failGeometry j + failProcess j) + failSmooth j)) ≠ ⊤
  prob_geometry_bad :
    ∀ j,
      mu
        ((largePrimeGeometryGood
          testSet cut varianceFloor covarianceCeil j)ᶜ) ≤ failGeometry j
  prob_large_fail_on_geometry :
    ∀ j,
      mu
        (largePrimeTestFailure testSet cut M buffer j ∩
          largePrimeGeometryGood testSet cut varianceFloor covarianceCeil j)
          ≤ failProcess j
  smooth_second_bound :
    ∀ j,
      smoothSecondMomentMeshBudget testSet cut buffer j ≤ failSmooth j




structure HarperGeometryFiniteKernelCertificate where
  lo : ℕ → ℕ
  hi : ℕ → ℕ
  cut : ℕ → ℕ
  M : ℕ → ℝ
  buffer : ℕ → ℝ
  testSet : ℕ → Finset ℕ
  varianceFloor : ℕ → ℝ
  covarianceCeil : ℕ → ℝ
  failGeometry : ℕ → ℝ≥0∞
  failProcess : ℕ → ℝ≥0∞
  failSmooth : ℕ → ℝ≥0∞
  testSet_nonempty : ∀ j, (testSet j).Nonempty
  testSet_in_block :
    ∀ j N, N ∈ testSet j → N ∈ Finset.Icc (lo j) (hi j)
  testSet_in_range :
    ∀ j N, N ∈ testSet j → N + 1 < (cut j) ^ 2
  lo_tendsto_atTop : Tendsto lo atTop atTop
  M_tendsto_atTop : Tendsto M atTop atTop
  buffer_pos : ∀ j, 0 < buffer j
  fail_summable :
    (∑' j, ((failGeometry j + failProcess j) + failSmooth j)) ≠ ⊤
  prob_geometry_bad :
    ∀ j,
      mu
        ((largePrimeGeometryGood
          testSet cut varianceFloor covarianceCeil j)ᶜ) ≤ failGeometry j
  prob_large_fail_on_geometry :
    ∀ j,
      mu
        (largePrimeTestFailure testSet cut M buffer j ∩
          largePrimeGeometryGood testSet cut varianceFloor covarianceCeil j)
          ≤ failProcess j
  smooth_finiteKernel_bound :
    ∀ j,
      smoothFiniteKernelMeshBudget testSet cut buffer j ≤ failSmooth j



noncomputable def harperGeometrySecondMomentCertificate_of_finiteKernel
    (h : HarperGeometryFiniteKernelCertificate) :
    HarperGeometrySecondMomentCertificate where
  lo := h.lo
  hi := h.hi
  cut := h.cut
  M := h.M
  buffer := h.buffer
  testSet := h.testSet
  varianceFloor := h.varianceFloor
  covarianceCeil := h.covarianceCeil
  failGeometry := h.failGeometry
  failProcess := h.failProcess
  failSmooth := h.failSmooth
  testSet_nonempty := h.testSet_nonempty
  testSet_in_block := h.testSet_in_block
  testSet_in_range := h.testSet_in_range
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  buffer_pos := h.buffer_pos
  fail_summable := h.fail_summable
  prob_geometry_bad := h.prob_geometry_bad
  prob_large_fail_on_geometry := h.prob_large_fail_on_geometry
  smooth_second_bound := by
    intro j
    exact
      (smoothSecondMomentMeshBudget_le_finiteKernelMeshBudget
        h.testSet h.cut h.buffer j).trans
        (h.smooth_finiteKernel_bound j)



noncomputable def harperTestPointSecondMomentCertificate_of_geometry
    (h : HarperGeometrySecondMomentCertificate) :
    HarperTestPointSecondMomentCertificate where
  lo := h.lo
  hi := h.hi
  cut := h.cut
  M := h.M
  buffer := h.buffer
  testSet := h.testSet
  failLarge := fun j => h.failGeometry j + h.failProcess j
  failSmooth := h.failSmooth
  testSet_nonempty := h.testSet_nonempty
  testSet_in_block := h.testSet_in_block
  testSet_in_range := h.testSet_in_range
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  buffer_pos := h.buffer_pos
  fail_summable := h.fail_summable
  prob_large_fail := by
    intro j
    exact
      measure_largePrimeTestFailure_le_geometry_split
        h.testSet h.cut h.M h.buffer h.varianceFloor h.covarianceCeil j
        (h.failGeometry j) (h.failProcess j)
        (h.prob_geometry_bad j)
        (h.prob_large_fail_on_geometry j)
  smooth_second_bound := h.smooth_second_bound



noncomputable def harperTestPointBlockCertificate_of_secondMoment
    (h : HarperTestPointSecondMomentCertificate) :
    HarperTestPointBlockCertificate where
  lo := h.lo
  hi := h.hi
  cut := h.cut
  M := h.M
  buffer := h.buffer
  testSet := h.testSet
  failLarge := h.failLarge
  failSmooth := h.failSmooth
  testSet_nonempty := h.testSet_nonempty
  testSet_in_block := h.testSet_in_block
  testSet_in_range := h.testSet_in_range
  lo_tendsto_atTop := h.lo_tendsto_atTop
  M_tendsto_atTop := h.M_tendsto_atTop
  fail_summable := h.fail_summable
  prob_large_fail := h.prob_large_fail
  prob_smooth_bad := by
    intro j
    exact
      (measure_smoothTestBad_le_sum_second
        h.testSet h.cut h.buffer j (h.buffer_pos j)).trans
        (h.smooth_second_bound j)



noncomputable def positiveBlockOmega_of_harperTestPointBlockCertificate
    (h : HarperTestPointBlockCertificate) :
    PositiveBlockOmega where
  X := h.lo
  Y := h.hi
  M := h.M
  fail := fun j => h.failLarge j + h.failSmooth j
  X_tendsto := h.lo_tendsto_atTop
  M_tendsto := h.M_tendsto_atTop
  fail_summable := h.fail_summable
  prob_fail := by
    intro j
    calc
      mu (blockFailure h.lo h.hi h.M j)
          ≤ mu
              (largePrimeTestFailure h.testSet h.cut h.M h.buffer j ∪
                smoothTestBad h.testSet h.cut h.buffer j) := by
            exact
              measure_mono
                (blockFailure_subset_largePrimeTestFailure_union_smoothTestBad
                  h.lo h.hi h.cut h.M h.buffer h.testSet j
                  (h.testSet_in_block j)
                  (h.testSet_in_range j))
      _ ≤
          mu (largePrimeTestFailure h.testSet h.cut h.M h.buffer j) +
            mu (smoothTestBad h.testSet h.cut h.buffer j) :=
            measure_union_le _ _
      _ ≤ h.failLarge j + h.failSmooth j :=
            (add_le_add) (h.prob_large_fail j) (h.prob_smooth_bad j)




noncomputable def positiveBlockOmega_of_harperTestPointSecondMomentCertificate
    (h : HarperTestPointSecondMomentCertificate) :
    PositiveBlockOmega :=
  positiveBlockOmega_of_harperTestPointBlockCertificate
    (harperTestPointBlockCertificate_of_secondMoment h)




noncomputable def positiveBlockOmega_of_harperGeometrySecondMomentCertificate
    (h : HarperGeometrySecondMomentCertificate) :
    PositiveBlockOmega :=
  positiveBlockOmega_of_harperTestPointSecondMomentCertificate
    (harperTestPointSecondMomentCertificate_of_geometry h)




noncomputable def positiveBlockOmega_of_harperGeometryFiniteKernelCertificate
    (h : HarperGeometryFiniteKernelCertificate) :
    PositiveBlockOmega :=
  positiveBlockOmega_of_harperGeometrySecondMomentCertificate
    (harperGeometrySecondMomentCertificate_of_finiteKernel h)


end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperIncrement.lean.
section

open MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace Erdos
namespace Problem1144



noncomputable def largePrimeCoeffOn
    (omega : Omega) (X N p : ℕ) : ℝ :=
  if p ∈ largePrimeInterval X N then
    largePrimeCoeff omega X N p
  else
    0

@[simp] theorem largePrimeCoeffOn_of_mem
    (omega : Omega) {X N p : ℕ}
    (hp : p ∈ largePrimeInterval X N) :
    largePrimeCoeffOn omega X N p = largePrimeCoeff omega X N p := by
  simp [largePrimeCoeffOn, hp]

@[simp] theorem largePrimeCoeffOn_of_not_mem
    (omega : Omega) {X N p : ℕ}
    (hp : p ∉ largePrimeInterval X N) :
    largePrimeCoeffOn omega X N p = 0 := by
  simp [largePrimeCoeffOn, hp]


noncomputable def largePrimeIncrementSupport (X M N : ℕ) : Finset ℕ :=
  largePrimeInterval X M ∪ largePrimeInterval X N


noncomputable def largePrimeIncrementPairSupport (X M N P Q : ℕ) : Finset ℕ :=
  largePrimeIncrementSupport X M N ∪ largePrimeIncrementSupport X P Q



noncomputable def largePrimeIncrementCoeff
    (omega : Omega) (X M N p : ℕ) : ℝ :=
  largePrimeCoeffOn omega X N p - largePrimeCoeffOn omega X M p


noncomputable def largePrimeIncrementProcess
    (omega : Omega) (X M N : ℕ) : ℝ :=
  largePrimeProcess omega X N - largePrimeProcess omega X M


noncomputable def largePrimeIncrementVariance
    (omega : Omega) (X M N : ℕ) : ℝ :=
  ∑ p ∈ largePrimeIncrementSupport X M N,
    (largePrimeIncrementCoeff omega X M N p) ^ 2


noncomputable def largePrimeIncrementCovariance
    (omega : Omega) (X M N P Q : ℕ) : ℝ :=
  ∑ p ∈ largePrimeIncrementPairSupport X M N P Q,
    largePrimeIncrementCoeff omega X M N p *
      largePrimeIncrementCoeff omega X P Q p











end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem520/HarperTiltedMoments.lean.
section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem520










theorem epsilon_const_eq_cubeSign (b : Bool) (p : ℕ) :
    ε (fun _ ↦ b) p = cubeSign b := by
  cases b <;> rfl


noncomputable def harperCoordinateLogIncrement
    (p : ℕ) (u : ℝ) (b : Bool) : ℝ :=
  harperLogPrimeIncrement (fun _ ↦ b) p u


noncomputable def harperLinearPrimeIncrement
    (p : ℕ) (u : ℝ) (b : Bool) : ℝ :=
  cubeSign b * Real.cos (u * Real.log (p : ℝ)) /
    Real.sqrt (p : ℝ)


noncomputable def harperPrimeSecondHarmonic (p : ℕ) (u : ℝ) : ℝ :=
  Real.cos (2 * (u * Real.log (p : ℝ))) / (2 * (p : ℝ))


noncomputable def harperCoordinateLogMain
    (p : ℕ) (u : ℝ) (b : Bool) : ℝ :=
  harperLinearPrimeIncrement p u b - harperPrimeSecondHarmonic p u

theorem abs_harperCoordinateLogIncrement_sub_main_le
    {p : ℕ} (hp : 4 ≤ p) (u : ℝ) (b : Bool) :
    |harperCoordinateLogIncrement p u b -
        harperCoordinateLogMain p u b| ≤
      (2 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
  simpa only [harperCoordinateLogIncrement, harperCoordinateLogMain,
    harperLinearPrimeIncrement, harperPrimeSecondHarmonic,
    epsilon_const_eq_cubeSign] using
      abs_harperLogPrimeIncrement_sub_main_le
        (fun _ ↦ b) hp u



theorem integral_cubeSign_sub_bias_sq_harperTiltedCoin
    (p : ℕ) (t : ℝ) :
    (∫ b, (cubeSign b - harperTiltBias p t) ^ 2
        ∂harperTiltedCoin p t) =
      1 - harperTiltBias p t ^ 2 := by
  rw [integral_harperTiltedCoin]
  change harperTiltedCoinWeight p t false *
        ((-1 : ℝ) - harperTiltBias p t) ^ 2 +
      harperTiltedCoinWeight p t true *
        (1 - harperTiltBias p t) ^ 2 = _
  have hsum := harperTiltedCoinWeight_false_add_true p t
  have hdiff := harperTiltedCoinWeight_true_sub_false p t
  nlinarith


theorem integral_harperLinearPrimeIncrement
    (p : ℕ) (t u : ℝ) :
    (∫ b, harperLinearPrimeIncrement p u b
        ∂harperTiltedCoin p t) =
      harperTiltBias p t *
        (Real.cos (u * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) := by
  rw [integral_harperTiltedCoin]
  unfold harperLinearPrimeIncrement
  change harperTiltedCoinWeight p t false *
        ((-1 : ℝ) * Real.cos (u * Real.log (p : ℝ)) /
          Real.sqrt (p : ℝ)) +
      harperTiltedCoinWeight p t true *
        (1 * Real.cos (u * Real.log (p : ℝ)) /
          Real.sqrt (p : ℝ)) = _
  rw [← harperTiltedCoinWeight_true_sub_false]
  ring


theorem integral_harperLinearPrimeIncrement_sub_mean_sq
    (p : ℕ) (t u : ℝ) :
    (∫ b,
        (harperLinearPrimeIncrement p u b -
          harperTiltBias p t *
            (Real.cos (u * Real.log (p : ℝ)) /
              Real.sqrt (p : ℝ))) ^ 2
        ∂harperTiltedCoin p t) =
      (Real.cos (u * Real.log (p : ℝ)) /
          Real.sqrt (p : ℝ)) ^ 2 *
        (1 - harperTiltBias p t ^ 2) := by
  let c : ℝ := Real.cos (u * Real.log (p : ℝ)) /
    Real.sqrt (p : ℝ)
  have hpoint (b : Bool) :
      harperLinearPrimeIncrement p u b - harperTiltBias p t * c =
        c * (cubeSign b - harperTiltBias p t) := by
    dsimp [c, harperLinearPrimeIncrement]
    ring
  simp_rw [show Real.cos (u * Real.log (p : ℝ)) /
      Real.sqrt (p : ℝ) = c by rfl, hpoint, mul_pow]
  rw [integral_const_mul,
    integral_cubeSign_sub_bias_sq_harperTiltedCoin]



end Problem520
end Erdos

end
