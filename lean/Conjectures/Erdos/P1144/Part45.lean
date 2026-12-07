import Conjectures.Erdos.P1144.Part44
import Mathlib.MeasureTheory.Function.L2Space
import Conjectures.Erdos.P1144.Part22
import Conjectures.Erdos.P1144.Part33
import Conjectures.Erdos.P1144.Part24
import Mathlib.Data.Finset.Sort
import Conjectures.Erdos.P1144.Part28
import Conjectures.Erdos.P1144.Part11
import Conjectures.Erdos.P1144.Part25
import Conjectures.Erdos.P1144.Part09
import Conjectures.Erdos.P1144.Part16
import Conjectures.Erdos.P1144.Part15
import Conjectures.Erdos.P1144.Part01
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyFlip.lean.
section

open MeasureTheory Set
open scoped ENNReal

namespace Erdos.Problem1144


noncomputable def candidateSquarefreePrefixPath (ω : Omega) (B : ℝ) : ℝ → ℝ :=
  (Iic B).indicator (harperCandidateSquarefreeLogProcess ω)

theorem measurable_candidateSquarefreePrefixPath (ω : Omega) (B : ℝ) :
    Measurable (candidateSquarefreePrefixPath ω B) :=
  measurable_harperCandidateSquarefreeLogProcess.comp
    (measurable_const.prodMk measurable_id) |>.indicator measurableSet_Iic

theorem candidateSquarefreePrefixPath_memLp (ω : Omega) (B : ℝ) :
    MemLp (candidateSquarefreePrefixPath ω B) 2 := by
  apply (memLp_indicator_const (μ := volume) (s := Icc (0 : ℝ) B) 2 measurableSet_Icc.nullMeasurableSet (Real.exp (B / 2))
    (Or.inr isCompact_Icc.measure_lt_top.ne)).mono'
      (measurable_candidateSquarefreePrefixPath ω B).aestronglyMeasurable
  exact ae_of_all _ fun t => by
    by_cases htB : t ≤ B
    · by_cases ht : 0 ≤ t
      · simpa [candidateSquarefreePrefixPath, htB, ht, Real.norm_eq_abs]
          using candidate_squarefree_log_abs_le_exp_half ω htB
      · simp [candidateSquarefreePrefixPath, htB, harperCandidateSquarefreeLogProcess, ht]
    · simp [candidateSquarefreePrefixPath, htB]

private theorem candidate_norm_toLp_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, f t ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with t ht
  simp [ht, real_inner_self_eq_norm_sq]



theorem candidateSquarefreePrefixPath_norm_sq_eq
    (ω : Omega) {y : ℕ} (hy : 1 ≤ y) :
    ‖(candidateSquarefreePrefixPath_memLp ω (Real.log y)).toLp
      (candidateSquarefreePrefixPath ω (Real.log y))‖ ^ 2 =
        harperSquarefreeCoefficientPrefixEnergy y ω := by
  rw [candidate_norm_toLp_sq, ← candidate_squarefree_log_prefix_energy_eq ω hy,
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  have h0 : ∀ᵐ t : ℝ, t ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [h0] with t ht0
  by_cases htB : t ≤ Real.log (y : ℝ)
  · by_cases ht : 0 < t
    · simp [candidateSquarefreePrefixPath, htB, ht]
    · have hneg : ¬0 ≤ t := by
        intro h
        exact ht0 (le_antisymm (le_of_not_gt ht) h)
      simp [candidateSquarefreePrefixPath, htB, ht,
        harperCandidateSquarefreeLogProcess, hneg]
  · simp [candidateSquarefreePrefixPath, htB]

private theorem candidate_cutoff_translation_eq (ω : Omega) (B d : ℝ) (hd : 0 ≤ d) :
    (Iic B).indicator (fun t => harperCandidateSquarefreeLogProcess ω (t - d)) =
      (Iic B).indicator (fun t => candidateSquarefreePrefixPath ω B (t - d)) := by
  funext t
  by_cases ht : t ≤ B
  · have htd : t - d ≤ B := by linarith
    simp [candidateSquarefreePrefixPath, ht, htd]
  · simp [ht]

private theorem candidate_cutoff_translation_memLp
    (ω : Omega) (B d : ℝ) (hd : 0 ≤ d) :
    MemLp ((Iic B).indicator
      (fun t => harperCandidateSquarefreeLogProcess ω (t - d))) 2 := by
  rw [candidate_cutoff_translation_eq ω B d hd]
  have h := (candidateSquarefreePrefixPath_memLp ω B).comp_measurePreserving
    (measurePreserving_add_right volume (-d))
  simpa only [Function.comp_def, sub_eq_add_neg] using h.indicator measurableSet_Iic.nullMeasurableSet

private theorem candidate_cutoff_translation_norm_le
    (ω : Omega) (B d : ℝ) (hd : 0 ≤ d) :
    ‖(candidate_cutoff_translation_memLp ω B d hd).toLp
      ((Iic B).indicator (fun t => harperCandidateSquarefreeLogProcess ω (t - d)))‖ ≤
    ‖(candidateSquarefreePrefixPath_memLp ω B).toLp (candidateSquarefreePrefixPath ω B)‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  apply ENNReal.toReal_mono (candidateSquarefreePrefixPath_memLp ω B).ne
  rw [candidate_cutoff_translation_eq ω B d hd]
  apply (eLpNorm_indicator_le _ measurableSet_Iic.nullMeasurableSet).trans
  have h := eLpNorm_comp_measurePreserving
    (p := (2 : ℝ≥0∞)) (candidateSquarefreePrefixPath_memLp ω B).aestronglyMeasurable
    (measurePreserving_add_right volume (-d))
  simpa only [Function.comp_def, sub_eq_add_neg] using h.le



theorem candidate_squarefree_prefix_energy_flip_singleton_le
    (ω : Omega) {p y : ℕ} (hp : p.Prime) (hy : 1 ≤ y) :
    harperSquarefreeCoefficientPrefixEnergy y (freshSignFlip {p} ω) ≤
      49 * harperSquarefreeCoefficientPrefixEnergy y ω := by
  let B := Real.log (y : ℝ)
  let d := Real.log (p : ℝ)
  have hd : 0 ≤ d := Real.log_nonneg (by exact_mod_cast hp.one_le)
  let a := eps ω p * Real.exp (-Real.log p / 2)
  let F := (candidateSquarefreePrefixPath_memLp ω B).toLp (candidateSquarefreePrefixPath ω B)
  let G := (candidateSquarefreePrefixPath_memLp (freshSignFlip {p} ω) B).toLp
    (candidateSquarefreePrefixPath (freshSignFlip {p} ω) B)
  let DF := (candidate_cutoff_translation_memLp ω B d hd).toLp
    ((Iic B).indicator (fun t => harperCandidateSquarefreeLogProcess ω (t - d)))
  let DG := (candidate_cutoff_translation_memLp (freshSignFlip {p} ω) B d hd).toLp
    ((Iic B).indicator (fun t =>
      harperCandidateSquarefreeLogProcess (freshSignFlip {p} ω) (t - d)))
  have heq : G + a • DG = F - a • DF := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add G (a • DG), Lp.coeFn_sub F (a • DF),
      Lp.coeFn_smul a DG, Lp.coeFn_smul a DF,
      (candidateSquarefreePrefixPath_memLp ω B).coeFn_toLp,
      (candidateSquarefreePrefixPath_memLp (freshSignFlip {p} ω) B).coeFn_toLp,
      (candidate_cutoff_translation_memLp ω B d hd).coeFn_toLp,
      (candidate_cutoff_translation_memLp (freshSignFlip {p} ω) B d hd).coeFn_toLp]
      with t hsum hsub hsmulG hsmulF hF hG hDF hDG
    rw [hsum, hsub]
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hsmulG, hsmulF]
    simp only [Pi.smul_apply]
    rw [hF, hG, hDF, hDG]
    by_cases ht : t ≤ B
    · simpa [candidateSquarefreePrefixPath, ht, smul_eq_mul, a, d]
        using candidate_squarefree_log_flip_recurrence ω hp t
    · simp [candidateSquarefreePrefixPath, ht]
  have hDF : ‖DF‖ ≤ ‖F‖ := candidate_cutoff_translation_norm_le ω B d hd
  have hDG : ‖DG‖ ≤ ‖G‖ :=
    candidate_cutoff_translation_norm_le (freshSignFlip {p} ω) B d hd
  have ha : ‖a‖ ≤ 3 / 4 := by
    simpa only [a, Real.norm_eq_abs, abs_mul, abs_eps,
      abs_of_pos (Real.exp_pos _), one_mul] using
        candidate_prime_log_translation_coefficient_le hp
  have hg : ‖G‖ ≤ ‖F‖ + ‖a‖ * ‖DF‖ + ‖a‖ * ‖DG‖ := by
    have he : G = (F - a • DF) - a • DG := by rw [← heq]; abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl) |>.trans_eq
      (by simp only [norm_smul])
  have h7 : ‖G‖ ≤ 7 * ‖F‖ := by
    have hF0 := norm_nonneg F
    have hG0 := norm_nonneg G
    have h1 := mul_le_mul ha hDF (norm_nonneg DF) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have h2 := mul_le_mul ha hDG (norm_nonneg DG) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    linarith
  have hsq : ‖G‖ ^ 2 ≤ 49 * ‖F‖ ^ 2 := by nlinarith [norm_nonneg F, norm_nonneg G]
  simpa only [F, G, B, candidateSquarefreePrefixPath_norm_sq_eq _ hy] using hsq


theorem candidate_squarefree_prefix_energy_flip_nonprime
    (ω : Omega) {p y : ℕ} (hp : ¬p.Prime) (hy : 1 ≤ y) :
    harperSquarefreeCoefficientPrefixEnergy y (freshSignFlip {p} ω) =
      harperSquarefreeCoefficientPrefixEnergy y ω := by
  rw [← candidate_squarefree_log_prefix_energy_eq _ hy,
    ← candidate_squarefree_log_prefix_energy_eq _ hy]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only [harperCandidateSquarefreeLogProcess_eq_quotient, GSquarefree]
  congr 2
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hsq : Squarefree n
  · simp only [gSquarefree_of_squarefree _ hsq]
    exact f_freshSignFlip_singleton_of_not_prime p hp ω n
  · simp [gSquarefree, hsq]




theorem candidate_squarefree_prefix_energy_flip_le
    (s : Finset ℕ) (ω : Omega) {y : ℕ} (hy : 1 ≤ y) :
    harperSquarefreeCoefficientPrefixEnergy y (freshSignFlip s ω) ≤
      (49 : ℝ) ^ s.card * harperSquarefreeCoefficientPrefixEnergy y ω := by
  classical
  induction s using Finset.induction_on generalizing ω with
  | empty =>
    have h : freshSignFlip ∅ ω = ω := by funext n; simp [freshSignFlip]
    simp only [h, Finset.card_empty, pow_zero, one_mul, le_refl]
  | @insert p s hp ih =>
    rw [freshSignFlip_insert_of_notMem p s hp, Finset.card_insert_of_notMem hp, pow_succ]
    have hone : harperSquarefreeCoefficientPrefixEnergy y
        (freshSignFlip {p} (freshSignFlip s ω)) ≤
        49 * harperSquarefreeCoefficientPrefixEnergy y (freshSignFlip s ω) := by
      by_cases hprime : p.Prime
      · exact candidate_squarefree_prefix_energy_flip_singleton_le _ hprime hy
      · rw [candidate_squarefree_prefix_energy_flip_nonprime _ hprime hy]
        nlinarith [harperSquarefreeCoefficientPrefixEnergy_nonneg y (freshSignFlip s ω)]
    exact hone.trans ((mul_le_mul_of_nonneg_left (ih ω) (by norm_num)).trans_eq (by ring))



theorem candidate_squarefree_prefix_energy_le_flip
    (s : Finset ℕ) (ω : Omega) {y : ℕ} (hy : 1 ≤ y) :
    harperSquarefreeCoefficientPrefixEnergy y ω ≤
      (49 : ℝ) ^ s.card * harperSquarefreeCoefficientPrefixEnergy y (freshSignFlip s ω) := by
  simpa only [freshSignFlip_freshSignFlip] using
    candidate_squarefree_prefix_energy_flip_le s (freshSignFlip s ω) hy

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianSelectedLower.lean.
section

open MeasureTheory ProbabilityTheory Matrix WithLp Set
open scoped BigOperators

namespace Erdos.Problem1144

noncomputable section

local instance candidateSelectedLowerMatrixMeasurableSpace {ι : Type*} :
    MeasurableSpace (Matrix ι ι ℝ) :=
  inferInstanceAs (MeasurableSpace (ι → ι → ℝ))



theorem candidate_gaussian_max_ge_quarter_of_variance_floor {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosSemidef)
    {v K : ℝ} (hv : 0 < v) (hK : 0 ≤ K)
    (hdiag : ∀ i, v ≤ A i i)
    (hcov : ∀ i j, i ≠ j → |A i j| ≤ v / 2)
    (hsize : Real.log 2 ≤ (m : ℝ) *
      gaussianPDFReal 0 1 (Real.sqrt 2 * (K / Real.sqrt v) + 1)) :
    (1 / 4 : ℝ) ≤
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin m)) A).real
        {x | ∃ i, K < x i} := by
  let r : Fin m → ℝ := fun i => (Real.sqrt (A i i))⁻¹
  let B := candidateCovarianceDiagonal r A
  have hs (i : Fin m) : 0 < Real.sqrt (A i i) :=
    Real.sqrt_pos.mpr (hv.trans_le (hdiag i))
  have hvroot : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hB : B.PosSemidef := candidateCovarianceDiagonal_posSemidef hA r
  have hBd (i : Fin m) : B i i = 1 := by
    dsimp [B, candidateCovarianceDiagonal, r]
    field_simp [ne_of_gt (hs i)]
    exact (Real.sq_sqrt (hv.le.trans (hdiag i))).symm
  have hBc (i j : Fin m) (hij : i ≠ j) : B i j ≤ (1 / 2 : ℝ) := by
    have hprod : v ≤ Real.sqrt (A i i) * Real.sqrt (A j j) := by
      calc
        v = Real.sqrt v * Real.sqrt v := (Real.mul_self_sqrt hv.le).symm
        _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (hdiag i))
          (Real.sqrt_le_sqrt (hdiag j)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hnum := (le_abs_self (A i j)).trans (hcov i j hij)
    have he : B i j = A i j / (Real.sqrt (A i i) * Real.sqrt (A j j)) := by
      dsimp [B, candidateCovarianceDiagonal, r]
      ring
    rw [he, div_le_iff₀ (mul_pos (hs i) (hs j))]
    linarith
  have h := candidate_unitGaussian_max_ge_quarter_of_half_correlation B hB hBd
    (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl hBc
    (div_nonneg hK hvroot.le) hsize
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin m) |
      ∃ i, K / Real.sqrt v < x i} := by
    simp only [setOf_exists]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (by fun_prop)
  rw [← (candidate_measurePreserving_gaussian_diagonal hA r).measureReal_preimage
    hm.nullMeasurableSet] at h
  refine h.trans (measureReal_mono ?_)
  rintro x ⟨i, hi⟩
  refine ⟨i, ?_⟩
  change K / Real.sqrt v < (Real.sqrt (A i i))⁻¹ * x i at hi
  have hq : K / Real.sqrt (A i i) ≤ K / Real.sqrt v :=
    div_le_div_of_nonneg_left hK hvroot (Real.sqrt_le_sqrt (hdiag i))
  have hi' : K / Real.sqrt (A i i) < x i / Real.sqrt (A i i) := by
    simpa only [div_eq_mul_inv, mul_comm] using hq.trans_lt hi
  exact (div_lt_div_iff_of_pos_right (hs i)).mp hi'




theorem candidate_gaussian_selected_max_ge_quarter_of_bad_degree {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.PosSemidef)
    (s : Finset (Fin N)) (d : ℕ) {v K : ℝ} (hv : 0 < v) (hK : 0 ≤ K)
    (hdiag : ∀ i ∈ s, v ≤ A i i)
    (hdegree : ∀ i ∈ s, (s.filter fun j => j ≠ i ∧ v / 2 < |A i j|).card ≤ d)
    (hsize : Real.log 2 ≤ ((s.card : ℝ) / (d + 1)) *
      gaussianPDFReal 0 1 (Real.sqrt 2 * (K / Real.sqrt v) + 1)) :
    (1 / 4 : ℝ) ≤
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) A).real
        {x | ∃ i ∈ s, K < x i} := by
  classical
  obtain ⟨J, hJs, hpair, hcard⟩ :=
    candidate_exists_large_weakly_correlated_subset s A
      (fun i j => by simpa using (hA.isHermitian.apply j i)) (v / 2) d
      (fun i hi => by
        convert hdegree i hi using 1
        congr 1
        ext j
        simp)
  let e := J.orderEmbOfFin rfl
  have he (i : Fin J.card) : e i ∈ J := J.orderEmbOfFin_mem rfl i
  have hc : (s.card : ℝ) / (d + 1) ≤ (J.card : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < d + 1)).mpr
    exact_mod_cast (by simpa [Nat.mul_comm] using hcard)
  have hsz : Real.log 2 ≤ (J.card : ℝ) *
      gaussianPDFReal 0 1 (Real.sqrt 2 * (K / Real.sqrt v) + 1) :=
    hsize.trans (mul_le_mul_of_nonneg_right hc (gaussianPDFReal_nonneg _ _ _))
  have h := candidate_gaussian_max_ge_quarter_of_variance_floor
    (A.submatrix e e) (hA.submatrix e) hv hK
    (fun i => hdiag (e i) (hJs (he i)))
    (fun i j hij => hpair (he i) (he j) (e.injective.ne hij)) hsz
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin J.card) | ∃ i, K < x i} := by
    simp only [setOf_exists]
    exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (by fun_prop)
  rw [← (candidate_measurePreserving_gaussian_coordinates hA e).measureReal_preimage
    hm.nullMeasurableSet] at h
  refine h.trans (measureReal_mono ?_)
  rintro x ⟨i, hi⟩
  exact ⟨e i, hJs (he i), hi⟩




theorem candidate_integral_gaussian_selected_ge_quarter_of_bad_degree
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (Q : Measure Ω) [IsProbabilityMeasure Q]
    (A : Ω → Matrix (Fin N) (Fin N) ℝ) (hA : Measurable A)
    (hpos : ∀ ω, (A ω).PosSemidef)
    (s : Ω → Finset (Fin N)) (hs : ∀ i, MeasurableSet {ω | i ∈ s ω})
    (G : Set Ω) (hG : MeasurableSet G) (d : Ω → ℕ) (v : Ω → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hv : ∀ ω ∈ G, 0 < v ω)
    (hdiag : ∀ ω ∈ G, ∀ i ∈ s ω, v ω ≤ A ω i i)
    (hdegree : ∀ ω ∈ G, ∀ i ∈ s ω,
      ((s ω).filter fun j => j ≠ i ∧ v ω / 2 < |A ω i j|).card ≤ d ω)
    (hsize : ∀ ω ∈ G, Real.log 2 ≤ ((s ω).card : ℝ) / (d ω + 1) *
      gaussianPDFReal 0 1 (Real.sqrt 2 * (K / Real.sqrt (v ω)) + 1)) :
    Q.real G / 4 ≤ ∫ ω,
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) (A ω)).real
        {x | ∃ i ∈ s ω, K < |x i|} ∂Q := by
  have hi := candidate_integrable_gaussian_selected_probability Q hA hpos s hs K
  have hbound : ∀ ω, G.indicator (fun _ => (1 / 4 : ℝ)) ω ≤
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) (A ω)).real
        {x | ∃ i ∈ s ω, K < |x i|} := by
    intro ω
    by_cases hω : ω ∈ G
    · rw [indicator_of_mem hω]
      have h := candidate_gaussian_selected_max_ge_quarter_of_bad_degree
        (A ω) (hpos ω) (s ω) (d ω) (hv ω hω) hK
        (hdiag ω hω) (hdegree ω hω) (hsize ω hω)
      refine h.trans (measureReal_mono ?_)
      rintro x ⟨i, his, hxi⟩
      exact ⟨i, his, hxi.trans_le (le_abs_self _)⟩
    · rw [indicator_of_notMem hω]
      exact measureReal_nonneg
  have h := integral_mono ((integrable_const (1 / 4 : ℝ)).indicator hG) hi hbound
  simpa [integral_indicator_const _ hG, smul_eq_mul, div_eq_mul_inv] using h

end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperRankinNormalizer.lean.
section

open Finset
open scoped BigOperators

namespace Erdos
namespace Problem1144

noncomputable section










private theorem exp_neg_two_mul_le_one_sub
    {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hpos : 0 < 1 - x := by linarith
  rw [← Real.le_log_iff_exp_le hpos]
  calc
    -2 * x ≤ -x / (1 - x) := by
      rw [le_div_iff₀ hpos]
      nlinarith
    _ = 1 - (1 - x)⁻¹ := by
      field_simp [hpos.ne']
      ring
    _ ≤ Real.log (1 - x) := Real.one_sub_inv_le_log_of_pos hpos

private theorem one_sub_rpow_neg_le_mul_log
    {p a : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) :
    1 - p ^ (-a) ≤ a * Real.log p := by
  have hpPos : 0 < p := zero_lt_one.trans_le hp
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hp
  have hexp := Real.add_one_le_exp (-a * Real.log p)
  have hrpow : p ^ (-a) = Real.exp (-a * Real.log p) := by
    rw [Real.rpow_def_of_pos hpPos]
    congr 1
    ring
  rw [← hrpow] at hexp
  linarith



theorem mul_exp_neg_rankinCost_le_harperRankinEulerNormalizer
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) :
    (1 + (p : ℝ)⁻¹) *
        Real.exp (-2 * a * (Real.log (p : ℝ) / (p : ℝ))) ≤
      harperRankinEulerNormalizer p a := by
  let u : ℝ := (p : ℝ)⁻¹
  let q : ℝ := (p : ℝ) ^ (-a)
  let x : ℝ := u * (1 - q)
  have hpTwo : 2 ≤ p := hp.two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hpTwo
  have hpPos : (0 : ℝ) < p := by positivity
  have hpOne : (1 : ℝ) ≤ p := by linarith
  have hu : 0 ≤ u := by dsimp only [u]; positivity
  have huHalf : u ≤ 1 / 2 := by
    dsimp only [u]
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ hpPos (by norm_num)).2 hpR
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hqOne : q ≤ 1 := by
    dsimp only [q]
    exact (Real.rpow_le_one_iff_of_pos hpPos).2
      (Or.inl ⟨hpOne, neg_nonpos.mpr ha⟩)
  have hx : 0 ≤ x := by
    dsimp only [x]
    exact mul_nonneg hu (sub_nonneg.mpr hqOne)
  have hxHalf : x ≤ 1 / 2 := by
    have hsub : 1 - q ≤ 1 := by linarith
    exact (mul_le_of_le_one_right hu hsub).trans huHalf
  have hxCost : x ≤ a * (Real.log (p : ℝ) / (p : ℝ)) := by
    have hloss := one_sub_rpow_neg_le_mul_log hpOne ha
    dsimp only [x, u, q]
    rw [div_eq_mul_inv]
    calc
      (p : ℝ)⁻¹ * (1 - (p : ℝ) ^ (-a)) ≤
          (p : ℝ)⁻¹ * (a * Real.log (p : ℝ)) :=
        mul_le_mul_of_nonneg_left hloss hu
      _ = a * (Real.log (p : ℝ) * (p : ℝ)⁻¹) := by ring
  have hExpCost :
      Real.exp (-2 * a * (Real.log (p : ℝ) / (p : ℝ))) ≤
        Real.exp (-2 * x) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hExpX := exp_neg_two_mul_le_one_sub hx hxHalf
  have hfac : 0 ≤ 1 + u := by positivity
  have hmain :
      (1 + u) *
          Real.exp (-2 * a * (Real.log (p : ℝ) / (p : ℝ))) ≤
        (1 + u) * (1 - x) :=
    mul_le_mul_of_nonneg_left (hExpCost.trans hExpX) hfac
  have hlast : (1 + u) * (1 - x) ≤ 1 + u * q := by
    have hsquare : 0 ≤ u ^ 2 * (1 - q) := mul_nonneg (sq_nonneg u) (by linarith)
    dsimp only [x]
    nlinarith
  have hnormalizer : harperRankinEulerNormalizer p a = 1 + u * q := by
    unfold harperRankinEulerNormalizer
    rw [harperRankinEulerRadius_sq_eq_inv_mul_rpow_neg hp.pos a]
  rw [hnormalizer]
  simpa only [u, q] using hmain.trans hlast



theorem primeEnergyNormalizer_mul_exp_rankinLoss_le
    (y : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Problem520.primeEnergyNormalizer y *
        Real.exp (-2 * a * Problem520.weightedPrimeReciprocalPrefix y) ≤
      harperRankinPrimeEnergyNormalizer y a := by
  classical
  let P : Finset ℕ := (y + 1).primesBelow
  have hlocal (p : ℕ) (hp : p ∈ P) :
      (1 + (p : ℝ)⁻¹) *
          Real.exp (-2 * a * (Real.log (p : ℝ) / (p : ℝ))) ≤
        harperRankinEulerNormalizer p a :=
    mul_exp_neg_rankinCost_le_harperRankinEulerNormalizer
      (Nat.prime_of_mem_primesBelow hp) ha
  have hprod := Finset.prod_le_prod₀
    (fun p hp ↦ mul_nonneg (by positivity) (Real.exp_pos _).le)
    hlocal
  unfold Problem520.primeEnergyNormalizer
    Problem520.weightedPrimeReciprocalPrefix
    harperRankinPrimeEnergyNormalizer
  change
    (∏ p ∈ P, (1 + (p : ℝ)⁻¹)) *
        Real.exp (-2 * a * ∑ p ∈ P,
          Real.log (p : ℝ) / (p : ℝ)) ≤
      ∏ p ∈ P, harperRankinEulerNormalizer p a
  calc
    (∏ p ∈ P, (1 + (p : ℝ)⁻¹)) *
          Real.exp (-2 * a * ∑ p ∈ P,
            Real.log (p : ℝ) / (p : ℝ)) =
        ∏ p ∈ P,
          ((1 + (p : ℝ)⁻¹) *
            Real.exp (-2 * a * (Real.log (p : ℝ) / (p : ℝ)))) := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      congr 2
      rw [← Finset.mul_sum]
    _ ≤ _ := hprod




theorem exp_rankinNormalizerConstant_mul_log_le
    {V : ℝ} (hV : 0 ≤ V) {y : ℕ} (hy : 4 ≤ y) :
    ((1 / 2 : ℝ) *
        Real.exp (-8 * V *
          (1 + (Real.log 4 + 4) / Real.log 4))) *
        Real.log (y : ℝ) ≤
      harperRankinPrimeEnergyNormalizer y
        (4 * V / Real.log (y : ℝ)) := by
  have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hlog4y : Real.log (4 : ℝ) ≤ Real.log (y : ℝ) := by
    exact Real.log_le_log (by norm_num : (0 : ℝ) < 4)
      (by exact_mod_cast hy)
  let a : ℝ := 4 * V / Real.log (y : ℝ)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hweighted := Problem520.weightedPrimeReciprocalPrefix_le_log_add_const
    (show 1 ≤ y by omega)
  have hcost :
      2 * a * Problem520.weightedPrimeReciprocalPrefix y ≤
        8 * V * (1 + (Real.log 4 + 4) / Real.log 4) := by
    have hconst : 0 ≤ Real.log 4 + 4 := by positivity
    have hinv : (Real.log (y : ℝ))⁻¹ ≤ (Real.log 4)⁻¹ := by
      exact (inv_le_inv₀ hlog hlog4).2 hlog4y
    have hratio :
        (Real.log (y : ℝ) + (Real.log 4 + 4)) /
            Real.log (y : ℝ) ≤
          1 + (Real.log 4 + 4) / Real.log 4 := by
      rw [add_div, div_self hlog.ne']
      gcongr
    dsimp only [a]
    calc
      2 * (4 * V / Real.log (y : ℝ)) *
          Problem520.weightedPrimeReciprocalPrefix y ≤
        2 * (4 * V / Real.log (y : ℝ)) *
          (Real.log (y : ℝ) + (Real.log 4 + 4)) := by
            gcongr
      _ = 8 * V *
          ((Real.log (y : ℝ) + (Real.log 4 + 4)) /
            Real.log (y : ℝ)) := by ring
      _ ≤ 8 * V *
          (1 + (Real.log 4 + 4) / Real.log 4) := by gcongr
  have hexp :
      Real.exp (-8 * V * (1 + (Real.log 4 + 4) / Real.log 4)) ≤
        Real.exp (-2 * a * Problem520.weightedPrimeReciprocalPrefix y) := by
    exact Real.exp_le_exp.mpr (by linarith)
  have hcritical := Problem520.half_mul_log_le_primeEnergyNormalizer
    (show 2 ≤ y by omega)
  have hloss := primeEnergyNormalizer_mul_exp_rankinLoss_le y ha
  calc
    ((1 / 2 : ℝ) *
          Real.exp (-8 * V * (1 + (Real.log 4 + 4) / Real.log 4))) *
        Real.log (y : ℝ) =
      ((1 / 2 : ℝ) * Real.log (y : ℝ)) *
        Real.exp (-8 * V * (1 + (Real.log 4 + 4) / Real.log 4)) := by ring
    _ ≤ Problem520.primeEnergyNormalizer y *
        Real.exp (-8 * V * (1 + (Real.log 4 + 4) / Real.log 4)) := by
      gcongr
    _ ≤ Problem520.primeEnergyNormalizer y *
        Real.exp (-2 * a * Problem520.weightedPrimeReciprocalPrefix y) := by
      exact mul_le_mul_of_nonneg_left hexp
        (Problem520.primeEnergyNormalizer_pos y).le
    _ ≤ harperRankinPrimeEnergyNormalizer y a := hloss


end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCompleteFiniteParseval.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace Erdos
namespace Problem1144














noncomputable def harperCompleteCoefficientHom
    (omega : Omega) (t : ℝ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else
    ((f omega n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * Complex.I)
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    have hmPos : 0 < m := Nat.pos_of_ne_zero hm
    have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    have hmR : (0 : ℝ) < m := by exact_mod_cast hmPos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnPos
    simp only [hm, hn, mul_eq_zero, or_false, if_false]
    rw [f_mul_of_ne_zero omega hm hn, Nat.cast_mul,
      Real.sqrt_mul hmR.le, Real.log_mul hmR.ne' hnR.ne']
    rw [show
      ((-(t * (Real.log (m : ℝ) + Real.log (n : ℝ))) : ℝ) : ℂ) *
          Complex.I =
        (((-(t * Real.log (m : ℝ)) : ℝ) : ℂ) * Complex.I) +
          (((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * Complex.I) by
      push_cast
      ring]
    rw [Complex.exp_add]
    have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.2 hmR).ne'
    have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hnR).ne'
    push_cast
    field_simp

theorem harperCompleteCoefficientHom_apply_prime
    (omega : Omega) {p : ℕ} (hp : p.Prime) (t : ℝ) :
    harperCompleteCoefficientHom omega t p =
      Problem520.harperComplexPrimeTerm omega p t := by
  change (if p = 0 then 0 else
    ((f omega p / Real.sqrt (p : ℝ) : ℝ) : ℂ) *
      Complex.exp ((-(t * Real.log (p : ℝ)) : ℝ) * Complex.I)) = _
  rw [if_neg hp.ne_zero]
  rw [f_prime omega hp, eps_eq_problem520_epsilon]
  rfl

theorem norm_harperCompleteCoefficientHom_of_pos
    (omega : Omega) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖harperCompleteCoefficientHom omega t n‖ =
      (Real.sqrt (n : ℝ))⁻¹ := by
  change ‖(if n = 0 then 0 else
    ((f omega n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * Complex.I))‖ = _
  rw [if_neg hn.ne', norm_mul,
    Complex.norm_exp_ofReal_mul_I]
  simp only [mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_div, abs_f, abs_of_pos (Real.sqrt_pos.2 (by exact_mod_cast hn))]
  simp


noncomputable def harperCompleteEulerProduct
    (y : ℕ) (omega : Omega) (t : ℝ) : ℂ :=
  ∏ p ∈ (y + 1).primesBelow,
    (1 - Problem520.harperComplexPrimeTerm omega p t)⁻¹

theorem harperCompleteEulerDensity_eq_normSq_product
    (y : ℕ) (omega : Omega) (t : ℝ) :
    harperCompleteEulerDensity y omega t =
      Complex.normSq (harperCompleteEulerProduct y omega t) := by
  classical
  unfold harperCompleteEulerDensity harperCompleteEulerFactor
    harperCompleteEulerProduct
  rw [map_prod]



theorem summable_and_hasSum_harperCompleteCoefficientHom_smooth
    (y : ℕ) (omega : Omega) (t : ℝ) :
    Summable (fun m : (y + 1).smoothNumbers ↦
        ‖harperCompleteCoefficientHom omega t m‖) ∧
      HasSum (fun m : (y + 1).smoothNumbers ↦
        harperCompleteCoefficientHom omega t m)
        (harperCompleteEulerProduct y omega t) := by
  have hprime : ∀ {p : ℕ}, p.Prime →
      ‖harperCompleteCoefficientHom omega t p‖ < 1 := by
    intro p hp
    rw [harperCompleteCoefficientHom_apply_prime omega hp t,
      Problem520.norm_harperComplexPrimeTerm omega hp.pos t]
    have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hsqrt : (1 : ℝ) < Real.sqrt (p : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      simpa using hpR
    exact (inv_lt_one₀ (Real.sqrt_pos.2 (by positivity))).2 hsqrt
  have h :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := (harperCompleteCoefficientHom omega t).toMonoidHom) hprime (y + 1)
  constructor
  · simpa using h.1
  · have hproduct :
        (∏ p ∈ (y + 1).primesBelow,
          (1 - (harperCompleteCoefficientHom omega t).toMonoidHom p)⁻¹) =
            harperCompleteEulerProduct y omega t := by
        unfold harperCompleteEulerProduct
        apply Finset.prod_congr rfl
        intro p hp
        change (1 - harperCompleteCoefficientHom omega t p)⁻¹ = _
        rw [harperCompleteCoefficientHom_apply_prime omega
          (Nat.prime_of_mem_primesBelow hp) t]
    rw [← hproduct]
    simpa using h.2


noncomputable def completeSmoothSupport (y M : ℕ) : Finset ℕ :=
  by
    classical
    exact (Finset.Icc 1 M).filter (fun n ↦ IsXSmooth y n)

theorem mem_completeSmoothSupport {y M n : ℕ} :
    n ∈ completeSmoothSupport y M ↔
      1 ≤ n ∧ n ≤ M ∧ IsXSmooth y n := by
  classical
  rw [completeSmoothSupport, Finset.mem_filter, Finset.mem_Icc]
  aesop

theorem mem_smoothNumbers_succ_iff_isXSmooth
    {y n : ℕ} (hn : n ≠ 0) :
    n ∈ (y + 1).smoothNumbers ↔ IsXSmooth y n := by
  constructor
  · intro hsmooth p hp
    have hpBelow := Nat.primeFactors_subset_of_mem_smoothNumbers hsmooth hp
    exact Nat.le_of_lt_succ (Nat.mem_primesBelow.mp hpBelow).1
  · intro hsmooth
    apply Nat.mem_smoothNumbers_of_primeFactors_subset hn
    intro p hp
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (hsmooth p hp)




noncomputable def harperCompleteFiniteDirichletPolynomial
    (y M : ℕ) (omega : Omega) (t : ℝ) : ℂ :=
  ∑ n ∈ completeSmoothSupport y M,
    ((f omega n / Real.sqrt (n : ℝ) : ℝ) : ℂ) *
      Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * Complex.I)



noncomputable def harperCompleteFiniteCosineDensity
    (y M : ℕ) (omega : Omega) (t : ℝ) : ℝ :=
  ∑ n ∈ completeSmoothSupport y M,
    ∑ m ∈ completeSmoothSupport y M,
      (f omega n * f omega m /
          (Real.sqrt (n : ℝ) * Real.sqrt (m : ℝ))) *
        Real.cos
          (t * (Real.log (n : ℝ) - Real.log (m : ℝ)))



noncomputable def harperCompleteFiniteMaxEnergy
    (y M : ℕ) (omega : Omega) : ℝ :=
  ∑ n ∈ completeSmoothSupport y M,
    ∑ m ∈ completeSmoothSupport y M,
      f omega n * f omega m / max (n : ℝ) (m : ℝ)

theorem harperCompleteFiniteDirichletPolynomial_eq_sum_coefficientHom
    (y M : ℕ) (omega : Omega) (t : ℝ) :
    harperCompleteFiniteDirichletPolynomial y M omega t =
      ∑ n ∈ completeSmoothSupport y M,
        harperCompleteCoefficientHom omega t n := by
  classical
  unfold harperCompleteFiniteDirichletPolynomial
  apply Finset.sum_congr rfl
  intro n hn
  have hnPos : 0 < n :=
    lt_of_lt_of_le Nat.zero_lt_one (mem_completeSmoothSupport.mp hn).1
  change _ = if n = 0 then 0 else _
  rw [if_neg hnPos.ne']


noncomputable def harperCompleteCoefficientSeries
    (y : ℕ) (omega : Omega) (t : ℝ) (n : ℕ) : ℂ :=
  if n ∈ (y + 1).smoothNumbers then
    harperCompleteCoefficientHom omega t n else 0

theorem norm_harperCompleteCoefficientSeries_independent_vertical
    (y : ℕ) (omega : Omega) (t s : ℝ) (n : ℕ) :
    ‖harperCompleteCoefficientSeries y omega t n‖ =
      ‖harperCompleteCoefficientSeries y omega s n‖ := by
  unfold harperCompleteCoefficientSeries
  split_ifs with hsmooth
  · have hn : 0 < n := Nat.pos_of_ne_zero
      (Nat.ne_zero_of_mem_smoothNumbers hsmooth)
    rw [norm_harperCompleteCoefficientHom_of_pos omega t hn,
      norm_harperCompleteCoefficientHom_of_pos omega s hn]
  · rfl

theorem hasSum_harperCompleteCoefficientSeries
    (y : ℕ) (omega : Omega) (t : ℝ) :
    HasSum (harperCompleteCoefficientSeries y omega t)
      (harperCompleteEulerProduct y omega t) := by
  let g : (y + 1).smoothNumbers → ℕ := fun m ↦ m.1
  have hg : Function.Injective g := by
    intro a b hab
    exact Subtype.ext hab
  have hout : ∀ n ∉ Set.range g,
      harperCompleteCoefficientSeries y omega t n = 0 := by
    intro n hnRange
    unfold harperCompleteCoefficientSeries
    split_ifs with hsmooth
    · exact False.elim (hnRange ⟨⟨n, hsmooth⟩, rfl⟩)
    · rfl
  have hsub :=
    (summable_and_hasSum_harperCompleteCoefficientHom_smooth
      y omega t).2
  apply (hg.hasSum_iff hout).mp
  apply hsub.congr_fun
  intro m
  simp [g, harperCompleteCoefficientSeries, m.property]

theorem sum_range_harperCompleteCoefficientSeries_eq_polynomial
    (y M : ℕ) (omega : Omega) (t : ℝ) :
    (∑ n ∈ Finset.range (M + 1),
      harperCompleteCoefficientSeries y omega t n) =
        harperCompleteFiniteDirichletPolynomial y M omega t := by
  classical
  rw [harperCompleteFiniteDirichletPolynomial_eq_sum_coefficientHom]
  unfold harperCompleteCoefficientSeries
  rw [← Finset.sum_filter]
  congr 1
  ext n
  rw [Finset.mem_filter, Finset.mem_range,
    mem_completeSmoothSupport]
  constructor
  · rintro ⟨hnM, hsmooth⟩
    have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers hsmooth
    exact ⟨Nat.one_le_iff_ne_zero.mpr hn0, Nat.le_of_lt_succ hnM,
      (mem_smoothNumbers_succ_iff_isXSmooth hn0).mp hsmooth⟩
  · rintro ⟨hn1, hnM, hsmooth⟩
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn1
    exact ⟨Nat.lt_succ_of_le hnM,
      (mem_smoothNumbers_succ_iff_isXSmooth hn0).mpr hsmooth⟩



theorem tendsto_harperCompleteFiniteDirichletPolynomial
    (y : ℕ) (omega : Omega) (t : ℝ) :
    Filter.Tendsto
      (fun M ↦ harperCompleteFiniteDirichletPolynomial y M omega t)
      Filter.atTop (nhds (harperCompleteEulerProduct y omega t)) := by
  have h := (hasSum_harperCompleteCoefficientSeries y omega t).tendsto_sum_nat
  have hshift := h.comp (Filter.tendsto_add_atTop_nat 1)
  apply hshift.congr
  intro M
  exact sum_range_harperCompleteCoefficientSeries_eq_polynomial
    y M omega t

theorem summable_norm_harperCompleteCoefficientSeries
    (y : ℕ) (omega : Omega) (t : ℝ) :
    Summable (fun n : ℕ ↦
      ‖harperCompleteCoefficientSeries y omega t n‖) := by
  let g : (y + 1).smoothNumbers → ℕ := fun m ↦ m.1
  have hg : Function.Injective g := by
    intro a b hab
    exact Subtype.ext hab
  let F : ℕ → ℝ := fun n ↦
    ‖harperCompleteCoefficientSeries y omega t n‖
  have hout : ∀ n ∉ Set.range g, F n = 0 := by
    intro n hnRange
    unfold F harperCompleteCoefficientSeries
    split_ifs with hsmooth
    · exact False.elim (hnRange ⟨⟨n, hsmooth⟩, rfl⟩)
    · simp
  have hsub :=
    (summable_and_hasSum_harperCompleteCoefficientHom_smooth
      y omega t).1
  have hsubHas : HasSum
      (fun m : (y + 1).smoothNumbers ↦
        ‖harperCompleteCoefficientHom omega t m‖)
      (∑' m : (y + 1).smoothNumbers,
        ‖harperCompleteCoefficientHom omega t m‖) := hsub.hasSum
  have hcomp : HasSum (F ∘ g)
      (∑' m : (y + 1).smoothNumbers,
        ‖harperCompleteCoefficientHom omega t m‖) := by
    apply hsubHas.congr_fun
    intro m
    simp [F, g, harperCompleteCoefficientSeries, m.property]
  exact ((hg.hasSum_iff hout).mp hcomp).summable



theorem norm_harperCompleteFiniteDirichletPolynomial_le_tsum
    (y M : ℕ) (omega : Omega) (t : ℝ) :
    ‖harperCompleteFiniteDirichletPolynomial y M omega t‖ ≤
      ∑' n : ℕ, ‖harperCompleteCoefficientSeries y omega t n‖ := by
  rw [← sum_range_harperCompleteCoefficientSeries_eq_polynomial]
  exact (norm_sum_le _ _).trans
    ((summable_norm_harperCompleteCoefficientSeries y omega t).sum_le_tsum
      (Finset.range (M + 1)) (fun n hn ↦ norm_nonneg _))


noncomputable def harperCompleteAbsoluteCoefficientSum
    (y : ℕ) (omega : Omega) : ℝ :=
  ∑' n : ℕ, ‖harperCompleteCoefficientSeries y omega 0 n‖

theorem tsum_norm_harperCompleteCoefficientSeries_eq_absoluteSum
    (y : ℕ) (omega : Omega) (t : ℝ) :
    (∑' n : ℕ, ‖harperCompleteCoefficientSeries y omega t n‖) =
      harperCompleteAbsoluteCoefficientSum y omega := by
  unfold harperCompleteAbsoluteCoefficientSum
  apply tsum_congr
  intro n
  exact norm_harperCompleteCoefficientSeries_independent_vertical
    y omega t 0 n

theorem harperCompleteAbsoluteCoefficientSum_nonneg
    (y : ℕ) (omega : Omega) :
    0 ≤ harperCompleteAbsoluteCoefficientSum y omega := by
  unfold harperCompleteAbsoluteCoefficientSum
  exact tsum_nonneg fun n ↦ norm_nonneg _

theorem norm_harperCompleteFiniteDirichletPolynomial_le_absoluteSum
    (y M : ℕ) (omega : Omega) (t : ℝ) :
    ‖harperCompleteFiniteDirichletPolynomial y M omega t‖ ≤
      harperCompleteAbsoluteCoefficientSum y omega := by
  rw [← tsum_norm_harperCompleteCoefficientSeries_eq_absoluteSum y omega t]
  exact norm_harperCompleteFiniteDirichletPolynomial_le_tsum y M omega t



noncomputable def harperCompleteFiniteEndpointWeight (M N : ℕ) : ℝ :=
  (1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ)) +
    if N = M then 1 / ((M + 1 : ℕ) : ℝ) else 0

theorem harperCompleteFiniteEndpointWeight_nonneg
    {M N : ℕ} (hN : 1 ≤ N) (_hNM : N ≤ M) :
    0 ≤ harperCompleteFiniteEndpointWeight M N := by
  unfold harperCompleteFiniteEndpointWeight
  apply add_nonneg
  · apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le
    · exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    · exact_mod_cast Nat.le_succ N
  · split_ifs <;> positivity


noncomputable def harperCompleteFiniteEndpointEnergy
    (y M : ℕ) (omega : Omega) : ℝ :=
  ∑ N ∈ Finset.Icc 1 M,
    harperCompleteFiniteEndpointWeight M N * smoothSum omega y N ^ 2




theorem sum_harperCompleteFiniteEndpointWeight_Icc
    (m M : ℕ) (hmM : m ≤ M) :
    (∑ N ∈ Finset.Icc m M,
      harperCompleteFiniteEndpointWeight M N) = 1 / (m : ℝ) := by
  have hset : Finset.Icc m M = Finset.Ico m (M + 1) := by
    ext N
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have htel :
      (∑ N ∈ Finset.Ico m (M + 1),
        (1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ))) =
          1 / (m : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have h := Finset.sum_range_sub'
      (fun i : ℕ ↦ (1 / ((m + i : ℕ) : ℝ))) (M + 1 - m)
    rw [show m + (M + 1 - m) = M + 1 by omega] at h
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero,
      (add_assoc)] using h
  rw [hset]
  unfold harperCompleteFiniteEndpointWeight
  simp_rw [Finset.sum_add_distrib]
  rw [htel]
  have hMmem : M ∈ Finset.Ico m (M + 1) := by simp [hmM]
  simp [hMmem]



theorem smoothSum_eq_sum_completeSmoothSupport_indicator
    (omega : Omega) (y : ℕ) {N M : ℕ} (hNM : N ≤ M) :
    smoothSum omega y N =
      ∑ n ∈ completeSmoothSupport y M,
        if n ≤ N then f omega n else 0 := by
  classical
  have hsupport :
      completeSmoothSupport y N =
        (completeSmoothSupport y M).filter (fun n ↦ n ≤ N) := by
    ext n
    simp only [mem_completeSmoothSupport, Finset.mem_filter]
    constructor
    · rintro ⟨hn1, hnN, hsmooth⟩
      exact ⟨⟨hn1, hnN.trans hNM, hsmooth⟩, hnN⟩
    · rintro ⟨⟨hn1, hnM, hsmooth⟩, hnN⟩
      exact ⟨hn1, hnN, hsmooth⟩
  change (∑ n ∈ completeSmoothSupport y N, f omega n) = _
  rw [hsupport, Finset.sum_filter]



theorem smoothSum_sq_eq_sum_completeSmoothSupport_maxIndicator
    (omega : Omega) (y : ℕ) {N M : ℕ} (hNM : N ≤ M) :
    smoothSum omega y N ^ 2 =
      ∑ n ∈ completeSmoothSupport y M,
        ∑ m ∈ completeSmoothSupport y M,
          if max n m ≤ N then f omega n * f omega m else 0 := by
  rw [smoothSum_eq_sum_completeSmoothSupport_indicator omega y hNM,
    pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases hnN : n ≤ N <;> by_cases hmN : m ≤ N <;>
    simp [hnN, hmN]

private theorem normSq_sum_real_mul_exp_complete
    {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    Complex.normSq
        (∑ i ∈ s, ((a i : ℝ) : ℂ) *
          Complex.exp ((b i : ℝ) * Complex.I)) =
      ∑ i ∈ s, ∑ j ∈ s,
        a i * a j * Real.cos (b i - b j) := by
  classical
  have hre :
      (∑ i ∈ s, ((a i : ℝ) : ℂ) *
          Complex.exp ((b i : ℝ) * Complex.I)).re =
        ∑ i ∈ s, a i * Real.cos (b i) := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
  have him :
      (∑ i ∈ s, ((a i : ℝ) : ℂ) *
          Complex.exp ((b i : ℝ) * Complex.I)).im =
        ∑ i ∈ s, a i * Real.sin (b i) := by
    simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  rw [Complex.normSq_apply, hre, him]
  calc
    (∑ i ∈ s, a i * Real.cos (b i)) *
          (∑ j ∈ s, a j * Real.cos (b j)) +
        (∑ i ∈ s, a i * Real.sin (b i)) *
          (∑ j ∈ s, a j * Real.sin (b j)) =
        (∑ i ∈ s, ∑ j ∈ s,
          (a i * Real.cos (b i)) * (a j * Real.cos (b j))) +
        (∑ i ∈ s, ∑ j ∈ s,
          (a i * Real.sin (b i)) * (a j * Real.sin (b j))) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    _ = ∑ i ∈ s, ∑ j ∈ s,
          ((a i * Real.cos (b i)) * (a j * Real.cos (b j)) +
            (a i * Real.sin (b i)) * (a j * Real.sin (b j))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_add_distrib]
    _ = ∑ i ∈ s, ∑ j ∈ s,
          a i * a j * Real.cos (b i - b j) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [Real.cos_sub]
      ring



theorem harperCompleteFiniteCosineDensity_eq_normSq
    (y M : ℕ) (omega : Omega) (t : ℝ) :
    harperCompleteFiniteCosineDensity y M omega t =
      Complex.normSq
        (harperCompleteFiniteDirichletPolynomial y M omega t) := by
  classical
  unfold harperCompleteFiniteCosineDensity
    harperCompleteFiniteDirichletPolynomial
  rw [normSq_sum_real_mul_exp_complete]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro m hm
  refine congrArg₂ (fun x y : ℝ => x * y) ?_ ?_
  · ring
  · rw [show
      -(t * Real.log (n : ℝ)) - -(t * Real.log (m : ℝ)) =
        -(t * (Real.log (n : ℝ) - Real.log (m : ℝ))) by ring,
      Real.cos_neg]

theorem harperCompleteFiniteCosineDensity_le_absoluteSum_sq
    (y M : ℕ) (omega : Omega) (t : ℝ) :
    harperCompleteFiniteCosineDensity y M omega t ≤
      harperCompleteAbsoluteCoefficientSum y omega ^ 2 := by
  rw [harperCompleteFiniteCosineDensity_eq_normSq, ← Complex.sq_norm]
  exact (sq_le_sq₀ (norm_nonneg _)
    (harperCompleteAbsoluteCoefficientSum_nonneg y omega)).2
      (norm_harperCompleteFiniteDirichletPolynomial_le_absoluteSum
        y M omega t)

theorem tendsto_harperCompleteFiniteCosineDensity
    (y : ℕ) (omega : Omega) (t : ℝ) :
    Filter.Tendsto
      (fun M ↦ harperCompleteFiniteCosineDensity y M omega t)
      Filter.atTop (nhds (harperCompleteEulerDensity y omega t)) := by
  rw [harperCompleteEulerDensity_eq_normSq_product]
  have h := tendsto_harperCompleteFiniteDirichletPolynomial y omega t
  have hnormSq :=
    Complex.continuous_normSq.continuousAt.tendsto.comp h
  apply hnormSq.congr
  intro M
  exact (harperCompleteFiniteCosineDensity_eq_normSq y M omega t).symm

theorem harperCompleteFiniteCosineDensity_nonneg
    (y M : ℕ) (omega : Omega) (t : ℝ) :
    0 ≤ harperCompleteFiniteCosineDensity y M omega t := by
  rw [harperCompleteFiniteCosineDensity_eq_normSq]
  exact Complex.normSq_nonneg _

theorem continuous_harperCompleteFiniteCosineDensity
    (y M : ℕ) (omega : Omega) :
    Continuous (fun t : ℝ ↦
      harperCompleteFiniteCosineDensity y M omega t) := by
  unfold harperCompleteFiniteCosineDensity
  fun_prop



theorem tendsto_integral_harperCompleteFiniteCosineDensity
    (y : ℕ) (omega : Omega) :
    Filter.Tendsto
      (fun M ↦ ∫ t : ℝ,
        harperCompleteFiniteCosineDensity y M omega t /
          ((1 / 4 : ℝ) + t ^ 2))
      Filter.atTop
      (nhds (∫ t : ℝ,
        harperCompleteEulerDensity y omega t /
          ((1 / 4 : ℝ) + t ^ 2))) := by
  let A : ℝ := harperCompleteAbsoluteCoefficientSum y omega
  let bound : ℝ → ℝ := fun t ↦
    A ^ 2 * (1 / ((1 / 4 : ℝ) + t ^ 2))
  have hboundIntegrable : Integrable bound := by
    have hkernel : Integrable (fun t : ℝ ↦
        1 / ((1 / 4 : ℝ) + t ^ 2)) := by
      simpa only [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num] using
        Problem520.integrable_one_div_harperCauchyKernel
    exact hkernel.const_mul (A ^ 2)
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
  · exact Filter.Eventually.of_forall fun M ↦
      ((continuous_harperCompleteFiniteCosineDensity y M omega).div
        (by fun_prop) (fun t ↦ ne_of_gt (by positivity))).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun M ↦ ae_of_all _ fun t ↦ by
      have hden : 0 < (1 / 4 : ℝ) + t ^ 2 := by positivity
      have hnonneg : 0 ≤ harperCompleteFiniteCosineDensity y M omega t /
          ((1 / 4 : ℝ) + t ^ 2) :=
        div_nonneg
          (harperCompleteFiniteCosineDensity_nonneg y M omega t) hden.le
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      change harperCompleteFiniteCosineDensity y M omega t /
          ((1 / 4 : ℝ) + t ^ 2) ≤
        A ^ 2 * (1 / ((1 / 4 : ℝ) + t ^ 2))
      rw [show A = harperCompleteAbsoluteCoefficientSum y omega by rfl]
      calc
        harperCompleteFiniteCosineDensity y M omega t /
              ((1 / 4 : ℝ) + t ^ 2) ≤
            harperCompleteAbsoluteCoefficientSum y omega ^ 2 /
              ((1 / 4 : ℝ) + t ^ 2) :=
          (div_le_div_iff_of_pos_right hden).2
            (harperCompleteFiniteCosineDensity_le_absoluteSum_sq
              y M omega t)
        _ = harperCompleteAbsoluteCoefficientSum y omega ^ 2 *
              (1 / ((1 / 4 : ℝ) + t ^ 2)) := by ring
  · exact hboundIntegrable
  · exact ae_of_all _ fun t ↦
      (tendsto_harperCompleteFiniteCosineDensity y omega t).div_const
        ((1 / 4 : ℝ) + t ^ 2)


theorem integral_harperCompleteFiniteCosineDensity_div_cauchyKernel
    (y M : ℕ) (omega : Omega) :
    (∫ t : ℝ, harperCompleteFiniteCosineDensity y M omega t /
        ((1 / 4 : ℝ) + t ^ 2)) =
      2 * Real.pi * harperCompleteFiniteMaxEnergy y M omega := by
  classical
  let P := completeSmoothSupport y M
  have hpos (n : ℕ) (hn : n ∈ P) : 0 < (n : ℝ) := by
    have hn1 : 1 ≤ n := (mem_completeSmoothSupport.mp hn).1
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have h := Problem520.integral_finiteDirichletCosineDensity P
    (fun n ↦ f omega n) (fun n ↦ (n : ℝ)) hpos
  simpa only [P, harperCompleteFiniteCosineDensity,
    harperCompleteFiniteMaxEnergy] using h



theorem harperCompleteFiniteEndpointEnergy_eq_maxEnergy
    (y M : ℕ) (omega : Omega) :
    harperCompleteFiniteEndpointEnergy y M omega =
      harperCompleteFiniteMaxEnergy y M omega := by
  classical
  let P := completeSmoothSupport y M
  let T := Finset.Icc 1 M
  unfold harperCompleteFiniteEndpointEnergy
    harperCompleteFiniteMaxEnergy
  change
    (∑ N ∈ T,
      harperCompleteFiniteEndpointWeight M N * smoothSum omega y N ^ 2) =
      ∑ n ∈ P, ∑ m ∈ P,
        f omega n * f omega m / max (n : ℝ) (m : ℝ)
  calc
    (∑ N ∈ T,
        harperCompleteFiniteEndpointWeight M N * smoothSum omega y N ^ 2) =
        ∑ N ∈ T, harperCompleteFiniteEndpointWeight M N *
          ∑ n ∈ P, ∑ m ∈ P,
            if max n m ≤ N then f omega n * f omega m else 0 := by
      apply Finset.sum_congr rfl
      intro N hN
      rw [smoothSum_sq_eq_sum_completeSmoothSupport_maxIndicator
        omega y (Finset.mem_Icc.mp hN).2]
    _ = ∑ n ∈ P, ∑ m ∈ P, ∑ N ∈ T,
          harperCompleteFiniteEndpointWeight M N *
            (if max n m ≤ N then f omega n * f omega m else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.sum_comm]
    _ = ∑ n ∈ P, ∑ m ∈ P,
          (f omega n * f omega m) *
            ∑ N ∈ T,
              if max n m ≤ N then
                harperCompleteFiniteEndpointWeight M N else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro N hN
      by_cases hmax : max n m ≤ N <;> simp [hmax] <;> ring
    _ = ∑ n ∈ P, ∑ m ∈ P,
          f omega n * f omega m / max (n : ℝ) (m : ℝ) := by
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro m hm
      have hnData := mem_completeSmoothSupport.mp hn
      have hmData := mem_completeSmoothSupport.mp hm
      have hmaxOne : 1 ≤ max n m := le_max_of_le_left hnData.1
      have hmaxM : max n m ≤ M := max_le hnData.2.1 hmData.2.1
      have hfilter :
          T.filter (fun N ↦ max n m ≤ N) = Finset.Icc (max n m) M := by
        ext N
        simp only [T, Finset.mem_filter, Finset.mem_Icc]
        omega
      have htail :
          (∑ N ∈ T,
            if max n m ≤ N then
              harperCompleteFiniteEndpointWeight M N else 0) =
            1 / ((max n m : ℕ) : ℝ) := by
        rw [← Finset.sum_filter, hfilter,
          sum_harperCompleteFiniteEndpointWeight_Icc (max n m) M hmaxM]
      rw [htail]
      simp only [Nat.cast_max]
      ring


theorem integral_harperCompleteFiniteCosineDensity_eq_endpointEnergy
    (y M : ℕ) (omega : Omega) :
    (∫ t : ℝ, harperCompleteFiniteCosineDensity y M omega t /
        ((1 / 4 : ℝ) + t ^ 2)) =
      2 * Real.pi * harperCompleteFiniteEndpointEnergy y M omega := by
  rw [integral_harperCompleteFiniteCosineDensity_div_cauchyKernel,
    harperCompleteFiniteEndpointEnergy_eq_maxEnergy]



noncomputable def harperCompleteSmoothEnergy
    (y : ℕ) (omega : Omega) : ℝ :=
  (∫ t : ℝ, harperCompleteEulerDensity y omega t /
      ((1 / 4 : ℝ) + t ^ 2)) / (2 * Real.pi)

theorem tendsto_harperCompleteFiniteEndpointEnergy
    (y : ℕ) (omega : Omega) :
    Filter.Tendsto
      (fun M ↦ harperCompleteFiniteEndpointEnergy y M omega)
      Filter.atTop (nhds (harperCompleteSmoothEnergy y omega)) := by
  have h := (tendsto_integral_harperCompleteFiniteCosineDensity y omega).div_const
    (2 * Real.pi)
  unfold harperCompleteSmoothEnergy
  apply h.congr
  intro M
  rw [integral_harperCompleteFiniteCosineDensity_eq_endpointEnergy]
  field_simp [Real.pi_ne_zero]





theorem exists_completeFiniteEndpointEnergy_gt_of_lt_smoothEnergy
    (y : ℕ) (omega : Omega) {B : ℝ}
    (hB : B < harperCompleteSmoothEnergy y omega) :
    ∃ M : ℕ, B < harperCompleteFiniteEndpointEnergy y M omega := by
  exact ((tendsto_harperCompleteFiniteEndpointEnergy y omega).eventually
    (eventually_gt_nhds hB)).exists


theorem harperCompleteCauchyEnergy_eq_smoothEnergy
    (y : ℕ) (omega : Omega) :
    harperCompleteCauchyEnergy y omega =
      2 * Real.pi * harperCompleteSmoothEnergy y omega /
        Real.log (y : ℝ) := by
  unfold harperCompleteCauchyEnergy harperCompleteSmoothEnergy
  field_simp [Real.pi_ne_zero]
  ring



theorem exists_harperCompleteSmoothEnergy_fixedProbability_unconditional :
    ∃ delta : ℝ, 0 < delta ∧ ∃ c : ℝ, 0 < c ∧ ∃ start : ℕ,
      ∀ n : ℕ,
        delta ≤ Problem520.μ.real
          {omega |
            c * harperInitialCriticalScale
                (Problem520.harperBlockEndpoint (start + n)) *
                Real.log
                  (Problem520.harperBlockEndpoint (start + n) : ℝ) ≤
              harperCompleteSmoothEnergy
                (Problem520.harperBlockEndpoint (start + n)) omega} := by
  obtain ⟨delta, hdelta, c, hc, start, henergy⟩ :=
    exists_harperCompleteCauchyEnergy_fixedProbability_unconditional
  let c' : ℝ := c / (2 * Real.pi)
  refine ⟨delta, hdelta, c', div_pos hc (mul_pos (by norm_num) Real.pi_pos),
    start, ?_⟩
  intro n
  let y : ℕ := Problem520.harperBlockEndpoint (start + n)
  have hy : 1 < y := by
    have := Problem520.harperBlockEndpoint_ge_sixteen (start + n)
    omega
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast hy)
  have htwoPi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hsubset :
      {omega |
        c * harperInitialCriticalScale y ≤
          harperCompleteCauchyEnergy y omega} ⊆
      {omega |
        c' * harperInitialCriticalScale y * Real.log (y : ℝ) ≤
          harperCompleteSmoothEnergy y omega} := by
    intro omega homega
    change c * harperInitialCriticalScale y ≤
      harperCompleteCauchyEnergy y omega at homega
    change c' * harperInitialCriticalScale y * Real.log (y : ℝ) ≤
      harperCompleteSmoothEnergy y omega
    rw [harperCompleteCauchyEnergy_eq_smoothEnergy] at homega
    calc
      c' * harperInitialCriticalScale y * Real.log (y : ℝ) =
          (c * harperInitialCriticalScale y) * Real.log (y : ℝ) /
            (2 * Real.pi) := by
        dsimp only [c']
        ring
      _ ≤ (2 * Real.pi * harperCompleteSmoothEnergy y omega /
            Real.log (y : ℝ)) * Real.log (y : ℝ) /
              (2 * Real.pi) := by
        gcongr
      _ = harperCompleteSmoothEnergy y omega := by
        field_simp [hlog.ne', htwoPi.ne']
  change delta ≤ Problem520.μ.real
    {omega |
      c' * harperInitialCriticalScale y * Real.log (y : ℝ) ≤
        harperCompleteSmoothEnergy y omega}
  exact (henergy n).trans (measureReal_mono hsubset)




theorem card_mul_completeFiniteEndpointEnergy_le_sum_middleScreenWorld
    (omega : Omega) {Y X M : ℕ} (hYX : Y ≤ X) (hM : M < Y ^ 2) :
    ((2 ^ (middlePrimeCoordinates Y X).card : ℕ) : ℝ) *
        harperCompleteFiniteEndpointEnergy Y M omega ≤
      ∑ eta : MiddleScreenWorld (middlePrimeCoordinates Y X),
        harperCompleteFiniteEndpointEnergy X M
          (middleScreenOverwrite
            (middlePrimeCoordinates Y X) eta omega) := by
  have hweight : ∀ N ∈ Finset.Icc 1 M,
      0 ≤ harperCompleteFiniteEndpointWeight M N := by
    intro N hN
    exact harperCompleteFiniteEndpointWeight_nonneg
      (Finset.mem_Icc.mp hN).1 (Finset.mem_Icc.mp hN).2
  have hsubsquare : ∀ N ∈ Finset.Icc 1 M, N < Y ^ 2 := by
    intro N hN
    exact (Finset.mem_Icc.mp hN).2.trans_lt hM
  simpa only [harperCompleteFiniteEndpointEnergy] using
    card_mul_sum_weight_mul_smoothSum_sq_le_sum_middleScreenWorld
      omega hYX (Finset.Icc 1 M)
        (harperCompleteFiniteEndpointWeight M) hweight hsubsquare




theorem card_mul_completeFiniteMaxEnergy_le_sum_middleScreenWorld
    (omega : Omega) {Y X M : ℕ} (hYX : Y ≤ X) (hM : M < Y ^ 2) :
    ((2 ^ (middlePrimeCoordinates Y X).card : ℕ) : ℝ) *
        harperCompleteFiniteMaxEnergy Y M omega ≤
      ∑ eta : MiddleScreenWorld (middlePrimeCoordinates Y X),
        harperCompleteFiniteMaxEnergy X M
          (middleScreenOverwrite
            (middlePrimeCoordinates Y X) eta omega) := by
  simpa only [← harperCompleteFiniteEndpointEnergy_eq_maxEnergy] using
    card_mul_completeFiniteEndpointEnergy_le_sum_middleScreenWorld
      omega hYX hM

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateSpectralLimit.lean.
section

open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal

namespace Erdos.Problem1144

private theorem candidate_integrable_damped_product_of_uniform_moment
    (a : Omega → ℝ → ℝ)
    (ha : Measurable fun z : Omega × ℝ => a z.1 z.2)
    (hi : ∀ t, Integrable (fun ω => a ω t) mu)
    (hb : ∀ t, (∫ ω, |a ω t| ∂mu) ≤ 2)
    (hz : ∀ ω t, t < 0 → a ω t = 0)
    {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun z : ℝ × Omega => Real.exp (-σ * z.1) * a z.2 z.1)
      (volume.prod mu) := by
  let B : ℝ → ℝ := (Ici 0).indicator (fun t => Real.exp (-σ * t) * 2)
  have hB : Integrable B := by
    apply (integrable_indicator_iff measurableSet_Ici).mpr
    exact (integrableOn_Ici_iff_integrableOn_Ioi (μ := volume)).mpr
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0).mul_const 2)
  have hF : Measurable fun z : ℝ × Omega => Real.exp (-σ * z.1) * a z.2 z.1 :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
      (ha.comp measurable_swap)
  apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun t => (hi t).const_mul (Real.exp (-σ * t))
  · apply hB.mono' hF.norm.aestronglyMeasurable.integral_prod_right'
    filter_upwards [] with t
    by_cases ht : 0 ≤ t
    · simp only [B, Set.indicator, mem_Ici, if_pos ht]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp_rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hb t) (Real.exp_pos _).le
    · simp only [hz _ _ (lt_of_not_ge ht), mul_zero, norm_zero, integral_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) t



theorem candidate_integrable_squarefreeLogApprox_damped_product
    (N : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun z : ℝ × Omega => Real.exp (-σ * z.1) *
      candidateSquarefreeLogApprox z.2 N z.1) (volume.prod mu) := by
  apply candidate_integrable_damped_product_of_uniform_moment
    (fun ω t => candidateSquarefreeLogApprox ω N t)
    (measurable_candidateSquarefreeLogApprox N)
    (candidate_integrable_squarefreeLogApprox N)
    (candidate_integral_abs_squarefreeLogApprox_le_two N) _ hσ
  intro ω t ht
  have hf : ⌊Real.exp t⌋₊ = 0 := Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr ht)
  simp [candidateSquarefreeLogApprox, hf, GSquarefree]


theorem candidate_integrable_squarefree_damped_product_univ
    {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun z : ℝ × Omega => Real.exp (-σ * z.1) *
      harperCandidateSquarefreeLogProcess z.2 z.1) (volume.prod mu) := by
  apply candidate_integrable_damped_product_of_uniform_moment
    harperCandidateSquarefreeLogProcess measurable_harperCandidateSquarefreeLogProcess
    (fun t => by simpa only [pow_one] using candidate_integrable_squarefreeLog_pow t 1)
    candidate_integral_abs_squarefreeLog_le_two _ hσ
  intro ω t ht
  simp [harperCandidateSquarefreeLogProcess, not_le.mpr ht]



theorem candidate_tendsto_squarefreeLogApprox_damped_product_L1
    {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun N : ℕ => ∫ t, ∫ ω,
      |Real.exp (-σ * t) * (candidateSquarefreeLogApprox ω N t -
        harperCandidateSquarefreeLogProcess ω t)| ∂mu) atTop (𝓝 0) := by
  let B : ℝ → ℝ := (Ici 0).indicator (fun t => 4 * Real.exp (-σ * t))
  have hB : Integrable B := by
    apply (integrable_indicator_iff measurableSet_Ici).mpr
    exact (integrableOn_Ici_iff_integrableOn_Ioi (μ := volume)).mpr
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0).const_mul 4)
  let F : ℕ → ℝ → ℝ := fun N t => ∫ ω,
    |Real.exp (-σ * t) * (candidateSquarefreeLogApprox ω N t -
      harperCandidateSquarefreeLogProcess ω t)| ∂mu
  have hi (N : ℕ) : Integrable (F N) := by
    simpa only [F, Pi.sub_apply, ← mul_sub, Real.norm_eq_abs] using
      ((candidate_integrable_squarefreeLogApprox_damped_product N hσ).sub
        (candidate_integrable_squarefree_damped_product_univ hσ)).norm.integral_prod_left
  have hbound (N : ℕ) : ∀ᵐ t, ‖F N t‖ ≤ B t := by
    filter_upwards [] with t
    by_cases ht : 0 ≤ t
    · have ha := candidate_integrable_squarefreeLogApprox N t
      have hb : Integrable (fun ω => harperCandidateSquarefreeLogProcess ω t) mu := by
        simpa only [pow_one] using candidate_integrable_squarefreeLog_pow t 1
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      simp_rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [integral_const_mul]
      have htri := integral_mono (ha.sub hb).abs (ha.abs.add hb.abs)
        (fun ω => abs_sub (candidateSquarefreeLogApprox ω N t)
          (harperCandidateSquarefreeLogProcess ω t))
      simp only [Pi.add_apply, Pi.sub_apply] at htri
      rw [integral_add ha.abs hb.abs] at htri
      have hsum := add_le_add (candidate_integral_abs_squarefreeLogApprox_le_two N t)
        (candidate_integral_abs_squarefreeLog_le_two t)
      simp only [B, Set.indicator, mem_Ici, if_pos ht]
      nlinarith [mul_le_mul_of_nonneg_left (htri.trans hsum) (Real.exp_pos (-σ * t)).le]
    · have hf : ⌊Real.exp t⌋₊ = 0 := Nat.floor_eq_zero.mpr
        (Real.exp_lt_one_iff.mpr (lt_of_not_ge ht))
      simp [F, candidateSquarefreeLogApprox, harperCandidateSquarefreeLogProcess,
        hf, GSquarefree, ht, B]
  have hlim : ∀ᵐ t, Tendsto (fun N => F N t) atTop (𝓝 0) := by
    apply ae_of_all
    intro t
    apply tendsto_const_nhds.congr'
    filter_upwards [candidate_eventually_squarefreeLogApprox_eq t] with N hN
    simp only [F, hN, sub_self, mul_zero, abs_zero, integral_zero]
  simpa only [F, integral_zero] using
    tendsto_integral_of_dominated_convergence B
      (fun N => (hi N).aestronglyMeasurable) hB hbound hlim



theorem candidate_integrable_random_fourier_kernel
    {F : ℝ × Omega → ℝ} (hF : Measurable F) (hi : Integrable F (volume.prod mu)) (ξ : ℝ) :
    Integrable (fun z : ℝ × Omega => Real.fourierChar (-(z.1 * ξ)) • (F z : ℂ))
      (volume.prod mu) := by
  have hK : Measurable fun z : ℝ × Omega =>
      Real.fourierChar (-(z.1 * ξ)) • (F z : ℂ) := by
    simp only [Circle.smul_def, smul_eq_mul]
    exact (Real.continuous_fourierChar.subtype_val.measurable.comp
      (measurable_fst.mul_const ξ).neg).mul (Complex.measurable_ofReal.comp hF)
  apply (integrable_norm_iff hK.aestronglyMeasurable).mp
  simpa only [Circle.norm_smul, Complex.norm_real] using hi.norm



theorem candidate_integral_fourier_error_le
    {F G : ℝ × Omega → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hiF : Integrable F (volume.prod mu)) (hiG : Integrable G (volume.prod mu)) (ξ : ℝ) :
    (∫ ω, ‖Fourier.fourierIntegral Real.fourierChar volume (fun t => (F (t, ω) : ℂ)) ξ -
      Fourier.fourierIntegral Real.fourierChar volume (fun t => (G (t, ω) : ℂ)) ξ‖ ∂mu) ≤
      ∫ t, ∫ ω, |F (t, ω) - G (t, ω)| ∂mu := by
  let KF : ℝ × Omega → ℂ := fun z => Real.fourierChar (-(z.1 * ξ)) • (F z : ℂ)
  let KG : ℝ × Omega → ℂ := fun z => Real.fourierChar (-(z.1 * ξ)) • (G z : ℂ)
  have hKF : Integrable KF (volume.prod mu) := candidate_integrable_random_fourier_kernel hF hiF ξ
  have hKG : Integrable KG (volume.prod mu) := candidate_integrable_random_fourier_kernel hG hiG ξ
  have hpoint : ∀ᵐ ω ∂mu,
      ‖(∫ t, KF (t, ω)) - ∫ t, KG (t, ω)‖ ≤ ∫ t, ‖KF (t, ω) - KG (t, ω)‖ := by
    filter_upwards [hKF.prod_left_ae, hKG.prod_left_ae] with ω hωF hωG
    rw [← integral_sub hωF hωG]
    exact norm_integral_le_integral_norm _
  have h := integral_mono_ae
    (hKF.integral_prod_right.sub hKG.integral_prod_right).norm
    (hKF.sub hKG).norm.integral_prod_right hpoint
  have hswap := integral_integral_swap (f := fun t ω => ‖KF (t, ω) - KG (t, ω)‖)
    (hKF.sub hKG).norm
  simp only [Pi.sub_apply] at h
  rw [← hswap] at h
  simpa only [Fourier.fourierIntegral_def, KF, KG, ← smul_sub, ← Complex.ofReal_sub,
    Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs] using h


theorem measurable_candidateSquarefreeLogApprox_damped (N : ℕ) (σ : ℝ) :
    Measurable fun z : ℝ × Omega => Real.exp (-σ * z.1) *
      candidateSquarefreeLogApprox z.2 N z.1 := by
  have hp : Measurable (fun z : ℝ × Omega => candidateSquarefreeLogApprox z.2 N z.1) :=
    (measurable_candidateSquarefreeLogApprox N).comp (f := Prod.swap) measurable_swap
  exact (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul hp


theorem measurable_candidateSquarefree_damped (σ : ℝ) :
    Measurable fun z : ℝ × Omega => Real.exp (-σ * z.1) *
      harperCandidateSquarefreeLogProcess z.2 z.1 :=
  (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
    (measurable_harperCandidateSquarefreeLogProcess.comp measurable_swap)



theorem candidate_tendsto_squarefreeLogApprox_fourier_L1
    {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    Tendsto (fun N : ℕ => ∫ ω,
      ‖Fourier.fourierIntegral Real.fourierChar volume
          (fun t => ((Real.exp (-σ * t) * candidateSquarefreeLogApprox ω N t : ℝ) : ℂ))
          (τ / (2 * Real.pi)) -
        Fourier.fourierIntegral Real.fourierChar volume
          (fun t => ((Real.exp (-σ * t) * harperCandidateSquarefreeLogProcess ω t : ℝ) : ℂ))
          (τ / (2 * Real.pi))‖ ∂mu) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) _
    (candidate_tendsto_squarefreeLogApprox_damped_product_L1 hσ)
  apply Eventually.of_forall
  intro N
  simpa only [← mul_sub] using candidate_integral_fourier_error_le
    (measurable_candidateSquarefreeLogApprox_damped N σ)
    (measurable_candidateSquarefree_damped σ)
    (candidate_integrable_squarefreeLogApprox_damped_product N hσ)
    (candidate_integrable_squarefree_damped_product_univ hσ) (τ / (2 * Real.pi))



theorem candidate_integrable_sq_and_integral_le_of_L1_limit
    {F : ℕ → Omega → ℂ} {G : Omega → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ N, Integrable (F N) mu) (hG : Integrable G mu)
    (hF2 : ∀ N, Integrable (fun ω => ‖F N ω‖ ^ 2) mu)
    (hb : ∀ N, (∫ ω, ‖F N ω‖ ^ 2 ∂mu) ≤ B)
    (hlim : Tendsto (fun N => ∫ ω, ‖F N ω - G ω‖ ∂mu) atTop (𝓝 0)) :
    Integrable (fun ω => ‖G ω‖ ^ 2) mu ∧ (∫ ω, ‖G ω‖ ^ 2 ∂mu) ≤ B := by
  have hLp : Tendsto (fun N => eLpNorm (F N - G) 1 mu) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.tendsto 0 |>.comp hlim
    simp only [ENNReal.ofReal_zero] at h
    convert h using 1
    funext N
    rw [eLpNorm_one_eq_lintegral_enorm ((hF N).sub hG).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm ((hF N).sub hG)]
    rfl
  have hm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1 : ℝ≥0∞) ≠ 0)
    hLp
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
  have hfatou : (∫⁻ ω, ENNReal.ofReal (‖G ω‖ ^ 2) ∂mu) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (‖F (ns n) ω‖ ^ 2)) atTop ∂mu := by
        apply lintegral_congr_ae
        filter_upwards [hae] with ω hω
        exact ((ENNReal.continuous_ofReal.tendsto _).comp (hω.norm.pow 2)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (‖F (ns n) ω‖ ^ 2) ∂mu) atTop :=
        lintegral_liminf_le' (fun n =>
          ((hF (ns n)).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal B := by
        apply liminf_le_of_frequently_le'
        apply Frequently.of_forall
        intro n
        rw [← ofReal_integral_eq_lintegral_ofReal (hF2 (ns n))
          (ae_of_all _ fun ω => sq_nonneg ‖F (ns n) ω‖)]
        exact ENNReal.ofReal_le_ofReal (hb (ns n))
  have hg2 : AEStronglyMeasurable (fun ω => ‖G ω‖ ^ 2) mu :=
    hG.aestronglyMeasurable.norm.pow 2
  have hint : Integrable (fun ω => ‖G ω‖ ^ 2) mu := by
    refine ⟨hg2, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    simpa only [Real.enorm_eq_ofReal_abs, abs_pow, abs_norm] using
      lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => sq_nonneg ‖G ω‖)]
  exact hfatou



theorem candidate_squarefree_fourier_second_moment
    {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    Integrable (fun ω => ‖Fourier.fourierIntegral Real.fourierChar volume
      (fun t => ((Real.exp (-σ * t) * harperCandidateSquarefreeLogProcess ω t : ℝ) : ℂ))
      (τ / (2 * Real.pi))‖ ^ 2) mu ∧
    (∫ ω, ‖Fourier.fourierIntegral Real.fourierChar volume
      (fun t => ((Real.exp (-σ * t) * harperCandidateSquarefreeLogProcess ω t : ℝ) : ℂ))
      (τ / (2 * Real.pi))‖ ^ 2 ∂mu) ≤
      (∑' n : ℕ, (n : ℝ) ^ (-(1 + 2 * σ))) / ((σ + 1 / 2) ^ 2 + τ ^ 2) := by
  apply candidate_integrable_sq_and_integral_le_of_L1_limit
      (F := fun N ω => Fourier.fourierIntegral Real.fourierChar volume
        (fun t => ((Real.exp (-σ * t) * candidateSquarefreeLogApprox ω N t : ℝ) : ℂ))
        (τ / (2 * Real.pi)))
  · exact div_nonneg (tsum_nonneg fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (by positivity)
  · intro N
    exact (candidate_integrable_random_fourier_kernel
      (measurable_candidateSquarefreeLogApprox_damped N σ)
      (candidate_integrable_squarefreeLogApprox_damped_product N hσ)
      (τ / (2 * Real.pi))).integral_prod_right
  · exact (candidate_integrable_random_fourier_kernel
      (measurable_candidateSquarefree_damped σ)
      (candidate_integrable_squarefree_damped_product_univ hσ)
      (τ / (2 * Real.pi))).integral_prod_right
  · exact fun N => candidate_integrable_squarefreeLogApprox_fourier_norm_sq N hσ τ
  · exact fun N => candidate_integral_squarefreeLogApprox_fourier_norm_sq_le N hσ τ
  · exact candidate_tendsto_squarefreeLogApprox_fourier_L1 hσ τ

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateTranslationSquarefreeBins.lean.
section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Erdos.Problem1144









noncomputable def candidateSquarefreeWhiteStepSecondMoment (t y x : ℝ) : ℝ :=
  ∫ ω, (harperCandidateSquarefreeLogProcess ω (t - x) / Real.sqrt x -
    harperCandidateSquarefreeLogProcess ω (t - y) / Real.sqrt y) ^ 2 ∂mu

theorem candidateSquarefreeWhiteStepSecondMoment_nonneg (t y x : ℝ) :
    0 ≤ candidateSquarefreeWhiteStepSecondMoment t y x := integral_nonneg fun _ ↦ sq_nonneg _

theorem measurable_candidateSquarefreeWhiteStepSquare (t y : ℝ) :
    Measurable (fun z : ℝ × Omega ↦
      (harperCandidateSquarefreeLogProcess z.2 (t - z.1) / Real.sqrt z.1 -
        harperCandidateSquarefreeLogProcess z.2 (t - y) / Real.sqrt y) ^ 2) := by
  have hvariable : Measurable (fun z : ℝ × Omega ↦
      harperCandidateSquarefreeLogProcess z.2 (t - z.1) / Real.sqrt z.1) :=
    (measurable_harperCandidateSquarefreeLogProcess.comp
      (measurable_snd.prodMk (measurable_const.sub measurable_fst))).div
        (Real.continuous_sqrt.measurable.comp measurable_fst)
  have hconstant : Measurable (fun z : ℝ × Omega ↦
      harperCandidateSquarefreeLogProcess z.2 (t - y) / Real.sqrt y) :=
    (measurable_harperCandidateSquarefreeLogProcess.comp
      (measurable_snd.prodMk measurable_const)).div_const _
  exact (hvariable.sub hconstant).pow_const 2

theorem measurable_candidateSquarefreeWhiteStepSecondMoment (t y : ℝ) :
    Measurable (candidateSquarefreeWhiteStepSecondMoment t y) :=
  (measurable_candidateSquarefreeWhiteStepSquare t y).stronglyMeasurable.integral_prod_right
    |>.measurable



theorem candidateSquarefreeWhiteStepSecondMoment_le_bin
    {t T z h L x : ℝ} (hT : 0 < T) (hTz : T ≤ z) (_hh : 0 ≤ h)
    (htL : t - z ≤ L) (hL : 0 ≤ L) (hx : x ∈ Icc z (z + h)) :
    candidateSquarefreeWhiteStepSecondMoment t (z + h) x ≤
      (4 / T) * candidateLogWindowSecondMoment (t - (z + h)) (t - z) +
        (h ^ 2 / T + 2 * h ^ 2 / T ^ 3) * (1 + L) := by
  have he := candidate_squarefreeLogCoefficient_difference_sq_le_window hT
    (hTz.trans hx.1) hx.2 (by linarith [hx.1] : (z + h) - x ≤ h)
    (le_refl (t - (z + h))) (by linarith [hx.2] : t - (z + h) ≤ t - x)
    (by linarith [hx.1] : t - x ≤ t - z) htL hL
  rw [show (t - z) - (t - (z + h)) = h by ring] at he
  exact he

theorem candidate_integrableOn_squarefreeWhiteStepSecondMoment
    {t T z h L : ℝ} (hT : 0 < T) (hTz : T ≤ z) (hh : 0 ≤ h)
    (htL : t - z ≤ L) (hL : 0 ≤ L) :
    IntegrableOn (candidateSquarefreeWhiteStepSecondMoment t (z + h)) (Ioc z (z + h)) := by
  refine (integrable_const (μ := volume.restrict (Ioc z (z + h)))
    ((4 / T) * candidateLogWindowSecondMoment (t - (z + h)) (t - z) +
      (h ^ 2 / T + 2 * h ^ 2 / T ^ 3) * (1 + L))).mono'
        (measurable_candidateSquarefreeWhiteStepSecondMoment t (z + h)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (candidateSquarefreeWhiteStepSecondMoment_nonneg _ _ _)]
  exact candidateSquarefreeWhiteStepSecondMoment_le_bin hT hTz hh htL hL ⟨hx.1.le, hx.2⟩


theorem candidate_integral_squarefreeWhiteStepSecondMoment_le_bin
    {t T z h L : ℝ} (hT : 0 < T) (hTz : T ≤ z) (hh : 0 ≤ h)
    (htL : t - z ≤ L) (hL : 0 ≤ L) :
    (∫ x in Ioc z (z + h), candidateSquarefreeWhiteStepSecondMoment t (z + h) x) ≤
      h * ((4 / T) * candidateLogWindowSecondMoment (t - (z + h)) (t - z) +
        (h ^ 2 / T + 2 * h ^ 2 / T ^ 3) * (1 + L)) := by
  have hi := integral_mono_ae
    (candidate_integrableOn_squarefreeWhiteStepSecondMoment hT hTz hh htL hL)
    (integrable_const (μ := volume.restrict (Ioc z (z + h)))
      ((4 / T) * candidateLogWindowSecondMoment (t - (z + h)) (t - z) +
        (h ^ 2 / T + 2 * h ^ 2 / T ^ 3) * (1 + L)))
    (show ∀ᵐ x ∂volume.restrict (Ioc z (z + h)),
      candidateSquarefreeWhiteStepSecondMoment t (z + h) x ≤ _ from by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact candidateSquarefreeWhiteStepSecondMoment_le_bin hT hTz hh htL hL ⟨hx.1.le, hx.2⟩)
  simpa only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
    Real.volume_real_Ioc_of_le (by linarith : z ≤ z + h), add_sub_cancel_left] using hi



theorem candidate_sum_integral_squarefreeWhiteStepSecondMoment_le
    {t T h L : ℝ} {n : ℕ} (hT : 0 < T) (hh : 0 ≤ h)
    (htL : t - T + h ≤ L) (hL : 0 ≤ L) :
    (∑ j ∈ Finset.range n, ∫ x in Ioc (T + (j : ℝ) * h) (T + (j : ℝ) * h + h),
      candidateSquarefreeWhiteStepSecondMoment t (T + (j : ℝ) * h + h) x) ≤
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
        candidateSquarefreeWhiteStepSecondMoment t (T + (j : ℝ) * h + h) x) ≤
          h * ((4 / T) * I j + R) := by
    have hjh : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh
    exact candidate_integral_squarefreeWhiteStepSecondMoment_le_bin
      hT (by linarith) hh (by linarith) hL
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


theorem candidate_integrable_squarefreeWhiteStepSquare_product
    {t T z h L : ℝ} (hT : 0 < T) (hTz : T ≤ z) (hh : 0 ≤ h)
    (htL : t - z ≤ L) (hL : 0 ≤ L) :
    Integrable (fun q : ℝ × Omega ↦
      (harperCandidateSquarefreeLogProcess q.2 (t - q.1) / Real.sqrt q.1 -
        harperCandidateSquarefreeLogProcess q.2 (t - (z + h)) / Real.sqrt (z + h)) ^ 2)
      ((volume.restrict (Ioc z (z + h))).prod mu) := by
  apply (integrable_prod_iff
    (measurable_candidateSquarefreeWhiteStepSquare t (z + h)).aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun x ↦
      candidate_integrable_squarefreeLogCoefficient_difference_sq x (z + h) (t - x) (t - (z + h))
  · simp only [Real.norm_eq_abs, abs_pow, sq_abs]
    exact candidate_integrableOn_squarefreeWhiteStepSecondMoment hT hTz hh htL hL



theorem candidate_integral_squarefreeWhiteStepSquare_swap
    {t T z h L : ℝ} (hT : 0 < T) (hTz : T ≤ z) (hh : 0 ≤ h)
    (htL : t - z ≤ L) (hL : 0 ≤ L) :
    (∫ ω, (∫ x in Ioc z (z + h),
      (harperCandidateSquarefreeLogProcess ω (t - x) / Real.sqrt x -
        harperCandidateSquarefreeLogProcess ω (t - (z + h)) / Real.sqrt (z + h)) ^ 2) ∂mu) =
      ∫ x in Ioc z (z + h), candidateSquarefreeWhiteStepSecondMoment t (z + h) x := by
  exact (integral_integral_swap
    (candidate_integrable_squarefreeWhiteStepSquare_product hT hTz hh htL hL)).symm



theorem candidate_integral_sum_squarefreeWhiteStepSquare_le
    {t T h L : ℝ} {n : ℕ} (hT : 0 < T) (hh : 0 ≤ h)
    (htL : t - T + h ≤ L) (hL : 0 ≤ L) :
    (∫ ω, (∑ j ∈ Finset.range n,
      ∫ x in Ioc (T + (j : ℝ) * h) (T + (j : ℝ) * h + h),
        (harperCandidateSquarefreeLogProcess ω (t - x) / Real.sqrt x -
          harperCandidateSquarefreeLogProcess ω (t - (T + (j : ℝ) * h + h)) /
            Real.sqrt (T + (j : ℝ) * h + h)) ^ 2) ∂mu) ≤
      (4 / T) * h * (1 + (n : ℝ) * h * Real.exp h) * (1 + L) +
        (h ^ 2 / T + 2 * h ^ 2 / T ^ 3) * ((n : ℝ) * h) * (1 + L) := by
  have hTj (j : ℕ) : T ≤ T + (j : ℝ) * h :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh)
  have htj (j : ℕ) : t - (T + (j : ℝ) * h) ≤ L := by
    have hj := hTj j
    linarith
  rw [integral_finsetSum]
  · simp_rw [candidate_integral_squarefreeWhiteStepSquare_swap hT (hTj _) hh (htj _) hL]
    exact candidate_sum_integral_squarefreeWhiteStepSecondMoment_le hT hh htL hL
  · intro j _
    exact (candidate_integrable_squarefreeWhiteStepSquare_product
      hT (hTj j) hh (htj j) hL).integral_prod_right

noncomputable def candidateSquarefreePrimeStepEnergy (ω : Omega) (t T h : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, ∑ p ∈ candidateLogPrimeBin (T + (j : ℝ) * h) h,
    (Real.log (p : ℝ) / p) *
      (harperCandidateSquarefreeLogProcess ω (t - Real.log (p : ℝ)) / Real.sqrt (Real.log (p : ℝ)) -
        harperCandidateSquarefreeLogProcess ω (t - (T + (j : ℝ) * h + h)) /
          Real.sqrt (T + (j : ℝ) * h + h)) ^ 2


theorem candidate_integrable_squarefreePrimeStepEnergy (t T h : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ candidateSquarefreePrimeStepEnergy ω t T h n) mu := by
  apply integrable_finsetSum
  intro j _
  apply integrable_finsetSum
  intro p _
  exact (candidate_integrable_squarefreeLogCoefficient_difference_sq
    (Real.log (p : ℝ)) (T + (j : ℝ) * h + h)
    (t - Real.log (p : ℝ)) (t - (T + (j : ℝ) * h + h))).const_mul _

theorem candidate_integral_squarefreePrimeStepEnergy_eq_sum (t T h : ℝ) (n : ℕ) :
    (∫ ω, candidateSquarefreePrimeStepEnergy ω t T h n ∂mu) =
      ∑ j ∈ Finset.range n, ∑ p ∈ candidateLogPrimeBin (T + (j : ℝ) * h) h,
        (Real.log (p : ℝ) / p) *
          (∫ ω, (harperCandidateSquarefreeLogProcess ω (t - Real.log (p : ℝ)) /
            Real.sqrt (Real.log (p : ℝ)) -
              harperCandidateSquarefreeLogProcess ω (t - (T + (j : ℝ) * h + h)) /
                Real.sqrt (T + (j : ℝ) * h + h)) ^ 2 ∂mu) := by
  unfold candidateSquarefreePrimeStepEnergy
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · intro p _
      exact (candidate_integrable_squarefreeLogCoefficient_difference_sq _ _ _ _).const_mul _
  · intro j _
    exact integrable_finsetSum _ fun p _ ↦
      (candidate_integrable_squarefreeLogCoefficient_difference_sq _ _ _ _).const_mul _


theorem candidate_integral_squarefreePrimeStepEnergy_le_of_mass
    {t T h L C : ℝ} {n : ℕ} (hT : 0 < T) (hh : 0 ≤ h) (hL : 0 ≤ L)
    (htL : t - T + h ≤ L) (hC : 0 ≤ C)
    (hmass : ∀ j ∈ Finset.range n,
      Problem520.weightedPrimeReciprocalBlock ⌊Real.exp (T + (j : ℝ) * h)⌋₊
        ⌊Real.exp (T + (j : ℝ) * h + h)⌋₊ ≤ C * h) :
    (∫ ω, candidateSquarefreePrimeStepEnergy ω t T h n ∂mu) ≤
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
  have hbound := candidate_sum_weighted_squarefreeLogCoefficient_difference_sq_le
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
  rw [candidate_integral_squarefreePrimeStepEnergy_eq_sum]
  have hreflect := Finset.sum_range_reflect
    (fun j ↦ ∑ p ∈ candidateLogPrimeBin (T + (j : ℝ) * h) h,
      (Real.log (p : ℝ) / p) *
        (∫ ω, (harperCandidateSquarefreeLogProcess ω (t - Real.log (p : ℝ)) /
          Real.sqrt (Real.log (p : ℝ)) -
            harperCandidateSquarefreeLogProcess ω (t - (T + (j : ℝ) * h + h)) /
              Real.sqrt (T + (j : ℝ) * h + h)) ^ 2 ∂mu)) n
  change _ ≤ _ at hbound
  dsimp only [z, r] at hbound
  rw [hreflect] at hbound
  exact hbound



theorem candidate_integral_squarefreePrimeStepEnergy_le
    {t T h L : ℝ} {n : ℕ} (hT : 0 < T) (hh : 0 < h) (hL : 0 ≤ L)
    (htL : t - T + h ≤ L)
    (herr : ∀ j ∈ Finset.range n,
      |Problem520.weightedPrimeReciprocalBlock ⌊Real.exp (T + (j : ℝ) * h)⌋₊
        ⌊Real.exp (T + (j : ℝ) * h + h)⌋₊ / h - 1| ≤ 1) :
    (∫ ω, candidateSquarefreePrimeStepEnergy ω t T h n ∂mu) ≤
      2 * ((4 / T) * h * (1 + (n : ℝ) * h * Real.exp h) * (1 + L) +
        (h ^ 2 / T + 2 * h ^ 2 / T ^ 3) * ((n : ℝ) * h) * (1 + L)) := by
  exact candidate_integral_squarefreePrimeStepEnergy_le_of_mass hT hh.le hL htL (by norm_num)
    (fun j hj ↦ candidate_logPrimeBin_mass_le_two_mul hh (herr j hj))




theorem candidate_eventually_scaled_squarefreePrimeStepEnergy_lt
    (D q : ℝ) {ν ε : ℝ} (hD : 0 ≤ D) (hν : 0 < ν) (hνPNT : ν < 1 / 10)
    (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, ∀ n : ℕ,
      t - T ≤ D * T → (n : ℝ) * Real.exp (-(T ^ ν)) ≤ D * T →
      T ^ q * (∫ ω, candidateSquarefreePrimeStepEnergy ω t T (Real.exp (-(T ^ ν))) n ∂mu) < ε := by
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
  have hfinite := candidate_integral_squarefreePrimeStepEnergy_le (t := t) (T := T) (h := h)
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

theorem candidate_eventually_scaled_squarefreeWhiteStepSquare_lt
    (D q : ℝ) {ν ε : ℝ} (hD : 0 ≤ D) (hν : 0 < ν) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, ∀ n : ℕ,
      t - T ≤ D * T → (n : ℝ) * Real.exp (-(T ^ ν)) ≤ D * T →
      T ^ q * (∫ ω, (∑ j ∈ Finset.range n,
        ∫ x in Ioc (T + (j : ℝ) * Real.exp (-(T ^ ν)))
          (T + (j : ℝ) * Real.exp (-(T ^ ν)) + Real.exp (-(T ^ ν))),
          (harperCandidateSquarefreeLogProcess ω (t - x) / Real.sqrt x -
            harperCandidateSquarefreeLogProcess ω
              (t - (T + (j : ℝ) * Real.exp (-(T ^ ν)) + Real.exp (-(T ^ ν)))) /
                Real.sqrt (T + (j : ℝ) * Real.exp (-(T ^ ν)) +
                  Real.exp (-(T ^ ν)))) ^ 2) ∂mu) < ε := by
  let C := (D + 2) * (4 * (D + 1) * Real.exp 1 + 3 * D)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hrate : Tendsto (fun T : ℝ ↦ C * (T ^ (q + 2) * Real.exp (-(T ^ ν))))
      atTop (𝓝 0) := by simpa using (candidate_tendsto_rpow_mul_mesh (q + 2) hν).const_mul C
  filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_order.mp hrate).2 ε hε] with T hT hrateT
  intro t n ht hn
  let h := Real.exp (-(T ^ ν))
  have hh : 0 ≤ h := (Real.exp_pos _).le
  have hh1 : h ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (by linarith : 0 ≤ T) ν))
  have hT0 : 0 < T := by linarith
  have hfinite := candidate_integral_sum_squarefreeWhiteStepSquare_le (t := t) (T := T) (h := h)
    (L := D * T + 1) (n := n) hT0 hh (by linarith) (by positivity)
  have hpoly := candidate_whiteStep_bound_le_polynomial hT hh hh1 hD
    (mul_nonneg (Nat.cast_nonneg n) hh) hn
  have hbound := hfinite.trans hpoly
  have hm := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hT0.le q)
  apply hm.trans_lt
  have heq : T ^ q * (C * h * T ^ 2) = C * (T ^ (q + 2) * h) := by
    rw [Real.rpow_add hT0, Real.rpow_two]
    ring
  change T ^ q * (C * h * T ^ 2) < ε
  rw [heq]
  exact hrateT

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyCylinder.lean.
section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Erdos.Problem1144


def candidateAssignmentFlip (s : Finset ℕ) (ξ η : s → Bool) : Finset ℕ :=
  s.filter fun p => ∃ hp : p ∈ s, ξ ⟨p, hp⟩ ≠ η ⟨p, hp⟩

theorem candidateAssignmentFlip_subset (s : Finset ℕ) (ξ η : s → Bool) :
    candidateAssignmentFlip s ξ η ⊆ s := Finset.filter_subset _ _



theorem candidateAssignmentFlip_mem_cylinder
    (s : Finset ℕ) (ξ η : s → Bool) {ω : Omega}
    (hω : ω ∈ candidateCylinder s ξ) :
    freshSignFlip (candidateAssignmentFlip s ξ η) ω ∈ candidateCylinder s η := by
  change s.restrict ω = ξ at hω
  change s.restrict (freshSignFlip (candidateAssignmentFlip s ξ η) ω) = η
  funext p
  have hp : (p : ℕ) ∈ candidateAssignmentFlip s ξ η ↔ ξ p ≠ η p := by
    simp [candidateAssignmentFlip, p.property]
  have hval : ω p = ξ p := congrFun hω p
  change (if (p : ℕ) ∈ candidateAssignmentFlip s ξ η then !(ω p) else ω p) = η p
  simp only [hp, hval]
  cases hξ : ξ p <;> cases hη : η p <;> simp


theorem candidate_sum_cylinder_inter_measureReal
    (s : Finset ℕ) (E : Set Omega) :
    (∑ ξ : s → Bool, mu.real (candidateCylinder s ξ ∩ E)) = mu.real E := by
  have h := sum_measureReal_preimage_singleton (μ := mu.restrict E)
    (Finset.univ : Finset (s → Bool)) (f := s.restrict)
    (fun ξ _ => measurableSet_candidateCylinder s ξ)
  simp only [Finset.coe_univ, preimage_univ] at h
  change (∑ ξ : s → Bool, (mu.restrict E).real (candidateCylinder s ξ)) =
    (mu.restrict E).real univ at h
  simpa only [measureReal_restrict_apply (measurableSet_candidateCylinder s _),
    measureReal_restrict_apply MeasurableSet.univ, univ_inter] using h




theorem candidate_squarefree_prefix_energy_cylinder_probability_ge
    (s : Finset ℕ) (η : s → Bool) {y : ℕ} (hy : 1 ≤ y) (A : ℝ) :
    mu.real {ω | A ≤ harperSquarefreeCoefficientPrefixEnergy y ω} ≤
      (candidateCylinderLaw s η).real
        {ω | A / (49 : ℝ) ^ s.card ≤ harperSquarefreeCoefficientPrefixEnergy y ω} := by
  classical
  let E : Set Omega := {ω | A ≤ harperSquarefreeCoefficientPrefixEnergy y ω}
  let F : Set Omega :=
    {ω | A / (49 : ℝ) ^ s.card ≤ harperSquarefreeCoefficientPrefixEnergy y ω}
  have hF : MeasurableSet F :=
    measurableSet_le measurable_const (measurable_harperSquarefreeCoefficientPrefixEnergy y)
  have hmass (ξ : s → Bool) : mu.real (candidateCylinder s ξ ∩ E) ≤
      mu.real (candidateCylinder s η ∩ F) := by
    let d := candidateAssignmentFlip s ξ η
    have hsub : candidateCylinder s ξ ∩ E ⊆
        freshSignFlip d ⁻¹' (candidateCylinder s η ∩ F) := by
      intro ω hω
      refine ⟨candidateAssignmentFlip_mem_cylinder s ξ η hω.1, ?_⟩
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < (49 : ℝ) ^ s.card)).mpr
      have henergy := candidate_squarefree_prefix_energy_le_flip d ω hy
      have hcard : d.card ≤ s.card := Finset.card_le_card (candidateAssignmentFlip_subset s ξ η)
      have hpow : (49 : ℝ) ^ d.card ≤ (49 : ℝ) ^ s.card :=
        pow_le_pow_right₀ (by norm_num) hcard
      exact hω.2.trans (henergy.trans (by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right hpow
          (harperSquarefreeCoefficientPrefixEnergy_nonneg y (freshSignFlip d ω))))
    apply (measureReal_mono hsub).trans_eq
    simp only [measureReal_def]
    rw [(measurePreserving_freshSignFlip d).measure_preimage
      ((measurableSet_candidateCylinder s η).inter hF).nullMeasurableSet]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (s → Bool)))
    (fun ξ _ => hmass ξ)
  rw [candidate_sum_cylinder_inter_measureReal] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [candidateCylinderLaw_real]
  change mu.real E ≤ mu.real (candidateCylinder s η ∩ F) / mu.real (candidateCylinder s η)
  have hnormalizer : (Fintype.card (s → Bool) : ℝ) =
      (mu.real (candidateCylinder s η))⁻¹ := by
    simp [measureReal_def, mu_candidateCylinder, Fintype.card_pi, Fintype.card_coe]
  rw [hnormalizer] at hsum
  simpa only [div_eq_mul_inv, mul_comm] using hsum

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyNormalizer.lean.
section

open Finset Filter
open scoped BigOperators Topology

namespace Erdos.Problem1144



noncomputable def candidateRankinNormalizerConstant : ℝ :=
  (1 / 2) * Real.exp (-2 * (1 + (Real.log 4 + 4) / Real.log 4))

theorem candidateRankinNormalizerConstant_pos : 0 < candidateRankinNormalizerConstant := by
  unfold candidateRankinNormalizerConstant
  positivity


theorem candidate_rankinNormalizer_antitone_shift (y : ℕ) {a b : ℝ} (hab : a ≤ b) :
    harperRankinPrimeEnergyNormalizer y b ≤ harperRankinPrimeEnergyNormalizer y a := by
  unfold harperRankinPrimeEnergyNormalizer
  apply Finset.prod_le_prod₀
  · intro p hp
    exact (harperRankinEulerNormalizer_pos p b).le
  · intro p hp
    have hprime := Nat.prime_of_mem_primesBelow hp
    simp only [harperRankinEulerNormalizer,
      harperRankinEulerRadius_sq_eq_inv_mul_rpow_neg hprime.pos]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hprime.one_le) (neg_le_neg hab)



theorem candidate_rankinNormalizer_mono_cutoff {y z : ℕ} (hyz : y ≤ z) (a : ℝ) :
    harperRankinPrimeEnergyNormalizer y a ≤ harperRankinPrimeEnergyNormalizer z a := by
  unfold harperRankinPrimeEnergyNormalizer
  apply Finset.prod_le_prod_of_subset_of_one_le₀
  · intro p hp
    rw [Nat.mem_primesBelow] at hp ⊢
    exact ⟨by omega, hp.2⟩
  · intro p hp
    exact (harperRankinEulerNormalizer_pos p a).le
  · intro p hp hpnot
    unfold harperRankinEulerNormalizer
    linarith [sq_nonneg (harperRankinEulerRadius p a)]



theorem candidate_rankinNormalizer_lower_small_shift
    {y : ℕ} (hy : 4 ≤ y) {a : ℝ} (ha : 0 ≤ a) (hay : a * Real.log y ≤ 1) :
    candidateRankinNormalizerConstant * Real.log y ≤
      harperRankinPrimeEnergyNormalizer y a := by
  have hlog : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hab : a ≤ 1 / Real.log y := (le_div_iff₀ hlog).mpr hay
  have hbase := exp_rankinNormalizerConstant_mul_log_le
    (V := (1 / 4 : ℝ)) (by norm_num) hy
  norm_num only [mul_one_div, show (8 : ℝ) / 4 = 2 by norm_num,
    show (4 : ℝ) / 4 = 1 by norm_num] at hbase
  exact hbase.trans (candidate_rankinNormalizer_antitone_shift y hab)



theorem candidate_shifted_prime_square_mass_lower
    {y : ℕ} (hy : 4 ≤ y) {a : ℝ} (ha : 0 ≤ a) (hay : a * Real.log y ≤ 1) :
    Real.log (Real.log y) + Real.log candidateRankinNormalizerConstant ≤
      ∑ p ∈ (y + 1).primesBelow, harperRankinEulerRadius p a ^ 2 := by
  have hlog : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlower := Real.log_le_log (mul_pos candidateRankinNormalizerConstant_pos hlog)
    (candidate_rankinNormalizer_lower_small_shift hy ha hay)
  rw [Real.log_mul candidateRankinNormalizerConstant_pos.ne' hlog.ne'] at hlower
  have hupper : Real.log (harperRankinPrimeEnergyNormalizer y a) ≤
      ∑ p ∈ (y + 1).primesBelow, harperRankinEulerRadius p a ^ 2 := by
    unfold harperRankinPrimeEnergyNormalizer
    rw [Real.log_prod (fun p hp => (harperRankinEulerNormalizer_pos p a).ne')]
    apply Finset.sum_le_sum
    intro p hp
    have h := Real.log_le_sub_one_of_pos (harperRankinEulerNormalizer_pos p a)
    simpa only [harperRankinEulerNormalizer, add_sub_cancel_left] using h
  linarith

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperRankinRestrictedGraph.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Erdos
namespace Problem1144

noncomputable section













def harperRankinLogBallotHeightSection
    (y start n : ℕ) (a : ℝ) (eta : Problem520.HarperPrimeCube y) : Set ℝ :=
  {t | eta ∈ harperRankinLogBallotCubeEvent y start n a t}

private theorem continuous_harperRankinLogBallotPartialSum
    (y start n : ℕ) (a : ℝ) (eta : Problem520.HarperPrimeCube y)
    (k : Fin n) :
    Continuous (fun t : ℝ ↦
      Problem520.harperPathPartialSum
        (harperRankinScheduledCenteredBlockVector y start n a t eta) k) := by
  unfold Problem520.harperPathPartialSum
    harperRankinScheduledCenteredBlockVector
    harperRankinCenteredLinearPrimeBlockSum
    harperRankinCenteredLinearPrimeIncrement
    harperRankinLinearPrimeIncrement
    harperRankinTiltBias harperRankinEulerNormalizer
  fun_prop (disch := positivity)

theorem measurableSet_harperRankinLogBallotHeightSection
    (y start n : ℕ) (a : ℝ) (eta : Problem520.HarperPrimeCube y) :
    MeasurableSet (harperRankinLogBallotHeightSection y start n a eta) := by
  rw [show harperRankinLogBallotHeightSection y start n a eta =
      ⋂ k : Fin n, {t : ℝ |
        harper1144LogBallotLowerBarrier start n k ≤
            Problem520.harperPathPartialSum
              (harperRankinScheduledCenteredBlockVector
                y start n a t eta) k ∧
          Problem520.harperPathPartialSum
              (harperRankinScheduledCenteredBlockVector
                y start n a t eta) k ≤
            harper1144LogBallotUpperBarrier n k} by
    ext t
    simp only [harperRankinLogBallotHeightSection,
      harperRankinLogBallotCubeEvent,
      Problem520.mem_harperPartialSumBarrierSet,
      Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]]
  exact MeasurableSet.iInter fun k ↦
    (measurableSet_le measurable_const
      (continuous_harperRankinLogBallotPartialSum
        y start n a eta k).measurable).inter
      (measurableSet_le
        (continuous_harperRankinLogBallotPartialSum
          y start n a eta k).measurable measurable_const)


def harperRankinLogBallotGraph
    (y start n : ℕ) (a : ℝ) : Set (ℝ × Problem520.Omega) :=
  {w | Problem520.harperPrimeRestriction y w.2 ∈
    harperRankinLogBallotCubeEvent y start n a w.1}

theorem measurableSet_harperRankinLogBallotGraph
    (y start n : ℕ) (a : ℝ) :
    MeasurableSet (harperRankinLogBallotGraph y start n a) := by
  have heq : harperRankinLogBallotGraph y start n a =
      ⋃ eta : Problem520.HarperPrimeCube y,
        harperRankinLogBallotHeightSection y start n a eta ×ˢ
          ((Problem520.harperPrimeRestriction y) ⁻¹' {eta}) := by
    ext w
    constructor
    · intro hw
      refine Set.mem_iUnion.2
        ⟨Problem520.harperPrimeRestriction y w.2, ?_⟩
      exact ⟨hw, rfl⟩
    · rintro hw
      obtain ⟨eta, heta⟩ := Set.mem_iUnion.1 hw
      change w.1 ∈ harperRankinLogBallotHeightSection y start n a eta ∧
        Problem520.harperPrimeRestriction y w.2 = eta at heta
      change Problem520.harperPrimeRestriction y w.2 ∈
        harperRankinLogBallotCubeEvent y start n a w.1
      rw [heta.2]
      exact heta.1
  rw [heq]
  exact MeasurableSet.iUnion fun eta ↦
    (measurableSet_harperRankinLogBallotHeightSection
      y start n a eta).prod
        ((measurableSet_singleton eta).preimage
          (Problem520.measurable_harperPrimeRestriction y))

theorem measurable_harperRankinEulerDensity_joint (y : ℕ) (a : ℝ) :
    Measurable (fun w : ℝ × Problem520.Omega ↦
      harperRankinEulerDensity y a w.2 w.1) := by
  unfold harperRankinEulerDensity
  apply Finset.measurable_prod
  intro p hp
  unfold harperRankinEulerFactor
  have heps : Measurable (fun w : ℝ × Problem520.Omega ↦
      Problem520.ε w.2 p) :=
    (Problem520.measurable_ε p).comp measurable_snd
  have hcos : Measurable (fun w : ℝ × Problem520.Omega ↦
      Real.cos (w.1 * Real.log (p : ℝ))) := by fun_prop
  have hsin : Measurable (fun w : ℝ × Problem520.Omega ↦
      Real.sin (w.1 * Real.log (p : ℝ))) := by fun_prop
  exact ((measurable_const.add
      ((heps.mul_const (harperRankinEulerRadius p a)).mul hcos)).pow_const 2).add
    (((heps.mul_const (harperRankinEulerRadius p a)).mul hsin).pow_const 2)


noncomputable def harperRankinEulerDensityUniformBound
    (y : ℕ) (a : ℝ) : ℝ :=
  ∏ p ∈ (y + 1).primesBelow, (1 + harperRankinEulerRadius p a) ^ 2

theorem harperRankinEulerDensityUniformBound_nonneg (y : ℕ) (a : ℝ) :
    0 ≤ harperRankinEulerDensityUniformBound y a := by
  unfold harperRankinEulerDensityUniformBound
  positivity

private theorem harperRankinEulerFactor_le_uniform
    (omega : Problem520.Omega) (p : ℕ) (a t : ℝ) :
    harperRankinEulerFactor omega p a t ≤
      (1 + harperRankinEulerRadius p a) ^ 2 := by
  let r : ℝ := harperRankinEulerRadius p a
  have hr : 0 ≤ r := harperRankinEulerRadius_nonneg p a
  have hepscos : Problem520.ε omega p *
      Real.cos (t * Real.log (p : ℝ)) ≤ 1 := by
    calc
      Problem520.ε omega p * Real.cos (t * Real.log (p : ℝ)) ≤
          |Problem520.ε omega p * Real.cos (t * Real.log (p : ℝ))| :=
        le_abs_self _
      _ = |Real.cos (t * Real.log (p : ℝ))| := by
        rw [abs_mul, Problem520.abs_ε, one_mul]
      _ ≤ 1 := Real.abs_cos_le_one _
  rw [harperRankinEulerFactor_eq]
  dsimp only [r] at hr hepscos ⊢
  nlinarith

theorem harperRankinEulerDensity_le_uniformBound
    (y : ℕ) (a : ℝ) (omega : Problem520.Omega) (t : ℝ) :
    harperRankinEulerDensity y a omega t ≤
      harperRankinEulerDensityUniformBound y a := by
  unfold harperRankinEulerDensity harperRankinEulerDensityUniformBound
  exact Finset.prod_le_prod₀
    (fun p hp ↦ harperRankinEulerFactor_nonneg omega p a t)
    (fun p hp ↦ harperRankinEulerFactor_le_uniform omega p a t)



noncomputable def harperRankinRestrictedGraphEnergy
    (y : ℕ) (a : ℝ) (G : Set (ℝ × Problem520.Omega))
    (omega : Problem520.Omega) : ℝ :=
  (4 / 5 : ℝ) *
    (∫ t in harperLowerVerticalBand,
      G.indicator (fun w : ℝ × Problem520.Omega ↦
        harperRankinEulerDensity y a w.2 w.1) (t, omega)) /
    Real.log (y : ℝ)

theorem harperRankinRestrictedGraphEnergy_nonneg
    {y : ℕ} (hy : 1 < y) (a : ℝ) (G : Set (ℝ × Problem520.Omega))
    (omega : Problem520.Omega) :
    0 ≤ harperRankinRestrictedGraphEnergy y a G omega := by
  have hlog : 0 ≤ Real.log (y : ℝ) :=
    (Real.log_pos (by exact_mod_cast hy)).le
  have hint : 0 ≤ ∫ t in harperLowerVerticalBand,
      G.indicator (fun w : ℝ × Problem520.Omega ↦
        harperRankinEulerDensity y a w.2 w.1) (t, omega) := by
    exact setIntegral_nonneg measurableSet_harperLowerVerticalBand
      fun t ht ↦ Set.indicator_nonneg
        (fun w hw ↦ harperRankinEulerDensity_nonneg y a w.2 w.1) (t, omega)
  unfold harperRankinRestrictedGraphEnergy
  exact div_nonneg (mul_nonneg (by norm_num) hint) hlog

theorem integrableOn_harperRankinRestrictedGraphDensity
    (y : ℕ) (a : ℝ) {G : Set (ℝ × Problem520.Omega)}
    (hG : MeasurableSet G) (omega : Problem520.Omega) :
    IntegrableOn
      (fun t ↦ G.indicator (fun w : ℝ × Problem520.Omega ↦
        harperRankinEulerDensity y a w.2 w.1) (t, omega))
      harperLowerVerticalBand := by
  let fiber : Set ℝ := {t | (t, omega) ∈ G}
  have hfiber : MeasurableSet fiber :=
    hG.preimage (measurable_id.prodMk measurable_const)
  have hcont : Continuous (fun t ↦ harperRankinEulerDensity y a omega t) := by
    unfold harperRankinEulerDensity harperRankinEulerFactor
    fun_prop
  have hbase : IntegrableOn
      (fun t ↦ harperRankinEulerDensity y a omega t)
      harperLowerVerticalBand := hcont.integrableOn_Icc
  have hindicator :
      (fun t ↦ G.indicator (fun w : ℝ × Problem520.Omega ↦
          harperRankinEulerDensity y a w.2 w.1) (t, omega)) =
        fiber.indicator (fun t ↦ harperRankinEulerDensity y a omega t) := by
    funext t
    by_cases ht : (t, omega) ∈ G <;> simp [fiber, ht]
  rw [hindicator]
  exact hbase.indicator hfiber

private theorem integrable_harperRankinGraphDensity_prod
    (y : ℕ) (a : ℝ) {G : Set (ℝ × Problem520.Omega)}
    (hG : MeasurableSet G) :
    Integrable
      (fun w : ℝ × Problem520.Omega ↦
        G.indicator (fun z : ℝ × Problem520.Omega ↦
          harperRankinEulerDensity y a z.2 z.1) w)
      ((volume.restrict harperLowerVerticalBand).prod Problem520.μ) := by
  let nu : Measure ℝ := volume.restrict harperLowerVerticalBand
  have hfinite : volume harperLowerVerticalBand ≠ ∞ := by
    simp [harperLowerVerticalBand, Real.volume_Icc]
  letI : IsFiniteMeasure nu := isFiniteMeasure_restrict.2 hfinite
  let F : ℝ × Problem520.Omega → ℝ := fun w ↦
    G.indicator (fun z : ℝ × Problem520.Omega ↦
      harperRankinEulerDensity y a z.2 z.1) w
  have hFmeas : Measurable F :=
    (measurable_harperRankinEulerDensity_joint y a).indicator hG
  apply Integrable.of_bound hFmeas.aestronglyMeasurable
    (harperRankinEulerDensityUniformBound y a)
  exact ae_of_all _ fun w ↦ by
    by_cases hw : w ∈ G
    · simp only [F, Set.indicator_of_mem hw, Real.norm_eq_abs,
        abs_of_nonneg (harperRankinEulerDensity_nonneg y a w.2 w.1)]
      exact harperRankinEulerDensity_le_uniformBound y a w.2 w.1
    · simp [F, hw, harperRankinEulerDensityUniformBound_nonneg]

theorem integrable_harperRankinRestrictedGraphEnergy
    {y : ℕ} (a : ℝ) {G : Set (ℝ × Problem520.Omega)}
    (hG : MeasurableSet G) :
    Integrable (harperRankinRestrictedGraphEnergy y a G) Problem520.μ := by
  let nu : Measure ℝ := volume.restrict harperLowerVerticalBand
  let F : ℝ × Problem520.Omega → ℝ := fun w ↦
    G.indicator (fun z : ℝ × Problem520.Omega ↦
      harperRankinEulerDensity y a z.2 z.1) w
  have hF : Integrable F (nu.prod Problem520.μ) := by
    simpa only [nu, F] using
      integrable_harperRankinGraphDensity_prod y a hG
  have hinner := hF.integral_prod_right
  exact (hinner.const_mul (4 / 5 : ℝ)).div_const (Real.log (y : ℝ))



theorem harperRankinRestrictedGraphEnergy_le_shiftedNormalized
    {y : ℕ} (hy : 1 < y) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    {G : Set (ℝ × Problem520.Omega)} (hG : MeasurableSet G)
    (omega : Problem520.Omega) :
    harperRankinRestrictedGraphEnergy y a G omega ≤
      harperSquarefreeShiftedNormalizedEnergy y a omega := by
  let restricted : ℝ → ℝ := fun t ↦
    G.indicator (fun w : ℝ × Problem520.Omega ↦
      harperRankinEulerDensity y a w.2 w.1) (t, omega)
  have hrestricted : IntegrableOn restricted harperLowerVerticalBand := by
    simpa only [restricted] using
      integrableOn_harperRankinRestrictedGraphDensity y a hG omega
  have hbase : IntegrableOn
      (fun t ↦ harperRankinEulerDensity y a omega t)
      harperLowerVerticalBand := by
    have hcont : Continuous (fun t ↦ harperRankinEulerDensity y a omega t) := by
      unfold harperRankinEulerDensity harperRankinEulerFactor
      fun_prop
    exact hcont.integrableOn_Icc
  have hpoint (t : ℝ) (_ht : t ∈ harperLowerVerticalBand) :
      restricted t ≤ harperRankinEulerDensity y a omega t := by
    by_cases hmem : (t, omega) ∈ G
    · simp [restricted, hmem]
    · simp [restricted, hmem, harperRankinEulerDensity_nonneg]
  have hnum :
      (∫ t in harperLowerVerticalBand, restricted t) ≤
        (5 / 4 : ℝ) * (2 * Real.pi) *
          harperSquarefreeShiftedSmoothEnergy y a omega :=
    (setIntegral_mono_on hrestricted hbase
      measurableSet_harperLowerVerticalBand hpoint).trans
        (integral_harperLowerVerticalBand_harperRankinEulerDensity_le
          y omega ha ha1)
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast hy)
  unfold harperRankinRestrictedGraphEnergy
    harperSquarefreeShiftedNormalizedEnergy
  change (4 / 5 : ℝ) *
      (∫ t in harperLowerVerticalBand, restricted t) /
        Real.log (y : ℝ) ≤ _
  apply (div_le_div_iff_of_pos_right hlog).2
  nlinarith



theorem integral_harperRankinRestrictedGraphEnergy_eq_tiltedProbabilities
    {y : ℕ} (a : ℝ) {G : Set (ℝ × Problem520.Omega)}
    (hG : MeasurableSet G)
    (A : ℝ → Set (Problem520.HarperPrimeCube y))
    (hsection : ∀ t omega,
      (t, omega) ∈ G ↔ Problem520.harperPrimeRestriction y omega ∈ A t) :
    (∫ omega, harperRankinRestrictedGraphEnergy y a G omega ∂Problem520.μ) =
      (4 / 5 : ℝ) *
        (harperRankinPrimeEnergyNormalizer y a / Real.log (y : ℝ)) *
          ∫ t in harperLowerVerticalBand,
            (harperRankinTiltedCubeLaw y a t).real (A t) := by
  let nu : Measure ℝ := volume.restrict harperLowerVerticalBand
  let F : ℝ × Problem520.Omega → ℝ := fun w ↦
    G.indicator (fun z : ℝ × Problem520.Omega ↦
      harperRankinEulerDensity y a z.2 z.1) w
  have hF : Integrable F (nu.prod Problem520.μ) := by
    simpa only [nu, F] using
      integrable_harperRankinGraphDensity_prod y a hG
  have hswap :
      (∫ omega, ∫ t, F (t, omega) ∂nu ∂Problem520.μ) =
        ∫ t, ∫ omega, F (t, omega) ∂Problem520.μ ∂nu :=
    (integral_prod_symm F hF).symm.trans (integral_prod F hF)
  have hinner (t : ℝ) :
      (∫ omega, F (t, omega) ∂Problem520.μ) =
        harperRankinPrimeEnergyNormalizer y a *
          (harperRankinTiltedCubeLaw y a t).real (A t) := by
    let P : Set Problem520.Omega :=
      Problem520.harperPrimeRestriction y ⁻¹' A t
    have hA : MeasurableSet (A t) := Set.toFinite (A t) |>.measurableSet
    have hP : MeasurableSet P :=
      hA.preimage (Problem520.measurable_harperPrimeRestriction y)
    have hfun : (fun omega ↦ F (t, omega)) =
        P.indicator (fun omega ↦ harperRankinEulerDensity y a omega t) := by
      funext omega
      by_cases hmem : omega ∈ P
      · have hGmem : (t, omega) ∈ G := (hsection t omega).2 hmem
        simp [F, P, hmem, hGmem]
      · have hGnot : (t, omega) ∉ G := by
          intro hmemG
          exact hmem ((hsection t omega).1 hmemG)
        simp [F, P, hmem, hGnot]
    rw [hfun, integral_indicator hP]
    have hdensity :
        (fun omega ↦ harperRankinEulerDensity y a omega t) =
          fun omega ↦ harperRankinPrimeEnergyNormalizer y a *
            normalizedHarperRankinEulerDensity y a omega t := by
      funext omega
      unfold normalizedHarperRankinEulerDensity
      field_simp [(harperRankinPrimeEnergyNormalizer_pos y a).ne']
    rw [hdensity, integral_const_mul,
      harperRankinTiltedCubeLaw_real_apply_eq_omega]
  have houter :
      (∫ t, ∫ omega, F (t, omega) ∂Problem520.μ ∂nu) =
        harperRankinPrimeEnergyNormalizer y a *
          ∫ t in harperLowerVerticalBand,
            (harperRankinTiltedCubeLaw y a t).real (A t) := by
    rw [show (fun t ↦ ∫ omega, F (t, omega) ∂Problem520.μ) =
        fun t ↦ harperRankinPrimeEnergyNormalizer y a *
          (harperRankinTiltedCubeLaw y a t).real (A t) by
      funext t
      exact hinner t]
    rw [integral_const_mul]
  have hraw := hswap.trans houter
  unfold harperRankinRestrictedGraphEnergy
  rw [integral_div, integral_const_mul]
  change ((4 / 5 : ℝ) *
      (∫ omega, ∫ t, F (t, omega) ∂nu ∂Problem520.μ)) /
        Real.log (y : ℝ) = _
  rw [hraw]
  ring

theorem integrableOn_harperRankinTiltedCubeLaw_real_of_graph
    {y : ℕ} (a : ℝ) {G : Set (ℝ × Problem520.Omega)}
    (hG : MeasurableSet G)
    (A : ℝ → Set (Problem520.HarperPrimeCube y))
    (hsection : ∀ t omega,
      (t, omega) ∈ G ↔ Problem520.harperPrimeRestriction y omega ∈ A t) :
    IntegrableOn
      (fun t ↦ (harperRankinTiltedCubeLaw y a t).real (A t))
      harperLowerVerticalBand := by
  let nu : Measure ℝ := volume.restrict harperLowerVerticalBand
  let F : ℝ × Problem520.Omega → ℝ := fun w ↦
    G.indicator (fun z : ℝ × Problem520.Omega ↦
      harperRankinEulerDensity y a z.2 z.1) w
  have hF : Integrable F (nu.prod Problem520.μ) := by
    simpa only [nu, F] using
      integrable_harperRankinGraphDensity_prod y a hG
  have hinner (t : ℝ) :
      (∫ omega, F (t, omega) ∂Problem520.μ) =
        harperRankinPrimeEnergyNormalizer y a *
          (harperRankinTiltedCubeLaw y a t).real (A t) := by
    let P : Set Problem520.Omega :=
      Problem520.harperPrimeRestriction y ⁻¹' A t
    have hA : MeasurableSet (A t) := Set.toFinite (A t) |>.measurableSet
    have hP : MeasurableSet P :=
      hA.preimage (Problem520.measurable_harperPrimeRestriction y)
    have hfun : (fun omega ↦ F (t, omega)) =
        P.indicator (fun omega ↦ harperRankinEulerDensity y a omega t) := by
      funext omega
      by_cases hmem : omega ∈ P
      · have hGmem : (t, omega) ∈ G := (hsection t omega).2 hmem
        simp [F, P, hmem, hGmem]
      · have hGnot : (t, omega) ∉ G := by
          intro hmemG
          exact hmem ((hsection t omega).1 hmemG)
        simp [F, P, hmem, hGnot]
    rw [hfun, integral_indicator hP]
    have hdensity :
        (fun omega ↦ harperRankinEulerDensity y a omega t) =
          fun omega ↦ harperRankinPrimeEnergyNormalizer y a *
            normalizedHarperRankinEulerDensity y a omega t := by
      funext omega
      unfold normalizedHarperRankinEulerDensity
      field_simp [(harperRankinPrimeEnergyNormalizer_pos y a).ne']
    rw [hdensity, integral_const_mul,
      harperRankinTiltedCubeLaw_real_apply_eq_omega]
  have hmul : Integrable
      (fun t ↦ harperRankinPrimeEnergyNormalizer y a *
        (harperRankinTiltedCubeLaw y a t).real (A t)) nu := by
    rw [← show (fun t ↦ ∫ omega, F (t, omega) ∂Problem520.μ) =
        fun t ↦ harperRankinPrimeEnergyNormalizer y a *
          (harperRankinTiltedCubeLaw y a t).real (A t) by
      funext t
      exact hinner t]
    exact hF.integral_prod_left
  have hdiv := hmul.div_const (harperRankinPrimeEnergyNormalizer y a)
  simp only [mul_div_cancel_left₀ _
    (harperRankinPrimeEnergyNormalizer_pos y a).ne'] at hdiv
  exact hdiv



theorem integral_harperRankinRestrictedGraphEnergy_lower_of_tiltedProbabilities
    {V : ℝ} (hV : 0 ≤ V) {y : ℕ} (hy : 4 ≤ y)
    {G : Set (ℝ × Problem520.Omega)} (hG : MeasurableSet G)
    (A : ℝ → Set (Problem520.HarperPrimeCube y))
    (hsection : ∀ t omega,
      (t, omega) ∈ G ↔ Problem520.harperPrimeRestriction y omega ∈ A t)
    {delta K : ℝ} (hdelta : 0 ≤ delta) (hK : 0 ≤ K)
    (hprob : ∀ t ∈ harperLowerVerticalBand,
      delta * K ≤
        (harperRankinTiltedCubeLaw y
          (4 * V / Real.log (y : ℝ)) t).real (A t)) :
    ((2 / 15 : ℝ) *
        ((1 / 2 : ℝ) *
          Real.exp (-8 * V *
            (1 + (Real.log 4 + 4) / Real.log 4))) * delta) * K ≤
      ∫ omega,
        harperRankinRestrictedGraphEnergy y
          (4 * V / Real.log (y : ℝ)) G omega ∂Problem520.μ := by
  let a : ℝ := 4 * V / Real.log (y : ℝ)
  let cV : ℝ := (1 / 2 : ℝ) *
    Real.exp (-8 * V * (1 + (Real.log 4 + 4) / Real.log 4))
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hnormalizer : cV ≤
      harperRankinPrimeEnergyNormalizer y a / Real.log (y : ℝ) := by
    rw [le_div_iff₀ hlog]
    simpa only [cV, a] using exp_rankinNormalizerConstant_mul_log_le hV hy
  have hprobInt := integrableOn_harperRankinTiltedCubeLaw_real_of_graph
    a hG A hsection
  have hconstInt : IntegrableOn (fun _t : ℝ ↦ delta * K)
      harperLowerVerticalBand := integrableOn_const (by
    simp [harperLowerVerticalBand, Real.volume_Icc])
  have hintegral : (delta * K) / 6 ≤
      ∫ t in harperLowerVerticalBand,
        (harperRankinTiltedCubeLaw y a t).real (A t) := by
    have hmono := setIntegral_mono_on hconstInt hprobInt
      measurableSet_harperLowerVerticalBand (by
        intro t ht
        simpa only [a] using hprob t ht)
    calc
      (delta * K) / 6 =
          ∫ _t in harperLowerVerticalBand, delta * K := by
        norm_num [harperLowerVerticalBand, Real.volume_Icc] <;> ring
      _ ≤ _ := hmono
  rw [integral_harperRankinRestrictedGraphEnergy_eq_tiltedProbabilities
    a hG A hsection]
  have hcV : 0 ≤ cV := by dsimp only [cV]; positivity
  have hprobNonneg : 0 ≤ (delta * K) / 6 := by positivity
  have hnormalizerNonneg :
      0 ≤ harperRankinPrimeEnergyNormalizer y a / Real.log (y : ℝ) :=
    hcV.trans hnormalizer
  calc
    ((2 / 15 : ℝ) * cV * delta) * K =
        (4 / 5 : ℝ) * cV * ((delta * K) / 6) := by ring
    _ ≤ (4 / 5 : ℝ) *
          (harperRankinPrimeEnergyNormalizer y a / Real.log (y : ℝ)) *
            ((delta * K) / 6) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnormalizer (by norm_num)) hprobNonneg
    _ ≤ (4 / 5 : ℝ) *
          (harperRankinPrimeEnergyNormalizer y a / Real.log (y : ℝ)) *
            ∫ t in harperLowerVerticalBand,
              (harperRankinTiltedCubeLaw y a t).real (A t) := by
      exact mul_le_mul_of_nonneg_left hintegral
        (mul_nonneg (by norm_num) hnormalizerNonneg)






theorem exists_harperRankinLogBallotRestrictedGraph_firstMoment
    (V : ℝ) (hV : 0 ≤ V) :
    ∃ c : ℝ, 0 < c ∧ ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y → 4 ≤ y →
      let a : ℝ := 4 * V / Real.log (y : ℝ)
      ∃ G : Set (ℝ × Problem520.Omega), MeasurableSet G ∧
        (∀ omega,
          harperRankinRestrictedGraphEnergy y a G omega ≤
            harperSquarefreeShiftedNormalizedEnergy y a omega) ∧
        Integrable (harperRankinRestrictedGraphEnergy y a G) Problem520.μ ∧
        c * harperInitialCriticalScale y ≤
          ∫ omega, harperRankinRestrictedGraphEnergy y a G omega
            ∂Problem520.μ := by
  obtain ⟨delta, hdelta, gap, J, hone⟩ :=
    exists_gap_harperRankinLogBallotFixedStart_cube_ge_criticalScale V hV
  obtain ⟨Ylog, hYlog⟩ := exists_nat_gt (Real.exp (4 * V))
  let Yroom : ℕ := Problem520.harperBlockEndpoint (J + gap + 1)
  let Y : ℕ := max 4 (max Ylog Yroom)
  let cV : ℝ := (1 / 2 : ℝ) *
    Real.exp (-8 * V * (1 + (Real.log 4 + 4) / Real.log 4))
  let c : ℝ := (2 / 15 : ℝ) * cV * delta
  have hcV : 0 < cV := by dsimp only [cV]; positivity
  refine ⟨c, by dsimp only [c]; positivity, Y, ?_⟩
  intro y hyY hy4
  have hyLog : Ylog ≤ y :=
    (le_max_left Ylog Yroom).trans
      ((le_max_right 4 (max Ylog Yroom)).trans hyY)
  have hyRoom : Yroom ≤ y :=
    (le_max_right Ylog Yroom).trans
      ((le_max_right 4 (max Ylog Yroom)).trans hyY)
  let a : ℝ := 4 * V / Real.log (y : ℝ)
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hexpY : Real.exp (4 * V) < (y : ℝ) := by
    exact hYlog.trans_le (by exact_mod_cast hyLog)
  have hfourVlog : 4 * V < Real.log (y : ℝ) := by
    rw [← Real.exp_lt_exp]
    simpa only [Real.exp_log (by positivity : (0 : ℝ) < y)] using hexpY
  have ha1 : a ≤ 1 := by
    dsimp only [a]
    exact (div_le_one hlog).2 hfourVlog.le
  have hroom : J + gap + 5 ≤ Problem520.harperAvailableLogScale y := by
    have hendpoint : Problem520.harperBlockEndpoint (J + gap + 1) ≤ y :=
      hyRoom
    have h := Problem520.add_four_le_harperAvailableLogScale_of_blockEndpoint_le
      hendpoint
    omega
  let n : ℕ := Problem520.harperEconomicalPathLength y J gap
  have hn : 0 < n := by
    dsimp only [n]
    exact Problem520.harperEconomicalPathLength_pos hroom
  have hyne : y ≠ 0 := by omega
  have hfit : Problem520.harperEconomicalStart J gap + 4 ≤
      Problem520.harperAvailableLogScale y := by
    simp only [Problem520.harperEconomicalStart]
    omega
  have hendpoint : Problem520.harperBlockEndpoint (J + n + gap) ≤ y := by
    have h := Problem520.harperBlockEndpoint_economicalStart_add_le
      hyne hfit (m := n) le_rfl
    simpa only [Problem520.harperEconomicalStart, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using h
  let G : Set (ℝ × Problem520.Omega) :=
    harperRankinLogBallotGraph y J n a
  let A : ℝ → Set (Problem520.HarperPrimeCube y) := fun t ↦
    harperRankinLogBallotCubeEvent y J n a t
  have hG : MeasurableSet G := by
    simpa only [G] using measurableSet_harperRankinLogBallotGraph y J n a
  have hprob : ∀ t ∈ harperLowerVerticalBand,
      delta * harperInitialCriticalScale y ≤
        (harperRankinTiltedCubeLaw y a t).real (A t) := by
    intro t ht
    simpa only [a, A] using
      hone J le_rfl n y hn hy4 hendpoint t ht
  refine ⟨G, hG, ?_, ?_, ?_⟩
  · intro omega
    exact harperRankinRestrictedGraphEnergy_le_shiftedNormalized
      (by omega) ha ha1 hG omega
  · exact integrable_harperRankinRestrictedGraphEnergy a hG
  · simpa only [c, cV, a] using
      integral_harperRankinRestrictedGraphEnergy_lower_of_tiltedProbabilities
        hV hy4 hG A (fun t omega ↦ Iff.rfl) hdelta.le
          (harperInitialCriticalScale_pos hy4).le hprob


end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateLaplaceSmooth.lean.
section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144









noncomputable def candidateRealDirichletHom (ω : Omega) (σ : ℝ) : ℕ →*₀ ℝ where
  toFun n := if n = 0 then 0 else f ω n * Real.exp (-σ * Real.log (n : ℝ))
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    simp only [hm, hn, mul_eq_zero, or_false, if_false]
    rw [f_mul_of_ne_zero ω hm hn, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr hm) (Nat.cast_ne_zero.mpr hn), mul_add,
      Real.exp_add]
    ring

theorem candidateRealDirichletHom_apply {ω : Omega} {σ : ℝ} {n : ℕ} (hn : 0 < n) :
    candidateRealDirichletHom ω σ n = f ω n * Real.exp (-σ * Real.log (n : ℝ)) := by
  simp only [candidateRealDirichletHom, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
    if_neg hn.ne']

theorem norm_candidateRealDirichletHom {ω : Omega} {σ : ℝ} {n : ℕ} (hn : 0 < n) :
    ‖candidateRealDirichletHom ω σ n‖ = Real.exp (-σ * Real.log (n : ℝ)) := by
  rw [candidateRealDirichletHom_apply hn, norm_mul, Real.norm_eq_abs, abs_f,
    one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem norm_candidateRealDirichletHom_prime_lt_one
    (ω : Omega) {σ : ℝ} (hσ : 0 < σ) {p : ℕ} (hp : p.Prime) :
    ‖candidateRealDirichletHom ω σ p‖ < 1 := by
  rw [norm_candidateRealDirichletHom hp.pos, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hσ)
    (Real.log_pos (by exact_mod_cast hp.one_lt))

theorem candidateRealDirichletHom_smooth_hasSum
    (ω : Omega) (X : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : (X + 1).smoothNumbers ↦ ‖candidateRealDirichletHom ω σ n‖) ∧
      HasSum (fun n : (X + 1).smoothNumbers ↦ candidateRealDirichletHom ω σ n)
        (∏ p ∈ (X + 1).primesBelow, (1 - candidateRealDirichletHom ω σ p)⁻¹) :=
  EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := (candidateRealDirichletHom ω σ).toMonoidHom)
    (norm_candidateRealDirichletHom_prime_lt_one ω hσ) (X + 1)

theorem candidateRealDirichletHom_smooth_product_pos
    (ω : Omega) (X : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    0 < ∏ p ∈ (X + 1).primesBelow, (1 - candidateRealDirichletHom ω σ p)⁻¹ := by
  apply Finset.prod_pos
  intro p hp
  apply inv_pos.mpr
  have h := norm_candidateRealDirichletHom_prime_lt_one ω hσ
    (Nat.prime_of_mem_primesBelow hp)
  have hle := le_abs_self (candidateRealDirichletHom ω σ p)
  rw [Real.norm_eq_abs] at h
  linarith


noncomputable def candidateLaplaceAtom (σ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (Set.Ici (Real.log (n : ℝ))).indicator (fun t ↦ Real.exp (-σ * t)) t

theorem integrable_candidateLaplaceAtom {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    Integrable (candidateLaplaceAtom σ n) volume := by
  apply (integrable_indicator_iff measurableSet_Ici).mpr
  exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hσ) _)

theorem integral_candidateLaplaceAtom {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    (∫ t, candidateLaplaceAtom σ n t) = Real.exp (-σ * Real.log (n : ℝ)) / σ := by
  unfold candidateLaplaceAtom
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (neg_neg_of_pos hσ)]
  simp

theorem candidateLaplaceAtom_nonneg (σ : ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ candidateLaplaceAtom σ n t :=
  Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _



theorem tsum_candidateLaplaceAtoms_eq_smoothSum
    (ω : Omega) (X : ℕ) (σ t : ℝ) :
    (∑' n : (X + 1).smoothNumbers, f ω n * candidateLaplaceAtom σ n t) =
      Real.exp (-σ * t) * smoothSum ω X ⌊Real.exp t⌋₊ := by
  classical
  rw [tsum_subtype (X + 1).smoothNumbers (fun n ↦ f ω n * candidateLaplaceAtom σ n t)]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊Real.exp t⌋₊)]
  · unfold smoothSum
    rw [Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have hnpos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hlog : Real.log (n : ℝ) ≤ t :=
      (Real.log_le_iff_le_exp (by exact_mod_cast hnpos)).mpr
        ((Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hn).2)
    have hs := mem_smoothNumbers_succ_iff_isXSmooth (y := X) hnpos.ne'
    by_cases hsm : IsXSmooth X n
    · simp only [Set.indicator, hs, hsm, if_true, candidateLaplaceAtom,
        Set.mem_Ici, hlog]
      ring
    · simp only [Set.indicator, hs, hsm, if_false, mul_zero]
  · intro n hn
    by_cases hsm : n ∈ (X + 1).smoothNumbers
    · have hnpos := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers hsm)
      have hlog : ¬ Real.log (n : ℝ) ≤ t := by
        intro hlog
        apply hn
        exact Finset.mem_Icc.mpr ⟨hnpos,
          (Nat.le_floor_iff (Real.exp_pos _).le).mpr
            ((Real.log_le_iff_le_exp (by exact_mod_cast hnpos)).mp hlog)⟩
      simp only [Set.indicator, hsm, if_true, candidateLaplaceAtom, Set.mem_Ici,
        hlog, if_false, mul_zero]
    · simp only [Set.indicator, hsm, if_false]




theorem summable_integral_norm_candidateLaplaceAtoms
    (ω : Omega) (X : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : (X + 1).smoothNumbers ↦
      ∫ t, ‖f ω n * candidateLaplaceAtom σ n t‖) := by
  have hnpos (n : (X + 1).smoothNumbers) : 0 < (n : ℕ) :=
    Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers n.property)
  have heq (n : (X + 1).smoothNumbers) :
      (∫ t, ‖f ω n * candidateLaplaceAtom σ n t‖) =
        ‖candidateRealDirichletHom ω σ n‖ / σ := by
    rw [norm_candidateRealDirichletHom (hnpos n)]
    simp_rw [norm_mul, Real.norm_eq_abs, abs_f, one_mul,
      abs_of_nonneg (candidateLaplaceAtom_nonneg σ _ _)]
    rw [integral_candidateLaplaceAtom hσ]
  simp_rw [heq]
  exact (candidateRealDirichletHom_smooth_hasSum ω X hσ).1.div_const σ



theorem candidate_integral_smoothSum_exp_eq_product
    (ω : Omega) (X : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ t, Real.exp (-σ * t) * smoothSum ω X ⌊Real.exp t⌋₊) =
      (∏ p ∈ (X + 1).primesBelow, (1 - candidateRealDirichletHom ω σ p)⁻¹) / σ := by
  have h := integral_tsum_of_summable_integral_norm
    (fun n : (X + 1).smoothNumbers ↦
      (integrable_candidateLaplaceAtom hσ (n : ℕ)).const_mul (f ω n))
    (summable_integral_norm_candidateLaplaceAtoms ω X hσ)
  have heq (n : (X + 1).smoothNumbers) :
      (∫ t, f ω n * candidateLaplaceAtom σ n t) = candidateRealDirichletHom ω σ n / σ := by
    rw [integral_const_mul, integral_candidateLaplaceAtom hσ,
      candidateRealDirichletHom_apply
        (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_smoothNumbers n.property))]
    ring
  simp_rw [heq, tsum_candidateLaplaceAtoms_eq_smoothSum] at h
  rw [tsum_div_const, (candidateRealDirichletHom_smooth_hasSum ω X hσ).2.tsum_eq] at h
  exact h.symm



theorem candidate_logOld_eq_smoothSum_div_exp
    (ω : Omega) (X : ℕ) (t : ℝ) :
    harperCandidateLogOld ω X t = smoothSum ω X ⌊Real.exp t⌋₊ / Real.exp (t / 2) := by
  unfold harperCandidateLogOld smoothProcess harperCandidateLogNormalization
  by_cases hN : ⌊Real.exp t⌋₊ = 0
  · simp [hN, smoothSum]
  · have hsqrt : Real.sqrt (⌊Real.exp t⌋₊ : ℝ) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))
    field_simp

theorem candidate_weighted_logOld_eq_smoothSum_exp
    (ω : Omega) (X : ℕ) (T t : ℝ) :
    Real.exp (-t / T) * harperCandidateLogOld ω X t =
      Real.exp (-(1 / 2 + T⁻¹) * t) * smoothSum ω X ⌊Real.exp t⌋₊ := by
  rw [candidate_logOld_eq_smoothSum_div_exp]
  calc
    _ = (Real.exp (-t / T) * Real.exp (-(t / 2))) *
        smoothSum ω X ⌊Real.exp t⌋₊ := by rw [Real.exp_neg]; ring
    _ = _ := by
      rw [← Real.exp_add]
      congr 2
      ring


theorem candidate_integral_laplace_logOld_eq_product
    (ω : Omega) (X : ℕ) {T : ℝ} (hT : 0 < T) :
    (∫ t in Ioi 0, Real.exp (-t / T) * harperCandidateLogOld ω X t) =
      (∏ p ∈ (X + 1).primesBelow,
        (1 - candidateRealDirichletHom ω (1 / 2 + T⁻¹) p)⁻¹) / (1 / 2 + T⁻¹) := by
  simp_rw [candidate_weighted_logOld_eq_smoothSum_exp]
  rw [← integral_Ici_eq_integral_Ioi]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact candidate_integral_smoothSum_exp_eq_product ω X (by positivity)
  · intro t ht
    have htneg : t < 0 := not_le.mp ht
    have hfloor : ⌊Real.exp t⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr htneg)
    simp [hfloor, smoothSum]



theorem candidate_integral_laplace_logOld_pos
    (ω : Omega) (X : ℕ) {T : ℝ} (hT : 0 < T) :
    0 < ∫ t in Ioi 0, Real.exp (-t / T) * harperCandidateLogOld ω X t := by
  rw [candidate_integral_laplace_logOld_eq_product ω X hT]
  exact div_pos (candidateRealDirichletHom_smooth_product_pos ω X (by positivity))
    (by positivity)


theorem candidate_integral_laplace_logOld_nonneg
    (ω : Omega) (X : ℕ) {T : ℝ} (hT : 0 < T) :
    0 ≤ ∫ t in Ioi 0, Real.exp (-t / T) * harperCandidateLogOld ω X t :=
  (candidate_integral_laplace_logOld_pos ω X hT).le

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateSpectralTail.lean.
section

open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal NNReal

namespace Erdos.Problem1144



theorem candidate_squarefree_dirichletMass_le {σ : ℝ} (hσ : 0 < σ) :
    (∑' n : ℕ, (n : ℝ) ^ (-(1 + 2 * σ))) ≤ 1 + 1 / (2 * σ) := by
  have hp : 1 < 1 + 2 * σ := by linarith
  have hz := ZetaAsymptotics.zeta_limit_aux1 hp
  have hnonneg : 0 ≤ (1 + 2 * σ) * ZetaAsymptotics.termTSum (1 + 2 * σ) :=
    mul_nonneg (by linarith) (tsum_nonneg fun n => ZetaAsymptotics.term_nonneg _ _)
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + 2 * σ))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  rw [hsum.tsum_eq_zero_add]
  rw [Nat.cast_zero, Real.zero_rpow (by linarith : -(1 + 2 * σ) ≠ 0), zero_add]
  have heq : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(1 + 2 * σ))) =
      ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ (1 + 2 * σ) := by
    apply tsum_congr
    intro n
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
    simp only [Nat.cast_add, Nat.cast_one, one_div]
  rw [heq]
  have hd : 1 + 2 * σ - 1 = 2 * σ := by ring
  rw [hd] at hz
  linarith


noncomputable def candidateSquarefreeAngularFourier (ω : Omega) (σ τ : ℝ) : ℂ :=
  Fourier.fourierIntegral Real.fourierChar volume
    (fun t => ((Real.exp (-σ * t) * harperCandidateSquarefreeLogProcess ω t : ℝ) : ℂ))
    (τ / (2 * Real.pi))



theorem measurable_candidateSquarefreeAngularFourier (σ : ℝ) :
    Measurable fun z : Omega × ℝ => candidateSquarefreeAngularFourier z.1 σ z.2 := by
  let K : ℝ × (Omega × ℝ) → ℂ := fun z =>
    Real.fourierChar (-(z.1 * (z.2.2 / (2 * Real.pi)))) •
      ((Real.exp (-σ * z.1) * harperCandidateSquarefreeLogProcess z.2.1 z.1 : ℝ) : ℂ)
  have hproc : Measurable fun z : ℝ × (Omega × ℝ) =>
      harperCandidateSquarefreeLogProcess z.2.1 z.1 :=
    measurable_harperCandidateSquarefreeLogProcess.comp
      (measurable_snd.fst.prodMk measurable_fst)
  have hK : Measurable K := by
    simp only [K, Circle.smul_def, smul_eq_mul]
    exact (Real.continuous_fourierChar.subtype_val.measurable.comp
      (measurable_fst.mul (measurable_snd.snd.div_const (2 * Real.pi))).neg).mul
        (Complex.measurable_ofReal.comp
          ((Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul hproc))
  exact hK.stronglyMeasurable.integral_prod_left.measurable



theorem candidate_integral_squarefreeAngularFourier_norm_sq_le
    {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    (∫ ω, ‖candidateSquarefreeAngularFourier ω σ τ‖ ^ 2 ∂mu) ≤
      (1 + 1 / (2 * σ)) / ((σ + 1 / 2) ^ 2 + τ ^ 2) :=
  (candidate_squarefree_fourier_second_moment hσ τ).2.trans
    (div_le_div_of_nonneg_right (candidate_squarefree_dirichletMass_le hσ) (by positivity))

private theorem candidate_inv_sq_positive_tail {H : ℝ} (hH : 0 < H) :
    IntegrableOn (fun τ : ℝ => 1 / τ ^ 2) (Ioi H) ∧
      (∫ τ in Ioi H, 1 / τ ^ 2) = 1 / H := by
  have heq (τ : ℝ) : τ ^ (-2 : ℝ) = 1 / τ ^ (2 : ℕ) := by
    rw [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat]
    simp only [one_div]
  constructor
  · simpa only [heq] using integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hH
  · have h := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hH
    simpa only [heq, show (-2 : ℝ) + 1 = -1 by norm_num,
      Real.rpow_neg_one, div_neg, div_one, neg_neg, one_div] using h


theorem candidate_inv_sq_absolute_tail {H : ℝ} (hH : 0 < H) :
    IntegrableOn (fun τ : ℝ => 1 / τ ^ 2) {τ | H < |τ|} ∧
      (∫ τ in {τ : ℝ | H < |τ|}, 1 / τ ^ 2) = 2 / H := by
  have hpos := candidate_inv_sq_positive_tail hH
  have hneg : IntegrableOn (fun τ : ℝ => 1 / τ ^ 2) (Iio (-H)) := by
    have hp : IntegrableOn (fun τ : ℝ => 1 / τ ^ 2) (Ioi (-(-H))) := by
      simpa only [neg_neg] using hpos.1
    simpa only [neg_sq] using hp.comp_neg_Iio
  have hnegeq : (∫ τ in Iio (-H), 1 / τ ^ 2) = 1 / H := by
    have h := integral_comp_neg_Iic (-H) (fun τ : ℝ => 1 / τ ^ 2)
    simpa only [neg_neg, neg_sq, hpos.2, integral_Iic_eq_integral_Iio] using h
  have hset : {τ : ℝ | H < |τ|} = Iio (-H) ∪ Ioi H := by
    ext τ
    simp only [mem_setOf_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  rw [hset]
  refine ⟨hneg.union hpos.1, ?_⟩
  rw [setIntegral_union (by
      apply Set.disjoint_left.mpr
      intro τ ht hn
      change τ < -H at ht
      change H < τ at hn
      linarith [ht, hn]) measurableSet_Ioi hneg hpos.1, hnegeq, hpos.2]
  ring



theorem candidate_integrable_squarefree_fourier_tail_product
    {σ H : ℝ} (hσ : 0 < σ) (hH : 0 < H) :
    Integrable (fun z : ℝ × Omega => ‖candidateSquarefreeAngularFourier z.2 σ z.1‖ ^ 2)
      ((volume.restrict {τ : ℝ | H < |τ|}).prod mu) := by
  have hf : Measurable fun z : ℝ × Omega => ‖candidateSquarefreeAngularFourier z.2 σ z.1‖ ^ 2 :=
    ((measurable_candidateSquarefreeAngularFourier σ).comp measurable_swap).norm.pow_const 2
  apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun τ => (candidate_squarefree_fourier_second_moment hσ τ).1
  · apply ((candidate_inv_sq_absolute_tail hH).1.const_mul (1 + 1 / (2 * σ))).mono'
      hf.norm.aestronglyMeasurable.integral_prod_right'
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_id.abs)] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Real.norm_eq_abs, abs_pow, abs_norm]
    calc
      _ ≤ (1 + 1 / (2 * σ)) / ((σ + 1 / 2) ^ 2 + τ ^ 2) :=
        candidate_integral_squarefreeAngularFourier_norm_sq_le hσ τ
      _ ≤ (1 + 1 / (2 * σ)) * (1 / τ ^ 2) := by
        rw [mul_one_div]
        apply div_le_div_of_nonneg_left (by positivity) _ (by nlinarith [sq_nonneg (σ + 1 / 2)])
        exact sq_pos_of_ne_zero (by intro h; simp only [h, abs_zero] at hτ; linarith)



theorem candidate_integral_squarefree_fourier_tail_le
    {σ H : ℝ} (hσ : 0 < σ) (hH : 0 < H) :
    (∫ ω, (∫ τ in {τ : ℝ | H < |τ|},
      ‖candidateSquarefreeAngularFourier ω σ τ‖ ^ 2) ∂mu) ≤
        2 * (1 + 1 / (2 * σ)) / H := by
  have hi := candidate_integrable_squarefree_fourier_tail_product hσ hH
  rw [← integral_integral_swap (f := fun τ ω =>
    ‖candidateSquarefreeAngularFourier ω σ τ‖ ^ 2) hi]
  have hbound : ∀ᵐ τ ∂volume.restrict {τ : ℝ | H < |τ|},
      (∫ ω, ‖candidateSquarefreeAngularFourier ω σ τ‖ ^ 2 ∂mu) ≤
        (1 + 1 / (2 * σ)) * (1 / τ ^ 2) := by
    filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_id.abs)] with τ hτ
    apply (candidate_integral_squarefreeAngularFourier_norm_sq_le hσ τ).trans
    rw [mul_one_div]
    apply div_le_div_of_nonneg_left (by positivity) _ (by nlinarith [sq_nonneg (σ + 1 / 2)])
    exact sq_pos_of_ne_zero (by intro h; simp only [h, abs_zero] at hτ; linarith)
  have h := integral_mono_ae hi.integral_prod_left
    ((candidate_inv_sq_absolute_tail hH).1.const_mul (1 + 1 / (2 * σ))) hbound
  rw [integral_const_mul, (candidate_inv_sq_absolute_tail hH).2] at h
  convert h using 1
  ring



noncomputable def candidateSquarefreeSpectralTailVariance (ω : Omega) (σ H : ℝ) : ℝ :=
  σ / (2 * Real.pi) * ∫ τ in {τ : ℝ | H < |τ|},
    ‖candidateSquarefreeAngularFourier ω σ τ‖ ^ 2



theorem candidateSquarefreeSpectralTailVariance_eq_density_integral
    (ω : Omega) {σ : ℝ} (hσ : 0 < σ) (H : ℝ) :
    candidateSquarefreeSpectralTailVariance ω σ H =
      ∫ τ in {τ : ℝ | H < |τ|},
        candidateLogSpectralDensity (harperCandidateSquarefreeLogProcess ω) σ (1 / σ) τ := by
  simp only [candidateSquarefreeSpectralTailVariance, candidateSquarefreeAngularFourier,
    candidateLogSpectralDensity, integral_div]
  field_simp

theorem candidateSquarefreeSpectralTailVariance_nonneg
    (ω : Omega) {σ : ℝ} (hσ : 0 ≤ σ) (H : ℝ) :
    0 ≤ candidateSquarefreeSpectralTailVariance ω σ H := by
  unfold candidateSquarefreeSpectralTailVariance
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)

theorem measurable_candidateSquarefreeSpectralTailVariance (σ H : ℝ) :
    Measurable (fun ω => candidateSquarefreeSpectralTailVariance ω σ H) := by
  have hf := (measurable_candidateSquarefreeAngularFourier σ).norm.pow_const 2
  have hi := StronglyMeasurable.integral_prod_right
    (f := fun ω τ => ‖candidateSquarefreeAngularFourier ω σ τ‖ ^ 2) hf.stronglyMeasurable
    (ν := volume.restrict {τ : ℝ | H < |τ|})
  exact measurable_const.mul hi.measurable

theorem candidate_integrable_squarefreeSpectralTailVariance
    {σ H : ℝ} (hσ : 0 < σ) (hH : 0 < H) :
    Integrable (fun ω => candidateSquarefreeSpectralTailVariance ω σ H) mu :=
  (candidate_integrable_squarefree_fourier_tail_product hσ hH).integral_prod_right.const_mul _



theorem candidate_integral_squarefreeSpectralTailVariance_le
    {σ H : ℝ} (hσ : 0 < σ) (hH : 0 < H) :
    (∫ ω, candidateSquarefreeSpectralTailVariance ω σ H ∂mu) ≤
      (σ + 1 / 2) / (Real.pi * H) := by
  simp only [candidateSquarefreeSpectralTailVariance]
  rw [integral_const_mul]
  have h := mul_le_mul_of_nonneg_left (candidate_integral_squarefree_fourier_tail_le hσ hH)
    (show 0 ≤ σ / (2 * Real.pi) by positivity)
  convert h using 1
  field_simp



theorem candidateCylinderLaw_integral_nonneg_le
    (s : Finset ℕ) (η : s → Bool) {f : Omega → ℝ}
    (hi : Integrable f mu) (hn : ∀ ω, 0 ≤ f ω) :
    Integrable f (candidateCylinderLaw s η) ∧
      (∫ ω, f ω ∂candidateCylinderLaw s η) ≤
        (∫ ω, f ω ∂mu) / mu.real (candidateCylinder s η) := by
  constructor
  · exact hi.restrict.smul_measure (ENNReal.inv_ne_top.mpr (mu_candidateCylinder_ne_zero s η))
  · rw [candidateCylinderLaw, ProbabilityTheory.cond, integral_smul_measure,
      ENNReal.toReal_inv]
    change (mu.real (candidateCylinder s η))⁻¹ * (∫ ω in candidateCylinder s η, f ω ∂mu) ≤ _
    have h := setIntegral_le_integral hi (ae_of_all _ hn) (s := candidateCylinder s η)
    simpa only [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left h
        (inv_nonneg.mpr (show 0 ≤ mu.real (candidateCylinder s η) from measureReal_nonneg))



theorem candidateCylinderLaw_integral_squarefreeSpectralTailVariance_le
    (s : Finset ℕ) (η : s → Bool) {σ H : ℝ} (hσ : 0 < σ) (hH : 0 < H) :
    Integrable (fun ω => candidateSquarefreeSpectralTailVariance ω σ H)
      (candidateCylinderLaw s η) ∧
    (∫ ω, candidateSquarefreeSpectralTailVariance ω σ H ∂candidateCylinderLaw s η) ≤
      (σ + 1 / 2) / (Real.pi * H * mu.real (candidateCylinder s η)) := by
  have h := candidateCylinderLaw_integral_nonneg_le s η
    (candidate_integrable_squarefreeSpectralTailVariance hσ hH)
    (fun ω => candidateSquarefreeSpectralTailVariance_nonneg ω hσ.le H)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right (candidate_integral_squarefreeSpectralTailVariance_le hσ hH)
    measureReal_nonneg



theorem candidate_gaussian_maximum_tail_le_squarefreeSpectralTail
    {Ξ ι : Type*} [MeasurableSpace Ξ] [Fintype ι] [Nonempty ι]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    (s : Finset ℕ) (η : s → Bool) {d H r : ℝ} (hd : 0 < d) (hH : 0 < H)
    {X : ι → Omega × Ξ → ℝ} {v : Omega → ι → ℝ≥0}
    (hXmeas : ∀ i, Measurable (X i))
    (hX : ∀ ω i, P.map (fun ξ => X i (ω, ξ)) = ProbabilityTheory.gaussianReal 0 (v ω i))
    (hv : ∀ ω i, (v ω i : ℝ) ≤ candidateSquarefreeSpectralTailVariance ω d H)
    (hr : 0 < r) :
    ((candidateCylinderLaw s η).prod P).real {z | ∃ i, r ≤ |X i z|} ≤
      4 * Real.log (2 * Fintype.card ι) *
        ((d + 1 / 2) / (Real.pi * H * mu.real (candidateCylinder s η))) / r ^ 2 +
        1 / (2 * Fintype.card ι) := by
  let V : Omega → ℝ≥0 := fun ω => ⟨candidateSquarefreeSpectralTailVariance ω d H,
    candidateSquarefreeSpectralTailVariance_nonneg ω hd.le H⟩
  have hVi := candidateCylinderLaw_integral_squarefreeSpectralTailVariance_le s η hd hH
  have h := candidate_gaussian_maximum_tail_le_log_variance
    (V := V) hXmeas ((measurable_candidateSquarefreeSpectralTailVariance d H).subtype_mk)
    hX (fun ω i => hv ω i) hVi.1 hr
  apply h.trans
  apply add_le_add _ le_rfl
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left hVi.2
  have hn : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))


end Erdos.Problem1144

end
