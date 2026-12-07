import Conjectures.Erdos.P1144.Part48
import Conjectures.Erdos.P1144.Part17
import Conjectures.Erdos.P1144.Part24
import Conjectures.Erdos.P1144.Part47
import Conjectures.Erdos.P1144.Part28
import Conjectures.Erdos.P1144.Part37
import Conjectures.Erdos.P1144.Part46
import Conjectures.Erdos.P1144.Part43
import Conjectures.Erdos.P1144.Part19
import Conjectures.Erdos.P1144.Part40
import Conjectures.Erdos.P1144.Part45
import Mathlib.Topology.Order.LiminfLimsup

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperCandidateCovariancePerronError.lean.
section

open MeasureTheory Set
open scoped Topology

namespace Erdos.Problem1144
noncomputable section



theorem candidate_reciprocal_translate_integral_le {f : ℝ → ℝ}
    (hf : Integrable f) (hf0 : ∀ x, 0 ≤ f x) {T : ℝ} (hT : 0 < T) (B u : ℝ) :
    IntegrableOn (fun r => (1 / r) * f (u - r)) (Icc T B) ∧
      (∫ r in Icc T B, (1 / r) * f (u - r)) ≤ (1 / T) * ∫ x, f x := by
  have hi : IntegrableOn (fun r => (1 / T) * f (u - r)) (Icc T B) :=
    ((hf.comp_sub_left u).restrict).const_mul _
  have hm : AEStronglyMeasurable (fun r => (1 / r) * f (u - r))
      (volume.restrict (Icc T B)) :=
    (measurable_const.div measurable_id).aestronglyMeasurable.mul
      (hf.comp_sub_left u).aestronglyMeasurable.restrict
  have hb : ∀ᵐ r ∂volume.restrict (Icc T B),
      (1 / r) * f (u - r) ≤ (1 / T) * f (u - r) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le hT hr.1) (hf0 _)
  have h0 : ∀ᵐ r ∂volume.restrict (Icc T B), 0 ≤ (1 / r) * f (u - r) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact mul_nonneg (one_div_nonneg.mpr (hT.le.trans hr.1)) (hf0 _)
  have hfi : IntegrableOn (fun r => (1 / r) * f (u - r)) (Icc T B) := by
    apply hi.mono' hm
    filter_upwards [hb, h0] with r hr hr0
    simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr
  refine ⟨hfi, (integral_mono_ae hfi hi hb).trans ?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr hT.le)
  calc
    _ ≤ ∫ r, f (u - r) := integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun r => hf0 _) (hf.comp_sub_left u)
    _ = _ := integral_sub_left_eq_self f volume u



def candidateWhiteEulerCutoffError (Y : ℕ) (ω : Omega) (H T B u : ℝ) : ℝ :=
  ∫ r in Icc T B, (1 / r) *
    ‖candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H (u - r) -
      (harperCandidateSquarefreeLogProcess ω (u - r) : ℂ)‖ ^ 2



theorem candidate_whiteEulerCutoffError_le_time_error (Y : ℕ) (ω : Omega)
    (H B u : ℝ) {T : ℝ} (hT : 0 < T) (hY : ⌊Real.exp (u - T)⌋₊ ≤ Y) :
    candidateWhiteEulerCutoffError Y ω H T B u ≤
      (1 / T) * ∫ x,
        ‖candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H x -
          candidateEulerLogProcess Y ω x‖ ^ 2 := by
  have he : candidateWhiteEulerCutoffError Y ω H T B u =
      ∫ r in Icc T B, (1 / r) *
        ‖candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H (u - r) -
          candidateEulerLogProcess Y ω (u - r)‖ ^ 2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    dsimp only
    rw [candidate_eulerLogProcess_eq_squarefree Y ω
      ((Nat.floor_le_floor (Real.exp_le_exp.mpr (sub_le_sub_left hr.1 u))).trans hY)]
  rw [he]
  exact (candidate_reciprocal_translate_integral_le
    (candidate_integrable_finiteEuler_cutoff_error_sq Y ω H)
    (fun _ => sq_nonneg _) hT B u).2

theorem candidateWhiteEulerCutoffError_nonneg (Y : ℕ) (ω : Omega) (H B u : ℝ)
    {T : ℝ} (hT : 0 ≤ T) : 0 ≤ candidateWhiteEulerCutoffError Y ω H T B u := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact mul_nonneg (one_div_nonneg.mpr (hT.trans hr.1)) (sq_nonneg _)

theorem candidate_measurable_whiteEulerCutoffError (Y : ℕ) (H T B u : ℝ) :
    Measurable (fun ω => candidateWhiteEulerCutoffError Y ω H T B u) := by
  have hP : Measurable (fun z : Omega × ℝ => (z.1, u - z.2)) :=
    measurable_fst.prodMk (measurable_const.sub measurable_snd)
  have hA : Measurable (fun z : Omega × ℝ =>
      candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 z.1) H (u - z.2)) := by
    have hh := (candidate_measurable_finiteEuler_bandInverse Y H).comp hP
    simp only [Function.comp_def] at hh
    exact hh
  have hM : Measurable (fun z : Omega × ℝ =>
      (harperCandidateSquarefreeLogProcess z.1 (u - z.2) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_harperCandidateSquarefreeLogProcess.comp hP)
  have hF : Measurable (fun z : Omega × ℝ => (1 / z.2) *
      ‖candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 z.1) H (u - z.2) -
        (harperCandidateSquarefreeLogProcess z.1 (u - z.2) : ℂ)‖ ^ 2) :=
    (measurable_const.div measurable_snd).mul ((hA.sub hM).norm.pow_const 2)
  exact (hF.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Icc T B))).measurable



theorem candidate_integrable_whiteEulerCutoffError (Y : ℕ) {H T : ℝ}
    (hH : 0 < H) (hT : 0 < T) (B u : ℝ) (hY : ⌊Real.exp (u - T)⌋₊ ≤ Y) :
    Integrable (fun ω => candidateWhiteEulerCutoffError Y ω H T B u) mu := by
  apply ((candidate_integrable_mean_finiteEuler_cutoff_error Y hH).const_mul (1 / T)).mono'
    (candidate_measurable_whiteEulerCutoffError Y H T B u).aestronglyMeasurable
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (candidateWhiteEulerCutoffError_nonneg Y ω H B u hT.le)]
    exact candidate_whiteEulerCutoffError_le_time_error Y ω H B u hT hY



theorem candidate_integral_whiteEulerCutoffError_le (Y : ℕ) {H T : ℝ}
    (hH : 0 < H) (hT : 0 < T) (B u : ℝ) (hY : ⌊Real.exp (u - T)⌋₊ ≤ Y) :
    (∫ ω, candidateWhiteEulerCutoffError Y ω H T B u ∂mu) ≤
      harperRankinPrimeEnergyNormalizer Y 0 / (Real.pi * T * H) := by
  have h := integral_mono (candidate_integrable_whiteEulerCutoffError Y hH hT B u hY)
    ((candidate_integrable_mean_finiteEuler_cutoff_error Y hH).const_mul (1 / T))
    (fun ω => candidate_whiteEulerCutoffError_le_time_error Y ω H B u hT hY)
  rw [integral_const_mul] at h
  refine h.trans ?_
  have hb := mul_le_mul_of_nonneg_left (candidate_integral_finiteEuler_cutoff_error_le Y hH)
    (one_div_nonneg.mpr hT.le)
  convert hb using 1 <;> ring




theorem candidate_exists_whiteEulerCutoffError_uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℕ) (H T B u : ℝ),
      2 ≤ Y → 0 < H → 0 < T → Real.log (Y : ℝ) ≤ T →
      ⌊Real.exp (u - T)⌋₊ ≤ Y →
      (∫ ω, candidateWhiteEulerCutoffError Y ω H T B u ∂mu) ≤ C / H := by
  let C₀ := Real.exp (1 - Real.log (Real.log 2) +
    2 * (Real.log 4 + 4) / Real.log 2)
  refine ⟨C₀ / Real.pi, div_pos (Real.exp_pos _) Real.pi_pos, ?_⟩
  intro Y H T B u hY hH hT hlog hcut
  have hN : harperRankinPrimeEnergyNormalizer Y 0 ≤ C₀ * T := by
    rw [candidate_critical_rankinNormalizer_eq]
    exact (Problem520.primeEnergyNormalizer_le_mertensConstant_mul_log hY).trans
      (mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le)
  refine (candidate_integral_whiteEulerCutoffError_le Y hH hT B u hcut).trans ?_
  refine (div_le_div_of_nonneg_right hN (by positivity)).trans_eq ?_
  field_simp


end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceFrequencyMass.lean.
section

open MeasureTheory Set
open scoped Topology

namespace Erdos.Problem1144



theorem candidate_criticalEuler_norm_sq_eq_cauchyDensity
    (y : ℕ) (ω : Omega) (t : ℝ) :
    ‖candidateEulerAngularApprox y 0 ω t‖ ^ 2 =
      Problem520.harperEulerDensity y ω t / ((1 / 2 : ℝ) ^ 2 + t ^ 2) := by
  rw [candidate_criticalEuler_norm_sq_eq_density]
  congr 1
  unfold harperRankinEulerDensity Problem520.harperEulerDensity
  apply Finset.prod_congr rfl
  intro p hp
  rw [harperRankinEulerFactor_eq, harperRankinEulerRadius_zero,
    Problem520.harperEulerFactor_eq ω (Nat.prime_of_mem_primesBelow hp).pos,
    neg_mul, Real.cos_neg, inv_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  ring


theorem candidate_integral_angularCauchyWeight :
    (∫ t : ℝ, 1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) = 2 * Real.pi := by
  have heq : (fun t : ℝ => 1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) =
      fun t : ℝ => 4 * (1 + (2 * t) ^ 2)⁻¹ := by
    funext t
    field_simp
    <;> ring
  rw [heq, integral_const_mul,
    Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) 2,
    integral_univ_inv_one_add_sq]
  norm_num [smul_eq_mul]
  <;> ring


noncomputable def candidateEulerFrequencyMass (y : ℕ) (I : Set ℝ)
    (G : Set (ℝ × Problem520.Omega)) (ω : Problem520.Omega) : ℝ :=
  ∫ t in I, G.indicator (fun z =>
    Problem520.harperEulerDensity y z.2 z.1 / ((1 / 2 : ℝ) ^ 2 + z.1 ^ 2)) (t, ω)



theorem candidate_eulerFrequencyMass_eq_angular (y : ℕ) (I : Set ℝ)
    (G : Set (ℝ × Problem520.Omega)) (ω : Problem520.Omega) :
    candidateEulerFrequencyMass y I G ω =
      ∫ t in I, G.indicator (fun z => ‖candidateEulerAngularApprox y 0 z.2 z.1‖ ^ 2) (t, ω) := by
  simp_rw [candidate_criticalEuler_norm_sq_eq_cauchyDensity]
  rfl


theorem candidate_eulerFrequencyMass_nonneg (y : ℕ) (I : Set ℝ)
    (G : Set (ℝ × Problem520.Omega)) (ω : Problem520.Omega) :
    0 ≤ candidateEulerFrequencyMass y I G ω := by
  apply integral_nonneg
  intro t
  exact Set.indicator_nonneg (fun z _ => div_nonneg
    (Problem520.harperEulerDensity_nonneg y z.2 z.1) (by positivity)) _



theorem candidate_integrable_eulerFrequencyMass_product (y : ℕ) (I : Set ℝ)
    {G : Set (ℝ × Problem520.Omega)} (hG : MeasurableSet G) :
    Integrable (G.indicator (fun z =>
      Problem520.harperEulerDensity y z.2 z.1 / ((1 / 2 : ℝ) ^ 2 + z.1 ^ 2)))
      ((volume.restrict I).prod Problem520.μ) := by
  apply Integrable.indicator _ hG
  have hk := Problem520.integrable_one_div_harperCauchyKernel.integrableOn (s := I)
  have hmajor := (hk.const_mul (Problem520.harperEulerDensityUniformBound y)).mul_prod
    (integrable_const (1 : ℝ) (μ := Problem520.μ))
  apply hmajor.mono'
    (Problem520.measurable_harperEulerDensity_div_cauchyKernel_joint y).aestronglyMeasurable
  exact ae_of_all _ fun z => by
    have hden : 0 < (1 / 2 : ℝ) ^ 2 + z.1 ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg
      (div_nonneg (Problem520.harperEulerDensity_nonneg y z.2 z.1) hden.le)]
    simpa only [mul_one, mul_one_div] using
      div_le_div_of_nonneg_right (Problem520.harperEulerDensity_le_uniformBound y z.2 z.1) hden.le

theorem candidate_integrable_eulerFrequencyMass (y : ℕ) (I : Set ℝ)
    {G : Set (ℝ × Problem520.Omega)} (hG : MeasurableSet G) :
    Integrable (candidateEulerFrequencyMass y I G) Problem520.μ :=
  (candidate_integrable_eulerFrequencyMass_product y I hG).integral_prod_right


theorem candidate_integral_eulerFrequencyMass_eq (y : ℕ) (I : Set ℝ)
    {G : Set (ℝ × Problem520.Omega)} (hG : MeasurableSet G) :
    (∫ ω, candidateEulerFrequencyMass y I G ω ∂Problem520.μ) =
      ∫ t in I, (∫ ω in {ω | (t, ω) ∈ G},
        Problem520.harperEulerDensity y ω t ∂Problem520.μ) /
          ((1 / 2 : ℝ) ^ 2 + t ^ 2) := by
  unfold candidateEulerFrequencyMass
  rw [← integral_integral_swap (f := fun t ω => G.indicator (fun z =>
      Problem520.harperEulerDensity y z.2 z.1 / ((1 / 2 : ℝ) ^ 2 + z.1 ^ 2)) (t, ω))
    (candidate_integrable_eulerFrequencyMass_product y I hG)]
  apply integral_congr_ae
  filter_upwards [] with t
  have hp : Measurable (fun ω : Problem520.Omega => (t, ω)) :=
    measurable_const.prodMk measurable_id
  have hs : MeasurableSet {ω | (t, ω) ∈ G} := hG.preimage hp
  rw [← integral_div, ← integral_indicator hs]
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by
    by_cases h : (t, ω) ∈ G <;> simp [h]



theorem candidate_integral_eulerFrequencyMass_le (y : ℕ) {I : Set ℝ}
    (hI : MeasurableSet I) {G : Set (ℝ × Problem520.Omega)}
    (hG : MeasurableSet G) {B : ℝ} (hB : 0 ≤ B)
    (hsection : ∀ t ∈ I, (∫ ω in {ω | (t, ω) ∈ G},
      Problem520.harperEulerDensity y ω t ∂Problem520.μ) ≤ B) :
    (∫ ω, candidateEulerFrequencyMass y I G ω ∂Problem520.μ) ≤
      2 * Real.pi * B := by
  have hi := candidate_integrable_eulerFrequencyMass_product y I hG
  have hbound : ∀ᵐ t ∂volume.restrict I,
      (∫ ω, G.indicator (fun z => Problem520.harperEulerDensity y z.2 z.1 /
        ((1 / 2 : ℝ) ^ 2 + z.1 ^ 2)) (t, ω) ∂Problem520.μ) ≤
          B * (1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2)) := by
    filter_upwards [ae_restrict_mem hI] with t ht
    have hp : Measurable (fun ω : Problem520.Omega => (t, ω)) :=
      measurable_const.prodMk measurable_id
    have heq : (∫ ω, G.indicator (fun z => Problem520.harperEulerDensity y z.2 z.1 /
      ((1 / 2 : ℝ) ^ 2 + z.1 ^ 2)) (t, ω) ∂Problem520.μ) =
        (∫ ω in {ω | (t, ω) ∈ G}, Problem520.harperEulerDensity y ω t ∂Problem520.μ) /
          ((1 / 2 : ℝ) ^ 2 + t ^ 2) := by
      have hs : MeasurableSet {ω | (t, ω) ∈ G} := hG.preimage hp
      rw [← integral_div, ← integral_indicator hs]
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by by_cases h : (t, ω) ∈ G <;> simp [h]
    rw [heq, mul_one_div]
    exact div_le_div_of_nonneg_right (hsection t ht) (by positivity)
  have h := integral_mono_ae hi.integral_prod_left
    (Problem520.integrable_one_div_harperCauchyKernel.integrableOn.const_mul B) hbound
  unfold candidateEulerFrequencyMass
  rw [← integral_integral_swap (f := fun t ω => G.indicator (fun z =>
    Problem520.harperEulerDensity y z.2 z.1 / ((1 / 2 : ℝ) ^ 2 + z.1 ^ 2)) (t, ω)) hi]
  apply h.trans
  rw [integral_const_mul]
  calc
    _ ≤ B * ∫ t : ℝ, 1 / ((1 / 2 : ℝ) ^ 2 + t ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ hB
      exact setIntegral_le_integral Problem520.integrable_one_div_harperCauchyKernel
        (ae_of_all _ fun t => by positivity)
    _ = _ := by rw [candidate_integral_angularCauchyWeight]; ring

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateDampedCompleteEnergy.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Erdos.Problem1144


noncomputable def candidateDampedCompleteEnergy (σ : ℝ) (ω : Omega) : ℝ :=
  σ * ∫ t in Ioi (0 : ℝ), Real.exp (-2 * σ * t) * harperCandidateLogProcess ω t ^ 2

theorem measurable_candidateDampedCompleteEnergy (σ : ℝ) :
    Measurable (candidateDampedCompleteEnergy σ) := by
  have hm : Measurable fun z : Omega × ℝ =>
      Real.exp (-2 * σ * z.2) * harperCandidateLogProcess z.1 z.2 ^ 2 :=
    (by fun_prop : Measurable fun z : Omega × ℝ => Real.exp (-2 * σ * z.2)).mul
      (measurable_harperCandidateLogProcess.pow_const 2)
  exact measurable_const.mul (StronglyMeasurable.integral_prod_right
    hm.stronglyMeasurable (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

theorem candidateDampedCompleteEnergy_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (ω : Omega) :
    0 ≤ candidateDampedCompleteEnergy σ ω := by
  exact mul_nonneg hσ (integral_nonneg fun _ => by positivity)



theorem candidateCylinderLaw_ae_stationaryTailVariance_le_dampedEnergy
    (s : Finset ℕ) (η : s → Bool) {c T W : ℝ}
    (hc : 0 ≤ c) (hT : 0 < T) (hW : 0 < W) :
    ∀ᵐ ω ∂candidateCylinderLaw s η,
      candidateCompleteStationaryTailVariance ω c T W ≤
        (2 * Real.exp (-c * W) / W) * candidateDampedCompleteEnergy (W / (2 * T)) ω := by
  have hhalf : 0 < W / (2 * T) := by positivity
  filter_upwards [candidateCylinderLaw_ae_damped_L1_L2 s η (div_pos hW hT),
    candidateCylinderLaw_ae_damped_L1_L2 s η hhalf] with ω hfull hhalfpath
  have hf : Integrable (fun t => Real.exp (-2 * W * t / T) *
      harperCandidateLogProcess ω t ^ 2) := by
    have h := hfull.1.2.integrable_sq
    convert h using 1
    funext t
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have hh : Integrable (fun t => Real.exp (-W * t / T) *
      harperCandidateLogProcess ω t ^ 2) := by
    have h := hhalfpath.1.2.integrable_sq
    convert h using 1
    funext t
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have hbound : ∀ t ∈ Ioi (c * T),
      Real.exp (-2 * W * t / T) * harperCandidateLogProcess ω t ^ 2 ≤
        Real.exp (-c * W) * (Real.exp (-W * t / T) * harperCandidateLogProcess ω t ^ 2) := by
    intro t ht
    have hct : c ≤ t / T := (le_div_iff₀ hT).mpr ht.le
    have hx : -2 * W * t / T ≤ -c * W + -W * t / T := by
      have h := mul_le_mul_of_nonneg_left hct hW.le
      linear_combination h
    have he := Real.exp_le_exp.mpr hx
    rw [Real.exp_add] at he
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right he
      (sq_nonneg (harperCandidateLogProcess ω t))
  have hi := setIntegral_mono_on hf.integrableOn
    (hh.const_mul (Real.exp (-c * W))).integrableOn measurableSet_Ioi hbound
  rw [integral_const_mul] at hi
  have hsub : Ioi (c * T) ⊆ Ioi (0 : ℝ) :=
    Ioi_subset_Ioi (mul_nonneg hc hT.le)
  have hregion := setIntegral_mono_set (s := Ioi (c * T)) (t := Ioi (0 : ℝ)) hh.integrableOn
    (ae_of_all _ fun _ => by positivity) (ae_of_all _ fun t ht => hsub ht)
  have htotal := hi.trans (mul_le_mul_of_nonneg_left hregion (Real.exp_pos _).le)
  have hscaled := mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ 1 / T)
  unfold candidateCompleteStationaryTailVariance candidateDampedCompleteEnergy
  have hexp (t : ℝ) : -2 * (W / (2 * T)) * t = -W * t / T := by ring
  simp_rw [hexp]
  convert hscaled using 1
  field_simp



theorem candidate_stationary_gaussian_maximum_on_energy_cap_le
    {Ξ ι : Type*} [MeasurableSpace Ξ] [Fintype ι] [Nonempty ι]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    (s : Finset ℕ) (η : s → Bool) {c T W M r : ℝ}
    (hc : 0 ≤ c) (hT : 0 < T) (hW : 0 < W) (hM : 0 ≤ M) (hr : 0 < r)
    {X : ι → Omega × Ξ → ℝ} {v : Omega → ι → ℝ≥0}
    (hXm : ∀ i, Measurable (X i))
    (hX : ∀ ω i, P.map (fun ξ => X i (ω, ξ)) = gaussianReal 0 (v ω i))
    (hv : ∀ᵐ ω ∂candidateCylinderLaw s η, ∀ i,
      (v ω i : ℝ) ≤ candidateCompleteStationaryTailVariance ω c T W) :
    ((candidateCylinderLaw s η).prod P).real
      {z | candidateDampedCompleteEnergy (W / (2 * T)) z.1 ≤ M ∧
        ∃ i, r ≤ |X i z|} ≤
      4 * Real.log (2 * Fintype.card ι) * (2 * Real.exp (-c * W) / W * M) / r ^ 2 +
        1 / (2 * Fintype.card ι) := by
  have hE : MeasurableSet {ω | candidateDampedCompleteEnergy (W / (2 * T)) ω ≤ M} :=
    measurableSet_le (measurable_candidateDampedCompleteEnergy _) measurable_const
  have h := candidate_gaussian_maximum_on_event_le hE hXm hX
    (V := fun _ => 0) (A := 2 * Real.exp (-c * W) / W * M)
    (by positivity) (fun _ => le_rfl) (integrable_const 0)
    (by
      filter_upwards [hv,
        candidateCylinderLaw_ae_stationaryTailVariance_le_dampedEnergy s η hc hT hW]
        with ω hω htail
      intro hcap i
      exact (hω i).trans (htail.trans (by
        simpa using mul_le_mul_of_nonneg_left hcap
          (by positivity : 0 ≤ 2 * Real.exp (-c * W) / W)))) hr
  simpa using h


theorem candidate_dampedEnergy_cap_probability_le
    {Q : Measure Omega} [IsProbabilityMeasure Q] {σ q M : ℝ}
    (hσ : 0 ≤ σ) (hq : 0 < q) (hM : 0 < M)
    (hi : Integrable (fun ω => candidateDampedCompleteEnergy σ ω ^ q) Q) :
    Q.real {ω | M < candidateDampedCompleteEnergy σ ω} ≤
      (∫ ω, candidateDampedCompleteEnergy σ ω ^ q ∂Q) / M ^ q := by
  have hMp : 0 < M ^ q := Real.rpow_pos_of_pos hM q
  have h := (hi.div_const (M ^ q)).measure_le_integral
    (ae_of_all _ fun ω => div_nonneg
      (Real.rpow_nonneg (candidateDampedCompleteEnergy_nonneg hσ ω) _) hMp.le)
    (s := {ω | M < candidateDampedCompleteEnergy σ ω})
    (fun ω hω => (one_le_div hMp).mpr (Real.rpow_le_rpow hM.le hω.le hq.le))
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (integral_nonneg fun ω => div_nonneg
    (Real.rpow_nonneg (candidateDampedCompleteEnergy_nonneg hσ ω) _) hMp.le),
    integral_div] at hreal
  exact hreal



theorem candidate_stationary_gaussian_maximum_le_energy_moment
    {Ξ ι : Type*} [MeasurableSpace Ξ] [Fintype ι] [Nonempty ι]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    (s : Finset ℕ) (η : s → Bool) {c T W M q r : ℝ}
    (hc : 0 ≤ c) (hT : 0 < T) (hW : 0 < W) (hM : 0 < M) (hq : 0 < q) (hr : 0 < r)
    {X : ι → Omega × Ξ → ℝ} {v : Omega → ι → ℝ≥0}
    (hXm : ∀ i, Measurable (X i))
    (hX : ∀ ω i, P.map (fun ξ => X i (ω, ξ)) = gaussianReal 0 (v ω i))
    (hv : ∀ᵐ ω ∂candidateCylinderLaw s η, ∀ i,
      (v ω i : ℝ) ≤ candidateCompleteStationaryTailVariance ω c T W)
    (hi : Integrable (fun ω => candidateDampedCompleteEnergy (W / (2 * T)) ω ^ q)
      (candidateCylinderLaw s η)) :
    ((candidateCylinderLaw s η).prod P).real {z | ∃ i, r ≤ |X i z|} ≤
      4 * Real.log (2 * Fintype.card ι) * (2 * Real.exp (-c * W) / W * M) / r ^ 2 +
        1 / (2 * Fintype.card ι) +
        (∫ ω, candidateDampedCompleteEnergy (W / (2 * T)) ω ^ q
          ∂candidateCylinderLaw s η) / M ^ q := by
  have hcap := candidate_stationary_gaussian_maximum_on_energy_cap_le
    s η hc hT hW hM.le hr hXm hX hv
  have hmark := candidate_dampedEnergy_cap_probability_le (by positivity) hq hM hi
  have hsub : {z : Omega × Ξ | ∃ i, r ≤ |X i z|} ⊆
      {z | candidateDampedCompleteEnergy (W / (2 * T)) z.1 ≤ M ∧ ∃ i, r ≤ |X i z|} ∪
      ({ω | M < candidateDampedCompleteEnergy (W / (2 * T)) ω} ×ˢ (univ : Set Ξ)) := by
    intro z hz
    by_cases h : candidateDampedCompleteEnergy (W / (2 * T)) z.1 ≤ M
    · exact Or.inl ⟨h, hz⟩
    · exact Or.inr ⟨lt_of_not_ge h, mem_univ _⟩
  have h := (measureReal_mono (μ := (candidateCylinderLaw s η).prod P) hsub).trans
    (measureReal_union_le _ _)
  rw [measureReal_prod_prod, probReal_univ, mul_one] at h
  exact h.trans (add_le_add hcap hmark)

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateStationaryTimeGeometry.lean.
section

open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators
namespace Erdos.Problem1144
noncomputable section


def candidateStationaryTruncatedCovariance {ι : Type*}
    (ω : Omega) (u : ι → ℝ) (T W : ℝ) : Matrix ι ι ℝ :=
  candidateWeightedGram (volume.restrict (Ici T))
    (fun i v => harperCandidateLogProcess ω (u i - v) *
      Real.exp (-(W / T) * (u i - v))) (fun _ => 1 / T)

private theorem white_kernel_eq (sf : Bool) (ω : Omega) (u T : ℝ) :
    candidateComparisonWhite sf ω u T =
      (Ioi T).indicator (fun v => candidateComparisonProcess sf ω (u - v) / Real.sqrt v) := by
  cases sf <;> rfl


theorem candidate_comparisonWhite_gram_eq_whiteCovariance
    {ι : Type*} (sf : Bool) (ω : Omega) (u : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    candidateWeightedGram volume (fun i => candidateComparisonWhite sf ω (u i) T)
      (fun _ => 1) = candidateWhiteCovariance (candidateComparisonProcess sf ω) u T := by
  ext i j
  unfold candidateWhiteCovariance candidateWeightedGram
  rw [integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [] with v
  by_cases hv : T < v
  · simp only [white_kernel_eq,
      indicator_of_mem (show v ∈ Ioi T from hv), one_mul]
    calc
      _ = (candidateComparisonProcess sf ω (u i - v) *
        candidateComparisonProcess sf ω (u j - v)) / (Real.sqrt v) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (hT.trans hv).le]; ring
  · simp [white_kernel_eq, hv]


theorem candidate_comparisonWhiteCovariance_posSemidef {ι : Type*} [Finite ι]
    (sf : Bool) (ω : Omega) (u : ι → ℝ) {T : ℝ} (hT : 0 < T) :
    (candidateWhiteCovariance (candidateComparisonProcess sf ω) u T).PosSemidef := by
  rw [← candidate_comparisonWhite_gram_eq_whiteCovariance sf ω u hT]
  apply candidateWeightedGram_posSemidef _ _ _
  · intro i j
    simp only [one_mul]
    exact (candidate_memLp_comparisonWhite sf ω (u i) hT).integrable_mul
      (candidate_memLp_comparisonWhite sf ω (u j) hT)
  · exact ae_of_all _ fun _ => Or.inl zero_le_one

private theorem white_entry_integrable (sf : Bool) (ω : Omega) (u v : ℝ)
    {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun x => (1 / x) * candidateComparisonProcess sf ω (u - x) *
      candidateComparisonProcess sf ω (v - x)) (Ici T) := by
  apply (integrableOn_Ici_iff_integrableOn_Ioi (μ := volume)).mpr
  have hi := ((candidate_memLp_comparisonWhite sf ω u hT).integrable_mul
    (candidate_memLp_comparisonWhite sf ω v hT)).integrableOn (s := Ioi T)
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  simp only [Pi.mul_apply, white_kernel_eq, indicator_of_mem hx]
  rw [show candidateComparisonProcess sf ω (u - x) / Real.sqrt x *
      (candidateComparisonProcess sf ω (v - x) / Real.sqrt x) =
      (candidateComparisonProcess sf ω (u - x) * candidateComparisonProcess sf ω (v - x)) /
        (Real.sqrt x) ^ 2 by ring, Real.sq_sqrt (hT.trans hx).le]
  ring

private theorem damped_entry_integrable {a : ℝ → ℝ} {σ : ℝ}
    (ha : MemLp (fun t => Real.exp (-σ * t) * a t) 2 volume) (u v L : ℝ) :
    Integrable (fun x => (1 / L) * (a (u - x) * Real.exp (-σ * (u - x))) *
      (a (v - x) * Real.exp (-σ * (v - x)))) := by
  have hu := ha.comp_measurePreserving (volume.measurePreserving_sub_left u)
  have hv := ha.comp_measurePreserving (volume.measurePreserving_sub_left v)
  convert (hu.integrable_mul hv).const_mul (1 / L) using 1
  funext x
  dsimp only [Function.comp_def, Pi.mul_apply]
  ring

private theorem shifted_entry_integrable {a : ℝ → ℝ} {σ : ℝ}
    (ha : MemLp (fun t => Real.exp (-σ * t) * a t) 2 volume) (u v L t₀ : ℝ) :
    Integrable (fun x => Real.exp (2 * σ * (x - t₀)) / L * a (u - x) * a (v - x)) := by
  have h := (damped_entry_integrable ha u v L).const_mul (Real.exp (σ * (u + v - 2 * t₀)))
  convert h using 1
  funext x
  have he : Real.exp (σ * (u + v - 2 * t₀)) * Real.exp (-σ * (u - x)) *
      Real.exp (-σ * (v - x)) = Real.exp (2 * σ * (x - t₀)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = (Real.exp (σ * (u + v - 2 * t₀)) * Real.exp (-σ * (u - x)) *
      Real.exp (-σ * (v - x))) / L * a (u - x) * a (v - x) := by rw [he]
    _ = _ := by ring



theorem candidateStationaryCovariance_translate {ι : Type*}
    (a : ℝ → ℝ) (u : ι → ℝ) (σ L b : ℝ) :
    candidateStationaryCovariance a (fun i => u i + b) σ L =
      candidateStationaryCovariance a u σ L := by
  ext i j
  unfold candidateStationaryCovariance candidateWeightedGram
  have h := integral_add_right_eq_self (μ := volume)
    (fun x => (1 / L) * (a (u i - x) * Real.exp (-σ * (u i - x))) *
      (a (u j - x) * Real.exp (-σ * (u j - x)))) (-b)
  have hs (r x : ℝ) : r - (x + -b) = r + b - x := by ring
  simpa only [hs] using h



theorem candidateCylinderLaw_ae_squarefree_white_stationary_domination
    (s : Finset ℕ) (η : s → Bool) {σ V : ℝ} (hσ : 0 < σ) (hV : 0 < V) :
    ∀ᵐ ω ∂candidateCylinderLaw s η, ∀ (m : ℕ) (u : Fin m → ℝ),
      (candidateStationaryCovariance (harperCandidateSquarefreeLogProcess ω) u σ V -
        candidateCovarianceDiagonal (fun i => Real.exp (-σ * (u i - V)))
          (candidateWhiteCovariance (harperCandidateSquarefreeLogProcess ω) u V)).PosSemidef := by
  filter_upwards [candidateCylinderLaw_ae_damped_L1_L2 s η hσ] with ω hω
  intro m u
  apply candidate_stationary_squarefree_covariance_domination _ u hσ.le hV
  · intro i j
    convert (shifted_entry_integrable hω.2.2 (u i) (u j) V V).const_mul
      (Real.exp (-σ * (u i - V)) * Real.exp (-σ * (u j - V))) using 1
    funext x
    ring
  · intro i j
    have hi : Integrable (fun x => (1 / x) * harperCandidateSquarefreeLogProcess ω (u i - x) *
      harperCandidateSquarefreeLogProcess ω (u j - x)) (volume.restrict (Ici V)) :=
        white_entry_integrable true ω (u i) (u j) hV
    change Integrable _ (volume.restrict (Ici V))
    convert hi.const_mul
      (Real.exp (-σ * (u i - V)) * Real.exp (-σ * (u j - V))) using 1
    funext x
    change _ = _ * ((1 / x) * harperCandidateSquarefreeLogProcess ω (u i - x) *
      harperCandidateSquarefreeLogProcess ω (u j - x))
    ring



theorem candidateCylinderLaw_ae_complete_stationary_split
    (s : Finset ℕ) (η : s → Bool) {T W : ℝ} (hT : 0 < T) (hW : 0 < W) :
    ∀ᵐ ω ∂candidateCylinderLaw s η, ∀ (m : ℕ) (u : Fin m → ℝ),
      candidateStationaryCovariance (harperCandidateLogProcess ω) u (W / T) T =
        candidateStationaryTruncatedCovariance ω u T W +
        candidateStationaryExtensionCovariance ω u T W ∧
      (candidateStationaryTruncatedCovariance ω u T W).PosSemidef ∧
      (candidateStationaryExtensionCovariance ω u T W).PosSemidef := by
  filter_upwards [candidateCylinderLaw_ae_damped_L1_L2 s η (div_pos hW hT)] with ω hω
  intro m u
  have hi (i j : Fin m) := damped_entry_integrable hω.1.2 (u i) (u j) T
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [candidateStationaryCovariance, candidateStationaryTruncatedCovariance,
      candidateStationaryExtensionCovariance, candidateWeightedGram, Matrix.add_apply]
    simpa only [compl_Ici] using (integral_add_compl measurableSet_Ici (hi i j)).symm
  · exact candidateWeightedGram_posSemidef _ _ _ (fun i j => (hi i j).integrableOn)
      (ae_of_all _ fun _ => Or.inl (by positivity))
  · exact candidateWeightedGram_posSemidef _ _ _ (fun i j => (hi i j).integrableOn)
      (ae_of_all _ fun _ => Or.inl (by positivity))



theorem candidateCylinderLaw_ae_complete_stationary_white_domination
    (s : Finset ℕ) (η : s → Bool) {T W : ℝ} (hT : 0 < T) (hW : 0 < W) :
    ∀ᵐ ω ∂candidateCylinderLaw s η, ∀ (m : ℕ) (u : Fin m → ℝ) (β t₀ D : ℝ),
      (∀ i, u i ≤ β * T) → (∀ i, u i ≤ t₀ + D) →
      ((β * Real.exp (2 * (W / T) * D)) •
        candidateWhiteCovariance (harperCandidateLogProcess ω) u T -
        candidateCovarianceDiagonal (fun i => Real.exp ((W / T) * (u i - t₀)))
          (candidateStationaryTruncatedCovariance ω u T W)).PosSemidef := by
  filter_upwards [candidateCylinderLaw_ae_damped_L1_L2 s η (div_pos hW hT)] with ω hω
  intro m u β t₀ D hβ hD
  rw [candidateStationaryTruncatedCovariance, candidate_truncated_covariance_rescale_eq]
  apply candidate_complete_white_covariance_domination _ u hT (div_pos hW hT).le hβ hD
  · intro t ht
    simp [harperCandidateLogProcess, not_le.mpr ht]
  · intro i j
    exact (shifted_entry_integrable hω.1.2 (u i) (u j) T t₀).integrableOn
  · intro i j
    exact white_entry_integrable false ω (u i) (u j) hT

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateStationaryTailDecay.lean.
section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace Erdos.Problem1144



theorem candidate_stationary_tail_log_power_tendsto_zero
    (n : ℕ) {c κ : ℝ} (hκ : 0 < κ) (hgap : (n : ℝ) < 2 * c * κ) :
    Tendsto (fun T : ℝ => Real.log T ^ n *
      Real.exp (-2 * c * candidateScheduleW κ T) / candidateScheduleW κ T)
      atTop (𝓝 0) := by
  have hx := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have he : Tendsto (fun T : ℝ =>
      Real.exp (-(2 * c * κ - n) * Real.log (Real.log T))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (hx.const_mul_atTop (sub_pos.mpr hgap)))
    simpa only [Function.comp_def, neg_mul] using h
  have hi := tendsto_inv_atTop_zero.comp (candidateScheduleW_tendsto hκ)
  have h := he.mul hi
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with T hT
  have hp : Real.log T ^ n = Real.exp ((n : ℝ) * Real.log (Real.log T)) := by
    rw [Real.exp_nat_mul, Real.exp_log hT]
  rw [hp, div_eq_mul_inv, ← Real.exp_add]
  congr 2
  unfold candidateScheduleW
  ring



end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateScheduledWhiteAssembly.lean.
section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace Erdos.Problem1144

private theorem integrable_selected_linear_crossing_pair {n m : ℕ}
    (Q : Measure Omega) [IsProbabilityMeasure Q]
    (a : Omega → Fin n → Fin m → ℝ) (J : Omega → Finset (Fin m))
    (ha : ∀ p i, Measurable fun ω => a ω p i)
    (hJ : ∀ i, MeasurableSet {ω | i ∈ J ω}) (K : ℝ) :
    Integrable (fun ω => (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).real
      {g | ∃ i ∈ J ω, K < |∑ p, a ω p i * g p|}) Q ∧
    Integrable (fun ω => (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).real
      {g | ∃ i ∈ J ω, K ≤ |∑ p, a ω p i * g p|}) Q := by
  have hf (i : Fin m) : Measurable fun z : Omega × (Fin n → ℝ) =>
      |∑ p, a z.1 p i * z.2 p| := by
    apply Measurable.abs
    apply Finset.measurable_sum
    intro p _
    exact ((ha p i).comp measurable_fst).mul ((measurable_pi_apply p).comp measurable_snd)
  have hlt : MeasurableSet {z : Omega × (Fin n → ℝ) |
      ∃ i ∈ J z.1, K < |∑ p, a z.1 p i * z.2 p|} := by
    simp only [Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro i
    exact ((hJ i).preimage measurable_fst).inter (measurableSet_lt measurable_const (hf i))
  have hle : MeasurableSet {z : Omega × (Fin n → ℝ) |
      ∃ i ∈ J z.1, K ≤ |∑ p, a z.1 p i * z.2 p|} := by
    simp only [Set.setOf_exists]
    apply MeasurableSet.iUnion
    intro i
    exact ((hJ i).preimage measurable_fst).inter (measurableSet_le measurable_const (hf i))
  exact ⟨Measure.integrable_measure_prodMk_left hlt (by finiteness),
    Measure.integrable_measure_prodMk_left hle (by finiteness)⟩




theorem candidateSchedule_completeWhite_fresh_selected_crossing
    {α β κ : ℝ} (hαβ : α ≤ β) (hβ : 1 ≤ β) (hκ : 0 < κ)
    (s : Finset ℕ) (η : s → Bool) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ k < candidateScheduleN α β κ T,
      ∀ shift ∈ Ioc (0 : ℝ) (2 * Real.pi),
      ∀ (J : Omega → Finset (Fin (candidateScheduleM κ T))),
      (∀ i, MeasurableSet {ω | i ∈ J ω}) → ∀ K : ℝ,
      (∫ ω, candidateComparisonWhiteCrossing false
        (fun i : Fin (candidateScheduleM κ T) => candidateSchedulePoint α κ T k i shift)
        T J (K + 3 * ε) ω ∂candidateCylinderLaw s η) ≤
      (∫ ω, (Measure.pi
        (fun _ : Fin (candidateScheduledFreshPrimes α κ T k shift).card => gaussianReal 0 1)).real
        {g | ∃ i ∈ J ω, K ≤ |candidateScheduledGaussianFresh ω α κ T k shift g i|}
        ∂candidateCylinderLaw s η) + δ := by
  have hν : (0 : ℝ) < 1 / 20 := by norm_num
  have hνPNT : (1 / 20 : ℝ) < 1 / 10 := by norm_num
  filter_upwards [candidate_eventually_prime_white_ceil_selected_crossing_le
    false s η β 1 hβ hν hνPNT hε hδ,
    candidateScheduleM_eventually_le_time hκ, eventually_ge_atTop (1 : ℝ)]
      with T hcomp hcard hT
  intro k hk shift hshift J hJ K
  let u : Fin (candidateScheduleM κ T) → ℝ :=
    fun i => candidateSchedulePoint α κ T k i shift
  let h : ℝ := Real.exp (-(T ^ (1 / 20 : ℝ)))
  let n : ℕ := ⌈((β - 1) * T) / h⌉₊
  have hh : 0 < h := Real.exp_pos _
  have hh1 : h ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.rpow_nonneg (by linarith : 0 ≤ T) _))
  have hu (i : Fin (candidateScheduleM κ T)) : u i ≤ β * T :=
    (candidate_grid_point_mem_window (by positivity)
      (candidateSchedule_cover hαβ (by linarith)) hk i.isLt hshift).2
  have hcover (i : Fin (candidateScheduleM κ T)) : u i ≤ T + (n : ℝ) * h :=
    (hu i).trans (candidate_macroscopic_ceil_bin_coverage hβ hT hh hh1).1
  have hc := hcomp _ u (by simpa only [Real.rpow_one] using hcard) hu J hJ K
  have heq (ω : Omega) := candidate_complete_comparison_prime_crossing_eq_fresh ω u
    (candidateScheduledFreshPrime α κ T k shift)
    (candidateScheduledFreshPrime α κ T k shift).injective T hh.le n hcover
    (candidateScheduledFreshPrime_image α κ T k shift) J K
  change (∫ ω, candidateComparisonWhiteCrossing false u T J (K + 3 * ε) ω
    ∂candidateCylinderLaw s η) ≤ _
  apply hc.trans
  apply add_le_add _ le_rfl
  change (∫ ω, candidateComparisonPrimeCrossing false u T h n J K ω
    ∂candidateCylinderLaw s η) ≤ _
  simp_rw [show ∀ ω, candidateComparisonPrimeCrossing false u T h n J K ω =
      (Measure.pi (fun _ : Fin (candidateScheduledFreshPrimes α κ T k shift).card =>
        gaussianReal 0 1)).real
      {g | ∃ i ∈ J ω, K < |candidateScheduledGaussianFresh ω α κ T k shift g i|}
      from heq]
  have hi := integrable_selected_linear_crossing_pair (candidateCylinderLaw s η)
    (fun ω p i => S ω (⌊Real.exp (u i)⌋₊ /
      candidateScheduledFreshPrime α κ T k shift p) / Real.exp (u i / 2))
    J (fun _ _ => (measurable_S _).div_const _) hJ K
  apply integral_mono hi.1 hi.2
  intro ω
  apply measureReal_mono _ (by finiteness)
  rintro g ⟨i, hi, hcross⟩
  exact ⟨i, hi, hcross.le⟩




theorem candidateScheduledGaussianRobustCrossing_of_completeWhite
    {α β κ ρ p0 : ℝ} (hαβ : α ≤ β) (hβ : 1 ≤ β) (hκ : 0 < κ)
    (hwhite : ∀ (s : Finset ℕ) (η : s → Bool) (b K ε : ℝ), 0 < K → 0 < ε →
      ∀ᶠ T : ℝ in atTop, ∀ k < candidateScheduleN α β κ T,
        ∀ shift ∈ Ioc (0 : ℝ) (2 * Real.pi),
        p0 - ε ≤ ∫ ω, candidateComparisonWhiteCrossing false
          (fun i : Fin (candidateScheduleM κ T) => candidateSchedulePoint α κ T k i shift)
          T (candidateRetainedIndices
            (fun ω (i : Fin (candidateScheduleM κ T)) =>
              harperCandidateLogOld ω (candidateScheduleX T)
                (candidateSchedulePoint α κ T k i shift)) b ρ) K ω
          ∂candidateCylinderLaw s η) :
    CandidateScheduledGaussianRobustCrossingStatement α β κ ρ p0 := by
  intro s η b K ε hK hε
  filter_upwards [hwhite s η b (K + 3) (ε / 2) (by linarith) (by positivity),
    candidateSchedule_completeWhite_fresh_selected_crossing hαβ hβ hκ s η
      (ε := 1) (δ := ε / 2) (by norm_num) (by positivity)]
      with T hW hC
  intro k hk shift hshift
  let J : Omega → Finset (Fin (candidateScheduleM κ T)) := candidateRetainedIndices
    (fun ω (i : Fin (candidateScheduleM κ T)) => harperCandidateLogOld ω
      (candidateScheduleX T) (candidateSchedulePoint α κ T k i shift)) b ρ
  have hJ (i : Fin (candidateScheduleM κ T)) : MeasurableSet {ω | i ∈ J ω} := by
    dsimp only [J]
    exact measurableSet_mem_candidateRetainedIndices
      (fun ω (j : Fin (candidateScheduleM κ T)) => harperCandidateLogOld ω
        (candidateScheduleX T) (candidateSchedulePoint α κ T k j shift))
      (fun j => measurable_harperCandidateLogOld (candidateScheduleX T)
        (candidateSchedulePoint α κ T k j shift)) b ρ i
  have hc := hC k hk shift hshift J hJ K
  have hw := hW k hk shift hshift
  simp only [mul_one] at hc
  change p0 - ε / 2 ≤ ∫ ω, candidateComparisonWhiteCrossing false _ _ J _ ω
    ∂candidateCylinderLaw s η at hw
  have hchain := hw.trans hc
  linarith only [hchain]

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperRankinTwoHeightCovariance.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Matrix Filter Topology
open scoped BigOperators

namespace Erdos
namespace Problem1144

noncomputable section





noncomputable def harperRankinTwoHeightCenteredSignVariance
    (p : ℕ) (hp : p.Prime) (a : ℝ) (ha : 0 ≤ a)
    (t s : ℝ) : ℝ :=
  ∫ b, (Problem520.cubeSign b -
      harperRankinTwoHeightTiltBias p a t s) ^ 2
    ∂harperRankinTwoHeightCoin p hp a ha t s

theorem harperRankinTwoHeightCenteredSignVariance_eq_one_sub_sq
    (p : ℕ) (hp : p.Prime) (a : ℝ) (ha : 0 ≤ a) (t s : ℝ) :
    harperRankinTwoHeightCenteredSignVariance p hp a ha t s =
      1 - harperRankinTwoHeightTiltBias p a t s ^ 2 := by
  unfold harperRankinTwoHeightCenteredSignVariance
  rw [integral_harperRankinTwoHeightCoin]
  have hsum := harperRankinTwoHeightCoinWeight_false_add_true hp ha t s
  unfold harperRankinTwoHeightTiltBias
  simp only [Problem520.cubeSign, Bool.false_eq_true, if_false, if_true]
  nlinarith

theorem abs_harperRankinTwoHeightTiltBias_le_sixteen_inv_sqrt
    {p : ℕ} (hp : p.Prime) (hp16 : 16 ≤ p)
    {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    |harperRankinTwoHeightTiltBias p a t s| ≤
      16 * (Real.sqrt (p : ℝ))⁻¹ := by
  let r : ℝ := harperRankinEulerRadius p a
  let A : ℝ := harperRankinEulerNormalizer p a
  let M : ℝ := harperRankinTwoHeightPrimeNormalizer p a t s
  let ct : ℝ := Real.cos (t * Real.log (p : ℝ))
  let cs : ℝ := Real.cos (s * Real.log (p : ℝ))
  have hr0 : 0 ≤ r := harperRankinEulerRadius_nonneg p a
  have hrle : r ≤ (Real.sqrt (p : ℝ))⁻¹ :=
    harperRankinEulerRadius_le_inv_sqrt hp.one_le ha
  have hsqrtFour : (4 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    have h16 : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp16
    have h := Real.sqrt_le_sqrt h16
    norm_num at h ⊢
    exact h
  have hinvQuarter : (Real.sqrt (p : ℝ))⁻¹ ≤ (1 / 4 : ℝ) := by
    simpa only [one_div] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hsqrtFour)
  have hrQuarter : r ≤ (1 / 4 : ℝ) := hrle.trans hinvQuarter
  have hAformula : A = 1 + r ^ 2 := by rfl
  have hA0 : 0 < A := harperRankinEulerNormalizer_pos p a
  have hAtwo : A ≤ 2 := by
    rw [hAformula]
    nlinarith [sq_nonneg r]
  have hctcs : -1 ≤ ct * cs := by
    have habs : |ct * cs| ≤ 1 := by
      calc
        |ct * cs| = |ct| * |cs| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _)
          (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    exact (abs_le.mp habs).1
  have hMformula : M = A ^ 2 + 4 * r ^ 2 * ct * cs := by
    dsimp only [M, A, r, ct, cs]
    rw [harperRankinTwoHeightPrimeNormalizer_eq_correlation]
  have hcross : -(4 * r ^ 2) ≤ 4 * r ^ 2 * ct * cs := by
    have := mul_le_mul_of_nonneg_left hctcs
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg r))
    nlinarith
  have hMlower : (3 / 4 : ℝ) ≤ M := by
    rw [hMformula, hAformula]
    nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) hMlower
  have hsum : |2 * r * ct + 2 * r * cs| ≤ 4 * r := by
    calc
      |2 * r * ct + 2 * r * cs| ≤
          |2 * r * ct| + |2 * r * cs| := abs_add_le _ _
      _ = 2 * r * |ct| + 2 * r * |cs| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hr0]
      _ ≤ 2 * r * 1 + 2 * r * 1 := by
        gcongr <;> exact Real.abs_cos_le_one _
      _ = 4 * r := by ring
  have hnum : |A * (2 * r * ct + 2 * r * cs)| ≤ 8 * r := by
    rw [abs_mul, abs_of_pos hA0]
    calc
      A * |2 * r * ct + 2 * r * cs| ≤ A * (4 * r) := by gcongr
      _ ≤ 2 * (4 * r) := by gcongr
      _ = 8 * r := by ring
  rw [harperRankinTwoHeightTiltBias_eq hp ha]
  change |A * (2 * r * ct + 2 * r * cs) / M| ≤ _
  rw [abs_div, abs_of_pos hM]
  apply (div_le_iff₀ hM).2
  have hinv0 : 0 ≤ (Real.sqrt (p : ℝ))⁻¹ := by positivity
  calc
    |A * (2 * r * ct + 2 * r * cs)| ≤ 8 * r := hnum
    _ ≤ 8 * (Real.sqrt (p : ℝ))⁻¹ := by gcongr
    _ ≤ (16 * (Real.sqrt (p : ℝ))⁻¹) * M := by nlinarith

theorem harperRankinTwoHeightTiltBias_sq_le_twoFiftySix_inv
    {p : ℕ} (hp : p.Prime) (hp16 : 16 ≤ p)
    {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    harperRankinTwoHeightTiltBias p a t s ^ 2 ≤
      256 * (p : ℝ)⁻¹ := by
  have habs := abs_harperRankinTwoHeightTiltBias_le_sixteen_inv_sqrt
    hp hp16 ha t s
  have hsqrtSq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) :=
    Real.sq_sqrt (by exact_mod_cast hp.pos.le)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (by simpa using habs) 2
  rw [sq_abs] at hsq
  calc
    harperRankinTwoHeightTiltBias p a t s ^ 2 ≤
        (16 * (Real.sqrt (p : ℝ))⁻¹) ^ 2 := hsq
    _ = 256 * (p : ℝ)⁻¹ := by
      rw [mul_pow, inv_pow, hsqrtSq]
      norm_num

noncomputable def harperRankinTwoHeightPrimeCoefficient
    (p : ℕ) (a u : ℝ) : ℝ :=
  harperRankinEulerRadius p a * Real.cos (u * Real.log (p : ℝ))

theorem harperRankinTwoHeightPrimeCoefficient_mul
    {p : ℕ} (hp : 0 < p) (a u v : ℝ) :
    harperRankinTwoHeightPrimeCoefficient p a u *
        harperRankinTwoHeightPrimeCoefficient p a v =
      Real.cos (u * Real.log (p : ℝ)) *
        Real.cos (v * Real.log (p : ℝ)) * (p : ℝ)⁻¹ *
          (p : ℝ) ^ (-a) := by
  unfold harperRankinTwoHeightPrimeCoefficient
  rw [show
      (harperRankinEulerRadius p a * Real.cos (u * Real.log (p : ℝ))) *
          (harperRankinEulerRadius p a * Real.cos (v * Real.log (p : ℝ))) =
        harperRankinEulerRadius p a ^ 2 *
          (Real.cos (u * Real.log (p : ℝ)) *
            Real.cos (v * Real.log (p : ℝ))) by ring,
    harperRankinEulerRadius_sq_eq_inv_mul_rpow_neg hp a]
  ring

noncomputable def harperRankinTwoHeightBlockCoordinateCovariance
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s u v : ℝ) : ℝ :=
  ∑ p ∈ S,
    harperRankinTwoHeightCenteredSignVariance p.1
        (Nat.prime_of_mem_primesBelow p.property) a ha t s *
      harperRankinTwoHeightPrimeCoefficient p.1 a u *
      harperRankinTwoHeightPrimeCoefficient p.1 a v

theorem harperRankinTwoHeightProjectedPrimeVariance_eq
    (p : ℕ) (hp : p.Prime) (a : ℝ) (ha : 0 ≤ a)
    (t s v w : ℝ) :
    harperRankinTwoHeightProjectedPrimeVariance p hp a ha t s v w =
      v ^ 2 * harperRankinTwoHeightCenteredSignVariance p hp a ha t s *
          harperRankinTwoHeightPrimeCoefficient p a t ^ 2 +
        2 * v * w * harperRankinTwoHeightCenteredSignVariance p hp a ha t s *
          harperRankinTwoHeightPrimeCoefficient p a t *
          harperRankinTwoHeightPrimeCoefficient p a s +
        w ^ 2 * harperRankinTwoHeightCenteredSignVariance p hp a ha t s *
          harperRankinTwoHeightPrimeCoefficient p a s ^ 2 := by
  let q : Bool → ℝ := fun b ↦
    Problem520.cubeSign b - harperRankinTwoHeightTiltBias p a t s
  let ct : ℝ := harperRankinTwoHeightPrimeCoefficient p a t
  let cs : ℝ := harperRankinTwoHeightPrimeCoefficient p a s
  have hpoint (b : Bool) :
      harperRankinTwoHeightProjectedPrimeIncrement p a t s v w b =
        q b * (v * ct + w * cs) := by
    unfold harperRankinTwoHeightProjectedPrimeIncrement
      harperRankinTwoHeightPrimeFluctuation
    dsimp only [q, ct, cs, harperRankinTwoHeightPrimeCoefficient]
    ring_nf
  unfold harperRankinTwoHeightProjectedPrimeVariance
  simp_rw [hpoint, mul_pow]
  rw [integral_mul_const]
  change
    harperRankinTwoHeightCenteredSignVariance p hp a ha t s *
        (v * ct + w * cs) ^ 2 = _
  dsimp only [ct, cs]
  ring

theorem harperRankinTwoHeightProjectedBlockVariance_eq_coordinateCovariance
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s v w : ℝ) :
    harperRankinTwoHeightProjectedBlockVariance y S a ha t s v w =
      v ^ 2 * harperRankinTwoHeightBlockCoordinateCovariance
          y S a ha t s t t +
        2 * v * w * harperRankinTwoHeightBlockCoordinateCovariance
          y S a ha t s t s +
        w ^ 2 * harperRankinTwoHeightBlockCoordinateCovariance
          y S a ha t s s s := by
  unfold harperRankinTwoHeightProjectedBlockVariance
    harperRankinTwoHeightBlockCoordinateCovariance
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hpS
  rw [harperRankinTwoHeightProjectedPrimeVariance_eq]
  ring



theorem abs_harperRankinTwoHeightPrimeCoordinateCovariance_sub_weightedCosine_le
    {p : ℕ} (hp : p.Prime) (hp16 : 16 ≤ p)
    {a : ℝ} (ha : 0 ≤ a) (t s u v : ℝ) :
    |harperRankinTwoHeightCenteredSignVariance p hp a ha t s *
          harperRankinTwoHeightPrimeCoefficient p a u *
          harperRankinTwoHeightPrimeCoefficient p a v -
        Real.cos (u * Real.log (p : ℝ)) *
          Real.cos (v * Real.log (p : ℝ)) * (p : ℝ)⁻¹ *
            (p : ℝ) ^ (-a)| ≤
      256 * (p : ℝ)⁻¹ ^ 2 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpOne : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hz0 : 0 ≤ (p : ℝ) ^ (-a) := Real.rpow_nonneg hpR.le _
  have hz1 : (p : ℝ) ^ (-a) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hpOne (neg_nonpos.mpr ha)
  rw [harperRankinTwoHeightCenteredSignVariance_eq_one_sub_sq,
    mul_assoc, harperRankinTwoHeightPrimeCoefficient_mul hp.pos]
  let q := harperRankinTwoHeightTiltBias p a t s
  let c := Real.cos (u * Real.log (p : ℝ)) *
    Real.cos (v * Real.log (p : ℝ))
  have hc : |c| ≤ 1 := by
    dsimp [c]
    rw [abs_mul]
    calc
      |Real.cos (u * Real.log (p : ℝ))| *
          |Real.cos (v * Real.log (p : ℝ))| ≤ 1 * 1 :=
        mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
          (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hq := harperRankinTwoHeightTiltBias_sq_le_twoFiftySix_inv
    hp hp16 ha t s
  have hq0 : 0 ≤ q ^ 2 := sq_nonneg _
  have hinv0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  change |(1 - q ^ 2) * (c * (p : ℝ)⁻¹ * (p : ℝ) ^ (-a)) -
      c * (p : ℝ)⁻¹ * (p : ℝ) ^ (-a)| ≤ _
  rw [show (1 - q ^ 2) * (c * (p : ℝ)⁻¹ * (p : ℝ) ^ (-a)) -
      c * (p : ℝ)⁻¹ * (p : ℝ) ^ (-a) =
        -(q ^ 2 * c * (p : ℝ)⁻¹ * (p : ℝ) ^ (-a)) by ring,
    abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hq0,
    abs_of_pos (inv_pos.mpr hpR), abs_of_nonneg hz0]
  calc
    q ^ 2 * |c| * (p : ℝ)⁻¹ * (p : ℝ) ^ (-a) ≤
        (256 * (p : ℝ)⁻¹) * 1 * (p : ℝ)⁻¹ * 1 := by gcongr
    _ = 256 * (p : ℝ)⁻¹ ^ 2 := by ring



theorem abs_harperRankinTwoHeightPrimeCoordinateCovariance_sub_critical_le
    {p : ℕ} (hp : p.Prime) (hp16 : 16 ≤ p)
    {a : ℝ} (ha : 0 ≤ a)
    (hweight : (19 / 20 : ℝ) ≤ (p : ℝ) ^ (-a))
    (t s u v : ℝ) :
    |harperRankinTwoHeightCenteredSignVariance p hp a ha t s *
          harperRankinTwoHeightPrimeCoefficient p a u *
          harperRankinTwoHeightPrimeCoefficient p a v -
        harperTwoHeightCenteredSignVariance p hp t s *
          harperTwoHeightPrimeCoefficient p u *
          harperTwoHeightPrimeCoefficient p v| ≤
      (1 / 20 : ℝ) * (p : ℝ)⁻¹ +
        512 * (p : ℝ)⁻¹ ^ 2 := by
  let c := Real.cos (u * Real.log (p : ℝ)) *
    Real.cos (v * Real.log (p : ℝ))
  let z := (p : ℝ) ^ (-a)
  let weighted := c * (p : ℝ)⁻¹ * z
  let bare := c * (p : ℝ)⁻¹
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpOne : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hz0 : 0 ≤ z := by dsimp [z]; exact Real.rpow_nonneg hpR.le _
  have hz1 : z ≤ 1 := by
    dsimp [z]
    exact Real.rpow_le_one_of_one_le_of_nonpos hpOne (neg_nonpos.mpr ha)
  have hc : |c| ≤ 1 := by
    dsimp [c]
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hzw : |z - 1| ≤ (1 / 20 : ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hz1)]
    have hzLower : (19 / 20 : ℝ) ≤ z := by simpa only [z] using hweight
    linarith
  have hweighted : |weighted - bare| ≤
      (1 / 20 : ℝ) * (p : ℝ)⁻¹ := by
    have hinv0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
    dsimp [weighted, bare]
    rw [show c * (p : ℝ)⁻¹ * z - c * (p : ℝ)⁻¹ =
        c * (p : ℝ)⁻¹ * (z - 1) by ring,
      abs_mul, abs_mul, abs_of_nonneg hinv0]
    calc
      |c| * (p : ℝ)⁻¹ * |z - 1| ≤
          1 * (p : ℝ)⁻¹ * (1 / 20 : ℝ) := by gcongr
      _ = (1 / 20 : ℝ) * (p : ℝ)⁻¹ := by ring
  have hshift :=
    abs_harperRankinTwoHeightPrimeCoordinateCovariance_sub_weightedCosine_le
      hp hp16 ha t s u v
  have hcritical :=
    abs_harperTwoHeightPrimeCoordinateCovariance_sub_cosine_le
      hp hp16 t s u v
  let shifted :=
    harperRankinTwoHeightCenteredSignVariance p hp a ha t s *
      harperRankinTwoHeightPrimeCoefficient p a u *
      harperRankinTwoHeightPrimeCoefficient p a v
  let critical :=
    harperTwoHeightCenteredSignVariance p hp t s *
      harperTwoHeightPrimeCoefficient p u *
      harperTwoHeightPrimeCoefficient p v
  change |shifted - critical| ≤ _
  change |shifted - weighted| ≤ _ at hshift
  change |critical - bare| ≤ _ at hcritical
  calc
    |shifted - critical| ≤
        |shifted - weighted| + |weighted - bare| + |bare - critical| := by
      rw [show shifted - critical =
          (shifted - weighted) + (weighted - bare) + (bare - critical) by ring]
      exact (abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 256 * (p : ℝ)⁻¹ ^ 2 +
          (1 / 20 : ℝ) * (p : ℝ)⁻¹ +
          256 * (p : ℝ)⁻¹ ^ 2 := by
      exact add_le_add (add_le_add hshift hweighted)
        (by simpa only [abs_sub_comm] using hcritical)
    _ = (1 / 20 : ℝ) * (p : ℝ)⁻¹ +
          512 * (p : ℝ)⁻¹ ^ 2 := by ring




theorem abs_harperRankinTwoHeightBlockCoordinateCovariance_sub_critical_le
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    {a : ℝ} (ha : 0 ≤ a)
    (h16 : ∀ p ∈ S, 16 ≤ p.1)
    (hweight : ∀ p ∈ S, (19 / 20 : ℝ) ≤ (p.1 : ℝ) ^ (-a))
    (t s u v : ℝ) :
    |harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s u v -
        harperTwoHeightBlockCoordinateCovariance y S t s u v| ≤
      (1 / 20 : ℝ) * (∑ p ∈ S, (p.1 : ℝ)⁻¹) +
        512 * ∑ p ∈ S, (p.1 : ℝ)⁻¹ ^ 2 := by
  unfold harperRankinTwoHeightBlockCoordinateCovariance
    harperTwoHeightBlockCoordinateCovariance
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ p ∈ S,
        (harperRankinTwoHeightCenteredSignVariance p.1
              (Nat.prime_of_mem_primesBelow p.property) a ha t s *
            harperRankinTwoHeightPrimeCoefficient p.1 a u *
            harperRankinTwoHeightPrimeCoefficient p.1 a v -
          harperTwoHeightCenteredSignVariance p.1
              (Nat.prime_of_mem_primesBelow p.property) t s *
            harperTwoHeightPrimeCoefficient p.1 u *
            harperTwoHeightPrimeCoefficient p.1 v)| ≤
        ∑ p ∈ S,
          |harperRankinTwoHeightCenteredSignVariance p.1
                (Nat.prime_of_mem_primesBelow p.property) a ha t s *
              harperRankinTwoHeightPrimeCoefficient p.1 a u *
              harperRankinTwoHeightPrimeCoefficient p.1 a v -
            harperTwoHeightCenteredSignVariance p.1
                (Nat.prime_of_mem_primesBelow p.property) t s *
              harperTwoHeightPrimeCoefficient p.1 u *
              harperTwoHeightPrimeCoefficient p.1 v| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S,
        ((1 / 20 : ℝ) * (p.1 : ℝ)⁻¹ +
          512 * (p.1 : ℝ)⁻¹ ^ 2) := by
      apply Finset.sum_le_sum
      intro p hpS
      exact abs_harperRankinTwoHeightPrimeCoordinateCovariance_sub_critical_le
        (Nat.prime_of_mem_primesBelow p.property)
        (h16 p hpS)
        ha (hweight p hpS) t s u v
    _ = (1 / 20 : ℝ) * (∑ p ∈ S, (p.1 : ℝ)⁻¹) +
          512 * ∑ p ∈ S, (p.1 : ℝ)⁻¹ ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]


theorem harperRankinTwoHeightProjectedBlockVariance_ge_eighth_of_marginals_covariance
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a : ℝ) (ha : 0 ≤ a) (t s v w : ℝ)
    (ht : (1 / 4 : ℝ) ≤
      harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s t t)
    (hs : (1 / 4 : ℝ) ≤
      harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s s s)
    (hcov : |harperRankinTwoHeightBlockCoordinateCovariance
      y S a ha t s t s| ≤ (1 / 8 : ℝ)) :
    (1 / 8 : ℝ) * (v ^ 2 + w ^ 2) ≤
      harperRankinTwoHeightProjectedBlockVariance y S a ha t s v w := by
  let q := harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s t s
  have hamgm : 2 * |v| * |w| ≤ v ^ 2 + w ^ 2 := by
    nlinarith [sq_nonneg (|v| - |w|), sq_abs v, sq_abs w]
  have hcrossAbs : |2 * v * w * q| ≤
      (1 / 8 : ℝ) * (v ^ 2 + w ^ 2) := by
    calc
      |2 * v * w * q| = (2 * |v| * |w|) * |q| := by
        rw [abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (2 * |v| * |w|) * (1 / 8 : ℝ) := by gcongr
      _ ≤ (v ^ 2 + w ^ 2) * (1 / 8 : ℝ) := by gcongr
      _ = (1 / 8 : ℝ) * (v ^ 2 + w ^ 2) := by ring
  have hcross := neg_le_of_abs_le hcrossAbs
  have ht' : (1 / 4 : ℝ) * v ^ 2 ≤
      v ^ 2 * harperRankinTwoHeightBlockCoordinateCovariance
        y S a ha t s t t := by
    nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg v)]
  have hs' : (1 / 4 : ℝ) * w ^ 2 ≤
      w ^ 2 * harperRankinTwoHeightBlockCoordinateCovariance
        y S a ha t s s s := by
    nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg w)]
  rw [harperRankinTwoHeightProjectedBlockVariance_eq_coordinateCovariance]
  dsimp only [q] at hcross
  nlinarith


end
end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovariancePerronErrorWhite.lean.
section

open MeasureTheory Set FourierTransform
open scoped Topology

namespace Erdos.Problem1144
noncomputable section



theorem candidate_criticalEuler_conj (Y : ℕ) (ω : Omega) (τ : ℝ) :
    starRingEnd ℂ (candidateEulerAngularApprox Y 0 ω τ) =
      candidateEulerAngularApprox Y 0 ω (-τ) := by
  simp only [candidateEulerAngularApprox, harperRankinDirichletPolynomial, map_div₀,
    map_sum, map_mul, map_add, map_inv₀, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_conj, Complex.ofReal_mul, Complex.ofReal_neg,
    map_neg, neg_neg, neg_mul, mul_neg, zero_add, mul_zero]

private theorem symmetric_band_integral_neg (f : ℝ → ℂ) (H : ℝ) :
    (∫ τ in Icc (-H) H, f (-τ)) = ∫ τ in Icc (-H) H, f τ := by
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
  have he (τ : ℝ) : (Icc (-H) H).indicator (fun τ => f (-τ)) τ =
      (Icc (-H) H).indicator f (-τ) := by
    have hm : τ ∈ Icc (-H) H ↔ -τ ∈ Icc (-H) H := by
      simp only [mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    by_cases h : τ ∈ Icc (-H) H
    · simp [h, hm.mp h]
    · simp [h, hm.not.mp h]
  simp_rw [he]
  exact integral_neg_eq_self _ volume



theorem candidate_finiteEuler_bandInverse_conj (Y : ℕ) (ω : Omega) (H u : ℝ) :
    starRingEnd ℂ (candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H u) =
      candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H u := by
  unfold candidateCovarianceBandInverse
  rw [map_mul]
  have hc : starRingEnd ℂ (2 * Real.pi : ℂ)⁻¹ = (2 * Real.pi : ℂ)⁻¹ := by
    rw [map_inv₀, map_mul,
      (show starRingEnd ℂ (2 : ℂ) = 2 from Complex.conj_ofReal 2), Complex.conj_ofReal]
  rw [hc]
  have he (τ : ℝ) : starRingEnd ℂ
      (candidateEulerAngularApprox Y 0 ω τ * candidateCovariancePhase (u * τ)) =
      candidateEulerAngularApprox Y 0 ω (-τ) * candidateCovariancePhase (u * (-τ)) := by
    rw [map_mul, candidate_criticalEuler_conj]
    congr 1
    simp [candidateCovariancePhase, ← Complex.exp_conj]
  have hi : starRingEnd ℂ (∫ τ in Icc (-H) H,
      candidateEulerAngularApprox Y 0 ω τ * candidateCovariancePhase (u * τ)) =
      ∫ τ in Icc (-H) H,
        candidateEulerAngularApprox Y 0 ω τ * candidateCovariancePhase (u * τ) := by
    calc
      _ = ∫ τ in Icc (-H) H, starRingEnd ℂ
          (candidateEulerAngularApprox Y 0 ω τ * candidateCovariancePhase (u * τ)) :=
        integral_conj.symm
      _ = ∫ τ in Icc (-H) H,
          candidateEulerAngularApprox Y 0 ω (-τ) * candidateCovariancePhase (u * (-τ)) := by
        simp_rw [he]
      _ = _ := symmetric_band_integral_neg
        (fun τ => candidateEulerAngularApprox Y 0 ω τ * candidateCovariancePhase (u * τ)) H
  rw [hi]



theorem candidate_finiteEuler_bandInverse_ofReal_re (Y : ℕ) (ω : Omega) (H u : ℝ) :
    ((candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H u).re : ℂ) =
      candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H u := by
  have h := candidate_finiteEuler_bandInverse_conj Y ω H u
  have hi := congrArg Complex.im h
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    simpa only [Complex.conj_im] using (show
      (candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H u).im = 0 by
        simp only [Complex.conj_im] at hi
        linarith).symm



def candidateEulerBandWhiteKernel (Y : ℕ) (ω : Omega) (H T B u : ℝ) : ℝ → ℝ :=
  (Ioc T B).indicator (fun r =>
    (candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H (u - r)).re /
      Real.sqrt r)


theorem candidate_measurable_eulerBandWhiteKernel (Y : ℕ) (H T B u : ℝ) :
    Measurable (fun z : Omega × ℝ => candidateEulerBandWhiteKernel Y z.1 H T B u z.2) := by
  have hP : Measurable (fun z : Omega × ℝ => (z.1, u - z.2)) :=
    measurable_fst.prodMk (measurable_const.sub measurable_snd)
  have hA : Measurable (fun z : Omega × ℝ =>
      candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 z.1) H (u - z.2)) := by
    have hh := (candidate_measurable_finiteEuler_bandInverse Y H).comp hP
    simp only [Function.comp_def] at hh
    exact hh
  simp only [candidateEulerBandWhiteKernel, Set.indicator_apply]
  exact Measurable.ite (measurableSet_Ioc.preimage measurable_snd)
    (hA.re.div (Real.continuous_sqrt.measurable.comp measurable_snd)) measurable_const


theorem candidate_memLp_eulerBandWhiteKernel (Y : ℕ) (ω : Omega) (H B u : ℝ)
    {T : ℝ} (hT : 0 < T) : MemLp (candidateEulerBandWhiteKernel Y ω H T B u) 2 := by
  have hm : Measurable (candidateEulerBandWhiteKernel Y ω H T B u) :=
    Measurable.of_uncurry_left
      (f := fun ω r => candidateEulerBandWhiteKernel Y ω H T B u r)
      (candidate_measurable_eulerBandWhiteKernel Y H T B u)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have hi := (candidate_reciprocal_translate_integral_le
    ((candidate_memLp_two_finiteEuler_bandInverse Y ω H).integrable_norm_pow (by decide : 2 ≠ 0))
    (fun _ => sq_nonneg _) hT B u).1.mono_set Ioc_subset_Icc_self
  have hj := (integrable_indicator_iff measurableSet_Ioc).mpr hi
  apply hj.congr
  exact ae_of_all _ fun r => by
    by_cases hr : r ∈ Ioc T B
    · have hr0 : 0 ≤ r := (hT.trans hr.1).le
      simp only [candidateEulerBandWhiteKernel, indicator_of_mem hr]
      rw [← candidate_finiteEuler_bandInverse_ofReal_re Y ω H (u - r),
        Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hr0,
        Complex.ofReal_re]
      ring
    · simp [candidateEulerBandWhiteKernel, hr]



theorem candidate_eulerBandWhiteKernel_error_eq (Y : ℕ) (ω : Omega)
    (H B u : ℝ) {T : ℝ} (hT : 0 < T) (hu : u ≤ B) :
    (∫ r, (candidateEulerBandWhiteKernel Y ω H T B u r -
      candidateSquarefreeWhiteKernel ω u T r) ^ 2) =
      candidateWhiteEulerCutoffError Y ω H T B u := by
  have he (r : ℝ) : (candidateEulerBandWhiteKernel Y ω H T B u r -
      candidateSquarefreeWhiteKernel ω u T r) ^ 2 =
      (Ioc T B).indicator (fun r => (1 / r) *
        ‖candidateCovarianceBandInverse (candidateEulerAngularApprox Y 0 ω) H (u - r) -
          (harperCandidateSquarefreeLogProcess ω (u - r) : ℂ)‖ ^ 2) r := by
    by_cases hr : r ∈ Ioc T B
    · have hrT : r ∈ Ioi T := hr.1
      have hr0 : 0 ≤ r := (hT.trans hr.1).le
      rw [candidateEulerBandWhiteKernel, candidateSquarefreeWhiteKernel,
        indicator_of_mem hr, indicator_of_mem hrT, indicator_of_mem hr,
        ← candidate_finiteEuler_bandInverse_ofReal_re Y ω H (u - r),
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        ← sub_div, div_pow, Real.sq_sqrt hr0]
      simp only [Complex.ofReal_re]
      ring
    · have ha : candidateSquarefreeWhiteKernel ω u T r = 0 := by
        by_cases hrT : T < r
        · have hrB : B < r := by
            have := hr
            simp only [mem_Ioc, not_and, not_le] at this
            exact this hrT
          have hneg : ¬0 ≤ u - r := by linarith
          simp only [candidateSquarefreeWhiteKernel, indicator_of_mem (show r ∈ Ioi T from hrT),
            harperCandidateSquarefreeLogProcess, if_neg hneg, zero_div]
        · simp [candidateSquarefreeWhiteKernel, hrT]
      simp [candidateEulerBandWhiteKernel, hr, ha]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioc]
  exact (integral_Icc_eq_integral_Ioc (μ := volume)).symm


theorem candidate_integrable_eulerBandWhiteKernel_error (Y : ℕ) {H T : ℝ}
    (hH : 0 < H) (hT : 0 < T) (B u : ℝ) (hu : u ≤ B)
    (hY : ⌊Real.exp (u - T)⌋₊ ≤ Y) :
    Integrable (fun ω => ∫ r, (candidateEulerBandWhiteKernel Y ω H T B u r -
      candidateSquarefreeWhiteKernel ω u T r) ^ 2) mu := by
  simp_rw [candidate_eulerBandWhiteKernel_error_eq Y _ H B u hT hu]
  exact candidate_integrable_whiteEulerCutoffError Y hH hT B u hY




end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceFrequencyDeletion.lean.
section

open Finset MeasureTheory Set
open scoped Topology

namespace Erdos.Problem1144



def candidateCovarianceFrequencyDeletionGraph (start N : ℕ) (W : ℝ)
    (s : Finset ℕ) : Set (ℝ × Problem520.Omega) :=
  {z | z.2 ∈ candidateCovarianceMeshEvent start N z.1 W \
    (candidateCovarianceDStarEvent start N z.1 W ∩
      candidateCovarianceStrongScreenEvent start z.1 W s)}

theorem candidate_measurableSet_covarianceFrequencyDeletion
    (start N : ℕ) (W : ℝ) (s : Finset ℕ) :
    MeasurableSet (candidateCovarianceFrequencyDeletionGraph start N W s) :=
  (candidate_measurableSet_covarianceMesh_joint start N W).diff
    ((candidate_measurableSet_covarianceDStar_joint start N W).inter
      (candidate_measurableSet_covarianceStrongScreen_joint start W s))



def candidateCovarianceFrequencyWindow (d M : ℕ) : Set ℝ :=
  {t | (1 / 2 : ℝ) ^ (d + 1) < |t| ∧ |t| ≤ (M : ℝ)}

theorem candidate_measurableSet_covarianceFrequencyWindow (d M : ℕ) :
    MeasurableSet (candidateCovarianceFrequencyWindow d M) :=
  (measurableSet_lt measurable_const measurable_id.abs).inter
    (measurableSet_le measurable_id.abs measurable_const)



noncomputable def candidateCovarianceFrequencyDeletionBudget
    (C W : ℝ) (start N a : ℕ) (s : Finset ℕ) : ℝ :=
  (Real.exp (16 * (1 + (Real.log 4 + 4) / Real.log 2)) + 1) *
      (N + 1 : ℕ) / W ^ 2 +
    (candidateEulerDeletionPrefactor C
      (Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) + 7 * Real.log W)
      (Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) + 1013 * Real.log W) *
      (2 * Real.sqrt (N : ℝ) / (Real.sqrt ((a / 3 : ℕ) : ℝ)) ^ 3) +
      (s.card : ℝ) * (64 * (1 / 2 : ℝ) ^ start))

private theorem prefactor_nonneg {C x r : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) (hr : 0 ≤ r) :
    0 ≤ candidateEulerDeletionPrefactor C x r := by
  unfold candidateEulerDeletionPrefactor
  positivity

private theorem prefactor_mono {C D x r : ℝ} (hC : 0 ≤ C) (hCD : C ≤ D)
    (hx : 0 ≤ x) (hr : 0 ≤ r) :
    candidateEulerDeletionPrefactor C x r ≤ candidateEulerDeletionPrefactor D x r := by
  have hD : 0 ≤ D := hC.trans hCD
  unfold candidateEulerDeletionPrefactor
  gcongr <;> positivity

theorem candidate_covarianceFrequencyDeletionBudget_nonneg {C W : ℝ}
    (hC : 0 ≤ C) (hW : 1 ≤ W) (start N a : ℕ) (s : Finset ℕ) :
    0 ≤ candidateCovarianceFrequencyDeletionBudget C W start N a s := by
  have hlogW := Real.log_nonneg hW
  have hlogB := Real.log_nonneg (Problem520.one_le_log_harperBlockEndpoint start)
  have hp := prefactor_nonneg hC (show 0 ≤ Real.log (Real.log
    (Problem520.harperBlockEndpoint start : ℝ)) + 7 * Real.log W by positivity)
    (show 0 ≤ Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) +
      1013 * Real.log W by positivity)
  unfold candidateCovarianceFrequencyDeletionBudget
  positivity

private theorem dyadic_cover (d : ℕ) {x : ℝ}
    (hx : (1 / 2 : ℝ) ^ (d + 1) < x) (hx1 : x ≤ 1) :
    ∃ j ≤ d, (1 / 2 : ℝ) ^ (j + 1) < x ∧ x ≤ (1 / 2 : ℝ) ^ j := by
  induction d with
  | zero => exact ⟨0, le_refl _, hx, by simpa using hx1⟩
  | succ d ih =>
    by_cases h : (1 / 2 : ℝ) ^ (d + 1) < x
    · obtain ⟨j, hj, hlow, hhigh⟩ := ih h
      exact ⟨j, by omega, hlow, hhigh⟩
    · exact ⟨d + 1, le_refl _, hx, le_of_not_gt h⟩

private theorem setIntegral_diff_inter_le (y : ℕ) (t : ℝ)
    {D A B : Set Problem520.Omega} (hD : MeasurableSet D)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫ ω in D \ (A ∩ B), Problem520.harperEulerDensity y ω t ∂Problem520.μ) ≤
      (∫ ω in D \ A, Problem520.harperEulerDensity y ω t ∂Problem520.μ) +
      (∫ ω in A \ B, Problem520.harperEulerDensity y ω t ∂Problem520.μ) := by
  have hi := Problem520.integrable_harperEulerDensity y t
  rw [← integral_indicator (hD.diff (hA.inter hB)), ← integral_indicator (hD.diff hA),
    ← integral_indicator (hA.diff hB), ← integral_add (hi.indicator (hD.diff hA))
      (hi.indicator (hA.diff hB))]
  apply integral_mono (hi.indicator (hD.diff (hA.inter hB)))
    ((hi.indicator (hD.diff hA)).add (hi.indicator (hA.diff hB)))
  intro ω
  have hn := Problem520.harperEulerDensity_nonneg y ω t
  by_cases hωD : ω ∈ D <;> by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;>
    simp [hωD, hωA, hωB, hn]




theorem candidate_exists_covarianceFrequencyDeletion_section_le :
    ∃ C ≥ 0, ∃ J : ℕ, ∀ d start M : ℕ, J + d ≤ start →
      (M : ℝ) ≤ candidateCovarianceHeightWindow start →
      ∀ N a : ℕ, 3 ≤ a → ∀ s : Finset ℕ,
      (∀ j ∈ s, a ≤ j ∧ j < N) → ∀ y : ℕ,
      Problem520.harperBlockEndpoint (start + N) ≤ y →
      ∀ W : ℝ, 1 ≤ W → ∀ t ∈ candidateCovarianceFrequencyWindow d M,
      (∫ ω in {ω | (t, ω) ∈ candidateCovarianceFrequencyDeletionGraph start N W s},
        Problem520.harperEulerDensity y ω t ∂Problem520.μ) ≤
      Problem520.primeEnergyNormalizer y *
        candidateCovarianceFrequencyDeletionBudget C W start N a s := by
  obtain ⟨Cg, hCg, Jg, hG⟩ := candidate_exists_growingHeight_DStar_deletion_le
  obtain ⟨Cc, hCc, Jc, hK⟩ := candidate_exists_centralBand_DStar_deletion_le
  refine ⟨Cg + Cc, by positivity, max Jg Jc, ?_⟩
  intro d start M hstart hM N a ha s hs y hy W hW t ht
  have hlogW := Real.log_nonneg hW
  have hlogB := Real.log_nonneg (Problem520.one_le_log_harperBlockEndpoint start)
  let x := Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) + 7 * Real.log W
  let r := Real.log (Real.log (Problem520.harperBlockEndpoint start : ℝ)) + 1013 * Real.log W
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hmono {c : ℝ} (hc : 0 ≤ c) (hcC : c ≤ Cg + Cc) :
      Problem520.primeEnergyNormalizer y *
        (candidateEulerDeletionPrefactor c x r *
          (2 * Real.sqrt (N : ℝ) / (Real.sqrt ((a / 3 : ℕ) : ℝ)) ^ 3) +
          (s.card : ℝ) * (64 * (1 / 2 : ℝ) ^ start)) ≤
      Problem520.primeEnergyNormalizer y *
        (candidateEulerDeletionPrefactor (Cg + Cc) x r *
          (2 * Real.sqrt (N : ℝ) / (Real.sqrt ((a / 3 : ℕ) : ℝ)) ^ 3) +
          (s.card : ℝ) * (64 * (1 / 2 : ℝ) ^ start)) := by
    apply mul_le_mul_of_nonneg_left _ (Problem520.primeEnergyNormalizer_pos y).le
    exact add_le_add (mul_le_mul_of_nonneg_right (prefactor_mono hc hcC hx hr)
      (by positivity)) (le_refl _)
  have hstrong :
      (∫ ω in candidateCovarianceDStarEvent start N t W \ candidateCovarianceStrongScreenEvent start t W s,
        Problem520.harperEulerDensity y ω t ∂Problem520.μ) ≤
      Problem520.primeEnergyNormalizer y *
        (candidateEulerDeletionPrefactor (Cg + Cc) x r *
          (2 * Real.sqrt (N : ℝ) / (Real.sqrt ((a / 3 : ℕ) : ℝ)) ^ 3) +
          (s.card : ℝ) * (64 * (1 / 2 : ℝ) ^ start)) := by
    by_cases ht1 : 1 ≤ |t|
    · exact (hG start M (by omega) hM N a ha s hs y hy t ht1 ht.2 W hW).trans
        (hmono hCg (by linarith))
    · obtain ⟨j, hj, hjlo, hjhi⟩ := dyadic_cover d ht.1 (le_of_not_ge ht1)
      exact (hK j start (by omega) N a ha s hs y hy t hjlo hjhi W hW).trans
        (hmono hCc (by linarith))
  have hmesh := candidate_covarianceMesh_DStar_weighted_deletion_le start N y hy t W
    (lt_of_lt_of_le zero_lt_one hW)
  have hp : Measurable (fun ω : Problem520.Omega => (t, ω)) :=
    measurable_const.prodMk measurable_id
  have hm := (candidate_measurableSet_covarianceMesh_joint start N W).preimage hp
  have hd := (candidate_measurableSet_covarianceDStar_joint start N W).preimage hp
  have hb := (candidate_measurableSet_covarianceStrongScreen_joint start W s).preimage hp
  apply (setIntegral_diff_inter_le y t hm hd hb).trans
  have h := add_le_add hmesh hstrong
  convert h using 1 <;> dsimp [candidateCovarianceFrequencyDeletionBudget, x, r] <;> ring


end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyFatouIdentity.lean.
section

open Finset MeasureTheory Set Filter FourierTransform
open scoped BigOperators Topology

namespace Erdos.Problem1144
noncomputable section


theorem candidate_shifted_euler_density_neg (Y : ℕ) (a : ℝ) (ω : Omega) (τ : ℝ) :
    harperRankinEulerDensity Y a ω (-τ) = harperRankinEulerDensity Y a ω τ := by
  simp only [harperRankinEulerDensity, harperRankinEulerFactor, neg_mul,
    Real.cos_neg, Real.sin_neg, mul_neg, neg_sq]




theorem candidate_euler_weight_eq_norm (Y : ℕ) {σ : ℝ} (hσ : 0 ≤ σ)
    (ω : Omega) (τ : ℝ) :
    candidateCompleteZetaWeight σ τ * harperRankinEulerDensity Y (2 * σ) ω τ =
      ‖riemannZeta ((1 + 2 * σ : ℝ) + (2 * τ : ℝ) * Complex.I) *
        candidateEulerAngularApprox Y σ ω τ‖ ^ 2 := by
  have he : harperRankinEulerDensity Y (2 * σ) ω τ =
      ‖harperRankinDirichletPolynomial Y (2 * σ) ω (-τ)‖ ^ 2 := by
    rw [← candidate_shifted_euler_density_neg Y (2 * σ) ω τ,
      harperRankinEulerDensity_eq_normSq_dirichletPolynomial _ _ _ _ (by positivity),
      Complex.sq_norm]
  have hd : ‖(((σ + 1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I)‖ ^ 2 =
      (1 / 2 + σ) ^ 2 + τ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add]
    ring
  rw [candidateCompleteZetaWeight, he, norm_mul, mul_pow,
    candidateEulerAngularApprox, norm_div, div_pow, hd]
  ring



theorem candidate_ae_dampedEnergy_fourier_identity {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ ω ∂mu,
      Integrable (fun τ => ‖riemannZeta ((1 + 2 * σ : ℝ) +
        (2 * τ : ℝ) * Complex.I) * candidateSquarefreeAngularFourier ω σ τ‖ ^ 2) ∧
      2 * Real.pi * candidateDampedCompleteEnergy σ ω =
        σ * ∫ τ, ‖riemannZeta ((1 + 2 * σ : ℝ) + (2 * τ : ℝ) * Complex.I) *
          candidateSquarefreeAngularFourier ω σ τ‖ ^ 2 := by
  filter_upwards [candidate_ae_integrable_complete_damped hσ,
    candidate_ae_memLp_complete_damped hσ, candidate_ae_fourier_angular_eq_zeta_mul hσ]
    with ω h₁ h₂ he
  let f : ℝ → ℂ := fun t => ((Real.exp (-σ * t) * harperCandidateLogProcess ω t : ℝ) : ℂ)
  let H : ℝ → ℂ := fun ξ => Fourier.fourierIntegral Real.fourierChar volume f ξ
  have hf₁ : Integrable f := h₁.ofReal
  have hf₂ : MemLp f 2 := h₂.ofReal
  have hH : Integrable (fun ξ => ‖H ξ‖ ^ 2) := by
    simpa only [H, Real.fourier_real_eq, Fourier.fourierIntegral_def] using
      (candidate_literal_fourier_memLp_two hf₁ hf₂).integrable_norm_pow (by decide : 2 ≠ 0)
  have hParseval : (∫ ξ, ‖H ξ‖ ^ 2) = ∫ t, ‖f t‖ ^ 2 := by
    simpa only [H, Real.fourier_real_eq, Fourier.fourierIntegral_def] using
      candidate_literal_fourier_norm_sq_integral_eq hf₁ hf₂
  have hfull (τ : ℝ) : H (τ / (2 * Real.pi)) =
      riemannZeta ((1 + 2 * σ : ℝ) + (2 * τ : ℝ) * Complex.I) *
        candidateSquarefreeAngularFourier ω σ τ := he τ
  have htime : (∫ t, ‖f t‖ ^ 2) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-2 * σ * t) * harperCandidateLogProcess ω t ^ 2 := by
    have ht (t : ℝ) : ‖f t‖ ^ 2 =
        (Ici (0 : ℝ)).indicator
          (fun t => Real.exp (-2 * σ * t) * harperCandidateLogProcess ω t ^ 2) t := by
      by_cases ht : 0 ≤ t
      · rw [Set.indicator_of_mem (show t ∈ Ici (0 : ℝ) from ht)]
        simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
        rw [← Real.exp_nat_mul]
        congr 2
        ring
      · simp [f, harperCandidateLogProcess, ht]
    simp_rw [ht]
    rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  constructor
  · have h := hH.comp_div (by positivity : 2 * Real.pi ≠ 0)
    simpa only [hfull] using h
  · simp_rw [← hfull]
    change 2 * Real.pi * candidateDampedCompleteEnergy σ ω =
      σ * ∫ τ, ‖H (τ / (2 * Real.pi))‖ ^ 2
    rw [Measure.integral_comp_div (g := fun ξ => ‖H ξ‖ ^ 2), abs_of_pos (by positivity : 0 < 2 * Real.pi),
      smul_eq_mul, hParseval, htime, candidateDampedCompleteEnergy]
    ring

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateStationaryWhiteComparison.lean.
section

open MeasureTheory ProbabilityTheory Set Matrix Filter
open scoped Topology
namespace Erdos.Problem1144
noncomputable section



def candidateStationaryWhiteTransferThreshold (C κ β T K : ℝ) : ℝ :=
  let W := candidateScheduleW κ T
  let σ := W / T
  let c := 1 / (W * (C * Real.log (2 * Real.log T ^ 2 + 4) ^ 7) ^ 2)
  let lam := β * Real.exp (2 * σ * candidateScheduleD κ T)
  (((Real.sqrt lam * K + 1) / Real.sqrt c) + 1) / Real.exp (-(β - 1))






theorem candidate_exists_ae_squarefree_complete_white_comparison :
    ∃ C : ℝ, 0 < C ∧ ∀ κ β : ℝ, 0 < κ → 0 < β →
      ∀ᶠ T : ℝ in atTop, ∀ s : Finset ℕ, ∀ η : s → Bool,
      ∀ᵐ ω ∂candidateCylinderLaw s η, ∀ (m : ℕ) (u v : Fin m → ℝ) (b t₀ : ℝ),
      (∀ i, u i = v i + b) →
      (∀ i, v i ≤ β * (T / candidateScheduleW κ T)) →
      (∀ i, u i ≤ β * T) →
      (∀ i, t₀ ≤ u i) →
      (∀ i, u i ≤ t₀ + candidateScheduleD κ T) →
      ∀ J : Finset (Fin m), ∀ K : ℝ,
      candidateComparisonWhiteCrossing true v (T / candidateScheduleW κ T)
        (fun _ => J) (candidateStationaryWhiteTransferThreshold C κ β T K) ω / 8 ≤
      candidateComparisonWhiteCrossing false u T (fun _ => J) K ω +
        candidateGaussianMaximumTail (candidateSquarefreeHighCovariance ω
          (candidateScheduleW κ T / T) (Real.log T ^ 2) v) 1 / 4 +
        candidateGaussianMaximumTail (candidateStationaryExtensionCovariance ω u T
          (candidateScheduleW κ T)) 1 / 2 := by
  obtain ⟨C, hC, hspec⟩ := exists_candidate_complete_stationaryCovariance_window_domination
  refine ⟨C, hC, ?_⟩
  intro κ β hκ hβ
  filter_upwards [hspec κ hκ, eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop 1] with T hspecT hT hq
  let W := candidateScheduleW κ T
  let σ := W / T
  let V := T / W
  have hW : 0 < W := mul_pos hκ (Real.log_pos hq)
  have hσ : 0 < σ := div_pos hW hT
  have hV : 0 < V := div_pos hT hW
  have hVσ : 1 / σ = V := by dsimp [σ, V]; field_simp
  have hσV : σ * V = 1 := by dsimp [σ, V]; field_simp
  intro s η
  filter_upwards [hspecT s η,
    candidateCylinderLaw_ae_squarefree_white_stationary_domination s η hσ hV,
    candidateCylinderLaw_ae_squarefree_covariance_split s η hσ,
    candidateCylinderLaw_ae_complete_stationary_split s η hT hW,
    candidateCylinderLaw_ae_complete_stationary_white_domination s η hT hW]
    with ω hspecω hfirstω hsplitSF hsplitC hlastω
  intro m u v b t₀ huv hvβ huβ hu₀ huD J K
  let A := candidateWhiteCovariance (harperCandidateSquarefreeLogProcess ω) v V
  let L := candidateSquarefreeLowCovariance ω σ (Real.log T ^ 2) v
  let H := candidateSquarefreeHighCovariance ω σ (Real.log T ^ 2) v
  let Q := candidateStationaryTruncatedCovariance ω u T W
  let E := candidateStationaryExtensionCovariance ω u T W
  let B := candidateWhiteCovariance (harperCandidateLogProcess ω) u T
  let c := 1 / (W * (C * Real.log (2 * Real.log T ^ 2 + 4) ^ 7) ^ 2)
  let lam := β * Real.exp (2 * σ * candidateScheduleD κ T)
  let r : Fin m → ℝ := fun i => Real.exp (-σ * (v i - V))
  let d : Fin m → ℝ := fun i => Real.exp (σ * (u i - t₀))
  let r₀ := Real.exp (-(β - 1))
  have hc : 0 < c := by
    have hlog : 0 < Real.log (2 * Real.log T ^ 2 + 4) := Real.log_pos (by nlinarith [sq_nonneg (Real.log T)])
    dsimp only [c]
    positivity
  have hlam : 0 < lam := mul_pos hβ (Real.exp_pos _)
  have hr₀ : 0 < r₀ := Real.exp_pos _
  have hA : A.PosSemidef := candidate_comparisonWhiteCovariance_posSemidef true ω v hV
  have hB : B.PosSemidef := candidate_comparisonWhiteCovariance_posSemidef false ω u hT
  have hsf := hsplitSF m v (Real.log T ^ 2)
  rw [hVσ] at hsf
  have hcpl := hsplitC m u
  have hfirst : (L + H - candidateCovarianceDiagonal r A).PosSemidef := by
    have hh := hfirstω m v
    rw [hsf.1] at hh
    exact hh
  have hmid : (Q + E - c • L).PosSemidef := by
    have hh := hspecω m v
    have hvu : candidateStationaryCovariance (harperCandidateLogProcess ω) v σ T =
        candidateStationaryCovariance (harperCandidateLogProcess ω) u σ T := by
      have he := candidateStationaryCovariance_translate (harperCandidateLogProcess ω) v σ T b
      have heq : (fun i => v i + b) = u := funext fun i => (huv i).symm
      rw [heq] at he
      exact he.symm
    change (candidateStationaryCovariance (harperCandidateLogProcess ω) v σ T -
      c • candidateSpectralCovariance (volume.restrict {τ : ℝ | |τ| ≤ Real.log T ^ 2}) v
        (candidateLogSpectralDensity (harperCandidateSquarefreeLogProcess ω) σ V)).PosSemidef at hh
    rw [hvu, hcpl.1] at hh
    change (Q + E - c • candidateSpectralCovariance
      (volume.restrict {τ : ℝ | |τ| ≤ Real.log T ^ 2}) v
      (candidateLogSpectralDensity (harperCandidateSquarefreeLogProcess ω) σ V)).PosSemidef at hh
    simpa only [L, candidateSquarefreeLowCovariance, hVσ] using hh
  have hlast : (lam • B - candidateCovarianceDiagonal d Q).PosSemidef :=
    hlastω m u β t₀ (candidateScheduleD κ T) huβ huD
  have hr : ∀ i ∈ J, r₀ ≤ |r i| := by
    intro i hi
    dsimp only [r₀, r]
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (hvβ i) hσ.le
    change σ * v i ≤ σ * (β * V) at hh
    have hh' : σ * v i ≤ β := by
      calc
        _ ≤ σ * (β * V) := hh
        _ = β * (σ * V) := by ring
        _ = β := by rw [hσV, mul_one]
    nlinarith only [hh', hσV]
  have hd : ∀ i ∈ J, 1 ≤ |d i| := by
    intro i hi
    dsimp only [d]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.one_le_exp_iff.mpr (mul_nonneg hσ.le (sub_nonneg.mpr (hu₀ i)))
  have h := candidate_gaussian_stationary_selected_comparison hA hsf.2.1 hsf.2.2.1
    hcpl.2.1 hcpl.2.2 hB r d hc hlam hr₀ hfirst hmid hlast J hr hd K 1 1
  unfold candidateComparisonWhiteCrossing
  rw [candidate_comparisonWhite_gram_eq_whiteCovariance true ω v hV,
    candidate_comparisonWhite_gram_eq_whiteCovariance false ω u hT]
  exact h

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateStationaryTailEnergyDecay.lean.
section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal

namespace Erdos.Problem1144



theorem candidateSchedule_half_damping_tendsto_zero {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun T : ℝ => candidateScheduleW κ T / (2 * T)) atTop (𝓝 0) := by
  have h := (candidateScheduleW_sq_div_tendsto hκ).div_const 2
  simp only [zero_div] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [(candidateScheduleW_tendsto hκ).eventually_ge_atTop 1,
      eventually_gt_atTop (0 : ℝ)] with T hW hT
    positivity
  · filter_upwards [(candidateScheduleW_tendsto hκ).eventually_ge_atTop 1,
      eventually_gt_atTop (0 : ℝ)] with T hW hT
    rw [div_div, mul_comm T 2]
    apply div_le_div_of_nonneg_right (by nlinarith) (by positivity)



end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyTwoHeightDrift.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace Erdos.Problem1144



theorem candidate_rankinTwoHeightCenteredPrimeDrift_eq_product
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    harperRankinTwoHeightCenteredPrimeDrift p a t s t =
      let A := harperRankinEulerNormalizer p a
      let qt := harperRankinTwoHeightPrimeCoefficient p a t
      let qs := harperRankinTwoHeightPrimeCoefficient p a s
      2 * qt * qs * (A ^ 2 - (2 * qt) ^ 2) /
        (A * harperRankinTwoHeightPrimeNormalizer p a t s) := by
  have hA := harperRankinEulerNormalizer_pos p a
  have hM := harperRankinTwoHeightPrimeNormalizer_pos hp ha t s
  have hMformula := harperRankinTwoHeightPrimeNormalizer_eq_correlation p a t s
  unfold harperRankinTwoHeightCenteredPrimeDrift
  rw [harperRankinTwoHeightTiltBias_eq hp ha]
  unfold harperRankinTiltBias harperRankinTwoHeightPrimeCoefficient
  field_simp [hA.ne', hM.ne']
  rw [hMformula]
  ring



theorem candidate_rankinTwoHeightCenteredPrimeDrift_sub_weightedCosine_le
    {p : ℕ} (hp : p.Prime) (hp16 : 16 ≤ p) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    |harperRankinTwoHeightCenteredPrimeDrift p a t s t -
      2 * Real.cos (t * Real.log (p : ℝ)) * Real.cos (s * Real.log (p : ℝ)) *
        harperRankinEulerRadius p a ^ 2| ≤ 64 * (p : ℝ)⁻¹ ^ 2 := by
  let x : Real := harperRankinEulerRadius p a ^ 2
  let A : Real := 1 + x
  let qt : Real := harperRankinTwoHeightPrimeCoefficient p a t
  let qs : Real := harperRankinTwoHeightPrimeCoefficient p a s
  let M : Real := harperRankinTwoHeightPrimeNormalizer p a t s
  have hpR : (0 : Real) < p := by exact_mod_cast hp.pos
  have hxPos : 0 < x := sq_pos_of_pos (harperRankinEulerRadius_pos hp.pos a)
  have hxInv : x ≤ (p : ℝ)⁻¹ := by
    dsimp only [x]
    rw [harperRankinEulerRadius_sq_eq_inv_mul_rpow_neg hp.pos a]
    exact mul_le_of_le_one_right (by positivity)
      (rpow_neg_le_one_of_one_le (by exact_mod_cast hp.one_le) ha)
  have hxSmall : x ≤ 1 / 16 := by
    apply hxInv.trans
    rw [show (1 / 16 : Real) = (16 : Real)⁻¹ by norm_num]
    rw [inv_le_inv₀ hpR (by norm_num : (0 : Real) < 16)]
    exact_mod_cast hp16
  have hAone : (1 : Real) ≤ A := by dsimp only [A]; linarith
  have hAleTwo : A ≤ 2 := by dsimp only [A]; linarith
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hAone
  have hprodFormula : qt * qs =
      Real.cos (t * Real.log (p : Real)) *
        Real.cos (s * Real.log (p : Real)) * x := by
    dsimp only [qt, qs, x, harperRankinTwoHeightPrimeCoefficient]
    ring
  have hprodAbs : |qt * qs| ≤ x := by
    rw [hprodFormula, abs_mul, abs_mul, abs_of_pos hxPos]
    calc
      |Real.cos (t * Real.log (p : Real))| *
            |Real.cos (s * Real.log (p : Real))| * x ≤
          1 * 1 * x := by
            gcongr <;> exact Real.abs_cos_le_one _
      _ = x := by ring
  have hqtSq : qt ^ (2 : Nat) ≤ x := by
    have hcosSq : Real.cos (t * Real.log (p : Real)) ^ (2 : Nat) ≤ 1 := by
      nlinarith [Real.neg_one_le_cos (t * Real.log (p : Real)),
        Real.cos_le_one (t * Real.log (p : Real))]
    have heq : qt ^ (2 : Nat) =
        Real.cos (t * Real.log (p : Real)) ^ (2 : Nat) * x := by
      dsimp only [qt, x, harperRankinTwoHeightPrimeCoefficient]
      ring
    rw [heq]
    simpa using mul_le_mul_of_nonneg_right hcosSq hxPos.le
  have hMformula : M = A ^ (2 : Nat) + 4 * qt * qs := by
    dsimp only [M]
    rw [harperRankinTwoHeightPrimeNormalizer_eq_correlation]
    dsimp only [A, x, qt, qs, harperRankinTwoHeightPrimeCoefficient,
      harperRankinEulerNormalizer]
    ring
  have hA_sq_one : (1 : Real) ≤ A ^ (2 : Nat) := by
    nlinarith [sq_nonneg (A - 1)]
  have hMlower : (3 / 4 : Real) ≤ M := by
    have hprodLower := neg_le_of_abs_le hprodAbs
    rw [hMformula]
    nlinarith
  have hMpos : 0 < M := lt_of_lt_of_le (by norm_num) hMlower
  have hDlower : (3 / 4 : Real) ≤ A * M := by
    calc
      (3 / 4 : Real) = 1 * (3 / 4 : Real) := by ring
      _ ≤ A * (3 / 4 : Real) :=
        mul_le_mul_of_nonneg_right hAone (by norm_num)
      _ ≤ A * M := mul_le_mul_of_nonneg_left hMlower hApos.le
  have hA_sq_four : A ^ (2 : Nat) ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hAleTwo)
      (show 0 ≤ 2 + A by linarith)]
  let N : Real := A ^ (2 : Nat) - (2 * qt) ^ (2 : Nat)
  let D : Real := A * M
  have hND : N - D =
      A ^ (2 : Nat) * (1 - A) - 4 * qt ^ (2 : Nat) -
        4 * A * (qt * qs) := by
    dsimp only [N, D]
    rw [hMformula]
    ring
  have hOneSubA : |1 - A| = x := by
    have : 1 - A = -x := by dsimp only [A]; ring
    rw [this, abs_neg, abs_of_pos hxPos]
  have htermOne : |A ^ (2 : Nat) * (1 - A)| ≤ 4 * x := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg A), hOneSubA]
    exact mul_le_mul_of_nonneg_right hA_sq_four hxPos.le
  have htermTwo : |4 * qt ^ (2 : Nat)| ≤ 4 * x := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Real) ≤ 4),
      abs_of_nonneg (sq_nonneg qt)]
    gcongr
  have htermThree : |4 * A * (qt * qs)| ≤ 8 * x := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : Real) ≤ 4),
      abs_of_pos hApos]
    calc
      4 * A * |qt * qs| ≤ 4 * 2 * x := by gcongr
      _ = 8 * x := by ring
  have hNDabs : |N - D| ≤ 16 * x := by
    rw [hND]
    calc
      |A ^ (2 : Nat) * (1 - A) - 4 * qt ^ (2 : Nat) -
          4 * A * (qt * qs)| ≤
        |A ^ (2 : Nat) * (1 - A)| + |4 * qt ^ (2 : Nat)| +
          |4 * A * (qt * qs)| := by
            exact (abs_sub _ _).trans
              (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ 4 * x + 4 * x + 8 * x := by gcongr
      _ = 16 * x := by ring
  have hDpos : 0 < D := by dsimp only [D]; positivity
  have hdrift := candidate_rankinTwoHeightCenteredPrimeDrift_eq_product hp ha t s
  have hlead :
      2 * Real.cos (t * Real.log (p : Real)) *
          Real.cos (s * Real.log (p : Real)) * harperRankinEulerRadius p a ^ 2 =
        2 * qt * qs := by
    calc
      2 * Real.cos (t * Real.log (p : Real)) *
          Real.cos (s * Real.log (p : Real)) * harperRankinEulerRadius p a ^ 2 =
        2 * (Real.cos (t * Real.log (p : Real)) *
          Real.cos (s * Real.log (p : Real)) * x) := by
            dsimp only [x]
            ring
      _ = 2 * (qt * qs) := by rw [← hprodFormula]
      _ = 2 * qt * qs := by ring
  have hreduce : 64 * x ^ 2 ≤ 64 * (p : ℝ)⁻¹ ^ 2 := by
    gcongr
  apply le_trans ?_ hreduce
  rw [hlead]
  change |harperRankinTwoHeightCenteredPrimeDrift p a t s t -
      2 * qt * qs| ≤ 64 * x ^ (2 : Nat)
  rw [hdrift]
  change |2 * qt * qs * N / D - 2 * qt * qs| ≤
    64 * x ^ (2 : Nat)
  have hidentity :
      2 * qt * qs * N / D - 2 * qt * qs =
        (2 * (qt * qs) * (N - D)) / D := by
    field_simp [hDpos.ne']
  rw [hidentity, abs_div, abs_mul, abs_mul, abs_of_pos hDpos,
    abs_of_pos (by norm_num : (0 : Real) < 2)]
  have hnum : 2 * |qt * qs| * |N - D| ≤ 32 * x ^ (2 : Nat) := by
    calc
      2 * |qt * qs| * |N - D| ≤ 2 * x * (16 * x) := by gcongr
      _ = 32 * x ^ (2 : Nat) := by ring
  rw [div_le_iff₀ hDpos]
  calc
    2 * |qt * qs| * |N - D| ≤ 32 * x ^ (2 : Nat) := hnum
    _ ≤ (64 * x ^ (2 : Nat)) * D := by
      have hxSq : 0 ≤ x ^ (2 : Nat) := sq_nonneg x
      have : (1 / 2 : Real) ≤ D := (by norm_num : (1 / 2 : Real) ≤ 3 / 4).trans
        (by simpa only [D] using hDlower)
      nlinarith


theorem candidate_rankinTwoHeightCenteredBlockDrift_sub_weightedCosineSum_le
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (h16 : ∀ p ∈ S, 16 ≤ p.1) {a : ℝ} (ha : 0 ≤ a) (t s : Real) :
    |harperRankinTwoHeightCenteredBlockDrift y S a t s t -
        2 * ∑ p ∈ S,
          Real.cos (t * Real.log (p.1 : Real)) *
            Real.cos (s * Real.log (p.1 : Real)) * harperRankinEulerRadius p.1 a ^ 2| ≤
      64 * ∑ p ∈ S, (p.1 : Real)⁻¹ ^ (2 : Nat) := by
  unfold harperRankinTwoHeightCenteredBlockDrift
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    |∑ p ∈ S,
        (harperRankinTwoHeightCenteredPrimeDrift p.1 a t s t -
          2 * (Real.cos (t * Real.log (p.1 : Real)) *
            Real.cos (s * Real.log (p.1 : Real)) * harperRankinEulerRadius p.1 a ^ 2))| ≤
      ∑ p ∈ S,
        |harperRankinTwoHeightCenteredPrimeDrift p.1 a t s t -
          2 * (Real.cos (t * Real.log (p.1 : Real)) *
            Real.cos (s * Real.log (p.1 : Real)) *
              harperRankinEulerRadius p.1 a ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ S, 64 * (p.1 : Real)⁻¹ ^ (2 : Nat) := by
      apply Finset.sum_le_sum
      intro p hpS
      convert
        candidate_rankinTwoHeightCenteredPrimeDrift_sub_weightedCosine_le
          (Nat.prime_of_mem_primesBelow p.property) (h16 p hpS) ha t s using 1 <;>
        ring
    _ = 64 * ∑ p ∈ S, (p.1 : Real)⁻¹ ^ (2 : Nat) := by
      rw [Finset.mul_sum]



theorem candidate_rankinTwoHeightScheduledDrift_sub_two_covariance_le
    (y j : ℕ) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    |harperRankinTwoHeightCenteredBlockDrift y
        (Problem520.harperScheduledPrimeBlock y j) a t s t -
      2 * harperRankinTwoHeightBlockCoordinateCovariance y
        (Problem520.harperScheduledPrimeBlock y j) a ha t s t s| ≤
      576 * Problem520.harperScheduledSquareMass y j := by
  let S := Problem520.harperScheduledPrimeBlock y j
  let C := ∑ p ∈ S, Real.cos (t * Real.log (p.1 : ℝ)) *
    Real.cos (s * Real.log (p.1 : ℝ)) * harperRankinEulerRadius p.1 a ^ 2
  let E := Problem520.harperScheduledSquareMass y j
  have hdrift : |harperRankinTwoHeightCenteredBlockDrift y S a t s t - 2 * C| ≤
      64 * E := by
    exact candidate_rankinTwoHeightCenteredBlockDrift_sub_weightedCosineSum_le y S
      (fun p hp => Problem520.sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp)
      ha t s
  have hcov : |harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s t s - C| ≤
      256 * E := by
    unfold harperRankinTwoHeightBlockCoordinateCovariance
    dsimp only [C, E, Problem520.harperScheduledSquareMass]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro p hp
    have h := abs_harperRankinTwoHeightPrimeCoordinateCovariance_sub_weightedCosine_le
      (Nat.prime_of_mem_primesBelow p.property)
      (Problem520.sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp) ha t s t s
    rw [harperRankinEulerRadius_sq_eq_inv_mul_rpow_neg
      (Nat.prime_of_mem_primesBelow p.property).pos a]
    simpa only [mul_assoc] using h
  have htriangle := abs_sub_le
    (harperRankinTwoHeightCenteredBlockDrift y S a t s t) (2 * C)
    (2 * harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s t s)
  have heq : |2 * C - 2 * harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s t s| =
      2 * |harperRankinTwoHeightBlockCoordinateCovariance y S a ha t s t s - C| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
  rw [heq] at htriangle
  dsimp only [S, E] at *
  linarith

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceRowPower.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section



def candidateEulerBandRowAmplitude (Y : ℕ) (ω : Omega) (T B u : ℝ) (z : ℝ × ℝ) : ℂ :=
  candidateEulerAngularApprox Y 0 ω z.1 * starRingEnd ℂ (candidateEulerAngularApprox Y 0 ω z.2) *
    candidateCovariancePhase (u * z.1) * candidateCovarianceWhiteKernel T B (z.1 - z.2)


def candidateEulerBandRowWeight (Y : ℕ) (ω : Omega) (T B : ℝ) (z : ℝ × ℝ) : ℝ :=
  ‖candidateEulerAngularApprox Y 0 ω z.1‖ * ‖candidateEulerAngularApprox Y 0 ω z.2‖ *
    ‖candidateCovarianceWhiteKernel T B (z.1 - z.2)‖


theorem candidate_eulerBandRowAmplitude_norm (Y : ℕ) (ω : Omega) (T B u : ℝ) (z : ℝ × ℝ) :
    ‖candidateEulerBandRowAmplitude Y ω T B u z‖ = candidateEulerBandRowWeight Y ω T B z := by
  have hp : ‖candidateCovariancePhase (u * z.1)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I _
  simp only [candidateEulerBandRowAmplitude, candidateEulerBandRowWeight, norm_mul,
    Complex.norm_conj, hp, mul_one]

theorem candidate_measurable_eulerBandRowAmplitude (Y : ℕ) (ω : Omega) (T B u : ℝ) :
    Measurable (candidateEulerBandRowAmplitude Y ω T B u) := by
  have hA := (candidate_continuous_criticalEulerAngularApprox Y ω).measurable
  have hK := candidate_measurable_whiteKernel T B
  unfold candidateEulerBandRowAmplitude candidateCovariancePhase
  fun_prop



theorem candidate_integrable_eulerBandRowAmplitude (Y : ℕ) (ω : Omega)
    (H u : ℝ) {T B : ℝ} (hT : 0 < T) (hTB : T ≤ B) (E : Set (ℝ × ℝ)) :
    Integrable (candidateEulerBandRowAmplitude Y ω T B u)
      (((volume.restrict (Icc (-H) H)).prod (volume.restrict (Icc (-H) H))).restrict E) := by
  have hA : Integrable (candidateEulerAngularApprox Y 0 ω)
      (volume.restrict (Icc (-H) H)) :=
    (candidate_continuous_criticalEulerAngularApprox Y ω).integrableOn_Icc
  have hm := (hA.norm.mul_prod hA.norm).mul_const (Real.log (B / T))
  apply (hm.mono' (candidate_measurable_eulerBandRowAmplitude Y ω T B u).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)).mono_measure Measure.restrict_le_self
  rw [candidate_eulerBandRowAmplitude_norm]
  exact mul_le_mul_of_nonneg_left (candidate_whiteKernel_norm_le_log hT hTB _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem row_phase (Y : ℕ) (ω : Omega) (T B u v : ℝ) (z : ℝ × ℝ) :
    candidateEulerAngularApprox Y 0 ω z.1 * starRingEnd ℂ (candidateEulerAngularApprox Y 0 ω z.2) *
      candidateCovariancePhase (u * z.1 - v * z.2) * candidateCovarianceWhiteKernel T B (z.1 - z.2) =
      candidateEulerBandRowAmplitude Y ω T B u z * candidateCovariancePhase (-v * z.2) := by
  have he : candidateCovariancePhase (u * z.1 - v * z.2) =
      candidateCovariancePhase (u * z.1) * candidateCovariancePhase (-v * z.2) := by
    simp only [candidateCovariancePhase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  unfold candidateEulerBandRowAmplitude
  ring




theorem candidate_eulerBand_restricted_row_power_sum_le (Y : ℕ) (ω : Omega)
    (H u v h : ℝ) {T B : ℝ} (hT : 0 < T) (hTB : T ≤ B)
    (E : Set (ℝ × ℝ)) (n k : ℕ) :
    let ν := ((volume.restrict (Icc (-H) H)).prod (volume.restrict (Icc (-H) H))).restrict E
    (∑ j ∈ range n, ‖∫ z, candidateEulerAngularApprox Y 0 ω z.1 *
      starRingEnd ℂ (candidateEulerAngularApprox Y 0 ω z.2) *
      candidateCovariancePhase (u * z.1 - (v + j * h) * z.2) *
      candidateCovarianceWhiteKernel T B (z.1 - z.2) ∂ν‖ ^ (2 * k)) ≤
    ∫ z, ((∏ i, candidateEulerBandRowWeight Y ω T B (z.1 i)) *
      ∏ i, candidateEulerBandRowWeight Y ω T B (z.2 i)) *
      ‖candidateRowFourierSum n (-h) (candidateRowPowerFrequency Prod.snd z)‖
      ∂candidateRowPowerMeasure ν k := by
  dsimp only
  simp_rw [row_phase, show ∀ j : ℕ, -(v + j * h) = -v + j * (-h) by intro j; ring]
  have he := candidate_fourier_row_power_sum_le _
    (candidate_measurable_eulerBandRowAmplitude Y ω T B u)
    (candidate_integrable_eulerBandRowAmplitude Y ω H u hT hTB E) measurable_snd (-v) (-h) n k
  simpa only [candidateRowPowerAmplitude, norm_mul, Complex.norm_conj, norm_prod,
    candidate_eulerBandRowAmplitude_norm] using he


end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceScreenInverse.lean.
section

open MeasureTheory Set FourierTransform
open scoped Topology

namespace Erdos.Problem1144
noncomputable section


def candidateCovarianceScreenInverse (A : ℝ → ℂ) (S : Set ℝ) (u : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ τ in S, A τ * candidateCovariancePhase (u * τ)



theorem candidate_screenInverse_eq_bandInverse (A : ℝ → ℂ) {S : Set ℝ}
    (hS : MeasurableSet S) (H : ℝ) (hsub : S ⊆ Icc (-H) H) (u : ℝ) :
    candidateCovarianceScreenInverse A S u = candidateCovarianceBandInverse (S.indicator A) H u := by
  unfold candidateCovarianceScreenInverse candidateCovarianceBandInverse
  congr 1
  have he (τ : ℝ) : S.indicator A τ * candidateCovariancePhase (u * τ) =
      S.indicator (fun τ => A τ * candidateCovariancePhase (u * τ)) τ := by
    by_cases hτ : τ ∈ S <;> simp [hτ]
  simp_rw [he]
  rw [integral_indicator hS, Measure.restrict_restrict hS, inter_eq_left.mpr hsub]



theorem candidate_screenInverse_eq_fourierInv (A : ℝ → ℂ) {S : Set ℝ}
    (hS : MeasurableSet S) (u : ℝ) :
    candidateCovarianceScreenInverse A S u =
      (𝓕⁻ (fun ξ => S.indicator A (2 * Real.pi * ξ))) u := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq]
  simp only [mul_neg, neg_neg, Circle.smul_def, smul_eq_mul]
  let g : ℝ → ℂ := S.indicator (fun τ => A τ * candidateCovariancePhase (u * τ))
  have he (ξ : ℝ) :
      (Real.fourierChar (ξ * u) : ℂ) * S.indicator A (2 * Real.pi * ξ) =
        g (2 * Real.pi * ξ) := by
    by_cases hξ : 2 * Real.pi * ξ ∈ S
    · simp only [g, indicator_of_mem hξ, Real.fourierChar_apply, candidateCovariancePhase]
      have hp : 2 * Real.pi * (ξ * u) = u * (2 * Real.pi * ξ) := by ring
      rw [hp]
      ring
    · simp [g, hξ]
  simp_rw [he]
  rw [Measure.integral_comp_mul_left,
    abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
  simp only [g, integral_indicator hS, candidateCovarianceScreenInverse]
  change (2 * Real.pi : ℂ)⁻¹ * _ = ((2 * Real.pi)⁻¹ : ℝ) • _
  rw [Complex.real_smul]
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]


theorem candidate_measurable_screenInverse {A : ℝ → ℂ} (hA : Measurable A)
    (S : Set ℝ) : Measurable (candidateCovarianceScreenInverse A S) := by
  have hm : Measurable (fun z : ℝ × ℝ => A z.2 * candidateCovariancePhase (z.1 * z.2)) := by
    have h : Measurable (fun z : ℝ × ℝ => A z.2) := hA.comp measurable_snd
    unfold candidateCovariancePhase
    fun_prop
  exact (StronglyMeasurable.integral_prod_right
    (f := fun u τ => A τ * candidateCovariancePhase (u * τ))
    (ν := volume.restrict S) hm.stronglyMeasurable).measurable.const_mul _

private theorem scaled_screen_integrable {A : ℝ → ℂ} (hA : Continuous A) {S : Set ℝ}
    (hS : MeasurableSet S) (H : ℝ) (hsub : S ⊆ Icc (-H) H) :
    Integrable (fun ξ => S.indicator A (2 * Real.pi * ξ)) ∧
      MemLp (fun ξ => S.indicator A (2 * Real.pi * ξ)) 2 := by
  have hi : Integrable (S.indicator A) :=
    (hA.integrableOn_Icc.mono_set hsub).integrable_indicator hS
  have hn : Integrable (S.indicator (fun τ => ‖A τ‖ ^ 2)) :=
    ((hA.norm.pow 2).integrableOn_Icc.mono_set hsub).integrable_indicator hS
  have he : (fun τ => ‖S.indicator A τ‖ ^ 2) = S.indicator (fun τ => ‖A τ‖ ^ 2) := by
    funext τ
    by_cases hτ : τ ∈ S <;> simp [hτ]
  have h2 : Integrable (fun τ => ‖S.indicator A τ‖ ^ 2) := he ▸ hn
  have hscale : 2 * Real.pi ≠ 0 := by positivity
  refine ⟨hi.comp_mul_left' hscale, ?_⟩
  apply (memLp_two_iff_integrable_sq_norm (hi.comp_mul_left' hscale).aestronglyMeasurable).mpr
  exact h2.comp_mul_left' hscale



theorem candidate_memLp_two_screenInverse {A : ℝ → ℂ} (hA : Continuous A) {S : Set ℝ}
    (hS : MeasurableSet S) (H : ℝ) (hsub : S ⊆ Icc (-H) H) :
    MemLp (candidateCovarianceScreenInverse A S) 2 := by
  obtain ⟨hi, h2⟩ := scaled_screen_integrable hA hS H hsub
  have he : candidateCovarianceScreenInverse A S =
      𝓕⁻ (fun ξ => S.indicator A (2 * Real.pi * ξ)) :=
    funext (candidate_screenInverse_eq_fourierInv A hS)
  rw [he]
  exact (memLp_congr_ae (candidate_literal_fourierInv_eq_L2_ae hi h2)).mpr
    (Lp.memLp (𝓕⁻ h2.toLp))



theorem candidate_screenInverse_norm_sq_integral_eq {A : ℝ → ℂ} (hA : Continuous A)
    {S : Set ℝ} (hS : MeasurableSet S) (H : ℝ) (hsub : S ⊆ Icc (-H) H) :
    (∫ u, ‖candidateCovarianceScreenInverse A S u‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ τ in S, ‖A τ‖ ^ 2 := by
  obtain ⟨hi, h2⟩ := scaled_screen_integrable hA hS H hsub
  simp_rw [candidate_screenInverse_eq_fourierInv A hS, Real.fourierInv_eq_fourier_neg]
  have hn :=
    integral_neg_eq_self (fun x => ‖(𝓕 (fun ξ => S.indicator A (2 * Real.pi * ξ))) x‖ ^ 2) volume
  rw [hn, candidate_literal_fourier_norm_sq_integral_eq hi h2]
  have he (ξ : ℝ) : ‖S.indicator A (2 * Real.pi * ξ)‖ ^ 2 =
      S.indicator (fun τ => ‖A τ‖ ^ 2) (2 * Real.pi * ξ) := by
    by_cases hξ : 2 * Real.pi * ξ ∈ S <;> simp [hξ]
  simp_rw [he]
  rw [Measure.integral_comp_mul_left, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹),
    smul_eq_mul, integral_indicator hS]



theorem candidate_bandInverse_sub_screenInverse {A : ℝ → ℂ} (hA : Continuous A)
    {S : Set ℝ} (hS : MeasurableSet S) (H : ℝ) (hsub : S ⊆ Icc (-H) H) (u : ℝ) :
    candidateCovarianceBandInverse A H u - candidateCovarianceScreenInverse A S u =
      candidateCovarianceScreenInverse A (Icc (-H) H \ S) u := by
  let f : ℝ → ℂ := fun τ => A τ * candidateCovariancePhase (u * τ)
  have hf : Continuous f := by unfold f candidateCovariancePhase; fun_prop
  have hB : Integrable ((Icc (-H) H).indicator f) := hf.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hSi : Integrable (S.indicator f) := (hf.integrableOn_Icc.mono_set hsub).integrable_indicator hS
  unfold candidateCovarianceBandInverse candidateCovarianceScreenInverse
  rw [← mul_sub, ← integral_indicator measurableSet_Icc, ← integral_indicator hS,
    ← integral_indicator (measurableSet_Icc.diff hS)]
  change _ * ((∫ τ, (Icc (-H) H).indicator f τ) - ∫ τ, S.indicator f τ) =
    _ * ∫ τ, (Icc (-H) H \ S).indicator f τ
  rw [← integral_sub hB hSi]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun τ => by
    by_cases hτ : τ ∈ S
    · simp [hτ, hsub hτ]
    · by_cases hBτ : τ ∈ Icc (-H) H <;> simp [hτ, hBτ]


theorem candidate_screenInverse_deletion_energy_eq {A : ℝ → ℂ} (hA : Continuous A)
    {S : Set ℝ} (hS : MeasurableSet S) (H : ℝ) (hsub : S ⊆ Icc (-H) H) :
    (∫ u, ‖candidateCovarianceBandInverse A H u - candidateCovarianceScreenInverse A S u‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ τ in Icc (-H) H \ S, ‖A τ‖ ^ 2 := by
  simp_rw [candidate_bandInverse_sub_screenInverse hA hS H hsub]
  exact candidate_screenInverse_norm_sq_integral_eq hA (measurableSet_Icc.diff hS) H
    (fun _ hx => hx.1)


theorem candidate_screenInverse_conj {A : ℝ → ℂ} (hA : ∀ τ, starRingEnd ℂ (A τ) = A (-τ))
    {S : Set ℝ} (hS : MeasurableSet S) (hSym : ∀ τ, τ ∈ S ↔ -τ ∈ S) (u : ℝ) :
    starRingEnd ℂ (candidateCovarianceScreenInverse A S u) = candidateCovarianceScreenInverse A S u := by
  have hi (f : ℝ → ℂ) : (∫ τ in S, f (-τ)) = ∫ τ in S, f τ := by
    rw [← integral_indicator hS, ← integral_indicator hS]
    have he (τ : ℝ) : S.indicator (fun τ => f (-τ)) τ = S.indicator f (-τ) := by
      by_cases hτ : τ ∈ S <;> simp [hτ, (hSym τ).mp, (hSym τ).not.mp]
    simp_rw [he]
    exact integral_neg_eq_self _ volume
  unfold candidateCovarianceScreenInverse
  rw [map_mul]
  have hc : starRingEnd ℂ (2 * Real.pi : ℂ)⁻¹ = (2 * Real.pi : ℂ)⁻¹ := by
    rw [map_inv₀, map_mul, (show starRingEnd ℂ (2 : ℂ) = 2 from Complex.conj_ofReal 2),
      Complex.conj_ofReal]
  rw [hc]
  have hic : starRingEnd ℂ (∫ τ in S, A τ * candidateCovariancePhase (u * τ)) =
      ∫ τ in S, starRingEnd ℂ (A τ * candidateCovariancePhase (u * τ)) := integral_conj.symm
  rw [hic]
  have he (τ : ℝ) : starRingEnd ℂ (A τ * candidateCovariancePhase (u * τ)) =
      A (-τ) * candidateCovariancePhase (u * (-τ)) := by
    rw [map_mul, hA]
    congr 1
    simp [candidateCovariancePhase, ← Complex.exp_conj]
  simp_rw [he]
  rw [hi (fun τ => A τ * candidateCovariancePhase (u * τ))]

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovariancePerronComparison.lean.
section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section


def candidateEulerBandWhiteCrossing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : ℕ) (u : ι → ℝ) (H T B : ℝ) (J : Omega → Finset ι) (K : ℝ) (ω : Omega) : ℝ :=
  (multivariateGaussian (0 : EuclideanSpace ℝ ι)
    (candidateWeightedGram volume (fun i => candidateEulerBandWhiteKernel Y ω H T B (u i))
      (fun _ => 1))).real {x | ∃ i ∈ J ω, K < |x i|}


def candidateEulerBandWhiteTotalError {ι : Type*} [Fintype ι]
    (Y : ℕ) (u : ι → ℝ) (H T B : ℝ) (ω : Omega) : ℝ :=
  ∑ i, ∫ r, (candidateEulerBandWhiteKernel Y ω H T B (u i) r -
    candidateSquarefreeWhiteKernel ω (u i) T r) ^ 2

theorem candidate_eulerBandWhiteTotalError_nonneg {ι : Type*} [Fintype ι]
    (Y : ℕ) (u : ι → ℝ) (H T B : ℝ) (ω : Omega) :
    0 ≤ candidateEulerBandWhiteTotalError Y u H T B ω :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem candidate_integrable_eulerBandWhiteTotalError {ι : Type*} [Fintype ι]
    (Y : ℕ) (u : ι → ℝ) {H T : ℝ} (hH : 0 < H) (hT : 0 < T) (B : ℝ)
    (hu : ∀ i, u i ≤ B) (hY : ∀ i, ⌊Real.exp (u i - T)⌋₊ ≤ Y) :
    Integrable (candidateEulerBandWhiteTotalError Y u H T B) mu := by
  exact integrable_finsetSum _ fun i _ =>
    candidate_integrable_eulerBandWhiteKernel_error Y hH hT B (u i) (hu i) (hY i)




theorem candidate_eulerBand_white_selected_crossing_le
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ℕ) (η : s → Bool) (Y : ℕ) (u : ι → ℝ)
    {H T : ℝ} (hH : 0 < H) (hT : 0 < T) (B : ℝ)
    (hu : ∀ i, u i ≤ B) (hY : ∀ i, ⌊Real.exp (u i - T)⌋₊ ≤ Y)
    (J : Omega → Finset ι) (hJ : ∀ i, MeasurableSet {ω | i ∈ J ω})
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ ω, candidateEulerBandWhiteCrossing Y u H T B J (K + ε) ω
      ∂candidateCylinderLaw s η) ≤
    (∫ ω, candidateComparisonWhiteCrossing true u T J K ω ∂candidateCylinderLaw s η) +
      (∫ ω, candidateEulerBandWhiteTotalError Y u H T B ω ∂mu) /
        (mu.real (candidateCylinder s η) * ε ^ 2) := by
  have hc := candidateCylinderLaw_integral_nonneg_le s η
    (candidate_integrable_eulerBandWhiteTotalError Y u hH hT B hu hY)
    (candidate_eulerBandWhiteTotalError_nonneg Y u H T B)
  have h := candidate_integral_gaussian_gram_selected_crossing_le
    (candidateCylinderLaw s η) volume
    (fun i ω => candidateSquarefreeWhiteKernel ω (u i) T)
    (fun i ω => candidateEulerBandWhiteKernel Y ω H T B (u i))
    (fun i => measurable_candidateSquarefreeWhiteKernel (u i) T)
    (fun i => candidate_measurable_eulerBandWhiteKernel Y H T B (u i))
    (fun ω i => candidate_memLp_squarefreeWhiteKernel ω (u i) hT)
    (fun ω i => candidate_memLp_eulerBandWhiteKernel Y ω H B (u i) hT)
    J hJ (by
      have hh := hc.1
      unfold candidateEulerBandWhiteTotalError at hh
      simpa only [sub_sq_comm] using hh) K hε
  have he := div_le_div_of_nonneg_right hc.2 (sq_nonneg ε)
  rw [div_div] at he
  simp only [sub_sq_comm] at h
  change (∫ ω, candidateEulerBandWhiteCrossing Y u H T B J (K + ε) ω
    ∂candidateCylinderLaw s η) ≤
    (∫ ω, candidateComparisonWhiteCrossing true u T J K ω ∂candidateCylinderLaw s η) +
      (∫ ω, candidateEulerBandWhiteTotalError Y u H T B ω ∂candidateCylinderLaw s η) / ε ^ 2 at h
  exact h.trans (add_le_add_right he _)



end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceFrequencyCommon.lean.
section

open Finset MeasureTheory Set
open scoped Topology

namespace Erdos.Problem1144



def candidateCovarianceCommonFrequencyDeletionGraph
    (start N : ℕ) (M W : ℝ) (s : Finset ℕ) : Set (ℝ × Problem520.Omega) :=
  {z | z.2 ∈ candidateCovarianceCommonMeshEvent start N M W ∧
    z.2 ∉ candidateCovarianceDStarEvent start N z.1 W ∩
      candidateCovarianceStrongScreenEvent start z.1 W s}

theorem candidate_measurableSet_covarianceCommonFrequencyDeletion
    (start N : ℕ) (M W : ℝ) (s : Finset ℕ) :
    MeasurableSet (candidateCovarianceCommonFrequencyDeletionGraph start N M W s) :=
  ((candidate_measurableSet_covarianceCommonMesh start N M W).preimage measurable_snd).diff
    ((candidate_measurableSet_covarianceDStar_joint start N W).inter
      (candidate_measurableSet_covarianceStrongScreen_joint start W s))



theorem candidate_commonFrequencyMass_eq_angular_deleted
    (y start N : ℕ) (M W : ℝ) (s : Finset ℕ) (I : Set ℝ)
    {ω : Problem520.Omega} (hω : ω ∈ candidateCovarianceCommonMeshEvent start N M W) :
    candidateEulerFrequencyMass y I
        (candidateCovarianceCommonFrequencyDeletionGraph start N M W s) ω =
      ∫ t in I, {t | ω ∉ candidateCovarianceDStarEvent start N t W ∩
        candidateCovarianceStrongScreenEvent start t W s}.indicator
          (fun t => ‖candidateEulerAngularApprox y 0 ω t‖ ^ 2) t := by
  rw [candidate_eulerFrequencyMass_eq_angular]
  apply integral_congr_ae
  exact ae_of_all _ fun t => by
    dsimp only
    by_cases ht : ω ∉ candidateCovarianceDStarEvent start N t W ∩
        candidateCovarianceStrongScreenEvent start t W s
    · have hleft : (t, ω) ∈ candidateCovarianceCommonFrequencyDeletionGraph start N M W s :=
        ⟨hω, ht⟩
      rw [Set.indicator_of_mem hleft, Set.indicator_of_mem ht]
    · have hleft : (t, ω) ∉ candidateCovarianceCommonFrequencyDeletionGraph start N M W s :=
        fun h => ht h.2
      rw [Set.indicator_of_notMem hleft, Set.indicator_of_notMem ht]




end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyFatou.lean.
section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Erdos.Problem1144
noncomputable section




theorem candidate_exists_dampedEnergy_le_finiteSpectral_liminf {σ : ℝ}
    (hσ : σ ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂mu,
      ENNReal.ofReal (candidateDampedCompleteEnergy σ ω) ≤
        liminf (fun n => ENNReal.ofReal (candidateFiniteSpectralEnergy (ns n) σ ω)) atTop := by
  obtain ⟨ns, hns, hlim⟩ := candidate_exists_eulerAngularApprox_ae_subsequence hσ.1
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hlim, candidate_ae_dampedEnergy_fourier_identity hσ.1] with ω hω hid
  let G : ℝ → ℝ := fun τ => σ * ‖riemannZeta ((1 + 2 * σ : ℝ) +
    (2 * τ : ℝ) * Complex.I) * candidateSquarefreeAngularFourier ω σ τ‖ ^ 2
  let F : ℕ → ℝ → ℝ := fun n τ => σ * (candidateCompleteZetaWeight σ τ *
    harperRankinEulerDensity (ns n) (2 * σ) ω τ)
  have hGi : Integrable G := hid.1.const_mul σ
  have hG0 (τ : ℝ) : 0 ≤ G τ := mul_nonneg hσ.1.le (sq_nonneg _)
  have hFi (n : ℕ) : Integrable (F n) :=
    (candidate_integrable_weight_mul_euler (ns n) (2 * σ) ω
      (candidate_integrable_complete_zeta_weight hσ)).const_mul σ
  have hF0 (n : ℕ) (τ : ℝ) : 0 ≤ F n τ := mul_nonneg hσ.1.le
    (mul_nonneg (candidateCompleteZetaWeight_nonneg σ τ)
      (harperRankinEulerDensity_nonneg _ _ _ _))
  have hFint (n : ℕ) : (∫⁻ τ, ENNReal.ofReal (F n τ)) =
      ENNReal.ofReal (candidateFiniteSpectralEnergy (ns n) σ ω) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hFi n) (ae_of_all _ (hF0 n))]
    congr 1
    exact integral_const_mul σ _
  have hconv : ∀ᵐ τ ∂volume, Tendsto (fun n => ENNReal.ofReal (F n τ)) atTop
      (𝓝 (ENNReal.ofReal (G τ))) := by
    filter_upwards [hω] with τ hτ
    have h := ENNReal.continuous_ofReal.tendsto _ |>.comp
      (((hτ.const_mul (riemannZeta ((1 + 2 * σ : ℝ) +
        (2 * τ : ℝ) * Complex.I))).norm.pow 2).const_mul σ)
    simpa only [Function.comp_def, F, G, candidate_euler_weight_eq_norm _ hσ.1.le] using h
  have hfatou : ENNReal.ofReal (∫ τ, G τ) ≤
      liminf (fun n => ENNReal.ofReal (candidateFiniteSpectralEnergy (ns n) σ ω)) atTop := by
    rw [ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ hG0)]
    calc
      _ = ∫⁻ τ, liminf (fun n => ENNReal.ofReal (F n τ)) atTop := by
        apply lintegral_congr_ae
        exact hconv.mono fun _ h => h.liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ τ, ENNReal.ofReal (F n τ)) atTop :=
        lintegral_liminf_le' fun n => (hFi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ = _ := by simp only [hFint]
  apply (ENNReal.ofReal_le_ofReal (show candidateDampedCompleteEnergy σ ω ≤ ∫ τ, G τ from ?_)).trans hfatou
  have hU := candidateDampedCompleteEnergy_nonneg hσ.1.le ω
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have he : (∫ τ, G τ) = 2 * Real.pi * candidateDampedCompleteEnergy σ ω := by
    rw [integral_const_mul]
    exact hid.2.symm
  rw [he]
  nlinarith




theorem candidate_dampedEnergy_moment_le_of_finiteSpectral
    {σ q C : ℝ} (hσ : σ ∈ Ioc (0 : ℝ) (1 / 2)) (hq : 0 < q)
    (hbound : ∀ᶠ Y : ℕ in atTop,
      (∫ ω, candidateFiniteSpectralEnergy Y σ ω ^ q ∂mu) ≤ C) :
    Integrable (fun ω => candidateDampedCompleteEnergy σ ω ^ q) mu ∧
      (∫ ω, candidateDampedCompleteEnergy σ ω ^ q ∂mu) ≤ C := by
  obtain ⟨ns, hns, hfatou⟩ := candidate_exists_dampedEnergy_le_finiteSpectral_liminf hσ
  have hC : 0 ≤ C := by
    obtain ⟨Y, hY⟩ := hbound.exists
    exact (integral_nonneg fun ω => Real.rpow_nonneg
      (candidateFiniteSpectralEnergy_nonneg Y hσ.1.le ω) q).trans hY
  have hpow : Monotone (fun x : ℝ≥0∞ => x ^ q) :=
    fun _ _ h => ENNReal.rpow_le_rpow h hq.le
  have hpoint : ∀ᵐ ω ∂mu, ENNReal.ofReal (candidateDampedCompleteEnergy σ ω ^ q) ≤
      liminf (fun n => ENNReal.ofReal (candidateFiniteSpectralEnergy (ns n) σ ω ^ q)) atTop := by
    filter_upwards [hfatou] with ω hω
    have h := ENNReal.rpow_le_rpow hω hq.le
    rw [ENNReal.ofReal_rpow_of_nonneg (candidateDampedCompleteEnergy_nonneg hσ.1.le ω) hq.le,
      hpow.map_liminf_of_continuousAt _ ENNReal.continuous_rpow_const.continuousAt] at h
    simpa only [Function.comp_def, ENNReal.ofReal_rpow_of_nonneg
      (candidateFiniteSpectralEnergy_nonneg _ hσ.1.le ω) hq.le] using h
  have hb : (∫⁻ ω, ENNReal.ofReal (candidateDampedCompleteEnergy σ ω ^ q) ∂mu) ≤
      ENNReal.ofReal C := by
    calc
      _ ≤ ∫⁻ ω, liminf (fun n =>
          ENNReal.ofReal (candidateFiniteSpectralEnergy (ns n) σ ω ^ q)) atTop ∂mu :=
        lintegral_mono_ae hpoint
      _ ≤ liminf (fun n => ∫⁻ ω,
          ENNReal.ofReal (candidateFiniteSpectralEnergy (ns n) σ ω ^ q) ∂mu) atTop :=
        lintegral_liminf_le' fun n =>
          (candidate_integrable_finiteSpectralEnergy_rpow (ns n) σ q).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal C := by
        apply liminf_le_of_frequently_le'
        apply Filter.Eventually.frequently
        filter_upwards [hns.tendsto_atTop.eventually hbound] with n hn
        have hiN : Integrable (fun ω : Omega => candidateFiniteSpectralEnergy (ns n) σ ω ^ q) mu :=
          candidate_integrable_finiteSpectralEnergy_rpow (ns n) σ q
        rw [← ofReal_integral_eq_lintegral_ofReal hiN
          (ae_of_all _ fun ω => Real.rpow_nonneg
            (candidateFiniteSpectralEnergy_nonneg _ hσ.1.le ω) q)]
        exact ENNReal.ofReal_le_ofReal hn
  have hm : AEStronglyMeasurable (fun ω => candidateDampedCompleteEnergy σ ω ^ q) mu :=
    ((Real.continuous_rpow_const hq.le).measurable.comp
      (measurable_candidateDampedCompleteEnergy σ)).aestronglyMeasurable
  have hi : Integrable (fun ω => candidateDampedCompleteEnergy σ ω ^ q) mu := by
    refine ⟨hm, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    have he (ω : Omega) : ‖candidateDampedCompleteEnergy σ ω ^ q‖ₑ =
        ENNReal.ofReal (candidateDampedCompleteEnergy σ ω ^ q) := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg
        (Real.rpow_nonneg (candidateDampedCompleteEnergy_nonneg hσ.1.le ω) q)]
    simp_rw [he]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff hC).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun ω => Real.rpow_nonneg (candidateDampedCompleteEnergy_nonneg hσ.1.le ω) q)]
  exact hb

end
end Erdos.Problem1144

end
