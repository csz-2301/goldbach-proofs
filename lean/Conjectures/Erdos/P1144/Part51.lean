import Conjectures.Erdos.P1144.Part50
import Conjectures.Erdos.P1144.Part42
import Conjectures.Erdos.P1144.Part48
import Conjectures.Erdos.P1144.Part24
import Conjectures.Erdos.P1144.Part47
import Conjectures.Erdos.P1144.Part49
import Conjectures.Erdos.P1144.MathlibCompat
import Conjectures.Erdos.P1144.Part38
import Conjectures.Erdos.P1144.Part31
import Conjectures.Erdos.P1144.Part40
import Conjectures.Erdos.P1144.Part35
import Conjectures.Erdos.P1144.Part39

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceRowContractionEuler.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section

private theorem rowProduct_nonneg {X : Type*} {k : ℕ} {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (z : (Fin k → X) × (Fin k → X)) : 0 ≤ candidateRowProduct f z :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => hf _) (Finset.prod_nonneg fun _ _ => hf _)

private theorem rowProduct_integrable {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [SigmaFinite ν] {f : X → ℝ} (hf : Integrable f ν) (k : ℕ) :
    Integrable (candidateRowProduct f) (candidateRowPowerMeasure ν k) := by
  have hp : Integrable (fun x : Fin k → X => ∏ i, f (x i)) (Measure.pi fun _ => ν) :=
    Integrable.fintype_prod fun _ => hf
  exact hp.mul_prod hp



theorem candidate_integral_screened_white_row_contraction (H : ℝ)
    {T B d : ℝ} (hT : 0 < T) (hTB : T ≤ B)
    {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ)
    {F : ((Fin k → ℝ) × (Fin k → ℝ)) → ℝ}
    (hFm : Measurable F)
    (hFi : Integrable F (candidateRowPowerMeasure ((volume.restrict (Icc (-H) H)).restrict S) k))
    (hF : ∀ x, 0 ≤ F x) :
    (∫ z, F ((candidateRowRearrange k z).1) * candidateRowProduct
      (fun x : ℝ × ℝ => ‖candidateCovarianceWhiteKernel T B (x.1 - x.2)‖) z
      ∂candidateRowPowerMeasure
        (((volume.restrict (Icc (-H) H)).prod (volume.restrict (Icc (-H) H))).restrict
          (candidateRowPairDomain S d)) k) ≤
    candidateCovarianceLocalKernelMass T B d ^ (2 * k) *
      ∫ x, F x ∂candidateRowPowerMeasure ((volume.restrict (Icc (-H) H)).restrict S) k := by
  let μ₀ := volume.restrict (Icc (-H) H)
  let μ := μ₀.restrict S
  let E := candidateRowPairDomain S d
  let ν := (μ₀.prod μ₀).restrict E
  let w := fun x : ℝ × ℝ => (Icc (-d) d).indicator
    (fun h => ‖candidateCovarianceWhiteKernel T B h‖) (x.1 - x.2)
  have hw : ∀ x, 0 ≤ w x := fun x => indicator_nonneg (fun _ _ => norm_nonneg _) _
  have hwM : Measurable w :=
    ((candidate_measurable_whiteKernel T B).norm.indicator measurableSet_Icc).comp
      (measurable_fst.sub measurable_snd)
  have hC : 0 ≤ Real.log (B / T) := (norm_nonneg _).trans (candidate_whiteKernel_norm_le_log hT hTB 0)
  have hwC (x : ℝ × ℝ) : w x ≤ Real.log (B / T) := by
    by_cases hx : x.1 - x.2 ∈ Icc (-d) d
    · simpa only [w, indicator_of_mem hx] using candidate_whiteKernel_norm_le_log hT hTB (x.1 - x.2)
    · simpa only [w, indicator_of_notMem hx] using hC
  have hrow (x : ℝ) : (∫ y, w (x, y) ∂μ₀) ≤ candidateCovarianceLocalKernelMass T B d :=
    candidate_integral_local_whiteKernel_row_le hT hTB d x (Icc (-H) H)
  have hc := candidate_integral_row_kernel_contraction μ μ₀ k hFm hFi hF hwM hw hC
    (candidateCovarianceLocalKernelMass_nonneg T B d) hwC hrow
  have hmeasure : candidateRowPowerMeasure ν k ≤ candidateRowPowerMeasure (μ.prod μ₀) k := by
    dsimp only [ν, μ]
    rw [show (μ₀.restrict S).prod μ₀ = (μ₀.prod μ₀).restrict (S ×ˢ univ) from
      Measure.restrict_prod_eq_prod_univ S]
    rw [candidate_rowPowerMeasure_restrict, candidate_rowPowerMeasure_restrict]
    apply Measure.restrict_mono _ le_rfl
    intro z hz
    constructor
    · intro i hi
      exact ⟨(hz.1 i hi).1, mem_univ _⟩
    · intro i hi
      exact ⟨(hz.2 i hi).1, mem_univ _⟩
  have hν : ∀ᵐ x ∂ν, x ∈ E := ae_restrict_mem (candidate_measurableSet_rowPairDomain hS d)
  have hπ : ∀ᵐ z : Fin k → ℝ × ℝ ∂Measure.pi (fun _ => ν), ∀ i, z i ∈ E :=
    Filter.eventually_all.mpr fun i => Measure.tendsto_eval_ae_ae.eventually hν
  have he : ∀ᵐ z ∂candidateRowPowerMeasure ν k,
      candidateRowProduct (fun x : ℝ × ℝ => ‖candidateCovarianceWhiteKernel T B (x.1 - x.2)‖) z =
        candidateRowProduct w z := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hπ,
      Measure.quasiMeasurePreserving_snd.ae hπ] with z hz₁ hz₂
    unfold candidateRowProduct
    apply congrArg₂ (fun a b : ℝ => a * b)
    · apply Finset.prod_congr rfl
      intro i hi
      exact (indicator_of_mem (show (z.1 i).1 - (z.1 i).2 ∈ Icc (-d) d from abs_le.mp (hz₁ i).2.2) (fun h => ‖candidateCovarianceWhiteKernel T B h‖)).symm
    · apply Finset.prod_congr rfl
      intro i hi
      exact (indicator_of_mem (show (z.2 i).1 - (z.2 i).2 ∈ Icc (-d) d from abs_le.mp (hz₂ i).2.2) (fun h => ‖candidateCovarianceWhiteKernel T B h‖)).symm
  calc
    _ = ∫ z, F ((candidateRowRearrange k z).1) * candidateRowProduct w z
        ∂candidateRowPowerMeasure ν k := integral_congr_ae (he.mono fun z hz => by rw [hz])
    _ ≤ ∫ z, F ((candidateRowRearrange k z).1) * candidateRowProduct w z
        ∂candidateRowPowerMeasure (μ.prod μ₀) k :=
      integral_mono_measure hmeasure (ae_of_all _ fun z => mul_nonneg (hF _)
        (rowProduct_nonneg hw z)) hc.1
    _ ≤ _ := hc.2




theorem candidate_integral_resonant_euler_first_contraction (Y : ℕ) (ω : Omega) (H : ℝ)
    {T B d : ℝ} (hT : 0 < T) (hTB : T ≤ B)
    {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ) (m : ℤ) (ε : ℝ) :
    (∫ z in {z | |candidateRowPowerFrequency Prod.fst z - m| ≤ ε},
      candidateRowProduct (fun x : ℝ × ℝ => candidateEulerBandSquaredWeight Y ω x.1) z *
        candidateRowProduct (fun x : ℝ × ℝ => ‖candidateCovarianceWhiteKernel T B (x.1 - x.2)‖) z
      ∂candidateRowPowerMeasure
        (((volume.restrict (Icc (-H) H)).prod (volume.restrict (Icc (-H) H))).restrict
          (candidateRowPairDomain S d)) k) ≤
    candidateCovarianceLocalKernelMass T B d ^ (2 * k) *
      ∫ x in {x | |candidateRowPowerFrequency id x - m| ≤ ε},
        candidateRowProduct (candidateEulerBandSquaredWeight Y ω) x
        ∂candidateRowPowerMeasure ((volume.restrict (Icc (-H) H)).restrict S) k := by
  let A : Set ((Fin k → ℝ) × (Fin k → ℝ)) := {x | |candidateRowPowerFrequency id x - m| ≤ ε}
  let F := A.indicator (candidateRowProduct (candidateEulerBandSquaredWeight Y ω))
  have hA : MeasurableSet A := by
    unfold A candidateRowPowerFrequency
    exact measurableSet_le (by fun_prop) measurable_const
  have hD : Measurable (candidateEulerBandSquaredWeight Y ω) := by
    rw [show candidateEulerBandSquaredWeight Y ω = (fun t => ‖candidateEulerAngularApprox Y 0 ω t‖ ^ 2) from funext (candidate_eulerBandSquaredWeight_eq_norm_sq Y ω)]
    exact (candidate_continuous_criticalEulerAngularApprox Y ω).measurable.norm.pow_const 2
  have hFm : Measurable F := by
    apply Measurable.indicator _ hA
    unfold candidateRowProduct
    fun_prop
  have hDi : Integrable (candidateEulerBandSquaredWeight Y ω)
      ((volume.restrict (Icc (-H) H)).restrict S) := by
    have hi : Integrable (fun t => ‖candidateEulerAngularApprox Y 0 ω t‖ ^ 2)
        (volume.restrict (Icc (-H) H)) :=
      ((candidate_continuous_criticalEulerAngularApprox Y ω).norm.pow 2).integrableOn_Icc
    rw [show candidateEulerBandSquaredWeight Y ω = (fun t => ‖candidateEulerAngularApprox Y 0 ω t‖ ^ 2) from funext (candidate_eulerBandSquaredWeight_eq_norm_sq Y ω)]
    exact hi.mono_measure Measure.restrict_le_self
  have hFi := (rowProduct_integrable hDi k).indicator hA
  have hF (x : (Fin k → ℝ) × (Fin k → ℝ)) : 0 ≤ F x := by
    apply indicator_nonneg _ x
    intro y hy
    apply rowProduct_nonneg _ y
    intro t
    rw [candidate_eulerBandSquaredWeight_eq_norm_sq]
    positivity
  have hc := candidate_integral_screened_white_row_contraction H hT hTB hS k hFm hFi hF (d := d)
  have hAc : MeasurableSet {z : (Fin k → ℝ × ℝ) × (Fin k → ℝ × ℝ) |
      |candidateRowPowerFrequency Prod.fst z - m| ≤ ε} := by
    unfold candidateRowPowerFrequency
    exact measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator hAc, ← integral_indicator hA]
  convert hc using 1
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    by_cases hz : |candidateRowPowerFrequency Prod.fst z - m| ≤ ε
    · rw [indicator_of_mem (show z ∈ {z | |candidateRowPowerFrequency Prod.fst z - m| ≤ ε} from hz)]
      change _ = A.indicator _ ((candidateRowRearrange k z).1) * _
      rw [indicator_of_mem (show (candidateRowRearrange k z).1 ∈ A from hz)]
      rfl
    · rw [indicator_of_notMem (show z ∉ {z | |candidateRowPowerFrequency Prod.fst z - m| ≤ ε} from hz)]
      change _ = A.indicator _ ((candidateRowRearrange k z).1) * _
      rw [indicator_of_notMem (show (candidateRowRearrange k z).1 ∉ A from hz), zero_mul]

private theorem whiteKernel_norm_neg (T B h : ℝ) :
    ‖candidateCovarianceWhiteKernel T B (-h)‖ = ‖candidateCovarianceWhiteKernel T B h‖ := by
  have hc : candidateCovarianceWhiteKernel T B (-h) =
      starRingEnd ℂ (candidateCovarianceWhiteKernel T B h) := by
    unfold candidateCovarianceWhiteKernel candidateCovarianceMeasureKernel
    calc
      _ = ∫ r in Icc T B, starRingEnd ℂ (((1 / r : ℝ) : ℂ) * candidateCovariancePhase (-h * r)) := by
        apply integral_congr_ae
        exact ae_of_all _ fun r => by
          simp only [map_mul, Complex.conj_ofReal]
          congr 1
          unfold candidateCovariancePhase
          rw [← Complex.exp_conj]
          simp
      _ = _ := integral_conj
  rw [hc, RCLike.norm_conj]

private def rowSwap (k : ℕ) :
    ((Fin k → ℝ × ℝ) × (Fin k → ℝ × ℝ)) ≃ᵐ
      ((Fin k → ℝ × ℝ) × (Fin k → ℝ × ℝ)) where
  toFun z := (fun i => (z.1 i).swap, fun i => (z.2 i).swap)
  invFun z := (fun i => (z.1 i).swap, fun i => (z.2 i).swap)
  left_inv z := by ext <;> rfl
  right_inv z := by ext <;> rfl
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private theorem rowSwap_preserving (H d : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ) :
    let ν := ((volume.restrict (Icc (-H) H)).prod (volume.restrict (Icc (-H) H))).restrict
      (candidateRowPairDomain S d)
    MeasurePreserving (rowSwap k) (candidateRowPowerMeasure ν k) (candidateRowPowerMeasure ν k) := by
  let μ₀ := volume.restrict (Icc (-H) H)
  let E := candidateRowPairDomain S d
  let ν := (μ₀.prod μ₀).restrict E
  have hE : MeasurableSet E := candidate_measurableSet_rowPairDomain hS d
  have hp : Prod.swap ⁻¹' E = E := by
    ext x
    change (x.2 ∈ S ∧ x.1 ∈ S ∧ |x.2 - x.1| ≤ d) ↔
      (x.1 ∈ S ∧ x.2 ∈ S ∧ |x.1 - x.2| ≤ d)
    rw [abs_sub_comm x.2 x.1]
    tauto
  have hswap : MeasurePreserving Prod.swap ν ν := by
    have h := (Measure.measurePreserving_swap (μ := μ₀) (ν := μ₀)).restrict_preimage hE
    rwa [hp] at h
  have hπ := measurePreserving_pi (fun _ : Fin k => ν) (fun _ : Fin k => ν) (fun _ => hswap)
  exact hπ.prod hπ



theorem candidate_integral_resonant_euler_second_contraction (Y : ℕ) (ω : Omega) (H : ℝ)
    {T B d : ℝ} (hT : 0 < T) (hTB : T ≤ B)
    {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ) (m : ℤ) (ε : ℝ) :
    (∫ z in {z | |candidateRowPowerFrequency Prod.snd z - m| ≤ ε},
      candidateRowProduct (fun x : ℝ × ℝ => candidateEulerBandSquaredWeight Y ω x.2) z *
        candidateRowProduct (fun x : ℝ × ℝ => ‖candidateCovarianceWhiteKernel T B (x.1 - x.2)‖) z
      ∂candidateRowPowerMeasure
        (((volume.restrict (Icc (-H) H)).prod (volume.restrict (Icc (-H) H))).restrict
          (candidateRowPairDomain S d)) k) ≤
    candidateCovarianceLocalKernelMass T B d ^ (2 * k) *
      ∫ x in {x | |candidateRowPowerFrequency id x - m| ≤ ε},
        candidateRowProduct (candidateEulerBandSquaredWeight Y ω) x
        ∂candidateRowPowerMeasure ((volume.restrict (Icc (-H) H)).restrict S) k := by
  let ν := ((volume.restrict (Icc (-H) H)).prod (volume.restrict (Icc (-H) H))).restrict
      (candidateRowPairDomain S d)
  let Q := candidateRowPowerMeasure ν k
  let A₁ : Set ((Fin k → ℝ × ℝ) × (Fin k → ℝ × ℝ)) :=
    {z | |candidateRowPowerFrequency Prod.fst z - m| ≤ ε}
  let A₂ : Set ((Fin k → ℝ × ℝ) × (Fin k → ℝ × ℝ)) :=
    {z | |candidateRowPowerFrequency Prod.snd z - m| ≤ ε}
  let f₁ := fun z : (Fin k → ℝ × ℝ) × (Fin k → ℝ × ℝ) =>
    candidateRowProduct (fun x : ℝ × ℝ => candidateEulerBandSquaredWeight Y ω x.1) z *
      candidateRowProduct (fun x : ℝ × ℝ => ‖candidateCovarianceWhiteKernel T B (x.1 - x.2)‖) z
  let f₂ := fun z : (Fin k → ℝ × ℝ) × (Fin k → ℝ × ℝ) =>
    candidateRowProduct (fun x : ℝ × ℝ => candidateEulerBandSquaredWeight Y ω x.2) z *
      candidateRowProduct (fun x : ℝ × ℝ => ‖candidateCovarianceWhiteKernel T B (x.1 - x.2)‖) z
  have hA₁ : MeasurableSet A₁ := by
    unfold A₁ candidateRowPowerFrequency
    exact measurableSet_le (by fun_prop) measurable_const
  have hA₂ : MeasurableSet A₂ := by
    unfold A₂ candidateRowPowerFrequency
    exact measurableSet_le (by fun_prop) measurable_const
  have he : (∫ z in A₂, f₂ z ∂Q) = ∫ z in A₁, f₁ z ∂Q := by
    rw [← integral_indicator hA₂, ← integral_indicator hA₁]
    have h := (rowSwap_preserving H d hS k).integral_comp' (A₁.indicator f₁)
    calc
      _ = ∫ z, A₁.indicator f₁ (rowSwap k z) ∂Q := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => by
          change A₂.indicator f₂ z = A₁.indicator f₁ (rowSwap k z)
          have hs : rowSwap k z ∈ A₁ ↔ z ∈ A₂ := Iff.rfl
          by_cases hz : z ∈ A₂
          · rw [indicator_of_mem hz, indicator_of_mem (hs.mpr hz)]
            dsimp only [f₁, f₂, candidateRowProduct, rowSwap, MeasurableEquiv.coe_mk]
            apply congrArg (fun w : ℝ =>
              ((∏ i, candidateEulerBandSquaredWeight Y ω (z.1 i).2) *
                (∏ i, candidateEulerBandSquaredWeight Y ω (z.2 i).2)) * w)
            have hn (a b : ℝ) : ‖candidateCovarianceWhiteKernel T B (b - a)‖ =
                ‖candidateCovarianceWhiteKernel T B (a - b)‖ := by
              rw [show b - a = -(a - b) by ring, whiteKernel_norm_neg]
            apply congrArg₂ (fun a b : ℝ => a * b)
            · apply Finset.prod_congr rfl
              intro i hi
              exact (hn (z.1 i).1 (z.1 i).2).symm
            · apply Finset.prod_congr rfl
              intro i hi
              exact (hn (z.2 i).1 (z.2 i).2).symm
          · rw [indicator_of_notMem hz, indicator_of_notMem (hs.not.mpr hz)]
      _ = _ := h
  exact he.trans_le (candidate_integral_resonant_euler_first_contraction Y ω H hT hTB hS k m ε)



theorem candidate_integral_resonant_paired_euler_contraction (Y : ℕ) (ω : Omega) (H : ℝ)
    {T B d : ℝ} (hT : 0 < T) (hTB : T ≤ B) (hd : 0 ≤ d)
    {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ) (m : ℤ) (ε : ℝ) :
    (∫ z in {z | |candidateRowPowerFrequency Prod.snd z - m| ≤ ε},
      candidateRowProduct (candidateEulerBandRowWeight Y ω T B) z
      ∂candidateRowPowerMeasure
        (((volume.restrict (Icc (-H) H)).prod (volume.restrict (Icc (-H) H))).restrict
          (candidateRowPairDomain S d)) k) ≤
    candidateCovarianceLocalKernelMass T B d ^ (2 * k) *
      ∫ x in {x | |candidateRowPowerFrequency id x - m| ≤ ε + 2 * k * d},
        candidateRowProduct (candidateEulerBandSquaredWeight Y ω) x
        ∂candidateRowPowerMeasure ((volume.restrict (Icc (-H) H)).restrict S) k := by
  have hp := candidate_integral_resonant_paired_euler_le Y ω H hT hTB hd hS k m ε
  have h₁ := candidate_integral_resonant_euler_first_contraction Y ω H hT hTB hS k m
    (ε + 2 * k * d) (d := d)
  have h₂ := candidate_integral_resonant_euler_second_contraction Y ω H hT hTB hS k m
    (ε + 2 * k * d) (d := d)
  dsimp only at hp
  linarith


theorem candidate_integral_resonant_paired_euler_contraction_log (Y : ℕ) (ω : Omega) (H : ℝ)
    {T B d : ℝ} (hT : 0 < T) (hTB : T ≤ B) (hd : 0 ≤ d)
    {S : Set ℝ} (hS : MeasurableSet S) (k : ℕ) (m : ℤ) (ε : ℝ) :
    (∫ z in {z | |candidateRowPowerFrequency Prod.snd z - m| ≤ ε},
      candidateRowProduct (candidateEulerBandRowWeight Y ω T B) z
      ∂candidateRowPowerMeasure
        (((volume.restrict (Icc (-H) H)).prod (volume.restrict (Icc (-H) H))).restrict
          (candidateRowPairDomain S d)) k) ≤
    (2 * (Real.log (B / T) + 2) * Real.log (1 + T * d) / T) ^ (2 * k) *
      ∫ x in {x | |candidateRowPowerFrequency id x - m| ≤ ε + 2 * k * d},
        candidateRowProduct (candidateEulerBandSquaredWeight Y ω) x
        ∂candidateRowPowerMeasure ((volume.restrict (Icc (-H) H)).restrict S) k := by
  apply (candidate_integral_resonant_paired_euler_contraction Y ω H hT hTB hd hS k m ε).trans
  apply mul_le_mul_of_nonneg_right
  · exact pow_le_pow_left₀ (candidateCovarianceLocalKernelMass_nonneg T B d)
      (candidate_local_whiteKernel_mass_le hT hTB hd) (2 * k)
  · apply integral_nonneg
    intro x
    apply rowProduct_nonneg _ x
    intro t
    rw [candidate_eulerBandSquaredWeight_eq_norm_sq]
    positivity

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceFarMoment.lean.
section

open MeasureTheory Set

namespace Erdos.Problem1144

private theorem half_pair_integrable (Y : ℕ) (t v : ℝ) :
    Integrable (fun ω : Omega => Real.sqrt (Problem520.harperEulerDensity Y ω t) *
      Real.sqrt (Problem520.harperEulerDensity Y ω v)) mu := by
  have hm : Measurable (fun ω : Omega => Real.sqrt (Problem520.harperEulerDensity Y ω t) *
      Real.sqrt (Problem520.harperEulerDensity Y ω v)) :=
    (Problem520.stronglyMeasurable_harperEulerDensity Y t).measurable.sqrt.mul
      (Problem520.stronglyMeasurable_harperEulerDensity Y v).measurable.sqrt
  apply (integrable_const (Real.sqrt (Problem520.harperEulerDensityUniformBound Y) *
    Real.sqrt (Problem520.harperEulerDensityUniformBound Y))).mono' hm.aestronglyMeasurable
  exact ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact mul_le_mul
      (Real.sqrt_le_sqrt (Problem520.harperEulerDensity_le_uniformBound Y ω t))
      (Real.sqrt_le_sqrt (Problem520.harperEulerDensity_le_uniformBound Y ω v))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem integral_rowWeight_le (Y : ℕ) (T B : ℝ) (z : ℝ × ℝ) :
    (∫ ω, candidateEulerBandRowWeight Y ω T B z ∂mu) ≤
      4 * (∫ ω, Real.sqrt (Problem520.harperEulerDensity Y ω z.1) *
        Real.sqrt (Problem520.harperEulerDensity Y ω z.2) ∂mu) *
          ‖candidateCovarianceWhiteKernel T B (z.1 - z.2)‖ := by
  have hi := ((half_pair_integrable Y z.1 z.2).const_mul 4).mul_const
    ‖candidateCovarianceWhiteKernel T B (z.1 - z.2)‖
  have hp : Measurable (fun ω : Omega => (z, ω)) := measurable_const.prodMk measurable_id
  have hm0 := (candidate_measurable_eulerBandRowWeight_joint Y T B).comp hp
  have hm : Measurable (fun ω : Omega => candidateEulerBandRowWeight Y ω T B z) := by
    simpa only [Function.comp_def] using hm0
  have hn (ω : Omega) : 0 ≤ candidateEulerBandRowWeight Y ω T B z := by
    unfold candidateEulerBandRowWeight
    positivity
  have hri : Integrable (fun ω : Omega => candidateEulerBandRowWeight Y ω T B z) mu :=
    hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hn ω)]
      exact candidate_eulerBandRowWeight_le_halfDensityPair Y ω T B z)
  have hb := integral_mono hri hi (fun ω => candidate_eulerBandRowWeight_le_halfDensityPair Y ω T B z)
  simpa only [integral_mul_const, integral_const_mul] using hb





theorem candidate_exists_farMass_expectation_bound :
    ∃ C > 0, ∃ J : ℕ, ∀ start stop : ℕ, J ≤ start → start ≤ stop →
      ∀ h M d T B : ℝ, 0 < h → 0 ≤ M → 0 < d → 0 < T → T ≤ B →
        2 * M ≤ candidateCovarianceHeightWindow start →
        let A := Real.log (Problem520.harperBlockEndpoint start : ℝ)
        let L := Real.log (Problem520.harperBlockEndpoint stop : ℝ)
        let U := A * (2 * M) + 3 * Real.log (1 + L * (2 * M))
        (∫ ω, candidateEulerBandFarMass (Problem520.harperBlockEndpoint stop)
          T B h M d ω ∂mu) ≤
          C * Real.sqrt L * Real.sqrt (max A (1 / h)) * Real.sqrt (A + 2 / d) *
            (2 * (Real.log (B / T) + 2) * Real.log (1 + T * (2 * M)) / T) *
            (Real.sqrt (2 * M) * Real.sqrt U) := by
  obtain ⟨C, hC, J, hmoment⟩ := candidate_exists_halfDensityPair_gapEnvelope_moment_bound
  refine ⟨4 * C, by positivity, J, ?_⟩
  intro start stop hstart hss h M d T B hh hM hd hT hTB hwin
  let Y := Problem520.harperBlockEndpoint stop
  let A := Real.log (Problem520.harperBlockEndpoint start : ℝ)
  let L := Real.log (Y : ℝ)
  let G := candidateCovarianceGapEnvelope start stop
  let S := candidateCovarianceFarAnnulus h M d
  let F : (ℝ × ℝ) → ℝ := fun z => Real.sqrt (G |z.1 - z.2|) *
    Real.sqrt (G |z.1 + z.2|) * ‖candidateCovarianceWhiteKernel T B (z.1 - z.2)‖
  let V := (4 * C) * Real.sqrt L * Real.sqrt (max A (1 / h))
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hFn (z : ℝ × ℝ) : 0 ≤ F z := by dsimp [F]; positivity
  have hsub : S ⊆ candidateCovarianceFarFrequencyDomain M d := by
    intro z hz
    exact ⟨hz.2.1, hz.2.2.2.1, hz.2.2.2.2⟩
  have hFi : IntegrableOn F (candidateCovarianceFarFrequencyDomain M d) (volume.prod volume) :=
    candidate_integrableOn_far_gapKernel start stop hT hTB M d
  have hpoint (z : ℝ × ℝ) (hz : z ∈ S) :
      (∫ ω, candidateEulerBandRowWeight Y ω T B z ∂mu) ≤ V * F z := by
    have hm := hmoment start stop hstart hss h M z.1 z.2 hh hz.1 hz.2.2.1 hz.2.1 hz.2.2.2.1 hwin
    calc
      _ ≤ 4 * (∫ ω, Real.sqrt (Problem520.harperEulerDensity Y ω z.1) *
          Real.sqrt (Problem520.harperEulerDensity Y ω z.2) ∂mu) *
            ‖candidateCovarianceWhiteKernel T B (z.1 - z.2)‖ := integral_rowWeight_le Y T B z
      _ ≤ 4 * (C * Real.sqrt L * Real.sqrt (max A (1 / h)) *
          Real.sqrt (G |z.1 - z.2|) * Real.sqrt (G |z.1 + z.2|)) *
            ‖candidateCovarianceWhiteKernel T B (z.1 - z.2)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (norm_nonneg _)
      _ = _ := by dsimp only [V, F]; ring
  have hi := (candidate_integrable_farRowWeight_joint Y hT hTB h M d).integral_prod_left
  rw [candidate_integral_farMass_eq Y hT hTB]
  dsimp only
  calc
    _ ≤ ∫ z in S, V * F z ∂volume.prod volume :=
      integral_mono_ae hi ((hFi.mono_set hsub).const_mul V)
        ((ae_restrict_mem (candidate_measurableSet_farAnnulus h M d)).mono fun z hz => hpoint z hz)
    _ = V * ∫ z in S, F z ∂volume.prod volume := integral_const_mul _ _
    _ ≤ V * ∫ z in candidateCovarianceFarFrequencyDomain M d, F z ∂volume.prod volume :=
      mul_le_mul_of_nonneg_left
        (integral_mono_measure (Measure.restrict_mono hsub le_rfl) (ae_of_all _ hFn) hFi) hV
    _ ≤ V * (Real.sqrt (A + 2 / d) *
        (2 * (Real.log (B / T) + 2) * Real.log (1 + T * (2 * M)) / T) *
        (Real.sqrt (2 * M) * Real.sqrt (A * (2 * M) + 3 * Real.log (1 + L * (2 * M))))) :=
      mul_le_mul_of_nonneg_left (candidate_integral_far_gapKernel_le start stop hT hTB hM hd) hV
    _ = _ := by dsimp only [V, A, L, Y]; ring

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateStationaryGaussianTails.lean.
section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped BigOperators Topology NNReal

namespace Erdos.Problem1144

local instance {ι : Type*} : MeasurableSpace (Matrix ι ι ℝ) :=
  inferInstanceAs (MeasurableSpace (ι → ι → ℝ))

private theorem exists_maximumTail_realization
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Measure Omega) [IsProbabilityMeasure Q]
    (A : Omega → Matrix ι ι ℝ) (V : Omega → ℝ) (r : ℝ)
    (hA : Measurable A) (hV : ∀ ω, 0 ≤ V ω)
    (hgood : ∀ᵐ ω ∂Q, (A ω).PosSemidef ∧ ∀ i, A ω i i ≤ V ω) :
    ∃ (X : ι → Omega × EuclideanSpace ℝ ι → ℝ) (v : Omega → ι → ℝ≥0),
      (∀ i, Measurable (X i)) ∧
      (∀ ω i, (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).map
        (fun ξ => X i (ω, ξ)) = gaussianReal 0 (v ω i)) ∧
      (∀ ω i, (v ω i : ℝ) ≤ V ω) ∧
      Integrable (fun ω => candidateGaussianMaximumTail (A ω) r) Q ∧
      (∫ ω, candidateGaussianMaximumTail (A ω) r ∂Q) =
        (Q.prod (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1)).real
          {z | ∃ i, r ≤ |X i z|} := by
  classical
  let G : Set Omega := {ω | (A ω).PosSemidef ∧ ∀ i, A ω i i ≤ V ω}
  have huniv : NullMeasurableSet (univ : Set Omega) Q := MeasurableSet.univ.nullMeasurableSet
  have hnull : NullMeasurableSet G Q := huniv.congr (by
    filter_upwards [hgood] with ω hω
    change True ↔ ((A ω).PosSemidef ∧ ∀ i, A ω i i ≤ V ω)
    exact ⟨fun _ => hω, fun _ => True.intro⟩)
  obtain ⟨E, hEG, hE, hEGae⟩ := hnull.exists_measurable_subset_ae_eq
  have hEae : ∀ᵐ ω ∂Q, ω ∈ E := by
    filter_upwards [hgood, hEGae] with ω hg he
    exact he.mpr hg
  let B : Omega → Matrix ι ι ℝ := E.indicator A
  have hB : Measurable B := hA.indicator hE
  have hBpos (ω : Omega) : (B ω).PosSemidef := by
    by_cases hω : ω ∈ E
    · simpa only [B, indicator_of_mem hω] using (hEG hω).1
    · simp only [B, indicator_of_notMem hω]
      exact Matrix.PosSemidef.zero
  have hBdiag (ω : Omega) (i : ι) : B ω i i ≤ V ω := by
    by_cases hω : ω ∈ E
    · simpa only [B, indicator_of_mem hω] using (hEG hω).2 i
    · simpa only [B, indicator_of_notMem hω, Matrix.zero_apply] using hV ω
  have hBA : B =ᵐ[Q] A := by
    filter_upwards [hEae] with ω hω
    exact indicator_of_mem hω A
  let F := candidateConditionalGaussian B
  have hF : Measurable F := candidate_measurable_conditionalGaussian hB hBpos
  let X : ι → Omega × EuclideanSpace ℝ ι → ℝ := fun i z => F z i
  let v : Omega → ι → ℝ≥0 := fun ω i => (B ω i i).toNNReal
  have hXm (i : ι) : Measurable (X i) :=
    (show Measurable (fun x : EuclideanSpace ℝ ι => x i) by fun_prop).comp hF
  have hXmap (ω : Omega) (i : ι) :
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).map (fun ξ => X i (ω, ξ)) =
        gaussianReal 0 (v ω i) := by
    have hm : Measurable (fun ξ => F (ω, ξ)) := hF.comp measurable_prodMk_left
    rw [show (fun ξ => X i (ω, ξ)) = (fun x : EuclideanSpace ℝ ι => x i) ∘
        (fun ξ => F (ω, ξ)) from rfl, ← Measure.map_map (by fun_prop) hm,
      candidate_conditionalGaussian_map B hBpos ω]
    exact (measurePreserving_eval_multivariateGaussian (μ := 0) (hBpos ω) (i := i)).map_eq
  let U : Set (Omega × EuclideanSpace ℝ ι) := {z | ∃ i, r ≤ |X i z|}
  have hU : MeasurableSet U := by
    simp only [U, setOf_exists]
    exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const (hXm i).abs
  have hbox : MeasurableSet {x : EuclideanSpace ℝ ι | ∃ i, r ≤ |x i|} := by
    simp only [setOf_exists]
    exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const (by fun_prop)
  have hfiber (ω : Omega) :
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).real
        {ξ | (ω, ξ) ∈ U} = candidateGaussianMaximumTail (B ω) r := by
    have hpres : MeasurePreserving (fun ξ => F (ω, ξ))
        (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1)
        (multivariateGaussian 0 (B ω)) :=
      ⟨hF.comp measurable_prodMk_left, candidate_conditionalGaussian_map B hBpos ω⟩
    exact hpres.measureReal_preimage hbox.nullMeasurableSet
  have hiB : Integrable (fun ω => candidateGaussianMaximumTail (B ω) r) Q := by
    have hi : Integrable (fun ω => (multivariateGaussian (0 : EuclideanSpace ℝ ι) 1).real
        {ξ | (ω, ξ) ∈ U}) Q := Measure.integrable_measure_prodMk_left hU (by finiteness)
    simpa only [hfiber] using hi
  have heq : (fun ω => candidateGaussianMaximumTail (B ω) r) =ᵐ[Q]
      (fun ω => candidateGaussianMaximumTail (A ω) r) :=
    hBA.fun_comp (fun M => candidateGaussianMaximumTail M r)
  refine ⟨X, v, hXm, hXmap, fun ω i => ?_, hiB.congr heq, ?_⟩
  · simpa only [v, Real.coe_toNNReal _ (hBpos ω).diag_nonneg] using hBdiag ω i
  · rw [← integral_congr_ae heq]
    simp_rw [← hfiber]
    rw [measureReal_def, Measure.prod_apply hU]
    exact integral_toReal (measurable_measure_prodMk_left hU).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)




theorem candidate_integral_gaussianMaximumTail_le_log_variance
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (Q : Measure Omega) [IsProbabilityMeasure Q]
    (A : Omega → Matrix ι ι ℝ) (V : Omega → ℝ) {r : ℝ}
    (hA : Measurable A) (hVm : Measurable V) (hV : ∀ ω, 0 ≤ V ω)
    (hgood : ∀ᵐ ω ∂Q, (A ω).PosSemidef ∧ ∀ i, A ω i i ≤ V ω)
    (hVi : Integrable V Q) (hr : 0 < r) :
    Integrable (fun ω => candidateGaussianMaximumTail (A ω) r) Q ∧
    (∫ ω, candidateGaussianMaximumTail (A ω) r ∂Q) ≤
      4 * Real.log (2 * Fintype.card ι) * (∫ ω, V ω ∂Q) / r ^ 2 +
        1 / (2 * Fintype.card ι) := by
  obtain ⟨X, v, hXm, hX, hv, hi, heq⟩ :=
    exists_maximumTail_realization Q A V r hA hV hgood
  refine ⟨hi, ?_⟩
  rw [heq]
  exact candidate_gaussian_maximum_tail_le_log_variance
    (V := fun ω => ⟨V ω, hV ω⟩) hXm hVm.subtype_mk hX hv hVi hr



theorem candidate_integrable_gaussianMaximumTail_of_ae_posSemidef
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Measure Omega) [IsProbabilityMeasure Q]
    (A : Omega → Matrix ι ι ℝ) (hA : Measurable A)
    (hpos : ∀ᵐ ω ∂Q, (A ω).PosSemidef) (r : ℝ) :
    Integrable (fun ω => candidateGaussianMaximumTail (A ω) r) Q := by
  classical
  let V := fun ω => ∑ i, |A ω i i|
  have hV (ω : Omega) : 0 ≤ V ω := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hgood : ∀ᵐ ω ∂Q, (A ω).PosSemidef ∧ ∀ i, A ω i i ≤ V ω := by
    filter_upwards [hpos] with ω hp
    refine ⟨hp, fun i => ?_⟩
    exact (le_abs_self _).trans (Finset.single_le_sum (fun j _ => abs_nonneg (A ω j j))
      (Finset.mem_univ i))
  obtain ⟨_, _, _, _, _, hi, _⟩ := exists_maximumTail_realization Q A V r hA hV hgood
  exact hi



theorem candidate_integral_squarefreeHighCovariance_tail_le
    (s : Finset ℕ) (η : s → Bool) {m : ℕ} (hm : 0 < m)
    (u : Fin m → ℝ) {σ H r : ℝ} (hσ : 0 < σ) (hH : 0 < H) (hr : 0 < r) :
    Integrable (fun ω => candidateGaussianMaximumTail
      (candidateSquarefreeHighCovariance ω σ H u) r) (candidateCylinderLaw s η) ∧
    (∫ ω, candidateGaussianMaximumTail (candidateSquarefreeHighCovariance ω σ H u) r
      ∂candidateCylinderLaw s η) ≤
      4 * Real.log (2 * m) * ((σ + 1 / 2) /
        (Real.pi * H * mu.real (candidateCylinder s η))) / r ^ 2 + 1 / (2 * m) := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hg : ∀ᵐ ω ∂candidateCylinderLaw s η,
      (candidateSquarefreeHighCovariance ω σ H u).PosSemidef ∧
      ∀ i, candidateSquarefreeHighCovariance ω σ H u i i ≤
        candidateSquarefreeSpectralTailVariance ω σ H := by
    filter_upwards [candidateCylinderLaw_ae_squarefree_covariance_split s η hσ] with ω hω
    exact ⟨(hω m u H).2.2.1, fun i => ((hω m u H).2.2.2 i).le⟩
  have hv := candidateCylinderLaw_integral_squarefreeSpectralTailVariance_le s η hσ hH
  have h := candidate_integral_gaussianMaximumTail_le_log_variance (candidateCylinderLaw s η)
    (fun ω => candidateSquarefreeHighCovariance ω σ H u)
    (fun ω => candidateSquarefreeSpectralTailVariance ω σ H)
    (measurable_candidateSquarefreeHighCovariance σ H u)
    (measurable_candidateSquarefreeSpectralTailVariance σ H)
    (fun ω => candidateSquarefreeSpectralTailVariance_nonneg ω hσ.le H) hg hv.1 hr
  refine ⟨h.1, h.2.trans ?_⟩
  simp only [Fintype.card_fin]
  apply add_le_add _ le_rfl
  apply div_le_div_of_nonneg_right _ (sq_nonneg r)
  exact mul_le_mul_of_nonneg_left hv.2 (mul_nonneg (by norm_num)
    (Real.log_nonneg (by exact_mod_cast show 1 ≤ 2 * m by omega)))



theorem candidate_measurable_stationaryExtensionCovariance
    {ι : Type*} (u : ι → ℝ) (T W : ℝ) :
    Measurable (fun ω => candidateStationaryExtensionCovariance ω u T W) := by
  have hf (i : ι) : Measurable (fun z : Omega × ℝ =>
      harperCandidateLogProcess z.1 (u i - z.2) * Real.exp (-(W / T) * (u i - z.2))) :=
    (measurable_harperCandidateLogProcess.comp
      (measurable_fst.prodMk (measurable_const.sub measurable_snd))).mul (by fun_prop)
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  exact StronglyMeasurable.measurable
    (StronglyMeasurable.integral_prod_right
      (f := fun ω v => (1 / T) *
        (harperCandidateLogProcess ω (u i - v) * Real.exp (-(W / T) * (u i - v))) *
        (harperCandidateLogProcess ω (u j - v) * Real.exp (-(W / T) * (u j - v))))
      ((measurable_const.mul (hf i)).mul (hf j)).stronglyMeasurable
      (ν := volume.restrict (Iio T)))



theorem candidate_integrable_stationaryExtension_tail
    (s : Finset ℕ) (η : s → Bool) {m : ℕ} (u : Fin m → ℝ)
    {T W : ℝ} (hT : 0 < T) (hW : 0 < W) (r : ℝ) :
    Integrable (fun ω => candidateGaussianMaximumTail
      (candidateStationaryExtensionCovariance ω u T W) r) (candidateCylinderLaw s η) := by
  apply candidate_integrable_gaussianMaximumTail_of_ae_posSemidef (candidateCylinderLaw s η)
    (fun ω => candidateStationaryExtensionCovariance ω u T W)
    (candidate_measurable_stationaryExtensionCovariance u T W) _ r
  filter_upwards [candidateCylinderLaw_ae_complete_stationary_split s η hT hW] with ω hω
  exact (hω m u).2.2




theorem candidate_integral_stationaryExtension_tail_le_energy_moment
    (s : Finset ℕ) (η : s → Bool) {m : ℕ} (hm : 0 < m) (u : Fin m → ℝ)
    {c T W M q r : ℝ} (hc : 0 ≤ c) (hT : 0 < T) (hW : 0 < W)
    (hM : 0 < M) (hq : 0 < q) (hr : 0 < r)
    (hu : ∀ i, (1 + c) * T ≤ u i)
    (hMoment : Integrable (fun ω => candidateDampedCompleteEnergy (W / (2 * T)) ω ^ q)
      (candidateCylinderLaw s η)) :
    Integrable (fun ω => candidateGaussianMaximumTail
      (candidateStationaryExtensionCovariance ω u T W) r) (candidateCylinderLaw s η) ∧
    (∫ ω, candidateGaussianMaximumTail (candidateStationaryExtensionCovariance ω u T W) r
      ∂candidateCylinderLaw s η) ≤
      4 * Real.log (2 * m) * (2 * Real.exp (-c * W) / W * M) / r ^ 2 +
        1 / (2 * m) +
        (∫ ω, candidateDampedCompleteEnergy (W / (2 * T)) ω ^ q
          ∂candidateCylinderLaw s η) / M ^ q := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hgood : ∀ᵐ ω ∂candidateCylinderLaw s η,
      (candidateStationaryExtensionCovariance ω u T W).PosSemidef ∧
      ∀ i, candidateStationaryExtensionCovariance ω u T W i i ≤
        candidateCompleteStationaryTailVariance ω c T W := by
    filter_upwards [candidateCylinderLaw_ae_complete_stationary_split s η hT hW,
      candidateCylinderLaw_ae_stationaryExtension_diag_le s η hT hW] with ω hpos hdiag
    exact ⟨(hpos m u).2.2, hdiag m u hu⟩
  obtain ⟨X, v, hXm, hX, hv, hi, heq⟩ := exists_maximumTail_realization
    (candidateCylinderLaw s η) (fun ω => candidateStationaryExtensionCovariance ω u T W)
    (fun ω => candidateCompleteStationaryTailVariance ω c T W) r
    (candidate_measurable_stationaryExtensionCovariance u T W)
    (fun ω => by unfold candidateCompleteStationaryTailVariance; positivity) hgood
  refine ⟨hi, ?_⟩
  rw [heq]
  simpa only [Fintype.card_fin] using candidate_stationary_gaussian_maximum_le_energy_moment
    s η hc hT hW hM hq hr hXm hX (ae_of_all _ hv) hMoment

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyMatchedRectangle.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144



theorem candidate_rankinScheduledSmoothRectangle_sub_matched_le
    (y j : ℕ) (a : ℝ) (ha : 0 ≤ a) (t s T l r b d : ℝ) (hT : 0 < T)
    (hfrequency : 4 * T ≤ Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))
    (hA : 0 < harperRankinTwoHeightBlockCoordinateCovariance y
      (Problem520.harperScheduledPrimeBlock y j) a ha t s t t) :
    |harperBivariateSmoothRectangle (Problem520.harperFejerMeasureScaled T)
      (harperRankinTwoHeightPrimeBlockVectorLaw y (Problem520.harperScheduledPrimeBlock y j)
        a ha t s) l r b d -
      harperBivariateSmoothRectangle (Problem520.harperFejerMeasureScaled T)
        (candidateRankinMatchedGaussianLaw y
          (Problem520.harperScheduledPrimeBlock y j) a ha t s) l r b d| ≤
      (2 * Real.pi)⁻¹ ^ 2 * |r - l| * |d - b| *
        ((Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ *
          (512 * T ^ 5 + 128 * T ^ 6)) := by
  let q := (Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hbound := abs_harperBivariateSmoothRectangle_sub_le_of_identity_quadratic
    (harperRankinTwoHeightPrimeBlockVectorLaw y (Problem520.harperScheduledPrimeBlock y j) a ha t s)
    (candidateRankinMatchedGaussianLaw y
      (Problem520.harperScheduledPrimeBlock y j) a ha t s)
    T (q * (32 * T + 8 * T ^ 2)) l r b d hT.le (by positivity)
    (harperBivariateFejerRectangleIdentity_of_pos _ _ hT) ?_
  · convert hbound using 1 <;> dsimp only [q] <;> ring
  · intro z hz
    have hz1 : |z.1| ≤ T := abs_le.mpr ⟨by linarith [hz.1.1], hz.1.2⟩
    have hz2 : |z.2| ≤ T := abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2⟩
    have hf : 2 * (|z.1| + |z.2|) ≤ Real.sqrt (Problem520.harperBlockEndpoint j : ℝ) := by linarith
    have hbase :
        ‖harperBivariateCharacteristic (harperRankinTwoHeightPrimeBlockVectorLaw y
            (Problem520.harperScheduledPrimeBlock y j) a ha t s) z -
          harperBivariateCharacteristic (candidateRankinMatchedGaussianLaw y
            (Problem520.harperScheduledPrimeBlock y j) a ha t s) z‖ ≤
          q * (16 * (|z.1| + |z.2|) ^ 3 + 2 * (|z.1| + |z.2|) ^ 4) := by
      rw [show z = (z.1, z.2) from rfl,
        candidate_rankinBivariateCharacteristic_matchedGaussianLaw _ _ _ _ _ _ _ _ hA]
      exact norm_charFunDual_harperRankinTwoHeightScheduledVectorLaw_sub_gaussian_le
        y j a ha t s z.1 z.2 hf
    refine hbase.trans ?_
    let L := |z.1| + |z.2|
    have hL : 0 ≤ L := by dsimp [L]; positivity
    have hLT : L ≤ 2 * T := by dsimp [L]; linarith
    have hL3 : L ^ 3 ≤ (2 * T) * L ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hLT (sq_nonneg L)]
    have hL4 : L ^ 4 ≤ (4 * T ^ 2) * L ^ 2 := by
      have hL2 : L ^ 2 ≤ 4 * T ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hL2 (sq_nonneg L)]
    have hpoly := add_le_add (mul_le_mul_of_nonneg_left hL3 (by norm_num : (0 : ℝ) ≤ 16))
      (mul_le_mul_of_nonneg_left hL4 (by norm_num : (0 : ℝ) ≤ 2))
    have h1 := mul_le_mul_of_nonneg_left hpoly hq
    change q * (16 * L ^ 3 + 2 * L ^ 4) ≤
      (q * (32 * T + 8 * T ^ 2)) * L ^ 2
    nlinarith



theorem candidate_rankinScheduledRectangleMass_le_matched_explicit
    (y j : ℕ) (σ : ℝ) (hσ : 0 ≤ σ) (t s T R : ℝ) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hT : 0 < T) (hR : 2 ≤ R)
    (hfrequency : 4 * T ≤ Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))
    (hA : 0 < harperRankinTwoHeightBlockCoordinateCovariance y
      (Problem520.harperScheduledPrimeBlock y j) σ hσ t s t t) :
    (1 - 2 / R) ^ 2 * (harperRankinTwoHeightPrimeBlockVectorLaw y
      (Problem520.harperScheduledPrimeBlock y j) σ hσ t s).real (Ioc a b ×ˢ Ioc c d) ≤
      (candidateRankinMatchedGaussianLaw y
        (Problem520.harperScheduledPrimeBlock y j) σ hσ t s).real
        (Ioc (a - 2 * (R / T)) (b + 2 * (R / T)) ×ˢ
          Ioc (c - 2 * (R / T)) (d + 2 * (R / T))) + 2 / R +
        (2 * Real.pi)⁻¹ ^ 2 * |(b + R / T) - (a - R / T)| *
          |(d + R / T) - (c - R / T)| *
          ((Real.sqrt (Problem520.harperBlockEndpoint j : ℝ))⁻¹ *
            (512 * T ^ 5 + 128 * T ^ 6)) := by
  let P := harperRankinTwoHeightPrimeBlockVectorLaw y
    (Problem520.harperScheduledPrimeBlock y j) σ hσ t s
  let Q := candidateRankinMatchedGaussianLaw y
    (Problem520.harperScheduledPrimeBlock y j) σ hσ t s
  let κ := Problem520.harperFejerMeasureScaled T
  have hδ : 0 ≤ R / T := div_nonneg (by linarith) hT.le
  have hα : 2 / R ≤ 1 := (div_le_one (by linarith)).mpr hR
  have htail := harperFejerMeasureScaled_tail_le_two_div hT hR
  have hlo := one_sub_sq_mul_rectangleMass_le_smoothExpanded κ P hab hcd hδ hα htail
  have hmid := candidate_rankinScheduledSmoothRectangle_sub_matched_le y j σ hσ t s T
    (a - R / T) (b + R / T) (c - R / T) (d + R / T) hT hfrequency hA
  have hup := smoothRectangle_le_expandedRectangleMass_add_tail κ Q
    (a := a - R / T) (b := b + R / T) (c := c - R / T) (d := d + R / T)
    (delta := R / T) (alpha := 2 / R)
    (by linarith) (by linarith) hδ (by positivity) htail
  have heq :
      (Ioc ((a - R / T) - R / T) ((b + R / T) + R / T) ×ˢ
        Ioc ((c - R / T) - R / T) ((d + R / T) + R / T)) =
      (Ioc (a - 2 * (R / T)) (b + 2 * (R / T)) ×ˢ
        Ioc (c - 2 * (R / T)) (d + 2 * (R / T))) := by ring_nf
  rw [heq] at hup
  have hmidOne := le_of_abs_le hmid
  change (1 - 2 / R) ^ 2 * P.real (Ioc a b ×ˢ Ioc c d) ≤ _
  dsimp only [P, Q, κ] at hlo hup ⊢
  linarith

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyTwoHeightDrifted.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144


noncomputable def candidateRankinTwoHeightBallotBlockVector
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t s : ℝ) (eta : Problem520.HarperPrimeCube y) : ℝ × ℝ :=
  (harperRankinCenteredLinearPrimeBlockSum y S a t t eta,
    harperRankinCenteredLinearPrimeBlockSum y S a s s eta)


noncomputable def candidateRankinTwoHeightBallotBlockDrift
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y)) (a t s : ℝ) : ℝ × ℝ :=
  (harperRankinTwoHeightCenteredBlockDrift y S a t s t,
    harperRankinTwoHeightCenteredBlockDrift y S a s t s)

private theorem candidate_rankinCenteredBlock_eq_fluctuation_add_drift
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t s u : ℝ) (eta : Problem520.HarperPrimeCube y) :
    harperRankinCenteredLinearPrimeBlockSum y S a t u eta =
      (∑ p ∈ S, harperRankinTwoHeightPrimeFluctuation p.1 a t s u (eta p)) +
        harperRankinTwoHeightCenteredBlockDrift y S a t s u := by
  unfold harperRankinCenteredLinearPrimeBlockSum harperRankinCenteredLinearPrimeIncrement
    harperRankinLinearPrimeIncrement harperRankinTwoHeightPrimeFluctuation
    harperRankinTwoHeightCenteredBlockDrift harperRankinTwoHeightCenteredPrimeDrift
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  ring


theorem candidate_rankinTwoHeightBallotBlockVector_eq_translate
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y))
    (a t s : ℝ) (eta : Problem520.HarperPrimeCube y) :
    candidateRankinTwoHeightBallotBlockVector y S a t s eta =
      harperPairTranslate (candidateRankinTwoHeightBallotBlockDrift y S a t s)
        (harperRankinTwoHeightPrimeBlockVector y S a t s eta) := by
  apply Prod.ext
  · exact candidate_rankinCenteredBlock_eq_fluctuation_add_drift y S a t s t eta
  · have h := candidate_rankinCenteredBlock_eq_fluctuation_add_drift y S a s t s eta
    change harperRankinCenteredLinearPrimeBlockSum y S a s s eta =
      (∑ p ∈ S, harperRankinTwoHeightPrimeFluctuation p.1 a t s s (eta p)) +
        harperRankinTwoHeightCenteredBlockDrift y S a s t s
    rw [h]
    apply congrArg (fun z : ℝ =>
      z + harperRankinTwoHeightCenteredBlockDrift y S a s t s)
    apply Finset.sum_congr rfl
    intro p hp
    unfold harperRankinTwoHeightPrimeFluctuation
    rw [harperRankinTwoHeightTiltBias_comm p.1 a s t]


noncomputable def candidateRankinTwoHeightBallotBlockLaw
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (σ : ℝ) (hσ : 0 ≤ σ) (t s : Real) : Measure (Real × Real) :=
  Measure.map (candidateRankinTwoHeightBallotBlockVector y S σ t s)
    (harperRankinTwoHeightCubeLaw y σ hσ t s)

instance candidateRankinTwoHeightBallotBlockLaw_isProbabilityMeasure
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (σ : ℝ) (hσ : 0 ≤ σ) (t s : Real) :
    IsProbabilityMeasure (candidateRankinTwoHeightBallotBlockLaw y S σ hσ t s) := by
  unfold candidateRankinTwoHeightBallotBlockLaw
  exact Measure.isProbabilityMeasure_map
    (measurable_of_finite _).aemeasurable


noncomputable def candidateRankinTwoHeightDriftedIndependentGaussianBlockLaw
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (σ : ℝ) (hσ : 0 ≤ σ) (t s : Real) : Measure (Real × Real) :=
  Measure.map
    (harperPairTranslate (candidateRankinTwoHeightBallotBlockDrift y S σ t s))
    (candidateRankinTwoHeightIndependentGaussianBlockLaw y S σ hσ t s)

instance candidateRankinTwoHeightDriftedIndependentGaussianBlockLaw_isProbabilityMeasure
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (σ : ℝ) (hσ : 0 ≤ σ) (t s : Real) :
    IsProbabilityMeasure
      (candidateRankinTwoHeightDriftedIndependentGaussianBlockLaw y S σ hσ t s) := by
  unfold candidateRankinTwoHeightDriftedIndependentGaussianBlockLaw
  exact Measure.isProbabilityMeasure_map
    (measurable_harperPairTranslate _).aemeasurable

theorem candidateRankinTwoHeightBallotBlockLaw_eq_translate
    (y : Nat) (S : Finset (Problem520.HarperPrimeIndex y))
    (σ : ℝ) (hσ : 0 ≤ σ) (t s : Real) :
    candidateRankinTwoHeightBallotBlockLaw y S σ hσ t s =
      Measure.map
        (harperPairTranslate (candidateRankinTwoHeightBallotBlockDrift y S σ t s))
        (harperRankinTwoHeightPrimeBlockVectorLaw y S σ hσ t s) := by
  unfold candidateRankinTwoHeightBallotBlockLaw harperRankinTwoHeightPrimeBlockVectorLaw
  rw [Measure.map_map (measurable_harperPairTranslate _)
    (measurable_of_finite _)]
  apply Measure.map_congr
  exact ae_of_all (harperRankinTwoHeightCubeLaw y σ hσ t s) fun eta ↦
    candidate_rankinTwoHeightBallotBlockVector_eq_translate y S σ t s eta



end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergySubsetCorrelation.lean.
section

open Finset
open scoped BigOperators

namespace Erdos.Problem1144

private theorem radial_scale_difference {q x : ℝ}
    (hq : 0 ≤ q) (hqx : q ≤ x) (hx : x ≤ 1 / 2) :
    0 ≤ 4 * x / (1 + x) ^ 2 - 4 * q / (1 + q) ^ 2 ∧
      4 * x / (1 + x) ^ 2 - 4 * q / (1 + q) ^ 2 ≤ 4 * (x - q) := by
  have hx0 : 0 ≤ x := hq.trans hqx
  have hqhalf : q ≤ 1 / 2 := hqx.trans hx
  have hxq : 0 ≤ x * q := mul_nonneg hx0 hq
  have hxq1 : x * q ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hqhalf)]
  have hden : 0 < (1 + x) ^ 2 * (1 + q) ^ 2 := by positivity
  have hden1 : 1 ≤ (1 + x) ^ 2 * (1 + q) ^ 2 := by
    have hx1 : 1 ≤ (1 + x) ^ 2 := by nlinarith
    have hq1 : 1 ≤ (1 + q) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hq1)]
  have heq : 4 * x / (1 + x) ^ 2 - 4 * q / (1 + q) ^ 2 =
      4 * (x - q) * (1 - x * q) / ((1 + x) ^ 2 * (1 + q) ^ 2) := by
    field_simp
    <;> ring
  rw [heq]
  constructor
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hqx)) (by linarith)) hden.le
  · apply (div_le_iff₀ hden).2
    have hloss : 0 ≤ 4 * (x - q) := mul_nonneg (by norm_num) (sub_nonneg.mpr hqx)
    have hleft := mul_le_mul_of_nonneg_left (show 1 - x * q ≤ 1 by linarith) hloss
    have hright := mul_le_mul_of_nonneg_left hden1 hloss
    nlinarith

private theorem radial_scale_le_eight_ninths {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    4 * x / (1 + x) ^ 2 ≤ 8 / 9 := by
  apply (div_le_iff₀ (by positivity : 0 < (1 + x) ^ 2)).2
  nlinarith [mul_nonneg (show 0 ≤ 1 - 2 * x by linarith)
    (show 0 ≤ 8 - 4 * x by linarith)]

private theorem log_radial_correlation_sub_le {q x c : ℝ}
    (hq : 0 ≤ q) (hqx : q ≤ x) (hx : x ≤ 1 / 2) (hc : -1 ≤ c) :
    Real.log (1 + (4 * q / (1 + q) ^ 2) * c) -
      Real.log (1 + (4 * x / (1 + x) ^ 2) * c) ≤ 36 * (x - q) := by
  let Q := 4 * q / (1 + q) ^ 2
  let X := 4 * x / (1 + x) ^ 2
  have hq0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hx0 : 0 ≤ X := by dsimp [X]; exact div_nonneg (by linarith) (sq_nonneg _)
  have hxsmall : X ≤ 8 / 9 := radial_scale_le_eight_ninths (hq.trans hqx) hx
  have hqsmall : Q ≤ 8 / 9 := radial_scale_le_eight_ninths hq (hqx.trans hx)
  have hXfloor : (1 / 9 : ℝ) ≤ 1 + X * c := by nlinarith [mul_le_mul_of_nonneg_left hc hx0]
  have hQfloor : (1 / 9 : ℝ) ≤ 1 + Q * c := by nlinarith [mul_le_mul_of_nonneg_left hc hq0]
  have hXp : 0 < 1 + X * c := by linarith
  have hQp : 0 < 1 + Q * c := by linarith
  have hdiff : 0 ≤ X - Q ∧ X - Q ≤ 4 * (x - q) := radial_scale_difference hq hqx hx
  have hprod := mul_le_mul_of_nonneg_left hc hdiff.1
  have hdelta : (1 + Q * c) - (1 + X * c) ≤ 4 * (x - q) := by nlinarith
  have hratio : (1 + Q * c) / (1 + X * c) - 1 ≤ 36 * (x - q) := by
    have hfloor := mul_le_mul_of_nonneg_left hXfloor (show 0 ≤ 36 * (x - q) from mul_nonneg (by norm_num) (sub_nonneg.mpr hqx))
    have hle : 1 + Q * c ≤ (36 * (x - q) + 1) * (1 + X * c) := by nlinarith
    have h := (div_le_iff₀ hXp).mpr hle
    linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hQp hXp)
  rw [Real.log_div hQp.ne' hXp.ne'] at hlog
  exact hlog.trans hratio




theorem candidate_log_rankinPrimeCorrelation_sub_critical_le
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    Real.log (harperRankinTwoHeightPrimeCorrelation p a t s) -
      Real.log (harperTwoHeightPrimeCorrelation p t s) ≤
        36 * ((p : ℝ)⁻¹ - harperRankinEulerRadius p a ^ 2) := by
  have hrad : harperRankinEulerRadius p a ^ 2 ≤ (p : ℝ)⁻¹ := by
    rw [harperRankinEulerRadius_sq_eq_inv_mul_rpow_neg hp.pos]
    exact mul_le_of_le_one_right (by positivity)
      (rpow_neg_le_one_of_one_le (by exact_mod_cast hp.one_le) ha)
  have hx : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le)
  have hc : -1 ≤ Real.cos (t * Real.log (p : ℝ)) * Real.cos (s * Real.log (p : ℝ)) := by
    have h := mul_le_mul (Real.abs_cos_le_one (t * Real.log (p : ℝ)))
      (Real.abs_cos_le_one (s * Real.log (p : ℝ))) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h
    exact (abs_le.mp (by simpa using h)).1
  have h := log_radial_correlation_sub_le (sq_nonneg _) hrad hx hc
  rw [harperRankinTwoHeightPrimeCorrelation_eq, harperTwoHeightPrimeCorrelation_eq hp]
  unfold harperRankinEulerNormalizer
  convert h using 1 <;> congr 1 <;> congr 1 <;> ring



theorem candidate_log_rankinSubsetCorrelation_sub_critical_le
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y)) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    Real.log (candidateRankinSubsetCorrelation y S a t s) -
      Real.log (harperSubsetCorrelation y S t s) ≤
        72 * Real.log (Problem520.primeEnergyNormalizer y / harperRankinPrimeEnergyNormalizer y a) := by
  have hrad (p : Problem520.HarperPrimeIndex y) :
      0 ≤ (p.1 : ℝ)⁻¹ - harperRankinEulerRadius p.1 a ^ 2 := by
    have hp := Nat.prime_of_mem_primesBelow p.property
    rw [harperRankinEulerRadius_sq_eq_inv_mul_rpow_neg hp.pos]
    have h := rpow_neg_le_one_of_one_le (show (1 : ℝ) ≤ p.1 by exact_mod_cast hp.one_le) ha
    exact sub_nonneg.mpr (mul_le_of_le_one_right (by positivity) h)
  have hmass := candidate_rankinRadius_loss_le_log_normalizer_ratio y ha
  have hsub : (∑ p ∈ S, ((p.1 : ℝ)⁻¹ - harperRankinEulerRadius p.1 a ^ 2)) ≤
      ∑ p : Problem520.HarperPrimeIndex y, ((p.1 : ℝ)⁻¹ - harperRankinEulerRadius p.1 a ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg S.subset_univ (fun p hp hnp => hrad p)
  unfold candidateRankinSubsetCorrelation harperSubsetCorrelation
  rw [Real.log_prod (fun p hp => (harperRankinTwoHeightPrimeCorrelation_pos
      (Nat.prime_of_mem_primesBelow p.property) ha t s).ne'),
    Real.log_prod (fun p hp => (harperTwoHeightPrimeCorrelation_pos
      (Nat.prime_of_mem_primesBelow p.property) t s).ne'), ← Finset.sum_sub_distrib]
  have h := Finset.sum_le_sum (s := S) (fun p hp =>
    candidate_log_rankinPrimeCorrelation_sub_critical_le (Nat.prime_of_mem_primesBelow p.property) ha t s)
  rw [← Finset.mul_sum] at h
  linarith



set_option maxRecDepth 4096 in
theorem candidate_rankinSubsetCorrelation_le_critical_mul_ratio
    (y : ℕ) (S : Finset (Problem520.HarperPrimeIndex y)) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    candidateRankinSubsetCorrelation y S a t s ≤
      (Problem520.primeEnergyNormalizer y / harperRankinPrimeEnergyNormalizer y a) ^ 72 *
        harperSubsetCorrelation y S t s := by
  have h := candidate_log_rankinSubsetCorrelation_sub_critical_le y S ha t s
  have hlog : Real.log (candidateRankinSubsetCorrelation y S a t s) ≤
      72 * Real.log (Problem520.primeEnergyNormalizer y / harperRankinPrimeEnergyNormalizer y a) +
      Real.log (harperSubsetCorrelation y S t s) := by linarith
  have he := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (candidate_rankinSubsetCorrelation_pos y S ha t s), Real.exp_add,
    Real.exp_log (harperSubsetCorrelation_pos y S t s)] at he
  have hpow : Real.exp (72 * Real.log
      (Problem520.primeEnergyNormalizer y / harperRankinPrimeEnergyNormalizer y a)) =
      (Problem520.primeEnergyNormalizer y / harperRankinPrimeEnergyNormalizer y a) ^ 72 := by
    rw [show (72 : ℝ) * Real.log
      (Problem520.primeEnergyNormalizer y / harperRankinPrimeEnergyNormalizer y a) =
      Real.log ((Problem520.primeEnergyNormalizer y / harperRankinPrimeEnergyNormalizer y a) ^ 72) by
        rw [Real.log_pow]; norm_num]
    exact Real.exp_log (pow_pos (div_pos (Problem520.primeEnergyNormalizer_pos y)
      (harperRankinPrimeEnergyNormalizer_pos y a)) _)
  rw [hpow] at he
  exact he


theorem candidate_rankinSubsetCorrelation_le_critical_polynomial
    {V : ℝ} (hV : 0 ≤ V) {y : ℕ} (hy : 4 ≤ y)
    (hsize : (1 + 4 * V) * Real.log 4 ≤ Real.log y)
    (S : Finset (Problem520.HarperPrimeIndex y)) (t s : ℝ) :
    candidateRankinSubsetCorrelation y S (4 * V / Real.log y) t s ≤
      (candidateRankinNormalizerRatioConstant * (1 + 4 * V)) ^ 72 *
        harperSubsetCorrelation y S t s := by
  have hlog : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have ha : 0 ≤ 4 * V / Real.log (y : ℝ) := by positivity
  exact (candidate_rankinSubsetCorrelation_le_critical_mul_ratio y S ha t s).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (Problem520.primeEnergyNormalizer_pos y).le
        (harperRankinPrimeEnergyNormalizer_pos y _).le)
        (candidate_rankinNormalizer_ratio_le_polynomial hV hy hsize) 72)
      (harperSubsetCorrelation_pos y S t s).le)

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceReflection.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section


theorem candidate_eulerDensity_neg (Y : ℕ) (ω : Omega) (t : ℝ) :
    Problem520.harperEulerDensity Y ω (-t) = Problem520.harperEulerDensity Y ω t := by
  rw [← candidate_critical_rankinDensity_eq, candidate_shifted_euler_density_neg,
    candidate_critical_rankinDensity_eq]


theorem candidate_eulerBandSquaredWeight_neg (Y : ℕ) (ω : Omega) (t : ℝ) :
    candidateEulerBandSquaredWeight Y ω (-t) = candidateEulerBandSquaredWeight Y ω t := by
  simp only [candidateEulerBandSquaredWeight, candidate_eulerDensity_neg, neg_sq]


theorem candidate_covarianceDStar_neg (start N : ℕ) (t W : ℝ) :
    candidateCovarianceDStarEvent start N (-t) W = candidateCovarianceDStarEvent start N t W := by
  simp only [candidateCovarianceDStarEvent, candidate_eulerDensity_neg]


theorem candidate_covarianceStrongScreen_neg (start : ℕ) (t W : ℝ) (s : Finset ℕ) :
    candidateCovarianceStrongScreenEvent start (-t) W s =
      candidateCovarianceStrongScreenEvent start t W s := by
  simp only [candidateCovarianceStrongScreenEvent, candidate_eulerDensity_neg]



def candidateCovarianceScreenedHeightSet (start N : ℕ) (W H : ℝ)
    (s : Finset ℕ) (ω : Omega) : Set ℝ :=
  {t | |t| ≤ H ∧ ω ∈ candidateCovarianceDStarEvent start N t W ∧
    ω ∈ candidateCovarianceStrongScreenEvent start t W s}


theorem candidate_measurableSet_screenedHeightSet (start N : ℕ) (W H : ℝ)
    (s : Finset ℕ) (ω : Omega) :
    MeasurableSet (candidateCovarianceScreenedHeightSet start N W H s ω) := by
  have hd := (candidate_measurableSet_covarianceDStar_joint start N W).preimage
    (measurable_id.prodMk measurable_const : Measurable (fun t : ℝ => (t, ω)))
  have hs := (candidate_measurableSet_covarianceStrongScreen_joint start W s).preimage
    (measurable_id.prodMk measurable_const : Measurable (fun t : ℝ => (t, ω)))
  exact (measurableSet_le measurable_id.abs measurable_const).inter (hd.inter hs)


theorem candidate_mem_screenedHeightSet_neg (start N : ℕ) (W H : ℝ)
    (s : Finset ℕ) (ω : Omega) (t : ℝ) :
    -t ∈ candidateCovarianceScreenedHeightSet start N W H s ω ↔
      t ∈ candidateCovarianceScreenedHeightSet start N W H s ω := by
  simp only [candidateCovarianceScreenedHeightSet, mem_setOf_eq, abs_neg,
    candidate_covarianceDStar_neg, candidate_covarianceStrongScreen_neg]


def candidateCovarianceReflect (n : ℕ) (b : Fin n → Bool) : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun x i := if b i then -x i else x i
  invFun x i := if b i then -x i else x i
  left_inv x := by funext i; cases hb : b i <;> simp [hb]
  right_inv x := by funext i; cases hb : b i <;> simp [hb]
  measurable_toFun := Measurable.of_eval fun i => by cases hb : b i <;> simp [hb] <;> fun_prop
  measurable_invFun := Measurable.of_eval fun i => by cases hb : b i <;> simp [hb] <;> fun_prop


theorem candidate_measurePreserving_covarianceReflect (n : ℕ) (b : Fin n → Bool) :
    MeasurePreserving (candidateCovarianceReflect n b) volume volume := by
  change MeasurePreserving (fun x : Fin n → ℝ => fun i => if b i then -x i else x i)
    (Measure.pi fun _ => volume) (Measure.pi fun _ => volume)
  refine measurePreserving_pi (fun _ : Fin n => volume) (fun _ : Fin n => volume)
    (f := fun i t => if b i then -t else t) ?_
  intro i
  cases hb : b i
  · simp only [hb, Bool.false_eq_true, ite_false]
    exact MeasurePreserving.id (volume : Measure ℝ)
  · simpa [hb] using Measure.measurePreserving_neg (volume : Measure ℝ)


def candidateCovarianceReflectedSigns {n : ℕ} (ε : Fin n → ℤ) (b : Fin n → Bool) : Fin n → ℤ :=
  fun i => if b i then -ε i else ε i


theorem candidate_covarianceReflectedSigns_unit {n : ℕ} (ε : Fin n → ℤ) (b : Fin n → Bool)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (i : Fin n) :
    candidateCovarianceReflectedSigns ε b i = 1 ∨ candidateCovarianceReflectedSigns ε b i = -1 := by
  rcases hε i with h | h <;> cases hb : b i <;> simp [candidateCovarianceReflectedSigns, hb, h]


theorem candidate_covariance_signed_sum_reflect {n : ℕ} (ε : Fin n → ℤ)
    (b : Fin n → Bool) (x : Fin n → ℝ) :
    (∑ i, (ε i : ℝ) * candidateCovarianceReflect n b x i) =
      ∑ i, (candidateCovarianceReflectedSigns ε b i : ℝ) * x i := by
  apply Finset.sum_congr rfl
  intro i hi
  cases hb : b i <;> simp [candidateCovarianceReflect, candidateCovarianceReflectedSigns, hb]


def candidateCovarianceHeightCell {n : ℕ} (start N : ℕ) (W H : ℝ)
    (s : Finset ℕ) (ω : Omega) (ε : Fin n → ℤ) (z δ : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, x i ∈ candidateCovarianceScreenedHeightSet start N W H s ω) ∧
    |(∑ i, (ε i : ℝ) * x i) - z| ≤ δ}


theorem candidate_measurableSet_covarianceHeightCell {n : ℕ} (start N : ℕ) (W H : ℝ)
    (s : Finset ℕ) (ω : Omega) (ε : Fin n → ℤ) (z δ : ℝ) :
    MeasurableSet (candidateCovarianceHeightCell start N W H s ω ε z δ) := by
  change MeasurableSet ({x : Fin n → ℝ | ∀ i, x i ∈ candidateCovarianceScreenedHeightSet start N W H s ω} ∩
    {x : Fin n → ℝ | |(∑ i, (ε i : ℝ) * x i) - z| ≤ δ})
  apply MeasurableSet.inter
  · rw [setOf_forall]
    exact MeasurableSet.iInter fun i : Fin n =>
      (candidate_measurableSet_screenedHeightSet start N W H s ω).preimage (measurable_pi_apply i)
  · exact measurableSet_le (by fun_prop) measurable_const


theorem candidate_covarianceHeightCell_preimage_reflect {n : ℕ} (start N : ℕ) (W H : ℝ)
    (s : Finset ℕ) (ω : Omega) (ε : Fin n → ℤ) (z δ : ℝ) (b : Fin n → Bool) :
    candidateCovarianceReflect n b ⁻¹' candidateCovarianceHeightCell start N W H s ω ε z δ =
      candidateCovarianceHeightCell start N W H s ω (candidateCovarianceReflectedSigns ε b) z δ := by
  ext x
  change ((∀ i, candidateCovarianceReflect n b x i ∈ _) ∧ _) ↔ _
  rw [candidate_covariance_signed_sum_reflect]
  change ((∀ i, candidateCovarianceReflect n b x i ∈ _) ∧ _) ↔ ((∀ i, x i ∈ _) ∧ _)
  apply and_congr_left'
  apply forall_congr'
  intro i
  cases hb : b i
  · simp [candidateCovarianceReflect, hb]
  · simpa [candidateCovarianceReflect, hb] using candidate_mem_screenedHeightSet_neg start N W H s ω (x i)


theorem candidate_covariance_euler_product_reflect (Y : ℕ) (ω : Omega) {n : ℕ}
    (b : Fin n → Bool) (x : Fin n → ℝ) :
    (∏ i, candidateEulerBandSquaredWeight Y ω (candidateCovarianceReflect n b x i)) =
      ∏ i, candidateEulerBandSquaredWeight Y ω (x i) := by
  apply Finset.prod_congr rfl
  intro i hi
  cases hb : b i
  · simp [candidateCovarianceReflect, hb]
  · simpa [candidateCovarianceReflect, hb] using candidate_eulerBandSquaredWeight_neg Y ω (x i)




theorem candidate_integral_screened_euler_reflect (Y : ℕ) (ω : Omega) {n : ℕ}
    (start N : ℕ) (W H : ℝ) (s : Finset ℕ) (ε : Fin n → ℤ) (z δ : ℝ)
    (b : Fin n → Bool) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    (∫ x in candidateCovarianceHeightCell start N W H s ω ε z δ ∩
        candidateCovarianceReflect n b ⁻¹' E,
      ∏ i, candidateEulerBandSquaredWeight Y ω (x i)) =
    ∫ x in candidateCovarianceHeightCell start N W H s ω (candidateCovarianceReflectedSigns ε b) z δ ∩ E,
      ∏ i, candidateEulerBandSquaredWeight Y ω (x i) := by
  let A := candidateCovarianceHeightCell start N W H s ω ε z δ ∩ candidateCovarianceReflect n b ⁻¹' E
  have hA : MeasurableSet A :=
    (candidate_measurableSet_covarianceHeightCell start N W H s ω ε z δ).inter
      (hE.preimage (candidateCovarianceReflect n b).measurable)
  have hp : candidateCovarianceReflect n b ⁻¹' A =
      candidateCovarianceHeightCell start N W H s ω (candidateCovarianceReflectedSigns ε b) z δ ∩ E := by
    dsimp only [A]
    rw [Set.preimage_inter, candidate_covarianceHeightCell_preimage_reflect]
    congr 1
    ext x
    change candidateCovarianceReflect n b (candidateCovarianceReflect n b x) ∈ E ↔ x ∈ E
    have hx : candidateCovarianceReflect n b (candidateCovarianceReflect n b x) = x :=
      (candidateCovarianceReflect n b).left_inv x
    rw [hx]
  have h := (candidate_measurePreserving_covarianceReflect n b).restrict_preimage hA
  have hi := h.integral_comp' (fun x : Fin n → ℝ => ∏ i, candidateEulerBandSquaredWeight Y ω (x i))
  rw [hp] at hi
  simpa only [candidate_covariance_euler_product_reflect] using hi.symm

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceFarScheduledRate.lean.
section

open Filter MeasureTheory
open scoped Topology

namespace Erdos.Problem1144
noncomputable section



def candidateCovarianceScheduledFarBudget (C : ℝ) (J : ℕ) (β T : ℝ) : ℝ :=
  let A := Real.log (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStart J T) : ℝ)
  let L := Real.log (candidateEulerTopCutoff T : ℝ)
  let M := (candidateCovarianceScheduleHeight T : ℝ)
  let h := candidateCovarianceScheduleLowerHeight T
  let d := candidateCovarianceScheduleWidth T
  C * Real.sqrt L * Real.sqrt (max A (1 / h)) * Real.sqrt (A + 2 / d) *
    (2 * (Real.log ((β * T) / T) + 2) * Real.log (1 + T * (2 * M)) / T) *
    (Real.sqrt (2 * M) * Real.sqrt (A * (2 * M) + 3 * Real.log (1 + L * (2 * M))))

private theorem farBudget_nonneg {C β T : ℝ} (hC : 0 ≤ C) (hβ : 1 ≤ β)
    (hT : 0 < T) (J : ℕ) : 0 ≤ candidateCovarianceScheduledFarBudget C J β T := by
  have hratio : β * T / T = β := mul_div_cancel_right₀ β hT.ne'
  have hlog := Real.log_nonneg hβ
  have hM : (0 : ℝ) ≤ candidateCovarianceScheduleHeight T := Nat.cast_nonneg _
  have hlogM : 0 ≤ Real.log (1 + T * (2 * (candidateCovarianceScheduleHeight T : ℝ))) :=
    Real.log_nonneg (by nlinarith)
  unfold candidateCovarianceScheduledFarBudget
  dsimp only
  rw [hratio]
  positivity

private theorem sqrt_time_ratio {T : ℝ} (hT : 0 < T) :
    Real.sqrt T * Real.sqrt (T ^ ((3 : ℝ) / 4)) / T = 1 / T ^ ((1 : ℝ) / 8) := by
  have he : Real.sqrt T * Real.sqrt (T ^ ((3 : ℝ) / 4)) = T ^ ((7 : ℝ) / 8) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hT.le, ← Real.rpow_add hT]
    norm_num
  rw [he]
  calc
    T ^ ((7 : ℝ) / 8) / T = T ^ ((7 : ℝ) / 8) / T ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = T ^ (-(1 : ℝ) / 8) := by rw [← Real.rpow_sub hT]; congr 1; ring
    _ = _ := by
      rw [show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring, Real.rpow_neg hT.le]
      simp only [one_div]




theorem candidate_exists_scheduledFarBudget_le_log_pow (C : ℝ) (hC : 0 ≤ C)
    (J : ℕ) (β : ℝ) (hβ : 1 ≤ β) :
    ∃ K > 0, ∀ᶠ T : ℝ in atTop,
      candidateCovarianceScheduledFarBudget C J β T ≤
        K * Real.log T ^ 5 / T ^ ((1 : ℝ) / 8) := by
  let P : ℝ := (2 : ℝ) ^ J
  let H : ℝ := max P 2
  let Q : ℝ := P + 2
  let V : ℝ := 4 * P + 9
  let K : ℝ := 12 * C * Real.sqrt H * Real.sqrt Q *
    (Real.log β + 2) * Real.sqrt V
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hH : 0 ≤ H := hP.trans (le_max_left _ _)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hβlog : 0 ≤ Real.log β + 2 := by linarith [Real.log_nonneg hβ]
  refine ⟨K + 1, by dsimp [K]; positivity, ?_⟩
  filter_upwards [candidate_eventually_covarianceSchedule_scalar_bounds J] with T h
  dsimp only at h
  let q := Real.log T
  let A := Real.log (Problem520.harperBlockEndpoint (candidateCovarianceScheduleStart J T) : ℝ)
  let L := Real.log (candidateEulerTopCutoff T : ℝ)
  let M := (candidateCovarianceScheduleHeight T : ℝ)
  obtain ⟨hq, hT, hAn, hLn, hMn, hA, hL, hM, hh, hpow, htime, hlogT, hlogL, hU⟩ := h
  change 1 ≤ q at hq
  change A ≤ P * q ^ 2 at hA
  change M ≤ 2 * q ^ 2 at hM
  have hq0 : 0 ≤ q := by linarith
  have hrL : Real.sqrt L ≤ Real.sqrt T := Real.sqrt_le_sqrt hL
  have hrH : Real.sqrt (max A (1 / candidateCovarianceScheduleLowerHeight T)) ≤
      Real.sqrt H * q := by
    have hm : max A (1 / candidateCovarianceScheduleLowerHeight T) ≤ H * q ^ 2 := by
      apply max_le
      · exact hA.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg q))
      · exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg q))
    simpa only [Real.sqrt_mul hH, Real.sqrt_sq hq0] using Real.sqrt_le_sqrt hm
  have hd : 2 / candidateCovarianceScheduleWidth T = 2 * T ^ ((3 : ℝ) / 4) := by
    unfold candidateCovarianceScheduleWidth
    rw [show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by ring, Real.rpow_neg hT.le, div_inv_eq_mul]
  have hrQ : Real.sqrt (A + 2 / candidateCovarianceScheduleWidth T) ≤
      Real.sqrt Q * Real.sqrt (T ^ ((3 : ℝ) / 4)) := by
    have ha : A ≤ P * T ^ ((3 : ℝ) / 4) :=
      hA.trans (mul_le_mul_of_nonneg_left hpow hP)
    have hb : A + 2 / candidateCovarianceScheduleWidth T ≤ Q * T ^ ((3 : ℝ) / 4) := by
      rw [hd]
      dsimp only [Q]
      nlinarith
    simpa only [Real.sqrt_mul hQ] using Real.sqrt_le_sqrt hb
  have hrM : Real.sqrt (2 * M) ≤ 2 * q := by
    have hb : 2 * M ≤ (2 * q) ^ 2 := by nlinarith
    simpa only [Real.sqrt_sq (show 0 ≤ 2 * q by positivity)] using Real.sqrt_le_sqrt hb
  have hrU : Real.sqrt (A * (2 * M) + 3 * Real.log (1 + L * (2 * M))) ≤
      Real.sqrt V * q ^ 2 := by
    have he : q ^ 4 = (q ^ 2) ^ 2 := by ring
    change A * (2 * M) + 3 * Real.log (1 + L * (2 * M)) ≤ V * q ^ 4 at hU
    rw [he] at hU
    simpa only [Real.sqrt_mul hV, Real.sqrt_sq (sq_nonneg q)] using Real.sqrt_le_sqrt hU
  have hkernel :
      2 * (Real.log ((β * T) / T) + 2) * Real.log (1 + T * (2 * M)) / T ≤
        6 * (Real.log β + 2) * q / T := by
    rw [mul_div_cancel_right₀ β hT.ne']
    have hh := mul_le_mul_of_nonneg_left hlogT (show 0 ≤ 2 * (Real.log β + 2) by positivity)
    apply (div_le_div_iff_of_pos_right hT).mpr
    convert hh using 1 <;> dsimp only [M, q] <;> ring
  have hkn : 0 ≤ 6 * (Real.log β + 2) * q / T := by positivity
  have hkernel0 : 0 ≤ 2 * (Real.log ((β * T) / T) + 2) *
      Real.log (1 + T * (2 * M)) / T := by
    rw [mul_div_cancel_right₀ β hT.ne']
    have hm0 : 0 ≤ Real.log (1 + T * (2 * M)) := Real.log_nonneg (by nlinarith)
    positivity
  have hb : candidateCovarianceScheduledFarBudget C J β T ≤
      C * Real.sqrt T * (Real.sqrt H * q) *
        (Real.sqrt Q * Real.sqrt (T ^ ((3 : ℝ) / 4))) *
        (6 * (Real.log β + 2) * q / T) * ((2 * q) * (Real.sqrt V * q ^ 2)) := by
    unfold candidateCovarianceScheduledFarBudget
    dsimp only
    gcongr
  calc
    _ ≤ _ := hb
    _ = K * q ^ 5 * (Real.sqrt T * Real.sqrt (T ^ ((3 : ℝ) / 4)) / T) := by
      dsimp only [K]
      ring
    _ = K * q ^ 5 / T ^ ((1 : ℝ) / 8) := by rw [sqrt_time_ratio hT]; ring
    _ ≤ (K + 1) * Real.log T ^ 5 / T ^ ((1 : ℝ) / 8) := by
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hT.le _)
      dsimp only [q]
      nlinarith [pow_nonneg hq0 5]



theorem candidate_scheduledFarBudget_threshold_tendsto_zero
    (C : ℝ) (hC : 0 ≤ C) (J : ℕ) (β : ℝ) (hβ : 1 ≤ β) :
    Tendsto (fun T : ℝ => candidateCovarianceScheduledFarBudget C J β T *
      Real.log T ^ ((3 : ℝ) / 5)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hbound⟩ := candidate_exists_scheduledFarBudget_le_log_pow C hC J β hβ
  have hlim := ((isLittleO_log_rpow_rpow_atTop ((28 : ℝ) / 5)
    (s := (1 : ℝ) / 8) (by norm_num)).tendsto_div_nhds_zero).const_mul K
  simp only [mul_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact mul_nonneg (farBudget_nonneg hC hβ (by linarith) J)
      (Real.rpow_nonneg (Real.log_pos hT).le _)
  · filter_upwards [hbound, eventually_gt_atTop (1 : ℝ)] with T hb hT
    have hq : 0 < Real.log T := Real.log_pos hT
    have hh := mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hq.le ((3 : ℝ) / 5))
    apply hh.trans_eq
    rw [div_mul_eq_mul_div, mul_assoc, ← Real.rpow_natCast (Real.log T) 5, ← Real.rpow_add hq]
    norm_num
    ring




theorem candidate_exists_scheduledFarMass_threshold_tendsto_zero :
    ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ β : ℝ, 1 ≤ β →
      Tendsto (fun T : ℝ =>
        (∫ ω, candidateEulerBandFarMass (candidateEulerTopCutoff T) T (β * T)
          (candidateCovarianceScheduleLowerHeight T) (candidateCovarianceScheduleHeight T)
          (candidateCovarianceScheduleWidth T) ω ∂mu) * Real.log T ^ ((3 : ℝ) / 5))
        atTop (𝓝 0) := by
  obtain ⟨C, hC, J₀, hm⟩ := candidate_exists_farMass_expectation_bound
  refine ⟨J₀, ?_⟩
  intro J hJ β hβ
  apply squeeze_zero' _ _ (candidate_scheduledFarBudget_threshold_tendsto_zero C hC.le J β hβ)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    apply mul_nonneg
    · exact integral_nonneg fun ω => candidate_farMass_nonneg _ _ _ _ _ _ ω
    · exact Real.rpow_nonneg (Real.log_pos hT).le _
  · filter_upwards [candidate_eventually_covarianceSchedule_geometry J] with T h
    obtain ⟨hT, hq, hstart, hlength, hstrong, hstop, hgap, hk, hh, hd, hM, hwin⟩ := h
    have hJstart : J₀ ≤ candidateCovarianceScheduleStart J T := by
      unfold candidateCovarianceScheduleStart
      omega
    have hss : candidateCovarianceScheduleStart J T ≤ candidateEulerTopIndex T :=
      hstrong.le.trans hstop
    have hb := hm (candidateCovarianceScheduleStart J T) (candidateEulerTopIndex T)
      hJstart hss (candidateCovarianceScheduleLowerHeight T) (candidateCovarianceScheduleHeight T)
      (candidateCovarianceScheduleWidth T) T (β * T) hh (Nat.cast_nonneg _) hd (by linarith)
      (by nlinarith) hwin
    exact mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg (by linarith) _)

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateStationaryWhiteAveraging.lean.
section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace Erdos.Problem1144




theorem candidate_exists_integral_squarefree_complete_white_comparison :
    ∃ C : ℝ, 0 < C ∧ ∀ κ β : ℝ, 0 < κ → 0 < β →
      ∀ᶠ T : ℝ in atTop, ∀ s : Finset ℕ, ∀ η : s → Bool,
      ∀ (m : ℕ), 0 < m → ∀ (u v : Fin m → ℝ) (b t₀ : ℝ),
      (∀ i, u i = v i + b) →
      (∀ i, v i ≤ β * (T / candidateScheduleW κ T)) →
      (∀ i, u i ≤ β * T) → (∀ i, t₀ ≤ u i) →
      (∀ i, u i ≤ t₀ + candidateScheduleD κ T) →
      ∀ J : Omega → Finset (Fin m), (∀ i, MeasurableSet {ω | i ∈ J ω}) → ∀ K : ℝ,
      (∫ ω, candidateComparisonWhiteCrossing true v (T / candidateScheduleW κ T)
        J (candidateStationaryWhiteTransferThreshold C κ β T K) ω ∂candidateCylinderLaw s η) / 8 ≤
      (∫ ω, candidateComparisonWhiteCrossing false u T J K ω ∂candidateCylinderLaw s η) +
        (∫ ω, candidateGaussianMaximumTail (candidateSquarefreeHighCovariance ω
          (candidateScheduleW κ T / T) (Real.log T ^ 2) v) 1 ∂candidateCylinderLaw s η) / 4 +
        (∫ ω, candidateGaussianMaximumTail (candidateStationaryExtensionCovariance ω u T
          (candidateScheduleW κ T)) 1 ∂candidateCylinderLaw s η) / 2 := by
  obtain ⟨C, hC, hpoint⟩ := candidate_exists_ae_squarefree_complete_white_comparison
  refine ⟨C, hC, ?_⟩
  intro κ β hκ hβ
  filter_upwards [hpoint κ β hκ hβ, eventually_gt_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually_gt_atTop 1] with T hp hT hq
  intro s η m hm u v b t₀ huv hvβ huβ hu₀ huD J hJ K
  have hW : 0 < candidateScheduleW κ T := mul_pos hκ (Real.log_pos hq)
  have hσ : 0 < candidateScheduleW κ T / T := div_pos hW hT
  have hV : 0 < T / candidateScheduleW κ T := div_pos hT hW
  have hH : 0 < Real.log T ^ 2 := sq_pos_of_pos (by linarith)
  let Q := candidateCylinderLaw s η
  have hsf := candidate_integrable_comparisonWhiteCrossing Q true v hV J hJ
    (candidateStationaryWhiteTransferThreshold C κ β T K)
  have hco := candidate_integrable_comparisonWhiteCrossing Q false u hT J hJ K
  have hhi := (candidate_integral_squarefreeHighCovariance_tail_le s η hm v hσ hH
    (by norm_num : (0 : ℝ) < 1)).1
  have hext := candidate_integrable_stationaryExtension_tail s η u hT hW (1 : ℝ)
  have hh := integral_mono_ae (hsf.div_const 8)
    ((hco.add (hhi.div_const 4)).add (hext.div_const 2)) (by
      filter_upwards [hp s η] with ω hω
      exact hω m u v b t₀ huv hvβ huβ hu₀ huD (J ω) K)
  simp only [Pi.add_apply] at hh
  have hadd := integral_add (hco.add (hhi.div_const 4)) (hext.div_const 2)
  have hadd' := integral_add hco (hhi.div_const 4)
  simp only [Pi.add_apply] at hadd hadd'
  rw [integral_div, hadd, hadd', integral_div, integral_div] at hh
  exact hh

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateStationaryGaussianTailRates.lean.
section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace Erdos.Problem1144

private theorem log_schedule_card_le {κ T : ℝ} (hT : 2 ≤ T)
    (hm : 0 < candidateScheduleM κ T) (hcard : (candidateScheduleM κ T : ℝ) ≤ T) :
    Real.log (2 * (candidateScheduleM κ T : ℝ)) ≤ 2 * Real.log T := by
  have hTpos : 0 < T := by linarith
  have hmpos : (0 : ℝ) < candidateScheduleM κ T := Nat.cast_pos.mpr hm
  have h := Real.log_le_log (by positivity : 0 < 2 * (candidateScheduleM κ T : ℝ))
    (mul_le_mul_of_nonneg_left hcard (by norm_num : (0 : ℝ) ≤ 2))
  rw [Real.log_mul (by norm_num) hTpos.ne'] at h
  have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT
  linarith




theorem candidate_eventually_squarefreeHighCovariance_tail_lt
    (s : Finset ℕ) (η : s → Bool) {κ r δ : ℝ}
    (hκ : 0 < κ) (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ u : Fin (candidateScheduleM κ T) → ℝ,
      Integrable (fun ω => candidateGaussianMaximumTail
        (candidateSquarefreeHighCovariance ω (candidateScheduleW κ T / T)
          (Real.log T ^ 2) u) r) (candidateCylinderLaw s η) ∧
      (∫ ω, candidateGaussianMaximumTail
        (candidateSquarefreeHighCovariance ω (candidateScheduleW κ T / T)
          (Real.log T ^ 2) u) r ∂candidateCylinderLaw s η) < δ := by
  have hprob : 0 < mu.real (candidateCylinder s η) :=
    ENNReal.toReal_pos (mu_candidateCylinder_ne_zero s η) (measure_ne_top _ _)
  have hm : Tendsto (fun T : ℝ => (candidateScheduleM κ T : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (candidateScheduleM_tendsto hκ)
  have hz := (Real.tendsto_log_atTop.const_div_atTop
    (12 / (Real.pi * mu.real (candidateCylinder s η) * r ^ 2))).add
      ((hm.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).const_div_atTop 1)
  simp only [zero_add] at hz
  filter_upwards [hz.eventually (gt_mem_nhds hδ), eventually_ge_atTop (2 : ℝ),
    (candidateScheduleW_tendsto hκ).eventually_gt_atTop 0,
    (candidateScheduleM_tendsto hκ).eventually_gt_atTop 0,
    candidateScheduleM_eventually_le_time hκ,
    (candidateSchedule_half_damping_tendsto_zero hκ).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with T hsmall hT hW hmpos hcard hσhalf
  intro u
  have hTpos : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hσ : 0 < candidateScheduleW κ T / T := by positivity
  have hσone : candidateScheduleW κ T / T ≤ 1 := by
    have he : candidateScheduleW κ T / T =
        2 * (candidateScheduleW κ T / (2 * T)) := by ring
    rw [he]
    linarith
  have h := candidate_integral_squarefreeHighCovariance_tail_le s η hmpos u
    hσ (sq_pos_of_pos hlog) hr
  refine ⟨h.1, lt_of_le_of_lt (h.2.trans ?_) hsmall⟩
  apply add_le_add _ le_rfl
  calc
    _ ≤ (8 * Real.log T) * ((3 / 2) /
        (Real.pi * Real.log T ^ 2 * mu.real (candidateCylinder s η))) / r ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg r)
      apply mul_le_mul
      · nlinarith [log_schedule_card_le hT hmpos hcard]
      · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      · positivity
      · positivity
    _ = (12 / (Real.pi * mu.real (candidateCylinder s η) * r ^ 2)) / Real.log T := by
      field_simp
      ring




theorem candidate_eventually_stationaryExtension_tail_lt
    (s : Finset ℕ) (η : s → Bool) {c κ r δ : ℝ}
    (hc : 0 ≤ c) (hκ : 0 < κ) (hgap : 2 < c * κ) (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ u : Fin (candidateScheduleM κ T) → ℝ,
      (∀ i, (1 + c) * T ≤ u i) →
      Integrable (fun ω => candidateGaussianMaximumTail
        (candidateStationaryExtensionCovariance ω u T (candidateScheduleW κ T)) r)
        (candidateCylinderLaw s η) ∧
      (∫ ω, candidateGaussianMaximumTail
        (candidateStationaryExtensionCovariance ω u T (candidateScheduleW κ T)) r
          ∂candidateCylinderLaw s η) < δ := by
  obtain ⟨C, _, hMoment⟩ := candidate_exists_dampedCompleteEnergy_uniform_eighth_moment
  let Cq := C / mu.real (candidateCylinder s η)
  have hm : Tendsto (fun T : ℝ => (candidateScheduleM κ T : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (candidateScheduleM_tendsto hκ)
  have hmain := (candidate_stationary_tail_log_power_tendsto_zero 2
    (c := c / 2) hκ (by norm_num; nlinarith)).const_mul (16 / r ^ 2)
  have hn := (hm.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).const_div_atTop 1
  have hpow : Tendsto (fun T : ℝ => Real.log T ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp Real.tendsto_log_atTop
  have hz := (hmain.add hn).add (hpow.const_div_atTop Cq)
  simp only [mul_zero, zero_add] at hz
  filter_upwards [hz.eventually (gt_mem_nhds hδ), eventually_ge_atTop (2 : ℝ),
    (candidateScheduleW_tendsto hκ).eventually_gt_atTop 0,
    (candidateScheduleM_tendsto hκ).eventually_gt_atTop 0,
    candidateScheduleM_eventually_le_time hκ,
    (candidateSchedule_half_damping_tendsto_zero hκ).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))]
      with T hsmall hT hW hmpos hcard hσhalf
  intro u hu
  have hTpos : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hσ : 0 < candidateScheduleW κ T / (2 * T) := by positivity
  have hM := hMoment _ ⟨hσ, hσhalf.le⟩
  have hcond := candidateCylinderLaw_integral_nonneg_le s η hM.1
    (fun ω => Real.rpow_nonneg (candidateDampedCompleteEnergy_nonneg hσ.le ω) _)
  have hMomBound : (∫ ω,
      candidateDampedCompleteEnergy (candidateScheduleW κ T / (2 * T)) ω ^ (1 / 8 : ℝ)
        ∂candidateCylinderLaw s η) ≤ Cq :=
    hcond.2.trans (div_le_div_of_nonneg_right hM.2 measureReal_nonneg)
  have h := candidate_integral_stationaryExtension_tail_le_energy_moment s η hmpos u
    hc hTpos hW hlog (by norm_num : (0 : ℝ) < 1 / 8) hr hu hcond.1
  refine ⟨h.1, lt_of_le_of_lt (h.2.trans ?_) hsmall⟩
  apply add_le_add
  · apply add_le_add _ le_rfl
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (show 4 * Real.log (2 * (candidateScheduleM κ T : ℝ)) ≤ 8 * Real.log T by
          nlinarith [log_schedule_card_le hT hmpos hcard])
        (by positivity : 0 ≤ 2 * Real.exp (-c * candidateScheduleW κ T) /
          candidateScheduleW κ T * Real.log T)) (sq_nonneg r)
    convert hh using 1
    rw [show -2 * (c / 2) * candidateScheduleW κ T = -c * candidateScheduleW κ T by ring]
    ring
  · exact div_le_div_of_nonneg_right hMomBound (Real.rpow_nonneg hlog.le _)

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyRelativeCell.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Erdos.Problem1144



theorem candidate_exists_gap_rankinRelativeRectangleProbability_le
    : ∃ J : Nat, ∀ V : ℝ, 0 ≤ V → ∃ gap : Nat, ∀ shell j y : Nat, J + (shell + 1) ≤ j →
      Problem520.harperBlockEndpoint (j + gap + 1) ≤ y →
        ∀ hσ : 0 ≤ 4 * V / Real.log (y : ℝ), ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (shell + 1) < |t - s| →
              ∀ a b : Real,
                |a| + |b| + 3 ≤
                    (1 / 16 : Real) *
                      Real.sqrt (((2 ^ j : Nat) : Real)) →
                  (1 - 2 / Real.sqrt
                      (Problem520.harperScheduledStrongComparisonFrequency j)) ^
                        (2 : Nat) *
                      (harperRankinTwoHeightPrimeBlockVectorLaw y
                        (Problem520.harperScheduledPrimeBlock y j) (4 * V / Real.log (y : ℝ)) hσ t s).real
                          (Ioc a
                              (a + Problem520.harperScheduledRelativeIntervalWidth j) ×ˢ
                            Ioc b
                              (b + Problem520.harperScheduledRelativeIntervalWidth j)) ≤
                    (1 + 2 * Problem520.harperScheduledRelativeIntervalWidth j) *
                      (candidateRankinMatchedGaussianLaw y
                        (Problem520.harperScheduledPrimeBlock y j) (4 * V / Real.log (y : ℝ)) hσ t s).real
                        (Ioc
                            (a - 2 *
                              (Real.sqrt
                                  (Problem520.harperScheduledStrongComparisonFrequency j) /
                                (Problem520.harperScheduledStrongComparisonFrequency j / 2)))
                            ((a + Problem520.harperScheduledRelativeIntervalWidth j) +
                              2 *
                                (Real.sqrt
                                    (Problem520.harperScheduledStrongComparisonFrequency j) /
                                  (Problem520.harperScheduledStrongComparisonFrequency j / 2))) ×ˢ
                          Ioc
                            (b - 2 *
                              (Real.sqrt
                                  (Problem520.harperScheduledStrongComparisonFrequency j) /
                                (Problem520.harperScheduledStrongComparisonFrequency j / 2)))
                            ((b + Problem520.harperScheduledRelativeIntervalWidth j) +
                              2 *
                                (Real.sqrt
                                    (Problem520.harperScheduledStrongComparisonFrequency j) /
                                  (Problem520.harperScheduledStrongComparisonFrequency j / 2)))) := by
  obtain ⟨Jtail, htail⟩ := Filter.eventually_atTop.1
    eventually_harperScheduledBivariateFejerTail_le_relativeGaussianMass
  obtain ⟨Jfourier, hfourier⟩ := Filter.eventually_atTop.1
    eventually_harperScheduledBivariateFourierError_le_fejerTail
  obtain ⟨Jparams, hparams⟩ := candidate_exists_gap_rankinMatchedGaussian_parameters
  let J := max 4 (max Jtail (max Jfourier Jparams))
  refine ⟨J, ?_⟩
  intro V hV
  obtain ⟨gap, hparams⟩ := hparams V hV
  refine ⟨gap, ?_⟩
  intro shell j y hj hy hσ t ht s hs hsep a b hmoderate
  have hjFour : 4 ≤ j := by dsimp only [J] at hj; omega
  have hjTail : Jtail ≤ j := by dsimp only [J] at hj; omega
  have hjFourier : Jfourier ≤ j := by dsimp only [J] at hj; omega
  have hjParams : Jparams + (shell + 1) ≤ j := by dsimp only [J] at hj; omega
  have hp := hparams shell j y hjParams hy hσ t ht s hs hsep
  dsimp only at hp
  let F : Real := Problem520.harperScheduledStrongComparisonFrequency j
  let T : Real := F / 2
  let r : Real := Real.sqrt F
  let delta : Real := Problem520.harperScheduledRelativeIntervalWidth j
  let lambda : Real := candidateRankinRegressionCoefficient y
    (Problem520.harperScheduledPrimeBlock y j) (4 * V / Real.log (y : ℝ)) hσ t s
  let nu : Measure (Real × Real) := candidateRankinMatchedGaussianLaw y
    (Problem520.harperScheduledPrimeBlock y j) (4 * V / Real.log (y : ℝ)) hσ t s
  have hFPos : 0 < F := by
    dsimp only [F]
    exact Problem520.harperScheduledStrongComparisonFrequency_pos j
  have hTPos : 0 < T := by dsimp only [T]; positivity
  have hrPos : 0 < r := by dsimp only [r]; exact Real.sqrt_pos.2 hFPos
  have hdeltaPos : 0 < delta := by
    dsimp only [delta]
    exact Problem520.harperScheduledRelativeIntervalWidth_pos j
  have hdeltaOne : delta ≤ 1 := by
    dsimp only [delta]
    exact Problem520.harperScheduledRelativeIntervalWidth_le_one j
  have hpow : (16 : Nat) ≤ 2 ^ j := by
    simpa only [show (16 : Nat) = 2 ^ 4 by norm_num] using
      Nat.pow_le_pow_right (by norm_num : 0 < 2) hjFour
  have hFlarge : (65536 : Real) ≤ F := by
    dsimp only [F]
    calc
      (65536 : Real) = ((2 ^ 16 : Nat) : Real) := by norm_num
      _ ≤ ((2 ^ (2 ^ j) : Nat) : Real) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 2) hpow
      _ = Problem520.harperScheduledStrongComparisonFrequency j := by
        simp only [Problem520.harperScheduledStrongComparisonFrequency,
          Nat.cast_pow, Nat.cast_ofNat]
  have hrTwo : 2 ≤ r := by
    dsimp only [r]
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hfrequency :
      4 * T ≤ Real.sqrt (Problem520.harperBlockEndpoint j : Real) := by
    dsimp only [T, F]
    convert Problem520.harperScheduledStrongComparisonFrequency_condition j using 1 <;>
      ring
  have hlambda : |lambda| ≤ (3 / 8 : Real) := hp.2.2.2.2.2
  have htailBudget := htail j hjTail lambda a b hlambda hmoderate
  have hgaussLower := harperGaussianRegressionBlockLaw_rectangleMass_lower
    (candidateRankinTwoHeightCoordinateVarianceNNReal y (Problem520.harperScheduledPrimeBlock y j)
      (4 * V / Real.log (y : ℝ)) hσ t s t)
    (candidateRankinRegressionResidualVariance y (Problem520.harperScheduledPrimeBlock y j)
      (4 * V / Real.log (y : ℝ)) hσ t s)
    lambda a b delta hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hlambda hdeltaPos hdeltaOne
  have htailGauss :
      2 / r ≤ delta *
        nu.real (Ioc a (a + delta) ×ˢ Ioc b (b + delta)) := by
    calc
      2 / r ≤ delta *
          ((delta ^ (2 : Nat) / 64) *
            Real.exp (-2 *
              ((|a| + 1) ^ (2 : Nat) +
                (|b - lambda * a + delta / 4| + 1) ^ (2 : Nat)))) := by
        simpa only [r, F, delta] using htailBudget
      _ ≤ delta * nu.real
          (Ioc a (a + delta) ×ˢ Ioc b (b + delta)) := by
        exact mul_le_mul_of_nonneg_left hgaussLower hdeltaPos.le
  have hfourierTail :
      (2 * Real.pi)⁻¹ ^ (2 : Nat) *
            |((a + delta) + r / T) - (a - r / T)| *
            |((b + delta) + r / T) - (b - r / T)| *
            (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
              (512 * T ^ (5 : Nat) + 128 * T ^ (6 : Nat)) ≤
          2 / r := by
    have hf := hfourier j hjFourier
    simpa only [F, T, r, delta,
      show ((a + Problem520.harperScheduledRelativeIntervalWidth j) +
          Real.sqrt (Problem520.harperScheduledStrongComparisonFrequency j) /
            (Problem520.harperScheduledStrongComparisonFrequency j / 2)) -
          (a - Real.sqrt
            (Problem520.harperScheduledStrongComparisonFrequency j) /
              (Problem520.harperScheduledStrongComparisonFrequency j / 2)) =
        Problem520.harperScheduledRelativeIntervalWidth j +
          2 * (Real.sqrt
            (Problem520.harperScheduledStrongComparisonFrequency j) /
              (Problem520.harperScheduledStrongComparisonFrequency j / 2)) by ring,
      show ((b + Problem520.harperScheduledRelativeIntervalWidth j) +
          Real.sqrt (Problem520.harperScheduledStrongComparisonFrequency j) /
            (Problem520.harperScheduledStrongComparisonFrequency j / 2)) -
          (b - Real.sqrt
            (Problem520.harperScheduledStrongComparisonFrequency j) /
              (Problem520.harperScheduledStrongComparisonFrequency j / 2)) =
        Problem520.harperScheduledRelativeIntervalWidth j +
          2 * (Real.sqrt
            (Problem520.harperScheduledStrongComparisonFrequency j) /
              (Problem520.harperScheduledStrongComparisonFrequency j / 2)) by ring,
      pow_two, mul_assoc] using hf
  have hraw := candidate_rankinScheduledRectangleMass_le_matched_explicit
    y j (4 * V / Real.log (y : ℝ)) hσ t s T r
      (a := a) (b := a + delta) (c := b) (d := b + delta)
      (by linarith) (by linarith) hTPos hrTwo hfrequency hp.1
  let expanded : Set (Real × Real) :=
    Ioc (a - 2 * (r / T)) ((a + delta) + 2 * (r / T)) ×ˢ
      Ioc (b - 2 * (r / T)) ((b + delta) + 2 * (r / T))
  have hsubset :
      Ioc a (a + delta) ×ˢ Ioc b (b + delta) ⊆ expanded := by
    intro z hz
    have hexpand : 0 ≤ 2 * (r / T) := by positivity
    constructor <;> constructor <;>
      linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  have hmono :
      nu.real (Ioc a (a + delta) ×ˢ Ioc b (b + delta)) ≤
        nu.real expanded := measureReal_mono hsubset
  have hfourierGauss :
      (2 * Real.pi)⁻¹ ^ (2 : Nat) *
            |((a + delta) + r / T) - (a - r / T)| *
            |((b + delta) + r / T) - (b - r / T)| *
            (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
              (512 * T ^ (5 : Nat) + 128 * T ^ (6 : Nat)) ≤
          delta * nu.real (Ioc a (a + delta) ×ˢ Ioc b (b + delta)) :=
    hfourierTail.trans htailGauss
  change (1 - 2 / r) ^ (2 : Nat) *
      (harperRankinTwoHeightPrimeBlockVectorLaw y
        (Problem520.harperScheduledPrimeBlock y j) (4 * V / Real.log (y : ℝ)) hσ t s).real
          (Ioc a (a + delta) ×ˢ Ioc b (b + delta)) ≤
    (1 + 2 * delta) * nu.real expanded
  calc
    _ ≤ nu.real expanded + 2 / r +
        (2 * Real.pi)⁻¹ ^ (2 : Nat) *
          |((a + delta) + r / T) - (a - r / T)| *
          |((b + delta) + r / T) - (b - r / T)| *
          (Real.sqrt (Problem520.harperBlockEndpoint j : Real))⁻¹ *
            (512 * T ^ (5 : Nat) + 128 * T ^ (6 : Nat)) := by
      simpa only [nu, expanded, mul_assoc] using hraw
    _ ≤ nu.real expanded +
          delta * nu.real (Ioc a (a + delta) ×ˢ Ioc b (b + delta)) +
          delta * nu.real (Ioc a (a + delta) ×ˢ Ioc b (b + delta)) :=
      (add_le_add) (add_le_add le_rfl htailGauss) hfourierGauss
    _ ≤ (1 + 2 * delta) * nu.real expanded := by
      nlinarith [hmono, (measureReal_nonneg : 0 ≤ nu.real expanded),
        hdeltaPos.le]

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyTwoHeightPath.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos.Problem1144










theorem candidate_iIndepFun_rankinScheduledBallotBlockVectors
    (y start n : Nat) (σ : ℝ) (hσ : 0 ≤ σ) (t s : Real) :
    iIndepFun
      (fun j : Fin n ↦ fun eta : Problem520.HarperPrimeCube y ↦
        candidateRankinTwoHeightBallotBlockVector y
          (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ t s eta)
      (harperRankinTwoHeightCubeLaw y σ hσ t s) := by
  let F : (j : Fin n) → Problem520.HarperPrimeCube y → Real × Real :=
    fun j eta ↦ harperRankinTwoHeightPrimeBlockVector y
      (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ t s eta
  let g : (j : Fin n) → Real × Real → Real × Real := fun j ↦
    harperPairTranslate
      (candidateRankinTwoHeightBallotBlockDrift y
        (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ t s)
  have hjoint : iIndepFun F (harperRankinTwoHeightCubeLaw y σ hσ t s) := by
    exact iIndepFun_harperRankinTwoHeightScheduledBlockVectors y start n σ hσ t s
  have htranslated := hjoint.comp g fun j ↦
    measurable_harperPairTranslate _
  apply htranslated.congr
  intro j
  exact ae_of_all (harperRankinTwoHeightCubeLaw y σ hσ t s) fun eta ↦ by
    exact (candidate_rankinTwoHeightBallotBlockVector_eq_translate y
      (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ t s eta).symm



theorem candidate_map_rankinScheduledBallotBlockVectors_eq_pi
    (y start n : Nat) (σ : ℝ) (hσ : 0 ≤ σ) (t s : Real) :
    Measure.map
        (fun eta : Problem520.HarperPrimeCube y ↦ fun j : Fin n ↦
          candidateRankinTwoHeightBallotBlockVector y
            (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ t s eta)
        (harperRankinTwoHeightCubeLaw y σ hσ t s) =
      Measure.pi (fun j : Fin n ↦
        candidateRankinTwoHeightBallotBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ hσ t s) := by
  have hmeas : ∀ j : Fin n, Measurable
      (fun eta : Problem520.HarperPrimeCube y ↦
        candidateRankinTwoHeightBallotBlockVector y
          (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ t s eta) :=
    fun _j ↦ measurable_of_finite _
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun j ↦ (hmeas j).aemeasurable)).mp
      (candidate_iIndepFun_rankinScheduledBallotBlockVectors y start n σ hσ t s)
  simpa only [candidateRankinTwoHeightBallotBlockLaw] using h




theorem candidate_rankinCubeLaw_real_preimage_scheduledBallotBlockVectors_eq_pi
    (y start n : Nat) (σ : ℝ) (hσ : 0 ≤ σ) (t s : Real)
    (A : Set (Fin n → Real × Real)) (hA : MeasurableSet A) :
    (harperRankinTwoHeightCubeLaw y σ hσ t s).real
        ((fun eta : Problem520.HarperPrimeCube y ↦ fun j : Fin n ↦
          candidateRankinTwoHeightBallotBlockVector y
            (Problem520.harperScheduledPrimeBlock y (start + j.val))
              σ t s eta) ⁻¹' A) =
      (Measure.pi (fun j : Fin n ↦
        candidateRankinTwoHeightBallotBlockLaw y
          (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ hσ t s)).real
        A := by
  let F : Problem520.HarperPrimeCube y → Fin n → Real × Real :=
    fun eta j ↦ candidateRankinTwoHeightBallotBlockVector y
      (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ t s eta
  have hF : Measurable F :=
    measurable_pi_iff.mpr fun _j ↦ measurable_of_finite _
  have hmap := map_measureReal_apply
    (μ := harperRankinTwoHeightCubeLaw y σ hσ t s) hF hA
  rw [candidate_map_rankinScheduledBallotBlockVectors_eq_pi] at hmap
  simpa only [F] using hmap.symm



theorem candidate_preimage_rankinScheduledBallotBlockVectors_pairedLogBarrier_eq_inter
    (y start n : ℕ) (σ t s : ℝ) :
    (fun eta : Problem520.HarperPrimeCube y ↦ fun j : Fin n ↦
      candidateRankinTwoHeightBallotBlockVector y
        (Problem520.harperScheduledPrimeBlock y (start + j.val)) σ t s eta) ⁻¹'
        harperPairedPartialSumBarrierSet
          (harper1144LogBallotLowerBarrier start n)
          (harper1144LogBallotUpperBarrier n) =
      harperRankinLogBallotCubeEvent y start n σ t ∩
        harperRankinLogBallotCubeEvent y start n σ s := by
  ext eta
  rfl


end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyComplementCorrelation.lean.
section

open Finset
open Erdos.Problem520
open scoped BigOperators

namespace Erdos.Problem1144




theorem candidate_exists_rankinPrefixComplement_shell_le_polynomial :
    ∃ D > 0, ∃ J : ℕ, ∀ V : ℝ, 0 ≤ V → ∀ q start r n y : ℕ,
      J ≤ start → r ≤ n → J + (q + 1) ≤ start + r →
      harperBlockEndpoint (start + n) ≤ y →
      y < harperBlockEndpoint (start + n + 1) →
      (1 + 4 * V) * Real.log 4 ≤ Real.log y →
      ∀ t ∈ harperLowerVerticalBand, ∀ s ∈ harperLowerVerticalBand,
        (1 / 2 : ℝ) ^ (q + 1) < |t - s| →
        candidateRankinSubsetCorrelation y (harperScheduledPrimeRangeFrom y start r)ᶜ
          (4 * V / Real.log y) t s ≤
          D * (candidateRankinNormalizerRatioConstant * (1 + 4 * V)) ^ 72 * (4 : ℝ) ^ start := by
  obtain ⟨D, hD, J, hcrit⟩ := exists_harperScheduledPrefixComplement_shell_le_four_pow_start_envelope
  refine ⟨D, hD, J, ?_⟩
  intro V hV q start r n y hstart hrn hcoh hlow hupp hsize t ht s hs hsep
  have hy : 4 ≤ y := (by have := harperBlockEndpoint_ge_sixteen (start + n); omega)
  have hshift := candidate_rankinSubsetCorrelation_le_critical_polynomial hV hy hsize
    (harperScheduledPrimeRangeFrom y start r)ᶜ t s
  have hbound := hcrit q start r n y hstart hrn hcoh hlow hupp t ht s hs hsep
  calc
    _ ≤ _ := hshift
    _ ≤ (candidateRankinNormalizerRatioConstant * (1 + 4 * V)) ^ 72 *
      (D * (4 : ℝ) ^ start) := mul_le_mul_of_nonneg_left hbound
        (pow_nonneg (mul_nonneg candidateRankinNormalizerRatioConstant_pos.le (by linarith)) 72)
    _ = _ := by ring

private theorem critical_terminal_complement_with_gap :
    ∃ D > 0, ∃ J : ℕ, ∀ start n gap y : ℕ, J ≤ start →
      harperBlockEndpoint (start + n + gap) ≤ y →
      y < harperBlockEndpoint (start + n + gap + 1) →
      ∀ t ∈ harperLowerVerticalBand, ∀ s ∈ harperLowerVerticalBand,
        harperSubsetCorrelation y (harperScheduledPrimeRangeFrom y start n)ᶜ t s ≤
          D * (4 : ℝ) ^ (start + gap) := by
  obtain ⟨D₀, hD₀, J₀, hprefix⟩ := exists_harperScheduledPrimePrefix_correlation_le_four_pow
  obtain ⟨D₁, hD₁, J₁, htail⟩ := exists_harperScheduledRange_correlation_le_four_pow
  obtain ⟨D₂, hD₂, J₂, hpartial⟩ := exists_eventually_harperScheduledPrimeBlock_partial_correlation_le
  let J := max J₀ (max (J₁ + 1) J₂)
  refine ⟨D₀ * D₁ * D₂, by positivity, J, ?_⟩
  intro start n gap y hstart hlow hupp t ht s hs
  have hpref := hprefix start y (by dsimp [J] at hstart; omega)
    ((monotone_harperBlockEndpoint (by omega)).trans hlow) t ht s hs
  have hlate := htail (start + n) gap y (by dsimp [J] at hstart; omega) hlow t ht s hs
  have hpart := hpartial (start + (n + gap)) (by dsimp [J] at hstart; omega) y t s
  have hdis : Disjoint (harperScheduledPrimePrefix y start)
      (harperScheduledPrimeRangeFrom y (start + n) gap) := by
    rw [Finset.disjoint_left]
    intro p hp ht
    have hlo := (mem_harperScheduledPrimeRangeFrom p).mp ht |>.1
    have hhi := (mem_harperScheduledPrimePrefix p).mp hp
    have hmono := monotone_harperBlockEndpoint (show start ≤ start + n by omega)
    omega
  have hset := harperScheduledPrimeRangeFrom_compl_eq_prefix_union_tail_union_partial
    (y := y) (start := start) (r := n) (n := n + gap) (by omega)
    (by simpa [Nat.add_assoc] using hlow) (by simpa [Nat.add_assoc] using hupp)
  have hdispart := disjoint_harperPrefix_union_tail_partialBlock y start n (n + gap) (by omega)
  simp only [Nat.add_sub_cancel_left] at hset hdispart
  rw [hset, harperSubsetCorrelation_union y hdispart, harperSubsetCorrelation_union y hdis]
  calc
    _ ≤ ((D₀ * (4 : ℝ) ^ start) * (D₁ * (4 : ℝ) ^ gap)) * D₂ :=
      mul_le_mul (mul_le_mul hpref hlate (harperSubsetCorrelation_pos y _ t s).le (by positivity))
        hpart (harperSubsetCorrelation_pos y _ t s).le (by positivity)
    _ = (D₀ * D₁ * D₂) * (4 : ℝ) ^ (start + gap) := by rw [pow_add]; ring



theorem candidate_exists_rankinTerminalComplement_le_polynomial_gap :
    ∃ D > 0, ∃ J : ℕ, ∀ V : ℝ, 0 ≤ V → ∀ start n gap y : ℕ, J ≤ start →
      harperBlockEndpoint (start + n + gap) ≤ y →
      y < harperBlockEndpoint (start + n + gap + 1) →
      (1 + 4 * V) * Real.log 4 ≤ Real.log y →
      ∀ t ∈ harperLowerVerticalBand, ∀ s ∈ harperLowerVerticalBand,
        candidateRankinSubsetCorrelation y (harperScheduledPrimeRangeFrom y start n)ᶜ
          (4 * V / Real.log y) t s ≤
          D * (candidateRankinNormalizerRatioConstant * (1 + 4 * V)) ^ 72 *
            (4 : ℝ) ^ (start + gap) := by
  obtain ⟨D, hD, J, hcrit⟩ := critical_terminal_complement_with_gap
  refine ⟨D, hD, J, ?_⟩
  intro V hV start n gap y hstart hlow hupp hsize t ht s hs
  have hy : 4 ≤ y := (by have := harperBlockEndpoint_ge_sixteen (start + n + gap); omega)
  have hshift := candidate_rankinSubsetCorrelation_le_critical_polynomial hV hy hsize
    (harperScheduledPrimeRangeFrom y start n)ᶜ t s
  have hbound := hcrit start n gap y hstart hlow hupp t ht s hs
  calc
    _ ≤ _ := hshift
    _ ≤ (candidateRankinNormalizerRatioConstant * (1 + 4 * V)) ^ 72 *
      (D * (4 : ℝ) ^ (start + gap)) := mul_le_mul_of_nonneg_left hbound
        (pow_nonneg (mul_nonneg candidateRankinNormalizerRatioConstant_pos.le (by linarith)) 72)
    _ = _ := by ring



theorem candidate_exists_rankinLogBallot_terminal_correlation_probability_le :
    ∃ C > 0, ∃ J : ℕ, ∀ V : ℝ, 0 ≤ V → ∀ start n gap y : ℕ,
      J ≤ start → 0 < n → harperBlockEndpoint (start + n + gap) ≤ y →
      y < harperBlockEndpoint (start + n + gap + 1) →
      (1 + 4 * V) * Real.log 4 ≤ Real.log y →
      ∀ t ∈ harperLowerVerticalBand, ∀ s ∈ harperLowerVerticalBand,
        let a := 4 * V / Real.log y
        ∀ ha : 0 ≤ a,
        harperRankinTwoHeightCorrelation y a t s *
          (harperRankinTwoHeightCubeLaw y a ha t s).real
            (harperRankinLogBallotCubeEvent y start n a t ∩
              harperRankinLogBallotCubeEvent y start n a s) ≤
          C * (candidateRankinNormalizerRatioConstant * (1 + 4 * V)) ^ 72 *
            (4 : ℝ) ^ (start + gap) * (2 : ℝ) ^ n / (n : ℝ) ^ 4 := by
  obtain ⟨B, hB, Jp, hcap⟩ := candidate_exists_rankinLogBallot_prefixDensity_le_powTwo_div_fourth
  obtain ⟨D, hD, Jc, hcorr⟩ := candidate_exists_rankinTerminalComplement_le_polynomial_gap
  refine ⟨B * D, mul_pos hB hD, max (Jp + 1) Jc, ?_⟩
  intro V hV start n gap y hstart hn hlow hupp hsize t ht s hs a ha
  let k : Fin n := ⟨n - 1, by omega⟩
  have hk : k.val + 1 = n := by dsimp [k]; omega
  have hcap' (eta : HarperPrimeCube y)
      (heta : eta ∈ harperRankinLogBallotCubeEvent y start n a t ∩
        harperRankinLogBallotCubeEvent y start n a s) :
      candidateRankinSubsetNormalizedDensity y (harperScheduledPrimeRangeFrom y start n) a s eta ≤
        B * (2 : ℝ) ^ n / (n : ℝ) ^ 4 := by
    have h := hcap start n y (by omega)
      ((monotone_harperBlockEndpoint (by omega)).trans hlow) a ha s hs eta heta.2 k
    simpa only [hk] using h
  have hprob := candidate_rankinTwoHeightCorrelation_mul_probability_le_of_prefixCap
    y (harperScheduledPrimeRangeFrom y start n) ha t s _ _ (by positivity) hcap'
  have hcomp := hcorr V hV start n gap y (by omega) hlow hupp hsize t ht s hs
  calc
    _ ≤ _ := hprob
    _ ≤ (B * (2 : ℝ) ^ n / (n : ℝ) ^ 4) *
      (D * (candidateRankinNormalizerRatioConstant * (1 + 4 * V)) ^ 72 *
        (4 : ℝ) ^ (start + gap)) := mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ = _ := by ring

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceSymmetry.lean.
section

open MeasureTheory Finset Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section


def candidateCovariancePermute {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) p.symm


theorem candidate_measurePreserving_covariancePermute {n : ℕ} (p : Equiv.Perm (Fin n)) :
    MeasurePreserving (candidateCovariancePermute p) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) p.symm


theorem candidate_covariance_signed_sum_permute {n : ℕ} (ε : Fin n → ℤ)
    (p : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    (∑ i, (ε i : ℝ) * candidateCovariancePermute p x i) =
      ∑ i, (ε (p.symm i) : ℝ) * x i := by
  simpa [candidateCovariancePermute, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply] using
    Equiv.sum_comp p (fun i => (ε (p.symm i) : ℝ) * x i)


theorem candidate_covarianceHeightCell_preimage_permute {n : ℕ} (start N : ℕ) (W H : ℝ)
    (s : Finset ℕ) (ω : Omega) (ε : Fin n → ℤ) (z δ : ℝ) (p : Equiv.Perm (Fin n)) :
    candidateCovariancePermute p ⁻¹' candidateCovarianceHeightCell start N W H s ω ε z δ =
      candidateCovarianceHeightCell start N W H s ω (fun i => ε (p.symm i)) z δ := by
  ext x
  change ((∀ i, candidateCovariancePermute p x i ∈ _) ∧ _) ↔ ((∀ i, x i ∈ _) ∧ _)
  rw [candidate_covariance_signed_sum_permute]
  apply and_congr_left'
  constructor
  · intro hx i
    simpa [candidateCovariancePermute, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply] using hx (p.symm i)
  · intro hx i
    simpa [candidateCovariancePermute, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply] using hx (p i)


theorem candidate_covariance_euler_product_permute (Y : ℕ) (ω : Omega) {n : ℕ}
    (p : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    (∏ i, candidateEulerBandSquaredWeight Y ω (candidateCovariancePermute p x i)) =
      ∏ i, candidateEulerBandSquaredWeight Y ω (x i) := by
  simpa [candidateCovariancePermute, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply] using
    Equiv.prod_comp p (fun i => candidateEulerBandSquaredWeight Y ω (x i))



theorem candidate_integral_screened_euler_permute (Y : ℕ) (ω : Omega) {n : ℕ}
    (start N : ℕ) (W H : ℝ) (s : Finset ℕ) (ε : Fin n → ℤ) (z δ : ℝ)
    (p : Equiv.Perm (Fin n)) {E : Set (Fin n → ℝ)} (hE : MeasurableSet E) :
    (∫ x in candidateCovarianceHeightCell start N W H s ω ε z δ ∩ E,
      ∏ i, candidateEulerBandSquaredWeight Y ω (x i)) =
    ∫ x in candidateCovarianceHeightCell start N W H s ω (fun i => ε (p.symm i)) z δ ∩
        candidateCovariancePermute p ⁻¹' E,
      ∏ i, candidateEulerBandSquaredWeight Y ω (x i) := by
  have hA := (candidate_measurableSet_covarianceHeightCell start N W H s ω ε z δ).inter hE
  have h := (candidate_measurePreserving_covariancePermute p).restrict_preimage hA
  have hi := h.integral_comp' (fun x : Fin n → ℝ => ∏ i, candidateEulerBandSquaredWeight Y ω (x i))
  rw [Set.preimage_inter, candidate_covarianceHeightCell_preimage_permute] at hi
  simpa only [candidate_covariance_euler_product_permute] using hi.symm


def candidateCovarianceFlatten (k : ℕ) :
    ((Fin k → ℝ) × (Fin k → ℝ)) ≃ᵐ (Fin (k + k) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + k) => ℝ) finSumFinEquiv)



theorem candidate_measurePreserving_covarianceFlatten (k : ℕ) (μ : Measure ℝ) [SigmaFinite μ] :
    MeasurePreserving (candidateCovarianceFlatten k) (candidateRowPowerMeasure μ k)
      (Measure.pi fun _ : Fin (k + k) => μ) :=
  (measurePreserving_piCongrLeft (fun _ : Fin (k + k) => μ) finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin k => μ))

private theorem flatten_left (k : ℕ) (x : (Fin k → ℝ) × (Fin k → ℝ)) (i : Fin k) :
    candidateCovarianceFlatten k x (Fin.castAdd k i) = x.1 i := by
  simp only [candidateCovarianceFlatten, MeasurableEquiv.trans_apply,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    finSumFinEquiv_symm_apply_castAdd, eq_rec_constant]
  rfl

private theorem flatten_right (k : ℕ) (x : (Fin k → ℝ) × (Fin k → ℝ)) (i : Fin k) :
    candidateCovarianceFlatten k x (Fin.natAdd k i) = x.2 i := by
  simp only [candidateCovarianceFlatten, MeasurableEquiv.trans_apply,
    MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    finSumFinEquiv_symm_apply_natAdd, eq_rec_constant]
  rfl


def candidateCovarianceInitialSigns (k : ℕ) : Fin (k + k) → ℤ :=
  Fin.addCases (fun _ : Fin k => 1) (fun _ : Fin k => -1)


theorem candidate_covarianceInitialSigns_unit (k : ℕ) (i : Fin (k + k)) :
    candidateCovarianceInitialSigns k i = 1 ∨ candidateCovarianceInitialSigns k i = -1 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [candidateCovarianceInitialSigns, Fin.addCases_left, Fin.addCases_right, or_true, true_or]


theorem candidate_covariance_flatten_signed_sum (k : ℕ) (x : (Fin k → ℝ) × (Fin k → ℝ)) :
    (∑ i, (candidateCovarianceInitialSigns k i : ℝ) * candidateCovarianceFlatten k x i) =
      candidateRowPowerFrequency id x := by
  rw [Fin.sum_univ_add]
  simp only [candidateCovarianceInitialSigns, Fin.addCases_left, Fin.addCases_right,
    flatten_left, flatten_right, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
    Finset.sum_neg_distrib, candidateRowPowerFrequency, id_eq, sub_eq_add_neg]


theorem candidate_covariance_flatten_euler_product (Y : ℕ) (ω : Omega) (k : ℕ)
    (x : (Fin k → ℝ) × (Fin k → ℝ)) :
    (∏ i, candidateEulerBandSquaredWeight Y ω (candidateCovarianceFlatten k x i)) =
      candidateRowProduct (candidateEulerBandSquaredWeight Y ω) x := by
  rw [Fin.prod_univ_add]
  simp only [flatten_left, flatten_right, candidateRowProduct]



theorem candidate_integral_row_squaredDensity_eq_flattened (Y : ℕ) (ω : Omega) (k : ℕ)
    (μ : Measure ℝ) [SigmaFinite μ] (z δ : ℝ) :
    (∫ x in {x | |candidateRowPowerFrequency id x - z| ≤ δ},
      candidateRowProduct (candidateEulerBandSquaredWeight Y ω) x
      ∂candidateRowPowerMeasure μ k) =
    ∫ x in {x | |(∑ i, (candidateCovarianceInitialSigns k i : ℝ) * x i) - z| ≤ δ},
      ∏ i, candidateEulerBandSquaredWeight Y ω (x i) ∂Measure.pi (fun _ : Fin (k + k) => μ) := by
  have hA : MeasurableSet {x : Fin (k + k) → ℝ |
      |(∑ i, (candidateCovarianceInitialSigns k i : ℝ) * x i) - z| ≤ δ} :=
    measurableSet_le (by fun_prop) measurable_const
  have h := (candidate_measurePreserving_covarianceFlatten k μ).restrict_preimage hA
  have hi := h.integral_comp' (fun x : Fin (k + k) → ℝ =>
    ∏ i, candidateEulerBandSquaredWeight Y ω (x i))
  have hp : candidateCovarianceFlatten k ⁻¹'
      {x | |(∑ i, (candidateCovarianceInitialSigns k i : ℝ) * x i) - z| ≤ δ} =
      {x | |candidateRowPowerFrequency id x - z| ≤ δ} := by
    ext x
    simp only [Set.mem_preimage, mem_setOf_eq, candidate_covariance_flatten_signed_sum]
  rw [hp] at hi
  simpa only [candidate_covariance_flatten_euler_product] using hi



theorem candidate_integral_row_screenedSquaredDensity_eq_cell (Y : ℕ) (ω : Omega) (k : ℕ)
    (start N : ℕ) (W H : ℝ) (s : Finset ℕ) (z δ : ℝ) :
    (∫ x in {x | |candidateRowPowerFrequency id x - z| ≤ δ},
      candidateRowProduct (candidateEulerBandSquaredWeight Y ω) x
      ∂candidateRowPowerMeasure (volume.restrict
        (candidateCovarianceScreenedHeightSet start N W H s ω)) k) =
    ∫ x in candidateCovarianceHeightCell start N W H s ω (candidateCovarianceInitialSigns k) z δ,
      ∏ i, candidateEulerBandSquaredWeight Y ω (x i) := by
  rw [candidate_integral_row_squaredDensity_eq_flattened, ← Measure.restrict_pi_pi]
  have hA : MeasurableSet {x : Fin (k + k) → ℝ |
      |(∑ i, (candidateCovarianceInitialSigns k i : ℝ) * x i) - z| ≤ δ} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [Measure.restrict_restrict hA]
  have hset : {x : Fin (k + k) → ℝ | |(∑ i, (candidateCovarianceInitialSigns k i : ℝ) * x i) - z| ≤ δ} ∩
      univ.pi (fun _ => candidateCovarianceScreenedHeightSet start N W H s ω) =
      candidateCovarianceHeightCell start N W H s ω (candidateCovarianceInitialSigns k) z δ := by
    ext x
    simp [candidateCovarianceHeightCell, and_comm]
  rw [hset]
  rfl

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceRetainedDeletion.lean.
section

open MeasureTheory Set

namespace Erdos.Problem1144
noncomputable section


def candidateCovarianceRetainedFrequencySet (start N d M : ℕ) (W : ℝ)
    (s : Finset ℕ) (ω : Omega) : Set ℝ :=
  candidateCovarianceFrequencyWindow d M ∩ candidateCovarianceScreenedHeightSet start N W M s ω

theorem candidate_measurableSet_retainedFrequencySet (start N d M : ℕ) (W : ℝ)
    (s : Finset ℕ) (ω : Omega) :
    MeasurableSet (candidateCovarianceRetainedFrequencySet start N d M W s ω) :=
  (candidate_measurableSet_covarianceFrequencyWindow d M).inter
    (candidate_measurableSet_screenedHeightSet start N W M s ω)

theorem candidate_measurableSet_retainedFrequencyGraph (start N d M : ℕ) (W : ℝ)
    (s : Finset ℕ) :
    MeasurableSet {z : Omega × ℝ | z.2 ∈ candidateCovarianceRetainedFrequencySet start N d M W s z.1} := by
  have hd := (candidate_measurableSet_covarianceDStar_joint start N W).preimage
    (measurable_snd.prodMk measurable_fst)
  have hs := (candidate_measurableSet_covarianceStrongScreen_joint start W s).preimage
    (measurable_snd.prodMk measurable_fst)
  exact ((candidate_measurableSet_covarianceFrequencyWindow d M).preimage measurable_snd).inter
    ((measurableSet_le measurable_snd.abs measurable_const).inter (hd.inter hs))

theorem candidate_retainedFrequencySet_subset_band (start N d M : ℕ) (W : ℝ)
    (s : Finset ℕ) (ω : Omega) {H : ℝ} (hH : (M : ℝ) ≤ H) :
    candidateCovarianceRetainedFrequencySet start N d M W s ω ⊆ Icc (-H) H := by
  intro t ht
  exact abs_le.mp (ht.1.2.trans hH)

theorem candidate_mem_retainedFrequencySet_neg (start N d M : ℕ) (W : ℝ)
    (s : Finset ℕ) (ω : Omega) (t : ℝ) :
    -t ∈ candidateCovarianceRetainedFrequencySet start N d M W s ω ↔
      t ∈ candidateCovarianceRetainedFrequencySet start N d M W s ω := by
  simp only [candidateCovarianceRetainedFrequencySet, mem_inter_iff,
    candidate_mem_screenedHeightSet_neg, candidateCovarianceFrequencyWindow, mem_setOf_eq, abs_neg]



def candidateCovarianceRetainedError (y start N d M : ℕ) (W T : ℝ)
    (s : Finset ℕ) (ω : Omega) : ℝ :=
  (candidateEulerFrequencyMass y (candidateCovarianceFrequencyWindow d M)ᶜ Set.univ ω +
    candidateEulerFrequencyMass y (candidateCovarianceFrequencyWindow d M)
      (candidateCovarianceCommonFrequencyDeletionGraph start N M W s) ω) / (2 * Real.pi * T)

theorem candidate_retainedError_nonneg (y start N d M : ℕ) (W : ℝ) {T : ℝ}
    (hT : 0 ≤ T) (s : Finset ℕ) (ω : Omega) :
    0 ≤ candidateCovarianceRetainedError y start N d M W T s ω :=
  div_nonneg (add_nonneg (candidate_eulerFrequencyMass_nonneg _ _ _ _)
    (candidate_eulerFrequencyMass_nonneg _ _ _ _)) (by positivity)

theorem candidate_integrable_retainedError (y start N d M : ℕ) (W T : ℝ) (s : Finset ℕ) :
    Integrable (candidateCovarianceRetainedError y start N d M W T s) mu :=
  ((candidate_integrable_eulerFrequencyMass y _ MeasurableSet.univ).add
    (candidate_integrable_eulerFrequencyMass y _
      (candidate_measurableSet_covarianceCommonFrequencyDeletion start N M W s))).div_const _



theorem candidate_retainedWhiteKernel_distance_le (y start N d M : ℕ) (W : ℝ)
    (s : Finset ℕ) {ω : Omega} (hω : ω ∈ candidateCovarianceCommonMeshEvent start N M W)
    {H T : ℝ} (hH : (M : ℝ) ≤ H) (hT : 0 < T) (B u : ℝ) :
    (∫ r, (candidateEulerScreenWhiteKernel y ω
      (candidateCovarianceRetainedFrequencySet start N d M W s ω) T B u r -
      candidateEulerBandWhiteKernel y ω H T B u r) ^ 2) ≤
        candidateCovarianceRetainedError y start N d M W T s ω := by
  let I := candidateCovarianceFrequencyWindow d M
  let S := candidateCovarianceRetainedFrequencySet start N d M W s ω
  let F : ℝ → ℝ := fun t => ‖candidateEulerAngularApprox y 0 ω t‖ ^ 2
  let D : Set ℝ := {t | ω ∉ candidateCovarianceDStarEvent start N t W ∩
    candidateCovarianceStrongScreenEvent start t W s}
  have hI : MeasurableSet I := candidate_measurableSet_covarianceFrequencyWindow d M
  have hS : MeasurableSet S := candidate_measurableSet_retainedFrequencySet start N d M W s ω
  have hD : MeasurableSet D := by
    exact (((candidate_measurableSet_covarianceDStar_joint start N W).inter
      (candidate_measurableSet_covarianceStrongScreen_joint start W s)).preimage
        (measurable_id.prodMk measurable_const)).compl
  have hFi : Integrable F := by
    simp only [F, candidate_criticalEuler_norm_sq_eq_cauchyDensity]
    convert Problem520.integrable_harperEulerDensity_div_cauchyKernel y ω using 1 <;> norm_num
  have hFn : ∀ t, 0 ≤ F t := fun t => sq_nonneg _
  have hsub : Icc (-H) H \ S ⊆ Iᶜ ∪ (I ∩ D) := by
    intro t ht
    by_cases htI : t ∈ I
    · right
      refine ⟨htI, ?_⟩
      intro hgood
      apply ht.2
      exact ⟨htI, htI.2, hgood.1, hgood.2⟩
    · exact Or.inl htI
  have hdisj : Disjoint Iᶜ (I ∩ D) := Set.disjoint_left.mpr (fun _ ht htd => ht htd.1)
  have he : (∫ t in Icc (-H) H \ S, F t) ≤ (∫ t in Iᶜ, F t) + ∫ t in I ∩ D, F t := by
    calc
      _ ≤ ∫ t in Iᶜ ∪ (I ∩ D), F t := setIntegral_mono_set hFi.integrableOn
        (ae_of_all _ hFn) (ae_of_all _ hsub)
      _ = _ := setIntegral_union hdisj (hI.inter hD) hFi.integrableOn hFi.integrableOn
  have hR : candidateEulerFrequencyMass y Iᶜ Set.univ ω = ∫ t in Iᶜ, F t := by
    rw [candidate_eulerFrequencyMass_eq_angular]
    simp only [indicator_univ, F]
  have hC : candidateEulerFrequencyMass y I
      (candidateCovarianceCommonFrequencyDeletionGraph start N M W s) ω = ∫ t in I ∩ D, F t := by
    rw [candidate_commonFrequencyMass_eq_angular_deleted y start N M W s I hω,
      integral_indicator hD, Measure.restrict_restrict hD, inter_comm]
  have hh := candidate_eulerScreenWhiteKernel_distance_le y ω hS H
    (candidate_retainedFrequencySet_subset_band start N d M W s ω hH) B u hT
  refine hh.trans ?_
  change (1 / (2 * Real.pi * T)) * (∫ t in Icc (-H) H \ S, F t) ≤ _
  unfold candidateCovarianceRetainedError
  rw [show candidateCovarianceFrequencyWindow d M = I from rfl, hR, hC]
  simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul] using
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1 / (2 * Real.pi * T))



theorem candidate_exists_retainedError_integral_bound :
    ∃ C ≥ 0, ∃ D ≥ 0, ∃ J : ℕ, ∀ d start M : ℕ, J + d ≤ start →
      1 ≤ M → (M : ℝ) ≤ candidateCovarianceHeightWindow start →
      ∀ N a : ℕ, 3 ≤ N → 3 ≤ a → ∀ s : Finset ℕ,
      (∀ j ∈ s, a ≤ j ∧ j ≤ N) → ∀ y : ℕ,
      Problem520.harperBlockEndpoint (start + N) ≤ y →
      ∀ W T : ℝ, 1 ≤ W → 0 < T →
      (∫ ω, candidateCovarianceRetainedError y start N d M W T s ω ∂mu) ≤
        Problem520.primeEnergyNormalizer y / (2 * Real.pi * T) *
          (8 * (1 / 2 : ℝ) ^ (d + 1) + 2 / (M : ℝ) +
            2 * Real.pi * (candidateCovarianceFrequencyDeletionBudget C W start N a (s.erase N) +
              candidateCovarianceTerminalDeletionBudget D W start N)) := by
  obtain ⟨C, hC, D, hD, J, hb⟩ :=
    candidate_exists_covarianceCommonFrequencyDeletion_terminal_integral_le
  refine ⟨C, hC, D, hD, J, ?_⟩
  intro d start M hstart hM hwindow N a hN ha s hs y hy W T hW hT
  have hdel := hb d start M hstart hwindow N a hN ha s hs y hy W hW
  have hrem := candidate_integral_angularFrequencyRemainder_le y d M hM
  have hiR := candidate_integrable_eulerFrequencyMass y
    (candidateCovarianceFrequencyWindow d M)ᶜ (G := Set.univ) MeasurableSet.univ
  have hiD := candidate_integrable_eulerFrequencyMass y
    (candidateCovarianceFrequencyWindow d M)
    (candidate_measurableSet_covarianceCommonFrequencyDeletion start N M W s)
  rw [show Problem520.μ = mu from rfl] at hiR hiD hdel
  have heR : (∫ ω, candidateEulerFrequencyMass y (candidateCovarianceFrequencyWindow d M)ᶜ
      Set.univ ω ∂mu) = ∫ ω, (∫ t in (candidateCovarianceFrequencyWindow d M)ᶜ,
        ‖candidateEulerAngularApprox y 0 ω t‖ ^ 2) ∂mu := by
    simp_rw [candidate_eulerFrequencyMass_eq_angular, indicator_univ]
  unfold candidateCovarianceRetainedError
  rw [integral_div, integral_add hiR hiD, heR]
  have hh := div_le_div_of_nonneg_right (add_le_add hrem hdel)
    (by positivity : 0 ≤ 2 * Real.pi * T)
  convert hh using 1 <;> ring

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyRelativeLattice.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Erdos.Problem1144



theorem candidate_exists_gap_rankinRelativeShiftedPairCell_le :
    ∃ J : Nat, ∀ V : ℝ, 0 ≤ V → ∃ gap : Nat, ∀ shell j y : Nat, J + (shell + 1) ≤ j →
      Problem520.harperBlockEndpoint (j + gap + 1) ≤ y →
        ∀ hσ : 0 ≤ 4 * V / Real.log (y : ℝ), ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (shell + 1) < |t - s| →
              ∀ phi : UnitAddCircle × UnitAddCircle, ∀ z : Int × Int,
                let delta := Problem520.harperScheduledRelativeIntervalWidth j
                let h := harperScheduledBivariateExpansionRadius j
                let a := ((z.1 : Real) +
                    harperUnitPhaseRepresentative phi.1) *
                  harperShiftedLatticePeriod delta h
                let b := ((z.2 : Real) +
                    harperUnitPhaseRepresentative phi.2) *
                  harperShiftedLatticePeriod delta h
                |a| + |b| + 3 ≤
                    (1 / 16 : Real) *
                      Real.sqrt (((2 ^ j : Nat) : Real)) →
                  (1 - 2 / Real.sqrt
                      (Problem520.harperScheduledStrongComparisonFrequency j)) ^
                        (2 : Nat) *
                      (harperRankinTwoHeightPrimeBlockVectorLaw y
                        (Problem520.harperScheduledPrimeBlock y j) (4 * V / Real.log (y : ℝ)) hσ t s).real
                          (harperShiftedPairCoreCell delta h phi z) ≤
                    (1 + 2 * delta) *
                      (candidateRankinMatchedGaussianLaw y
                        (Problem520.harperScheduledPrimeBlock y j) (4 * V / Real.log (y : ℝ)) hσ t s).real
                          (harperShiftedPairFullCell delta h phi z) := by
  obtain ⟨J, hJ⟩ :=
    candidate_exists_gap_rankinRelativeRectangleProbability_le
  refine ⟨J, ?_⟩
  intro V hV
  obtain ⟨gap, hJ⟩ := hJ V hV
  refine ⟨gap, ?_⟩
  intro shell j y hj hy hσ t ht s hs hsep phi z
  dsimp only
  intro hmoderate
  let delta := Problem520.harperScheduledRelativeIntervalWidth j
  let h := harperScheduledBivariateExpansionRadius j
  let a := ((z.1 : Real) + harperUnitPhaseRepresentative phi.1) *
    harperShiftedLatticePeriod delta h
  let b := ((z.2 : Real) + harperUnitPhaseRepresentative phi.2) *
    harperShiftedLatticePeriod delta h
  have hlocal := hJ shell j y hj hy hσ t ht s hs hsep a b hmoderate
  simpa only [delta, h, a, b, harperShiftedPairCoreCell,
    harperShiftedPairFullCell, harperShiftedCoreCell,
    harperShiftedFullCell, harperScheduledBivariateExpansionRadius]
    using hlocal




theorem candidate_exists_gap_rankinRelativeShiftedFiniteUnion_le :
    ∃ J : Nat, ∀ V : ℝ, 0 ≤ V → ∃ gap : Nat, ∀ shell start n y : Nat,
      J + (shell + 1) ≤ start →
      Problem520.harperBlockEndpoint (start + n + gap) ≤ y →
        ∀ hσ : 0 ≤ 4 * V / Real.log (y : ℝ), ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (shell + 1) < |t - s| →
              ∀ phi : Fin n → UnitAddCircle × UnitAddCircle,
                ∀ active : Finset (Fin n → Int × Int),
                  (∀ z ∈ active, ∀ i,
                    let j := start + i.val
                    let delta :=
                      Problem520.harperScheduledRelativeIntervalWidth j
                    let h := harperScheduledBivariateExpansionRadius j
                    let a := ((z i).1 : Real) +
                        harperUnitPhaseRepresentative (phi i).1
                    let b := ((z i).2 : Real) +
                        harperUnitPhaseRepresentative (phi i).2
                    |a * harperShiftedLatticePeriod delta h| +
                        |b * harperShiftedLatticePeriod delta h| + 3 ≤
                      (1 / 16 : Real) *
                        Real.sqrt (((2 ^ j : Nat) : Real))) →
                  let delta : Fin n → Real := fun i ↦
                    Problem520.harperScheduledRelativeIntervalWidth
                      (start + i.val)
                  let h : Fin n → Real := fun i ↦
                    harperScheduledBivariateExpansionRadius (start + i.val)
                  let retention : Fin n → Real := fun i ↦
                    (1 - 2 / Real.sqrt
                      (Problem520.harperScheduledStrongComparisonFrequency
                        (start + i.val))) ^ (2 : Nat)
                  let loss : Fin n → Real := fun i ↦
                    1 + 2 * Problem520.harperScheduledRelativeIntervalWidth
                      (start + i.val)
                  (∏ i, retention i) *
                    (Measure.pi (fun i : Fin n ↦
                      harperRankinTwoHeightPrimeBlockVectorLaw y
                        (Problem520.harperScheduledPrimeBlock y
                          (start + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s)).real
                      (⋃ z ∈ active,
                        harperShiftedPairPathCoreCell delta h phi z) ≤
                  (∏ i, loss i) *
                    (Measure.pi (fun i : Fin n ↦
                      candidateRankinMatchedGaussianLaw y
                        (Problem520.harperScheduledPrimeBlock y
                          (start + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s)).real
                      (⋃ z ∈ active,
                        harperShiftedPairPathFullCell delta h phi z) := by
  obtain ⟨Jlocal, hlocal⟩ :=
    candidate_exists_gap_rankinRelativeShiftedPairCell_le
  let J := max 4 Jlocal
  refine ⟨J, ?_⟩
  intro V hV
  obtain ⟨gap, hlocal⟩ := hlocal V hV
  refine ⟨gap, ?_⟩
  intro shell start n y hstart hy hσ t ht s hs hsep phi active hmoderate
  dsimp only
  let delta : Fin n → Real := fun i ↦
    Problem520.harperScheduledRelativeIntervalWidth (start + i.val)
  let h : Fin n → Real := fun i ↦
    harperScheduledBivariateExpansionRadius (start + i.val)
  let retention : Fin n → Real := fun i ↦
    (1 - 2 / Real.sqrt
      (Problem520.harperScheduledStrongComparisonFrequency
        (start + i.val))) ^ (2 : Nat)
  let loss : Fin n → Real := fun i ↦
    1 + 2 * Problem520.harperScheduledRelativeIntervalWidth
      (start + i.val)
  have hjFour (i : Fin n) : 4 ≤ start + i.val := by
    dsimp only [J] at hstart
    omega
  have hretention (i : Fin n) : 0 ≤ retention i := by
    dsimp only [retention]
    positivity
  have hloss (i : Fin n) : 0 ≤ loss i := by
    dsimp only [loss]
    have hd := Problem520.harperScheduledRelativeIntervalWidth_pos
      (start + i.val)
    linarith
  have hperiod (i : Fin n) :
      0 < harperShiftedLatticePeriod (delta i) (h i) := by
    dsimp only [delta, h, harperShiftedLatticePeriod]
    have hd := Problem520.harperScheduledRelativeIntervalWidth_pos
      (start + i.val)
    have hh := harperScheduledBivariateExpansionRadius_pos (start + i.val)
    positivity
  apply measureReal_biUnion_shiftedPairPathCoreCell_le_prod_mul_fullCell
    (rho := fun i : Fin n ↦
      harperRankinTwoHeightPrimeBlockVectorLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s)
    (nu := fun i : Fin n ↦
      candidateRankinMatchedGaussianLaw y
        (Problem520.harperScheduledPrimeBlock y (start + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s)
    retention loss delta h phi active hretention hloss hperiod
  intro z hz i
  have hj : Jlocal + (shell + 1) ≤ start + i.val := by
    dsimp only [J] at hstart
    omega
  have hyi :
      Problem520.harperBlockEndpoint (start + i.val + gap + 1) ≤ y := by
    exact (Problem520.strictMono_harperBlockEndpoint.monotone (by omega)).trans hy
  have hm := hmoderate z hz i
  simpa only [delta, h, retention, loss, mul_assoc] using
    hlocal shell (start + i.val) y hj hyi hσ t ht s hs hsep (phi i) (z i) hm





theorem candidate_exists_gap_rankinRelativeShiftedPath_le :
    ∃ J : Nat, ∀ V : ℝ, 0 ≤ V → ∃ gap : Nat, ∀ shell start n y : Nat,
      J + (shell + 1) ≤ start →
      Problem520.harperBlockEndpoint (start + n + gap) ≤ y →
        ∀ hσ : 0 ≤ 4 * V / Real.log (y : ℝ), ∀ t ∈ harperLowerVerticalBand,
          ∀ s ∈ harperLowerVerticalBand,
            (1 / 2 : Real) ^ (shell + 1) < |t - s| →
              ∀ A G : Set (Fin n → Real × Real), MeasurableSet A →
                (∀ phi : Fin n → UnitAddCircle × UnitAddCircle,
                  ∃ active : Finset (Fin n → Int × Int),
                    A ∩ harperShiftedPairPathCoreSet
                      (fun i ↦
                        Problem520.harperScheduledRelativeIntervalWidth
                          (start + i.val))
                      (fun i ↦ harperScheduledBivariateExpansionRadius
                        (start + i.val)) phi ⊆
                      ⋃ z ∈ active, harperShiftedPairPathCoreCell
                        (fun i ↦
                          Problem520.harperScheduledRelativeIntervalWidth
                            (start + i.val))
                        (fun i ↦ harperScheduledBivariateExpansionRadius
                          (start + i.val)) phi z ∧
                    (∀ z ∈ active, ∀ i,
                      let j := start + i.val
                      let delta :=
                        Problem520.harperScheduledRelativeIntervalWidth j
                      let h := harperScheduledBivariateExpansionRadius j
                      let a := ((z i).1 : Real) +
                        harperUnitPhaseRepresentative (phi i).1
                      let b := ((z i).2 : Real) +
                        harperUnitPhaseRepresentative (phi i).2
                      |a * harperShiftedLatticePeriod delta h| +
                          |b * harperShiftedLatticePeriod delta h| + 3 ≤
                        (1 / 16 : Real) *
                          Real.sqrt (((2 ^ j : Nat) : Real))) ∧
                    (⋃ z ∈ active, harperShiftedPairPathFullCell
                      (fun i ↦
                        Problem520.harperScheduledRelativeIntervalWidth
                          (start + i.val))
                      (fun i ↦ harperScheduledBivariateExpansionRadius
                        (start + i.val)) phi z) ⊆ G) →
                let delta : Fin n → Real := fun i ↦
                  Problem520.harperScheduledRelativeIntervalWidth
                    (start + i.val)
                let h : Fin n → Real := fun i ↦
                  harperScheduledBivariateExpansionRadius (start + i.val)
                let coreFraction : Fin n × Bool → Real := fun p ↦
                  delta p.1 /
                    harperShiftedLatticePeriod (delta p.1) (h p.1)
                let retention : Fin n → Real := fun i ↦
                  (1 - 2 / Real.sqrt
                    (Problem520.harperScheduledStrongComparisonFrequency
                      (start + i.val))) ^ (2 : Nat)
                let loss : Fin n → Real := fun i ↦
                  1 + 2 * Problem520.harperScheduledRelativeIntervalWidth
                    (start + i.val)
                ((∏ i, retention i) * (∏ p, coreFraction p)) *
                    (Measure.pi (fun i : Fin n ↦
                      harperRankinTwoHeightPrimeBlockVectorLaw y
                        (Problem520.harperScheduledPrimeBlock y
                          (start + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s)).real A ≤
                  (∏ i, loss i) *
                    (Measure.pi (fun i : Fin n ↦
                      candidateRankinMatchedGaussianLaw y
                        (Problem520.harperScheduledPrimeBlock y
                          (start + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s)).real G := by
  obtain ⟨J, hfinite⟩ :=
    candidate_exists_gap_rankinRelativeShiftedFiniteUnion_le
  refine ⟨J, ?_⟩
  intro V hV
  obtain ⟨gap, hfinite⟩ := hfinite V hV
  refine ⟨gap, ?_⟩
  intro shell start n y hstart hy hσ t ht s hs hsep A G hA hgeometry
  dsimp only
  let delta : Fin n → Real := fun i ↦
    Problem520.harperScheduledRelativeIntervalWidth (start + i.val)
  let h : Fin n → Real := fun i ↦
    harperScheduledBivariateExpansionRadius (start + i.val)
  let coreFraction : Fin n × Bool → Real := fun p ↦
    delta p.1 / harperShiftedLatticePeriod (delta p.1) (h p.1)
  let retention : Fin n → Real := fun i ↦
    (1 - 2 / Real.sqrt
      (Problem520.harperScheduledStrongComparisonFrequency
        (start + i.val))) ^ (2 : Nat)
  let loss : Fin n → Real := fun i ↦
    1 + 2 * Problem520.harperScheduledRelativeIntervalWidth
      (start + i.val)
  let rho : Fin n → Measure (Real × Real) := fun i ↦
    harperRankinTwoHeightPrimeBlockVectorLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s
  let nu : Fin n → Measure (Real × Real) := fun i ↦
    candidateRankinMatchedGaussianLaw y
      (Problem520.harperScheduledPrimeBlock y (start + i.val)) (4 * V / Real.log (y : ℝ)) hσ t s
  have hdelta (i : Fin n) : 0 ≤ delta i := by
    exact (Problem520.harperScheduledRelativeIntervalWidth_pos _).le
  have hh (i : Fin n) : 0 ≤ h i := by
    exact (harperScheduledBivariateExpansionRadius_pos _).le
  have hperiod (i : Fin n) :
      0 < harperShiftedLatticePeriod (delta i) (h i) := by
    dsimp only [delta, h, harperShiftedLatticePeriod]
    exact add_pos_of_pos_of_nonneg
      (Problem520.harperScheduledRelativeIntervalWidth_pos _)
      (mul_nonneg (by norm_num)
        (harperScheduledBivariateExpansionRadius_pos _).le)
  have hretention (i : Fin n) : 0 ≤ retention i := by
    dsimp only [retention]
    positivity
  have hretentionProd : 0 ≤ ∏ i, retention i :=
    Finset.prod_nonneg fun i _hi ↦ hretention i
  have hloss (i : Fin n) : 0 ≤ loss i := by
    dsimp only [loss]
    have hd := Problem520.harperScheduledRelativeIntervalWidth_pos
      (start + i.val)
    linarith
  have hlossProd : 0 ≤ ∏ i, loss i :=
    Finset.prod_nonneg fun i _hi ↦ hloss i
  obtain ⟨phi, hphase⟩ :=
    exists_pairPhase_measureReal_shiftedPathCoreSet_ge
      (Measure.pi rho) hA delta h hdelta hh hperiod
  obtain ⟨active, hcover, hmoderate, hfull⟩ := hgeometry phi
  have hselected :
      (Measure.pi rho).real
          (A ∩ harperShiftedPairPathCoreSet delta h phi) ≤
        (Measure.pi rho).real
          (⋃ z ∈ active,
            harperShiftedPairPathCoreCell delta h phi z) :=
    measureReal_mono hcover (measure_ne_top _ _)
  have hcompare :=
    hfinite shell start n y hstart hy hσ t ht s hs hsep phi active hmoderate
  change
    ((∏ i, retention i) * (∏ p, coreFraction p)) *
        (Measure.pi rho).real A ≤
      (∏ i, loss i) * (Measure.pi nu).real G
  calc
    ((∏ i, retention i) * (∏ p, coreFraction p)) *
          (Measure.pi rho).real A =
        (∏ i, retention i) *
          ((∏ p, coreFraction p) * (Measure.pi rho).real A) := by ring
    _ ≤ (∏ i, retention i) *
          (Measure.pi rho).real
            (A ∩ harperShiftedPairPathCoreSet delta h phi) := by
      exact mul_le_mul_of_nonneg_left hphase hretentionProd
    _ ≤ (∏ i, retention i) *
          (Measure.pi rho).real
            (⋃ z ∈ active,
              harperShiftedPairPathCoreCell delta h phi z) := by
      exact mul_le_mul_of_nonneg_left hselected hretentionProd
    _ ≤ (∏ i, loss i) *
          (Measure.pi nu).real
            (⋃ z ∈ active,
              harperShiftedPairPathFullCell delta h phi z) := by
      simpa only [rho, nu, delta, h, retention, loss] using hcompare
    _ ≤ (∏ i, loss i) * (Measure.pi nu).real G := by
      exact mul_le_mul_of_nonneg_left
        (measureReal_mono hfull (measure_ne_top _ _)) hlossProd


end Erdos.Problem1144

end
