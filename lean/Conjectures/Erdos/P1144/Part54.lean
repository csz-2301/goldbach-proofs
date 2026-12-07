import Conjectures.Erdos.P1144.Part53
import Conjectures.Erdos.P1144.Part52
import Conjectures.Erdos.P1144.Part45
import Conjectures.Erdos.P1144.Part48
import Conjectures.Erdos.P1144.Part49
import Conjectures.Erdos.P1144.Part51

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceScheduledRetainedLinearTransfer.lean.
section

open MeasureTheory Set Filter
open scoped Topology

namespace Erdos.Problem1144
noncomputable section





theorem candidate_exists_scheduledRetained_white_crossing_linear_grid :
    ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ α β : ℝ,
      α ≤ β → β < 4 / 3 → ∀ (s : Finset ℕ) (η : s → Bool)
      (ε : ℝ), 0 < ε → ∀ᶠ T : ℝ in atTop,
      ∀ n : ℕ, 1 / ε ≤ (n : ℝ) → (n : ℝ) ≤ T → ∀ u : Fin n → ℝ,
      (∀ i, u i ∈ Icc (α * T) (β * T)) →
      ∀ selector : Omega → Finset (Fin n),
        (∀ i, MeasurableSet {ω | i ∈ selector ω}) → ∀ K : ℝ,
      (∫ ω, candidateCovarianceScheduledRetainedCrossing J β u T selector
        (K + Real.log (Real.log T) ^ 3 + T ^ (-(1 : ℝ) / 2)) ω
        ∂candidateCylinderLaw s η) ≤
      (∫ ω, candidateComparisonWhiteCrossing true u T selector K ω
        ∂candidateCylinderLaw s η) + ε := by
  obtain ⟨J₀, herr⟩ := candidate_exists_scheduledRetainedError_decay
  obtain ⟨C, hC, hperron⟩ := candidate_exists_topEulerBandWhiteTotalError_bound
  refine ⟨J₀, ?_⟩
  intro J hJ α β hαβ hβ s η ε hε
  let d := mu.real (candidateCylinder s η)
  let E := fun T => ∫ ω, candidateCovarianceScheduledRetainedError J T ω ∂mu
  let mesh := fun T => (candidateCylinderLaw s η).real
    (candidateCovarianceCommonMeshEvent (candidateCovarianceScheduleStart J T)
      (candidateCovarianceScheduleLength J T) (candidateCovarianceScheduleHeight T)
      (Real.log T))ᶜ
  have hd : 0 < d := ENNReal.toReal_pos (mu_candidateCylinder_ne_zero s η) (measure_ne_top _ _)
  have he : Tendsto (fun T => 8 * Real.log T * E T /
      (d * Real.log (Real.log T) ^ 6)) atTop (𝓝 0) := by
    have hh := (herr J hJ).2.const_mul (8 / d)
    simp only [mul_zero] at hh
    convert hh using 1
    funext T
    dsimp only [E]
    ring
  have hp : Tendsto (fun T : ℝ => C / (d * T)) atTop (𝓝 0) := by
    have hh : Tendsto (fun T : ℝ => (C / d) / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [div_div] using hh
  have hmesh : Tendsto mesh atTop (𝓝 0) :=
    candidate_cylinder_scheduledCommonMesh_failure_tendsto_zero J s η
  have hl := (hmesh.add he).add hp
  simp only [add_zero] at hl
  have hε2 : 0 < ε / 2 := by positivity
  filter_upwards [hl.eventually (gt_mem_nhds hε2),
    candidate_eventually_covarianceSchedule_height_le_cubic J,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_gt_atTop 0,
    eventually_ge_atTop (Real.log (Problem520.harperBlockEndpoint 0 : ℝ)),
    eventually_ge_atTop (2 : ℝ)] with T hsmall hH hlog hTbase hT2
  intro n hnlow hn u hpoints selector hselector K
  have hn0R : (0 : ℝ) < n := (one_div_pos.mpr hε).trans_le hnlow
  have hn0 : 0 < n := by exact_mod_cast hn0R
  letI : NeZero n := ⟨by omega⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hT : 0 < T := by linarith
  have hs : 0 < Real.log (Real.log T) := hlog
  have hEn : 0 ≤ E T := integral_nonneg fun ω =>
    candidate_retainedError_nonneg _ _ _ _ _ _ hT.le _ ω
  have hu (i : Fin n) : u i ≤ β * T := (hpoints i).2
  have hu2 (i : Fin n) : u i ≤ 3 / 2 * T :=
    (hu i).trans (mul_le_mul_of_nonneg_right (by linarith : β ≤ 3 / 2) hT.le)
  have hy (i : Fin n) : ⌊Real.exp (u i - T)⌋₊ ≤ candidateEulerTopCutoff T :=
    candidateEulerTopCutoff_covers_prefix hTbase (hu2 i)
  have hlogn : Real.log (2 * (n : ℝ)) ≤ 2 * Real.log T := by
    have hh := Real.log_le_log (by positivity : 0 < 2 * (n : ℝ))
      (mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 2))
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hT.ne'] at hh
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hT2
    linarith
  have hscreen : 4 * Real.log (2 * (n : ℝ)) * E T /
      (d * (Real.log (Real.log T) ^ 3) ^ 2) ≤
      8 * Real.log T * E T / (d * Real.log (Real.log T) ^ 6) := by
    rw [show (Real.log (Real.log T) ^ 3) ^ 2 = Real.log (Real.log T) ^ 6 by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlogn (by norm_num : (0 : ℝ) ≤ 4)) hEn
    exact hh.trans_eq (by ring)
  have htotal := hperron u T (T ^ 3) (β * T) hTbase (pow_pos hT _) hu2 hu
  simp only [Fintype.card_fin] at htotal
  have hgap : (T ^ (-(1 : ℝ) / 2)) ^ 2 = T⁻¹ := by
    rw [← Real.rpow_natCast (T ^ (-(1 : ℝ) / 2)) 2, ← Real.rpow_mul hT.le]
    norm_num [Real.rpow_neg_one]
  have hperronBound : (∫ ω, candidateEulerBandWhiteTotalError (candidateEulerTopCutoff T)
      u (T ^ 3) T (β * T) ω ∂mu) / (d * (T ^ (-(1 : ℝ) / 2)) ^ 2) ≤ C / (d * T) := by
    rw [hgap]
    calc
      _ ≤ (C * (n : ℝ) / T ^ 3) / (d * T⁻¹) :=
        div_le_div_of_nonneg_right htotal (by positivity)
      _ = C * (n : ℝ) / (d * T ^ 2) := by field_simp
      _ ≤ C * T / (d * T ^ 2) := by gcongr
      _ = C / (d * T) := by field_simp
  have hresidual : 1 / (2 * (n : ℝ)) ≤ ε / 2 := by
    have hh := (div_le_iff₀ hε).mp hnlow
    apply (div_le_iff₀ (by positivity : 0 < 2 * (n : ℝ))).mpr
    nlinarith
  have hb := candidate_retainedEuler_white_selected_crossing_le s η
    (candidateEulerTopCutoff T) (candidateCovarianceScheduleStart J T)
    (candidateCovarianceScheduleLength J T) (candidateCovarianceScheduleDepth T)
    (candidateCovarianceScheduleHeight T) (Real.log T) (candidateCovarianceScheduleSelected J T)
    u hH (pow_pos hT 3) hT (β * T) hu hy selector hselector K
    (pow_pos hs 3) (Real.rpow_pos_of_pos hT (-(1 : ℝ) / 2))
  simp only [Fintype.card_fin] at hb
  change (∫ ω, candidateCovarianceScheduledRetainedCrossing J β u T selector
    (K + Real.log (Real.log T) ^ 3 + T ^ (-(1 : ℝ) / 2)) ω ∂candidateCylinderLaw s η) ≤
    (∫ ω, candidateComparisonWhiteCrossing true u T selector K ω ∂candidateCylinderLaw s η) +
    mesh T + 4 * Real.log (2 * (n : ℝ)) * E T / (d * (Real.log (Real.log T) ^ 3) ^ 2) +
    1 / (2 * (n : ℝ)) + (∫ ω, candidateEulerBandWhiteTotalError (candidateEulerTopCutoff T)
      u (T ^ 3) T (β * T) ω ∂mu) / (d * (T ^ (-(1 : ℝ) / 2)) ^ 2) at hb
  change mesh T + 8 * Real.log T * E T / (d * Real.log (Real.log T) ^ 6) +
    C / (d * T) < ε / 2 at hsmall
  linarith

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceRetainedCrossing.lean.
section

open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section



theorem candidate_retainedWhiteKernel_filtered_degree_le
    (start stop a depth M : ℕ) (W d : ℝ) {T B θ b v : ℝ}
    (hT : 0 < T) (hTB : T ≤ B) (hθ : 0 < θ) (hθv : θ ≤ v / 2)
    (Ngrid k degree : ℕ) (hb : b ≤ degree) {ω : Omega}
    (hω : ω ∈ candidateCovarianceDegreeControlEvent start stop a W
      ((1 / 2 : ℝ) ^ (depth + 1)) M T B d k Ngrid ((2 * Real.pi) ^ 2 * θ) b)
    (origin : ℝ) (J : Finset (Fin Ngrid)) (i : Fin Ngrid) :
    let u := fun j : Fin Ngrid => origin + j * (2 * Real.pi)
    let C := candidateWeightedGram volume
      (fun j => candidateEulerScreenWhiteKernel (Problem520.harperBlockEndpoint stop) ω
        (candidateCovarianceRetainedFrequencySet start (stop - start) depth M W
          (Finset.Icc (a - start) (stop - start)) ω) T B (u j)) (fun _ => 1)
    (J.filter fun j => j ≠ i ∧ v / 2 < |C i j|).card ≤ degree := by
  classical
  dsimp only
  let u := fun j : Fin Ngrid => origin + j * (2 * Real.pi)
  let f := fun x => candidateEulerScreenWhiteKernel (Problem520.harperBlockEndpoint stop) ω
    (candidateCovarianceRetainedFrequencySet start (stop - start) depth M W
      (Finset.Icc (a - start) (stop - start)) ω) T B x
  have hraw := candidate_retainedWhiteKernel_bad_degree_le_of_control start stop a depth M W d
    hT hTB hθ Ngrid k hω (u i) origin
  have hcard : (J.filter fun j => j ≠ i ∧ v / 2 < |∫ r, f (u i) r * f (u j) r|).card ≤
      ((Finset.range Ngrid).filter fun j : ℕ => θ ≤ |∫ r, f (u i) r *
        f (origin + j * (2 * Real.pi)) r|).card := by
    apply Finset.card_le_card_of_injOn Fin.val
    · intro j hj
      have hj' := (Finset.mem_filter.mp hj).2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, hθv.trans hj'.le⟩
    · intro j _ l _ h
      exact Fin.ext h
  have hnat : ((Finset.range Ngrid).filter fun j : ℕ => θ ≤ |∫ r, f (u i) r *
      f (origin + j * (2 * Real.pi)) r|).card ≤ degree := by
    exact_mod_cast hraw.trans hb
  simpa only [candidateWeightedGram, one_mul, f, u] using hcard.trans hnat




theorem candidate_retainedEuler_crossing_ge_quarter_of_control
    (Q : Measure Omega) [IsProbabilityMeasure Q]
    (start stop a depth M : ℕ) (W d : ℝ) {T B θ b v K : ℝ}
    (hT : 0 < T) (hTB : T ≤ B) (hθ : 0 < θ) (hv : 0 < v) (hθv : θ ≤ v / 2)
    (hK : 0 ≤ K) (Ngrid k degree : ℕ) (hb : b ≤ degree) (origin : ℝ)
    (J : Omega → Finset (Fin Ngrid)) (hJ : ∀ i, MeasurableSet {ω | i ∈ J ω})
    (G : Set Omega) (hG : MeasurableSet G)
    (hcontrol : ∀ ω ∈ G, ω ∈ candidateCovarianceDegreeControlEvent start stop a W
      ((1 / 2 : ℝ) ^ (depth + 1)) M T B d k Ngrid ((2 * Real.pi) ^ 2 * θ) b)
    (hdiag : ∀ ω ∈ G, ∀ i ∈ J ω, v ≤ ∫ r,
      (candidateEulerScreenWhiteKernel (Problem520.harperBlockEndpoint stop) ω
        (candidateCovarianceRetainedFrequencySet start (stop - start) depth M W
          (Finset.Icc (a - start) (stop - start)) ω) T B
        (origin + i * (2 * Real.pi)) r) ^ 2)
    (hsize : ∀ ω ∈ G, Real.log 2 ≤ ((J ω).card : ℝ) / (degree + 1) *
      gaussianPDFReal 0 1 (Real.sqrt 2 * (K / Real.sqrt v) + 1)) :
    Q.real G / 4 ≤ ∫ ω, candidateRetainedEulerWhiteCrossing
      (Problem520.harperBlockEndpoint stop) start (stop - start) depth M W
      (Finset.Icc (a - start) (stop - start))
      (fun i : Fin Ngrid => origin + i * (2 * Real.pi)) T B J K ω ∂Q := by
  let S := candidateCovarianceRetainedFrequencySet start (stop - start) depth M W
    (Finset.Icc (a - start) (stop - start))
  let f := fun (i : Fin Ngrid) ω => candidateEulerScreenWhiteKernel
    (Problem520.harperBlockEndpoint stop) ω (S ω) T B (origin + i * (2 * Real.pi))
  have hf (i : Fin Ngrid) : Measurable (Function.uncurry (f i)) :=
    candidate_measurable_eulerScreenWhiteKernel_joint _ S
      (candidate_measurableSet_retainedFrequencyGraph _ _ _ _ _ _) T B _
  have hf2 (ω : Omega) (i : Fin Ngrid) : MemLp (f i ω) 2 :=
    candidate_memLp_eulerScreenWhiteKernel _ ω
      (candidate_measurableSet_retainedFrequencySet _ _ _ _ _ _ ω) M
      (candidate_retainedFrequencySet_subset_band _ _ _ _ _ _ ω le_rfl) B _ hT
  let C := fun ω => candidateWeightedGram volume (fun i => f i ω) (fun _ => 1)
  have hpos (ω : Omega) : (C ω).PosSemidef := candidateWeightedGram_posSemidef _ _ _
    (fun i j => by simp only [one_mul]; exact (hf2 ω i).integrable_mul (hf2 ω j))
    (ae_of_all _ fun _ => Or.inl zero_le_one)
  apply candidate_integral_gaussian_selected_ge_quarter_of_bad_degree Q C
    (candidate_measurable_random_gram volume f hf) hpos J hJ G hG
    (fun _ => degree) (fun _ => v) hK (fun _ _ => hv)
  · intro ω hω i hi
    simpa only [C, candidateWeightedGram, one_mul, ← sq, f, S] using hdiag ω hω i hi
  · intro ω hω i _
    exact candidate_retainedWhiteKernel_filtered_degree_le start stop a depth M W d hT hTB hθ hθv
      Ngrid k degree hb (hcontrol ω hω) origin (J ω) i
  · exact hsize

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceScheduledGridLower.lean.
section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Erdos.Problem1144
noncomputable section




theorem candidate_eventually_grid_gaussian_size {v : ℝ} (hv : 0 < v)
    (A : ℝ) (ℓ : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∀ c : ℝ, 2 * T ^ ((9 : ℝ) / 10) ≤ c →
      Real.log 2 ≤ c / (⌊T ^ ((4 : ℝ) / 5)⌋₊ + 1 : ℝ) *
        gaussianPDFReal 0 1 (Real.sqrt 2 *
          ((A * Real.log (1 + Real.log T) ^ ℓ) /
            Real.sqrt ((v * (1 + Real.log T) ^ (-(1 : ℝ) / 2)) / 4)) + 1) := by
  have hg := (candidate_tendsto_polynomialSize_gaussianPDF_loglog_threshold
    (v := v / 4) (γ := (1 : ℝ) / 10) (by positivity) (by norm_num) A ℓ).eventually_ge_atTop
      (Real.log 2)
  filter_upwards [hg, eventually_ge_atTop (1 : ℝ)] with T hg hT1
  intro c hc
  have hT : 0 < T := by linarith
  have hf := Nat.floor_le (Real.rpow_nonneg hT.le ((4 : ℝ) / 5))
  have hp : 1 ≤ T ^ ((4 : ℝ) / 5) := Real.one_le_rpow hT1 (by norm_num)
  have hd : (⌊T ^ ((4 : ℝ) / 5)⌋₊ : ℝ) + 1 ≤ 2 * T ^ ((4 : ℝ) / 5) := by linarith
  have hsize : T ^ ((1 : ℝ) / 10) ≤ c / (⌊T ^ ((4 : ℝ) / 5)⌋₊ + 1 : ℝ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ T ^ ((1 : ℝ) / 10) * (2 * T ^ ((4 : ℝ) / 5)) :=
        mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hT.le _)
      _ = 2 * T ^ ((9 : ℝ) / 10) := by
        rw [show (9 : ℝ) / 10 = 1 / 10 + 4 / 5 by norm_num, Real.rpow_add hT]
        ring
      _ ≤ c := hc
  have hh := hg.trans (mul_le_mul_of_nonneg_right hsize (gaussianPDFReal_nonneg _ _ _))
  simpa only [show v / 4 * (1 + Real.log T) ^ (-(1 : ℝ) / 2) =
    (v * (1 + Real.log T) ^ (-(1 : ℝ) / 2)) / 4 by ring] using hh




theorem candidate_scheduledGrid_retained_crossing_lower
    (Q : Measure Omega) [IsProbabilityMeasure Q]
    (J : ℕ) (β T : ℝ) (n : ℕ) (origin : ℝ)
    (selector : Omega → Finset (Fin n))
    (hselector : ∀ i, MeasurableSet {ω | i ∈ selector ω})
    {v K : ℝ} (hT : 1 < T) (hβ : 1 ≤ β) (hv : 0 < v) (hK : 0 ≤ K)
    (horder : candidateCovarianceScheduleStart J T ≤ candidateEulerTopIndex T)
    (hθ : Real.log T ^ (-(3 : ℝ) / 5) ≤ v / 2)
    (hdegree : T ^ ((4 : ℝ) / 5) / 2 ≤ (⌊T ^ ((4 : ℝ) / 5)⌋₊ : ℝ))
    (hsize : ∀ ω, Real.log 2 ≤ (selector ω).card /
      (⌊T ^ ((4 : ℝ) / 5)⌋₊ + 1 : ℝ) *
        gaussianPDFReal 0 1 (Real.sqrt 2 * (K / Real.sqrt v) + 1)) :
    let u := fun i : Fin n => origin + i * (2 * Real.pi)
    (Q.real (candidateCovarianceScheduledRetainedVarianceFloor J β u T v) -
      Q.real (candidateCovarianceScheduledGridDegreeControl J β T n)ᶜ) / 4 ≤
      ∫ ω, candidateCovarianceScheduledRetainedCrossing J β u T selector K ω ∂Q := by
  let u := fun i : Fin n => origin + i * (2 * Real.pi)
  let V := candidateCovarianceScheduledRetainedVarianceFloor J β u T v
  let D := candidateCovarianceScheduledGridDegreeControl J β T n
  have hV : MeasurableSet V := candidate_measurableSet_retainedWhiteVarianceFloor
    _ _ _ _ _ _ _ _ _ _ _
  have hD : MeasurableSet D := candidate_measurableSet_scheduledGridDegreeControl
    J β T n horder
  have hp : Q.real V ≤ Q.real (V ∩ D) + Q.real Dᶜ := by
    apply (measureReal_mono (μ := Q) (show V ⊆ (V ∩ D) ∪ Dᶜ from ?_)).trans
      (measureReal_union_le _ _)
    intro ω hω
    by_cases h : ω ∈ D
    · exact Or.inl ⟨hω, h⟩
    · exact Or.inr h
  have hTp : 0 < T := by linarith
  have hTB : T ≤ β * T := by nlinarith [mul_le_mul_of_nonneg_right hβ hTp.le]
  have hq : 0 < Real.log T := Real.log_pos hT
  have hh := candidate_retainedEuler_crossing_ge_quarter_of_control Q
    (candidateCovarianceScheduleStart J T) (candidateEulerTopIndex T)
    (candidateCovarianceScheduleStrong J T) (candidateCovarianceScheduleDepth T)
    (candidateCovarianceScheduleHeight T) (Real.log T) (candidateCovarianceScheduleWidth T)
    hTp hTB (by positivity : 0 < Real.log T ^ (-(3 : ℝ) / 5)) hv hθ hK
    n (candidateCovarianceScheduleOrder T) ⌊T ^ ((4 : ℝ) / 5)⌋₊ hdegree origin
    selector hselector (V ∩ D) (hV.inter hD)
    (fun _ h => h.2) (fun ω hω i _ => by
      have hi := hω.1 i
      simpa only [V, candidateCovarianceScheduledRetainedVarianceFloor,
        candidateRetainedWhiteVarianceFloor, candidateWeightedGram, one_mul, ← sq,
        candidateEulerTopCutoff, candidateCovarianceScheduleSelected,
        candidateCovarianceScheduleStrong, Nat.add_sub_cancel_left,
        candidateCovarianceScheduleLength, u] using hi) (fun ω _ => hsize ω)
  have hh' : Q.real (V ∩ D) / 4 ≤
        ∫ ω, candidateCovarianceScheduledRetainedCrossing J β u T selector K ω ∂Q := by
    simpa only [candidateCovarianceScheduledRetainedCrossing,
      candidateEulerTopCutoff, candidateCovarianceScheduleSelected,
      candidateCovarianceScheduleStrong, Nat.add_sub_cancel_left,
      candidateCovarianceScheduleLength, u] using hh
  change (Q.real V - Q.real Dᶜ) / 4 ≤ _
  linarith

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateGaussianWhiteGridLower.lean.
section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Erdos.Problem1144
noncomputable section

private theorem retained_crossing_integrable {n : ℕ}
    (Q : Measure Omega) [IsProbabilityMeasure Q] (J : ℕ) (β : ℝ) (u : Fin n → ℝ)
    {T : ℝ} (hT : 0 < T) (selector : Omega → Finset (Fin n))
    (hs : ∀ i, MeasurableSet {ω | i ∈ selector ω}) (K : ℝ) :
    Integrable (candidateCovarianceScheduledRetainedCrossing J β u T selector K) Q := by
  let S := candidateCovarianceRetainedFrequencySet
    (candidateCovarianceScheduleStart J T) (candidateCovarianceScheduleLength J T)
    (candidateCovarianceScheduleDepth T) (candidateCovarianceScheduleHeight T)
    (Real.log T) (candidateCovarianceScheduleSelected J T)
  let f := fun (i : Fin n) ω => candidateEulerScreenWhiteKernel
    (candidateEulerTopCutoff T) ω (S ω) T (β * T) (u i)
  have hm (i : Fin n) : Measurable (Function.uncurry (f i)) :=
    candidate_measurable_eulerScreenWhiteKernel_joint _ S
      (candidate_measurableSet_retainedFrequencyGraph _ _ _ _ _ _) _ _ _
  have h2 (ω : Omega) (i : Fin n) : MemLp (f i ω) 2 :=
    candidate_memLp_eulerScreenWhiteKernel _ ω
      (candidate_measurableSet_retainedFrequencySet _ _ _ _ _ _ ω)
      (candidateCovarianceScheduleHeight T)
      (candidate_retainedFrequencySet_subset_band _ _ _ _ _ _ ω le_rfl) _ _ hT
  exact candidate_integrable_gaussian_selected_probability Q
    (candidate_measurable_random_gram volume f hm)
    (fun ω => candidateWeightedGram_posSemidef volume (fun i => f i ω) (fun _ => 1)
      (fun i j => by simp only [one_mul]; exact (h2 ω i).integrable_mul (h2 ω j))
      (ae_of_all _ fun _ => Or.inl zero_le_one)) selector hs K

private theorem retained_crossing_antitone {n : ℕ}
    (Q : Measure Omega) [IsProbabilityMeasure Q] (J : ℕ) (β : ℝ) (u : Fin n → ℝ)
    {T : ℝ} (hT : 0 < T) (selector : Omega → Finset (Fin n))
    (hs : ∀ i, MeasurableSet {ω | i ∈ selector ω}) {K L : ℝ} (hKL : K ≤ L) :
    (∫ ω, candidateCovarianceScheduledRetainedCrossing J β u T selector L ω ∂Q) ≤
      ∫ ω, candidateCovarianceScheduledRetainedCrossing J β u T selector K ω ∂Q := by
  apply integral_mono (retained_crossing_integrable Q J β u hT selector hs L)
    (retained_crossing_integrable Q J β u hT selector hs K)
  intro ω
  exact measureReal_mono fun _ ⟨i, hi, hx⟩ => ⟨i, hi, hKL.trans_lt hx⟩





theorem candidate_exists_squarefreeWhite_linear_grid_crossing :
    ∃ p : ℝ, 0 < p ∧ ∀ α β : ℝ, 1 < α → α ≤ β → β < 4 / 3 →
      ∀ (s : Finset ℕ) (η : s → Bool) (A : ℝ), 0 ≤ A → ∀ ℓ : ℕ,
      ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ T → ∀ origin : ℝ,
      (∀ i : Fin n, origin + i * (2 * Real.pi) ∈ Icc (α * T) (β * T)) →
      ∀ selector : Omega → Finset (Fin n),
      (∀ i, MeasurableSet {ω | i ∈ selector ω}) →
      (∀ ω, 2 * T ^ ((9 : ℝ) / 10) ≤ (selector ω).card) →
      p ≤ ∫ ω, candidateComparisonWhiteCrossing true
        (fun i : Fin n => origin + i * (2 * Real.pi)) T selector
        (A * Real.log (1 + Real.log T) ^ ℓ) ω ∂candidateCylinderLaw s η := by
  obtain ⟨δ, hδ, JV, hvar⟩ :=
    candidate_exists_scheduledRetainedVariance_probability_linear_grid
  obtain ⟨JD, hdeg⟩ := candidate_exists_scheduledGridDegreeControl_uniform_failure
  obtain ⟨JC, hcomp⟩ := candidate_exists_scheduledRetained_white_crossing_linear_grid
  let J := max JV (max JD JC)
  have hJV : JV ≤ J := le_max_left _ _
  have hJD : JD ≤ J := (le_max_left _ _).trans (le_max_right _ _)
  have hJC : JC ≤ J := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨δ / 16, by positivity, ?_⟩
  intro α β hα hαβ hβ s η A hA ℓ
  obtain ⟨v, hv, hvar⟩ := hvar J hJV α β hα hαβ hβ s η
  have hβ1 : 1 ≤ β := hα.le.trans hαβ
  have hnlarge := ((tendsto_rpow_atTop (by norm_num : 0 < (9 : ℝ) / 10)).const_mul_atTop
    (by norm_num : (0 : ℝ) < 2)).eventually_ge_atTop (1 / (δ / 16))
  filter_upwards [hvar (δ / 4) (by positivity),
    hdeg J hJD β hβ1 s η (δ / 4) (by positivity),
    hcomp J hJC α β hαβ hβ s η (δ / 16) (by positivity),
    candidate_eventually_grid_gaussian_size hv (A + 2) (max ℓ 3),
    candidate_eventually_covarianceThreshold_le_retained_half_variance hv,
    candidate_eventually_covarianceSchedule_degreeBudget_le_floor,
    candidate_eventually_covarianceSchedule_room J 0,
    candidate_eventually_loglog_threshold_add_comparison_margins_le hA ℓ,
    hnlarge, eventually_gt_atTop (1 : ℝ)]
    with T hvarT hdegT hcompT hsizeT hθ hdegree horder hmargin hnlarge hT
  intro n hn origin hpoints selector hselector hcard
  let u := fun i : Fin n => origin + i * (2 * Real.pi)
  let K := A * Real.log (1 + Real.log T) ^ ℓ
  let L := (A + 2) * Real.log (1 + Real.log T) ^ (max ℓ 3)
  have hT0 : 0 < T := by linarith
  have hq : 0 < Real.log T := Real.log_pos hT
  have hlog : 0 ≤ Real.log (1 + Real.log T) := Real.log_nonneg (by linarith)
  have hvT : 0 < (v * (1 + Real.log T) ^ (-(1 : ℝ) / 2)) / 4 := by positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hlow := candidate_scheduledGrid_retained_crossing_lower (candidateCylinderLaw s η)
    J β T n origin selector hselector hT hβ1 hvT hL
    (by simpa using horder) (by convert hθ using 1 <;> ring) hdegree
    (fun ω => hsizeT (selector ω).card (hcard ω))
  have hvprob := hvarT n hn u hpoints
  have hdprob := hdegT n hn
  have hret : δ / 8 ≤
      ∫ ω, candidateCovarianceScheduledRetainedCrossing J β u T selector L ω
        ∂candidateCylinderLaw s η := by
    change (_ - _) / 4 ≤
      ∫ ω, candidateCovarianceScheduledRetainedCrossing J β u T selector L ω
        ∂candidateCylinderLaw s η at hlow
    linarith
  have hnlow : 1 / (δ / 16) ≤ (n : ℝ) := by
    have hc : ((selector (fun _ => false)).card : ℝ) ≤ n := by
      have hh : (selector (fun _ => false)).card ≤ n := by
        simpa only [Fintype.card_fin] using
          (Finset.card_le_univ (s := selector (fun _ => false)))
      exact_mod_cast hh
    exact hnlarge.trans ((hcard (fun _ => false)).trans hc)
  have htransfer := hcompT n hnlow hn u hpoints selector hselector K
  have hm := retained_crossing_antitone (candidateCylinderLaw s η) J β u hT0
    selector hselector hmargin
  change (∫ ω, candidateCovarianceScheduledRetainedCrossing J β u T selector L ω
      ∂candidateCylinderLaw s η) ≤
    ∫ ω, candidateCovarianceScheduledRetainedCrossing J β u T selector
      (K + Real.log (Real.log T) ^ 3 + T ^ (-(1 : ℝ) / 2)) ω
      ∂candidateCylinderLaw s η at hm
  change δ / 16 ≤ ∫ ω, candidateComparisonWhiteCrossing true u T selector K ω
    ∂candidateCylinderLaw s η
  linarith

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateStationarySquarefreeLower.lean.
section

open Filter MeasureTheory Set
open scoped Topology

namespace Erdos.Problem1144




theorem candidate_exists_stationary_squarefree_selected_lower :
    ∃ p : ℝ, 0 < p ∧ ∀ α β κ ρ C : ℝ,
      1 < α → α < β → β < 4 / 3 → 0 < κ → 0 < ρ → ρ ≤ 1 → 0 < C →
      ∀ (s : Finset ℕ) (η : s → Bool) (K : ℝ), 0 ≤ K →
      ∀ᶠ T : ℝ in atTop,
      ∀ F : Omega → Fin (candidateScheduleM κ T) → ℝ,
      (∀ i, Measurable fun ω => F ω i) → ∀ b : ℝ,
      p ≤ ∫ ω, candidateComparisonWhiteCrossing true
        (fun i : Fin (candidateScheduleM κ T) =>
          α * candidateScheduleWhiteTime κ T + i * (2 * Real.pi))
        (candidateScheduleWhiteTime κ T) (candidateRetainedIndices F b ρ)
        (candidateStationaryWhiteTransferThreshold C κ β T K) ω
        ∂candidateCylinderLaw s η := by
  obtain ⟨p, hp, hwhite⟩ := candidate_exists_squarefreeWhite_linear_grid_crossing
  refine ⟨p, hp, ?_⟩
  intro α β κ ρ C hα hαβ hβ hκ hρ hρ1 hC s η K hK
  have hβ0 : 0 < β := (by linarith : 0 < α).trans hαβ
  obtain ⟨A, hA, hthreshold⟩ :=
    candidate_eventually_stationary_white_threshold_le_loglog_power hC hκ hβ0 hK
  have hVt := candidateScheduleWhiteTime_tendsto hκ
  have hlower := hVt.eventually
    (hwhite α β hα hαβ.le hβ s η (A * 2 ^ 8) (by positivity) 8)
  filter_upwards [hlower, hthreshold,
    candidateScheduleWhiteTime_eventually_log_scale_comparison hκ,
    candidateScheduleM_eventually_le_whiteTime hκ,
    candidateSchedule_translated_grid_mem_whiteTime_window hκ hαβ,
    candidateSchedule_retained_card_ge_whiteTime_rpow hκ hρ hρ1,
    hVt.eventually_gt_atTop 1, eventually_ge_atTop (1 : ℝ)]
    with T hlow hthreshold hlogs hM hgrid hcard hV hT
  intro F hF b
  let V := candidateScheduleWhiteTime κ T
  let u := fun i : Fin (candidateScheduleM κ T) => α * V + i * (2 * Real.pi)
  let selector := candidateRetainedIndices F b ρ
  have hs : ∀ i, MeasurableSet {ω | i ∈ selector ω} :=
    measurableSet_mem_candidateRetainedIndices F hF b ρ
  have hmass := hlow (candidateScheduleM κ T) hM (α * V) hgrid selector hs
    (hcard F b)
  have hlogT : 0 ≤ Real.log (1 + Real.log T) :=
    Real.log_nonneg (by linarith [Real.log_nonneg hT])
  have hbound : candidateStationaryWhiteTransferThreshold C κ β T K ≤
      (A * 2 ^ 8) * Real.log (1 + Real.log V) ^ 8 := by
    apply hthreshold.trans
    calc
      _ ≤ A * (2 * Real.log (1 + Real.log V)) ^ 8 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogT hlogs.1 8) hA.le
      _ = _ := by rw [mul_pow]; ring
  have hm := candidate_integral_comparisonWhiteCrossing_antitone
    (candidateCylinderLaw s η) true u (by dsimp only [V]; linarith : 0 < V)
    selector hs hbound
  exact hmass.trans hm

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateScheduledCompleteWhite.lean.
section

open Filter MeasureTheory Set
open scoped Topology

namespace Erdos.Problem1144




theorem candidate_exists_scheduled_completeWhite_crossing :
    ∃ p : ℝ, 0 < p ∧ ∀ α β κ ρ : ℝ,
      1 < α → α < β → β < 4 / 3 → 0 < κ → 0 < ρ → ρ ≤ 1 →
      2 < (α - 1) * κ →
      ∀ (s : Finset ℕ) (η : s → Bool) (b K ε : ℝ), 0 < K → 0 < ε →
      ∀ᶠ T : ℝ in atTop, ∀ k < candidateScheduleN α β κ T,
        ∀ shift ∈ Ioc (0 : ℝ) (2 * Real.pi),
        p - ε ≤ ∫ ω, candidateComparisonWhiteCrossing false
          (fun i : Fin (candidateScheduleM κ T) => candidateSchedulePoint α κ T k i shift)
          T (candidateRetainedIndices
            (fun ω (i : Fin (candidateScheduleM κ T)) =>
              harperCandidateLogOld ω (candidateScheduleX T)
                (candidateSchedulePoint α κ T k i shift)) b ρ) K ω
          ∂candidateCylinderLaw s η := by
  obtain ⟨p, hp, hsf⟩ := candidate_exists_stationary_squarefree_selected_lower
  obtain ⟨C, hC, hcompare⟩ := candidate_exists_integral_squarefree_complete_white_comparison
  refine ⟨p / 8, by positivity, ?_⟩
  intro α β κ ρ hα hαβ hβ hκ hρ hρ1 hgap s η b K ε hK hε
  have hβ0 : 0 < β := by linarith
  filter_upwards [hsf α β κ ρ C hα hαβ hβ hκ hρ hρ1 hC s η K hK.le,
    hcompare κ β hκ hβ0,
    candidate_eventually_squarefreeHighCovariance_tail_lt s η hκ
      (by norm_num : (0 : ℝ) < 1) hε,
    candidate_eventually_stationaryExtension_tail_lt s η
      (by linarith : 0 ≤ α - 1) hκ hgap (by norm_num : (0 : ℝ) < 1) hε,
    candidateSchedule_eventually_block_white_geometry hκ hαβ,
    (candidateScheduleM_tendsto hκ).eventually_gt_atTop 0]
    with T hsfT hcompareT hhighT hextT hgeometry hM
  intro k hk shift hshift
  let u := fun i : Fin (candidateScheduleM κ T) => candidateSchedulePoint α κ T k i shift
  let v := fun i : Fin (candidateScheduleM κ T) =>
    α * candidateScheduleWhiteTime κ T + i * (2 * Real.pi)
  let t0 := α * T + (k : ℝ) * candidateScheduleL κ T + shift
  let F := fun ω (i : Fin (candidateScheduleM κ T)) =>
    harperCandidateLogOld ω (candidateScheduleX T) (u i)
  let selector := candidateRetainedIndices F b ρ
  have hF (i : Fin (candidateScheduleM κ T)) : Measurable fun ω => F ω i :=
    measurable_harperCandidateLogOld (candidateScheduleX T) (u i)
  have hs : ∀ i, MeasurableSet {ω | i ∈ selector ω} :=
    measurableSet_mem_candidateRetainedIndices F hF b ρ
  have hg := hgeometry k hk shift hshift
  have hc := hcompareT s η (candidateScheduleM κ T) hM u v
    (t0 - α * candidateScheduleWhiteTime κ T) t0
    (fun i => (hg i).1) (fun i => (hg i).2.2.2.2)
    (fun i => (hg i).2.2.1.2) (fun i => (hg i).2.1.1)
    (fun i => (hg i).2.1.2) selector hs K
  have hlo := hsfT F hF b
  have hhi := (hhighT v).2
  have hex := (hextT u (fun i => by
    have hh := (hg i).2.2.1.1
    convert hh using 1 <;> ring)).2
  change p ≤ ∫ ω, candidateComparisonWhiteCrossing true v
    (T / candidateScheduleW κ T) selector
      (candidateStationaryWhiteTransferThreshold C κ β T K) ω
      ∂candidateCylinderLaw s η at hlo
  change p / 8 - ε ≤ ∫ ω, candidateComparisonWhiteCrossing false u T selector K ω
    ∂candidateCylinderLaw s η
  linarith

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateFinalCertificate.lean.
section

namespace Erdos.Problem1144




theorem candidate_scheduledGaussianRobustCrossing_certificate :
    ∃ p : ℝ, 0 < p ∧
      CandidateScheduledGaussianRobustCrossingStatement (7 / 6) (5 / 4) 18 (1 / 2) p := by
  obtain ⟨p, hp, hwhite⟩ := candidate_exists_scheduled_completeWhite_crossing
  refine ⟨p, hp, ?_⟩
  apply candidateScheduledGaussianRobustCrossing_of_completeWhite
    (by norm_num : (7 : ℝ) / 6 ≤ 5 / 4) (by norm_num : (1 : ℝ) ≤ 5 / 4)
    (by norm_num : (0 : ℝ) < 18)
  exact hwhite (7 / 6) (5 / 4) 18 (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end Erdos.Problem1144

end
