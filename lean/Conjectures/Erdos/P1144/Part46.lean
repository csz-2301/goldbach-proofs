import Conjectures.Erdos.P1144.Part25
import Conjectures.Erdos.P1144.Part45
import Conjectures.Erdos.P1144.Part15
import Conjectures.Erdos.P1144.Part16
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Conjectures.Erdos.P1144.Part44
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Fourier.LpSpace
import Conjectures.Erdos.P1144.Part24
import Conjectures.Erdos.P1144.Part22
import Conjectures.Erdos.P1144.Part34
import Conjectures.Erdos.P1144.Part19
import Conjectures.Erdos.P1144.Part17
import Mathlib.Probability.Distributions.Gaussian.Real
import Conjectures.Erdos.P1144.Part43

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem1144/HarperCandidateTranslationWhiteKernel.lean.
section

open MeasureTheory Set Filter
open scoped BigOperators

namespace Erdos.Problem1144









theorem candidate_logProcess_abs_le_exp_half (ω : Omega) (t : ℝ) :
    |harperCandidateLogProcess ω t| ≤ Real.exp (t / 2) := by
  rw [candidate_logProcess_eq_S_div_exp, abs_div, abs_of_pos (Real.exp_pos _)]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have he : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  exact (abs_S_le ω _).trans (Nat.floor_le (Real.exp_pos t).le)

private theorem whiteKernel_memLp_two_of_bound (b : ℝ → ℝ) (hb : Measurable b)
    (hbound : ∀ s, |b s| ≤ Real.exp (s / 2)) (hzero : ∀ s < 0, b s = 0)
    (t : ℝ) {T : ℝ} (hT : 0 < T) :
    MemLp ((Ioi T).indicator (fun x ↦ b (t - x) / Real.sqrt x)) 2 volume := by
  let R := max T t
  let F : ℝ → ℝ := fun x ↦ b (t - x) / Real.sqrt x
  have hF : Measurable F := (hb.comp (measurable_const.sub measurable_id)).div
    Real.continuous_sqrt.measurable
  have heq : (Ioi T).indicator F = (Ioc T R).indicator F := by
    funext x
    by_cases hx : T < x
    · rw [Set.indicator_of_mem (show x ∈ Ioi T from hx)]
      by_cases hxR : x ≤ R
      · rw [Set.indicator_of_mem (show x ∈ Ioc T R from ⟨hx, hxR⟩)]
      · rw [Set.indicator_of_notMem (by simp only [mem_Ioc]; tauto)]
        have htx : t < x := (le_max_right T t).trans_lt (lt_of_not_ge hxR)
        simp only [F, hzero (t - x) (sub_neg.mpr htx), zero_div]
    · rw [Set.indicator_of_notMem (show x ∉ Ioi T from hx),
        Set.indicator_of_notMem (by simp only [mem_Ioc]; tauto)]
  rw [heq]
  apply (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).mpr
  apply (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr
  refine (integrable_const (μ := volume.restrict (Ioc T R))
    ((Real.exp ((t - T) / 2) / Real.sqrt T) ^ 2)).mono' (hF.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hbnd : |F x| ≤ Real.exp ((t - T) / 2) / Real.sqrt T := by
    rw [show F x = b (t - x) / Real.sqrt x by rfl, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg x)]
    apply div_le_div₀ (Real.exp_pos ((t - T) / 2)).le
      ((hbound (t - x)).trans (Real.exp_le_exp.mpr (by linarith [hx.1])))
      (Real.sqrt_pos.mpr hT) (Real.sqrt_le_sqrt hx.1.le)
  rw [Real.norm_eq_abs, abs_pow, sq_abs]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (F x)) hbnd 2

noncomputable def candidateCompleteWhiteKernel (ω : Omega) (t T x : ℝ) : ℝ :=
  (Ioi T).indicator (fun x ↦ harperCandidateLogProcess ω (t - x) / Real.sqrt x) x

noncomputable def candidateSquarefreeWhiteKernel (ω : Omega) (t T x : ℝ) : ℝ :=
  (Ioi T).indicator (fun x ↦ harperCandidateSquarefreeLogProcess ω (t - x) / Real.sqrt x) x

noncomputable def candidateCompleteWhiteStepKernel (ω : Omega) (t T h : ℝ) (n : ℕ) : ℝ → ℝ :=
  candidateWholeBinStep T h n (fun j ↦
    harperCandidateLogProcess ω (t - (T + (j : ℝ) * h + h)) / Real.sqrt (T + (j : ℝ) * h + h))

noncomputable def candidateSquarefreeWhiteStepKernel (ω : Omega) (t T h : ℝ) (n : ℕ) : ℝ → ℝ :=
  candidateWholeBinStep T h n (fun j ↦
    harperCandidateSquarefreeLogProcess ω (t - (T + (j : ℝ) * h + h)) /
      Real.sqrt (T + (j : ℝ) * h + h))

theorem candidate_memLp_completeWhiteKernel (ω : Omega) (t : ℝ) {T : ℝ} (hT : 0 < T) :
    MemLp (candidateCompleteWhiteKernel ω t T) 2 volume := by
  apply whiteKernel_memLp_two_of_bound (harperCandidateLogProcess ω)
    (measurable_harperCandidateLogProcess.comp measurable_prodMk_left)
    (candidate_logProcess_abs_le_exp_half ω) _ t hT
  intro s hs
  simp [harperCandidateLogProcess, not_le.mpr hs]

theorem candidate_memLp_squarefreeWhiteKernel (ω : Omega) (t : ℝ) {T : ℝ} (hT : 0 < T) :
    MemLp (candidateSquarefreeWhiteKernel ω t T) 2 volume := by
  apply whiteKernel_memLp_two_of_bound (harperCandidateSquarefreeLogProcess ω)
    (measurable_harperCandidateSquarefreeLogProcess.comp measurable_prodMk_left)
    (fun s ↦ candidate_squarefree_log_abs_le_exp_half ω (le_refl s)) _ t hT
  intro s hs
  simp [harperCandidateSquarefreeLogProcess, not_le.mpr hs]

theorem candidate_memLp_completeWhiteStepKernel (ω : Omega) (t T : ℝ) {h : ℝ}
    (hh : 0 ≤ h) (n : ℕ) : MemLp (candidateCompleteWhiteStepKernel ω t T h n) 2 volume :=
  candidate_memLp_wholeBinStep_two hh n _

theorem candidate_memLp_squarefreeWhiteStepKernel (ω : Omega) (t T : ℝ) {h : ℝ}
    (hh : 0 ≤ h) (n : ℕ) : MemLp (candidateSquarefreeWhiteStepKernel ω t T h n) 2 volume :=
  candidate_memLp_wholeBinStep_two hh n _

theorem candidateCompleteWhiteKernel_support (ω : Omega) {t T h : ℝ} {n : ℕ}
    (hcover : t ≤ T + (n : ℝ) * h) (x : ℝ) (hx : x ∉ Ioc T (T + (n : ℝ) * h)) :
    candidateCompleteWhiteKernel ω t T x = 0 := by
  by_cases hxT : T < x
  · have hxR : T + (n : ℝ) * h < x := by
      by_contra h
      exact hx ⟨hxT, le_of_not_gt h⟩
    have htx : t < x := hcover.trans_lt hxR
    rw [candidateCompleteWhiteKernel, Set.indicator_of_mem (show x ∈ Ioi T from hxT)]
    simp [harperCandidateLogProcess, not_le.mpr (sub_neg.mpr htx)]
  · exact Set.indicator_of_notMem (show x ∉ Ioi T from hxT) _

theorem candidateCompleteWhiteKernel_eq_of_mem_bin (ω : Omega) (t : ℝ) {T h x : ℝ}
    (hh : 0 ≤ h) {j : ℕ} (hx : x ∈ candidateWholeLogBin T h j) :
    candidateCompleteWhiteKernel ω t T x = harperCandidateLogProcess ω (t - x) / Real.sqrt x := by
  have hxT : T < x :=
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh)).trans_lt hx.1
  exact Set.indicator_of_mem (show x ∈ Ioi T from hxT) _



theorem candidate_completeWhiteKernel_step_error_eq (ω : Omega)
    {t T h : ℝ} {n : ℕ} (hT : 0 < T) (hh : 0 ≤ h) (hcover : t ≤ T + (n : ℝ) * h) :
    (∫ x, (candidateCompleteWhiteKernel ω t T x -
      candidateCompleteWhiteStepKernel ω t T h n x) ^ 2) =
      ∑ j ∈ Finset.range n, ∫ x in Ioc (T + (j : ℝ) * h) (T + (j : ℝ) * h + h),
        (harperCandidateLogProcess ω (t - x) / Real.sqrt x -
          harperCandidateLogProcess ω (t - (T + (j : ℝ) * h + h)) /
            Real.sqrt (T + (j : ℝ) * h + h)) ^ 2 := by
  rw [candidateCompleteWhiteStepKernel, candidate_integral_sq_sub_wholeBinStep hh n _ _
    (candidate_memLp_completeWhiteKernel ω t hT) (candidateCompleteWhiteKernel_support ω hcover)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [candidateWholeLogBin_eq]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  dsimp only
  rw [candidateCompleteWhiteKernel_eq_of_mem_bin ω t hh
    (show x ∈ candidateWholeLogBin T h j by rwa [candidateWholeLogBin_eq])]



theorem candidateSquarefreeWhiteKernel_support (ω : Omega) {t T h : ℝ} {n : ℕ}
    (hcover : t ≤ T + (n : ℝ) * h) (x : ℝ) (hx : x ∉ Ioc T (T + (n : ℝ) * h)) :
    candidateSquarefreeWhiteKernel ω t T x = 0 := by
  by_cases hxT : T < x
  · have hxR : T + (n : ℝ) * h < x := by
      by_contra h
      exact hx ⟨hxT, le_of_not_gt h⟩
    have htx : t < x := hcover.trans_lt hxR
    rw [candidateSquarefreeWhiteKernel, Set.indicator_of_mem (show x ∈ Ioi T from hxT)]
    simp [harperCandidateSquarefreeLogProcess, not_le.mpr (sub_neg.mpr htx)]
  · exact Set.indicator_of_notMem (show x ∉ Ioi T from hxT) _

theorem candidateSquarefreeWhiteKernel_eq_of_mem_bin (ω : Omega) (t : ℝ) {T h x : ℝ}
    (hh : 0 ≤ h) {j : ℕ} (hx : x ∈ candidateWholeLogBin T h j) :
    candidateSquarefreeWhiteKernel ω t T x =
      harperCandidateSquarefreeLogProcess ω (t - x) / Real.sqrt x := by
  have hxT : T < x :=
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh)).trans_lt hx.1
  exact Set.indicator_of_mem (show x ∈ Ioi T from hxT) _



theorem candidate_squarefreeWhiteKernel_step_error_eq (ω : Omega)
    {t T h : ℝ} {n : ℕ} (hT : 0 < T) (hh : 0 ≤ h) (hcover : t ≤ T + (n : ℝ) * h) :
    (∫ x, (candidateSquarefreeWhiteKernel ω t T x -
      candidateSquarefreeWhiteStepKernel ω t T h n x) ^ 2) =
      ∑ j ∈ Finset.range n, ∫ x in Ioc (T + (j : ℝ) * h) (T + (j : ℝ) * h + h),
        (harperCandidateSquarefreeLogProcess ω (t - x) / Real.sqrt x -
          harperCandidateSquarefreeLogProcess ω (t - (T + (j : ℝ) * h + h)) /
            Real.sqrt (T + (j : ℝ) * h + h)) ^ 2 := by
  rw [candidateSquarefreeWhiteStepKernel, candidate_integral_sq_sub_wholeBinStep hh n _ _
    (candidate_memLp_squarefreeWhiteKernel ω t hT)
      (candidateSquarefreeWhiteKernel_support ω hcover)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [candidateWholeLogBin_eq]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  dsimp only
  rw [candidateSquarefreeWhiteKernel_eq_of_mem_bin ω t hh
    (show x ∈ candidateWholeLogBin T h j by rwa [candidateWholeLogBin_eq])]



theorem measurable_candidateCompleteWhiteKernel (t T : ℝ) :
    Measurable (fun z : Omega × ℝ ↦ candidateCompleteWhiteKernel z.1 t T z.2) := by
  have hF : Measurable (fun z : Omega × ℝ ↦
      harperCandidateLogProcess z.1 (t - z.2) / Real.sqrt z.2) :=
    (measurable_harperCandidateLogProcess.comp
      (measurable_fst.prodMk (measurable_const.sub measurable_snd))).div
        (Real.continuous_sqrt.measurable.comp measurable_snd)
  exact hF.ite (measurableSet_lt measurable_const measurable_snd) measurable_const

theorem measurable_candidateCompleteWhiteStepKernel (t T h : ℝ) (n : ℕ) :
    Measurable (fun z : Omega × ℝ ↦ candidateCompleteWhiteStepKernel z.1 t T h n z.2) := by
  unfold candidateCompleteWhiteStepKernel candidateWholeBinStep
  apply Finset.measurable_sum
  intro j _
  have hF : Measurable (fun z : Omega × ℝ ↦
      harperCandidateLogProcess z.1 (t - (T + (j : ℝ) * h + h)) /
        Real.sqrt (T + (j : ℝ) * h + h)) :=
    (measurable_harperCandidateLogProcess.comp
      (measurable_fst.prodMk measurable_const)).div_const _
  exact hF.ite ((measurableSet_candidateWholeLogBin T h j).preimage measurable_snd)
    measurable_const

theorem candidate_integrable_completeWhiteKernel_step_error
    {t T h : ℝ} {n : ℕ} (hT : 0 < T) (hh : 0 ≤ h) (hcover : t ≤ T + (n : ℝ) * h) :
    Integrable (fun ω ↦ ∫ x, (candidateCompleteWhiteKernel ω t T x -
      candidateCompleteWhiteStepKernel ω t T h n x) ^ 2) mu := by
  simp_rw [candidate_completeWhiteKernel_step_error_eq _ hT hh hcover]
  apply integrable_finsetSum
  intro j _
  have hj : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh
  exact (candidate_integrable_whiteStepSquare_product (L := max (t - T) 0)
    hT (by linarith) hh (by linarith [le_max_left (t - T) 0])
      (le_max_right (t - T) 0)).integral_prod_right

theorem measurable_candidateSquarefreeWhiteKernel (t T : ℝ) :
    Measurable (fun z : Omega × ℝ ↦ candidateSquarefreeWhiteKernel z.1 t T z.2) := by
  have hF : Measurable (fun z : Omega × ℝ ↦
      harperCandidateSquarefreeLogProcess z.1 (t - z.2) / Real.sqrt z.2) :=
    (measurable_harperCandidateSquarefreeLogProcess.comp
      (measurable_fst.prodMk (measurable_const.sub measurable_snd))).div
        (Real.continuous_sqrt.measurable.comp measurable_snd)
  exact hF.ite (measurableSet_lt measurable_const measurable_snd) measurable_const

theorem measurable_candidateSquarefreeWhiteStepKernel (t T h : ℝ) (n : ℕ) :
    Measurable (fun z : Omega × ℝ ↦ candidateSquarefreeWhiteStepKernel z.1 t T h n z.2) := by
  unfold candidateSquarefreeWhiteStepKernel candidateWholeBinStep
  apply Finset.measurable_sum
  intro j _
  have hF : Measurable (fun z : Omega × ℝ ↦
      harperCandidateSquarefreeLogProcess z.1 (t - (T + (j : ℝ) * h + h)) /
        Real.sqrt (T + (j : ℝ) * h + h)) :=
    (measurable_harperCandidateSquarefreeLogProcess.comp
      (measurable_fst.prodMk measurable_const)).div_const _
  exact hF.ite ((measurableSet_candidateWholeLogBin T h j).preimage measurable_snd)
    measurable_const

theorem candidate_integrable_squarefreeWhiteKernel_step_error
    {t T h : ℝ} {n : ℕ} (hT : 0 < T) (hh : 0 ≤ h) (hcover : t ≤ T + (n : ℝ) * h) :
    Integrable (fun ω ↦ ∫ x, (candidateSquarefreeWhiteKernel ω t T x -
      candidateSquarefreeWhiteStepKernel ω t T h n x) ^ 2) mu := by
  simp_rw [candidate_squarefreeWhiteKernel_step_error_eq _ hT hh hcover]
  apply integrable_finsetSum
  intro j _
  have hj : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh
  exact (candidate_integrable_squarefreeWhiteStepSquare_product (L := max (t - T) 0)
    hT (by linarith) hh (by linarith [le_max_left (t - T) 0])
      (le_max_right (t - T) 0)).integral_prod_right

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyNormalizerEffective.lean.
section

open Filter
open scoped Topology

namespace Erdos.Problem1144

private theorem candidate_log_floor_exp_lower {L : ℝ} (hL : Real.log 4 ≤ L) :
    4 ≤ ⌊Real.exp L⌋₊ ∧ L / 2 ≤ Real.log (⌊Real.exp L⌋₊ : ℝ) ∧
      Real.log (⌊Real.exp L⌋₊ : ℝ) ≤ L := by
  have hexp : (4 : ℝ) ≤ Real.exp L := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 4)] using Real.exp_le_exp.mpr hL
  have hz : 4 ≤ ⌊Real.exp L⌋₊ := (Nat.le_floor_iff (Real.exp_pos L).le).mpr hexp
  have hzpos : (0 : ℝ) < (⌊Real.exp L⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊Real.exp L⌋₊)
  have hzR : (4 : ℝ) ≤ (⌊Real.exp L⌋₊ : ℝ) := by exact_mod_cast hz
  have hfloor := Nat.lt_floor_add_one (Real.exp L)
  have hhalf : Real.exp L / 2 ≤ (⌊Real.exp L⌋₊ : ℝ) := by linarith
  have hlog := Real.log_le_log (by positivity : 0 < Real.exp L / 2) hhalf
  rw [Real.log_div (Real.exp_pos L).ne' (by norm_num), Real.log_exp] at hlog
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hupper := Real.log_le_log hzpos (Nat.floor_le (Real.exp_pos L).le)
  rw [Real.log_exp] at hupper
  exact ⟨hz, by linarith, hupper⟩



theorem candidate_rankinNormalizer_lower_effective_cutoff
    {y : ℕ} (hy : 4 ≤ y) {a : ℝ} (ha : 0 ≤ a)
    (hsize : Real.log 4 ≤ Real.log y / (1 + a * Real.log y)) :
    (candidateRankinNormalizerConstant / 2) *
      (Real.log y / (1 + a * Real.log y)) ≤ harperRankinPrimeEnergyNormalizer y a := by
  let L := Real.log (y : ℝ) / (1 + a * Real.log y)
  let z := ⌊Real.exp L⌋₊
  have hlog : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hden : 0 < 1 + a * Real.log (y : ℝ) := by positivity
  obtain ⟨hz, hzlower, hzupper⟩ := candidate_log_floor_exp_lower hsize
  change 4 ≤ z at hz
  change L / 2 ≤ Real.log (z : ℝ) at hzlower
  change Real.log (z : ℝ) ≤ L at hzupper
  have hL : L ≤ Real.log (y : ℝ) := by
    dsimp only [L]
    apply (div_le_iff₀ hden).mpr
    nlinarith [mul_nonneg ha hlog.le]
  have hzy : z ≤ y := by
    apply Nat.floor_le_of_le
    exact (Real.exp_le_exp.mpr hL).trans_eq (Real.exp_log (by positivity))
  have haz : a * Real.log (z : ℝ) ≤ 1 := by
    have haL : a * L ≤ 1 := by
      dsimp only [L]
      rw [← mul_div_assoc]
      exact (div_le_one hden).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hzupper ha).trans haL
  have hsmall := candidate_rankinNormalizer_lower_small_shift hz ha haz
  calc
    (candidateRankinNormalizerConstant / 2) *
        (Real.log (y : ℝ) / (1 + a * Real.log y)) =
      candidateRankinNormalizerConstant * (L / 2) := by dsimp only [L]; ring
    _ ≤ candidateRankinNormalizerConstant * Real.log (z : ℝ) :=
      mul_le_mul_of_nonneg_left hzlower candidateRankinNormalizerConstant_pos.le
    _ ≤ harperRankinPrimeEnergyNormalizer z a := hsmall
    _ ≤ harperRankinPrimeEnergyNormalizer y a := candidate_rankinNormalizer_mono_cutoff hzy a



theorem candidate_rankinNormalizer_lower_polynomial
    {V : ℝ} (hV : 0 ≤ V) {y : ℕ} (hy : 4 ≤ y)
    (hsize : (1 + 4 * V) * Real.log 4 ≤ Real.log y) :
    candidateRankinNormalizerConstant * Real.log y / (2 * (1 + 4 * V)) ≤
      harperRankinPrimeEnergyNormalizer y (4 * V / Real.log y) := by
  have hlog : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hden : 0 < 1 + 4 * V := by positivity
  have ha : 0 ≤ 4 * V / Real.log (y : ℝ) := by positivity
  have he : 1 + (4 * V / Real.log (y : ℝ)) * Real.log y = 1 + 4 * V := by
    field_simp
  have hs : Real.log 4 ≤ Real.log (y : ℝ) / (1 + (4 * V / Real.log y) * Real.log y) := by
    rw [he]
    exact (le_div_iff₀ hden).mpr (by simpa only [mul_comm] using hsize)
  have h := candidate_rankinNormalizer_lower_effective_cutoff hy ha hs
  rw [he] at h
  convert h using 1 <;> field_simp <;> ring


end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyGraphMoments.lean.
section

open MeasureTheory Set
open scoped ENNReal

namespace Erdos.Problem1144

theorem candidate_rankinRestrictedGraphEnergy_le_uniformBound
    {y : Nat} (hy : 1 < y) (a : ℝ) {G : Set (Real × Problem520.Omega)}
    (hG : MeasurableSet G) (omega : Problem520.Omega) :
    harperRankinRestrictedGraphEnergy y a G omega <=
      harperRankinEulerDensityUniformBound y a / Real.log (y : Real) := by
  let restricted : Real -> Real := fun t =>
    G.indicator
      (fun w : Real × Problem520.Omega =>
        harperRankinEulerDensity y a w.2 w.1) (t, omega)
  let U : Real := harperRankinEulerDensityUniformBound y a
  have hrestricted : IntegrableOn restricted harperLowerVerticalBand := by
    simpa only [restricted] using
      integrableOn_harperRankinRestrictedGraphDensity y a hG omega
  have hfinite : volume harperLowerVerticalBand ≠ ∞ := by
    simp [harperLowerVerticalBand, Real.volume_Icc]
  have hconst : IntegrableOn (fun _t : Real => U) harperLowerVerticalBand :=
    integrableOn_const hfinite
  have hpoint (t : Real) (_ht : t ∈ harperLowerVerticalBand) :
      restricted t <= U := by
    by_cases hmem : (t, omega) ∈ G
    · simpa only [restricted, Set.indicator_of_mem hmem, U] using
        harperRankinEulerDensity_le_uniformBound y a omega t
    · simp [restricted, hmem, U,
        harperRankinEulerDensityUniformBound_nonneg]
  have hint :
      (∫ t in harperLowerVerticalBand, restricted t) <=
        ∫ _t in harperLowerVerticalBand, U :=
    setIntegral_mono_on hrestricted hconst
      measurableSet_harperLowerVerticalBand hpoint
  have hvolume : volume.real harperLowerVerticalBand <= 1 := by
    norm_num [harperLowerVerticalBand, Measure.real, Real.volume_Icc]
  have hU : 0 <= U :=
    harperRankinEulerDensityUniformBound_nonneg y a
  have hnum : (∫ t in harperLowerVerticalBand, restricted t) <= U := by
    calc
      (∫ t in harperLowerVerticalBand, restricted t) <=
          ∫ _t in harperLowerVerticalBand, U := hint
      _ = volume.real harperLowerVerticalBand * U := by simp
      _ <= 1 * U := mul_le_mul_of_nonneg_right hvolume hU
      _ = U := one_mul U
  have hlog : 0 <= Real.log (y : Real) :=
    (Real.log_pos (by exact_mod_cast hy)).le
  unfold harperRankinRestrictedGraphEnergy
  change ((4 / 5 : ℝ) * (∫ t in harperLowerVerticalBand, restricted t)) /
      Real.log (y : Real) <= U / Real.log (y : Real)
  apply div_le_div_of_nonneg_right _ hlog
  calc
    (4 / 5 : ℝ) * (∫ t in harperLowerVerticalBand, restricted t) ≤ (4 / 5 : ℝ) * U :=
      mul_le_mul_of_nonneg_left hnum (by norm_num)
    _ ≤ U := by linarith




theorem candidate_integrable_sq_rankinRestrictedGraphEnergy
    {y : Nat} (hy : 1 < y) (a : ℝ) {G : Set (Real × Problem520.Omega)}
    (hG : MeasurableSet G) :
    Integrable (fun omega =>
      harperRankinRestrictedGraphEnergy y a G omega ^ (2 : Nat)) Problem520.μ := by
  let C : Real :=
    harperRankinEulerDensityUniformBound y a / Real.log (y : Real)
  have hRint := integrable_harperRankinRestrictedGraphEnergy (y := y) a hG
  apply Integrable.of_bound (hRint.aestronglyMeasurable.pow 2) (C ^ 2)
  exact ae_of_all Problem520.μ fun omega => by
    have hnonneg := harperRankinRestrictedGraphEnergy_nonneg hy a G omega
    have hle : harperRankinRestrictedGraphEnergy y a G omega <= C := by
      simpa only [C] using
        candidate_rankinRestrictedGraphEnergy_le_uniformBound hy a hG omega
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hnonneg hle 2

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperRankinTwoHeightRestrictedMass.lean.
section

open MeasureTheory Set
open scoped ENNReal

namespace Erdos
namespace Problem1144

noncomputable section












noncomputable def harperRankinTwoHeightCubeMass
    (y : ℕ) (a t s : ℝ) (A : Set (Problem520.HarperPrimeCube y)) : ℝ :=
  ∫ eta in A,
    harperRankinCubeDensity y a t eta *
      harperRankinCubeDensity y a s eta
    ∂Measure.pi (fun _ : Problem520.HarperPrimeIndex y ↦ Problem520.coin)

theorem harperRankinTwoHeightCubeMass_nonneg
    (y : ℕ) (a t s : ℝ)
    (A : Set (Problem520.HarperPrimeCube y)) :
    0 ≤ harperRankinTwoHeightCubeMass y a t s A := by
  unfold harperRankinTwoHeightCubeMass
  exact setIntegral_nonneg (Set.toFinite A).measurableSet fun eta _heta ↦
    mul_nonneg
      (by
        unfold harperRankinCubeDensity harperRankinCoordinateFactor
        exact Finset.prod_nonneg fun p _hp ↦
          harperRankinEulerFactor_nonneg (fun _ ↦ eta p) p.1 a t)
      (by
        unfold harperRankinCubeDensity harperRankinCoordinateFactor
        exact Finset.prod_nonneg fun p _hp ↦
          harperRankinEulerFactor_nonneg (fun _ ↦ eta p) p.1 a s)


theorem integral_harperRankinEulerDensity_mul_restrict_eq_twoHeightCubeMass
    (y : ℕ) (a t s : ℝ)
    (A : Set (Problem520.HarperPrimeCube y)) :
    (∫ omega in Problem520.harperPrimeRestriction y ⁻¹' A,
        harperRankinEulerDensity y a omega t *
          harperRankinEulerDensity y a omega s ∂Problem520.μ) =
      harperRankinTwoHeightCubeMass y a t s A := by
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hpre : MeasurableSet
      (Problem520.harperPrimeRestriction y ⁻¹' A) :=
    hA.preimage (Problem520.measurable_harperPrimeRestriction y)
  rw [← integral_indicator hpre, harperRankinTwoHeightCubeMass,
    ← integral_indicator hA]
  rw [← Problem520.integral_comp_harperPrimeRestriction_mu y
    (fun eta ↦ A.indicator (fun eta ↦
      harperRankinCubeDensity y a t eta *
        harperRankinCubeDensity y a s eta) eta)]
  apply integral_congr_ae
  exact ae_of_all Problem520.μ fun omega ↦ by
    by_cases hmem : Problem520.harperPrimeRestriction y omega ∈ A
    · have hpreMem : omega ∈
          Problem520.harperPrimeRestriction y ⁻¹' A := hmem
      simp only [Set.indicator_of_mem hmem,
        Set.indicator_of_mem hpreMem]
      rw [harperRankinCubeDensity_harperPrimeRestriction,
        harperRankinCubeDensity_harperPrimeRestriction]
    · have hpreNot : omega ∉
          Problem520.harperPrimeRestriction y ⁻¹' A := hmem
      simp [Set.indicator_of_notMem hmem,
        Set.indicator_of_notMem hpreNot]



theorem integral_graphIndicator_harperRankinEulerDensity_mul_eq_twoHeightCubeMass
    {y : ℕ} {a : ℝ} {G : Set (ℝ × Problem520.Omega)}
    (A : ℝ → Set (Problem520.HarperPrimeCube y))
    (hsection : ∀ t omega,
      (t, omega) ∈ G ↔ Problem520.harperPrimeRestriction y omega ∈ A t)
    (t s : ℝ) :
    (∫ omega,
        G.indicator
            (fun w : ℝ × Problem520.Omega ↦
              harperRankinEulerDensity y a w.2 w.1) (t, omega) *
          G.indicator
            (fun w : ℝ × Problem520.Omega ↦
              harperRankinEulerDensity y a w.2 w.1) (s, omega)
        ∂Problem520.μ) =
      harperRankinTwoHeightCubeMass y a t s (A t ∩ A s) := by
  have hAt : MeasurableSet (A t) := (Set.toFinite (A t)).measurableSet
  have hAs : MeasurableSet (A s) := (Set.toFinite (A s)).measurableSet
  have hpre : MeasurableSet
      (Problem520.harperPrimeRestriction y ⁻¹' (A t ∩ A s)) :=
    (hAt.inter hAs).preimage
      (Problem520.measurable_harperPrimeRestriction y)
  rw [← integral_harperRankinEulerDensity_mul_restrict_eq_twoHeightCubeMass]
  rw [← integral_indicator hpre]
  apply integral_congr_ae
  exact ae_of_all Problem520.μ fun omega ↦ by
    by_cases ht : (t, omega) ∈ G
    · have htA := (hsection t omega).1 ht
      by_cases hs : (s, omega) ∈ G
      · have hsA := (hsection s omega).1 hs
        simp [ht, hs, htA, hsA]
      · have hsA : Problem520.harperPrimeRestriction y omega ∉ A s := by
          exact fun h ↦ hs ((hsection s omega).2 h)
        simp [ht, hs, hsA]
    · have htA : Problem520.harperPrimeRestriction y omega ∉ A t := by
        exact fun h ↦ ht ((hsection t omega).2 h)
      simp [ht, htA]






theorem integral_sq_harperRankinRestrictedGraphEnergy_eq_twoHeightCubeMass
    {y : ℕ} {a : ℝ} {G : Set (ℝ × Problem520.Omega)}
    (hG : MeasurableSet G)
    (A : ℝ → Set (Problem520.HarperPrimeCube y))
    (hsection : ∀ t omega,
      (t, omega) ∈ G ↔ Problem520.harperPrimeRestriction y omega ∈ A t) :
    (∫ omega,
        harperRankinRestrictedGraphEnergy y a G omega ^ (2 : ℕ)
          ∂Problem520.μ) =
      (16 / 25 : ℝ) *
        (∫ ts,
          harperRankinTwoHeightCubeMass y a ts.1 ts.2 (A ts.1 ∩ A ts.2)
          ∂(volume.restrict harperLowerVerticalBand).prod
            (volume.restrict harperLowerVerticalBand)) /
        Real.log (y : ℝ) ^ (2 : ℕ) := by
  let nu : Measure ℝ := volume.restrict harperLowerVerticalBand
  let F : ℝ × Problem520.Omega → ℝ := fun w ↦
    G.indicator
      (fun z : ℝ × Problem520.Omega ↦
        harperRankinEulerDensity y a z.2 z.1) w
  let H : (ℝ × ℝ) × Problem520.Omega → ℝ := fun w ↦
    F (w.1.1, w.2) * F (w.1.2, w.2)
  have hfinite : volume harperLowerVerticalBand ≠ ∞ := by
    simp [harperLowerVerticalBand, Real.volume_Icc]
  letI : IsFiniteMeasure nu := isFiniteMeasure_restrict.2 hfinite
  have hFmeas : Measurable F := by
    simpa only [F] using
      (measurable_harperRankinEulerDensity_joint y a).indicator hG
  have hHmeas : Measurable H := by
    apply Measurable.mul
    · exact hFmeas.comp (by fun_prop)
    · exact hFmeas.comp (by fun_prop)
  let U : ℝ := harperRankinEulerDensityUniformBound y a
  have hFbounds (w : ℝ × Problem520.Omega) :
      0 ≤ F w ∧ F w ≤ U := by
    by_cases hw : w ∈ G
    · simp only [F, Set.indicator_of_mem hw]
      exact ⟨harperRankinEulerDensity_nonneg y a w.2 w.1,
        harperRankinEulerDensity_le_uniformBound y a w.2 w.1⟩
    · simp [F, hw, U, harperRankinEulerDensityUniformBound_nonneg]
  have hH : Integrable H ((nu.prod nu).prod Problem520.μ) := by
    apply Integrable.of_bound hHmeas.aestronglyMeasurable (U ^ (2 : ℕ))
    exact ae_of_all _ fun w ↦ by
      have hleft := hFbounds (w.1.1, w.2)
      have hright := hFbounds (w.1.2, w.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hleft.1 hright.1)]
      rw [pow_two]
      exact mul_le_mul hleft.2 hright.2 hright.1
        (harperRankinEulerDensityUniformBound_nonneg y a)
  have hsquare (omega : Problem520.Omega) :
      (∫ t, F (t, omega) ∂nu) ^ (2 : ℕ) =
        ∫ ts, H (ts, omega) ∂nu.prod nu := by
    have hFt : Integrable (fun t ↦ F (t, omega)) nu := by
      exact integrableOn_harperRankinRestrictedGraphDensity y a hG omega
    have hprod : Integrable
        (fun ts : ℝ × ℝ ↦ F (ts.1, omega) * F (ts.2, omega))
        (nu.prod nu) := hFt.mul_prod hFt
    calc
      (∫ t, F (t, omega) ∂nu) ^ (2 : ℕ) =
          (∫ t, F (t, omega) ∂nu) *
            (∫ s, F (s, omega) ∂nu) := by ring
      _ = ∫ t, F (t, omega) *
            (∫ s, F (s, omega) ∂nu) ∂nu := by
          rw [integral_mul_const]
      _ = ∫ t, ∫ s, F (t, omega) * F (s, omega) ∂nu ∂nu := by
          apply integral_congr_ae
          exact ae_of_all nu fun t ↦ by
            change F (t, omega) * (∫ s, F (s, omega) ∂nu) =
              ∫ s, F (t, omega) * F (s, omega) ∂nu
            rw [integral_const_mul]
      _ = ∫ ts, F (ts.1, omega) * F (ts.2, omega)
            ∂nu.prod nu := (integral_prod _ hprod).symm
      _ = ∫ ts, H (ts, omega) ∂nu.prod nu := by rfl
  have hswap :
      (∫ omega, ∫ ts, H (ts, omega) ∂nu.prod nu ∂Problem520.μ) =
        ∫ ts, ∫ omega, H (ts, omega) ∂Problem520.μ ∂nu.prod nu :=
    (integral_prod_symm H hH).symm.trans (integral_prod H hH)
  have hinner (ts : ℝ × ℝ) :
      (∫ omega, H (ts, omega) ∂Problem520.μ) =
        harperRankinTwoHeightCubeMass y a ts.1 ts.2
          (A ts.1 ∩ A ts.2) := by
    simpa only [H, F] using
      integral_graphIndicator_harperRankinEulerDensity_mul_eq_twoHeightCubeMass
        A hsection ts.1 ts.2
  have hraw :
      (∫ omega, ∫ ts, H (ts, omega) ∂nu.prod nu ∂Problem520.μ) =
        ∫ ts,
          harperRankinTwoHeightCubeMass y a ts.1 ts.2
            (A ts.1 ∩ A ts.2) ∂nu.prod nu := by
    rw [hswap]
    apply integral_congr_ae
    exact ae_of_all (nu.prod nu) hinner
  unfold harperRankinRestrictedGraphEnergy
  rw [show (fun omega ↦
      (((4 / 5 : ℝ) *
          (∫ t in harperLowerVerticalBand,
            G.indicator
              (fun w : ℝ × Problem520.Omega ↦
                harperRankinEulerDensity y a w.2 w.1) (t, omega))) /
        Real.log (y : ℝ)) ^ (2 : ℕ)) =
      (fun omega ↦
        (16 / 25 : ℝ) * (∫ ts, H (ts, omega) ∂nu.prod nu) /
          Real.log (y : ℝ) ^ (2 : ℕ)) by
    funext omega
    change (((4 / 5 : ℝ) * (∫ t, F (t, omega) ∂nu)) /
        Real.log (y : ℝ)) ^ (2 : ℕ) = _
    rw [div_pow, mul_pow, hsquare]
    ring]
  rw [integral_div, integral_const_mul, hraw]


end

end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateLaplaceApproximation.lean.
section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Erdos.Problem1144










theorem candidate_smoothSquareKernelWeight_le_harmonic (X N : ℕ) :
    smoothSquareKernelWeight X N ≤ (harmonic N : ℝ) := by
  classical
  unfold smoothSquareKernelWeight smoothSquareKernelSet
  calc
    _ ≤ ∑ d ∈ Finset.Icc 1 N, (d : ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro d _ _
      positivity
    _ = _ := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem candidate_integrable_logOld_sq (X : ℕ) (t : ℝ) :
    Integrable (fun ω ↦ harperCandidateLogOld ω X t ^ 2) mu := by
  unfold harperCandidateLogOld
  simp_rw [mul_pow]
  exact (integrable_smoothProcess_sq X _).mul_const _

theorem candidate_integrable_logOld (X : ℕ) (t : ℝ) :
    Integrable (fun ω ↦ harperCandidateLogOld ω X t) mu := by
  apply ((candidate_integrable_logOld_sq X t).add (integrable_const (1 : ℝ))).mono'
    (measurable_harperCandidateLogOld X t).aestronglyMeasurable
  filter_upwards [] with ω
  rw [Real.norm_eq_abs]
  change |harperCandidateLogOld ω X t| ≤ harperCandidateLogOld ω X t ^ 2 + 1
  nlinarith [sq_nonneg (|harperCandidateLogOld ω X t| - 1),
    sq_abs (harperCandidateLogOld ω X t)]



theorem candidate_integral_logOld_sq_le (X : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, harperCandidateLogOld ω X t ^ 2 ∂mu) ≤ 1 + t := by
  let N := ⌊Real.exp t⌋₊
  have hN : 0 < N := harperCandidateLogCutoff_pos ht
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hf := harperCandidateLogNormalization_mem_Icc t
  have hfsq : harperCandidateLogNormalization t ^ 2 ≤ 1 := by nlinarith [hf.1, hf.2]
  calc
    _ ≤ ∫ ω, smoothProcess ω X N ^ 2 ∂mu := by
      apply integral_mono (candidate_integrable_logOld_sq X t) (integrable_smoothProcess_sq X N)
      intro ω
      dsimp only [harperCandidateLogOld]
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) hfsq
    _ = smoothPairCount X N / N := by
      rw [integral_smoothProcess_sq_eq_smoothPairCount_div, Real.sq_sqrt (Nat.cast_nonneg N)]
    _ ≤ smoothSquareKernelWeight X N := by
      exact (div_le_iff₀ hNR).mpr
        (by simpa only [mul_comm] using smoothPairCount_le_mul_smoothSquareKernelWeight X N)
    _ ≤ (harmonic N : ℝ) := candidate_smoothSquareKernelWeight_le_harmonic X N
    _ ≤ 1 + t := by
      simpa only [Real.log_exp] using
        harmonic_floor_le_one_add_log (Real.exp t) (Real.one_le_exp_iff.mpr ht)

theorem candidate_integral_abs_logOld_le (X : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ ω, |harperCandidateLogOld ω X t| ∂mu) ≤ 2 + t := by
  have hpoint (ω : Omega) : |harperCandidateLogOld ω X t| ≤
      harperCandidateLogOld ω X t ^ 2 + 1 := by
    nlinarith [sq_nonneg (|harperCandidateLogOld ω X t| - 1),
      sq_abs (harperCandidateLogOld ω X t)]
  have h := integral_mono (candidate_integrable_logOld X t).abs
    ((candidate_integrable_logOld_sq X t).add (integrable_const (1 : ℝ))) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_add (candidate_integrable_logOld_sq X t) (integrable_const (1 : ℝ))] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  linarith [candidate_integral_logOld_sq_le X ht]

theorem candidate_integrable_smooth_laplace_product (X : ℕ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun z : ℝ × Omega ↦ Real.exp (-z.1 / T) *
      harperCandidateLogOld z.2 X z.1) ((volume.restrict (Ioi 0)).prod mu) := by
  let F : ℝ × Omega → ℝ := fun z ↦ Real.exp (-z.1 / T) *
    harperCandidateLogOld z.2 X z.1
  have hproc : Measurable (fun z : ℝ × Omega => harperCandidateLogOld z.2 X z.1) :=
    (measurable_harperCandidateLogOld_joint X).comp (f := Prod.swap) measurable_swap
  have hexp : Measurable (fun z : ℝ × Omega => Real.exp (-z.1 / T)) :=
    Real.measurable_exp.comp (measurable_fst.neg.div_const T)
  have hF : Measurable F := hexp.mul hproc
  apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun t ↦ (candidate_integrable_logOld X t).const_mul (Real.exp (-t / T))
  · apply (candidate_integrable_laplace_majorant hT).mono'
      hF.norm.aestronglyMeasurable.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change ‖∫ ω, ‖Real.exp (-t / T) * harperCandidateLogOld ω X t‖ ∂mu‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    simp_rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (candidate_integral_abs_logOld_le X ht.le)
      (Real.exp_pos _).le



theorem candidate_eventually_logOld_eq_logProcess {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ X : ℕ in atTop, ∀ ω, harperCandidateLogOld ω X t =
      harperCandidateLogProcess ω t := by
  filter_upwards [eventually_gt_atTop ⌊Real.exp t⌋₊] with X hX ω
  rw [harperCandidateLogProcess_eq_cutoffNormSum_mul ω ht]
  unfold harperCandidateLogOld smoothProcess cutoffNormSum
  rw [smoothSum_eq_S_of_forall_smooth ω (fun n hn =>
    isXSmooth_of_lt ((Finset.mem_Icc.mp hn).2.trans_lt hX))]



theorem candidate_tendsto_integral_smooth_laplace_error {T : ℝ} (hT : 0 < T) :
    Tendsto (fun X : ℕ => ∫ t in Ioi 0, ∫ ω,
      |Real.exp (-t / T) *
        (harperCandidateLogOld ω X t - harperCandidateLogProcess ω t)| ∂mu)
      atTop (𝓝 0) := by
  let ν := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun X t => ∫ ω,
    |Real.exp (-t / T) *
      (harperCandidateLogOld ω X t - harperCandidateLogProcess ω t)| ∂mu
  have hF (X : ℕ) : Integrable (F X) ν := by
    simpa only [F, Pi.sub_apply, ← mul_sub, Real.norm_eq_abs] using
      ((candidate_integrable_smooth_laplace_product X hT).sub
        (candidate_integrable_laplace_product hT)).norm.integral_prod_left
  have hbound : Integrable (fun t : ℝ => 2 * (Real.exp (-t / T) * (2 + t))) ν :=
    (candidate_integrable_laplace_majorant hT).const_mul 2
  have hmajor (X : ℕ) : ∀ᵐ t ∂ν, ‖F X t‖ ≤
      2 * (Real.exp (-t / T) * (2 + t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hi := (candidate_integrable_logOld X t).sub (candidate_integrable_logProcess t)
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
    simp_rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [integral_const_mul]
    have htri : (∫ ω, |harperCandidateLogOld ω X t - harperCandidateLogProcess ω t| ∂mu) ≤
        (∫ ω, |harperCandidateLogOld ω X t| ∂mu) +
          ∫ ω, |harperCandidateLogProcess ω t| ∂mu := by
      rw [← integral_add (candidate_integrable_logOld X t).abs
        (candidate_integrable_logProcess t).abs]
      exact integral_mono hi.abs
        ((candidate_integrable_logOld X t).abs.add (candidate_integrable_logProcess t).abs)
        (fun ω => abs_sub _ _)
    have hsum := add_le_add (candidate_integral_abs_logOld_le X ht.le)
      (candidate_integral_abs_logProcess_le ht.le)
    nlinarith [mul_le_mul_of_nonneg_left (htri.trans hsum) (Real.exp_pos (-t / T)).le]
  have hlim : ∀ᵐ t ∂ν, Tendsto (fun X => F X t) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply tendsto_const_nhds.congr'
    filter_upwards [candidate_eventually_logOld_eq_logProcess ht.le] with X hX
    simp only [F, hX, sub_self, mul_zero, abs_zero, integral_zero]
  have h := tendsto_integral_of_dominated_convergence
    (fun t : ℝ => 2 * (Real.exp (-t / T) * (2 + t)))
    (fun X => (hF X).aestronglyMeasurable) hbound hmajor hlim
  simpa only [integral_zero] using h



theorem candidate_tendsto_smooth_laplaceTransform_L1 {T : ℝ} (hT : 0 < T) :
    Tendsto (fun X : ℕ => ∫ ω,
      |(∫ t in Ioi 0, Real.exp (-t / T) * harperCandidateLogOld ω X t) -
        ∫ t in Ioi 0, Real.exp (-t / T) * harperCandidateLogProcess ω t| ∂mu)
      atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) _
    (candidate_tendsto_integral_smooth_laplace_error hT)
  apply Eventually.of_forall
  intro X
  have hprod := (candidate_integrable_smooth_laplace_product X hT).sub
    (candidate_integrable_laplace_product hT)
  have hleft := ((candidate_integrable_smooth_laplace_product X hT).integral_prod_right.sub
    (candidate_integrable_laplaceTransform hT)).abs
  have hright := hprod.norm.integral_prod_right
  have hpoint : ∀ᵐ ω ∂mu,
      |(∫ t in Ioi 0, Real.exp (-t / T) * harperCandidateLogOld ω X t) -
        ∫ t in Ioi 0, Real.exp (-t / T) * harperCandidateLogProcess ω t| ≤
      ∫ t in Ioi 0, |Real.exp (-t / T) *
        (harperCandidateLogOld ω X t - harperCandidateLogProcess ω t)| := by
    filter_upwards [(candidate_integrable_smooth_laplace_product X hT).prod_left_ae,
      candidate_ae_integrable_laplace hT] with ω hX hfull
    rw [← integral_sub hX hfull]
    simpa only [Pi.sub_apply, Real.norm_eq_abs, ← mul_sub] using
      norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
        (fun t => Real.exp (-t / T) * harperCandidateLogOld ω X t -
          Real.exp (-t / T) * harperCandidateLogProcess ω t)
  have hright' : Integrable (fun ω => ∫ t in Ioi 0, |Real.exp (-t / T) *
      (harperCandidateLogOld ω X t - harperCandidateLogProcess ω t)|) mu := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, ← mul_sub] using hright
  have hswap := integral_integral_swap (f := fun t ω =>
    ‖Real.exp (-t / T) * harperCandidateLogOld ω X t -
      Real.exp (-t / T) * harperCandidateLogProcess ω t‖) hprod.norm
  calc
    _ ≤ ∫ ω, (∫ t in Ioi 0, |Real.exp (-t / T) *
        (harperCandidateLogOld ω X t - harperCandidateLogProcess ω t)|) ∂mu :=
      integral_mono_ae hleft hright' hpoint
    _ = _ := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs, ← mul_sub] using hswap.symm



theorem candidate_ae_laplace_nonneg_of_smooth {T : ℝ} (hT : 0 < T)
    (hpos : ∀ X : ℕ, ∀ᵐ ω ∂mu,
      0 ≤ ∫ t in Ioi 0, Real.exp (-t / T) * harperCandidateLogOld ω X t) :
    ∀ᵐ ω ∂mu, 0 ≤ ∫ t in Ioi 0,
      Real.exp (-t / T) * harperCandidateLogProcess ω t := by
  let G : Omega → ℝ := fun ω => ∫ t in Ioi 0,
    Real.exp (-t / T) * harperCandidateLogProcess ω t
  let F : ℕ → Omega → ℝ := fun X ω => ∫ t in Ioi 0,
    Real.exp (-t / T) * harperCandidateLogOld ω X t
  have hG : Integrable G mu := candidate_integrable_laplaceTransform hT
  have hF (X : ℕ) : Integrable (F X) mu :=
    (candidate_integrable_smooth_laplace_product X hT).integral_prod_right
  have hneg : Integrable (fun ω => max (-G ω) 0) mu := hG.neg.sup (integrable_const (0 : ℝ))
  have hle (X : ℕ) : (∫ ω, max (-G ω) 0 ∂mu) ≤ ∫ ω, |F X ω - G ω| ∂mu := by
    apply integral_mono_ae hneg ((hF X).sub hG).abs
    filter_upwards [hpos X] with ω hω
    change max (-G ω) 0 ≤ |F X ω - G ω|
    apply max_le
    · have hf : 0 ≤ F X ω := hω
      linarith [le_abs_self (F X ω - G ω)]
    · exact abs_nonneg _
  have hzero : (∫ ω, max (-G ω) 0 ∂mu) = 0 := by
    apply le_antisymm _ (integral_nonneg fun _ => le_max_right _ _)
    exact ge_of_tendsto (candidate_tendsto_smooth_laplaceTransform_L1 hT)
      (Eventually.of_forall hle)
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun ω => le_max_right (-G ω) 0) hneg).mp hzero
  filter_upwards [hae] with ω hω
  change max (-G ω) 0 = 0 at hω
  have hg := le_max_left (-G ω) 0
  change 0 ≤ G ω
  rw [hω] at hg
  linarith



theorem candidate_ae_laplace_nonneg {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂mu, 0 ≤ ∫ t in Ioi 0,
      Real.exp (-t / T) * harperCandidateLogProcess ω t :=
  candidate_ae_laplace_nonneg_of_smooth hT (fun X =>
    ae_of_all _ fun ω => candidate_integral_laplace_logOld_nonneg ω X hT)


theorem candidateCylinderLaw_ae_laplace_nonneg
    (s : Finset ℕ) (η : s → Bool) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂candidateCylinderLaw s η, 0 ≤ ∫ t in Ioi 0,
      Real.exp (-t / T) * harperCandidateLogProcess ω t :=
  ProbabilityTheory.cond_absolutelyContinuous.ae_le (candidate_ae_laplace_nonneg hT)

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEulerLimitFinite.lean.
section

open Finset MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Erdos.Problem1144
noncomputable section


def candidateEulerSupport (Y : ℕ) : Finset ℕ :=
  ((Y + 1).primesBelow.powerset).image Problem520.freshProduct

private theorem support_prime {Y : ℕ} {S : Finset ℕ}
    (hS : S ∈ (Y + 1).primesBelow.powerset) : ∀ p ∈ S, p.Prime :=
  fun p hp => Nat.prime_of_mem_primesBelow ((Finset.mem_powerset.mp hS) hp)

private theorem support_inj (Y : ℕ) :
    Set.InjOn Problem520.freshProduct (↑(Y + 1).primesBelow.powerset : Set (Finset ℕ)) := by
  intro S hS T hT he
  simpa only [Problem520.freshProduct_primeFactors (support_prime hS),
    Problem520.freshProduct_primeFactors (support_prime hT)] using congrArg Nat.primeFactors he


theorem candidateEulerSupport_mem {Y n : ℕ} (hn : n ∈ candidateEulerSupport Y) :
    0 < n ∧ Squarefree n := by
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hn
  exact ⟨Problem520.freshProduct_pos_of_primes (support_prime hS),
    Problem520.freshProduct_squarefree (support_prime hS)⟩


theorem candidateEulerSupport_contains {Y n : ℕ} (hn : 0 < n)
    (hnY : n ≤ Y) (hsq : Squarefree n) : n ∈ candidateEulerSupport Y := by
  refine Finset.mem_image.mpr ⟨n.primeFactors, Finset.mem_powerset.mpr ?_, ?_⟩
  · intro p hp
    obtain ⟨hpp, hpn, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesBelow.mpr ⟨by have := Nat.le_of_dvd hn hpn; omega, hpp⟩
  · exact Nat.prod_primeFactors_of_squarefree hsq


def candidateEulerAngularApprox (Y : ℕ) (σ : ℝ) (ω : Omega) (τ : ℝ) : ℂ :=
  harperRankinDirichletPolynomial Y (2 * σ) ω (-τ) /
    (((σ + 1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I)

def candidateEulerDirichletCoefficient (σ τ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (-(((σ + 1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) * Real.log n) /
    (((σ + 1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I)

private theorem coeff_phase (σ τ : ℝ) {n : ℕ} (hn : 0 < n) (c : ℝ) :
    ((c / Real.sqrt ((n : ℝ) ^ (1 + 2 * σ)) : ℝ) : ℂ) *
        Complex.exp (((-τ * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) /
        (((σ + 1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) = candidateEulerDirichletCoefficient σ τ n * (c : ℂ) := by
  have hsqrt : Real.sqrt ((n : ℝ) ^ (1 + 2 * σ)) =
      Real.exp ((σ + 1 / 2) * Real.log (n : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n),
      Real.rpow_def_of_pos (Nat.cast_pos.mpr hn)]
    congr 1
    ring
  have hexp : Complex.exp (-(((σ + 1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) *
      Real.log (n : ℝ)) =
      (Real.exp ((σ + 1 / 2) * Real.log (n : ℝ)) : ℂ)⁻¹ *
        Complex.exp (((-τ * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
    rw [show -(((σ + 1 / 2 : ℝ) : ℂ) + (τ : ℂ) * Complex.I) * Real.log (n : ℝ) =
      -(((σ + 1 / 2) * Real.log (n : ℝ) : ℝ) : ℂ) +
        (((-τ * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_neg, ← Complex.ofReal_exp]
  rw [hsqrt, Complex.ofReal_div, candidateEulerDirichletCoefficient, hexp]
  ring



theorem candidateEulerAngularApprox_eq_sum (Y : ℕ) (σ : ℝ) (ω : Omega) (τ : ℝ) :
    candidateEulerAngularApprox Y σ ω τ =
      ∑ n ∈ candidateEulerSupport Y, candidateEulerDirichletCoefficient σ τ n * (gSquarefree ω n : ℂ) := by
  classical
  unfold candidateEulerAngularApprox harperRankinDirichletPolynomial
  rw [Finset.sum_div, candidateEulerSupport, Finset.sum_image (support_inj Y)]
  apply Finset.sum_congr rfl
  intro S hS
  rw [candidate_gSquarefree_eq_problem520,
    Problem520.f_freshProduct ω (support_prime hS)]
  exact coeff_phase σ τ (Problem520.freshProduct_pos_of_primes (support_prime hS)) _

theorem candidateEulerAngularApprox_sub_integer_eq_sum (Y : ℕ) (σ : ℝ) (ω : Omega) (τ : ℝ) :
    candidateEulerAngularApprox Y σ ω τ -
      (∑ n ∈ Finset.Icc 1 Y, candidateEulerDirichletCoefficient σ τ n * (gSquarefree ω n : ℂ)) =
      ∑ n ∈ candidateEulerSupport Y \ Finset.Icc 1 Y,
        candidateEulerDirichletCoefficient σ τ n * (gSquarefree ω n : ℂ) := by
  classical
  let S := candidateEulerSupport Y
  let J := S ∩ Finset.Icc 1 Y
  have hi : (∑ n ∈ Finset.Icc 1 Y, candidateEulerDirichletCoefficient σ τ n * (gSquarefree ω n : ℂ)) =
      ∑ n ∈ J, candidateEulerDirichletCoefficient σ τ n * (gSquarefree ω n : ℂ) := by
    symm
    apply Finset.sum_subset Finset.inter_subset_right
    intro n hn hnot
    have hsq : ¬Squarefree n := by
      intro h
      exact hnot (Finset.mem_inter.mpr ⟨candidateEulerSupport_contains
        (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2 h, hn⟩)
    simp [gSquarefree_of_not_squarefree ω hsq]
  have hd : S \ J = S \ Finset.Icc 1 Y := by ext n; simp [J]
  rw [candidateEulerAngularApprox_eq_sum, hi]
  have h := Finset.sum_sdiff (f := fun n => candidateEulerDirichletCoefficient σ τ n * (gSquarefree ω n : ℂ))
    (show J ⊆ S from Finset.inter_subset_left)
  rw [hd] at h
  exact sub_eq_iff_eq_add.mpr h.symm


def candidateEulerTailMass (Y : ℕ) (σ : ℝ) : ℝ :=
  (∑' n : ℕ, (n : ℝ) ^ (-(1 + 2 * σ))) -
    ∑ n ∈ Finset.range (Y + 1), (n : ℝ) ^ (-(1 + 2 * σ))


theorem candidateEulerTailMass_tendsto {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun Y => candidateEulerTailMass Y σ) atTop (𝓝 0) := by
  have h := (Real.summable_nat_rpow.mpr (by linarith : -(1 + 2 * σ) < -1)).hasSum.tendsto_sum_nat
  have hshift : Tendsto (fun Y : ℕ => Y + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_id
  simpa only [candidateEulerTailMass, Function.comp_def, sub_self] using
    (tendsto_const_nhds (x := ∑' n : ℕ, (n : ℝ) ^ (-(1 + 2 * σ)))).sub (h.comp hshift)



theorem candidate_integral_euler_sub_integer_sq_le (Y : ℕ) {σ : ℝ}
    (hσ : 0 < σ) (τ : ℝ) :
    (∫ ω, ‖candidateEulerAngularApprox Y σ ω τ -
      (∑ n ∈ Finset.Icc 1 Y, candidateEulerDirichletCoefficient σ τ n * (gSquarefree ω n : ℂ))‖ ^ 2 ∂mu) ≤
      candidateEulerTailMass Y σ / ((σ + 1 / 2) ^ 2 + τ ^ 2) := by
  classical
  simp_rw [candidateEulerAngularApprox_sub_integer_eq_sum]
  let S := candidateEulerSupport Y \ Finset.Icc 1 Y
  have hpos (n : ℕ) (hn : n ∈ S) : 0 < n :=
    (candidateEulerSupport_mem (Finset.mem_sdiff.mp hn).1).1
  refine (candidate_integral_complex_squarefree_sum_norm_sq_le S (candidateEulerDirichletCoefficient σ τ) hpos).trans ?_
  have hd : Disjoint S (Finset.range (Y + 1)) := by
    apply Finset.disjoint_left.mpr
    intro n hn hnR
    have hnS := Finset.mem_sdiff.mp hn
    exact hnS.2 (Finset.mem_Icc.mpr ⟨hpos n hn, by simpa using Finset.mem_range.mp hnR⟩)
  have hm : (∑ n ∈ S, (n : ℝ) ^ (-(1 + 2 * σ))) ≤ candidateEulerTailMass Y σ := by
    have hb := (Real.summable_nat_rpow.mpr (by linarith : -(1 + 2 * σ) < -1)).sum_le_tsum
      (S ∪ Finset.range (Y + 1)) (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [Finset.sum_union hd] at hb
    exact (le_sub_iff_add_le).mpr hb
  calc
    (∑ n ∈ S, ‖candidateEulerDirichletCoefficient σ τ n‖ ^ 2) =
        (∑ n ∈ S, (n : ℝ) ^ (-(1 + 2 * σ))) / ((σ + 1 / 2) ^ 2 + τ ^ 2) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun n hn => candidate_squarefree_dirichletCoefficient_norm_sq σ τ (hpos n hn)
    _ ≤ _ := div_le_div_of_nonneg_right hm (by positivity)


theorem measurable_candidateEulerAngularApprox (Y : ℕ) (σ : ℝ) :
    Measurable fun z : Omega × ℝ => candidateEulerAngularApprox Y σ z.1 z.2 := by
  simp_rw [candidateEulerAngularApprox_eq_sum]
  apply Finset.measurable_sum
  intro n hn
  have hg : Measurable (fun z : Omega × ℝ => gSquarefree z.1 n) :=
    (measurable_gSquarefree n).comp measurable_fst
  unfold candidateEulerDirichletCoefficient
  fun_prop


theorem candidate_integrable_eulerAngularApprox_sq (Y : ℕ) (σ τ : ℝ) :
    Integrable (fun ω => ‖candidateEulerAngularApprox Y σ ω τ‖ ^ 2) mu := by
  simp_rw [candidateEulerAngularApprox_eq_sum]
  exact candidate_integrable_complex_squarefree_sum_norm_sq _ _


theorem candidate_integrable_euler_sub_integer_sq (Y : ℕ) (σ τ : ℝ) :
    Integrable (fun ω => ‖candidateEulerAngularApprox Y σ ω τ -
      ∑ n ∈ Finset.Icc 1 Y, candidateEulerDirichletCoefficient σ τ n * (gSquarefree ω n : ℂ)‖ ^ 2) mu := by
  simp_rw [candidateEulerAngularApprox_sub_integer_eq_sum]
  exact candidate_integrable_complex_squarefree_sum_norm_sq _ _

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateSpectralParseval.lean.
section

open MeasureTheory FourierTransform
open scoped ComplexInnerProductSpace Topology

namespace Erdos.Problem1144



theorem candidate_literal_fourier_eq_L2_ae {f : ℝ → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) :
    (𝓕 f) =ᵐ[volume] ((𝓕 hf₂.toLp : Lp ℂ 2 (volume : Measure ℝ)) : ℝ → ℂ) := by
  have hcont : Continuous (𝓕 f) := by
    change Continuous (VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ ℝ) f)
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hf
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp (𝓕 hf₂.toLp)).locallyIntegrable (by norm_num))
  intro g hg hc
  let φ : SchwartzMap ℝ ℂ :=
    (hc.comp_left (show Complex.ofRealCLM 0 = 0 by simp)).toSchwartzMap
      (show ContDiff ℝ (↑(⊤ : ℕ∞)) (Complex.ofRealCLM ∘ g) by fun_prop)
  have h := congrArg (fun d : TemperedDistribution ℝ ℂ => d φ)
    (Lp.fourier_toTemperedDistribution_eq hf₂.toLp)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h
  have hp := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := LinearMap.mul ℝ ℝ) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_mul φ.integrable hf
  change (∫ ξ, (∫ v, Real.fourierChar (-(v * ξ)) • φ v) • f ξ) =
    ∫ x, φ x • (∫ v, Real.fourierChar (-(x * v)) • f v) at hp
  have hp' : (∫ ξ, (𝓕 φ) ξ • f ξ) = ∫ x, φ x • (𝓕 f) x := by
    simpa only [SchwartzMap.fourier_coe, Real.fourier_real_eq, mul_comm] using hp
  have he : (∫ ξ, (𝓕 φ) ξ • (hf₂.toLp : ℝ → ℂ) ξ) =
      ∫ ξ, (𝓕 φ) ξ • f ξ := by
    apply integral_congr_ae
    filter_upwards [hf₂.coeFn_toLp] with x hx
    rw [hx]
  rw [he, hp'] at h
  have hφ (x : ℝ) : φ x = (g x : ℂ) := rfl
  simpa only [hφ, Complex.real_smul, smul_eq_mul] using h


theorem candidate_literal_fourier_memLp_two {f : ℝ → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) : MemLp (𝓕 f) 2 :=
  (memLp_congr_ae (candidate_literal_fourier_eq_L2_ae hf hf₂)).mpr
    (Lp.memLp (𝓕 hf₂.toLp))





theorem candidate_literal_fourier_toL2_eq {f : ℝ → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) (hF₂ : MemLp (𝓕 f) 2) :
    𝓕 hf₂.toLp = hF₂.toLp := by
  exact Lp.ext ((candidate_literal_fourier_eq_L2_ae hf hf₂).symm.trans
    hF₂.coeFn_toLp.symm)

theorem candidate_literal_fourier_inner_integral_eq {f g : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g)
    (hf₂ : MemLp f 2) (hg₂ : MemLp g 2) :
    (∫ ξ, ⟪(𝓕 f) ξ, (𝓕 g) ξ⟫) = ∫ t, ⟪f t, g t⟫ := by
  have hF₂ := candidate_literal_fourier_memLp_two hf hf₂
  have hG₂ := candidate_literal_fourier_memLp_two hg hg₂
  have h := Lp.inner_fourier_eq hf₂.toLp hg₂.toLp
  rw [candidate_literal_fourier_toL2_eq hf hf₂ hF₂,
    candidate_literal_fourier_toL2_eq hg hg₂ hG₂,
    L2.inner_def, L2.inner_def] at h
  calc
    _ = ∫ ξ, ⟪(hF₂.toLp : ℝ → ℂ) ξ, (hG₂.toLp : ℝ → ℂ) ξ⟫ := by
      apply integral_congr_ae
      filter_upwards [hF₂.coeFn_toLp, hG₂.coeFn_toLp] with x hx hy
      rw [hx, hy]
    _ = ∫ t, ⟪(hf₂.toLp : ℝ → ℂ) t, (hg₂.toLp : ℝ → ℂ) t⟫ := h
    _ = ∫ t, ⟪f t, g t⟫ := by
      apply integral_congr_ae
      filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with x hx hy
      rw [hx, hy]


theorem candidate_literal_fourier_norm_sq_integral_eq {f : ℝ → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) :
    (∫ ξ, ‖(𝓕 f) ξ‖ ^ 2) = ∫ t, ‖f t‖ ^ 2 := by
  have h := candidate_literal_fourier_inner_integral_eq hf hf hf₂ hf₂
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyNormalizerUpper.lean.
section

open Finset
open scoped BigOperators

namespace Erdos.Problem1144

private theorem candidate_prod_rankinRadius_sq (S : Finset ℕ) (a : ℝ) :
    (∏ p ∈ S, harperRankinEulerRadius p a ^ 2) =
      (Problem520.freshProduct S : ℝ) ^ (-(1 + a)) := by
  unfold harperRankinEulerRadius Problem520.freshProduct
  have hlocal (p : ℕ) : ((p : ℝ) ^ (-(1 + a) / 2)) ^ 2 =
      (p : ℝ) ^ (-(1 + a)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
    congr 1
    norm_num
  simp_rw [hlocal]
  rw [Real.finsetProd_rpow]
  · rw [Nat.cast_prod]
  · intro p hp
    positivity



theorem candidate_rankinNormalizer_le_dirichletMass (y : ℕ) {a : ℝ} (ha : 0 < a) :
    harperRankinPrimeEnergyNormalizer y a ≤
      ∑' n : ℕ, (n : ℝ) ^ (-(1 + a)) := by
  let P : Finset ℕ := (y + 1).primesBelow
  have hinj : Set.InjOn Problem520.freshProduct (↑P.powerset : Set (Finset ℕ)) := by
    intro S hS T hT heq
    have hSp : ∀ p ∈ S, p.Prime := fun p hp =>
      Nat.prime_of_mem_primesBelow ((Finset.mem_powerset.mp hS) hp)
    have hTp : ∀ p ∈ T, p.Prime := fun p hp =>
      Nat.prime_of_mem_primesBelow ((Finset.mem_powerset.mp hT) hp)
    have h := congrArg Nat.primeFactors heq
    simpa only [Problem520.freshProduct_primeFactors hSp,
      Problem520.freshProduct_primeFactors hTp] using h
  have hsum : Summable fun n : ℕ => (n : ℝ) ^ (-(1 + a)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  calc
    harperRankinPrimeEnergyNormalizer y a =
        ∑ S ∈ P.powerset, (Problem520.freshProduct S : ℝ) ^ (-(1 + a)) := by
      unfold harperRankinPrimeEnergyNormalizer harperRankinEulerNormalizer
      rw [Finset.prod_one_add]
      exact Finset.sum_congr rfl fun S hS => candidate_prod_rankinRadius_sq S a
    _ = ∑ n ∈ P.powerset.image Problem520.freshProduct,
        (n : ℝ) ^ (-(1 + a)) :=
      (Finset.sum_image (f := fun n : ℕ => (n : ℝ) ^ (-(1 + a))) hinj).symm
    _ ≤ _ := hsum.sum_le_tsum _ (fun n hn => Real.rpow_nonneg (Nat.cast_nonneg n) _)


theorem candidate_rankinNormalizer_upper (y : ℕ) {a : ℝ} (ha : 0 < a) :
    harperRankinPrimeEnergyNormalizer y a ≤ 1 + 1 / a := by
  have hmass := candidate_squarefree_dirichletMass_le (σ := a / 2) (by positivity)
  have heq : 2 * (a / 2) = a := by ring
  rw [heq] at hmass
  exact (candidate_rankinNormalizer_le_dirichletMass y ha).trans hmass



theorem candidate_largePrime_rankinNormalizer_upper
    {y Y : ℕ} (hy : 4 ≤ y) (hyY : y ≤ Y)
    {a : ℝ} (ha : 0 < a) (hay : a * Real.log y ≤ 1) :
    (∏ p ∈ (Y + 1).primesBelow \ (y + 1).primesBelow,
      (1 + harperRankinEulerRadius p a ^ 2)) ≤
        (1 + 1 / a) / (candidateRankinNormalizerConstant * Real.log y) := by
  have hsub : (y + 1).primesBelow ⊆ (Y + 1).primesBelow := by
    intro p hp
    rw [Nat.mem_primesBelow] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hden : 0 < candidateRankinNormalizerConstant * Real.log y :=
    mul_pos candidateRankinNormalizerConstant_pos hlog
  let R : ℝ := ∏ p ∈ (Y + 1).primesBelow \ (y + 1).primesBelow,
    (1 + harperRankinEulerRadius p a ^ 2)
  have hR : 0 ≤ R := Finset.prod_nonneg fun p hp => by positivity
  have hfactor : R * harperRankinPrimeEnergyNormalizer y a =
      harperRankinPrimeEnergyNormalizer Y a := by
    exact Finset.prod_sdiff hsub
  rw [le_div_iff₀ hden]
  calc
    R * (candidateRankinNormalizerConstant * Real.log y) ≤
        R * harperRankinPrimeEnergyNormalizer y a :=
      mul_le_mul_of_nonneg_left
        (candidate_rankinNormalizer_lower_small_shift hy ha.le hay) hR
    _ = harperRankinPrimeEnergyNormalizer Y a := hfactor
    _ ≤ _ := candidate_rankinNormalizer_upper Y ha

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidatePrimeWhiteComparison.lean.
section

open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators

namespace Erdos.Problem1144




noncomputable def candidateComparisonProcess (sf : Bool) : Omega → ℝ → ℝ :=
  if sf then harperCandidateSquarefreeLogProcess else harperCandidateLogProcess

noncomputable def candidateComparisonWhite (sf : Bool) : Omega → ℝ → ℝ → ℝ → ℝ :=
  if sf then candidateSquarefreeWhiteKernel else candidateCompleteWhiteKernel

noncomputable def candidateComparisonWhiteStep (sf : Bool) : Omega → ℝ → ℝ → ℝ → ℕ → ℝ → ℝ :=
  if sf then candidateSquarefreeWhiteStepKernel else candidateCompleteWhiteStepKernel

noncomputable def candidateComparisonPrimeEnergy (sf : Bool) : Omega → ℝ → ℝ → ℝ → ℕ → ℝ :=
  if sf then candidateSquarefreePrimeStepEnergy else candidatePrimeStepEnergy


def candidatePrimeWhiteIndex (T h : ℝ) (n : ℕ) : Type :=
  Σ j : Fin n, ↥(candidateLogPrimeBin (T + (j : ℝ) * h) h)

noncomputable instance (T h : ℝ) (n : ℕ) : Fintype (candidatePrimeWhiteIndex T h n) :=
  inferInstanceAs (Fintype (Σ j : Fin n, ↥(candidateLogPrimeBin (T + (j : ℝ) * h) h)))
noncomputable instance (T h : ℝ) (n : ℕ) : DecidableEq (candidatePrimeWhiteIndex T h n) :=
  Classical.decEq _
instance (T h : ℝ) (n : ℕ) : MeasurableSpace (candidatePrimeWhiteIndex T h n) := ⊤
instance (T h : ℝ) (n : ℕ) : MeasurableSingletonClass (candidatePrimeWhiteIndex T h n) :=
  ⟨fun _ ↦ trivial⟩

noncomputable def candidateComparisonEndpoint (sf : Bool) (ω : Omega) (t T h : ℝ) (j : ℕ) : ℝ :=
  candidateComparisonProcess sf ω (t - (T + (j : ℝ) * h + h)) /
    Real.sqrt (T + (j : ℝ) * h + h)

noncomputable def candidateComparisonBinMass (T h : ℝ) (j : ℕ) : ℝ :=
  ∑ p ∈ candidateLogPrimeBin (T + (j : ℝ) * h) h, Real.log (p : ℝ) / p

noncomputable def candidateComparisonPrime (sf : Bool) (ω : Omega) (t T h : ℝ) (n : ℕ)
    (q : candidatePrimeWhiteIndex T h n) : ℝ :=
  candidateComparisonProcess sf ω (t - Real.log (q.2.val : ℝ)) /
    Real.sqrt (Real.log (q.2.val : ℝ)) * Real.sqrt (Real.log (q.2.val : ℝ) / q.2.val)

noncomputable def candidateComparisonPrimeStep (sf : Bool) (ω : Omega) (t T h : ℝ) (n : ℕ)
    (q : candidatePrimeWhiteIndex T h n) : ℝ :=
  candidateComparisonEndpoint sf ω t T h q.1.val *
    Real.sqrt (Real.log (q.2.val : ℝ) / q.2.val)

noncomputable def candidateComparisonMassBin (sf : Bool) (ω : Omega) (t T h : ℝ) (n : ℕ)
    (j : Fin n) : ℝ :=
  candidateComparisonEndpoint sf ω t T h j * Real.sqrt (candidateComparisonBinMass T h j)

noncomputable def candidateComparisonWhiteBin (sf : Bool) (ω : Omega) (t T h : ℝ) (n : ℕ)
    (j : Fin n) : ℝ :=
  candidateComparisonEndpoint sf ω t T h j * Real.sqrt h

theorem measurable_candidateComparisonProcess (sf : Bool) :
    Measurable (Function.uncurry (candidateComparisonProcess sf)) := by
  cases sf
  · exact measurable_harperCandidateLogProcess
  · exact measurable_harperCandidateSquarefreeLogProcess

theorem candidate_memLp_comparisonProcess (sf : Bool) (t : ℝ) :
    MemLp (fun ω ↦ candidateComparisonProcess sf ω t) 2 mu := by
  apply (memLp_two_iff_integrable_sq
    ((measurable_candidateComparisonProcess sf).comp measurable_prodMk_right).aestronglyMeasurable).mpr
  cases sf
  · exact candidate_integrable_logProcess_sq t
  · exact candidate_integrable_squarefreeLog_pow t 2




theorem candidateComparisonPrime_eq (sf : Bool) (ω : Omega) (t T h : ℝ) (n : ℕ)
    (q : candidatePrimeWhiteIndex T h n) :
    candidateComparisonPrime sf ω t T h n q =
      candidateComparisonProcess sf ω (t - Real.log (q.2.val : ℝ)) / Real.sqrt q.2.val := by
  have hp := (Finset.mem_filter.mp q.2.property).2
  have hp0 : (0 : ℝ) < q.2.val := Nat.cast_pos.mpr hp.pos
  have hl : 0 < Real.log (q.2.val : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  unfold candidateComparisonPrime
  rw [Real.sqrt_div (le_of_lt hl)]
  field_simp



theorem candidate_comparison_primeStep_gram_eq {ι : Type*} (sf : Bool) (ω : Omega)
    (t : ι → ℝ) (T h : ℝ) (n : ℕ) :
    candidateWeightedGram Measure.count (fun i ↦ candidateComparisonPrimeStep sf ω (t i) T h n)
      (fun _ ↦ 1) =
    candidateWeightedGram Measure.count (fun i ↦ candidateComparisonMassBin sf ω (t i) T h n)
      (fun _ ↦ 1) := by
  rw [candidate_finite_gram_eq_mul_conjTranspose
    (fun i => candidateComparisonPrimeStep sf ω (t i) T h n),
    candidate_finite_gram_eq_mul_conjTranspose
      (fun i => candidateComparisonMassBin sf ω (t i) T h n)]
  have he := candidate_gaussian_bin_gram_eq
    (fun i (j : Fin n) ↦ candidateComparisonEndpoint sf ω (t i) T h j)
    (fun (j : Fin n) (p : ↥(candidateLogPrimeBin (T + (j : ℝ) * h) h)) ↦
      Real.log (p.val : ℝ) / p.val)
    (fun _ p ↦ candidate_logPrimeBin_weight_nonneg p.property)
  have hm (j : Fin n) :
      (∑ p : ↥(candidateLogPrimeBin (T + (j : ℝ) * h) h), Real.log (p.val : ℝ) / p.val) =
        candidateComparisonBinMass T h j :=
    Finset.sum_coe_sort _ (fun p : ℕ ↦ Real.log (p : ℝ) / p)
  simp_rw [hm] at he
  exact he



theorem candidate_comparison_whiteBin_gram_eq {ι : Type*} (sf : Bool) (ω : Omega)
    (t : ι → ℝ) (T : ℝ) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    candidateWeightedGram Measure.count (fun i ↦ candidateComparisonWhiteBin sf ω (t i) T h n)
      (fun _ ↦ 1) =
    candidateWeightedGram volume (fun i ↦ candidateComparisonWhiteStep sf ω (t i) T h n)
      (fun _ ↦ 1) := by
  have hs : candidateComparisonWhiteStep sf ω = fun t T h n ↦
      candidateWholeBinStep T h n (candidateComparisonEndpoint sf ω t T h) := by
    cases sf <;> rfl
  rw [hs, candidate_wholeBinStep_gram_eq hh]
  ext i k
  simp only [candidateWeightedGram, one_mul, integral_count,
    candidateComparisonWhiteBin]
  calc
    _ = ∑ j : Fin n, h * candidateComparisonEndpoint sf ω (t i) T h j *
        candidateComparisonEndpoint sf ω (t k) T h j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show candidateComparisonEndpoint sf ω (t i) T h j * Real.sqrt h *
              (candidateComparisonEndpoint sf ω (t k) T h j * Real.sqrt h) =
              (Real.sqrt h) ^ 2 * candidateComparisonEndpoint sf ω (t i) T h j *
                candidateComparisonEndpoint sf ω (t k) T h j by ring, Real.sq_sqrt hh]
    _ = _ := Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      h * candidateComparisonEndpoint sf ω (t i) T h j *
        candidateComparisonEndpoint sf ω (t k) T h j) n



theorem candidate_comparison_prime_error_eq (sf : Bool) (ω : Omega) (t T h : ℝ) (n : ℕ) :
    (∫ q, (candidateComparisonPrime sf ω t T h n q -
      candidateComparisonPrimeStep sf ω t T h n q) ^ 2 ∂Measure.count) =
        candidateComparisonPrimeEnergy sf ω t T h n := by
  rw [integral_count]
  change (∑ q : Sigma (fun j : Fin n ↦ ↥(candidateLogPrimeBin (T + (j : ℝ) * h) h)), _) = _
  rw [Fintype.sum_sigma]
  simp only [candidateComparisonPrime, candidateComparisonPrimeStep,
    ← sub_mul, mul_pow]
  have hw (j : Fin n) (p : ↥(candidateLogPrimeBin (T + (j : ℝ) * h) h)) :
      (Real.sqrt (Real.log (p.val : ℝ) / p.val)) ^ 2 = Real.log (p.val : ℝ) / p.val :=
    Real.sq_sqrt (candidate_logPrimeBin_weight_nonneg p.property)
  simp_rw [hw]
  let F (j p : ℕ) := (Real.log (p : ℝ) / p) *
    (candidateComparisonProcess sf ω (t - Real.log (p : ℝ)) / Real.sqrt (Real.log (p : ℝ)) -
      candidateComparisonEndpoint sf ω t T h j) ^ 2
  have he : (∑ j : Fin n, ∑ p : ↥(candidateLogPrimeBin (T + (j : ℝ) * h) h),
      F j p.val) = ∑ j ∈ Finset.range n,
        ∑ p ∈ candidateLogPrimeBin (T + (j : ℝ) * h) h, F j p := by
    simp_rw [Finset.sum_coe_sort _ (F _)]
    exact Fin.sum_univ_eq_sum_range
      (fun j : ℕ ↦ ∑ p ∈ candidateLogPrimeBin (T + (j : ℝ) * h) h, F j p) n
  calc
    _ = ∑ j : Fin n, ∑ p : ↥(candidateLogPrimeBin (T + (j : ℝ) * h) h), F j p.val := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro p _
      exact mul_comm _ _
    _ = _ := he
    _ = _ := by cases sf <;> rfl

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEnergyNormalizerGraph.lean.
section

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace Erdos.Problem1144



noncomputable def candidateRankinBallotConstant : ℝ :=
  (3 / 32) * Real.exp (-2 - harper1144GaussianLogFenceCertificateBudget)

theorem candidateRankinBallotConstant_pos : 0 < candidateRankinBallotConstant := by
  unfold candidateRankinBallotConstant
  positivity





theorem candidate_rankinRestrictedGraph_firstMoment_polynomial_of_probabilities
    {V : ℝ} (hV : 0 ≤ V) {y : ℕ} (hy : 4 ≤ y)
    (hsize : (1 + 4 * V) * Real.log 4 ≤ Real.log y)
    {G : Set (ℝ × Problem520.Omega)} (hG : MeasurableSet G)
    (A : ℝ → Set (Problem520.HarperPrimeCube y))
    (hsection : ∀ t omega,
      (t, omega) ∈ G ↔ Problem520.harperPrimeRestriction y omega ∈ A t)
    {delta K : ℝ} (hdelta : 0 ≤ delta) (hK : 0 ≤ K)
    (hprob : ∀ t ∈ harperLowerVerticalBand,
      delta * K ≤
        (harperRankinTiltedCubeLaw y
          (4 * V / Real.log (y : ℝ)) t).real (A t)) :
    (candidateRankinNormalizerConstant * delta / (15 * (1 + 4 * V))) * K ≤
      ∫ omega,
        harperRankinRestrictedGraphEnergy y
          (4 * V / Real.log (y : ℝ)) G omega ∂Problem520.μ := by
  let a : ℝ := 4 * V / Real.log (y : ℝ)
  let cV : ℝ := candidateRankinNormalizerConstant / (2 * (1 + 4 * V))
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hnormalizer : cV ≤
      harperRankinPrimeEnergyNormalizer y a / Real.log (y : ℝ) := by
    rw [le_div_iff₀ hlog]
    have h := candidate_rankinNormalizer_lower_polynomial hV hy hsize
    simpa only [cV, a, div_mul_eq_mul_div, mul_comm] using h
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
  have hcV : 0 ≤ cV := div_nonneg candidateRankinNormalizerConstant_pos.le (by positivity)
  have hprobNonneg : 0 ≤ (delta * K) / 6 := by positivity
  have hnormalizerNonneg :
      0 ≤ harperRankinPrimeEnergyNormalizer y a / Real.log (y : ℝ) :=
    hcV.trans hnormalizer
  calc
    (candidateRankinNormalizerConstant * delta / (15 * (1 + 4 * V))) * K =
        (4 / 5 : ℝ) * cV * ((delta * K) / 6) := by
      dsimp only [cV]
      field_simp
      ring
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


end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperRankinTwoHeightCorrelation.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem1144

noncomputable section










noncomputable def harperRankinTwoHeightPrimeNormalizer
    (p : ℕ) (a t s : ℝ) : ℝ :=
  ∫ b, harperRankinCoordinateFactor p a t b *
    harperRankinCoordinateFactor p a s b ∂Problem520.coin

theorem harperRankinTwoHeightPrimeNormalizer_eq
    (p : ℕ) (a t s : ℝ) :
    harperRankinTwoHeightPrimeNormalizer p a t s =
      (harperRankinCoordinateFactor p a t false *
          harperRankinCoordinateFactor p a s false +
        harperRankinCoordinateFactor p a t true *
          harperRankinCoordinateFactor p a s true) / 2 := by
  unfold harperRankinTwoHeightPrimeNormalizer
  rw [Problem520.integral_coin_bool]

theorem harperRankinCoordinateFactor_false_eq_base_sub
    (p : ℕ) (a t : ℝ) :
    harperRankinCoordinateFactor p a t false =
      harperRankinEulerNormalizer p a -
        2 * harperRankinEulerRadius p a *
          Real.cos (t * Real.log (p : ℝ)) := by
  unfold harperRankinCoordinateFactor
  rw [harperRankinEulerFactor_eq]
  simp only [Problem520.ε, Bool.false_eq_true, if_false]
  unfold harperRankinEulerNormalizer
  ring

theorem harperRankinCoordinateFactor_true_eq_base_add
    (p : ℕ) (a t : ℝ) :
    harperRankinCoordinateFactor p a t true =
      harperRankinEulerNormalizer p a +
        2 * harperRankinEulerRadius p a *
          Real.cos (t * Real.log (p : ℝ)) := by
  unfold harperRankinCoordinateFactor
  rw [harperRankinEulerFactor_eq]
  simp only [Problem520.ε, if_true]
  unfold harperRankinEulerNormalizer
  ring

theorem harperRankinCoordinateFactor_pos
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) (b : Bool) :
    0 < harperRankinCoordinateFactor p a t b := by
  let r : ℝ := harperRankinEulerRadius p a
  let c : ℝ := Real.cos (t * Real.log (p : ℝ))
  have hr : 0 ≤ r := harperRankinEulerRadius_nonneg p a
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsqrtNonneg : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have hsqrtSq : Real.sqrt (p : ℝ) ^ (2 : ℕ) = (p : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hsqrtOne : 1 < Real.sqrt (p : ℝ) := by nlinarith
  have hinvSqrtOne : (Real.sqrt (p : ℝ))⁻¹ < 1 :=
    (inv_lt_one₀ (by positivity)).2 hsqrtOne
  have hr1 : r < 1 :=
    (harperRankinEulerRadius_le_inv_sqrt hp.one_le ha).trans_lt
      hinvSqrtOne
  have hepsc : -1 ≤ Problem520.ε (fun _ ↦ b) p * c := by
    cases b
    · simp only [Problem520.ε, Bool.false_eq_true, if_false, neg_mul,
        one_mul, neg_le_neg_iff]
      exact Real.cos_le_one _
    · simp only [Problem520.ε, if_true, one_mul]
      exact Real.neg_one_le_cos _
  have hlinear : 0 <
      1 + Problem520.ε (fun _ ↦ b) p * r * c := by
    have hmul := mul_le_mul_of_nonneg_left hepsc hr
    dsimp only [r, c] at hmul ⊢
    nlinarith
  unfold harperRankinCoordinateFactor harperRankinEulerFactor
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hlinear) (sq_nonneg _)


theorem harperRankinTwoHeightPrimeNormalizer_eq_correlation
    (p : ℕ) (a t s : ℝ) :
    harperRankinTwoHeightPrimeNormalizer p a t s =
      harperRankinEulerNormalizer p a ^ (2 : ℕ) +
        4 * harperRankinEulerRadius p a ^ (2 : ℕ) *
          Real.cos (t * Real.log (p : ℝ)) *
          Real.cos (s * Real.log (p : ℝ)) := by
  rw [harperRankinTwoHeightPrimeNormalizer_eq,
    harperRankinCoordinateFactor_false_eq_base_sub,
    harperRankinCoordinateFactor_false_eq_base_sub,
    harperRankinCoordinateFactor_true_eq_base_add,
    harperRankinCoordinateFactor_true_eq_base_add]
  ring

theorem harperRankinTwoHeightPrimeNormalizer_pos
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    0 < harperRankinTwoHeightPrimeNormalizer p a t s := by
  rw [harperRankinTwoHeightPrimeNormalizer_eq]
  exact div_pos
    (add_pos
      (mul_pos (harperRankinCoordinateFactor_pos hp ha t false)
        (harperRankinCoordinateFactor_pos hp ha s false))
      (mul_pos (harperRankinCoordinateFactor_pos hp ha t true)
        (harperRankinCoordinateFactor_pos hp ha s true)))
    (by norm_num)


noncomputable def harperRankinTwoHeightPrimeCorrelation
    (p : ℕ) (a t s : ℝ) : ℝ :=
  harperRankinTwoHeightPrimeNormalizer p a t s /
    harperRankinEulerNormalizer p a ^ (2 : ℕ)

theorem harperRankinTwoHeightPrimeCorrelation_eq
    (p : ℕ) (a t s : ℝ) :
    harperRankinTwoHeightPrimeCorrelation p a t s =
      1 +
        (4 * harperRankinEulerRadius p a ^ (2 : ℕ) *
          Real.cos (t * Real.log (p : ℝ)) *
          Real.cos (s * Real.log (p : ℝ))) /
            harperRankinEulerNormalizer p a ^ (2 : ℕ) := by
  unfold harperRankinTwoHeightPrimeCorrelation
  rw [harperRankinTwoHeightPrimeNormalizer_eq_correlation]
  have hden : harperRankinEulerNormalizer p a ^ (2 : ℕ) ≠ 0 := by
    exact pow_ne_zero _ (harperRankinEulerNormalizer_pos p a).ne'
  rw [add_div, div_self hden]

theorem harperRankinTwoHeightPrimeCorrelation_pos
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    0 < harperRankinTwoHeightPrimeCorrelation p a t s := by
  unfold harperRankinTwoHeightPrimeCorrelation
  exact div_pos (harperRankinTwoHeightPrimeNormalizer_pos hp ha t s)
    (pow_pos (harperRankinEulerNormalizer_pos p a) _)

private theorem four_mul_div_one_add_sq_le_linear_add_twelve_sq_rankin
    {r c : ℝ} (hr : 0 ≤ r) (hc : -1 ≤ c) :
    4 * c * r / (1 + r) ^ (2 : ℕ) ≤
      4 * c * r + 12 * r ^ (2 : ℕ) := by
  have hden : 0 < (1 + r) ^ (2 : ℕ) := by positivity
  have hdelta : 0 ≤ (1 + r) ^ (2 : ℕ) - 1 := by nlinarith
  have hcmul :
      -(1 + r) ^ (2 : ℕ) + 1 ≤
        c * ((1 + r) ^ (2 : ℕ) - 1) := by
    have := mul_le_mul_of_nonneg_right hc hdelta
    nlinarith
  apply (div_le_iff₀ hden).2
  nlinarith [sq_nonneg r, mul_nonneg hr (sq_nonneg r)]

theorem log_harperRankinTwoHeightPrimeCorrelation_le
    {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    Real.log (harperRankinTwoHeightPrimeCorrelation p a t s) ≤
      4 * harperRankinEulerRadius p a ^ (2 : ℕ) *
          Real.cos (t * Real.log (p : ℝ)) *
          Real.cos (s * Real.log (p : ℝ)) +
        12 * harperRankinEulerRadius p a ^ (4 : ℕ) := by
  let r : ℝ := harperRankinEulerRadius p a ^ (2 : ℕ)
  let c : ℝ := Real.cos (t * Real.log (p : ℝ)) *
    Real.cos (s * Real.log (p : ℝ))
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have habs : |c| ≤ 1 := by
    dsimp only [c]
    rw [abs_mul]
    exact (mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hc : -1 ≤ c := (abs_le.mp habs).1
  have hnormalizer : harperRankinEulerNormalizer p a = 1 + r := by
    rfl
  have hlinear :
      harperRankinTwoHeightPrimeCorrelation p a t s - 1 ≤
        4 * c * r + 12 * r ^ (2 : ℕ) := by
    rw [harperRankinTwoHeightPrimeCorrelation_eq]
    simp only [add_sub_cancel_left, hnormalizer]
    have hmain :=
      four_mul_div_one_add_sq_le_linear_add_twelve_sq_rankin hr hc
    dsimp only [c, r] at hmain ⊢
    convert hmain using 1 <;> ring
  exact (Real.log_le_sub_one_of_pos
    (harperRankinTwoHeightPrimeCorrelation_pos hp ha t s)).trans (by
      dsimp only [c, r] at hlinear ⊢
      nlinarith)


noncomputable def harperRankinTwoHeightCorrelation
    (y : ℕ) (a t s : ℝ) : ℝ :=
  ∏ p : Problem520.HarperPrimeIndex y,
    harperRankinTwoHeightPrimeCorrelation p.1 a t s

theorem harperRankinTwoHeightCorrelation_pos
    (y : ℕ) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    0 < harperRankinTwoHeightCorrelation y a t s := by
  unfold harperRankinTwoHeightCorrelation
  exact Finset.prod_pos fun p _hp ↦
    harperRankinTwoHeightPrimeCorrelation_pos
      (Nat.prime_of_mem_primesBelow p.property) ha t s


noncomputable def harperRankinPrimeCosineKernel
    (y : ℕ) (a u : ℝ) : ℝ :=
  ∑ p : Problem520.HarperPrimeIndex y,
    harperRankinEulerRadius p.1 a ^ (2 : ℕ) *
      Real.cos (u * Real.log (p.1 : ℝ))

theorem log_harperRankinTwoHeightCorrelation_le_differenceKernel
    (y : ℕ) {a : ℝ} (ha : 0 ≤ a) (t s : ℝ) :
    Real.log (harperRankinTwoHeightCorrelation y a t s) ≤
      2 * harperRankinPrimeCosineKernel y a (t - s) +
        2 * harperRankinPrimeCosineKernel y a (t + s) + 12 := by
  rw [harperRankinTwoHeightCorrelation, Real.log_prod]
  · calc
      (∑ p : Problem520.HarperPrimeIndex y,
          Real.log (harperRankinTwoHeightPrimeCorrelation p.1 a t s)) ≤
          ∑ p : Problem520.HarperPrimeIndex y,
            (4 * harperRankinEulerRadius p.1 a ^ (2 : ℕ) *
                Real.cos (t * Real.log (p.1 : ℝ)) *
                Real.cos (s * Real.log (p.1 : ℝ)) +
              12 * harperRankinEulerRadius p.1 a ^ (4 : ℕ)) := by
        exact Finset.sum_le_sum fun p _hp ↦
          log_harperRankinTwoHeightPrimeCorrelation_le
            (Nat.prime_of_mem_primesBelow p.property) ha t s
      _ = 2 * harperRankinPrimeCosineKernel y a (t - s) +
            2 * harperRankinPrimeCosineKernel y a (t + s) +
            12 * ∑ p : Problem520.HarperPrimeIndex y,
              harperRankinEulerRadius p.1 a ^ (4 : ℕ) := by
        unfold harperRankinPrimeCosineKernel
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _hp
        have hsub :
            (t - s) * Real.log (p.1 : ℝ) =
              t * Real.log (p.1 : ℝ) - s * Real.log (p.1 : ℝ) := by ring
        have hadd :
            (t + s) * Real.log (p.1 : ℝ) =
              t * Real.log (p.1 : ℝ) + s * Real.log (p.1 : ℝ) := by ring
        rw [hsub, hadd, Real.cos_sub, Real.cos_add]
        ring
      _ ≤ _ := by
        have hquartic :
            (∑ p : Problem520.HarperPrimeIndex y,
              harperRankinEulerRadius p.1 a ^ (4 : ℕ)) ≤ 1 := by
          calc
            _ ≤ ∑ p : Problem520.HarperPrimeIndex y,
                (p.1 : ℝ)⁻¹ ^ (2 : ℕ) := by
              apply Finset.sum_le_sum
              intro p _hp
              have hr := harperRankinEulerRadius_le_inv_sqrt
                (Nat.prime_of_mem_primesBelow p.property).one_le ha
              have hr0 := harperRankinEulerRadius_nonneg p.1 a
              have hsqrtSq : Real.sqrt (p.1 : ℝ) ^ (2 : ℕ) =
                  (p.1 : ℝ) := Real.sq_sqrt (by positivity)
              have hsq : harperRankinEulerRadius p.1 a ^ (2 : ℕ) ≤
                  (p.1 : ℝ)⁻¹ := by
                calc
                  harperRankinEulerRadius p.1 a ^ (2 : ℕ) ≤
                      (Real.sqrt (p.1 : ℝ))⁻¹ ^ (2 : ℕ) :=
                    pow_le_pow_left₀ hr0 hr 2
                  _ = (p.1 : ℝ)⁻¹ := by
                    rw [inv_pow, hsqrtSq]
              have hsquare := pow_le_pow_left₀ (sq_nonneg _) hsq 2
              simpa only [← pow_mul] using hsquare
            _ = harperPrimeSquareBudget y := rfl
            _ ≤ 1 := harperPrimeSquareBudget_le_one y
        nlinarith
  · intro p _hp
    exact (harperRankinTwoHeightPrimeCorrelation_pos
      (Nat.prime_of_mem_primesBelow p.property) ha t s).ne'

private theorem one_sub_rpow_neg_le_mul_log_rankin
    {p a : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) :
    1 - p ^ (-a) ≤ a * Real.log p := by
  have hpPos : 0 < p := zero_lt_one.trans_le hp
  have hexp := Real.add_one_le_exp (-a * Real.log p)
  have hrpow : p ^ (-a) = Real.exp (-a * Real.log p) := by
    rw [Real.rpow_def_of_pos hpPos]
    congr 1
    ring
  rw [← hrpow] at hexp
  linarith



theorem harperRankinPrimeCosineKernel_le_critical_add_loss
    (y : ℕ) {a : ℝ} (ha : 0 ≤ a) (u : ℝ) :
    harperRankinPrimeCosineKernel y a u ≤
      harperPrimeCosineKernel y u +
        a * Problem520.weightedPrimeReciprocalPrefix y := by
  rw [show Problem520.weightedPrimeReciprocalPrefix y =
      ∑ p : Problem520.HarperPrimeIndex y,
        Real.log (p.1 : ℝ) * (p.1 : ℝ)⁻¹ by
    unfold Problem520.weightedPrimeReciprocalPrefix
    calc
      (∑ p ∈ (y + 1).primesBelow,
          Real.log (p : ℝ) / (p : ℝ)) =
          ∑ p : Problem520.HarperPrimeIndex y,
            Real.log (p.1 : ℝ) / (p.1 : ℝ) :=
        (Finset.sum_coe_sort ((y + 1).primesBelow)
          (fun p ↦ Real.log (p : ℝ) / (p : ℝ))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p hp
        ring]
  unfold harperRankinPrimeCosineKernel harperPrimeCosineKernel
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _hp
  let x : ℝ := (p.1 : ℝ)⁻¹
  let q : ℝ := harperRankinEulerRadius p.1 a ^ (2 : ℕ)
  let c : ℝ := Real.cos (u * Real.log (p.1 : ℝ))
  have hpPrime := Nat.prime_of_mem_primesBelow p.property
  have hpOneR : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hpPrime.one_le
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hqle : q ≤ x := by
    dsimp only [q, x]
    rw [harperRankinEulerRadius_sq_eq_inv_mul_rpow_neg hpPrime.pos a]
    exact mul_le_of_le_one_right (by positivity)
      (rpow_neg_le_one_of_one_le hpOneR ha)
  have hc : -1 ≤ c := by
    dsimp only [c]
    exact Real.neg_one_le_cos _
  have hlinear : c * q ≤ c * x + (x - q) := by
    have := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hqle)
    nlinarith
  have hloss : x - q ≤ a * (Real.log (p.1 : ℝ) * x) := by
    have hlocal := one_sub_rpow_neg_le_mul_log_rankin hpOneR ha
    dsimp only [x, q]
    rw [harperRankinEulerRadius_sq_eq_inv_mul_rpow_neg hpPrime.pos a]
    calc
      (p.1 : ℝ)⁻¹ - (p.1 : ℝ)⁻¹ * (p.1 : ℝ) ^ (-a) =
          (p.1 : ℝ)⁻¹ * (1 - (p.1 : ℝ) ^ (-a)) := by ring
      _ ≤ (p.1 : ℝ)⁻¹ * (a * Real.log (p.1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlocal (by positivity)
      _ = a * (Real.log (p.1 : ℝ) * (p.1 : ℝ)⁻¹) := by ring
  dsimp only [c, q, x] at hlinear hloss ⊢
  linarith



theorem harperRankinTwoHeightCorrelation_le_criticalKernel_fixedShift
    {V : ℝ} (hV : 0 ≤ V) {y : ℕ} (hy : 4 ≤ y) (t s : ℝ) :
    harperRankinTwoHeightCorrelation y
        (4 * V / Real.log (y : ℝ)) t s ≤
      Real.exp
        (2 * harperPrimeCosineKernel y (t - s) +
          2 * harperPrimeCosineKernel y (t + s) + 12 +
          16 * V * (1 + (Real.log 4 + 4) / Real.log 4)) := by
  let a : ℝ := 4 * V / Real.log (y : ℝ)
  have hlog : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  rw [← Real.exp_log (harperRankinTwoHeightCorrelation_pos y ha t s)]
  apply Real.exp_le_exp.mpr
  refine (log_harperRankinTwoHeightCorrelation_le_differenceKernel
    y ha t s).trans ?_
  have hdiff := harperRankinPrimeCosineKernel_le_critical_add_loss
    y ha (t - s)
  have hsum := harperRankinPrimeCosineKernel_le_critical_add_loss
    y ha (t + s)
  have hweighted := Problem520.weightedPrimeReciprocalPrefix_le_log_add_const
    (show 1 ≤ y by omega)
  have hlog4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hlog4y : Real.log (4 : ℝ) ≤ Real.log (y : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hy)
  have hratio :
      (Real.log (y : ℝ) + (Real.log 4 + 4)) /
          Real.log (y : ℝ) ≤
        1 + (Real.log 4 + 4) / Real.log 4 := by
    rw [add_div, div_self hlog.ne']
    have hinv : (Real.log (y : ℝ))⁻¹ ≤ (Real.log 4)⁻¹ :=
      (inv_le_inv₀ hlog hlog4).2 hlog4y
    gcongr
  have haloss :
      a * Problem520.weightedPrimeReciprocalPrefix y ≤
        4 * V * (1 + (Real.log 4 + 4) / Real.log 4) := by
    calc
      a * Problem520.weightedPrimeReciprocalPrefix y ≤
          a * (Real.log (y : ℝ) + (Real.log 4 + 4)) := by gcongr
      _ = 4 * V *
          ((Real.log (y : ℝ) + (Real.log 4 + 4)) /
            Real.log (y : ℝ)) := by dsimp only [a]; ring
      _ ≤ _ := by gcongr
  dsimp only [a] at hdiff hsum
  linarith


end


end Problem1144
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateScheduleAssembly.lean.
section

open MeasureTheory Filter Set
open scoped BigOperators Topology

namespace Erdos.Problem1144



def CandidateScheduledLaplaceStatement : Prop :=
  ∀ (M : ℕ) (s : Finset ℕ) (η : s → Bool), ∀ᶠ T : ℝ in atTop,
    ∀ᵐ ω ∂candidateCylinderLaw s η, ω ∈ candidateUpperEnvelope M →
      IntegrableOn (fun t => Real.exp (-t / T) * harperCandidateLogProcess ω t) (Ioi 0) ∧
      0 ≤ ∫ t in Ioi 0, Real.exp (-t / T) * harperCandidateLogProcess ω t



def CandidateScheduledLaplacePositivityStatement : Prop :=
  ∀ (M : ℕ) (s : Finset ℕ) (η : s → Bool), ∀ᶠ T : ℝ in atTop,
    ∀ᵐ ω ∂candidateCylinderLaw s η, ω ∈ candidateUpperEnvelope M →
      0 ≤ ∫ t in Ioi 0, Real.exp (-t / T) * harperCandidateLogProcess ω t

theorem candidateScheduledLaplaceStatement_of_positivity
    (h : CandidateScheduledLaplacePositivityStatement) :
    CandidateScheduledLaplaceStatement := by
  intro M s η
  filter_upwards [h M s η, eventually_gt_atTop (0 : ℝ)] with T hpos hT
  filter_upwards [hpos, candidateCylinderLaw_ae_integrable_laplace s η hT] with ω hp hi
  intro hω
  exact ⟨hi, hp hω⟩





def CandidateScheduledRobustCrossingStatement (α β κ ρ p0 : ℝ) : Prop :=
  ∀ (s : Finset ℕ) (η : s → Bool) (b K ε : ℝ), 0 < K → 0 < ε →
    ∀ᶠ T : ℝ in atTop, ∀ k < candidateScheduleN α β κ T,
      ∀ shift ∈ Ioc (0 : ℝ) (2 * Real.pi),
      p0 - ε ≤ (candidateCylinderLaw s η).real
        {ω | ∃ i ∈ candidateRetainedIndices
          (fun ω (i : Fin (candidateScheduleM κ T)) =>
            harperCandidateLogOld ω (candidateScheduleX T)
              (candidateSchedulePoint α κ T k i shift)) b ρ ω,
          K < |harperCandidateLogFresh ω (candidateScheduleX T)
            (candidateSchedulePoint α κ T k i shift)|}



theorem candidateLogCylinderScreenStatement_of_scheduledInputs
    {α β κ ρ p0 : ℝ} (hα : 1 < α) (hαβ : α < β) (hβ : β < 4 / 3) (hκ : 0 < κ)
    (hLaplace : CandidateScheduledLaplaceStatement)
    (hCross : CandidateScheduledRobustCrossingStatement α β κ ρ p0) :
    CandidateLogCylinderScreenStatementWithMass ρ p0 := by
  intro M s η ε hε
  let q : ℝ := (candidateCylinderLaw s η).real (candidateUpperEnvelope M)
  obtain ⟨b, hb, hbudget⟩ := candidateSchedule_exists_threshold_tailBudget hαβ hκ q M hε
  have hK : 0 < (M : ℝ) + b := add_pos_of_nonneg_of_pos (Nat.cast_nonneg M) hb
  have hgood : ∀ᶠ T : ℝ in atTop,
      0 < T ∧ 0 < candidateScheduleM κ T ∧ 0 < candidateScheduleN α β κ T ∧
      (∀ p ∈ s, p ≤ candidateScheduleX T) ∧
      (∀ t ≤ β * T, ⌊Real.exp t⌋₊ < candidateScheduleX T ^ 2) ∧
      2 * ((1 - q) * (β - α) * T + Real.exp β * M * T / b) /
        (candidateScheduleN α β κ T * candidateScheduleL κ T) ≤ 2 * (1 - q) + ε ∧
      (∀ᵐ ω ∂candidateCylinderLaw s η, ω ∈ candidateUpperEnvelope M →
        IntegrableOn (fun t => Real.exp (-t / T) * harperCandidateLogProcess ω t) (Ioi 0) ∧
        0 ≤ ∫ t in Ioi 0, Real.exp (-t / T) * harperCandidateLogProcess ω t) ∧
      (∀ k < candidateScheduleN α β κ T, ∀ shift ∈ Ioc (0 : ℝ) (2 * Real.pi),
        p0 - ε ≤ (candidateCylinderLaw s η).real
          {ω | ∃ i ∈ candidateRetainedIndices
            (fun ω (i : Fin (candidateScheduleM κ T)) =>
              harperCandidateLogOld ω (candidateScheduleX T)
                (candidateSchedulePoint α κ T k i shift)) b ρ ω,
            (M : ℝ) + b < |harperCandidateLogFresh ω (candidateScheduleX T)
              (candidateSchedulePoint α κ T k i shift)|}) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      (candidateScheduleM_tendsto hκ).eventually_gt_atTop 0,
      (candidateScheduleN_tendsto hαβ hκ).eventually_gt_atTop 0,
      candidateSchedule_eventually_prefix s,
      candidateSchedule_eventually_cutoff_square (show β < 2 by linarith),
      hbudget, hLaplace M s η, hCross s η b (M + b) ε hK hε]
      with T hT hm hn hs hc hbgt hl hx
    exact ⟨hT, hm, hn, hs, hc, hbgt, hl, hx⟩
  obtain ⟨T, hT, hm, hn, hs, hcut, hbudgetT, hpaths, hcrossT⟩ := hgood.exists
  have hcover := candidateSchedule_cover (κ := κ) hαβ.le hT.le
  obtain ⟨k, hk, shift, hshift, hmem, havg⟩ :=
    candidate_exists_log_grid_old_negative_average_le M s η (candidateScheduleX T) hs
      hT (by linarith : 0 ≤ α) hαβ.le hb hm hn (by positivity : 0 < 2 * Real.pi)
      (by simpa only [candidateScheduleL] using hcover)
      (fun t ht => hcut t ht.2) hpaths
  refine ⟨candidateScheduleX T, candidateScheduleM κ T,
    (fun i => candidateSchedulePoint α κ T k i shift), b, hm, hs, ?_, ?_, ?_⟩
  · intro i
    have hi := hmem i i.isLt
    constructor
    · exact (mul_nonneg (show 0 ≤ α by linarith) hT.le).trans hi.1.le
    · exact hcut _ hi.2
  · have hmean :
        (∑ i : Fin (candidateScheduleM κ T), (candidateCylinderLaw s η).real
          {ω | harperCandidateLogOld ω (candidateScheduleX T)
            (candidateSchedulePoint α κ T k i shift) < -b}) / candidateScheduleM κ T ≤
          2 * (1 - q) + ε := by
      have hh := havg.trans (by simpa only [candidateScheduleL, mul_assoc] using hbudgetT)
      rw [Finset.sum_range] at hh
      simpa only [candidateSchedulePoint, candidateScheduleL] using hh
    exact (div_le_iff₀ (Nat.cast_pos.mpr hm)).mp hmean
  · exact hcrossT k hk shift hshift



theorem erdos1144_of_candidateScheduledInputs
    {α β κ ρ p0 : ℝ} (hα : 1 < α) (hαβ : α < β) (hβ : β < 4 / 3)
    (hκ : 0 < κ) (hρ : ρ < 1) (hp0 : 0 < p0)
    (hLaplace : CandidateScheduledLaplaceStatement)
    (hCross : CandidateScheduledRobustCrossingStatement α β κ ρ p0) :
    Erdos1144 :=
  erdos1144_of_candidateLogCylinderScreenStatementWithMass hρ hp0
    (candidateLogCylinderScreenStatement_of_scheduledInputs hα hαβ hβ hκ hLaplace hCross)



theorem erdos1144_of_candidateScheduledPositivityAndCrossing
    {α β κ ρ p0 : ℝ} (hα : 1 < α) (hαβ : α < β) (hβ : β < 4 / 3)
    (hκ : 0 < κ) (hρ : ρ < 1) (hp0 : 0 < p0)
    (hPositive : CandidateScheduledLaplacePositivityStatement)
    (hCross : CandidateScheduledRobustCrossingStatement α β κ ρ p0) :
    Erdos1144 :=
  erdos1144_of_candidateScheduledInputs hα hαβ hβ hκ hρ hp0
    (candidateScheduledLaplaceStatement_of_positivity hPositive) hCross



theorem candidateScheduledLaplacePositivity : CandidateScheduledLaplacePositivityStatement := by
  intro M s η
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  filter_upwards [candidateCylinderLaw_ae_laplace_nonneg s η hT] with ω hω
  exact fun _ => hω



theorem erdos1144_of_candidateScheduledRobustCrossing
    {α β κ ρ p0 : ℝ} (hα : 1 < α) (hαβ : α < β) (hβ : β < 4 / 3)
    (hκ : 0 < κ) (hρ : ρ < 1) (hp0 : 0 < p0)
    (hCross : CandidateScheduledRobustCrossingStatement α β κ ρ p0) : Erdos1144 :=
  erdos1144_of_candidateScheduledPositivityAndCrossing hα hαβ hβ hκ hρ hp0
    candidateScheduledLaplacePositivity hCross

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovariancePerronKernel.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section


def candidateCovariancePhase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

private theorem phase_add (x y : ℝ) :
    candidateCovariancePhase (x + y) = candidateCovariancePhase x * candidateCovariancePhase y := by
  simp only [candidateCovariancePhase, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_conj (x : ℝ) :
    starRingEnd ℂ (candidateCovariancePhase x) = candidateCovariancePhase (-x) := by
  rw [candidateCovariancePhase, ← Complex.exp_conj]
  simp [candidateCovariancePhase]

private theorem phase_norm (x : ℝ) : ‖candidateCovariancePhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x


def candidateCovarianceMeasureKernel (ρ : Measure ℝ) (w : ℝ → ℂ) (h : ℝ) : ℂ :=
  ∫ r, w r * candidateCovariancePhase (-h * r) ∂ρ


def candidateCovarianceBandInverse (A : ℝ → ℂ) (H u : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ τ in Icc (-H) H, A τ * candidateCovariancePhase (u * τ)



def candidateCovarianceWhiteKernel (T B h : ℝ) : ℂ :=
  candidateCovarianceMeasureKernel (volume.restrict (Icc T B))
    (fun r => ((1 / r : ℝ) : ℂ)) h




theorem candidate_band_covariance_eq_measureKernel
    (ρ : Measure ℝ) [SFinite ρ] (w A : ℝ → ℂ) (H u v : ℝ)
    (hwm : Measurable w) (hwi : Integrable w ρ)
    (hAm : Measurable A) (hAi : IntegrableOn A (Icc (-H) H)) :
    (∫ r, w r * candidateCovarianceBandInverse A H (u - r) *
      starRingEnd ℂ (candidateCovarianceBandInverse A H (v - r)) ∂ρ) =
    (2 * Real.pi : ℂ)⁻¹ ^ 2 * ∫ z : ℝ × ℝ,
      A z.1 * starRingEnd ℂ (A z.2) * candidateCovariancePhase (u * z.1 - v * z.2) *
        candidateCovarianceMeasureKernel ρ w (z.1 - z.2)
        ∂(volume.restrict (Icc (-H) H)).prod (volume.restrict (Icc (-H) H)) := by
  let ν : Measure ℝ := volume.restrict (Icc (-H) H)
  let Q : ℝ → ℝ × ℝ → ℂ := fun r z =>
    w r * (A z.1 * candidateCovariancePhase ((u - r) * z.1)) *
      starRingEnd ℂ (A z.2 * candidateCovariancePhase ((v - r) * z.2))
  have hQm : Measurable (Function.uncurry Q) := by
    have ha₁ : Measurable (fun z : ℝ × (ℝ × ℝ) => A z.2.1) := hAm.comp measurable_snd.fst
    have ha₂ : Measurable (fun z : ℝ × (ℝ × ℝ) => A z.2.2) := hAm.comp measurable_snd.snd
    have hw : Measurable (fun z : ℝ × (ℝ × ℝ) => w z.1) := hwm.comp measurable_fst
    unfold Q Function.uncurry candidateCovariancePhase
    fun_prop
  have hQi : Integrable (Function.uncurry Q) (ρ.prod (ν.prod ν)) := by
    apply (hwi.norm.mul_prod (hAi.norm.mul_prod hAi.norm)).mono' hQm.aestronglyMeasurable
    exact ae_of_all _ fun z => by
      simp only [Function.uncurry, Q, norm_mul, Complex.norm_conj, phase_norm, mul_one]
      exact le_of_eq (by ring)
  have hQleft (r : ℝ) : (∫ z : ℝ × ℝ, Q r z ∂ν.prod ν) =
      w r * (∫ τ, A τ * candidateCovariancePhase ((u - r) * τ) ∂ν) *
        starRingEnd ℂ (∫ τ, A τ * candidateCovariancePhase ((v - r) * τ) ∂ν) := by
    unfold Q
    simp_rw [mul_assoc (w r)]
    calc
      _ = w r * ∫ z : ℝ × ℝ,
          (A z.1 * candidateCovariancePhase ((u - r) * z.1)) *
            starRingEnd ℂ (A z.2 * candidateCovariancePhase ((v - r) * z.2)) ∂ν.prod ν :=
        integral_const_mul _ _
      _ = _ := by
        apply congrArg (fun z : ℂ => w r * z)
        have hp := integral_prod_mul (μ := ν) (ν := ν)
          (fun τ => A τ * candidateCovariancePhase ((u - r) * τ))
          (fun τ => starRingEnd ℂ (A τ * candidateCovariancePhase ((v - r) * τ)))
        rw [integral_conj] at hp
        exact hp
  have hQright (z : ℝ × ℝ) : (∫ r, Q r z ∂ρ) =
      A z.1 * starRingEnd ℂ (A z.2) * candidateCovariancePhase (u * z.1 - v * z.2) *
        candidateCovarianceMeasureKernel ρ w (z.1 - z.2) := by
    have he (r : ℝ) : Q r z =
        (A z.1 * starRingEnd ℂ (A z.2) * candidateCovariancePhase (u * z.1 - v * z.2)) *
          (w r * candidateCovariancePhase (-(z.1 - z.2) * r)) := by
      have hp : candidateCovariancePhase ((u - r) * z.1) *
          candidateCovariancePhase (-((v - r) * z.2)) =
          candidateCovariancePhase (u * z.1 - v * z.2) *
            candidateCovariancePhase (-(z.1 - z.2) * r) := by
        rw [← phase_add, ← phase_add]
        congr 1
        ring
      simp only [Q, map_mul, phase_conj]
      calc
        _ = (w r * A z.1 * starRingEnd ℂ (A z.2)) *
            (candidateCovariancePhase ((u - r) * z.1) *
              candidateCovariancePhase (-((v - r) * z.2))) := by ring
        _ = _ := by rw [hp]; ring
    simp_rw [he]
    exact integral_const_mul _ _
  have hswap := integral_integral_swap hQi
  simp_rw [hQleft, hQright] at hswap
  calc
    _ = (2 * Real.pi : ℂ)⁻¹ ^ 2 *
        ∫ r, w r * (∫ τ, A τ * candidateCovariancePhase ((u - r) * τ) ∂ν) *
          starRingEnd ℂ (∫ τ, A τ * candidateCovariancePhase ((v - r) * τ) ∂ν) ∂ρ := by
      calc
        _ = ∫ r, (2 * Real.pi : ℂ)⁻¹ ^ 2 *
            (w r * (∫ τ, A τ * candidateCovariancePhase ((u - r) * τ) ∂ν) *
              starRingEnd ℂ (∫ τ, A τ * candidateCovariancePhase ((v - r) * τ) ∂ν)) ∂ρ := by
          apply integral_congr_ae
          exact ae_of_all _ fun r => by
            simp only [candidateCovarianceBandInverse, map_mul, map_inv₀,
              map_ofNat, Complex.conj_ofReal]
            ring
        _ = _ := integral_const_mul _ _
    _ = _ := by rw [hswap]


theorem candidate_continuous_criticalEulerAngularApprox (Y : ℕ) (ω : Omega) :
    Continuous (candidateEulerAngularApprox Y 0 ω) := by
  unfold candidateEulerAngularApprox
  have hn : Continuous (fun τ : ℝ =>
      harperRankinDirichletPolynomial Y (2 * (0 : ℝ)) ω (-τ)) := by
    unfold harperRankinDirichletPolynomial
    fun_prop
  exact hn.div (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    (fun τ he => by
      have h := congrArg Complex.re he
      norm_num at h)



end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateEulerLimit.lean.
section

open Finset MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators Topology ENNReal

namespace Erdos.Problem1144
noncomputable section

private theorem integral_norm_le_half_power {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → ℂ}
    (hm : AEStronglyMeasurable F P) (h₂ : Integrable (fun ω => ‖F ω‖ ^ 2) P) :
    (∫ ω, ‖F ω‖ ∂P) ≤ (∫ ω, ‖F ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ) := by
  have hLp : MemLp F 2 P := (memLp_two_iff_integrable_sq_norm hm).mpr h₂
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P)
    (Real.holderConjugate_iff.mpr (by norm_num) : Real.HolderConjugate 2 2)
    (ae_of_all P fun ω => norm_nonneg (F ω))
    (ae_of_all P fun _ => (by norm_num : (0 : ℝ) ≤ 1))
    (by simpa using hLp.norm) (by simpa using (memLp_const (1 : ℝ) : MemLp (fun _ : Ω => (1 : ℝ)) 2 P))
  simpa only [mul_one, Real.rpow_two, one_pow, integral_const, probReal_univ,
    one_smul, Real.one_rpow, mul_one] using h

private theorem integrable_of_sq {F : Omega → ℂ}
    (hm : AEStronglyMeasurable F mu) (h₂ : Integrable (fun ω => ‖F ω‖ ^ 2) mu) :
    Integrable F mu := ((memLp_two_iff_integrable_sq_norm hm).mpr h₂).integrable (by norm_num)

private theorem measurable_integer (N : ℕ) (σ τ : ℝ) :
    Measurable fun ω => ∑ n ∈ Finset.Icc 1 N,
      candidateEulerDirichletCoefficient σ τ n * (gSquarefree ω n : ℂ) := by
  exact Finset.measurable_sum _ fun n _ => measurable_const.mul
    (Complex.measurable_ofReal.comp (measurable_gSquarefree n))

private theorem measurable_euler (Y : ℕ) (σ τ : ℝ) :
    Measurable fun ω => candidateEulerAngularApprox Y σ ω τ := by
  exact Measurable.of_uncurry_right
    (f := fun ω τ => candidateEulerAngularApprox Y σ ω τ)
    (measurable_candidateEulerAngularApprox Y σ)

private theorem measurable_full (σ τ : ℝ) :
    Measurable fun ω => candidateSquarefreeAngularFourier ω σ τ := by
  exact Measurable.of_uncurry_right
    (f := fun ω τ => candidateSquarefreeAngularFourier ω σ τ)
    (measurable_candidateSquarefreeAngularFourier σ)



theorem candidate_tendsto_eulerAngularApprox_L1 {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    Tendsto (fun Y : ℕ => ∫ ω,
      ‖candidateEulerAngularApprox Y σ ω τ - candidateSquarefreeAngularFourier ω σ τ‖ ∂mu)
      atTop (𝓝 0) := by
  let D (Y : ℕ) (ω : Omega) := ∑ n ∈ Finset.Icc 1 Y,
    candidateEulerDirichletCoefficient σ τ n * (gSquarefree ω n : ℂ)
  have hD (Y : ℕ) : Integrable (D Y) mu := integrable_of_sq
    (measurable_integer Y σ τ).aestronglyMeasurable
    (candidate_integrable_complex_squarefree_sum_norm_sq _ _)
  have hE (Y : ℕ) : Integrable (fun ω => candidateEulerAngularApprox Y σ ω τ) mu :=
    integrable_of_sq (measurable_euler Y σ τ).aestronglyMeasurable
      (candidate_integrable_eulerAngularApprox_sq Y σ τ)
  have hG : Integrable (fun ω => candidateSquarefreeAngularFourier ω σ τ) mu :=
    integrable_of_sq (measurable_full σ τ).aestronglyMeasurable
      (candidate_squarefree_fourier_second_moment hσ τ).1
  have htail : Tendsto (fun Y : ℕ => ∫ ω,
      ‖candidateEulerAngularApprox Y σ ω τ - D Y ω‖ ∂mu) atTop (𝓝 0) := by
    have hden : 0 < (σ + 1 / 2) ^ 2 + τ ^ 2 := by positivity
    have hb := (candidateEulerTailMass_tendsto hσ).div_const ((σ + 1 / 2) ^ 2 + τ ^ 2)
    simp only [zero_div] at hb
    have hl := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0 |>.comp hb
    simp only [zero_div, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hl
    apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) _ hl
    apply Eventually.of_forall
    intro Y
    exact (integral_norm_le_half_power ((hE Y).sub (hD Y)).aestronglyMeasurable
      (candidate_integrable_euler_sub_integer_sq Y σ τ)).trans
      (Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _)
        (candidate_integral_euler_sub_integer_sq_le Y hσ τ) (by norm_num))
  have hint : Tendsto (fun Y : ℕ => ∫ ω,
      ‖D Y ω - candidateSquarefreeAngularFourier ω σ τ‖ ∂mu) atTop (𝓝 0) := by
    simpa only [candidate_squarefreeLogApprox_fourier_eq _ _ hσ τ,
      candidateEulerDirichletCoefficient, D, candidateSquarefreeAngularFourier] using
      candidate_tendsto_squarefreeLogApprox_fourier_L1 hσ τ
  have hsum := htail.add hint
  simp only [zero_add] at hsum
  apply squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) _ hsum
  apply Eventually.of_forall
  intro Y
  calc
    _ ≤ ∫ ω, ‖candidateEulerAngularApprox Y σ ω τ - D Y ω‖ +
        ‖D Y ω - candidateSquarefreeAngularFourier ω σ τ‖ ∂mu :=
      integral_mono ((hE Y).sub hG).norm
        (((hE Y).sub (hD Y)).norm.add ((hD Y).sub hG).norm)
        (fun ω => norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ = _ := by
      simpa only [Pi.sub_apply] using
        integral_add ((hE Y).sub (hD Y)).norm ((hD Y).sub hG).norm


theorem candidate_integral_eulerAngularApprox_sq_le (Y : ℕ) {σ : ℝ}
    (hσ : 0 < σ) (τ : ℝ) :
    (∫ ω, ‖candidateEulerAngularApprox Y σ ω τ‖ ^ 2 ∂mu) ≤
      (∑' n : ℕ, (n : ℝ) ^ (-(1 + 2 * σ))) / ((σ + 1 / 2) ^ 2 + τ ^ 2) := by
  simp_rw [candidateEulerAngularApprox_eq_sum]
  refine (candidate_integral_complex_squarefree_sum_norm_sq_le _ _
    (fun n hn => (candidateEulerSupport_mem hn).1)).trans ?_
  calc
    (∑ n ∈ candidateEulerSupport Y, ‖candidateEulerDirichletCoefficient σ τ n‖ ^ 2) =
        (∑ n ∈ candidateEulerSupport Y, (n : ℝ) ^ (-(1 + 2 * σ))) /
          ((σ + 1 / 2) ^ 2 + τ ^ 2) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun n hn =>
        candidate_squarefree_dirichletCoefficient_norm_sq σ τ (candidateEulerSupport_mem hn).1
    _ ≤ _ := div_le_div_of_nonneg_right
      ((Real.summable_nat_rpow.mpr (by linarith : -(1 + 2 * σ) < -1)).sum_le_tsum _
        (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)) (by positivity)

private theorem integral_norm_bound {σ : ℝ} (hσ : 0 < σ) (τ : ℝ)
    {F : Omega → ℂ} (hm : AEStronglyMeasurable F mu)
    (h₂ : Integrable (fun ω => ‖F ω‖ ^ 2) mu)
    (hb : (∫ ω, ‖F ω‖ ^ 2 ∂mu) ≤
      (∑' n : ℕ, (n : ℝ) ^ (-(1 + 2 * σ))) / ((σ + 1 / 2) ^ 2 + τ ^ 2)) :
    (∫ ω, ‖F ω‖ ∂mu) ≤
      ((∑' n : ℕ, (n : ℝ) ^ (-(1 + 2 * σ))) / (σ + 1 / 2) ^ 2) ^ (1 / 2 : ℝ) := by
  refine (integral_norm_le_half_power hm h₂).trans
    (Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) (hb.trans ?_) (by norm_num))
  exact div_le_div_of_nonneg_left (tsum_nonneg fun _ => Real.rpow_nonneg (by positivity) _)
    (by positivity) (le_add_of_nonneg_right (sq_nonneg τ))




theorem candidate_eulerAngularApprox_product_L1
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {σ : ℝ} (hσ : 0 < σ) :
    (∀ Y : ℕ, Integrable (fun z : Omega × ℝ =>
      candidateEulerAngularApprox Y σ z.1 z.2 -
        candidateSquarefreeAngularFourier z.1 σ z.2) (mu.prod ν)) ∧
    Tendsto (fun Y : ℕ => ∫ z : Omega × ℝ,
      ‖candidateEulerAngularApprox Y σ z.1 z.2 -
        candidateSquarefreeAngularFourier z.1 σ z.2‖ ∂mu.prod ν) atTop (𝓝 0) := by
  let F (Y : ℕ) (z : Omega × ℝ) := candidateEulerAngularApprox Y σ z.1 z.2
  let G (z : Omega × ℝ) := candidateSquarefreeAngularFourier z.1 σ z.2
  let B := ((∑' n : ℕ, (n : ℝ) ^ (-(1 + 2 * σ))) / (σ + 1 / 2) ^ 2) ^ (1 / 2 : ℝ)
  have hB : 0 ≤ B := Real.rpow_nonneg (by positivity) _
  have hFm (Y : ℕ) : Measurable (F Y) := measurable_candidateEulerAngularApprox Y σ
  have hGm : Measurable G := measurable_candidateSquarefreeAngularFourier σ
  have hFi (Y : ℕ) (τ : ℝ) : Integrable (fun ω => F Y (ω, τ)) mu :=
    integrable_of_sq (measurable_euler Y σ τ).aestronglyMeasurable
      (candidate_integrable_eulerAngularApprox_sq Y σ τ)
  have hGi (τ : ℝ) : Integrable (fun ω => G (ω, τ)) mu :=
    integrable_of_sq (measurable_full σ τ).aestronglyMeasurable
      (candidate_squarefree_fourier_second_moment hσ τ).1
  have hFb (Y : ℕ) (τ : ℝ) : (∫ ω, ‖F Y (ω, τ)‖ ∂mu) ≤ B :=
    integral_norm_bound hσ τ (measurable_euler Y σ τ).aestronglyMeasurable
      (candidate_integrable_eulerAngularApprox_sq Y σ τ)
      (candidate_integral_eulerAngularApprox_sq_le Y hσ τ)
  have hGb (τ : ℝ) : (∫ ω, ‖G (ω, τ)‖ ∂mu) ≤ B :=
    integral_norm_bound hσ τ (measurable_full σ τ).aestronglyMeasurable
      (candidate_squarefree_fourier_second_moment hσ τ).1
      (candidate_squarefree_fourier_second_moment hσ τ).2
  have hFprod (Y : ℕ) : Integrable (F Y) (mu.prod ν) := by
    apply (integrable_prod_iff' (hFm Y).aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (hFi Y), ?_⟩
    apply (integrable_const B).mono'
      ((hFm Y).norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
    exact ae_of_all _ fun τ => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hFb Y τ
  have hGprod : Integrable G (mu.prod ν) := by
    apply (integrable_prod_iff' hGm.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hGi, ?_⟩
    apply (integrable_const B).mono'
      (hGm.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
    exact ae_of_all _ fun τ => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hGb τ
  have he (Y : ℕ) (τ : ℝ) : (∫ ω, ‖F Y (ω, τ) - G (ω, τ)‖ ∂mu) ≤ 2 * B := by
    calc
      _ ≤ ∫ ω, ‖F Y (ω, τ)‖ + ‖G (ω, τ)‖ ∂mu :=
        integral_mono ((hFi Y τ).sub (hGi τ)).norm ((hFi Y τ).norm.add (hGi τ).norm)
          (fun ω => norm_sub_le _ _)
      _ = (∫ ω, ‖F Y (ω, τ)‖ ∂mu) + ∫ ω, ‖G (ω, τ)‖ ∂mu :=
        integral_add (hFi Y τ).norm (hGi τ).norm
      _ ≤ 2 * B := by linarith [hFb Y τ, hGb τ]
  have hl := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ : ℝ => 2 * B)
    (fun Y => (((hFm Y).sub hGm).norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable)
    (integrable_const _) (fun Y => ae_of_all _ fun τ => by
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact he Y τ)
    (ae_of_all _ fun τ => candidate_tendsto_eulerAngularApprox_L1 hσ τ)
  simp only [integral_zero] at hl
  refine ⟨fun Y => (hFprod Y).sub hGprod, ?_⟩
  convert hl using 1
  funext Y
  exact integral_prod_symm _ ((hFprod Y).sub hGprod).norm




theorem candidate_exists_eulerAngularApprox_ae_subsequence {σ : ℝ} (hσ : 0 < σ) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂mu, ∀ᵐ τ ∂volume,
      Tendsto (fun n => candidateEulerAngularApprox (ns n) σ ω τ) atTop
        (𝓝 (candidateSquarefreeAngularFourier ω σ τ)) := by
  let ν := gaussianReal 0 1
  let F (Y : ℕ) (z : Omega × ℝ) := candidateEulerAngularApprox Y σ z.1 z.2
  let G (z : Omega × ℝ) := candidateSquarefreeAngularFourier z.1 σ z.2
  have hFm (Y : ℕ) : Measurable (F Y) := measurable_candidateEulerAngularApprox Y σ
  have hGm : Measurable G := measurable_candidateSquarefreeAngularFourier σ
  have hpacket := candidate_eulerAngularApprox_product_L1 ν hσ
  have hlim := hpacket.2
  have hLp : Tendsto (fun Y => eLpNorm (F Y - G) 1 (mu.prod ν)) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.tendsto 0 |>.comp hlim
    simp only [ENNReal.ofReal_zero] at h
    convert h using 1
    funext Y
    rw [eLpNorm_one_eq_lintegral_enorm
      ((hFm Y).aestronglyMeasurable.sub hGm.aestronglyMeasurable)]
    exact (ofReal_integral_norm_eq_lintegral_enorm (hpacket.1 Y)).symm
  have hm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1 : ℝ≥0∞) ≠ 0)
    hLp
  obtain ⟨ns, hns, hae⟩ := hm.exists_seq_tendsto_ae
  have habs : mu.prod (volume : Measure ℝ) ≪ mu.prod ν :=
    (Measure.AbsolutelyContinuous.refl mu).prod (gaussianReal_absolutelyContinuous' 0 (by norm_num))
  exact ⟨ns, hns, Measure.ae_ae_of_ae_prod (habs.ae_le hae)⟩

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateSpectralCovarianceIntegrability.lean.
section

open MeasureTheory Set
open scoped ENNReal

namespace Erdos.Problem1144

private theorem candidate_integrable_damped_linear_moment
    (a : Omega → ℝ → ℝ)
    (ha : Measurable fun z : Omega × ℝ => a z.1 z.2)
    (hi : ∀ t, Integrable (fun ω => a ω t) mu)
    (hb : ∀ t, 0 ≤ t → (∫ ω, |a ω t| ∂mu) ≤ 2 + t)
    (hz : ∀ ω t, t < 0 → a ω t = 0)
    {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun z : ℝ × Omega => Real.exp (-σ * z.1) * a z.2 z.1)
      (volume.prod mu) := by
  let B : ℝ → ℝ := (Ici 0).indicator (fun t => Real.exp (-σ * t) * (2 + t))
  have hB : Integrable B := by
    apply (integrable_indicator_iff measurableSet_Ici).mpr
    apply (integrableOn_Ici_iff_integrableOn_Ioi (μ := volume)).mpr
    simpa only [div_inv_eq_mul, mul_neg, neg_mul, mul_comm] using
      candidate_integrable_laplace_majorant (inv_pos.mpr hσ)
  have hF : Measurable fun z : ℝ × Omega => Real.exp (-σ * z.1) * a z.2 z.1 :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_fst)).mul
      (ha.comp measurable_swap)
  apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun t => (hi t).const_mul (Real.exp (-σ * t))
  · apply hB.mono' hF.norm.aestronglyMeasurable.integral_prod_right'
    filter_upwards [] with t
    by_cases ht : 0 ≤ t
    · simp only [B, indicator, mem_Ici, if_pos ht]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      simp_rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hb t ht) (Real.exp_pos _).le
    · simp only [hz _ _ (lt_of_not_ge ht), mul_zero, norm_zero, integral_zero]
      simp [B, ht]


theorem candidate_ae_integrable_complete_damped {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ ω ∂mu, Integrable (fun t => Real.exp (-σ * t) *
      harperCandidateLogProcess ω t) := by
  apply (candidate_integrable_damped_linear_moment harperCandidateLogProcess
    measurable_harperCandidateLogProcess candidate_integrable_logProcess
    (fun _ ht => candidate_integral_abs_logProcess_le ht) _ hσ).prod_left_ae
  intro ω t ht
  simp [harperCandidateLogProcess, not_le.mpr ht]

private theorem candidate_ae_memLp_damped_of_second_moment
    (a : Omega → ℝ → ℝ)
    (ha : Measurable fun z : Omega × ℝ => a z.1 z.2)
    (hi : ∀ t, Integrable (fun ω => a ω t ^ 2) mu)
    (hb : ∀ t, 0 ≤ t → (∫ ω, a ω t ^ 2 ∂mu) ≤ 2 + t)
    (hz : ∀ ω t, t < 0 → a ω t = 0)
    {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ ω ∂mu, MemLp (fun t => Real.exp (-σ * t) * a ω t) 2 := by
  have hp := candidate_integrable_damped_linear_moment
    (fun ω t => a ω t ^ 2) (ha.pow_const 2) hi
    (fun t ht => by simpa only [abs_sq] using hb t ht)
    (fun ω t ht => by simp [hz ω t ht]) (by positivity : 0 < 2 * σ)
  filter_upwards [hp.prod_left_ae] with ω hω
  have hm : Measurable fun t => Real.exp (-σ * t) * a ω t :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      (ha.comp measurable_prodMk_left)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  convert hω using 1
  funext t
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2
  ring


theorem candidate_ae_memLp_squarefree_damped {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ ω ∂mu, MemLp (fun t => Real.exp (-σ * t) *
      harperCandidateSquarefreeLogProcess ω t) 2 := by
  apply candidate_ae_memLp_damped_of_second_moment
    harperCandidateSquarefreeLogProcess measurable_harperCandidateSquarefreeLogProcess
    (fun t => candidate_integrable_squarefreeLog_pow t 2) _ _ hσ
  · intro t ht
    exact (candidate_integral_squarefreeLog_sq_le_one t).trans (by linarith)
  · intro ω t ht
    simp [harperCandidateSquarefreeLogProcess, not_le.mpr ht]


theorem candidate_ae_memLp_complete_damped {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ ω ∂mu, MemLp (fun t => Real.exp (-σ * t) *
      harperCandidateLogProcess ω t) 2 := by
  apply candidate_ae_memLp_damped_of_second_moment
    harperCandidateLogProcess measurable_harperCandidateLogProcess
    candidate_integrable_logProcess_sq _ _ hσ
  · intro t ht
    exact (candidate_integral_logProcess_sq_le ht).trans (by linarith)
  · intro ω t ht
    simp [harperCandidateLogProcess, not_le.mpr ht]



theorem candidateCylinderLaw_ae_damped_L1_L2
    (s : Finset ℕ) (η : s → Bool) {σ : ℝ} (hσ : 0 < σ) :
    ∀ᵐ ω ∂candidateCylinderLaw s η,
      (Integrable (fun t => Real.exp (-σ * t) * harperCandidateLogProcess ω t) ∧
       MemLp (fun t => Real.exp (-σ * t) * harperCandidateLogProcess ω t) 2) ∧
      (Integrable (fun t => Real.exp (-σ * t) * harperCandidateSquarefreeLogProcess ω t) ∧
       MemLp (fun t => Real.exp (-σ * t) * harperCandidateSquarefreeLogProcess ω t) 2) := by
  apply ProbabilityTheory.cond_absolutelyContinuous.ae_le
  filter_upwards [candidate_ae_integrable_complete_damped hσ,
    candidate_ae_memLp_complete_damped hσ, candidate_ae_integrable_squarefree_damped hσ,
    candidate_ae_memLp_squarefree_damped hσ] with ω ha₁ ha₂ hm₁ hm₂
  exact ⟨⟨ha₁, ha₂⟩, ⟨hm₁, hm₂⟩⟩

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidateWeightedEulerIntervalBounds.lean.
section

open Finset MeasureTheory Set
open scoped BigOperators

namespace Erdos.Problem1144
noncomputable section











theorem candidate_integral_shifted_euler_interval_arithmetic_le
    {y Y : ℕ} (hy : 4 ≤ y) (hyY : y ≤ Y) {a u v : ℝ}
    (ha : 0 < a) (hay : a * Real.log (y : ℝ) ≤ 1) (huv : u ≤ v)
    (hwindow : ∀ t ∈ Icc u v, |t| ≤ (Real.log (y : ℝ))⁻¹) :
    (∫ ω, candidateShiftedEulerIntervalEnergy Y a u v ω ^ (1 / 8 : ℝ)
        ∂Problem520.μ) ≤
      Real.exp (-(Real.log (Real.log (y : ℝ)) +
        Real.log candidateRankinNormalizerConstant) / 16) *
      (((1 + 1 / a) / (candidateRankinNormalizerConstant * Real.log (y : ℝ))) *
        Real.exp (8 * (1 + (Real.log 4 + 4) / Real.log 2)) *
        (v - u)) ^ (1 / 8 : ℝ) := by
  have hmass := candidate_shifted_prime_square_mass_lower hy ha.le hay
  have hnorm := candidate_largePrime_rankinNormalizer_upper hy hyY ha hay
  have hnorm0 : 0 ≤ ∏ p ∈ (Y + 1).primesBelow \ (y + 1).primesBelow,
      harperRankinEulerNormalizer p a :=
    Finset.prod_nonneg fun p _ ↦ (harperRankinEulerNormalizer_pos p a).le
  refine (candidate_integral_shifted_euler_interval_large_eighth_le
    (by omega) hyY ha.le huv hwindow).trans ?_
  apply mul_le_mul
  · apply Real.exp_le_exp.mpr
    linarith
  · apply Real.rpow_le_rpow
    · exact mul_nonneg (mul_nonneg hnorm0 (Real.exp_pos _).le) (sub_nonneg.mpr huv)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnorm (Real.exp_pos _).le) (sub_nonneg.mpr huv)
    · norm_num
  · exact Real.rpow_nonneg
      (mul_nonneg (mul_nonneg hnorm0 (Real.exp_pos _).le) (sub_nonneg.mpr huv)) _
  · positivity

private theorem cutoff_log_bounds {U : ℝ} (hU : 0 < U) (hU1 : U ≤ 1 / 4) :
    4 ≤ ⌊Real.exp (1 / (2 * U))⌋₊ ∧
      1 / (4 * U) ≤ Real.log (⌊Real.exp (1 / (2 * U))⌋₊ : ℝ) ∧
      Real.log (⌊Real.exp (1 / (2 * U))⌋₊ : ℝ) ≤ 1 / (2 * U) := by
  let L := 1 / (2 * U)
  have hL : Real.log 4 ≤ L := by
    have hl4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact hl4.trans ((le_div_iff₀ (by positivity : 0 < 2 * U)).mpr (by nlinarith))
  have he : (4 : ℝ) ≤ Real.exp L := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 4)] using Real.exp_le_exp.mpr hL
  have hy : 4 ≤ ⌊Real.exp L⌋₊ := (Nat.le_floor_iff (Real.exp_pos L).le).mpr he
  have hypos : (0 : ℝ) < (⌊Real.exp L⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊Real.exp L⌋₊)
  have hfloor := Nat.lt_floor_add_one (Real.exp L)
  have hy4 : (4 : ℝ) ≤ (⌊Real.exp L⌋₊ : ℝ) := by exact_mod_cast hy
  have hhalf : Real.exp L / 2 ≤ (⌊Real.exp L⌋₊ : ℝ) := by linarith
  have hlower := Real.log_le_log (by positivity : 0 < Real.exp L / 2) hhalf
  rw [Real.log_div (Real.exp_pos L).ne' (by norm_num), Real.log_exp] at hlower
  have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hupper := Real.log_le_log hypos (Nat.floor_le (Real.exp_pos L).le)
  rw [Real.log_exp] at hupper
  refine ⟨hy, ?_, hupper⟩
  have : L / 2 ≤ Real.log (⌊Real.exp L⌋₊ : ℝ) := by linarith
  simpa only [L, div_div, show (2 : ℝ) * U * 2 = 4 * U by ring] using this


def candidateEulerIntervalMomentConstant : ℝ :=
  Real.exp ((Real.log 4 - Real.log candidateRankinNormalizerConstant) / 16) *
    (8 * Real.exp (8 * (1 + (Real.log 4 + 4) / Real.log 2)) /
      candidateRankinNormalizerConstant) ^ (1 / 8 : ℝ)




theorem candidate_integral_shifted_euler_interval_scaled_le
    {U a u v : ℝ} (hU : 0 < U) (hU1 : U ≤ 1 / 4)
    (ha : 0 < a) (haU : a ≤ 2 * U) (huv : u ≤ v) (hlen : v - u ≤ U)
    (hwindow : ∀ t ∈ Icc u v, |t| ≤ 2 * U)
    {Y : ℕ} (hY : ⌊Real.exp (1 / (2 * U))⌋₊ ≤ Y) :
    (∫ ω, (a / U ^ 2 * candidateShiftedEulerIntervalEnergy Y a u v ω) ^
        (1 / 8 : ℝ) ∂Problem520.μ) ≤
      candidateEulerIntervalMomentConstant * U ^ (1 / 16 : ℝ) := by
  let y := ⌊Real.exp (1 / (2 * U))⌋₊
  obtain ⟨hy, hlower, hupper⟩ := cutoff_log_bounds hU hU1
  change 4 ≤ y at hy
  change 1 / (4 * U) ≤ Real.log (y : ℝ) at hlower
  change Real.log (y : ℝ) ≤ 1 / (2 * U) at hupper
  have hlog : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hc := candidateRankinNormalizerConstant_pos
  have ha1 : a ≤ 1 := by linarith
  have hlen0 : 0 ≤ v - u := sub_nonneg.mpr huv
  have hay : a * Real.log (y : ℝ) ≤ 1 := by
    calc
      _ ≤ (2 * U) * (1 / (2 * U)) := mul_le_mul haU hupper hlog.le (by positivity)
      _ = 1 := by field_simp
  have hw (t : ℝ) (ht : t ∈ Icc u v) : |t| ≤ (Real.log (y : ℝ))⁻¹ := by
    apply (hwindow t ht).trans
    rw [← one_div]
    apply (le_div_iff₀ hlog).mpr
    exact (mul_le_mul_of_nonneg_left hupper (by positivity : 0 ≤ 2 * U)).trans_eq (by field_simp)
  let C := Real.exp (8 * (1 + (Real.log 4 + 4) / Real.log 2))
  let c := candidateRankinNormalizerConstant
  let N := (1 + 1 / a) / (c * Real.log (y : ℝ))
  have hN0 : 0 ≤ N := by dsimp [N, c]; positivity
  have hN : N ≤ 8 * U / (a * c) := by
    have hn : 1 + 1 / a ≤ 2 / a := by
      apply (le_div_iff₀ ha).mpr
      field_simp
      linarith
    calc
      N ≤ (2 / a) / (c * (1 / (4 * U))) := by
        dsimp only [N]
        apply div_le_div₀ (by positivity) hn (by dsimp [c]; positivity)
        exact mul_le_mul_of_nonneg_left hlower hc.le
      _ = _ := by field_simp; ring
  have hb : a / U ^ 2 * (N * C * (v - u)) ≤ 8 * C / c := by
    calc
      _ ≤ a / U ^ 2 * ((8 * U / (a * c)) * C * U) := by
        gcongr
      _ = _ := by field_simp
  have hd : Real.exp (-(Real.log (Real.log (y : ℝ)) + Real.log c) / 16) ≤
      Real.exp ((Real.log 4 - Real.log c) / 16) * U ^ (1 / 16 : ℝ) := by
    rw [Real.rpow_def_of_pos hU, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hl := Real.log_le_log (by positivity : 0 < 1 / (4 * U)) hlower
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one,
      Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hU.ne'] at hl
    linarith
  have hI := candidate_integral_shifted_euler_interval_arithmetic_le hy hY ha hay huv hw
  have hscalar : 0 ≤ a / U ^ 2 := by positivity
  simp_rw [Real.mul_rpow hscalar (candidate_shifted_euler_interval_nonneg Y a u v _)]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hI (Real.rpow_nonneg hscalar _)).trans ?_
  change (a / U ^ 2) ^ (1 / 8 : ℝ) *
    (Real.exp (-(Real.log (Real.log (y : ℝ)) + Real.log c) / 16) *
      (N * C * (v - u)) ^ (1 / 8 : ℝ)) ≤ _
  have hbudget0 : 0 ≤ N * C * (v - u) := by positivity
  calc
    _ = Real.exp (-(Real.log (Real.log (y : ℝ)) + Real.log c) / 16) *
        (a / U ^ 2 * (N * C * (v - u))) ^ (1 / 8 : ℝ) := by
      rw [Real.mul_rpow hscalar hbudget0]
      ring
    _ ≤ (Real.exp ((Real.log 4 - Real.log c) / 16) * U ^ (1 / 16 : ℝ)) *
        (8 * C / c) ^ (1 / 8 : ℝ) := by
      apply mul_le_mul hd
      · exact Real.rpow_le_rpow (mul_nonneg hscalar hbudget0) hb (by norm_num)
      · exact Real.rpow_nonneg (mul_nonneg hscalar hbudget0) _
      · positivity
    _ = _ := by dsimp [candidateEulerIntervalMomentConstant, C, c]; ring

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem1144/HarperCandidatePrimeWhiteComparisonErrors.lean.
section

open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators

namespace Erdos.Problem1144

noncomputable def candidateComparisonWhiteError (sf : Bool) (ω : Omega) (t T h : ℝ) (n : ℕ) : ℝ :=
  ∫ x, (candidateComparisonWhiteStep sf ω t T h n x - candidateComparisonWhite sf ω t T x) ^ 2

noncomputable def candidateComparisonMassError (sf : Bool) (ω : Omega) (t T h : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (Real.sqrt (candidateComparisonBinMass T h j) - Real.sqrt h) ^ 2 *
    candidateComparisonEndpoint sf ω t T h j ^ 2

noncomputable def candidateComparisonStepBound (T h L : ℝ) (n : ℕ) : ℝ :=
  (4 / T) * h * (1 + (n : ℝ) * h * Real.exp h) * (1 + L) +
    (h ^ 2 / T + 2 * h ^ 2 / T ^ 3) * ((n : ℝ) * h) * (1 + L)

theorem candidate_memLp_finite_count {P : Type*} [Fintype P] [MeasurableSpace P]
    [MeasurableSingletonClass P] (f : P → ℝ) : MemLp f 2 Measure.count := by
  apply MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable (∑ p, ‖f p‖)
  exact ae_of_all _ fun p ↦ Finset.single_le_sum (fun q _ ↦ norm_nonneg (f q)) (Finset.mem_univ p)

theorem measurable_candidateComparisonPrime (sf : Bool) (t T h : ℝ) (n : ℕ) :
    Measurable (fun z : Omega × candidatePrimeWhiteIndex T h n ↦
      candidateComparisonPrime sf z.1 t T h n z.2) := by
  apply measurable_from_prod_countable_left
  intro q
  change Measurable (fun ω ↦ candidateComparisonPrime sf ω t T h n q)
  unfold candidateComparisonPrime
  exact (((measurable_candidateComparisonProcess sf).comp
    measurable_prodMk_right).div_const _).mul_const _

theorem measurable_candidateComparisonPrimeStep (sf : Bool) (t T h : ℝ) (n : ℕ) :
    Measurable (fun z : Omega × candidatePrimeWhiteIndex T h n ↦
      candidateComparisonPrimeStep sf z.1 t T h n z.2) := by
  apply measurable_from_prod_countable_left
  intro q
  change Measurable (fun ω ↦ candidateComparisonPrimeStep sf ω t T h n q)
  unfold candidateComparisonPrimeStep candidateComparisonEndpoint
  exact (((measurable_candidateComparisonProcess sf).comp
    measurable_prodMk_right).div_const _).mul_const _

theorem measurable_candidateComparisonMassBin (sf : Bool) (t T h : ℝ) (n : ℕ) :
    Measurable (fun z : Omega × Fin n ↦ candidateComparisonMassBin sf z.1 t T h n z.2) := by
  apply measurable_from_prod_countable_left
  intro q
  change Measurable (fun ω ↦ candidateComparisonMassBin sf ω t T h n q)
  unfold candidateComparisonMassBin candidateComparisonEndpoint
  exact (((measurable_candidateComparisonProcess sf).comp
    measurable_prodMk_right).div_const _).mul_const _

theorem measurable_candidateComparisonWhiteBin (sf : Bool) (t T h : ℝ) (n : ℕ) :
    Measurable (fun z : Omega × Fin n ↦ candidateComparisonWhiteBin sf z.1 t T h n z.2) := by
  apply measurable_from_prod_countable_left
  intro q
  change Measurable (fun ω ↦ candidateComparisonWhiteBin sf ω t T h n q)
  unfold candidateComparisonWhiteBin candidateComparisonEndpoint
  exact (((measurable_candidateComparisonProcess sf).comp
    measurable_prodMk_right).div_const _).mul_const _

theorem measurable_candidateComparisonWhite (sf : Bool) (t T : ℝ) :
    Measurable (fun z : Omega × ℝ ↦ candidateComparisonWhite sf z.1 t T z.2) := by
  cases sf
  · exact measurable_candidateCompleteWhiteKernel t T
  · exact measurable_candidateSquarefreeWhiteKernel t T

theorem measurable_candidateComparisonWhiteStep (sf : Bool) (t T h : ℝ) (n : ℕ) :
    Measurable (fun z : Omega × ℝ ↦ candidateComparisonWhiteStep sf z.1 t T h n z.2) := by
  cases sf
  · exact measurable_candidateCompleteWhiteStepKernel t T h n
  · exact measurable_candidateSquarefreeWhiteStepKernel t T h n

theorem candidate_memLp_comparisonWhite (sf : Bool) (ω : Omega) (t : ℝ) {T : ℝ} (hT : 0 < T) :
    MemLp (candidateComparisonWhite sf ω t T) 2 volume := by
  cases sf
  · exact candidate_memLp_completeWhiteKernel ω t hT
  · exact candidate_memLp_squarefreeWhiteKernel ω t hT

theorem candidate_memLp_comparisonWhiteStep (sf : Bool) (ω : Omega) (t T : ℝ)
    {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    MemLp (candidateComparisonWhiteStep sf ω t T h n) 2 volume := by
  cases sf
  · exact candidate_memLp_completeWhiteStepKernel ω t T hh n
  · exact candidate_memLp_squarefreeWhiteStepKernel ω t T hh n

theorem candidate_comparison_mass_error_eq (sf : Bool) (ω : Omega) (t T h : ℝ) (n : ℕ) :
    (∫ j, (candidateComparisonMassBin sf ω t T h n j -
      candidateComparisonWhiteBin sf ω t T h n j) ^ 2 ∂Measure.count) =
        candidateComparisonMassError sf ω t T h n := by
  rw [integral_count]
  simp only [candidateComparisonMassBin, candidateComparisonWhiteBin, ← mul_sub, mul_pow]
  calc
    _ = ∑ j : Fin n, (Real.sqrt (candidateComparisonBinMass T h j) - Real.sqrt h) ^ 2 *
        candidateComparisonEndpoint sf ω t T h j ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    _ = _ := Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      (Real.sqrt (candidateComparisonBinMass T h j) - Real.sqrt h) ^ 2 *
        candidateComparisonEndpoint sf ω t T h j ^ 2) n

theorem candidate_integrable_comparisonPrimeEnergy (sf : Bool) (t T h : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ candidateComparisonPrimeEnergy sf ω t T h n) mu := by
  cases sf
  · exact candidate_integrable_primeStepEnergy t T h n
  · exact candidate_integrable_squarefreePrimeStepEnergy t T h n

theorem candidate_integrable_comparisonEndpoint_sq (sf : Bool) (t T h : ℝ) (j : ℕ) :
    Integrable (fun ω ↦ candidateComparisonEndpoint sf ω t T h j ^ 2) mu := by
  simpa only [candidateComparisonEndpoint, div_eq_mul_inv] using
    ((candidate_memLp_comparisonProcess sf (t - (T + (j : ℝ) * h + h))).mul_const
      (Real.sqrt (T + (j : ℝ) * h + h))⁻¹).integrable_sq

theorem candidate_integrable_comparisonMassError (sf : Bool) (t T h : ℝ) (n : ℕ) :
    Integrable (fun ω ↦ candidateComparisonMassError sf ω t T h n) mu :=
  integrable_finsetSum _ fun j _ ↦
    (candidate_integrable_comparisonEndpoint_sq sf t T h j).const_mul _

theorem candidate_integrable_comparisonWhiteError (sf : Bool) {t T h : ℝ} {n : ℕ}
    (hT : 0 < T) (hh : 0 ≤ h) (hcover : t ≤ T + (n : ℝ) * h) :
    Integrable (fun ω ↦ candidateComparisonWhiteError sf ω t T h n) mu := by
  unfold candidateComparisonWhiteError
  simp_rw [sub_sq_comm]
  cases sf
  · exact candidate_integrable_completeWhiteKernel_step_error hT hh hcover
  · exact candidate_integrable_squarefreeWhiteKernel_step_error hT hh hcover

theorem candidate_comparisonPrimeEnergy_nonneg (sf : Bool) (ω : Omega) (t T h : ℝ) (n : ℕ) :
    0 ≤ candidateComparisonPrimeEnergy sf ω t T h n := by
  rw [← candidate_comparison_prime_error_eq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

theorem candidate_comparisonMassError_nonneg (sf : Bool) (ω : Omega) (t T h : ℝ) (n : ℕ) :
    0 ≤ candidateComparisonMassError sf ω t T h n :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem candidate_comparisonWhiteError_nonneg (sf : Bool) (ω : Omega) (t T h : ℝ) (n : ℕ) :
    0 ≤ candidateComparisonWhiteError sf ω t T h n := integral_nonneg fun _ ↦ sq_nonneg _


theorem candidate_integral_comparisonEndpoint_sq_le (sf : Bool) {t T h L : ℝ}
    (hT : 0 < T) (hh : 0 ≤ h) (hL : 0 ≤ L) (ht : t - T ≤ L) (j : ℕ) :
    (∫ ω, candidateComparisonEndpoint sf ω t T h j ^ 2 ∂mu) ≤ (1 + L) / T := by
  have hjh : 0 ≤ (j : ℝ) * h + h := by positivity
  have hy : 0 < T + (j : ℝ) * h + h := by linarith
  cases sf
  · exact candidate_integral_logCoefficient_sq_le hT (by linarith) hL (by linarith)
  · simp only [candidateComparisonEndpoint, candidateComparisonProcess, ↓reduceIte,
      div_pow, integral_div, Real.sq_sqrt hy.le]
    apply div_le_div₀ (by positivity)
      ((candidate_integral_squarefreeLog_sq_le_one _).trans (by linarith)) hT
    linarith




end Erdos.Problem1144

end
