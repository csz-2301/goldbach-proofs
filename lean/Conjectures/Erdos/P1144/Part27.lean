import Conjectures.Erdos.P1144.Part21
import Conjectures.Erdos.P1144.Part26
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.Erdos.P1144.Part14
import Conjectures.Erdos.P1144.Part12
import Conjectures.Erdos.P1144.Part17
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Conjectures.Erdos.P1144.Part23
import Conjectures.Erdos.P1144.Part24

-- Adapted from Sigurd William Rachlew Høystad's Erdős #1144 proof.
-- https://github.com/saasom/Erdos1144/tree/d0caf964b7c0a740cab8840d60c0b7b43097f1c6
-- Apache-2.0, see the original project license and third-party notices.

-- Adapted from Erdos/Problem520/HarperScheduledSummableErrors.lean.
section

open Set Function Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators

noncomputable section

namespace Erdos
namespace Problem520













theorem log_harperBlockEndpoint_eq (j : ℕ) :
    Real.log (harperBlockEndpoint j : ℝ) =
      (16 : ℝ) * (2 : ℝ) ^ j * Real.log 2 := by
  unfold harperBlockEndpoint
  push_cast
  rw [Real.log_pow]
  norm_cast

theorem invLog_harperBlockEndpoint_eq (j : ℕ) :
    invLog (harperBlockEndpoint j) =
      ((16 : ℝ) * Real.log 2)⁻¹ * ((1 : ℝ) / 2) ^ j := by
  rw [invLog, log_harperBlockEndpoint_eq]
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have hlog : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [div_pow]
  field_simp
  ring

theorem summable_invLog_harperBlockEndpoint :
    Summable (fun j : ℕ ↦ invLog (harperBlockEndpoint j)) := by
  have h := summable_geometric_two.mul_left
    (((16 : ℝ) * Real.log 2)⁻¹)
  simpa only [invLog_harperBlockEndpoint_eq] using h

theorem summable_invLog_harperBlockEndpoint_sq :
    Summable (fun j : ℕ ↦ invLog (harperBlockEndpoint j) ^ 2) := by
  have hgeom : Summable (fun j : ℕ ↦ ((1 / 4 : ℝ) ^ j)) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have h := hgeom.mul_left (((16 : ℝ) * Real.log 2)⁻¹ ^ 2)
  apply h.congr
  intro j
  rw [invLog_harperBlockEndpoint_eq]
  ring_nf
  rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
    ← pow_mul, Nat.mul_comm 2 j]

theorem invLog_harperBlockEndpoint_pos (j : ℕ) :
    0 < invLog (harperBlockEndpoint j) := by
  apply invLog_pos
  exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 16)
    (harperBlockEndpoint_ge_sixteen j)

theorem one_le_log_harperBlockEndpoint (j : ℕ) :
    (1 : ℝ) ≤ Real.log (harperBlockEndpoint j : ℝ) := by
  have hlog16 : (1 : ℝ) ≤ Real.log 16 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 4)
    have hlog4 : Real.log 4 ≥ 1 := by
      have hexp : Real.exp 1 ≤ 4 := by
        exact (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 4)).le
      exact (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 4)).2 hexp
    have hlogmono : Real.log 4 ≤ Real.log 16 :=
      Real.log_le_log (by norm_num) (by norm_num)
    linarith
  have hendpoint : (16 : ℝ) ≤ harperBlockEndpoint j := by
    exact_mod_cast harperBlockEndpoint_ge_sixteen j
  exact hlog16.trans (Real.log_le_log (by norm_num) hendpoint)

theorem invLog_harperBlockEndpoint_le_one (j : ℕ) :
    invLog (harperBlockEndpoint j) ≤ 1 := by
  have hlog := one_le_log_harperBlockEndpoint j
  unfold invLog
  exact (inv_le_one₀ (lt_of_lt_of_le (by norm_num) hlog)).2 hlog



noncomputable def harperScheduledThetaEnvelope
    (c C : ℝ) (j : ℕ) : ℝ :=
  mediumThetaBlockDelta c C
    (harperBlockEndpoint j) (harperBlockEndpoint (j + 1))

noncomputable def harperScheduledOscillationEnvelope
    (M : ℕ) (c C : ℝ) (j : ℕ) : ℝ :=
  invLog (harperBlockEndpoint j) +
    (3 + 2 * (M : ℝ)) * harperScheduledThetaEnvelope c C j

noncomputable def harperScheduledReciprocalEnvelope
    (c C : ℝ) (j : ℕ) : ℝ :=
  4 * harperScheduledThetaEnvelope c C j

noncomputable def harperScheduledSquareEnvelope (j : ℕ) : ℝ :=
  (3 / 2 : ℝ) * (harperBlockEndpoint j : ℝ)⁻¹

theorem harperScheduledThetaEnvelope_nonneg
    {c C : ℝ} (hC : 0 ≤ C) (j : ℕ) :
    0 ≤ harperScheduledThetaEnvelope c C j := by
  rw [harperScheduledThetaEnvelope, harperBlockEndpoint_succ,
    mediumThetaBlockDelta_square_eq]
  positivity

theorem harperScheduledOscillationEnvelope_nonneg
    (M : ℕ) {c C : ℝ} (hC : 0 ≤ C) (j : ℕ) :
    0 ≤ harperScheduledOscillationEnvelope M c C j := by
  unfold harperScheduledOscillationEnvelope
  exact add_nonneg (invLog_harperBlockEndpoint_pos j).le
    (mul_nonneg (by positivity)
      (harperScheduledThetaEnvelope_nonneg hC j))

theorem harperScheduledReciprocalEnvelope_nonneg
    {c C : ℝ} (hC : 0 ≤ C) (j : ℕ) :
    0 ≤ harperScheduledReciprocalEnvelope c C j := by
  unfold harperScheduledReciprocalEnvelope
  exact mul_nonneg (by norm_num)
    (harperScheduledThetaEnvelope_nonneg hC j)

theorem harperScheduledSquareEnvelope_nonneg (j : ℕ) :
    0 ≤ harperScheduledSquareEnvelope j := by
  unfold harperScheduledSquareEnvelope
  positivity

private theorem rpow_one_tenth_neg_twenty
    (L : ℝ) (hL : 0 < L) :
    (L ^ ((1 : ℝ) / 10)) ^ (-20 : ℝ) = (L⁻¹) ^ 2 := by
  rw [← Real.rpow_mul hL.le]
  norm_num

private theorem eventually_exp_medium_le_inv_log_sq
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10)) ≤
        (Real.log x)⁻¹ ^ 2 := by
  have hscale : Tendsto
      (fun x : ℝ ↦ Real.log x ^ ((1 : ℝ) / 10))
      atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      Real.tendsto_log_atTop
  have hsmall := hscale.eventually
    (isLittleO_exp_neg_mul_rpow_atTop hc (-20)).eventuallyLE
  filter_upwards [hsmall,
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hlog
  have hlogpos : 0 < Real.log x := lt_of_lt_of_le (by norm_num) hlog
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.rpow_nonneg
      (Real.rpow_nonneg hlogpos.le _) _)] at hx
  rw [rpow_one_tenth_neg_twenty (Real.log x) hlogpos] at hx
  exact hx

private theorem eventually_four_log_div_sqrt_le_inv_log_sq :
    ∀ᶠ x : ℝ in atTop,
      4 * Real.log x / Real.sqrt x ≤ (Real.log x)⁻¹ ^ 2 := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (3 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [hsmall, Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_gt_atTop (0 : ℝ)] with x hx hlog hx0
  have hlogpos : 0 < Real.log x := lt_of_lt_of_le (by norm_num) hlog
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogpos.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
  rw [Real.sqrt_eq_rpow]
  have hsqrtpos : 0 < x ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hx0 _
  have hx' : Real.log x ^ (3 : ℕ) ≤
      (1 / 4 : ℝ) * x ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    exact hx
  have hcube : 4 * Real.log x ^ 3 ≤ x ^ ((1 : ℝ) / 2) := by
    calc
      4 * Real.log x ^ 3 ≤
          4 * ((1 / 4 : ℝ) * x ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hx' (by norm_num)
      _ = x ^ ((1 : ℝ) / 2) := by ring
  apply (div_le_iff₀ hsqrtpos).2
  have hinvSq : (Real.log x)⁻¹ ^ 2 * x ^ ((1 : ℝ) / 2) =
      x ^ ((1 : ℝ) / 2) / Real.log x ^ 2 := by
    field_simp
  rw [hinvSq]
  apply (le_div_iff₀ (sq_pos_of_pos hlogpos)).2
  calc
    4 * Real.log x * Real.log x ^ 2 = 4 * Real.log x ^ 3 := by ring
    _ ≤ x ^ ((1 : ℝ) / 2) := hcube

theorem eventually_harperScheduledThetaEnvelope_le_invLog_sq
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∀ᶠ j : ℕ in atTop,
      harperScheduledThetaEnvelope c C j ≤
        (C + 1) * invLog (harperBlockEndpoint j) ^ 2 := by
  have hend : Tendsto (fun j : ℕ ↦ (harperBlockEndpoint j : ℝ))
      atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      strictMono_harperBlockEndpoint.tendsto_atTop
  have hexp := hend.eventually (eventually_exp_medium_le_inv_log_sq hc)
  have hsqrt := hend.eventually eventually_four_log_div_sqrt_le_inv_log_sq
  filter_upwards [hexp, hsqrt] with j hexpJ hsqrtJ
  rw [harperScheduledThetaEnvelope, harperBlockEndpoint_succ,
    mediumThetaBlockDelta_square_eq]
  unfold invLog
  calc
    C * Real.exp
          (-c * Real.log (harperBlockEndpoint j : ℝ) ^ ((1 : ℝ) / 10)) +
        4 * Real.log (harperBlockEndpoint j : ℝ) /
          Real.sqrt (harperBlockEndpoint j : ℝ) ≤
        C * (Real.log (harperBlockEndpoint j : ℝ))⁻¹ ^ 2 +
          (Real.log (harperBlockEndpoint j : ℝ))⁻¹ ^ 2 :=
      (add_le_add) (mul_le_mul_of_nonneg_left hexpJ hC) hsqrtJ
    _ = (C + 1) * (Real.log (harperBlockEndpoint j : ℝ))⁻¹ ^ 2 := by
      ring

theorem summable_harperScheduledThetaEnvelope
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    Summable (harperScheduledThetaEnvelope c C) := by
  apply Summable.of_norm_bounded_eventually_nat
    ((summable_invLog_harperBlockEndpoint_sq.mul_left (C + 1)))
  filter_upwards [eventually_harperScheduledThetaEnvelope_le_invLog_sq hc hC]
    with j hj
  rw [Real.norm_eq_abs, abs_of_nonneg
    (harperScheduledThetaEnvelope_nonneg hC j)]
  exact hj

theorem summable_harperScheduledOscillationEnvelope
    (M : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    Summable (harperScheduledOscillationEnvelope M c C) := by
  exact summable_invLog_harperBlockEndpoint.add
    ((summable_harperScheduledThetaEnvelope hc hC).mul_left
      (3 + 2 * (M : ℝ)))

theorem summable_harperScheduledReciprocalEnvelope
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    Summable (harperScheduledReciprocalEnvelope c C) := by
  exact (summable_harperScheduledThetaEnvelope hc hC).mul_left 4

theorem summable_inv_harperBlockEndpoint :
    Summable (fun j : ℕ ↦ (harperBlockEndpoint j : ℝ)⁻¹) := by
  apply summable_of_ratio_norm_eventually_le
    (show (1 / 16 : ℝ) < 1 by norm_num)
  filter_upwards [] with j
  have hApos : (0 : ℝ) < harperBlockEndpoint j := by
    exact_mod_cast harperBlockEndpoint_pos j
  have hA16 : (16 : ℝ) ≤ harperBlockEndpoint j := by
    exact_mod_cast harperBlockEndpoint_ge_sixteen j
  rw [harperBlockEndpoint_succ]
  push_cast
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hApos)),
    abs_of_pos (inv_pos.mpr hApos)]
  have hmul : (16 : ℝ) * harperBlockEndpoint j ≤
      (harperBlockEndpoint j : ℝ) ^ 2 := by nlinarith
  calc
    ((harperBlockEndpoint j : ℝ) ^ 2)⁻¹ ≤
        ((16 : ℝ) * harperBlockEndpoint j)⁻¹ :=
      inv_anti₀ (mul_pos (by norm_num) hApos) hmul
    _ = (1 / 16 : ℝ) * (harperBlockEndpoint j : ℝ)⁻¹ := by
      field_simp

theorem summable_harperScheduledSquareEnvelope :
    Summable harperScheduledSquareEnvelope := by
  exact summable_inv_harperBlockEndpoint.mul_left (3 / 2 : ℝ)



noncomputable def harperScheduledErrorTail
    (e : ℕ → ℝ) (start : ℕ) : ℝ :=
  ∑' k : ℕ, e (k + start)


theorem sum_fin_le_harperScheduledErrorTail
    {e : ℕ → ℝ} (he0 : ∀ j, 0 ≤ e j) (he : Summable e)
    (start n : ℕ) :
    (∑ i : Fin n, e (start + (i : ℕ))) ≤
      harperScheduledErrorTail e start := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ e (start + k)) n]
  have hshift : Summable (fun k : ℕ ↦ e (k + start)) :=
    (summable_nat_add_iff start).2 he
  have hle := hshift.sum_le_tsum (Finset.range n)
    (fun k _hk ↦ he0 (k + start))
  simpa only [harperScheduledErrorTail, add_comm] using hle

theorem harperScheduledErrorTail_le_tsum
    {e : ℕ → ℝ} (he0 : ∀ j, 0 ≤ e j) (he : Summable e)
    (start : ℕ) :
    harperScheduledErrorTail e start ≤ ∑' j : ℕ, e j := by
  have hsplit := he.sum_add_tsum_nat_add start
  have hpartial : 0 ≤ ∑ j ∈ Finset.range start, e j :=
    Finset.sum_nonneg fun j _hj ↦ he0 j
  unfold harperScheduledErrorTail
  linarith



noncomputable def harperScheduledReciprocalMass (y j : ℕ) : ℝ :=
  ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹

noncomputable def harperScheduledOscillationMass
    (y j : ℕ) (tau : ℝ) : ℝ :=
  ∑ p ∈ harperScheduledPrimeBlock y j,
    Real.cos (tau * Real.log (p.1 : ℝ)) / p.1

noncomputable def harperScheduledSquareMass (y j : ℕ) : ℝ :=
  ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ ^ 2




theorem exists_harperScheduledSummableBlockErrorBounds (M : ℕ) :
    ∃ c > 0, ∃ C > 0, ∃ J : ℕ,
      ∀ j : ℕ, J ≤ j → ∀ y : ℕ,
        harperBlockEndpoint (j + 1) ≤ y →
          |harperScheduledReciprocalMass y j - Real.log 2| ≤
              harperScheduledReciprocalEnvelope c C j ∧
            (∀ tau : ℝ, 2 ≤ |tau| → |tau| ≤ 2 * M →
              |harperScheduledOscillationMass y j tau| ≤
                harperScheduledOscillationEnvelope M c C j) ∧
            harperScheduledSquareMass y j ≤
              harperScheduledSquareEnvelope j := by
  obtain ⟨c, hc, C, hC, X₀, hX₀two, htheta⟩ := exists_mediumThetaError
  obtain ⟨Jmass, hJmass⟩ :=
    exists_eventually_harperScheduledPrimeBlock_inv_bounds
  have hend : Tendsto (fun j : ℕ ↦ (harperBlockEndpoint j : ℝ))
      atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      strictMono_harperBlockEndpoint.tendsto_atTop
  obtain ⟨Jpnt, hJpnt⟩ := Filter.eventually_atTop.1
    (hend.eventually_ge_atTop X₀)
  refine ⟨c, hc, C, hC, max Jmass Jpnt, ?_⟩
  intro j hj y hy
  have hjMass : Jmass ≤ j := (le_max_left Jmass Jpnt).trans hj
  have hjPnt : Jpnt ≤ j := (le_max_right Jmass Jpnt).trans hj
  let A : ℕ := harperBlockEndpoint j
  let B : ℕ := harperBlockEndpoint (j + 1)
  let delta : ℝ := harperScheduledThetaEnvelope c C j
  let ell : ℝ := invLog (harperBlockEndpoint j)
  have hA2 : 2 ≤ A := by
    dsimp [A]
    have := harperBlockEndpoint_ge_sixteen j
    omega
  have hAB : A ≤ B := by
    dsimp [A, B]
    exact monotone_harperBlockEndpoint (by omega)
  have hX₀A : X₀ ≤ (A : ℝ) := by
    exact hJpnt j hjPnt
  have hdelta : 0 ≤ delta := by
    dsimp [delta]
    exact harperScheduledThetaEnvelope_nonneg hC.le j
  have herror : ∀ x ∈ Set.Icc (A : ℝ) B,
      |thetaError x| ≤ delta * x := by
    intro x hx
    exact thetaError_le_mediumThetaBlockDelta hc hC.le htheta
      hA2 hAB hX₀A hx
  have hmassBounds := hJmass j hjMass y hy
  have hmass :
      |harperScheduledReciprocalMass y j - Real.log 2| ≤
        harperScheduledReciprocalEnvelope c C j := by
    rw [harperScheduledReciprocalMass,
      sum_harperScheduledPrimeBlock_inv_eq_freshReciprocalSum hy,
      harperBlockEndpoint_succ]
    exact abs_freshReciprocalSum_square_sub_log_two_le_of_thetaError
      hA2 (one_le_log_harperBlockEndpoint j) hdelta (by
        simpa only [A, B, delta, harperBlockEndpoint_succ] using herror)
  refine ⟨hmass, ?_, ?_⟩
  · intro tau htauLower htauUpper
    have htau : tau ≠ 0 := by
      have : 0 < |tau| := lt_of_lt_of_le (by norm_num) htauLower
      exact abs_pos.mp this
    have hraw := abs_primeOscillation_le_of_thetaError
      hA2 hAB htau hdelta herror
    rw [harperScheduledOscillationMass,
      sum_harperScheduledPrimeBlock_cos_div_eq hy tau]
    simp only [oscKernel] at hraw
    have hratio : ((B : ℝ) / A) = (A : ℝ) := by
      dsimp [A, B]
      rw [harperBlockEndpoint_succ]
      push_cast
      have hAne : (harperBlockEndpoint j : ℝ) ≠ 0 := by positivity
      field_simp
    have hlogCancel : Real.log ((B : ℝ) / A) * ell = 1 := by
      rw [hratio]
      dsimp [ell, A, invLog]
      exact mul_inv_cancel₀
        (Real.log_pos (by
          exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 16)
            (harperBlockEndpoint_ge_sixteen j))).ne'
    have htauDiv : 2 / |tau| ≤ 1 := by
      apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) htauLower)).2
      linarith
    have hell0 : 0 ≤ ell := (invLog_harperBlockEndpoint_pos j).le
    have hell1 : ell ≤ 1 := invLog_harperBlockEndpoint_le_one j
    calc
      |∑ p ∈ (Finset.Ioc A B).filter Nat.Prime,
          Real.cos (tau * Real.log (p : ℝ)) / p| ≤
          (2 / |tau| + 2 * delta +
            delta * (1 + |tau|) * Real.log ((B : ℝ) / A)) * ell := by
        simpa only [ell] using hraw
      _ = (2 / |tau|) * ell + 2 * delta * ell +
          delta * (1 + |tau|) *
            (Real.log ((B : ℝ) / A) * ell) := by ring
      _ = (2 / |tau|) * ell + 2 * delta * ell +
          delta * (1 + |tau|) := by rw [hlogCancel, mul_one]
      _ ≤ ell + 2 * delta + delta * (1 + 2 * (M : ℝ)) := by
        have hfirst : (2 / |tau|) * ell ≤ ell := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right htauDiv hell0
        have hsecond : 2 * delta * ell ≤ 2 * delta := by
          nlinarith
        have hthird : delta * (1 + |tau|) ≤
            delta * (1 + 2 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hdelta
        linarith
      _ = harperScheduledOscillationEnvelope M c C j := by
        dsimp [ell, delta, harperScheduledOscillationEnvelope]
        ring
  · dsimp [harperScheduledSquareMass, harperScheduledSquareEnvelope]
    calc
      (∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ ^ 2) ≤
          (harperBlockEndpoint j : ℝ)⁻¹ *
            ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹ :=
        sum_harperScheduledPrimeBlock_inv_sq_le y j
      _ ≤ (harperBlockEndpoint j : ℝ)⁻¹ * (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hmassBounds.2 (by positivity)
      _ = (3 / 2 : ℝ) * (harperBlockEndpoint j : ℝ)⁻¹ := by ring






theorem exists_harperScheduledCumulativeErrorBounds (M : ℕ) :
    ∃ c > 0, ∃ C > 0, ∃ J : ℕ,
      ∀ start n y : ℕ, J ≤ start →
        harperBlockEndpoint (start + n) ≤ y →
          ∀ u : Fin n → ℝ,
            (∀ i, 1 ≤ |u i|) → (∀ i, |u i| ≤ M) →
              |(∑ i : Fin n,
                  harperScheduledReciprocalMass y (start + (i : ℕ))) -
                    (n : ℝ) * Real.log 2| ≤
                harperScheduledErrorTail
                  (harperScheduledReciprocalEnvelope c C) start ∧
              (∑ i : Fin n,
                  |harperScheduledOscillationMass y (start + (i : ℕ))
                    (2 * u i)|) ≤
                harperScheduledErrorTail
                  (harperScheduledOscillationEnvelope M c C) start ∧
              (∑ i : Fin n,
                  harperScheduledSquareMass y (start + (i : ℕ))) ≤
                harperScheduledErrorTail harperScheduledSquareEnvelope start := by
  obtain ⟨c, hc, C, hC, J, hblock⟩ :=
    exists_harperScheduledSummableBlockErrorBounds M
  refine ⟨c, hc, C, hC, J, ?_⟩
  intro start n y hstart hy u huLower huUpper
  have hyi : ∀ i : Fin n,
      harperBlockEndpoint (start + (i : ℕ) + 1) ≤ y := by
    intro i
    have hindex : start + (i : ℕ) + 1 ≤ start + n := by omega
    exact (monotone_harperBlockEndpoint hindex).trans hy
  have hji : ∀ i : Fin n, J ≤ start + (i : ℕ) := by
    intro i
    omega
  have hpoint : ∀ i : Fin n,
      |harperScheduledReciprocalMass y (start + (i : ℕ)) - Real.log 2| ≤
          harperScheduledReciprocalEnvelope c C (start + (i : ℕ)) ∧
        |harperScheduledOscillationMass y (start + (i : ℕ)) (2 * u i)| ≤
          harperScheduledOscillationEnvelope M c C (start + (i : ℕ)) ∧
        harperScheduledSquareMass y (start + (i : ℕ)) ≤
          harperScheduledSquareEnvelope (start + (i : ℕ)) := by
    intro i
    have hb := hblock (start + (i : ℕ)) (hji i) y (hyi i)
    have habsTwo : |2 * u i| = 2 * |u i| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hlower : 2 ≤ |2 * u i| := by rw [habsTwo]; linarith [huLower i]
    have hupper : |2 * u i| ≤ 2 * M := by
      rw [habsTwo]
      exact mul_le_mul_of_nonneg_left (huUpper i) (by norm_num)
    exact ⟨hb.1, hb.2.1 (2 * u i) hlower hupper, hb.2.2⟩
  have hmassSum :
      (∑ i : Fin n,
        |harperScheduledReciprocalMass y (start + (i : ℕ)) - Real.log 2|) ≤
        harperScheduledErrorTail
          (harperScheduledReciprocalEnvelope c C) start := by
    calc
      (∑ i : Fin n,
        |harperScheduledReciprocalMass y (start + (i : ℕ)) - Real.log 2|) ≤
          ∑ i : Fin n,
            harperScheduledReciprocalEnvelope c C (start + (i : ℕ)) :=
        Finset.sum_le_sum fun i _hi ↦ (hpoint i).1
      _ ≤ harperScheduledErrorTail
          (harperScheduledReciprocalEnvelope c C) start :=
        sum_fin_le_harperScheduledErrorTail
          (harperScheduledReciprocalEnvelope_nonneg hC.le)
          (summable_harperScheduledReciprocalEnvelope hc hC.le) start n
  have hmassIdentity :
      (∑ i : Fin n,
          harperScheduledReciprocalMass y (start + (i : ℕ))) -
          (n : ℝ) * Real.log 2 =
        ∑ i : Fin n,
          (harperScheduledReciprocalMass y (start + (i : ℕ)) -
            Real.log 2) := by
    rw [Finset.sum_sub_distrib]
    simp
  have hmassFinal :
      |(∑ i : Fin n,
          harperScheduledReciprocalMass y (start + (i : ℕ))) -
          (n : ℝ) * Real.log 2| ≤
        harperScheduledErrorTail
          (harperScheduledReciprocalEnvelope c C) start := by
    rw [hmassIdentity]
    exact (Finset.abs_sum_le_sum_abs _ _).trans hmassSum
  refine ⟨hmassFinal, ?_, ?_⟩
  · calc
      (∑ i : Fin n,
          |harperScheduledOscillationMass y (start + (i : ℕ)) (2 * u i)|) ≤
          ∑ i : Fin n,
            harperScheduledOscillationEnvelope M c C (start + (i : ℕ)) :=
        Finset.sum_le_sum fun i _hi ↦ (hpoint i).2.1
      _ ≤ harperScheduledErrorTail
          (harperScheduledOscillationEnvelope M c C) start :=
        sum_fin_le_harperScheduledErrorTail
          (harperScheduledOscillationEnvelope_nonneg M hC.le)
          (summable_harperScheduledOscillationEnvelope M hc hC.le) start n
  · calc
      (∑ i : Fin n,
          harperScheduledSquareMass y (start + (i : ℕ))) ≤
          ∑ i : Fin n,
            harperScheduledSquareEnvelope (start + (i : ℕ)) :=
        Finset.sum_le_sum fun i _hi ↦ (hpoint i).2.2
      _ ≤ harperScheduledErrorTail harperScheduledSquareEnvelope start :=
        sum_fin_le_harperScheduledErrorTail
          harperScheduledSquareEnvelope_nonneg
          summable_harperScheduledSquareEnvelope start n





noncomputable def harperVaryingInverseEulerProduct
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (u : HarperPrimeIndex y → ℝ) (eta : HarperPrimeCube y) : ℝ :=
  ∏ p ∈ S, (harperCoordinateFactor p.1 (u p) (eta p))⁻¹

theorem integral_harperVaryingInverseEulerProduct
    (y : ℕ) (S : Finset (HarperPrimeIndex y))
    (u : HarperPrimeIndex y → ℝ) :
    ∫ eta, harperVaryingInverseEulerProduct y S u eta
        ∂harperFairCubeLaw y =
      ∏ p ∈ S, harperInverseEulerPrimeMoment p.1 (u p) := by
  let g : HarperPrimeIndex y → Bool → ℝ := fun p b ↦
    if p ∈ S then (harperCoordinateFactor p.1 (u p) b)⁻¹ else 1
  have hfactor := integral_prod_harperFairCubeLaw y g
  have hleft : (fun eta ↦ ∏ p : HarperPrimeIndex y, g p (eta p)) =
      harperVaryingInverseEulerProduct y S u := by
    funext eta
    simp only [g, Finset.prod_ite_mem, Finset.univ_inter]
    rfl
  have hright : (∏ p : HarperPrimeIndex y, ∫ b, g p b ∂coin) =
      ∏ p ∈ S, harperInverseEulerPrimeMoment p.1 (u p) := by
    calc
      (∏ p : HarperPrimeIndex y, ∫ b, g p b ∂coin) =
          ∏ p : HarperPrimeIndex y,
            if p ∈ S then harperInverseEulerPrimeMoment p.1 (u p) else 1 := by
        apply Finset.prod_congr rfl
        intro p _hp
        by_cases hpS : p ∈ S
        · simp only [g, if_pos hpS]
          rfl
        · simp only [g, if_neg hpS]
          rw [integral_coin_bool]
          norm_num
      _ = ∏ p ∈ S, harperInverseEulerPrimeMoment p.1 (u p) :=
        Fintype.prod_ite_mem S _
  rw [hleft, hright] at hfactor
  exact hfactor




noncomputable def harperScheduledVaryingInverseEulerProduct
    (y start n : ℕ) (u : Fin n → ℝ)
    (eta : HarperPrimeCube y) : ℝ :=
  ∏ i : Fin n,
    harperInverseEulerBlockProduct y
      (harperScheduledPrimeBlock y (start + (i : ℕ))) (u i) eta

noncomputable def harperScheduledVaryingInverseExponent
    (y start n : ℕ) (u : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ p ∈ harperScheduledPrimeBlock y (start + (i : ℕ)),
    harperInverseEulerPrimeExponent p.1 (u i)

theorem harperScheduledVaryingInverseEulerProduct_eq_rangeFrom
    (y start n : ℕ) (u : Fin n → ℝ) (eta : HarperPrimeCube y) :
    harperScheduledVaryingInverseEulerProduct y start n u eta =
      harperVaryingInverseEulerProduct y
        (harperScheduledPrimeRangeFrom y start n)
        (harperScheduledPrimeHeight y start n u) eta := by
  unfold harperScheduledVaryingInverseEulerProduct
    harperInverseEulerBlockProduct harperVaryingInverseEulerProduct
    harperScheduledPrimeRangeFrom
  rw [Finset.prod_biUnion
    (pairwiseDisjoint_harperScheduledPrimeBlock_add y start n)]
  rw [Finset.prod_range]
  apply Finset.prod_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro p hp
  rw [harperScheduledPrimeHeight_eq y start n u i hp]
















noncomputable def harperScheduledDyadicOscillationEnvelope
    (d : ℕ) (c C : ℝ) (j : ℕ) : ℝ :=
  4 * (2 : ℝ) ^ d * invLog (harperBlockEndpoint j) +
    7 * harperScheduledThetaEnvelope c C j

theorem harperScheduledDyadicOscillationEnvelope_nonneg
    (d : ℕ) {c C : ℝ} (hC : 0 ≤ C) (j : ℕ) :
    0 ≤ harperScheduledDyadicOscillationEnvelope d c C j := by
  unfold harperScheduledDyadicOscillationEnvelope
  exact add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
      (invLog_harperBlockEndpoint_pos j).le)
    (mul_nonneg (by norm_num)
      (harperScheduledThetaEnvelope_nonneg hC j))

theorem summable_harperScheduledDyadicOscillationEnvelope
    (d : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    Summable (harperScheduledDyadicOscillationEnvelope d c C) := by
  exact (summable_invLog_harperBlockEndpoint.mul_left
      (4 * (2 : ℝ) ^ d)).add
    ((summable_harperScheduledThetaEnvelope hc hC).mul_left 7)

theorem invLog_harperBlockEndpoint_succ_le_dyadic
    {d j : ℕ} (hdj : d + 3 ≤ j) :
    invLog (harperBlockEndpoint (j + 1)) ≤
      (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ d := by
  let q : ℝ := 1 / 2
  let a : ℝ := ((16 : ℝ) * Real.log 2)⁻¹
  have ha0 : 0 ≤ a := by
    dsimp [a]
    positivity
  have ha1 : a ≤ 1 := by
    simpa only [a, invLog_harperBlockEndpoint_eq, pow_zero, mul_one] using
      invLog_harperBlockEndpoint_le_one 0
  have hq0 : 0 ≤ q := by norm_num [q]
  have hq1 : q ≤ 1 := by norm_num [q]
  have hshift : d + 3 ≤ j + 1 := by omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hshift
  have hpow : q ^ (j + 1) ≤ q ^ (d + 3) := by
    rw [hk, pow_add]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (pow_le_one₀ hq0 hq1) (pow_nonneg hq0 _)
  rw [invLog_harperBlockEndpoint_eq]
  change a * q ^ (j + 1) ≤ (1 / 8 : ℝ) * q ^ d
  calc
    a * q ^ (j + 1) ≤ 1 * q ^ (j + 1) :=
      mul_le_mul_of_nonneg_right ha1 (pow_nonneg hq0 _)
    _ ≤ q ^ (d + 3) := by simpa using hpow
    _ = (1 / 8 : ℝ) * q ^ d := by
      rw [show d + 3 = d + 3 by rfl, pow_add]
      norm_num [q]
      ring



theorem exists_harperScheduledDyadicOscillationBounds :
    ∃ c > 0, ∃ C > 0, ∃ J : ℕ,
      ∀ d j y : ℕ, J + d ≤ j →
        harperBlockEndpoint (j + 1) ≤ y →
          ∀ t u : ℝ,
            (1 / 2 : ℝ) ^ (d + 1) < |t| → |t| ≤ 1 →
              |u - t| *
                  Real.log (harperBlockEndpoint (j + 1) : ℝ) ≤ 1 →
                |harperScheduledOscillationMass y j (2 * u)| ≤
                  harperScheduledDyadicOscillationEnvelope d c C j := by
  obtain ⟨c, hc, C, hC, Jraw, hraw⟩ :=
    exists_mediumPNT_harperScheduledPrimeOscillation_bound
  let J := max Jraw 3
  refine ⟨c, hc, C, hC, J, ?_⟩
  intro d j y hj hy t u htLower htUpper hmesh
  have hjRaw : Jraw ≤ j := by
    have : Jraw ≤ J := le_max_left _ _
    omega
  have hjd : d + 3 ≤ j := by
    have : 3 ≤ J := le_max_right _ _
    omega
  let delta : ℝ := harperScheduledThetaEnvelope c C j
  let ell : ℝ := invLog (harperBlockEndpoint j)
  have hdelta : 0 ≤ delta := by
    dsimp [delta]
    exact harperScheduledThetaEnvelope_nonneg hC.le j
  have hell0 : 0 ≤ ell := (invLog_harperBlockEndpoint_pos j).le
  have hell1 : ell ≤ 1 := invLog_harperBlockEndpoint_le_one j
  have hlogSucc : 0 < Real.log (harperBlockEndpoint (j + 1) : ℝ) :=
    Real.log_pos (by
      exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 16)
        (harperBlockEndpoint_ge_sixteen (j + 1)))
  have hdisp : |u - t| ≤
      invLog (harperBlockEndpoint (j + 1)) := by
    unfold invLog
    rw [inv_eq_one_div]
    exact (le_div_iff₀ hlogSucc).2 (by simpa using hmesh)
  have hscale := invLog_harperBlockEndpoint_succ_le_dyadic hjd
  have hdispDyadic : |u - t| ≤
      (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ d := hdisp.trans hscale
  have hqpos : 0 < (1 / 2 : ℝ) ^ d := by positivity
  have hreverse := abs_sub_abs_le_abs_sub t u
  rw [abs_sub_comm t u] at hreverse
  have htLower' : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ d < |t| := by
    rw [pow_succ] at htLower
    simpa [mul_comm] using htLower
  have huLower : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ d < |u| := by
    linarith
  have huPos : 0 < |u| := lt_of_lt_of_le (mul_pos (by norm_num) hqpos) huLower.le
  have hquarterInv :
      ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ d)⁻¹ =
        4 * (2 : ℝ) ^ d := by
    rw [one_div_pow]
    field_simp
  have huInv : |u|⁻¹ ≤ 4 * (2 : ℝ) ^ d := by
    calc
      |u|⁻¹ ≤ ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ d)⁻¹ :=
        inv_anti₀ (mul_pos (by norm_num) hqpos) huLower.le
      _ = 4 * (2 : ℝ) ^ d := hquarterInv
  have hboundary : 2 / |2 * u| ≤ 4 * (2 : ℝ) ^ d := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 / (2 * |u|) = |u|⁻¹ := by field_simp
      _ ≤ 4 * (2 : ℝ) ^ d := huInv
  have hqle : (1 / 2 : ℝ) ^ d ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have huUpper : |u| ≤ 2 := by
    have hutriangle : |u| ≤ |u - t| + |t| := by
      calc
        |u| = |(u - t) + t| := by ring_nf
        _ ≤ |u - t| + |t| := abs_add_le _ _
    linarith
  have htauUpper : |2 * u| ≤ 4 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have htau : 2 * u ≠ 0 := by
    intro hzero
    have : u = 0 := by linarith
    rw [this, abs_zero] at huPos
    exact lt_irrefl 0 huPos
  have hbase := hraw j hjRaw y hy (2 * u) htau
  have hratio :
      ((harperBlockEndpoint (j + 1) : ℝ) /
          harperBlockEndpoint j) = (harperBlockEndpoint j : ℝ) := by
    rw [harperBlockEndpoint_succ]
    push_cast
    have hAne : (harperBlockEndpoint j : ℝ) ≠ 0 := by
      exact_mod_cast (harperBlockEndpoint_pos j).ne'
    field_simp
  have hlogCancel :
      Real.log ((harperBlockEndpoint (j + 1) : ℝ) /
          harperBlockEndpoint j) * ell = 1 := by
    rw [hratio]
    dsimp [ell, invLog]
    exact mul_inv_cancel₀
      (Real.log_pos (by
        exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 16)
          (harperBlockEndpoint_ge_sixteen j))).ne'
  change |harperScheduledOscillationMass y j (2 * u)| ≤ _
  calc
    |harperScheduledOscillationMass y j (2 * u)| ≤
        (2 / |2 * u| + 2 * delta +
          delta * (1 + |2 * u|) *
            Real.log ((harperBlockEndpoint (j + 1) : ℝ) /
              harperBlockEndpoint j)) * ell := by
      simpa only [harperScheduledOscillationMass, delta, ell,
        harperScheduledThetaEnvelope] using hbase
    _ = (2 / |2 * u|) * ell + 2 * delta * ell +
        delta * (1 + |2 * u|) *
          (Real.log ((harperBlockEndpoint (j + 1) : ℝ) /
            harperBlockEndpoint j) * ell) := by ring
    _ = (2 / |2 * u|) * ell + 2 * delta * ell +
        delta * (1 + |2 * u|) := by rw [hlogCancel, mul_one]
    _ ≤ (4 * (2 : ℝ) ^ d) * ell + 2 * delta + 5 * delta := by
      have hfirst := mul_le_mul_of_nonneg_right hboundary hell0
      have hsecond : 2 * delta * ell ≤ 2 * delta := by nlinarith
      have hthird : delta * (1 + |2 * u|) ≤ 5 * delta := by
        nlinarith
      linarith
    _ = harperScheduledDyadicOscillationEnvelope d c C j := by
      dsimp [ell, delta, harperScheduledDyadicOscillationEnvelope]
      ring


theorem exists_harperScheduledCumulativeReciprocalSquareBounds :
    ∃ c > 0, ∃ C > 0, ∃ J : ℕ,
      ∀ start n y : ℕ, J ≤ start →
        harperBlockEndpoint (start + n) ≤ y →
          |(∑ i : Fin n,
              harperScheduledReciprocalMass y (start + (i : ℕ))) -
                (n : ℝ) * Real.log 2| ≤
            harperScheduledErrorTail
              (harperScheduledReciprocalEnvelope c C) start ∧
          (∑ i : Fin n,
              harperScheduledSquareMass y (start + (i : ℕ))) ≤
            harperScheduledErrorTail harperScheduledSquareEnvelope start := by
  obtain ⟨c, hc, C, hC, J, hcum⟩ :=
    exists_harperScheduledCumulativeErrorBounds 1
  refine ⟨c, hc, C, hC, J, ?_⟩
  intro start n y hstart hy
  let u : Fin n → ℝ := fun _ ↦ 1
  have h := hcum start n y hstart hy u
    (fun _ ↦ by simp [u]) (fun _ ↦ by simp [u])
  exact ⟨h.1, h.2.2⟩



theorem exists_harperScheduledDyadicCumulativeErrorBounds :
    ∃ c₀ > 0, ∃ C₀ > 0, ∃ c > 0, ∃ C > 0, ∃ J : ℕ,
      ∀ d start n y : ℕ, J + d ≤ start →
        harperBlockEndpoint (start + n) ≤ y →
          ∀ t u : Fin n → ℝ,
            (∀ i, (1 / 2 : ℝ) ^ (d + 1) < |t i|) →
            (∀ i, |t i| ≤ 1) →
            (∀ i, |u i - t i| *
              Real.log (harperBlockEndpoint
                (start + (i : ℕ) + 1) : ℝ) ≤ 1) →
              |(∑ i : Fin n,
                  harperScheduledReciprocalMass y (start + (i : ℕ))) -
                    (n : ℝ) * Real.log 2| ≤
                harperScheduledErrorTail
                  (harperScheduledReciprocalEnvelope c₀ C₀) start ∧
              (∑ i : Fin n,
                  |harperScheduledOscillationMass y
                    (start + (i : ℕ)) (2 * u i)|) ≤
                harperScheduledErrorTail
                  (harperScheduledDyadicOscillationEnvelope d c C) start ∧
              (∑ i : Fin n,
                  harperScheduledSquareMass y (start + (i : ℕ))) ≤
                harperScheduledErrorTail harperScheduledSquareEnvelope start := by
  obtain ⟨c₀, hc₀, C₀, hC₀, J₀, hbase⟩ :=
    exists_harperScheduledCumulativeReciprocalSquareBounds
  obtain ⟨c, hc, C, hC, Josc, hosc⟩ :=
    exists_harperScheduledDyadicOscillationBounds
  let J := max J₀ Josc
  refine ⟨c₀, hc₀, C₀, hC₀, c, hc, C, hC, J, ?_⟩
  intro d start n y hstart hy t u htLower htUpper hmesh
  have hstart₀ : J₀ ≤ start := by
    have : J₀ ≤ J := le_max_left _ _
    omega
  have hstartOsc : Josc + d ≤ start := by
    have : Josc ≤ J := le_max_right _ _
    omega
  have hbase' := hbase start n y hstart₀ hy
  have hyi : ∀ i : Fin n,
      harperBlockEndpoint (start + (i : ℕ) + 1) ≤ y := by
    intro i
    have hindex : start + (i : ℕ) + 1 ≤ start + n := by omega
    exact (monotone_harperBlockEndpoint hindex).trans hy
  have hpoint : ∀ i : Fin n,
      |harperScheduledOscillationMass y
        (start + (i : ℕ)) (2 * u i)| ≤
          harperScheduledDyadicOscillationEnvelope d c C
            (start + (i : ℕ)) := by
    intro i
    apply hosc d (start + (i : ℕ)) y (by omega) (hyi i)
      (t i) (u i) (htLower i) (htUpper i)
    exact hmesh i
  refine ⟨hbase'.1, ?_, hbase'.2⟩
  calc
    (∑ i : Fin n,
        |harperScheduledOscillationMass y
          (start + (i : ℕ)) (2 * u i)|) ≤
        ∑ i : Fin n,
          harperScheduledDyadicOscillationEnvelope d c C
            (start + (i : ℕ)) :=
      Finset.sum_le_sum fun i _hi ↦ hpoint i
    _ ≤ harperScheduledErrorTail
        (harperScheduledDyadicOscillationEnvelope d c C) start :=
      sum_fin_le_harperScheduledErrorTail
        (harperScheduledDyadicOscillationEnvelope_nonneg d hC.le)
        (summable_harperScheduledDyadicOscillationEnvelope d hc hC.le)
        start n


theorem invLog_harperBlockEndpoint_le_geometric (j : ℕ) :
    invLog (harperBlockEndpoint j) ≤ (1 / 2 : ℝ) ^ j := by
  have ha : ((16 : ℝ) * Real.log 2)⁻¹ ≤ 1 := by
    simpa only [invLog_harperBlockEndpoint_eq, pow_zero, mul_one] using
      invLog_harperBlockEndpoint_le_one 0
  rw [invLog_harperBlockEndpoint_eq]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ha
    (show 0 ≤ (1 / 2 : ℝ) ^ j by positivity)


theorem harperScheduledDyadicBoundary_le_geometric
    {d j : ℕ} (hdj : d ≤ j) :
    4 * (2 : ℝ) ^ d * invLog (harperBlockEndpoint j) ≤
      4 * (1 / 2 : ℝ) ^ (j - d) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hdj
  have hell := invLog_harperBlockEndpoint_le_geometric j
  have hcancel : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d = 1 := by
    rw [one_div_pow]
    field_simp
  calc
    4 * (2 : ℝ) ^ d * invLog (harperBlockEndpoint j) ≤
        4 * (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ j :=
      mul_le_mul_of_nonneg_left hell (by positivity)
    _ = 4 * (1 / 2 : ℝ) ^ r := by
      rw [hr, pow_add]
      calc
        4 * (2 : ℝ) ^ d *
            ((1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ r) =
            4 * ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d) *
              (1 / 2 : ℝ) ^ r := by ring
        _ = 4 * (1 / 2 : ℝ) ^ r := by rw [hcancel]; ring
    _ = 4 * (1 / 2 : ℝ) ^ (j - d) := by rw [hr]; simp



theorem harperScheduledDyadicBoundaryTail_le_eight
    {d start : ℕ} (hds : d ≤ start) :
    harperScheduledErrorTail
        (fun j : ℕ ↦
          4 * (2 : ℝ) ^ d * invLog (harperBlockEndpoint j)) start ≤ 8 := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hds
  have hterm : ∀ k : ℕ,
      4 * (2 : ℝ) ^ d *
          invLog (harperBlockEndpoint (k + start)) ≤
        4 * (1 / 2 : ℝ) ^ k := by
    intro k
    have hell := invLog_harperBlockEndpoint_le_geometric (k + start)
    have hcancel : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d = 1 := by
      rw [one_div_pow]
      field_simp
    have hqr : (1 / 2 : ℝ) ^ r ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    calc
      4 * (2 : ℝ) ^ d *
          invLog (harperBlockEndpoint (k + start)) ≤
          4 * (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (k + start) :=
        mul_le_mul_of_nonneg_left hell (by positivity)
      _ = 4 * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ r := by
        rw [hr]
        rw [show k + (d + r) = k + d + r by omega, pow_add, pow_add]
        calc
          4 * (2 : ℝ) ^ d *
              ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ d *
                (1 / 2 : ℝ) ^ r) =
              4 * (1 / 2 : ℝ) ^ k *
                ((2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d) *
                  (1 / 2 : ℝ) ^ r := by ring
          _ = 4 * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ r := by
            rw [hcancel]
            ring
      _ ≤ 4 * (1 / 2 : ℝ) ^ k * 1 :=
        mul_le_mul_of_nonneg_left hqr (by positivity)
      _ = 4 * (1 / 2 : ℝ) ^ k := by ring
  have hleft : Summable (fun k : ℕ ↦
      4 * (2 : ℝ) ^ d * invLog (harperBlockEndpoint (k + start))) := by
    have hbase := summable_invLog_harperBlockEndpoint.mul_left
      (4 * (2 : ℝ) ^ d)
    exact (summable_nat_add_iff start).2 hbase
  have hright : Summable (fun k : ℕ ↦ 4 * (1 / 2 : ℝ) ^ k) :=
    summable_geometric_two.mul_left 4
  calc
    harperScheduledErrorTail
        (fun j : ℕ ↦
          4 * (2 : ℝ) ^ d * invLog (harperBlockEndpoint j)) start =
        ∑' k : ℕ,
          4 * (2 : ℝ) ^ d * invLog (harperBlockEndpoint (k + start)) := rfl
    _ ≤ ∑' k : ℕ, 4 * (1 / 2 : ℝ) ^ k :=
      hleft.tsum_le_tsum hterm hright
    _ = 8 := by
      rw [summable_geometric_two.tsum_mul_left, tsum_geometric_two]
      norm_num

theorem harperScheduledDyadicOscillationTail_le
    {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C)
    {d start : ℕ} (hds : d ≤ start) :
    harperScheduledErrorTail
        (harperScheduledDyadicOscillationEnvelope d c C) start ≤
      8 + 7 * (∑' j : ℕ, harperScheduledThetaEnvelope c C j) := by
  let b : ℕ → ℝ := fun j ↦
    4 * (2 : ℝ) ^ d * invLog (harperBlockEndpoint j)
  let delta : ℕ → ℝ := harperScheduledThetaEnvelope c C
  have hb : Summable b := by
    exact summable_invLog_harperBlockEndpoint.mul_left (4 * (2 : ℝ) ^ d)
  have hd : Summable delta := summable_harperScheduledThetaEnvelope hc hC
  have hbShift : Summable (fun k : ℕ ↦ b (k + start)) :=
    (summable_nat_add_iff start).2 hb
  have hdShift : Summable (fun k : ℕ ↦ delta (k + start)) :=
    (summable_nat_add_iff start).2 hd
  have hsplit :
      harperScheduledErrorTail
          (harperScheduledDyadicOscillationEnvelope d c C) start =
        harperScheduledErrorTail b start +
          7 * harperScheduledErrorTail delta start := by
    unfold harperScheduledErrorTail
    rw [show (fun k : ℕ ↦
        harperScheduledDyadicOscillationEnvelope d c C (k + start)) =
      (fun k : ℕ ↦ b (k + start) + 7 * delta (k + start)) by rfl]
    rw [hbShift.tsum_add (hdShift.mul_left 7), hdShift.tsum_mul_left]
  rw [hsplit]
  have hbTail : harperScheduledErrorTail b start ≤ 8 := by
    exact harperScheduledDyadicBoundaryTail_le_eight hds
  have hdTail : harperScheduledErrorTail delta start ≤ ∑' j : ℕ, delta j :=
    harperScheduledErrorTail_le_tsum
      (harperScheduledThetaEnvelope_nonneg hC) hd start
  nlinarith


end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceArithmeticMoments.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos.Problem1144

noncomputable section


















def candidateEulerMixedExponent {ι : Type*} (p : ℕ) (s : Finset ι)
    (t : ι → ℝ) : ℝ :=
  (2 * (∑ i ∈ s, Real.cos (t i * Real.log (p : ℝ))) ^ 2 -
      ∑ i ∈ s, Real.cos (2 * (t i * Real.log (p : ℝ)))) / (p : ℝ) +
    (4 / 3 : ℝ) * s.card * (Real.sqrt (p : ℝ))⁻¹ ^ 3




theorem candidateEulerMixedExponent_eq_pairKernel {ι : Type*}
    (p : ℕ) (s : Finset ι) (t : ι → ℝ) :
    candidateEulerMixedExponent p s t =
      ((s.card : ℝ) + ∑ ij ∈ s.offDiag,
        (Real.cos ((t ij.1 - t ij.2) * Real.log (p : ℝ)) +
          Real.cos ((t ij.1 + t ij.2) * Real.log (p : ℝ)))) / p +
        (4 / 3 : ℝ) * s.card * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
  classical
  let c : ι → ℝ := fun i => Real.cos (t i * Real.log (p : ℝ))
  have hsq : (∑ i ∈ s, c i) ^ 2 =
      (∑ i ∈ s, c i ^ 2) + ∑ ij ∈ s.offDiag, c ij.1 * c ij.2 := by
    rw [pow_two, Finset.sum_mul_sum,
      ← Finset.sum_product s s (fun ij => c ij.1 * c ij.2),
      ← Finset.diag_union_offDiag, Finset.sum_union (Finset.disjoint_diag_offDiag s),
      Finset.sum_diag]
    simp only [pow_two]
  have hsecond : (∑ i ∈ s, Real.cos (2 * (t i * Real.log (p : ℝ)))) =
      2 * (∑ i ∈ s, c i ^ 2) - s.card := by
    simp only [Real.cos_two_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, c]
  have hpairs : (∑ ij ∈ s.offDiag,
      (Real.cos ((t ij.1 - t ij.2) * Real.log (p : ℝ)) +
        Real.cos ((t ij.1 + t ij.2) * Real.log (p : ℝ)))) =
      2 * ∑ ij ∈ s.offDiag, c ij.1 * c ij.2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ij _
    simp only [sub_mul, add_mul, Real.cos_sub, Real.cos_add, c]
    ring
  unfold candidateEulerMixedExponent
  rw [hsecond, hpairs]
  change (2 * (∑ i ∈ s, c i) ^ 2 - _) / _ + _ = _
  rw [hsq]
  ring



theorem candidate_eulerFactor_le_exp_quadratic
    (ω : Problem520.Omega) {p : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p) (t : ℝ) :
    Problem520.harperEulerFactor ω p t ≤
      Real.exp (2 * Problem520.ε ω p * Real.cos (t * Real.log (p : ℝ)) /
          Real.sqrt (p : ℝ) - Real.cos (2 * (t * Real.log (p : ℝ))) / p +
        (4 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3) := by
  have h := (abs_le.mp
    (Problem520.abs_harperLogPrimeIncrement_sub_main_le ω hp4 t)).2
  rw [Problem520.harperLogPrimeIncrement_eq_half_log_factor] at h
  have hlog : Real.log (Problem520.harperEulerFactor ω p t) ≤
      2 * Problem520.ε ω p * Real.cos (t * Real.log (p : ℝ)) /
          Real.sqrt (p : ℝ) - Real.cos (2 * (t * Real.log (p : ℝ))) / p +
        (4 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3 := by
    ring_nf at h ⊢
    linarith
  simpa only [Real.exp_log (Problem520.harperEulerFactor_pos ω hp t)] using
    Real.exp_le_exp.mpr hlog



theorem candidate_integral_coin_mixedEuler_le {ι : Type*}
    {p : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p) (s : Finset ι) (t : ι → ℝ) :
    (∫ b, ∏ i ∈ s, Problem520.harperCoordinateFactor p (t i) b
      ∂Problem520.coin) ≤ Real.exp (candidateEulerMixedExponent p s t) := by
  let L : ℝ := 2 * (∑ i ∈ s, Real.cos (t i * Real.log (p : ℝ))) /
    Real.sqrt (p : ℝ)
  let B : ℝ := -(∑ i ∈ s, Real.cos (2 * (t i * Real.log (p : ℝ)))) / p +
    (4 / 3 : ℝ) * s.card * (Real.sqrt (p : ℝ))⁻¹ ^ 3
  have hprod (b : Bool) :
      (∏ i ∈ s, Problem520.harperCoordinateFactor p (t i) b) ≤
        Real.exp (Problem520.ε (fun _ => b) p * L + B) := by
    calc
      (∏ i ∈ s, Problem520.harperCoordinateFactor p (t i) b) ≤
          ∏ i ∈ s, Real.exp
            (2 * Problem520.ε (fun _ => b) p *
                Real.cos (t i * Real.log (p : ℝ)) / Real.sqrt (p : ℝ) -
              Real.cos (2 * (t i * Real.log (p : ℝ))) / p +
              (4 / 3 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ^ 3) := by
        exact Finset.prod_le_prod₀
          (fun i _ => Problem520.harperCoordinateFactor_nonneg p (t i) b)
          (fun i _ => candidate_eulerFactor_le_exp_quadratic (fun _ => b) hp hp4 (t i))
      _ = Real.exp (Problem520.ε (fun _ => b) p * L + B) := by
        rw [← Real.exp_sum]
        congr 1
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, L, B]
        ring
  have havg :
      (∫ b, ∏ i ∈ s, Problem520.harperCoordinateFactor p (t i) b
        ∂Problem520.coin) ≤ Real.exp B * Real.cosh L := by
    rw [Problem520.integral_coin_bool]
    have hf := hprod false
    have ht := hprod true
    simp only [Problem520.ε, Bool.false_eq_true, if_false, if_true,
      neg_one_mul, one_mul] at hf ht
    calc
      _ ≤ (Real.exp (-L + B) + Real.exp (L + B)) / 2 := by linarith
      _ = Real.exp B * Real.cosh L := by
        rw [Real.cosh_eq, Real.exp_add (-L) B, Real.exp_add L B]
        ring
  have hmain : B + L ^ 2 / 2 = candidateEulerMixedExponent p s t := by
    dsimp [B, L, candidateEulerMixedExponent]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    ring
  calc
    _ ≤ Real.exp B * Real.cosh L := havg
    _ ≤ Real.exp B * Real.exp (L ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq L) (Real.exp_pos B).le
    _ = Real.exp (candidateEulerMixedExponent p s t) := by
      rw [← Real.exp_add, hmain]



private theorem coordinateFactor_le_four {p : ℕ} (hp : p.Prime)
    (t : ℝ) (b : Bool) : Problem520.harperCoordinateFactor p t b ≤ 4 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hs1 : (1 : ℝ) ≤ Real.sqrt p := by
    exact Real.le_sqrt_of_sq_le (by simpa using hp1)
  have hinv : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
  have hdiv : (2 : ℝ) / Real.sqrt p ≤ 2 := by
    exact (div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hp.pos))).2 (by linarith)
  exact (Problem520.harperEulerFactor_le_uniformFactor (fun _ => b) hp.pos t).trans
    (by linarith)




theorem candidate_integral_mixedEuler_cube_le_all_primes {ι : Type*}
    (y : ℕ) (I : Problem520.HarperPrimeIndex y → Finset ι) (t : ι → ℝ) :
    (∫ η, ∏ p : Problem520.HarperPrimeIndex y,
      ∏ i ∈ I p, Problem520.harperCoordinateFactor p.1 (t i) (η p)
      ∂Problem520.harperFairCubeLaw y) ≤
      Real.exp (∑ p : Problem520.HarperPrimeIndex y,
        if 4 ≤ p.1 then candidateEulerMixedExponent p.1 (I p) t
        else (I p).card * Real.log 4) := by
  rw [Problem520.integral_prod_harperFairCubeLaw y
    (fun p b => ∏ i ∈ I p, Problem520.harperCoordinateFactor p.1 (t i) b),
    Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p _
    exact integral_nonneg fun b => Finset.prod_nonneg fun i _ =>
      Problem520.harperCoordinateFactor_nonneg p.1 (t i) b
  · intro p _
    split_ifs with hp4
    · exact candidate_integral_coin_mixedEuler_le
        (Nat.prime_of_mem_primesBelow p.2) hp4 (I p) t
    · have hprod (b : Bool) :
          (∏ i ∈ I p, Problem520.harperCoordinateFactor p.1 (t i) b) ≤
            (4 : ℝ) ^ (I p).card := by
        simpa using Finset.prod_le_prod₀
          (s := I p) (g := fun _ => (4 : ℝ))
          (fun i _ => Problem520.harperCoordinateFactor_nonneg p.1 (t i) b)
          (fun i _ => coordinateFactor_le_four
            (Nat.prime_of_mem_primesBelow p.2) (t i) b)
      rw [Problem520.integral_coin_bool, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      linarith [hprod false, hprod true]


end

end Erdos.Problem1144

end

-- Adapted from Erdos/Problem520/HarperVaryingLogPath.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Erdos
namespace Problem520











theorem harperCoordinateLogIncrement_eq_half_log_factor
    (p : Nat) (u : Real) (b : Bool) :
    harperCoordinateLogIncrement p u b =
      (1 / 2 : Real) * Real.log (harperCoordinateFactor p u b) := by
  simpa only [harperCoordinateLogIncrement, harperCoordinateFactor] using
    harperLogPrimeIncrement_eq_half_log_factor (fun _ => b) p u

theorem log_harperCoordinateFactor_eq_two_mul_logIncrement
    (p : Nat) (u : Real) (b : Bool) :
    Real.log (harperCoordinateFactor p u b) =
      2 * harperCoordinateLogIncrement p u b := by
  rw [harperCoordinateLogIncrement_eq_half_log_factor]
  ring



theorem log_harperEulerBlockEnergy_eq_two_mul_logBlockSum
    (y : Nat) (S : Finset (HarperPrimeIndex y))
    (u : Real) (eta : HarperPrimeCube y) :
    Real.log
        (∏ p ∈ S, harperCoordinateFactor p.1 u (eta p)) =
      2 * harperLogBlockSum y S u eta := by
  rw [Real.log_prod]
  · unfold harperLogBlockSum
    calc
      (∑ p ∈ S, Real.log (harperCoordinateFactor p.1 u (eta p))) =
          ∑ p ∈ S, 2 * harperCoordinateLogIncrement p.1 u (eta p) := by
        apply Finset.sum_congr rfl
        intro p hpS
        exact log_harperCoordinateFactor_eq_two_mul_logIncrement
          p.1 u (eta p)
      _ = 2 * ∑ p ∈ S,
          harperCoordinateLogIncrement p.1 u (eta p) := by
        rw [Finset.mul_sum]
  · intro p hpS
    unfold harperCoordinateFactor
    exact (harperEulerFactor_pos (fun _ => eta p)
      (Nat.prime_of_mem_primesBelow p.property) u).ne'


noncomputable def harperScheduledLogBlockVectorVarying
    (y start n : Nat) (u : Fin n -> Real) :
    HarperPrimeCube y -> (Fin n -> Real) :=
  fun eta i => harperLogBlockSum y
    (harperScheduledPrimeBlock y (start + (i : Nat))) (u i) eta



noncomputable def harperScheduledCenteredBlockVectorVarying
    (y start n : Nat) (t : Real) (u : Fin n -> Real) :
    HarperPrimeCube y -> (Fin n -> Real) :=
  fun eta i => harperCenteredLinearPrimeBlockSum y
    (harperScheduledPrimeBlock y (start + (i : Nat))) t (u i) eta


noncomputable def harperScheduledMainMeanVectorVarying
    (y start n : Nat) (t : Real) (u : Fin n -> Real) : Fin n -> Real :=
  fun i => harperLogMainBlockMean y
    (harperScheduledPrimeBlock y (start + (i : Nat))) t (u i)



theorem log_harperScheduledVaryingEulerEnergy_eq_two_mul_sum_logBlockVector
    (y start n : Nat) (u : Fin n -> Real) (eta : HarperPrimeCube y) :
    Real.log (harperScheduledVaryingEulerEnergy y start n u eta) =
      2 * ∑ i : Fin n,
        harperScheduledLogBlockVectorVarying y start n u eta i := by
  unfold harperScheduledVaryingEulerEnergy
  rw [Real.log_prod]
  · calc
      (∑ i : Fin n,
          Real.log
            (∏ p ∈ harperScheduledPrimeBlock y (start + (i : Nat)),
              harperCoordinateFactor p.1 (u i) (eta p))) =
          ∑ i : Fin n,
            2 * harperScheduledLogBlockVectorVarying
              y start n u eta i := by
        apply Finset.sum_congr rfl
        intro i _hi
        exact log_harperEulerBlockEnergy_eq_two_mul_logBlockSum y
          (harperScheduledPrimeBlock y (start + (i : Nat))) (u i) eta
      _ = 2 * ∑ i : Fin n,
          harperScheduledLogBlockVectorVarying y start n u eta i := by
        rw [Finset.mul_sum]
  · intro i _hi
    exact (Finset.prod_pos fun p hp =>
      (show 0 < harperCoordinateFactor p.1 (u i) (eta p) by
        unfold harperCoordinateFactor
        exact harperEulerFactor_pos (fun _ => eta p)
          (Nat.prime_of_mem_primesBelow p.property) (u i))).ne'

theorem sum_harperScheduledBlockCubicRemainder_eq_rangeFrom
    (y start n : Nat) :
    (∑ i : Fin n,
        harperBlockCubicRemainder y
          (harperScheduledPrimeBlock y (start + (i : Nat)))) =
      harperBlockCubicRemainder y
        (harperScheduledPrimeRangeFrom y start n) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k : Nat => harperBlockCubicRemainder y
      (harperScheduledPrimeBlock y (start + k))) n]
  have h := Finset.sum_biUnion
    (f := fun p : HarperPrimeIndex y =>
      (2 / 3 : Real) * (Real.sqrt (p.1 : Real))⁻¹ ^ 3)
    (pairwiseDisjoint_harperScheduledPrimeBlock_add y start n)
  simpa only [harperScheduledPrimeRangeFrom,
    harperBlockCubicRemainder] using h.symm




theorem abs_harperScheduledLogPathPartialSum_sub_centered_add_mean_le
    (y start n : Nat) (t : Real) (u : Fin n -> Real)
    (eta : HarperPrimeCube y) (k : Fin n) :
    |harperPathPartialSum
        (harperScheduledLogBlockVectorVarying y start n u eta) k -
      (harperPathPartialSum
          (harperScheduledCenteredBlockVectorVarying
            y start n t u eta) k +
        ∑ i ∈ Finset.Iic k,
          harperScheduledMainMeanVectorVarying y start n t u i)| <=
      (4 / 3 : Real) *
        (Real.sqrt (harperBlockEndpoint start : Real))⁻¹ := by
  unfold harperPathPartialSum
  rw [<- Finset.sum_add_distrib, <- Finset.sum_sub_distrib]
  calc
    |∑ i ∈ Finset.Iic k,
        (harperScheduledLogBlockVectorVarying y start n u eta i -
          (harperScheduledCenteredBlockVectorVarying
              y start n t u eta i +
            harperScheduledMainMeanVectorVarying y start n t u i))| <=
        ∑ i ∈ Finset.Iic k,
          |harperScheduledLogBlockVectorVarying y start n u eta i -
            (harperScheduledCenteredBlockVectorVarying
                y start n t u eta i +
              harperScheduledMainMeanVectorVarying y start n t u i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ <= ∑ i ∈ Finset.Iic k,
        harperBlockCubicRemainder y
          (harperScheduledPrimeBlock y (start + (i : Nat))) := by
      exact Finset.sum_le_sum fun i hi =>
        abs_harperLogBlockSum_sub_centered_add_mean_le y
          (harperScheduledPrimeBlock y (start + (i : Nat)))
          (fun p hp => by
            have := sixteen_le_prime_of_mem_harperScheduledPrimeBlock hp
            omega)
          t (u i) eta
    _ <= ∑ i : Fin n,
        harperBlockCubicRemainder y
          (harperScheduledPrimeBlock y (start + (i : Nat))) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Iic k).subset_univ
        (fun i _hi _hnot => harperBlockCubicRemainder_nonneg y _)
    _ = harperBlockCubicRemainder y
        (harperScheduledPrimeRangeFrom y start n) :=
      sum_harperScheduledBlockCubicRemainder_eq_rangeFrom y start n
    _ <= (4 / 3 : Real) *
        (Real.sqrt (harperBlockEndpoint start : Real))⁻¹ :=
      harperBlockCubicRemainder_rangeFrom_le y start n

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperPrefixGoodEvent.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Erdos.Problem520



















def harperPathPrefix {α : Type*} {n m : ℕ} (hm : m ≤ n)
    (u : Fin n → α) : Fin m → α :=
  fun i ↦ u ⟨i.val, i.isLt.trans_le hm⟩



noncomputable def harperScheduledVerticalPrefixPath
    (start n m : ℕ) (t : ℝ) : Fin m → ℝ :=
  fun i ↦ harperVerticalMeshPoint
    (harperScheduledVerticalMeshFinestSpacing start n)
    (n - 1 - i.val +
      (2 * Nat.clog 2 n - 2 * Nat.clog 2 (i.val + 1))) t


theorem harperPathPrefix_scheduledVerticalCheckpoint
    (start n m : ℕ) (hm : m ≤ n) (t : ℝ) :
    harperPathPrefix hm (harperScheduledVerticalCheckpoint start n t) =
      harperScheduledVerticalPrefixPath start n m t := by
  funext i
  rfl




def harperScheduledVerticalPrefixDenominator
    (start _n m : ℕ) : ℕ :=
  2048 * harperScheduledVerticalMeshRefinement m * 2 ^ (start + m)

theorem harperScheduledVerticalPrefixDenominator_pos (start n m : ℕ) :
    0 < harperScheduledVerticalPrefixDenominator start n m := by
  unfold harperScheduledVerticalPrefixDenominator
  exact Nat.mul_pos
    (Nat.mul_pos (by norm_num)
      (harperScheduledVerticalMeshRefinement_pos m))
    (pow_pos (by norm_num) _)



theorem harperScheduledVerticalPrefixSpacing_eq
    (start n m : ℕ) (hm : m ≤ n) :
    harperVerticalMeshSpacing
        (harperScheduledVerticalMeshFinestSpacing start n)
        (harperScheduledVerticalPrefixLevel n m) =
      (harperScheduledVerticalPrefixDenominator start n m : ℝ)⁻¹ := by
  have hclog : Nat.clog 2 m ≤ Nat.clog 2 n :=
    Nat.clog_mono_right 2 hm
  have hexp : harperScheduledVerticalPrefixLevel n m +
        2 * Nat.clog 2 m + (start + m) =
      2 * Nat.clog 2 n + (start + n) := by
    unfold harperScheduledVerticalPrefixLevel
    omega
  have hpow :
      ((2 ^ harperScheduledVerticalPrefixLevel n m : ℕ) : ℝ) *
          (harperScheduledVerticalMeshRefinement m : ℝ) *
          ((2 ^ (start + m) : ℕ) : ℝ) =
        (harperScheduledVerticalMeshRefinement n : ℝ) *
          ((2 ^ (start + n) : ℕ) : ℝ) := by
    norm_cast
    unfold harperScheduledVerticalMeshRefinement
    rw [← pow_add, ← pow_add, ← pow_add, hexp]
  have hrefineN0 :
      (harperScheduledVerticalMeshRefinement n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt
      (harperScheduledVerticalMeshRefinement_pos n)
  have hrefineM0 :
      (harperScheduledVerticalMeshRefinement m : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt
      (harperScheduledVerticalMeshRefinement_pos m)
  have hblockN0 : ((2 ^ (start + n) : ℕ) : ℝ) ≠ 0 := by positivity
  unfold harperVerticalMeshSpacing
    harperScheduledVerticalMeshFinestSpacing
    harperScheduledVerticalPrefixDenominator
    harperScheduledVerticalMeshDenominator
  push_cast
  rw [show (2 : ℝ) ^ harperScheduledVerticalPrefixLevel n m =
      ((2 ^ harperScheduledVerticalPrefixLevel n m : ℕ) : ℝ) by
        norm_cast,
    show (2 : ℝ) ^ (start + m) =
      ((2 ^ (start + m) : ℕ) : ℝ) by norm_cast,
    show (2 : ℝ) ^ (start + n) =
      ((2 ^ (start + n) : ℕ) : ℝ) by norm_cast]
  field_simp [hrefineN0, hrefineM0, hblockN0]
  nlinarith [hpow]



noncomputable def harperScheduledVerticalPrefixFinestCheckpoint
    (start n m : ℕ) (t : ℝ) : ℝ :=
  harperVerticalMeshPoint
    (harperScheduledVerticalMeshFinestSpacing start n)
    (harperScheduledVerticalPrefixLevel n m) t


theorem harperScheduledVerticalPrefixPath_finest
    (start n m : ℕ) (hm : m ≤ n) (t : ℝ) :
    harperScheduledVerticalPrefixPath start n m
        (harperScheduledVerticalPrefixFinestCheckpoint start n m t) =
      harperScheduledVerticalPrefixPath start n m t := by
  funext i
  unfold harperScheduledVerticalPrefixPath
    harperScheduledVerticalPrefixFinestCheckpoint
  apply harperVerticalMeshPoint_nested
    (harperScheduledVerticalMeshFinestSpacing_pos start n)
  have hi := i.isLt
  have him : i.val + 1 ≤ m := by omega
  have hclog : Nat.clog 2 (i.val + 1) ≤ Nat.clog 2 m :=
    Nat.clog_mono_right 2 him
  unfold harperScheduledVerticalPrefixLevel
  omega




noncomputable def harperScheduledVerticalPrefixGrid
    (start n m M : ℕ) : Finset ℝ :=
  harperVerticalMeshGrid
    (harperScheduledVerticalMeshFinestSpacing start n)
    (harperScheduledVerticalPrefixLevel n m)
    (M * harperScheduledVerticalPrefixDenominator start n m)

theorem harperScheduledVerticalPrefixGrid_cover
    (start n m M : ℕ) (hm : m ≤ n) :
    ((M * harperScheduledVerticalPrefixDenominator start n m : ℕ) : ℝ) *
        harperVerticalMeshSpacing
          (harperScheduledVerticalMeshFinestSpacing start n)
          (harperScheduledVerticalPrefixLevel n m) =
      (M : ℝ) := by
  rw [harperScheduledVerticalPrefixSpacing_eq start n m hm]
  have hD :
      (harperScheduledVerticalPrefixDenominator start n m : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt
      (harperScheduledVerticalPrefixDenominator_pos start n m))
  push_cast
  field_simp



theorem harperScheduledVerticalPrefixFinestCheckpoint_mem_grid
    (start n m M : ℕ) (hm : m ≤ n) {t : ℝ} (ht : |t| ≤ M) :
    harperScheduledVerticalPrefixFinestCheckpoint start n m t ∈
      harperScheduledVerticalPrefixGrid start n m M := by
  unfold harperScheduledVerticalPrefixFinestCheckpoint
    harperScheduledVerticalPrefixGrid
  apply harperVerticalMeshPoint_mem_grid_of_abs_le
    (harperScheduledVerticalMeshFinestSpacing_pos start n)
  rw [harperScheduledVerticalPrefixGrid_cover start n m M hm]
  exact ht


noncomputable def harperScheduledVerticalPrefixFamily
    (start n m M : ℕ) : Finset (Fin m → ℝ) :=
  (harperScheduledVerticalPrefixGrid start n m M).image
    (harperScheduledVerticalPrefixPath start n m)


theorem harperScheduledVerticalPrefixPath_mem_family
    (start n m M : ℕ) (hm : m ≤ n) {t : ℝ} (ht : |t| ≤ M) :
    harperScheduledVerticalPrefixPath start n m t ∈
      harperScheduledVerticalPrefixFamily start n m M := by
  rw [harperScheduledVerticalPrefixFamily, Finset.mem_image]
  refine ⟨harperScheduledVerticalPrefixFinestCheckpoint start n m t,
    harperScheduledVerticalPrefixFinestCheckpoint_mem_grid
      start n m M hm ht, ?_⟩
  exact harperScheduledVerticalPrefixPath_finest start n m hm t




theorem card_harperScheduledVerticalPrefixFamily_le
    (start n m M : ℕ) :
    (harperScheduledVerticalPrefixFamily start n m M).card ≤
      2 * (M * harperScheduledVerticalPrefixDenominator start n m) + 1 := by
  exact Finset.card_image_le.trans (card_harperVerticalMeshGrid_le _ _ _)

theorem card_harperScheduledVerticalPrefixFamily_le_explicit
    (start n m M : ℕ) :
    (harperScheduledVerticalPrefixFamily start n m M).card ≤
      2 * (M * (2048 * harperScheduledVerticalMeshRefinement m *
        2 ^ (start + m))) + 1 := by
  simpa only [harperScheduledVerticalPrefixDenominator,
    harperScheduledVerticalMeshDenominator] using
      card_harperScheduledVerticalPrefixFamily_le start n m M




noncomputable def harperPrefixScheduledVaryingEulerEnergy
    (y start m : ℕ) (u : Fin m → ℝ) (eta : HarperPrimeCube y) : ℝ :=
  harperScheduledVaryingEulerEnergy y start m u eta


noncomputable def harperPrefixScheduledVaryingEulerReciprocal
    (y start m : ℕ) (u : Fin m → ℝ) (eta : HarperPrimeCube y) : ℝ :=
  (harperPrefixScheduledVaryingEulerEnergy y start m u eta)⁻¹


noncomputable def harperPrefixEulerNormalizer
    (y start m : ℕ) : ℝ :=
  ∏ p ∈ harperScheduledPrimeRangeFrom y start m,
    (1 + (p.1 : ℝ)⁻¹)



noncomputable def harperPrefixEulerReciprocalFirstMoment
    (y start m : ℕ) (u : Fin m → ℝ) : ℝ :=
  ∫ eta, harperPrefixScheduledVaryingEulerReciprocal y start m u eta
    ∂harperFairCubeLaw y

theorem harperPrefixScheduledVaryingEulerEnergy_pos
    (y start m : ℕ) (u : Fin m → ℝ) (eta : HarperPrimeCube y) :
    0 < harperPrefixScheduledVaryingEulerEnergy y start m u eta := by
  unfold harperPrefixScheduledVaryingEulerEnergy
    harperScheduledVaryingEulerEnergy
  apply Finset.prod_pos
  intro i hi
  apply Finset.prod_pos
  intro p hp
  unfold harperCoordinateFactor
  exact harperEulerFactor_pos (fun _ ↦ eta p)
    (Nat.prime_of_mem_primesBelow p.property) (u i)

theorem harperPrefixScheduledVaryingEulerReciprocal_pos
    (y start m : ℕ) (u : Fin m → ℝ) (eta : HarperPrimeCube y) :
    0 < harperPrefixScheduledVaryingEulerReciprocal y start m u eta := by
  exact inv_pos.mpr
    (harperPrefixScheduledVaryingEulerEnergy_pos y start m u eta)


theorem harperPrefixEulerNormalizer_pos (y start m : ℕ) :
    0 < harperPrefixEulerNormalizer y start m := by
  unfold harperPrefixEulerNormalizer
  apply Finset.prod_pos
  intro p hp
  have hp0 : (0 : ℝ) < p.1 := by
    exact_mod_cast (Nat.prime_of_mem_primesBelow p.property).pos
  have hinv : 0 < (p.1 : ℝ)⁻¹ := inv_pos.mpr hp0
  linarith


theorem integrable_harperPrefixScheduledVaryingEulerReciprocal
    (y start m : ℕ) (u : Fin m → ℝ) :
    Integrable (harperPrefixScheduledVaryingEulerReciprocal y start m u)
      (harperFairCubeLaw y) :=
  Integrable.of_finite





def harperPrefixEnergyWindowFailure
    (y start n M : ℕ)
    (lower upper : (m : ℕ) → (Fin m → ℝ) → ℝ) :
    Set (HarperPrimeCube y) :=
  ⋃ m ∈ Finset.Icc 1 n,
    ⋃ u ∈ harperScheduledVerticalPrefixFamily start n m M,
      ({eta | harperPrefixScheduledVaryingEulerEnergy
          y start m u eta < lower m u} ∪
        {eta | upper m u < harperPrefixScheduledVaryingEulerEnergy
          y start m u eta})



def harperPrefixEnergyWindowGoodSet
    (y start n M : ℕ)
    (lower upper : (m : ℕ) → (Fin m → ℝ) → ℝ) :
    Set (HarperPrimeCube y) :=
  (harperPrefixEnergyWindowFailure y start n M lower upper)ᶜ

@[simp] theorem mem_harperPrefixEnergyWindowGoodSet
    (y start n M : ℕ)
    (lower upper : (m : ℕ) → (Fin m → ℝ) → ℝ)
    (eta : HarperPrimeCube y) :
    eta ∈ harperPrefixEnergyWindowGoodSet y start n M lower upper ↔
      ∀ m : ℕ, m ∈ Finset.Icc 1 n →
        ∀ u : Fin m → ℝ,
          u ∈ harperScheduledVerticalPrefixFamily start n m M →
            lower m u ≤
                harperPrefixScheduledVaryingEulerEnergy y start m u eta ∧
              harperPrefixScheduledVaryingEulerEnergy y start m u eta ≤
                upper m u := by
  simp [harperPrefixEnergyWindowGoodSet,
    harperPrefixEnergyWindowFailure, not_lt]

theorem measurableSet_harperPrefixEnergyWindowGoodSet
    (y start n M : ℕ)
    (lower upper : (m : ℕ) → (Fin m → ℝ) → ℝ) :
    MeasurableSet
      (harperPrefixEnergyWindowGoodSet y start n M lower upper) := by
  exact Set.toFinite
    (harperPrefixEnergyWindowGoodSet y start n M lower upper) |>.measurableSet



noncomputable def harperPrefixEnergyWindowExactBudget
    (y start n M : ℕ)
    (lower upper : (m : ℕ) → (Fin m → ℝ) → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n,
    ∑ u ∈ harperScheduledVerticalPrefixFamily start n m M,
      (harperPrefixEulerNormalizer y start m / upper m u +
        harperPrefixEulerReciprocalFirstMoment y start m u * lower m u)



noncomputable def harperPrefixEnergyWindowFirstMomentBudget
    (start n M : ℕ)
    (lower upper : (m : ℕ) → (Fin m → ℝ) → ℝ)
    (upperFirstMoment : ℕ → ℝ)
    (inverseFirstMoment : (m : ℕ) → (Fin m → ℝ) → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 n,
    ∑ u ∈ harperScheduledVerticalPrefixFamily start n m M,
      (upperFirstMoment m / upper m u +
        inverseFirstMoment m u * lower m u)



theorem harperFairCubeLaw_real_prefixEnergy_gt_le
    (y start m : ℕ) (u : Fin m → ℝ) {U : ℝ} (hU : 0 < U) :
    (harperFairCubeLaw y).real
        {eta | U < harperPrefixScheduledVaryingEulerEnergy
          y start m u eta} ≤
      harperPrefixEulerNormalizer y start m / U := by
  have hsubset :
      {eta | U < harperPrefixScheduledVaryingEulerEnergy
          y start m u eta} ⊆
        {eta | U ≤ harperScheduledVaryingEulerEnergy y start m u eta} := by
    intro eta heta
    change U < harperPrefixScheduledVaryingEulerEnergy
      y start m u eta at heta
    change U ≤ harperScheduledVaryingEulerEnergy y start m u eta
    exact heta.le
  have hmarkov :=
    harperFairCubeLaw_real_scheduledVaryingEulerEnergy_ge_le
      y start m u hU
  exact (measureReal_mono hsubset).trans (by
    simpa only [harperPrefixEulerNormalizer] using hmarkov)

theorem harperFairCubeLaw_real_prefixEnergy_lt_le
    (y start m : ℕ) (u : Fin m → ℝ) {L : ℝ} (hL : 0 < L) :
    (harperFairCubeLaw y).real
        {eta | harperPrefixScheduledVaryingEulerEnergy y start m u eta < L} ≤
      harperPrefixEulerReciprocalFirstMoment y start m u * L := by
  have hsubset :
      {eta | harperPrefixScheduledVaryingEulerEnergy y start m u eta < L} ⊆
        {eta | L⁻¹ ≤ harperPrefixScheduledVaryingEulerReciprocal
          y start m u eta} := by
    intro eta heta
    exact (inv_le_inv₀ hL
      (harperPrefixScheduledVaryingEulerEnergy_pos y start m u eta)).2
        heta.le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := harperFairCubeLaw y)
    (ae_of_all _ fun eta ↦
      (harperPrefixScheduledVaryingEulerReciprocal_pos
        y start m u eta).le)
    (integrable_harperPrefixScheduledVaryingEulerReciprocal y start m u)
    L⁻¹
  have hLinv : 0 < L⁻¹ := inv_pos.mpr hL
  have hmul :
      L⁻¹ * (harperFairCubeLaw y).real
          {eta | harperPrefixScheduledVaryingEulerEnergy
            y start m u eta < L} ≤
        harperPrefixEulerReciprocalFirstMoment y start m u := by
    calc
      L⁻¹ * (harperFairCubeLaw y).real
          {eta | harperPrefixScheduledVaryingEulerEnergy
            y start m u eta < L} ≤
          L⁻¹ * (harperFairCubeLaw y).real
            {eta | L⁻¹ ≤ harperPrefixScheduledVaryingEulerReciprocal
              y start m u eta} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsubset) hLinv.le
      _ ≤ harperPrefixEulerReciprocalFirstMoment y start m u := hmarkov
  calc
    (harperFairCubeLaw y).real
        {eta | harperPrefixScheduledVaryingEulerEnergy y start m u eta < L} ≤
      harperPrefixEulerReciprocalFirstMoment y start m u / L⁻¹ :=
        (le_div_iff₀ hLinv).2 (by simpa [mul_comm] using hmul)
    _ = harperPrefixEulerReciprocalFirstMoment y start m u * L := by
      rw [div_inv_eq_mul]





theorem harperFairCubeLaw_real_compl_prefixEnergyWindowGoodSet_le_exactBudget
    (y start n M : ℕ)
    (lower upper : (m : ℕ) → (Fin m → ℝ) → ℝ)
    (hlower : ∀ m, m ∈ Finset.Icc 1 n →
      ∀ u, u ∈ harperScheduledVerticalPrefixFamily start n m M →
        0 < lower m u)
    (hupper : ∀ m, m ∈ Finset.Icc 1 n →
      ∀ u, u ∈ harperScheduledVerticalPrefixFamily start n m M →
        0 < upper m u) :
    (harperFairCubeLaw y).real
        (harperPrefixEnergyWindowGoodSet y start n M lower upper)ᶜ ≤
      harperPrefixEnergyWindowExactBudget
        y start n M lower upper := by
  let bad : (m : ℕ) → (Fin m → ℝ) → Set (HarperPrimeCube y) :=
    fun m u ↦
      {eta | harperPrefixScheduledVaryingEulerEnergy
          y start m u eta < lower m u} ∪
        {eta | upper m u < harperPrefixScheduledVaryingEulerEnergy
          y start m u eta}
  rw [harperPrefixEnergyWindowGoodSet, compl_compl]
  change (harperFairCubeLaw y).real
      (⋃ m ∈ Finset.Icc 1 n,
        ⋃ u ∈ harperScheduledVerticalPrefixFamily start n m M,
          bad m u) ≤ _
  calc
    (harperFairCubeLaw y).real
        (⋃ m ∈ Finset.Icc 1 n,
          ⋃ u ∈ harperScheduledVerticalPrefixFamily start n m M,
            bad m u) ≤
        ∑ m ∈ Finset.Icc 1 n,
          (harperFairCubeLaw y).real
            (⋃ u ∈ harperScheduledVerticalPrefixFamily start n m M,
              bad m u) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 n,
        ∑ u ∈ harperScheduledVerticalPrefixFamily start n m M,
          (harperFairCubeLaw y).real (bad m u) := by
      apply Finset.sum_le_sum
      intro m hm
      exact measureReal_biUnion_finset_le _ _
    _ ≤ ∑ m ∈ Finset.Icc 1 n,
        ∑ u ∈ harperScheduledVerticalPrefixFamily start n m M,
          (harperPrefixEulerNormalizer y start m / upper m u +
            harperPrefixEulerReciprocalFirstMoment y start m u *
              lower m u) := by
      apply Finset.sum_le_sum
      intro m hm
      apply Finset.sum_le_sum
      intro u hu
      calc
        (harperFairCubeLaw y).real (bad m u) ≤
            (harperFairCubeLaw y).real
                {eta | harperPrefixScheduledVaryingEulerEnergy
                  y start m u eta < lower m u} +
              (harperFairCubeLaw y).real
                {eta | upper m u < harperPrefixScheduledVaryingEulerEnergy
                  y start m u eta} :=
          measureReal_union_le _ _
        _ ≤ harperPrefixEulerReciprocalFirstMoment y start m u * lower m u +
              harperPrefixEulerNormalizer y start m / upper m u :=
          (add_le_add)
            (harperFairCubeLaw_real_prefixEnergy_lt_le
              y start m u (hlower m hm u hu))
            (harperFairCubeLaw_real_prefixEnergy_gt_le
              y start m u (hupper m hm u hu))
        _ = harperPrefixEulerNormalizer y start m / upper m u +
              harperPrefixEulerReciprocalFirstMoment y start m u *
                lower m u := by ring
    _ = harperPrefixEnergyWindowExactBudget
        y start n M lower upper := rfl



theorem harperFairCubeLaw_real_compl_prefixEnergyWindowGoodSet_le_firstMomentBudget
    (y start n M : ℕ)
    (lower upper : (m : ℕ) → (Fin m → ℝ) → ℝ)
    (upperFirstMoment : ℕ → ℝ)
    (inverseFirstMoment : (m : ℕ) → (Fin m → ℝ) → ℝ)
    (hlower : ∀ m, m ∈ Finset.Icc 1 n →
      ∀ u, u ∈ harperScheduledVerticalPrefixFamily start n m M →
        0 < lower m u)
    (hupper : ∀ m, m ∈ Finset.Icc 1 n →
      ∀ u, u ∈ harperScheduledVerticalPrefixFamily start n m M →
        0 < upper m u)
    (hupperMoment : ∀ m, m ∈ Finset.Icc 1 n →
      harperPrefixEulerNormalizer y start m ≤ upperFirstMoment m)
    (hinverseMoment : ∀ m, m ∈ Finset.Icc 1 n →
      ∀ u, u ∈ harperScheduledVerticalPrefixFamily start n m M →
        harperPrefixEulerReciprocalFirstMoment y start m u ≤
          inverseFirstMoment m u) :
    (harperFairCubeLaw y).real
        (harperPrefixEnergyWindowGoodSet y start n M lower upper)ᶜ ≤
      harperPrefixEnergyWindowFirstMomentBudget start n M lower upper
        upperFirstMoment inverseFirstMoment := by
  refine (harperFairCubeLaw_real_compl_prefixEnergyWindowGoodSet_le_exactBudget
    y start n M lower upper hlower hupper).trans ?_
  unfold harperPrefixEnergyWindowExactBudget
    harperPrefixEnergyWindowFirstMomentBudget
  apply Finset.sum_le_sum
  intro m hm
  apply Finset.sum_le_sum
  intro u hu
  exact add_le_add
    (div_le_div_of_nonneg_right (hupperMoment m hm)
      (hupper m hm u hu).le)
    (mul_le_mul_of_nonneg_right (hinverseMoment m hm u hu)
      (hlower m hm u hu).le)

end Erdos.Problem520

end

-- Adapted from Erdos/Problem520/HarperScheduledOffDiagonalCDF.lean.
section

open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal

namespace Erdos
namespace Problem520












theorem inv_sqrt_le_two_of_one_quarter_lt {v : ℝ}
    (hv : (1 / 4 : ℝ) < v) :
    (Real.sqrt v)⁻¹ ≤ 2 := by
  have hquarter : (1 / 2 : ℝ) ^ 2 ≤ v := by nlinarith
  have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt v :=
    (Real.le_sqrt' (by norm_num)).2 hquarter
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hsqrt
  norm_num at hinv ⊢
  exact hinv



theorem gaussianPDFReal_zero_ge_of_variance_quarter_half
    {v : ℝ≥0} (hvLower : (1 / 4 : ℝ) ≤ (v : ℝ))
    (hvUpper : (v : ℝ) ≤ 1 / 2)
    {a delta x : ℝ} (hdelta1 : delta ≤ 1)
    (hx : x ∈ Ioc a (a + delta)) :
    (1 / 2 : ℝ) * Real.exp (-2 * (|a| + 1) ^ 2) ≤
      gaussianPDFReal 0 v x := by
  have hv : v ≠ 0 := by
    intro hzero
    simp only [hzero, NNReal.coe_zero] at hvLower
    norm_num at hvLower
  have hvpos : 0 < (v : ℝ) := by linarith
  have hdenpos : 0 < Real.sqrt (2 * Real.pi * (v : ℝ)) := by
    apply Real.sqrt_pos.2
    positivity
  have hinside : 2 * Real.pi * (v : ℝ) ≤ 4 := by
    calc
      2 * Real.pi * (v : ℝ) ≤ 2 * Real.pi * (1 / 2 : ℝ) := by gcongr
      _ ≤ 4 := by nlinarith [Real.pi_lt_four]
  have hdensqrt : Real.sqrt (2 * Real.pi * (v : ℝ)) ≤ 2 := by
    apply (Real.sqrt_le_left (by norm_num)).2
    nlinarith [hinside]
  have hcoef : (1 / 2 : ℝ) ≤
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
    simpa only [one_div] using
      one_div_le_one_div_of_le hdenpos hdensqrt
  have hxsub0 : 0 ≤ x - a := by linarith [hx.1]
  have hxsub : x - a ≤ delta := by linarith [hx.2]
  have hxabs : |x| ≤ |a| + 1 := by
    calc
      |x| = |a + (x - a)| := by ring_nf
      _ ≤ |a| + |x - a| := abs_add_le _ _
      _ = |a| + (x - a) := by rw [abs_of_nonneg hxsub0]
      _ ≤ |a| + delta := by linarith
      _ ≤ |a| + 1 := by linarith
  have hxsq : x ^ 2 ≤ (|a| + 1) ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) hxabs 2
  have hbase : 0 ≤ (|a| + 1) ^ 2 := sq_nonneg _
  have hdenLower : (1 / 2 : ℝ) ≤ 2 * (v : ℝ) := by linarith
  have hquot : x ^ 2 / (2 * (v : ℝ)) ≤ 2 * (|a| + 1) ^ 2 := by
    calc
      x ^ 2 / (2 * (v : ℝ)) ≤
          (|a| + 1) ^ 2 / (2 * (v : ℝ)) := by gcongr
      _ ≤ (|a| + 1) ^ 2 / (1 / 2 : ℝ) := by
        exact div_le_div_of_nonneg_left hbase (by norm_num) hdenLower
      _ = 2 * (|a| + 1) ^ 2 := by ring
  have hexp : Real.exp (-2 * (|a| + 1) ^ 2) ≤
      Real.exp (-x ^ 2 / (2 * (v : ℝ))) := by
    apply Real.exp_le_exp.mpr
    calc
      -2 * (|a| + 1) ^ 2 = -(2 * (|a| + 1) ^ 2) := by ring
      _ ≤ -(x ^ 2 / (2 * (v : ℝ))) := neg_le_neg hquot
      _ = -x ^ 2 / (2 * (v : ℝ)) := by ring
  unfold gaussianPDFReal
  simp only [sub_zero]
  exact mul_le_mul hcoef hexp (by positivity) (by positivity)



theorem gaussianReal_real_Ioc_ge_of_variance_quarter_half
    {v : ℝ≥0} (hvLower : (1 / 4 : ℝ) ≤ (v : ℝ))
    (hvUpper : (v : ℝ) ≤ 1 / 2)
    {a delta : ℝ} (hdelta0 : 0 < delta) (hdelta1 : delta ≤ 1) :
    (delta / 2) * Real.exp (-2 * (|a| + 1) ^ 2) ≤
      (gaussianReal 0 v).real (Ioc a (a + delta)) := by
  have hv : v ≠ 0 := by
    intro hzero
    simp only [hzero, NNReal.coe_zero] at hvLower
    norm_num at hvLower
  rw [Measure.real, gaussianReal_apply_eq_integral 0 hv]
  rw [ENNReal.toReal_ofReal]
  · calc
      (delta / 2) * Real.exp (-2 * (|a| + 1) ^ 2) =
          ∫ _x in Ioc a (a + delta),
            (1 / 2 : ℝ) * Real.exp (-2 * (|a| + 1) ^ 2) := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ a + delta - a)]
        simp only [smul_eq_mul]
        ring
      _ ≤ ∫ x in Ioc a (a + delta), gaussianPDFReal 0 v x := by
        apply setIntegral_mono_on
        · exact MeasureTheory.integrableOn_const
            (μ := volume) (s := Ioc a (a + delta))
            (C := (1 / 2 : ℝ) * Real.exp (-2 * (|a| + 1) ^ 2))
            (hs := by rw [Real.volume_Ioc]; simp)
        · exact (integrable_gaussianPDFReal 0 v).integrableOn
        · exact measurableSet_Ioc
        · intro x hx
          exact gaussianPDFReal_zero_ge_of_variance_quarter_half
            hvLower hvUpper hdelta1 hx
  · exact integral_nonneg fun x ↦ gaussianPDFReal_nonneg 0 v x





end Problem520
end Erdos

end

-- Adapted from Erdos/Problem520/HarperGaussianEnvelopeMixture.lean.
section

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace Erdos
namespace Problem520


















noncomputable def harperGaussianEnvelopeVariance
    {n : ℕ} (variance : Fin n → ℝ≥0) (s : Finset (Fin n))
    (i : Fin n) : ℝ≥0 :=
  if i ∈ s then 1 else variance i


noncomputable def harperGaussianEnvelopeWeight
    {n : ℕ} (w : Fin n → ℝ≥0) (s : Finset (Fin n)) : ℝ≥0 :=
  (∏ i ∈ s, w i) * ∏ i ∈ sᶜ, (1 + w i)


noncomputable def harperGaussianEnvelopeComponent
    {n : ℕ} (variance : Fin n → ℝ≥0) (s : Finset (Fin n)) :
    Measure (Fin n → ℝ) :=
  Measure.pi (fun i ↦ gaussianReal 0
    (harperGaussianEnvelopeVariance variance s i))

noncomputable instance instIsProbabilityMeasureHarperGaussianEnvelopeComponent
    {n : ℕ} (variance : Fin n → ℝ≥0) (s : Finset (Fin n)) :
    IsProbabilityMeasure (harperGaussianEnvelopeComponent variance s) := by
  unfold harperGaussianEnvelopeComponent
  infer_instance


noncomputable def harperGaussianEnvelopeMixture
    {n : ℕ} (variance w : Fin n → ℝ≥0) : Measure (Fin n → ℝ) :=
  ∑ s : Finset (Fin n),
    harperGaussianEnvelopeWeight w s •
      harperGaussianEnvelopeComponent variance s

noncomputable instance instIsFiniteMeasureHarperGaussianEnvelopeMixture
    {n : ℕ} (variance w : Fin n → ℝ≥0) :
    IsFiniteMeasure (harperGaussianEnvelopeMixture variance w) := by
  unfold harperGaussianEnvelopeMixture
  infer_instance

theorem sum_harperGaussianEnvelopeWeight_eq_prod
    {n : ℕ} (w : Fin n → ℝ≥0) :
    (∑ s : Finset (Fin n), harperGaussianEnvelopeWeight w s) =
      ∏ i : Fin n, (1 + 2 * w i) := by
  unfold harperGaussianEnvelopeWeight
  rw [← Fintype.prod_add w (fun i ↦ 1 + w i)]
  apply Finset.prod_congr rfl
  intro i _hi
  ring



theorem coe_sum_harperGaussianEnvelopeWeight_le_exp
    {n : ℕ} (w : Fin n → ℝ≥0) :
    (((∑ s : Finset (Fin n),
        harperGaussianEnvelopeWeight w s) : ℝ≥0) : ℝ) ≤
      Real.exp (2 * ∑ i : Fin n, (w i : ℝ)) := by
  rw [sum_harperGaussianEnvelopeWeight_eq_prod, NNReal.coe_prod]
  calc
    (∏ i : Fin n, (((1 + 2 * w i) : ℝ≥0) : ℝ)) ≤
        ∏ i : Fin n, Real.exp (2 * (w i : ℝ)) := by
      apply Finset.prod_le_prod₀
      · intro i _hi
        positivity
      · intro i _hi
        simpa only [NNReal.coe_add, NNReal.coe_one, NNReal.coe_mul,
          NNReal.coe_ofNat, add_comm] using
            Real.add_one_le_exp (2 * (w i : ℝ))
    _ = Real.exp (2 * ∑ i : Fin n, (w i : ℝ)) := by
      rw [Finset.mul_sum, Real.exp_sum]



theorem coe_sum_harperScheduledGaussianEnvelopeWeight_le_exp_four
    (start n : ℕ) :
    (((∑ s : Finset (Fin n), harperGaussianEnvelopeWeight
        (fun i ↦ ⟨harperScheduledRelativeIntervalWidth
          (start + (i : ℕ)),
          (harperScheduledRelativeIntervalWidth_pos _).le⟩) s) : ℝ≥0) : ℝ) ≤
      Real.exp 4 := by
  calc
    _ ≤ Real.exp (2 * ∑ i : Fin n,
        harperScheduledRelativeIntervalWidth (start + (i : ℕ))) :=
      coe_sum_harperGaussianEnvelopeWeight_le_exp
        (fun i : Fin n => ⟨harperScheduledRelativeIntervalWidth (start + (i : ℕ)),
          (harperScheduledRelativeIntervalWidth_pos _).le⟩)
    _ ≤ Real.exp 4 := by
      apply Real.exp_le_exp.mpr
      have h := sum_fin_harperScheduledRelativeIntervalWidth_le_two start n
      linarith



theorem measureReal_harperGaussianEnvelopeMixture_apply
    {n : ℕ} (variance w : Fin n → ℝ≥0) (A : Set (Fin n → ℝ)) :
    (harperGaussianEnvelopeMixture variance w).real A =
      ∑ s : Finset (Fin n), (harperGaussianEnvelopeWeight w s : ℝ) *
        (harperGaussianEnvelopeComponent variance s).real A := by
  classical
  unfold harperGaussianEnvelopeMixture
  induction (Finset.univ : Finset (Finset (Fin n))) using Finset.induction_on with
  | empty => simp
  | @insert s ss hs ih =>
      rw [Finset.sum_insert hs,
        measureReal_add_apply (by finiteness) (by finiteness),
        measureReal_nnreal_smul_apply, ih, Finset.sum_insert hs]



theorem measureReal_harperGaussianEnvelopeMixture_le_totalWeight_mul
    {n : ℕ} (variance w : Fin n → ℝ≥0) (A : Set (Fin n → ℝ))
    (B : ℝ) (_hB : 0 ≤ B)
    (hcomponent : ∀ s : Finset (Fin n),
      (harperGaussianEnvelopeComponent variance s).real A ≤ B) :
    (harperGaussianEnvelopeMixture variance w).real A ≤
      (((∑ s : Finset (Fin n),
        harperGaussianEnvelopeWeight w s) : ℝ≥0) : ℝ) * B := by
  rw [measureReal_harperGaussianEnvelopeMixture_apply]
  calc
    (∑ s : Finset (Fin n), (harperGaussianEnvelopeWeight w s : ℝ) *
        (harperGaussianEnvelopeComponent variance s).real A) ≤
        ∑ s : Finset (Fin n),
          (harperGaussianEnvelopeWeight w s : ℝ) * B := by
      apply Finset.sum_le_sum
      intro s _hs
      exact mul_le_mul_of_nonneg_left (hcomponent s) (by positivity)
    _ = (∑ s : Finset (Fin n),
          (harperGaussianEnvelopeWeight w s : ℝ)) * B := by
      rw [Finset.sum_mul]
    _ = (((∑ s : Finset (Fin n),
          harperGaussianEnvelopeWeight w s) : ℝ≥0) : ℝ) * B := by
      rw [NNReal.coe_sum]



theorem measureReal_harperScheduledGaussianEnvelopeMixture_le_exp_four_mul
    {n : ℕ} (start : ℕ) (variance : Fin n → ℝ≥0)
    (A : Set (Fin n → ℝ)) (B : ℝ) (hB : 0 ≤ B)
    (hcomponent : ∀ s : Finset (Fin n),
      (harperGaussianEnvelopeComponent variance s).real A ≤ B) :
    (harperGaussianEnvelopeMixture variance
      (fun i ↦ ⟨harperScheduledRelativeIntervalWidth
        (start + (i : ℕ)),
        (harperScheduledRelativeIntervalWidth_pos _).le⟩)).real A ≤
      Real.exp 4 * B := by
  have hmix :=
    measureReal_harperGaussianEnvelopeMixture_le_totalWeight_mul
      variance
      (fun i ↦ ⟨harperScheduledRelativeIntervalWidth
        (start + (i : ℕ)),
        (harperScheduledRelativeIntervalWidth_pos _).le⟩)
      A B hB hcomponent
  exact hmix.trans (mul_le_mul_of_nonneg_right
    (coe_sum_harperScheduledGaussianEnvelopeWeight_le_exp_four start n) hB)

theorem harperGaussianEnvelopeVariance_mem
    {n : ℕ} (variance : Fin n → ℝ≥0) (s : Finset (Fin n))
    (hlower : ∀ i, (1 / 4 : ℝ≥0) ≤ variance i)
    (hupper : ∀ i, variance i ≤ 1) (i : Fin n) :
    (1 / 4 : ℝ≥0) ≤ harperGaussianEnvelopeVariance variance s i ∧
      harperGaussianEnvelopeVariance variance s i ≤ 1 := by
  by_cases hi : i ∈ s
  · simp [harperGaussianEnvelopeVariance, hi]
  · rw [harperGaussianEnvelopeVariance, if_neg hi]
    exact ⟨hlower i, hupper i⟩



theorem measureReal_harperGaussianEnvelopeComponent_coordinateCell
    {n : ℕ} (variance : Fin n → ℝ≥0) (s : Finset (Fin n))
    (a delta : Fin n → ℝ) :
    (harperGaussianEnvelopeComponent variance s).real
        (harperCoordinateIocCell a delta) =
      ∏ i : Fin n, (gaussianReal 0
        (harperGaussianEnvelopeVariance variance s i)).real
          (Ioc (a i) (a i + delta i)) := by
  exact measureReal_pi_harperCoordinateIocCell _ a delta



theorem prod_gaussianEnvelope_coordinateMass_eq_mixture
    {n : ℕ} (variance w : Fin n → ℝ≥0)
    (a delta : Fin n → ℝ) :
    (∏ i : Fin n,
        ((1 + (w i : ℝ)) *
            (gaussianReal 0 (variance i)).real
              (Ioc (a i) (a i + delta i)) +
          (w i : ℝ) *
            (gaussianReal 0 1).real
              (Ioc (a i) (a i + delta i)))) =
      (harperGaussianEnvelopeMixture variance w).real
        (harperCoordinateIocCell a delta) := by
  classical
  rw [measureReal_harperGaussianEnvelopeMixture_apply]
  calc
    (∏ i : Fin n,
        ((1 + (w i : ℝ)) *
            (gaussianReal 0 (variance i)).real
              (Ioc (a i) (a i + delta i)) +
          (w i : ℝ) *
            (gaussianReal 0 1).real
              (Ioc (a i) (a i + delta i)))) =
        ∏ i : Fin n,
          ((w i : ℝ) *
              (gaussianReal 0 1).real
                (Ioc (a i) (a i + delta i)) +
            (1 + (w i : ℝ)) *
              (gaussianReal 0 (variance i)).real
                (Ioc (a i) (a i + delta i))) := by
      apply Finset.prod_congr rfl
      intro i _hi
      ring
    _ = ∑ s : Finset (Fin n),
        (∏ i ∈ s, (w i : ℝ) *
            (gaussianReal 0 1).real (Ioc (a i) (a i + delta i))) *
          ∏ i ∈ sᶜ, (1 + (w i : ℝ)) *
            (gaussianReal 0 (variance i)).real
              (Ioc (a i) (a i + delta i)) := by
      rw [Fintype.prod_add]
    _ = ∑ s : Finset (Fin n),
        (harperGaussianEnvelopeWeight w s : ℝ) *
          (harperGaussianEnvelopeComponent variance s).real
            (harperCoordinateIocCell a delta) := by
      apply Finset.sum_congr rfl
      intro s _hs
      rw [measureReal_harperGaussianEnvelopeComponent_coordinateCell]
      unfold harperGaussianEnvelopeWeight harperGaussianEnvelopeVariance
      simp only [NNReal.coe_mul, NNReal.coe_prod, NNReal.coe_add,
        NNReal.coe_one]
      have hselected :
          (∏ i : Fin n, (gaussianReal 0
              (if i ∈ s then 1 else variance i)).real
                (Ioc (a i) (a i + delta i))) =
            (∏ i ∈ s, (gaussianReal 0 1).real
                (Ioc (a i) (a i + delta i))) *
              ∏ i ∈ sᶜ, (gaussianReal 0 (variance i)).real
                (Ioc (a i) (a i + delta i)) := by
        rw [← Finset.prod_mul_prod_compl s
          (fun i ↦ (gaussianReal 0
            (if i ∈ s then 1 else variance i)).real
              (Ioc (a i) (a i + delta i)))]
        congr 1
        · apply Finset.prod_congr rfl
          intro i hi
          simp [hi]
        · apply Finset.prod_congr rfl
          intro i hi
          simp [Finset.mem_compl.mp hi]
      rw [hselected, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      ring



theorem measureReal_pi_coordinateCell_le_harperGaussianEnvelopeMixture
    {n : ℕ} (rho : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (rho i)]
    (variance w : Fin n → ℝ≥0) (a delta : Fin n → ℝ)
    (hcoord : ∀ i,
      (rho i).real (Ioc (a i) (a i + delta i)) ≤
        (1 + (w i : ℝ)) *
            (gaussianReal 0 (variance i)).real
              (Ioc (a i) (a i + delta i)) +
          (w i : ℝ) *
            (gaussianReal 0 1).real
              (Ioc (a i) (a i + delta i))) :
    (Measure.pi rho).real (harperCoordinateIocCell a delta) ≤
      (harperGaussianEnvelopeMixture variance w).real
        (harperCoordinateIocCell a delta) := by
  rw [measureReal_pi_harperCoordinateIocCell,
    ← prod_gaussianEnvelope_coordinateMass_eq_mixture variance w a delta]
  exact Finset.prod_le_prod₀
    (fun i _hi ↦ measureReal_nonneg) (fun i _hi ↦ hcoord i)




theorem measureReal_pi_barrier_le_expandedBarrier_gaussianEnvelope
    {n : ℕ} (rho : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (rho i)]
    (variance w : Fin n → ℝ≥0)
    {delta lower upper : Fin n → ℝ}
    (hdelta : ∀ i, 0 < delta i)
    (hcoord : ∀ z : Fin n → ℤ, ∀ i,
      (rho i).real
          (Ioc ((z i : ℝ) * delta i)
            ((z i : ℝ) * delta i + delta i)) ≤
        (1 + (w i : ℝ)) *
            (gaussianReal 0 (variance i)).real
              (Ioc ((z i : ℝ) * delta i)
                ((z i : ℝ) * delta i + delta i)) +
          (w i : ℝ) *
            (gaussianReal 0 1).real
              (Ioc ((z i : ℝ) * delta i)
                ((z i : ℝ) * delta i + delta i))) :
    (Measure.pi rho).real (harperPartialSumBarrierSet lower upper) ≤
      (harperGaussianEnvelopeMixture variance w).real
        (harperExpandedPartialSumBarrierSet lower upper delta) := by
  have hcell (z : Fin n → ℤ) :
      (Measure.pi rho).real (harperLatticeIocCell delta z) ≤
        (harperGaussianEnvelopeMixture variance w).real
          (harperLatticeIocCell delta z) := by
    simpa only [harperLatticeIocCell] using
      measureReal_pi_coordinateCell_le_harperGaussianEnvelopeMixture
        rho variance w (fun i ↦ (z i : ℝ) * delta i) delta (hcoord z)
  simpa only [one_mul] using
    measureReal_barrier_le_expandedBarrier_of_latticeCell
      (Measure.pi rho) (harperGaussianEnvelopeMixture variance w) 1
      (by norm_num) (delta := delta) (lower := lower) (upper := upper)
      hdelta (fun z ↦ by simpa only [one_mul] using hcell z)

end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceTopCutoff.lean.
section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

namespace Erdos.Problem1144
open Erdos.Problem520
noncomputable section

private theorem exists_log_blockEndpoint_gt (T : ℝ) :
    ∃ j : ℕ, T < Real.log (harperBlockEndpoint j : ℝ) := by
  have h := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp strictMono_harperBlockEndpoint.tendsto_atTop)
  exact (h.eventually (eventually_gt_atTop T)).exists



def candidateEulerTopIndex (T : ℝ) : ℕ :=
  Nat.find (exists_log_blockEndpoint_gt T) - 1


def candidateEulerTopCutoff (T : ℝ) : ℕ :=
  harperBlockEndpoint (candidateEulerTopIndex T)



theorem candidateEulerTopCutoff_log_bounds {T : ℝ}
    (hT : Real.log (harperBlockEndpoint 0 : ℝ) ≤ T) :
    T / 2 < Real.log (candidateEulerTopCutoff T : ℝ) ∧
      Real.log (candidateEulerTopCutoff T : ℝ) ≤ T := by
  let n := Nat.find (exists_log_blockEndpoint_gt T)
  have hn : 0 < n := by
    by_contra h
    have he : n = 0 := by omega
    have hf := Nat.find_spec (exists_log_blockEndpoint_gt T)
    change T < Real.log (harperBlockEndpoint n : ℝ) at hf
    rw [he] at hf
    linarith
  have hmin : Real.log (harperBlockEndpoint (n - 1) : ℝ) ≤ T :=
    le_of_not_gt (Nat.find_min (exists_log_blockEndpoint_gt T) (by omega : n - 1 < n))
  have hmax := Nat.find_spec (exists_log_blockEndpoint_gt T)
  change T < Real.log (harperBlockEndpoint n : ℝ) at hmax
  have he : n = (n - 1) + 1 := by omega
  rw [he, log_harperBlockEndpoint_eq, pow_succ] at hmax
  change T / 2 < Real.log (harperBlockEndpoint (n - 1) : ℝ) ∧
    Real.log (harperBlockEndpoint (n - 1) : ℝ) ≤ T
  refine ⟨?_, hmin⟩
  rw [log_harperBlockEndpoint_eq]
  nlinarith


theorem candidateEulerTopCutoff_exp_bounds {T : ℝ}
    (hT : Real.log (harperBlockEndpoint 0 : ℝ) ≤ T) :
    ⌊Real.exp (T / 2)⌋₊ ≤ candidateEulerTopCutoff T ∧
      candidateEulerTopCutoff T ≤ ⌊Real.exp T⌋₊ := by
  have hy : (0 : ℝ) < candidateEulerTopCutoff T := by
    exact_mod_cast harperBlockEndpoint_pos (candidateEulerTopIndex T)
  obtain ⟨hlo, hhi⟩ := candidateEulerTopCutoff_log_bounds hT
  constructor
  · apply Nat.floor_le_of_le
    exact (Real.exp_le_exp.mpr hlo.le).trans_eq (Real.exp_log hy)
  · apply (Nat.le_floor_iff (Real.exp_pos T).le).mpr
    exact (Real.exp_log hy).symm.trans_le (Real.exp_le_exp.mpr hhi)



theorem candidateEulerTopCutoff_covers_prefix {T u : ℝ}
    (hT : Real.log (harperBlockEndpoint 0 : ℝ) ≤ T) (hu : u ≤ 3 / 2 * T) :
    ⌊Real.exp (u - T)⌋₊ ≤ candidateEulerTopCutoff T :=
  (Nat.floor_le_floor (Real.exp_le_exp.mpr (by linarith : u - T ≤ T / 2))).trans
    (candidateEulerTopCutoff_exp_bounds hT).1

end
end Erdos.Problem1144

end

-- Adapted from Erdos/Problem520/HarperCentralBandMoments.lean.
section

open Set Function Filter Finset MeasureTheory Topology
open scoped BigOperators

noncomputable section

namespace Erdos
namespace Problem520













theorem exists_harperScheduledCentralBandOscillation_le_milli :
    ∃ J : ℕ, ∀ d j y : ℕ, J + d ≤ j →
      harperBlockEndpoint (j + 1) ≤ y →
        ∀ t : ℝ,
          (1 / 2 : ℝ) ^ (d + 1) < |t| →
          |t| ≤ (1 / 2 : ℝ) ^ d →
            |harperScheduledOscillationMass y j (2 * t)| ≤
              (1 / 1000 : ℝ) := by
  obtain ⟨c, hc, C, hC, Josc, hosc⟩ :=
    exists_harperScheduledDyadicOscillationBounds
  have hthetaTendsto : Tendsto
      (harperScheduledThetaEnvelope c C) atTop (𝓝 0) :=
    (summable_harperScheduledThetaEnvelope hc hC.le).tendsto_atTop_zero
  have hthetaEventually : ∀ᶠ j : ℕ in atTop,
      harperScheduledThetaEnvelope c C j < (1 / 14000 : ℝ) :=
    (tendsto_order.mp hthetaTendsto).2 (1 / 14000 : ℝ) (by norm_num)
  obtain ⟨Jtheta, htheta⟩ := Filter.eventually_atTop.1 hthetaEventually
  let J := max Josc (max 14 Jtheta)
  refine ⟨J, ?_⟩
  intro d j y hj hy t htLower htUpper
  have hjOsc : Josc + d ≤ j := by
    have : Josc ≤ J := le_max_left _ _
    omega
  have hjTheta : Jtheta ≤ j := by
    have : Jtheta ≤ J :=
      (le_max_right 14 Jtheta).trans (le_max_right Josc (max 14 Jtheta))
    omega
  have hjd : d ≤ j := by omega
  have hgap : 14 ≤ j - d := by
    have hfourteen : 14 ≤ J :=
      (le_max_left 14 Jtheta).trans (le_max_right Josc (max 14 Jtheta))
    omega
  have htUpperOne : |t| ≤ 1 :=
    htUpper.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hraw := hosc d j y hjOsc hy t t htLower htUpperOne (by simp)
  have hboundary := harperScheduledDyadicBoundary_le_geometric hjd
  have hpow :
      (1 / 2 : ℝ) ^ (j - d) ≤ (1 / 2 : ℝ) ^ 14 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hgap
  have hboundarySmall :
      4 * (2 : ℝ) ^ d * invLog (harperBlockEndpoint j) ≤
        4 * (1 / 2 : ℝ) ^ 14 :=
    hboundary.trans (mul_le_mul_of_nonneg_left hpow (by norm_num))
  have hthetaSmall :
      harperScheduledThetaEnvelope c C j < (1 / 14000 : ℝ) :=
    htheta j hjTheta
  have hnumerical :
      4 * (1 / 2 : ℝ) ^ 14 + 7 * (1 / 14000 : ℝ) <
        (1 / 1000 : ℝ) := by norm_num
  apply le_of_lt
  calc
    |harperScheduledOscillationMass y j (2 * t)| ≤
        harperScheduledDyadicOscillationEnvelope d c C j := hraw
    _ = 4 * (2 : ℝ) ^ d * invLog (harperBlockEndpoint j) +
          7 * harperScheduledThetaEnvelope c C j := rfl
    _ < 4 * (1 / 2 : ℝ) ^ 14 + 7 * (1 / 14000 : ℝ) := by
      nlinarith
    _ < (1 / 1000 : ℝ) := hnumerical



theorem exists_harperScheduledCentralBandDiagonalVariance_third_threeEighths :
    ∃ J : ℕ, ∀ d j y : ℕ, J + d ≤ j →
      harperBlockEndpoint (j + 1) ≤ y →
        ∀ t : ℝ,
          (1 / 2 : ℝ) ^ (d + 1) < |t| →
          |t| ≤ (1 / 2 : ℝ) ^ d →
            (1 / 3 : ℝ) <
                harperLinearBlockVariance y
                  (harperScheduledPrimeBlock y j) t t ∧
              harperLinearBlockVariance y
                (harperScheduledPrimeBlock y j) t t < 3 / 8 := by
  obtain ⟨Jmass, hmass⟩ :=
    exists_eventually_harperScheduledPrimeBlock_inv_close_log_two
      (by norm_num : (0 : ℝ) < 1 / 1000)
  obtain ⟨Josc, hosc⟩ :=
    exists_harperScheduledCentralBandOscillation_le_milli
  obtain ⟨Jloss, hloss⟩ :=
    exists_eventually_harperScheduledVarianceBiasLoss_lt
      (by norm_num : (0 : ℝ) < 1 / 1000)
  refine ⟨max Jmass (max Josc Jloss), ?_⟩
  intro d j y hj hy t htLower htUpper
  have hjmass : Jmass ≤ j := by omega
  have hjosc : Josc + d ≤ j := by omega
  have hjloss : Jloss ≤ j := by omega
  let reciprocalMass : ℝ :=
    ∑ p ∈ harperScheduledPrimeBlock y j, (p.1 : ℝ)⁻¹
  let oscillatoryMass : ℝ :=
    ∑ p ∈ harperScheduledPrimeBlock y j,
      Real.cos ((2 * t) * Real.log (p.1 : ℝ)) / p.1
  let biasLoss : ℝ := harperScheduledVarianceBiasLoss y j t
  have hmassj : |reciprocalMass - Real.log 2| < (1 / 1000 : ℝ) :=
    hmass j hjmass y hy
  have hoscj : |oscillatoryMass| ≤ (1 / 1000 : ℝ) := by
    simpa only [oscillatoryMass, harperScheduledOscillationMass] using
      hosc d j y hjosc hy t htLower htUpper
  have hlossj : biasLoss < (1 / 1000 : ℝ) :=
    hloss j hjloss y hy t
  have hlossNonneg : 0 ≤ biasLoss :=
    harperScheduledVarianceBiasLoss_nonneg y j t
  have hvarianceIdentity :
      harperLinearBlockVariance y
          (harperScheduledPrimeBlock y j) t t =
        (1 / 2 : ℝ) * (reciprocalMass + oscillatoryMass) - biasLoss := by
    rw [harperScheduledDiagonalVariance_eq_cosineMass_sub_biasLoss,
      sum_harperScheduledPrimeBlock_cos_sq_div]
  rw [hvarianceIdentity]
  have hmassLower := neg_lt_of_abs_lt hmassj
  have hmassUpper := lt_of_abs_lt hmassj
  have hoscLower := neg_le_of_abs_le hoscj
  have hoscUpper := le_of_abs_le hoscj
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9]




theorem exists_harperScheduledCentralBandOffDiagonalVariance_quarter_half :
    ∃ J : ℕ, ∀ d j y : ℕ, J + d ≤ j →
      harperBlockEndpoint (j + 1) ≤ y →
        ∀ t : ℝ,
          (1 / 2 : ℝ) ^ (d + 1) < |t| →
          |t| ≤ (1 / 2 : ℝ) ^ d →
            ∀ u : ℝ,
              |u - t| *
                  Real.log (harperBlockEndpoint (j + 1) : ℝ) ≤
                    (1 / 64 : ℝ) →
                (1 / 4 : ℝ) <
                    harperLinearBlockVariance y
                      (harperScheduledPrimeBlock y j) t u ∧
                  harperLinearBlockVariance y
                    (harperScheduledPrimeBlock y j) t u < 1 / 2 := by
  obtain ⟨Jmass, hJmass⟩ :=
    exists_eventually_harperScheduledPrimeBlock_inv_bounds
  obtain ⟨Jdiag, hJdiag⟩ :=
    exists_harperScheduledCentralBandDiagonalVariance_third_threeEighths
  refine ⟨max Jmass Jdiag, ?_⟩
  intro d j y hj hy t htLower htUpper u hscale
  have hjmass : Jmass ≤ j := by omega
  have hjdiag : Jdiag + d ≤ j := by omega
  have hdiag := hJdiag d j y hjdiag hy t htLower htUpper
  have hclose :=
    abs_harperScheduledLinearBlockVariance_sub_diagonal_le_three_mul
      y j t u (1 / 64 : ℝ) (by norm_num)
        (hJmass j hjmass y hy).2 hscale
  have hlower := neg_le_of_abs_le hclose
  have hupper := le_of_abs_le hclose
  constructor <;> nlinarith



end Problem520
end Erdos

end

-- Adapted from Erdos/Problem1144/HarperCandidateCovarianceMixedSpacing.lean.
section

open Finset
open scoped BigOperators

namespace Erdos.Problem1144






private theorem log_increment_lower {S c : ℝ} (hS : 0 < S)
    (hc : 0 ≤ c) (hcS : c ≤ S) :
    c / S ≤ 2 * (Real.log (S + c) - Real.log S) := by
  have hSc : 0 < S + c := by linarith
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hSc hS)
  rw [Real.log_div hSc.ne' hS.ne'] at hlog
  have heq : 1 - ((S + c) / S)⁻¹ = c / (S + c) := by field_simp; ring
  rw [heq] at hlog
  have hdiv : c / S ≤ 2 * (c / (S + c)) := by
    rw [show 2 * (c / (S + c)) = (2 * c) / (S + c) by ring]
    apply (div_le_div_iff₀ hS hSc).mpr
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hcS)]
  linarith

private theorem sum_div_prefix_le_log (A : ℝ) (hA : 0 < A)
    (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) (hcA : ∀ j, c j ≤ A) (n : ℕ) :
    (∑ j ∈ range n, c j / (A + ∑ l ∈ range j, c l)) ≤
      2 * (Real.log (A + ∑ j ∈ range n, c j) - Real.log A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : 0 ≤ ∑ j ∈ range n, c j := sum_nonneg fun j _ => hc j
    have hstep := log_increment_lower (by linarith : 0 < A + ∑ j ∈ range n, c j)
      (hc n) ((hcA n).trans (by linarith))
    rw [sum_range_succ, sum_range_succ]
    simp only [← add_assoc]
    linarith



theorem candidate_sum_min_div_prefix_le_log (A : ℝ) (hA : 0 < A)
    (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (n : ℕ) :
    (∑ j ∈ range n, min A (b j) / (A + ∑ l ∈ range j, b l)) ≤
      2 * Real.log ((n : ℝ) + 1) := by
  let c : ℕ → ℝ := fun j => min A (b j)
  have hc : ∀ j, 0 ≤ c j := fun j => le_min hA.le (hb j)
  have hcA : ∀ j, c j ≤ A := fun j => min_le_left _ _
  have hcb : ∀ j, c j ≤ b j := fun j => min_le_right _ _
  have hsum : (∑ j ∈ range n, c j) ≤ (n : ℝ) * A := by
    simpa only [sum_const, card_range, nsmul_eq_mul] using
      sum_le_sum (s := range n) (fun j _ => hcA j)
  have hsum0 : 0 ≤ ∑ j ∈ range n, c j := sum_nonneg fun j _ => hc j
  have hlog : Real.log (A + ∑ j ∈ range n, c j) - Real.log A ≤
      Real.log ((n : ℝ) + 1) := by
    rw [← Real.log_div (by linarith : A + ∑ j ∈ range n, c j ≠ 0) hA.ne']
    apply Real.log_le_log (div_pos (by linarith) hA)
    apply (div_le_iff₀ hA).mpr
    nlinarith
  calc
    _ ≤ ∑ j ∈ range n, c j / (A + ∑ l ∈ range j, c l) := by
      apply sum_le_sum
      intro j hj
      apply div_le_div_of_nonneg_left (hc j)
        (by have := sum_nonneg (s := range j) (fun l _ => hc l); linarith)
      exact add_le_add le_rfl (sum_le_sum fun l _ => hcb l)
    _ ≤ 2 * (Real.log (A + ∑ j ∈ range n, c j) - Real.log A) :=
      sum_div_prefix_le_log A hA c hc hcA n
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by norm_num)



theorem candidate_sum_ordered_gap_interactions_le
    (w : ℕ → ℝ) (hw : ∀ i, 0 < w i) (m : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range (m - i - 1),
      min (w i) (w (i + j + 1)) /
        (w i + ∑ l ∈ range j, w (i + l + 1))) ≤
      2 * (m : ℝ) * Real.log ((m : ℝ) + 1) := by
  calc
    _ ≤ ∑ i ∈ range m, 2 * Real.log ((m - i - 1 : ℕ) + (1 : ℝ)) := by
      apply sum_le_sum
      intro i hi
      exact candidate_sum_min_div_prefix_le_log (w i) (hw i)
        (fun j => w (i + j + 1)) (fun j => (hw _).le) _
    _ ≤ ∑ i ∈ range m, 2 * Real.log ((m : ℝ) + 1) := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.log_le_log (by positivity)
      have h : (m - i - 1 : ℕ) ≤ m := by omega
      exact_mod_cast (Nat.add_le_add_right h 1)
    _ = _ := by simp; ring



theorem candidate_sum_height_gap_interactions_le
    (w t : ℕ → ℝ) (hw : ∀ i, 0 < w i) (m : ℕ)
    (hgap : ∀ i, i + 1 < m → w i ≤ t (i + 1) - t i) :
    (∑ i ∈ range m, ∑ j ∈ range (m - i - 1),
      min (w i) (w (i + j + 1)) / (t (i + j + 1) - t i)) ≤
      2 * (m : ℝ) * Real.log ((m : ℝ) + 1) := by
  have hdist (i j : ℕ) (hij : i + j + 1 < m) :
      w i + ∑ l ∈ range j, w (i + l + 1) ≤ t (i + j + 1) - t i := by
    induction j with
    | zero => simpa using hgap i (by omega)
    | succ j ih =>
      have hprev := ih (by omega)
      have hnext := hgap (i + j + 1) (by omega)
      rw [sum_range_succ]
      have heq : i + (j + 1) + 1 = (i + j + 1) + 1 := by omega
      rw [heq]
      linarith
  apply le_trans _ (candidate_sum_ordered_gap_interactions_le w hw m)
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  have hij : i + j + 1 < m := by
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega
  apply div_le_div_of_nonneg_left (le_min (hw _).le (hw _).le)
    (by have := sum_nonneg (s := range j) (fun l _ => (hw (i + l + 1)).le); linarith [hw i])
    (hdist i j hij)




theorem candidate_sum_rademacher_height_interactions_le
    (w t : ℕ → ℝ) (hw : ∀ i, 0 < w i) (m : ℕ)
    (ht : ∀ i, i < m → 0 ≤ t i)
    (hgap : ∀ i, i + 1 < m → w i ≤ t (i + 1) - t i) :
    (∑ i ∈ range m, ∑ j ∈ range (m - i - 1),
      (min (w i) (w (i + j + 1)) / (t (i + j + 1) - t i) +
        min (w i) (w (i + j + 1)) / |t (i + j + 1) + t i|)) ≤
      4 * (m : ℝ) * Real.log ((m : ℝ) + 1) := by
  have hmono : StrictMonoOn t (Set.Iio m) := by
    apply strictMonoOn_of_lt_succ Set.ordConnected_Iio
    intro i hmax hi hisucc
    have hg := hgap i hisucc
    change t i < t (i + 1)
    linarith [hw i]
  have hterm (i j : ℕ) (hi : i < m) (hj : j < m - i - 1) :
      min (w i) (w (i + j + 1)) / |t (i + j + 1) + t i| ≤
        min (w i) (w (i + j + 1)) / (t (i + j + 1) - t i) := by
    have hij : i + j + 1 < m := by omega
    have hpos : 0 < t (i + j + 1) - t i :=
      sub_pos.mpr (hmono hi hij (by omega))
    apply div_le_div_of_nonneg_left (le_min (hw _).le (hw _).le) hpos
    rw [abs_of_nonneg (add_nonneg (ht _ hij) (ht _ hi))]
    linarith [ht i hi]
  calc
    _ ≤ ∑ i ∈ range m, ∑ j ∈ range (m - i - 1),
        2 * (min (w i) (w (i + j + 1)) / (t (i + j + 1) - t i)) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      linarith [hterm i j (mem_range.mp hi) (mem_range.mp hj)]
    _ = 2 * (∑ i ∈ range m, ∑ j ∈ range (m - i - 1),
        min (w i) (w (i + j + 1)) / (t (i + j + 1) - t i)) := by
      simp only [mul_sum]
    _ ≤ _ := by
      have h := candidate_sum_height_gap_interactions_le w t hw m hgap
      linarith

end Erdos.Problem1144

end
