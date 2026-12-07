import Mathlib
import Conjectures.QuadraticPrimes.MiddlePrimeSaving

/-
Reuses aaronzhu-dev and the Goldbach proofs community's accepted baseline,
MiddlePrimeSaving and its auxiliary bounds, under Apache-2.0.
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/55d60f0c2dbeacd090c79923c2aba3445e9ed486
-/

noncomputable section
namespace Conjectures.QuadraticPrimes.MidSmallUniformAux
open Filter Finset MeasureTheory Set
open LpfBaselineAux LpfBaselineRootPhases LpfBaselineDensity LpfBaselineMatrices
open MiddlePrimeSavingAux
open scoped Classical SchwartzMap Topology ContDiff

theorem small_smooth_upper
    (w : 𝓢(ℝ, ℂ))
    (hw : ∀ t, (w t).im = 0 ∧ (w t).re ∈ Set.Icc 0 1)
    (hSupp : ∀ t ∉ Set.Ioo (1 : ℝ) 2, w t = 0)
    (hI : 0 < ∫ t : ℝ, (w t).re) :
    ∀ᶠ x : ℕ in atTop,
      primeMass x (fun n => (w ((n : ℝ)/x)).re)
        (fun p => (p : ℝ) ≤ (x : ℝ)^(7/6 : ℝ)) ≤
        (1/3 : ℝ)*((∫ t : ℝ, (w t).re)*(x : ℝ)*Real.log (x : ℝ)) := by
  let r : ℝ := 5/4
  let ν : ℝ := 1/10^20
  have hr : 1 < r := by norm_num [r]
  have hr₂ : r^2 ≤ 2 := by norm_num [r]
  have hν : 0 < ν := by norm_num [ν]
  have hBands := mps_early_middle_bands hr hr₂ hν (le_refl ν)
    (recursive_grid_logarithmic_blocks_eventually_lower hr recursive_grid_sum_unscaled)
    (by
      intro v hv hvs hvi
      exact ⟨ν/16, by positivity, mps_uniform_analytic_power
        hr hr₂ hν (by norm_num [ν]) v (fun t => (hv t).1)
        (hvs.trans Set.Ioc_subset_Icc_self)⟩) w hw hSupp hI
  obtain ⟨e, he, hB⟩ := hBands
  filter_upwards [he, hB] with x he hB
  dsimp only at hB
  have hM : 0 ≤ (∫ t : ℝ, (w t).re)*(x : ℝ)*Real.log (x : ℝ) :=
    mul_nonneg (mul_nonneg hI.le (Nat.cast_nonneg x)) (Real.log_natCast_nonneg x)
  refine hB.1.trans (mul_le_mul_of_nonneg_right ?_ hM)
  linarith only [he]

set_option maxRecDepth 2000 in
theorem lower_moving_cutoff_eventually :
    ∀ᶠ x : ℕ in atTop, ∀ n p : ℕ, n ≤ 2*x →
      p^20 ≤ n^23 →
      (p : ℝ) ≤ (x : ℝ) ^ (7 / 6 : ℝ) := by
  let α : ℝ := 23 / 20
  let β : ℝ := 7 / 6
  have hgap : 0 < β - α := by norm_num [α, β]
  have hlarge : ∀ᶠ x : ℕ in atTop, (2 : ℝ)^α ≤ (x : ℝ)^(β-α) :=
    ((tendsto_rpow_atTop hgap).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop _)
  filter_upwards [hlarge, eventually_gt_atTop (0 : ℕ)] with x hx hx0
  intro n p hn hp
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx0
  have hnR : (n : ℝ) ≤ 2*(x : ℝ) := by exact_mod_cast hn
  have hpR : (p : ℝ)^20 ≤ (n : ℝ)^23 := by exact_mod_cast hp
  have hpow : ((n : ℝ)^α)^20 = (n : ℝ)^23 := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num [α, Real.rpow_natCast]
  have hpn : (p : ℝ) ≤ (n : ℝ)^α :=
    le_of_pow_le_pow_left₀ (by norm_num : (20 : ℕ) ≠ 0)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _) (hpR.trans_eq hpow.symm)
  refine hpn.trans ((Real.rpow_le_rpow (Nat.cast_nonneg n) hnR
    (by norm_num [α])).trans ?_)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hxR.le]
  calc
    (2 : ℝ)^α * (x : ℝ)^α ≤ (x : ℝ)^(β-α) * (x : ℝ)^α :=
      mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hxR.le _)
    _ = (x : ℝ)^β := by rw [← Real.rpow_add hxR, sub_add_cancel]

theorem small_fixed_sharp_upper :
    ∀ᶠ x : ℕ in atTop,
      primeMass x (fun _ => 1)
        (fun p => (p : ℝ) ≤ (x : ℝ)^(7/6 : ℝ)) ≤
        (34/100 : ℝ)*(x : ℝ)*Real.log (x : ℝ) := by
  let δ : ℝ := 1/100000000
  have hδ : 0 < δ := by norm_num [δ]
  have hδ' : δ ≤ 1/4 := by norm_num [δ]
  have hCD : ContDiff ℝ ∞ (smoothWindow δ) := by unfold smoothWindow; fun_prop
  let w := (smooth_window_hasCompactSupport hδ).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hCD)
  have hwReal (t : ℝ) : (w t).re = smoothWindow δ t := by
    change (Complex.ofReal (smoothWindow δ t)).re = _
    simp
  have hI : (∫ t : ℝ, (w t).re) = ∫ t : ℝ, smoothWindow δ t :=
    integral_congr_ae (Eventually.of_forall hwReal)
  obtain ⟨hLow, hUp⟩ := smooth_window_integral_bounds hδ hδ'
  have hw : ∀ t, (w t).im = 0 ∧ (w t).re ∈ Icc (0 : ℝ) 1 := by
    intro t
    refine ⟨rfl, ?_⟩
    rw [hwReal]
    exact smooth_window_mem_unit δ t
  have hSupp : ∀ t ∉ Ioo (1 : ℝ) 2, w t = 0 := by
    intro t ht
    change Complex.ofReal (smoothWindow δ t) = 0
    rw [smooth_window_eq_zero hδ ht, Complex.ofReal_zero]
  have hInt : 0 < ∫ t : ℝ, (w t).re := by rw [hI]; norm_num [δ] at hLow; linarith
  filter_upwards [small_smooth_upper w hw hSupp hInt,
    eventually_ge_atTop (4000000 : ℕ)] with x hu hx
  have hx3 : 3 ≤ x := by omega
  have hx0 : 0 < x := by omega
  have hxR : (4000000 : ℝ) ≤ x := by exact_mod_cast hx
  have hxL : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hmiss := smooth_window_sample_loss hδ (by norm_num [δ]) hx0
  have hcount := primeMass_cut_weight_loss hx3 (fun n => (w ((n : ℝ)/x)).re)
    (fun p => (p : ℝ) ≤ (x : ℝ)^(7/6 : ℝ))
    (fun n _ => (hw _).2.2)
  simp_rw [← hwReal] at hmiss
  have hcost : (2*δ*(x : ℝ)+2)*(4*Real.log (x : ℝ)) ≤
      (1/200000 : ℝ)*(x : ℝ)*Real.log (x : ℝ) := by
    have hc : (2*δ*(x : ℝ)+2)*4 ≤ (1/200000 : ℝ)*(x : ℝ) := by
      dsimp only [δ]
      nlinarith only [hxR]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hc hxL
  have hcost' := (mul_le_mul_of_nonneg_right hmiss (by positivity : 0 ≤ 4*Real.log (x : ℝ))).trans hcost
  have hm : (∫ t : ℝ, (w t).re)*(x : ℝ)*Real.log (x : ℝ) ≤
      (x : ℝ)*Real.log (x : ℝ) := by
    rw [hI]
    simpa using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hUp (by positivity : (0 : ℝ) ≤ x)) hxL
  have hu' := hu.trans (mul_le_mul_of_nonneg_left hm
    (by norm_num : (0 : ℝ) ≤ 1/3))
  have hxM : 0 ≤ (x : ℝ)*Real.log (x : ℝ) := mul_nonneg (Nat.cast_nonneg x) hxL
  linarith only [hu', hcount, hcost', hxM]


noncomputable def lowMass (x : ℕ) : ℝ :=
  Finset.sum (Finset.Ioc x (2*x)) (fun (n : ℕ) =>
    Finset.sum ((n^2+1).primeFactors.filter
      (fun (p : ℕ) => x < p ∧ p^100000 ≤ n^132301 ∧ p^20 ≤ n^23))
      (fun (p : ℕ) => (((n^2+1).factorization p : ℕ) : ℝ)*Real.log (p : ℝ)))

set_option maxRecDepth 2000 in
theorem low_mass_eventually :
    ∀ᶠ x : ℕ in atTop,
      lowMass x ≤ (46/100 : ℝ)*(x : ℝ)*Real.log (x : ℝ) := by
  filter_upwards [small_fixed_sharp_upper, lower_moving_cutoff_eventually,
    eventually_ge_atTop (4000000 : ℕ)] with x hSharp hcut hx
  have hx3 : 3 ≤ x := by omega
  have hxR : (4000000 : ℝ) ≤ x := by exact_mod_cast hx
  have hxL : 0 ≤ Real.log (x : ℝ) := Real.log_natCast_nonneg x
  have hRest : lowMass x ≤ primeMass x (fun _ => 1)
      (fun p => (p : ℝ) ≤ (x : ℝ)^(7/6 : ℝ)) +
      Real.log (((2*x)^2+1 : ℕ) : ℝ) :=
    weighted_cut_le_fixed_add_repeat (by omega : 1 ≤ x)
      (fun (n p : ℕ) => p^100000 ≤ n^132301 ∧ p^20 ≤ n^23)
      (fun (p : ℕ) => (p : ℝ) ≤ (x : ℝ)^(7/6 : ℝ))
      (fun n p hn hp => hcut n p hn hp.2)
  have hr := repeat_log_bound hx3
  have hc : 4*Real.log (x : ℝ) ≤ (1/200000 : ℝ)*(x : ℝ)*Real.log (x : ℝ) := by
    have hc : (4 : ℝ) ≤ (1/200000 : ℝ)*(x : ℝ) := by nlinarith only [hxR]
    exact mul_le_mul_of_nonneg_right hc hxL
  have hM : 0 ≤ (x : ℝ)*Real.log (x : ℝ) := mul_nonneg (Nat.cast_nonneg x) hxL
  linarith only [hSharp, hRest, hr, hc, hM]


end Conjectures.QuadraticPrimes.MidSmallUniformAux

theorem Conjectures.QuadraticPrimes.MidSmallUniform :
    let w := fun (n p : ℕ) => (((n^2+1).factorization p : ℕ) : ℝ) * Real.log (p:ℝ); let middle := fun (x : ℕ) => Finset.sum (Finset.Ioc x (2*x)) (fun n => Finset.sum ((n^2+1).primeFactors.filter (fun p => x < p ∧ p^100000 ≤ n^132301)) (w n)); let band := fun (x:ℕ) (first:Bool) => Finset.sum (Finset.Ioc x (2*x)) (fun n => Finset.sum ((n^2+1).primeFactors.filter (fun p => x<p ∧ p^100000≤n^132301 ∧ (if first then p^20≤n^23 else n^23<p^20))) (w n)); ∃ X:ℕ,∀ x≥X,band x true≤(46/100:ℝ)*x*Real.log (x:ℝ) := by
  dsimp only
  exact Filter.eventually_atTop.mp MidSmallUniformAux.low_mass_eventually

end
