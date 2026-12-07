import Conjectures.Goldbach.B22SmallGcdExteriorReduction

open Finset Filter MeasureTheory
open GoldbachTransitionSquare GoldbachBandExponent
open Conjectures.Goldbach.B22ExtendedExteriorReduction_aux
open Conjectures.Goldbach.B22SmallGcdExteriorReduction_aux
open scoped Topology

namespace Conjectures.Goldbach.B22FixedTargetReduction_aux

noncomputable section

/-- The exact additive coefficient with both indices bounded by the Fourier cutoff. -/
def correlation (limit : ℕ) (u v : ℕ → ℝ) (target : ℕ) : ℂ :=
  ∑ i ∈ range (limit + 1), ∑ j ∈ range (limit + 1),
    if i + j = target then (u i : ℂ) * (v j : ℂ) else 0

/-- This includes the origin of the mask and both endpoints of the unit interval. -/
def kernel (s : Set ℝ) (h : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, s.indicator (DyadicMixedB4Fourier.mode h) t

theorem mode_eq_phase (h : ℤ) (t : ℝ) :
    DyadicMixedB4Fourier.mode h t = phase ((h : ℝ) * t) := by
  unfold DyadicMixedB4Fourier.mode DyadicMixedB4Fourier.frequency phase
  congr 1
  push_cast
  ring

theorem phase_mul_phase (a b : ℝ) : phase a * phase b = phase (a + b) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem kernel_integrable (s : Set ℝ) (hs : MeasurableSet s) (h : ℤ) :
    IntervalIntegrable (s.indicator (DyadicMixedB4Fourier.mode h)) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact ((DyadicMixedB4Fourier.continuous_mode h).integrableOn_Ioc).indicator hs

theorem pairIntegral_double_sum (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ)
    (u v : ℕ → ℝ) :
    pairIntegral s n u v = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      (u i : ℂ) * (v j : ℂ) * kernel s ((i : ℤ) + j - n) := by
  let f (i j : ℕ) : ℝ → ℂ := fun t =>
    (u i : ℂ) * (v j : ℂ) * s.indicator (DyadicMixedB4Fourier.mode ((i : ℤ) + j - n)) t
  have hf (i j : ℕ) : IntervalIntegrable (f i j) volume 0 1 :=
    (kernel_integrable s hs _).const_mul _
  calc
    _ = ∫ t in (0 : ℝ)..1, ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), f i j t := by
      apply intervalIntegral.integral_congr
      intro t _
      by_cases hts : t ∈ s
      · simp only [Set.indicator_of_mem hts, f, fourierSum]
        rw [sum_mul_sum, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun j _ => ?_
        calc
          _ = (u i : ℂ) * (v j : ℂ) *
                (phase ((i : ℝ) * t) * phase ((j : ℝ) * t) * phase (-(n : ℝ) * t)) := by ring
          _ = _ := by
            rw [phase_mul_phase, phase_mul_phase, mode_eq_phase]
            push_cast
            ring_nf
      · simp [f, hts]
    _ = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), ∫ t in (0 : ℝ)..1, f i j t := by
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun i _ => ?_
        exact intervalIntegral.integral_finsetSum fun j _ => hf i j
      · intro i _
        convert IntervalIntegrable.sum (f := f i) (range (n + 1)) (fun j _ => hf i j) using 1
        ext t
        simp only [Finset.sum_apply]
    _ = _ := by simp only [f, intervalIntegral.integral_const_mul, kernel]

theorem pairIntegral_eq_kernel_sum (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ)
    (u v : ℕ → ℝ) :
    pairIntegral s n u v = ∑ m ∈ range (2 * n + 1),
      correlation n u v m * kernel s ((m : ℤ) - n) := by
  rw [pairIntegral_double_sum s hs]
  simp only [correlation, sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_eq_single_of_mem (i + j) (mem_range.mpr (by
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    omega))]
  · simp
  · intro m _ hm
    simp [Ne.symm hm]

theorem kernel_univ (h : ℤ) :
    kernel Set.univ h = if h = 0 then 1 else 0 := by
  simpa [kernel] using DyadicMixedB4Fourier.mode_integral h

theorem pairIntegral_univ_eq (n : ℕ) (u v : ℕ → ℝ) :
    pairIntegral Set.univ n u v = correlation n u v n := by
  rw [pairIntegral_eq_kernel_sum Set.univ MeasurableSet.univ]
  rw [sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · simp [kernel_univ]
  · intro m _ hm
    have hz : (m : ℤ) - n ≠ 0 := by omega
    simp [kernel_univ, hz]

theorem pairIntegral_compl_add (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ)
    (u v : ℕ → ℝ) :
    pairIntegral sᶜ n u v + pairIntegral s n u v = correlation n u v n := by
  rw [← pairIntegral_univ_eq]
  unfold pairIntegral
  rw [← intervalIntegral.integral_add (integrable_pair sᶜ hs.compl n u v) (integrable_pair s hs n u v)]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ s <;> simp [ht]

/-- The zero offset is exactly the fixed-target coefficient times the mask mass. -/
theorem pairIntegral_eq_diagonal_add_offsets (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ)
    (u v : ℕ → ℝ) :
    pairIntegral s n u v =
      correlation n u v n * kernel s 0 +
        ∑ m ∈ (range (2 * n + 1)).erase n, correlation n u v m * kernel s ((m : ℤ) - n) := by
  rw [pairIntegral_eq_kernel_sum s hs]
  have h := sum_erase_add (range (2 * n + 1))
    (fun m => correlation n u v m * kernel s ((m : ℤ) - n)) (mem_range.mpr (show n < 2 * n + 1 by omega))
  simpa only [sub_self, add_comm] using h.symm

theorem kernel_compl_add (s : Set ℝ) (hs : MeasurableSet s) (h : ℤ) :
    kernel sᶜ h + kernel s h = if h = 0 then 1 else 0 := by
  rw [← kernel_univ]
  unfold kernel
  rw [← intervalIntegral.integral_add (kernel_integrable sᶜ hs.compl h) (kernel_integrable s hs h)]
  apply intervalIntegral.integral_congr
  intro t _
  by_cases ht : t ∈ s <;> simp [ht]

/-- The signed sum of every nonzero offset equals the target times the removed
arc mass minus the signed integral over those arcs. -/
theorem exterior_offsets_eq (s : Set ℝ) (hs : MeasurableSet s) (n : ℕ) (u v : ℕ → ℝ) :
    (∑ m ∈ (range (2 * n + 1)).erase n,
      correlation n u v m * kernel sᶜ ((m : ℤ) - n)) =
        correlation n u v n * kernel s 0 - pairIntegral s n u v := by
  have hpair := pairIntegral_compl_add s hs n u v
  have hmass : kernel sᶜ 0 + kernel s 0 = 1 := by simp [kernel_compl_add s hs]
  calc
    _ = pairIntegral sᶜ n u v - correlation n u v n * kernel sᶜ 0 := by
      rw [pairIntegral_eq_diagonal_add_offsets sᶜ hs.compl]
      ring
    _ = _ := by linear_combination hpair - correlation n u v n * hmass

theorem correlation_sub_sq (limit : ℕ) (u model : ℕ → ℝ) (target : ℕ) :
    correlation limit (fun k => u k - model k) (fun k => u k - model k) target =
      correlation limit u u target - correlation limit u model target -
        correlation limit model u target + correlation limit model model target := by
  simp only [correlation, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i + j = target
  · simp only [h, ite_true, Complex.ofReal_sub]
    ring
  · simp [h]

/-- Keep exactly the original short factors, the long prime cofactor,
and the additive endpoint cutoff of the exterior problem. -/
def coreWeight (n m : ℕ) : ℝ :=
  if endpointLimit n < m then core n (cutoffU n) (cutoffL n) (cutoffB n) m else 0

def primePairWeight (n a p : ℕ) : ℝ :=
  if cutoffL n < a ∧ a ≤ cutoffB n ∧ cutoffU n < p ∧ endpointLimit n < a * p then
    lowMoebiusWeight (cutoffU n) a * largePrimeWeight n p else 0

/-- Expand the actual truncated signal by its short factor and long prime cofactor. -/
theorem core_weighted_sum (n : ℕ) (f : ℕ → ℂ) :
    (∑ m ∈ range (n + 1), (coreWeight n m : ℂ) * f m) =
      ∑ a ∈ Icc 1 n, ∑ p ∈ Icc 1 (n / a), (primePairWeight n a p : ℂ) * f (a * p) := by
  have hzero : coreWeight n 0 = 0 := by simp [coreWeight]
  have hset : (range (n + 1)).erase 0 = Icc 1 n := by
    ext m
    simp only [mem_erase, mem_range, mem_Icc]
    omega
  rw [← sum_erase_add _ _ (mem_range.mpr (Nat.succ_pos n)), hzero, Complex.ofReal_zero, zero_mul,
    hset, add_zero, ← finite_divisor_hyperbola]
  refine sum_congr rfl fun m _ => ?_
  by_cases hm : endpointLimit n < m
  · simp only [coreWeight, ite_eq_left hm, core, band, Complex.ofReal_sum, sum_mul, sum_filter]
    refine sum_congr rfl fun a ha => ?_
    have ha' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
    simp only [primePairWeight, ha', hm, and_true]
  · simp only [coreWeight, ite_eq_right hm, Complex.ofReal_zero, zero_mul]
    symm
    refine sum_eq_zero fun a ha => ?_
    have ha' := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
    simp [primePairWeight, ha', hm]

theorem coreWeight_log_energy {n : ℕ} (hn : 1 ≤ n) :
    (∑ m ∈ range (n + 1), (coreWeight n m)^2) ≤
      5 * Real.log 4 * (n : ℝ) * (logScale n)^3 := by
  apply (sum_le_sum fun m _ => ?_).trans (b22_core_energy_le hn)
  unfold coreWeight
  split_ifs <;> first | exact le_rfl | simpa using sq_nonneg (core n (cutoffU n) (cutoffL n) (cutoffB n) m)

theorem interior_sub_core_energy :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      (∑ m ∈ range (n + 1), (interiorWeight n m - coreWeight n m)^2) ≤
        K * (n : ℝ)^(113/128 : ℝ) := by
  obtain ⟨K, hK, h⟩ := full_sub_core_power_energy
  refine ⟨K, hK, fun n hn => ?_⟩
  have hbound := h n (cutoffU n) (cutoffL n) (cutoffB n) hn (Nat.floor_le (by positivity))
  apply (sum_le_sum fun m _ => ?_).trans hbound
  by_cases hm : endpointLimit n < m
  · simp [interiorWeight, coreWeight, hm, weight, full]
  · simpa only [interiorWeight, coreWeight, ite_eq_right hm, sub_self, zero_pow (by decide : 2 ≠ 0)]
      using sq_nonneg (full n (cutoffU n) (cutoffL n) (cutoffB n) m -
        core n (cutoffU n) (cutoffL n) (cutoffB n) m)

/-- Uniform replacement in any measurable mask, with a power allowance for the logarithms. -/
theorem core_replacement_power :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∀ s : Set ℝ, MeasurableSet s →
      ‖pairIntegral s n (interiorWeight n) (interiorWeight n) -
        pairIntegral s n (coreWeight n) (coreWeight n)‖ ≤ K * (n : ℝ)^(61/64 : ℝ) := by
  obtain ⟨A, hA, he⟩ := interior_sub_core_energy
  obtain ⟨C, hC, hi⟩ := b22_interior_log_energy
  let B := 2 * (C + 5 * Real.log 4)
  refine ⟨(A + B * 129^3) / 2, by dsimp [B]; positivity, fun n hn s hs => ?_⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  let X := (n : ℝ)^(1/128 : ℝ)
  have hX : 1 ≤ X := Real.one_le_rpow hnR (by norm_num)
  have hlog : logScale n ≤ 129 * X := by
    have h := Real.log_le_rpow_div (x := (n : ℝ)) (Nat.cast_nonneg n) (by norm_num : (0 : ℝ) < 1/128)
    change Real.log n ≤ X / (1/128 : ℝ) at h
    unfold logScale
    linarith only [h, hX]
  have hx3 : X^3 = (n : ℝ)^(3/128 : ℝ) := by
    dsimp only [X]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  have hpow : (129 * X)^3 = 129^3 * (n : ℝ)^(3/128 : ℝ) := by rw [mul_pow, hx3]
  have hsum : (∑ m ∈ range (n + 1), (interiorWeight n m + coreWeight n m)^2) ≤
      B * (n : ℝ) * (logScale n)^3 := by
    calc
      _ ≤ ∑ m ∈ range (n + 1), 2 * ((interiorWeight n m)^2 + (coreWeight n m)^2) := by
        refine sum_le_sum fun m _ => ?_
        nlinarith only [sq_nonneg (interiorWeight n m - coreWeight n m)]
      _ ≤ 2 * (C * (n : ℝ) * (logScale n)^3 + 5 * Real.log 4 * (n : ℝ) * (logScale n)^3) := by
        rw [← mul_sum, sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (add_le_add (hi n hn) (coreWeight_log_energy hn)) (by norm_num)
      _ = _ := by dsimp only [B]; ring
  have hsum' : (∑ m ∈ range (n + 1), (interiorWeight n m + coreWeight n m)^2) ≤
      (B * 129^3) * (n : ℝ)^(131/128 : ℝ) := by
    have hL : 0 ≤ logScale n := zero_le_one.trans (logScale_ge_one hn)
    calc
      _ ≤ B * (n : ℝ) * (129 * X)^3 := hsum.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hlog 3) (by dsimp [B]; positivity))
      _ = _ := by
        rw [hpow, show (131/128 : ℝ) = 1 + 3/128 by norm_num, Real.rpow_add hn0, Real.rpow_one]
        ring
  let sc := (n : ℝ)^(9/128 : ℝ)
  have hsc : 0 < sc := Real.rpow_pos_of_pos hn0 _
  rw [pairIntegral_sub_squares s hs]
  refine (pairIntegral_le_energy s hs n _ _ hsc).trans ?_
  calc
    _ ≤ (1/2 : ℝ) * (sc * (A * (n : ℝ)^(113/128 : ℝ)) +
        sc⁻¹ * ((B * 129^3) * (n : ℝ)^(131/128 : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (he n hn) hsc.le)
          (mul_le_mul_of_nonneg_left hsum' (inv_nonneg.mpr hsc.le))) (by norm_num)
    _ = _ := by
      dsimp only [sc]
      rw [← Real.rpow_neg (Nat.cast_nonneg n)]
      calc
        _ = (1/2 : ℝ) * (A * ((n : ℝ)^(9/128 : ℝ) * (n : ℝ)^(113/128 : ℝ)) +
            (B * 129^3) * ((n : ℝ)^(-(9/128 : ℝ)) * (n : ℝ)^(131/128 : ℝ))) := by ring
        _ = _ := by rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; norm_num; ring

theorem core_replacement_eventually (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ s : Set ℝ, MeasurableSet s →
      ‖pairIntegral s n (interiorWeight n) (interiorWeight n) -
        pairIntegral s n (coreWeight n) (coreWeight n)‖ ≤ e * (n : ℝ) := by
  obtain ⟨K, _, hK⟩ := core_replacement_power
  have hlim : Tendsto (fun n : ℕ => K * (n : ℝ)^(-(3/64 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3/64)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, mul_zero] using (tendsto_const_nhds (x := K)).mul h
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually_lt_const he] with n hn hsmall s hs
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  refine (hK n hn s hs).trans ?_
  rw [show (61/64 : ℝ) = -(3/64 : ℝ) + 1 by norm_num, Real.rpow_add hnR, Real.rpow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsmall.le hnR.le

/-- A bilateral difference eventually smaller than every multiple of n
preserves the frozen order of quantifiers. -/
theorem smallEven_iff_of_eventual_sub {f g : ℕ → ℂ}
    (h : ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop, ‖f n - g n‖ ≤ e * (n : ℝ)) :
    smallEven f ↔ smallEven g := by
  constructor
  · apply smallEven_transfer
    intro e he
    filter_upwards [h e he] with n hn
    rwa [norm_sub_rev]
  · exact smallEven_transfer h

/-- The ceiling makes the paper's cutoff valid at small n as well. -/
def centeredDenom (n : ℕ) : ℕ :=
  max (ceilingDenom n) ⌊(n : ℝ) / ((height n : ℝ) * (logScale n)^64)⌋₊

theorem centeredDenom_le_refined {n : ℕ} (hn : 2 ≤ n) :
    centeredDenom n ≤ refinedDenom n := by
  have hL := logScale_ge_one (show 1 ≤ n by omega)
  unfold centeredDenom refinedDenom
  refine max_le_max le_rfl (Nat.floor_mono ?_)
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by
    have := height_pos hn
    positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide)) (Nat.cast_nonneg _)

theorem centeredDenom_mass_budget {n : ℕ} (hn : 2 ≤ n) :
    (height n : ℝ) / n * (centeredDenom n : ℝ) ≤
      4096 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2 + 1 / (logScale n)^4 := by
  have h := centeredDenom_le_refined hn
  calc
    _ ≤ (height n : ℝ) / n * (refinedDenom n : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)
    _ ≤ _ := (refinedDenom_budget hn).trans (add_le_add (ceiling_height_bounds hn).2 le_rfl)

set_option maxRecDepth 2048 in
theorem centeredDenom_eventually_eq :
    ∀ᶠ n : ℕ in atTop,
      centeredDenom n = ⌊(n : ℝ) / ((height n : ℝ) * (logScale n)^64)⌋₊ := by
  have hlim : Tendsto (fun n : ℕ => 4096 * ((logScale n)^66 * (n : ℝ)^(-(1/12 : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (4096 : ℝ))).mul
      (logScale_pow_mul_neg_rpow_tendsto 66 (by norm_num : (0 : ℝ) < 1/12))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlim.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with n hn h
  have hH : (0 : ℝ) < height n := by exact_mod_cast height_pos hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < logScale n := zero_lt_one.trans_le (logScale_ge_one (by omega))
  unfold centeredDenom
  apply max_eq_right
  apply (Nat.le_floor_iff (by positivity)).mpr
  apply (le_div_iff₀ (by positivity)).mpr
  have h0 := mul_le_mul_of_nonneg_right (ceiling_height_bounds hn).2
    (pow_nonneg hL.le 64)
  have h1 : (height n : ℝ) / n * (ceilingDenom n : ℝ) * (logScale n)^64 ≤ 1 := by
    refine h0.trans ?_
    calc
      _ = 4096 * ((logScale n)^66 * (n : ℝ)^(-(1/12 : ℝ))) := by ring
      _ ≤ _ := h.le
  calc
    (ceilingDenom n : ℝ) * ((height n : ℝ) * (logScale n)^64) =
        ((height n : ℝ) / n * (ceilingDenom n : ℝ) * (logScale n)^64) * (n : ℝ) := by
      field_simp [hnR.ne']
    _ ≤ 1 * (n : ℝ) := mul_le_mul_of_nonneg_right h1 hnR.le
    _ = n := one_mul _

theorem exterior_diff_eq_band {n H lo hi : ℕ} (h : lo ≤ hi) (v : ℕ → ℝ) :
    pairIntegral (wide n lo H)ᶜ n v v - pairIntegral (wide n hi H)ᶜ n v v =
      pairIntegral (wide n hi H \ wide n lo H) n v v := by
  have hsub : wide n lo H ⊆ wide n hi H := by
    rintro t ⟨q, a, hq, hqlo, ha, hcop, ht⟩
    exact ⟨q, a, hq, hqlo.trans h, ha, hcop, ht⟩
  have hsplit := pairIntegral_diff_split n v (wide_measurable n lo H) (wide_measurable n hi H)
    MeasurableSet.univ hsub (Set.subset_univ _)
  have hlo : Set.univ \ wide n lo H = (wide n lo H)ᶜ := by ext t; simp
  have hhi : Set.univ \ wide n hi H = (wide n hi H)ᶜ := by ext t; simp
  rw [hlo, hhi] at hsplit
  rw [hsplit, add_sub_cancel_right]

theorem interior_ceiling_iff_of_cutoff (D : ℕ → ℕ)
    (hD : ∀ᶠ n : ℕ in atTop, ceilingDenom n ≤ D n ∧ D n ≤ refinedDenom n) :
    smallEven (fun n => pairIntegral (exteriorAt n (ceilingDenom n)) n (interiorWeight n) (interiorWeight n)) ↔
      smallEven (fun n => pairIntegral (exteriorAt n (D n)) n (interiorWeight n) (interiorWeight n)) := by
  apply smallEven_iff_of_eventual_sub
  intro e he
  filter_upwards [refined_band_eventually_small e he, hD] with n h hn
  dsimp only [exteriorAt]
  rw [exterior_diff_eq_band hn.1]
  refine h _ ((wide_measurable ..).diff (wide_measurable ..)) ?_
  rintro t ⟨⟨q, a, hq, hqD, ha, hcop, ht⟩, hout⟩
  exact ⟨⟨q, a, hq, hqD.trans hn.2, ha, hcop, ht⟩, hout⟩

/-- The exact exterior reduction holds at any cutoff in the verified enlarged band. -/
theorem full_iff_core_exterior (D : ℕ → ℕ)
    (hD : ∀ᶠ n : ℕ in atTop, ceilingDenom n ≤ D n ∧ D n ≤ refinedDenom n) :
    smallEven fullValue ↔ smallEven (fun n => pairIntegral (exteriorAt n (D n)) n (coreWeight n) (coreWeight n)) := by
  have href : ∀ᶠ n : ℕ in atTop, ceilingDenom n ≤ extendedDenom n ∧ extendedDenom n ≤ refinedDenom n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact ⟨le_max_left .., extendedDenom_le_refined hn⟩
  refine full_iff_interior_exterior.trans ((interior_ceiling_iff_of_cutoff _ href).symm.trans
    ((interior_ceiling_iff_of_cutoff D hD).trans ?_))
  apply smallEven_iff_of_eventual_sub
  intro e he
  filter_upwards [core_replacement_eventually e he] with n hn
  exact hn _ (wide_measurable ..).compl

def fixedTarget (n : ℕ) : ℂ := correlation n (coreWeight n) (coreWeight n) n

/-- In this expansion the equality of additive targets is exact, with no averaging. -/
theorem fixedTarget_eq_prime_pairs (n : ℕ) :
    fixedTarget n = ∑ a ∈ Icc 1 n, ∑ p ∈ Icc 1 (n / a),
      ∑ b ∈ Icc 1 n, ∑ q ∈ Icc 1 (n / b),
        if a * p + b * q = n then (primePairWeight n a p : ℂ) * (primePairWeight n b q : ℂ) else 0 := by
  let G (i : ℕ) := ∑ j ∈ range (n + 1), (coreWeight n j : ℂ) * if i + j = n then 1 else 0
  calc
    _ = ∑ i ∈ range (n + 1), (coreWeight n i : ℂ) * G i := by
      unfold fixedTarget correlation
      refine sum_congr rfl fun i _ => ?_
      dsimp only [G]
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : i + j = n <;> simp [h]
    _ = ∑ a ∈ Icc 1 n, ∑ p ∈ Icc 1 (n / a), (primePairWeight n a p : ℂ) * G (a * p) :=
      core_weighted_sum n G
    _ = _ := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun p _ => ?_
      dsimp only [G]
      rw [core_weighted_sum n (fun j => if a * p + j = n then 1 else 0), mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun q _ => ?_
      by_cases h : a * p + b * q = n <;> simp [h]

def centralArcValue (n : ℕ) : ℂ :=
  pairIntegral (wide n (centeredDenom n) (height n)) n (coreWeight n) (coreWeight n)

theorem kernel_zero_eq_mass (s : Set ℝ) (hs : MeasurableSet s) :
    kernel s 0 = (volume.real (Set.Ioc 0 1 ∩ s) : ℂ) := by
  have hz : DyadicMixedB4Fourier.mode 0 = fun _ => (1 : ℂ) := by
    funext t
    simp [DyadicMixedB4Fourier.mode, DyadicMixedB4Fourier.frequency]
  rw [kernel, hz, intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hs, setIntegral_const]
  exact Complex.real_smul.trans (mul_one _)

/-- A union bound for the original arcs, including the two pieces at denominator one. -/
theorem wide_volume_le (n D H : ℕ) :
    volume (wide n D H) ≤ ENNReal.ofReal (4 * ((H : ℝ) / n) * D) := by
  let radius (q : ℕ) : ℝ := (H : ℝ) / ((q : ℝ) * n)
  let arc (q a : ℕ) := Set.Icc ((a : ℝ) / q - radius q) ((a : ℝ) / q + radius q)
  have hc : wide n D H ⊆ ⋃ q ∈ Icc 1 D, ⋃ a ∈ range (q + 1), arc q a := by
    rintro t ⟨q, a, hq, hqD, haq, _, ht⟩
    refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨mem_Icc.mpr ⟨hq, hqD⟩,
      Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨mem_range.mpr (by omega), ?_⟩⟩⟩⟩
    change |t - (a : ℝ) / q| ≤ radius q at ht
    exact ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
  calc
    _ ≤ volume (⋃ q ∈ Icc 1 D, ⋃ a ∈ range (q + 1), arc q a) := measure_mono hc
    _ ≤ ∑ q ∈ Icc 1 D, volume (⋃ a ∈ range (q + 1), arc q a) :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ q ∈ Icc 1 D, ENNReal.ofReal (4 * ((H : ℝ) / n)) := by
      refine sum_le_sum fun q hq => (measure_biUnion_finset_le _ _).trans ?_
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
      have hr : 0 ≤ radius q := by dsimp [radius]; positivity
      have harc (a : ℕ) : volume (arc q a) = ENNReal.ofReal (2 * radius q) := by
        dsimp only [arc]
        rw [Real.volume_Icc]
        congr 1
        ring
      simp only [harc]
      rw [← ENNReal.ofReal_sum_of_nonneg (f := fun _ : ℕ => 2 * radius q)
        (fun _ _ => mul_nonneg (by norm_num) hr)]
      apply ENNReal.ofReal_le_ofReal
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
      have hRad : radius q = ((H : ℝ) / n) / q := by
        dsimp only [radius]
        rw [div_div, mul_comm]
      rw [hRad]
      calc
        ((q : ℝ) + 1) * (2 * (((H : ℝ) / n) / q)) ≤
            (2 * (q : ℝ)) * (2 * (((H : ℝ) / n) / q)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by
          field_simp [show (q : ℝ) ≠ 0 by linarith]
          ring
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      simp [Nat.card_Icc, nsmul_eq_mul, mul_comm]

theorem fixedTarget_norm_le_energy (n : ℕ) :
    ‖fixedTarget n‖ ≤ ∑ k ∈ range (n + 1), (coreWeight n k)^2 := by
  rw [fixedTarget, ← pairIntegral_univ_eq]
  simpa [mul_comm, ← two_mul] using
    pairIntegral_le_energy Set.univ MeasurableSet.univ n (coreWeight n) (coreWeight n)
      (scale := 1) zero_lt_one

theorem centralArc_mass_correction_eventually (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      ‖fixedTarget n * kernel (wide n (centeredDenom n) (height n)) 0‖ ≤ e * (n : ℝ) := by
  let C : ℝ := 20 * Real.log 4
  let budget := fun n : ℕ => C * (4096 * (logScale n)^5 * (n : ℝ)^(-(1/12 : ℝ)) + (logScale n)⁻¹)
  have hlim : Tendsto budget atTop (𝓝 0) := by
    have h := logScale_pow_mul_neg_rpow_tendsto 5 (by norm_num : (0 : ℝ) < 1/12)
    simpa only [budget, mul_zero, add_zero, mul_assoc] using
      (tendsto_const_nhds (x := C)).mul
        (((tendsto_const_nhds (x := (4096 : ℝ))).mul h).add inv_logScale_tendsto)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlim.eventually_lt_const he] with n hn hsmall
  let s := wide n (centeredDenom n) (height n)
  have hvol : ‖kernel s 0‖ ≤ 4 * ((height n : ℝ) / n) * (centeredDenom n : ℝ) := by
    rw [kernel_zero_eq_mass s (wide_measurable ..), Complex.norm_real, Real.norm_eq_abs]
    change |(volume (Set.Ioc 0 1 ∩ s)).toReal| ≤ _
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono (Set.inter_subset_right : Set.Ioc (0 : ℝ) 1 ∩ s ⊆ s)).trans (wide_volume_le ..))
  have hcut := centeredDenom_mass_budget hn
  have hL : 0 < logScale n := zero_lt_one.trans_le (logScale_ge_one (by omega))
  rw [norm_mul]
  calc
    _ ≤ (5 * Real.log 4 * (n : ℝ) * (logScale n)^3) *
        (4 * ((height n : ℝ) / n) * (centeredDenom n : ℝ)) :=
      mul_le_mul ((fixedTarget_norm_le_energy n).trans (coreWeight_log_energy (by omega)))
        hvol (norm_nonneg _) (by positivity)
    _ = (5 * Real.log 4 * (n : ℝ) * (logScale n)^3) *
        (4 * ((height n : ℝ) / n * (centeredDenom n : ℝ))) := by ring
    _ ≤ (5 * Real.log 4 * (n : ℝ) * (logScale n)^3) *
        (4 * (4096 * (n : ℝ)^(-(1/12 : ℝ)) * (logScale n)^2 + 1 / (logScale n)^4)) := by gcongr
    _ = budget n * (n : ℝ) := by
      dsimp only [budget, C]
      field_simp [hL.ne']
      ring
    _ ≤ e * (n : ℝ) := mul_le_mul_of_nonneg_right hsmall.le (Nat.cast_nonneg n)

/-- The high-denominator part of the central arcs is controlled by the
integrated large sieve at the true arc height. -/
theorem high_central_band_eventually_small (e : ℝ) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      let lo := ⌈(height n : ℝ) * (logScale n)^40⌉₊
      ‖pairIntegral (wide n (centeredDenom n) (height n) \ wide n lo (height n)) n
        (coreWeight n) (coreWeight n)‖ ≤ e * (n : ℝ) := by
  let C : ℝ := 5 * Real.log 4
  let budget := fun n : ℕ => C *
    (65536 * (logScale n)^5 * (n : ℝ)^(-(1/12 : ℝ)) + 48 * (logScale n)⁻¹)
  have hlim : Tendsto budget atTop (𝓝 0) := by
    have h := logScale_pow_mul_neg_rpow_tendsto 5 (by norm_num : (0 : ℝ) < 1/12)
    simpa only [budget, mul_zero, add_zero, mul_assoc] using
      (tendsto_const_nhds (x := C)).mul
        (((tendsto_const_nhds (x := (65536 : ℝ))).mul h).add
          ((tendsto_const_nhds (x := (48 : ℝ))).mul inv_logScale_tendsto))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlim.eventually_lt_const he] with n hn heN
  let lo := ⌈(height n : ℝ) * (logScale n)^40⌉₊
  let D := centeredDenom n
  let w := coreWeight n
  let H := height n
  let L := logScale n
  change ‖pairIntegral (wide n D H \ wide n lo H) n w w‖ ≤ e * (n : ℝ)
  by_cases hDlo : D < lo
  · have hEmpty : wide n D H \ wide n lo H = ∅ := by
      apply Set.sdiff_eq_empty.mpr
      rintro t ⟨q, a, hq, hqD, hqa, hcop, ht⟩
      exact ⟨q, a, hq, hqD.trans hDlo.le, hqa, hcop, ht⟩
    rw [hEmpty]
    simp [pairIntegral, mul_nonneg he.le (Nat.cast_nonneg n)]
  · have hOrder : lo ≤ D := le_of_not_gt hDlo
    have hH : (0 : ℝ) < H := by dsimp only [H]; exact_mod_cast height_pos hn
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hL1 : 1 ≤ L := logScale_ge_one (by omega)
    have hL : 0 < L := zero_lt_one.trans_le hL1
    have hLo : (H : ℝ) * L^40 ≤ lo := Nat.le_ceil _
    have hLoR : (0 : ℝ) < lo := (mul_pos hH (pow_pos hL _)).trans_le hLo
    have hLon : 1 ≤ lo := by exact_mod_cast hLoR
    have hRat : (H : ℝ) / lo ≤ 1 / L^4 := by
      apply (div_le_div_iff₀ hLoR (pow_pos hL _)).mpr
      simpa only [one_mul] using
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by decide : 4 ≤ 40)) hH.le).trans hLo
    have hPi : Real.pi * (n + 1 : ℕ) ≤ 8 * (n : ℝ) := by
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      push_cast
      nlinarith only [Real.pi_lt_four,
        mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (show 0 ≤ (n : ℝ) + 1 by positivity), hn']
    have hBound := denominator_shell_bound n H lo D (by omega) hLon hOrder w
    have hShellNonneg : 0 ≤ 2 * (Real.pi * (n + 1 : ℕ)) / lo + 4 * (2 * (D : ℝ) - lo) := by
      refine add_nonneg (by positivity) (mul_nonneg (by norm_num) ?_)
      have ho : (lo : ℝ) ≤ D := by exact_mod_cast hOrder
      linarith [Nat.cast_nonneg D (α := ℝ)]
    calc
      _ ≤ _ := hBound
      _ ≤ 2 * ((H : ℝ) / n) * (C * (n : ℝ) * L^3) *
          (16 * (n : ℝ) / lo + 8 * (D : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (coreWeight_log_energy (by omega)) (by positivity))
          ?_ hShellNonneg (by dsimp [C]; positivity)
        apply add_le_add
        · apply div_le_div_of_nonneg_right _ hLoR.le
          linarith only [hPi]
        · linarith [Nat.cast_nonneg lo (α := ℝ)]
      _ = (n : ℝ) * (C * L^3 * (32 * ((H : ℝ) / lo) + 16 * ((H : ℝ) / n * (D : ℝ)))) := by
        field_simp [hLoR.ne', hnR.ne']
        ring
      _ ≤ (n : ℝ) * (C * L^3 *
          (32 * (1 / L^4) + 16 * (4096 * (n : ℝ)^(-(1/12 : ℝ)) * L^2 + 1 / L^4))) := by
        gcongr
        exact centeredDenom_mass_budget hn
      _ = budget n * (n : ℝ) := by
        dsimp only [budget, L]
        field_simp [hL.ne']
        ring
      _ ≤ e * (n : ℝ) := mul_le_mul_of_nonneg_right heN.le hnR.le

def lowerCentralArcValue (n : ℕ) : ℂ :=
  pairIntegral (wide n (min (centeredDenom n) ⌈(height n : ℝ) * (logScale n)^40⌉₊) (height n))
    n (coreWeight n) (coreWeight n)

theorem centralArc_small_iff_lower_central_small :
    smallEven centralArcValue ↔ smallEven lowerCentralArcValue := by
  apply smallEven_iff_of_eventual_sub
  intro e he
  filter_upwards [high_central_band_eventually_small e he] with n hn
  let lo := ⌈(height n : ℝ) * (logScale n)^40⌉₊
  let D := centeredDenom n
  let H := height n
  let w := coreWeight n
  change ‖pairIntegral (wide n D H) n w w - pairIntegral (wide n (min D lo) H) n w w‖ ≤ _
  by_cases h : D ≤ lo
  · simp [min_eq_left h, mul_nonneg he.le (Nat.cast_nonneg n)]
  · have h' := le_of_lt (lt_of_not_ge h)
    rw [min_eq_right h']
    have ha := pairIntegral_compl_add (wide n D H) (wide_measurable ..) n w w
    have hb := pairIntegral_compl_add (wide n lo H) (wide_measurable ..) n w w
    have hd := exterior_diff_eq_band (n := n) (H := H) h' w
    have heq : pairIntegral (wide n D H) n w w - pairIntegral (wide n lo H) n w w =
        pairIntegral (wide n D H \ wide n lo H) n w w := by
      linear_combination ha - hb + hd
    rwa [heq]

def exteriorOffsets (n : ℕ) : ℂ :=
  ∑ m ∈ (range (2 * n + 1)).erase n, correlation n (coreWeight n) (coreWeight n) m *
    kernel (exteriorAt n (centeredDenom n)) ((m : ℤ) - n)

/-- The whole signed offset sum is small exactly when the signed central integral is small.
The zero-offset mass correction is uniformly sublinear. -/
theorem exteriorOffsets_small_iff_centralArc_small :
    smallEven exteriorOffsets ↔ smallEven centralArcValue := by
  have h := smallEven_iff_of_eventual_sub
    (f := exteriorOffsets) (g := fun n => -centralArcValue n) (by
      intro e he
      filter_upwards [centralArc_mass_correction_eventually e he] with n hn
      rw [exteriorOffsets, exteriorAt,
        exterior_offsets_eq _ (wide_measurable ..), sub_neg_eq_add]
      simpa [centralArcValue, fixedTarget] using hn)
  simpa only [smallEven, norm_neg] using h

theorem frozen_iff_exterior_core :
    smallEven fullValue ↔
      smallEven (fun n => pairIntegral (exteriorAt n (centeredDenom n)) n (coreWeight n) (coreWeight n)) := by
  apply full_iff_core_exterior
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  exact ⟨le_max_left .., centeredDenom_le_refined hn⟩

/-- This uses the analytic bound on the original signed central arcs as its explicit input. -/
theorem frozen_iff_fixed_target_of_central_saving (hArc : smallEven centralArcValue) :
    smallEven fullValue ↔ smallEven fixedTarget := by
  refine frozen_iff_exterior_core.trans ?_
  have heq (n : ℕ) :
      pairIntegral (exteriorAt n (centeredDenom n)) n (coreWeight n) (coreWeight n) + centralArcValue n =
        fixedTarget n :=
    pairIntegral_compl_add _ (wide_measurable ..) _ _ _
  have transfer {f g : ℕ → ℂ} (h : ∀ n, ‖f n - g n‖ = ‖centralArcValue n‖) :
      smallEven g → smallEven f := by
    intro hg e he
    obtain ⟨A, hA⟩ := hArc (e / 2) (half_pos he)
    obtain ⟨B, hB⟩ := hg (e / 2) (half_pos he)
    refine ⟨max A B, fun n hn hne => ?_⟩
    calc
      ‖f n‖ ≤ ‖f n - g n‖ + ‖g n‖ := by simpa only [sub_add_cancel] using norm_add_le (f n - g n) (g n)
      _ ≤ (e / 2) * (n : ℝ) + (e / 2) * (n : ℝ) := by
        rw [h]
        exact add_le_add (hA n (by omega) hne) (hB n (by omega) hne)
      _ = _ := by ring
  constructor
  · apply transfer
    intro n
    rw [← heq n]
    simp
  · apply transfer
    intro n
    rw [norm_sub_rev, ← heq n]
    simp

end
end Conjectures.Goldbach.B22FixedTargetReduction_aux

open GoldbachTransitionSquare Conjectures.Goldbach.B22FixedTargetReduction_aux in
/-- The exact additive coefficient is equivalent to B22 given the signed central-arc saving. -/
theorem Conjectures.Goldbach.B22FixedTargetReduction (hArc : smallEven centralArcValue) :
    smallEven fullValue ↔ smallEven fixedTarget :=
  frozen_iff_fixed_target_of_central_saving hArc
