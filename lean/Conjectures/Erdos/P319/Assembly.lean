import Conjectures.Erdos.P319.Core

/-
Adapted from H0W4RD-dev/erdos319-density-one (commit 3c1e1c6, Apache-2.0 license),
which also adapts analytic background from plby/lean-proofs (commit 8822f7d).
Ported to v4.36.0 for Conjectures.Erdos.P319.
-/

open Filter Finset
open scoped Topology Classical

namespace Erdos319Formal

theorem smooth_lcm_le_exp (A : Finset ℕ) (S : ℝ) (hS : 1 ≤ S)
    (hSmooth : ∀ n ∈ A, PrimePowerSmooth S n) :
    ((A.lcm id : ℕ) : ℝ) ≤ Real.exp (S * Real.log S) := by
  classical
  let P := (Finset.Icc 1 ⌊S⌋₊).filter IsPrimePow
  have hS0 : 0 < S := zero_lt_one.trans_le hS
  have hmem (n : ℕ) (hn : n ∈ A) (q : ℕ) (hq : IsPrimePow q) (hqn : q ∣ n) : q ∈ P := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hq.pos, (Nat.le_floor_iff hS0.le).mpr (hSmooth n hn q hq hqn)⟩, hq⟩
  have hdvd : A.lcm id ∣ ∏ q ∈ P, q := by
    apply Finset.lcm_dvd
    intro n hn
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    by_cases hk : k = 0
    · simp [hk]
    · exact Finset.dvd_prod_of_mem id (hmem n hn (p ^ k) (IsPrimePow.pow hp.isPrimePow hk) hpk)
  have hprodpos : 0 < ∏ q ∈ P, q := Finset.prod_pos
    (fun q hq => (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1)
  have hQle : ((A.lcm id : ℕ) : ℝ) ≤ ((∏ q ∈ P, q : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hprodpos hdvd
  have hPcard : (P.card : ℝ) ≤ S := by
    have hh : P.card ≤ ⌊S⌋₊ := by
      simpa using Finset.card_le_card (Finset.filter_subset IsPrimePow (Finset.Icc 1 ⌊S⌋₊))
    exact (by exact_mod_cast hh : (P.card : ℝ) ≤ ⌊S⌋₊).trans (Nat.floor_le hS0.le)
  apply hQle.trans
  calc
    _ = ∏ q ∈ P, (q : ℝ) := by simp only [Nat.cast_prod]
    _ ≤ ∏ _q ∈ P, Real.exp (Real.log S) := by
      apply Finset.prod_le_prod₀ (fun q hq => Nat.cast_nonneg q)
      intro q hq
      rw [Real.exp_log hS0]
      exact ((Nat.le_floor_iff hS0.le).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2)
    _ = Real.exp ((P.card : ℝ) * Real.log S) := by rw [← Real.exp_sum]; simp
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hPcard (Real.log_nonneg hS))

theorem tendsto_log_times_smooth_factor (a : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => Real.log N * Real.exp (-a * (Real.log N) ^ (4 / 5 : ℝ))) atTop (𝓝 0) := by
  have hroot : Tendsto (fun N : ℕ => (Real.log N) ^ (4 / 5 : ℝ)) atTop atTop := by
    simpa only [Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp tendsto_log_coe_at_top
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5 / 4) a ha).comp hroot
  apply hlim.congr'
  filter_upwards with N
  have hp : ((Real.log N) ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) = Real.log N := by
    rw [← Real.rpow_mul (log_nat_nonneg N)]
    norm_num
  simp only [Function.comp_def, hp]

theorem tendsto_smooth_lcm_log_ratio (A : ℕ → Finset ℕ)
    (hPos : ∀ N n, n ∈ A N → 0 < n) (a : ℝ) (ha : 0 < a)
    (hSmooth : ∀ N n, n ∈ A N → PrimePowerSmooth (smoothCutoff a N) n) :
    Tendsto (fun N => Real.log ((A N).lcm id : ℕ) / N) atTop (𝓝 0) := by
  have hQpos (N : ℕ) : (0 : ℝ) < (A N).lcm id := by
    exact_mod_cast Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun n hn => (hPos N n hn).ne'))
  apply squeeze_zero' ?_ ?_ (tendsto_log_times_smooth_factor a ha)
  · exact Filter.Eventually.of_forall (fun N => div_nonneg (Real.log_nonneg (by
      exact_mod_cast (show 1 ≤ (A N).lcm id by exact_mod_cast hQpos N))) (Nat.cast_nonneg N))
  · filter_upwards [eventually_gt_atTop (0 : ℕ),
      (tendsto_smoothCutoff a).eventually (eventually_ge_atTop (1 : ℝ))] with N hN hS
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hS0 := smoothCutoff_pos a hN
    have hBound := smooth_lcm_le_exp (A N) (smoothCutoff a N) hS (hSmooth N)
    have hlogQ := Real.log_le_log (hQpos N) hBound
    rw [Real.log_exp] at hlogQ
    have hlogS : Real.log (smoothCutoff a N) ≤ Real.log N :=
      Real.log_le_log hS0 (smoothCutoff_le a ha.le N)
    calc
      _ ≤ (smoothCutoff a N * Real.log (smoothCutoff a N)) / N :=
        div_le_div_of_nonneg_right hlogQ hNR.le
      _ ≤ (smoothCutoff a N * Real.log N) / N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogS hS0.le) hNR.le
      _ = _ := by unfold smoothCutoff; field_simp [hNR.ne']

theorem eventually_smoothCutoff_ge_rpow (a ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (1 - ε) ≤ smoothCutoff a N := by
  have hratio := (tendsto_log_smoothCutoff_ratio a).eventually
    (Ioi_mem_nhds (by linarith : 1 - ε < 1))
  filter_upwards [hratio, eventually_gt_atTop (1 : ℕ)] with N hR hN
  have hNR : (1 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 < Real.log N := Real.log_pos hNR
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hNR
  have hS0 := smoothCutoff_pos a (Nat.zero_lt_of_lt hN)
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hN0 _) hS0).mp
  rw [Real.log_rpow hN0]
  exact ((lt_div_iff₀ hlog).mp hR).le

theorem eventually_smooth_lcm_fourier_growth (A : ℕ → Finset ℕ)
    (hPos : ∀ N n, n ∈ A N → 0 < n) (a : ℝ) (ha : 0 < a)
    (hSmooth : ∀ N n, n ∈ A N → PrimePowerSmooth (smoothCutoff a N) n)
    (m : ℝ) (hm : 0 < m) :
    ∀ᶠ N : ℕ in atTop,
      (((A N).lcm id : ℕ) : ℝ) ≤ Real.exp (((m * N) ^ 2 / N) / 4) ∧
        Real.log 4 < ((m * N) ^ 2 / N) / 4 := by
  have hC : 0 < m ^ 2 / 4 := by positivity
  have hlog := (tendsto_smooth_lcm_log_ratio A hPos a ha hSmooth).eventually (Iio_mem_nhds hC)
  have hsize : ∀ᶠ N : ℕ in atTop, Real.log 4 < (m ^ 2 / 4) * N :=
    ((tendsto_const_mul_atTop_of_pos hC).mpr tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (Real.log 4))
  filter_upwards [hlog, hsize, eventually_gt_atTop (0 : ℕ)] with N hLog hSize hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hQpos : (0 : ℝ) < (A N).lcm id := by
    exact_mod_cast Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun n hn => (hPos N n hn).ne'))
  have heq : ((m * N) ^ 2 / (N : ℝ)) / 4 = (m ^ 2 / 4) * N := by
    field_simp [hNR.ne']
  rw [heq]
  exact ⟨(Real.log_le_iff_le_exp hQpos).mp ((div_lt_iff₀ hNR).mp hLog).le, hSize⟩

noncomputable def coprimePrefix (D N : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (1 + N)).filter (fun n => D.Coprime n)

theorem coprime_complete_blocks (D k : ℕ) :
    ((Finset.Ico 1 (1 + k * D)).filter (fun n => D.Coprime n)).card = k * D.totient := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : 1 + (k + 1) * D = (1 + k * D) + D := by ring
    have hu : Finset.Ico 1 ((1 + k * D) + D) =
        Finset.Ico 1 (1 + k * D) ∪ Finset.Ico (1 + k * D) ((1 + k * D) + D) := by
      exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hd : Disjoint
        ((Finset.Ico 1 (1 + k * D)).filter (fun n => D.Coprime n))
        ((Finset.Ico (1 + k * D) ((1 + k * D) + D)).filter (fun n => D.Coprime n)) := by
      apply Finset.disjoint_left.mpr
      intro n hleft hright
      have hl := (Finset.mem_Ico.mp (Finset.mem_filter.mp hleft).1).2
      have hr := (Finset.mem_Ico.mp (Finset.mem_filter.mp hright).1).1
      exact (not_lt_of_ge hr) hl
    rw [heq, hu, Finset.filter_union, Finset.card_union_of_disjoint hd, ih,
      Nat.filter_coprime_Ico_eq_totient]
    ring

theorem coprimePrefix_card_bounds (D N : ℕ) (hD : 0 < D) :
    D.totient * (N / D) ≤ (coprimePrefix D N).card ∧
      (coprimePrefix D N).card ≤ D.totient * (N / D + 1) := by
  constructor
  · have hsub : (Finset.Ico 1 (1 + (N / D) * D)).filter (fun n => D.Coprime n) ⊆
        coprimePrefix D N := by
      apply Finset.filter_subset_filter
      apply Finset.Ico_subset_Ico le_rfl
      exact Nat.add_le_add_left (Nat.div_mul_le_self N D) 1
    have hh := Finset.card_le_card hsub
    rw [coprime_complete_blocks] at hh
    simpa only [mul_comm] using hh
  · exact Nat.Ico_filter_coprime_le 1 N hD.ne'

theorem coprimePrefix_card_error (D N : ℕ) (hD : 0 < D) :
    |((coprimePrefix D N).card : ℝ) - coprimeDensity D * N| ≤ D.totient := by
  have hb := coprimePrefix_card_bounds D N hD
  have hlo : (D.totient : ℝ) * (N / D : ℕ) ≤ (coprimePrefix D N).card := by exact_mod_cast hb.1
  have hhi : ((coprimePrefix D N).card : ℝ) ≤ (D.totient : ℝ) * ((N / D : ℕ) + 1) := by
    exact_mod_cast hb.2
  have hfloor : ((N / D : ℕ) : ℝ) ≤ (N : ℝ) / D := Nat.cast_div_le
  have hfloorUpper : (N : ℝ) / D < ((N / D : ℕ) : ℝ) + 1 := by
    simpa only [Nat.floor_div_eq_div] using Nat.lt_floor_add_one ((N : ℝ) / D)
  have hφ : (0 : ℝ) ≤ D.totient := Nat.cast_nonneg _
  have hmlo := mul_le_mul_of_nonneg_left hfloor hφ
  have hmhi := mul_le_mul_of_nonneg_left hfloorUpper.le hφ
  have heq : coprimeDensity D * N = (D.totient : ℝ) * ((N : ℝ) / D) := by
    unfold coprimeDensity
    ring
  rw [heq, abs_le]
  constructor <;> nlinarith

theorem tendsto_coprimePrefix_density (D : ℕ) (hD : 0 < D) :
    Tendsto (fun N : ℕ => (coprimePrefix D N).card / (N : ℝ)) atTop (𝓝 (coprimeDensity D)) := by
  have hlim : Tendsto (fun N : ℕ => (D.totient : ℝ) / N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
      (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul (D.totient : ℝ))
  have herror : Tendsto (fun N : ℕ => (coprimePrefix D N).card / (N : ℝ) - coprimeDensity D)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have heq : (coprimePrefix D N).card / (N : ℝ) - coprimeDensity D =
        ((coprimePrefix D N).card - coprimeDensity D * N) / N := by
      field_simp [hNR.ne']
    rw [Real.norm_eq_abs, heq, abs_div, abs_of_pos hNR]
    exact div_le_div_of_nonneg_right (coprimePrefix_card_error D N hD) hNR.le
  simpa only [zero_add, sub_add_cancel] using herror.add_const (coprimeDensity D)

theorem coprimePrefix_eq_filter_Icc (D N : ℕ) :
    coprimePrefix D N = (Finset.Icc 1 N).filter (fun n => D.Coprime n) := by
  unfold coprimePrefix
  congr 1
  ext n
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

theorem sum_range_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    (∑ i ∈ Finset.range N, f (i + 1)) = ∑ n ∈ Finset.Icc 1 N, f n := by
  apply Finset.sum_bij (fun i _ => i + 1)
  · intro i hi
    have hh := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i hi j hj heq
    omega
  · intro n hn
    have hh := Finset.mem_Icc.mp hn
    exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rfl

noncomputable def coprimeCenteredWeight (D n : ℕ) : ℝ :=
  (if D.Coprime n then 1 else 0) - coprimeDensity D

theorem coprimeCenteredWeight_prefix (D N : ℕ) :
    (∑ i ∈ Finset.range N, coprimeCenteredWeight D (i + 1)) =
      (coprimePrefix D N).card - coprimeDensity D * (N : ℝ) := by
  rw [sum_range_succ_eq_sum_Icc]
  simp only [coprimeCenteredWeight, Finset.sum_sub_distrib]
  rw [Finset.sum_boole, ← coprimePrefix_eq_filter_Icc]
  simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  rw [Nat.add_sub_cancel]
  ring

theorem coprime_weighted_correction (D N : ℕ) :
    (reciprocalSum (coprimePrefix D N) : ℝ) -
        coprimeDensity D * (reciprocalSum (Finset.Icc 1 N) : ℝ) =
      ∑ i ∈ Finset.range N, ((1 : ℝ) / (i + 1 : ℕ)) * coprimeCenteredWeight D (i + 1) := by
  symm
  rw [sum_range_succ_eq_sum_Icc (fun n : ℕ => ((1 : ℝ) / n) * coprimeCenteredWeight D n) N]
  rw [reciprocalSum_real, reciprocalSum_real, coprimePrefix_eq_filter_Icc, Finset.sum_filter,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  unfold coprimeCenteredWeight
  split_ifs <;> ring

theorem exists_coprime_harmonic_correction_limit (D : ℕ) (hD : 0 < D) :
    ∃ L : ℝ, Tendsto (fun N : ℕ =>
      (reciprocalSum (coprimePrefix D N) : ℝ) -
        coprimeDensity D * (reciprocalSum (Finset.Icc 1 N) : ℝ)) atTop (𝓝 L) := by
  let f := fun i : ℕ => (1 : ℝ) / (i + 1 : ℕ)
  let z := fun i : ℕ => coprimeCenteredWeight D (i + 1)
  have hAnti : Antitone f := by
    intro i j hij
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.succ_le_succ hij
  have hf0 : Tendsto f atTop (𝓝 0) := by
    simpa only [f, one_div, Function.comp_def, Pi.inv_def] using
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).inv_tendsto_atTop
  have hBound : ∀ N, ‖∑ i ∈ Finset.range N, z i‖ ≤ (D.totient : ℝ) := by
    intro N
    rw [show z = (fun i => coprimeCenteredWeight D (i + 1)) from rfl,
      coprimeCenteredWeight_prefix, Real.norm_eq_abs]
    exact coprimePrefix_card_error D N hD
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
    (hAnti.cauchySeq_series_mul_of_tendsto_zero_of_bounded hf0 hBound)
  refine ⟨L, ?_⟩
  simpa only [coprime_weighted_correction, f, z, smul_eq_mul] using hL

theorem exists_coprime_reciprocal_log_limit (D : ℕ) (hD : 0 < D) :
    ∃ L : ℝ, Tendsto (fun N : ℕ =>
      (reciprocalSum (coprimePrefix D N) : ℝ) - coprimeDensity D * Real.log N) atTop (𝓝 L) := by
  obtain ⟨L, hL⟩ := exists_coprime_harmonic_correction_limit D hD
  have hH : Tendsto (fun N : ℕ =>
      (reciprocalSum (Finset.Icc 1 N) : ℝ) - Real.log N) atTop (𝓝 euler_mascheroni) := by
    simpa only [reciprocalSum_real, one_div] using harmonic_series_limit
  have hlim := hL.add (hH.const_mul (coprimeDensity D))
  refine ⟨L + coprimeDensity D * euler_mascheroni, ?_⟩
  apply hlim.congr'
  filter_upwards with N using by ring

noncomputable def coprimeWindow (D : ℕ) (c : ℝ) (N : ℕ) : Finset ℕ :=
  coprimePrefix D N \ coprimePrefix D ⌊c * N⌋₊

theorem coprimePrefix_mono (D : ℕ) {M N : ℕ} (hMN : M ≤ N) :
    coprimePrefix D M ⊆ coprimePrefix D N := by
  rw [coprimePrefix_eq_filter_Icc, coprimePrefix_eq_filter_Icc]
  exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl hMN)

theorem floor_scaled_le (c : ℝ) (hc : c ≤ 1) (N : ℕ) : ⌊c * N⌋₊ ≤ N := by
  apply Nat.floor_le_of_le
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N)

theorem coprimeWindow_card (D : ℕ) (c : ℝ) (hc : c ≤ 1) (N : ℕ) :
    ((coprimeWindow D c N).card : ℝ) =
      (coprimePrefix D N).card - (coprimePrefix D ⌊c * N⌋₊).card := by
  have hSub := coprimePrefix_mono D (floor_scaled_le c hc N)
  have hh : (coprimeWindow D c N).card + (coprimePrefix D ⌊c * N⌋₊).card =
      (coprimePrefix D N).card := by
    simpa [coprimeWindow] using
      (Finset.sum_sdiff hSub (f := fun _ : ℕ => (1 : ℕ)))
  have hhR : ((coprimeWindow D c N).card : ℝ) + (coprimePrefix D ⌊c * N⌋₊).card =
      (coprimePrefix D N).card := by exact_mod_cast hh
  linarith only [hhR]

theorem coprimeWindow_reciprocal (D : ℕ) (c : ℝ) (hc : c ≤ 1) (N : ℕ) :
    reciprocalSum (coprimeWindow D c N) =
      reciprocalSum (coprimePrefix D N) - reciprocalSum (coprimePrefix D ⌊c * N⌋₊) := by
  have hSub := coprimePrefix_mono D (floor_scaled_le c hc N)
  have hh := Finset.sum_sdiff hSub (f := fun n : ℕ => (n : ℚ)⁻¹)
  change reciprocalSum (coprimeWindow D c N) + reciprocalSum (coprimePrefix D ⌊c * N⌋₊) =
    reciprocalSum (coprimePrefix D N) at hh
  linarith only [hh]

theorem tendsto_floor_scaled (c : ℝ) (hc : 0 < c) :
    Tendsto (fun N : ℕ => ⌊c * N⌋₊) atTop atTop := by
  simpa only [Function.comp_def] using tendsto_nat_floor_atTop.comp
    ((tendsto_const_mul_atTop_of_pos hc).mpr tendsto_natCast_atTop_atTop)

theorem tendsto_floor_scaled_ratio (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun N : ℕ => (⌊c * N⌋₊ : ℝ) / N) atTop (𝓝 c) := by
  simpa only [Function.comp_def] using
    (tendsto_nat_floor_mul_div_atTop hc).comp tendsto_natCast_atTop_atTop

theorem tendsto_coprimeWindow_density (D : ℕ) (hD : 0 < D) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    Tendsto (fun N : ℕ => (coprimeWindow D c N).card / (N : ℝ))
      atTop (𝓝 (coprimeDensity D * (1 - c))) := by
  have hFloor := tendsto_floor_scaled c hc
  have hFloorRatio := tendsto_floor_scaled_ratio c hc.le
  have hProduct := ((tendsto_coprimePrefix_density D hD).comp hFloor).mul hFloorRatio
  have hLower : Tendsto (fun N : ℕ => (coprimePrefix D ⌊c * N⌋₊).card / (N : ℝ))
      atTop (𝓝 (coprimeDensity D * c)) := by
    apply hProduct.congr'
    filter_upwards [hFloor.eventually (eventually_gt_atTop (0 : ℕ)),
      eventually_gt_atTop (0 : ℕ)] with N hF hN
    have hFR : (⌊c * N⌋₊ : ℝ) ≠ 0 := by exact_mod_cast hF.ne'
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    dsimp only [Function.comp_def]
    field_simp [hFR, hNR]
  have hlim := (tendsto_coprimePrefix_density D hD).sub hLower
  rw [show coprimeDensity D - coprimeDensity D * c = coprimeDensity D * (1 - c) by ring] at hlim
  apply hlim.congr'
  filter_upwards with N using by rw [coprimeWindow_card D c hc1 N]; ring

theorem tendsto_scaled_log_difference (c : ℝ) (hc : 0 < c) :
    Tendsto (fun N : ℕ => Real.log N - Real.log (⌊c * N⌋₊ : ℝ)) atTop (𝓝 (-Real.log c)) := by
  have hFloor := tendsto_floor_scaled c hc
  have hlim := ((Real.continuousAt_log hc.ne').tendsto.comp (tendsto_floor_scaled_ratio c hc.le)).neg
  apply hlim.congr'
  filter_upwards [hFloor.eventually (eventually_gt_atTop (0 : ℕ)),
      eventually_gt_atTop (0 : ℕ)] with N hF hN
  have hFR : (⌊c * N⌋₊ : ℝ) ≠ 0 := by exact_mod_cast hF.ne'
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  dsimp only [Function.comp_def]
  rw [Real.log_div hFR hNR]
  ring

theorem tendsto_coprimeWindow_reciprocal (D : ℕ) (hD : 0 < D) (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    Tendsto (fun N : ℕ => (reciprocalSum (coprimeWindow D c N) : ℝ))
      atTop (𝓝 (coprimeDensity D * Real.log (1 / c))) := by
  obtain ⟨L, hL⟩ := exists_coprime_reciprocal_log_limit D hD
  have hDifference := hL.sub (hL.comp (tendsto_floor_scaled c hc))
  simp only [sub_self] at hDifference
  have hError : Tendsto (fun N : ℕ => (reciprocalSum (coprimeWindow D c N) : ℝ) -
      coprimeDensity D * (Real.log N - Real.log (⌊c * N⌋₊ : ℝ))) atTop (𝓝 0) := by
    apply hDifference.congr'
    filter_upwards with N
    rw [coprimeWindow_reciprocal D c hc1 N, Rat.cast_sub]
    dsimp only [Function.comp_def]
    ring
  have hlim := hError.add ((tendsto_scaled_log_difference c hc).const_mul (coprimeDensity D))
  simp only [zero_add] at hlim
  rw [one_div, Real.log_inv]
  apply hlim.congr'
  filter_upwards with N using by ring

theorem mem_coprimeWindow_iff (D : ℕ) (c : ℝ) (hc : 0 ≤ c) (N n : ℕ) :
    n ∈ coprimeWindow D c N ↔ 1 ≤ n ∧ n ≤ N ∧ D.Coprime n ∧ c * N < (n : ℝ) := by
  rw [coprimeWindow, Finset.mem_sdiff, coprimePrefix_eq_filter_Icc, coprimePrefix_eq_filter_Icc]
  simp only [Finset.mem_filter, Finset.mem_Icc]
  have hcN : 0 ≤ c * (N : ℝ) := mul_nonneg hc (Nat.cast_nonneg N)
  constructor
  · rintro ⟨⟨⟨hn1, hnN⟩, hcop⟩, hnot⟩
    refine ⟨hn1, hnN, hcop, lt_of_not_ge ?_⟩
    intro hnlow
    exact hnot ⟨⟨hn1, (Nat.le_floor_iff hcN).mpr hnlow⟩, hcop⟩
  · rintro ⟨hn1, hnN, hcop, hnlow⟩
    refine ⟨⟨⟨hn1, hnN⟩, hcop⟩, ?_⟩
    rintro ⟨⟨_hn1, hnfloor⟩, _hcop⟩
    exact (not_le_of_gt hnlow) ((Nat.le_floor_iff hcN).mp hnfloor)

theorem nat_cast_sub_lower (u v : ℕ) : (u : ℝ) - v ≤ ((u - v : ℕ) : ℝ) := by
  by_cases h : v ≤ u
  · rw [Nat.cast_sub h]
  · have h' : u ≤ v := (lt_of_not_ge h).le
    rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero]
    exact sub_nonpos.mpr (by exact_mod_cast h')
theorem coprimeWindow_divisor_card_lower (D q : ℕ) (hD : 0 < D) (hq : 0 < q)
    (hcop : q.Coprime D) (c : ℝ) (hc : 0 ≤ c) (N : ℕ) :
    ((1 - c) / ((q : ℝ) * D)) * N - 2 ≤
      (((coprimeWindow D c N).filter (fun n => q ∣ n)).card : ℝ) := by
  classical
  let T := q * D
  let M := N / T
  let L := ⌊c * N / (T : ℝ)⌋₊
  let K := Finset.Icc (L + 1) (M - 1)
  have hT : 0 < T := Nat.mul_pos hq hD
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hqT : q ≤ T := by
    dsimp [T]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left q hD
  have hinj : Function.Injective (fun k : ℕ => T * k + q) := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_left hT (Nat.add_right_cancel hij)
  have hImage : K.image (fun k => T * k + q) ⊆
      (coprimeWindow D c N).filter (fun n => q ∣ n) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    have hkI := Finset.mem_Icc.mp hk
    have hkplus : k + 1 ≤ M := by omega
    have hTop : T * (k + 1) ≤ N := by
      have hh := Nat.mul_le_mul_left T hkplus
      have hdiv : T * M ≤ N := by simpa only [M, mul_comm] using Nat.div_mul_le_self N T
      exact hh.trans hdiv
    have hnTop : T * k + q ≤ N := by
      calc
        _ ≤ T * k + T := Nat.add_le_add_left hqT _
        _ = T * (k + 1) := by ring
        _ ≤ _ := hTop
    have hFloor : c * (N : ℝ) / T < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    have hkR : (L : ℝ) + 1 ≤ k := by exact_mod_cast hkI.1
    have hnLow : c * N < ((T * k + q : ℕ) : ℝ) := by
      have hh := (div_lt_iff₀ hTR).mp (hFloor.trans_le hkR)
      push_cast
      nlinarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg q]
    have hform : T * k + q = q * (D * k + 1) := by dsimp [T]; ring
    have hDc : D.Coprime (D * k + 1) := by simp [Nat.coprime_mul_left_add_right]
    have hnCop : D.Coprime (T * k + q) := by
      rw [hform]
      exact Nat.Coprime.mul_right hcop.symm hDc
    apply Finset.mem_filter.mpr
    refine ⟨(mem_coprimeWindow_iff D c hc N _).mpr ⟨by omega, hnTop, hnCop, hnLow⟩, ?_⟩
    exact ⟨D * k + 1, hform⟩
  have hCardNat := Finset.card_le_card hImage
  rw [Finset.card_image_of_injective K hinj] at hCardNat
  have hCard : (K.card : ℝ) ≤ ((coprimeWindow D c N).filter (fun n => q ∣ n)).card := by
    exact_mod_cast hCardNat
  have hKLower : (M : ℝ) - L - 1 ≤ K.card := by
    have h1 := nat_cast_sub_lower ((M - 1) + 1) (L + 1)
    have h2 := nat_cast_sub_lower M 1
    simp only [Nat.cast_add, Nat.cast_one] at h1 h2
    dsimp [K]
    rw [Nat.card_Icc]
    linarith
  have hMLower : (N : ℝ) / T - 1 ≤ M := by
    have hh := Nat.lt_floor_add_one ((N : ℝ) / T)
    rw [Nat.floor_div_eq_div] at hh
    dsimp [M]
    linarith
  have hLUpper : (L : ℝ) ≤ c * N / T := Nat.floor_le
    (div_nonneg (mul_nonneg hc (Nat.cast_nonneg N)) hTR.le)
  have hResult : ((1 - c) / (T : ℝ)) * N - 2 ≤
      (((coprimeWindow D c N).filter (fun n => q ∣ n)).card : ℝ) := by
    calc
      _ = (N : ℝ) / T - 1 - c * N / T - 1 := by ring
      _ ≤ (M : ℝ) - L - 1 := by linarith only [hMLower, hLUpper]
      _ ≤ (K.card : ℝ) := hKLower
      _ ≤ _ := hCard
  simpa only [T, Nat.cast_mul] using hResult

theorem coprimeWindow_subset (D : ℕ) (c : ℝ) (N : ℕ) :
    coprimeWindow D c N ⊆ Finset.Icc 1 N := by
  exact Finset.sdiff_subset.trans (by rw [coprimePrefix_eq_filter_Icc]; exact Finset.filter_subset _ _)

theorem coprimeWindow_divisor_mass_positive (D q : ℕ) (hD : 0 < D) (hq : 0 < q)
    (hcop : q.Coprime D) (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      δ ≤ (reciprocalSum ((coprimeWindow D c N).filter (fun n => q ∣ n)) : ℝ) := by
  let α := (1 - c) / ((q : ℝ) * D)
  have hα : 0 < α := by
    dsimp [α]
    exact div_pos (sub_pos.mpr hc1) (mul_pos (by exact_mod_cast hq) (by exact_mod_cast hD))
  have hlim : Tendsto (fun N : ℕ => (2 : ℝ) / N) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
      (tendsto_natCast_atTop_atTop.inv_tendsto_atTop.const_mul (2 : ℝ))
  have hSmall := hlim.eventually (Iio_mem_nhds (half_pos hα))
  refine ⟨α / 2, half_pos hα, ?_⟩
  filter_upwards [hSmall, eventually_gt_atTop (0 : ℕ)] with N hNsmall hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hSmallMul := (div_lt_iff₀ hNR).mp hNsmall
  have hLow : α * N - 2 ≤ (((coprimeWindow D c N).filter (fun n => q ∣ n)).card : ℝ) :=
    coprimeWindow_divisor_card_lower D q hD hq hcop c hc N
  have hHigh := card_le_N_mul_reciprocalSum
    ((Finset.filter_subset (fun n => q ∣ n) (coprimeWindow D c N)).trans (coprimeWindow_subset D c N))
  apply (mul_le_mul_iff_left₀ hNR).mp
  nlinarith only [hLow, hHigh, hSmallMul]

theorem eventually_denominator_dvd_cleaned_lcm_of_lower_bounds
    (A F : ℕ → Finset ℕ) (b : ℕ) (hb : 0 < b) (hSub : ∀ N, F N ⊆ A N)
    (hLocal : ∀ q : ℕ, IsPrimePow q → q ∣ b → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop,
      δ ≤ (reciprocalSum ((A N).filter (fun n => q ∣ n)) : ℝ))
    (hLoss : Tendsto (fun N =>
      (reciprocalSum (A N) : ℝ) - (reciprocalSum (F N) : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ N : ℕ in atTop, b ∣ (F N).lcm id := by
  classical
  let S := b.divisors.filter IsPrimePow
  have hClasses : ∀ q ∈ S, ∀ᶠ N : ℕ in atTop, ∃ n ∈ F N, q ∣ n := by
    intro q hq
    have hh := Finset.mem_filter.mp hq
    obtain ⟨δ, hδ, hLower⟩ := hLocal q hh.2 (Nat.mem_divisors.mp hh.1).1
    have hSmall := hLoss.eventually (Iio_mem_nhds hδ)
    filter_upwards [hLower, hSmall] with N hNlow hNsmall
    exact divisor_class_survives_small_loss (A N) (F N) q (hSub N) (hNsmall.trans_le hNlow)
  have hAll := (Filter.eventually_all_finset S).mpr hClasses
  filter_upwards [hAll] with N hN
  apply divisor_dvd_lcm_of_primePower_classes b (F N)
  intro q hqpp hqb
  exact hN q (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hqb, hb.ne'⟩, hqpp⟩)

theorem exists_regular_coprimeWindow (D : ℕ) (hD : 0 < D) (c : ℝ) (hc : 0 < c) (hc1 : c < 1)
    (a : ℝ) (ha : 0 ≤ a) (b : ℕ) (hb : 0 < b) (hbD : b.Coprime D) :
    ∃ F : ℕ → Finset ℕ, (∀ N, F N ⊆ coprimeWindow D c N) ∧
      (∀ N n, n ∈ F N → PrimePowerSmooth (smoothCutoff a N) n) ∧
      (∀ N n, n ∈ F N → (primePowerMultiplicity N n : ℝ) ≤ (Real.log (Real.log N)) ^ 2) ∧
      (∀ N q, IsPrimePow q → (∃ n ∈ F N, q ∣ n) →
        ((Real.log (Real.log N)) ^ 2)⁻¹ ≤
          (q : ℝ) * (reciprocalSum ((F N).filter (fun n => q ∣ n)) : ℝ)) ∧
      Tendsto (fun N => (reciprocalSum (F N) : ℝ))
        atTop (𝓝 (coprimeDensity D * Real.log (1 / c))) ∧
      Tendsto (fun N => (F N).card / (N : ℝ)) atTop (𝓝 (coprimeDensity D * (1 - c))) ∧
      (∀ᶠ N : ℕ in atTop, b ∣ (F N).lcm id) := by
  let A := fun N => coprimeWindow D c N
  have hA : ∀ N, A N ⊆ Finset.Icc 1 N := coprimeWindow_subset D c
  have hmin : ∀ᶠ N : ℕ in atTop, ∀ n ∈ A N, c * N ≤ (n : ℝ) := by
    apply Filter.Eventually.of_forall
    intro N n hn
    exact ((mem_coprimeWindow_iff D c hc.le N n).mp hn).2.2.2.le
  obtain ⟨F, hSub, hSmooth, hMultiplicity, hRich, hLoss⟩ :=
    exists_regular_cleaning_sequence A hA c hc hmin a ha
  refine ⟨F, hSub, hSmooth, hMultiplicity, hRich, ?_, ?_, ?_⟩
  · exact cleaning_preserves_reciprocal_limit A F _
      (tendsto_coprimeWindow_reciprocal D hD c hc hc1.le) hLoss
  · exact cleaning_preserves_card_density A F _ hA hSub
      (tendsto_coprimeWindow_density D hD c hc hc1.le) hLoss
  · apply eventually_denominator_dvd_cleaned_lcm_of_lower_bounds A F b hb hSub ?_ hLoss
    intro q hqpp hqb
    exact coprimeWindow_divisor_mass_positive D q hD hqpp.pos
      (Nat.Coprime.of_dvd_left hqb hbD) c hc.le hc1

theorem sum_powerset_truncated_apply_card {ι M : Type*} [AddCommMonoid M]
    (P : Finset ι) (K : ℕ) (f : ℕ → M) :
    (∑ B ∈ P.powerset.filter (fun B => B.card ≤ K), f B.card) =
      ∑ j ∈ Finset.range (K + 1), P.card.choose j • f j := by
  classical
  trans ∑ j ∈ Finset.range (K + 1),
    ∑ B ∈ (P.powerset.filter (fun B => B.card ≤ K)).filter (fun B => B.card = j), f B.card
  · refine (Finset.sum_fiberwise_of_maps_to ?_ _).symm
    intro B hB
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hB).2)
  · apply Finset.sum_congr rfl
    intro j hj
    have hjK : j ≤ K := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hsets : (P.powerset.filter (fun B => B.card ≤ K)).filter (fun B => B.card = j) =
        P.powersetCard j := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hBP, _hBK⟩, hBj⟩
        exact ⟨hBP, hBj⟩
      · rintro ⟨hBP, hBj⟩
        exact ⟨⟨hBP, hBj.symm ▸ hjK⟩, hBj⟩
    rw [hsets, ← Finset.card_powersetCard, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro B hB
    rw [(Finset.mem_powersetCard.mp hB).2]

theorem bonferroni_even_truncation_int {ι : Type*} (P : Finset ι) (k : ℕ) :
    (if P = ∅ then (1 : ℤ) else 0) ≤
      ∑ B ∈ P.powerset.filter (fun B => B.card ≤ 2 * k), (-1 : ℤ) ^ B.card := by
  classical
  by_cases hP : P = ∅
  · subst P
    rw [Finset.sum_filter]
    simp
  · rw [ite_eq_right hP, sum_powerset_truncated_apply_card]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hP))
    rw [hn]
    simp only [nsmul_eq_mul]
    have hsum : (∑ j ∈ Finset.range (2 * k + 1), ((n + 1).choose j : ℤ) * (-1) ^ j) =
        (n.choose (2 * k) : ℤ) := by
      calc
        _ = ∑ j ∈ Finset.range (2 * k + 1), (-1 : ℤ) ^ j * (n + 1).choose j := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = (-1 : ℤ) ^ (2 * k) * n.choose (2 * k) := Int.alternating_sum_range_choose_eq_choose
        _ = _ := by simp only [pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hsum]
    positivity

theorem bonferroni_even_upper {ι : Type*} (P : Finset ι) (E : ι → Prop) (k : ℕ) :
    (if ∀ i ∈ P, ¬ E i then (1 : ℝ) else 0) ≤
      ∑ B ∈ P.powerset.filter (fun B => B.card ≤ 2 * k),
        (-1 : ℝ) ^ B.card * (if ∀ i ∈ B, E i then 1 else 0) := by
  classical
  let D := P.filter E
  have hEmpty : D = ∅ ↔ ∀ i ∈ P, ¬ E i := Finset.filter_eq_empty_iff
  have hsets : D.powerset.filter (fun B => B.card ≤ 2 * k) =
      (P.powerset.filter (fun B => B.card ≤ 2 * k)).filter (fun B => ∀ i ∈ B, E i) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hBD, hcard⟩
      refine ⟨⟨fun i hi => (Finset.mem_filter.mp (hBD hi)).1, hcard⟩, ?_⟩
      intro i hi
      exact (Finset.mem_filter.mp (hBD hi)).2
    · rintro ⟨⟨hBP, hcard⟩, hBE⟩
      exact ⟨fun i hi => Finset.mem_filter.mpr ⟨hBP hi, hBE i hi⟩, hcard⟩
  have hReal : (if D = ∅ then (1 : ℝ) else 0) ≤
      ∑ B ∈ D.powerset.filter (fun B => B.card ≤ 2 * k), (-1 : ℝ) ^ B.card := by
    exact_mod_cast bonferroni_even_truncation_int D k
  simp only [hEmpty, hsets, Finset.sum_filter] at hReal
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_filter] using hReal

theorem bonferroni_count_upper {ι : Type*} (A : Finset ℕ) (P : Finset ι)
    (E : ι → ℕ → Prop) (k : ℕ) :
    ((A.filter (fun n => ∀ i ∈ P, ¬ E i n)).card : ℝ) ≤
      ∑ B ∈ P.powerset.filter (fun B => B.card ≤ 2 * k),
        (-1 : ℝ) ^ B.card * ((A.filter (fun n => ∀ i ∈ B, E i n)).card : ℝ) := by
  classical
  rw [Finset.natCast_card_filter]
  calc
    _ ≤ ∑ n ∈ A, ∑ B ∈ P.powerset.filter (fun B => B.card ≤ 2 * k),
        (-1 : ℝ) ^ B.card * (if ∀ i ∈ B, E i n then 1 else 0) :=
      Finset.sum_le_sum (fun n hn => bonferroni_even_upper P (fun i => E i n) k)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro B hB
      rw [← Finset.mul_sum, Finset.sum_boole]

theorem powerset_weight_tail_bound {ι : Type*} (P : Finset ι) (u : ι → ℝ) (K : ℕ)
    (hu : ∀ i ∈ P, 0 ≤ u i) :
    (∑ B ∈ P.powerset.filter (fun B => K < B.card), ∏ i ∈ B, u i) ≤
      Real.exp (2 * ∑ i ∈ P, u i) / (2 : ℝ) ^ K := by
  classical
  have hpow : (0 : ℝ) < 2 ^ K := by positivity
  apply (le_div_iff₀ hpow).mpr
  calc
    _ = ∑ B ∈ P.powerset.filter (fun B => K < B.card), (∏ i ∈ B, u i) * (2 : ℝ) ^ K :=
      Finset.sum_mul _ _ _
    _ ≤ ∑ B ∈ P.powerset.filter (fun B => K < B.card), ∏ i ∈ B, 2 * u i := by
      apply Finset.sum_le_sum
      intro B hB
      have hBP := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
      have hKB := (Finset.mem_filter.mp hB).2.le
      have hnonneg : 0 ≤ ∏ i ∈ B, u i := Finset.prod_nonneg (fun i hi => hu i (hBP hi))
      have hscale : (2 : ℝ) ^ K ≤ 2 ^ B.card := pow_le_pow_right₀ (by norm_num) hKB
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hscale hnonneg
    _ ≤ ∑ B ∈ P.powerset, ∏ i ∈ B, 2 * u i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro B hB hBnot
      have hBP := Finset.mem_powerset.mp hB
      exact Finset.prod_nonneg (fun i hi => mul_nonneg (by norm_num) (hu i (hBP hi)))
    _ = ∏ i ∈ P, (1 + 2 * u i) := (Finset.prod_one_add P).symm
    _ ≤ ∏ i ∈ P, Real.exp (2 * u i) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        have hh := hu i hi
        positivity
      · intro i hi
        simpa only [add_comm] using Real.add_one_le_exp (2 * u i)
    _ = _ := by rw [← Real.exp_sum, ← Finset.mul_sum]

noncomputable def truncatedEulerProduct {ι : Type*} (P : Finset ι) (u : ι → ℝ) (K : ℕ) : ℝ :=
  ∑ B ∈ P.powerset.filter (fun B => B.card ≤ K), (-1 : ℝ) ^ B.card * ∏ i ∈ B, u i

theorem truncatedEulerProduct_error {ι : Type*} (P : Finset ι) (u : ι → ℝ) (K : ℕ)
    (hu : ∀ i ∈ P, 0 ≤ u i) :
    |truncatedEulerProduct P u K - ∏ i ∈ P, (1 - u i)| ≤
      Real.exp (2 * ∑ i ∈ P, u i) / (2 : ℝ) ^ K := by
  classical
  have hprod : (∏ i ∈ P, (1 - u i)) =
      ∑ B ∈ P.powerset, (-1 : ℝ) ^ B.card * ∏ i ∈ B, u i := by
    simpa only [Finset.prod_const_one, mul_one] using Finset.prod_sub (fun _ => (1 : ℝ)) u P
  have hsplit := Finset.sum_filter_add_sum_filter_not P.powerset
    (fun B => B.card ≤ K) (fun B => (-1 : ℝ) ^ B.card * ∏ i ∈ B, u i)
  simp only [not_le] at hsplit
  have herror : truncatedEulerProduct P u K - ∏ i ∈ P, (1 - u i) =
      -(∑ B ∈ P.powerset.filter (fun B => K < B.card), (-1 : ℝ) ^ B.card * ∏ i ∈ B, u i) := by
    rw [hprod]
    unfold truncatedEulerProduct
    linarith only [hsplit]
  rw [herror, abs_neg]
  calc
    _ ≤ ∑ B ∈ P.powerset.filter (fun B => K < B.card),
        |(-1 : ℝ) ^ B.card * ∏ i ∈ B, u i| := abs_sum_le_sum_abs _ _
    _ = ∑ B ∈ P.powerset.filter (fun B => K < B.card), ∏ i ∈ B, u i := by
      apply Finset.sum_congr rfl
      intro B hB
      have hBP := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
      have hnonneg : 0 ≤ ∏ i ∈ B, u i := Finset.prod_nonneg (fun i hi => hu i (hBP hi))
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hnonneg]
    _ ≤ _ := powerset_weight_tail_bound P u K hu

theorem finite_brun_upper_bound {ι : Type*} (A : Finset ℕ) (P : Finset ι)
    (E : ι → ℕ → Prop) (u : ι → ℝ) (k : ℕ) (X R : ℝ)
    (hX : 0 ≤ X) (hu : ∀ i ∈ P, 0 ≤ u i)
    (hApprox : ∀ B ∈ P.powerset.filter (fun B => B.card ≤ 2 * k),
      |((A.filter (fun n => ∀ i ∈ B, E i n)).card : ℝ) - X * ∏ i ∈ B, u i| ≤ R) :
    ((A.filter (fun n => ∀ i ∈ P, ¬ E i n)).card : ℝ) ≤
      X * (∏ i ∈ P, (1 - u i)) + X * Real.exp (2 * ∑ i ∈ P, u i) / (2 : ℝ) ^ (2 * k) +
        R * (P.powerset.filter (fun B => B.card ≤ 2 * k)).card := by
  classical
  let F := P.powerset.filter (fun B => B.card ≤ 2 * k)
  have hterm : ∀ B ∈ F,
      (-1 : ℝ) ^ B.card * ((A.filter (fun n => ∀ i ∈ B, E i n)).card : ℝ) ≤
        X * ((-1 : ℝ) ^ B.card * ∏ i ∈ B, u i) + R := by
    intro B hB
    have hAbs : |(-1 : ℝ) ^ B.card *
        (((A.filter (fun n => ∀ i ∈ B, E i n)).card : ℝ) - X * ∏ i ∈ B, u i)| ≤ R := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hApprox B hB
    have hUpper := (le_abs_self _).trans hAbs
    nlinarith only [hUpper]
  have hsum : (∑ B ∈ F, (-1 : ℝ) ^ B.card * ((A.filter (fun n => ∀ i ∈ B, E i n)).card : ℝ)) ≤
      X * truncatedEulerProduct P u (2 * k) + R * F.card := by
    calc
      _ ≤ ∑ B ∈ F, (X * ((-1 : ℝ) ^ B.card * ∏ i ∈ B, u i) + R) := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [truncatedEulerProduct, F, mul_comm]
  have hError := (abs_le.mp (truncatedEulerProduct_error P u (2 * k) hu)).2
  have hMain : truncatedEulerProduct P u (2 * k) ≤
      (∏ i ∈ P, (1 - u i)) + Real.exp (2 * ∑ i ∈ P, u i) / (2 : ℝ) ^ (2 * k) := by linarith
  calc
    _ ≤ ∑ B ∈ F, (-1 : ℝ) ^ B.card * ((A.filter (fun n => ∀ i ∈ B, E i n)).card : ℝ) :=
      bonferroni_count_upper A P E k
    _ ≤ X * truncatedEulerProduct P u (2 * k) + R * F.card := hsum
    _ ≤ X * ((∏ i ∈ P, (1 - u i)) + Real.exp (2 * ∑ i ∈ P, u i) / (2 : ℝ) ^ (2 * k)) +
        R * F.card := add_le_add (mul_le_mul_of_nonneg_left hMain hX) le_rfl
    _ = _ := by dsimp [F]; ring

theorem eulerProduct_le_exp_neg_sum {ι : Type*} (P : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ P, u i ≤ 1) :
    (∏ i ∈ P, (1 - u i)) ≤ Real.exp (-(∑ i ∈ P, u i)) := by
  calc
    _ ≤ ∏ i ∈ P, Real.exp (-u i) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        exact sub_nonneg.mpr (hu i hi)
      · intro i hi
        simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-u i)
    _ = _ := by rw [← Real.exp_sum, Finset.sum_neg_distrib]

theorem sieve_prime_product_dvd_iff (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) (n : ℕ) :
    (∏ p ∈ B, p) ∣ n ↔ ∀ p ∈ B, p ∣ n := by
  constructor
  · intro h p hp
    exact dvd_trans (Finset.dvd_prod_of_mem (fun p : ℕ => p) hp) h
  · intro h
    apply Finset.prod_dvd_of_isRelPrime _ h
    intro p hp q hq hpq
    apply Nat.coprime_iff_isRelPrime.mp
    exact (hB p hp).coprime_iff_not_dvd.mpr
      (fun hdiv => hpq ((Nat.prime_dvd_prime_iff_eq (hB p hp) (hB q hq)).mp hdiv))

theorem sieve_prime_product_injective (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun B : Finset ℕ => ∏ p ∈ B, p) (P.powerset : Set (Finset ℕ)) := by
  intro B hB C hC hprod
  have hBP := Finset.mem_powerset.mp hB
  have hCP := Finset.mem_powerset.mp hC
  have hsub : ∀ U V : Finset ℕ, U ⊆ P → V ⊆ P →
      (∏ p ∈ U, p) = (∏ p ∈ V, p) → U ⊆ V := by
    intro U V hUP hVP hUV p hp
    have hdiv : p ∣ ∏ q ∈ V, q := hUV ▸ Finset.dvd_prod_of_mem (fun p : ℕ => p) hp
    obtain ⟨q, hq, hpq⟩ := (Nat.prime_iff.mp (hP p (hUP hp))).dvd_finsetProd_iff
      (fun q : ℕ => q) |>.mp hdiv
    have heq := (Nat.prime_dvd_prime_iff_eq (hP p (hUP hp)) (hP q (hVP hq))).mp hpq
    exact heq ▸ hq
  exact Finset.Subset.antisymm (hsub B C hBP hCP hprod) (hsub C B hCP hBP hprod.symm)

theorem sieve_truncated_powerset_card_le (P : Finset ℕ) (Y K : ℕ)
    (hY : 1 ≤ Y) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Y) :
    (P.powerset.filter (fun B => B.card ≤ K)).card ≤ Y ^ K := by
  classical
  let F := P.powerset.filter (fun B => B.card ≤ K)
  have hinj : Set.InjOn (fun B : Finset ℕ => ∏ p ∈ B, p) (F : Set (Finset ℕ)) :=
    (sieve_prime_product_injective P (fun p hp => (hP p hp).1)).mono (Finset.filter_subset _ _)
  have hsub : F.image (fun B => ∏ p ∈ B, p) ⊆ Finset.Icc 1 (Y ^ K) := by
    intro n hn
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hn
    have hBP := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
    have hBK := (Finset.mem_filter.mp hB).2
    apply Finset.mem_Icc.mpr
    constructor
    · exact Finset.one_le_prod (fun p hp => (hP p (hBP hp)).1.one_le)
    · calc
        _ ≤ ∏ _p ∈ B, Y := Finset.prod_le_prod (fun p hp => (hP p (hBP hp)).2)
        _ = Y ^ B.card := Finset.prod_const Y
        _ ≤ Y ^ K := pow_le_pow_right₀ hY hBK
  calc
    _ = (F.image (fun B => ∏ p ∈ B, p)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (Y ^ K)).card := Finset.card_le_card hsub
    _ = Y ^ K := by simp

theorem sieve_card_divisible_interval (N q : ℕ) (hq : 0 < q) :
    ((Finset.Icc 1 N).filter (fun n => q ∣ n)).card = N / q := by
  have hcard : (Finset.Icc 1 (N / q)).card = N / q := by simp
  rw [← hcard]
  refine (Finset.card_bij (fun n _ => n * q) ?_ ?_ ?_).symm
  · intro n hn
    have hi := Finset.mem_Icc.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨one_le_mul hi.1 hq, (Nat.le_div_iff_mul_le hq).mp hi.2⟩, dvd_mul_left _ _⟩
  · intro n hn m hm heq
    exact Nat.eq_of_mul_eq_mul_right hq (by simpa only [mul_comm] using heq)
  · intro n hn
    obtain ⟨hnI, hqn⟩ := Finset.mem_filter.mp hn
    obtain ⟨m, rfl⟩ := hqn
    have hi := Finset.mem_Icc.mp hnI
    refine ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, by simp only [mul_comm]⟩
    · exact Nat.succ_le_of_lt (Nat.pos_of_mul_pos_left hi.1)
    · exact (Nat.le_div_iff_mul_le hq).mpr (by simpa only [mul_comm] using hi.2)

theorem sieve_nat_div_error (N q : ℕ) (hq : 0 < q) :
    |((N / q : ℕ) : ℝ) - (N : ℝ) / q| ≤ 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hUpper : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / q := Nat.cast_div_le
  have hLower : (N : ℝ) / q < ((N / q : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hqR).mpr
    have hnat : N < (N / q + 1) * q := by
      simpa only [mul_comm] using Nat.lt_mul_div_succ N hq
    exact_mod_cast hnat
  rw [abs_le]
  constructor <;> linarith

theorem sieve_prefix_intersection_error (N : ℕ) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) :
    |(((Finset.Icc 1 N).filter (fun n => ∀ p ∈ B, p ∣ n)).card : ℝ) -
      N * ∏ p ∈ B, (p : ℝ)⁻¹| ≤ 1 := by
  have hfilter : (Finset.Icc 1 N).filter (fun n => ∀ p ∈ B, p ∣ n) =
      (Finset.Icc 1 N).filter (fun n => (∏ p ∈ B, p) ∣ n) := by
    ext n
    simp only [Finset.mem_filter, sieve_prime_product_dvd_iff B hB]
  have hprod : 0 < ∏ p ∈ B, p := Finset.prod_pos (fun p hp => (hB p hp).pos)
  have hrecip : (∏ p ∈ B, (p : ℝ)⁻¹) = ((∏ p ∈ B, p : ℕ) : ℝ)⁻¹ := by
    simp only [Nat.cast_prod, Finset.prod_inv_distrib]
  rw [hfilter, sieve_card_divisible_interval N _ hprod, hrecip, ← div_eq_mul_inv]
  exact sieve_nat_div_error N _ hprod

theorem finite_prime_sieve_upper (N Y k : ℕ) (P : Finset ℕ)
    (hY : 1 ≤ Y) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Y) :
    (((Finset.Icc 1 N).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) ≤
      N * (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) +
        N * Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * k) + (Y : ℝ) ^ (2 * k) := by
  classical
  have hApprox : ∀ B ∈ P.powerset.filter (fun B => B.card ≤ 2 * k),
      |(((Finset.Icc 1 N).filter (fun n => ∀ p ∈ B, p ∣ n)).card : ℝ) -
        N * ∏ p ∈ B, (p : ℝ)⁻¹| ≤ 1 := by
    intro B hB
    simpa only using sieve_prefix_intersection_error N B
      (fun p hp => (hP p ((Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1) hp)).1)
  have hbrun := finite_brun_upper_bound (Finset.Icc 1 N) P (fun p n => p ∣ n)
    (fun p => (p : ℝ)⁻¹) k N 1 (Nat.cast_nonneg N)
    (fun p hp => inv_nonneg.mpr (Nat.cast_nonneg p))
    (fun B hB => by
      convert hApprox B hB using 1
      congr 4
      ext n
      simp only [Finset.mem_filter])
  have hcost : ((P.powerset.filter (fun B => B.card ≤ 2 * k)).card : ℝ) ≤
      (Y : ℝ) ^ (2 * k) := by
    exact_mod_cast sieve_truncated_powerset_card_le P Y (2 * k) hY hP
  simp only [one_mul] at hbrun
  convert hbrun.trans (add_le_add le_rfl hcost) using 1
  congr 2
  ext n
  simp only [Finset.mem_filter]

theorem finite_prime_sieve_upper_exp (N Y k : ℕ) (P : Finset ℕ)
    (hY : 1 ≤ Y) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Y) :
    (((Finset.Icc 1 N).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) ≤
      N * Real.exp (-(∑ p ∈ P, (p : ℝ)⁻¹)) +
        N * Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * k) + (Y : ℝ) ^ (2 * k) := by
  have hprod : (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) ≤ Real.exp (-(∑ p ∈ P, (p : ℝ)⁻¹)) :=
    eulerProduct_le_exp_neg_sum P _ (fun p hp => inv_le_one_of_one_le₀
      (by exact_mod_cast (hP p hp).1.one_le))
  exact (finite_prime_sieve_upper N Y k P hY hP).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg N)) le_rfl) le_rfl)

theorem missing_primes_sieve_bound (N Y k : ℕ) (A P : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N)
    (hY : 1 ≤ Y) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Y) :
    (A.card : ℝ) ≤
      N * Real.exp (-(∑ p ∈ P.filter (fun p => ∀ n ∈ A, ¬ p ∣ n), (p : ℝ)⁻¹)) +
        N * Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * k) + (Y : ℝ) ^ (2 * k) := by
  classical
  let M := P.filter (fun p => ∀ n ∈ A, ¬ p ∣ n)
  have hAM : A ⊆ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ M, ¬ p ∣ n) := by
    intro n hn
    exact Finset.mem_filter.mpr ⟨hA hn, fun p hp => (Finset.mem_filter.mp hp).2 n hn⟩
  have hcount : (A.card : ℝ) ≤
      N * Real.exp (-(∑ p ∈ M, (p : ℝ)⁻¹)) +
        N * Real.exp (2 * ∑ p ∈ M, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * k) + (Y : ℝ) ^ (2 * k) := by
    have hcard : (A.card : ℝ) ≤
        (((Finset.Icc 1 N).filter (fun n => ∀ p ∈ M, ¬ p ∣ n)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hAM
    exact hcard.trans (finite_prime_sieve_upper_exp N Y k M hY
      (fun p hp => hP p (Finset.mem_filter.mp hp).1))
  have hsum : (∑ p ∈ M, (p : ℝ)⁻¹) ≤ ∑ p ∈ P, (p : ℝ)⁻¹ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro p hp hpnot
    positivity
  have hError : N * Real.exp (2 * ∑ p ∈ M, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * k) ≤
      N * Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * k) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg N)
  exact hcount.trans (add_le_add (add_le_add le_rfl hError) le_rfl)

theorem missing_primes_reciprocal_bound (N Y k : ℕ) (A P : Finset ℕ) (δ : ℝ)
    (hN : 0 < N) (hδ : 0 < δ) (hA : A ⊆ Finset.Icc 1 N)
    (hY : 1 ≤ Y) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Y)
    (hDense : δ * N ≤ (A.card : ℝ))
    (hError : N * Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * k) +
      (Y : ℝ) ^ (2 * k) ≤ δ * N / 2) :
    (∑ p ∈ P.filter (fun p => ∀ n ∈ A, ¬ p ∣ n), (p : ℝ)⁻¹) ≤ Real.log (2 / δ) := by
  have hNReal : (0 : ℝ) < N := by exact_mod_cast hN
  have hcount := missing_primes_sieve_bound N Y k A P hA hY hP
  have hHalf : δ / 2 ≤ Real.exp
      (-(∑ p ∈ P.filter (fun p => ∀ n ∈ A, ¬ p ∣ n), (p : ℝ)⁻¹)) := by
    nlinarith only [hcount, hDense, hError, hNReal]
  have hlog := Real.log_le_log (half_pos hδ) hHalf
  rw [Real.log_exp, Real.log_div (ne_of_gt hδ) (by norm_num)] at hlog
  rw [Real.log_div (by norm_num) (ne_of_gt hδ)]
  linarith only [hlog]

theorem common_prime_support_mass (A B P : Finset ℕ) :
    (∑ p ∈ P, (p : ℝ)⁻¹) -
      (∑ p ∈ P.filter (fun p => ∀ n ∈ A, ¬ p ∣ n), (p : ℝ)⁻¹) -
      (∑ p ∈ P.filter (fun p => ∀ n ∈ B, ¬ p ∣ n), (p : ℝ)⁻¹) ≤
      ∑ p ∈ P.filter (fun p => (∃ n ∈ A, p ∣ n) ∧ (∃ n ∈ B, p ∣ n)), (p : ℝ)⁻¹ := by
  classical
  have hpoint : ∀ p ∈ P, (p : ℝ)⁻¹ ≤
      (if ∀ n ∈ A, ¬ p ∣ n then (p : ℝ)⁻¹ else 0) +
      (if ∀ n ∈ B, ¬ p ∣ n then (p : ℝ)⁻¹ else 0) +
      (if (∃ n ∈ A, p ∣ n) ∧ (∃ n ∈ B, p ∣ n) then (p : ℝ)⁻¹ else 0) := by
    intro p hp
    have hnonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    have ha : (∀ n ∈ A, ¬ p ∣ n) ↔ ¬ (∃ n ∈ A, p ∣ n) := by simp
    have hb : (∀ n ∈ B, ¬ p ∣ n) ↔ ¬ (∃ n ∈ B, p ∣ n) := by simp
    by_cases hpa : ∃ n ∈ A, p ∣ n <;> by_cases hpb : ∃ n ∈ B, p ∣ n <;>
      simp only [ha, hb, hpa, hpb, not_true_eq_false, not_false_eq_true,
        and_self, false_and, and_false, ite_true, ite_false] <;> linarith
  have hsum := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
  linarith only [hsum]

theorem dense_sets_common_prime_support (N₁ N₂ Y k : ℕ) (A B P : Finset ℕ)
    (δ₁ δ₂ : ℝ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hA : A ⊆ Finset.Icc 1 N₁) (hB : B ⊆ Finset.Icc 1 N₂)
    (hY : 1 ≤ Y) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Y)
    (hDenseA : δ₁ * N₁ ≤ (A.card : ℝ)) (hDenseB : δ₂ * N₂ ≤ (B.card : ℝ))
    (hErrorA : N₁ * Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * k) +
      (Y : ℝ) ^ (2 * k) ≤ δ₁ * N₁ / 2)
    (hErrorB : N₂ * Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * k) +
      (Y : ℝ) ^ (2 * k) ≤ δ₂ * N₂ / 2) :
    (∑ p ∈ P, (p : ℝ)⁻¹) - Real.log (2 / δ₁) - Real.log (2 / δ₂) ≤
      ∑ p ∈ P.filter (fun p => (∃ n ∈ A, p ∣ n) ∧ (∃ n ∈ B, p ∣ n)), (p : ℝ)⁻¹ := by
  have hmissA := missing_primes_reciprocal_bound N₁ Y k A P δ₁
    hN₁ hδ₁ hA hY hP hDenseA hErrorA
  have hmissB := missing_primes_reciprocal_bound N₂ Y k B P δ₂
    hN₂ hδ₂ hB hY hP hDenseB hErrorB
  linarith only [common_prime_support_mass A B P, hmissA, hmissB]

theorem prime_support_dvd (A : Finset ℕ) (P : Finset ℕ) (x : ℤ)
    (hP : ∀ p ∈ P, p.Prime) (hA : ∀ n ∈ A, (n : ℤ) ∣ x)
    (hSupport : ∀ p ∈ P, ∃ n ∈ A, p ∣ n) :
    ((∏ p ∈ P, p : ℕ) : ℤ) ∣ x := by
  have hindividual : ∀ p ∈ P, p ∣ x.natAbs := by
    intro p hp
    obtain ⟨n, hn, hpn⟩ := hSupport p hp
    have hpx : (p : ℤ) ∣ x := dvd_trans (by exact_mod_cast hpn) (hA n hn)
    exact Int.natCast_dvd.mp hpx
  exact Int.natCast_dvd.mpr ((sieve_prime_product_dvd_iff P hP x.natAbs).mpr hindividual)

theorem eq_of_common_prime_support (A B P : Finset ℕ) (x y : ℤ)
    (hP : ∀ p ∈ P, p.Prime)
    (hA : ∀ n ∈ A, (n : ℤ) ∣ x) (hB : ∀ n ∈ B, (n : ℤ) ∣ y)
    (hSupport : ∀ p ∈ P, (∃ n ∈ A, p ∣ n) ∧ (∃ n ∈ B, p ∣ n))
    (hSmall : (x - y).natAbs < ∏ p ∈ P, p) : x = y := by
  have hpx := prime_support_dvd A P x hP hA (fun p hp => (hSupport p hp).1)
  have hpy := prime_support_dvd B P y hP hB (fun p hp => (hSupport p hp).2)
  have hdiv : (∏ p ∈ P, p) ∣ (x - y).natAbs := Int.natCast_dvd.mp (dvd_sub hpx hpy)
  have hz : (x - y).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdiv hSmall
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hz)

theorem sieve_product_large_of_mass (P : Finset ℕ) (Z : ℕ) (hZ : 1 ≤ Z)
    (hP : ∀ p ∈ P, Z ≤ p) (hMass : 1 ≤ ∑ p ∈ P, (p : ℝ)⁻¹) :
    Z ^ Z ≤ ∏ p ∈ P, p := by
  have hZReal : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hSum : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ (P.card : ℝ) / Z := by
    calc
      _ ≤ ∑ _p ∈ P, (Z : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hp
        exact inv_anti₀ hZReal (by exact_mod_cast hP p hp)
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hCardReal : (Z : ℝ) ≤ P.card := by
    have hh := (le_div_iff₀ hZReal).mp (hMass.trans hSum)
    simpa only [one_mul] using hh
  have hCard : Z ≤ P.card := by exact_mod_cast hCardReal
  calc
    _ ≤ Z ^ P.card := pow_le_pow_right₀ hZ hCard
    _ = ∏ _p ∈ P, Z := (Finset.prod_const Z).symm
    _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod hP

theorem eq_of_dense_prime_support (N₁ N₂ Y k Z : ℕ) (A B P : Finset ℕ)
    (δ₁ δ₂ : ℝ) (x y : ℤ)
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hA : A ⊆ Finset.Icc 1 N₁) (hB : B ⊆ Finset.Icc 1 N₂)
    (hY : 1 ≤ Y) (hZ : 1 ≤ Z) (hP : ∀ p ∈ P, p.Prime ∧ Z ≤ p ∧ p ≤ Y)
    (hDenseA : δ₁ * N₁ ≤ (A.card : ℝ)) (hDenseB : δ₂ * N₂ ≤ (B.card : ℝ))
    (hErrorA : N₁ * Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * k) +
      (Y : ℝ) ^ (2 * k) ≤ δ₁ * N₁ / 2)
    (hErrorB : N₂ * Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * k) +
      (Y : ℝ) ^ (2 * k) ≤ δ₂ * N₂ / 2)
    (hMass : 1 ≤ (∑ p ∈ P, (p : ℝ)⁻¹) - Real.log (2 / δ₁) - Real.log (2 / δ₂))
    (hAx : ∀ n ∈ A, (n : ℤ) ∣ x) (hBy : ∀ n ∈ B, (n : ℤ) ∣ y)
    (hClose : (x - y).natAbs < Z ^ Z) : x = y := by
  classical
  let C := P.filter (fun p => (∃ n ∈ A, p ∣ n) ∧ (∃ n ∈ B, p ∣ n))
  have hC : ∀ p ∈ C, p.Prime ∧ Z ≤ p := by
    intro p hp
    have hh := hP p (Finset.mem_filter.mp hp).1
    exact ⟨hh.1, hh.2.1⟩
  have hCmass : 1 ≤ ∑ p ∈ C, (p : ℝ)⁻¹ := hMass.trans
    (dense_sets_common_prime_support N₁ N₂ Y k A B P δ₁ δ₂ hN₁ hN₂ hδ₁ hδ₂
      hA hB hY (fun p hp => ⟨(hP p hp).1, (hP p hp).2.2⟩) hDenseA hDenseB hErrorA hErrorB)
  have hProduct := sieve_product_large_of_mass C Z hZ (fun p hp => (hC p hp).2) hCmass
  exact eq_of_common_prime_support A B C x y (fun p hp => (hC p hp).1) hAx hBy
    (fun p hp => (Finset.mem_filter.mp hp).2) (hClose.trans_le hProduct)

noncomputable def nearbyRepresentative (h : ℤ) (n : ℕ) : ℤ :=
  h - (h : ZMod n).valMinAbs

theorem nearbyRepresentative_dvd (h : ℤ) (n : ℕ) :
    (n : ℤ) ∣ nearbyRepresentative h n := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simp only [nearbyRepresentative, Int.cast_sub, ZMod.coe_valMinAbs, sub_self]

theorem nearbyRepresentative_distance (h : ℤ) (n : ℕ) :
    |(nearbyRepresentative h n : ℝ) - h| = |((h : ZMod n).valMinAbs : ℝ)| := by
  simp only [nearbyRepresentative, Int.cast_sub, sub_sub_cancel_left, abs_neg]

theorem nearby_multiples_unique (d : ℕ) (K c : ℝ) (x y : ℤ)
    (hK : K ≤ d) (hx : (d : ℤ) ∣ x) (hy : (d : ℤ) ∣ y)
    (hcx : |(x : ℝ) - c| < K / 2) (hcy : |(y : ℝ) - c| < K / 2) : x = y := by
  have hdiff : |(x : ℝ) - y| < (d : ℝ) := by
    calc
      _ ≤ |(x : ℝ) - c| + |(y : ℝ) - c| := by
        simpa only [abs_sub_comm c (y : ℝ)] using abs_sub_le (x : ℝ) c (y : ℝ)
      _ < K / 2 + K / 2 := add_lt_add hcx hcy
      _ = K := by ring
      _ ≤ d := hK
  have hsmall : (x - y).natAbs < d := by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs]
    exact_mod_cast hdiff
  have hdiv : d ∣ (x - y).natAbs := Int.natCast_dvd.mp (dvd_sub hx hy)
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hdiv hsmall))

theorem packet_nearby_multiple (A : Finset ℕ) (d : ℕ) (h : ℤ) (K : ℝ)
    (hne : A.Nonempty) (hK : K ≤ d) (hdiv : ∀ n ∈ A, d ∣ n)
    (hGood : ∀ n ∈ A, |((h : ZMod n).valMinAbs : ℝ)| < K / 2) :
    ∃ x : ℤ, |(x : ℝ) - h| < K / 2 ∧ (d : ℤ) ∣ x ∧ ∀ n ∈ A, (n : ℤ) ∣ x := by
  obtain ⟨n₀, hn₀⟩ := hne
  let x := nearbyRepresentative h n₀
  have hx : |(x : ℝ) - h| < K / 2 := by
    rw [nearbyRepresentative_distance]
    exact hGood n₀ hn₀
  have hdx : (d : ℤ) ∣ x := dvd_trans (by exact_mod_cast hdiv n₀ hn₀)
    (nearbyRepresentative_dvd h n₀)
  refine ⟨x, hx, hdx, ?_⟩
  intro n hn
  have hyn : |(nearbyRepresentative h n : ℝ) - h| < K / 2 := by
    rw [nearbyRepresentative_distance]
    exact hGood n hn
  have hdy : (d : ℤ) ∣ nearbyRepresentative h n := dvd_trans (by exact_mod_cast hdiv n hn)
    (nearbyRepresentative_dvd h n)
  have heq := nearby_multiples_unique d K h x (nearbyRepresentative h n) hK hdx hdy hx hyn
  rw [heq]
  exact nearbyRepresentative_dvd h n

theorem factored_reciprocal_hasSum (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    HasSum (fun n : Nat.factoredNumbers P => ((n : ℕ) : ℝ)⁻¹)
      (∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹) := by
  have hGeom : ∀ {p : ℕ}, p.Prime →
      Summable (fun j : ℕ => ‖((p ^ j : ℕ) : ℝ)⁻¹‖) := by
    intro p hp
    have hpOne : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hpInv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpOne
    simpa only [Nat.cast_pow, inv_pow, Real.norm_eq_abs, abs_inv, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p)] using
      summable_geometric_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p)) hpInv
  have hSeries := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := fun n : ℕ => (n : ℝ)⁻¹) (by norm_num)
    (fun {m n} _hCoprime => by simp only [Nat.cast_mul, mul_inv]) hGeom P
  have hProduct : (∏ p ∈ P.filter Nat.Prime, ∑' j : ℕ, ((p ^ j : ℕ) : ℝ)⁻¹) =
      ∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹ := by
    rw [Finset.filter_eq_self.mpr hP]
    apply Finset.prod_congr rfl
    intro p hp
    simp only [Nat.cast_pow]
    simpa only [inv_pow] using tsum_geometric_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p))
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hP p hp).one_lt))
  rw [hProduct] at hSeries
  exact hSeries.2

theorem factored_reciprocal_sum_le (A P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hA : ∀ n ∈ A, n ∈ Nat.factoredNumbers P) :
    (∑ n ∈ A, (n : ℝ)⁻¹) ≤ ∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹ := by
  classical
  let f : A → Nat.factoredNumbers P := fun n => ⟨n, hA n n.property⟩
  let T := A.attach.image f
  have hinj : ∀ a ∈ A.attach, ∀ b ∈ A.attach, f a = f b → a = b := by
    intro a ha b hb hab
    apply Subtype.ext
    exact congrArg (fun n : Nat.factoredNumbers P => (n : ℕ)) hab
  have hEq : (∑ n ∈ T, ((n : ℕ) : ℝ)⁻¹) = ∑ n ∈ A, (n : ℝ)⁻¹ := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_attach A (fun n => (n : ℝ)⁻¹)
  rw [← hEq]
  exact sum_le_hasSum T (fun n hn => inv_nonneg.mpr (Nat.cast_nonneg (n : ℕ)))
    (factored_reciprocal_hasSum P hP)

theorem factored_reciprocal_sum_le_euler_ratio (A P Q : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hQP : Q ⊆ P)
    (hA : ∀ n ∈ A, n ∈ Nat.factoredNumbers (P \ Q)) :
    (∑ n ∈ A, (n : ℝ)⁻¹) ≤
      (∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹) / (∏ p ∈ Q, (1 - (p : ℝ)⁻¹)⁻¹) := by
  have hQnonzero : (∏ p ∈ Q, (1 - (p : ℝ)⁻¹)⁻¹) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hpOne : (1 : ℝ) < p := by exact_mod_cast (hP p (hQP hp)).one_lt
    exact ne_of_gt (inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hpOne)))
  have hRatio : (∏ p ∈ P \ Q, (1 - (p : ℝ)⁻¹)⁻¹) =
      (∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹) / (∏ p ∈ Q, (1 - (p : ℝ)⁻¹)⁻¹) := by
    apply (eq_div_iff hQnonzero).mpr
    exact Finset.prod_sdiff hQP
  exact (factored_reciprocal_sum_le A (P \ Q)
    (fun p hp => hP p (Finset.mem_sdiff.mp hp).1) hA).trans_eq hRatio

theorem exists_scaled_fiber_mass (A : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ)
    (η C : ℝ) (hη : 0 < η) (hC : 0 < C)
    (hf : ∀ n ∈ A, 0 < f n) (hw : ∀ n ∈ A, 0 ≤ w n)
    (hMass : η ≤ ∑ n ∈ A, w n)
    (hRecip : (∑ d ∈ A.image f, (d : ℝ)⁻¹) ≤ C) :
    ∃ d ∈ A.image f, η / C ≤ (d : ℝ) * ∑ n ∈ A.filter (fun n => f n = d), w n := by
  classical
  have hANe : A.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty.mp hEmpty, Finset.sum_empty] at hMass
    linarith
  let D := A.image f
  let g := fun d : ℕ => (d : ℝ) * ∑ n ∈ A.filter (fun n => f n = d), w n
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image D g (hANe.image f)
  have hpos : ∀ e ∈ D, 0 < e := by
    intro e he
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
    exact hf n hn
  have hNonneg : 0 ≤ g d := mul_nonneg (Nat.cast_nonneg d)
    (Finset.sum_nonneg (fun n hn => hw n (Finset.mem_filter.mp hn).1))
  have hsum : (∑ n ∈ A, w n) = ∑ e ∈ D, (e : ℝ)⁻¹ * g e := by
    trans ∑ e ∈ D, ∑ n ∈ A.filter (fun n => f n = e), w n
    · exact (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image.mpr ⟨n, hn, rfl⟩) _).symm
    · apply Finset.sum_congr rfl
      intro e he
      have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hpos e he))
      dsimp [g]
      rw [← mul_assoc, inv_mul_cancel₀ he0, one_mul]
  have hbound : (∑ n ∈ A, w n) ≤ C * g d := by
    rw [hsum]
    calc
      _ ≤ ∑ e ∈ D, (e : ℝ)⁻¹ * g d := Finset.sum_le_sum
        (fun e he => mul_le_mul_of_nonneg_left (hmax e he) (by positivity))
      _ = (∑ e ∈ D, (e : ℝ)⁻¹) * g d := (Finset.sum_mul _ _ _).symm
      _ ≤ C * g d := mul_le_mul_of_nonneg_right hRecip hNonneg
  refine ⟨d, hd, ?_⟩
  apply (div_le_iff₀ hC).mpr
  simpa only [mul_comm] using hMass.trans hbound

theorem sieve_remainder_budget (N Y k : ℕ) (P : Finset ℕ) (δ : ℝ)
    (hN : 0 < N) (hY : 0 < Y) (hδ : 0 < δ)
    (hLevel : 2 * (∑ p ∈ P, (p : ℝ)⁻¹) + Real.log (4 / δ) ≤
      (2 * k : ℕ) * Real.log 2)
    (hSize : (2 * k : ℕ) * Real.log Y ≤ Real.log (δ * N / 4)) :
    N * Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * k) +
      (Y : ℝ) ^ (2 * k) ≤ δ * N / 2 := by
  have hNReal : (0 : ℝ) < N := by exact_mod_cast hN
  have hYReal : (0 : ℝ) < Y := by exact_mod_cast hY
  have hlog : Real.log (4 / δ) = -Real.log (δ / 4) := by
    rw [Real.log_div (by norm_num) (ne_of_gt hδ),
      Real.log_div (ne_of_gt hδ) (by norm_num)]
    ring
  have htail : Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * k) ≤ δ / 4 := by
    have hExponent : 2 * (∑ p ∈ P, (p : ℝ)⁻¹) -
        (2 * k : ℕ) * Real.log 2 ≤ Real.log (δ / 4) := by
      rw [hlog] at hLevel
      linarith only [hLevel]
    have he := Real.exp_le_exp.mpr hExponent
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_log (by positivity : (0 : ℝ) < δ / 4)] at he
    exact he
  have hpower : (Y : ℝ) ^ (2 * k) ≤ δ * N / 4 := by
    have he := Real.exp_le_exp.mpr hSize
    rw [Real.exp_nat_mul, Real.exp_log hYReal,
      Real.exp_log (by positivity : (0 : ℝ) < δ * N / 4)] at he
    exact he
  have htailN := mul_le_mul_of_nonneg_left htail hNReal.le
  rw [← mul_div_assoc] at htailN
  nlinarith only [htailN, hpower]

theorem exists_factored_fiber_mass (A P : Finset ℕ) (f : ℕ → ℕ) (w : ℕ → ℝ)
    (η : ℝ) (hη : 0 < η) (hP : ∀ p ∈ P, p.Prime)
    (hf : ∀ n ∈ A, f n ∈ Nat.factoredNumbers P)
    (hw : ∀ n ∈ A, 0 ≤ w n) (hMass : η ≤ ∑ n ∈ A, w n) :
    ∃ d ∈ A.image f, η / (∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹) ≤
      (d : ℝ) * ∑ n ∈ A.filter (fun n => f n = d), w n := by
  have hC : (0 : ℝ) < ∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹ := by
    apply Finset.prod_pos
    intro p hp
    exact inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀
      (by exact_mod_cast (hP p hp).one_lt)))
  have hRecip : (∑ d ∈ A.image f, (d : ℝ)⁻¹) ≤ ∏ p ∈ P, (1 - (p : ℝ)⁻¹)⁻¹ := by
    apply factored_reciprocal_sum_le _ P hP
    intro d hd
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hd
    exact hf n hn
  exact exists_scaled_fiber_mass A f w η _ hη hC
    (fun n hn => Nat.pos_of_ne_zero (hf n hn).1) hw hMass hRecip

def roughCofactor (Y m : ℕ) : ℕ :=
  (m.primeFactorsList.filter (fun p => Y < p)).prod

def smoothCofactor (Y m : ℕ) : ℕ :=
  (m.primeFactorsList.filter (fun p => p ≤ Y)).prod

theorem roughCofactor_mul_smoothCofactor (Y m : ℕ) (hm : m ≠ 0) :
    roughCofactor Y m * smoothCofactor Y m = m := by
  have hp := (List.filter_append_perm (fun p : ℕ => decide (p ≤ Y)) m.primeFactorsList).prod_eq
  simp only [List.prod_append, ← decide_not, not_le, Nat.prod_primeFactorsList hm] at hp
  simpa only [roughCofactor, smoothCofactor, mul_comm] using hp

theorem roughCofactor_dvd (Y m : ℕ) : roughCofactor Y m ∣ m := by
  by_cases hm : m = 0
  · simp [hm]
  · exact ⟨smoothCofactor Y m, (roughCofactor_mul_smoothCofactor Y m hm).symm⟩

theorem roughCofactor_pos (Y m : ℕ) : 0 < roughCofactor Y m := by
  apply List.prod_pos
  intro p hp
  exact Nat.pos_of_mem_primeFactorsList (List.mem_of_mem_filter hp)

theorem smoothCofactor_le_pow_length (Y m : ℕ) (hY : 1 ≤ Y) :
    smoothCofactor Y m ≤ Y ^ m.primeFactorsList.length := by
  unfold smoothCofactor
  calc
    _ ≤ Y ^ (m.primeFactorsList.filter (fun p => p ≤ Y)).length :=
      List.prod_le_pow_length _ Y (fun p hp => of_decide_eq_true (List.mem_filter.mp hp).2)
    _ ≤ Y ^ m.primeFactorsList.length := pow_le_pow_right₀ hY (List.length_filter_le _ _)

theorem roughCofactor_large (Y m k : ℕ) (hm : m ≠ 0) (hY : 1 ≤ Y)
    (hLength : m.primeFactorsList.length ≤ k) :
    m ≤ roughCofactor Y m * Y ^ k := by
  conv_lhs => rw [← roughCofactor_mul_smoothCofactor Y m hm]
  exact Nat.mul_le_mul_left _ ((smoothCofactor_le_pow_length Y m hY).trans
    (pow_le_pow_right₀ hY hLength))

theorem roughCofactor_mem_factored (Y m : ℕ) (hm : m ≠ 0) :
    roughCofactor Y m ∈ Nat.factoredNumbers ((Finset.Icc (Y + 1) m).filter Nat.Prime) := by
  classical
  have hfilter : m.primeFactorsList.filter (fun p => Y < p) =
      m.primeFactorsList.filter (fun p => p ∈ (Finset.Icc (Y + 1) m).filter Nat.Prime) := by
    apply List.filter_congr
    intro p hp
    have hpPrime := Nat.prime_of_mem_primeFactorsList hp
    have hpLe := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.dvd_of_mem_primeFactorsList hp)
    simp only [Finset.mem_filter, Finset.mem_Icc, hpPrime, and_true, decide_eq_decide]
    omega
  rw [roughCofactor, hfilter]
  exact Nat.prod_mem_factoredNumbers _ m

theorem smoothCofactor_pos (Y m : ℕ) : 0 < smoothCofactor Y m := by
  apply List.prod_pos
  intro p hp
  exact Nat.pos_of_mem_primeFactorsList (List.mem_of_mem_filter hp)

theorem smoothCofactor_dvd_of_medium_prime (Y m p : ℕ) (hm : m ≠ 0)
    (hp : p.Prime) (hpm : p ∣ m) (hpY : p ≤ Y) : p ∣ smoothCofactor Y m := by
  apply List.dvd_prod
  apply List.mem_filter.mpr
  exact ⟨(Nat.mem_primeFactorsList_iff_dvd hm hp).mpr hpm, by simpa only [decide_eq_true_eq] using hpY⟩

theorem roughCofactor_small_of_medium_prime (Y H m p : ℕ) (hm : m ≠ 0)
    (hp : p.Prime) (hpm : p ∣ m) (hHp : H ≤ p) (hpY : p ≤ Y) :
    H * roughCofactor Y m ≤ m := by
  have hH : H ≤ smoothCofactor Y m := hHp.trans
    (Nat.le_of_dvd (smoothCofactor_pos Y m) (smoothCofactor_dvd_of_medium_prime Y m p hm hp hpm hpY))
  calc
    _ ≤ smoothCofactor Y m * roughCofactor Y m := Nat.mul_le_mul_right _ hH
    _ = m := by simpa only [mul_comm] using roughCofactor_mul_smoothCofactor Y m hm

theorem roughCofactor_scaled_bounds (Y H q n k p : ℕ) (hq : 0 < q) (hn : 0 < n)
    (hqn : q ∣ n) (hY : 1 ≤ Y) (hLength : (n / q).primeFactorsList.length ≤ k)
    (hp : p.Prime) (hpn : p ∣ n / q) (hHp : H ≤ p) (hpY : p ≤ Y) :
    q * roughCofactor Y (n / q) ∣ n ∧
      n ≤ (q * roughCofactor Y (n / q)) * Y ^ k ∧
      H * (q * roughCofactor Y (n / q)) ≤ n := by
  have hqLe : q ≤ n := Nat.le_of_dvd hn hqn
  have hm : n / q ≠ 0 := Nat.ne_of_gt (Nat.div_pos hqLe hq)
  have hcancel : q * (n / q) = n := Nat.mul_div_cancel' hqn
  constructor
  · conv_rhs => rw [← hcancel]
    exact Nat.mul_dvd_mul_left q (roughCofactor_dvd Y (n / q))
  constructor
  · have hh := Nat.mul_le_mul_left q (roughCofactor_large Y (n / q) k hm hY hLength)
    simpa only [hcancel, mul_assoc] using hh
  · have hh := Nat.mul_le_mul_left q
      (roughCofactor_small_of_medium_prime Y H (n / q) p hm hp hpn hHp hpY)
    simpa only [hcancel, mul_left_comm q H] using hh

theorem primeFactor_length_le_primePowerDivisors_card (n : ℕ) (hn : n ≠ 0) :
    n.primeFactorsList.length ≤ (n.divisors.filter IsPrimePow).card := by
  classical
  let T := fun p : ℕ => (Finset.Icc 1 (n.factorization p)).image (fun a => p ^ a)
  have hDisjoint : (n.primeFactors : Set ℕ).PairwiseDisjoint T := by
    intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro r hrp hrq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hrp
    obtain ⟨b, hb, heq⟩ := Finset.mem_image.mp hrq
    have hpPrime := Nat.prime_of_mem_primeFactors hp
    have hqPrime := Nat.prime_of_mem_primeFactors hq
    have hdiv : p ∣ q ^ b := by
      rw [heq]
      simpa only [pow_one] using pow_dvd_pow p (Finset.mem_Icc.mp ha).1
    exact hpq ((Nat.prime_dvd_prime_iff_eq hpPrime hqPrime).mp (hpPrime.dvd_of_dvd_pow hdiv))
  have hCard : (n.primeFactors.biUnion T).card = ∑ p ∈ n.primeFactors, n.factorization p := by
    rw [Finset.card_biUnion hDisjoint]
    apply Finset.sum_congr rfl
    intro p hp
    have hInjective : Function.Injective (fun a : ℕ => p ^ a) :=
      Nat.pow_right_injective (Nat.prime_of_mem_primeFactors hp).one_lt
    dsimp [T]
    rw [Finset.card_image_of_injective _ hInjective]
    simp
  have hSub : n.primeFactors.biUnion T ⊆ n.divisors.filter IsPrimePow := by
    intro r hr
    obtain ⟨p, hp, hr⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
    have hpPrime := Nat.prime_of_mem_primeFactors hp
    have hai := Finset.mem_Icc.mp ha
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(hpPrime.pow_dvd_iff_le_factorization hn).mpr hai.2, hn⟩,
      ⟨p, a, hpPrime.prime, hai.1, rfl⟩⟩
  have hLength : n.primeFactorsList.length = ∑ p ∈ n.primeFactors, n.factorization p := by
    rw [← ArithmeticFunction.cardFactors_apply, ArithmeticFunction.cardFactors_eq_sum_factorization]
    simp only [Finsupp.sum, Nat.support_factorization]
  rw [hLength, ← hCard]
  exact Finset.card_le_card hSub

theorem primeFactor_length_le_primePower_count (N n : ℕ) (hn : 0 < n) (hnN : n ≤ N) :
    n.primeFactorsList.length ≤
      (((Finset.Icc 1 N).filter IsPrimePow).filter (fun q => q ∣ n)).card := by
  have hSub : n.divisors.filter IsPrimePow ⊆
      ((Finset.Icc 1 N).filter IsPrimePow).filter (fun q => q ∣ n) := by
    intro q hq
    obtain ⟨hqDiv, hqPP⟩ := Finset.mem_filter.mp hq
    have hdiv := (Nat.mem_divisors.mp hqDiv).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hqPP.pos, (Nat.le_of_dvd hn hdiv).trans hnN⟩, hqPP⟩, hdiv⟩
  exact (primeFactor_length_le_primePowerDivisors_card n hn.ne').trans (Finset.card_le_card hSub)


theorem primeFactor_length_le_primePowerMultiplicity (N n : ℕ)
    (hn : 0 < n) (hnN : n ≤ N) :
    n.primeFactorsList.length ≤ primePowerMultiplicity N n := by
  exact primeFactor_length_le_primePower_count N n hn hnN

theorem quotient_primeFactor_length_le_multiplicity (N n q : ℕ)
    (hn : 0 < n) (hnN : n ≤ N) (hqn : q ∣ n) :
    (n / q).primeFactorsList.length ≤ primePowerMultiplicity N n := by
  exact (Nat.primeFactorsList_sublist_of_dvd (Nat.div_dvd_of_dvd hqn) hn.ne').length_le.trans
    (primeFactor_length_le_primePowerMultiplicity N n hn hnN)

theorem roughCofactor_scaled_bounds_of_multiplicity (N Y H q n k p : ℕ)
    (hq : 0 < q) (hn : 0 < n) (hnN : n ≤ N) (hqn : q ∣ n) (hY : 1 ≤ Y)
    (hMultiplicity : primePowerMultiplicity N n ≤ k)
    (hp : p.Prime) (hpn : p ∣ n / q) (hHp : H ≤ p) (hpY : p ≤ Y) :
    q * roughCofactor Y (n / q) ∣ n ∧
      n ≤ (q * roughCofactor Y (n / q)) * Y ^ k ∧
      H * (q * roughCofactor Y (n / q)) ≤ n := by
  exact roughCofactor_scaled_bounds Y H q n k p hq hn hqn hY
    ((quotient_primeFactor_length_le_multiplicity N n q hn hnN hqn).trans hMultiplicity)
    hp hpn hHp hpY

theorem quotient_injective_on_divisibles (A : Finset ℕ) (d : ℕ)
    (hdiv : ∀ n ∈ A, d ∣ n) :
    Set.InjOn (fun n : ℕ => n / d) (A : Set ℕ) := by
  intro a ha b hb hab
  calc
    a = d * (a / d) := (Nat.mul_div_cancel' (hdiv a ha)).symm
    _ = d * (b / d) := congrArg (fun t : ℕ => d * t) hab
    _ = b := Nat.mul_div_cancel' (hdiv b hb)

theorem reciprocalSum_image_div (A : Finset ℕ) (d : ℕ)
    (hdiv : ∀ n ∈ A, d ∣ n) :
    reciprocalSum (A.image (fun n => n / d)) = (d : ℚ) * reciprocalSum A := by
  classical
  unfold reciprocalSum
  rw [Finset.sum_image (quotient_injective_on_divisibles A d hdiv), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Nat.cast_div_charZero (hdiv n hn), inv_div, div_eq_mul_inv]

theorem quotient_packet_subset_prefix (A : Finset ℕ) (N d : ℕ) (hd : 0 < d)
    (hA : A ⊆ Finset.Icc 1 N) (hdiv : ∀ n ∈ A, d ∣ n) :
    A.image (fun n => n / d) ⊆ Finset.Icc 1 (N / d) := by
  intro m hm
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
  have hni := Finset.mem_Icc.mp (hA hn)
  apply Finset.mem_Icc.mpr
  exact ⟨Nat.div_pos (Nat.le_of_dvd hni.1 (hdiv n hn)) hd,
    Nat.div_le_div_right hni.2⟩

theorem cofactor_packet_density (A : Finset ℕ) (N d : ℕ) (c r : ℝ)
    (hN : 0 < N) (hc : 0 < c) (_hA : A ⊆ Finset.Icc 1 N)
    (hmin : ∀ n ∈ A, c * N ≤ (n : ℝ)) (hdiv : ∀ n ∈ A, d ∣ n)
    (hMass : r ≤ (d : ℝ) * (reciprocalSum A : ℝ)) :
    (c * r) * (N / d : ℕ) ≤ ((A.image (fun n => n / d)).card : ℝ) := by
  classical
  have hNReal : (0 : ℝ) < N := by exact_mod_cast hN
  have hRNonneg : (0 : ℝ) ≤ (reciprocalSum A : ℝ) := by
    exact_mod_cast reciprocalSum_nonneg A
  have hMassCount : (reciprocalSum A : ℝ) * (c * N) ≤ A.card :=
    (le_div_iff₀ (mul_pos hc hNReal)).mp (reciprocalSum_le_card_div_min A (c * N)
      (mul_pos hc hNReal) hmin)
  have hFloor : (d : ℝ) * (N / d : ℕ) ≤ N := by
    exact_mod_cast Nat.mul_div_le N d
  rw [Finset.card_image_of_injOn (quotient_injective_on_divisibles A d hdiv)]
  calc
    _ ≤ c * ((d : ℝ) * (reciprocalSum A : ℝ)) * (N / d : ℕ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMass hc.le) (Nat.cast_nonneg _)
    _ = (reciprocalSum A : ℝ) * (c * ((d : ℝ) * (N / d : ℕ))) := by ring
    _ ≤ (reciprocalSum A : ℝ) * (c * N) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hFloor hc.le) hRNonneg
    _ ≤ A.card := hMassCount

theorem sifted_quotient_card_bound (A P : Finset ℕ) (N q : ℕ) (hq : 0 < q)
    (hA : A ⊆ Finset.Icc 1 N) (hdiv : ∀ n ∈ A, q ∣ n) :
    (A.filter (fun n => ∀ p ∈ P, ¬ p ∣ n / q)).card ≤
      ((Finset.Icc 1 (N / q)).filter (fun m => ∀ p ∈ P, ¬ p ∣ m)).card := by
  let B := A.filter (fun n => ∀ p ∈ P, ¬ p ∣ n / q)
  have hBdiv : ∀ n ∈ B, q ∣ n := fun n hn => hdiv n (Finset.mem_filter.mp hn).1
  apply Finset.card_le_card_of_injOn (fun n => n / q) _
    (quotient_injective_on_divisibles B q hBdiv)
  intro n hn
  have hnB := Finset.mem_filter.mp hn
  have hPrefix := quotient_packet_subset_prefix B N q hq
    (fun m hm => hA (Finset.mem_filter.mp hm).1) hBdiv
  exact Finset.mem_filter.mpr ⟨hPrefix (Finset.mem_image.mpr ⟨n, hn, rfl⟩), hnB.2⟩

theorem sifted_quotient_reciprocal_bound (A P : Finset ℕ) (N q Y k : ℕ) (M : ℝ)
    (hq : 0 < q) (hM : 0 < M) (hY : 1 ≤ Y)
    (hA : A ⊆ Finset.Icc 1 N) (hmin : ∀ n ∈ A, M ≤ (n : ℝ))
    (hdiv : ∀ n ∈ A, q ∣ n) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Y) :
    (q : ℝ) * (reciprocalSum (A.filter (fun n => ∀ p ∈ P, ¬ p ∣ n / q)) : ℝ) ≤
      (N : ℝ) / M * (Real.exp (-(∑ p ∈ P, (p : ℝ)⁻¹)) +
        Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * k)) +
        (q : ℝ) / M * (Y : ℝ) ^ (2 * k) := by
  let B := A.filter (fun n => ∀ p ∈ P, ¬ p ∣ n / q)
  let W := Real.exp (-(∑ p ∈ P, (p : ℝ)⁻¹)) +
    Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * k)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hBcount : (B.card : ℝ) ≤ (N / q : ℕ) * W + (Y : ℝ) ^ (2 * k) := by
    have hcard : (B.card : ℝ) ≤
        (((Finset.Icc 1 (N / q)).filter (fun m => ∀ p ∈ P, ¬ p ∣ m)).card : ℝ) := by
      exact_mod_cast sifted_quotient_card_bound A P N q hq hA hdiv
    have hh := hcard.trans (finite_prime_sieve_upper_exp (N / q) Y k P hY hP)
    dsimp [W]
    convert hh using 1
    ring
  have hRecip := reciprocalSum_le_card_div_min B M hM
    (fun n hn => hmin n (Finset.mem_filter.mp hn).1)
  have hqNonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hFloor : (q : ℝ) * (N / q : ℕ) ≤ N := by exact_mod_cast Nat.mul_div_le N q
  have hFloorWeight := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hFloor hM.le) hW
  calc
    _ ≤ (q : ℝ) * (B.card / M) := mul_le_mul_of_nonneg_left hRecip hqNonneg
    _ = ((q : ℝ) / M) * B.card := by ring
    _ ≤ ((q : ℝ) / M) * ((N / q : ℕ) * W + (Y : ℝ) ^ (2 * k)) :=
      mul_le_mul_of_nonneg_left hBcount (div_nonneg hqNonneg hM.le)
    _ = (((q : ℝ) * (N / q : ℕ)) / M) * W + (q : ℝ) / M * (Y : ℝ) ^ (2 * k) := by ring
    _ ≤ (N : ℝ) / M * W + (q : ℝ) / M * (Y : ℝ) ^ (2 * k) := add_le_add hFloorWeight le_rfl

theorem roughCofactor_image_reciprocal_bound (A : Finset ℕ) (N Y q : ℕ)
    (hq : 0 < q) (hY : Y ≤ N) (hA : A ⊆ Finset.Icc 1 N)
    (hdiv : ∀ n ∈ A, q ∣ n) :
    (∑ d ∈ A.image (fun n => roughCofactor Y (n / q)), (d : ℝ)⁻¹) ≤
      partial_euler_product N / partial_euler_product Y := by
  let P := (Finset.Icc 1 N).filter Nat.Prime
  let Q := (Finset.Icc 1 Y).filter Nat.Prime
  apply factored_reciprocal_sum_le_euler_ratio _ P Q
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hY))
  intro d hd
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hd
  have hni := Finset.mem_Icc.mp (hA hn)
  have hmPos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hni.1 (hdiv n hn)) hq
  have hmN : n / q ≤ N := (Nat.div_le_self n q).trans hni.2
  apply Nat.factoredNumbers_mono _ (roughCofactor_mem_factored Y (n / q) hmPos.ne')
  intro p hp
  obtain ⟨hpI, hpPrime⟩ := Finset.mem_filter.mp hp
  have hpi := Finset.mem_Icc.mp hpI
  apply Finset.mem_sdiff.mpr
  constructor
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpi.2.trans hmN⟩, hpPrime⟩
  · intro hpQ
    have hpLe := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpQ).1).2
    omega

theorem exists_euler_ratio_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N Y : ℕ, 2 ≤ Y → Y ≤ N →
      partial_euler_product N / partial_euler_product Y ≤ C * Real.log N / Real.log Y := by
  obtain ⟨U, hU, hUpper⟩ := weak_mertens_third_upper_all
  obtain ⟨L, hL, hLower⟩ := weak_mertens_third_lower_all
  refine ⟨U / L, div_pos hU hL, ?_⟩
  intro N Y hY hYN
  have hN : 2 ≤ N := hY.trans hYN
  have hNReal : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hYReal : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hLogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hLogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hEN : partial_euler_product N ≤ U * Real.log N := by
    simpa only [Nat.floor_natCast, Real.norm_of_nonneg (zero_le_one.trans partial_euler_trivial_lower_bound),
      Real.norm_of_nonneg hLogN] using hUpper N hNReal
  have hEY : L * Real.log Y ≤ partial_euler_product Y := by
    simpa only [Nat.floor_natCast, Real.norm_of_nonneg (zero_le_one.trans partial_euler_trivial_lower_bound),
      Real.norm_of_nonneg hLogY.le] using hLower Y (by linarith)
  have hEYPos : 0 < partial_euler_product Y := lt_of_lt_of_le zero_lt_one partial_euler_trivial_lower_bound
  calc
    _ ≤ (U * Real.log N) / partial_euler_product Y := div_le_div_of_nonneg_right hEN hEYPos.le
    _ ≤ (U * Real.log N) / (L * Real.log Y) :=
      div_le_div_of_nonneg_left (mul_nonneg hU.le hLogN) (mul_pos hL hLogY) hEY
    _ = (U / L) * Real.log N / Real.log Y := by ring

theorem extract_rough_divisor_packet (A P : Finset ℕ) (N Y H q s t : ℕ) (M η : ℝ)
    (hq : 0 < q) (hM : 0 < M) (hη : 0 < η) (hY : 1 ≤ Y) (hYN : Y ≤ N)
    (hA : A ⊆ Finset.Icc 1 N) (hmin : ∀ n ∈ A, M ≤ (n : ℝ))
    (hdiv : ∀ n ∈ A, q ∣ n) (hMultiplicity : ∀ n ∈ A, primePowerMultiplicity N n ≤ t)
    (hP : ∀ p ∈ P, p.Prime ∧ H ≤ p ∧ p ≤ Y)
    (hMass : η ≤ (q : ℝ) * (reciprocalSum A : ℝ))
    (hBudget : (N : ℝ) / M * (Real.exp (-(∑ p ∈ P, (p : ℝ)⁻¹)) +
      Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * s)) +
      (q : ℝ) / M * (Y : ℝ) ^ (2 * s) ≤ η / 2) :
    ∃ d : ℕ, 0 < d ∧ ∃ F : Finset ℕ, F ⊆ A ∧ F.Nonempty ∧
      (∀ n ∈ F, q * d ∣ n ∧ n ≤ (q * d) * Y ^ t ∧ H * (q * d) ≤ n) ∧
      η / (2 * (partial_euler_product N / partial_euler_product Y)) ≤
        ((q * d : ℕ) : ℝ) * (reciprocalSum F : ℝ) := by
  classical
  let G := A.filter (fun n => ∃ p ∈ P, p ∣ n / q)
  let B := A.filter (fun n => ∀ p ∈ P, ¬ p ∣ n / q)
  let C := partial_euler_product N / partial_euler_product Y
  have hC : 0 < C := div_pos
    (lt_of_lt_of_le zero_lt_one partial_euler_trivial_lower_bound)
    (lt_of_lt_of_le zero_lt_one partial_euler_trivial_lower_bound)
  have hComplement : A.filter (fun n => ¬ ∃ p ∈ P, p ∣ n / q) = B := by
    ext n
    simp [B]
  have hPartition : (reciprocalSum G : ℝ) + (reciprocalSum B : ℝ) = (reciprocalSum A : ℝ) := by
    simp only [reciprocalSum_real]
    have hh := Finset.sum_filter_add_sum_filter_not A (fun n => ∃ p ∈ P, p ∣ n / q)
      (fun n => (1 : ℝ) / n)
    rw [hComplement] at hh
    exact hh
  have hBad : (q : ℝ) * (reciprocalSum B : ℝ) ≤ η / 2 :=
    (sifted_quotient_reciprocal_bound A P N q Y s M hq hM hY hA hmin hdiv
      (fun p hp => ⟨(hP p hp).1, (hP p hp).2.2⟩)).trans hBudget
  have hGood : η / 2 ≤ (q : ℝ) * (reciprocalSum G : ℝ) := by
    nlinarith only [hPartition, hBad, hMass]
  let f := fun n => roughCofactor Y (n / q)
  let w := fun n : ℕ => (q : ℝ) * (n : ℝ)⁻¹
  have hGoodSum : η / 2 ≤ ∑ n ∈ G, w n := by
    simpa only [reciprocalSum_real, Finset.mul_sum, one_div, w] using hGood
  have hGsub : G ⊆ A := Finset.filter_subset _ _
  have hRecip : (∑ d ∈ G.image f, (d : ℝ)⁻¹) ≤ C :=
    roughCofactor_image_reciprocal_bound G N Y q hq hYN (hGsub.trans hA)
      (fun n hn => hdiv n (hGsub hn))
  obtain ⟨d, hd, hFiber⟩ := exists_scaled_fiber_mass G f w (η / 2) C (half_pos hη) hC
    (fun n hn => roughCofactor_pos Y (n / q)) (fun n hn => by dsimp [w]; positivity)
    hGoodSum hRecip
  let F := G.filter (fun n => f n = d)
  have hFsub : F ⊆ A := (Finset.filter_subset _ _).trans hGsub
  have hSum : (∑ n ∈ F, w n) = (q : ℝ) * (reciprocalSum F : ℝ) := by
    simp only [reciprocalSum_real, Finset.mul_sum, one_div, w]
  change (η / 2) / C ≤ (d : ℝ) * ∑ n ∈ F, w n at hFiber
  rw [hSum] at hFiber
  have hFmass : η / (2 * C) ≤ ((q * d : ℕ) : ℝ) * (reciprocalSum F : ℝ) := by
    calc
      _ = (η / 2) / C := by ring
      _ ≤ (d : ℝ) * ((q : ℝ) * (reciprocalSum F : ℝ)) := hFiber
      _ = _ := by rw [Nat.cast_mul]; ring
  have hFne : F.Nonempty := by
    by_contra hEmpty
    have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hEmpty
    rw [hEmpty, reciprocalSum_empty, Rat.cast_zero, mul_zero] at hFmass
    exact (not_le_of_gt (div_pos hη (mul_pos (by norm_num) hC))) hFmass
  have hdPos : 0 < d := by
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hd
    exact roughCofactor_pos Y (n / q)
  refine ⟨d, hdPos, F, hFsub, hFne, ?_, hFmass⟩
  intro n hn
  obtain ⟨hnG, hfn⟩ := Finset.mem_filter.mp hn
  have hnA := hGsub hnG
  obtain ⟨p, hp, hpn⟩ := (Finset.mem_filter.mp hnG).2
  have hnPos := (Finset.mem_Icc.mp (hA hnA)).1
  have hnN := (Finset.mem_Icc.mp (hA hnA)).2
  have hh := roughCofactor_scaled_bounds_of_multiplicity N Y H q n t p hq hnPos hnN
    (hdiv n hnA) hY (hMultiplicity n hnA) (hP p hp).1 hpn (hP p hp).2.1 (hP p hp).2.2
  change roughCofactor Y (n / q) = d at hfn
  rw [hfn] at hh
  exact hh

theorem extract_nearby_dense_cofactor_packet (A P : Finset ℕ) (N Y H q s t : ℕ)
    (c η K : ℝ) (h : ℤ) (hN : 0 < N) (hq : 0 < q) (hc : 0 < c) (hη : 0 < η)
    (hY : 1 ≤ Y) (hYN : Y ≤ N)
    (hA : A ⊆ Finset.Icc 1 N) (hmin : ∀ n ∈ A, c * N ≤ (n : ℝ))
    (hdiv : ∀ n ∈ A, q ∣ n) (hMultiplicity : ∀ n ∈ A, primePowerMultiplicity N n ≤ t)
    (hP : ∀ p ∈ P, p.Prime ∧ H ≤ p ∧ p ≤ Y)
    (hMass : η ≤ (q : ℝ) * (reciprocalSum A : ℝ))
    (hGood : ∀ n ∈ A, |((h : ZMod n).valMinAbs : ℝ)| < K / 2)
    (hKSize : K * (Y : ℝ) ^ t ≤ c * N)
    (hBudget : (N : ℝ) / (c * N) * (Real.exp (-(∑ p ∈ P, (p : ℝ)⁻¹)) +
      Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * s)) +
      (q : ℝ) / (c * N) * (Y : ℝ) ^ (2 * s) ≤ η / 2) :
    ∃ J : ℕ, ∃ T : Finset ℕ, ∃ x : ℤ,
      H ≤ J ∧ T ⊆ Finset.Icc 1 J ∧
      (c * (η / (2 * (partial_euler_product N / partial_euler_product Y)))) * J ≤ (T.card : ℝ) ∧
      |(x : ℝ) - h| < K / 2 ∧ (q : ℤ) ∣ x ∧ ∀ n ∈ T, (n : ℤ) ∣ x := by
  classical
  have hM : 0 < c * (N : ℝ) := mul_pos hc (by exact_mod_cast hN)
  obtain ⟨d, hd, F, hFA, hFne, hBounds, hFmass⟩ := extract_rough_divisor_packet
    A P N Y H q s t (c * N) η hq hM hη hY hYN hA hmin hdiv hMultiplicity hP hMass hBudget
  have hqd : 0 < q * d := Nat.mul_pos hq hd
  have hFdiv : ∀ n ∈ F, q * d ∣ n := fun n hn => (hBounds n hn).1
  obtain ⟨n₀, hn₀⟩ := hFne
  have hFne : F.Nonempty := ⟨n₀, hn₀⟩
  have hpow : (0 : ℝ) < (Y : ℝ) ^ t := pow_pos (by exact_mod_cast hY) t
  have hUpper : (n₀ : ℝ) ≤ ((q * d : ℕ) : ℝ) * (Y : ℝ) ^ t := by
    exact_mod_cast (hBounds n₀ hn₀).2.1
  have hKdiv : K ≤ ((q * d : ℕ) : ℝ) :=
    (mul_le_mul_iff_of_pos_right hpow).mp (hKSize.trans ((hmin n₀ (hFA hn₀)).trans hUpper))
  obtain ⟨x, hx, hxd, hxF⟩ := packet_nearby_multiple F (q * d) h K hFne hKdiv hFdiv
    (fun n hn => hGood n (hFA hn))
  let T := F.image (fun n => n / (q * d))
  let J := N / (q * d)
  have hTsub : T ⊆ Finset.Icc 1 J := quotient_packet_subset_prefix F N (q * d) hqd
    (hFA.trans hA) hFdiv
  have hHJ : H ≤ J := by
    have hHquot : H ≤ n₀ / (q * d) := (Nat.le_div_iff_mul_le hqd).mpr (hBounds n₀ hn₀).2.2
    exact hHquot.trans (Finset.mem_Icc.mp (hTsub (Finset.mem_image.mpr ⟨n₀, hn₀, rfl⟩))).2
  refine ⟨J, T, x, hHJ, hTsub, ?_, hx, ?_, ?_⟩
  · exact cofactor_packet_density F N (q * d) c _ hN hc (hFA.trans hA)
      (fun n hn => hmin n (hFA hn)) hFdiv hFmass
  · exact dvd_trans (by exact_mod_cast (dvd_mul_right q d)) hxd
  · intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    exact dvd_trans (by exact_mod_cast (Nat.div_dvd_of_dvd (hFdiv n hn))) (hxF n hn)

theorem uniform_sieve_remainder (H J Y k : ℕ) (P : Finset ℕ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hHJ : H ≤ J)
    (hTail : Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * k) ≤ δ / 4)
    (hCount : (Y : ℝ) ^ (2 * k) ≤ δ * H / 4) :
    J * Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * k) +
      (Y : ℝ) ^ (2 * k) ≤ δ * J / 2 := by
  have hTailJ := mul_le_mul_of_nonneg_left hTail (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
  rw [← mul_div_assoc] at hTailJ
  have hHJReal : (H : ℝ) ≤ J := by exact_mod_cast hHJ
  have hScale := mul_le_mul_of_nonneg_left hHJReal hδ
  nlinarith only [hTailJ, hCount, hScale]

theorem short_interval_difference_lt (K c : ℝ) (x y : ℤ) (R : ℕ)
    (hK : K ≤ R) (hx : |(x : ℝ) - c| < K / 2) (hy : |(y : ℝ) - c| < K / 2) :
    (x - y).natAbs < R := by
  have hh : |(x : ℝ) - y| < (R : ℝ) := by
    calc
      _ ≤ |(x : ℝ) - c| + |(y : ℝ) - c| := by
        simpa only [abs_sub_comm c (y : ℝ)] using abs_sub_le (x : ℝ) c (y : ℝ)
      _ < K / 2 + K / 2 := add_lt_add hx hy
      _ = K := by ring
      _ ≤ R := hK
  rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs]
  exact_mod_cast hh

theorem common_nearby_multiple_of_dense_packets (D P : Finset ℕ) (H Y k Z : ℕ)
    (δ K : ℝ) (h : ℤ) (hH : 1 ≤ H) (hY : 1 ≤ Y) (hZ : 1 ≤ Z)
    (hδ : 0 < δ) (hK : 0 < K) (hKR : K ≤ (Z ^ Z : ℕ))
    (hP : ∀ p ∈ P, p.Prime ∧ Z ≤ p ∧ p ≤ Y)
    (hTail : Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * k) ≤ δ / 4)
    (hCount : (Y : ℝ) ^ (2 * k) ≤ δ * H / 4)
    (hPrimeMass : 1 ≤ (∑ p ∈ P, (p : ℝ)⁻¹) - 2 * Real.log (2 / δ))
    (hPackets : ∀ q ∈ D, ∃ J : ℕ, ∃ T : Finset ℕ, ∃ x : ℤ,
      H ≤ J ∧ T ⊆ Finset.Icc 1 J ∧ δ * J ≤ (T.card : ℝ) ∧
      |(x : ℝ) - h| < K / 2 ∧ (q : ℤ) ∣ x ∧ ∀ n ∈ T, (n : ℤ) ∣ x) :
    ∃ x : ℤ, |(x : ℝ) - h| < K / 2 ∧ ∀ q ∈ D, (q : ℤ) ∣ x := by
  classical
  by_cases hD : D.Nonempty
  · obtain ⟨q₀, hq₀⟩ := hD
    obtain ⟨J₀, T₀, x₀, hHJ₀, hT₀, hDense₀, hx₀, _hqx₀, hDiv₀⟩ := hPackets q₀ hq₀
    refine ⟨x₀, hx₀, ?_⟩
    intro q hq
    obtain ⟨J, T, x, hHJ, hT, hDense, hx, hqx, hDiv⟩ := hPackets q hq
    have heq : x₀ = x := eq_of_dense_prime_support J₀ J Y k Z T₀ T P δ δ x₀ x
      (hH.trans hHJ₀) (hH.trans hHJ) hδ hδ hT₀ hT hY hZ hP hDense₀ hDense
      (uniform_sieve_remainder H J₀ Y k P δ hδ.le hHJ₀ hTail hCount)
      (uniform_sieve_remainder H J Y k P δ hδ.le hHJ hTail hCount)
      (by linarith only [hPrimeMass]) hDiv₀ hDiv
      (short_interval_difference_lt K h x₀ x (Z ^ Z) hKR hx₀ hx)
    rw [heq]
    exact hqx
  · refine ⟨h, ?_, ?_⟩
    · simpa only [sub_self, abs_zero] using half_pos hK
    · intro q hq
      exact False.elim (hD ⟨q, hq⟩)

def primeBand (a b : ℕ) : Finset ℕ := (Finset.Icc (a + 1) b).filter Nat.Prime

theorem primeBand_reciprocal_eq (a b : ℕ) (hab : a ≤ b) :
    (∑ p ∈ primeBand a b, (p : ℝ)⁻¹) =
      (∑ p ∈ (Finset.Icc 1 b).filter Nat.Prime, (p : ℝ)⁻¹) -
      (∑ p ∈ (Finset.Icc 1 a).filter Nat.Prime, (p : ℝ)⁻¹) := by
  have hSub : (Finset.Icc 1 a).filter Nat.Prime ⊆ (Finset.Icc 1 b).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hab)
  have hDiff : ((Finset.Icc 1 b).filter Nat.Prime) \ ((Finset.Icc 1 a).filter Nat.Prime) =
      primeBand a b := by
    ext p
    simp only [primeBand, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
    by_cases hp : p.Prime
    · simp only [hp, and_true]
      omega
    · simp only [hp, and_false, and_true, not_false_eq_true]
  rw [← hDiff]
  exact Finset.sum_sdiff_eq_sub hSub

theorem tendsto_prime_mertens_error_nat :
    Tendsto (fun N : ℕ => (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ)⁻¹) -
      (Real.log (Real.log N) + meissel_mertens)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ => (Real.log x)⁻¹) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  simpa only [Function.comp_def, prime_summatory, Nat.floor_natCast] using
    (prime_reciprocal.trans_tendsto hlim).comp tendsto_natCast_atTop_atTop

theorem exists_uniform_primeBand_error :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ a b : ℕ, B ≤ a → a ≤ b →
      |(∑ p ∈ primeBand a b, (p : ℝ)⁻¹) -
        (Real.log (Real.log b) - Real.log (Real.log a))| ≤ 2 := by
  have hBound : ∀ᶠ N : ℕ in atTop,
      |(∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ)⁻¹) -
        (Real.log (Real.log N) + meissel_mertens)| < 1 := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
      tendsto_prime_mertens_error_nat.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
  obtain ⟨B, hB⟩ := eventually_atTop.mp hBound
  refine ⟨max B 2, le_max_right _ _, ?_⟩
  intro a b ha hab
  have hA := (abs_lt.mp (hB a ((le_max_left _ _).trans ha)))
  have hBB := (abs_lt.mp (hB b (((le_max_left _ _).trans ha).trans hab)))
  rw [primeBand_reciprocal_eq a b hab, abs_le]
  constructor <;> linarith only [hA.1, hA.2, hBB.1, hBB.2]

theorem primeBand_sift_factor_bound (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b)
    (hMass : Real.log (Real.log b) - Real.log (Real.log a) - 2 ≤
      ∑ p ∈ primeBand a b, (p : ℝ)⁻¹) :
    Real.exp (-(∑ p ∈ primeBand a b, (p : ℝ)⁻¹)) ≤
      Real.exp 2 * Real.log a / Real.log b := by
  have hLogA : 0 < Real.log a := Real.log_pos (by exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num : 1 < 2) ha))
  have hLogB : 0 < Real.log b := Real.log_pos (by exact_mod_cast (Nat.lt_of_lt_of_le (by norm_num : 1 < 2) (ha.trans hab)))
  have he := Real.exp_le_exp.mpr (neg_le_neg hMass)
  have hExponent : -(Real.log (Real.log b) - Real.log (Real.log a) - 2) =
      (2 + Real.log (Real.log a)) - Real.log (Real.log b) := by ring
  rw [hExponent, Real.exp_sub, Real.exp_add, Real.exp_log hLogA, Real.exp_log hLogB] at he
  exact he

noncomputable def sieveLevel (N : ℕ) : ℕ :=
  ⌈10 * Real.log (Real.log N) / Real.log 2⌉₊

theorem sieveLevel_lower (N : ℕ) :
    10 * Real.log (Real.log N) ≤ (sieveLevel N : ℝ) * Real.log 2 := by
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp (Nat.le_ceil _)

theorem sieveLevel_upper (N : ℕ) (hLog : 0 ≤ Real.log (Real.log N)) :
    (sieveLevel N : ℝ) ≤ 10 * Real.log (Real.log N) / Real.log 2 + 1 := by
  exact (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) hLog)
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)).le

theorem sieveLevel_tail_bound (N : ℕ) (P : Finset ℕ)
    (hSum : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ 2 * Real.log (Real.log N)) :
    Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * sieveLevel N) ≤
      Real.exp (-16 * Real.log (Real.log N)) := by
  have hPower : (2 : ℝ) ^ (2 * sieveLevel N) =
      Real.exp (((2 * sieveLevel N : ℕ) : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hPower, ← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  nlinarith only [hSum, sieveLevel_lower N]

theorem eventually_sieveLevel_tail_bound :
    ∀ᶠ N : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ N) →
      Real.exp (2 * ∑ p ∈ P, (p : ℝ)⁻¹) / (2 : ℝ) ^ (2 * sieveLevel N) ≤
        Real.exp (-16 * Real.log (Real.log N)) := by
  filter_upwards [eventually_primePower_reciprocal_bound] with N hN P hP
  apply sieveLevel_tail_bound
  have hSub : P ⊆ (Finset.Icc 1 N).filter IsPrimePow := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hP p hp).1.one_le, (hP p hp).2⟩,
      (hP p hp).1.isPrimePow⟩
  have hSum : (∑ p ∈ P, (p : ℝ)⁻¹) ≤
      ∑ p ∈ (Finset.Icc 1 N).filter IsPrimePow, (p : ℝ)⁻¹ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hSub
    intro p hp hpnot
    positivity
  exact hSum.trans (by simpa only [one_div] using hN)

theorem log_floor_exp_bounds (x : ℝ) (hx : 0 ≤ x) :
    x - Real.log 2 ≤ Real.log (⌊Real.exp x⌋₊ : ℕ) ∧
      Real.log (⌊Real.exp x⌋₊ : ℕ) ≤ x := by
  have hexp : 1 ≤ Real.exp x := Real.one_le_exp hx
  have hFloor : 1 ≤ ⌊Real.exp x⌋₊ := (Nat.one_le_floor_iff (Real.exp x)).mpr hexp
  have hFloorReal : (1 : ℝ) ≤ (⌊Real.exp x⌋₊ : ℕ) := by exact_mod_cast hFloor
  have hFloorLower : Real.exp x / 2 ≤ (⌊Real.exp x⌋₊ : ℕ) := by
    have hh := Nat.lt_floor_add_one (Real.exp x)
    linarith only [hh, hFloorReal]
  constructor
  · have hh := Real.log_le_log (div_pos (Real.exp_pos x) (by norm_num)) hFloorLower
    rw [Real.log_div (Real.exp_ne_zero x) (by norm_num), Real.log_exp] at hh
    exact hh
  · have hh := Real.log_le_log (lt_of_lt_of_le zero_lt_one hFloorReal)
      (Nat.floor_le (Real.exp_nonneg x))
    rw [Real.log_exp] at hh
    exact hh

noncomputable def localizationPower (N : ℕ) : ℝ := (Real.log N) ^ (4 / 5 : ℝ)

noncomputable def localizationRoughBound (N : ℕ) : ℕ :=
  ⌊Real.exp (localizationPower N / (2 * (Real.log (Real.log N)) ^ 2))⌋₊

noncomputable def localizationMediumBound (N : ℕ) : ℕ :=
  ⌊Real.exp (localizationPower N / (Real.log (Real.log N)) ^ 8)⌋₊

noncomputable def localizationCommonBound (N : ℕ) : ℕ :=
  ⌊Real.exp (localizationPower N / (8 * (Real.log (Real.log N)) ^ 10))⌋₊

noncomputable def localizationPrimeLower (N : ℕ) : ℕ := ⌈Real.log N⌉₊

theorem tendsto_loglog_pow_div_localizationPower (k : ℕ) :
    Tendsto (fun N : ℕ => (Real.log (Real.log N)) ^ k / localizationPower N) atTop (𝓝 0) := by
  simpa only [Function.comp_def, localizationPower, Real.rpow_natCast] using
    ((isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 4 / 5)).tendsto_div_nhds_zero).comp
      tendsto_log_coe_at_top

theorem tendsto_localizationPower_div_loglog_pow (k : ℕ) :
    Tendsto (fun N : ℕ => localizationPower N / (Real.log (Real.log N)) ^ k) atTop atTop := by
  have hPos : ∀ᶠ N : ℕ in atTop,
      0 < (Real.log (Real.log N)) ^ k / localizationPower N := by
    filter_upwards [tendsto_log_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ)),
      tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))] with N hLL hL
    exact div_pos (pow_pos hLL k) (Real.rpow_pos_of_pos hL _)
  have hSmall : Tendsto (fun N : ℕ => (Real.log (Real.log N)) ^ k / localizationPower N)
      atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_loglog_pow_div_localizationPower k, hPos⟩
  convert hSmall.inv_tendsto_nhdsGT_zero using 1
  funext N
  change localizationPower N / (Real.log (Real.log N)) ^ k =
    ((Real.log (Real.log N)) ^ k / localizationPower N)⁻¹
  rw [inv_div]

theorem tendsto_localizationRoughBound : Tendsto localizationRoughBound atTop atTop := by
  have hh := (tendsto_localizationPower_div_loglog_pow 2).atTop_div_const (by norm_num : (0 : ℝ) < 2)
  apply tendsto_nat_floor_atTop.comp
  apply Real.tendsto_exp_atTop.comp
  simpa only [div_div, mul_comm] using hh

theorem tendsto_localizationMediumBound : Tendsto localizationMediumBound atTop atTop := by
  exact tendsto_nat_floor_atTop.comp (Real.tendsto_exp_atTop.comp
    (tendsto_localizationPower_div_loglog_pow 8))

theorem tendsto_localizationCommonBound : Tendsto localizationCommonBound atTop atTop := by
  have hh := (tendsto_localizationPower_div_loglog_pow 10).atTop_div_const (by norm_num : (0 : ℝ) < 8)
  apply tendsto_nat_floor_atTop.comp
  apply Real.tendsto_exp_atTop.comp
  simpa only [div_div, mul_comm] using hh

theorem eventually_sieveLevel_le_loglog_sq :
    ∀ᶠ N : ℕ in atTop, (sieveLevel N : ℝ) ≤ (Real.log (Real.log N)) ^ 2 := by
  filter_upwards [tendsto_log_log_coe_at_top.eventually
    (eventually_ge_atTop (max (1 : ℝ) (10 / Real.log 2 + 1)))] with N hLL
  have hOne : 1 ≤ Real.log (Real.log N) := (le_max_left _ _).trans hLL
  have hConst : 10 / Real.log 2 + 1 ≤ Real.log (Real.log N) := (le_max_right _ _).trans hLL
  have hUpper := sieveLevel_upper N (zero_le_one.trans hOne)
  have hMul := mul_le_mul_of_nonneg_right hConst (zero_le_one.trans hOne)
  have hRewrite : 10 * Real.log (Real.log N) / Real.log 2 =
      (10 / Real.log 2) * Real.log (Real.log N) := by ring
  rw [hRewrite] at hUpper
  nlinarith only [hUpper, hMul, hOne]

theorem localizationPrimeLower_power_gt (N : ℕ)
    (hLog : 1 ≤ Real.log N) (hLL : 1 < Real.log (Real.log N)) :
    (N : ℝ) < ((localizationPrimeLower N ^ localizationPrimeLower N : ℕ) : ℝ) := by
  have hZ : Real.log N ≤ (localizationPrimeLower N : ℝ) := Nat.le_ceil _
  have hZOne : (1 : ℝ) ≤ localizationPrimeLower N := hLog.trans hZ
  have hZLog : Real.log (Real.log N) ≤ Real.log (localizationPrimeLower N) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one hLog) hZ
  have hExponent : Real.log N < (localizationPrimeLower N : ℝ) * Real.log (localizationPrimeLower N) := by
    have hLogPos : (0 : ℝ) < Real.log N := lt_of_lt_of_le zero_lt_one hLog
    have hProd := mul_le_mul_of_nonneg_left hZLog (le_trans (by norm_num) hZOne)
    nlinarith only [hProd, hZ, hLL, hLogPos]
  have hNatPos : 0 < N := by
    by_contra hN
    have hN : N = 0 := Nat.eq_zero_of_not_pos hN
    norm_num [hN] at hLog
  have hNReal : (0 : ℝ) < N := by exact_mod_cast hNatPos
  have hh := Real.exp_lt_exp.mpr hExponent
  simpa only [Real.exp_log hNReal, Real.exp_nat_mul,
    Real.exp_log (lt_of_lt_of_le zero_lt_one hZOne), Nat.cast_pow] using hh

theorem floor_exp_pow_le (x b : ℝ) (a : ℕ) (hx : 0 ≤ x) (haxb : (a : ℝ) * x ≤ b) :
    ((⌊Real.exp x⌋₊ : ℕ) : ℝ) ^ a ≤ Real.exp b := by
  have hFloorPos : (0 : ℝ) < (⌊Real.exp x⌋₊ : ℕ) := by
    have hFloor : 1 ≤ ⌊Real.exp x⌋₊ := (Nat.one_le_floor_iff _).mpr (Real.one_le_exp hx)
    exact_mod_cast hFloor
  have hExponent := (mul_le_mul_of_nonneg_left (log_floor_exp_bounds x hx).2
    (Nat.cast_nonneg a : (0 : ℝ) ≤ a)).trans haxb
  have he := Real.exp_le_exp.mpr hExponent
  rw [Real.exp_nat_mul, Real.exp_log hFloorPos] at he
  exact he

theorem floor_exp_le_nat (N : ℕ) (x : ℝ) (hN : 0 < N) (hx : x ≤ Real.log N) :
    ⌊Real.exp x⌋₊ ≤ N := by
  have hh : ((⌊Real.exp x⌋₊ : ℕ) : ℝ) ≤ N := by
    calc
      _ ≤ Real.exp x := Nat.floor_le (Real.exp_nonneg x)
      _ ≤ Real.exp (Real.log N) := Real.exp_le_exp.mpr hx
      _ = N := Real.exp_log (by exact_mod_cast hN)
  exact_mod_cast hh

theorem localizationRough_log_bounds (N : ℕ) (hLL : 1 ≤ Real.log (Real.log N))
    (hGrowth : 4 * Real.log 2 * (Real.log (Real.log N)) ^ 2 ≤ localizationPower N) :
    localizationPower N / (4 * (Real.log (Real.log N)) ^ 2) ≤ Real.log (localizationRoughBound N) ∧
      Real.log (localizationRoughBound N) ≤ localizationPower N / (2 * (Real.log (Real.log N)) ^ 2) := by
  have hEllPos : 0 < Real.log (Real.log N) := lt_of_lt_of_le zero_lt_one hLL
  have hU : 0 ≤ localizationPower N := Real.rpow_nonneg (log_nat_nonneg N) _
  have hx : 0 ≤ localizationPower N / (2 * (Real.log (Real.log N)) ^ 2) := by positivity
  have hBounds := log_floor_exp_bounds _ hx
  change localizationPower N / (2 * (Real.log (Real.log N)) ^ 2) - Real.log 2 ≤
      Real.log (localizationRoughBound N) ∧ Real.log (localizationRoughBound N) ≤
      localizationPower N / (2 * (Real.log (Real.log N)) ^ 2) at hBounds
  have hLog : 2 * Real.log 2 ≤ localizationPower N / (2 * (Real.log (Real.log N)) ^ 2) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Real.log (Real.log N)) ^ 2)).mpr
    nlinarith only [hGrowth]
  refine ⟨?_, hBounds.2⟩
  have hHalf : localizationPower N / (4 * (Real.log (Real.log N)) ^ 2) =
      (localizationPower N / (2 * (Real.log (Real.log N)) ^ 2)) / 2 := by ring
  rw [hHalf]
  linarith only [hBounds.1, hLog]

theorem localizationRough_power_bound (N a : ℕ) (B : ℝ)
    (hLL : 0 < Real.log (Real.log N))
    (ha : (a : ℝ) ≤ B * (Real.log (Real.log N)) ^ 2) :
    (localizationRoughBound N : ℝ) ^ a ≤ Real.exp (B * localizationPower N / 2) := by
  have hU : 0 ≤ localizationPower N := Real.rpow_nonneg (log_nat_nonneg N) _
  have hx : 0 ≤ localizationPower N / (2 * (Real.log (Real.log N)) ^ 2) := by positivity
  apply floor_exp_pow_le _ _ a hx
  calc
    _ ≤ (B * (Real.log (Real.log N)) ^ 2) *
        (localizationPower N / (2 * (Real.log (Real.log N)) ^ 2)) :=
      mul_le_mul_of_nonneg_right ha hx
    _ = B * localizationPower N / 2 := by field_simp [hLL.ne']

theorem localizationCommon_sieve_cost (N : ℕ) (hLL : 0 < Real.log (Real.log N))
    (hLevel : (sieveLevel N : ℝ) ≤ (Real.log (Real.log N)) ^ 2) :
    (localizationCommonBound N : ℝ) ^ (2 * sieveLevel N) ≤
      Real.exp (localizationPower N / (4 * (Real.log (Real.log N)) ^ 8)) := by
  have hU : 0 ≤ localizationPower N := Real.rpow_nonneg (log_nat_nonneg N) _
  have hx : 0 ≤ localizationPower N / (8 * (Real.log (Real.log N)) ^ 10) := by positivity
  apply floor_exp_pow_le _ _ _ hx
  have hScale : ((2 * sieveLevel N : ℕ) : ℝ) ≤ 2 * (Real.log (Real.log N)) ^ 2 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using mul_le_mul_of_nonneg_left hLevel (by norm_num : (0 : ℝ) ≤ 2)
  calc
    _ ≤ (2 * (Real.log (Real.log N)) ^ 2) *
        (localizationPower N / (8 * (Real.log (Real.log N)) ^ 10)) :=
      mul_le_mul_of_nonneg_right hScale hx
    _ = localizationPower N / (4 * (Real.log (Real.log N)) ^ 8) := by field_simp [hLL.ne']; ring

theorem eventually_localizationRoughBound_le :
    ∀ᶠ N : ℕ in atTop, localizationRoughBound N ≤ N := by
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    tendsto_log_coe_at_top.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_log_log_coe_at_top.eventually (eventually_ge_atTop (1 : ℝ))] with N hN hL hLL
  apply floor_exp_le_nat N _ hN
  have hU : 0 ≤ localizationPower N := Real.rpow_nonneg (log_nat_nonneg N) _
  have hUL : localizationPower N ≤ Real.log N := by
    simpa only [localizationPower, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (4 / 5 : ℝ) ≤ 1)
  have hDen : 1 ≤ 2 * (Real.log (Real.log N)) ^ 2 := by nlinarith [sq_nonneg (Real.log (Real.log N) - 1)]
  exact (div_le_self hU hDen).trans hUL

theorem localizationMedium_Rough_ratio_bound (N : ℕ)
    (hL : 0 < Real.log N) (hLL : 2 ≤ Real.log (Real.log N))
    (hGrowth : 4 * Real.log 2 * (Real.log (Real.log N)) ^ 2 ≤ localizationPower N) :
    localizationMediumBound N ≤ localizationRoughBound N ∧
      Real.log (localizationMediumBound N) / Real.log (localizationRoughBound N) ≤
        4 / (Real.log (Real.log N)) ^ 6 := by
  have hEllPos : 0 < Real.log (Real.log N) := lt_of_lt_of_le (by norm_num) hLL
  have hU : 0 < localizationPower N := Real.rpow_pos_of_pos hL _
  have hPow : (2 : ℝ) ≤ (Real.log (Real.log N)) ^ 6 := by
    calc
      _ ≤ (2 : ℝ) ^ 6 := by norm_num
      _ ≤ (Real.log (Real.log N)) ^ 6 := by gcongr
  have hDen : 2 * (Real.log (Real.log N)) ^ 2 ≤ (Real.log (Real.log N)) ^ 8 := by
    nlinarith only [mul_le_mul_of_nonneg_right hPow (sq_nonneg (Real.log (Real.log N)))]
  have hx8 : 0 ≤ localizationPower N / (Real.log (Real.log N)) ^ 8 := by positivity
  have hLogH : Real.log (localizationMediumBound N) ≤
      localizationPower N / (Real.log (Real.log N)) ^ 8 := (log_floor_exp_bounds _ hx8).2
  have hBounds := localizationRough_log_bounds N (by linarith) hGrowth
  have hLogY : 0 < Real.log (localizationRoughBound N) :=
    lt_of_lt_of_le (by positivity) hBounds.1
  constructor
  · apply Nat.floor_mono
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_left hU.le (by positivity) hDen
  · apply (div_le_iff₀ hLogY).mpr
    calc
      _ ≤ localizationPower N / (Real.log (Real.log N)) ^ 8 := hLogH
      _ = (4 / (Real.log (Real.log N)) ^ 6) *
          (localizationPower N / (4 * (Real.log (Real.log N)) ^ 2)) := by field_simp [hEllPos.ne']
      _ ≤ (4 / (Real.log (Real.log N)) ^ 6) * Real.log (localizationRoughBound N) :=
        mul_le_mul_of_nonneg_left hBounds.1 (by positivity)

theorem eventually_localization_medium_sift_bound :
    ∀ᶠ N : ℕ in atTop,
      localizationMediumBound N ≤ localizationRoughBound N ∧
      Real.exp (-(∑ p ∈ primeBand (localizationMediumBound N) (localizationRoughBound N), (p : ℝ)⁻¹)) ≤
        4 * Real.exp 2 / (Real.log (Real.log N)) ^ 6 := by
  obtain ⟨B, hB2, hB⟩ := exists_uniform_primeBand_error
  filter_upwards [tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_log_log_coe_at_top.eventually (eventually_ge_atTop (2 : ℝ)),
    (tendsto_localizationPower_div_loglog_pow 2).eventually (eventually_ge_atTop (4 * Real.log 2)),
    tendsto_localizationMediumBound.eventually (eventually_ge_atTop B)] with N hL hLL hRatio hHB
  have hEllPos : 0 < Real.log (Real.log N) := lt_of_lt_of_le (by norm_num) hLL
  have hGrowth : 4 * Real.log 2 * (Real.log (Real.log N)) ^ 2 ≤ localizationPower N :=
    (le_div_iff₀ (sq_pos_of_pos hEllPos)).mp hRatio
  have hBounds := localizationMedium_Rough_ratio_bound N hL hLL hGrowth
  have hError := (abs_le.mp (hB _ _ hHB hBounds.1)).1
  have hMass : Real.log (Real.log (localizationRoughBound N)) -
      Real.log (Real.log (localizationMediumBound N)) - 2 ≤
      ∑ p ∈ primeBand (localizationMediumBound N) (localizationRoughBound N), (p : ℝ)⁻¹ := by
    linarith only [hError]
  refine ⟨hBounds.1, ?_⟩
  calc
    _ ≤ Real.exp 2 * Real.log (localizationMediumBound N) / Real.log (localizationRoughBound N) :=
      primeBand_sift_factor_bound _ _ (hB2.trans hHB) hBounds.1 hMass
    _ = Real.exp 2 * (Real.log (localizationMediumBound N) / Real.log (localizationRoughBound N)) := by ring
    _ ≤ Real.exp 2 * (4 / (Real.log (Real.log N)) ^ 6) :=
      mul_le_mul_of_nonneg_left hBounds.2 (Real.exp_nonneg _)
    _ = _ := by ring

theorem localizationRough_q_sieve_cost (N q : ℕ) (c : ℝ) (hc : 0 < c)
    (hN : 0 < N) (hLL : 0 < Real.log (Real.log N))
    (hLevel : (sieveLevel N : ℝ) ≤ (Real.log (Real.log N)) ^ 2)
    (hq : (q : ℝ) ≤ smoothCutoff 6 N) :
    (q : ℝ) / (c * N) * (localizationRoughBound N : ℝ) ^ (2 * sieveLevel N) ≤
      Real.exp (-5 * localizationPower N) / c := by
  have hNReal : (0 : ℝ) < N := by exact_mod_cast hN
  have hLevel2 : ((2 * sieveLevel N : ℕ) : ℝ) ≤ 2 * (Real.log (Real.log N)) ^ 2 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using mul_le_mul_of_nonneg_left hLevel (by norm_num : (0 : ℝ) ≤ 2)
  have hPow := localizationRough_power_bound N (2 * sieveLevel N) 2 hLL hLevel2
  have hTwo : 2 * localizationPower N / 2 = localizationPower N := by ring
  rw [hTwo] at hPow
  have hQ : (q : ℝ) ≤ (N : ℝ) * Real.exp (-6 * localizationPower N) := hq
  have hDiv := div_le_div_of_nonneg_right hQ (mul_pos hc hNReal).le
  have hCancel : ((N : ℝ) * Real.exp (-6 * localizationPower N)) / (c * N) =
      Real.exp (-6 * localizationPower N) / c := by field_simp [hc.ne', hNReal.ne']
  rw [hCancel] at hDiv
  calc
    _ ≤ (Real.exp (-6 * localizationPower N) / c) * Real.exp (localizationPower N) :=
      mul_le_mul hDiv hPow (by positivity) (by positivity)
    _ = (Real.exp (-6 * localizationPower N) * Real.exp (localizationPower N)) / c := by ring
    _ = Real.exp (-5 * localizationPower N) / c := by
      rw [← Real.exp_add]
      congr 2
      ring

theorem tendsto_loglog_pow_mul_exp_neg (k : ℕ) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => (Real.log (Real.log N)) ^ k * Real.exp (-a * Real.log (Real.log N)))
      atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast, Function.comp_def, neg_mul] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) a ha).comp tendsto_log_log_coe_at_top

theorem tendsto_loglog_pow_mul_exp_neg_localizationPower (k : ℕ) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => (Real.log (Real.log N)) ^ k * Real.exp (-a * localizationPower N))
      atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (tendsto_loglog_pow_mul_exp_neg k a ha)
  · filter_upwards [tendsto_log_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))] with N hLL
    exact mul_nonneg (pow_pos hLL k).le (Real.exp_nonneg _)
  · filter_upwards [tendsto_log_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ)),
      (tendsto_localizationPower_div_loglog_pow 1).eventually (eventually_ge_atTop (1 : ℝ))] with N hLL hRatio
    have hUL : Real.log (Real.log N) ≤ localizationPower N := by
      have hh := (le_div_iff₀ hLL).mp (by simpa only [pow_one] using hRatio)
      simpa only [one_mul] using hh
    apply mul_le_mul_of_nonneg_left _ (pow_pos hLL k).le
    apply Real.exp_le_exp.mpr
    nlinarith only [hUL, ha]

noncomputable def localizationSieveLossMajorant (c : ℝ) (N : ℕ) : ℝ :=
  (1 / c) * (4 * Real.exp 2 / (Real.log (Real.log N)) ^ 6 +
    Real.exp (-16 * Real.log (Real.log N))) + Real.exp (-5 * localizationPower N) / c

theorem tendsto_localizationSieveLoss_scaled (c : ℝ) (hc : 0 < c) :
    Tendsto (fun N : ℕ => (Real.log (Real.log N)) ^ 2 * localizationSieveLossMajorant c N)
      atTop (𝓝 0) := by
  have hInv : Tendsto (fun N : ℕ => (1 : ℝ) / (Real.log (Real.log N)) ^ 4) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow, Pi.inv_apply, zero_pow (by norm_num : (4 : ℕ) ≠ 0)] using
      tendsto_log_log_coe_at_top.inv_tendsto_atTop.pow 4
  have hFirst : Tendsto (fun N : ℕ => 4 * Real.exp 2 / (Real.log (Real.log N)) ^ 4) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero] using hInv.const_mul (4 * Real.exp 2)
  have hTail := tendsto_loglog_pow_mul_exp_neg 2 16 (by norm_num)
  have hCount := tendsto_loglog_pow_mul_exp_neg_localizationPower 2 5 (by norm_num)
  have hlim : Tendsto (fun N : ℕ => (1 / c) *
      (4 * Real.exp 2 / (Real.log (Real.log N)) ^ 4 +
        (Real.log (Real.log N)) ^ 2 * Real.exp (-16 * Real.log (Real.log N))) +
        ((Real.log (Real.log N)) ^ 2 * Real.exp (-5 * localizationPower N)) / c) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add, zero_div, add_zero] using
      ((hFirst.add hTail).const_mul (1 / c)).add (hCount.div_const c)
  apply hlim.congr'
  filter_upwards [tendsto_log_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))] with N hLL
  dsimp [localizationSieveLossMajorant]
  field_simp [hLL.ne', hc.ne']

theorem eventually_localization_sieve_loss (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, (q : ℝ) ≤ smoothCutoff 6 N →
      (N : ℝ) / (c * N) *
        (Real.exp (-(∑ p ∈ primeBand (localizationMediumBound N) (localizationRoughBound N), (p : ℝ)⁻¹)) +
          Real.exp (2 * ∑ p ∈ primeBand (localizationMediumBound N) (localizationRoughBound N), (p : ℝ)⁻¹) /
            (2 : ℝ) ^ (2 * sieveLevel N)) +
        (q : ℝ) / (c * N) * (localizationRoughBound N : ℝ) ^ (2 * sieveLevel N) ≤
          1 / (4 * (Real.log (Real.log N)) ^ 2) := by
  have hSmall := (tendsto_localizationSieveLoss_scaled c hc).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  filter_upwards [hSmall, eventually_localization_medium_sift_bound, eventually_sieveLevel_tail_bound,
    eventually_localizationRoughBound_le, eventually_sieveLevel_le_loglog_sq,
    tendsto_log_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_gt_atTop (0 : ℕ)] with N hScaled hMedium hTail hRough hLevel hLL hN q hq
  have hNReal : (0 : ℝ) < N := by exact_mod_cast hN
  have hP : ∀ p ∈ primeBand (localizationMediumBound N) (localizationRoughBound N), p.Prime ∧ p ≤ N := by
    intro p hp
    have hh := Finset.mem_filter.mp hp
    exact ⟨hh.2, (Finset.mem_Icc.mp hh.1).2.trans hRough⟩
  have hTailN := hTail _ hP
  have hCount := localizationRough_q_sieve_cost N q c hc hN hLL hLevel hq
  have hCancel : (N : ℝ) / (c * N) = 1 / c := by field_simp [hc.ne', hNReal.ne']
  rw [hCancel]
  have hRaw : (1 / c) *
      (Real.exp (-(∑ p ∈ primeBand (localizationMediumBound N) (localizationRoughBound N), (p : ℝ)⁻¹)) +
        Real.exp (2 * ∑ p ∈ primeBand (localizationMediumBound N) (localizationRoughBound N), (p : ℝ)⁻¹) /
          (2 : ℝ) ^ (2 * sieveLevel N)) +
      (q : ℝ) / (c * N) * (localizationRoughBound N : ℝ) ^ (2 * sieveLevel N) ≤
        localizationSieveLossMajorant c N := add_le_add (mul_le_mul_of_nonneg_left (add_le_add hMedium.2 hTailN) (by positivity)) hCount
  have hBudget : localizationSieveLossMajorant c N ≤ 1 / (4 * (Real.log (Real.log N)) ^ 2) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (Real.log (Real.log N)) ^ 2)).mpr
    nlinarith only [hScaled]
  exact hRaw.trans hBudget

noncomputable def localizationWidth (c : ℝ) (N : ℕ) : ℝ :=
  c * N * Real.exp (-localizationPower N)

noncomputable def localizationPacketDensity (c : ℝ) (N : ℕ) : ℝ :=
  c * ((1 / (2 * (Real.log (Real.log N)) ^ 2)) /
    (2 * (partial_euler_product N / partial_euler_product (localizationRoughBound N))))

theorem localizationWidth_size (c : ℝ) (N : ℕ) (hc : 0 < c)
    (hLL : 0 < Real.log (Real.log N)) :
    localizationWidth c N * (localizationRoughBound N : ℝ) ^ ⌊(Real.log (Real.log N)) ^ 2⌋₊ ≤ c * N := by
  have hFloor : ((⌊(Real.log (Real.log N)) ^ 2⌋₊ : ℕ) : ℝ) ≤ (Real.log (Real.log N)) ^ 2 :=
    Nat.floor_le (sq_nonneg _)
  have hPow := localizationRough_power_bound N ⌊(Real.log (Real.log N)) ^ 2⌋₊ 1 hLL
    (by simpa only [one_mul] using hFloor)
  have hExp : Real.exp (localizationPower N / 2) ≤ Real.exp (localizationPower N) := by
    apply Real.exp_le_exp.mpr
    have hh : 0 ≤ localizationPower N := Real.rpow_nonneg (log_nat_nonneg N) _
    linarith
  simp only [one_mul] at hPow
  have hUpper := mul_le_mul_of_nonneg_left (hPow.trans hExp)
    (by unfold localizationWidth; positivity : (0 : ℝ) ≤ localizationWidth c N)
  calc
    _ ≤ localizationWidth c N * Real.exp (localizationPower N) := hUpper
    _ = c * N := by rw [localizationWidth, mul_assoc, ← Real.exp_add]; simp

theorem eventually_extract_nearby_dense_cofactor_packet (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, ∀ A : Finset ℕ, ∀ h : ℤ,
      0 < q → (q : ℝ) ≤ smoothCutoff 6 N →
      A ⊆ Finset.Icc 1 N → (∀ n ∈ A, c * N ≤ (n : ℝ)) →
      (∀ n ∈ A, q ∣ n) →
      (∀ n ∈ A, (primePowerMultiplicity N n : ℝ) ≤ (Real.log (Real.log N)) ^ 2) →
      1 / (2 * (Real.log (Real.log N)) ^ 2) ≤ (q : ℝ) * (reciprocalSum A : ℝ) →
      (∀ n ∈ A, |((h : ZMod n).valMinAbs : ℝ)| < localizationWidth c N / 2) →
      ∃ J : ℕ, ∃ T : Finset ℕ, ∃ x : ℤ,
        localizationMediumBound N ≤ J ∧ T ⊆ Finset.Icc 1 J ∧
        localizationPacketDensity c N * J ≤ (T.card : ℝ) ∧
        |(x : ℝ) - h| < localizationWidth c N / 2 ∧ (q : ℤ) ∣ x ∧ ∀ n ∈ T, (n : ℤ) ∣ x := by
  filter_upwards [eventually_localization_sieve_loss c hc, eventually_localizationRoughBound_le,
    tendsto_localizationRoughBound.eventually (eventually_ge_atTop 1),
    tendsto_log_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_gt_atTop (0 : ℕ)] with N hBudget hYN hY hLL hN q A h hq hqS hA hmin hdiv hMult hMass hGood
  have hP : ∀ p ∈ primeBand (localizationMediumBound N) (localizationRoughBound N),
      p.Prime ∧ localizationMediumBound N ≤ p ∧ p ≤ localizationRoughBound N := by
    intro p hp
    have hh := Finset.mem_filter.mp hp
    have hpi := Finset.mem_Icc.mp hh.1
    exact ⟨hh.2, Nat.le_of_succ_le hpi.1, hpi.2⟩
  have hMultNat : ∀ n ∈ A, primePowerMultiplicity N n ≤ ⌊(Real.log (Real.log N)) ^ 2⌋₊ := by
    intro n hn
    exact (Nat.le_floor_iff (sq_nonneg _)).mpr (hMult n hn)
  have hNumerical := hBudget q hqS
  have hEta : 0 < (1 : ℝ) / (2 * (Real.log (Real.log N)) ^ 2) := by positivity
  have hEtaHalf : (1 : ℝ) / (4 * (Real.log (Real.log N)) ^ 2) =
      (1 / (2 * (Real.log (Real.log N)) ^ 2)) / 2 := by ring
  rw [hEtaHalf] at hNumerical
  exact extract_nearby_dense_cofactor_packet A _ N (localizationRoughBound N) (localizationMediumBound N)
    q (sieveLevel N) ⌊(Real.log (Real.log N)) ^ 2⌋₊ c
    (1 / (2 * (Real.log (Real.log N)) ^ 2)) (localizationWidth c N) h hN hq hc hEta hY hYN
    hA hmin hdiv hMultNat hP hMass hGood (localizationWidth_size c N hc hLL) hNumerical

theorem good_residue_mass (A : Finset ℕ) (q : ℕ) (h : ℤ) (M K η : ℝ)
    (hM : 0 < M) (hmin : ∀ n ∈ A, M ≤ (n : ℝ))
    (hMass : η ≤ (q : ℝ) * (reciprocalSum A : ℝ))
    (hBad : (q : ℝ) * ((A.filter (fun n => K / 2 ≤ |((h : ZMod n).valMinAbs : ℝ)|)).card : ℝ) / M ≤ η / 2) :
    η / 2 ≤ (q : ℝ) *
      (reciprocalSum (A.filter (fun n => |((h : ZMod n).valMinAbs : ℝ)| < K / 2)) : ℝ) := by
  let G := A.filter (fun n => |((h : ZMod n).valMinAbs : ℝ)| < K / 2)
  let B := A.filter (fun n => K / 2 ≤ |((h : ZMod n).valMinAbs : ℝ)|)
  have hPartition : (reciprocalSum G : ℝ) + (reciprocalSum B : ℝ) = (reciprocalSum A : ℝ) := by
    simpa only [G, B, reciprocalSum_real, not_lt] using
      Finset.sum_filter_add_sum_filter_not A (fun n => |((h : ZMod n).valMinAbs : ℝ)| < K / 2)
        (fun n => (1 : ℝ) / n)
  have hRB := reciprocalSum_le_card_div_min B M hM (fun n hn => hmin n (Finset.mem_filter.mp hn).1)
  have hQB : (q : ℝ) * (reciprocalSum B : ℝ) ≤ η / 2 := by
    have hh := mul_le_mul_of_nonneg_left hRB (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    rw [← mul_div_assoc] at hh
    exact hh.trans hBad
  nlinarith only [hPartition, hQB, hMass]

theorem localizationPacketDensity_log (c : ℝ) (N : ℕ) (hc : 0 < c)
    (hLL : 0 < Real.log (Real.log N)) :
    0 < localizationPacketDensity c N ∧
      Real.log (2 / localizationPacketDensity c N) = Real.log (8 / c) +
        2 * Real.log (Real.log (Real.log N)) +
          Real.log (partial_euler_product N / partial_euler_product (localizationRoughBound N)) := by
  have hR : 0 < partial_euler_product N / partial_euler_product (localizationRoughBound N) := div_pos
    (lt_of_lt_of_le zero_lt_one partial_euler_trivial_lower_bound)
    (lt_of_lt_of_le zero_lt_one partial_euler_trivial_lower_bound)
  have hδ : 0 < localizationPacketDensity c N := by unfold localizationPacketDensity; positivity
  have hIdentity : (2 : ℝ) / localizationPacketDensity c N = (8 / c) *
      (Real.log (Real.log N)) ^ 2 *
        (partial_euler_product N / partial_euler_product (localizationRoughBound N)) := by
    unfold localizationPacketDensity
    field_simp [hc.ne', hLL.ne', hR.ne']
    ring
  refine ⟨hδ, ?_⟩
  rw [hIdentity, Real.log_mul (by positivity) hR.ne',
    Real.log_mul (by positivity) (pow_ne_zero _ hLL.ne'), Real.log_pow]
  norm_num

theorem eventually_localizationPacketDensity_log_bound (c : ℝ) (hc : 0 < c) :
    ∃ B : ℝ, ∀ᶠ N : ℕ in atTop, 0 < localizationPacketDensity c N ∧
      Real.log (2 / localizationPacketDensity c N) ≤
        (1 / 5 : ℝ) * Real.log (Real.log N) + 4 * Real.log (Real.log (Real.log N)) + B := by
  obtain ⟨C, hC, hRatio⟩ := exists_euler_ratio_log_bound
  refine ⟨Real.log (8 / c) + Real.log (4 * C), ?_⟩
  filter_upwards [eventually_localizationRoughBound_le,
    tendsto_localizationRoughBound.eventually (eventually_ge_atTop 2),
    tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ)),
    tendsto_log_log_coe_at_top.eventually (eventually_ge_atTop (1 : ℝ)),
    (tendsto_localizationPower_div_loglog_pow 2).eventually (eventually_ge_atTop (4 * Real.log 2))]
      with N hYN hY hL hLL hGrowthRatio
  have hEllPos : 0 < Real.log (Real.log N) := lt_of_lt_of_le zero_lt_one hLL
  have hU : 0 < localizationPower N := Real.rpow_pos_of_pos hL _
  have hGrowth : 4 * Real.log 2 * (Real.log (Real.log N)) ^ 2 ≤ localizationPower N :=
    (le_div_iff₀ (sq_pos_of_pos hEllPos)).mp hGrowthRatio
  have hYLower := (localizationRough_log_bounds N hLL hGrowth).1
  have hLogY : 0 < Real.log (localizationRoughBound N) := lt_of_lt_of_le (by positivity) hYLower
  have hLowerLog := Real.log_le_log (by positivity : (0 : ℝ) < localizationPower N /
    (4 * (Real.log (Real.log N)) ^ 2)) hYLower
  have hLogU : Real.log (localizationPower N) = (4 / 5 : ℝ) * Real.log (Real.log N) := by
    rw [localizationPower, Real.log_rpow hL]
  rw [Real.log_div hU.ne' (by positivity), Real.log_mul (by norm_num) (pow_ne_zero _ hEllPos.ne'),
    Real.log_pow, hLogU] at hLowerLog
  have hR : 0 < partial_euler_product N / partial_euler_product (localizationRoughBound N) := div_pos
    (lt_of_lt_of_le zero_lt_one partial_euler_trivial_lower_bound)
    (lt_of_lt_of_le zero_lt_one partial_euler_trivial_lower_bound)
  have hLogR := Real.log_le_log hR (hRatio N _ hY hYN)
  rw [Real.log_div (mul_ne_zero hC.ne' hL.ne') hLogY.ne', Real.log_mul hC.ne' hL.ne'] at hLogR
  have hδ := localizationPacketDensity_log c N hc hEllPos
  refine ⟨hδ.1, ?_⟩
  rw [hδ.2, Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hC.ne']
  linarith only [hLogR, hLowerLog]

theorem tendsto_loglog_linear_sub_log (a b d : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => a * Real.log (Real.log N) -
      b * Real.log (Real.log (Real.log N)) - d) atTop atTop := by
  have hSmall : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log N)) / Real.log (Real.log N))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq] using
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_log_coe_at_top
  have hInv : Tendsto (fun N : ℕ => (1 : ℝ) / Real.log (Real.log N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp tendsto_log_log_coe_at_top
  have hRatio : Tendsto (fun N : ℕ => a - b *
      (Real.log (Real.log (Real.log N)) / Real.log (Real.log N)) -
      d * (1 / Real.log (Real.log N))) atTop (𝓝 a) := by
    simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds.sub (hSmall.const_mul b)).sub (hInv.const_mul d)
  have hLower : ∀ᶠ N : ℕ in atTop, (a / 2) * Real.log (Real.log N) ≤
      a * Real.log (Real.log N) - b * Real.log (Real.log (Real.log N)) - d := by
    filter_upwards [hRatio.eventually (Ioi_mem_nhds (by linarith : a / 2 < a)),
      tendsto_log_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))] with N hR hLL
    have hIdentity : a - b * (Real.log (Real.log (Real.log N)) / Real.log (Real.log N)) -
        d * (1 / Real.log (Real.log N)) =
        (a * Real.log (Real.log N) - b * Real.log (Real.log (Real.log N)) - d) /
          Real.log (Real.log N) := by field_simp [hLL.ne']
    rw [hIdentity] at hR
    exact ((le_div_iff₀ hLL).mp hR.le)
  exact tendsto_atTop_mono' atTop hLower
    ((tendsto_const_mul_atTop_of_pos (half_pos ha)).mpr tendsto_log_log_coe_at_top)

theorem tendsto_localizationPrimeLower : Tendsto localizationPrimeLower atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [tendsto_log_coe_at_top.eventually (eventually_ge_atTop (b : ℝ))] with N hL
  have hh : (b : ℝ) ≤ (localizationPrimeLower N : ℝ) := hL.trans (Nat.le_ceil _)
  exact_mod_cast hh

theorem localizationPrimeLower_loglog_upper (N : ℕ)
    (hL : 1 ≤ Real.log N) (hLL : 1 ≤ Real.log (Real.log N)) :
    Real.log (localizationPrimeLower N) ≤ 2 * Real.log (Real.log N) ∧
      Real.log (Real.log (localizationPrimeLower N)) ≤ Real.log (Real.log (Real.log N)) + Real.log 2 := by
  have hLPos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hL
  have hZ : Real.log N ≤ (localizationPrimeLower N : ℝ) := Nat.le_ceil _
  have hZPos : (0 : ℝ) < localizationPrimeLower N := hLPos.trans_le hZ
  have hZUpper : (localizationPrimeLower N : ℝ) ≤ 2 * Real.log N := by
    have hh := (Nat.ceil_lt_add_one (log_nat_nonneg N)).le
    change (localizationPrimeLower N : ℝ) ≤ Real.log N + 1 at hh
    linarith only [hh, hL]
  have hLogZ := Real.log_le_log hZPos hZUpper
  rw [Real.log_mul (by norm_num) hLPos.ne'] at hLogZ
  have hLogTwo : Real.log 2 ≤ (1 : ℝ) := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [hh]
  have hLogZUpper : Real.log (localizationPrimeLower N) ≤ 2 * Real.log (Real.log N) := by
    linarith only [hLogZ, hLogTwo, hLL]
  have hLogZPos : 0 < Real.log (localizationPrimeLower N) :=
    lt_of_lt_of_le zero_lt_one (hLL.trans (Real.log_le_log hLPos hZ))
  have hLogLog := Real.log_le_log hLogZPos hLogZUpper
  rw [Real.log_mul (by norm_num) (ne_of_gt (lt_of_lt_of_le zero_lt_one hLL))] at hLogLog
  exact ⟨hLogZUpper, by linarith only [hLogLog]⟩

theorem localizationCommon_loglog_lower (N : ℕ) (hL : 0 < Real.log N)
    (hLL : 0 < Real.log (Real.log N))
    (hGrowth : 16 * Real.log 2 * (Real.log (Real.log N)) ^ 10 ≤ localizationPower N) :
    localizationPower N / (16 * (Real.log (Real.log N)) ^ 10) ≤ Real.log (localizationCommonBound N) ∧
      (4 / 5 : ℝ) * Real.log (Real.log N) - 10 * Real.log (Real.log (Real.log N)) - Real.log 16 ≤
        Real.log (Real.log (localizationCommonBound N)) := by
  have hU : 0 < localizationPower N := Real.rpow_pos_of_pos hL _
  have hx : 0 ≤ localizationPower N / (8 * (Real.log (Real.log N)) ^ 10) := by positivity
  have hBounds := (log_floor_exp_bounds _ hx).1
  change localizationPower N / (8 * (Real.log (Real.log N)) ^ 10) - Real.log 2 ≤
    Real.log (localizationCommonBound N) at hBounds
  have hLogTwo : 2 * Real.log 2 ≤ localizationPower N / (8 * (Real.log (Real.log N)) ^ 10) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (Real.log (Real.log N)) ^ 10)).mpr
    nlinarith only [hGrowth]
  have hWLower : localizationPower N / (16 * (Real.log (Real.log N)) ^ 10) ≤
      Real.log (localizationCommonBound N) := by
    have hIdentity : localizationPower N / (16 * (Real.log (Real.log N)) ^ 10) =
        (localizationPower N / (8 * (Real.log (Real.log N)) ^ 10)) / 2 := by ring
    rw [hIdentity]
    linarith only [hBounds, hLogTwo]
  have hLogLog := Real.log_le_log (by positivity : (0 : ℝ) < localizationPower N /
    (16 * (Real.log (Real.log N)) ^ 10)) hWLower
  have hLogU : Real.log (localizationPower N) = (4 / 5 : ℝ) * Real.log (Real.log N) := by
    rw [localizationPower, Real.log_rpow hL]
  rw [Real.log_div hU.ne' (by positivity), Real.log_mul (by norm_num) (pow_ne_zero _ hLL.ne'),
    Real.log_pow, hLogU] at hLogLog
  refine ⟨hWLower, ?_⟩
  linarith only [hLogLog]

theorem eventually_localizationCommonBand_endpoints :
    ∀ᶠ N : ℕ in atTop, localizationPrimeLower N ≤ localizationCommonBound N ∧
      localizationCommonBound N ≤ N := by
  filter_upwards [tendsto_log_coe_at_top.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_log_log_coe_at_top.eventually (eventually_ge_atTop (1 : ℝ)),
    (tendsto_localizationPower_div_loglog_pow 10).eventually (eventually_ge_atTop (16 * Real.log 2)),
    (tendsto_localizationPower_div_loglog_pow 11).eventually (eventually_ge_atTop (32 : ℝ)),
    tendsto_localizationCommonBound.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0 : ℕ)] with N hL hLL hGrowth hLarge hW hN
  have hLPos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hL
  have hLLPos : 0 < Real.log (Real.log N) := lt_of_lt_of_le zero_lt_one hLL
  have hU : 0 ≤ localizationPower N := (Real.rpow_pos_of_pos hLPos _).le
  have hGrowth' := (le_div_iff₀ (pow_pos hLLPos 10)).mp hGrowth
  have hLarge' := (le_div_iff₀ (pow_pos hLLPos 11)).mp hLarge
  have hLower := (localizationCommon_loglog_lower N hLPos hLLPos hGrowth').1
  have hTwo : 2 * Real.log (Real.log N) ≤ localizationPower N / (16 * (Real.log (Real.log N)) ^ 10) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (Real.log (Real.log N)) ^ 10)).mpr
    nlinarith only [hLarge']
  have hZWLog : Real.log (localizationPrimeLower N) ≤ Real.log (localizationCommonBound N) :=
    (localizationPrimeLower_loglog_upper N hL hLL).1.trans (hTwo.trans hLower)
  have hZPos : (0 : ℝ) < localizationPrimeLower N := hLPos.trans_le (Nat.le_ceil _)
  have hWPos : (0 : ℝ) < localizationCommonBound N := by exact_mod_cast hW
  constructor
  · exact_mod_cast (Real.log_le_log_iff hZPos hWPos).mp hZWLog
  · apply floor_exp_le_nat N _ hN
    have hUL : localizationPower N ≤ Real.log N := by
      simpa only [localizationPower, Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (4 / 5 : ℝ) ≤ 1)
    have hPow : (1 : ℝ) ≤ (Real.log (Real.log N)) ^ 10 := by
      calc
        _ = (1 : ℝ) ^ 10 := by norm_num
        _ ≤ (Real.log (Real.log N)) ^ 10 := by gcongr
    have hDen : 1 ≤ 8 * (Real.log (Real.log N)) ^ 10 := by linarith only [hPow]
    exact (div_le_self hU hDen).trans hUL

theorem eventually_localizationCommonBand_mass :
    ∀ᶠ N : ℕ in atTop, (4 / 5 : ℝ) * Real.log (Real.log N) -
      11 * Real.log (Real.log (Real.log N)) - (Real.log 16 + Real.log 2 + 2) ≤
      ∑ p ∈ primeBand (localizationPrimeLower N) (localizationCommonBound N), (p : ℝ)⁻¹ := by
  obtain ⟨B, _hB2, hError⟩ := exists_uniform_primeBand_error
  filter_upwards [eventually_localizationCommonBand_endpoints,
    tendsto_localizationPrimeLower.eventually (eventually_ge_atTop B),
    tendsto_log_coe_at_top.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_log_log_coe_at_top.eventually (eventually_ge_atTop (1 : ℝ)),
    (tendsto_localizationPower_div_loglog_pow 10).eventually (eventually_ge_atTop (16 * Real.log 2))]
      with N hZW hZB hL hLL hGrowth
  have hLPos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hL
  have hLLPos : 0 < Real.log (Real.log N) := lt_of_lt_of_le zero_lt_one hLL
  have hGrowth' := (le_div_iff₀ (pow_pos hLLPos 10)).mp hGrowth
  have hLogW := (localizationCommon_loglog_lower N hLPos hLLPos hGrowth').2
  have hLogZ := (localizationPrimeLower_loglog_upper N hL hLL).2
  have hBand := (abs_le.mp (hError _ _ hZB hZW.1)).1
  linarith only [hLogW, hLogZ, hBand]

theorem eventually_localizationCommonBand_support_mass (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, 1 ≤
      (∑ p ∈ primeBand (localizationPrimeLower N) (localizationCommonBound N), (p : ℝ)⁻¹) -
        2 * Real.log (2 / localizationPacketDensity c N) := by
  obtain ⟨B, hB⟩ := eventually_localizationPacketDensity_log_bound c hc
  have hGrowth := (tendsto_loglog_linear_sub_log (2 / 5) 19
    (Real.log 16 + Real.log 2 + 2 + 2 * B) (by norm_num)).eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hB, eventually_localizationCommonBand_mass, hGrowth] with N hδ hMass hLower
  linarith only [hδ.2, hMass, hLower]

theorem exp_neg_le_density_quarter (δ a : ℝ) (hδ : 0 < δ)
    (hLog : Real.log (2 / δ) + Real.log 2 ≤ a) : Real.exp (-a) ≤ δ / 4 := by
  calc
    _ ≤ Real.exp (-Real.log (2 / δ) - Real.log 2) := Real.exp_le_exp.mpr (by linarith only [hLog])
    _ = δ / 4 := by
      rw [Real.exp_sub, Real.exp_neg, Real.exp_log (div_pos (by norm_num) hδ),
        Real.exp_log (by norm_num : (0 : ℝ) < 2), inv_div]
      ring

theorem eventually_localizationCommonBand_tail (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop,
      Real.exp (2 * ∑ p ∈ primeBand (localizationPrimeLower N) (localizationCommonBound N), (p : ℝ)⁻¹) /
        (2 : ℝ) ^ (2 * sieveLevel N) ≤ localizationPacketDensity c N / 4 := by
  obtain ⟨B, hB⟩ := eventually_localizationPacketDensity_log_bound c hc
  have hGrowth := (tendsto_loglog_linear_sub_log (79 / 5) 4 (B + Real.log 2)
    (by norm_num)).eventually (eventually_ge_atTop (0 : ℝ))
  filter_upwards [hB, hGrowth, eventually_sieveLevel_tail_bound,
    eventually_localizationCommonBand_endpoints] with N hδ hLower hTail hEndpoints
  have hP : ∀ p ∈ primeBand (localizationPrimeLower N) (localizationCommonBound N), p.Prime ∧ p ≤ N := by
    intro p hp
    have hh := Finset.mem_filter.mp hp
    exact ⟨hh.2, (Finset.mem_Icc.mp hh.1).2.trans hEndpoints.2⟩
  have hLog : Real.log (2 / localizationPacketDensity c N) + Real.log 2 ≤
      16 * Real.log (Real.log N) := by linarith only [hδ.2, hLower]
  have hSmall : Real.exp (-16 * Real.log (Real.log N)) ≤ localizationPacketDensity c N / 4 := by
    simpa only [neg_mul] using exp_neg_le_density_quarter (localizationPacketDensity c N)
      (16 * Real.log (Real.log N)) hδ.1 hLog
  exact (hTail _ hP).trans hSmall

theorem exp_quarter_le_density_floor_exp (δ v : ℝ) (hδ : 0 < δ) (hv : 0 ≤ v)
    (hLog : Real.log (2 / δ) + Real.log 4 ≤ 3 * v / 4) :
    Real.exp (v / 4) ≤ δ * ((⌊Real.exp v⌋₊ : ℕ) : ℝ) / 4 := by
  have hH : (0 : ℝ) < (⌊Real.exp v⌋₊ : ℕ) := by
    exact_mod_cast (Nat.one_le_floor_iff _).mpr (Real.one_le_exp hv)
  have hLogδ : Real.log δ = Real.log 2 - Real.log (2 / δ) := by
    rw [Real.log_div (by norm_num) hδ.ne']
    ring
  have hFloor := (log_floor_exp_bounds v hv).1
  have hExponent : v / 4 ≤ Real.log (δ * ((⌊Real.exp v⌋₊ : ℕ) : ℝ) / 4) := by
    rw [Real.log_div (mul_ne_zero hδ.ne' hH.ne') (by norm_num), Real.log_mul hδ.ne' hH.ne', hLogδ]
    linarith only [hFloor, hLog]
  have he := Real.exp_le_exp.mpr hExponent
  rw [Real.exp_log (by positivity : (0 : ℝ) < δ * ((⌊Real.exp v⌋₊ : ℕ) : ℝ) / 4)] at he
  exact he

theorem eventually_localizationCommonBand_count_error (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop,
      (localizationCommonBound N : ℝ) ^ (2 * sieveLevel N) ≤
        localizationPacketDensity c N * localizationMediumBound N / 4 := by
  obtain ⟨B, hB⟩ := eventually_localizationPacketDensity_log_bound c hc
  filter_upwards [hB, eventually_sieveLevel_le_loglog_sq,
    tendsto_log_log_coe_at_top.eventually (eventually_ge_atTop (max (1 : ℝ) (|B| + |Real.log 4|))),
    (tendsto_localizationPower_div_loglog_pow 9).eventually (eventually_ge_atTop (8 : ℝ))]
      with N hδ hLevel hLL hRatio
  have hEllOne : 1 ≤ Real.log (Real.log N) := (le_max_left _ _).trans hLL
  have hEllPos : 0 < Real.log (Real.log N) := lt_of_lt_of_le zero_lt_one hEllOne
  have hConst : B + Real.log 4 ≤ Real.log (Real.log N) := by
    have hh := (le_max_right _ _).trans hLL
    linarith only [hh, le_abs_self B, le_abs_self (Real.log 4)]
  have hLogEll : Real.log (Real.log (Real.log N)) ≤ Real.log (Real.log N) := by
    have hh := Real.log_le_sub_one_of_pos hEllPos
    linarith only [hh]
  have hLarge := (le_div_iff₀ (pow_pos hEllPos 9)).mp hRatio
  have hV : 8 * Real.log (Real.log N) ≤ localizationPower N / (Real.log (Real.log N)) ^ 8 := by
    apply (le_div_iff₀ (pow_pos hEllPos 8)).mpr
    nlinarith only [hLarge]
  have hBudget : Real.log (2 / localizationPacketDensity c N) + Real.log 4 ≤
      3 * (localizationPower N / (Real.log (Real.log N)) ^ 8) / 4 := by
    linarith only [hδ.2, hConst, hLogEll, hV, hEllOne]
  have hFloor := exp_quarter_le_density_floor_exp _ _ hδ.1
    (by unfold localizationPower; positivity : (0 : ℝ) ≤ localizationPower N / (Real.log (Real.log N)) ^ 8) hBudget
  have hCost := localizationCommon_sieve_cost N hEllPos hLevel
  have hIdentity : localizationPower N / (4 * (Real.log (Real.log N)) ^ 8) =
      (localizationPower N / (Real.log (Real.log N)) ^ 8) / 4 := by ring
  rw [hIdentity] at hCost
  exact hCost.trans hFloor

theorem localizationWidth_le (c : ℝ) (N : ℕ) (hc : 0 ≤ c) (hc1 : c ≤ 1) :
    localizationWidth c N ≤ N := by
  have hU : 0 ≤ localizationPower N := Real.rpow_nonneg (log_nat_nonneg N) _
  have hExp : Real.exp (-localizationPower N) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hU)
  have hWidth : localizationWidth c N ≤ c * N := by
    exact mul_le_of_le_one_right (mul_nonneg hc (Nat.cast_nonneg N)) hExp
  exact hWidth.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg N : (0 : ℝ) ≤ N))

theorem eventually_common_nearby_multiple_of_packets (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ D : Finset ℕ, ∀ h : ℤ,
      (∀ q ∈ D, ∃ J : ℕ, ∃ T : Finset ℕ, ∃ x : ℤ,
        localizationMediumBound N ≤ J ∧ T ⊆ Finset.Icc 1 J ∧ localizationPacketDensity c N * J ≤ (T.card : ℝ) ∧
        |(x : ℝ) - h| < localizationWidth c N / 2 ∧ (q : ℤ) ∣ x ∧ ∀ n ∈ T, (n : ℤ) ∣ x) →
      ∃ x : ℤ, |(x : ℝ) - h| < localizationWidth c N / 2 ∧ ∀ q ∈ D, (q : ℤ) ∣ x := by
  obtain ⟨B, hB⟩ := eventually_localizationPacketDensity_log_bound c hc
  filter_upwards [hB, eventually_localizationCommonBand_tail c hc, eventually_localizationCommonBand_count_error c hc,
    eventually_localizationCommonBand_support_mass c hc,
    tendsto_localizationMediumBound.eventually (eventually_ge_atTop 1),
    tendsto_localizationCommonBound.eventually (eventually_ge_atTop 1),
    tendsto_localizationPrimeLower.eventually (eventually_ge_atTop 1),
    tendsto_log_coe_at_top.eventually (eventually_ge_atTop (1 : ℝ)),
    tendsto_log_log_coe_at_top.eventually (eventually_gt_atTop (1 : ℝ)),
    eventually_gt_atTop (0 : ℕ)] with N hδ hTail hCount hMass hH hW hZ hL hLL hN D h hPackets
  have hK : 0 < localizationWidth c N := by unfold localizationWidth; positivity
  have hKR : localizationWidth c N ≤ ((localizationPrimeLower N ^ localizationPrimeLower N : ℕ) : ℝ) :=
    (localizationWidth_le c N hc.le hc1).trans (localizationPrimeLower_power_gt N hL hLL).le
  have hP : ∀ p ∈ primeBand (localizationPrimeLower N) (localizationCommonBound N),
      p.Prime ∧ localizationPrimeLower N ≤ p ∧ p ≤ localizationCommonBound N := by
    intro p hp
    have hh := Finset.mem_filter.mp hp
    have hpi := Finset.mem_Icc.mp hh.1
    exact ⟨hh.2, Nat.le_of_succ_le hpi.1, hpi.2⟩
  exact common_nearby_multiple_of_dense_packets D _ (localizationMediumBound N) (localizationCommonBound N)
    (sieveLevel N) (localizationPrimeLower N) (localizationPacketDensity c N) (localizationWidth c N)
    h hH hW hZ hδ.1 hK hKR hP hTail hCount hMass hPackets

theorem eventually_divisor_localization (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∀ᶠ N : ℕ in atTop, ∀ A D : Finset ℕ, ∀ h : ℤ,
      A ⊆ Finset.Icc 1 N → (∀ n ∈ A, c * N ≤ (n : ℝ)) →
      (∀ n ∈ A, (primePowerMultiplicity N n : ℝ) ≤ (Real.log (Real.log N)) ^ 2) →
      (∀ q ∈ D, 0 < q ∧ (q : ℝ) ≤ smoothCutoff 6 N ∧
        1 / (Real.log (Real.log N)) ^ 2 ≤
          (q : ℝ) * (reciprocalSum (A.filter (fun n => q ∣ n)) : ℝ) ∧
        (q : ℝ) * (((A.filter (fun n => q ∣ n)).filter
          (fun n => localizationWidth c N / 2 ≤ |((h : ZMod n).valMinAbs : ℝ)|)).card : ℝ) / (c * N) ≤
          1 / (2 * (Real.log (Real.log N)) ^ 2)) →
      ∃ x : ℤ, |(x : ℝ) - h| < localizationWidth c N / 2 ∧ ∀ q ∈ D, (q : ℤ) ∣ x := by
  filter_upwards [eventually_extract_nearby_dense_cofactor_packet c hc,
    eventually_common_nearby_multiple_of_packets c hc hc1,
    eventually_gt_atTop (0 : ℕ)] with N hExtract hCommon hN A D h hA hmin hMult hD
  apply hCommon D h
  intro q hq
  obtain ⟨hqPos, hqS, hMass, hBad⟩ := hD q hq
  let Aq := A.filter (fun n => q ∣ n)
  let G := Aq.filter (fun n => |((h : ZMod n).valMinAbs : ℝ)| < localizationWidth c N / 2)
  have hGsub : G ⊆ A := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hM : 0 < c * (N : ℝ) := mul_pos hc (by exact_mod_cast hN)
  have hEtaHalf : ((1 : ℝ) / (Real.log (Real.log N)) ^ 2) / 2 =
      1 / (2 * (Real.log (Real.log N)) ^ 2) := by ring
  have hGoodMass := good_residue_mass Aq q h (c * N) (localizationWidth c N)
    (1 / (Real.log (Real.log N)) ^ 2) hM
    (fun n hn => hmin n (Finset.mem_filter.mp hn).1) hMass (by simpa only [hEtaHalf] using hBad)
  rw [hEtaHalf] at hGoodMass
  exact hExtract q G h hqPos hqS (hGsub.trans hA)
    (fun n hn => hmin n (hGsub hn))
    (fun n hn => (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2)
    (fun n hn => hMult n (hGsub hn)) hGoodMass (fun n hn => (Finset.mem_filter.mp hn).2)

theorem tendsto_log_pow_mul_exp_neg_localizationPower (k : ℕ) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => (Real.log N) ^ k * Real.exp (-a * localizationPower N)) atTop (𝓝 0) := by
  have hU : Tendsto localizationPower atTop atTop := by
    simpa only [pow_zero, div_one] using tendsto_localizationPower_div_loglog_pow 0
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((5 / 4 : ℝ) * k) a ha).comp hU
  apply hlim.congr'
  filter_upwards [tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))] with N hL
  have hPower : (localizationPower N) ^ ((5 / 4 : ℝ) * k) = (Real.log N) ^ k := by
    rw [localizationPower, ← Real.rpow_mul hL.le]
    have hExponent : (4 / 5 : ℝ) * ((5 / 4 : ℝ) * k) = (k : ℝ) := by ring
    rw [hExponent, Real.rpow_natCast]
  change (localizationPower N) ^ ((5 / 4 : ℝ) * k) * Real.exp (-a * localizationPower N) = _
  rw [hPower]

theorem tendsto_log_pow_loglog_pow_exp_neg_localizationPower (k m : ℕ) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun N : ℕ => (Real.log N) ^ k * (Real.log (Real.log N)) ^ m *
      Real.exp (-a * localizationPower N)) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ (tendsto_log_pow_mul_exp_neg_localizationPower (k + m) a ha)
  · filter_upwards [tendsto_log_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))] with N hLL
    exact mul_nonneg (mul_nonneg (pow_nonneg (log_nat_nonneg N) k) (pow_pos hLL m).le) (Real.exp_nonneg _)
  · filter_upwards [tendsto_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ)),
      tendsto_log_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))] with N hL hLL
    have hLog : Real.log (Real.log N) ≤ Real.log N := by
      have hh := Real.log_le_sub_one_of_pos hL
      linarith only [hh]
    calc
      _ ≤ (Real.log N) ^ k * (Real.log N) ^ m * Real.exp (-a * localizationPower N) := by gcongr
      _ = _ := by rw [pow_add]

noncomputable def localizationRarity (c τ : ℝ) (N : ℕ) : ℝ :=
  50 * (N : ℝ) ^ 2 * Real.log N * (Real.log (Real.log N)) ^ 2 /
    (τ * (localizationWidth c N) ^ 2)

theorem localizationRarity_scaled_cost (c τ : ℝ) (N q : ℕ) (hc : 0 < c) (hτ : 0 < τ)
    (hN : 0 < N) (hq : (q : ℝ) ≤ smoothCutoff 6 N) :
    (Real.log (Real.log N)) ^ 2 * ((q : ℝ) * localizationRarity c τ N / (c * N)) ≤
      (50 / (τ * c ^ 3)) * Real.log N * (Real.log (Real.log N)) ^ 4 * Real.exp (-4 * localizationPower N) := by
  have hNReal : (0 : ℝ) < N := by exact_mod_cast hN
  have hRarity : 0 ≤ localizationRarity c τ N := by
    unfold localizationRarity
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (log_nat_nonneg N)) (sq_nonneg _)) (mul_nonneg hτ.le (sq_nonneg _))
  have hScaled := mul_le_mul_of_nonneg_right hq (div_nonneg hRarity (mul_pos hc hNReal).le)
  rw [← mul_div_assoc, ← mul_div_assoc] at hScaled
  have hScaled2 := mul_le_mul_of_nonneg_left hScaled (sq_nonneg (Real.log (Real.log N)))
  have hExp : Real.exp (-6 * localizationPower N) / (Real.exp (-localizationPower N)) ^ 2 =
      Real.exp (-4 * localizationPower N) := by
    rw [← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1
    ring
  have hIdentity : (Real.log (Real.log N)) ^ 2 * (smoothCutoff 6 N * localizationRarity c τ N / (c * N)) =
      (50 / (τ * c ^ 3)) * Real.log N * (Real.log (Real.log N)) ^ 4 *
        (Real.exp (-6 * localizationPower N) / (Real.exp (-localizationPower N)) ^ 2) := by
    unfold smoothCutoff localizationRarity localizationWidth
    change (Real.log (Real.log N)) ^ 2 * ((N * Real.exp (-6 * localizationPower N)) *
        (50 * (N : ℝ) ^ 2 * Real.log N * (Real.log (Real.log N)) ^ 2 /
          (τ * (c * N * Real.exp (-localizationPower N)) ^ 2)) / (c * N)) = _
    field_simp [hc.ne', hτ.ne', hNReal.ne', Real.exp_ne_zero]
  rw [hIdentity, hExp] at hScaled2
  exact hScaled2

theorem eventually_localizationRarity_cost (c τ : ℝ) (hc : 0 < c) (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, (q : ℝ) ≤ smoothCutoff 6 N →
      (q : ℝ) * localizationRarity c τ N / (c * N) ≤ 1 / (2 * (Real.log (Real.log N)) ^ 2) := by
  have hlim : Tendsto (fun N : ℕ => (50 / (τ * c ^ 3)) * Real.log N *
      (Real.log (Real.log N)) ^ 4 * Real.exp (-4 * localizationPower N)) atTop (𝓝 0) := by
    simpa only [pow_one, mul_assoc, mul_zero] using
      (tendsto_log_pow_loglog_pow_exp_neg_localizationPower 1 4 4 (by norm_num)).const_mul (50 / (τ * c ^ 3))
  filter_upwards [hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    tendsto_log_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_gt_atTop (0 : ℕ)] with N hSmall hLL hN q hq
  have hCost := localizationRarity_scaled_cost c τ N q hc hτ hN hq
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Real.log (Real.log N)) ^ 2)).mpr
  nlinarith only [hCost, hSmall]

theorem eventually_rare_divisor_localization (c τ : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, ∀ A D : Finset ℕ, ∀ h : ℤ,
      A ⊆ Finset.Icc 1 N → (∀ n ∈ A, c * N ≤ (n : ℝ)) →
      (∀ n ∈ A, (primePowerMultiplicity N n : ℝ) ≤ (Real.log (Real.log N)) ^ 2) →
      (∀ q ∈ D, 0 < q ∧ (q : ℝ) ≤ smoothCutoff 6 N ∧
        1 / (Real.log (Real.log N)) ^ 2 ≤
          (q : ℝ) * (reciprocalSum (A.filter (fun n => q ∣ n)) : ℝ) ∧
        ((((A.filter (fun n => q ∣ n)).filter
          (fun n => localizationWidth c N / 2 ≤ |((h : ZMod n).valMinAbs : ℝ)|)).card : ℝ) < localizationRarity c τ N)) →
      ∃ x : ℤ, |(x : ℝ) - h| < localizationWidth c N / 2 ∧ ∀ q ∈ D, (q : ℤ) ∣ x := by
  filter_upwards [eventually_divisor_localization c hc hc1,
    eventually_localizationRarity_cost c τ hc hτ,
    eventually_gt_atTop (0 : ℕ)] with N hLocal hCost hN A D h hA hmin hMult hD
  apply hLocal A D h hA hmin hMult
  intro q hq
  obtain ⟨hqPos, hqS, hMass, hRare⟩ := hD q hq
  refine ⟨hqPos, hqS, hMass, ?_⟩
  have hCoeff : 0 ≤ (q : ℝ) / (c * N) := div_nonneg (Nat.cast_nonneg q) (by positivity)
  have hh := mul_le_mul_of_nonneg_left hRare.le hCoeff
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at hh
  exact hh.trans (hCost q hqS)

theorem card_frequencies_of_residue_cover {Q R : ℕ} [NeZero Q]
    (F : Finset (ZMod Q)) (T : Finset ℤ) (hR : 0 < R) (hRQ : R ∣ Q)
    (hCover : ∀ h ∈ F, ∃ a ∈ T, (R : ℤ) ∣ (h.val : ℤ) - a) :
    F.card ≤ T.card * (Q / R) := by
  classical
  let : NeZero R := ⟨Nat.ne_of_gt hR⟩
  let g := fun h : ZMod Q => ((h.val : ZMod R), h.val / R)
  let U : Finset (ZMod R × ℕ) := (T.image (fun a : ℤ => (a : ZMod R))) ×ˢ Finset.range (Q / R)
  have hMaps : Set.MapsTo g (F : Set (ZMod Q)) (U : Set (ZMod R × ℕ)) := by
    intro h hh
    obtain ⟨a, ha, hDiv⟩ := hCover h hh
    have hEq : (a : ZMod R) = (h.val : ZMod R) := by
      simpa only [Int.cast_natCast] using
        (ZMod.intCast_eq_intCast_iff_dvd_sub a (h.val : ℤ) R).mpr hDiv
    have hQ : (Q / R) * R = Q := Nat.div_mul_cancel hRQ
    have hQuot : h.val / R < Q / R := (Nat.div_lt_iff_lt_mul hR).mpr (by simpa only [hQ] using h.val_lt)
    change ((h.val : ZMod R), h.val / R) ∈ (T.image (fun a : ℤ => (a : ZMod R))) ×ˢ Finset.range (Q / R)
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨a, ha, hEq⟩, Finset.mem_range.mpr hQuot⟩
  have hInjective : Set.InjOn g (F : Set (ZMod Q)) := by
    intro a ha b hb hab
    apply ZMod.val_injective Q
    exact (Nat.residueClassesEquiv R).injective hab
  have hCount := Finset.card_le_card_of_injOn g hMaps hInjective
  change F.card ≤ (T.image (fun a : ℤ => (a : ZMod R)) ×ˢ Finset.range (Q / R)).card at hCount
  rw [Finset.card_product, Finset.card_range] at hCount
  exact hCount.trans (Nat.mul_le_mul_right (Q / R) (Finset.card_image_le))

theorem residue_cover_of_near_multiple {Q R : ℕ} [NeZero Q] (N : ℕ) (K : ℝ)
    (h : ZMod Q) (x : ℤ) (hK : K ≤ N) (hRQ : R ∣ Q)
    (hNear : |(x : ℝ) - (h.valMinAbs : ℝ)| < K / 2) (hDiv : (R : ℤ) ∣ x) :
    ∃ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (R : ℤ) ∣ (h.val : ℤ) - a := by
  let a := h.valMinAbs - x
  have haReal : |(a : ℝ)| ≤ (N : ℝ) := by
    have hNear' : |(a : ℝ)| < K / 2 := by
      simpa only [a, Int.cast_sub, abs_sub_comm] using hNear
    have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith only [hNear', hK, hNNonneg]
  have haInt : |a| ≤ (N : ℤ) := by exact_mod_cast haReal
  have hBalanced : (Q : ℤ) ∣ h.valMinAbs - (h.val : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.coe_valMinAbs, ZMod.natCast_zmod_val, sub_self]
  have hRBalanced : (R : ℤ) ∣ h.valMinAbs - (h.val : ℤ) :=
    dvd_trans (by exact_mod_cast hRQ) hBalanced
  refine ⟨a, Finset.mem_Icc.mpr (abs_le.mp haInt), ?_⟩
  have hIdentity : (h.val : ℤ) - a = x - (h.valMinAbs - (h.val : ℤ)) := by dsimp [a]; ring
  rw [hIdentity]
  exact dvd_sub hDiv hRBalanced

theorem card_frequencies_near_multiples {Q R : ℕ} [NeZero Q]
    (F : Finset (ZMod Q)) (N : ℕ) (K : ℝ) (hR : 0 < R) (hRQ : R ∣ Q) (hK : K ≤ N)
    (hNear : ∀ h ∈ F, ∃ x : ℤ, |(x : ℝ) - (h.valMinAbs : ℝ)| < K / 2 ∧ (R : ℤ) ∣ x) :
    F.card ≤ (2 * N + 1) * (Q / R) := by
  have hCount := card_frequencies_of_residue_cover F (Finset.Icc (-(N : ℤ)) (N : ℤ)) hR hRQ
    (fun h hh => by
      obtain ⟨x, hx, hDiv⟩ := hNear h hh
      exact residue_cover_of_near_multiple N K h x hK hRQ hx hDiv)
  have hCard : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by rw [Int.card_Icc]; omega
  rwa [hCard] at hCount

theorem nat_lcm_dvd_int (D : Finset ℕ) (x : ℤ) (hDiv : ∀ q ∈ D, (q : ℤ) ∣ x) :
    ((D.lcm id : ℕ) : ℤ) ∣ x := by
  apply Int.natCast_dvd.mpr
  apply Finset.lcm_dvd
  intro q hq
  exact Int.natCast_dvd.mp (hDiv q hq)

noncomputable def divisorPrimePowers (N : ℕ) (A : Finset ℕ) : Finset ℕ :=
  ((Finset.Icc 1 N).filter IsPrimePow).filter (fun q => ∃ n ∈ A, q ∣ n)

theorem divisorPrimePowers_lcm (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) :
    (divisorPrimePowers N A).lcm id = A.lcm id := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro q hq
    obtain ⟨n, hn, hqn⟩ := (Finset.mem_filter.mp hq).2
    exact hqn.trans (Finset.dvd_lcm hn)
  · apply Finset.lcm_dvd
    intro n hn
    apply divisor_dvd_lcm_of_primePower_classes
    intro q hqPP hqn
    have hni := Finset.mem_Icc.mp (hA hn)
    have hqN : q ≤ N := (Nat.le_of_dvd hni.1 hqn).trans hni.2
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hqPP.pos, hqN⟩, hqPP⟩, ⟨n, hn, hqn⟩⟩, dvd_rfl⟩

theorem lcm_complement_quotient_bound (T D : Finset ℕ) (hDT : D ⊆ T)
    (hPos : ∀ q ∈ T, 0 < q) :
    T.lcm id / D.lcm id ≤ ∏ q ∈ T \ D, q := by
  have hR : 0 < D.lcm id := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr (fun q hq => Nat.ne_of_gt (hPos q (hDT hq))))
  have hProd : 0 < ∏ q ∈ T \ D, q := Finset.prod_pos (fun q hq => hPos q (Finset.mem_sdiff.mp hq).1)
  have hDiv : T.lcm id ∣ D.lcm id * ∏ q ∈ T \ D, q := by
    apply Finset.lcm_dvd
    intro q hq
    by_cases hqD : q ∈ D
    · exact dvd_mul_of_dvd_left (Finset.dvd_lcm hqD) _
    · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q)
        (Finset.mem_sdiff.mpr ⟨hq, hqD⟩)) _
  have hLe := Nat.le_of_dvd (Nat.mul_pos hR hProd) hDiv
  calc
    _ ≤ (D.lcm id * ∏ q ∈ T \ D, q) / D.lcm id := Nat.div_le_div_right hLe
    _ = _ := Nat.mul_div_cancel_left _ hR

theorem card_localized_frequency_class {Q : ℕ} [NeZero Q] (N : ℕ) (K : ℝ) (T D : Finset ℕ)
    (F : Finset (ZMod Q)) (hQ : Q = T.lcm id)
    (hDT : D ⊆ T) (hPos : ∀ q ∈ T, 0 < q) (hTN : ∀ q ∈ T, q ≤ N) (hK : K ≤ N)
    (hLocal : ∀ h ∈ F, ∃ x : ℤ, |(x : ℝ) - (h.valMinAbs : ℝ)| < K / 2 ∧ ∀ q ∈ D, (q : ℤ) ∣ x) :
    F.card ≤ (2 * N + 1) * N ^ (T \ D).card := by
  have hR : 0 < D.lcm id := Nat.pos_of_ne_zero
    (Finset.lcm_ne_zero_iff.mpr (fun q hq => Nat.ne_of_gt (hPos q (hDT hq))))
  have hRQ : D.lcm id ∣ Q := by
    rw [hQ]
    exact Finset.lcm_dvd (fun q hq => Finset.dvd_lcm (hDT hq))
  have hCount := card_frequencies_near_multiples F N K hR hRQ hK (fun h hh => by
    obtain ⟨x, hx, hDiv⟩ := hLocal h hh
    exact ⟨x, hx, nat_lcm_dvd_int D x hDiv⟩)
  have hProd : (∏ q ∈ T \ D, q) ≤ N ^ (T \ D).card := by
    calc
      _ ≤ ∏ _q ∈ T \ D, N := Finset.prod_le_prod (fun q hq => hTN q (Finset.mem_sdiff.mp hq).1)
      _ = _ := Finset.prod_const _
  have hQuotient : Q / D.lcm id ≤ N ^ (T \ D).card := by
    rw [hQ]
    exact (lcm_complement_quotient_bound T D hDT hPos).trans hProd
  exact hCount.trans (Nat.mul_le_mul_left _ hQuotient)

theorem no_large_frequency_with_full_lcm {Q : ℕ} [NeZero Q] (h : ZMod Q) (x : ℤ) (K M : ℝ)
    (hKQ : K ≤ Q) (hKM : K ≤ M)
    (hNear : |(x : ℝ) - (h.valMinAbs : ℝ)| < K / 2) (hDiv : (Q : ℤ) ∣ x)
    (hLarge : M / 2 < |(h.valMinAbs : ℝ)|) : False := by
  have hCenter : |(h.valMinAbs : ℝ)| ≤ (Q : ℝ) / 2 := by
    have hi := h.valMinAbs_mem_Ioc
    have hLower : -(Q : ℝ) < (h.valMinAbs : ℝ) * 2 := by exact_mod_cast hi.1
    have hUpper : (h.valMinAbs : ℝ) * 2 ≤ Q := by exact_mod_cast hi.2
    rw [abs_le]
    constructor <;> linarith only [hLower, hUpper]
  have hXAbs : |(x : ℝ)| < Q := by
    have hh := abs_add_le ((x : ℝ) - h.valMinAbs) (h.valMinAbs : ℝ)
    have hIdentity : (x : ℝ) - h.valMinAbs + h.valMinAbs = x := by ring
    rw [hIdentity] at hh
    linarith only [hh, hNear, hCenter, hKQ]
  have hXSmall : x.natAbs < Q := by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs]
    exact_mod_cast hXAbs
  have hXZero : x = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp hDiv) hXSmall)
  rw [hXZero, Int.cast_zero, zero_sub, abs_neg] at hNear
  linarith only [hNear, hKM, hLarge]

theorem exp_sub_one_le_mul_exp (z : ℝ) : Real.exp z - 1 ≤ z * Real.exp z := by
  have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-z)) (Real.exp_nonneg z)
  have hCancel : Real.exp (-z) * Real.exp z = 1 := by rw [← Real.exp_add]; simp
  rw [hCancel] at hh
  nlinarith only [hh]

theorem nonempty_powerset_weight_bound {ι : Type*} [DecidableEq ι] (T : Finset ι) (x : ℝ) (hx : 0 ≤ x) :
    (∑ B ∈ T.powerset.erase ∅, x ^ B.card) ≤
      ((T.card : ℝ) * x) * Real.exp ((T.card : ℝ) * x) := by
  classical
  have hProd : (∏ _i ∈ T, (1 + x)) = ∑ B ∈ T.powerset, ∏ _i ∈ B, x := Finset.prod_one_add T
  have hTotal : (∑ B ∈ T.powerset, x ^ B.card) = (1 + x) ^ T.card := by
    simpa only [Finset.prod_const] using hProd.symm
  have hErase := Finset.sum_erase_add (T.powerset) (fun B => x ^ B.card)
    (Finset.mem_powerset.mpr (Finset.empty_subset T))
  simp only [Finset.card_empty, pow_zero] at hErase
  rw [hTotal] at hErase
  have hOneExp : 1 + x ≤ Real.exp x := by simpa only [add_comm] using Real.add_one_le_exp x
  have hPower := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + x) hOneExp T.card
  rw [← Real.exp_nat_mul] at hPower
  have hLast := exp_sub_one_le_mul_exp ((T.card : ℝ) * x)
  linarith only [hErase, hPower, hLast]

theorem frequency_sum_of_classification {ι : Type*} (F : Finset ι) (T : Finset ℕ)
    (f : ι → ℂ) (missing : ι → Finset ℕ) (N : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hMissing : ∀ h ∈ F, missing h ⊆ T ∧ (missing h).Nonempty)
    (hCount : ∀ B ∈ T.powerset.erase ∅,
      (F.filter (fun h => missing h = B)).card ≤ (2 * N + 1) * N ^ B.card)
    (hNorm : ∀ h ∈ F, ‖f h‖ ≤ r ^ (missing h).card) :
    ‖∑ h ∈ F, f h‖ ≤ (2 * (N : ℝ) + 1) *
      (((T.card : ℝ) * ((N : ℝ) * r)) * Real.exp ((T.card : ℝ) * ((N : ℝ) * r))) := by
  classical
  have hMaps : ∀ h ∈ F, missing h ∈ T.powerset.erase ∅ := by
    intro h hh
    exact Finset.mem_erase.mpr ⟨(hMissing h hh).2.ne_empty, Finset.mem_powerset.mpr (hMissing h hh).1⟩
  have hSplit : (∑ h ∈ F, ‖f h‖) =
      ∑ B ∈ T.powerset.erase ∅, ∑ h ∈ F.filter (fun h => missing h = B), ‖f h‖ :=
    (Finset.sum_fiberwise_of_maps_to hMaps _).symm
  have hTerm : ∀ B ∈ T.powerset.erase ∅,
      (∑ h ∈ F.filter (fun h => missing h = B), ‖f h‖) ≤
        (2 * (N : ℝ) + 1) * ((N : ℝ) * r) ^ B.card := by
    intro B hB
    calc
      _ ≤ ∑ _h ∈ F.filter (fun h => missing h = B), r ^ B.card := by
        apply Finset.sum_le_sum
        intro h hh
        have hi := Finset.mem_filter.mp hh
        simpa only [hi.2] using hNorm h hi.1
      _ = ((F.filter (fun h => missing h = B)).card : ℝ) * r ^ B.card := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((2 * N + 1) * N ^ B.card : ℕ) : ℝ) * r ^ B.card := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
        exact_mod_cast hCount B hB
      _ = _ := by push_cast; rw [mul_pow]; ring
  calc
    _ ≤ ∑ h ∈ F, ‖f h‖ := norm_sum_le _ _
    _ = ∑ B ∈ T.powerset.erase ∅, ∑ h ∈ F.filter (fun h => missing h = B), ‖f h‖ := hSplit
    _ ≤ ∑ B ∈ T.powerset.erase ∅, (2 * (N : ℝ) + 1) * ((N : ℝ) * r) ^ B.card := Finset.sum_le_sum hTerm
    _ = (2 * (N : ℝ) + 1) * ∑ B ∈ T.powerset.erase ∅, ((N : ℝ) * r) ^ B.card := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (nonempty_powerset_weight_bound T ((N : ℝ) * r)
      (mul_nonneg (Nat.cast_nonneg N) hr)) (by positivity)

theorem tendsto_nat_pow_exp_neg_log (k : ℕ) (a : ℝ) (hka : (k : ℝ) < a) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ k * Real.exp (-a * Real.log N)) atTop (𝓝 0) := by
  have hlim := (tendsto_rpow_neg_atTop (sub_pos.mpr hka)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hNReal : (0 : ℝ) < N := by exact_mod_cast hN
  have hExp : Real.exp (-a * Real.log N) = (N : ℝ) ^ (-a) := by
    rw [Real.rpow_def_of_pos hNReal]
    congr 1
    ring
  rw [hExp, ← Real.rpow_natCast (N : ℝ) k, ← Real.rpow_add hNReal]
  dsimp only [Function.comp_def]
  congr 1
  ring

noncomputable def classificationMajorant (N : ℕ) : ℝ :=
  (2 * (N : ℝ) + 1) * ((N : ℝ) ^ 2 * Real.exp (-100 * Real.log N)) *
    Real.exp ((N : ℝ) ^ 2 * Real.exp (-100 * Real.log N))

theorem tendsto_classificationMajorant : Tendsto classificationMajorant atTop (𝓝 0) := by
  have h2 := tendsto_nat_pow_exp_neg_log 2 100 (by norm_num)
  have h3 := tendsto_nat_pow_exp_neg_log 3 100 (by norm_num)
  have hExp := (Real.continuous_exp.tendsto (0 : ℝ)).comp h2
  have hlim : Tendsto (fun N : ℕ =>
      (2 * ((N : ℝ) ^ 3 * Real.exp (-100 * Real.log N)) + (N : ℝ) ^ 2 * Real.exp (-100 * Real.log N)) *
        Real.exp ((N : ℝ) ^ 2 * Real.exp (-100 * Real.log N))) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add, Real.exp_zero, zero_mul, Function.comp_def] using
      ((h3.const_mul 2).add h2).mul hExp
  convert hlim using 1
  funext N
  dsimp [classificationMajorant]
  ring

theorem frequency_sum_le_classificationMajorant {ι : Type*} (F : Finset ι) (T : Finset ℕ)
    (f : ι → ℂ) (missing : ι → Finset ℕ) (N : ℕ) (hTN : T.card ≤ N)
    (hMissing : ∀ h ∈ F, missing h ⊆ T ∧ (missing h).Nonempty)
    (hCount : ∀ B ∈ T.powerset.erase ∅,
      (F.filter (fun h => missing h = B)).card ≤ (2 * N + 1) * N ^ B.card)
    (hNorm : ∀ h ∈ F, ‖f h‖ ≤ (Real.exp (-100 * Real.log N)) ^ (missing h).card) :
    ‖∑ h ∈ F, f h‖ ≤ classificationMajorant N := by
  let r := Real.exp (-100 * Real.log N)
  let s := (T.card : ℝ) * ((N : ℝ) * r)
  let y := (N : ℝ) ^ 2 * r
  have hr : 0 ≤ r := Real.exp_nonneg _
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hCard : (T.card : ℝ) ≤ N := by exact_mod_cast hTN
  have hsy : s ≤ y := by
    have hh := mul_le_mul_of_nonneg_right hCard (mul_nonneg (Nat.cast_nonneg N) hr)
    dsimp [s, y]
    nlinarith only [hh]
  have hProd : s * Real.exp s ≤ y * Real.exp y :=
    mul_le_mul hsy (Real.exp_le_exp.mpr hsy) (Real.exp_nonneg _) hy
  have hBound := frequency_sum_of_classification F T f missing N r hr hMissing hCount hNorm
  calc
    _ ≤ (2 * (N : ℝ) + 1) * (s * Real.exp s) := hBound
    _ ≤ (2 * (N : ℝ) + 1) * (y * Real.exp y) := mul_le_mul_of_nonneg_left hProd (by positivity)
    _ = classificationMajorant N := by dsimp [y, r, classificationMajorant]; ring

theorem eventually_frequency_sum_of_classification {ι : Type*} :
    ∀ᶠ N : ℕ in atTop, ∀ F : Finset ι, ∀ T : Finset ℕ, ∀ f : ι → ℂ, ∀ missing : ι → Finset ℕ,
      T.card ≤ N → (∀ h ∈ F, missing h ⊆ T ∧ (missing h).Nonempty) →
      (∀ B ∈ T.powerset.erase ∅, (F.filter (fun h => missing h = B)).card ≤ (2 * N + 1) * N ^ B.card) →
      (∀ h ∈ F, ‖f h‖ ≤ (Real.exp (-100 * Real.log N)) ^ (missing h).card) →
      ‖∑ h ∈ F, f h‖ ≤ 1 / 4 := by
  filter_upwards [tendsto_classificationMajorant.eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with N hSmall F T f missing hTN hMissing hCount hNorm
  exact (frequency_sum_le_classificationMajorant F T f missing N hTN hMissing hCount hNorm).trans hSmall.le

noncomputable def rareDivisorSet (c τ : ℝ) (N : ℕ) (A : Finset ℕ) (h : ℤ) : Finset ℕ :=
  (divisorPrimePowers N A).filter (fun q =>
    ((((A.filter (fun n => q ∣ n)).filter
      (fun n => localizationWidth c N / 2 ≤ |((h : ZMod n).valMinAbs : ℝ)|)).card : ℝ) < localizationRarity c τ N))

theorem eventually_rareDivisorSet_localization (c τ : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, ∀ h : ℤ,
      A ⊆ Finset.Icc 1 N → (∀ n ∈ A, c * N ≤ (n : ℝ)) →
      (∀ n ∈ A, PrimePowerSmooth (smoothCutoff 6 N) n) →
      (∀ n ∈ A, (primePowerMultiplicity N n : ℝ) ≤ (Real.log (Real.log N)) ^ 2) →
      (∀ q ∈ divisorPrimePowers N A, 1 / (Real.log (Real.log N)) ^ 2 ≤
        (q : ℝ) * (reciprocalSum (A.filter (fun n => q ∣ n)) : ℝ)) →
      ∃ x : ℤ, |(x : ℝ) - h| < localizationWidth c N / 2 ∧
        ∀ q ∈ rareDivisorSet c τ N A h, (q : ℤ) ∣ x := by
  filter_upwards [eventually_rare_divisor_localization c τ hc hc1 hτ] with N hLocal A h hA hmin hSmooth hMult hMass
  apply hLocal A (rareDivisorSet c τ N A h) h hA hmin hMult
  intro q hq
  have hqi := Finset.mem_filter.mp hq
  have hqPP := Finset.mem_filter.mp hqi.1
  have hqAll := Finset.mem_filter.mp hqPP.1
  obtain ⟨n, hn, hqn⟩ := hqPP.2
  refine ⟨(Finset.mem_Icc.mp hqAll.1).1, ?_, hMass q hqi.1, hqi.2⟩
  exact hSmooth n hn q hqAll.2 hqn

theorem bad_residue_energy (A : Finset ℕ) (N : ℕ) (p : ℕ → ℝ) (h : ℤ) (K τ : ℝ)
    (hN : 0 < N) (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hA : A ⊆ Finset.Icc 1 N)
    (hVar : ∀ n ∈ A, τ ≤ p n * (1 - p n)) :
    (τ * (K / (2 * N)) ^ 2) * ((A.filter (fun n => K / 2 ≤ |((h : ZMod n).valMinAbs : ℝ)|)).card : ℝ) ≤
      ∑ n ∈ A, p n * (1 - p n) * balancedPhase h n ^ 2 := by
  have hNReal : (0 : ℝ) < N := by exact_mod_cast hN
  let B := A.filter (fun n => K / 2 ≤ |((h : ZMod n).valMinAbs : ℝ)|)
  have hPoint : ∀ n ∈ B, τ * (K / (2 * N)) ^ 2 ≤ p n * (1 - p n) * balancedPhase h n ^ 2 := by
    intro n hn
    obtain ⟨hnA, hBad⟩ := Finset.mem_filter.mp hn
    have hni := Finset.mem_Icc.mp (hA hnA)
    have hnReal : (0 : ℝ) < n := by exact_mod_cast hni.1
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast hni.2
    have hPhase : K / (2 * N) ≤ |balancedPhase h n| := by
      rw [balancedPhase, abs_div, abs_of_pos hnReal]
      calc
        _ = (K / 2) / N := by ring
        _ ≤ |((h : ZMod n).valMinAbs : ℝ)| / N := div_le_div_of_nonneg_right hBad hNReal.le
        _ ≤ |((h : ZMod n).valMinAbs : ℝ)| / n := div_le_div_of_nonneg_left (abs_nonneg _) hnReal hnN
    have hSquare : (K / (2 * N)) ^ 2 ≤ balancedPhase h n ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ K / (2 * N)) hPhase 2
    exact (mul_le_mul_of_nonneg_left hSquare hτ).trans
      (mul_le_mul_of_nonneg_right (hVar n hnA) (sq_nonneg _))
  calc
    _ = ∑ _n ∈ B, τ * (K / (2 * N)) ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ n ∈ B, p n * (1 - p n) * balancedPhase h n ^ 2 := Finset.sum_le_sum hPoint
    _ ≤ ∑ n ∈ A, p n * (1 - p n) * balancedPhase h n ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro n hn hnnot
      exact mul_nonneg (hτ.trans (hVar n hn)) (sq_nonneg _)

theorem fourierTerm_norm_of_many_bad_groups {Q x N : ℕ} [NeZero Q]
    (A B : Finset ℕ) (p : ℕ → ℝ) (h : ℤ) (c τ : ℝ)
    (hN : 0 < N) (hc : 0 < c) (hτ : 0 < τ) (hLL : 0 < Real.log (Real.log N))
    (hA : A ⊆ Finset.Icc 1 N) (hDiv : ∀ n ∈ A, n ∣ Q)
    (hp : ∀ n ∈ A, 0 ≤ p n ∧ p n ≤ 1) (hVar : ∀ n ∈ A, τ ≤ p n * (1 - p n))
    (hMult : ∀ n ∈ A, (primePowerMultiplicity N n : ℝ) ≤ (Real.log (Real.log N)) ^ 2)
    (hB : B ⊆ divisorPrimePowers N A)
    (hBad : ∀ q ∈ B, localizationRarity c τ N ≤
      ((((A.filter (fun n => q ∣ n)).filter
        (fun n => localizationWidth c N / 2 ≤ |((h : ZMod n).valMinAbs : ℝ)|)).card : ℝ))) :
    ‖fourierTerm A p (fun n => ((Q / n : ℕ) : ZMod Q)) (x : ZMod Q) (h : ZMod Q)‖ ≤
      (Real.exp (-100 * Real.log N)) ^ B.card := by
  have hNReal : (0 : ℝ) < N := by exact_mod_cast hN
  have hK : 0 < localizationWidth c N := by unfold localizationWidth; positivity
  have hPer : 0 ≤ τ * (localizationWidth c N / (2 * N)) ^ 2 := by positivity
  have hIdentity : (τ * (localizationWidth c N / (2 * N)) ^ 2) * localizationRarity c τ N =
      (25 / 2 : ℝ) * Real.log N * (Real.log (Real.log N)) ^ 2 := by
    unfold localizationRarity
    field_simp [hτ.ne', hK.ne', hNReal.ne']
    ring
  have hEnergy : ∀ q ∈ B, (25 / 2 : ℝ) * Real.log N * (Real.log (Real.log N)) ^ 2 ≤
      ∑ n ∈ A.filter (fun n => q ∣ n), p n * (1 - p n) * balancedPhase h n ^ 2 := by
    intro q hq
    have hCard := mul_le_mul_of_nonneg_left (hBad q hq) hPer
    rw [hIdentity] at hCard
    exact hCard.trans (bad_residue_energy _ N p h (localizationWidth c N) τ hN hK.le hτ.le
      ((Finset.filter_subset _ _).trans hA) (fun n hn => hVar n (Finset.mem_filter.mp hn).1))
  have hIncidence : ∀ n ∈ A, ((B.filter (fun q => n ∈ A.filter (fun m => q ∣ m))).card : ℝ) ≤
      (Real.log (Real.log N)) ^ 2 := by
    intro n hn
    have hSub : B.filter (fun q => n ∈ A.filter (fun m => q ∣ m)) ⊆
        ((Finset.Icc 1 N).filter IsPrimePow).filter (fun q => q ∣ n) := by
      intro q hq
      have hqi := Finset.mem_filter.mp hq
      have hPP := (Finset.mem_filter.mp (hB hqi.1)).1
      exact Finset.mem_filter.mpr ⟨hPP, (Finset.mem_filter.mp hqi.2).2⟩
    have hCard : ((B.filter (fun q => n ∈ A.filter (fun m => q ∣ m))).card : ℝ) ≤
        primePowerMultiplicity N n := by exact_mod_cast Finset.card_le_card hSub
    exact hCard.trans (hMult n hn)
  have hBound := fourierTerm_norm_le_group_energy (x := x) A B (fun q => A.filter (fun n => q ∣ n)) p h
    ((25 / 2 : ℝ) * Real.log N * (Real.log (Real.log N)) ^ 2) ((Real.log (Real.log N)) ^ 2)
    (fun n hn => (Finset.mem_Icc.mp (hA hn)).1) hDiv hp (sq_pos_of_pos hLL)
    (fun q hq => Finset.filter_subset _ _) hIncidence hEnergy
  have hExponent : -(8 * ((25 / 2 : ℝ) * Real.log N * (Real.log (Real.log N)) ^ 2) * B.card /
      (Real.log (Real.log N)) ^ 2) = (B.card : ℝ) * (-100 * Real.log N) := by field_simp [hLL.ne']; ring
  rw [hExponent, Real.exp_nat_mul] at hBound
  exact hBound

theorem eventually_large_frequency_bound_regular (c τ : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hτ : 0 < τ) :
    ∀ᶠ N : ℕ in atTop, ∀ (Q x : ℕ) [NeZero Q] (A : Finset ℕ) (p : ℕ → ℝ),
      Q = A.lcm id → A.Nonempty → A ⊆ Finset.Icc 1 N →
      (∀ n ∈ A, c * N ≤ (n : ℝ)) →
      (∀ n ∈ A, PrimePowerSmooth (smoothCutoff 6 N) n) →
      (∀ n ∈ A, (primePowerMultiplicity N n : ℝ) ≤ (Real.log (Real.log N)) ^ 2) →
      (∀ q ∈ divisorPrimePowers N A, 1 / (Real.log (Real.log N)) ^ 2 ≤
        (q : ℝ) * (reciprocalSum (A.filter (fun n => q ∣ n)) : ℝ)) →
      (∀ n ∈ A, 0 ≤ p n ∧ p n ≤ 1) → (∀ n ∈ A, τ ≤ p n * (1 - p n)) →
      ‖∑ h ∈ Finset.univ.filter (fun h : ZMod Q => c * N / 2 < |(h.valMinAbs : ℝ)|),
        fourierTerm A p (fun n => ((Q / n : ℕ) : ZMod Q)) (x : ZMod Q) h‖ ≤ 1 / 4 := by
  classical
  filter_upwards [eventually_rareDivisorSet_localization c τ hc hc1 hτ,
    tendsto_classificationMajorant.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    eventually_gt_atTop (0 : ℕ),
    tendsto_log_log_coe_at_top.eventually (eventually_gt_atTop (0 : ℝ))]
      with N hLocal hSmall hN hLL Q x inst A p hQ hAne hA hmin hSmooth hMult hMass hp hVar
  let T := divisorPrimePowers N A
  let F := Finset.univ.filter (fun z : ZMod Q => c * N / 2 < |(z.valMinAbs : ℝ)|)
  let missing := fun z : ZMod Q => T \ rareDivisorSet c τ N A z.valMinAbs
  let f := fun z : ZMod Q => fourierTerm A p (fun n => ((Q / n : ℕ) : ZMod Q)) (x : ZMod Q) z
  have hTsub : T ⊆ Finset.Icc 1 N := by
    intro q hq
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hTpos : ∀ q ∈ T, 0 < q := fun q hq => (Finset.mem_Icc.mp (hTsub hq)).1
  have hTN : ∀ q ∈ T, q ≤ N := fun q hq => (Finset.mem_Icc.mp (hTsub hq)).2
  have hTcard : T.card ≤ N := by
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card hTsub
  have hQPrime : Q = T.lcm id := hQ.trans (divisorPrimePowers_lcm N A hA).symm
  have hDiv : ∀ n ∈ A, n ∣ Q := by
    intro n hn
    rw [hQ]
    exact Finset.dvd_lcm hn
  have hKmin : localizationWidth c N ≤ c * N := by
    have hU : 0 ≤ localizationPower N := Real.rpow_nonneg (log_nat_nonneg N) _
    exact mul_le_of_le_one_right (mul_nonneg hc.le (Nat.cast_nonneg N))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hU))
  have hMQ : c * (N : ℝ) ≤ Q := by
    obtain ⟨n, hn⟩ := hAne
    have hnQ : n ≤ Q := Nat.le_of_dvd (NeZero.pos Q) (hDiv n hn)
    exact (hmin n hn).trans (by exact_mod_cast hnQ)
  have hKQ := hKmin.trans hMQ
  have hKN := localizationWidth_le c N hc.le hc1
  have hLocalA : ∀ h : ℤ, ∃ y : ℤ, |(y : ℝ) - h| < localizationWidth c N / 2 ∧
      ∀ q ∈ rareDivisorSet c τ N A h, (q : ℤ) ∣ y :=
    fun h => hLocal A h hA hmin hSmooth hMult hMass
  have hMissing : ∀ z ∈ F, missing z ⊆ T ∧ (missing z).Nonempty := by
    intro z hz
    refine ⟨Finset.sdiff_subset, ?_⟩
    by_contra hEmpty
    have hSub : T ⊆ rareDivisorSet c τ N A z.valMinAbs := by
      intro q hq
      by_contra hNot
      exact hEmpty ⟨q, Finset.mem_sdiff.mpr ⟨hq, hNot⟩⟩
    obtain ⟨y, hy, hyDiv⟩ := hLocalA z.valMinAbs
    have hyQ : (Q : ℤ) ∣ y := by
      rw [hQPrime]
      exact nat_lcm_dvd_int T y (fun q hq => hyDiv q (hSub hq))
    exact no_large_frequency_with_full_lcm z y (localizationWidth c N) (c * N) hKQ hKmin
      hy hyQ (Finset.mem_filter.mp hz).2
  have hCount : ∀ B ∈ T.powerset.erase ∅,
      (F.filter (fun z => missing z = B)).card ≤ (2 * N + 1) * N ^ B.card := by
    intro B hB
    let D := T \ B
    have hBT : B ⊆ T := Finset.mem_powerset.mp (Finset.mem_erase.mp hB).2
    have hDiff : T \ D = B := by
      ext q
      simp only [D, Finset.mem_sdiff]
      constructor
      · rintro ⟨hqT, hqNotD⟩
        by_contra hqNotB
        exact hqNotD ⟨hqT, hqNotB⟩
      · intro hqB
        exact ⟨hBT hqB, fun hh => hh.2 hqB⟩
    have hClassLocal : ∀ z ∈ F.filter (fun z => missing z = B),
        ∃ y : ℤ, |(y : ℝ) - z.valMinAbs| < localizationWidth c N / 2 ∧ ∀ q ∈ D, (q : ℤ) ∣ y := by
      intro z hz
      have hzi := Finset.mem_filter.mp hz
      obtain ⟨y, hy, hyDiv⟩ := hLocalA z.valMinAbs
      refine ⟨y, hy, ?_⟩
      intro q hq
      apply hyDiv q
      by_contra hNot
      have hqMissing : q ∈ missing z := Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hq).1, hNot⟩
      rw [hzi.2] at hqMissing
      exact (Finset.mem_sdiff.mp hq).2 hqMissing
    have hC := card_localized_frequency_class N (localizationWidth c N) T D _ hQPrime
      Finset.sdiff_subset hTpos hTN hKN hClassLocal
    rw [hDiff] at hC
    exact hC
  have hNorm : ∀ z ∈ F, ‖f z‖ ≤ (Real.exp (-100 * Real.log N)) ^ (missing z).card := by
    intro z hz
    have hBad : ∀ q ∈ missing z, localizationRarity c τ N ≤
        ((((A.filter (fun n => q ∣ n)).filter
          (fun n => localizationWidth c N / 2 ≤ |((z.valMinAbs : ZMod n).valMinAbs : ℝ)|)).card : ℝ)) := by
      intro q hq
      have hqi := Finset.mem_sdiff.mp hq
      apply le_of_not_gt
      intro hRare
      exact hqi.2 (Finset.mem_filter.mpr ⟨hqi.1, hRare⟩)
    have hh := fourierTerm_norm_of_many_bad_groups (x := x) A (missing z) p z.valMinAbs c τ hN hc hτ hLL
      hA hDiv hp hVar hMult Finset.sdiff_subset hBad
    simpa only [f, ZMod.coe_valMinAbs] using hh
  have hBound := frequency_sum_le_classificationMajorant F T f missing N hTcard hMissing hCount hNorm
  exact hBound.trans hSmall.le

theorem eventually_exact_subset_regular_family (F : ℕ → Finset ℕ) (p : ℕ → ℕ → ℝ)
    (target : ℕ → ℚ) (c α τ : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (hα : 0 < α) (hτ : 0 < τ)
    (hF : ∀ N, F N ⊆ Finset.Icc 1 N) (hmin : ∀ N n, n ∈ F N → c * N ≤ (n : ℝ))
    (hSmooth : ∀ N n, n ∈ F N → PrimePowerSmooth (smoothCutoff 6 N) n)
    (hMult : ∀ N n, n ∈ F N → (primePowerMultiplicity N n : ℝ) ≤ (Real.log (Real.log N)) ^ 2)
    (hMass : ∀ N q, q ∈ divisorPrimePowers N (F N) → 1 / (Real.log (Real.log N)) ^ 2 ≤
      (q : ℝ) * (reciprocalSum ((F N).filter (fun n => q ∣ n)) : ℝ))
    (hCard : ∀ᶠ N : ℕ in atTop, α * N ≤ ((F N).card : ℝ))
    (hp : ∀ᶠ N : ℕ in atTop, ∀ n ∈ F N, 0 ≤ p N n ∧ p N n ≤ 1)
    (hVar : ∀ᶠ N : ℕ in atTop, ∀ n ∈ F N, τ ≤ p N n * (1 - p N n))
    (hTarget : ∀ᶠ N : ℕ in atTop, 0 ≤ target N ∧ (target N).den ∣ (F N).lcm id)
    (hMean : ∀ᶠ N : ℕ in atTop, (∑ n ∈ F N, p N n / n) = (target N : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∃ B ⊆ F N, reciprocalSum B = target N := by
  have hPos : ∀ N n, n ∈ F N → 0 < n := fun N n hn => (Finset.mem_Icc.mp (hF N hn)).1
  have hGrowth := eventually_smooth_lcm_fourier_growth F hPos 6 (by norm_num) hSmooth c hc
  filter_upwards [eventually_major_parameters c hc, eventually_middle_parameters α τ hα hτ,
    eventually_large_frequency_bound_regular c τ hc hc1 hτ, hGrowth,
    hCard, hp, hVar, hTarget, hMean, eventually_gt_atTop (0 : ℕ)]
      with N hMajor hMiddle hLarge hQGrowth hCardN hpN hVarN hTargetN hMeanN hN
  let Q := (F N).lcm id
  have hQPos : 0 < Q := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun n hn => (hPos N n hn).ne'))
  let : NeZero Q := ⟨hQPos.ne'⟩
  obtain ⟨x, hx⟩ := exists_numerator_over_common (Q := Q) (target N) hTargetN.1 hTargetN.2
  have hNReal : (0 : ℝ) < N := by exact_mod_cast hN
  have hFne : (F N).Nonempty := by
    apply Finset.card_pos.mp
    have hCardPos : (0 : ℝ) < (F N).card := (mul_pos hα hNReal).trans_le hCardN
    exact_mod_cast hCardPos
  have hExpected : (∑ n ∈ F N, p N n / n) = (x : ℝ) / Q := by
    rw [hMeanN]
    simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun t : ℚ => (t : ℝ)) hx
  have hMN : c * (N : ℝ) ≤ N := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 hNReal.le
  have hDiv : ∀ n ∈ F N, n ∣ Q := fun n hn => Finset.dvd_lcm hn
  have hLargeN := hLarge Q x (F N) (p N) rfl hFne (hF N) (hmin N) (hSmooth N)
    (hMult N) (hMass N) hpN hVarN
  obtain ⟨B, hB, hSum⟩ := exact_subset_of_large_frequency_bound (F N) (p N)
    ((N : ℝ) ^ (3 / 5 : ℝ)) (c * N) τ hN (mul_pos hc hNReal) hMN
    (Real.rpow_nonneg hNReal.le _) hMajor.1 (hF N) (hmin N) hDiv hpN hτ.le hVarN hExpected
    hMajor.2.1 hMajor.2.2 (hMiddle (F N).card hCardN) hLargeN hQGrowth.1 hQGrowth.2
  exact ⟨B, hB, hSum.trans hx.symm⟩

theorem eventually_complement_regular_family (F : ℕ → Finset ℕ) (c β κ : ℝ) (r : ℚ)
    (hc : 0 < c) (hc1 : c ≤ 1) (hβ : 0 < β) (hκ : 0 < κ) (hr : 0 < r)
    (hF : ∀ N, F N ⊆ Finset.Icc 1 N) (hmin : ∀ N n, n ∈ F N → c * N ≤ (n : ℝ))
    (hSmooth : ∀ N n, n ∈ F N → PrimePowerSmooth (smoothCutoff 6 N) n)
    (hMult : ∀ N n, n ∈ F N → (primePowerMultiplicity N n : ℝ) ≤ (Real.log (Real.log N)) ^ 2)
    (hMass : ∀ N q, q ∈ divisorPrimePowers N (F N) → 1 / (Real.log (Real.log N)) ^ 2 ≤
      (q : ℝ) * (reciprocalSum ((F N).filter (fun n => q ∣ n)) : ℝ))
    (hR : Tendsto (fun N => (reciprocalSum (F N) : ℝ)) atTop (𝓝 ((r : ℝ) + κ)))
    (hDensity : Tendsto (fun N => (F N).card / (N : ℝ)) atTop (𝓝 β))
    (hDen : ∀ᶠ N : ℕ in atTop, r.den ∣ (F N).lcm id) :
    ∀ᶠ N : ℕ in atTop, ∃ G ⊆ F N, reciprocalSum G = reciprocalSum (F N) - r := by
  let target := fun N => reciprocalSum (F N) - r
  let w := fun N => (target N : ℝ) / (reciprocalSum (F N) : ℝ)
  let w₀ := κ / ((r : ℝ) + κ)
  let τ := w₀ * (1 - w₀) / 2
  have hrReal : (0 : ℝ) < r := by exact_mod_cast hr
  have hTotal : 0 < (r : ℝ) + κ := by positivity
  have hw₀ : 0 < w₀ := div_pos hκ hTotal
  have hw₀1 : w₀ < 1 := (div_lt_one hTotal).mpr (by linarith)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hRconst : Tendsto (fun _N : ℕ => (r : ℝ)) atTop (𝓝 (r : ℝ)) := tendsto_const_nhds
  have hDiff : Tendsto (fun N => (reciprocalSum (F N) : ℝ) - (r : ℝ)) atTop (𝓝 κ) := by
    simpa only [add_sub_cancel_left] using hR.sub hRconst
  have hw : Tendsto w atTop (𝓝 w₀) := by
    apply (hDiff.div hR hTotal.ne').congr'
    filter_upwards with N
    simp only [w, target, Rat.cast_sub, Pi.div_apply]
  have hwRange := hw.eventually (Ioo_mem_nhds hw₀ hw₀1)
  have hVariance : Tendsto (fun N => w N * (1 - w N)) atTop (𝓝 (w₀ * (1 - w₀))) :=
    hw.mul (tendsto_const_nhds.sub hw)
  have hτlt : τ < w₀ * (1 - w₀) := by dsimp [τ]; nlinarith [mul_pos hw₀ (sub_pos.mpr hw₀1)]
  have hVar : ∀ᶠ N : ℕ in atTop, ∀ n ∈ F N, τ ≤ w N * (1 - w N) := by
    filter_upwards [hVariance.eventually (Ioi_mem_nhds hτlt)]
      with N hN n hn
    exact hN.le
  have hp : ∀ᶠ N : ℕ in atTop, ∀ n ∈ F N, 0 ≤ w N ∧ w N ≤ 1 := by
    filter_upwards [hwRange] with N hN n hn
    exact ⟨hN.1.le, hN.2.le⟩
  have hRLower := hR.eventually (Ioi_mem_nhds (by linarith : (r : ℝ) < (r : ℝ) + κ))
  have hCard : ∀ᶠ N : ℕ in atTop, (β / 2) * N ≤ ((F N).card : ℝ) := by
    filter_upwards [hDensity.eventually (Ioi_mem_nhds (by linarith : β / 2 < β)),
      eventually_gt_atTop (0 : ℕ)] with N hD hN
    have hNReal : (0 : ℝ) < N := by exact_mod_cast hN
    exact ((le_div_iff₀ hNReal).mp hD.le)
  have hTarget : ∀ᶠ N : ℕ in atTop, 0 ≤ target N ∧ (target N).den ∣ (F N).lcm id := by
    filter_upwards [hDen, hRLower] with N hD hRL
    have hTargetNonneg : (0 : ℝ) ≤ (target N : ℝ) := by dsimp [target]; push_cast; linarith only [hRL]
    have hQPos : 0 < (F N).lcm id := Nat.pos_of_ne_zero
      (Finset.lcm_ne_zero_iff.mpr (fun n hn => Nat.ne_of_gt (Finset.mem_Icc.mp (hF N hn)).1))
    let : NeZero ((F N).lcm id) := ⟨hQPos.ne'⟩
    refine ⟨by exact_mod_cast hTargetNonneg, ?_⟩
    have hRecipDen := reciprocalSum_den_dvd_common (Q := (F N).lcm id) (F N) (fun n hn => Finset.dvd_lcm hn)
    exact (Rat.sub_den_dvd_lcm (reciprocalSum (F N)) r).trans (Nat.lcm_dvd hRecipDen hD)
  have hMean : ∀ᶠ N : ℕ in atTop, (∑ n ∈ F N, w N / n) = (target N : ℝ) := by
    filter_upwards [hRLower] with N hRL
    exact constant_probability_mean (F N) (target N : ℝ) (hrReal.trans hRL)
  exact eventually_exact_subset_regular_family F (fun N _n => w N) target c (β / 2) τ
    hc hc1 (half_pos hβ) hτ hF hmin hSmooth hMult hMass hCard hp hVar hTarget hMean

theorem windowDenseExpansions_proved : WindowDenseExpansions := by
  intro D hD _hDsf r hr hIntegral κ hκ _hκrange θ hθ
  let ρ := coprimeDensity D
  let c := Real.exp (-((r : ℝ) + κ) / ρ)
  let β := ρ * (1 - c)
  have hρ : 0 < ρ := coprimeDensity_pos hD
  have hrReal : (0 : ℝ) < r := by exact_mod_cast hr
  have hc : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hρ)
  have hβ : 0 < β := mul_pos hρ (sub_pos.mpr hc1)
  have hLog : ρ * Real.log (1 / c) = (r : ℝ) + κ := by
    rw [one_div, Real.log_inv, show Real.log c = -((r : ℝ) + κ) / ρ from Real.log_exp _]
    field_simp [hρ.ne']
  obtain ⟨F, hSub, hSmooth, hMult, hRich, hR, hDensity, hDen⟩ := exists_regular_coprimeWindow
    D hD c hc hc1 6 (by norm_num) r.den r.den_pos hIntegral
  have hF : ∀ N, F N ⊆ Finset.Icc 1 N := fun N => (hSub N).trans (coprimeWindow_subset D c N)
  have hmin : ∀ N n, n ∈ F N → c * N ≤ (n : ℝ) := by
    intro N n hn
    exact ((mem_coprimeWindow_iff D c hc.le N n).mp (hSub N hn)).2.2.2.le
  have hMass : ∀ N q, q ∈ divisorPrimePowers N (F N) →
      1 / (Real.log (Real.log N)) ^ 2 ≤
        (q : ℝ) * (reciprocalSum ((F N).filter (fun n => q ∣ n)) : ℝ) := by
    intro N q hq
    have hqi := Finset.mem_filter.mp hq
    have hPP := (Finset.mem_filter.mp hqi.1).2
    simpa only [one_div] using hRich N q hPP hqi.2
  rw [hLog] at hR
  have hComplement := eventually_complement_regular_family F c β κ r hc hc1.le hβ hκ hr
    hF hmin hSmooth hMult hMass hR hDensity hDen
  have hRconst : Tendsto (fun _N : ℕ => (r : ℝ)) atTop (𝓝 (r : ℝ)) := tendsto_const_nhds
  have hDifference : Tendsto (fun N => (F N).card / (N : ℝ) -
      ((reciprocalSum (F N) : ℝ) - (r : ℝ))) atTop (𝓝 (β - κ)) := by
    have hh := hDensity.sub (hR.sub hRconst)
    simpa only [add_sub_cancel_left, Pi.sub_apply] using hh
  filter_upwards [hComplement, hDifference.eventually
    (Ioi_mem_nhds (by linarith : β - κ - θ < β - κ)), eventually_gt_atTop (0 : ℕ)]
      with N hSelect hLower hN
  obtain ⟨G, hGF, hGSum⟩ := hSelect
  obtain ⟨hSum, hCard⟩ := complement_expansion (hF N) hGF hGSum
  refine ⟨F N \ G, Finset.sdiff_subset.trans (hF N), ?_, hSum, ?_⟩
  · intro n hn
    have hnF := (Finset.mem_sdiff.mp hn).1
    exact ((mem_coprimeWindow_iff D c hc.le N n).mp (hSub N hnF)).2.2.1.symm
  · have hNReal : (0 : ℝ) < N := by exact_mod_cast hN
    have hLowerMult := mul_le_mul_of_nonneg_right hLower.le hNReal.le
    have hExpression : (((F N).card / (N : ℝ)) -
        ((reciprocalSum (F N) : ℝ) - (r : ℝ))) * N =
          ((F N).card : ℝ) - N * (reciprocalSum G : ℝ) := by
      rw [hGSum, Rat.cast_sub]
      field_simp [hNReal.ne']
    rw [hExpression] at hLowerMult
    exact hLowerMult.trans hCard

theorem erdos_problem_319 : FullAsymptotic := by
  exact fullAsymptotic_of_windowDenseExpansions windowDenseExpansions_proved

theorem erdos_problem_319_limit :
    Tendsto (fun N : ℕ => (maxSize N : ℝ) / N) atTop (𝓝 1) := by
  exact erdos_problem_319

theorem erdos_problem_319_witnesses :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ∃ δ : ℕ → ℤ,
        (∀ n : ℕ, δ n = 1 ∨ δ n = -1) ∧
        (∑ n ∈ A, (δ n : ℚ) / n) = 0 ∧
        (∀ C ⊆ A, C ≠ ∅ → C ≠ A → (∑ n ∈ C, (δ n : ℚ) / n) ≠ 0) ∧
        (1 - ε) * N ≤ (A.card : ℝ) := by
  intro ε hε
  filter_upwards [nearFullWitnesses_of_fullAsymptotic erdos_problem_319 ε hε] with N hN
  obtain ⟨A, hA, ⟨δ, hSum, hMinimal⟩, hCard⟩ := hN
  refine ⟨A, hA, fun n => (δ n : ℤ), ?_, ?_, ?_, hCard⟩
  · intro n
    exact Int.isUnit_eq_one_or (δ n).isUnit
  · simpa only [signedSum] using hSum
  · intro C hC hCne hCA hZero
    have hh : signedSum C δ = 0 := by simpa only [signedSum] using hZero
    exact (hMinimal C hC hh).elim hCne hCA

end Erdos319Formal
