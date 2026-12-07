import Mathlib
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.FareyErrorSup

/-!
GRH-conditional `2s`-energy bound for Goldbach exceptions in an arithmetic progression `a + q k`,
`|k| ≤ H`, proved via Farey major-arc approximation, comb-averaged Selberg-Gallagher `L^2`
estimates, and `L^1`-`L^∞` Holder interpolation.
-/

open Complex Real MeasureTheory Set Filter Finset
open SingleN2sMain SingleN2sSelberg
open scoped BigOperators

private lemma singleN2s_parseval (D : Finset ℤ) :
    ∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ 2 = (D.card : ℝ) := by
  have hceq :
      (((∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ 2 : ℝ) : ℂ)) = (D.card : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hpt : ∀ α : ℝ, ((‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ 2 : ℝ) : ℂ) =
        ∑ k₁ ∈ D, ∑ k₂ ∈ D, e (((k₁ - k₂ : ℤ) : ℝ) * α) := by
      intro α
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [← e_neg, ← e_add]; congr 1; push_cast; ring
    simp_rw [hpt]
    have hint2 : ∀ k₁ k₂ : ℤ, IntervalIntegrable (fun α : ℝ => e (((k₁ - k₂ : ℤ) : ℝ) * α)) volume 0 1 :=
      fun k₁ k₂ => (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral_sum_finset _ _ 0 1 fun k₁ _ => intervalIntegrable_sum_finset _ _ 0 1 fun k₂ _ => hint2 k₁ k₂]
    calc ∑ k₁ ∈ D, ∫ α in (0 : ℝ)..1, ∑ k₂ ∈ D, e (((k₁ - k₂ : ℤ) : ℝ) * α)
        = ∑ k₁ ∈ D, ∑ k₂ ∈ D, (if k₁ - k₂ = 0 then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun k₁ _ => ?_
          rw [intervalIntegral_sum_finset _ _ 0 1 fun k₂ _ => hint2 k₁ k₂]
          exact Finset.sum_congr rfl fun k₂ _ => integral_e_int (k₁ - k₂)
      _ = ∑ _k₁ ∈ D, (1 : ℂ) := by
          refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
          rw [Finset.sum_eq_single k₁]
          · simp
          · intro k₂ _ hne; rw [if_neg (sub_ne_zero.mpr hne.symm)]
          · intro hnot; exact absurd hk₁ hnot
      _ = (D.card : ℂ) := by simp
  have hre := congrArg Complex.re hceq
  simpa using hre

private lemma singleN2s_jensen_rpow {s : ℝ} (hs : 1 ≤ s) (D : Finset ℤ) (hDpos : 1 ≤ D.card) :
    (D.card : ℝ) ^ s ≤ ∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 * s) := by
  let E (α : ℝ) : ℂ := Finset.sum D (fun k => e ((k : ℝ) * α))
  have hE_cont : Continuous E :=
    continuous_sum_finset _ _ fun k _ => continuous_e.comp (continuous_const.mul continuous_id)
  have hD_posR : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hDpos
  have hparseval : ∫ α in (0 : ℝ)..1, ‖E α‖ ^ 2 = (D.card : ℝ) := singleN2s_parseval D
  rcases eq_or_lt_of_le hs with rfl | hs1
  · simp only [Real.rpow_one, mul_one]
    have h2 : ∀ α : ℝ, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 : ℝ) = ‖E α‖ ^ 2 := fun α => Real.rpow_two ‖E α‖
    simp_rw [h2]; exact hparseval.ge
  · have hs_pos : 0 < s := by linarith
    have hw1 : 0 ≤ 1 / s := by positivity
    have hw2 : 0 ≤ 1 - 1 / s := by
      have : 1 / s ≤ 1 := (div_le_one hs_pos).mpr hs
      linarith
    have hwsum : 1 / s + (1 - 1 / s) = 1 := by ring
    have hpt : ∀ α : ℝ, ‖E α‖ ^ 2 * (D.card : ℝ) ^ (s - 1) ≤
        (1 / s) * ‖E α‖ ^ (2 * s) + (1 - 1 / s) * (D.card : ℝ) ^ s := by
      intro α
      have hy := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
        (Real.rpow_nonneg (norm_nonneg (E α)) (2 * s)) (Real.rpow_nonneg hD_posR.le s) hwsum
      have hL1 : (‖E α‖ ^ (2 * s)) ^ (1 / s) = ‖E α‖ ^ 2 := by
        rw [← Real.rpow_mul (norm_nonneg _), show 2 * s * (1 / s) = (2 : ℝ) by field_simp [hs_pos.ne'], Real.rpow_two]
      have hL2 : ((D.card : ℝ) ^ s) ^ (1 - 1 / s) = (D.card : ℝ) ^ (s - 1) := by
        rw [← Real.rpow_mul hD_posR.le]; congr 1; field_simp [hs_pos.ne']
      rwa [hL1, hL2] at hy
    have hint1 : IntervalIntegrable (fun α : ℝ => ‖E α‖ ^ 2 * (D.card : ℝ) ^ (s - 1)) volume 0 1 :=
      ((hE_cont.norm.pow 2).mul continuous_const).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun α : ℝ => ‖E α‖ ^ (2 * s)) volume 0 1 :=
      (hE_cont.norm.rpow_const (fun _ => Or.inr (by linarith))).intervalIntegrable 0 1
    have hm := intervalIntegral.integral_mono_on zero_le_one hint1
      ((hint2.const_mul (1 / s)).add intervalIntegrable_const) (fun α _ => hpt α)
    rw [intervalIntegral.integral_mul_const, hparseval,
      intervalIntegral.integral_add (hint2.const_mul (1 / s)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hm
    have hpow_add : (D.card : ℝ) * (D.card : ℝ) ^ (s - 1) = (D.card : ℝ) ^ s := by
      conv_lhs => arg 1; rw [← Real.rpow_one (D.card : ℝ)]
      rw [← Real.rpow_add hD_posR]; congr 1; ring
    rw [hpow_add] at hm
    have h1 : (1 / s) * (D.card : ℝ) ^ s ≤ (1 / s) * ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (2 * s) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hs_pos.le
    rw [← mul_assoc, ← mul_assoc, mul_one_div_cancel hs_pos.ne', one_mul, one_mul] at h2
    exact h2

private lemma singleN2s_holder_rpow {s : ℝ} (hs : 1 ≤ s) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (f g : ℝ → ℝ)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 1)))
    (hg_cont : Continuous g)
    (hf_nn : ∀ α, 0 ≤ f α) (hg_nn : ∀ α, 0 ≤ g α)
    (hf_bd : ∃ M : ℝ, ∀ α, f α ≤ M)
    (hI_f : ∫ α in (0 : ℝ)..1, (f α) ^ (2 * s / (2 * s - 1)) ≤ A)
    (hI_g : ∫ α in (0 : ℝ)..1, (g α) ^ (2 * s) ≤ B) :
    ∫ α in (0 : ℝ)..1, f α * g α ≤ A ^ ((2 * s - 1) / (2 * s)) * B ^ (1 / (2 * s)) := by
  set p : ℝ := 2 * s / (2 * s - 1)
  set q : ℝ := 2 * s
  have h2s_pos : 0 < 2 * s := by linarith
  have h2sm1_pos : 0 < 2 * s - 1 := by linarith
  have hp_pos : 0 < p := div_pos h2s_pos h2sm1_pos
  have hw1 : 0 ≤ 1 / p := by positivity
  have hw2 : 0 ≤ 1 / q := by positivity
  have hwsum : 1 / p + 1 / q = 1 := by dsimp only [p, q]; field_simp [h2s_pos.ne', h2sm1_pos.ne']; ring
  have hpt : ∀ α : ℝ, f α * g α / (A ^ (1 / p) * B ^ (1 / q)) ≤
      (1 / p) * ((f α) ^ p / A) + (1 / q) * ((g α) ^ q / B) := by
    intro α
    have hy := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (div_nonneg (Real.rpow_nonneg (hf_nn α) p) hA.le)
      (div_nonneg (Real.rpow_nonneg (hg_nn α) q) hB.le) hwsum
    have hL1 : ((f α) ^ p / A) ^ (1 / p) = f α / A ^ (1 / p) := by
      rw [Real.div_rpow (Real.rpow_nonneg (hf_nn α) p) hA.le,
        ← Real.rpow_mul (hf_nn α), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have hL2 : ((g α) ^ q / B) ^ (1 / q) = g α / B ^ (1 / q) := by
      rw [Real.div_rpow (Real.rpow_nonneg (hg_nn α) q) hB.le,
        ← Real.rpow_mul (hg_nn α), mul_one_div_cancel h2s_pos.ne', Real.rpow_one]
    rw [hL1, hL2, div_mul_div_comm] at hy
    exact hy
  obtain ⟨M, hM⟩ := hf_bd
  have hMnn : 0 ≤ M := (hf_nn 0).trans (hM 0)
  have hfg_int : IntervalIntegrable (fun α : ℝ => f α * g α) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hgb : ∃ Mg : ℝ, ∀ α ∈ Set.Icc (0 : ℝ) 1, g α ≤ Mg := by
      obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
      exact ⟨Mg, fun α hα => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMg α hα)⟩
    obtain ⟨Mg, hMg⟩ := hgb
    have hMgnn : 0 ≤ Mg := (hg_nn 0).trans (hMg 0 ⟨le_rfl, zero_le_one⟩)
    have hfin : volume (Set.Ioc (0 : ℝ) 1) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
    refine (integrable_const (M * Mg)).mono' (hf_meas.mul hg_cont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with α hα
    rw [Real.norm_of_nonneg (mul_nonneg (hf_nn α) (hg_nn α))]
    exact mul_le_mul (hM α) (hMg α ⟨hα.1.le, hα.2⟩) (hg_nn α) hMnn
  have hfp_int : IntervalIntegrable (fun α : ℝ => (f α) ^ p) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hfin : volume (Set.Ioc (0 : ℝ) 1) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    haveI : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simpa [Measure.restrict_apply_univ] using hfin⟩
    have hm_fp : AEStronglyMeasurable (fun α : ℝ => (f α) ^ p) (volume.restrict (Set.Ioc 0 1)) :=
      (Real.continuous_rpow_const hp_pos.le).comp_aestronglyMeasurable hf_meas
    refine (integrable_const (M ^ p)).mono' hm_fp (Filter.Eventually.of_forall fun α => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf_nn α) p)]
    exact Real.rpow_le_rpow (hf_nn α) (hM α) hp_pos.le
  have hgq_int : IntervalIntegrable (fun α : ℝ => (g α) ^ q) volume 0 1 :=
    (hg_cont.rpow_const (fun _ => Or.inr h2s_pos.le)).intervalIntegrable 0 1
  have hm := intervalIntegral.integral_mono_on zero_le_one
    (hfg_int.div_const _)
    (((hfp_int.div_const A).const_mul (1 / p)).add ((hgq_int.div_const B).const_mul (1 / q)))
    (fun α _ => hpt α)
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add ((hfp_int.div_const A).const_mul (1 / p)) ((hgq_int.div_const B).const_mul (1 / q)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div, intervalIntegral.integral_div] at hm
  have hRHS1 : (1 / p) * ((∫ α in (0 : ℝ)..1, (f α) ^ p) / A) + (1 / q) * ((∫ α in (0 : ℝ)..1, (g α) ^ q) / B) ≤ 1 := by
    have h1 : (∫ α in (0 : ℝ)..1, (f α) ^ p) / A ≤ 1 := (div_le_one hA).mpr hI_f
    have h2 : (∫ α in (0 : ℝ)..1, (g α) ^ q) / B ≤ 1 := (div_le_one hB).mpr hI_g
    have h3 : (1 / p) * ((∫ α in (0 : ℝ)..1, (f α) ^ p) / A) ≤ 1 / p := by
      have := mul_le_mul_of_nonneg_left h1 hw1; rwa [mul_one] at this
    have h4 : (1 / q) * ((∫ α in (0 : ℝ)..1, (g α) ^ q) / B) ≤ 1 / q := by
      have := mul_le_mul_of_nonneg_left h2 hw2; rwa [mul_one] at this
    linarith
  have hcomb := hm.trans hRHS1
  have hden_pos : 0 < A ^ (1 / p) * B ^ (1 / q) := mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hB _)
  have hres := (div_le_one hden_pos).mp hcomb
  have h1p : 1 / p = (2 * s - 1) / (2 * s) := by dsimp only [p]; field_simp [h2s_pos.ne', h2sm1_pos.ne']
  rwa [h1p] at hres

private lemma aestronglyMeasurable_Herr (X a q H Q : ℕ) (hH : 1 ≤ H) :
    AEStronglyMeasurable (fun α : ℝ => H_err X a q H Q α) (volume.restrict (Set.Ioc 0 1)) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hD_meas : Measurable (fun β : ℝ => G_M X a q Q β - G X a q β) := by
    have hGM : Measurable (G_M X a q Q) := by
      have hbase : Measurable (G_M_base X a q Q) := by
        unfold G_M_base
        have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
            Measurable (fun x : ℝ => (L.map fun t => (Set.Ico t.2.2.1 t.2.2.2).indicator
              (fun y => M_arc X a q t.1 t.2.1 (y - (t.1 : ℝ) / (t.2.1 : ℝ))) x).sum) := by
          intro L
          induction L with
          | nil => simp
          | cons t ts ih =>
            simp only [List.map_cons, List.sum_cons]
            exact (((continuous_M_arc X a q t.1 t.2.1).comp (continuous_id.sub continuous_const)).measurable.indicator measurableSet_Ico).add ih
        exact haux (fareyArcs Q)
      unfold G_M
      exact hbase.comp (measurable_id.sub
        ((measurable_from_top : Measurable (fun n : ℤ => (n : ℝ))).comp
          (Int.measurable_floor.comp (measurable_id.add measurable_const))))
    exact hGM.sub (continuous_G X a q).measurable
  have hlo_le_hi : (-1 / (2 * (H : ℝ))) ≤ (1 / (2 * (H : ℝ))) := by
    have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
    rw [neg_div]; linarith
  have hm2 : Measurable (Function.uncurry fun α η : ℝ =>
      ((phiHat H η : ℝ) : ℂ) * (G_M X a q Q (α - η) - G X a q (α - η))) :=
    ((Complex.continuous_ofReal.measurable.comp (phiHat_continuous H).measurable).comp measurable_snd).mul
      (hD_meas.comp (measurable_fst.sub measurable_snd))
  have hsm := hm2.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))))
  have heq : (fun α : ℝ => H_err X a q H Q α) =
      (fun α : ℝ => ∫ η in Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))),
        Function.uncurry (fun α η : ℝ => ((phiHat H η : ℝ) : ℂ) * (G_M X a q Q (α - η) - G X a q (α - η))) (α, η)) := by
    ext α; unfold H_err; dsimp only [Function.uncurry]; exact intervalIntegral.integral_of_le hlo_le_hi
  rw [heq]
  exact hsm.aestronglyMeasurable

private lemma singleN2s_large_H_bound {C_sup C_pp s : ℝ} (hCsup_pos : 0 < C_sup) (hCpp_pos : 0 < C_pp) (hs : 1 ≤ s)
    (hCsup : ∀ (X a q H : ℕ) (α : ℝ), 2000 ≤ X → 2 ≤ q → 400 ≤ H → 2000 * q * H ≤ X →
      let Q := ⌊Real.sqrt (H : ℝ) / 4⌋₊
      ‖H_err X a q H Q α‖ ≤ C_sup * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2)
    (hCpp : ∀ X : ℕ, ∑ n ∈ (Finset.Icc 1 X).filter (fun n => ¬ Nat.Prime n),
      ArithmeticFunction.vonMangoldt n ≤ C_pp * Real.sqrt (X : ℝ))
    {X a q H : ℕ} (hX0 : max 2000 (⌈(640000 * C_pp + 10) ^ 4⌉₊ + 100) ≤ X)
    (hXa : X ≤ 2 * a) (haX : a ≤ X) (ha_even : Even a)
    (hq2 : 2 ≤ q) (hq_even : Even q) (hH400 : 400 ≤ H) (h2000 : 2000 * q * H ≤ X)
    {D : Finset ℤ} (hD1 : 1 ≤ D.card)
    (hD_box : ∀ k ∈ D, -(H : ℤ) ≤ k ∧ k ≤ (H : ℤ))
    (hD_no : ∀ k ∈ D, ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ ((p₁ : ℤ) + (p₂ : ℤ) = (a : ℤ) + (q : ℤ) * k)) :
    (D.card : ℝ) ^ (2 * s) ≤
      ((240000 : ℝ) ^ (2 * s) * C_sup * (18 : ℝ) ^ (2 * s - 1)) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) *
        ∫ α in (0 : ℝ)..1, ‖Finset.sum D (fun k => e ((k : ℝ) * α))‖ ^ (2 * s) := by
  have hX2000 : 2000 ≤ X := (le_max_left _ _).trans hX0
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hq1 : 1 ≤ q := by omega
  have hH1 : 1 ≤ H := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 1 ≤ (X : ℝ) := by
      have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2000
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  let E (α : ℝ) : ℂ := Finset.sum D (fun k => e ((k : ℝ) * α))
  set I_E : ℝ := ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (2 * s)
  have hD_posR : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hD1
  have hJ : (D.card : ℝ) ^ s ≤ I_E := singleN2s_jensen_rpow hs D hD1
  have hI_E_pos : 0 < I_E := lt_of_lt_of_le (Real.rpow_pos_of_pos hD_posR s) hJ
  set Q : ℕ := ⌊Real.sqrt (H : ℝ) / 4⌋₊
  have hsqrtH_ge20 : 20 ≤ Real.sqrt (H : ℝ) := by
    have h1 : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH400
    have h2 : Real.sqrt (400 : ℝ) = 20 := by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2]; exact Real.sqrt_le_sqrt h1
  have hQ1 : 1 ≤ Q := (show 1 ≤ 5 by omega).trans (Nat.le_floor (by linarith))
  have hqQ_leX : q * Q ≤ X := by
    have hQ_le : (Q : ℝ) ≤ Real.sqrt (H : ℝ) / 4 := Nat.floor_le (by positivity)
    have h1 : (Q : ℝ) ≤ (H : ℝ) := by
      have : Real.sqrt (H : ℝ) ≤ (H : ℝ) := by
        have h1' : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
        have := Real.sqrt_le_sqrt (show (H : ℝ) ≤ (H : ℝ) ^ 2 by nlinarith)
        rwa [Real.sqrt_sq hHpos.le] at this
      linarith
    have hQ_leH : Q ≤ H := by exact_mod_cast h1
    have hqQH : q * Q ≤ q * H := Nat.mul_le_mul_left q hQ_leH
    nlinarith [h2000, hqQH]
  have hpp_small : 2 * C_pp * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤ (1 / 80000 : ℝ) * (X : ℝ) := by
    have hX_ge : (640000 * C_pp + 10) ^ 4 ≤ (X : ℝ) := by
      have h1 : ⌈(640000 * C_pp + 10) ^ 4⌉₊ ≤ X :=
        (by omega : ⌈(640000 * C_pp + 10) ^ 4⌉₊ ≤ max 2000 (⌈(640000 * C_pp + 10) ^ 4⌉₊ + 100)).trans hX0
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hrt2 : (640000 * C_pp + 10) ^ 2 ≤ Real.sqrt (X : ℝ) := by
      have h := Real.sqrt_le_sqrt hX_ge
      rwa [show (640000 * C_pp + 10) ^ 4 = ((640000 * C_pp + 10) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg _)] at h
    have hrt4 : 640000 * C_pp + 10 ≤ Real.sqrt (Real.sqrt (X : ℝ)) := by
      have h := Real.sqrt_le_sqrt hrt2
      rwa [Real.sqrt_sq (by positivity)] at h
    have hlog_rt4 : Real.log (X : ℝ) ≤ 4 * Real.sqrt (Real.sqrt (X : ℝ)) := by
      have h1 : Real.log (Real.sqrt (Real.sqrt (X : ℝ))) ≤ Real.sqrt (Real.sqrt (X : ℝ)) :=
        (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hXpos))).trans (by linarith)
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hXpos.le] at h1
      linarith
    have hsq4 : Real.sqrt (Real.sqrt (X : ℝ)) * Real.sqrt (Real.sqrt (X : ℝ)) = Real.sqrt (X : ℝ) :=
      Real.mul_self_sqrt (Real.sqrt_nonneg _)
    have hsq2 : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
    calc 2 * C_pp * Real.sqrt (X : ℝ) * Real.log (X : ℝ)
        ≤ 2 * C_pp * Real.sqrt (X : ℝ) * (4 * Real.sqrt (Real.sqrt (X : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_rt4 (by positivity)
      _ = (1 / 80000 : ℝ) * (640000 * C_pp) * Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt (X : ℝ)) := by ring
      _ ≤ (1 / 80000 : ℝ) * Real.sqrt (Real.sqrt (X : ℝ)) * Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt (X : ℝ)) := by
          have hnn : 0 ≤ (1 / 80000 : ℝ) * Real.sqrt (X : ℝ) * Real.sqrt (Real.sqrt (X : ℝ)) := by positivity
          nlinarith only [hrt4, hnn]
      _ = (1 / 80000 : ℝ) * (Real.sqrt (X : ℝ) * (Real.sqrt (Real.sqrt (X : ℝ)) * Real.sqrt (Real.sqrt (X : ℝ)))) := by ring
      _ = (1 / 80000 : ℝ) * (X : ℝ) := by rw [hsq4, hsq2]
  have hk_lower : ∀ k ∈ D,
      (1 / 240000 : ℝ) * (X : ℝ) ≤ (∫ α in (0 : ℝ)..1, H_err X a q H Q α * e (-((k : ℝ) * α))).re := by
    intro k hk
    have hbox := hD_box k hk
    have hpos_n : (0 : ℤ) ≤ (a : ℤ) + (q : ℤ) * k := by
      have h1 : (q : ℤ) * (-(H : ℤ)) ≤ (q : ℤ) * k := mul_le_mul_of_nonneg_left hbox.1 (by omega)
      have h2 : (2000 : ℤ) * (q : ℤ) * (H : ℤ) ≤ (X : ℤ) := by exact_mod_cast h2000
      have h3 : (X : ℤ) ≤ 2 * (a : ℤ) := by exact_mod_cast hXa
      nlinarith only [h1, h2, h3, show (0 : ℤ) ≤ (q : ℤ) * (H : ℤ) by positivity]
    set n : ℕ := ((a : ℤ) + (q : ℤ) * k).toNat
    have hn_eq : (n : ℤ) = (a : ℤ) + (q : ℤ) * k := Int.toNat_of_nonneg hpos_n
    have hno_n : ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = n := by
      rintro ⟨p₁, p₂, hp₁, hp₂, hsum⟩
      exact hD_no k hk ⟨p₁, p₂, hp₁, hp₂, by omega⟩
    have hfour := integral_Herr_mul_e (X := X) (Q := Q) hq1 hH1 hn_eq
    rw [hfour, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.sub_re, Complex.ofReal_re]
    have hM := farey_main_term_lower hX2000 hXa haX ha_even hq2 hq_even hH400 h2000 hbox.1 hbox.2
    have hR := goldbachR_le_prime_power hCpp (by omega : 2 ≤ X) hno_n
    have hphi := phiPhys_ge_on_H hH1 hbox.1 hbox.2
    have hdiff : (1 / 80000 : ℝ) * (X : ℝ) ≤
        (∫ β in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), G_M X a q Q β * e (-((k : ℝ) * β))).re -
          goldbachR X n := by linarith only [hM, hR, hpp_small]
    nlinarith only [hphi, hdiff, hXpos]
  have hH_meas : AEStronglyMeasurable (fun α : ℝ => H_err X a q H Q α) (volume.restrict (Set.Ioc 0 1)) :=
    aestronglyMeasurable_Herr X a q H Q hH1
  set M_inf : ℝ := C_sup * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2
  set M_1 : ℝ := 18 * (X : ℝ) * Real.log (X : ℝ)
  have hMinf_pos : 0 < M_inf := by positivity
  have hM1_pos : 0 < M_1 := by positivity
  have hH_sup : ∀ α : ℝ, ‖H_err X a q H Q α‖ ≤ M_inf := fun α =>
    hCsup X a q H α hX2000 hq2 hH400 h2000
  have hH_L1 : ∫ α in (0 : ℝ)..1, ‖H_err X a q H Q α‖ ≤ M_1 :=
    integral_Herr_L1_le (by omega) hq1 hH1 hQ1 hqQ_leX
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hH_int_e : ∀ k ∈ D, IntervalIntegrable (fun α : ℝ => H_err X a q H Q α * e (-((k : ℝ) * α))) volume 0 1 := by
    intro k _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (integrable_const M_inf).mono'
      (hH_meas.mul (continuous_e.comp (continuous_const.mul continuous_id).neg).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun α => by rw [norm_mul, norm_e, mul_one]; exact hH_sup α)
  have hE_cont : Continuous E :=
    continuous_sum_finset _ _ fun k _ => continuous_e.comp (continuous_const.mul continuous_id)
  have hsum_lower : (D.card : ℝ) * ((1 / 240000 : ℝ) * (X : ℝ)) ≤ ∫ α in (0 : ℝ)..1, ‖H_err X a q H Q α‖ * ‖E α‖ := by
    have h1 : (D.card : ℝ) * ((1 / 240000 : ℝ) * (X : ℝ)) ≤
        (∑ k ∈ D, ∫ α in (0 : ℝ)..1, H_err X a q H Q α * e (-((k : ℝ) * α))).re := by
      rw [Complex.re_sum]
      calc (D.card : ℝ) * ((1 / 240000 : ℝ) * (X : ℝ))
          = ∑ _k ∈ D, (1 / 240000 : ℝ) * (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ D, (∫ α in (0 : ℝ)..1, H_err X a q H Q α * e (-((k : ℝ) * α))).re := Finset.sum_le_sum hk_lower
    have hsum_eq : ∑ k ∈ D, ∫ α in (0 : ℝ)..1, H_err X a q H Q α * e (-((k : ℝ) * α)) =
        ∫ α in (0 : ℝ)..1, H_err X a q H Q α * starRingEnd ℂ (E α) := by
      rw [← intervalIntegral_sum_finset _ _ 0 1 hH_int_e]
      refine intervalIntegral.integral_congr fun α _ => ?_
      dsimp only [E]; rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [← e_neg]
    rw [hsum_eq] at h1
    have h2 := h1.trans (Complex.re_le_norm _)
    have h3 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun α => H_err X a q H Q α * starRingEnd ℂ (E α)) zero_le_one
    have h4 : (∫ α in (0 : ℝ)..1, ‖H_err X a q H Q α * starRingEnd ℂ (E α)‖) =
        ∫ α in (0 : ℝ)..1, ‖H_err X a q H Q α‖ * ‖E α‖ :=
      intervalIntegral.integral_congr fun α _ => by rw [norm_mul, Complex.norm_conj]
    exact h2.trans (h3.trans_eq h4)
  set p' : ℝ := 2 * s / (2 * s - 1)
  have h2s_pos : 0 < 2 * s := by linarith
  have h2sm1_pos : 0 < 2 * s - 1 := by linarith
  have hp'_sub1 : p' - 1 = 1 / (2 * s - 1) := by dsimp only [p']; field_simp [h2sm1_pos.ne']; ring
  have hp'_pos : 0 < p' := div_pos h2s_pos h2sm1_pos
  set A_p : ℝ := M_inf ^ (p' - 1) * M_1
  have hAp_pos : 0 < A_p := mul_pos (Real.rpow_pos_of_pos hMinf_pos _) hM1_pos
  have hH_Lp : ∫ α in (0 : ℝ)..1, ‖H_err X a q H Q α‖ ^ p' ≤ A_p := by
    have hpt : ∀ α : ℝ, ‖H_err X a q H Q α‖ ^ p' ≤ M_inf ^ (p' - 1) * ‖H_err X a q H Q α‖ := fun α => by
      by_cases h0 : ‖H_err X a q H Q α‖ = 0
      · rw [h0, Real.zero_rpow hp'_pos.ne', mul_zero]
      · have hpos : 0 < ‖H_err X a q H Q α‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hsp : ‖H_err X a q H Q α‖ ^ p' = ‖H_err X a q H Q α‖ ^ (p' - 1) * ‖H_err X a q H Q α‖ := by
          conv_rhs => arg 2; rw [← Real.rpow_one ‖H_err X a q H Q α‖]
          rw [← Real.rpow_add hpos]; congr 1; ring
        rw [hsp]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hH_sup α) (by rw [hp'_sub1]; positivity)) (norm_nonneg _)
    have hLp_int : IntervalIntegrable (fun α : ℝ => ‖H_err X a q H Q α‖ ^ p') volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine (integrable_const (M_inf ^ p')).mono'
        ((Real.continuous_rpow_const hp'_pos.le).comp_aestronglyMeasurable hH_meas.norm)
        (Filter.Eventually.of_forall fun α => by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p')]
          exact Real.rpow_le_rpow (norm_nonneg _) (hH_sup α) hp'_pos.le)
    have hL1_int : IntervalIntegrable (fun α : ℝ => ‖H_err X a q H Q α‖) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      refine (integrable_const M_inf).mono' hH_meas.norm
        (Filter.Eventually.of_forall fun α => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hH_sup α)
    have hm := intervalIntegral.integral_mono_on zero_le_one hLp_int (hL1_int.const_mul _) (fun α _ => hpt α)
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hH_L1 (Real.rpow_nonneg hMinf_pos.le _))
  have hhold := singleN2s_holder_rpow hs hAp_pos hI_E_pos
    (fun α => ‖H_err X a q H Q α‖) (fun α => ‖E α‖) hH_meas.norm hE_cont.norm
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) ⟨M_inf, hH_sup⟩ hH_Lp le_rfl
  have hmain := hsum_lower.trans hhold
  have hpow := Real.rpow_le_rpow (by positivity) hmain h2s_pos.le
  rw [Real.mul_rpow (Nat.cast_nonneg D.card) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hAp_pos.le _) (Real.rpow_nonneg hI_E_pos.le _),
    ← Real.rpow_mul hAp_pos.le, ← Real.rpow_mul hI_E_pos.le,
    div_mul_cancel₀ _ h2s_pos.ne', one_div_mul_cancel h2s_pos.ne', Real.rpow_one] at hpow
  have hAp_pow : A_p ^ (2 * s - 1) =
      C_sup * (18 : ℝ) ^ (2 * s - 1) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) * (X : ℝ) ^ (2 * s) := by
    dsimp only [A_p]
    rw [Real.mul_rpow (Real.rpow_nonneg hMinf_pos.le _) hM1_pos.le,
      ← Real.rpow_mul hMinf_pos.le, hp'_sub1, one_div_mul_cancel h2sm1_pos.ne', Real.rpow_one]
    dsimp only [M_inf, M_1]
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 18 * (X : ℝ)) (by linarith),
      Real.mul_rpow (by norm_num) hXpos.le]
    have hX_comb : (X : ℝ) * (X : ℝ) ^ (2 * s - 1) = (X : ℝ) ^ (2 * s) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_add hXpos]; congr 1; ring
    have hL_comb : (Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (2 * s - 1) = (Real.log (X : ℝ)) ^ (2 * s + 1) := by
      rw [← Real.rpow_two (Real.log (X : ℝ)), ← Real.rpow_add (by linarith)]; congr 1; ring
    calc C_sup * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 *
          ((18 : ℝ) ^ (2 * s - 1) * (X : ℝ) ^ (2 * s - 1) * (Real.log (X : ℝ)) ^ (2 * s - 1))
        = C_sup * (18 : ℝ) ^ (2 * s - 1) * ((Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ)) ^ (2 * s - 1)) *
            Real.sqrt (H : ℝ) * ((X : ℝ) * (X : ℝ) ^ (2 * s - 1)) := by ring
      _ = C_sup * (18 : ℝ) ^ (2 * s - 1) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) * (X : ℝ) ^ (2 * s) := by
          rw [hL_comb, hX_comb]
  rw [hAp_pow] at hpow
  have hX2s_pos : 0 < (X : ℝ) ^ (2 * s) := Real.rpow_pos_of_pos hXpos (2 * s)
  have hscale_L : ((1 / 240000 : ℝ) * (X : ℝ)) ^ (2 * s) = ((240000 : ℝ) ^ (2 * s))⁻¹ * (X : ℝ) ^ (2 * s) := by
    rw [Real.mul_rpow (by norm_num) hXpos.le, one_div, Real.inv_rpow (by norm_num)]
  rw [hscale_L] at hpow
  have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 240000) (2 * s))
  have h240_ne : (240000 : ℝ) ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) (2 * s)).ne'
  have hcancel_L : (D.card : ℝ) ^ (2 * s) * (((240000 : ℝ) ^ (2 * s))⁻¹ * (X : ℝ) ^ (2 * s)) * (240000 : ℝ) ^ (2 * s) =
      (D.card : ℝ) ^ (2 * s) * (X : ℝ) ^ (2 * s) := by
    calc _ = (D.card : ℝ) ^ (2 * s) * (X : ℝ) ^ (2 * s) * (((240000 : ℝ) ^ (2 * s))⁻¹ * (240000 : ℝ) ^ (2 * s)) := by ring
      _ = (D.card : ℝ) ^ (2 * s) * (X : ℝ) ^ (2 * s) := by rw [inv_mul_cancel₀ h240_ne, mul_one]
  have hcancel_R : C_sup * (18 : ℝ) ^ (2 * s - 1) * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) * (X : ℝ) ^ (2 * s) *
        I_E * (240000 : ℝ) ^ (2 * s) =
      ((240000 : ℝ) ^ (2 * s) * C_sup * (18 : ℝ) ^ (2 * s - 1)) * (Real.log (X : ℝ)) ^ (2 * s + 1) *
        Real.sqrt (H : ℝ) * I_E * (X : ℝ) ^ (2 * s) := by ring
  rw [hcancel_L, hcancel_R] at hmul
  exact le_of_mul_le_mul_right hmul hX2s_pos

theorem Conjectures.Goldbach.SingleNGeneral2sEnergyGrh : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ s : ℝ, 1 ≤ s → ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X a q H : ℕ, X₀ ≤ X → X ≤ 2 * a → a ≤ X → Even a → 2 ≤ q → Even q → 1 ≤ H → 2000 * q * H ≤ X → (q : ℝ) * Real.sqrt (H : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 4 → ∀ D : Finset ℤ, (∀ k ∈ D, -(H : ℤ) ≤ k ∧ k ≤ (H : ℤ)) → (∀ k ∈ D, ¬∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ ((p₁ : ℤ) + (p₂ : ℤ) = (a : ℤ) + (q : ℤ) * k)) → ((D.card : ℝ) ^ (2 * s)) ≤ C * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) * intervalIntegral (fun α : ℝ => ‖Finset.sum D (fun k => Complex.exp (((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ) * Complex.I))‖ ^ (2 * s)) (0 : ℝ) 1 MeasureTheory.volume) := by
  classical
  intro hGRH s hs
  obtain ⟨C_sup, hCsup_pos, hCsup⟩ := norm_Herr_sup_le hGRH
  obtain ⟨C_pp, hCpp_pos, hCpp⟩ := exists_prime_power_sum_le
  set C : ℝ := max ((801 : ℝ) ^ (2 * s)) ((240000 : ℝ) ^ (2 * s) * C_sup * (18 : ℝ) ^ (2 * s - 1))
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (le_max_left _ _)
  set X₀ : ℕ := max 2000 (⌈(640000 * C_pp + 10) ^ 4⌉₊ + 100)
  refine ⟨C, hC_pos, X₀, ?_⟩
  intro X a q H hX0 hXa haX ha_even hq2 hq_even hH1 h2000 _ D hD_box hD_no
  have hX2000 : 2000 ≤ X := (le_max_left _ _).trans hX0
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hq1 : 1 ≤ q := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hsqrtH_ge1 : 1 ≤ Real.sqrt (H : ℝ) := by
    have : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH1
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt this
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 1 ≤ (X : ℝ) := by
      have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX2000
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  let E (α : ℝ) : ℂ := Finset.sum D (fun k => e ((k : ℝ) * α))
  have hE_eq : (fun α : ℝ => ‖Finset.sum D (fun k => Complex.exp (((2 * Real.pi * (k : ℝ) * α : ℝ) : ℂ) * Complex.I))‖ ^ (2 * s)) =
      (fun α : ℝ => ‖E α‖ ^ (2 * s)) := by
    ext α; dsimp only [E, e]
    congr 2; refine Finset.sum_congr rfl fun k _ => by congr 1; push_cast; ring
  rw [hE_eq]
  set I_E : ℝ := ∫ α in (0 : ℝ)..1, ‖E α‖ ^ (2 * s)
  have hI_E_nn : 0 ≤ I_E := intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
  by_cases hD0 : D.card = 0
  · rw [hD0, Nat.cast_zero, Real.zero_rpow (by linarith : 2 * s ≠ 0)]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg (by linarith) _)) (Real.sqrt_nonneg _)) hI_E_nn
  · have hD1 : 1 ≤ D.card := Nat.pos_of_ne_zero hD0
    have hD_posR : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hD1
    have hJ : (D.card : ℝ) ^ s ≤ I_E := singleN2s_jensen_rpow hs D hD1
    have hI_E_pos : 0 < I_E := lt_of_lt_of_le (Real.rpow_pos_of_pos hD_posR s) hJ
    by_cases hH400 : H < 400
    · -- Small H < 400: trivial via Parseval + Jensen since D.card ≤ 2 * H + 1 ≤ 801!
      have hD_le801 : D.card ≤ 801 := by
        have hsub : D ⊆ Finset.Icc (-(H : ℤ)) (H : ℤ) := fun k hk => Finset.mem_Icc.mpr (hD_box k hk)
        have hcard : (Finset.Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
          rw [Int.card_Icc]; omega
        exact (Finset.card_le_card hsub).trans (by omega)
      have hD_le801R : (D.card : ℝ) ≤ 801 := by exact_mod_cast hD_le801
      have h801_leC : (801 : ℝ) ^ (2 * s) ≤ C := le_max_left _ _
      have hlog_ge1 : 1 ≤ (Real.log (X : ℝ)) ^ (2 * s + 1) := Real.one_le_rpow hlogX_ge1 (by linarith)
      have hsplit_pow : (D.card : ℝ) ^ (2 * s) = (D.card : ℝ) ^ s * (D.card : ℝ) ^ s := by
        rw [← Real.rpow_add hD_posR]; congr 1; ring
      have h801_s : (D.card : ℝ) ^ s ≤ (801 : ℝ) ^ (2 * s) := by
        calc (D.card : ℝ) ^ s ≤ (801 : ℝ) ^ s := Real.rpow_le_rpow hD_posR.le hD_le801R (by linarith)
          _ ≤ (801 : ℝ) ^ (2 * s) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc (D.card : ℝ) ^ (2 * s)
          = (D.card : ℝ) ^ s * (D.card : ℝ) ^ s := hsplit_pow
        _ ≤ (801 : ℝ) ^ (2 * s) * I_E := mul_le_mul h801_s hJ (Real.rpow_nonneg hD_posR.le s) (Real.rpow_nonneg (by norm_num) _)
        _ ≤ C * I_E := mul_le_mul_of_nonneg_right h801_leC hI_E_nn
        _ = C * 1 * 1 * I_E := by ring
        _ ≤ C * (Real.log (X : ℝ)) ^ (2 * s + 1) * Real.sqrt (H : ℝ) * I_E := by
            refine mul_le_mul_of_nonneg_right ?_ hI_E_nn
            exact mul_le_mul (mul_le_mul_of_nonneg_left hlog_ge1 hC_pos.le) hsqrtH_ge1 zero_le_one
              (mul_nonneg hC_pos.le (Real.rpow_nonneg (by linarith) _))
    · -- Large H ≥ 400: full circle-method + L^1-L^∞ Holder interpolation!
      push Not at hH400
      have hfin := singleN2s_large_H_bound hCsup_pos hCpp_pos hs hCsup hCpp hX0 hXa haX ha_even hq2 hq_even hH400 h2000 hD1 hD_box hD_no
      have hC_ge : (240000 : ℝ) ^ (2 * s) * C_sup * (18 : ℝ) ^ (2 * s - 1) ≤ C := le_max_right _ _
      exact hfin.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg (by linarith) _)) (Real.sqrt_nonneg _)) hI_E_nn)
