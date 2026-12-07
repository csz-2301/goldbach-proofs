import Mathlib
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.FareyMainTerm
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.CombL2

/-!
Smoothed circle-method error `H_err`, its Fourier coefficients, its `L^1` bound (`≤ 18 X log X`),
and its GRH-conditional `L^∞` bound (`≤ C_sup * √H * X * (log X)^2`).
-/

open Complex Real MeasureTheory Set Filter Finset
open SingleN2sSelberg
open scoped BigOperators

noncomputable section

namespace SingleN2sMain

/-- Smoothed error function `H_err` obtained by convolving `G_M - G` with the Fejer kernel `phiHat H`. -/
def H_err (X a q H Q : ℕ) (α : ℝ) : ℂ :=
  ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
    ((phiHat H η : ℝ) : ℂ) * (G_M X a q Q (α - η) - G X a q (α - η))

private lemma measurable_G_M (X a q Q : ℕ) : Measurable (G_M X a q Q) := by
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
        have h1 : Measurable (fun x : ℝ => (Set.Ico t.2.2.1 t.2.2.2).indicator
            (fun y => M_arc X a q t.1 t.2.1 (y - (t.1 : ℝ) / (t.2.1 : ℝ))) x) :=
          ((continuous_M_arc X a q t.1 t.2.1).comp (continuous_id.sub continuous_const)).measurable.indicator measurableSet_Ico
        exact h1.add ih
    exact haux (fareyArcs Q)
  unfold G_M
  have hshift : Measurable (fun α : ℝ => α - (⌊α + 1 / ((Q : ℝ) + 1)⌋ : ℝ)) :=
    measurable_id.sub ((measurable_from_top : Measurable (fun n : ℤ => (n : ℝ))).comp
      (Int.measurable_floor.comp (measurable_id.add measurable_const)))
  exact hbase.comp hshift

private lemma norm_G_M_le_const (X a q Q : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α : ℝ, ‖G_M X a q Q α‖ ≤ B := by
  let B_arc (t : ℕ × ℕ × ℝ × ℝ) : ℝ :=
    (1 / (q : ℝ)) * ∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2 * (X : ℝ) ^ 2
  refine ⟨((fareyArcs Q).map B_arc).sum, List.sum_nonneg fun x hx => ?_, fun α => ?_⟩
  · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    dsimp only [B_arc]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  · unfold G_M G_M_base
    set β : ℝ := α - (⌊α + 1 / ((Q : ℝ) + 1)⌋ : ℝ)
    have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
        ‖(L.map fun t => (Set.Ico t.2.2.1 t.2.2.2).indicator
          (fun y => M_arc X a q t.1 t.2.1 (y - (t.1 : ℝ) / (t.2.1 : ℝ))) β).sum‖ ≤ (L.map B_arc).sum := by
      intro L
      induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons]
        refine (norm_add_le _ _).trans (add_le_add ?_ ih)
        by_cases hmem : β ∈ Set.Ico t.2.2.1 t.2.2.2
        · rw [Set.indicator_of_mem hmem]
          unfold M_arc; dsimp only [B_arc]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (by positivity)
          rw [norm_mul, norm_mul, norm_pow, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_vSum_le_X X _) 2) (sq_nonneg _)
        · rw [Set.indicator_of_notMem hmem, norm_zero]
          dsimp only [B_arc]
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    exact haux (fareyArcs Q)

private lemma norm_G_le_const (X a q : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α : ℝ, ‖G X a q α‖ ≤ B := by
  let S : ℝ := ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n
  refine ⟨S ^ 2, sq_nonneg S, fun α => ?_⟩
  unfold G
  by_cases hq0 : q = 0
  · subst hq0; simp; exact sq_nonneg S
  · have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hq0)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hP : ∀ θ : ℝ, ‖P X θ‖ ≤ S := fun θ => by
      unfold P
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul, norm_e, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (tentW_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)]
      have h1 := tentW_le_one ((n : ℝ) / (X : ℝ))
      have h2 : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
      nlinarith
    calc (1 / (q : ℝ)) * ‖∑ j ∈ Finset.range q, P X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 *
          e (-((a : ℝ) * ((α + (j : ℝ)) / (q : ℝ))))‖
        ≤ (1 / (q : ℝ)) * ∑ _j ∈ Finset.range q, S ^ 2 := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (by positivity)
          rw [norm_mul, norm_pow, norm_e, mul_one]
          exact pow_le_pow_left₀ (norm_nonneg _) (hP _) 2
      _ = S ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hqpos.ne']

/-- Fourier coefficient identity for `H_err`:
`∫_0^1 H_err(α) e(-k α) dα = phiPhys(H, k) * (∫_{-1/(Q+1)}^{1-1/(Q+1)} G_M(β) e(-k β) dβ - goldbachR(X, n))`. -/
lemma integral_Herr_mul_e {X a q H Q : ℕ} (hq : 1 ≤ q) (hH : 1 ≤ H)
    {k : ℤ} {n : ℕ} (hn : (n : ℤ) = (a : ℤ) + (q : ℤ) * k) :
    ∫ α in (0 : ℝ)..1, H_err X a q H Q α * e (-((k : ℝ) * α)) =
      ((phiPhys H k : ℝ) : ℂ) *
        ((∫ β in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), G_M X a q Q β * e (-((k : ℝ) * β))) -
          ((goldbachR X n : ℝ) : ℂ)) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hlo_le_hi : (-1 / (2 * (H : ℝ))) ≤ (1 / (2 * (H : ℝ))) := by
    have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
    rw [neg_div]; linarith
  let D (β : ℝ) : ℂ := G_M X a q Q β - G X a q β
  have hD_per : Function.Periodic D 1 := fun β => by
    dsimp only [D]; rw [G_M_periodic, G_periodic X a q hq]
  have hD_meas : Measurable D := (measurable_G_M X a q Q).sub (continuous_G X a q).measurable
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := norm_G_M_le_const X a q Q
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := norm_G_le_const X a q
  have hD_bd : ∀ β : ℝ, ‖D β‖ ≤ B₁ + B₂ := fun β =>
    (norm_sub_le _ _).trans (add_le_add (hB₁ β) (hB₂ β))
  have hjoint : Integrable (Function.uncurry fun α η : ℝ =>
        ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α)))
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))))) := by
    rw [Measure.prod_restrict]
    have hm : Measurable (Function.uncurry fun α η : ℝ =>
        ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α))) :=
      (((Complex.continuous_ofReal.measurable.comp (phiHat_continuous H).measurable).comp measurable_snd).mul
        (hD_meas.comp (measurable_fst.sub measurable_snd))).mul
        (continuous_e.measurable.comp (measurable_const.mul measurable_fst).neg)
    have hfin : (volume.prod volume) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))) < ⊤ := by
      rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have : IsFiniteMeasure ((volume.prod volume).restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))))) :=
      ⟨by simp [Measure.restrict_apply_univ]⟩
    refine (integrable_const (2 * (H : ℝ) * (B₁ + B₂))).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (phiHat_nonneg H _)]
    exact mul_le_mul (phiHat_le H _) (hD_bd _) (norm_nonneg _) (by positivity)
  have hFub :
      ∫ α in (0 : ℝ)..1, (∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
        ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α))) =
      ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), (∫ α in (0 : ℝ)..1,
        ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α))) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hlo_le_hi]
    exact MeasureTheory.integral_integral_swap hjoint
  have hL : ∫ α in (0 : ℝ)..1, H_err X a q H Q α * e (-((k : ℝ) * α)) =
      ∫ α in (0 : ℝ)..1, ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))),
        ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α)) := by
    refine intervalIntegral.integral_congr fun α _ => ?_
    unfold H_err; rw [← intervalIntegral.integral_mul_const]
  rw [hL, hFub]
  have hinner : ∀ η : ℝ,
      (∫ α in (0 : ℝ)..1, ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α))) =
      (((phiHat H η : ℝ) : ℂ) * e (-((k : ℝ) * η))) * (∫ β in (0 : ℝ)..1, D β * e (-((k : ℝ) * β))) := by
    intro η
    have hfac : ∀ α : ℝ, ((phiHat H η : ℝ) : ℂ) * D (α - η) * e (-((k : ℝ) * α)) =
        (((phiHat H η : ℝ) : ℂ) * e (-((k : ℝ) * η))) * (D (α - η) * e (-((k : ℝ) * (α - η)))) := fun α => by
      have he : e (-((k : ℝ) * α)) = e (-((k : ℝ) * η)) * e (-((k : ℝ) * (α - η))) := by
        rw [← e_add]; congr 1; ring
      rw [he]; ring
    simp_rw [hfac, intervalIntegral.integral_const_mul]
    apply congrArg ((((phiHat H η : ℝ) : ℂ) * e (-((k : ℝ) * η))) * ·)
    have hcomp := intervalIntegral.integral_comp_sub_right (f := fun β => D β * e (-((k : ℝ) * β))) (d := η) (a := (0 : ℝ)) (b := 1)
    rw [hcomp]
    have hper : Function.Periodic (fun β : ℝ => D β * e (-((k : ℝ) * β))) 1 := fun β => by
      dsimp only
      rw [hD_per β, mul_add, mul_one, neg_add, e_add,
        show e (-((k : ℝ))) = e (((-k : ℤ) : ℝ)) by push_cast; rfl, e_int, mul_one]
    have hshift := hper.intervalIntegral_add_eq (0 - η) 0
    have htop : (0 - η) + 1 = 1 - η := by ring
    rw [htop, zero_add] at hshift
    exact hshift
  simp_rw [hinner, intervalIntegral.integral_mul_const]
  have hphi_neg : ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), ((phiHat H η : ℝ) : ℂ) * e (-((k : ℝ) * η)) =
      ((phiPhys H k : ℝ) : ℂ) := by
    rw [phiPhys_eq_complex hH k]
    have hneg_eq : (-1 : ℝ) / (2 * (H : ℝ)) = -(1 / (2 * (H : ℝ))) := neg_div _ _
    rw [hneg_eq]
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun η : ℝ => ((phiHat H η : ℝ) : ℂ) * e (-((k : ℝ) * η)))
      (a := -(1 / (2 * (H : ℝ)))) (b := 1 / (2 * (H : ℝ)))
    have hfn : ∀ η : ℝ, ((phiHat H (-η) : ℝ) : ℂ) * e (-((k : ℝ) * -η)) =
        ((phiHat H η : ℝ) : ℂ) * e ((k : ℝ) * η) := fun η => by
      unfold phiHat; rw [abs_neg, mul_neg, neg_neg]
    simp_rw [hfn, neg_neg] at hcomp
    exact hcomp.symm
  rw [hphi_neg]
  apply congrArg (((phiPhys H k : ℝ) : ℂ) * ·)
  have hGM_int : IntervalIntegrable (fun β : ℝ => G_M X a q Q β * e (-((k : ℝ) * β))) volume 0 1 := by
    refine (intervalIntegrable_const (c := B₁)).mono_fun'
      ((measurable_G_M X a q Q).mul (continuous_e.measurable.comp (measurable_const.mul measurable_id).neg)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun β => by dsimp only; rw [norm_mul, norm_e, mul_one]; exact hB₁ β)
  have hG_int : IntervalIntegrable (fun β : ℝ => G X a q β * e (-((k : ℝ) * β))) volume 0 1 :=
    ((continuous_G X a q).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)).intervalIntegrable 0 1
  have hsplit : ∀ β : ℝ, D β * e (-((k : ℝ) * β)) =
      G_M X a q Q β * e (-((k : ℝ) * β)) - G X a q β * e (-((k : ℝ) * β)) := fun β => by
    dsimp only [D]; ring
  simp_rw [hsplit]
  rw [intervalIntegral.integral_sub hGM_int hG_int, integral_G_mul_e_eq_R hq hn]
  apply congrArg (· - ((goldbachR X n : ℝ) : ℂ))
  have hperGM : Function.Periodic (fun β : ℝ => G_M X a q Q β * e (-((k : ℝ) * β))) 1 := fun β => by
    dsimp only
    rw [G_M_periodic, mul_add, mul_one, neg_add, e_add,
      show e (-((k : ℝ))) = e (((-k : ℤ) : ℝ)) by push_cast; rfl, e_int, mul_one]
  have hsh := hperGM.intervalIntegral_add_eq 0 (-(1 / ((Q : ℝ) + 1)))
  have htop : -(1 / ((Q : ℝ) + 1)) + 1 = 1 - 1 / ((Q : ℝ) + 1) := by ring
  rw [zero_add, htop] at hsh
  exact hsh

/-- `L^1` upper bound on `H_err`: `∫_0^1 ‖H_err(α)‖ dα ≤ 18 X log X`. -/
lemma integral_Herr_L1_le {X a q H Q : ℕ} (hX : 2 ≤ X) (hq : 1 ≤ q) (hH : 1 ≤ H)
    (hQ : 1 ≤ Q) (hqQX : q * Q ≤ X) :
    ∫ α in (0 : ℝ)..1, ‖H_err X a q H Q α‖ ≤ 18 * (X : ℝ) * Real.log (X : ℝ) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hlo_le_hi : (-1 / (2 * (H : ℝ))) ≤ (1 / (2 * (H : ℝ))) := by
    have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
    rw [neg_div]; linarith
  let D (β : ℝ) : ℂ := G_M X a q Q β - G X a q β
  have hD_per : Function.Periodic D 1 := fun β => by
    dsimp only [D]; rw [G_M_periodic, G_periodic X a q hq]
  have hD_meas : Measurable D := (measurable_G_M X a q Q).sub (continuous_G X a q).measurable
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := norm_G_M_le_const X a q Q
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := norm_G_le_const X a q
  have hD_bd : ∀ β : ℝ, ‖D β‖ ≤ B₁ + B₂ := fun β =>
    (norm_sub_le _ _).trans (add_le_add (hB₁ β) (hB₂ β))
  have hjoint_norm : Integrable (Function.uncurry fun α η : ℝ => phiHat H η * ‖D (α - η)‖)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
        (volume.restrict (Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))))) := by
    rw [Measure.prod_restrict]
    have hm : Measurable (Function.uncurry fun α η : ℝ => phiHat H η * ‖D (α - η)‖) :=
      ((phiHat_continuous H).measurable.comp measurable_snd).mul (hD_meas.norm.comp (measurable_fst.sub measurable_snd))
    have hfin : (volume.prod volume) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))) < ⊤ := by
      rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have : IsFiniteMeasure ((volume.prod volume).restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))))) :=
      ⟨by simp [Measure.restrict_apply_univ]⟩
    refine (integrable_const (2 * (H : ℝ) * (B₁ + B₂))).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (mul_nonneg (phiHat_nonneg H _) (norm_nonneg _))]
    exact mul_le_mul (phiHat_le H _) (hD_bd _) (norm_nonneg _) (by positivity)
  have hHerr_int : IntervalIntegrable (fun α : ℝ => ‖H_err X a q H Q α‖) volume 0 1 := by
    have hjoint_C : Integrable (Function.uncurry fun α η : ℝ => ((phiHat H η : ℝ) : ℂ) * D (α - η))
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod
          (volume.restrict (Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))))) := by
      rw [Measure.prod_restrict]
      have hm : Measurable (Function.uncurry fun α η : ℝ => ((phiHat H η : ℝ) : ℂ) * D (α - η)) :=
        ((Complex.continuous_ofReal.measurable.comp (phiHat_continuous H).measurable).comp measurable_snd).mul
          (hD_meas.comp (measurable_fst.sub measurable_snd))
      have hfin : (volume.prod volume) (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ)))) < ⊤ := by
        rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      have : IsFiniteMeasure ((volume.prod volume).restrict (Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))))) :=
        ⟨by simp [Measure.restrict_apply_univ]⟩
      refine (integrable_const (2 * (H : ℝ) * (B₁ + B₂))).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [Function.uncurry]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (phiHat_nonneg H _)]
      exact mul_le_mul (phiHat_le H _) (hD_bd _) (norm_nonneg _) (by positivity)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have h1 := hjoint_C.integral_prod_left.norm
    refine h1.congr (Filter.Eventually.of_forall fun α => ?_)
    dsimp only [Function.uncurry, H_err, D]
    rw [intervalIntegral.integral_of_le hlo_le_hi]
  have hpt : ∀ α : ℝ, ‖H_err X a q H Q α‖ ≤
      ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η * ‖D (α - η)‖ := by
    intro α
    unfold H_err
    have hni := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun η => ((phiHat H η : ℝ) : ℂ) * (G_M X a q Q (α - η) - G X a q (α - η))) hlo_le_hi
    refine hni.trans_eq (intervalIntegral.integral_congr fun η _ => ?_)
    dsimp only [D]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (phiHat_nonneg H η)]
  have hinner_int : IntervalIntegrable
      (fun α : ℝ => ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η * ‖D (α - η)‖) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le hlo_le_hi]
    exact hjoint_norm.integral_prod_left
  have hFub :
      ∫ α in (0 : ℝ)..1, (∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η * ‖D (α - η)‖) =
      ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), (∫ α in (0 : ℝ)..1, phiHat H η * ‖D (α - η)‖) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le hlo_le_hi]
    exact MeasureTheory.integral_integral_swap hjoint_norm
  have hD_L1 : ∫ β in (0 : ℝ)..1, ‖D β‖ ≤ 18 * (X : ℝ) * Real.log (X : ℝ) := by
    have hGM_int : IntervalIntegrable (fun β : ℝ => ‖G_M X a q Q β‖) volume 0 1 :=
      (intervalIntegrable_const (c := B₁)).mono_fun' (measurable_G_M X a q Q).norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun β => by dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hB₁ β)
    have hG_int : IntervalIntegrable (fun β : ℝ => ‖G X a q β‖) volume 0 1 :=
      (continuous_G X a q).norm.intervalIntegrable 0 1
    have hD_int : IntervalIntegrable (fun β : ℝ => ‖D β‖) volume 0 1 :=
      (intervalIntegrable_const (c := B₁ + B₂)).mono_fun' hD_meas.norm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun β => by dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hD_bd β)
    have hmono := intervalIntegral.integral_mono_on zero_le_one hD_int (hGM_int.add hG_int)
      (fun β _ => norm_sub_le _ _)
    rw [intervalIntegral.integral_add hGM_int hG_int] at hmono
    have hperGM : Function.Periodic (fun β : ℝ => ‖G_M X a q Q β‖) 1 := fun β => by
      dsimp only; rw [G_M_periodic]
    have hGM_shift : ∫ β in (0 : ℝ)..1, ‖G_M X a q Q β‖ =
        ∫ β in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), ‖G_M X a q Q β‖ := by
      have hsh := hperGM.intervalIntegral_add_eq 0 (-(1 / ((Q : ℝ) + 1)))
      have htop : -(1 / ((Q : ℝ) + 1)) + 1 = 1 - 1 / ((Q : ℝ) + 1) := by ring
      rw [zero_add, htop] at hsh
      exact hsh
    linarith [hmono, hGM_shift, integral_GM_norm_le (a := a) hX hq hQ hqQX, integral_G_norm_le (a := a) hX hq]
  have hinner_val : ∀ η : ℝ,
      (∫ α in (0 : ℝ)..1, phiHat H η * ‖D (α - η)‖) = phiHat H η * ∫ β in (0 : ℝ)..1, ‖D β‖ := by
    intro η
    rw [intervalIntegral.integral_const_mul]
    apply congrArg (phiHat H η * ·)
    rw [intervalIntegral.integral_comp_sub_right (f := fun β => ‖D β‖) (d := η)]
    have hper : Function.Periodic (fun β : ℝ => ‖D β‖) 1 := fun β => by dsimp only; rw [hD_per β]
    have hshift := hper.intervalIntegral_add_eq (0 - η) 0
    have htop : (0 - η) + 1 = 1 - η := by ring
    rw [htop, zero_add] at hshift
    exact hshift
  calc ∫ α in (0 : ℝ)..1, ‖H_err X a q H Q α‖
      ≤ ∫ α in (0 : ℝ)..1, ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η * ‖D (α - η)‖ :=
        intervalIntegral.integral_mono_on zero_le_one hHerr_int hinner_int fun α _ => hpt α
    _ = ∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η * ∫ β in (0 : ℝ)..1, ‖D β‖ := by
        rw [hFub]; exact intervalIntegral.integral_congr fun η _ => hinner_val η
    _ = (∫ η in (-1 / (2 * (H : ℝ)))..(1 / (2 * (H : ℝ))), phiHat H η) * ∫ β in (0 : ℝ)..1, ‖D β‖ :=
        intervalIntegral.integral_mul_const _ _
    _ = ∫ β in (0 : ℝ)..1, ‖D β‖ := by rw [integral_phiHat hH, one_mul]
    _ ≤ 18 * (X : ℝ) * Real.log (X : ℝ) := hD_L1

private lemma vSum_periodic (X : ℕ) (θ : ℝ) : vSum X (θ + 1) = vSum X θ := by
  unfold vSum
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_add, mul_one, show (n : ℝ) * θ + (n : ℝ) = (n : ℝ) * θ + ((n : ℤ) : ℝ) by push_cast; rfl, e_periodic]

private lemma integral_vSum_sq_subinterval {X : ℕ} {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    (ha : -(1 / 2 : ℝ) ≤ a₀) (hb : b₀ ≤ 1 / 2) :
    ∫ θ in a₀..b₀, ‖vSum X θ‖ ^ 2 ≤ (X : ℝ) := by
  have hcont : Continuous (fun θ : ℝ => ‖vSum X θ‖ ^ 2) := (continuous_vSum X).norm.pow 2
  have hmono := intervalIntegral.integral_mono_interval ha hab hb
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hcont.intervalIntegrable (μ := volume) (-(1 / 2)) (1 / 2))
  have hper : Function.Periodic (fun θ : ℝ => ‖vSum X θ‖ ^ 2) 1 := fun θ => by
    dsimp only; rw [vSum_periodic]
  have hsh : ∫ θ in (-(1 / 2 : ℝ))..(1 / 2), ‖vSum X θ‖ ^ 2 = ∫ θ in (0 : ℝ)..1, ‖vSum X θ‖ ^ 2 := by
    have h1 := hper.intervalIntegral_add_eq (-(1 / 2)) 0
    have h2 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
    rw [h2, zero_add] at h1
    exact h1
  exact (hmono.trans_eq hsh).trans (integral_vSum_sq_le X)

private lemma integral_vSum_sq_away_from_zero {X : ℕ} {a₀ b₀ m L : ℝ} (hX : 100 ≤ X)
    (hab : a₀ ≤ b₀) (hm_pos : 0 < m) (hlen : b₀ - a₀ ≤ L)
    (hlo : ∀ θ ∈ Set.Icc a₀ b₀, m / 2 ≤ |θ|) (hhi : ∀ θ ∈ Set.Icc a₀ b₀, |θ| ≤ 1 / 2) :
    ∫ θ in a₀..b₀, ‖vSum X θ‖ ^ 2 ≤ L * (100 / ((X : ℝ) ^ 2 * m ^ 4)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hv_pt : ∀ θ ∈ Set.Icc a₀ b₀, ‖vSum X θ‖ ^ 2 ≤ 100 / ((X : ℝ) ^ 2 * m ^ 4) := by
    intro θ hθ
    have hθ_lo := hlo θ hθ
    have hθ_half := hhi θ hθ
    have hθ_pos : 0 < |θ| := by linarith only [hm_pos, hθ_lo]
    have hsin_ge : 2 * |θ| ≤ |Real.sin (Real.pi * θ)| := by
      have harg_le : Real.pi * |θ| ≤ Real.pi / 2 := by nlinarith only [Real.pi_pos, hθ_half]
      have habs_sin : |Real.sin (Real.pi * θ)| = Real.sin (Real.pi * |θ|) := by
        rcases le_or_gt 0 θ with hge | hlt
        · rw [abs_of_nonneg hge, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            (by linarith only [Real.pi_pos, abs_of_nonneg hge ▸ harg_le]))]
        · have hθneg : 0 < -θ := neg_pos.mpr hlt
          rw [abs_of_neg hlt, show Real.pi * θ = -(Real.pi * (-θ)) by ring, Real.sin_neg, abs_neg,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
              (by linarith only [Real.pi_pos, abs_of_neg hlt ▸ harg_le]))]
      rw [habs_sin]
      have hconc := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |θ|) harg_le
      have h2 : (2 / Real.pi) * (Real.pi * |θ|) = 2 * |θ| := by field_simp [Real.pi_ne_zero]
      rwa [h2] at hconc
    have hsin_ne : Real.sin (Real.pi * θ) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hsin_ge; linarith only [hθ_pos, hsin_ge]
    have hv1 := norm_vSum_le_inv_sin_sq hX hsin_ne
    have hsin_mid : m ≤ |Real.sin (Real.pi * θ)| := by linarith only [hθ_lo, hsin_ge]
    have hv2 : ‖vSum X θ‖ ≤ 10 / ((X : ℝ) * m ^ 2) :=
      hv1.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm_pos.le hsin_mid 2) hXpos.le))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hv2 2
    refine hsq.trans_eq ?_; ring
  calc ∫ θ in a₀..b₀, ‖vSum X θ‖ ^ 2
      ≤ ∫ _θ in a₀..b₀, (100 / ((X : ℝ) ^ 2 * m ^ 4)) :=
        intervalIntegral.integral_mono_on hab (((continuous_vSum X).norm.pow 2).intervalIntegrable (μ := volume) a₀ b₀)
          (intervalIntegrable_const (μ := volume)) hv_pt
    _ = (b₀ - a₀) * (100 / ((X : ℝ) ^ 2 * m ^ 4)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ L * (100 / ((X : ℝ) ^ 2 * m ^ 4)) :=
        mul_le_mul_of_nonneg_right hlen (by positivity)

/-- Elementary AM-GM Cauchy-Schwarz over a finite sum of interval integrals:
if `∑_j ∫ ‖M_j‖^2 ≤ A` and `∑_j ∫ ‖E_j‖^2 ≤ B` with `0 < A, 0 < B`, then `∑_j ∫ ‖M_j‖ * ‖E_j‖ ≤ √(A * B)`. -/
private lemma sum_integral_mul_le_sqrt {q : ℕ} {a₀ b₀ A B : ℝ} (hab : a₀ ≤ b₀)
    (hApos : 0 < A) (hBpos : 0 < B)
    (M E : ℕ → ℝ → ℝ)
    (hM_cont : ∀ j, Continuous (M j)) (hE_cont : ∀ j, Continuous (E j))
    (hM_nn : ∀ j θ, 0 ≤ M j θ) (hE_nn : ∀ j θ, 0 ≤ E j θ)
    (hMA : ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, (M j θ) ^ 2 ≤ A)
    (hEB : ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, (E j θ) ^ 2 ≤ B) :
    ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, M j θ * E j θ ≤ Real.sqrt (A * B) := by
  set t : ℝ := Real.sqrt (B / A)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hBpos hApos)
  have hpt : ∀ j θ, M j θ * E j θ ≤ (t / 2) * (M j θ) ^ 2 + (1 / (2 * t)) * (E j θ) ^ 2 := fun j θ => by
    have hsq : 0 ≤ (t * M j θ - E j θ) ^ 2 := sq_nonneg _
    have hmul : 2 * t * (M j θ * E j θ) ≤ t ^ 2 * (M j θ) ^ 2 + (E j θ) ^ 2 := by nlinarith only [hsq]
    have hdiv := div_le_div_of_nonneg_right hmul (show (0 : ℝ) ≤ 2 * t by positivity)
    have hL : 2 * t * (M j θ * E j θ) / (2 * t) = M j θ * E j θ := by field_simp [ht_pos.ne']
    have hR : (t ^ 2 * (M j θ) ^ 2 + (E j θ) ^ 2) / (2 * t) =
        (t / 2) * (M j θ) ^ 2 + (1 / (2 * t)) * (E j θ) ^ 2 := by field_simp [ht_pos.ne']
    rwa [hL, hR] at hdiv
  have hterm : ∀ j ∈ Finset.range q,
      (∫ θ in a₀..b₀, M j θ * E j θ) ≤
      (t / 2) * (∫ θ in a₀..b₀, (M j θ) ^ 2) + (1 / (2 * t)) * (∫ θ in a₀..b₀, (E j θ) ^ 2) := by
    intro j _
    have hm := intervalIntegral.integral_mono_on hab
      (((hM_cont j).mul (hE_cont j)).intervalIntegrable (μ := volume) a₀ b₀)
      ((((hM_cont j).pow 2).intervalIntegrable (μ := volume) a₀ b₀).const_mul (t / 2) |>.add
        ((((hE_cont j).pow 2).intervalIntegrable (μ := volume) a₀ b₀).const_mul (1 / (2 * t))))
      (fun θ _ => hpt j θ)
    rw [intervalIntegral.integral_add ((((hM_cont j).pow 2).intervalIntegrable (μ := volume) a₀ b₀).const_mul (t / 2))
      ((((hE_cont j).pow 2).intervalIntegrable (μ := volume) a₀ b₀).const_mul (1 / (2 * t))),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    exact hm
  have hsum := (Finset.sum_le_sum hterm).trans_eq (by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum])
  have hcomb : (t / 2) * (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, (M j θ) ^ 2) +
      (1 / (2 * t)) * (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, (E j θ) ^ 2) ≤
      (t / 2) * A + (1 / (2 * t)) * B :=
    (add_le_add (mul_le_mul_of_nonneg_left hMA (by positivity)) (mul_le_mul_of_nonneg_left hEB (by positivity)))
  have heq_rt : (t / 2) * A + (1 / (2 * t)) * B = Real.sqrt (A * B) := by
    have htsq : t ^ 2 = B / A := Real.sq_sqrt (div_pos hBpos hApos).le
    have h1 : t * A = Real.sqrt (A * B) := by
      have hsq : (t * A) ^ 2 = A * B := by rw [mul_pow, htsq]; field_simp [hApos.ne']
      rw [← Real.sqrt_sq (by positivity : 0 ≤ t * A), hsq]
    have h2 : B / t = Real.sqrt (A * B) := by
      have hsq : (B / t) ^ 2 = A * B := by rw [div_pow, htsq]; field_simp [hApos.ne', hBpos.ne']
      rw [← Real.sqrt_sq (by positivity : 0 ≤ B / t), hsq]
    have h3 : (t / 2) * A + (1 / (2 * t)) * B = (t * A + B / t) / 2 := by field_simp [ht_pos.ne']
    rw [h3, h1, h2]; ring
  exact (hsum.trans hcomb).trans_eq heq_rt

/-- Piece II cross-term bound on a single Farey arc:
`4 H * ∑_j ∫_{a₀}^{b₀} ‖Mf j θ‖ * ‖Ef j θ‖ ≤ 600 * √C_G * √H * X * (log X)^2`. -/
private lemma single_arc_piece2_bound {C_G : ℝ} (hCG_pos : 0 < C_G)
    {X q H c r : ℕ} {a₀ b₀ Δ_arc : ℝ}
    (hX : 2000 ≤ X) (hq2 : 2 ≤ q) (hH : 400 ≤ H) (h2000 : 2000 * q * H ≤ X)
    (hr1 : 1 ≤ r) (hcop_cr : Nat.Coprime c r) (hqr_leX : q * r ≤ X)
    (hab : a₀ ≤ b₀) (hlen_ab : b₀ - a₀ ≤ 1 / ((q : ℝ) * (H : ℝ)))
    (ha_ge : -Δ_arc ≤ a₀) (hb_le : b₀ ≤ Δ_arc) (hΔarc_le : Δ_arc ≤ 1 / 10)
    (Ef : ℕ → ℝ → ℂ) (hEf_cont : ∀ j, Continuous (fun θ => ‖Ef j θ‖))
    (hE_bound : ∀ Δ : ℝ, 0 < Δ → -Δ ≤ a₀ → b₀ ≤ Δ → 1 / (2 * Δ) ≤ (X : ℝ) / 100 → 1 ≤ 1 / (2 * Δ) →
      ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Ef j θ‖ ^ 2 ≤
      C_G * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) :
    let Mf (j : ℕ) (θ : ℝ) : ℂ := ((combCoef q r c j : ℝ) : ℂ) * vSum X θ
    4 * (H : ℝ) * (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ * ‖Ef j θ‖) ≤
      600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  intro Mf
  have hq1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 1 ≤ (X : ℝ) := by
      have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hMf_cont : ∀ j, Continuous (fun θ => ‖Mf j θ‖) := fun j =>
    (continuous_const.mul (continuous_vSum X)).norm
  by_cases hcop_qr : Nat.Coprime q r
  · by_cases hμr : ArithmeticFunction.moebius r = 0
    · have hsum0 : ∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2 = 0 := by
        rw [comb_coef_sq_sum_coprime hq1 hr1 hcop_qr hcop_cr, hμr]; simp
      have hM0 : ∀ j ∈ Finset.range q, ∀ θ, ‖Mf j θ‖ = 0 := by
        intro j hj θ
        have hsq0 : (combCoef q r c j) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 j hj
        have hc0 : combCoef q r c j = 0 := sq_eq_zero_iff.mp hsq0
        dsimp only [Mf]; rw [hc0]; simp
      have hzero : ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ * ‖Ef j θ‖ = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have : ∀ θ, ‖Mf j θ‖ * ‖Ef j θ‖ = 0 := fun θ => by rw [hM0 j hj θ, zero_mul]
        simp_rw [this, intervalIntegral.integral_zero]
      rw [hzero, mul_zero]; positivity
    · have hsq_r : Squarefree r := by
        by_contra hns; exact hμr (ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns)
      have hμr_sq : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
        have h := ArithmeticFunction.moebius_apply_of_squarefree hsq_r
        rw [h]; push_cast; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      have htot_r_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
      have htot_r_ge1 : (1 : ℝ) ≤ (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr1
      have hsum_q_le : ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ) ≤
          12 * Real.log (X : ℝ) := by
        calc ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ)
            ≤ ∑ m ∈ Finset.Icc 1 X, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun _ _ _ => by positivity)
              have huq := (Nat.mem_divisors.mp hu).1
              exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos huq hq1, (Nat.le_of_dvd hq1 huq).trans (by nlinarith [h2000, hH])⟩
          _ ≤ 12 * Real.log (X : ℝ) := sum_mu_sq_div_totient_le (by omega)
      have hr_phi_le : (r : ℝ) / (Nat.totient r : ℝ) ^ 2 ≤ 12 * Real.log (X : ℝ) := by
        calc (r : ℝ) / (Nat.totient r : ℝ) ^ 2
            ≤ (r : ℝ) / (Nat.totient r : ℝ) :=
              div_le_div_of_nonneg_left hrpos.le htot_r_pos (by nlinarith only [htot_r_ge1, htot_r_pos])
          _ = ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius d : ℝ) ^ 2) / (Nat.totient d : ℝ) :=
              squarefree_div_totient_eq_sum hsq_r
          _ ≤ ∑ m ∈ Finset.Icc 1 X, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) (fun _ _ _ => by positivity)
              have hdr := (Nat.mem_divisors.mp hd).1
              exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdr hr1,
                (Nat.le_of_dvd hr1 hdr).trans (by nlinarith [hqr_leX, hq1])⟩
          _ ≤ 12 * Real.log (X : ℝ) := sum_mu_sq_div_totient_le (by omega)
      have hM_sum_eq : ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ ^ 2 =
          (∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2) * ∫ θ in a₀..b₀, ‖vSum X θ‖ ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : ∀ θ, ‖Mf j θ‖ ^ 2 = (combCoef q r c j) ^ 2 * ‖vSum X θ‖ ^ 2 := fun θ => by
          dsimp only [Mf]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        simp_rw [h1, intervalIntegral.integral_const_mul]
      have hcoef_le : ∑ j ∈ Finset.range q, (combCoef q r c j) ^ 2 ≤
          (1 / (Nat.totient r : ℝ) ^ 2) * (12 * Real.log (X : ℝ)) := by
        rw [comb_coef_sq_sum_coprime hq1 hr1 hcop_qr hcop_cr, hμr_sq]
        exact mul_le_mul_of_nonneg_left hsum_q_le (by positivity)
      set θ_mid : ℝ := (a₀ + b₀) / 2
      by_cases hreg : |θ_mid| ≤ 1 / ((q : ℝ) * (H : ℝ))
      · set Δ₁ : ℝ := 3 / (2 * (q : ℝ) * (H : ℝ))
        have hΔ₁_pos : 0 < Δ₁ := by positivity
        have ha1 : -Δ₁ ≤ a₀ := by
          have h1 := (abs_le.mp hreg).1
          dsimp only [θ_mid, Δ₁] at h1 ⊢
          have h3 : (3 : ℝ) / (2 * (q : ℝ) * (H : ℝ)) = 1 / ((q : ℝ) * (H : ℝ)) + (1 / 2) * (1 / ((q : ℝ) * (H : ℝ))) := by ring
          linarith only [h1, h3, hlen_ab]
        have hb1 : b₀ ≤ Δ₁ := by
          have h1 := (abs_le.mp hreg).2
          dsimp only [θ_mid, Δ₁] at h1 ⊢
          have h3 : (3 : ℝ) / (2 * (q : ℝ) * (H : ℝ)) = 1 / ((q : ℝ) * (H : ℝ)) + (1 / 2) * (1 / ((q : ℝ) * (H : ℝ))) := by ring
          linarith only [h1, h3, hlen_ab]
        have hh1_eq : 1 / (2 * Δ₁) = (q : ℝ) * (H : ℝ) / 3 := by
          dsimp only [Δ₁]; field_simp [hqpos.ne', hHpos.ne']
        have hh1_lo : 1 ≤ 1 / (2 * Δ₁) := by
          rw [hh1_eq]
          have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
          have hHR : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
          nlinarith only [hqR, hHR]
        have hh1_hi : 1 / (2 * Δ₁) ≤ (X : ℝ) / 100 := by
          rw [hh1_eq]
          have h1 : 2000 * (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2000
          linarith only [h1]
        set A₁ : ℝ := (1 / (Nat.totient r : ℝ) ^ 2) * (12 * Real.log (X : ℝ)) * (X : ℝ)
        set B₁ : ℝ := C_G * (q : ℝ) * (r : ℝ) * Δ₁ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2
        have hA₁_pos : 0 < A₁ := by positivity
        have hB₁_pos : 0 < B₁ := by positivity
        have hMA₁ : ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ ^ 2 ≤ A₁ := by
          rw [hM_sum_eq]
          have hv := integral_vSum_sq_subinterval (X := X) hab (by linarith only [ha_ge, hΔarc_le]) (by linarith only [hb_le, hΔarc_le])
          exact mul_le_mul hcoef_le hv (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _) (by positivity)
        have hEB₁ : ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Ef j θ‖ ^ 2 ≤ B₁ :=
          hE_bound Δ₁ hΔ₁_pos ha1 hb1 hh1_hi hh1_lo
        have hcs := sum_integral_mul_le_sqrt hab hA₁_pos hB₁_pos (fun j θ => ‖Mf j θ‖) (fun j θ => ‖Ef j θ‖)
          hMf_cont hEf_cont (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) hMA₁ hEB₁
        have hprod_le : (4 * (H : ℝ)) ^ 2 * (A₁ * B₁) ≤
            (600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) ^ 2 := by
          have hLHS : (4 * (H : ℝ)) ^ 2 * (A₁ * B₁) =
              288 * C_G * ((r : ℝ) / (Nat.totient r : ℝ) ^ 2) * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 := by
            dsimp only [A₁, B₁, Δ₁]; field_simp [hqpos.ne', hHpos.ne', htot_r_pos.ne']; ring
          have hRHS : (600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) ^ 2 =
              360000 * C_G * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCG_pos.le, Real.sq_sqrt hHpos.le]; ring
          rw [hLHS, hRHS]
          have h1 : 288 * C_G * ((r : ℝ) / (Nat.totient r : ℝ) ^ 2) * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 ≤
              288 * C_G * (12 * Real.log (X : ℝ)) * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 := by
            have hnn : 0 ≤ 288 * C_G * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 := by positivity
            nlinarith only [hr_phi_le, hnn]
          have hnn2 : 0 ≤ C_G * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4 := by positivity
          linarith only [h1, hnn2, show 288 * C_G * (12 * Real.log (X : ℝ)) * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 =
            3456 * (C_G * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4) by ring]
        calc 4 * (H : ℝ) * (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ * ‖Ef j θ‖)
            ≤ 4 * (H : ℝ) * Real.sqrt (A₁ * B₁) := mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = Real.sqrt ((4 * (H : ℝ)) ^ 2 * (A₁ * B₁)) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          _ ≤ Real.sqrt ((600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) ^ 2) :=
              Real.sqrt_le_sqrt hprod_le
          _ = 600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
              Real.sqrt_sq (by positivity)
      · push Not at hreg
        have hmid_pos : 0 < |θ_mid| := lt_trans (by positivity) hreg
        have hmid_le : |θ_mid| ≤ Δ_arc := abs_le.mpr ⟨by dsimp [θ_mid]; linarith only [ha_ge, hb_le, hab], by dsimp [θ_mid]; linarith only [ha_ge, hb_le, hab]⟩
        set Δ₂ : ℝ := (3 / 2 : ℝ) * |θ_mid|
        have hΔ₂_pos : 0 < Δ₂ := by positivity
        have hθ_bounds : ∀ θ ∈ Set.Icc a₀ b₀, |θ_mid| / 2 ≤ |θ| ∧ |θ| ≤ Δ₂ := by
          intro θ hθ
          have hdiff : |θ - θ_mid| ≤ 1 / (2 * (q : ℝ) * (H : ℝ)) := by
            rw [abs_le]; dsimp only [θ_mid]
            have hhalf : 1 / (2 * (q : ℝ) * (H : ℝ)) = (1 / 2) * (1 / ((q : ℝ) * (H : ℝ))) := by ring
            constructor <;> linarith only [hθ.1, hθ.2, hlen_ab, hhalf]
          have hdiff_lt : |θ - θ_mid| ≤ |θ_mid| / 2 := by
            have hhalf : 1 / (2 * (q : ℝ) * (H : ℝ)) = (1 / ((q : ℝ) * (H : ℝ))) / 2 := by ring
            linarith only [hdiff, hreg, hhalf]
          constructor
          · have := abs_sub_abs_le_abs_sub θ_mid θ
            rw [abs_sub_comm] at this; linarith only [this, hdiff_lt]
          · have := abs_sub_abs_le_abs_sub θ θ_mid
            dsimp only [Δ₂]; linarith only [this, hdiff_lt]
        have ha2 : -Δ₂ ≤ a₀ := (abs_le.mp (hθ_bounds a₀ ⟨le_rfl, hab⟩).2).1
        have hb2 : b₀ ≤ Δ₂ := (abs_le.mp (hθ_bounds b₀ ⟨hab, le_rfl⟩).2).2
        have hh2_eq : 1 / (2 * Δ₂) = 1 / (3 * |θ_mid|) := by dsimp only [Δ₂]; ring
        have hh2_lo : 1 ≤ 1 / (2 * Δ₂) := by
          rw [hh2_eq, le_div_iff₀ (by positivity)]
          linarith only [hmid_le, hΔarc_le]
        have hh2_hi : 1 / (2 * Δ₂) ≤ (X : ℝ) / 100 := by
          rw [hh2_eq]
          have h1 : 1 / (3 * |θ_mid|) ≤ (q : ℝ) * (H : ℝ) / 3 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have h2 := (div_lt_iff₀ (show (0 : ℝ) < (q : ℝ) * (H : ℝ) by positivity)).mp hreg
            linarith only [h2]
          have h2 : 2000 * (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2000
          linarith only [h1, h2]
        have hv_int_le : ∫ θ in a₀..b₀, ‖vSum X θ‖ ^ 2 ≤
            (1 / ((q : ℝ) * (H : ℝ))) * (100 / ((X : ℝ) ^ 2 * |θ_mid| ^ 4)) :=
          integral_vSum_sq_away_from_zero (by omega) hab hmid_pos hlen_ab
            (fun θ hθ => (hθ_bounds θ hθ).1)
            (fun θ hθ => abs_le.mpr ⟨by linarith only [hθ.1, ha_ge, hΔarc_le], by linarith only [hθ.2, hb_le, hΔarc_le]⟩)
        set A₂ : ℝ := (1 / (Nat.totient r : ℝ) ^ 2) * (12 * Real.log (X : ℝ)) *
            ((1 / ((q : ℝ) * (H : ℝ))) * (100 / ((X : ℝ) ^ 2 * |θ_mid| ^ 4)))
        set B₂ : ℝ := C_G * (q : ℝ) * (r : ℝ) * Δ₂ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2
        have hA₂_pos : 0 < A₂ := by positivity
        have hB₂_pos : 0 < B₂ := by positivity
        have hMA₂ : ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ ^ 2 ≤ A₂ := by
          rw [hM_sum_eq]
          exact mul_le_mul hcoef_le hv_int_le (intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _) (by positivity)
        have hEB₂ : ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Ef j θ‖ ^ 2 ≤ B₂ :=
          hE_bound Δ₂ hΔ₂_pos ha2 hb2 hh2_hi hh2_lo
        have hcs := sum_integral_mul_le_sqrt hab hA₂_pos hB₂_pos (fun j θ => ‖Mf j θ‖) (fun j θ => ‖Ef j θ‖)
          hMf_cont hEf_cont (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) hMA₂ hEB₂
        have hinv_mid : 1 / |θ_mid| ^ 3 ≤ (X : ℝ) ^ 3 := by
          have h1 : 1 / |θ_mid| ≤ (q : ℝ) * (H : ℝ) := by
            rw [div_le_iff₀ hmid_pos]
            have := (div_lt_iff₀ (show (0 : ℝ) < (q : ℝ) * (H : ℝ) by positivity)).mp hreg
            linarith only [this]
          have h2 : (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by
            have : 2000 * (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2000
            nlinarith only [this, hqpos, hHpos]
          have h3 := pow_le_pow_left₀ (by positivity) (h1.trans h2) 3
          simpa [one_div, inv_pow] using h3
        have hprod_le : (4 * (H : ℝ)) ^ 2 * (A₂ * B₂) ≤
            (600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) ^ 2 := by
          have hLHS : (4 * (H : ℝ)) ^ 2 * (A₂ * B₂) =
              28800 * C_G * ((r : ℝ) / (Nat.totient r : ℝ) ^ 2) * (H : ℝ) * ((1 / |θ_mid| ^ 3) / (X : ℝ)) * (Real.log (X : ℝ)) ^ 3 := by
            dsimp only [A₂, B₂, Δ₂]; field_simp [hqpos.ne', hHpos.ne', hXpos.ne', htot_r_pos.ne', hmid_pos.ne']; ring
          have hRHS : (600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) ^ 2 =
              360000 * C_G * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCG_pos.le, Real.sq_sqrt hHpos.le]; ring
          rw [hLHS, hRHS]
          have hX2 : (1 / |θ_mid| ^ 3) / (X : ℝ) ≤ (X : ℝ) ^ 2 := by
            rw [div_le_iff₀ hXpos]; exact hinv_mid.trans_eq (by ring)
          have h1 : 28800 * C_G * ((r : ℝ) / (Nat.totient r : ℝ) ^ 2) * (H : ℝ) * ((1 / |θ_mid| ^ 3) / (X : ℝ)) * (Real.log (X : ℝ)) ^ 3 ≤
              28800 * C_G * (12 * Real.log (X : ℝ)) * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 := by
            calc 28800 * C_G * ((r : ℝ) / (Nat.totient r : ℝ) ^ 2) * (H : ℝ) * ((1 / |θ_mid| ^ 3) / (X : ℝ)) * (Real.log (X : ℝ)) ^ 3
                ≤ 28800 * C_G * (12 * Real.log (X : ℝ)) * (H : ℝ) * ((1 / |θ_mid| ^ 3) / (X : ℝ)) * (Real.log (X : ℝ)) ^ 3 := by
                  have hnn : 0 ≤ 28800 * C_G * (H : ℝ) * ((1 / |θ_mid| ^ 3) / (X : ℝ)) * (Real.log (X : ℝ)) ^ 3 := by positivity
                  nlinarith only [hr_phi_le, hnn]
              _ ≤ 28800 * C_G * (12 * Real.log (X : ℝ)) * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 := by
                  have hnn : 0 ≤ 28800 * C_G * (12 * Real.log (X : ℝ)) * (H : ℝ) * (Real.log (X : ℝ)) ^ 3 := by positivity
                  nlinarith only [hX2, hnn]
          have hnn2 : 0 ≤ C_G * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4 := by positivity
          linarith only [h1, hnn2, show 28800 * C_G * (12 * Real.log (X : ℝ)) * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 3 =
            345600 * (C_G * (H : ℝ) * (X : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ 4) by ring]
        calc 4 * (H : ℝ) * (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ * ‖Ef j θ‖)
            ≤ 4 * (H : ℝ) * Real.sqrt (A₂ * B₂) := mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = Real.sqrt ((4 * (H : ℝ)) ^ 2 * (A₂ * B₂)) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          _ ≤ Real.sqrt ((600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) ^ 2) :=
              Real.sqrt_le_sqrt hprod_le
          _ = 600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
              Real.sqrt_sq (by positivity)
  · have hM0 : ∀ j θ, ‖Mf j θ‖ = 0 := fun j θ => by
      dsimp only [Mf]; rw [combCoef_eq_zero_of_not_coprime hq1 hr1 hcop_cr hcop_qr j]; simp
    have hzero : ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ * ‖Ef j θ‖ = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have : ∀ θ, ‖Mf j θ‖ * ‖Ef j θ‖ = 0 := fun θ => by rw [hM0 j θ, zero_mul]
      simp_rw [this, intervalIntegral.integral_zero]
    rw [hzero, mul_zero]; positivity

/-- On any single Farey arc `(c, r, L, R)` intersected with `[u₁, u₂]` of length `≤ 1/H`,
the smoothed error contribution is `≤ (10 * C_G + 600 * √C_G) * √H * X * (log X)^2`. -/
private lemma single_arc_error_bound {C_G : ℝ} (hCG_pos : 0 < C_G)
    (hCG : ∀ (X q r c : ℕ) (Δ : ℝ),
      1000 ≤ X → 1 ≤ q → 1 ≤ r → q * r ≤ X → 0 < Δ → 1 / (2 * Δ) ≤ (X : ℝ) / 100 → 1 ≤ 1 / (2 * Δ) →
      ∑ j ∈ Finset.range q,
        ∫ θ in (-Δ)..Δ,
          ‖P X (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) -
            ((ArithmeticFunction.moebius ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ) /
              (Nat.totient ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ) : ℂ) * vSum X θ‖ ^ 2 ≤
      C_G * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2)
    {X a q H c r : ℕ} {L R v₁ v₂ : ℝ}
    (hX : 2000 ≤ X) (hq2 : 2 ≤ q) (hH : 400 ≤ H) (h2000 : 2000 * q * H ≤ X)
    (hr1 : 1 ≤ r) (hrQ : r ≤ ⌊Real.sqrt (H : ℝ) / 4⌋₊) (hcop_cr : Nat.Coprime c r)
    (hL_lo : (c : ℝ) / (r : ℝ) - L ≤ 1 / ((r : ℝ) * (⌊Real.sqrt (H : ℝ) / 4⌋₊ : ℝ)))
    (hR_hi : R - (c : ℝ) / (r : ℝ) ≤ 1 / ((r : ℝ) * (⌊Real.sqrt (H : ℝ) / 4⌋₊ : ℝ)))
    (hv_le : v₁ ≤ v₂) (hvL : L ≤ v₁) (hvR : v₂ ≤ R)
    (hv_len : v₂ - v₁ ≤ 1 / (H : ℝ)) :
    2 * (H : ℝ) * ∫ β in v₁..v₂, ‖G X a q β - M_arc X a q c r (β - (c : ℝ) / (r : ℝ))‖ ≤
      (10 * C_G + 600 * Real.sqrt C_G) * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  set Q : ℕ := ⌊Real.sqrt (H : ℝ) / 4⌋₊
  have hq1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hsqrtH_ge : 20 ≤ Real.sqrt (H : ℝ) := by
    have h1 : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h2 : Real.sqrt (400 : ℝ) = 20 := by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2]; exact Real.sqrt_le_sqrt h1
  have hQ_ge5 : 5 ≤ Q := by
    dsimp only [Q]; exact Nat.le_floor (by linarith)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQ_le : (Q : ℝ) ≤ Real.sqrt (H : ℝ) / 4 := Nat.floor_le (by positivity)
  have hQ_ge_fifth : Real.sqrt (H : ℝ) / 5 ≤ (Q : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt (H : ℝ) / 4)
    linarith
  have hQsq_le : (Q : ℝ) ^ 2 ≤ (H : ℝ) / 16 := by
    have h1 := pow_le_pow_left₀ hQpos.le hQ_le 2
    rw [div_pow, Real.sq_sqrt hHpos.le] at h1; linarith
  have hqQ2_le : (q : ℝ) * (Q : ℝ) ^ 2 ≤ (X : ℝ) / 32000 := by
    have h1 : 2000 * (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2000
    nlinarith only [hQsq_le, h1, hqpos]
  have hqr_leX : q * r ≤ X := by
    have h1 : (q : ℝ) * (r : ℝ) ≤ (q : ℝ) * (Q : ℝ) ^ 2 := by
      have hrQ' : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hrQ
      have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
      have hrQ2 : (r : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith only [hrQ', hQ1, hQpos]
      exact mul_le_mul_of_nonneg_left hrQ2 hqpos.le
    have h2 : ((q * r : ℕ) : ℝ) ≤ (X : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have hlogX_ge1 : 1 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp 1 ≤ (X : ℝ) := by
      have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (2000 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  -- Change of variable β = c/r + q * θ, so θ ∈ [a₀, b₀]
  set a₀ : ℝ := (v₁ - (c : ℝ) / (r : ℝ)) / (q : ℝ)
  set b₀ : ℝ := (v₂ - (c : ℝ) / (r : ℝ)) / (q : ℝ)
  have hab : a₀ ≤ b₀ := div_le_div_of_nonneg_right (by linarith) hqpos.le
  have hlen_ab : b₀ - a₀ ≤ 1 / ((q : ℝ) * (H : ℝ)) := by
    dsimp only [a₀, b₀]
    rw [show (v₂ - (c : ℝ) / (r : ℝ)) / (q : ℝ) - (v₁ - (c : ℝ) / (r : ℝ)) / (q : ℝ) = (v₂ - v₁) / (q : ℝ) by ring,
      div_le_iff₀ hqpos]
    have h1 : 1 / ((q : ℝ) * (H : ℝ)) * (q : ℝ) = 1 / (H : ℝ) := by field_simp [hqpos.ne', hHpos.ne']
    linarith
  set Δ_arc : ℝ := 1 / ((q : ℝ) * (r : ℝ) * (Q : ℝ))
  have hΔarc_pos : 0 < Δ_arc := by positivity
  have ha_ge : -Δ_arc ≤ a₀ := by
    dsimp only [a₀, Δ_arc]
    rw [← neg_div, div_le_div_iff₀ (by positivity) hqpos]
    have h1 : (c : ℝ) / (r : ℝ) - v₁ ≤ 1 / ((r : ℝ) * (Q : ℝ)) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (q : ℝ) * (r : ℝ) * (Q : ℝ) by positivity)
    have h3 : 1 / ((r : ℝ) * (Q : ℝ)) * ((q : ℝ) * (r : ℝ) * (Q : ℝ)) = (q : ℝ) := by field_simp [hrpos.ne', hQpos.ne']
    nlinarith only [h2, h3]
  have hb_le : b₀ ≤ Δ_arc := by
    dsimp only [b₀, Δ_arc]
    rw [div_le_div_iff₀ hqpos (by positivity)]
    have h1 : v₂ - (c : ℝ) / (r : ℝ) ≤ 1 / ((r : ℝ) * (Q : ℝ)) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (q : ℝ) * (r : ℝ) * (Q : ℝ) by positivity)
    have h3 : 1 / ((r : ℝ) * (Q : ℝ)) * ((q : ℝ) * (r : ℝ) * (Q : ℝ)) = (q : ℝ) := by field_simp [hrpos.ne', hQpos.ne']
    nlinarith only [h2, h3]
  have hΔarc_le : Δ_arc ≤ 1 / 10 := by
    dsimp only [Δ_arc]
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hQR : (5 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge5
    have hqQ : (10 : ℝ) ≤ (q : ℝ) * (Q : ℝ) := by nlinarith only [hqR, hQR]
    have hqrQ : (10 : ℝ) ≤ (q : ℝ) * (r : ℝ) * (Q : ℝ) := by nlinarith only [hqQ, hrR]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hqrQ
  -- Express integrand in terms of M_j(θ) and E_j(θ)
  let Mf (j : ℕ) (θ : ℝ) : ℂ := ((combCoef q r c j : ℝ) : ℂ) * vSum X θ
  let Ef (j : ℕ) (θ : ℝ) : ℂ := P X (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) - Mf j θ
  have hMf_cont : ∀ j, Continuous (fun θ => ‖Mf j θ‖) := fun j =>
    (continuous_const.mul (continuous_vSum X)).norm
  have hEf_cont : ∀ j, Continuous (fun θ => ‖Ef j θ‖) := fun j =>
    (((continuous_P X).comp (continuous_const.add continuous_id)).sub (continuous_const.mul (continuous_vSum X))).norm
  have hch : ∫ β in v₁..v₂, ‖G X a q β - M_arc X a q c r (β - (c : ℝ) / (r : ℝ))‖ =
      (q : ℝ) * ∫ θ in a₀..b₀, ‖G X a q ((c : ℝ) / (r : ℝ) + (q : ℝ) * θ) - M_arc X a q c r ((q : ℝ) * θ)‖ := by
    have hc1 := intervalIntegral.integral_comp_add_left
      (f := fun y : ℝ => ‖G X a q y - M_arc X a q c r (y - (c : ℝ) / (r : ℝ))‖)
      (d := (c : ℝ) / (r : ℝ)) (a := v₁ - (c : ℝ) / (r : ℝ)) (b := v₂ - (c : ℝ) / (r : ℝ))
    simp only [add_sub_cancel] at hc1
    have hc2 := intervalIntegral.integral_comp_mul_left
      (f := fun y : ℝ => ‖G X a q ((c : ℝ) / (r : ℝ) + y) - M_arc X a q c r y‖)
      (a := a₀) (b := b₀) (c := (q : ℝ)) (hqpos.ne')
    have hqa : (q : ℝ) * a₀ = v₁ - (c : ℝ) / (r : ℝ) := by dsimp only [a₀]; field_simp [hqpos.ne']
    have hqb : (q : ℝ) * b₀ = v₂ - (c : ℝ) / (r : ℝ) := by dsimp only [b₀]; field_simp [hqpos.ne']
    rw [hqa, hqb, smul_eq_mul] at hc2
    rw [← hc1, show (∫ y in (v₁ - (c : ℝ) / (r : ℝ))..(v₂ - (c : ℝ) / (r : ℝ)),
      ‖G X a q ((c : ℝ) / (r : ℝ) + y) - M_arc X a q c r ((c : ℝ) / (r : ℝ) + y - (c : ℝ) / (r : ℝ))‖) =
      ∫ y in (v₁ - (c : ℝ) / (r : ℝ))..(v₂ - (c : ℝ) / (r : ℝ)),
      ‖G X a q ((c : ℝ) / (r : ℝ) + y) - M_arc X a q c r y‖ by
      refine intervalIntegral.integral_congr fun y _ => by simp only [add_sub_cancel_left]]
    have h1 : (q : ℝ) * ((q : ℝ)⁻¹ * ∫ y in (v₁ - (c : ℝ) / (r : ℝ))..(v₂ - (c : ℝ) / (r : ℝ)),
        ‖G X a q ((c : ℝ) / (r : ℝ) + y) - M_arc X a q c r y‖) =
        ∫ y in (v₁ - (c : ℝ) / (r : ℝ))..(v₂ - (c : ℝ) / (r : ℝ)),
        ‖G X a q ((c : ℝ) / (r : ℝ) + y) - M_arc X a q c r y‖ := by field_simp [hqpos.ne']
    rw [← hc2] at h1; exact h1.symm
  have hpt_sub : ∀ θ : ℝ,
      (q : ℝ) * ‖G X a q ((c : ℝ) / (r : ℝ) + (q : ℝ) * θ) - M_arc X a q c r ((q : ℝ) * θ)‖ ≤
      (∑ j ∈ Finset.range q, ‖Ef j θ‖ ^ 2) + 2 * (∑ j ∈ Finset.range q, ‖Mf j θ‖ * ‖Ef j θ‖) := by
    intro θ
    unfold G M_arc
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc,
      mul_one_div_cancel hqpos.ne', one_mul, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have harg : ((c : ℝ) / (r : ℝ) + (q : ℝ) * θ + (j : ℝ)) / (q : ℝ) =
        (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)) + θ := by
      push_cast; field_simp [hqpos.ne', hrpos.ne']; ring
    have harg2 : (q : ℝ) * θ / (q : ℝ) = θ := by field_simp [hqpos.ne']
    rw [harg, harg2,
      show P X (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) ^ 2 *
          e (-((a : ℝ) * (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ))) -
        ((combCoef q r c j ^ 2 : ℝ) : ℂ) * vSum X θ ^ 2 *
          e (-((a : ℝ) * (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ))) =
        (Ef j θ ^ 2 + 2 * Mf j θ * Ef j θ) *
          e (-((a : ℝ) * (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ))) by
      dsimp only [Ef, Mf]; push_cast; ring]
    rw [norm_mul, norm_e, mul_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_assoc]
  have hGdiff_cont : Continuous (fun θ : ℝ =>
      (q : ℝ) * ‖G X a q ((c : ℝ) / (r : ℝ) + (q : ℝ) * θ) - M_arc X a q c r ((q : ℝ) * θ)‖) :=
    continuous_const.mul ((((continuous_G X a q).comp (continuous_const.add (continuous_const.mul continuous_id))).sub
      ((continuous_M_arc X a q c r).comp (continuous_const.mul continuous_id))).norm)
  have hsplit_int :
      ∫ β in v₁..v₂, ‖G X a q β - M_arc X a q c r (β - (c : ℝ) / (r : ℝ))‖ ≤
      (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Ef j θ‖ ^ 2) +
      2 * (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ * ‖Ef j θ‖) := by
    rw [hch, ← intervalIntegral.integral_const_mul]
    have hE2_int : ∀ j ∈ Finset.range q, IntervalIntegrable (fun θ => ‖Ef j θ‖ ^ 2) volume a₀ b₀ :=
      fun j _ => ((hEf_cont j).pow 2).intervalIntegrable a₀ b₀
    have hME_int : ∀ j ∈ Finset.range q, IntervalIntegrable (fun θ => ‖Mf j θ‖ * ‖Ef j θ‖) volume a₀ b₀ :=
      fun j _ => ((hMf_cont j).mul (hEf_cont j)).intervalIntegrable a₀ b₀
    have hm := intervalIntegral.integral_mono_on hab (hGdiff_cont.intervalIntegrable a₀ b₀)
      ((intervalIntegrable_sum_finset _ _ _ _ hE2_int).add ((intervalIntegrable_sum_finset _ _ _ _ hME_int).const_mul 2))
      (fun θ _ => hpt_sub θ)
    rw [intervalIntegral.integral_add (intervalIntegrable_sum_finset _ _ _ _ hE2_int)
      ((intervalIntegrable_sum_finset _ _ _ _ hME_int).const_mul 2),
      intervalIntegral.integral_const_mul (2 : ℝ),
      intervalIntegral_sum_finset _ _ _ _ hE2_int,
      intervalIntegral_sum_finset _ _ _ _ hME_int] at hm
    exact hm
  -- Helper: bound ∑_j ∫_{a₀}^{b₀} ‖Ef j θ‖^2 using comb_delta_L2_bound on any [-Δ, Δ] ⊇ [a₀, b₀]!
  have hEf_eq : ∀ j θ, Ef j θ = P X (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) -
      ((ArithmeticFunction.moebius ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ) /
        (Nat.totient ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ) : ℂ) * vSum X θ := fun j θ => by
    dsimp only [Ef, Mf, combCoef]; rw [Complex.ofReal_div]
  have hE_bound : ∀ Δ : ℝ, 0 < Δ → -Δ ≤ a₀ → b₀ ≤ Δ → 1 / (2 * Δ) ≤ (X : ℝ) / 100 → 1 ≤ 1 / (2 * Δ) →
      ∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Ef j θ‖ ^ 2 ≤
      C_G * (q : ℝ) * (r : ℝ) * Δ * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    intro Δ hΔp hΔa hΔb hhX hh1
    have hmono_j : ∀ j ∈ Finset.range q,
        ∫ θ in a₀..b₀, ‖Ef j θ‖ ^ 2 ≤ ∫ θ in (-Δ)..Δ, ‖Ef j θ‖ ^ 2 := fun j _ =>
      intervalIntegral.integral_mono_interval hΔa hab hΔb
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (((hEf_cont j).pow 2).intervalIntegrable (μ := volume) (-Δ) Δ)
    have hsum_eq : ∑ j ∈ Finset.range q, ∫ θ in (-Δ)..Δ, ‖Ef j θ‖ ^ 2 =
        ∑ j ∈ Finset.range q, ∫ θ in (-Δ)..Δ,
          ‖P X (((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ) + θ) -
            ((ArithmeticFunction.moebius ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ) /
              (Nat.totient ((q * r) / Nat.gcd (c + r * j) (q * r)) : ℝ) : ℂ) * vSum X θ‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ => intervalIntegral.integral_congr fun θ _ => by rw [hEf_eq]
    exact ((Finset.sum_le_sum hmono_j).trans_eq hsum_eq).trans (hCG X q r c Δ (by omega) hq1 hr1 hqr_leX hΔp hhX hh1)
  -- Piece III: 2 H * ∑_j ∫ ‖Ef‖^2 ≤ 10 * C_G * √H * X * (log X)^2
  have hPiece3 : 2 * (H : ℝ) * (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Ef j θ‖ ^ 2) ≤
      10 * C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
    have hh_eq : 1 / (2 * Δ_arc) = (q : ℝ) * (r : ℝ) * (Q : ℝ) / 2 := by
      dsimp only [Δ_arc]; field_simp [hqpos.ne', hrpos.ne', hQpos.ne']
    have hh1 : 1 ≤ 1 / (2 * Δ_arc) := by
      rw [hh_eq]
      have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have hQR : (5 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge5
      have hqQ : (10 : ℝ) ≤ (q : ℝ) * (Q : ℝ) := by nlinarith only [hqR, hQR]
      nlinarith only [hqQ, hrR]
    have hhX : 1 / (2 * Δ_arc) ≤ (X : ℝ) / 100 := by
      rw [hh_eq]
      have hrQ' : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hrQ
      have hrQ2 : (r : ℝ) * (Q : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith only [hrQ', hQpos]
      have h1 : (q : ℝ) * (r : ℝ) * (Q : ℝ) ≤ (q : ℝ) * (Q : ℝ) ^ 2 := by nlinarith only [hrQ2, hqpos]
      linarith
    have hE := hE_bound Δ_arc hΔarc_pos ha_ge hb_le hhX hh1
    have hcancel : C_G * (q : ℝ) * (r : ℝ) * Δ_arc * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 =
        C_G * ((X : ℝ) / (Q : ℝ)) * (Real.log (X : ℝ)) ^ 2 := by
      dsimp only [Δ_arc]; field_simp [hqpos.ne', hrpos.ne', hQpos.ne']
    rw [hcancel] at hE
    have hHQ : (H : ℝ) / (Q : ℝ) ≤ 5 * Real.sqrt (H : ℝ) := by
      rw [div_le_iff₀ hQpos]
      have h1 : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hHpos.le
      nlinarith only [hQ_ge_fifth, h1, Real.sqrt_nonneg (H : ℝ)]
    have hnn : 0 ≤ 2 * C_G * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by positivity
    calc 2 * (H : ℝ) * (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Ef j θ‖ ^ 2)
        ≤ 2 * (H : ℝ) * (C_G * ((X : ℝ) / (Q : ℝ)) * (Real.log (X : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hE (by positivity)
      _ = (2 * C_G * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) * ((H : ℝ) / (Q : ℝ)) := by ring
      _ ≤ (2 * C_G * (X : ℝ) * (Real.log (X : ℝ)) ^ 2) * (5 * Real.sqrt (H : ℝ)) :=
          mul_le_mul_of_nonneg_left hHQ hnn
      _ = 10 * C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring
  -- Piece II: 4 H * ∑_j ∫ ‖Mf‖ * ‖Ef‖ ≤ 600 * √C_G * √H * X * (log X)^2
  have hPiece2 : 4 * (H : ℝ) * (∑ j ∈ Finset.range q, ∫ θ in a₀..b₀, ‖Mf j θ‖ * ‖Ef j θ‖) ≤
      600 * Real.sqrt C_G * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
    single_arc_piece2_bound hCG_pos hX hq2 hH h2000 hr1 hcop_cr hqr_leX hab hlen_ab ha_ge hb_le hΔarc_le Ef hEf_cont hE_bound
  have hmul := mul_le_mul_of_nonneg_left hsplit_int (show (0 : ℝ) ≤ 2 * (H : ℝ) by positivity)
  linarith only [hmul, hPiece3, hPiece2]

/-- GRH-conditional `L^∞` bound on the smoothed error `H_err`:
`‖H_err(α)‖ ≤ C_sup * √H * X * (log X)^2` for ALL `α : ℝ`. -/
theorem norm_Herr_sup_le (hGRH : GRHProp) :
    ∃ C_sup : ℝ, 0 < C_sup ∧ ∀ (X a q H : ℕ) (α : ℝ),
      2000 ≤ X → 2 ≤ q → 400 ≤ H → 2000 * q * H ≤ X →
      let Q := ⌊Real.sqrt (H : ℝ) / 4⌋₊
      ‖H_err X a q H Q α‖ ≤ C_sup * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C_G, hCG_pos, hCG⟩ := comb_delta_L2_bound hGRH
  refine ⟨4 * (10 * C_G + 600 * Real.sqrt C_G), by positivity, ?_⟩
  intro X a q H α hX hq2 hH h2000 Q
  have hq1 : 1 ≤ q := by omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hsqrtH_ge : 20 ≤ Real.sqrt (H : ℝ) := by
    have h1 : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have h2 : Real.sqrt (400 : ℝ) = 20 := by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h2]; exact Real.sqrt_le_sqrt h1
  have hQ5 : 5 ≤ Q := Nat.le_floor (by linarith)
  have hQ1 : 1 ≤ Q := by omega
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hQ_le : (Q : ℝ) ≤ Real.sqrt (H : ℝ) / 4 := Nat.floor_le (by positivity)
  have hQsq_le : (Q : ℝ) ^ 2 ≤ (H : ℝ) / 16 := by
    have h1 := pow_le_pow_left₀ hQpos.le hQ_le 2
    rw [div_pow, Real.sq_sqrt hHpos.le] at h1; linarith
  have hp := fareyArcs_props hQ1
  set E_arc : ℝ := (10 * C_G + 600 * Real.sqrt C_G) * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2
  have hE_arc_nn : 0 ≤ E_arc := by positivity
  -- Step 1: Bound 2 * H * ∫_{u₁}^{u₂} ‖G β - G_M β‖ dβ ≤ 2 * E_arc for ANY [u₁, u₂] ⊆ [-1/(Q+1), 1 - 1/(Q+1)] of length ≤ 1/H!
  have hsub_bd : ∀ u₁ u₂ : ℝ, -(1 / ((Q : ℝ) + 1)) ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ 1 - 1 / ((Q : ℝ) + 1) →
      u₂ - u₁ ≤ 1 / (H : ℝ) →
      2 * (H : ℝ) * ∫ β in u₁..u₂, ‖G X a q β - G_M X a q Q β‖ ≤ 2 * E_arc := by
    intro u₁ u₂ hu1 hle hu2 hlen
    obtain ⟨B₁, _, hB₁⟩ := norm_G_M_le_const X a q Q
    obtain ⟨B₂, _, hB₂⟩ := norm_G_le_const X a q
    have hmeas_diff : Measurable (fun β : ℝ => ‖G X a q β - G_M X a q Q β‖) :=
      ((continuous_G X a q).measurable.sub (measurable_G_M X a q Q)).norm
    have hint_diff : ∀ x y : ℝ, IntervalIntegrable (fun β : ℝ => ‖G X a q β - G_M X a q Q β‖) volume x y := fun x y =>
      (intervalIntegrable_const (c := B₂ + B₁)).mono_fun' hmeas_diff.aestronglyMeasurable
        (Filter.Eventually.of_forall fun β => by
          dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (add_le_add (hB₂ β) (hB₁ β)))
    -- Partition [u₁, u₂] by the Farey arcs (replacing each [L, R] by [min (max L u₁) u₂, min (max R u₁) u₂])!
    have hchain_cl : (fareyArcs Q).IsChain (fun t₁ t₂ => t₁.2.2.2 = t₂.2.2.1) := hp.chain
    have hpart : ∫ β in u₁..u₂, ‖G X a q β - G_M X a q Q β‖ =
        ((fareyArcs Q).map fun t =>
          ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum := by
      have haux : ∀ (L : List (ℕ × ℕ × ℝ × ℝ)) (x₀ y₀ : ℝ),
          L ≠ [] → (∀ t, L.head? = some t → t.2.2.1 = x₀) → (∀ t, L.getLast? = some t → t.2.2.2 = y₀) →
          L.IsChain (fun t₁ t₂ => t₁.2.2.2 = t₂.2.2.1) →
          ∫ β in (min (max x₀ u₁) u₂)..(min (max y₀ u₁) u₂), ‖G X a q β - G_M X a q Q β‖ =
          (L.map fun t => ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum := by
        intro L
        induction L with
        | nil => intro _ _ hne; exact absurd rfl hne
        | cons t rest ih =>
          intro x₀ y₀ _ hhead hlast hch
          have hx₀ : t.2.2.1 = x₀ := hhead t rfl
          cases rest with
          | nil =>
            have hy₀ : t.2.2.2 = y₀ := hlast t rfl
            simp [hx₀, hy₀]
          | cons t' rest' =>
            have hrel := List.isChain_cons_cons.mp hch
            have hrec := ih t.2.2.2 y₀ (List.cons_ne_nil _ _) (fun w hw => by simp at hw; subst hw; exact hrel.1.symm)
              (fun w hw => hlast w (by rwa [List.getLast?_cons_cons])) hrel.2
            rw [List.map_cons, List.sum_cons, ← hrec, ← hx₀]
            exact (intervalIntegral.integral_add_adjacent_intervals (hint_diff _ _) (hint_diff _ _)).symm
      have hres := haux (fareyArcs Q) (-(1 / ((Q : ℝ) + 1))) (1 - 1 / ((Q : ℝ) + 1))
        hp.nonempty hp.head_left hp.last_right hp.chain
      rwa [max_eq_right hu1, min_eq_left hle, max_eq_left (hle.trans hu2), min_eq_right hu2] at hres
    -- Any arc NOT satisfying (u₁ < R ∧ L < u₂) has min(max L u₁) u₂ = min(max R u₁) u₂, hence 0 integral!
    have hfilt_eq :
        ((fareyArcs Q).map fun t =>
          ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum =
        (((fareyArcs Q).filter (fun t => decide (u₁ < t.2.2.2 ∧ t.2.2.1 < u₂))).map fun t =>
          ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum := by
      have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
          (∀ t ∈ L, t.2.2.1 ≤ t.2.2.2) →
          (L.map fun t => ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum =
          ((L.filter (fun t => decide (u₁ < t.2.2.2 ∧ t.2.2.1 < u₂))).map fun t =>
            ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons t ts ih =>
          intro hord
          have hts := ih (fun w hw => hord w (List.mem_cons_of_mem _ hw))
          have ht_le := hord t List.mem_cons_self
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases hact : u₁ < t.2.2.2 ∧ t.2.2.1 < u₂
          · rw [decide_eq_true hact, if_pos rfl, List.map_cons, List.sum_cons, hts]
          · rw [decide_eq_false hact, if_neg Bool.false_ne_true, hts]
            have heq_end : min (max t.2.2.1 u₁) u₂ = min (max t.2.2.2 u₁) u₂ := by
              by_cases h1 : u₁ < t.2.2.2
              · have h2 : u₂ ≤ t.2.2.1 := by by_contra hlt; exact hact ⟨h1, not_le.mp hlt⟩
                rw [max_eq_left (hle.trans h2), min_eq_right h2, max_eq_left (hle.trans (h2.trans ht_le)), min_eq_right (h2.trans ht_le)]
              · push_neg at h1
                rw [max_eq_right (ht_le.trans h1), max_eq_right h1]
            rw [heq_end, intervalIntegral.integral_same, zero_add]
      exact haux (fareyArcs Q) fun t ht => by
        have hv := hp.valid t ht
        have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
          have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
          positivity
        linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
    -- The filtered list has length ≤ 2 (because every Farey arc has width ≥ 1/Q^2 ≥ 16/H > u₂ - u₁)!
    have hpw_disj : (fareyArcs Q).Pairwise (fun a b => a.2.2.2 ≤ b.2.2.1) := by
      have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ), (∀ t ∈ L, t.2.2.1 ≤ t.2.2.2) →
          L.IsChain (fun a b => a.2.2.2 = b.2.2.1) → L.Pairwise (fun a b => a.2.2.2 ≤ b.2.2.1) := by
        intro L
        induction L with
        | nil => intro _ _; exact List.Pairwise.nil
        | cons x xs ih =>
          intro hord hc
          cases xs with
          | nil => simp
          | cons y rest =>
            have hrel := List.isChain_cons_cons.mp hc
            have hpw := ih (fun w hw => hord w (List.mem_cons_of_mem _ hw)) hrel.2
            rw [List.pairwise_cons]
            refine ⟨fun z hz => ?_, hpw⟩
            rcases List.mem_cons.mp hz with rfl | hzr
            · exact hrel.1.le
            · exact (hrel.1.le.trans (hord y (List.mem_cons_of_mem _ List.mem_cons_self))).trans
                ((List.pairwise_cons.mp hpw).1 z hzr)
      exact haux (fareyArcs Q) (fun t ht => by
        have hv := hp.valid t ht
        have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
          have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
          positivity
        linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]) hp.chain
    set active := (fareyArcs Q).filter (fun t => decide (u₁ < t.2.2.2 ∧ t.2.2.1 < u₂))
    have hact_pw : active.Pairwise (fun a b => a.2.2.2 ≤ b.2.2.1) := hpw_disj.sublist (List.filter_sublist)
    have hact_len : active.length ≤ 2 := by
      cases hL : active with
      | nil => simp
      | cons a l1 =>
        cases l1 with
        | nil => simp
        | cons b l2 =>
          cases l2 with
          | nil => simp
          | cons c l3 =>
            exfalso
            rw [hL] at hact_pw
            have ha_mem : a ∈ active := by rw [hL]; simp
            have hb_mem : b ∈ active := by rw [hL]; simp
            have hc_mem : c ∈ active := by rw [hL]; simp
            have ha_act : u₁ < a.2.2.2 ∧ a.2.2.1 < u₂ := of_decide_eq_true (List.mem_filter.mp ha_mem).2
            have hc_act : u₁ < c.2.2.2 ∧ c.2.2.1 < u₂ := of_decide_eq_true (List.mem_filter.mp hc_mem).2
            have hab_le : a.2.2.2 ≤ b.2.2.1 := (List.pairwise_cons.mp hact_pw).1 b (by simp)
            have hbc_le : b.2.2.2 ≤ c.2.2.1 := (List.pairwise_cons.mp (List.pairwise_cons.mp hact_pw).2).1 c (by simp)
            have hbv := hp.valid b (List.mem_filter.mp hb_mem).1
            have hb_width : 1 / ((b.2.1 : ℝ) * (Q : ℝ)) ≤ b.2.2.2 - b.2.2.1 := by
              have h1 := hbv.2.2.2.2.1; have h2 := hbv.2.2.2.2.2.2.1
              have h3 : 1 / (2 * (b.2.1 : ℝ) * (Q : ℝ)) + 1 / (2 * (b.2.1 : ℝ) * (Q : ℝ)) = 1 / ((b.2.1 : ℝ) * (Q : ℝ)) := by ring
              linarith
            have hinv_ge : 16 / (H : ℝ) ≤ 1 / ((b.2.1 : ℝ) * (Q : ℝ)) := by
              have hbr : (b.2.1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hbv.2.1
              have hbr_pos : (0 : ℝ) < (b.2.1 : ℝ) := by exact_mod_cast hbv.1
              rw [div_le_div_iff₀ hHpos (by positivity)]
              nlinarith only [hbr, hQsq_le, hQpos]
            linarith only [ha_act.1, hc_act.2, hab_le, hbc_le, hb_width, hinv_ge, hlen,
              show 16 / (H : ℝ) = 16 * (1 / (H : ℝ)) by ring, show (0 : ℝ) < 1 / (H : ℝ) by positivity]
    -- Bound each active arc by E_arc using single_arc_error_bound!
    have hterm_le : ∀ t ∈ active,
        2 * (H : ℝ) * (∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖) ≤ E_arc := by
      intro t ht
      have htf := List.mem_filter.mp ht
      have htv := hp.valid t htf.1
      have hact : u₁ < t.2.2.2 ∧ t.2.2.1 < u₂ := of_decide_eq_true htf.2
      set v₁ : ℝ := min (max t.2.2.1 u₁) u₂
      set v₂ : ℝ := min (max t.2.2.2 u₁) u₂
      have hv1_eq : v₁ = max t.2.2.1 u₁ := min_eq_left (max_le hact.2.le hle)
      have hv2_eq : v₂ = min t.2.2.2 u₂ := by dsimp only [v₂]; rw [max_eq_left hact.1.le]
      have hv_le : v₁ ≤ v₂ := by rw [hv1_eq, hv2_eq]; exact le_min (max_le (by
        have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
          have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast htv.1
          positivity
        linarith [htv.2.2.2.2.1, htv.2.2.2.2.2.2.1]) hact.1.le) (max_le hact.2.le hle)
      have hvL : t.2.2.1 ≤ v₁ := by rw [hv1_eq]; exact le_max_left _ _
      have hvR : v₂ ≤ t.2.2.2 := by rw [hv2_eq]; exact min_le_left _ _
      have hv_len : v₂ - v₁ ≤ 1 / (H : ℝ) := by
        have h1 : u₁ ≤ v₁ := by rw [hv1_eq]; exact le_max_right _ _
        have h2 : v₂ ≤ u₂ := by rw [hv2_eq]; exact min_le_right _ _
        linarith
      have hGM_eq_ae : ∫ β in v₁..v₂, ‖G X a q β - G_M X a q Q β‖ =
          ∫ β in v₁..v₂, ‖G X a q β - M_arc X a q t.1 t.2.1 (β - (t.1 : ℝ) / (t.2.1 : ℝ))‖ := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ β ∂volume, β ≠ t.2.2.2 := by rw [ae_iff]; simp
        filter_upwards [hne] with β hne' hβ
        rw [Set.uIoc_of_le hv_le] at hβ
        have hmem : β ∈ Set.Ico t.2.2.1 t.2.2.2 := ⟨hvL.trans hβ.1.le, lt_of_le_of_ne (hβ.2.trans hvR) hne'⟩
        have hbig : β ∈ Set.Ico (-(1 / ((Q : ℝ) + 1))) (1 - 1 / ((Q : ℝ) + 1)) :=
          ⟨htv.2.2.2.2.2.2.2.2.1.trans hmem.1, lt_of_lt_of_le hmem.2 htv.2.2.2.2.2.2.2.2.2⟩
        rw [G_M_eq_base_of_mem hbig.1 hbig.2, G_M_base_eq_on_arc hQ1 htf.1 hmem]
      rw [hGM_eq_ae]
      exact single_arc_error_bound hCG_pos hCG hX hq2 hH h2000 htv.1 htv.2.1 htv.2.2.2.1
        htv.2.2.2.2.2.1 htv.2.2.2.2.2.2.2.1 hv_le hvL hvR hv_len
    rw [hpart, hfilt_eq]
    have hmul_sum : 2 * (H : ℝ) * (active.map fun t =>
        ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum =
        (active.map fun t =>
          2 * (H : ℝ) * ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum := by
      clear hact_len hterm_le
      induction active with
      | nil => simp
      | cons t ts ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
    rw [hmul_sum]
    have hsum_le : (active.map fun t =>
        2 * (H : ℝ) * ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum ≤
        (active.length : ℝ) * E_arc := by
      have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ), (∀ t ∈ L,
          2 * (H : ℝ) * ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖ ≤ E_arc) →
          (L.map fun t =>
            2 * (H : ℝ) * ∫ β in (min (max t.2.2.1 u₁) u₂)..(min (max t.2.2.2 u₁) u₂), ‖G X a q β - G_M X a q Q β‖).sum ≤
          (L.length : ℝ) * E_arc := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons t ts ih =>
          intro hle'
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 := hle' t List.mem_cons_self
          have h2 := ih fun w hw => hle' w (List.mem_cons_of_mem _ hw)
          linarith
      exact haux active hterm_le
    have hlenR : (active.length : ℝ) ≤ 2 := by exact_mod_cast hact_len
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hlenR hE_arc_nn)
  -- Step 2: Shift α by an integer so α₀ ∈ [-1/(Q+1), 1 - 1/(Q+1)), then split [α₀ - 1/(2H), α₀ + 1/(2H)] into ≤ 2 pieces inside [-1/(Q+1), 1 - 1/(Q+1)]!
  set α₀ : ℝ := α - (⌊α + 1 / ((Q : ℝ) + 1)⌋ : ℝ)
  have hα₀_lo : -(1 / ((Q : ℝ) + 1)) ≤ α₀ := by
    dsimp only [α₀]; linarith [Int.floor_le (α + 1 / ((Q : ℝ) + 1))]
  have hα₀_hi : α₀ < 1 - 1 / ((Q : ℝ) + 1) := by
    dsimp only [α₀]; linarith [Int.lt_floor_add_one (α + 1 / ((Q : ℝ) + 1))]
  have hlo_le_hi : (-1 / (2 * (H : ℝ))) ≤ (1 / (2 * (H : ℝ))) := by
    have : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
    rw [neg_div]; linarith
  obtain ⟨B₁, _, hB₁⟩ := norm_G_M_le_const X a q Q
  obtain ⟨B₂, _, hB₂⟩ := norm_G_le_const X a q
  have hD_per : Function.Periodic (fun β : ℝ => ‖G X a q β - G_M X a q Q β‖) 1 := fun β => by
    dsimp only; rw [G_periodic X a q hq1, G_M_periodic]
  have hint_diff : ∀ x y : ℝ, IntervalIntegrable (fun β : ℝ => ‖G X a q β - G_M X a q Q β‖) volume x y := fun x y =>
    (intervalIntegrable_const (c := B₂ + B₁)).mono_fun'
      (((continuous_G X a q).measurable.sub (measurable_G_M X a q Q)).norm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun β => by
        dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add (hB₂ β) (hB₁ β)))
  have hHerr_le_int : ‖H_err X a q H Q α‖ ≤
      2 * (H : ℝ) * ∫ β in (α₀ - 1 / (2 * (H : ℝ)))..(α₀ + 1 / (2 * (H : ℝ))), ‖G X a q β - G_M X a q Q β‖ := by
    unfold H_err
    have hni := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun η => ((phiHat H η : ℝ) : ℂ) * (G_M X a q Q (α - η) - G X a q (α - η))) hlo_le_hi
    have hpt : ∀ η : ℝ, ‖((phiHat H η : ℝ) : ℂ) * (G_M X a q Q (α - η) - G X a q (α - η))‖ ≤
        2 * (H : ℝ) * ‖G X a q (α₀ - η) - G_M X a q Q (α₀ - η)‖ := fun η => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (phiHat_nonneg H η), norm_sub_rev]
      have hsh : α - η = (α₀ - η) + ((⌊α + 1 / ((Q : ℝ) + 1)⌋ : ℤ) : ℝ) * 1 := by dsimp only [α₀]; ring
      have hper_eq := (hD_per.int_mul ⌊α + 1 / ((Q : ℝ) + 1)⌋) (α₀ - η)
      rw [hsh, hper_eq]
      exact mul_le_mul_of_nonneg_right (phiHat_le H η) (norm_nonneg _)
    have hintL : IntervalIntegrable (fun η : ℝ => ‖((phiHat H η : ℝ) : ℂ) * (G_M X a q Q (α - η) - G X a q (α - η))‖)
        volume (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))) :=
      (intervalIntegrable_const (c := 2 * (H : ℝ) * (B₁ + B₂))).mono_fun'
        (((Complex.continuous_ofReal.measurable.comp (phiHat_continuous H).measurable).mul
          (((measurable_G_M X a q Q).sub (continuous_G X a q).measurable).comp (measurable_const.sub measurable_id))).norm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun η => by
          dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_real, Real.norm_of_nonneg (phiHat_nonneg H η)]
          exact mul_le_mul (phiHat_le H η) ((norm_sub_le _ _).trans (add_le_add (hB₁ _) (hB₂ _))) (norm_nonneg _) (by positivity))
    have hintR : IntervalIntegrable (fun η : ℝ => ‖G X a q (α₀ - η) - G_M X a q Q (α₀ - η)‖)
        volume (-1 / (2 * (H : ℝ))) (1 / (2 * (H : ℝ))) :=
      (intervalIntegrable_const (c := B₂ + B₁)).mono_fun'
        ((((continuous_G X a q).measurable.sub (measurable_G_M X a q Q)).comp (measurable_const.sub measurable_id)).norm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun η => by
          dsimp only; rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (add_le_add (hB₂ _) (hB₁ _)))
    have hmono := intervalIntegral.integral_mono_on hlo_le_hi hintL (hintR.const_mul (2 * (H : ℝ))) (fun η _ => hpt η)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hch := intervalIntegral.integral_comp_sub_left
      (f := fun β : ℝ => ‖G X a q β - G_M X a q Q β‖) (d := α₀)
      (a := -1 / (2 * (H : ℝ))) (b := 1 / (2 * (H : ℝ)))
    have h1 : α₀ - -1 / (2 * (H : ℝ)) = α₀ + 1 / (2 * (H : ℝ)) := by ring
    rw [h1] at hch
    rw [hch] at hmono
    exact hni.trans hmono
  -- Split [α₀ - 1/(2H), α₀ + 1/(2H)] into at most 2 subintervals of [-1/(Q+1), 1 - 1/(Q+1)]!
  set L₀ : ℝ := -(1 / ((Q : ℝ) + 1))
  set R₀ : ℝ := 1 - 1 / ((Q : ℝ) + 1)
  have h12H_pos : (0 : ℝ) < 1 / (2 * (H : ℝ)) := by positivity
  have h1H_lt1 : 1 / (H : ℝ) < 1 := by
    rw [div_lt_one hHpos]
    have hHR : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    linarith
  have h12H_lt1 : 1 / (2 * (H : ℝ)) < 1 := by
    have h2 : 1 / (2 * (H : ℝ)) = (1 / (H : ℝ)) / 2 := by ring
    linarith
  have hlen_full : (α₀ + 1 / (2 * (H : ℝ))) - (α₀ - 1 / (2 * (H : ℝ))) = 1 / (H : ℝ) := by ring
  refine hHerr_le_int.trans ?_
  by_cases hleft : α₀ - 1 / (2 * (H : ℝ)) < L₀
  · -- Left wrap: [α₀ - 1/(2H), L₀] shifts by +1 into [α₀ - 1/(2H) + 1, R₀], and [L₀, α₀ + 1/(2H)] ⊆ [L₀, R₀]!
    have hsp := (intervalIntegral.integral_add_adjacent_intervals
      (hint_diff (α₀ - 1 / (2 * (H : ℝ))) L₀) (hint_diff L₀ (α₀ + 1 / (2 * (H : ℝ))))).symm
    rw [hsp, mul_add]
    have hsh1 : ∫ β in (α₀ - 1 / (2 * (H : ℝ)))..L₀, ‖G X a q β - G_M X a q Q β‖ =
        ∫ β in (α₀ - 1 / (2 * (H : ℝ)) + 1)..R₀, ‖G X a q β - G_M X a q Q β‖ := by
      have hc := intervalIntegral.integral_comp_add_right
        (f := fun β : ℝ => ‖G X a q β - G_M X a q Q β‖) (d := (1 : ℝ))
        (a := α₀ - 1 / (2 * (H : ℝ))) (b := L₀)
      have hfn : ∀ β : ℝ, ‖G X a q (β + 1) - G_M X a q Q (β + 1)‖ = ‖G X a q β - G_M X a q Q β‖ := hD_per
      simp_rw [hfn] at hc
      have hLR : L₀ + 1 = R₀ := by dsimp only [L₀, R₀]; ring
      rwa [hLR] at hc
    rw [hsh1]
    have hb1 := hsub_bd (α₀ - 1 / (2 * (H : ℝ)) + 1) R₀
      (by dsimp only [L₀, R₀] at *; linarith) (by dsimp only [L₀, R₀] at *; linarith) le_rfl
      (by dsimp only [L₀, R₀] at *; linarith)
    have hb2 := hsub_bd L₀ (α₀ + 1 / (2 * (H : ℝ)))
      le_rfl (by linarith) (by dsimp only [L₀, R₀] at *; linarith) (by linarith)
    linarith [hb1, hb2, show 4 * (10 * C_G + 600 * Real.sqrt C_G) * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 = 4 * E_arc by dsimp only [E_arc]; ring]
  · push_neg at hleft
    by_cases hright : R₀ < α₀ + 1 / (2 * (H : ℝ))
    · -- Right wrap: [α₀ - 1/(2H), R₀] ⊆ [L₀, R₀], and [R₀, α₀ + 1/(2H)] shifts by -1 into [L₀, α₀ + 1/(2H) - 1]!
      have hsp := (intervalIntegral.integral_add_adjacent_intervals
        (hint_diff (α₀ - 1 / (2 * (H : ℝ))) R₀) (hint_diff R₀ (α₀ + 1 / (2 * (H : ℝ))))).symm
      rw [hsp, mul_add]
      have hsh2 : ∫ β in R₀..(α₀ + 1 / (2 * (H : ℝ))), ‖G X a q β - G_M X a q Q β‖ =
          ∫ β in L₀..(α₀ + 1 / (2 * (H : ℝ)) - 1), ‖G X a q β - G_M X a q Q β‖ := by
        have hc := intervalIntegral.integral_comp_add_right
          (f := fun β : ℝ => ‖G X a q β - G_M X a q Q β‖) (d := (1 : ℝ))
          (a := L₀) (b := α₀ + 1 / (2 * (H : ℝ)) - 1)
        have hfn : ∀ β : ℝ, ‖G X a q (β + 1) - G_M X a q Q (β + 1)‖ = ‖G X a q β - G_M X a q Q β‖ := hD_per
        simp_rw [hfn] at hc
        have hLR : L₀ + 1 = R₀ := by dsimp only [L₀, R₀]; ring
        rw [hLR, sub_add_cancel] at hc
        exact hc.symm
      rw [hsh2]
      have hb1 := hsub_bd (α₀ - 1 / (2 * (H : ℝ))) R₀ hleft (by linarith) le_rfl (by linarith)
      have hb2 := hsub_bd L₀ (α₀ + 1 / (2 * (H : ℝ)) - 1) le_rfl (by dsimp only [L₀, R₀] at *; linarith)
        (by dsimp only [L₀, R₀] at *; linarith) (by dsimp only [L₀, R₀] at *; linarith)
      linarith [hb1, hb2, show 4 * (10 * C_G + 600 * Real.sqrt C_G) * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 = 4 * E_arc by dsimp only [E_arc]; ring]
    · push_neg at hright
      have hb1 := hsub_bd (α₀ - 1 / (2 * (H : ℝ))) (α₀ + 1 / (2 * (H : ℝ))) hleft (by linarith) hright hlen_full.le
      linarith [hb1, hE_arc_nn, show 4 * (10 * C_G + 600 * Real.sqrt C_G) * Real.sqrt (H : ℝ) * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 = 4 * E_arc by dsimp only [E_arc]; ring]

end SingleN2sMain
