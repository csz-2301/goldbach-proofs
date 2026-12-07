import Mathlib
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.FareyArcsComb
import Conjectures.Goldbach.SingleNGeneral2sEnergyGrh.GallagherCore

/-!
Comb-averaged prime exponential sum `G`, Farey major-arc approximation `G_M`,
`L^1` bounds on `G` and `G_M`, prime-power upper bound on `R(n)`, and the
unconditional main-term lower bound `M(k) ≥ X / 40000`.
-/

open Complex Real MeasureTheory Set Filter Finset
open scoped BigOperators

noncomputable section

namespace SingleN2sMain

/-- Comb-averaged squared prime exponential sum `G(X, a, q, α)`. -/
def G (X a q : ℕ) (α : ℝ) : ℂ :=
  ((1 / (q : ℝ) : ℝ) : ℂ) *
    ∑ j ∈ Finset.range q,
      P X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 * e (-((a : ℝ) * ((α + (j : ℝ)) / (q : ℝ))))

lemma continuous_G (X a q : ℕ) : Continuous (G X a q) := by
  unfold G
  refine continuous_const.mul (continuous_sum_finset _ _ fun j _ => ?_)
  exact (((continuous_P X).comp ((continuous_id.add continuous_const).div_const _)).pow 2).mul
    (continuous_e.comp (continuous_const.mul ((continuous_id.add continuous_const).div_const _)).neg)

lemma G_periodic (X a q : ℕ) (hq : 1 ≤ q) (α : ℝ) : G X a q (α + 1) = G X a q α := by
  unfold G; apply congrArg (((1 / (q : ℝ) : ℝ) : ℂ) * ·)
  have h1 : ∀ j : ℕ, (α + 1 + (j : ℝ)) / (q : ℝ) = (α + ((j + 1 : ℕ) : ℝ)) / (q : ℝ) := fun j => by
    push_cast; ring
  simp_rw [h1]
  have hshift := Finset.sum_range_succ' (fun j => P X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 *
    e (-((a : ℝ) * ((α + (j : ℝ)) / (q : ℝ))))) q
  have hshift2 := Finset.sum_range_succ (fun j => P X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 *
    e (-((a : ℝ) * ((α + (j : ℝ)) / (q : ℝ))))) q
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have htop : P X ((α + (q : ℝ)) / (q : ℝ)) ^ 2 * e (-((a : ℝ) * ((α + (q : ℝ)) / (q : ℝ)))) =
      P X ((α + (0 : ℕ)) / (q : ℝ)) ^ 2 * e (-((a : ℝ) * ((α + (0 : ℕ)) / (q : ℝ)))) := by
    have harg : (α + (q : ℝ)) / (q : ℝ) = α / (q : ℝ) + (1 : ℤ) := by
      push_cast; field_simp [hqR]
    rw [harg, P_periodic X (α / (q : ℝ)) 1, mul_add, neg_add, e_add]
    have ha1 : e (-((a : ℝ) * (1 : ℤ))) = 1 := by
      rw [show -((a : ℝ) * ((1 : ℤ) : ℝ)) = ((-(a : ℤ) : ℤ) : ℝ) by push_cast; ring, e_int]
    rw [ha1, mul_one]; simp
  rw [htop] at hshift2
  -- Wait: hshift has ∑_{j<q} f(j+1) + f(0) = ∑_{j<q+1} f(j) = ∑_{j<q} f(j) + f(q) = ∑_{j<q} f(j) + f(0)!
  have hfin : (∑ j ∈ Finset.range q, P X ((α + ((j + 1 : ℕ) : ℝ)) / (q : ℝ)) ^ 2 *
        e (-((a : ℝ) * ((α + ((j + 1 : ℕ) : ℝ)) / (q : ℝ))))) +
      P X ((α + (0 : ℕ)) / (q : ℝ)) ^ 2 * e (-((a : ℝ) * ((α + (0 : ℕ)) / (q : ℝ)))) =
      (∑ j ∈ Finset.range q, P X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 *
        e (-((a : ℝ) * ((α + (j : ℝ)) / (q : ℝ))))) +
      P X ((α + (0 : ℕ)) / (q : ℝ)) ^ 2 * e (-((a : ℝ) * ((α + (0 : ℕ)) / (q : ℝ)))) := by
    rw [← hshift, hshift2]
  exact add_right_cancel hfin

/-- `L^1` upper bound on `G`: `∫_0^1 ‖G X a q α‖ dα ≤ 6 X log X`. -/
lemma integral_G_norm_le {X a q : ℕ} (hX : 2 ≤ X) (hq : 1 ≤ q) :
    ∫ α in (0 : ℝ)..1, ‖G X a q α‖ ≤ 6 * (X : ℝ) * Real.log (X : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpt : ∀ α : ℝ, ‖G X a q α‖ ≤ (1 / (q : ℝ)) * ∑ j ∈ Finset.range q, ‖P X ((α + (j : ℝ)) / (q : ℝ))‖ ^ 2 := by
    intro α; unfold G
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (by positivity)
    rw [norm_mul, norm_pow, norm_e, mul_one]
  have hcont_j : ∀ j : ℕ, Continuous (fun α : ℝ => ‖P X ((α + (j : ℝ)) / (q : ℝ))‖ ^ 2) := fun j =>
    ((continuous_P X).comp ((continuous_id.add continuous_const).div_const _)).norm.pow 2
  have hmono := intervalIntegral.integral_mono_on (zero_le_one)
    ((continuous_G X a q).norm.intervalIntegrable 0 1)
    ((intervalIntegrable_sum_finset _ _ 0 1 fun j _ => (hcont_j j).intervalIntegrable 0 1).const_mul _)
    (fun α _ => hpt α)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_sum_finset _ _ 0 1 fun j _ => (hcont_j j).intervalIntegrable 0 1] at hmono
  have hsub : ∀ j : ℕ,
      (1 / (q : ℝ)) * ∫ α in (0 : ℝ)..1, ‖P X ((α + (j : ℝ)) / (q : ℝ))‖ ^ 2 =
      ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), ‖P X t‖ ^ 2 := by
    intro j
    have hc1 := intervalIntegral.integral_comp_div (f := fun t : ℝ => ‖P X t‖ ^ 2) (a := (j : ℝ)) (b := ((j + 1 : ℕ) : ℝ)) (c := (q : ℝ))
    have hc2 := intervalIntegral.integral_comp_add_right (f := fun y : ℝ => ‖P X (y / (q : ℝ))‖ ^ 2) (a := (0 : ℝ)) (b := 1) (j : ℝ)
    rw [zero_add, show (1 : ℝ) + (j : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring] at hc2
    rw [← hc2, smul_eq_mul] at hc1
    rw [hc1 hqpos.ne', ← mul_assoc, one_div_mul_cancel hqpos.ne', one_mul]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => hsub j] at hmono
  have htele : ∑ j ∈ Finset.range q, ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), ‖P X t‖ ^ 2 =
      ∫ t in (0 : ℝ)..1, ‖P X t‖ ^ 2 := by
    have hind : ∀ m : ℕ, ∑ j ∈ Finset.range m, ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), ‖P X t‖ ^ 2 =
        ∫ t in (0 : ℝ)..((m : ℝ) / (q : ℝ)), ‖P X t‖ ^ 2 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        exact intervalIntegral.integral_add_adjacent_intervals
          (((continuous_P X).norm.pow 2).intervalIntegrable _ _)
          (((continuous_P X).norm.pow 2).intervalIntegrable _ _)
    rw [hind q, div_self hqpos.ne']
  rw [htele] at hmono
  exact hmono.trans (integral_P_sq_le hX)

/-- Exact Fourier coefficient of `G` at `k ∈ ℤ`: equals the weighted Goldbach representation count `R(a + q k)`. -/
def goldbachR (X : ℕ) (n : ℕ) : ℝ :=
  ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
    if n₁ + n₂ = n then
      tentW ((n₁ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₁ *
      (tentW ((n₂ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₂) else 0

lemma integral_G_mul_e_eq_R {X a q : ℕ} (hq : 1 ≤ q) {k : ℤ} {n : ℕ}
    (hn : (n : ℤ) = (a : ℤ) + (q : ℤ) * k) :
    ∫ α in (0 : ℝ)..1, G X a q α * e (-((k : ℝ) * α)) = (goldbachR X n : ℂ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  -- Rewrite integrand as (1/q) ∑_{j<q} P((α+j)/q)^2 * e(-n (α+j)/q)
  have hrew : ∀ α : ℝ, G X a q α * e (-((k : ℝ) * α)) =
      ((1 / (q : ℝ) : ℝ) : ℂ) * ∑ j ∈ Finset.range q,
        P X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 * e (-((n : ℝ) * ((α + (j : ℝ)) / (q : ℝ)))) := by
    intro α; unfold G
    rw [mul_assoc, Finset.sum_mul]
    apply congrArg (((1 / (q : ℝ) : ℝ) : ℂ) * ·)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc]
    apply congrArg (P X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 * ·)
    rw [← e_add]
    have hnR : (n : ℝ) = (a : ℝ) + (q : ℝ) * (k : ℝ) := by exact_mod_cast hn
    have harg : -((a : ℝ) * ((α + (j : ℝ)) / (q : ℝ))) + -((k : ℝ) * α) =
        -((n : ℝ) * ((α + (j : ℝ)) / (q : ℝ))) + ((k * (j : ℤ) : ℤ) : ℝ) := by
      push_cast; rw [hnR]; field_simp [hqpos.ne']; ring
    rw [harg, e_periodic]
  simp_rw [hrew]
  have hcont_j : ∀ j : ℕ, Continuous (fun α : ℝ => P X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 *
      e (-((n : ℝ) * ((α + (j : ℝ)) / (q : ℝ))))) := fun j =>
    (((continuous_P X).comp ((continuous_id.add continuous_const).div_const _)).pow 2).mul
      (continuous_e.comp (continuous_const.mul ((continuous_id.add continuous_const).div_const _)).neg)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral_sum_finset _ _ 0 1 fun j _ => (hcont_j j).intervalIntegrable 0 1, Finset.mul_sum]
  have hsub : ∀ j : ℕ,
      ((1 / (q : ℝ) : ℝ) : ℂ) * ∫ α in (0 : ℝ)..1, P X ((α + (j : ℝ)) / (q : ℝ)) ^ 2 *
        e (-((n : ℝ) * ((α + (j : ℝ)) / (q : ℝ)))) =
      ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)), P X t ^ 2 * e (-((n : ℝ) * t)) := by
    intro j
    have hc1 := intervalIntegral.integral_comp_div
      (f := fun t : ℝ => P X t ^ 2 * e (-((n : ℝ) * t))) (a := (j : ℝ)) (b := ((j + 1 : ℕ) : ℝ)) (c := (q : ℝ))
    have hc2 := intervalIntegral.integral_comp_add_right
      (f := fun y : ℝ => P X (y / (q : ℝ)) ^ 2 * e (-((n : ℝ) * (y / (q : ℝ))))) (a := (0 : ℝ)) (b := 1) (j : ℝ)
    rw [zero_add, show (1 : ℝ) + (j : ℝ) = ((j + 1 : ℕ) : ℝ) by push_cast; ring] at hc2
    rw [← hc2, Complex.real_smul] at hc1
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
    rw [hc1 hqpos.ne', ← mul_assoc, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, one_div_mul_cancel hqC, one_mul]
  rw [Finset.sum_congr rfl fun j _ => hsub j]
  have htele : ∑ j ∈ Finset.range q, ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)),
      P X t ^ 2 * e (-((n : ℝ) * t)) = ∫ t in (0 : ℝ)..1, P X t ^ 2 * e (-((n : ℝ) * t)) := by
    have hcont : Continuous (fun t : ℝ => P X t ^ 2 * e (-((n : ℝ) * t))) :=
      ((continuous_P X).pow 2).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)
    have hind : ∀ m : ℕ, ∑ j ∈ Finset.range m, ∫ t in ((j : ℝ) / (q : ℝ))..(((j + 1 : ℕ) : ℝ) / (q : ℝ)),
        P X t ^ 2 * e (-((n : ℝ) * t)) = ∫ t in (0 : ℝ)..((m : ℝ) / (q : ℝ)), P X t ^ 2 * e (-((n : ℝ) * t)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        exact intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    rw [hind q, div_self hqpos.ne']
  rw [htele]
  -- Expand P X t ^ 2 * e(-n t) and integrate termwise via integral_e_int!
  let w (m : ℕ) : ℝ := tentW ((m : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt m
  have hexp : ∀ t : ℝ, P X t ^ 2 * e (-((n : ℝ) * t)) =
      ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
        ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := fun t => by
    unfold P; rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    have he : e ((n₁ : ℝ) * t) * e ((n₂ : ℝ) * t) * e (-((n : ℝ) * t)) =
        e ((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) := by
      rw [← e_add, ← e_add]; apply congrArg e; push_cast; ring
    calc _ = ((w n₁ * w n₂ : ℝ) : ℂ) * (e ((n₁ : ℝ) * t) * e ((n₂ : ℝ) * t) * e (-((n : ℝ) * t))) := by
          dsimp only [w]; push_cast; ring
      _ = _ := by rw [he]
  have hint_term : ∀ n₁ n₂ : ℕ, IntervalIntegrable
      (fun t : ℝ => ((w n₁ * w n₂ : ℝ) : ℂ) * e ((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) volume 0 1 := fun n₁ n₂ =>
    (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  simp_rw [hexp]
  rw [intervalIntegral_sum_finset _ _ 0 1 fun n₁ _ => intervalIntegrable_sum_finset _ _ 0 1 fun n₂ _ => hint_term n₁ n₂]
  unfold goldbachR; rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [intervalIntegral_sum_finset _ _ 0 1 fun n₂ _ => hint_term n₁ n₂, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  set d : ℤ := (n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ)
  have hd_eq : (fun t : ℝ => e ((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ) * t)) = fun t : ℝ => e ((d : ℝ) * t) := rfl
  rw [intervalIntegral.integral_const_mul, hd_eq, integral_e_int d]
  have hiff : d = 0 ↔ n₁ + n₂ = n := by dsimp only [d]; omega
  by_cases h : n₁ + n₂ = n
  · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero, Complex.ofReal_zero]

/-- If `n` is NOT a sum of two primes, then `goldbachR X n ≤ 2 * C_pp * √X * log X`. -/
lemma goldbachR_le_prime_power {C_pp : ℝ}
    (hCpp : ∀ m : ℕ, ∑ j ∈ (Finset.Icc 1 m).filter (fun j => ¬ Nat.Prime j), ArithmeticFunction.vonMangoldt j ≤
      C_pp * Real.sqrt (m : ℝ))
    {X n : ℕ} (hX : 2 ≤ X)
    (hno : ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = n) :
    goldbachR X n ≤ 2 * C_pp * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  unfold goldbachR
  have hpt : ∀ n₁ ∈ Finset.Icc 1 X, ∀ n₂ ∈ Finset.Icc 1 X,
      (if n₁ + n₂ = n then
        tentW ((n₁ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₁ *
        (tentW ((n₂ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₂) else 0) ≤
      (if n₁ + n₂ = n ∧ ¬ Nat.Prime n₁ then Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n₁ else 0) +
      (if n₁ + n₂ = n ∧ ¬ Nat.Prime n₂ then Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n₂ else 0) := by
    intro n₁ hn₁ n₂ hn₂
    by_cases hsum : n₁ + n₂ = n
    · rw [if_pos hsum]
      have h1 : tentW ((n₁ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₁ ≤ ArithmeticFunction.vonMangoldt n₁ := by
        have := tentW_le_one ((n₁ : ℝ) / (X : ℝ)); have := ArithmeticFunction.vonMangoldt_nonneg (n := n₁)
        nlinarith
      have h2 : tentW ((n₂ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₂ ≤ ArithmeticFunction.vonMangoldt n₂ := by
        have := tentW_le_one ((n₂ : ℝ) / (X : ℝ)); have := ArithmeticFunction.vonMangoldt_nonneg (n := n₂)
        nlinarith
      have hv1 : ArithmeticFunction.vonMangoldt n₁ ≤ Real.log (X : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hn₁).1) (by exact_mod_cast (Finset.mem_Icc.mp hn₁).2))
      have hv2 : ArithmeticFunction.vonMangoldt n₂ ≤ Real.log (X : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast (Finset.mem_Icc.mp hn₂).1) (by exact_mod_cast (Finset.mem_Icc.mp hn₂).2))
      have hprod_le : tentW ((n₁ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₁ *
          (tentW ((n₂ : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt n₂) ≤
          ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ :=
        mul_le_mul h1 h2 (mul_nonneg (tentW_nonneg _) ArithmeticFunction.vonMangoldt_nonneg) ArithmeticFunction.vonMangoldt_nonneg
      by_cases hp1 : Nat.Prime n₁
      · have hnp2 : ¬ Nat.Prime n₂ := fun hp2 => hno ⟨n₁, n₂, hp1, hp2, hsum⟩
        rw [if_neg (fun h => h.2 hp1), if_pos ⟨hsum, hnp2⟩, zero_add]
        exact hprod_le.trans (by nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n₂)])
      · rw [if_pos ⟨hsum, hp1⟩]
        have hnn2 : 0 ≤ if n₁ + n₂ = n ∧ ¬ Nat.Prime n₂ then Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n₂ else 0 := by
          split_ifs <;> [exact mul_nonneg hlog_nn ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
        have hle1 : ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ ≤
            Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n₁ := by
          nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n₁)]
        linarith
    · rw [if_neg hsum, if_neg (fun h => hsum h.1), if_neg (fun h => hsum h.1), add_zero]
  refine (Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ => hpt n₁ hn₁ n₂ hn₂).trans ?_
  simp_rw [Finset.sum_add_distrib]
  have hpart1 : ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
      (if n₁ + n₂ = n ∧ ¬ Nat.Prime n₁ then Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n₁ else 0) ≤
      Real.log (X : ℝ) * (C_pp * Real.sqrt (X : ℝ)) := by
    have hinner : ∀ n₁ ∈ Finset.Icc 1 X,
        (∑ n₂ ∈ Finset.Icc 1 X, if n₁ + n₂ = n ∧ ¬ Nat.Prime n₁ then Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n₁ else 0) ≤
        if ¬ Nat.Prime n₁ then Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n₁ else 0 := by
      intro n₁ _
      by_cases hnp : ¬ Nat.Prime n₁
      · rw [if_pos hnp]
        by_cases hmem : n - n₁ ∈ Finset.Icc 1 X ∧ n₁ ≤ n
        · rw [Finset.sum_eq_single (n - n₁)]
          · split_ifs <;> [exact le_rfl; exact mul_nonneg hlog_nn ArithmeticFunction.vonMangoldt_nonneg]
          · intro n₂ _ hne; rw [if_neg (fun hc => hne (by omega))]
          · intro h; exact absurd hmem.1 h
        · have hz : ∀ n₂ ∈ Finset.Icc 1 X, ¬ (n₁ + n₂ = n ∧ ¬ Nat.Prime n₁) := fun n₂ hn₂ hc =>
            hmem ⟨by rwa [show n - n₁ = n₂ by omega], by omega⟩
          rw [Finset.sum_eq_zero fun n₂ hn₂ => if_neg (hz n₂ hn₂)]
          exact mul_nonneg hlog_nn ArithmeticFunction.vonMangoldt_nonneg
      · rw [if_neg hnp]
        exact le_of_eq (Finset.sum_eq_zero fun _ _ => if_neg (fun hc => hnp hc.2))
    refine (Finset.sum_le_sum hinner).trans ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hCpp X) hlog_nn
  have hpart2 : ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
      (if n₁ + n₂ = n ∧ ¬ Nat.Prime n₂ then Real.log (X : ℝ) * ArithmeticFunction.vonMangoldt n₂ else 0) ≤
      Real.log (X : ℝ) * (C_pp * Real.sqrt (X : ℝ)) := by
    rw [Finset.sum_comm]
    have hcomm : ∀ n₂ n₁ : ℕ, (n₁ + n₂ = n ∧ ¬ Nat.Prime n₂) ↔ (n₂ + n₁ = n ∧ ¬ Nat.Prime n₂) := by
      intro n₂ n₁; rw [add_comm]
    simp_rw [hcomm]
    exact hpart1
  linarith

/-- Major-arc approximation on a single Farey arc `(c, r)` at offset `β = α - c/r`. -/
def M_arc (X a q c r : ℕ) (β : ℝ) : ℂ :=
  ((1 / (q : ℝ) : ℝ) : ℂ) *
    ∑ j ∈ Finset.range q,
      (((combCoef q r c j) ^ 2 : ℝ) : ℂ) * vSum X (β / (q : ℝ)) ^ 2 *
        e (-((a : ℝ) * ((((c + r * j : ℕ) : ℝ) / ((q * r : ℕ) : ℝ)) + β / (q : ℝ))))

lemma continuous_M_arc (X a q c r : ℕ) : Continuous (M_arc X a q c r) := by
  unfold M_arc
  refine continuous_const.mul (continuous_sum_finset _ _ fun j _ => ?_)
  exact (continuous_const.mul (((continuous_vSum X).comp (continuous_id.div_const _)).pow 2)).mul
    (continuous_e.comp (continuous_const.mul (continuous_const.add (continuous_id.div_const _))).neg)

/-- Piecewise major-arc function on `[-1/(Q+1), 1 - 1/(Q+1))`. -/
def G_M_base (X a q Q : ℕ) (α : ℝ) : ℂ :=
  ((fareyArcs Q).map fun t =>
    (Set.Ico t.2.2.1 t.2.2.2).indicator (fun x => M_arc X a q t.1 t.2.1 (x - (t.1 : ℝ) / (t.2.1 : ℝ))) α).sum

/-- 1-periodic major-arc function on `ℝ` agreeing with `G_M_base` on `[-1/(Q+1), 1 - 1/(Q+1))`. -/
def G_M (X a q Q : ℕ) (α : ℝ) : ℂ :=
  G_M_base X a q Q (α - (⌊α + 1 / ((Q : ℝ) + 1)⌋ : ℝ))

lemma G_M_periodic (X a q Q : ℕ) (α : ℝ) : G_M X a q Q (α + 1) = G_M X a q Q α := by
  unfold G_M
  have hfl : ⌊(α + 1) + 1 / ((Q : ℝ) + 1)⌋ = ⌊α + 1 / ((Q : ℝ) + 1)⌋ + 1 := by
    rw [show (α + 1) + 1 / ((Q : ℝ) + 1) = (α + 1 / ((Q : ℝ) + 1)) + (1 : ℤ) by push_cast; ring,
      Int.floor_add_intCast]
  rw [hfl]; push_cast; congr 1; ring

lemma G_M_eq_base_of_mem {X a q Q : ℕ} {α : ℝ}
    (h1 : -(1 / ((Q : ℝ) + 1)) ≤ α) (h2 : α < 1 - 1 / ((Q : ℝ) + 1)) :
    G_M X a q Q α = G_M_base X a q Q α := by
  unfold G_M
  have hfl : ⌊α + 1 / ((Q : ℝ) + 1)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩
  rw [hfl]; simp

/-- Helper: on each Farey arc `t`, `G_M_base` equals `M_arc` on `Set.Ico t.2.2.1 t.2.2.2`. -/
lemma G_M_base_eq_on_arc {X a q Q : ℕ} (hQ : 1 ≤ Q) {t : ℕ × ℕ × ℝ × ℝ} (ht : t ∈ fareyArcs Q)
    {α : ℝ} (hα : α ∈ Set.Ico t.2.2.1 t.2.2.2) :
    G_M_base X a q Q α = M_arc X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ)) := by
  have hp := fareyArcs_props hQ
  -- Because fareyArcs Q is a contiguous chain of strictly increasing intervals (R_i - L_i > 0), the Ico's are pairwise disjoint!
  have hpos_len : ∀ u ∈ fareyArcs Q, u.2.2.1 < u.2.2.2 := fun u hu => by
    have hv := hp.valid u hu
    have hu1 : (0 : ℝ) < (u.2.1 : ℝ) := by exact_mod_cast hv.1
    have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
    have h1 : (0 : ℝ) < 1 / (2 * (u.2.1 : ℝ) * (Q : ℝ)) := by positivity
    linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
  have hdisj : (fareyArcs Q).Pairwise (fun u v => u.2.2.2 ≤ v.2.2.1) := by
    have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
        (∀ u ∈ L, u.2.2.1 < u.2.2.2) → L.IsChain (fun u v => u.2.2.2 = v.2.2.1) →
        L.Pairwise (fun u v => u.2.2.2 ≤ v.2.2.1) := by
      intro L
      induction L with
      | nil => intro _ _; exact List.Pairwise.nil
      | cons u us ih =>
        intro hpl hc
        cases us with
        | nil => simp
        | cons v vs =>
          have hrel := List.isChain_cons_cons.mp hc
          have hpw := ih (fun w hw => hpl w (List.mem_cons_of_mem _ hw)) hrel.2
          rw [List.pairwise_cons]
          refine ⟨fun w hw => ?_, hpw⟩
          rcases List.mem_cons.mp hw with rfl | hws
          · exact le_of_eq hrel.1
          · have hvw := (List.pairwise_cons.mp hpw).1 w hws
            have hv := hpl v (List.mem_cons_of_mem _ List.mem_cons_self)
            linarith [hrel.1]
    exact haux (fareyArcs Q) hpos_len hp.chain
  -- General list sum of pairwise-disjoint indicators equals the unique matching term!
  have hsum_single : ∀ (L : List (ℕ × ℕ × ℝ × ℝ)),
      L.Pairwise (fun u v => u.2.2.2 ≤ v.2.2.1) →
      ∀ u ∈ L, α ∈ Set.Ico u.2.2.1 u.2.2.2 →
      (L.map fun v => (Set.Ico v.2.2.1 v.2.2.2).indicator (fun x => M_arc X a q v.1 v.2.1 (x - (v.1 : ℝ) / (v.2.1 : ℝ))) α).sum =
        M_arc X a q u.1 u.2.1 (α - (u.1 : ℝ) / (u.2.1 : ℝ)) := by
    intro L
    induction L with
    | nil => intro _ _ hu; simp at hu
    | cons v vs ih =>
      intro hpw u hu hαu
      have hpw_c := List.pairwise_cons.mp hpw
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hu with rfl | huvs
      · rw [Set.indicator_of_mem hαu]
        have htail0 : (vs.map fun w => (Set.Ico w.2.2.1 w.2.2.2).indicator
            (fun x => M_arc X a q w.1 w.2.1 (x - (w.1 : ℝ) / (w.2.1 : ℝ))) α).sum = 0 := by
          refine List.sum_eq_zero fun z hz => ?_
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
          have hvw := hpw_c.1 w hw
          exact Set.indicator_of_notMem (fun hmem => by linarith [hαu.2, hmem.1]) _
        rw [htail0, add_zero]
      · have hvu := hpw_c.1 u huvs
        rw [Set.indicator_of_notMem (fun hmem => by linarith [hmem.2, hαu.1]), zero_add]
        exact ih hpw_c.2 u huvs hαu
  exact hsum_single (fareyArcs Q) hdisj t ht hα

/-- `L^1` upper bound on `G_M` over a period (zero `log log q` loss!): `≤ 12 X log X`. -/
lemma integral_GM_norm_le {X a q Q : ℕ} (hX : 2 ≤ X) (hq : 1 ≤ q) (hQ : 1 ≤ Q) (hqQX : q * Q ≤ X) :
    ∫ α in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)), ‖G_M X a q Q α‖ ≤
      12 * (X : ℝ) * Real.log (X : ℝ) := by
  have hp := fareyArcs_props hQ
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  -- Integral of ‖G_M‖ over [-1/(Q+1), 1 - 1/(Q+1)] = sum over Farey arcs of ∫_{L_i}^{R_i} ‖M_arc‖!
  have harc_eq : ∀ t ∈ fareyArcs Q,
      ∫ α in t.2.2.1..t.2.2.2, ‖G_M X a q Q α‖ =
      ∫ α in t.2.2.1..t.2.2.2, ‖M_arc X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ))‖ := by
    intro t ht
    have hv := hp.valid t ht
    have hlt : t.2.2.1 ≤ t.2.2.2 := by
      have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
        have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
        have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
        positivity
      linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ α ∂volume, α ≠ t.2.2.2 := by rw [ae_iff]; simp
    filter_upwards [hne] with α hne' hα
    rw [Set.uIoc_of_le hlt] at hα
    have hmem : α ∈ Set.Ico t.2.2.1 t.2.2.2 := ⟨hα.1.le, lt_of_le_of_ne hα.2 hne'⟩
    have hlow : -(1 / ((Q : ℝ) + 1)) ≤ α := hv.2.2.2.2.2.2.2.2.1.trans hmem.1
    have hhi : α < 1 - 1 / ((Q : ℝ) + 1) := lt_of_lt_of_le hmem.2 hv.2.2.2.2.2.2.2.2.2
    rw [G_M_eq_base_of_mem hlow hhi, G_M_base_eq_on_arc hQ ht hmem]
  have harc_int : ∀ t ∈ fareyArcs Q, IntervalIntegrable (fun α => ‖G_M X a q Q α‖) volume t.2.2.1 t.2.2.2 := by
    intro t ht
    have hv := hp.valid t ht
    have hlt : t.2.2.1 ≤ t.2.2.2 := by
      have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
        have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
        have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
        positivity
      linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
    have hcont : IntervalIntegrable (fun α => ‖M_arc X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ))‖) volume t.2.2.1 t.2.2.2 :=
      (((continuous_M_arc X a q t.1 t.2.1).comp (continuous_id.sub continuous_const)).norm).intervalIntegrable _ _
    refine hcont.congr_ae ?_
    have hne : ∀ᵐ α ∂volume, α ≠ t.2.2.2 := by rw [ae_iff]; simp
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hne] with α hne' hα
    rw [Set.uIoc_of_le hlt] at hα
    have hmem : α ∈ Set.Ico t.2.2.1 t.2.2.2 := ⟨hα.1.le, lt_of_le_of_ne hα.2 hne'⟩
    rw [G_M_eq_base_of_mem (hv.2.2.2.2.2.2.2.2.1.trans hmem.1) (lt_of_lt_of_le hmem.2 hv.2.2.2.2.2.2.2.2.2),
      G_M_base_eq_on_arc hQ ht hmem]
  rw [integral_eq_list_sum_of_chain (fun α => ‖G_M X a q Q α‖) (fareyArcs Q) _ _
    harc_int hp.nonempty hp.head_left hp.last_right hp.chain]
  -- Bound each arc integral by (∑_{j<q} combCoef^2) * X!
  have harc_bd : ∀ t ∈ fareyArcs Q,
      ∫ α in t.2.2.1..t.2.2.2, ‖G_M X a q Q α‖ ≤
      (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * (X : ℝ) := by
    intro t ht
    rw [harc_eq t ht]
    have hv := hp.valid t ht
    have hL_le_R : t.2.2.1 ≤ t.2.2.2 := by
      have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
        have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
        have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
        positivity
      linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
    have hpt : ∀ α : ℝ, ‖M_arc X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ))‖ ≤
        (1 / (q : ℝ)) * (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) *
          ‖vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))‖ ^ 2 := by
      intro α; unfold M_arc
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have htri : ‖∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) ^ 2 *
            e (-((a : ℝ) * ((((t.1 + t.2.1 * j : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)) + (α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))))‖ ≤
          (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * ‖vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))‖ ^ 2 := by
        refine (norm_sum_le _ _).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_mul, norm_e, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have hmul := mul_le_mul_of_nonneg_left htri (show (0 : ℝ) ≤ 1 / (q : ℝ) by positivity)
      linarith
    have hv_cont : Continuous (fun α : ℝ => ‖vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))‖ ^ 2) :=
      ((continuous_vSum X).comp ((continuous_id.sub continuous_const).div_const _)).norm.pow 2
    have hmono := intervalIntegral.integral_mono_on hL_le_R
      ((((continuous_M_arc X a q t.1 t.2.1).comp (continuous_id.sub continuous_const)).norm).intervalIntegrable t.2.2.1 t.2.2.2 (μ := volume))
      ((hv_cont.intervalIntegrable t.2.2.1 t.2.2.2 (μ := volume)).const_mul _)
      (fun α _ => hpt α)
    rw [intervalIntegral.integral_const_mul] at hmono
    -- Substitute θ = (α - c/r) / q (interval length ≤ 1 / (q * r * Q) * 2 ≤ 1!)
    have hsub : (1 / (q : ℝ)) * ∫ α in t.2.2.1..t.2.2.2, ‖vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))‖ ^ 2 ≤ (X : ℝ) := by
      have hc1 := intervalIntegral.integral_comp_sub_right
        (f := fun β : ℝ => ‖vSum X (β / (q : ℝ))‖ ^ 2) (a := t.2.2.1) (b := t.2.2.2) ((t.1 : ℝ) / (t.2.1 : ℝ))
      have hc2 := intervalIntegral.integral_comp_div
        (f := fun θ : ℝ => ‖vSum X θ‖ ^ 2)
        (a := t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) (b := t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) (c := (q : ℝ))
      rw [hc1, hc2 hqpos.ne', smul_eq_mul, ← mul_assoc, one_div_mul_cancel hqpos.ne', one_mul]
      have hlen_le : (t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ) ≤
          (t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ) + 1 := by
        have hlen1 : t.2.2.2 - t.2.2.1 ≤ 1 := by linarith [hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2]
        have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        rw [show (t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ) + 1 =
          ((t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) + (q : ℝ)) / (q : ℝ) by field_simp [hqpos.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hqpos.le
      have hlo_le_hi : (t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ) ≤ (t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hqpos.le
      have hv_per : Function.Periodic (fun θ : ℝ => ‖vSum X θ‖ ^ 2) 1 := fun θ => by
        dsimp only; apply congrArg (fun z : ℂ => ‖z‖ ^ 2); unfold vSum
        refine Finset.sum_congr rfl fun n _ => by rw [mul_add, mul_one, ← Int.cast_natCast n, e_periodic]
      calc _ ≤ ∫ θ in ((t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))..
              (((t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) + 1), ‖vSum X θ‖ ^ 2 :=
            intervalIntegral.integral_mono_interval le_rfl hlo_le_hi hlen_le
              (Filter.Eventually.of_forall fun _ => sq_nonneg _) (((continuous_vSum X).norm.pow 2).intervalIntegrable _ _)
        _ = ∫ θ in (0 : ℝ)..1, ‖vSum X θ‖ ^ 2 := by rw [hv_per.intervalIntegral_add_eq _ 0, zero_add]
        _ ≤ (X : ℝ) := integral_vSum_sq_le X
    calc _ ≤ (1 / (q : ℝ)) * (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) *
              ∫ α in t.2.2.1..t.2.2.2, ‖vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))‖ ^ 2 := hmono
      _ = (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) *
            ((1 / (q : ℝ)) * ∫ α in t.2.2.1..t.2.2.2, ‖vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))‖ ^ 2) := by ring
      _ ≤ (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * (X : ℝ) :=
          mul_le_mul_of_nonneg_left hsub (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Sum over all Farey arcs and apply disjoint-prime injection u * r ≤ q * Q ≤ X!
  have hlist_sum_le :
      ((fareyArcs Q).map fun t => ∫ α in t.2.2.1..t.2.2.2, ‖G_M X a q Q α‖).sum ≤
      ((fareyArcs Q).map fun t => (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * (X : ℝ)).sum := by
    have haux : ∀ (L : List (ℕ × ℕ × ℝ × ℝ)) (f g : ℕ × ℕ × ℝ × ℝ → ℝ),
        (∀ t ∈ L, f t ≤ g t) → (L.map f).sum ≤ (L.map g).sum := by
      intro L f g hle
      induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons]
        linarith [hle t List.mem_cons_self, ih fun u hu => hle u (List.mem_cons_of_mem _ hu)]
    exact haux (fareyArcs Q) _ _ harc_bd
  refine hlist_sum_le.trans ?_
  -- Convert list sum to Finset sum over reduced fractions (c, r) with 1 ≤ r ≤ Q, c < r, Coprime c r!
  let CR : Finset (ℕ × ℕ) := (Finset.range (Q + 1) ×ˢ Finset.Icc 1 Q).filter (fun p => p.1 < p.2 ∧ Nat.Coprime p.1 p.2)
  have hlist_to_finset :
      ((fareyArcs Q).map fun t => (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * (X : ℝ)).sum =
      (∑ p ∈ CR, ∑ j ∈ Finset.range q, (combCoef q p.2 p.1 j) ^ 2) * (X : ℝ) := by
    have hmap : ((fareyArcs Q).map fun t => (∑ j ∈ Finset.range q, (combCoef q t.2.1 t.1 j) ^ 2) * (X : ℝ)) =
        (((fareyArcs Q).map fun t => (t.1, t.2.1)).map fun p => (∑ j ∈ Finset.range q, (combCoef q p.2 p.1 j) ^ 2) * (X : ℝ)) := by
      rw [List.map_map]; rfl
    have htoF : ((fareyArcs Q).map fun t => (t.1, t.2.1)).toFinset = CR := by
      ext ⟨c, r⟩
      simp only [List.mem_toFinset, CR, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, hp.mem_cr]
      constructor
      · rintro ⟨hr1, hrQ, hcr, hcop⟩; exact ⟨⟨by omega, ⟨hr1, hrQ⟩⟩, hcr, hcop⟩
      · rintro ⟨⟨_, hr1, hrQ⟩, hcr, hcop⟩; exact ⟨hr1, hrQ, hcr, hcop⟩
    rw [hmap, ← List.sum_toFinset _ hp.nodup_cr, htoF, ← Finset.sum_mul]
  rw [hlist_to_finset]
  have hcoef_sum_le : ∑ p ∈ CR, ∑ j ∈ Finset.range q, (combCoef q p.2 p.1 j) ^ 2 ≤ 12 * Real.log (X : ℝ) := by
    -- Fiberwise by r = p.2 ∈ Finset.Icc 1 Q!
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.Icc 1 Q) (fun p hp' =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).2)]
    have hinner_r : ∀ r ∈ Finset.Icc 1 Q,
        ∑ p ∈ CR.filter (fun p => p.2 = r), ∑ j ∈ Finset.range q, (combCoef q p.2 p.1 j) ^ 2 =
        if Nat.Coprime r q then
          (((ArithmeticFunction.moebius r : ℝ) ^ 2) / (Nat.totient r : ℝ)) *
            ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ)
        else 0 := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrQ : r ≤ Q := (Finset.mem_Icc.mp hr).2
      split_ifs with hcop
      · have hcongr : ∀ p ∈ CR.filter (fun p => p.2 = r),
            ∑ j ∈ Finset.range q, (combCoef q p.2 p.1 j) ^ 2 =
            ((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2) *
              ∑ u ∈ q.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ) := by
          intro p hp'
          have hpf := Finset.mem_filter.mp hp'
          have hcr := (Finset.mem_filter.mp hpf.1).2.2
          rw [hpf.2] at hcr ⊢
          exact comb_coef_sq_sum_coprime hq hr1 hcop.symm hcr
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        have hcard : (CR.filter (fun p => p.2 = r)).card = Nat.totient r := by
          rw [Nat.totient_eq_card_coprime]
          refine Finset.card_bij (fun p _ => p.1) (fun p hp' => ?_) (fun a ha b hb hab => ?_) (fun c hc => ?_)
          · have hpf := Finset.mem_filter.mp hp'
            have hpC := (Finset.mem_filter.mp hpf.1).2
            rw [hpf.2] at hpC
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpC.1, hpC.2.symm⟩
          · exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
          · have hcf := Finset.mem_filter.mp hc
            have hcr := Finset.mem_range.mp hcf.1
            exact ⟨(c, r), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by omega), hr⟩, hcr, hcf.2.symm⟩, rfl⟩, rfl⟩
        rw [hcard]
        have htot_ne : (Nat.totient r : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr1).ne'
        field_simp [htot_ne]
      · refine Finset.sum_eq_zero fun p hp' => Finset.sum_eq_zero fun j _ => ?_
        have hpf := Finset.mem_filter.mp hp'
        have hcr := (Finset.mem_filter.mp hpf.1).2.2
        rw [hpf.2] at hcr ⊢
        rw [combCoef_eq_zero_of_not_coprime hq hr1 hcr (fun hc => hcop hc.symm) j, zero_pow two_ne_zero]
    rw [Finset.sum_congr rfl hinner_r, ← Finset.sum_filter, ← Finset.sum_mul, Finset.sum_mul_sum, ← Finset.sum_product']
    -- Inject (r, u) ↦ r * u into Finset.Icc 1 X!
    calc ∑ p ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q) ×ˢ q.divisors,
          (((ArithmeticFunction.moebius p.1 : ℝ) ^ 2) / (Nat.totient p.1 : ℝ)) *
            (((ArithmeticFunction.moebius p.2 : ℝ) ^ 2) / (Nat.totient p.2 : ℝ))
        = ∑ p ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q) ×ˢ q.divisors,
          ((ArithmeticFunction.moebius (p.1 * p.2) : ℝ) ^ 2) / (Nat.totient (p.1 * p.2) : ℝ) := by
          refine Finset.sum_congr rfl fun p hp' => ?_
          have h1 := Finset.mem_product.mp hp'
          have hcop_ru : Nat.Coprime p.1 p.2 := (Finset.mem_filter.mp h1.1).2.coprime_dvd_right (Nat.mem_divisors.mp h1.2).1
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ru, Nat.totient_mul hcop_ru]
          push_cast; ring
      _ = ∑ m ∈ ((Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q) ×ˢ q.divisors).image (fun p => p.1 * p.2),
          ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) := by
          symm; refine Finset.sum_image fun a ha b hb hab => ?_
          have ha1 := Finset.mem_product.mp ha
          have hb1 := Finset.mem_product.mp hb
          have ha_cop := (Finset.mem_filter.mp ha1.1).2
          have hb_cop := (Finset.mem_filter.mp hb1.1).2
          have ha_dvd := (Nat.mem_divisors.mp ha1.2).1
          have hb_dvd := (Nat.mem_divisors.mp hb1.2).1
          have hg_a : Nat.gcd (a.1 * a.2) q = a.2 := by
            rw [ha_cop.gcd_mul_left_cancel a.2, Nat.gcd_eq_left ha_dvd]
          have hg_b : Nat.gcd (b.1 * b.2) q = b.2 := by
            rw [hb_cop.gcd_mul_left_cancel b.2, Nat.gcd_eq_left hb_dvd]
          have h2eq : a.2 = b.2 := by rw [← hg_a, ← hg_b, hab]
          have hpos2 : 0 < a.2 := Nat.pos_of_dvd_of_pos ha_dvd hq
          have h1eq : a.1 = b.1 := Nat.eq_of_mul_eq_mul_right hpos2 (by rwa [← h2eq] at hab)
          exact Prod.ext h1eq h2eq
      _ ≤ ∑ m ∈ Finset.Icc 1 X, ((ArithmeticFunction.moebius m : ℝ) ^ 2) / (Nat.totient m : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
          obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp hm
          have h1 := Finset.mem_product.mp hp'
          have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp h1.1).1
          have hu_dvd := (Nat.mem_divisors.mp h1.2).1
          have hu1 : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hu_dvd hq
          have huq : p.2 ≤ q := Nat.le_of_dvd hq hu_dvd
          exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hrI.1 hu1, (Nat.mul_le_mul hrI.2 huq).trans (by rw [mul_comm]; exact hqQX)⟩
      _ ≤ 12 * Real.log (X : ℝ) := sum_mu_sq_div_totient_le hX
  exact (mul_le_mul_of_nonneg_right hcoef_sum_le (Nat.cast_nonneg X)).trans_eq (by ring)

/-- Standalone decay tail bound for `vSum X θ ^ 2 * e(-n θ)` on `[c, d] ⊆ (0, 1/2]`. -/
private lemma vSum_sq_tail_bound {X n : ℕ} {c d : ℝ} (hX : 100 ≤ X)
    (hc : 0 < c) (hcd : c ≤ d) (hd : d ≤ 1 / 2) :
    ∫ θ in c..d, ‖vSum X θ‖ ^ 2 ≤ (100 / 48 : ℝ) / ((X : ℝ) ^ 2 * c ^ 3) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hpt_bd : ∀ θ ∈ Set.Icc c d, ‖vSum X θ‖ ^ 2 ≤ (100 / 16 : ℝ) / ((X : ℝ) ^ 2 * θ ^ 4) := by
    intro θ hθ
    have hθpos : 0 < θ := lt_of_lt_of_le hc hθ.1
    have hsin_ge : 2 * θ ≤ |Real.sin (Real.pi * θ)| := by
      have hpi_le : Real.pi * θ ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hθ.2, hd]
      have h1 := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * θ) hpi_le
      have hnn : 0 ≤ Real.sin (Real.pi * θ) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      rw [abs_of_nonneg hnn]
      have h2 : (2 / Real.pi) * (Real.pi * θ) = 2 * θ := by field_simp [Real.pi_ne_zero]
      linarith
    have hsin_ne : Real.sin (Real.pi * θ) ≠ 0 := fun h0 => by rw [h0, abs_zero] at hsin_ge; linarith
    have hv_bd := norm_vSum_le_inv_sin_sq hX hsin_ne
    have hinv : 10 / ((X : ℝ) * |Real.sin (Real.pi * θ)| ^ 2) ≤ 10 / ((X : ℝ) * (2 * θ) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsin_ge 2) hXpos.le)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hv_bd.trans hinv) 2
    calc ‖vSum X θ‖ ^ 2 ≤ (10 / ((X : ℝ) * (2 * θ) ^ 2)) ^ 2 := hsq
      _ = (100 / 16 : ℝ) / ((X : ℝ) ^ 2 * θ ^ 4) := by ring
  have hcont_rhs : ContinuousOn (fun θ : ℝ => (100 / 16 : ℝ) / ((X : ℝ) ^ 2 * θ ^ 4)) (Set.Icc c d) :=
    continuousOn_const.div (continuousOn_const.mul (continuous_pow 4).continuousOn)
      (fun θ hθ => (mul_pos (sq_pos_of_pos hXpos) (pow_pos (lt_of_lt_of_le hc hθ.1) 4)).ne')
  have h1 := intervalIntegral.integral_mono_on hcd (((continuous_vSum X).norm.pow 2).intervalIntegrable c d (μ := volume))
    (hcont_rhs.intervalIntegrable_of_Icc hcd) hpt_bd
  have hderiv : ∀ θ ∈ Set.uIcc c d,
      HasDerivAt (fun x : ℝ => -((100 / 48 : ℝ) / ((X : ℝ) ^ 2 * x ^ 3)))
        ((100 / 16 : ℝ) / ((X : ℝ) ^ 2 * θ ^ 4)) θ := by
    intro θ hθ; rw [Set.uIcc_of_le hcd] at hθ
    have hθpos : 0 < θ := lt_of_lt_of_le hc hθ.1
    have hd1 : HasDerivAt (fun x : ℝ => (X : ℝ) ^ 2 * x ^ 3) ((X : ℝ) ^ 2 * (3 * θ ^ 2)) θ := by
      simpa using (hasDerivAt_pow 3 θ).const_mul ((X : ℝ) ^ 2)
    have hd2 := ((hasDerivAt_const θ (100 / 48 : ℝ)).div hd1 (by positivity)).neg
    convert hd2 using 1; field_simp [hXpos.ne', hθpos.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_rhs.intervalIntegrable_of_Icc hcd)] at h1
  simp only [Pi.pow_apply] at h1
  have hdpos : 0 < d := lt_of_lt_of_le hc hcd
  have hd_nn : 0 ≤ (100 / 48 : ℝ) / ((X : ℝ) ^ 2 * d ^ 3) := by positivity
  linarith

/-- Exact main-term lower bound for `H ≥ 400`, arbitrary even `q ≥ 2`, and `|k| ≤ H`:
`Re ∫_{-1/(Q+1)}^{1 - 1/(Q+1)} G_M(α) e(-k α) dα ≥ X / 40000`! -/
theorem farey_main_term_lower {X a q H : ℕ} (hX : 2000 ≤ X) (hXa : X ≤ 2 * a) (haX : a ≤ X)
    (ha_even : Even a) (hq2 : 2 ≤ q) (hq_even : Even q) (hH : 400 ≤ H) (h2000 : 2000 * q * H ≤ X)
    {k : ℤ} (hk1 : -(H : ℤ) ≤ k) (hk2 : k ≤ (H : ℤ)) :
    let Q := ⌊Real.sqrt (H : ℝ) / 4⌋₊
    (1 / 40000 : ℝ) * (X : ℝ) ≤
      (∫ α in (-(1 / ((Q : ℝ) + 1)))..(1 - 1 / ((Q : ℝ) + 1)),
        G_M X a q Q α * e (-((k : ℝ) * α))).re := by
  intro Q
  have hq1 : 1 ≤ q := by omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hsqrtH : 20 ≤ Real.sqrt (H : ℝ) := by
    have : (20 : ℝ) ^ 2 ≤ (H : ℝ) := by exact_mod_cast (show 400 ≤ H by omega)
    exact Real.le_sqrt_of_sq_le this
  have hQ5 : 5 ≤ Q := Nat.le_floor (by linarith)
  have hQ1 : 1 ≤ Q := by omega
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ1
  have hQ_le : (Q : ℝ) ≤ Real.sqrt (H : ℝ) / 4 := Nat.floor_le (by positivity)
  have hQsq_le : (Q : ℝ) ^ 2 ≤ (H : ℝ) / 16 := by
    have h1 := pow_le_pow_left₀ hQpos.le hQ_le 2
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg H)] at h1; linarith
  -- Verify n = (a + q * k).toNat is even and lies in [0.499 X, 1.001 X]!
  have hnqH : (q : ℤ) * (H : ℤ) * 2000 ≤ (X : ℤ) := by exact_mod_cast (by linarith : q * H * 2000 ≤ X)
  have hn_posZ : 0 ≤ (a : ℤ) + (q : ℤ) * k := by nlinarith
  let n : ℕ := ((a : ℤ) + (q : ℤ) * k).toNat
  have hnZ : (n : ℤ) = (a : ℤ) + (q : ℤ) * k := Int.toNat_of_nonneg hn_posZ
  have hn_even : Even n := by
    obtain ⟨a', ha'⟩ := ha_even
    obtain ⟨q', hq'⟩ := hq_even
    have h2Z : (2 : ℤ) ∣ (n : ℤ) := ⟨(a' : ℤ) + (q' : ℤ) * k, by rw [hnZ, ha', hq']; push_cast; ring⟩
    exact even_iff_two_dvd.mpr (by exact_mod_cast h2Z)
  have hn_lo : (499 / 1000 : ℝ) * (X : ℝ) ≤ (n : ℝ) := by
    have h1 : (n : ℝ) = (a : ℝ) + (q : ℝ) * (k : ℝ) := by exact_mod_cast hnZ
    have h2 : (X : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hXa
    have h3 : -((H : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hk1
    have h4 : 2000 * (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2000
    nlinarith only [h1, h2, h3, h4, hqpos]
  have hn_hi : (n : ℝ) ≤ (1001 / 1000 : ℝ) * (X : ℝ) := by
    have h1 : (n : ℝ) = (a : ℝ) + (q : ℝ) * (k : ℝ) := by exact_mod_cast hnZ
    have h2 : (a : ℝ) ≤ (X : ℝ) := by exact_mod_cast haX
    have h3 : (k : ℝ) ≤ (H : ℝ) := by exact_mod_cast hk2
    have h4 : 2000 * (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2000
    nlinarith only [h1, h2, h3, h4, hqpos]
  -- Partition the integral over fareyArcs Q!
  have hp := fareyArcs_props hQ1
  have harc_eq : ∀ t ∈ fareyArcs Q,
      ∫ α in t.2.2.1..t.2.2.2, G_M X a q Q α * e (-((k : ℝ) * α)) =
      ∫ α in t.2.2.1..t.2.2.2, M_arc X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ)) * e (-((k : ℝ) * α)) := by
    intro t ht
    have hv := hp.valid t ht
    have hlt : t.2.2.1 ≤ t.2.2.2 := by
      have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
        have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
        positivity
      linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ α ∂volume, α ≠ t.2.2.2 := by rw [ae_iff]; simp
    filter_upwards [hne] with α hne' hα
    rw [Set.uIoc_of_le hlt] at hα
    have hmem : α ∈ Set.Ico t.2.2.1 t.2.2.2 := ⟨hα.1.le, lt_of_le_of_ne hα.2 hne'⟩
    rw [G_M_eq_base_of_mem (hv.2.2.2.2.2.2.2.2.1.trans hmem.1) (lt_of_lt_of_le hmem.2 hv.2.2.2.2.2.2.2.2.2),
      G_M_base_eq_on_arc hQ1 ht hmem]
  have harc_int : ∀ t ∈ fareyArcs Q,
      IntervalIntegrable (fun α => G_M X a q Q α * e (-((k : ℝ) * α))) volume t.2.2.1 t.2.2.2 := by
    intro t ht
    have hv := hp.valid t ht
    have hlt : t.2.2.1 ≤ t.2.2.2 := by
      have : (0 : ℝ) < 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
        have : (0 : ℝ) < (t.2.1 : ℝ) := by exact_mod_cast hv.1
        positivity
      linarith [hv.2.2.2.2.1, hv.2.2.2.2.2.2.1]
    have hcont : IntervalIntegrable (fun α => M_arc X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ)) * e (-((k : ℝ) * α))) volume t.2.2.1 t.2.2.2 :=
      (((continuous_M_arc X a q t.1 t.2.1).comp (continuous_id.sub continuous_const)).mul
        (continuous_e.comp (continuous_const.mul continuous_id).neg)).intervalIntegrable _ _
    refine hcont.congr_ae ?_
    have hne : ∀ᵐ α ∂volume, α ≠ t.2.2.2 := by rw [ae_iff]; simp
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hne] with α hne' hα
    rw [Set.uIoc_of_le hlt] at hα
    have hmem : α ∈ Set.Ico t.2.2.1 t.2.2.2 := ⟨hα.1.le, lt_of_le_of_ne hα.2 hne'⟩
    rw [G_M_eq_base_of_mem (hv.2.2.2.2.2.2.2.2.1.trans hmem.1) (lt_of_lt_of_le hmem.2 hv.2.2.2.2.2.2.2.2.2),
      G_M_base_eq_on_arc hQ1 ht hmem]
  rw [integral_eq_list_sum_of_chain (fun α => G_M X a q Q α * e (-((k : ℝ) * α))) (fareyArcs Q) _ _
    harc_int hp.nonempty hp.head_left hp.last_right hp.chain]
  -- Evaluate each arc integral explicitly:
  -- For (c, r, L, R): = (∑_{j<q} combCoef^2 * e(-n(c+rj)/(qr))) * ∫_{(L-c/r)/q}^{(R-c/r)/q} vSum X θ ^ 2 * e(-n θ) dθ!
  let I_full : ℂ := ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), vSum X θ ^ 2 * e (-((n : ℝ) * θ))
  let I_arc (t : ℕ × ℕ × ℝ × ℝ) : ℂ :=
    ∫ θ in ((t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))..((t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)),
      vSum X θ ^ 2 * e (-((n : ℝ) * θ))
  have hI_full_val : I_full =
      ((∑ n₁ ∈ Finset.Icc 1 X, if n₁ ≤ n then tentW ((n₁ : ℝ) / (X : ℝ)) * tentW (((n - n₁ : ℕ) : ℝ) / (X : ℝ)) else 0 : ℝ) : ℂ) := by
    have hper : Function.Periodic (fun θ : ℝ => vSum X θ ^ 2 * e (-((n : ℝ) * θ))) 1 := fun θ => by
      dsimp only
      have hv1 : vSum X (θ + 1) = vSum X θ := by
        unfold vSum; refine Finset.sum_congr rfl fun m _ => by rw [mul_add, mul_one, ← Int.cast_natCast m, e_periodic]
      have he1 : e (-((n : ℝ) * (θ + 1))) = e (-((n : ℝ) * θ)) := by
        rw [show -((n : ℝ) * (θ + 1)) = -((n : ℝ) * θ) + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, e_periodic]
      rw [hv1, he1]
    have hshift : I_full = ∫ θ in (0 : ℝ)..1, vSum X θ ^ 2 * e (-((n : ℝ) * θ)) := by
      dsimp only [I_full]
      have h1 := hper.intervalIntegral_add_eq (-1 / 2) 0
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, zero_add] at h1
      exact h1
    rw [hshift]
    have hexp : ∀ θ : ℝ, vSum X θ ^ 2 * e (-((n : ℝ) * θ)) =
        ∑ n₁ ∈ Finset.Icc 1 X, ∑ n₂ ∈ Finset.Icc 1 X,
          ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
            e (((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * θ) := fun θ => by
      unfold vSum; rw [sq, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      have he : e ((n₁ : ℝ) * θ) * e ((n₂ : ℝ) * θ) * e (-((n : ℝ) * θ)) =
          e (((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * θ) := by
        rw [← e_add, ← e_add]; apply congrArg e; push_cast; ring
      rw [Complex.ofReal_mul]
      calc _ = (((tentW ((n₁ : ℝ) / (X : ℝ)) : ℝ) : ℂ) * ((tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ)) *
            (e ((n₁ : ℝ) * θ) * e ((n₂ : ℝ) * θ) * e (-((n : ℝ) * θ))) := by ring
        _ = _ := by rw [he]
    have hint_t : ∀ n₁ n₂ : ℕ, IntervalIntegrable
        (fun θ : ℝ => ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          e (((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * θ)) volume 0 1 := fun n₁ n₂ =>
      (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    simp_rw [hexp]
    rw [intervalIntegral_sum_finset _ _ 0 1 fun n₁ _ => intervalIntegrable_sum_finset _ _ 0 1 fun n₂ _ => hint_t n₁ n₂,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [intervalIntegral_sum_finset _ _ 0 1 fun n₂ _ => hint_t n₁ n₂]
    have hinner : ∀ n₂ : ℕ,
        ∫ θ in (0 : ℝ)..1, ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) *
          e (((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * θ) =
        if n₁ + n₂ = n then ((tentW ((n₁ : ℝ) / (X : ℝ)) * tentW ((n₂ : ℝ) / (X : ℝ)) : ℝ) : ℂ) else 0 := fun n₂ => by
      set d : ℤ := (n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ)
      have hd_eq : (fun θ : ℝ => e (((((n₁ : ℤ) + (n₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * θ)) = fun θ : ℝ => e ((d : ℝ) * θ) := rfl
      rw [intervalIntegral.integral_const_mul, hd_eq, integral_e_int d]
      have hiff : d = 0 ↔ n₁ + n₂ = n := by dsimp only [d]; omega
      by_cases h : n₁ + n₂ = n
      · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
    simp_rw [hinner]
    by_cases hle : n₁ ≤ n
    · rw [if_pos hle]
      by_cases hmem : n - n₁ ∈ Finset.Icc 1 X
      · rw [Finset.sum_eq_single (n - n₁)]
        · rw [if_pos (Nat.add_sub_of_le hle)]
        · intro n₂ _ hne; rw [if_neg (fun hc => hne (by omega))]
        · intro h; exact absurd hmem h
      · have hz : ∀ n₂ ∈ Finset.Icc 1 X, n₁ + n₂ ≠ n := fun n₂ hn₂ hc => hmem (by rwa [show n - n₁ = n₂ by omega])
        rw [Finset.sum_eq_zero fun n₂ hn₂ => if_neg (hz n₂ hn₂)]
        -- Note n - n₁ ∉ Icc 1 X means n - n₁ = 0 or n - n₁ > X; in BOTH cases tentW((n - n₁)/X) = 0!
        have ht0 : tentW (((n - n₁ : ℕ) : ℝ) / (X : ℝ)) = 0 := by
          simp only [Finset.mem_Icc, not_and_or, not_le] at hmem
          rcases hmem with h0 | hgt
          · have hsub0 : n - n₁ = 0 := by omega
            rw [hsub0, Nat.cast_zero, zero_div]; exact tentW_eq_zero_of_le (by norm_num)
          · exact tentW_eq_zero_of_ge (by
              rw [le_div_iff₀ hXpos]
              have hlt : (X : ℝ) < ((n - n₁ : ℕ) : ℝ) := by exact_mod_cast hgt
              linarith [hXpos])
        rw [ht0, mul_zero, Complex.ofReal_zero]
    · rw [if_neg hle, Complex.ofReal_zero]
      exact Finset.sum_eq_zero fun n₂ _ => if_neg (by omega)
  have hI_full_ge : (1 / 10000 : ℝ) * (X : ℝ) ≤ I_full.re := by
    rw [hI_full_val, Complex.ofReal_re]
    exact tentW_conv_lower hX hn_lo hn_hi
  -- Evaluate each arc integral as (∑_j combCoef^2 e(-n(c+rj)/(qr))) * I_arc t!
  have harc_eval : ∀ t ∈ fareyArcs Q,
      ∫ α in t.2.2.1..t.2.2.2, G_M X a q Q α * e (-((k : ℝ) * α)) =
      (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
        e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_arc t := by
    intro t ht
    rw [harc_eq t ht]
    have hv := hp.valid t ht
    have hrR : (t.2.1 : ℝ) ≠ 0 := by exact_mod_cast (show t.2.1 ≠ 0 by omega)
    have hrew : ∀ α : ℝ,
        M_arc X a q t.1 t.2.1 (α - (t.1 : ℝ) / (t.2.1 : ℝ)) * e (-((k : ℝ) * α)) =
        ((1 / (q : ℝ) : ℝ) : ℂ) *
          (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) *
          (vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) ^ 2 *
            e (-((n : ℝ) * ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))))) := by
      intro α; unfold M_arc
      rw [mul_assoc, Finset.sum_mul, mul_assoc, Finset.sum_mul]
      apply congrArg (((1 / (q : ℝ) : ℝ) : ℂ) * ·)
      refine Finset.sum_congr rfl fun j _ => ?_
      have hphase : e (-((a : ℝ) * ((((t.1 + t.2.1 * j : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)) + (α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)))) *
          e (-((k : ℝ) * α)) =
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ))) *
          e (-((n : ℝ) * ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)))) := by
        rw [← e_add, ← e_add]
        have hnR : (n : ℝ) = (a : ℝ) + (q : ℝ) * (k : ℝ) := by exact_mod_cast hnZ
        have harg : -((a : ℝ) * ((((t.1 + t.2.1 * j : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)) + (α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))) + -((k : ℝ) * α) =
            (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)) + -((n : ℝ) * ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)))) +
            ((k * (j : ℤ) : ℤ) : ℝ) := by
          push_cast; rw [hnR]; field_simp [hqpos.ne', hrR]; ring
        rw [harg, e_periodic]
      calc _ = (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) * vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) ^ 2 *
            (e (-((a : ℝ) * ((((t.1 + t.2.1 * j : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)) + (α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)))) * e (-((k : ℝ) * α))) := by ring
        _ = _ := by rw [hphase]; ring
    simp_rw [hrew]
    rw [intervalIntegral.integral_const_mul]
    have hsub : ((1 / (q : ℝ) : ℝ) : ℂ) * ∫ α in t.2.2.1..t.2.2.2,
        vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) ^ 2 *
          e (-((n : ℝ) * ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)))) = I_arc t := by
      have hc1 := intervalIntegral.integral_comp_sub_right
        (f := fun β : ℝ => vSum X (β / (q : ℝ)) ^ 2 * e (-((n : ℝ) * (β / (q : ℝ)))))
        (a := t.2.2.1) (b := t.2.2.2) ((t.1 : ℝ) / (t.2.1 : ℝ))
      have hc2 := intervalIntegral.integral_comp_div
        (f := fun θ : ℝ => vSum X θ ^ 2 * e (-((n : ℝ) * θ)))
        (a := t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) (b := t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) (c := (q : ℝ))
      rw [hc1, hc2 hqpos.ne', Complex.real_smul]
      have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hqpos.ne'
      rw [← mul_assoc, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, one_div_mul_cancel hqC, one_mul]
    calc ((1 / (q : ℝ) : ℝ) : ℂ) *
            (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
              e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) *
            ∫ α in t.2.2.1..t.2.2.2,
              vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) ^ 2 *
                e (-((n : ℝ) * ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))))
        = (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
              e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) *
            (((1 / (q : ℝ) : ℝ) : ℂ) * ∫ α in t.2.2.1..t.2.2.2,
              vSum X ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)) ^ 2 *
                e (-((n : ℝ) * ((α - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ))))) := by ring
      _ = _ := by rw [hsub]
  -- Bound the tail ‖I_arc t - I_full‖ ≤ 40 * (q * r * Q)^3 / X^2 on EVERY Farey arc!
  have hQ1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  have htail_bd : ∀ t ∈ fareyArcs Q,
      ‖I_arc t - I_full‖ ≤ 40 * ((q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2 := by
    intro t ht
    have hv := hp.valid t ht
    have hr1 : (1 : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hv.1
    have hrpos : (0 : ℝ) < (t.2.1 : ℝ) := by linarith
    set a₁ : ℝ := (t.2.2.1 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)
    set b₁ : ℝ := (t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ)) / (q : ℝ)
    have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have ha₁_lo : -1 / 2 ≤ a₁ := by
      dsimp only [a₁]
      have h1 : (t.1 : ℝ) / (t.2.1 : ℝ) - t.2.2.1 ≤ 1 / ((t.2.1 : ℝ) * (Q : ℝ)) := hv.2.2.2.2.2.1
      have h2 : 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hr1, hQ1R]
      rw [le_div_iff₀ hqpos]; nlinarith only [h1, h2, hq2R]
    have ha₁_hi : a₁ ≤ -(1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ))) := by
      dsimp only [a₁]
      have h1 : 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) ≤ (t.1 : ℝ) / (t.2.1 : ℝ) - t.2.2.1 := hv.2.2.2.2.1
      rw [div_le_iff₀ hqpos]
      have h2 : -(1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ))) * (q : ℝ) = -(1 / (2 * (t.2.1 : ℝ) * (Q : ℝ))) := by
        field_simp [hqpos.ne', hrpos.ne', hQpos.ne']
      linarith
    have hb₁_lo : 1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ≤ b₁ := by
      dsimp only [b₁]
      have h1 : 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) ≤ t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ) := hv.2.2.2.2.2.2.1
      rw [le_div_iff₀ hqpos]
      have h2 : 1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) * (q : ℝ) = 1 / (2 * (t.2.1 : ℝ) * (Q : ℝ)) := by
        field_simp [hqpos.ne', hrpos.ne', hQpos.ne']
      linarith
    have hb₁_hi : b₁ ≤ 1 / 2 := by
      dsimp only [b₁]
      have h1 : t.2.2.2 - (t.1 : ℝ) / (t.2.1 : ℝ) ≤ 1 / ((t.2.1 : ℝ) * (Q : ℝ)) := hv.2.2.2.2.2.2.2.1
      have h2 : 1 / ((t.2.1 : ℝ) * (Q : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith only [hr1, hQ1R]
      rw [div_le_iff₀ hqpos]; nlinarith only [h1, h2, hq2R]
    have hcont : Continuous (fun θ : ℝ => vSum X θ ^ 2 * e (-((n : ℝ) * θ))) :=
      ((continuous_vSum X).pow 2).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)
    have hsplit : I_full =
        (∫ θ in (-1 / 2 : ℝ)..a₁, vSum X θ ^ 2 * e (-((n : ℝ) * θ))) + I_arc t +
        (∫ θ in b₁..(1 / 2 : ℝ), vSum X θ ^ 2 * e (-((n : ℝ) * θ))) := by
      dsimp only [I_full, I_arc]
      rw [intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hdiff : I_arc t - I_full =
        -(∫ θ in (-1 / 2 : ℝ)..a₁, vSum X θ ^ 2 * e (-((n : ℝ) * θ))) -
        (∫ θ in b₁..(1 / 2 : ℝ), vSum X θ ^ 2 * e (-((n : ℝ) * θ))) := by
      rw [hsplit]; ring
    rw [hdiff]
    have hδ_pos : 0 < 1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) := by positivity
    have hR_bd : ‖∫ θ in b₁..(1 / 2 : ℝ), vSum X θ ^ 2 * e (-((n : ℝ) * θ))‖ ≤
        (100 / 48 : ℝ) / ((X : ℝ) ^ 2 * (1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ))) ^ 3) := by
      have h1 : ‖∫ θ in b₁..(1 / 2 : ℝ), vSum X θ ^ 2 * e (-((n : ℝ) * θ))‖ ≤
          ∫ θ in b₁..(1 / 2 : ℝ), ‖vSum X θ‖ ^ 2 :=
        (intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun θ => vSum X θ ^ 2 * e (-((n : ℝ) * θ))) hb₁_hi).trans_eq
          (intervalIntegral.integral_congr fun θ _ => by rw [norm_mul, norm_pow, norm_e, mul_one])
      have h2 := h1.trans (vSum_sq_tail_bound (n := n) (by omega) (lt_of_lt_of_le hδ_pos hb₁_lo) hb₁_hi le_rfl)
      exact h2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_pos.le hb₁_lo 3) (sq_nonneg _)))
    have hL_bd : ‖∫ θ in (-1 / 2 : ℝ)..a₁, vSum X θ ^ 2 * e (-((n : ℝ) * θ))‖ ≤
        (100 / 48 : ℝ) / ((X : ℝ) ^ 2 * (1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ))) ^ 3) := by
      have hch := intervalIntegral.integral_comp_neg (f := fun θ : ℝ => vSum X θ ^ 2 * e (-((n : ℝ) * θ)))
        (a := -a₁) (b := 1 / 2)
      rw [neg_neg, show -(1 / 2 : ℝ) = -1 / 2 by ring] at hch
      rw [← hch]
      have ha_lo : 1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ≤ -a₁ := by linarith
      have ha_hi : -a₁ ≤ 1 / 2 := by linarith
      have hconj_v : ∀ θ : ℝ, ‖vSum X (-θ) ^ 2 * e (-((n : ℝ) * (-θ)))‖ = ‖vSum X θ‖ ^ 2 := fun θ => by
        rw [norm_mul, norm_pow, norm_e, mul_one]
        apply congrArg (fun r : ℝ => r ^ 2)
        have hvc : vSum X (-θ) = starRingEnd ℂ (vSum X θ) := by
          unfold vSum; rw [map_sum]
          refine Finset.sum_congr rfl fun m _ => by
            rw [map_mul, Complex.conj_ofReal, ← e_neg]
            apply congrArg (((tentW ((m : ℝ) / (X : ℝ)) : ℝ) : ℂ) * ·)
            apply congrArg e; ring
        rw [hvc, Complex.norm_conj]
      have h1 : ‖∫ θ in (-a₁)..(1 / 2 : ℝ), vSum X (-θ) ^ 2 * e (-((n : ℝ) * (-θ)))‖ ≤
          ∫ θ in (-a₁)..(1 / 2 : ℝ), ‖vSum X θ‖ ^ 2 :=
        (intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := fun θ => vSum X (-θ) ^ 2 * e (-((n : ℝ) * (-θ)))) ha_hi).trans_eq
          (intervalIntegral.integral_congr fun θ _ => hconj_v θ)
      have h2 := h1.trans (vSum_sq_tail_bound (n := n) (by omega) (lt_of_lt_of_le hδ_pos ha_lo) ha_hi le_rfl)
      exact h2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ_pos.le ha_lo 3) (sq_nonneg _)))
    have htri : ‖-(∫ θ in (-1 / 2 : ℝ)..a₁, vSum X θ ^ 2 * e (-((n : ℝ) * θ))) -
          (∫ θ in b₁..(1 / 2 : ℝ), vSum X θ ^ 2 * e (-((n : ℝ) * θ)))‖ ≤
        (100 / 48 : ℝ) / ((X : ℝ) ^ 2 * (1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ))) ^ 3) +
        (100 / 48 : ℝ) / ((X : ℝ) ^ 2 * (1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ))) ^ 3) :=
      (norm_sub_le _ _).trans (by rw [norm_neg]; exact add_le_add hL_bd hR_bd)
    have hsimp : (100 / 48 : ℝ) / ((X : ℝ) ^ 2 * (1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ))) ^ 3) +
        (100 / 48 : ℝ) / ((X : ℝ) ^ 2 * (1 / (2 * (q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ))) ^ 3) =
        (100 / 3 : ℝ) * ((q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2 := by
      field_simp [hXpos.ne', hqpos.ne', hrpos.ne', hQpos.ne']; ring
    rw [hsimp] at htri
    have hnn : 0 ≤ ((q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2 := by positivity
    rw [mul_div_assoc] at htri ⊢
    nlinarith only [htri, hnn]
  -- Now combine main term + tail term with `localSingSeries q n` factored out!
  have hLSS_ge : (1 : ℝ) ≤ localSingSeries q n := localSingSeries_ge_one hq2 hq_even hn_even
  have hsum_split :
      ((fareyArcs Q).map fun t => ∫ α in t.2.2.1..t.2.2.2, G_M X a q Q α * e (-((k : ℝ) * α))).sum =
      ((fareyArcs Q).map fun t =>
        (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_full).sum +
      ((fareyArcs Q).map fun t =>
        (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * (I_arc t - I_full)).sum := by
    have haux : ∀ L : List (ℕ × ℕ × ℝ × ℝ),
        (∀ t ∈ L, ∫ α in t.2.2.1..t.2.2.2, G_M X a q Q α * e (-((k : ℝ) * α)) =
          (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_arc t) →
        (L.map fun t => ∫ α in t.2.2.1..t.2.2.2, G_M X a q Q α * e (-((k : ℝ) * α))).sum =
        (L.map fun t => (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_full).sum +
        (L.map fun t => (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * (I_arc t - I_full)).sum := by
      intro L hev
      induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, hev t List.mem_cons_self]
        rw [ih fun u hu => hev u (List.mem_cons_of_mem _ hu)]; ring
    exact haux (fareyArcs Q) harc_eval
  rw [hsum_split, Complex.add_re]
  -- Evaluate the main sum via comb_sing_series_factor + coprime_singular_series_ge_half!
  let CR : Finset (ℕ × ℕ) := (Finset.range (Q + 1) ×ˢ Finset.Icc 1 Q).filter (fun p => p.1 < p.2 ∧ Nat.Coprime p.1 p.2)
  have hmain_eq :
      ((fareyArcs Q).map fun t =>
        (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_full).sum =
      (localSingSeries q n : ℂ) *
        (∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q),
          (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n) * I_full := by
    have hmap : ((fareyArcs Q).map fun t =>
          (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_full) =
        (((fareyArcs Q).map fun t => (t.1, t.2.1)).map fun p =>
          (∑ j ∈ Finset.range q, (((combCoef q p.2 p.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (p.1 + p.2 * j) : ℕ) : ℝ) / ((q * p.2 : ℕ) : ℝ)))) * I_full) := by
      rw [List.map_map]; rfl
    have htoF : ((fareyArcs Q).map fun t => (t.1, t.2.1)).toFinset = CR := by
      ext ⟨c, r⟩
      simp only [List.mem_toFinset, CR, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, hp.mem_cr]
      constructor
      · rintro ⟨hr1, hrQ, hcr, hcop⟩; exact ⟨⟨by omega, ⟨hr1, hrQ⟩⟩, hcr, hcop⟩
      · rintro ⟨⟨_, hr1, hrQ⟩, hcr, hcop⟩; exact ⟨hr1, hrQ, hcr, hcop⟩
    rw [hmap, ← List.sum_toFinset _ hp.nodup_cr, htoF, ← Finset.sum_mul]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.Icc 1 Q) (fun p hp' =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).2)]
    have hinner_r : ∀ r ∈ Finset.Icc 1 Q,
        ∑ p ∈ CR.filter (fun p => p.2 = r), ∑ j ∈ Finset.range q,
          (((combCoef q p.2 p.1 j) ^ 2 : ℝ) : ℂ) * e (-(((n * (p.1 + p.2 * j) : ℕ) : ℝ) / ((q * p.2 : ℕ) : ℝ))) =
        if Nat.Coprime r q then
          (localSingSeries q n : ℂ) * ((((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n)
        else 0 := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrQ : r ≤ Q := (Finset.mem_Icc.mp hr).2
      split_ifs with hcop
      · obtain ⟨q', hcop_q', _, _⟩ := comb_sing_series_factor hq2 hr1 hcop.symm (Nat.coprime_one_left r) n
        -- Actually pick ONE q' independent of c!
        haveI : NeZero r := ⟨by omega⟩
        have hu_qr : IsUnit (q : ZMod r) := (ZMod.isUnit_iff_coprime q r).mpr hcop.symm
        let q₀' : ℕ := ((hu_qr.unit⁻¹ : (ZMod r)ˣ) : ZMod r).val
        have hcongr_p : ∀ p ∈ CR.filter (fun p => p.2 = r),
            ∑ j ∈ Finset.range q, (((combCoef q p.2 p.1 j) ^ 2 : ℝ) : ℂ) *
              e (-(((n * (p.1 + p.2 * j) : ℕ) : ℝ) / ((q * p.2 : ℕ) : ℝ))) =
            (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) *
              (localSingSeries q n : ℂ) * e (-(((n * (p.1 * q₀') : ℕ) : ℝ) / (r : ℝ))) := by
          intro p hp'
          have hpf := Finset.mem_filter.mp hp'
          have hcr := (Finset.mem_filter.mp hpf.1).2.2
          rw [hpf.2] at hcr ⊢
          obtain ⟨q₁', _, hqq₁, hfac⟩ := comb_sing_series_factor hq2 hr1 hcop.symm hcr n
          rw [hfac]
          have hqeq : e (-(((n * (p.1 * q₁') : ℕ) : ℝ) / (r : ℝ))) = e (-(((n * (p.1 * q₀') : ℕ) : ℝ) / (r : ℝ))) := by
            have hqq₀ : (q * q₀') % r = 1 % r := by
              have hZ : ((q * q₀' : ℕ) : ZMod r) = (1 : ZMod r) := by
                push_cast; dsimp only [q₀']; rw [ZMod.natCast_zmod_val]
                have h1 : ((hu_qr.unit : (ZMod r)ˣ) : ZMod r) * ((hu_qr.unit⁻¹ : (ZMod r)ˣ) : ZMod r) = 1 := Units.mul_inv hu_qr.unit
                rwa [hu_qr.unit_spec] at h1
              have h1 := congrArg ZMod.val hZ
              have hv1 : (1 : ZMod r).val = 1 % r := by rw [← Nat.cast_one, ZMod.val_natCast]
              rw [ZMod.val_natCast, hv1] at h1; exact h1
            have hmod : q₁' % r = q₀' % r := by
              have hZ : (q : ZMod r) * (q₁' : ZMod r) = (q : ZMod r) * (q₀' : ZMod r) := by
                have h1 : ((q * q₁' : ℕ) : ZMod r) = ((q * q₀' : ℕ) : ZMod r) :=
                  (ZMod.natCast_eq_natCast_iff' _ _ r).mpr (hqq₁.trans hqq₀.symm)
                simpa using h1
              have h2 : (q₁' : ZMod r) = (q₀' : ZMod r) := hu_qr.mul_left_cancel hZ
              exact (ZMod.natCast_eq_natCast_iff' _ _ r).mp h2
            have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
            set t : ℤ := ((q₁' / r : ℕ) : ℤ) - ((q₀' / r : ℕ) : ℤ)
            have ht : (q₁' : ℤ) - (q₀' : ℤ) = (r : ℤ) * t := by
              have h1 : (q₁' : ℤ) = ((q₁' % r : ℕ) : ℤ) + (r : ℤ) * ((q₁' / r : ℕ) : ℤ) := by
                exact_mod_cast (Nat.mod_add_div q₁' r).symm
              have h2 : (q₀' : ℤ) = ((q₀' % r : ℕ) : ℤ) + (r : ℤ) * ((q₀' / r : ℕ) : ℤ) := by
                exact_mod_cast (Nat.mod_add_div q₀' r).symm
              dsimp only [t]; rw [h1, h2, hmod]; ring
            set sh : ℤ := -(((n * p.1 : ℕ) : ℤ) * t)
            have harg : -(((n * (p.1 * q₁') : ℕ) : ℝ) / (r : ℝ)) =
                -(((n * (p.1 * q₀') : ℕ) : ℝ) / (r : ℝ)) + (sh : ℝ) := by
              have htR : (q₁' : ℝ) - (q₀' : ℝ) = (r : ℝ) * (t : ℝ) := by exact_mod_cast ht
              dsimp only [sh]
              rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
              field_simp [hrR]
              linear_combination -((n : ℝ) * (p.1 : ℝ)) * htR
            rw [harg, e_periodic]
          rw [hqeq]; ring
        rw [Finset.sum_congr rfl hcongr_p, ← Finset.mul_sum]
        have hsum_e : ∑ p ∈ CR.filter (fun p => p.2 = r), e (-(((n * (p.1 * q₀') : ℕ) : ℝ) / (r : ℝ))) =
            ramanujanSum r n := by
          rw [ramanujanSum_eq_ofReal_re hr1 n, ← Complex.conj_ofReal, ← ramanujanSum_eq_ofReal_re hr1 n]
          unfold ramanujanSum; rw [map_sum]
          have hcop_q₀ : Nat.Coprime q₀' r := by
            refine (ZMod.isUnit_iff_coprime q₀' r).mp ?_
            dsimp only [q₀']; rw [ZMod.natCast_zmod_val]; exact (hu_qr.unit⁻¹).isUnit
          let uq₀ : (ZMod r)ˣ := ZMod.unitOfCoprime q₀' hcop_q₀
          refine Finset.sum_bij (fun p _ => if (p.1 * q₀') % r = 0 then r else (p.1 * q₀') % r)
            (fun p hp' => ?_) (fun a ha b hb hab => ?_) (fun b hb => ?_) (fun p _ => ?_)
          · have hpf := Finset.mem_filter.mp hp'
            have hcr := (Finset.mem_filter.mp hpf.1).2.2
            rw [hpf.2] at hcr
            have hcop_prod : Nat.Coprime (p.1 * q₀') r := hcr.mul_left hcop_q₀
            have hcop_mod : Nat.Coprime ((p.1 * q₀') % r) r := by
              unfold Nat.Coprime
              rw [← Nat.gcd_rec, Nat.gcd_comm]
              exact hcop_prod
            split_ifs with h0
            · rw [h0] at hcop_mod
              have hr_eq : r = 1 := (Nat.coprime_zero_left r).mp hcop_mod
              rw [hr_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, Nat.coprime_one_left 1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, (Nat.mod_lt _ hr1).le⟩, hcop_mod⟩
          · have haf := Finset.mem_filter.mp ha
            have hbf := Finset.mem_filter.mp hb
            have haI := (Finset.mem_filter.mp haf.1).2.1
            have hbI := (Finset.mem_filter.mp hbf.1).2.1
            rw [haf.2] at haI; rw [hbf.2] at hbI
            have hmod_eq : (a.1 * q₀') % r = (b.1 * q₀') % r := by
              have hlt1 := Nat.mod_lt (a.1 * q₀') hr1
              have hlt2 := Nat.mod_lt (b.1 * q₀') hr1
              split_ifs at hab <;> omega
            have hZ : (a.1 : ZMod r) * (q₀' : ZMod r) = (b.1 : ZMod r) * (q₀' : ZMod r) := by
              have := (ZMod.natCast_eq_natCast_iff' (a.1 * q₀') (b.1 * q₀') r).mpr hmod_eq
              simpa using this
            have ha1 : (a.1 : ZMod r) = (b.1 : ZMod r) :=
              ((ZMod.isUnit_iff_coprime q₀' r).mpr hcop_q₀).mul_right_cancel hZ
            have hval := congrArg ZMod.val ha1
            rw [ZMod.val_natCast_of_lt haI, ZMod.val_natCast_of_lt hbI] at hval
            exact Prod.ext hval (haf.2.trans hbf.2.symm)
          · have hbf := Finset.mem_filter.mp hb
            have hbI := Finset.mem_Icc.mp hbf.1
            let cZ : ZMod r := (b : ZMod r) * (uq₀⁻¹ : (ZMod r)ˣ)
            have hc_cop : Nat.Coprime cZ.val r := by
              refine (ZMod.isUnit_iff_coprime cZ.val r).mp ?_
              rw [ZMod.natCast_zmod_val]; exact ((ZMod.isUnit_iff_coprime b r).mpr hbf.2).mul (uq₀⁻¹).isUnit
            have hclt : cZ.val < r := ZMod.val_lt cZ
            refine ⟨(cZ.val, r), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_range.mpr (by omega), hr⟩, hclt, hc_cop⟩, rfl⟩, ?_⟩
            have hprodZ : ((cZ.val * q₀' : ℕ) : ZMod r) = (b : ZMod r) := by
              push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [cZ]
              have hq₀_eq : (q₀' : ZMod r) = (uq₀ : (ZMod r)ˣ) := by simp [uq₀]
              rw [hq₀_eq, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
            have hval := congrArg ZMod.val hprodZ
            rw [ZMod.val_natCast] at hval
            by_cases hbr : b = r
            · subst hbr; rw [ZMod.natCast_self, ZMod.val_zero] at hval; simp [hval]
            · rw [ZMod.val_natCast_of_lt (by omega)] at hval
              rw [hval, if_neg (by omega)]
          · rw [← e_neg]
            have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
            set A : ℕ := p.1 * q₀'
            have hdiv : (A : ℝ) = ((A % r : ℕ) : ℝ) + (r : ℝ) * ((A / r : ℕ) : ℝ) := by
              exact_mod_cast (Nat.mod_add_div A r).symm
            split_ifs with h0
            · set sh : ℤ := (n : ℤ) - ((n * (A / r) : ℕ) : ℤ)
              have harg : -(((n * A : ℕ) : ℝ) / (r : ℝ)) =
                  -(((r * n : ℕ) : ℝ) / (r : ℝ)) + (sh : ℝ) := by
                dsimp only [sh]
                rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Nat.cast_mul n A, hdiv, h0,
                  Nat.cast_zero, zero_add, Nat.cast_mul r n, Nat.cast_mul n (A / r)]
                field_simp [hrR]; ring
              rw [harg, e_periodic]
            · set sh : ℤ := -((n * (A / r) : ℕ) : ℤ)
              have harg : -(((n * A : ℕ) : ℝ) / (r : ℝ)) =
                  -((((A % r) * n : ℕ) : ℝ) / (r : ℝ)) + (sh : ℝ) := by
                dsimp only [sh]
                rw [Int.cast_neg, Int.cast_natCast, Nat.cast_mul n A, hdiv, Nat.cast_mul (A % r) n, Nat.cast_mul n (A / r)]
                field_simp [hrR]; ring
              rw [harg, e_periodic]
        rw [hsum_e]; ring
      · refine Finset.sum_eq_zero fun p hp' => Finset.sum_eq_zero fun j _ => ?_
        have hpf := Finset.mem_filter.mp hp'
        have hcr := (Finset.mem_filter.mp hpf.1).2.2
        rw [hpf.2] at hcr ⊢
        rw [combCoef_eq_zero_of_not_coprime hq1 hr1 hcr (fun hc => hcop hc.symm) j, zero_pow two_ne_zero]; simp
    rw [Finset.sum_congr rfl hinner_r, ← Finset.sum_filter, ← Finset.mul_sum]
  -- Bound the real part of the main sum: ≥ localSingSeries q n * (1/2) * (1/10000) * X!
  have hmain_ge : localSingSeries q n * ((1 / 20000 : ℝ) * (X : ℝ)) ≤
      (((fareyArcs Q).map fun t =>
        (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * I_full).sum).re := by
    rw [hmain_eq]
    have hsing_real : (∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q),
          (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n) =
        (((∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q),
          (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n).re : ℝ) : ℂ) := by
      rw [Complex.re_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      rw [ramanujanSum_eq_ofReal_re hr1 n, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hI_real : I_full = (I_full.re : ℂ) := by rw [hI_full_val, Complex.ofReal_re]
    rw [hsing_real, hI_real, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hcs := coprime_singular_series_ge_half hq_even hn_even hQ1
    have hprod : (1 / 2 : ℝ) * ((1 / 10000 : ℝ) * (X : ℝ)) ≤
        (∑ r ∈ (Finset.Icc 1 Q).filter (fun r => Nat.Coprime r q),
          (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2 : ℝ) : ℂ) * ramanujanSum r n).re * I_full.re :=
      mul_le_mul hcs hI_full_ge (by positivity) (by linarith)
    calc localSingSeries q n * ((1 / 20000 : ℝ) * (X : ℝ))
        = localSingSeries q n * ((1 / 2 : ℝ) * ((1 / 10000 : ℝ) * (X : ℝ))) := by ring
      _ ≤ localSingSeries q n * (_ * I_full.re) := mul_le_mul_of_nonneg_left hprod (by linarith)
      _ = _ := by ring
  -- Bound the tail sum norm with `localSingSeries q n` factored out!
  have htail_norm :
      ‖((fareyArcs Q).map fun t =>
        (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * (I_arc t - I_full)).sum‖ ≤
      localSingSeries q n * ((1 / 100000 : ℝ) * (X : ℝ)) := by
    -- Triangle inequality over the list:
    have hlist_norm : ∀ (L : List (ℕ × ℕ × ℝ × ℝ)) (f : ℕ × ℕ × ℝ × ℝ → ℂ),
        ‖(L.map f).sum‖ ≤ (L.map fun t => ‖f t‖).sum := by
      intro L f; induction L with
      | nil => simp
      | cons t ts ih => simp only [List.map_cons, List.sum_cons]; exact (norm_add_le _ _).trans (add_le_add le_rfl ih)
    refine (hlist_norm _ _).trans ?_
    have hterm_le : ∀ t ∈ fareyArcs Q,
        ‖(∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * (I_arc t - I_full)‖ ≤
        localSingSeries q n *
          (((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2) *
            (40 * ((q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2)) := by
      intro t ht
      have hv := hp.valid t ht
      rw [norm_mul]
      by_cases hcop : Nat.Coprime q t.2.1
      · obtain ⟨q', _, _, hfac⟩ := comb_sing_series_factor hq2 hv.1 hcop hv.2.2.2.1 n
        rw [hfac, norm_mul, norm_mul, norm_e, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith)]
        have h1 := mul_le_mul_of_nonneg_left (htail_bd t ht) (by positivity : (0 : ℝ) ≤
          ((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2) * localSingSeries q n)
        linarith
      · have hz : ∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
            e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ))) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [combCoef_eq_zero_of_not_coprime hq1 hv.1 hv.2.2.2.1 hcop j, zero_pow two_ne_zero]; simp
        rw [hz, norm_zero, zero_mul]; positivity
    have hsum_le : ((fareyArcs Q).map fun t => ‖(∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * (I_arc t - I_full)‖).sum ≤
        ((fareyArcs Q).map fun t => localSingSeries q n *
          (((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2) *
            (40 * ((q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2))).sum := by
      have haux : ∀ (L : List (ℕ × ℕ × ℝ × ℝ)) (f g : ℕ × ℕ × ℝ × ℝ → ℝ),
          (∀ t ∈ L, f t ≤ g t) → (L.map f).sum ≤ (L.map g).sum := by
        intro L f g hle; induction L with
        | nil => simp
        | cons t ts ih => simp only [List.map_cons, List.sum_cons]; linarith [hle t List.mem_cons_self, ih fun u hu => hle u (List.mem_cons_of_mem _ hu)]
      exact haux (fareyArcs Q) _ _ hterm_le
    refine hsum_le.trans ?_
    have hmap : ((fareyArcs Q).map fun t => localSingSeries q n *
          (((ArithmeticFunction.moebius t.2.1 : ℝ) ^ 2 / (Nat.totient t.2.1 : ℝ) ^ 2) *
            (40 * ((q : ℝ) * (t.2.1 : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2))) =
        (((fareyArcs Q).map fun t => (t.1, t.2.1)).map fun p => localSingSeries q n *
          (((ArithmeticFunction.moebius p.2 : ℝ) ^ 2 / (Nat.totient p.2 : ℝ) ^ 2) *
            (40 * ((q : ℝ) * (p.2 : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2))) := by
      rw [List.map_map]; rfl
    have htoF : ((fareyArcs Q).map fun t => (t.1, t.2.1)).toFinset = CR := by
      ext ⟨c, r⟩
      simp only [List.mem_toFinset, CR, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, hp.mem_cr]
      constructor
      · rintro ⟨hr1, hrQ, hcr, hcop⟩; exact ⟨⟨by omega, ⟨hr1, hrQ⟩⟩, hcr, hcop⟩
      · rintro ⟨⟨_, hr1, hrQ⟩, hcr, hcop⟩; exact ⟨hr1, hrQ, hcr, hcop⟩
    rw [hmap, ← List.sum_toFinset _ hp.nodup_cr, htoF, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.Icc 1 Q) (fun p hp' =>
      (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).2)]
    have hinner_r : ∀ r ∈ Finset.Icc 1 Q,
        ∑ p ∈ CR.filter (fun p => p.2 = r),
          (((ArithmeticFunction.moebius p.2 : ℝ) ^ 2 / (Nat.totient p.2 : ℝ) ^ 2) *
            (40 * ((q : ℝ) * (p.2 : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2)) ≤
        (40 * (q : ℝ) ^ 3 * (Q : ℝ) ^ 5 / (X : ℝ) ^ 2) *
          (((ArithmeticFunction.moebius r : ℝ) ^ 2) * (r : ℝ) / (Nat.totient r : ℝ)) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrQ : r ≤ Q := (Finset.mem_Icc.mp hr).2
      have hcongr : ∀ p ∈ CR.filter (fun p => p.2 = r),
          (((ArithmeticFunction.moebius p.2 : ℝ) ^ 2 / (Nat.totient p.2 : ℝ) ^ 2) *
            (40 * ((q : ℝ) * (p.2 : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2)) =
          (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2) *
            (40 * ((q : ℝ) * (r : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2)) := fun p hp' => by
        rw [(Finset.mem_filter.mp hp').2]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
      have hcard : (CR.filter (fun p => p.2 = r)).card = Nat.totient r := by
        rw [Nat.totient_eq_card_coprime]
        refine Finset.card_bij (fun p _ => p.1) (fun p hp' => ?_) (fun a ha b hb hab => ?_) (fun c hc => ?_)
        · have hpf := Finset.mem_filter.mp hp'
          have hpC := (Finset.mem_filter.mp hpf.1).2; rw [hpf.2] at hpC
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpC.1, hpC.2.symm⟩
        · exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        · have hcf := Finset.mem_filter.mp hc
          have hcr := Finset.mem_range.mp hcf.1
          exact ⟨(c, r), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), hr⟩, hcr, hcf.2.symm⟩, rfl⟩, rfl⟩
      rw [hcard]
      have htot_ne : (Nat.totient r : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr1).ne'
      have hr_le_Q : (r : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg r) (by exact_mod_cast hrQ) 2
      have heq : (Nat.totient r : ℝ) * (((ArithmeticFunction.moebius r : ℝ) ^ 2 / (Nat.totient r : ℝ) ^ 2) *
          (40 * ((q : ℝ) * (r : ℝ) * (Q : ℝ)) ^ 3 / (X : ℝ) ^ 2)) =
          (40 * (q : ℝ) ^ 3 * (Q : ℝ) ^ 3 * (r : ℝ) ^ 2 / (X : ℝ) ^ 2) *
            (((ArithmeticFunction.moebius r : ℝ) ^ 2) * (r : ℝ) / (Nat.totient r : ℝ)) := by
        field_simp [htot_ne, hXpos.ne']
      rw [heq]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have hnn : 0 ≤ 40 * (q : ℝ) ^ 3 * (Q : ℝ) ^ 3 := by positivity
      nlinarith only [hr_le_Q, hnn]
    refine (Finset.sum_le_sum hinner_r).trans ?_
    rw [← Finset.mul_sum]
    have hsum_r := sum_mu_sq_mul_self_div_totient_le Q
    have hqQ2 : (q : ℝ) * (Q : ℝ) ^ 2 ≤ (X : ℝ) / 32000 := by
      have h1 : 2000 * (q : ℝ) * (H : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2000
      nlinarith only [hQsq_le, h1, hqpos]
    calc (40 * (q : ℝ) ^ 3 * (Q : ℝ) ^ 5 / (X : ℝ) ^ 2) *
          ∑ r ∈ Finset.Icc 1 Q, ((ArithmeticFunction.moebius r : ℝ) ^ 2) * (r : ℝ) / (Nat.totient r : ℝ)
        ≤ (40 * (q : ℝ) ^ 3 * (Q : ℝ) ^ 5 / (X : ℝ) ^ 2) * (3 * (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_r (by positivity)
      _ = 120 * ((q : ℝ) * (Q : ℝ) ^ 2) ^ 3 / (X : ℝ) ^ 2 := by ring
      _ ≤ 120 * ((X : ℝ) / 32000) ^ 3 / (X : ℝ) ^ 2 := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hqQ2 3) (by norm_num)) (sq_nonneg _)
      _ = (120 / 32000 ^ 3 : ℝ) * (X : ℝ) := by field_simp [hXpos.ne']
      _ ≤ (1 / 100000 : ℝ) * (X : ℝ) := by nlinarith only [hXpos]
  have hre_ge_neg : -(localSingSeries q n * ((1 / 100000 : ℝ) * (X : ℝ))) ≤
      (((fareyArcs Q).map fun t =>
        (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * (I_arc t - I_full)).sum).re := by
    have h1 := Complex.abs_re_le_norm (((fareyArcs Q).map fun t =>
        (∑ j ∈ Finset.range q, (((combCoef q t.2.1 t.1 j) ^ 2 : ℝ) : ℂ) *
          e (-(((n * (t.1 + t.2.1 * j) : ℕ) : ℝ) / ((q * t.2.1 : ℕ) : ℝ)))) * (I_arc t - I_full)).sum)
    have h2 := (neg_le_abs _).trans (h1.trans htail_norm)
    linarith
  have hnet : localSingSeries q n * ((1 / 40000 : ℝ) * (X : ℝ)) ≤
      localSingSeries q n * ((1 / 20000 : ℝ) * (X : ℝ)) - localSingSeries q n * ((1 / 100000 : ℝ) * (X : ℝ)) := by
    have hnn : 0 ≤ localSingSeries q n * (X : ℝ) := by nlinarith only [hLSS_ge, hXpos]
    linarith
  have hfinal : (1 / 40000 : ℝ) * (X : ℝ) ≤ localSingSeries q n * ((1 / 40000 : ℝ) * (X : ℝ)) := by
    nlinarith only [hLSS_ge, hXpos]
  linarith

end SingleN2sMain
