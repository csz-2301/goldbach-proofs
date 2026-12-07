import Mathlib
import Conjectures.Goldbach.SingleNGallagherMajorArcGrh
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2
import Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.WeylFourth
import Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.FourthRootSieveL2
import Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.MajorArcMainAndRepl

/-!
# Positive density of Goldbach shifts `N - 2 m^4` for `m ≤ (log N)^(8 + ε)` under GRH

Combines the Gallagher major-arc L2 bound under GRH, three-step fourth-power
Weyl differencing on minor arcs, the fourth-power major-arc singular series
lower bound, and the Selberg upper sieve L2 moment to prove positive density
of shifts `m ∈ [1, ⌊(log N)^(8 + ε)⌋]` with `N = p₁ + p₂ + 2 m^4`.
-/

namespace Conjectures.Goldbach.SingleNFourthPowerShiftEightGrhAux

open scoped BigOperators
open Complex Finset Filter Topology MeasureTheory
open Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux
open Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.WeylFourth
open Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.FourthRootSieveL2
open Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.MajorArcMainAndRepl

noncomputable section

/-- Exact statement type of `Conjectures.Goldbach.SingleNGallagherMajorArcGrh`. -/
def GallagherMajorArcGrhProp : Prop :=
  (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
  ∀ W : ℝ → ℝ, (∀ j : ℕ, ContDiff ℝ j W) → (∀ x : ℝ, 0 ≤ W x) →
    Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5) →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ (N q : ℕ) (Δ : ℝ), N₀ ≤ N → 1 ≤ q → q ^ 4 ≤ N →
        1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) →
        let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
        let P : ℝ → ℂ := fun α =>
          Finset.sum (Finset.Icc 1 N) (fun n =>
            ((W ((n : ℝ) / (N : ℝ)) * (if Nat.Prime n then Real.log (n : ℝ) else 0) : ℝ) : ℂ) *
              e ((n : ℝ) * α))
        let M_arc : ℝ → ℂ := fun β =>
          ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
            Finset.sum (Finset.Icc 1 N) (fun n => (W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β))
        intervalIntegral (fun β : ℝ =>
          Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) (fun a =>
            ‖P ((a : ℝ) / (q : ℝ) + β) - M_arc β‖ ^ 2)) (-Δ) Δ MeasureTheory.volume ≤
          C * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2

/-! ## Section 1: Circle identity and 3-way decomposition -/

lemma circle_identity_fourth (N M : ℕ) (hMN : 2 * M ^ 4 < N) :
    (intervalIntegral (fun α : ℝ => P_sum W_fn N α ^ 2 * F4 M α * e (-(N : ℝ) * α)) 0 1 volume).re =
      ∑ m ∈ Finset.Icc 1 M, R_W_fn W_fn N (N - 2 * m ^ 4) := by
  let a : ℕ → ℝ := fun n => W_fn ((n : ℝ) / (N : ℝ)) * θw n
  have hhexp' : ∀ α : ℝ,
      P_sum W_fn N α ^ 2 * F4 M α * e (-(N : ℝ) * α) =
      ∑ m ∈ Finset.Icc 1 M, ∑ n1 ∈ Finset.Icc 1 N, ∑ n2 ∈ Finset.Icc 1 N,
        ((a n1 * a n2 : ℝ) : ℂ) *
          e (((((n1 : ℤ) + (n2 : ℤ) + 2 * (m : ℤ) ^ 4 - (N : ℤ)) : ℤ) : ℝ) * α) := by
    intro α
    unfold P_sum F4
    rw [sq]
    have hP2 : (∑ n1 ∈ Finset.Icc 1 N, (a n1 : ℂ) * e ((n1 : ℝ) * α)) *
        (∑ n2 ∈ Finset.Icc 1 N, (a n2 : ℂ) * e ((n2 : ℝ) * α)) =
        ∑ n1 ∈ Finset.Icc 1 N, ∑ n2 ∈ Finset.Icc 1 N,
          ((a n1 * a n2 : ℝ) : ℂ) * (e ((n1 : ℝ) * α) * e ((n2 : ℝ) * α)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n2 _ => by push_cast; ring
    change ((∑ n1 ∈ Finset.Icc 1 N, (a n1 : ℂ) * e ((n1 : ℝ) * α)) *
        (∑ n2 ∈ Finset.Icc 1 N, (a n2 : ℂ) * e ((n2 : ℝ) * α))) *
        (∑ m ∈ Finset.Icc 1 M, e (2 * (m : ℝ) ^ 4 * α)) * e (-(N : ℝ) * α) = _
    rw [hP2, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n1 _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n2 _ => ?_
    have hphase : (n1 : ℝ) * α + (n2 : ℝ) * α + 2 * (m : ℝ) ^ 4 * α + -(N : ℝ) * α =
        (((((n1 : ℤ) + (n2 : ℤ) + 2 * (m : ℤ) ^ 4 - (N : ℤ)) : ℤ) : ℝ)) * α := by
      push_cast; ring
    calc ((a n1 * a n2 : ℝ) : ℂ) * (e ((n1 : ℝ) * α) * e ((n2 : ℝ) * α)) *
          e (2 * (m : ℝ) ^ 4 * α) * e (-(N : ℝ) * α)
        = ((a n1 * a n2 : ℝ) : ℂ) *
            (e ((n1 : ℝ) * α) * e ((n2 : ℝ) * α) * e (2 * (m : ℝ) ^ 4 * α) * e (-(N : ℝ) * α)) := by ring
      _ = _ := by rw [← e_add, ← e_add, ← e_add, hphase]
  have hint_eq : intervalIntegral (fun α : ℝ => P_sum W_fn N α ^ 2 * F4 M α * e (-(N : ℝ) * α)) 0 1 volume =
      ((∑ m ∈ Finset.Icc 1 M, R_W_fn W_fn N (N - 2 * m ^ 4) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_congr fun α _ => hhexp' α, integral_finset_sum_complex]
    · rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
      have h2m4 : 2 * m ^ 4 < N :=
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hmM 4)).trans_lt hMN
      set v := N - 2 * m ^ 4
      rw [integral_finset_sum_complex]
      · have hinner : ∀ n1 ∈ Finset.Icc 1 N,
            intervalIntegral (fun α : ℝ => ∑ n2 ∈ Finset.Icc 1 N,
              ((a n1 * a n2 : ℝ) : ℂ) *
                e (((((n1 : ℤ) + (n2 : ℤ) + 2 * (m : ℤ) ^ 4 - (N : ℤ)) : ℤ) : ℝ) * α)) 0 1 volume =
            if n1 < v then ((a n1 * a (v - n1) : ℝ) : ℂ) else 0 := by
          intro n1 hn1
          obtain ⟨hn1a, hn1b⟩ := Finset.mem_Icc.mp hn1
          rw [integral_finset_sum_complex]
          · have hterm : ∀ n2 ∈ Finset.Icc 1 N,
                intervalIntegral (fun α : ℝ =>
                  ((a n1 * a n2 : ℝ) : ℂ) *
                    e (((((n1 : ℤ) + (n2 : ℤ) + 2 * (m : ℤ) ^ 4 - (N : ℤ)) : ℤ) : ℝ) * α)) 0 1 volume =
                if n2 = v - n1 ∧ n1 < v then ((a n1 * a n2 : ℝ) : ℂ) else 0 := by
              intro n2 hn2
              obtain ⟨hn2a, _⟩ := Finset.mem_Icc.mp hn2
              rw [intervalIntegral.integral_const_mul, integral_e_int_01]
              have hiff : (n1 : ℤ) + (n2 : ℤ) + 2 * (m : ℤ) ^ 4 - (N : ℤ) = 0 ↔ n2 = v - n1 ∧ n1 < v := by
                have hm4Z : (2 * (m : ℤ) ^ 4) = ((2 * m ^ 4 : ℕ) : ℤ) := by push_cast; rfl
                rw [hm4Z]; dsimp only [v]; omega
              by_cases hcond : n2 = v - n1 ∧ n1 < v
              · rw [if_pos (hiff.mpr hcond), if_pos hcond, mul_one]
              · rw [if_neg (mt hiff.mp hcond), if_neg hcond, mul_zero]
            rw [Finset.sum_congr rfl hterm]
            by_cases hlt : n1 < v
            · have hmem : v - n1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              have hsimp : ∑ n2 ∈ Finset.Icc 1 N, (if n2 = v - n1 ∧ n1 < v then ((a n1 * a n2 : ℝ) : ℂ) else 0) =
                  ∑ n2 ∈ Finset.Icc 1 N, if n2 = v - n1 then ((a n1 * a n2 : ℝ) : ℂ) else 0 :=
                Finset.sum_congr rfl fun _ _ => by simp [hlt]
              rw [hsimp, Finset.sum_ite_eq' (Finset.Icc 1 N) (v - n1), if_pos hmem, if_pos hlt]
            · rw [if_neg hlt]
              exact Finset.sum_eq_zero fun _ _ => by simp [hlt]
          · intro n2 _
            exact (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
        rw [Finset.sum_congr rfl hinner]
        have hsum_filt : ∑ n1 ∈ Finset.Icc 1 N, (if n1 < v then ((a n1 * a (v - n1) : ℝ) : ℂ) else 0) =
            ∑ n1 ∈ Finset.Icc 1 (v - 1), ((a n1 * a (v - n1) : ℝ) : ℂ) := by
          rw [← Finset.sum_filter]
          congr 1; ext n1; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [hsum_filt]
        unfold R_W_fn
        rw [Complex.ofReal_sum]
        have hsub : Finset.Icc 1 (v - 1) ⊆ Finset.range (v + 1) := by
          intro p hp; rw [Finset.mem_Icc] at hp; rw [Finset.mem_range]; omega
        refine Finset.sum_subset hsub fun p hp hnot => ?_
        have hp_le : p ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        have hcases : p = 0 ∨ p = v := by
          rw [Finset.mem_Icc] at hnot; omega
        rcases hcases with rfl | rfl
        · simp [a, W_fn_zero]
        · simp [a, W_fn_zero]
      · intro n1 _
        exact (continuous_sum_complex _ fun n2 _ =>
          continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    · intro m _
      exact (continuous_sum_complex _ fun n1 _ => continuous_sum_complex _ fun n2 _ =>
        continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [hint_eq, Complex.ofReal_re]

lemma circle_split_three_fourth {N M R₀ Q : ℕ} (hR₀ : 1 ≤ R₀) (h2RQ : 2 * R₀ < Q) :
    let majorSet : Set ℝ := ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2
    let minorSet : Set ℝ := Set.Icc (-arcRad Q 1) (1 - arcRad Q 1) \ majorSet
    intervalIntegral (fun α : ℝ => P_sum W_fn N α ^ 2 * F4 M α * e (-(N : ℝ) * α)) 0 1 volume =
      (∑ q ∈ Finset.Icc 1 R₀, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        intervalIntegral (fun β : ℝ =>
          M_arc_fn W_fn N q β ^ 2 * F4 M ((a : ℝ) / (q : ℝ) + β) *
            e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
          (-arcRad Q q) (arcRad Q q) volume) +
      (∑ q ∈ Finset.Icc 1 R₀, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        intervalIntegral (fun β : ℝ =>
          (P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
            F4 M ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
          (-arcRad Q q) (arcRad Q q) volume) +
      ∫ α in minorSet, P_sum W_fn N α ^ 2 * F4 M α * e (-(N : ℝ) * α) := by
  intro majorSet minorSet
  let F : ℝ → ℂ := fun α => P_sum W_fn N α ^ 2 * F4 M α * e (-(N : ℝ) * α)
  have hFcont : Continuous F :=
    (((P_sum_continuous W_fn N).pow 2).mul (F4_continuous M)).mul
      (continuous_e.comp (continuous_const.mul continuous_id))
  have hFper : Function.Periodic F 1 := by
    intro α
    dsimp only [F]
    rw [P_sum_periodic W_fn N α, F4_periodic M α]
    have he : -(N : ℝ) * (α + 1) = -(N : ℝ) * α + ((-(N : ℤ) : ℤ) : ℝ) := by
      rw [Int.cast_neg, Int.cast_natCast]; ring
    rw [he, e_add, e_int, mul_one]
  rw [major_minor_integral_split_fourth hR₀ h2RQ F hFcont hFper]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc1 : Continuous (fun β : ℝ =>
      M_arc_fn W_fn N q β ^ 2 * F4 M ((a : ℝ) / (q : ℝ) + β) *
        e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))) :=
    (((M_arc_continuous W_fn N q).pow 2).mul
      ((F4_continuous M).comp (continuous_const.add continuous_id))).mul
      (continuous_e.comp (continuous_const.mul (continuous_const.add continuous_id)))
  have hc2 : Continuous (fun β : ℝ =>
      (P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
        F4 M ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))) :=
    ((((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)).pow 2 |>.sub
      ((M_arc_continuous W_fn N q).pow 2)).mul
      ((F4_continuous M).comp (continuous_const.add continuous_id))).mul
      (continuous_e.comp (continuous_const.mul (continuous_const.add continuous_id)))
  rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun β _ => ?_
  dsimp only [F]; ring

lemma minor_integral_bound_fourth {N M R₀ Q : ℕ} {B : ℝ} (hN : 2 ≤ N) (hB : 0 ≤ B)
    (hF4_bound : ∀ α ∈ Set.Icc (-arcRad Q 1) (1 - arcRad Q 1) \ ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2,
      ‖F4 M α‖ ≤ B) :
    ‖∫ α in Set.Icc (-arcRad Q 1) (1 - arcRad Q 1) \ ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2,
      P_sum W_fn N α ^ 2 * F4 M α * e (-(N : ℝ) * α)‖ ≤
      B * (2 * (N : ℝ) * Real.log (N : ℝ)) := by
  set minorSet : Set ℝ := Set.Icc (-arcRad Q 1) (1 - arcRad Q 1) \ ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2
  have hPcont_sq : Continuous (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) :=
    (continuous_norm.comp (P_sum_continuous W_fn N)).pow 2
  have hPper_sq : Function.Periodic (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) 1 := fun α => by
    simp [P_sum_periodic W_fn N α]
  have hFcont : Continuous (fun α : ℝ => ‖P_sum W_fn N α ^ 2 * F4 M α * e (-(N : ℝ) * α)‖) :=
    continuous_norm.comp ((((P_sum_continuous W_fn N).pow 2).mul (F4_continuous M)).mul
      (continuous_e.comp (continuous_const.mul continuous_id)))
  have hint_P_base : IntegrableOn (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2)
      (Set.Icc (-arcRad Q 1) (1 - arcRad Q 1)) volume := hPcont_sq.integrableOn_Icc
  have hint_F_min : IntegrableOn (fun α : ℝ => ‖P_sum W_fn N α ^ 2 * F4 M α * e (-(N : ℝ) * α)‖)
      minorSet volume := hFcont.integrableOn_Icc.mono_set Set.sdiff_subset
  have hint_BP_min : IntegrableOn (fun α : ℝ => B * ‖P_sum W_fn N α‖ ^ 2) minorSet volume :=
    (hint_P_base.mono_set Set.sdiff_subset).const_mul B
  have hmin_meas : MeasurableSet minorSet :=
    measurableSet_Icc.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc)
  calc ‖∫ α in minorSet, P_sum W_fn N α ^ 2 * F4 M α * e (-(N : ℝ) * α)‖
      ≤ ∫ α in minorSet, ‖P_sum W_fn N α ^ 2 * F4 M α * e (-(N : ℝ) * α)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ α in minorSet, B * ‖P_sum W_fn N α‖ ^ 2 := by
        refine MeasureTheory.setIntegral_mono_on hint_F_min hint_BP_min hmin_meas fun α hα => ?_
        rw [norm_mul, norm_mul, norm_pow, norm_e, mul_one, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hF4_bound α hα) (sq_nonneg _)
    _ = B * ∫ α in minorSet, ‖P_sum W_fn N α‖ ^ 2 := MeasureTheory.integral_const_mul B _
    _ ≤ B * ∫ α in Set.Icc (-arcRad Q 1) (1 - arcRad Q 1), ‖P_sum W_fn N α‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (MeasureTheory.setIntegral_mono_set hint_P_base (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            (Filter.Eventually.of_forall fun _ h => h.1)) hB
    _ = B * intervalIntegral (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) (-arcRad Q 1) (1 - arcRad Q 1) volume := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    _ = B * intervalIntegral (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) 0 1 volume := by
        have h := hPper_sq.intervalIntegral_add_eq (-arcRad Q 1) 0
        have h1 : -arcRad Q 1 + 1 = 1 - arcRad Q 1 := by ring
        rw [h1, zero_add] at h; rw [h]
    _ ≤ B * (2 * (N : ℝ) * Real.log (N : ℝ)) := mul_le_mul_of_nonneg_left (parseval_P_le N hN) hB

/-! ## Section 2: Cauchy-Schwarz positive density -/

lemma cauchy_schwarz_positive_density_fourth {N M : ℕ} {c₀ C₁ C₂ : ℝ}
    (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hM1 : 1 ≤ M) (h2M4 : 2 * M ^ 4 < N)
    (hsum : (c₀ / 2) * ((M : ℝ) * (N : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 M, R_W_fn W_fn N (N - 2 * m ^ 4))
    (S : ℕ → ℝ)
    (hS_bound : ∀ m ∈ Finset.Icc 1 M, 0 ≤ S m ∧ R_W_fn W_fn N (N - 2 * m ^ 4) ≤ C₁ * (N : ℝ) * S m)
    (hS_L2 : ∑ m ∈ Finset.Icc 1 M, (S m) ^ 2 ≤ C₂ * (M : ℝ)) :
    let _ := Classical.propDecidable
    (c₀ ^ 2 / (4 * C₁ ^ 2 * C₂)) * (M : ℝ) ≤
      (((Finset.Icc 1 M).filter (fun m =>
        ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * m ^ 4)).card : ℝ) := by
  classical
  set G := (Finset.Icc 1 M).filter (fun m =>
    ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * m ^ 4)
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hRW_nn : ∀ v : ℕ, 0 ≤ R_W_fn W_fn N v := by
    intro v; unfold R_W_fn θw
    refine Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (W_fn_nonneg _) ?_) (mul_nonneg (W_fn_nonneg _) ?_)
    · split_ifs with hp
      · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
      · exact le_rfl
    · split_ifs with hq
      · exact Real.log_nonneg (by exact_mod_cast hq.one_le)
      · exact le_rfl
  have hzero_out : ∀ m ∈ Finset.Icc 1 M, m ∉ G → R_W_fn W_fn N (N - 2 * m ^ 4) = 0 := by
    intro m hm hnot
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    have h2m4 : 2 * m ^ 4 < N := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hmM 4)).trans_lt h2M4
    unfold R_W_fn θw
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpv : p ≤ N - 2 * m ^ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    by_cases hpP : Nat.Prime p
    · by_cases hqP : Nat.Prime (N - 2 * m ^ 4 - p)
      · exfalso
        apply hnot
        exact Finset.mem_filter.mpr ⟨hm, ⟨p, N - 2 * m ^ 4 - p, hpP, hqP, by omega⟩⟩
      · simp [hqP]
    · simp [hpP]
  have hsumG : ∑ m ∈ Finset.Icc 1 M, R_W_fn W_fn N (N - 2 * m ^ 4) =
      ∑ m ∈ G, R_W_fn W_fn N (N - 2 * m ^ 4) :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot => hzero_out m hm hnot).symm
  have hL2_G : ∑ m ∈ G, (R_W_fn W_fn N (N - 2 * m ^ 4)) ^ 2 ≤ C₁ ^ 2 * (N : ℝ) ^ 2 * (C₂ * (M : ℝ)) := by
    calc ∑ m ∈ G, (R_W_fn W_fn N (N - 2 * m ^ 4)) ^ 2
        ≤ ∑ m ∈ Finset.Icc 1 M, (R_W_fn W_fn N (N - 2 * m ^ 4)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      _ ≤ ∑ m ∈ Finset.Icc 1 M, (C₁ * (N : ℝ) * S m) ^ 2 :=
          Finset.sum_le_sum fun m hm =>
            pow_le_pow_left₀ (hRW_nn _) (hS_bound m hm).2 2
      _ = C₁ ^ 2 * (N : ℝ) ^ 2 * ∑ m ∈ Finset.Icc 1 M, (S m) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ C₁ ^ 2 * (N : ℝ) ^ 2 * (C₂ * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hS_L2 (by positivity)
  have hcs := sq_sum_le_card_mul_sum_sq G (fun m => R_W_fn W_fn N (N - 2 * m ^ 4))
  have hsq_lo : ((c₀ / 2) * ((M : ℝ) * (N : ℝ))) ^ 2 ≤
      (G.card : ℝ) * (C₁ ^ 2 * (N : ℝ) ^ 2 * (C₂ * (M : ℝ))) := by
    calc ((c₀ / 2) * ((M : ℝ) * (N : ℝ))) ^ 2
        ≤ (∑ m ∈ G, R_W_fn W_fn N (N - 2 * m ^ 4)) ^ 2 := by
          rw [← hsumG]; exact pow_le_pow_left₀ (by positivity) hsum 2
      _ ≤ (G.card : ℝ) * ∑ m ∈ G, (R_W_fn W_fn N (N - 2 * m ^ 4)) ^ 2 := hcs
      _ ≤ (G.card : ℝ) * (C₁ ^ 2 * (N : ℝ) ^ 2 * (C₂ * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left hL2_G (Nat.cast_nonneg _)
  have hden : 0 < 4 * C₁ ^ 2 * C₂ := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have hNM : 0 < (N : ℝ) ^ 2 * (M : ℝ) := by positivity
  nlinarith

/-! ## Section 3: Asymptotic helpers and algebraic error estimates -/

lemma tendsto_log_rpow_div_rpow (a b : ℝ) (hb : 0 < b) :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ a / (N : ℝ) ^ b) atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop a hb).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

lemma combine_three_fourth {a b c : ℂ} {c₀ MN : ℝ}
    (ha : c₀ * MN ≤ a.re) (hb : ‖b‖ ≤ (c₀ / 4) * MN) (hc : ‖c‖ ≤ (c₀ / 4) * MN) :
    (c₀ / 2) * MN ≤ (a + b + c).re := by
  have hb_re : |b.re| ≤ ‖b‖ := Complex.abs_re_le_norm b
  have hc_re : |c.re| ≤ ‖c‖ := Complex.abs_re_le_norm c
  have hb_lo : -((c₀ / 4) * MN) ≤ b.re := by linarith [(abs_le.mp (hb_re.trans hb)).1]
  have hc_lo : -((c₀ / 4) * MN) ≤ c.re := by linarith [(abs_le.mp (hc_re.trans hc)).1]
  rw [Complex.add_re, Complex.add_re]
  linarith

lemma asymptotic_events_fourth {ε C_gal c₀ Kw KW0 KW1 KW2 : ℝ}
    (hε : 0 < ε) (hCgal : 0 < C_gal) (hc₀ : 0 < c₀) (hKw : 0 < Kw)
    (hKW0 : 0 ≤ KW0) (hKW1 : 0 ≤ KW1) (hKW2 : 0 ≤ KW2) :
    ∃ N_ev : ℕ, ∀ N : ℕ, N_ev ≤ N →
      let L : ℝ := Real.log (N : ℝ)
      (100 : ℝ) ≤ L ∧
      (150000 : ℝ) ≤ L ^ (8 + ε / 2) ∧
      (4 : ℝ) ≤ L ^ (ε / 2) ∧
      2 * Real.exp 88 * ((8 + ε / 2) * Real.log L) ^ 16 ≤ (1 / 8 : ℝ) * L ^ (8 + ε) ∧
      192 * C_gal * L ^ (-6 : ℝ) ≤ (c₀ / 4) ^ 2 ∧
      1 + (8 + ε) * Real.log L ≤ L ^ ((1 / 10 : ℝ) * ε) ∧
      2 * Kw * L ^ (-(1 / 4 : ℝ) * ε) ≤ (c₀ / 8) ^ 8 ∧
      10 * L ^ (4 * (8 + ε)) < (N : ℝ) ∧
      L ^ (4 * (8 + ε)) ≤ (N : ℝ) ^ (1 / 2 : ℝ) ∧
      L ^ (8 + ε / 2 + 12 * (8 + ε)) * KW2 ^ 2 / ((N : ℝ) ^ 2) +
        L ^ (8 + ε / 2) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ)) ≤ c₀ * (N : ℝ) := by
  have htL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ N : ℕ in atTop, (100 : ℝ) ≤ Real.log (N : ℝ) :=
    htL.eventually (eventually_ge_atTop 100)
  have h2 : ∀ᶠ N : ℕ in atTop, (150000 : ℝ) ≤ (Real.log (N : ℝ)) ^ (8 + ε / 2) :=
    ((tendsto_rpow_atTop (by linarith : 0 < 8 + ε / 2)).comp htL).eventually (eventually_ge_atTop 150000)
  have h3 : ∀ᶠ N : ℕ in atTop, (4 : ℝ) ≤ (Real.log (N : ℝ)) ^ (ε / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < ε / 2)).comp htL).eventually (eventually_ge_atTop 4)
  have h5 : ∀ᶠ N : ℕ in atTop,
      2 * Real.exp 88 * ((8 + ε / 2) * Real.log (Real.log (N : ℝ))) ^ 16 ≤
        (1 / 8 : ℝ) * (Real.log (N : ℝ)) ^ (8 + ε) := by
    have ht0 : Tendsto (fun u : ℝ => (Real.log u) ^ (16 : ℝ) / u ^ (8 + ε)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_rpow_atTop (16 : ℝ) (by linarith : 0 < 8 + ε)).tendsto_div_nhds_zero
    have ht : Tendsto (fun u : ℝ => (Real.log u) ^ (16 : ℕ) / u ^ (8 + ε)) atTop (𝓝 0) := by
      refine ht0.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with u _
      rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpos_const : 0 < (1 / 8 : ℝ) / (2 * Real.exp 88 * (8 + ε / 2) ^ 16) := by positivity
    filter_upwards [(ht.comp htL).eventually (gt_mem_nhds hpos_const),
      htL.eventually (eventually_gt_atTop (1 : ℝ))] with N hN hL1
    have hupos : 0 < (Real.log (N : ℝ)) ^ (8 + ε) := Real.rpow_pos_of_pos (by linarith) _
    have hCpos : 0 < 2 * Real.exp 88 * (8 + ε / 2) ^ 16 := by positivity
    have hdiv_lt : (Real.log (Real.log (N : ℝ))) ^ 16 / (Real.log (N : ℝ)) ^ (8 + ε) <
        (1 / 8 : ℝ) / (2 * Real.exp 88 * (8 + ε / 2) ^ 16) := hN
    have hmul1 : 2 * Real.exp 88 * (8 + ε / 2) ^ 16 *
        ((Real.log (Real.log (N : ℝ))) ^ 16 / (Real.log (N : ℝ)) ^ (8 + ε)) < 1 / 8 :=
      (lt_div_iff₀' hCpos).mp hdiv_lt
    have heq : 2 * Real.exp 88 * (8 + ε / 2) ^ 16 *
        ((Real.log (Real.log (N : ℝ))) ^ 16 / (Real.log (N : ℝ)) ^ (8 + ε)) =
        (2 * Real.exp 88 * ((8 + ε / 2) * Real.log (Real.log (N : ℝ))) ^ 16) /
          (Real.log (N : ℝ)) ^ (8 + ε) := by rw [mul_pow]; ring
    rw [heq] at hmul1
    exact ((div_lt_iff₀ hupos).mp hmul1).le
  have h6 : ∀ᶠ N : ℕ in atTop, 192 * C_gal * (Real.log (N : ℝ)) ^ (-6 : ℝ) ≤ (c₀ / 4) ^ 2 := by
    have ht : Tendsto (fun N : ℕ => 192 * C_gal * (Real.log (N : ℝ)) ^ (-6 : ℝ)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 6)).comp htL).const_mul (192 * C_gal)
    filter_upwards [ht.eventually (gt_mem_nhds (by positivity : 0 < (c₀ / 4) ^ 2))] with N hN
    exact hN.le
  have h7 : ∀ᶠ N : ℕ in atTop,
      1 + (8 + ε) * Real.log (Real.log (N : ℝ)) ≤ (Real.log (N : ℝ)) ^ ((1 / 10 : ℝ) * ε) := by
    have ht1 : Tendsto (fun u : ℝ => Real.log u / u ^ ((1 / 10 : ℝ) * ε)) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_rpow_atTop 1 (by positivity : 0 < (1 / 10 : ℝ) * ε)).tendsto_div_nhds_zero
    have ht2 : Tendsto (fun u : ℝ => (1 : ℝ) / u ^ ((1 / 10 : ℝ) * ε)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by positivity))
    have ht : Tendsto (fun u : ℝ => (1 + (8 + ε) * Real.log u) / u ^ ((1 / 10 : ℝ) * ε)) atTop (𝓝 0) := by
      have hsum : Tendsto (fun u : ℝ => (1 : ℝ) / u ^ ((1 / 10 : ℝ) * ε) +
          (8 + ε) * (Real.log u / u ^ ((1 / 10 : ℝ) * ε))) atTop (𝓝 0) := by
        simpa using ht2.add (ht1.const_mul (8 + ε))
      refine hsum.congr fun u => by ring
    filter_upwards [(ht.comp htL).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      htL.eventually (eventually_gt_atTop (1 : ℝ))] with N hN hL1
    exact (div_le_one (Real.rpow_pos_of_pos (by linarith) _)).mp hN.le
  have h8 : ∀ᶠ N : ℕ in atTop,
      2 * Kw * (Real.log (N : ℝ)) ^ (-(1 / 4 : ℝ) * ε) ≤ (c₀ / 8) ^ 8 := by
    have ht : Tendsto (fun N : ℕ => 2 * Kw * (Real.log (N : ℝ)) ^ (-(1 / 4 : ℝ) * ε)) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (by positivity : 0 < (1 / 4 : ℝ) * ε)).comp htL).const_mul (2 * Kw)
      simpa [neg_mul] using h
    filter_upwards [ht.eventually (gt_mem_nhds (by positivity : 0 < (c₀ / 8) ^ 8))] with N hN
    exact hN.le
  have hp1 : ∀ᶠ N : ℕ in atTop, 10 * (Real.log (N : ℝ)) ^ (4 * (8 + ε)) < (N : ℝ) := by
    have ht : Tendsto (fun N : ℕ => 10 * ((Real.log (N : ℝ)) ^ (4 * (8 + ε)) / (N : ℝ) ^ (1 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_log_rpow_div_rpow (4 * (8 + ε)) 1 (by norm_num)).const_mul 10
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_ge_atTop 2] with N hN hN2
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [Real.rpow_one] at hN
    have h1' : 10 * (Real.log (N : ℝ)) ^ (4 * (8 + ε)) / (N : ℝ) < 1 := by simpa [mul_div_assoc] using hN
    exact (div_lt_one hNpos).mp h1'
  have hp2 : ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ (4 * (8 + ε)) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have ht := tendsto_log_rpow_div_rpow (4 * (8 + ε)) (1 / 2) (by norm_num)
    filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      eventually_ge_atTop 2] with N hN hN2
    exact (div_le_one (Real.rpow_pos_of_pos (by positivity) _)).mp hN.le
  have hp3 : ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ)) ^ (8 + ε / 2 + 12 * (8 + ε)) * KW2 ^ 2 / ((N : ℝ) ^ 2) +
        (Real.log (N : ℝ)) ^ (8 + ε / 2) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ)) ≤ c₀ * (N : ℝ) := by
    have ht1 : Tendsto (fun N : ℕ =>
        KW2 ^ 2 * ((Real.log (N : ℝ)) ^ (8 + ε / 2 + 12 * (8 + ε)) / (N : ℝ) ^ (3 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_log_rpow_div_rpow (8 + ε / 2 + 12 * (8 + ε)) 3 (by norm_num)).const_mul (KW2 ^ 2)
    have ht2 : Tendsto (fun N : ℕ =>
        (2 * KW0 * KW1) * ((Real.log (N : ℝ)) ^ (8 + ε / 2) / (N : ℝ) ^ (1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_log_rpow_div_rpow (8 + ε / 2) (1 / 2) (by norm_num)).const_mul (2 * KW0 * KW1)
    filter_upwards [ht1.eventually (gt_mem_nhds (by positivity : 0 < c₀ / 2)),
      ht2.eventually (gt_mem_nhds (by positivity : 0 < c₀ / 2)),
      eventually_ge_atTop 2] with N h1' h2' hN2
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hA : (Real.log (N : ℝ)) ^ (8 + ε / 2 + 12 * (8 + ε)) * KW2 ^ 2 / ((N : ℝ) ^ 2) ≤ (c₀ / 2) * (N : ℝ) := by
      have hN3 : (N : ℝ) ^ (3 : ℝ) = (N : ℝ) ^ 2 * (N : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      rw [hN3] at h1'
      have hmul := mul_le_mul_of_nonneg_right h1'.le hNpos.le
      have heq : KW2 ^ 2 * ((Real.log (N : ℝ)) ^ (8 + ε / 2 + 12 * (8 + ε)) / ((N : ℝ) ^ 2 * (N : ℝ))) * (N : ℝ) =
          (Real.log (N : ℝ)) ^ (8 + ε / 2 + 12 * (8 + ε)) * KW2 ^ 2 / ((N : ℝ) ^ 2) := by
        field_simp [hNpos.ne']
      rwa [heq] at hmul
    have hB : (Real.log (N : ℝ)) ^ (8 + ε / 2) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ)) ≤ (c₀ / 2) * (N : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h2'.le hNpos.le
      have hNhalf : (N : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [div_eq_iff (Real.rpow_pos_of_pos hNpos _).ne', ← Real.rpow_add hNpos]; norm_num
      have heq : 2 * KW0 * KW1 * ((Real.log (N : ℝ)) ^ (8 + ε / 2) / (N : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) =
          (Real.log (N : ℝ)) ^ (8 + ε / 2) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ)) := by
        calc _ = (Real.log (N : ℝ)) ^ (8 + ε / 2) * (2 * KW0 * KW1 * ((N : ℝ) / (N : ℝ) ^ (1 / 2 : ℝ))) := by ring
          _ = _ := by rw [hNhalf]
      rwa [heq] at hmul
    linarith
  have hall : ∀ᶠ N : ℕ in atTop,
      (100 : ℝ) ≤ Real.log (N : ℝ) ∧
      (150000 : ℝ) ≤ (Real.log (N : ℝ)) ^ (8 + ε / 2) ∧
      (4 : ℝ) ≤ (Real.log (N : ℝ)) ^ (ε / 2) ∧
      2 * Real.exp 88 * ((8 + ε / 2) * Real.log (Real.log (N : ℝ))) ^ 16 ≤ (1 / 8 : ℝ) * (Real.log (N : ℝ)) ^ (8 + ε) ∧
      192 * C_gal * (Real.log (N : ℝ)) ^ (-6 : ℝ) ≤ (c₀ / 4) ^ 2 ∧
      1 + (8 + ε) * Real.log (Real.log (N : ℝ)) ≤ (Real.log (N : ℝ)) ^ ((1 / 10 : ℝ) * ε) ∧
      2 * Kw * (Real.log (N : ℝ)) ^ (-(1 / 4 : ℝ) * ε) ≤ (c₀ / 8) ^ 8 ∧
      10 * (Real.log (N : ℝ)) ^ (4 * (8 + ε)) < (N : ℝ) ∧
      (Real.log (N : ℝ)) ^ (4 * (8 + ε)) ≤ (N : ℝ) ^ (1 / 2 : ℝ) ∧
      (Real.log (N : ℝ)) ^ (8 + ε / 2 + 12 * (8 + ε)) * KW2 ^ 2 / ((N : ℝ) ^ 2) +
        (Real.log (N : ℝ)) ^ (8 + ε / 2) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ)) ≤ c₀ * (N : ℝ) := by
    filter_upwards [h1, h2, h3, h5, h6, h7, h8, hp1, hp2, hp3] with N a1 a2 a3 a5 a6 a7 a8 b1 b2 b3
    exact ⟨a1, a2, a3, a5, a6, a7, a8, b1, b2, b3⟩
  exact eventually_atTop.mp hall

lemma repl_algebraic_bound {ε C_gal c₀ L : ℝ} {N M R₀ Q : ℕ}
    (hε : 0 < ε) (hCgal : 0 < C_gal) (hc₀ : 0 < c₀) (hL100 : 100 ≤ L)
    (hR₀_lo : L ^ (8 + ε / 2) / 2 ≤ (R₀ : ℝ)) (hR₀_hi : (R₀ : ℝ) ≤ L ^ (8 + ε / 2))
    (hM_lo : L ^ (8 + ε) / 2 ≤ (M : ℝ)) (hQ_lo : ((M : ℝ) ^ 4 / (R₀ : ℝ)) / 2 ≤ (Q : ℝ))
    (hR₀1 : 1 ≤ R₀) (hQ1 : 1 ≤ Q) (hrepl_asy : 192 * C_gal * L ^ (-6 : ℝ) ≤ (c₀ / 4) ^ 2) :
    (M : ℝ) * Real.sqrt (C_gal * (N : ℝ) * L ^ 2 * ((R₀ : ℝ) / (Q : ℝ))) *
      Real.sqrt (4 * (N : ℝ) * L + 2 * (N : ℝ) * (R₀ : ℝ)) ≤ (c₀ / 4) * ((M : ℝ) * (N : ℝ)) := by
  have hLpos : 0 < L := by linarith
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := by positivity
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_lo
  have hprod_le : Real.sqrt (C_gal * (N : ℝ) * L ^ 2 * ((R₀ : ℝ) / (Q : ℝ))) *
      Real.sqrt (4 * (N : ℝ) * L + 2 * (N : ℝ) * (R₀ : ℝ)) ≤ (c₀ / 4) * (N : ℝ) := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_left (by positivity)]
    have hL_le_R₀ : L ≤ (R₀ : ℝ) := by
      have hL7 : (100 : ℝ) ^ 7 ≤ L ^ 7 := pow_le_pow_left₀ (by norm_num) hL100 7
      have h2L : 2 * L ≤ L ^ 8 := by
        have : L ^ 8 = L * L ^ 7 := by ring
        nlinarith [show (2 : ℝ) ≤ (100 : ℝ) ^ 7 by norm_num]
      have hL8 : L ^ 8 ≤ L ^ (8 + ε / 2) := by
        rw [← Real.rpow_natCast L 8]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      linarith
    have h4L2R : 4 * (N : ℝ) * L + 2 * (N : ℝ) * (R₀ : ℝ) ≤ 6 * (N : ℝ) * (R₀ : ℝ) := by
      have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    have hRQ : (R₀ : ℝ) / (Q : ℝ) ≤ 2 * (R₀ : ℝ) ^ 2 / (M : ℝ) ^ 4 := by
      rw [div_le_div_iff₀ hQpos (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hQ_lo hR₀pos.le
      have h2 : (R₀ : ℝ) * ((M : ℝ) ^ 4 / (R₀ : ℝ) / 2) = (M : ℝ) ^ 4 / 2 := by field_simp [hR₀pos.ne']
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_right h1 hR₀pos.le
      nlinarith
    have hM4_lo : L ^ (32 + 4 * ε) / 16 ≤ (M : ℝ) ^ 4 := by
      have h1 := pow_le_pow_left₀ (by positivity) hM_lo 4
      have h2 : (L ^ (8 + ε) / 2) ^ 4 = (L ^ (8 + ε)) ^ 4 / 16 := by ring
      have h3 : (L ^ (8 + ε)) ^ 4 = L ^ (32 + 4 * ε) := by
        rw [← Real.rpow_natCast (L ^ (8 + ε)) 4, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
      linarith
    have hR3_hi : (R₀ : ℝ) ^ 3 ≤ L ^ (24 + 3 / 2 * ε) := by
      calc (R₀ : ℝ) ^ 3 ≤ (L ^ (8 + ε / 2)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR₀_hi 3
        _ = L ^ (24 + 3 / 2 * ε) := by
            rw [← Real.rpow_natCast (L ^ (8 + ε / 2)) 3, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
    have hratio : L ^ 2 * (R₀ : ℝ) ^ 3 / (M : ℝ) ^ 4 ≤ 16 * L ^ (-6 : ℝ) := by
      have hnum : L ^ 2 * (R₀ : ℝ) ^ 3 ≤ L ^ (26 + 3 / 2 * ε) := by
        calc L ^ 2 * (R₀ : ℝ) ^ 3 ≤ L ^ 2 * L ^ (24 + 3 / 2 * ε) :=
              mul_le_mul_of_nonneg_left hR3_hi (sq_nonneg _)
          _ = L ^ ((2 : ℕ) : ℝ) * L ^ (24 + 3 / 2 * ε) := by rw [Real.rpow_natCast]
          _ = L ^ (26 + 3 / 2 * ε) := by rw [← Real.rpow_add hLpos]; congr 1; push_cast; ring
      calc L ^ 2 * (R₀ : ℝ) ^ 3 / (M : ℝ) ^ 4
          ≤ L ^ (26 + 3 / 2 * ε) / (L ^ (32 + 4 * ε) / 16) :=
            div_le_div₀ (by positivity) hnum (by positivity) hM4_lo
        _ = 16 * (L ^ (26 + 3 / 2 * ε) / L ^ (32 + 4 * ε)) := by ring
        _ = 16 * L ^ (-6 - 5 / 2 * ε) := by rw [← Real.rpow_sub hLpos]; congr 2; ring
        _ ≤ 16 * L ^ (-6 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by norm_num)
    calc C_gal * (N : ℝ) * L ^ 2 * ((R₀ : ℝ) / (Q : ℝ)) * (4 * (N : ℝ) * L + 2 * (N : ℝ) * (R₀ : ℝ))
        ≤ C_gal * (N : ℝ) * L ^ 2 * (2 * (R₀ : ℝ) ^ 2 / (M : ℝ) ^ 4) * (6 * (N : ℝ) * (R₀ : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hRQ (by positivity)) h4L2R (by positivity) (by positivity)
      _ = (12 * C_gal * (L ^ 2 * (R₀ : ℝ) ^ 3 / (M : ℝ) ^ 4)) * (N : ℝ) ^ 2 := by ring
      _ ≤ (12 * C_gal * (16 * L ^ (-6 : ℝ))) * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (by positivity)) (sq_nonneg _)
      _ = (192 * C_gal * L ^ (-6 : ℝ)) * (N : ℝ) ^ 2 := by ring
      _ ≤ (c₀ / 4) ^ 2 * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hrepl_asy (sq_nonneg _)
      _ = ((c₀ / 4) * (N : ℝ)) ^ 2 := by ring
  calc (M : ℝ) * Real.sqrt (C_gal * (N : ℝ) * L ^ 2 * ((R₀ : ℝ) / (Q : ℝ))) *
        Real.sqrt (4 * (N : ℝ) * L + 2 * (N : ℝ) * (R₀ : ℝ))
      = (M : ℝ) * (Real.sqrt (C_gal * (N : ℝ) * L ^ 2 * ((R₀ : ℝ) / (Q : ℝ))) *
        Real.sqrt (4 * (N : ℝ) * L + 2 * (N : ℝ) * (R₀ : ℝ))) := by ring
    _ ≤ (M : ℝ) * ((c₀ / 4) * (N : ℝ)) := mul_le_mul_of_nonneg_left hprod_le hMpos.le
    _ = (c₀ / 4) * ((M : ℝ) * (N : ℝ)) := by ring

lemma minor_weyl_algebraic_bound {ε δ c₀ Kw L : ℝ} {M R₀ : ℕ} {x : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hc₀ : 0 < c₀) (hKw : 0 < Kw) (hL100 : 100 ≤ L)
    (hδ_eps : 6 * (8 + ε) * δ ≤ (6 / 100 : ℝ) * ε)
    (hM1 : 1 ≤ M) (hM_hi : (M : ℝ) ≤ L ^ (8 + ε)) (hR₀_lo : L ^ (8 + ε / 2) / 2 ≤ (R₀ : ℝ))
    (hlogM_asy : 1 + (8 + ε) * Real.log L ≤ L ^ ((1 / 10 : ℝ) * ε))
    (hweyl_asy : 2 * Kw * L ^ (-(1 / 4 : ℝ) * ε) ≤ (c₀ / 8) ^ 8)
    (hx_nn : 0 ≤ x)
    (hx8 : x ^ 8 ≤ Kw * ((M : ℝ) ^ (8 + 6 * δ) * (1 + Real.log (M : ℝ)) / (R₀ : ℝ))) :
    x ≤ (c₀ / (8 * L)) * (M : ℝ) := by
  have hLpos : 0 < L := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM6δ : (M : ℝ) ^ (6 * δ) ≤ L ^ ((6 / 100 : ℝ) * ε) := by
    calc (M : ℝ) ^ (6 * δ) ≤ (L ^ (8 + ε)) ^ (6 * δ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hM_hi (by positivity)
      _ = L ^ (6 * (8 + ε) * δ) := by rw [← Real.rpow_mul hLpos.le]; congr 1; ring
      _ ≤ L ^ ((6 / 100 : ℝ) * ε) := Real.rpow_le_rpow_of_exponent_le (by linarith) hδ_eps
  have h1logM : 1 + Real.log (M : ℝ) ≤ L ^ ((1 / 10 : ℝ) * ε) := by
    have h1 : Real.log (M : ℝ) ≤ (8 + ε) * Real.log L := by
      have h := Real.log_le_log hMpos hM_hi
      rwa [Real.log_rpow hLpos] at h
    linarith
  have hMsplit : (M : ℝ) ^ (8 + 6 * δ) = (M : ℝ) ^ 8 * (M : ℝ) ^ (6 * δ) := by
    rw [Real.rpow_add hMpos, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h1 : (M : ℝ) ^ (6 * δ) * (1 + Real.log (M : ℝ)) / (R₀ : ℝ) ≤
      2 * L ^ (-(8 : ℝ) - (1 / 4 : ℝ) * ε) := by
    calc (M : ℝ) ^ (6 * δ) * (1 + Real.log (M : ℝ)) / (R₀ : ℝ)
        ≤ (L ^ ((6 / 100 : ℝ) * ε) * L ^ ((1 / 10 : ℝ) * ε)) / (L ^ (8 + ε / 2) / 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hM6δ h1logM (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM1)])
              (by positivity)) (by positivity) hR₀_lo
      _ = 2 * (L ^ ((16 / 100 : ℝ) * ε) / L ^ (8 + ε / 2)) := by
          rw [← Real.rpow_add hLpos]; ring_nf
      _ = 2 * L ^ (-(8 : ℝ) - (34 / 100 : ℝ) * ε) := by
          rw [← Real.rpow_sub hLpos]; congr 2; ring
      _ ≤ 2 * L ^ (-(8 : ℝ) - (1 / 4 : ℝ) * ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by norm_num)
  have hcomb : Kw * ((M : ℝ) ^ (6 * δ) * (1 + Real.log (M : ℝ)) / (R₀ : ℝ)) ≤ (c₀ / (8 * L)) ^ 8 := by
    calc Kw * ((M : ℝ) ^ (6 * δ) * (1 + Real.log (M : ℝ)) / (R₀ : ℝ))
        ≤ Kw * (2 * L ^ (-(8 : ℝ) - (1 / 4 : ℝ) * ε)) := mul_le_mul_of_nonneg_left h1 hKw.le
      _ = (2 * Kw * L ^ (-(1 / 4 : ℝ) * ε)) / L ^ 8 := by
          have hL8 : L ^ (-(8 : ℝ) - (1 / 4 : ℝ) * ε) = L ^ (-(1 / 4 : ℝ) * ε) / L ^ 8 := by
            rw [sub_eq_add_neg, add_comm, ← sub_eq_add_neg, Real.rpow_sub hLpos,
              show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, neg_mul]
          rw [hL8]; ring
      _ ≤ (c₀ / 8) ^ 8 / L ^ 8 := div_le_div_of_nonneg_right hweyl_asy (by positivity)
      _ = (c₀ / (8 * L)) ^ 8 := by field_simp [hLpos.ne']
  have hpow8_le : x ^ 8 ≤ ((c₀ / (8 * L)) * (M : ℝ)) ^ 8 := by
    calc x ^ 8
        ≤ Kw * ((M : ℝ) ^ (8 + 6 * δ) * (1 + Real.log (M : ℝ)) / (R₀ : ℝ)) := hx8
      _ = (Kw * ((M : ℝ) ^ (6 * δ) * (1 + Real.log (M : ℝ)) / (R₀ : ℝ))) * (M : ℝ) ^ 8 := by
          rw [hMsplit]; ring
      _ ≤ (c₀ / (8 * L)) ^ 8 * (M : ℝ) ^ 8 := mul_le_mul_of_nonneg_right hcomb (by positivity)
      _ = ((c₀ / (8 * L)) * (M : ℝ)) ^ 8 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) hpow8_le

/-! ## Section 4: Final theorem assembly -/

theorem main_with_gallagher (hGalProp : GallagherMajorArcGrhProp) :
    (by
      classical
      exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
        0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
      ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        let M : ℕ := ⌊(Real.log (N : ℝ)) ^ (8 + ε)⌋₊
        c * (M : ℝ) ≤ (((Finset.Icc 1 M).filter (fun m =>
          ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * m ^ 4)).card : ℝ)) := by
  classical
  intro hGRH ε hε
  obtain ⟨C_gal, hCgal, N_gal, _, hGal⟩ :=
    hGalProp hGRH W_fn W_fn_contDiff W_fn_nonneg W_fn_support
  obtain ⟨c₀, hc₀, KW2, KW0, KW1, hKW0, hKW1, hKW2, N_main, _, hMain⟩ :=
    major_arc_main_lower_fourth
  obtain ⟨C₂, hC₂, N₂, _, hSingL2⟩ := sum_singular_fourth_sq_le
  obtain ⟨X₀, _, hSelberg⟩ := primePairs_mul_log_sq_le
  obtain ⟨KW0', _, _, hKW0', _, _, hWbdd', _, _⟩ := bump_bounds W_fn_contDiff W_fn_support_01
  set δ : ℝ := min (1 / 100) (ε / (100 * (8 + ε)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_eps : 6 * (8 + ε) * δ ≤ (6 / 100 : ℝ) * ε := by
    have h1 : δ ≤ ε / (100 * (8 + ε)) := min_le_right _ _
    have h8e : 0 < 8 + ε := by linarith
    calc 6 * (8 + ε) * δ ≤ 6 * (8 + ε) * (ε / (100 * (8 + ε))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (6 / 100 : ℝ) * ε := by field_simp [h8e.ne']
  obtain ⟨C_div, hCdiv, hdiv⟩ := card_divisors_le_rpow δ hδ
  set C₁ : ℝ := 4 * 4114 * (KW0' ^ 2 + 1)
  have hC₁ : 0 < C₁ := by positivity
  set c : ℝ := c₀ ^ 2 / (4 * C₁ ^ 2 * C₂)
  have hc : 0 < c := by positivity
  set Kw : ℝ := 712 + 720000 * C_div ^ 2 * (48 : ℝ) ^ (2 * δ)
  have hKw : 0 < Kw := by positivity
  obtain ⟨N_ev, hN_ev⟩ := asymptotic_events_fourth hε hCgal hc₀ hKw hKW0 hKW1 hKW2
  refine ⟨c, hc, max N_ev (max N_gal (max N_main (max N₂ (max (2 * X₀) 10000)))), ?_⟩
  intro N hN hEven
  have hN_ev' := hN_ev N ((le_max_left ..).trans hN)
  have hN_gal : N_gal ≤ N := ((le_max_left ..).trans (le_max_right ..)).trans hN
  have hN_main : N_main ≤ N := ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))).trans hN
  have hN_2 : N₂ ≤ N := ((le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))).trans hN
  have h2X0 : 2 * X₀ ≤ N := ((le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))))).trans hN
  have hN10000 : 10000 ≤ N := ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))))).trans hN
  obtain ⟨hL100, hRpow_big, hLeps2, hlogR_bound, hrepl_asy, hlogM_asy, hweyl_asy,
    h10M4_lt, hM4_sqrt_pow, hmain_err_asy⟩ := hN_ev'
  set L : ℝ := Real.log (N : ℝ)
  set M : ℕ := ⌊L ^ (8 + ε)⌋₊
  set R₀ : ℕ := ⌊L ^ (8 + ε / 2)⌋₊
  set Q : ℕ := ⌊(M : ℝ) ^ 4 / (R₀ : ℝ)⌋₊
  have hLpos : 0 < L := by linarith
  have hR₀_hi : (R₀ : ℝ) ≤ L ^ (8 + ε / 2) := Nat.floor_le (by positivity)
  have hR₀_lo : L ^ (8 + ε / 2) / 2 ≤ (R₀ : ℝ) := by
    have := Nat.sub_one_lt_floor (L ^ (8 + ε / 2)); linarith
  have hR₀_ge : 73728 ≤ R₀ := by exact_mod_cast (by linarith : (73728 : ℝ) ≤ (R₀ : ℝ))
  have hM_hi : (M : ℝ) ≤ L ^ (8 + ε) := Nat.floor_le (by positivity)
  have hLpow_rel : L ^ (8 + ε) = L ^ (8 + ε / 2) * L ^ (ε / 2) := by
    rw [← Real.rpow_add hLpos]; congr 1; ring
  have hM_lo : L ^ (8 + ε) / 2 ≤ (M : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (L ^ (8 + ε))
    have hbig : (2 : ℝ) ≤ L ^ (8 + ε) := by
      rw [hLpow_rel]
      have hmul := mul_le_mul hRpow_big hLeps2 (by norm_num) (by linarith)
      linarith
    linarith [hfl, hbig]
  have hM1 : 1 ≤ M := by
    have hbig : (2 : ℝ) ≤ L ^ (8 + ε) := by
      rw [hLpow_rel]
      have hmul := mul_le_mul hRpow_big hLeps2 (by norm_num) (by linarith)
      linarith
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by linarith [hM_lo, hbig]
    exact_mod_cast h1
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hR₀_le_M : R₀ ≤ M := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hM_ge_L2 : L ^ 2 ≤ (M : ℝ) := by
    have h1 : L ^ 8 ≤ L ^ (8 + ε) := by
      rw [← Real.rpow_natCast L 8]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have hL6 : (100 : ℝ) ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ (by norm_num) hL100 6
    have h2 : 2 * L ^ 2 ≤ L ^ 8 := by
      calc 2 * L ^ 2 ≤ (100 : ℝ) ^ 6 * L ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg L)
        _ ≤ L ^ 6 * L ^ 2 := mul_le_mul_of_nonneg_right hL6 (sq_nonneg L)
        _ = L ^ 8 := by ring
    linarith [h1, h2, hM_lo]
  have hM4_le_pow : (M : ℝ) ^ 4 ≤ L ^ (4 * (8 + ε)) := by
    calc (M : ℝ) ^ 4 ≤ (L ^ (8 + ε)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_hi 4
      _ = L ^ (4 * (8 + ε)) := by
          rw [← Real.rpow_natCast (L ^ (8 + ε)) 4, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
  have h5_2M4_lt : 5 * (2 * M ^ 4) < N := by
    have hcast : ((5 * (2 * M ^ 4) : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith
    exact_mod_cast hcast
  have hM4_sqrt : (M : ℝ) ^ 4 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := hM4_le_pow.trans hM4_sqrt_pow
  have hM4_div_R₀_ge : 4 * (R₀ : ℝ) + 2 ≤ (M : ℝ) ^ 4 / (R₀ : ℝ) := by
    have hM4_lo : L ^ (32 + 4 * ε) / 16 ≤ (M : ℝ) ^ 4 := by
      have h1 := pow_le_pow_left₀ (by positivity) hM_lo 4
      have h2 : (L ^ (8 + ε) / 2) ^ 4 = (L ^ (8 + ε)) ^ 4 / 16 := by ring
      have h3 : (L ^ (8 + ε)) ^ 4 = L ^ (32 + 4 * ε) := by
        rw [← Real.rpow_natCast (L ^ (8 + ε)) 4, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
      linarith
    have hR₀_pos : (0 : ℝ) < (R₀ : ℝ) := by positivity
    rw [le_div_iff₀ hR₀_pos]
    have hRsq : (R₀ : ℝ) ^ 2 ≤ L ^ (16 + ε) := by
      calc (R₀ : ℝ) ^ 2 ≤ (L ^ (8 + ε / 2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR₀_hi 2
        _ = L ^ (16 + ε) := by
            rw [← Real.rpow_natCast (L ^ (8 + ε / 2)) 2, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
    have hsplit32 : L ^ (32 + 4 * ε) = L ^ (16 + ε) * L ^ (16 + 3 * ε) := by
      rw [← Real.rpow_add hLpos]; congr 1; ring
    have h100_16 : (100 : ℝ) ^ 16 ≤ L ^ (16 + 3 * ε) := by
      calc (100 : ℝ) ^ 16 ≤ L ^ 16 := pow_le_pow_left₀ (by norm_num) hL100 16
        _ = L ^ ((16 : ℕ) : ℝ) := (Real.rpow_natCast L 16).symm
        _ ≤ L ^ (16 + 3 * ε) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have h2 : 80 * (R₀ : ℝ) ^ 2 ≤ L ^ (32 + 4 * ε) := by
      rw [hsplit32]
      have hmul : (100 : ℝ) ^ 16 * (R₀ : ℝ) ^ 2 ≤ L ^ (16 + 3 * ε) * L ^ (16 + ε) :=
        mul_le_mul h100_16 hRsq (sq_nonneg _) (by positivity)
      have h80 : (80 : ℝ) * (R₀ : ℝ) ^ 2 ≤ (100 : ℝ) ^ 16 * (R₀ : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      linarith
    have hR2 : (2 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast (by omega : 2 ≤ R₀)
    have hRle : 2 * (R₀ : ℝ) ≤ (R₀ : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hR2 (Nat.cast_nonneg R₀)
      linarith [show (R₀ : ℝ) * (R₀ : ℝ) = (R₀ : ℝ) ^ 2 by ring]
    linarith [hM4_lo, h2, hRle]
  have hQ_hi : (Q : ℝ) ≤ (M : ℝ) ^ 4 / (R₀ : ℝ) := Nat.floor_le (by positivity)
  have hQ_lo : ((M : ℝ) ^ 4 / (R₀ : ℝ)) / 2 ≤ (Q : ℝ) := by
    have := Nat.sub_one_lt_floor ((M : ℝ) ^ 4 / (R₀ : ℝ))
    have hR1 : (1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ R₀)
    linarith
  have h2RQ : 2 * R₀ < Q := by exact_mod_cast (by linarith : 2 * (R₀ : ℝ) < (Q : ℝ))
  have hRQM : (R₀ : ℝ) * (Q : ℝ) ≤ (M : ℝ) ^ 4 := by
    have h1 := (le_div_iff₀ (show (0 : ℝ) < (R₀ : ℝ) by positivity)).mp hQ_hi
    linarith
  -- 1. Major-arc main term ≥ c₀ * M * N
  have hlogR_err : 2 * Real.exp 88 * (Real.log (R₀ : ℝ)) ^ 16 ≤ (1 / 4 : ℝ) * (M : ℝ) := by
    have hlogR_le : Real.log (R₀ : ℝ) ≤ (8 + ε / 2) * Real.log L := by
      have h1 := Real.log_le_log (by positivity) hR₀_hi
      rwa [Real.log_rpow hLpos] at h1
    have hlogR_nn : 0 ≤ Real.log (R₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R₀))
    calc 2 * Real.exp 88 * (Real.log (R₀ : ℝ)) ^ 16
        ≤ 2 * Real.exp 88 * ((8 + ε / 2) * Real.log L) ^ 16 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogR_nn hlogR_le 16) (by positivity)
      _ ≤ (1 / 8 : ℝ) * L ^ (8 + ε) := hlogR_bound
      _ ≤ (1 / 4 : ℝ) * (M : ℝ) := by linarith
  have hmain_err : (R₀ : ℝ) * (M : ℝ) ^ 13 * KW2 ^ 2 / ((N : ℝ) ^ 2) +
      (R₀ : ℝ) * (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ)) ≤ c₀ * (M : ℝ) * (N : ℝ) := by
    have hM12 : (M : ℝ) ^ 12 ≤ L ^ (12 * (8 + ε)) := by
      calc (M : ℝ) ^ 12 ≤ (L ^ (8 + ε)) ^ 12 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_hi 12
        _ = L ^ (12 * (8 + ε)) := by
            rw [← Real.rpow_natCast (L ^ (8 + ε)) 12, ← Real.rpow_mul hLpos.le]; congr 1; push_cast; ring
    have hRM12 : (R₀ : ℝ) * (M : ℝ) ^ 12 ≤ L ^ (8 + ε / 2 + 12 * (8 + ε)) := by
      calc (R₀ : ℝ) * (M : ℝ) ^ 12 ≤ L ^ (8 + ε / 2) * L ^ (12 * (8 + ε)) :=
            mul_le_mul hR₀_hi hM12 (by positivity) (by positivity)
        _ = L ^ (8 + ε / 2 + 12 * (8 + ε)) := (Real.rpow_add hLpos _ _).symm
    have ht1 : (R₀ : ℝ) * (M : ℝ) ^ 13 * KW2 ^ 2 / ((N : ℝ) ^ 2) ≤
        (M : ℝ) * (L ^ (8 + ε / 2 + 12 * (8 + ε)) * KW2 ^ 2 / ((N : ℝ) ^ 2)) := by
      rw [show (R₀ : ℝ) * (M : ℝ) ^ 13 * KW2 ^ 2 / ((N : ℝ) ^ 2) =
          (M : ℝ) * (((R₀ : ℝ) * (M : ℝ) ^ 12) * KW2 ^ 2 / ((N : ℝ) ^ 2)) by ring]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hRM12 (sq_nonneg _)) (sq_nonneg _)) hMpos.le
    have ht2 : (R₀ : ℝ) * (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ)) ≤
        (M : ℝ) * (L ^ (8 + ε / 2) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ))) := by
      rw [show (R₀ : ℝ) * (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ)) =
          (M : ℝ) * ((R₀ : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ))) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR₀_hi (by positivity)) hMpos.le
    calc (R₀ : ℝ) * (M : ℝ) ^ 13 * KW2 ^ 2 / ((N : ℝ) ^ 2) +
          (R₀ : ℝ) * (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ))
        ≤ (M : ℝ) * (L ^ (8 + ε / 2 + 12 * (8 + ε)) * KW2 ^ 2 / ((N : ℝ) ^ 2) +
            L ^ (8 + ε / 2) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ))) := by linarith
      _ ≤ (M : ℝ) * (c₀ * (N : ℝ)) := mul_le_mul_of_nonneg_left hmain_err_asy hMpos.le
      _ = c₀ * (M : ℝ) * (N : ℝ) := by ring
  have hMain_ge := hMain N M R₀ Q hN_main hEven hR₀_ge h2RQ hRQM h5_2M4_lt hM4_sqrt hlogR_err hmain_err
  -- 2. Major-arc replacement error ≤ (c₀ / 4) * M * N
  have hGalN : ∀ q : ℕ, 1 ≤ q → q ≤ R₀ →
      intervalIntegral (fun β : ℝ =>
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
        (-arcRad Q q) (arcRad Q q) volume ≤
      C_gal * (q : ℝ) * arcRad Q q * (N : ℝ) * L ^ 2 := by
    intro q hq1 hqR
    have hq4N : q ^ 4 ≤ N := by
      have : q ^ 4 ≤ M ^ 4 := Nat.pow_le_pow_left (hqR.trans hR₀_le_M) 4
      omega
    have hΔlo : 1 / (N : ℝ) ≤ arcRad Q q := by
      dsimp only [arcRad]
      apply one_div_le_one_div_of_le (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
      have h1 : (q : ℝ) * (Q : ℝ) ≤ (R₀ : ℝ) * (Q : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hqR) (Nat.cast_nonneg Q)
      have h2 : (M : ℝ) ^ 4 ≤ (N : ℝ) := by exact_mod_cast (by omega : M ^ 4 ≤ N)
      linarith
    have hΔhi : arcRad Q q ≤ 1 / (2 * (q : ℝ)) := by
      dsimp only [arcRad]
      apply one_div_le_one_div_of_le (by positivity)
      have hQ2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 2 ≤ Q)
      have hmul := mul_le_mul_of_nonneg_left hQ2 (Nat.cast_nonneg q)
      linarith [hmul]
    exact hGal N q (arcRad Q q) hN_gal hq1 hq4N hΔlo hΔhi
  have hRepl_le : ‖∑ q ∈ Finset.Icc 1 R₀, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      intervalIntegral (fun β : ℝ =>
        (P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
          F4 M ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
        (-arcRad Q q) (arcRad Q q) volume‖ ≤ (c₀ / 4) * ((M : ℝ) * (N : ℝ)) :=
    (major_arc_repl_bound_fourth hCgal (by omega : 2 ≤ N) (by omega : 1 ≤ R₀) h2RQ hGalN).trans
      (repl_algebraic_bound hε hCgal hc₀ hL100 hR₀_lo hR₀_hi hM_lo hQ_lo
        (by omega) (by omega) hrepl_asy)
  -- 3. Minor-arc Weyl bound ≤ (c₀ / 4) * M * N
  have hF4_minor : ∀ α ∈ Set.Icc (-arcRad Q 1) (1 - arcRad Q 1) \ ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2,
      ‖F4 M α‖ ≤ (c₀ / (8 * L)) * (M : ℝ) := by
    intro α hα
    obtain ⟨q, a, hq_lo, hq_hi, hcop, happrox⟩ := minor_dirichlet_q_gt (by omega : 1 ≤ R₀) h2RQ hα
    exact minor_weyl_algebraic_bound hε hδ hc₀ hKw hL100 hδ_eps hM1 hM_hi hR₀_lo hlogM_asy hweyl_asy
      (norm_nonneg _)
      (weyl_minor_arc_pow8_bound hδ hCdiv hdiv (by omega : 1 ≤ R₀) hR₀_le_M hq_lo hq_hi hQ_hi hcop happrox)
  have hMinor_le : ‖∫ α in Set.Icc (-arcRad Q 1) (1 - arcRad Q 1) \ ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2,
      P_sum W_fn N α ^ 2 * F4 M α * e (-(N : ℝ) * α)‖ ≤ (c₀ / 4) * ((M : ℝ) * (N : ℝ)) := by
    have h1 := minor_integral_bound_fourth (by omega : 2 ≤ N) (by positivity) hF4_minor
    have heq : (c₀ / (8 * L)) * (M : ℝ) * (2 * (N : ℝ) * L) = (c₀ / 4) * ((M : ℝ) * (N : ℝ)) := by
      field_simp [hLpos.ne']
      ring
    linarith
  -- 4. Combine all 3 parts and apply Cauchy-Schwarz + Selberg L2
  have hsum_lower : (c₀ / 2) * ((M : ℝ) * (N : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 M, R_W_fn W_fn N (N - 2 * m ^ 4) := by
    rw [← circle_identity_fourth N M (by omega : 2 * M ^ 4 < N),
      circle_split_three_fourth (N := N) (M := M) (by omega : 1 ≤ R₀) h2RQ]
    exact combine_three_fourth hMain_ge hRepl_le hMinor_le
  obtain ⟨K, hNK⟩ := hEven
  have hKeq : N = 2 * K := by omega
  have hS_bound : ∀ m ∈ Finset.Icc 1 M,
      0 ≤ CentralSelberg.singular (N - 2 * m ^ 4) ∧
        R_W_fn W_fn N (N - 2 * m ^ 4) ≤ C₁ * (N : ℝ) * CentralSelberg.singular (N - 2 * m ^ 4) :=
    fun m hm => sieve_fourth_conjunct_bound hKW0' W_fn_nonneg hWbdd' (by omega : 100 ≤ N)
      h2X0 hKeq h5_2M4_lt hSelberg m hm
  have hS_L2 : ∑ m ∈ Finset.Icc 1 M, (CentralSelberg.singular (N - 2 * m ^ 4)) ^ 2 ≤ C₂ * (M : ℝ) :=
    hSingL2 N M hN_2 ⟨K, hNK⟩ hM_ge_L2 h5_2M4_lt
  exact cauchy_schwarz_positive_density_fourth hc₀ hC₁ hC₂ hM1 (by omega : 2 * M ^ 4 < N)
    hsum_lower (fun m => CentralSelberg.singular (N - 2 * m ^ 4)) hS_bound hS_L2

end

end Conjectures.Goldbach.SingleNFourthPowerShiftEightGrhAux

theorem Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → let M : ℕ := ⌊(Real.log (N : ℝ)) ^ (8 + ε)⌋₊; c * (M : ℝ) ≤ (((Finset.Icc 1 M).filter (fun m => ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * m ^ 4)).card : ℝ)) :=
  Conjectures.Goldbach.SingleNFourthPowerShiftEightGrhAux.main_with_gallagher
    Conjectures.Goldbach.SingleNGallagherMajorArcGrh
