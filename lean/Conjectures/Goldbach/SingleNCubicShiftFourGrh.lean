import Mathlib
import Conjectures.Goldbach.SingleNGallagherMajorArcGrh
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2
import Conjectures.Goldbach.SingleNCubicShiftFourGrh.WeylMinor
import Conjectures.Goldbach.SingleNCubicShiftFourGrh.MainAndSieve

/-!
# Positive density of Goldbach shifts `N - 2 m^3` for `m <= (log N)^(4 + eps)` under GRH

Assembles:
1. `Conjectures.Goldbach.SingleNGallagherMajorArcGrh` (Gallagher major-arc L2 input under GRH),
2. `Conjectures.Goldbach.SingleNCubicShiftFourGrh.WeylMinor` (elementary Weyl k = 3 minor-arc bound),
3. `Conjectures.Goldbach.SingleNCubicShiftFourGrh.MainAndSieve` (major-arc main term lower bound
   and Selberg sieve L2 moment for cubic shifts `N - 2 m^3`),

to prove `Conjectures.Goldbach.SingleNCubicShiftFourGrh`.
-/

open scoped BigOperators
open Complex MeasureTheory Filter Topology
open Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux
open Conjectures.Goldbach.SingleNCubicShiftFourGrh.MainAndSieve

namespace Conjectures.Goldbach.SingleNCubicShiftFourGrhAux

noncomputable section

/-! ## Section 1: Circle-method exponential sums, Parseval, and orthogonality -/

def P_sum (W : ℝ → ℝ) (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((W ((n : ℝ) / (N : ℝ)) * θw n : ℝ) : ℂ) * e ((n : ℝ) * α)

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + (k : ℝ)) = e x := by
  rw [e_add, e_int, mul_one]

lemma conj_e (x : ℝ) : starRingEnd ℂ (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma P_sum_continuous (W : ℝ → ℝ) (N : ℕ) : Continuous (P_sum W N) := by
  unfold P_sum
  exact continuous_sum_complex _ fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

lemma M_arc_continuous (W : ℝ → ℝ) (N q : ℕ) : Continuous (M_arc_fn W N q) := by
  unfold M_arc_fn
  exact continuous_const.mul (continuous_sum_complex _ fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id)))

lemma F3_sum_continuous (M : ℕ) : Continuous (F3_sum M) := by
  unfold F3_sum
  exact continuous_sum_complex _ fun m _ =>
    continuous_e.comp (continuous_const.mul continuous_id)

lemma P_sum_periodic (W : ℝ → ℝ) (N : ℕ) : Function.Periodic (P_sum W N) 1 := by
  intro α
  unfold P_sum
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : (n : ℝ) * (α + 1) = (n : ℝ) * α + ((n : ℤ) : ℝ) := by push_cast; ring
  rw [h, e_add_int]

lemma F3_sum_periodic (M : ℕ) : Function.Periodic (F3_sum M) 1 := by
  intro α
  unfold F3_sum
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : 2 * (m : ℝ) ^ 3 * (α + 1) = 2 * (m : ℝ) ^ 3 * α + ((2 * m ^ 3 : ℤ) : ℝ) := by
    push_cast; ring
  rw [h, e_add_int]

lemma F3_sum_eq_weyl (M : ℕ) (α : ℝ) :
    F3_sum M α = Conjectures.Goldbach.SingleNCubicShiftFourGrh.WeylMinor.F3 M α := rfl

lemma norm_F3_sum_le (M : ℕ) (α : ℝ) : ‖F3_sum M α‖ ≤ (M : ℝ) :=
  Conjectures.Goldbach.SingleNCubicShiftFourGrh.WeylMinor.norm_F3_le M α

lemma integral_e_int_01 (k : ℤ) :
    intervalIntegral (fun α : ℝ => e ((k : ℝ) * α)) 0 1 volume =
      if k = 0 then (1 : ℂ) else 0 := by
  have hper : Function.Periodic (fun α : ℝ => e ((k : ℝ) * α)) 1 := by
    intro α
    dsimp only
    have h : (k : ℝ) * (α + 1) = (k : ℝ) * α + (k : ℝ) := by ring
    rw [h, e_add_int]
  have hshift := hper.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
  norm_num at hshift
  rw [← hshift]
  exact integral_e_int k

lemma parseval_trig_sum (N : ℕ) (c : ℕ → ℝ) :
    intervalIntegral (fun α : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 N, (c n : ℂ) * e ((n : ℝ) * α)‖ ^ 2) 0 1 volume =
    ∑ n ∈ Finset.Icc 1 N, (c n) ^ 2 := by
  let S : ℝ → ℂ := fun α => ∑ n ∈ Finset.Icc 1 N, (c n : ℂ) * e ((n : ℝ) * α)
  have hnorm_eq : ∀ α : ℝ, ((‖S α‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        ((c n * c m : ℝ) : ℂ) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have hconj : starRingEnd ℂ (S α) =
        ∑ m ∈ Finset.Icc 1 N, (c m : ℂ) * e (-((m : ℝ) * α)) := by
      dsimp only [S]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, Complex.conj_ofReal, conj_e]
    rw [hconj]
    dsimp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have heq : e ((n : ℝ) * α) * e (-((m : ℝ) * α)) =
        e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
      rw [← e_add]; congr 1; push_cast; ring
    calc (c n : ℂ) * e ((n : ℝ) * α) * ((c m : ℂ) * e (-((m : ℝ) * α)))
        = ((c n : ℂ) * (c m : ℂ)) * (e ((n : ℝ) * α) * e (-((m : ℝ) * α))) := by ring
      _ = ((c n * c m : ℝ) : ℂ) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
          rw [heq]; push_cast; ring
  have hC : ((intervalIntegral (fun α : ℝ => ‖S α‖ ^ 2) 0 1 volume : ℝ) : ℂ) =
      ((∑ n ∈ Finset.Icc 1 N, (c n) ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    rw [intervalIntegral.integral_congr fun α _ => hnorm_eq α, integral_finset_sum_complex]
    · trans ∑ n ∈ Finset.Icc 1 N, ((c n ^ 2 : ℝ) : ℂ)
      · refine Finset.sum_congr rfl fun n hn => ?_
        rw [integral_finset_sum_complex]
        · have hinner : ∑ m ∈ Finset.Icc 1 N,
              intervalIntegral (fun α : ℝ =>
                ((c n * c m : ℝ) : ℂ) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)) 0 1 volume =
              ∑ m ∈ Finset.Icc 1 N, if m = n then ((c n * c m : ℝ) : ℂ) else 0 := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [intervalIntegral.integral_const_mul, integral_e_int_01]
            by_cases hmn : m = n
            · subst hmn; simp
            · have hne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
              simp [hmn, hne]
          rw [hinner, Finset.sum_ite_eq' (Finset.Icc 1 N) n]
          simp [hn, sq]
        · intro m _
          exact (continuous_const.mul
            (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
      · push_cast; rfl
    · intro n _
      exact (continuous_sum_complex _ fun m _ =>
        continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  exact Complex.ofReal_injective hC

lemma sum_log_primes_le (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) ≤ 2 * (N : ℝ) := by
  have hsub : (Finset.Icc 1 N).filter Nat.Prime ⊆ (Finset.range (N + 1)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp.2⟩
  have hnonneg : ∀ p ∈ (Finset.range (N + 1)).filter Nat.Prime, 0 ≤ Real.log (p : ℝ) := fun p hp =>
    Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
  have h1 : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) ≤
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hnonneg p hp
  have hprod : ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) =
      Real.log ((primorial N : ℕ) : ℝ) := by
    unfold primorial
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  have hprim : ((primorial N : ℕ) : ℝ) ≤ (4 : ℝ) ^ N := by
    exact_mod_cast primorial_le_four_pow N
  have hpos : (0 : ℝ) < ((primorial N : ℕ) : ℝ) := by exact_mod_cast primorial_pos N
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ)
      ≤ Real.log ((primorial N : ℕ) : ℝ) := hprod ▸ h1
    _ ≤ Real.log ((4 : ℝ) ^ N) := Real.log_le_log hpos hprim
    _ = (N : ℝ) * Real.log 4 := Real.log_pow 4 N
    _ ≤ (N : ℝ) * 2 := mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg N)
    _ = 2 * (N : ℝ) := by ring

lemma parseval_P_le (N : ℕ) (hN : 2 ≤ N) :
    intervalIntegral (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) 0 1 volume ≤
      2 * (N : ℝ) * Real.log (N : ℝ) := by
  have hpar := parseval_trig_sum N (fun n => W_fn ((n : ℝ) / (N : ℝ)) * θw n)
  change intervalIntegral (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) 0 1 volume =
      ∑ n ∈ Finset.Icc 1 N, (W_fn ((n : ℝ) / (N : ℝ)) * θw n) ^ 2 at hpar
  rw [hpar]
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hterm : ∑ n ∈ Finset.Icc 1 N, (W_fn ((n : ℝ) / (N : ℝ)) * θw n) ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N, if Nat.Prime n then Real.log (N : ℝ) * Real.log (n : ℝ) else 0 := by
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    unfold θw
    split_ifs with hp
    · have hW0 : 0 ≤ W_fn ((n : ℝ) / (N : ℝ)) := W_fn_nonneg _
      have hW1 : W_fn ((n : ℝ) / (N : ℝ)) ≤ 1 := W_fn_le_one _
      have hln0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
      have hlnN : Real.log (n : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hn.2)
      have hWsq : (W_fn ((n : ℝ) / (N : ℝ))) ^ 2 ≤ 1 := by nlinarith
      calc (W_fn ((n : ℝ) / (N : ℝ)) * Real.log (n : ℝ)) ^ 2
          = (W_fn ((n : ℝ) / (N : ℝ))) ^ 2 * (Real.log (n : ℝ) * Real.log (n : ℝ)) := by ring
        _ ≤ 1 * (Real.log (N : ℝ) * Real.log (n : ℝ)) := by
            have hmul : Real.log (n : ℝ) * Real.log (n : ℝ) ≤ Real.log (N : ℝ) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_right hlnN hln0
            nlinarith
        _ = Real.log (N : ℝ) * Real.log (n : ℝ) := one_mul _
    · simp
  calc ∑ n ∈ Finset.Icc 1 N, (W_fn ((n : ℝ) / (N : ℝ)) * θw n) ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 N, if Nat.Prime n then Real.log (N : ℝ) * Real.log (n : ℝ) else 0 := hterm
    _ = Real.log (N : ℝ) * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by split_ifs <;> simp
    _ ≤ Real.log (N : ℝ) * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left (sum_log_primes_le N) hlogN
    _ = 2 * (N : ℝ) * Real.log (N : ℝ) := by ring

lemma circle_identity (N M : ℕ) (hMN : 2 * M ^ 3 < N) :
    (intervalIntegral (fun α : ℝ =>
      P_sum W_fn N α ^ 2 * F3_sum M α * e (-(N : ℝ) * α)) 0 1 volume).re =
    ∑ m ∈ Finset.Icc 1 M, R_W_fn W_fn N (N - 2 * m ^ 3) := by
  let a : ℕ → ℝ := fun n => W_fn ((n : ℝ) / (N : ℝ)) * θw n
  have hexpand : ∀ α : ℝ,
      P_sum W_fn N α ^ 2 * F3_sum M α * e (-(N : ℝ) * α) =
      ∑ m ∈ Finset.Icc 1 M, ∑ n₁ ∈ Finset.Icc 1 N, ∑ n₂ ∈ Finset.Icc 1 N,
        ((a n₁ * a n₂ : ℝ) : ℂ) *
          e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 3 - (N : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    unfold P_sum F3_sum
    rw [sq]
    have hstep1 :
        (∑ n₁ ∈ Finset.Icc 1 N, (a n₁ : ℂ) * e ((n₁ : ℝ) * α)) *
        (∑ n₂ ∈ Finset.Icc 1 N, (a n₂ : ℂ) * e ((n₂ : ℝ) * α)) *
        (∑ m ∈ Finset.Icc 1 M, e (2 * (m : ℝ) ^ 3 * α)) * e (-(N : ℝ) * α) =
        ∑ m ∈ Finset.Icc 1 M,
          ((∑ n₁ ∈ Finset.Icc 1 N, (a n₁ : ℂ) * e ((n₁ : ℝ) * α)) *
            (∑ n₂ ∈ Finset.Icc 1 N, (a n₂ : ℂ) * e ((n₂ : ℝ) * α))) *
          e (2 * (m : ℝ) ^ 3 * α) * e (-(N : ℝ) * α) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hstep1]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    have heq : e ((n₁ : ℝ) * α) * e ((n₂ : ℝ) * α) * e (2 * (m : ℝ) ^ 3 * α) *
          e (-(N : ℝ) * α) =
        e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 3 - (N : ℤ) : ℤ) : ℝ) * α) := by
      rw [← e_add, ← e_add, ← e_add]; congr 1; push_cast; ring
    calc ((a n₁ : ℂ) * e ((n₁ : ℝ) * α)) * ((a n₂ : ℂ) * e ((n₂ : ℝ) * α)) *
            e (2 * (m : ℝ) ^ 3 * α) * e (-(N : ℝ) * α)
        = ((a n₁ : ℂ) * (a n₂ : ℂ)) *
            (e ((n₁ : ℝ) * α) * e ((n₂ : ℝ) * α) * e (2 * (m : ℝ) ^ 3 * α) * e (-(N : ℝ) * α)) := by ring
      _ = ((a n₁ * a n₂ : ℝ) : ℂ) *
            e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 3 - (N : ℤ) : ℤ) : ℝ) * α) := by
          rw [heq]; push_cast; ring
  have hC : intervalIntegral (fun α : ℝ =>
        P_sum W_fn N α ^ 2 * F3_sum M α * e (-(N : ℝ) * α)) 0 1 volume =
      ((∑ m ∈ Finset.Icc 1 M, R_W_fn W_fn N (N - 2 * m ^ 3) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_congr fun α _ => hexpand α, integral_finset_sum_complex]
    · rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have h2m3 : 2 * m ^ 3 < N := by
        have := Nat.pow_le_pow_left (Finset.mem_Icc.mp hm).2 3
        omega
      set v : ℕ := N - 2 * m ^ 3
      rw [integral_finset_sum_complex]
      · have hstep : ∑ n₁ ∈ Finset.Icc 1 N,
            intervalIntegral (fun α : ℝ =>
              ∑ n₂ ∈ Finset.Icc 1 N, ((a n₁ * a n₂ : ℝ) : ℂ) *
                e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 3 - (N : ℤ) : ℤ) : ℝ) * α)) 0 1 volume =
            ∑ n₁ ∈ Finset.Icc 1 N, if n₁ < v then ((a n₁ * a (v - n₁) : ℝ) : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
          rw [Finset.mem_Icc] at hn₁
          rw [integral_finset_sum_complex]
          · have hinner : ∑ n₂ ∈ Finset.Icc 1 N,
                intervalIntegral (fun α : ℝ =>
                  ((a n₁ * a n₂ : ℝ) : ℂ) *
                    e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 3 - (N : ℤ) : ℤ) : ℝ) * α)) 0 1 volume =
                ∑ n₂ ∈ Finset.Icc 1 N,
                  if n₁ < v ∧ n₂ = v - n₁ then ((a n₁ * a n₂ : ℝ) : ℂ) else 0 := by
              refine Finset.sum_congr rfl fun n₂ hn₂ => ?_
              rw [Finset.mem_Icc] at hn₂
              rw [intervalIntegral.integral_const_mul, integral_e_int_01]
              have hiff : (n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 3 - (N : ℤ) = 0 ↔
                  (n₁ < v ∧ n₂ = v - n₁) := by
                have hm3z : ((2 * m ^ 3 : ℕ) : ℤ) = 2 * (m : ℤ) ^ 3 := by push_cast; rfl
                rw [← hm3z]
                dsimp only [v]
                omega
              split_ifs with h1 h2 h3
              · exact mul_one _
              · exact absurd (hiff.mp h1) h2
              · exact absurd (hiff.mpr h3) h1
              · exact mul_zero _
            rw [hinner]
            by_cases hlt : n₁ < v
            · simp only [hlt, true_and, ite_true]
              rw [Finset.sum_ite_eq' (Finset.Icc 1 N) (v - n₁)]
              have hmem : v - n₁ ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              simp [hmem]
            · simp [hlt]
          · intro n₂ _
            exact (continuous_const.mul
              (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
        rw [hstep]
        have ha0 : a 0 = 0 := by dsimp only [a]; simp [W_fn_zero]
        have hRW : R_W_fn W_fn N v =
            ∑ n₁ ∈ Finset.Icc 1 N, if n₁ < v then a n₁ * a (v - n₁) else 0 := by
          unfold R_W_fn
          change ∑ p ∈ Finset.range (v + 1), a p * a (v - p) =
            ∑ n₁ ∈ Finset.Icc 1 N, if n₁ < v then a n₁ * a (v - n₁) else 0
          rw [← Finset.sum_filter]
          have hfilt : (Finset.Icc 1 N).filter (fun n₁ => n₁ < v) = Finset.Ico 1 v := by
            ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
          rw [hfilt]
          have hsub : Finset.Ico 1 v ⊆ Finset.range (v + 1) := fun x hx => by
            rw [Finset.mem_Ico] at hx; rw [Finset.mem_range]; omega
          symm
          refine Finset.sum_subset hsub fun x hx hxnot => ?_
          rw [Finset.mem_range] at hx; rw [Finset.mem_Ico] at hxnot
          rcases (show x = 0 ∨ x = v by omega) with rfl | rfl <;> simp [ha0]
        rw [hRW, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun n₁ _ => by split_ifs <;> simp
      · intro n₁ _
        exact (continuous_sum_complex _ fun n₂ _ =>
          continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    · intro m _
      exact (continuous_sum_complex _ fun n₁ _ =>
        continuous_sum_complex _ fun n₂ _ =>
          continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [hC, Complex.ofReal_re]

/-! ## Section 2: Major-arc and minor-arc partition on `(1/Q, 1 + 1/Q]` -/

def arcIndex (R₀ : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 R₀).biUnion fun q =>
    ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a))

lemma mem_arcIndex {R₀ : ℕ} {x : ℕ × ℕ} :
    x ∈ arcIndex R₀ ↔ 1 ≤ x.1 ∧ x.1 ≤ R₀ ∧ 1 ≤ x.2 ∧ x.2 ≤ x.1 ∧ Nat.Coprime x.2 x.1 := by
  unfold arcIndex
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨q, ⟨hq1, hqR⟩, a, ⟨⟨ha1, haq⟩, hcop⟩, rfl⟩
    exact ⟨hq1, hqR, ha1, haq, hcop⟩
  · rintro ⟨hq1, hqR, ha1, haq, hcop⟩
    exact ⟨x.1, ⟨hq1, hqR⟩, x.2, ⟨⟨ha1, haq⟩, hcop⟩, Prod.ext rfl rfl⟩

def arcSet (Q q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / (q : ℝ) - 1 / ((q : ℝ) * (Q : ℝ)))
    ((a : ℝ) / (q : ℝ) + 1 / ((q : ℝ) * (Q : ℝ)))

def majorSet (R₀ Q : ℕ) : Set ℝ :=
  ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2

def minorSet (R₀ Q : ℕ) : Set ℝ :=
  Set.Ioc (1 / (Q : ℝ)) (1 + 1 / (Q : ℝ)) \ majorSet R₀ Q

lemma arcSet_disjoint {R₀ Q : ℕ} (h2R₀Q : 2 * R₀ < Q)
    {x y : ℕ × ℕ} (hx : x ∈ arcIndex R₀) (hy : y ∈ arcIndex R₀) (hne : x ≠ y) :
    Disjoint (arcSet Q x.1 x.2) (arcSet Q y.1 y.2) := by
  rw [Set.disjoint_left]
  intro α hαx hαy
  unfold arcSet at hαx hαy
  rw [Set.mem_Icc] at hαx hαy
  have hx' := mem_arcIndex.mp hx
  have hy' := mem_arcIndex.mp hy
  have hx1pos : (0 : ℝ) < (x.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy1pos : (0 : ℝ) < (y.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum_ne : (x.2 : ℤ) * (y.1 : ℤ) ≠ (y.2 : ℤ) * (x.1 : ℤ) := by
    intro heq
    have hnat : x.2 * y.1 = y.2 * x.1 := by exact_mod_cast heq
    have hd1 : x.1 ∣ y.1 := hx'.2.2.2.2.symm.dvd_of_dvd_mul_left ⟨y.2, by linarith⟩
    have hd2 : y.1 ∣ x.1 := hy'.2.2.2.2.symm.dvd_of_dvd_mul_left ⟨x.2, by linarith⟩
    have hq_eq : x.1 = y.1 := Nat.dvd_antisymm hd1 hd2
    have ha_eq : x.2 = y.2 := by
      rw [hq_eq] at hnat
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < y.1) hnat
    exact hne (Prod.ext hq_eq ha_eq)
  have hsep : 1 / ((x.1 : ℝ) * (y.1 : ℝ)) ≤ |(x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ)| := by
    have hsub : (x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ) =
        (((x.2 : ℤ) * (y.1 : ℤ) - (y.2 : ℤ) * (x.1 : ℤ) : ℤ) : ℝ) / ((x.1 : ℝ) * (y.1 : ℝ)) := by
      push_cast; field_simp [hx1pos.ne', hy1pos.ne']
    rw [hsub, abs_div, abs_of_pos (mul_pos hx1pos hy1pos)]
    apply div_le_div_of_nonneg_right _ (mul_pos hx1pos hy1pos).le
    have h1z : (1 : ℤ) ≤ |(x.2 : ℤ) * (y.1 : ℤ) - (y.2 : ℤ) * (x.1 : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr hnum_ne)
    have h1r : (1 : ℝ) ≤ ((|(x.2 : ℤ) * (y.1 : ℤ) - (y.2 : ℤ) * (x.1 : ℤ)| : ℤ) : ℝ) := by
      exact_mod_cast h1z
    simpa [Int.cast_abs] using h1r
  have htri : |(x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ)| ≤
      1 / ((x.1 : ℝ) * (Q : ℝ)) + 1 / ((y.1 : ℝ) * (Q : ℝ)) := by
    rw [abs_le]; constructor <;> linarith
  have hrad_lt : 1 / ((x.1 : ℝ) * (Q : ℝ)) + 1 / ((y.1 : ℝ) * (Q : ℝ)) < 1 / ((x.1 : ℝ) * (y.1 : ℝ)) := by
    have hsum : 1 / ((x.1 : ℝ) * (Q : ℝ)) + 1 / ((y.1 : ℝ) * (Q : ℝ)) =
        ((x.1 : ℝ) + (y.1 : ℝ)) / ((x.1 : ℝ) * (y.1 : ℝ) * (Q : ℝ)) := by
      field_simp [hx1pos.ne', hy1pos.ne', hQpos.ne']; ring
    rw [hsum, div_lt_div_iff₀ (by positivity) (mul_pos hx1pos hy1pos)]
    have hxyQ : (x.1 : ℝ) + (y.1 : ℝ) < (Q : ℝ) := by
      have : x.1 + y.1 < Q := by omega
      exact_mod_cast this
    nlinarith [mul_pos hx1pos hy1pos]
  linarith

lemma arcSet_subset_Ioc {R₀ Q : ℕ} (h2R₀Q : 2 * R₀ < Q)
    {x : ℕ × ℕ} (hx : x ∈ arcIndex R₀) :
    arcSet Q x.1 x.2 ⊆ Set.Ioc (1 / (Q : ℝ)) (1 + 1 / (Q : ℝ)) := by
  intro α hα
  unfold arcSet at hα
  rw [Set.mem_Icc] at hα
  rw [Set.mem_Ioc]
  have hx' := mem_arcIndex.mp hx
  have hqpos : (0 : ℝ) < (x.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hleft : 1 / (Q : ℝ) < (x.2 : ℝ) / (x.1 : ℝ) - 1 / ((x.1 : ℝ) * (Q : ℝ)) := by
    have ha1 : (1 : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast hx'.2.2.1
    have h1 : 1 / (x.1 : ℝ) ≤ (x.2 : ℝ) / (x.1 : ℝ) := div_le_div_of_nonneg_right ha1 hqpos.le
    have h2 : 1 / (Q : ℝ) + 1 / ((x.1 : ℝ) * (Q : ℝ)) < 1 / (x.1 : ℝ) := by
      have hsum : 1 / (Q : ℝ) + 1 / ((x.1 : ℝ) * (Q : ℝ)) =
          ((x.1 : ℝ) + 1) / ((x.1 : ℝ) * (Q : ℝ)) := by
        field_simp [hqpos.ne', hQpos.ne']
      rw [hsum, div_lt_div_iff₀ (mul_pos hqpos hQpos) hqpos]
      have hq1Q : (x.1 : ℝ) + 1 < (Q : ℝ) := by
        have : x.1 + 1 < Q := by omega
        exact_mod_cast this
      nlinarith
    linarith
  have hright : (x.2 : ℝ) / (x.1 : ℝ) + 1 / ((x.1 : ℝ) * (Q : ℝ)) ≤ 1 + 1 / (Q : ℝ) := by
    have haq : (x.2 : ℝ) / (x.1 : ℝ) ≤ 1 := (div_le_one hqpos).mpr (by exact_mod_cast hx'.2.2.2.1)
    have h1q : 1 / ((x.1 : ℝ) * (Q : ℝ)) ≤ 1 / (Q : ℝ) :=
      one_div_le_one_div_of_le hQpos (by
        have : (1 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hx'.1
        nlinarith)
    linarith
  exact ⟨lt_of_lt_of_le hleft hα.1, hα.2.trans hright⟩

lemma sum_arcIndex_nested {α : Type*} [AddCommMonoid α] (R₀ : ℕ) (f : ℕ × ℕ → α) :
    ∑ x ∈ arcIndex R₀, f x =
      ∑ q ∈ Finset.Icc 1 R₀, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), f (q, a) := by
  unfold arcIndex
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_image]
    intro a₁ _ a₂ _ h; injection h
  · intro q₁ _ q₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Finset.mem_image] at hz₁ hz₂
    rcases hz₁ with ⟨_, _, rfl⟩
    rcases hz₂ with ⟨_, _, h⟩
    injection h with hq _
    exact hne hq.symm

lemma major_minor_integral_split {R₀ Q : ℕ} (h2R₀Q : 2 * R₀ < Q)
    (F : ℝ → ℂ) (hFcont : Continuous F) (hFper : Function.Periodic F 1) :
    intervalIntegral F 0 1 volume =
      (∑ q ∈ Finset.Icc 1 R₀,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          intervalIntegral (fun β : ℝ => F ((a : ℝ) / (q : ℝ) + β))
            (-(1 / ((q : ℝ) * (Q : ℝ)))) (1 / ((q : ℝ) * (Q : ℝ))) volume) +
      ∫ α in minorSet R₀ Q, F α := by
  have hper_eq : intervalIntegral F 0 1 volume =
      intervalIntegral F (1 / (Q : ℝ)) (1 + 1 / (Q : ℝ)) volume := by
    have h := (hFper.intervalIntegral_add_eq (1 / (Q : ℝ)) 0).symm
    rw [zero_add, add_comm (1 / (Q : ℝ)) 1] at h
    exact h
  rw [hper_eq, intervalIntegral.integral_of_le (by linarith)]
  have hmaj_sub : majorSet R₀ Q ⊆ Set.Ioc (1 / (Q : ℝ)) (1 + 1 / (Q : ℝ)) := by
    intro α hα
    rw [majorSet, Set.mem_iUnion₂] at hα
    rcases hα with ⟨x, hx, hαx⟩
    exact arcSet_subset_Ioc h2R₀Q hx hαx
  have hmaj_meas : MeasurableSet (majorSet R₀ Q) :=
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc
  have hmin_meas : MeasurableSet (minorSet R₀ Q) := measurableSet_Ioc.diff hmaj_meas
  have hunion : majorSet R₀ Q ∪ minorSet R₀ Q = Set.Ioc (1 / (Q : ℝ)) (1 + 1 / (Q : ℝ)) :=
    Set.union_sdiff_cancel hmaj_sub
  have hdisj_mm : Disjoint (majorSet R₀ Q) (minorSet R₀ Q) := disjoint_sdiff_self_right
  have hint_Ioc : IntegrableOn F (Set.Ioc (1 / (Q : ℝ)) (1 + 1 / (Q : ℝ))) volume :=
    hFcont.integrableOn_Ioc
  have hint_maj : IntegrableOn F (majorSet R₀ Q) volume := hint_Ioc.mono_set hmaj_sub
  have hint_min : IntegrableOn F (minorSet R₀ Q) volume := hint_Ioc.mono_set Set.sdiff_subset
  rw [← hunion, MeasureTheory.setIntegral_union hdisj_mm hmin_meas hint_maj hint_min]
  congr 1
  have hbi : ∫ α in majorSet R₀ Q, F α = ∑ x ∈ arcIndex R₀, ∫ α in arcSet Q x.1 x.2, F α :=
    MeasureTheory.integral_biUnion_finset (arcIndex R₀)
      (fun _ _ => measurableSet_Icc)
      (fun x hx y hy hne => arcSet_disjoint h2R₀Q hx hy hne)
      (fun x hx => hint_Ioc.mono_set (arcSet_subset_Ioc h2R₀Q hx))
  rw [hbi, sum_arcIndex_nested]
  refine Finset.sum_congr rfl fun q hq => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold arcSet
  have hrad0 : (0 : ℝ) ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by positivity
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hcomp := intervalIntegral.integral_comp_add_left (f := F)
    (a := -(1 / ((q : ℝ) * (Q : ℝ)))) (b := 1 / ((q : ℝ) * (Q : ℝ))) (d := (a : ℝ) / (q : ℝ))
  have ha : (a : ℝ) / (q : ℝ) + -(1 / ((q : ℝ) * (Q : ℝ))) =
      (a : ℝ) / (q : ℝ) - 1 / ((q : ℝ) * (Q : ℝ)) := by ring
  rw [ha] at hcomp
  exact hcomp.symm

/-! ## Section 3: Minor-arc and major-arc replacement error bounds -/

lemma minor_integral_bound {C_w η : ℝ} (hCw : 0 < C_w)
    (hWeyl : ∀ (M R₀ Q : ℕ) (α : ℝ),
      2 ≤ M → 2 ≤ R₀ → R₀ ≤ M → 2 * R₀ < Q → R₀ * Q ≤ M ^ 3 →
      1 / (Q : ℝ) < α → α ≤ 1 + 1 / (Q : ℝ) →
      (∀ q ∈ Finset.Icc 1 R₀, ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        |α - (a : ℝ) / (q : ℝ)| > 1 / ((q : ℝ) * (Q : ℝ))) →
      ‖F3_sum M α‖ ≤ C_w * (M : ℝ) ^ (1 + η) * (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) *
        (R₀ : ℝ) ^ (-(1 / 4 : ℝ)))
    {N M R₀ Q : ℕ} (hN2 : 2 ≤ N) (hM2 : 2 ≤ M) (hR₀2 : 2 ≤ R₀)
    (hR₀M : R₀ ≤ M) (h2R₀Q : 2 * R₀ < Q) (hR₀QM3 : R₀ * Q ≤ M ^ 3) :
    ‖∫ α in minorSet R₀ Q, P_sum W_fn N α ^ 2 * F3_sum M α * e (-(N : ℝ) * α)‖ ≤
      (C_w * (M : ℝ) ^ (1 + η) * (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) *
        (R₀ : ℝ) ^ (-(1 / 4 : ℝ))) * (2 * (N : ℝ) * Real.log (N : ℝ)) := by
  set B : ℝ := C_w * (M : ℝ) ^ (1 + η) * (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) *
    (R₀ : ℝ) ^ (-(1 / 4 : ℝ))
  have hlogM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hBnn : 0 ≤ B := by dsimp only [B]; positivity
  have hPcont : Continuous (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) :=
    (continuous_norm.comp (P_sum_continuous W_fn N)).pow 2
  have hFcont : Continuous (fun α : ℝ => P_sum W_fn N α ^ 2 * F3_sum M α * e (-(N : ℝ) * α)) :=
    (((P_sum_continuous W_fn N).pow 2).mul (F3_sum_continuous M)).mul
      (continuous_e.comp (continuous_const.mul continuous_id))
  have hmin_sub : minorSet R₀ Q ⊆ Set.Ioc (1 / (Q : ℝ)) (1 + 1 / (Q : ℝ)) := Set.sdiff_subset
  have hmin_meas : MeasurableSet (minorSet R₀ Q) :=
    measurableSet_Ioc.diff (Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc)
  have hint_P_Ioc : IntegrableOn (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2)
      (Set.Ioc (1 / (Q : ℝ)) (1 + 1 / (Q : ℝ))) volume := hPcont.integrableOn_Ioc
  have hint_P_min : IntegrableOn (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) (minorSet R₀ Q) volume :=
    hint_P_Ioc.mono_set hmin_sub
  have hint_F_min : IntegrableOn (fun α : ℝ =>
      ‖P_sum W_fn N α ^ 2 * F3_sum M α * e (-(N : ℝ) * α)‖) (minorSet R₀ Q) volume :=
    ((continuous_norm.comp hFcont).integrableOn_Ioc).mono_set hmin_sub
  have h1 : ‖∫ α in minorSet R₀ Q, P_sum W_fn N α ^ 2 * F3_sum M α * e (-(N : ℝ) * α)‖ ≤
      ∫ α in minorSet R₀ Q, ‖P_sum W_fn N α ^ 2 * F3_sum M α * e (-(N : ℝ) * α)‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have h2 : ∫ α in minorSet R₀ Q, ‖P_sum W_fn N α ^ 2 * F3_sum M α * e (-(N : ℝ) * α)‖ ≤
      ∫ α in minorSet R₀ Q, B * ‖P_sum W_fn N α‖ ^ 2 := by
    refine MeasureTheory.setIntegral_mono_on hint_F_min (hint_P_min.const_mul B) hmin_meas ?_
    intro α hα
    rw [norm_mul, norm_mul, norm_pow, norm_e, mul_one]
    have hα_Ioc : 1 / (Q : ℝ) < α ∧ α ≤ 1 + 1 / (Q : ℝ) := Set.mem_Ioc.mp hα.1
    have hα_minor : ∀ q ∈ Finset.Icc 1 R₀, ∀ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        |α - (a : ℝ) / (q : ℝ)| > 1 / ((q : ℝ) * (Q : ℝ)) := by
      intro q hq a ha
      have hmem : (q, a) ∈ arcIndex R₀ := by
        rw [mem_arcIndex]
        exact ⟨(Finset.mem_Icc.mp hq).1, (Finset.mem_Icc.mp hq).2,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2, (Finset.mem_filter.mp ha).2⟩
      have hnot : α ∉ arcSet Q q a := fun h => hα.2 (Set.mem_iUnion₂.mpr ⟨(q, a), hmem, h⟩)
      unfold arcSet at hnot
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      have hrad_pos : (0 : ℝ) < 1 / ((q : ℝ) * (Q : ℝ)) := by
        have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
        have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      rcases hnot with hlt | hgt
      · rw [gt_iff_lt, abs_of_neg (by linarith)]; linarith
      · rw [gt_iff_lt, abs_of_pos (by linarith)]; linarith
    have hF3 := hWeyl M R₀ Q α hM2 hR₀2 hR₀M h2R₀Q hR₀QM3 hα_Ioc.1 hα_Ioc.2 hα_minor
    calc ‖P_sum W_fn N α‖ ^ 2 * ‖F3_sum M α‖
        ≤ ‖P_sum W_fn N α‖ ^ 2 * B := mul_le_mul_of_nonneg_left hF3 (sq_nonneg _)
      _ = B * ‖P_sum W_fn N α‖ ^ 2 := mul_comm _ _
  have h3 : ∫ α in minorSet R₀ Q, B * ‖P_sum W_fn N α‖ ^ 2 ≤
      B * ∫ α in Set.Ioc (1 / (Q : ℝ)) (1 + 1 / (Q : ℝ)), ‖P_sum W_fn N α‖ ^ 2 := by
    rw [MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hBnn
    exact MeasureTheory.setIntegral_mono_set hint_P_Ioc
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hmin_sub)
  have h4 : ∫ α in Set.Ioc (1 / (Q : ℝ)) (1 + 1 / (Q : ℝ)), ‖P_sum W_fn N α‖ ^ 2 =
      intervalIntegral (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) 0 1 volume := by
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have hper : Function.Periodic (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) 1 := fun α => by
      dsimp only; rw [P_sum_periodic W_fn N α]
    have h := hper.intervalIntegral_add_eq (1 / (Q : ℝ)) 0
    rw [zero_add, add_comm (1 / (Q : ℝ)) 1] at h
    exact h
  calc ‖∫ α in minorSet R₀ Q, P_sum W_fn N α ^ 2 * F3_sum M α * e (-(N : ℝ) * α)‖
      ≤ B * ∫ α in Set.Ioc (1 / (Q : ℝ)) (1 + 1 / (Q : ℝ)), ‖P_sum W_fn N α‖ ^ 2 := (h1.trans h2).trans h3
    _ = B * intervalIntegral (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) 0 1 volume := by rw [h4]
    _ ≤ B * (2 * (N : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (parseval_P_le N hN2) hBnn

lemma integral_mul_le_sqrt_mul_sqrt {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g) (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) :
    intervalIntegral (fun x => f x * g x) a b volume ≤
      Real.sqrt (intervalIntegral (fun x => f x ^ 2) a b volume) *
        Real.sqrt (intervalIntegral (fun x => g x ^ 2) a b volume) := by
  have hint_fg : IntervalIntegrable (fun x => f x * g x) volume a b :=
    (hf_cont.mul hg_cont).intervalIntegrable a b
  have hint_f2 : IntervalIntegrable (fun x => f x ^ 2) volume a b :=
    (hf_cont.pow 2).intervalIntegrable a b
  have hint_g2 : IntervalIntegrable (fun x => g x ^ 2) volume a b :=
    (hg_cont.pow 2).intervalIntegrable a b
  set A : ℝ := intervalIntegral (fun x => f x ^ 2) a b volume
  set B : ℝ := intervalIntegral (fun x => g x ^ 2) a b volume
  set I : ℝ := intervalIntegral (fun x => f x * g x) a b volume
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg (f x)
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg (g x)
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hab fun x _ => mul_nonneg (hf_nn x) (hg_nn x)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * I + B := by
    intro t
    have hpt : ∀ x ∈ Set.Icc a b, 0 ≤ (t * f x - g x) ^ 2 := fun x _ => sq_nonneg _
    have h1 : 0 ≤ intervalIntegral (fun x => (t * f x - g x) ^ 2) a b volume :=
      intervalIntegral.integral_nonneg hab hpt
    have h2 : intervalIntegral (fun x => (t * f x - g x) ^ 2) a b volume =
        t ^ 2 * A - 2 * t * I + B := by
      have hexp : ∀ x, (t * f x - g x) ^ 2 = t ^ 2 * f x ^ 2 + (-(2 * t) * (f x * g x) + g x ^ 2) :=
        fun x => by ring
      simp_rw [hexp]
      rw [intervalIntegral.integral_add (hint_f2.const_mul _)
          ((hint_fg.const_mul _).add hint_g2),
        intervalIntegral.integral_add (hint_fg.const_mul _) hint_g2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp only [A, B, I]; ring
    linarith
  have hI2 : I ^ 2 ≤ A * B := by
    by_cases hA : A = 0
    · have h0 : ∀ t : ℝ, 0 ≤ -2 * t * I + B := fun t => by
        have := hquad t; rw [hA, mul_zero, zero_sub] at this; linarith
      have hIeq : I = 0 := by
        by_contra hIne
        have hIpos : 0 < I := lt_of_le_of_ne hI0 (Ne.symm hIne)
        have := h0 ((B + 1) / (2 * I))
        have heq : -2 * ((B + 1) / (2 * I)) * I + B = -1 := by field_simp [hIpos.ne']; ring
        linarith
      rw [hIeq, hA]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA)
      have := hquad (I / A)
      have heq : (I / A) ^ 2 * A - 2 * (I / A) * I + B = (A * B - I ^ 2) / A := by
        field_simp [hApos.ne']; ring
      rw [heq] at this
      have hnum : 0 ≤ A * B - I ^ 2 := by
        have := mul_nonneg this hApos.le
        rwa [div_mul_cancel₀ _ hApos.ne'] at this
      linarith
  have hsq : I ≤ Real.sqrt (A * B) := Real.le_sqrt_of_sq_le hI2
  rwa [Real.sqrt_mul hA0] at hsq

lemma major_P_sq_sum_le {N R₀ Q : ℕ} (hN2 : 2 ≤ N) (h2R₀Q : 2 * R₀ < Q) :
    ∑ q ∈ Finset.Icc 1 R₀,
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        intervalIntegral (fun β : ℝ => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β)‖ ^ 2)
          (-(1 / ((q : ℝ) * (Q : ℝ)))) (1 / ((q : ℝ) * (Q : ℝ))) volume ≤
      2 * (N : ℝ) * Real.log (N : ℝ) := by
  have hPcont : Continuous (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) :=
    (continuous_norm.comp (P_sum_continuous W_fn N)).pow 2
  have hint_Ioc : IntegrableOn (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2)
      (Set.Ioc (1 / (Q : ℝ)) (1 + 1 / (Q : ℝ))) volume := hPcont.integrableOn_Ioc
  have hbi : ∫ α in majorSet R₀ Q, ‖P_sum W_fn N α‖ ^ 2 =
      ∑ x ∈ arcIndex R₀, ∫ α in arcSet Q x.1 x.2, ‖P_sum W_fn N α‖ ^ 2 :=
    MeasureTheory.integral_biUnion_finset (arcIndex R₀)
      (fun _ _ => measurableSet_Icc)
      (fun x hx y hy hne => arcSet_disjoint h2R₀Q hx hy hne)
      (fun x hx => hint_Ioc.mono_set (arcSet_subset_Ioc h2R₀Q hx))
  have hlhs : ∑ q ∈ Finset.Icc 1 R₀,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          intervalIntegral (fun β : ℝ => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β)‖ ^ 2)
            (-(1 / ((q : ℝ) * (Q : ℝ)))) (1 / ((q : ℝ) * (Q : ℝ))) volume =
      ∫ α in majorSet R₀ Q, ‖P_sum W_fn N α‖ ^ 2 := by
    rw [hbi, sum_arcIndex_nested]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
    unfold arcSet
    have hrad0 : (0 : ℝ) ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by positivity
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hcomp := intervalIntegral.integral_comp_add_left (f := fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2)
      (a := -(1 / ((q : ℝ) * (Q : ℝ)))) (b := 1 / ((q : ℝ) * (Q : ℝ))) (d := (a : ℝ) / (q : ℝ))
    have ha : (a : ℝ) / (q : ℝ) + -(1 / ((q : ℝ) * (Q : ℝ))) =
        (a : ℝ) / (q : ℝ) - 1 / ((q : ℝ) * (Q : ℝ)) := by ring
    rw [ha] at hcomp
    exact hcomp
  rw [hlhs]
  have hmaj_sub : majorSet R₀ Q ⊆ Set.Ioc (1 / (Q : ℝ)) (1 + 1 / (Q : ℝ)) := by
    intro α hα
    rw [majorSet, Set.mem_iUnion₂] at hα
    rcases hα with ⟨x, hx, hαx⟩
    exact arcSet_subset_Ioc h2R₀Q hx hαx
  have hmono : ∫ α in majorSet R₀ Q, ‖P_sum W_fn N α‖ ^ 2 ≤
      ∫ α in Set.Ioc (1 / (Q : ℝ)) (1 + 1 / (Q : ℝ)), ‖P_sum W_fn N α‖ ^ 2 :=
    MeasureTheory.setIntegral_mono_set hint_Ioc
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hmaj_sub)
  have hper_eq : ∫ α in Set.Ioc (1 / (Q : ℝ)) (1 + 1 / (Q : ℝ)), ‖P_sum W_fn N α‖ ^ 2 =
      intervalIntegral (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) 0 1 volume := by
    rw [← intervalIntegral.integral_of_le (by linarith)]
    have hper : Function.Periodic (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) 1 := fun α => by
      dsimp only; rw [P_sum_periodic W_fn N α]
    have h := hper.intervalIntegral_add_eq (1 / (Q : ℝ)) 0
    rw [zero_add, add_comm (1 / (Q : ℝ)) 1] at h
    exact h
  exact (hmono.trans_eq hper_eq).trans (parseval_P_le N hN2)

lemma continuous_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    intervalIntegral (fun x => ∑ i ∈ s, f i x) a b volume =
      ∑ i ∈ s, intervalIntegral (f i) a b volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hfi : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, Continuous (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum_cont : Continuous (fun x => ∑ j ∈ s, f j x) := continuous_sum_real s f hfs
    simp_rw [Finset.sum_insert his]
    rw [intervalIntegral.integral_add (hfi.intervalIntegrable a b) (hsum_cont.intervalIntegrable a b), ih hfs]

lemma major_arc_single_diff_le (N M q Q a : ℕ) :
    let Δ : ℝ := 1 / ((q : ℝ) * (Q : ℝ))
    let E_v : ℝ := intervalIntegral (fun β : ℝ =>
      ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2) (-Δ) Δ volume
    let P_v : ℝ := intervalIntegral (fun β : ℝ =>
      ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β)‖ ^ 2) (-Δ) Δ volume
    ‖intervalIntegral (fun β : ℝ =>
      (P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
        F3_sum M ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
      (-Δ) Δ volume‖ ≤
    (M : ℝ) * (2 * Real.sqrt E_v * Real.sqrt P_v + E_v) := by
  intro Δ E_v P_v
  have hΔ0 : 0 ≤ Δ := by positivity
  let fE : ℝ → ℝ := fun β => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖
  let fP : ℝ → ℝ := fun β => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β)‖
  have hfE_cont : Continuous fE :=
    continuous_norm.comp (((P_sum_continuous W_fn N).comp
      (continuous_const.add continuous_id)).sub (M_arc_continuous W_fn N q))
  have hfP_cont : Continuous fP :=
    continuous_norm.comp ((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id))
  have hcont_orig : Continuous (fun β : ℝ =>
      ‖(P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
        F3_sum M ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖) :=
    continuous_norm.comp ((((((P_sum_continuous W_fn N).comp
      (continuous_const.add continuous_id)).pow 2).sub ((M_arc_continuous W_fn N q).pow 2)).mul
      ((F3_sum_continuous M).comp (continuous_const.add continuous_id))).mul
      (continuous_e.comp (continuous_const.mul (continuous_const.add continuous_id))))
  have hpt : ∀ β : ℝ,
      ‖(P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
        F3_sum M ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖ ≤
      (M : ℝ) * (2 * (fE β * fP β) + fE β ^ 2) := by
    intro β
    rw [norm_mul, norm_mul, norm_e, mul_one]
    set zP := P_sum W_fn N ((a : ℝ) / (q : ℝ) + β)
    set zM := M_arc_fn W_fn N q β
    have hfac : zP ^ 2 - zM ^ 2 = (zP - zM) * (2 * zP - (zP - zM)) := by ring
    have hdiff_le : ‖zP ^ 2 - zM ^ 2‖ ≤ 2 * (fE β * fP β) + fE β ^ 2 := by
      rw [hfac, norm_mul]
      have htri : ‖2 * zP - (zP - zM)‖ ≤ 2 * ‖zP‖ + ‖zP - zM‖ := by
        refine (norm_sub_le (2 * zP) (zP - zM)).trans_eq ?_
        rw [norm_mul, Complex.norm_ofNat]
      calc ‖zP - zM‖ * ‖2 * zP - (zP - zM)‖
          ≤ ‖zP - zM‖ * (2 * ‖zP‖ + ‖zP - zM‖) := mul_le_mul_of_nonneg_left htri (norm_nonneg _)
        _ = 2 * (fE β * fP β) + fE β ^ 2 := by dsimp only [fE, fP, zP, zM]; ring
    have hF3 := norm_F3_sum_le M ((a : ℝ) / (q : ℝ) + β)
    calc ‖zP ^ 2 - zM ^ 2‖ * ‖F3_sum M ((a : ℝ) / (q : ℝ) + β)‖
        ≤ (2 * (fE β * fP β) + fE β ^ 2) * (M : ℝ) :=
          mul_le_mul hdiff_le hF3 (norm_nonneg _) (by positivity)
      _ = (M : ℝ) * (2 * (fE β * fP β) + fE β ^ 2) := mul_comm _ _
  have hcs := integral_mul_le_sqrt_mul_sqrt (by linarith : -Δ ≤ Δ) hfE_cont hfP_cont
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hint1 : IntervalIntegrable (fun β => 2 * (fE β * fP β)) volume (-Δ) Δ :=
    (continuous_const.mul (hfE_cont.mul hfP_cont)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun β => fE β ^ 2) volume (-Δ) Δ :=
    (hfE_cont.pow 2).intervalIntegrable _ _
  calc ‖intervalIntegral _ (-Δ) Δ volume‖
      ≤ intervalIntegral (fun β =>
          ‖(P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
            F3_sum M ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))‖)
          (-Δ) Δ volume :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ intervalIntegral (fun β => (M : ℝ) * (2 * (fE β * fP β) + fE β ^ 2)) (-Δ) Δ volume :=
        intervalIntegral.integral_mono_on (by linarith) (hcont_orig.intervalIntegrable _ _)
          ((continuous_const.mul ((continuous_const.mul (hfE_cont.mul hfP_cont)).add
            (hfE_cont.pow 2))).intervalIntegrable _ _) fun β _ => hpt β
    _ = (M : ℝ) * (2 * intervalIntegral (fun β => fE β * fP β) (-Δ) Δ volume + E_v) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2,
          intervalIntegral.integral_const_mul]
    _ ≤ (M : ℝ) * (2 * (Real.sqrt E_v * Real.sqrt P_v) + E_v) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)
        have h2 := mul_le_mul_of_nonneg_left hcs (by norm_num : (0 : ℝ) ≤ 2)
        linarith only [h2]
    _ = (M : ℝ) * (2 * Real.sqrt E_v * Real.sqrt P_v + E_v) := by ring

lemma sum_arcIndex_cs_agg (R₀ M : ℕ) (E P : ℕ × ℕ → ℝ) (BE BP : ℝ)
    (hE_nn : ∀ x ∈ arcIndex R₀, 0 ≤ E x) (hP_nn : ∀ x ∈ arcIndex R₀, 0 ≤ P x)
    (hsum_E : ∑ x ∈ arcIndex R₀, E x ≤ BE) (hsum_P : ∑ x ∈ arcIndex R₀, P x ≤ BP) :
    ∑ q ∈ Finset.Icc 1 R₀,
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        (M : ℝ) * (2 * Real.sqrt (E (q, a)) * Real.sqrt (P (q, a)) + E (q, a)) ≤
    (M : ℝ) * (2 * Real.sqrt BE * Real.sqrt BP + BE) := by
  have hsum_cs : ∑ x ∈ arcIndex R₀, Real.sqrt (E x) * Real.sqrt (P x) ≤
      Real.sqrt (∑ x ∈ arcIndex R₀, E x) * Real.sqrt (∑ x ∈ arcIndex R₀, P x) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (arcIndex R₀)
      (fun x => Real.sqrt (E x)) (fun x => Real.sqrt (P x))
    have hEsq : ∑ x ∈ arcIndex R₀, Real.sqrt (E x) ^ 2 = ∑ x ∈ arcIndex R₀, E x :=
      Finset.sum_congr rfl fun x hx => Real.sq_sqrt (hE_nn x hx)
    have hPsq : ∑ x ∈ arcIndex R₀, Real.sqrt (P x) ^ 2 = ∑ x ∈ arcIndex R₀, P x :=
      Finset.sum_congr rfl fun x hx => Real.sq_sqrt (hP_nn x hx)
    rw [hEsq, hPsq] at hsq
    have hE0 : 0 ≤ ∑ x ∈ arcIndex R₀, E x := Finset.sum_nonneg hE_nn
    have hle : ∑ x ∈ arcIndex R₀, Real.sqrt (E x) * Real.sqrt (P x) ≤
        Real.sqrt ((∑ x ∈ arcIndex R₀, E x) * (∑ x ∈ arcIndex R₀, P x)) :=
      Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_mul hE0] at hle
  rw [← sum_arcIndex_nested R₀ (fun x => (M : ℝ) * (2 * Real.sqrt (E x) * Real.sqrt (P x) + E x))]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have h2sum : ∑ x ∈ arcIndex R₀, 2 * Real.sqrt (E x) * Real.sqrt (P x) =
      2 * ∑ x ∈ arcIndex R₀, Real.sqrt (E x) * Real.sqrt (P x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => mul_assoc 2 _ _
  rw [h2sum]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)
  have hsq : Real.sqrt (∑ x ∈ arcIndex R₀, E x) * Real.sqrt (∑ x ∈ arcIndex R₀, P x) ≤
      Real.sqrt BE * Real.sqrt BP :=
    mul_le_mul (Real.sqrt_le_sqrt hsum_E) (Real.sqrt_le_sqrt hsum_P)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h1 : 2 * ∑ x ∈ arcIndex R₀, Real.sqrt (E x) * Real.sqrt (P x) ≤
      2 * Real.sqrt BE * Real.sqrt BP := by
    calc 2 * ∑ x ∈ arcIndex R₀, Real.sqrt (E x) * Real.sqrt (P x)
        ≤ 2 * (Real.sqrt (∑ x ∈ arcIndex R₀, E x) * Real.sqrt (∑ x ∈ arcIndex R₀, P x)) :=
          mul_le_mul_of_nonneg_left hsum_cs (by norm_num)
      _ ≤ 2 * (Real.sqrt BE * Real.sqrt BP) := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = 2 * Real.sqrt BE * Real.sqrt BP := (mul_assoc _ _ _).symm
  exact add_le_add h1 hsum_E

lemma major_replacement_error_bound {C_gal : ℝ} (hCgal : 0 < C_gal)
    {N M R₀ Q : ℕ} (hN2 : 2 ≤ N) (h2R₀Q : 2 * R₀ < Q)
    (hGal : ∀ q ∈ Finset.Icc 1 R₀,
      intervalIntegral (fun β : ℝ =>
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
        (-(1 / ((q : ℝ) * (Q : ℝ)))) (1 / ((q : ℝ) * (Q : ℝ))) volume ≤
      C_gal * (q : ℝ) * (1 / ((q : ℝ) * (Q : ℝ))) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :
    ‖∑ q ∈ Finset.Icc 1 R₀,
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        intervalIntegral (fun β : ℝ =>
          (P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
            F3_sum M ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
          (-(1 / ((q : ℝ) * (Q : ℝ)))) (1 / ((q : ℝ) * (Q : ℝ))) volume‖ ≤
      (M : ℝ) * (2 * Real.sqrt (C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (Q : ℝ)) *
          Real.sqrt (2 * (N : ℝ) * Real.log (N : ℝ)) +
        C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (Q : ℝ)) := by
  let E_qa : ℕ × ℕ → ℝ := fun x =>
    intervalIntegral (fun β : ℝ =>
      ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) - M_arc_fn W_fn N x.1 β‖ ^ 2)
      (-(1 / ((x.1 : ℝ) * (Q : ℝ)))) (1 / ((x.1 : ℝ) * (Q : ℝ))) volume
  let P_qa : ℕ × ℕ → ℝ := fun x =>
    intervalIntegral (fun β : ℝ =>
      ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β)‖ ^ 2)
      (-(1 / ((x.1 : ℝ) * (Q : ℝ)))) (1 / ((x.1 : ℝ) * (Q : ℝ))) volume
  have hE_nn : ∀ x ∈ arcIndex R₀, 0 ≤ E_qa x := fun x _ => by
    have h0 : (0 : ℝ) ≤ 1 / ((x.1 : ℝ) * (Q : ℝ)) := by positivity
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hP_nn : ∀ x ∈ arcIndex R₀, 0 ≤ P_qa x := fun x _ => by
    have h0 : (0 : ℝ) ≤ 1 / ((x.1 : ℝ) * (Q : ℝ)) := by positivity
    exact intervalIntegral.integral_nonneg (by linarith) fun _ _ => sq_nonneg _
  have hsum_E : ∑ x ∈ arcIndex R₀, E_qa x ≤
      C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (Q : ℝ) := by
    rw [sum_arcIndex_nested]
    have hq_le : ∀ q ∈ Finset.Icc 1 R₀,
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), E_qa (q, a) ≤
        C_gal * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (Q : ℝ) := by
      intro q hq
      have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hq).1
      have hlin : ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), E_qa (q, a) =
          intervalIntegral (fun β : ℝ =>
            ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
              ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
            (-(1 / ((q : ℝ) * (Q : ℝ)))) (1 / ((q : ℝ) * (Q : ℝ))) volume := by
        symm
        exact integral_finset_sum_real _ _ _ _ fun a _ =>
          (continuous_norm.comp (((P_sum_continuous W_fn N).comp
            (continuous_const.add continuous_id)).sub (M_arc_continuous W_fn N q))).pow 2
      rw [hlin]
      refine (hGal q hq).trans_eq ?_
      field_simp [hqpos.ne']
    calc ∑ q ∈ Finset.Icc 1 R₀, ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), E_qa (q, a)
        ≤ ∑ _q ∈ Finset.Icc 1 R₀, (C_gal * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (Q : ℝ)) :=
          Finset.sum_le_sum hq_le
      _ = (R₀ : ℝ) * (C_gal * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (Q : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = C_gal * (R₀ : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (Q : ℝ) := by ring
  have hsum_P : ∑ x ∈ arcIndex R₀, P_qa x ≤ 2 * (N : ℝ) * Real.log (N : ℝ) := by
    rw [sum_arcIndex_nested]
    exact major_P_sq_sum_le hN2 h2R₀Q
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => major_arc_single_diff_le N M q Q a))).trans ?_
  exact sum_arcIndex_cs_agg R₀ M E_qa P_qa _ _ hE_nn hP_nn hsum_E hsum_P

/-! ## Section 4: Cauchy-Schwarz positive density and asymptotic bounds -/

lemma cauchy_schwarz_positive_density {N M : ℕ} {c₀ C₁ C₂ : ℝ}
    (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hMpos : 0 < M) (hNpos : 0 < N)
    (h2M3 : 2 * M ^ 3 < N)
    (hsum_lower : (c₀ / 2) * ((M : ℝ) * (N : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 M, R_W_fn W_fn N (N - 2 * m ^ 3))
    (S : ℕ → ℝ)
    (hS_bound : ∀ m ∈ Finset.Icc 1 M, 0 ≤ S m ∧ R_W_fn W_fn N (N - 2 * m ^ 3) ≤ C₁ * (N : ℝ) * S m)
    (hS_L2 : ∑ m ∈ Finset.Icc 1 M, S m ^ 2 ≤ C₂ * (M : ℝ)) :
    let _ := Classical.propDecidable
    (c₀ ^ 2 / (4 * C₁ ^ 2 * C₂)) * (M : ℝ) ≤
      (((Finset.Icc 1 M).filter (fun m =>
        ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * m ^ 3)).card : ℝ) := by
  classical
  set Good : Finset ℕ := (Finset.Icc 1 M).filter (fun m =>
    ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * m ^ 3)
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hRW_zero_outside : ∀ m ∈ Finset.Icc 1 M, m ∉ Good → R_W_fn W_fn N (N - 2 * m ^ 3) = 0 := by
    intro m hm hnot
    unfold R_W_fn
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_range] at hp
    unfold θw
    split_ifs with hp1 hp2
    · exfalso
      apply hnot
      rw [Finset.mem_filter]
      refine ⟨hm, p, N - 2 * m ^ 3 - p, hp1, hp2, ?_⟩
      have hm3 : 2 * m ^ 3 < N := by
        have := Nat.pow_le_pow_left (Finset.mem_Icc.mp hm).2 3
        omega
      omega
    · ring
    · ring
    · ring
  have hsum_good : (c₀ / 2) * ((M : ℝ) * (N : ℝ)) ≤ (C₁ * (N : ℝ)) * ∑ m ∈ Good, S m := by
    have h1 : ∑ m ∈ Finset.Icc 1 M, R_W_fn W_fn N (N - 2 * m ^ 3) =
        ∑ m ∈ Good, R_W_fn W_fn N (N - 2 * m ^ 3) := by
      symm
      exact Finset.sum_subset (Finset.filter_subset _ _) hRW_zero_outside
    rw [h1] at hsum_lower
    have h2 : ∑ m ∈ Good, R_W_fn W_fn N (N - 2 * m ^ 3) ≤ ∑ m ∈ Good, C₁ * (N : ℝ) * S m :=
      Finset.sum_le_sum fun m hm => (hS_bound m (Finset.mem_filter.mp hm).1).2
    rw [← Finset.mul_sum] at h2
    exact hsum_lower.trans h2
  have hS_lower : (c₀ / (2 * C₁)) * (M : ℝ) ≤ ∑ m ∈ Good, S m := by
    have hCN : 0 < C₁ * (N : ℝ) := mul_pos hC₁ hNposR
    have h1 : ((c₀ / (2 * C₁)) * (M : ℝ)) * (C₁ * (N : ℝ)) = (c₀ / 2) * ((M : ℝ) * (N : ℝ)) := by
      field_simp [hC₁.ne']
    nlinarith only [hsum_good, h1, hCN]
  have hCS : (∑ m ∈ Good, S m) ^ 2 ≤ (Good.card : ℝ) * ∑ m ∈ Good, S m ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Good (fun _ => (1 : ℝ)) S
  have hS_sq_good : ∑ m ∈ Good, S m ^ 2 ≤ C₂ * (M : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _).trans hS_L2
  have hsq_le : ((c₀ / (2 * C₁)) * (M : ℝ)) ^ 2 ≤ (Good.card : ℝ) * (C₂ * (M : ℝ)) :=
    (pow_le_pow_left₀ (by positivity) hS_lower 2).trans
      (hCS.trans (mul_le_mul_of_nonneg_left hS_sq_good (Nat.cast_nonneg _)))
  have hfinal : (c₀ ^ 2 / (4 * C₁ ^ 2 * C₂)) * (M : ℝ) * (C₂ * (M : ℝ)) =
      ((c₀ / (2 * C₁)) * (M : ℝ)) ^ 2 := by
    field_simp [hC₁.ne', hC₂.ne']; ring
  have hC₂M : 0 < C₂ * (M : ℝ) := mul_pos hC₂ hMposR
  nlinarith only [hsq_le, hfinal, hC₂M]

lemma circle_split_into_three {N M R₀ Q : ℕ} (h2R₀Q : 2 * R₀ < Q) :
    intervalIntegral (fun α : ℝ => P_sum W_fn N α ^ 2 * F3_sum M α * e (-(N : ℝ) * α)) 0 1 volume =
    (∑ q ∈ Finset.Icc 1 R₀,
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        intervalIntegral (fun β : ℝ =>
          M_arc_fn W_fn N q β ^ 2 * F3_sum M ((a : ℝ) / (q : ℝ) + β) *
            e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
          (-(1 / ((q : ℝ) * (Q : ℝ)))) (1 / ((q : ℝ) * (Q : ℝ))) volume) +
    (∑ q ∈ Finset.Icc 1 R₀,
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        intervalIntegral (fun β : ℝ =>
          (P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
            F3_sum M ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
          (-(1 / ((q : ℝ) * (Q : ℝ)))) (1 / ((q : ℝ) * (Q : ℝ))) volume) +
    ∫ α in minorSet R₀ Q, P_sum W_fn N α ^ 2 * F3_sum M α * e (-(N : ℝ) * α) := by
  let F : ℝ → ℂ := fun α => P_sum W_fn N α ^ 2 * F3_sum M α * e (-(N : ℝ) * α)
  have hFcont : Continuous F :=
    (((P_sum_continuous W_fn N).pow 2).mul (F3_sum_continuous M)).mul
      (continuous_e.comp (continuous_const.mul continuous_id))
  have hFper : Function.Periodic F 1 := by
    intro α
    dsimp only [F]
    rw [P_sum_periodic W_fn N α, F3_sum_periodic M α]
    have he : -(N : ℝ) * (α + 1) = -(N : ℝ) * α + ((-(N : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [he, e_add_int]
  rw [major_minor_integral_split h2R₀Q F hFcont hFper]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc1 : Continuous (fun β : ℝ =>
      M_arc_fn W_fn N q β ^ 2 * F3_sum M ((a : ℝ) / (q : ℝ) + β) *
        e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))) :=
    (((M_arc_continuous W_fn N q).pow 2).mul
      ((F3_sum_continuous M).comp (continuous_const.add continuous_id))).mul
      (continuous_e.comp (continuous_const.mul (continuous_const.add continuous_id)))
  have hc2 : Continuous (fun β : ℝ =>
      (P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
        F3_sum M ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))) :=
    (((((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)).pow 2).sub
      ((M_arc_continuous W_fn N q).pow 2)).mul
      ((F3_sum_continuous M).comp (continuous_const.add continuous_id))).mul
      (continuous_e.comp (continuous_const.mul (continuous_const.add continuous_id)))
  rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun β _ => by dsimp only [F]; ring

lemma eventually_rpow_log_le_self (p : ℝ) (hp : 0 < p) :
    ∀ᶠ N : ℕ in atTop, (Real.log (N : ℝ)) ^ p ≤ (N : ℝ) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / p)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / p)).tendsto_div_nhds_zero
  have h2 := h1.comp tendsto_natCast_atTop_atTop
  filter_upwards [h2.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 3] with N hN hN3
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hlt : Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / p) := by
    have := (div_lt_one (Real.rpow_pos_of_pos hNpos (1 / p))).mp hN
    exact this.le
  have hpow := Real.rpow_le_rpow hlog_nn hlt hp.le
  rwa [← Real.rpow_mul hNpos.le, one_div_mul_cancel hp.ne', Real.rpow_one] at hpow

lemma eventually_cubic_params (ε c₀ C_w C_gal : ℝ)
    (hε : 0 < ε) (hc₀ : 0 < c₀) (hCw : 0 < C_w) (hCgal : 0 < C_gal) :
    ∀ᶠ N : ℕ in atTop,
      let L : ℝ := Real.log (N : ℝ)
      let M : ℕ := ⌊L ^ (4 + ε)⌋₊
      let R₀ : ℕ := ⌊L ^ (4 + ε / 2)⌋₊
      let Q : ℕ := M ^ 3 / (2 * R₀)
      10 ≤ L ∧ 2 ≤ M ∧ 2048 ≤ R₀ ∧ R₀ ≤ M ∧ 2 ≤ Q ∧ 2 * R₀ < Q ∧ R₀ * Q ≤ M ^ 3 ∧
      L ^ 2 ≤ (M : ℝ) ∧ (M : ℝ) ^ 12 ≤ (N : ℝ) ∧ 2 * M ^ 3 < N ∧
      (C_w * (M : ℝ) ^ (1 + ε / (100 * (4 + ε))) * (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) *
        (R₀ : ℝ) ^ (-(1 / 4 : ℝ))) * (2 * (N : ℝ) * L) ≤ (c₀ / 4) * ((M : ℝ) * (N : ℝ)) ∧
      (M : ℝ) * (2 * Real.sqrt (C_gal * (R₀ : ℝ) * (N : ℝ) * L ^ 2 / (Q : ℝ)) *
          Real.sqrt (2 * (N : ℝ) * L) +
        C_gal * (R₀ : ℝ) * (N : ℝ) * L ^ 2 / (Q : ℝ)) ≤ (c₀ / 4) * ((M : ℝ) * (N : ℝ)) := by
  have htL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_log_small : ∀ᶠ N : ℕ in atTop,
      (4 + ε) * Real.log (Real.log (N : ℝ)) + 2 ≤ (Real.log (N : ℝ)) ^ (ε / 25) := by
    have h1 : Tendsto (fun x : ℝ => ((4 + ε) * Real.log x + 2) / x ^ (ε / 25)) atTop (𝓝 0) := by
      have ha : Tendsto (fun x : ℝ => Real.log x / x ^ (ε / 25)) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < ε / 25)).tendsto_div_nhds_zero
      have hb : Tendsto (fun x : ℝ => (2 : ℝ) / x ^ (ε / 25)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by positivity))
      have hcomb := (ha.const_mul (4 + ε)).add hb
      simp only [mul_zero, add_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      ring
    filter_upwards [(h1.comp htL).eventually (gt_mem_nhds zero_lt_one),
      htL.eventually (eventually_gt_atTop (1 : ℝ))] with N hN hL1
    have hpos : 0 < (Real.log (N : ℝ)) ^ (ε / 25) := Real.rpow_pos_of_pos (by linarith) _
    exact ((div_lt_one hpos).mp hN).le
  have hminor_small : ∀ᶠ N : ℕ in atTop,
      2 * C_w * (2 : ℝ) ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (-(21 * ε / 200)) ≤ c₀ / 4 := by
    have h1 : Tendsto (fun x : ℝ => 2 * C_w * (2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (-(21 * ε / 200)))
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 21 * ε / 200)).const_mul
        (2 * C_w * (2 : ℝ) ^ (1 / 4 : ℝ))
    filter_upwards [(h1.comp htL).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c₀ / 4))] with N hN
    exact hN.le
  have hrepl_small : ∀ᶠ N : ℕ in atTop,
      2 * Real.sqrt (32 * C_gal) * Real.sqrt 2 * (Real.log (N : ℝ)) ^ (-(1 / 2 + ε)) +
        32 * C_gal * (Real.log (N : ℝ)) ^ (-(2 + 2 * ε)) ≤ c₀ / 4 := by
    have h1 : Tendsto (fun x : ℝ => 2 * Real.sqrt (32 * C_gal) * Real.sqrt 2 * x ^ (-(1 / 2 + ε)))
        atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / 2 + ε)).const_mul
        (2 * Real.sqrt (32 * C_gal) * Real.sqrt 2)
    have h2 : Tendsto (fun x : ℝ => 32 * C_gal * x ^ (-(2 + 2 * ε))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 2 + 2 * ε)).const_mul (32 * C_gal)
    have h12 : Tendsto (fun x : ℝ =>
        2 * Real.sqrt (32 * C_gal) * Real.sqrt 2 * x ^ (-(1 / 2 + ε)) +
          32 * C_gal * x ^ (-(2 + 2 * ε))) atTop (𝓝 0) := by
      simpa using h1.add h2
    filter_upwards [(h12.comp htL).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c₀ / 4))] with N hN
    exact hN.le
  filter_upwards [htL.eventually (eventually_ge_atTop (100 : ℝ)),
    eventually_rpow_log_le_self (12 * (4 + ε)) (by positivity),
    hpow_log_small, hminor_small, hrepl_small, eventually_ge_atTop 10000] with
      N hL100 hL12N hlogM_small hmin_sm hrep_sm hN10000
  dsimp only
  set L : ℝ := Real.log (N : ℝ)
  set M : ℕ := ⌊L ^ (4 + ε)⌋₊
  set R₀ : ℕ := ⌊L ^ (4 + ε / 2)⌋₊
  set Q : ℕ := M ^ 3 / (2 * R₀)
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hL4 : (10000 : ℝ) ≤ L ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h2 : (10000 : ℝ) ≤ L ^ 2 := by nlinarith
    have h1 : (1 : ℝ) ≤ L ^ 2 := by linarith
    nlinarith
  have hL4e2 : (10000 : ℝ) ≤ L ^ (4 + ε / 2) :=
    hL4.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
  have hL4e : L ^ (4 + ε / 2) ≤ L ^ (4 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hM_hi : (M : ℝ) ≤ L ^ (4 + ε) := Nat.floor_le (by positivity)
  have hM_lo : (1 / 2 : ℝ) * L ^ (4 + ε) ≤ (M : ℝ) := by
    have hlt := Nat.sub_one_lt_floor (L ^ (4 + ε))
    linarith
  have hR₀_hi : (R₀ : ℝ) ≤ L ^ (4 + ε / 2) := Nat.floor_le (by positivity)
  have hR₀_lo : (1 / 2 : ℝ) * L ^ (4 + ε / 2) ≤ (R₀ : ℝ) := by
    have hlt := Nat.sub_one_lt_floor (L ^ (4 + ε / 2))
    linarith
  have hR₀2048 : 2048 ≤ R₀ := by
    have h : (2048 : ℝ) ≤ (R₀ : ℝ) := by linarith
    exact_mod_cast h
  have hR₀M : R₀ ≤ M := Nat.floor_mono hL4e
  have hM2 : 2 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := by positivity
  have hM3_lo : (1 / 8 : ℝ) * L ^ (12 + 3 * ε) ≤ (M : ℝ) ^ 3 := by
    have h1 := pow_le_pow_left₀ (by positivity) hM_lo 3
    have h2 : ((1 / 2 : ℝ) * L ^ (4 + ε)) ^ 3 = (1 / 8 : ℝ) * L ^ (12 + 3 * ε) := by
      rw [mul_pow, ← Real.rpow_natCast (L ^ (4 + ε)) 3, ← Real.rpow_mul hLpos.le]
      norm_num; ring_nf
    rwa [h2] at h1
  have hdiv_lo : (1 / 16 : ℝ) * L ^ (8 + 5 * ε / 2) ≤ (M : ℝ) ^ 3 / (2 * (R₀ : ℝ)) := by
    have h1 : (M : ℝ) ^ 3 / (2 * L ^ (4 + ε / 2)) ≤ (M : ℝ) ^ 3 / (2 * (R₀ : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    refine le_trans ?_ h1
    rw [le_div_iff₀ (by positivity)]
    have hprod : (1 / 16 : ℝ) * L ^ (8 + 5 * ε / 2) * (2 * L ^ (4 + ε / 2)) =
        (1 / 8 : ℝ) * L ^ (12 + 3 * ε) := by
      have he : L ^ (8 + 5 * ε / 2) * L ^ (4 + ε / 2) = L ^ (12 + 3 * ε) := by
        rw [← Real.rpow_add hLpos]; congr 1; ring
      linarith [congrArg ((1 / 8 : ℝ) * ·) he]
    linarith
  have hL8 : (100000 : ℝ) ≤ L ^ (8 + 5 * ε / 2) := by
    have h1 : L ^ (4 : ℝ) ≤ L ^ (8 + 5 * ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have h2 : (100000 : ℝ) ≤ L ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hsq : (10000 : ℝ) ≤ L ^ 2 := by nlinarith
      nlinarith
    linarith
  have hQ_lo : (1 / 32 : ℝ) * L ^ (8 + 5 * ε / 2) ≤ (Q : ℝ) := by
    have hnat_div : (M : ℝ) ^ 3 / (2 * (R₀ : ℝ)) - 1 < (Q : ℝ) := by
      have h1 : M ^ 3 < (Q + 1) * (2 * R₀) := by
        have h2 : (2 * R₀) * Q + HMod.hMod (M ^ 3) (2 * R₀) = M ^ 3 := Nat.div_add_mod (M ^ 3) (2 * R₀)
        have h3 : HMod.hMod (M ^ 3) (2 * R₀) < 2 * R₀ := Nat.mod_lt (M ^ 3) (by omega)
        have h4 : (Q + 1) * (2 * R₀) = (2 * R₀) * Q + 2 * R₀ := by ring
        omega
      have h1R : (M : ℝ) ^ 3 < ((Q : ℝ) + 1) * (2 * (R₀ : ℝ)) := by exact_mod_cast h1
      have hdiv := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (R₀ : ℝ))).mpr h1R
      linarith
    linarith
  have hQ2 : 2 ≤ Q := by
    have h : (2 : ℝ) ≤ (Q : ℝ) := by linarith
    exact_mod_cast h
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  have h2R₀Q : 2 * R₀ < Q := by
    have h1 : 2 * L ^ (4 + ε / 2) < (1 / 32 : ℝ) * L ^ (8 + 5 * ε / 2) := by
      have hmul : L ^ (8 + 5 * ε / 2) = L ^ (4 + 2 * ε) * L ^ (4 + ε / 2) := by
        rw [← Real.rpow_add hLpos]; congr 1; ring
      rw [hmul]
      have hbig : (10000 : ℝ) ≤ L ^ (4 + 2 * ε) :=
        hL4.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
      have hpos4 : 0 < L ^ (4 + ε / 2) := by positivity
      nlinarith only [hbig, hpos4]
    have hR : 2 * (R₀ : ℝ) < (Q : ℝ) := by linarith only [h1, hR₀_hi, hQ_lo]
    exact_mod_cast hR
  have hR₀QM3 : R₀ * Q ≤ M ^ 3 := by
    have h1 : (2 * R₀) * Q ≤ M ^ 3 := Nat.mul_div_le (M ^ 3) (2 * R₀)
    have h2 : R₀ * Q ≤ (2 * R₀) * Q := Nat.mul_le_mul_right Q (by omega)
    exact h2.trans h1
  have hL2M : L ^ 2 ≤ (M : ℝ) := by
    have h1 : L ^ (2 : ℝ) * (2 : ℝ) ≤ L ^ (4 + ε) := by
      have hmul : L ^ (4 + ε) = L ^ (2 : ℝ) * L ^ (2 + ε) := by
        rw [← Real.rpow_add hLpos]; congr 1; ring
      have h2 : (2 : ℝ) ≤ L ^ (2 + ε) := by
        have : L ^ (1 : ℝ) ≤ L ^ (2 + ε) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        rw [Real.rpow_one] at this; linarith only [this, hL100]
      exact (mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos hLpos (2 : ℝ)).le).trans_eq hmul.symm
    have hL2eq : L ^ (2 : ℝ) = L ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hL2eq] at h1
    linarith only [h1, hM_lo]
  have hM12 : (M : ℝ) ^ 12 ≤ (N : ℝ) := by
    have h1 := pow_le_pow_left₀ hMpos.le hM_hi 12
    have h2 : (L ^ (4 + ε)) ^ 12 = L ^ (12 * (4 + ε)) := by
      rw [← Real.rpow_natCast (L ^ (4 + ε)) 12, ← Real.rpow_mul hLpos.le]; congr 1; ring
    exact (h1.trans_eq h2).trans hL12N
  have h2M3 : 2 * M ^ 3 < N := by
    have hM3 : (M : ℝ) ^ 3 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hM12 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h2 : ((M : ℝ) ^ (12 : ℕ)) ^ (1 / 4 : ℝ) = (M : ℝ) ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast (M : ℝ) 12, ← Real.rpow_mul hMpos.le]; norm_num
      rwa [h2] at h1
    have h2N14 : 2 * (N : ℝ) ^ (1 / 4 : ℝ) < (N : ℝ) := by
      have h16 : (16 : ℝ) < (N : ℝ) := by
        have : (10000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10000
        linarith only [this]
      have h2lt : (2 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ) := by
        have hlt := Real.rpow_lt_rpow (by positivity) h16 (by norm_num : (0 : ℝ) < 1 / 4)
        have heq : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]; norm_num
        rwa [heq] at hlt
      have hN34 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
      have hmul : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      calc 2 * (N : ℝ) ^ (1 / 4 : ℝ)
          < (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
            mul_lt_mul_of_pos_right h2lt (by positivity)
        _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hN34 (by positivity)
        _ = (N : ℝ) := hmul
    have hR : 2 * (M : ℝ) ^ 3 < (N : ℝ) := by linarith only [hM3, h2N14]
    exact_mod_cast hR
  -- Minor-arc bound check
  have hminor_ok :
      (C_w * (M : ℝ) ^ (1 + ε / (100 * (4 + ε))) * (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) *
        (R₀ : ℝ) ^ (-(1 / 4 : ℝ))) * (2 * (N : ℝ) * L) ≤ (c₀ / 4) * ((M : ℝ) * (N : ℝ)) := by
    set η : ℝ := ε / (100 * (4 + ε))
    have hη_pos : 0 < η := by positivity
    have hM_split : (M : ℝ) ^ (1 + η) = (M : ℝ) * (M : ℝ) ^ η := by
      rw [Real.rpow_add hMpos, Real.rpow_one]
    have hMη : (M : ℝ) ^ η ≤ L ^ (ε / 100) := by
      have h1 := Real.rpow_le_rpow hMpos.le hM_hi hη_pos.le
      rw [← Real.rpow_mul hLpos.le] at h1
      refine h1.trans_eq ?_
      congr 1; dsimp only [η]; field_simp [show (4 + ε : ℝ) ≠ 0 by linarith]
    have hlogM_rpow : (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) ≤ L ^ (ε / 100) := by
      have h1 : Real.log (M : ℝ) ≤ (4 + ε) * Real.log L := by
        have hl := Real.log_le_log hMpos hM_hi
        rwa [Real.log_rpow hLpos] at hl
      have h2 : Real.log (M : ℝ) + 2 ≤ L ^ (ε / 25) := by linarith
      have h3 := Real.rpow_le_rpow (by
        have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M) : (1 : ℝ) ≤ (M : ℝ))
        linarith) h2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      refine h3.trans_eq ?_
      rw [← Real.rpow_mul hLpos.le]; congr 1; ring
    have hR₀_rpow : (R₀ : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * L ^ (-(1 + ε / 8)) := by
      have h1 : ((1 / 2 : ℝ) * L ^ (4 + ε / 2)) ^ (-(1 / 4 : ℝ)) =
          (2 : ℝ) ^ (1 / 4 : ℝ) * L ^ (-(1 + ε / 8)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hLpos.le]
        have h2 : (1 / 2 : ℝ) ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
        rw [h2]; congr 2; ring
      rw [← h1]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hR₀_lo (by norm_num)
    have hcomb : (M : ℝ) ^ η * (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) * (R₀ : ℝ) ^ (-(1 / 4 : ℝ)) * L ≤
        (2 : ℝ) ^ (1 / 4 : ℝ) * L ^ (-(21 * ε / 200)) := by
      have h1 := mul_le_mul hMη hlogM_rpow (by positivity) (by positivity)
      have h2 := mul_le_mul h1 hR₀_rpow (by positivity) (by positivity)
      have h3 := mul_le_mul_of_nonneg_right h2 hLpos.le
      refine h3.trans_eq ?_
      have he : L ^ (ε / 100) * L ^ (ε / 100) * L ^ (-(1 + ε / 8)) * L = L ^ (-(21 * ε / 200)) := by
        rw [← Real.rpow_add hLpos, ← Real.rpow_add hLpos, ← Real.rpow_add_one hLpos.ne']
        congr 1; ring
      calc L ^ (ε / 100) * L ^ (ε / 100) * ((2 : ℝ) ^ (1 / 4 : ℝ) * L ^ (-(1 + ε / 8))) * L
          = (2 : ℝ) ^ (1 / 4 : ℝ) * (L ^ (ε / 100) * L ^ (ε / 100) * L ^ (-(1 + ε / 8)) * L) := by ring
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * L ^ (-(21 * ε / 200)) := by rw [he]
    calc (C_w * (M : ℝ) ^ (1 + η) * (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) * (R₀ : ℝ) ^ (-(1 / 4 : ℝ))) *
            (2 * (N : ℝ) * L)
        = (2 * C_w * ((M : ℝ) ^ η * (Real.log (M : ℝ) + 2) ^ (1 / 4 : ℝ) * (R₀ : ℝ) ^ (-(1 / 4 : ℝ)) * L)) *
            ((M : ℝ) * (N : ℝ)) := by rw [hM_split]; ring
      _ ≤ (2 * C_w * ((2 : ℝ) ^ (1 / 4 : ℝ) * L ^ (-(21 * ε / 200)))) * ((M : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb (by positivity)) (by positivity)
      _ ≤ (c₀ / 4) * ((M : ℝ) * (N : ℝ)) := by
          have hsm : 2 * C_w * ((2 : ℝ) ^ (1 / 4 : ℝ) * L ^ (-(21 * ε / 200))) ≤ c₀ / 4 := by
            linarith only [hmin_sm]
          exact mul_le_mul_of_nonneg_right hsm (by positivity)
  -- Major-arc replacement bound check
  have hrepl_ok :
      (M : ℝ) * (2 * Real.sqrt (C_gal * (R₀ : ℝ) * (N : ℝ) * L ^ 2 / (Q : ℝ)) *
          Real.sqrt (2 * (N : ℝ) * L) +
        C_gal * (R₀ : ℝ) * (N : ℝ) * L ^ 2 / (Q : ℝ)) ≤ (c₀ / 4) * ((M : ℝ) * (N : ℝ)) := by
    have hRQ : (R₀ : ℝ) / (Q : ℝ) ≤ 32 * L ^ (-(4 + 2 * ε)) := by
      have h1 : (R₀ : ℝ) / (Q : ℝ) ≤ L ^ (4 + ε / 2) / ((1 / 32 : ℝ) * L ^ (8 + 5 * ε / 2)) :=
        div_le_div₀ (by positivity) hR₀_hi (by positivity) hQ_lo
      refine h1.trans_eq ?_
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg hLpos.le]
      have he : L ^ (4 + ε / 2) * L ^ (-(8 + 5 * ε / 2)) = L ^ (-(4 + 2 * ε)) := by
        rw [← Real.rpow_add hLpos]; congr 1; ring
      calc L ^ (4 + ε / 2) * ((1 / 32 : ℝ)⁻¹ * L ^ (-(8 + 5 * ε / 2)))
          = 32 * (L ^ (4 + ε / 2) * L ^ (-(8 + 5 * ε / 2))) := by norm_num; ring
        _ = 32 * L ^ (-(4 + 2 * ε)) := by rw [he]
    have hRQL2 : C_gal * (R₀ : ℝ) * (N : ℝ) * L ^ 2 / (Q : ℝ) ≤
        (32 * C_gal * L ^ (-(2 + 2 * ε))) * (N : ℝ) := by
      have h1 : (R₀ : ℝ) / (Q : ℝ) * L ^ 2 ≤ 32 * L ^ (-(2 + 2 * ε)) := by
        have h := mul_le_mul_of_nonneg_right hRQ (sq_nonneg L)
        refine h.trans_eq ?_
        have he : L ^ (-(4 + 2 * ε)) * L ^ 2 = L ^ (-(2 + 2 * ε)) := by
          rw [← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]; congr 1; ring
        calc 32 * L ^ (-(4 + 2 * ε)) * L ^ 2 = 32 * (L ^ (-(4 + 2 * ε)) * L ^ 2) := by ring
          _ = 32 * L ^ (-(2 + 2 * ε)) := by rw [he]
      calc C_gal * (R₀ : ℝ) * (N : ℝ) * L ^ 2 / (Q : ℝ)
          = (C_gal * ((R₀ : ℝ) / (Q : ℝ) * L ^ 2)) * (N : ℝ) := by ring
        _ ≤ (C_gal * (32 * L ^ (-(2 + 2 * ε)))) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCgal.le) hNpos.le
        _ = (32 * C_gal * L ^ (-(2 + 2 * ε))) * (N : ℝ) := by ring
    have hsqrt_prod :
        Real.sqrt (C_gal * (R₀ : ℝ) * (N : ℝ) * L ^ 2 / (Q : ℝ)) * Real.sqrt (2 * (N : ℝ) * L) ≤
        (Real.sqrt (32 * C_gal) * Real.sqrt 2 * L ^ (-(1 / 2 + ε))) * (N : ℝ) := by
      have h1 : Real.sqrt (C_gal * (R₀ : ℝ) * (N : ℝ) * L ^ 2 / (Q : ℝ)) ≤
          Real.sqrt (32 * C_gal) * L ^ (-(1 + ε)) * Real.sqrt (N : ℝ) := by
        have hle := Real.sqrt_le_sqrt hRQL2
        refine hle.trans_eq ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        congr 2
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLpos.le]; congr 1; ring
      have h2 : Real.sqrt (2 * (N : ℝ) * L) = Real.sqrt 2 * L ^ (1 / 2 : ℝ) * Real.sqrt (N : ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow L]; ring
      have h3 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (2 * (N : ℝ) * L))
      refine h3.trans_eq ?_
      rw [h2]
      have hNsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      have he : L ^ (-(1 + ε)) * L ^ (1 / 2 : ℝ) = L ^ (-(1 / 2 + ε)) := by
        rw [← Real.rpow_add hLpos]; congr 1; ring
      calc Real.sqrt (32 * C_gal) * L ^ (-(1 + ε)) * Real.sqrt (N : ℝ) *
            (Real.sqrt 2 * L ^ (1 / 2 : ℝ) * Real.sqrt (N : ℝ))
          = (Real.sqrt (32 * C_gal) * Real.sqrt 2 * (L ^ (-(1 + ε)) * L ^ (1 / 2 : ℝ))) *
              (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
        _ = (Real.sqrt (32 * C_gal) * Real.sqrt 2 * L ^ (-(1 / 2 + ε))) * (N : ℝ) := by rw [he, hNsq]
    have hinner :
        2 * Real.sqrt (C_gal * (R₀ : ℝ) * (N : ℝ) * L ^ 2 / (Q : ℝ)) * Real.sqrt (2 * (N : ℝ) * L) +
          C_gal * (R₀ : ℝ) * (N : ℝ) * L ^ 2 / (Q : ℝ) ≤ (c₀ / 4) * (N : ℝ) := by
      have ha : 2 * Real.sqrt (C_gal * (R₀ : ℝ) * (N : ℝ) * L ^ 2 / (Q : ℝ)) * Real.sqrt (2 * (N : ℝ) * L) ≤
          (2 * Real.sqrt (32 * C_gal) * Real.sqrt 2 * L ^ (-(1 / 2 + ε))) * (N : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hsqrt_prod (by norm_num : (0 : ℝ) ≤ 2)
        linarith only [h]
      have hsum : (2 * Real.sqrt (32 * C_gal) * Real.sqrt 2 * L ^ (-(1 / 2 + ε)) +
            32 * C_gal * L ^ (-(2 + 2 * ε))) * (N : ℝ) ≤ (c₀ / 4) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hrep_sm hNpos.le
      linarith only [ha, hRQL2, hsum]
    calc (M : ℝ) * (2 * Real.sqrt (C_gal * (R₀ : ℝ) * (N : ℝ) * L ^ 2 / (Q : ℝ)) *
            Real.sqrt (2 * (N : ℝ) * L) +
          C_gal * (R₀ : ℝ) * (N : ℝ) * L ^ 2 / (Q : ℝ))
        ≤ (M : ℝ) * ((c₀ / 4) * (N : ℝ)) := mul_le_mul_of_nonneg_left hinner hMpos.le
      _ = (c₀ / 4) * ((M : ℝ) * (N : ℝ)) := by ring
  exact ⟨by linarith, hM2, hR₀2048, hR₀M, hQ2, h2R₀Q, hR₀QM3, hL2M, hM12, h2M3, hminor_ok, hrepl_ok⟩

lemma combine_three_terms {a b c : ℂ} {c₀ MN : ℝ}
    (ha : c₀ * MN ≤ a.re) (hb : ‖b‖ ≤ (c₀ / 4) * MN) (hc : ‖c‖ ≤ (c₀ / 4) * MN) :
    (c₀ / 2) * MN ≤ (a + b + c).re := by
  simp only [Complex.add_re]
  have hRe_b : -‖b‖ ≤ b.re := neg_le.mp (le_trans (neg_le_abs _) (Complex.abs_re_le_norm b))
  have hRe_c : -‖c‖ ≤ c.re := neg_le.mp (le_trans (neg_le_abs _) (Complex.abs_re_le_norm c))
  linarith only [ha, hb, hc, hRe_b, hRe_c]

end

end Conjectures.Goldbach.SingleNCubicShiftFourGrhAux

open Conjectures.Goldbach.SingleNCubicShiftFourGrhAux
open Conjectures.Goldbach.SingleNCubicShiftFourGrh.MainAndSieve

theorem Conjectures.Goldbach.SingleNCubicShiftFourGrh : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → let M : ℕ := ⌊(Real.log (N : ℝ)) ^ (4 + ε)⌋₊; c * (M : ℝ) ≤ (((Finset.Icc 1 M).filter (fun m => ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * m ^ 3)).card : ℝ)) := by
  classical
  intro hGRH ε hε
  obtain ⟨c₀, hc₀, N_main, _, hMain⟩ := cubic_major_main_lower
  obtain ⟨C₁, C₂, hC₁, hC₂, N_sieve, _, hSieve⟩ := cubic_sieve_L2_bound
  obtain ⟨C_gal, hCgal, N_gal, _, hGal⟩ :=
    Conjectures.Goldbach.SingleNGallagherMajorArcGrh hGRH W_fn W_fn_contDiff W_fn_nonneg W_fn_support
  obtain ⟨C_w, hCw, hWeyl⟩ :=
    Conjectures.Goldbach.SingleNCubicShiftFourGrh.WeylMinor.weyl_cubic_minor_bound
      (ε / (100 * (4 + ε))) (by positivity)
  obtain ⟨N_par, hPar⟩ := eventually_atTop.mp (eventually_cubic_params ε c₀ C_w C_gal hε hc₀ hCw hCgal)
  refine ⟨c₀ ^ 2 / (4 * C₁ ^ 2 * C₂), by positivity, max (max N_main N_sieve) (max N_gal N_par), ?_⟩
  intro N hN hEven
  dsimp only
  have hN_main : N_main ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_sieve : N_sieve ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_gal : N_gal ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_par : N_par ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨hL10, hM2, hR₀2048, hR₀M, hQ2, h2R₀Q, hR₀QM3, hL2M, hM12, h2M3, hminor_ok, hrepl_ok⟩ :=
    hPar N hN_par
  set M : ℕ := ⌊(Real.log (N : ℝ)) ^ (4 + ε)⌋₊
  set R₀ : ℕ := ⌊(Real.log (N : ℝ)) ^ (4 + ε / 2)⌋₊
  set Q : ℕ := M ^ 3 / (2 * R₀)
  have hN2 : 2 ≤ N := by omega
  have hM4 : (M : ℝ) ^ 4 ≤ (N : ℝ) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
    have h8 : (1 : ℝ) ≤ (M : ℝ) ^ 8 := one_le_pow₀ hM1
    have h4 : (M : ℝ) ^ 4 ≤ (M : ℝ) ^ 12 := by
      calc (M : ℝ) ^ 4 = (M : ℝ) ^ 4 * 1 := (mul_one _).symm
        _ ≤ (M : ℝ) ^ 4 * (M : ℝ) ^ 8 := mul_le_mul_of_nonneg_left h8 (by positivity)
        _ = (M : ℝ) ^ 12 := by ring
    exact h4.trans hM12
  have hMain_N := hMain N M R₀ Q hN_main hEven hR₀2048 hR₀M hQ2 hR₀QM3 hL2M hM12
  obtain ⟨S, hS_pt, hS_L2⟩ := hSieve N M hN_sieve hEven hL2M hM4
  have hMinor_N :=
    (minor_integral_bound hCw hWeyl hN2 hM2 (by omega) hR₀M h2R₀Q hR₀QM3).trans hminor_ok
  have hGal_q : ∀ q ∈ Finset.Icc 1 R₀,
      intervalIntegral (fun β : ℝ =>
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
        (-(1 / ((q : ℝ) * (Q : ℝ)))) (1 / ((q : ℝ) * (Q : ℝ))) volume ≤
      C_gal * (q : ℝ) * (1 / ((q : ℝ) * (Q : ℝ))) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    intro q hq
    obtain ⟨hq1, hqR⟩ := Finset.mem_Icc.mp hq
    have hq4 : q ^ 4 ≤ N := by
      have h1 : (q : ℝ) ^ 4 ≤ (M : ℝ) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg q) (by exact_mod_cast hqR.trans hR₀M) 4
      exact_mod_cast h1.trans hM4
    have hΔlo : 1 / (N : ℝ) ≤ 1 / ((q : ℝ) * (Q : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hqQM3 : q * Q ≤ M ^ 3 := (Nat.mul_le_mul_right Q hqR).trans hR₀QM3
      have hM3N : M ^ 3 ≤ N := by omega
      exact_mod_cast hqQM3.trans hM3N
    have hΔhi : 1 / ((q : ℝ) * (Q : ℝ)) ≤ 1 / (2 * (q : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      have hQR : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      nlinarith
    exact hGal N q (1 / ((q : ℝ) * (Q : ℝ))) hN_gal hq1 hq4 hΔlo hΔhi
  have hRepl_N :=
    (major_replacement_error_bound hCgal hN2 h2R₀Q hGal_q).trans hrepl_ok
  have hsum_lower : (c₀ / 2) * ((M : ℝ) * (N : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 M, R_W_fn W_fn N (N - 2 * m ^ 3) := by
    rw [← circle_identity N M h2M3, circle_split_into_three h2R₀Q]
    exact combine_three_terms hMain_N hRepl_N hMinor_N
  exact cauchy_schwarz_positive_density hc₀ hC₁ hC₂ (by omega) (by omega) h2M3 hsum_lower S hS_pt hS_L2
