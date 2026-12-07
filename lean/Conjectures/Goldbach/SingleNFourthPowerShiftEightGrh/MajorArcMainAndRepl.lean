import Mathlib
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2
import Conjectures.Goldbach.SingleNGallagherMajorArcGrh
import Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.WeylFourth
import Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.FourthRootSieveL2

/-!
# Major-arc geometry, main term, and Gallagher L2 replacement error for fourth-power shifts

Sets up the smooth weight `W_fn`, Parseval bounds for `P_sum` and `M_arc_fn`,
disjoint major arcs of width `1 / (q * Q)` inside `[-1 / Q, 1 - 1 / Q]`,
the major-arc main-term lower bound, and the Gallagher L2 replacement error bound.
-/

namespace Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.MajorArcMainAndRepl

open scoped BigOperators
open Complex Finset Filter Topology MeasureTheory
open Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux
open Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.WeylFourth
open Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.FourthRootSieveL2

noncomputable section

/-! ## Section 1: Smooth bump `W_fn`, exponential sums, and Parseval -/

def W_bump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 10, 1 / 4, by norm_num, by norm_num⟩

def W_fn : ℝ → ℝ := W_bump

lemma W_fn_contDiff (j : ℕ) : ContDiff ℝ j W_fn := W_bump.contDiff
lemma W_fn_nonneg (x : ℝ) : 0 ≤ W_fn x := W_bump.nonneg
lemma W_fn_le_one (x : ℝ) : W_fn x ≤ 1 := W_bump.le_one

lemma W_fn_support : Function.support W_fn ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5) := by
  intro x hx
  have hball : x ∈ Metric.ball (1 / 2 : ℝ) (1 / 4) := by
    have := W_bump.support_eq
    change x ∈ Function.support W_bump at hx
    rwa [this] at hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
  exact ⟨by linarith, by linarith⟩

lemma W_fn_support_01 : Function.support W_fn ⊆ Set.Icc (0 : ℝ) 1 := fun x hx =>
  ⟨by linarith [(W_fn_support hx).1], by linarith [(W_fn_support hx).2]⟩

lemma W_fn_half_pos : 0 < W_fn (1 / 2) := by
  have h1 : W_fn (1 / 2) = 1 :=
    W_bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [W_bump]; norm_num))
  linarith

lemma W_fn_zero : W_fn 0 = 0 := by
  by_contra h
  have hmem := W_fn_support h
  norm_num at hmem

def θw (n : ℕ) : ℝ :=
  if Nat.Prime n then Real.log (n : ℝ) else 0

def P_sum (W : ℝ → ℝ) (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((W ((n : ℝ) / (N : ℝ)) * θw n : ℝ) : ℂ) * e ((n : ℝ) * α)

def V_sum (W : ℝ → ℝ) (N : ℕ) (β : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β)

def M_arc_fn (W : ℝ → ℝ) (N q : ℕ) (β : ℝ) : ℂ :=
  ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * V_sum W N β

def R_W_fn (W : ℝ → ℝ) (N v : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (v + 1),
    (W ((p : ℝ) / (N : ℝ)) * θw p) * (W (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p))

lemma P_sum_continuous (W : ℝ → ℝ) (N : ℕ) : Continuous (P_sum W N) := by
  unfold P_sum
  refine continuous_sum_complex _ fun n _ => ?_
  exact continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

lemma V_sum_continuous (W : ℝ → ℝ) (N : ℕ) : Continuous (V_sum W N) := by
  unfold V_sum
  refine continuous_sum_complex _ fun n _ => ?_
  exact continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

lemma M_arc_continuous (W : ℝ → ℝ) (N q : ℕ) : Continuous (M_arc_fn W N q) :=
  continuous_const.mul (V_sum_continuous W N)

lemma P_sum_periodic (W : ℝ → ℝ) (N : ℕ) : Function.Periodic (P_sum W N) 1 := by
  intro α
  unfold P_sum
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : (n : ℝ) * (α + 1) = (n : ℝ) * α + ((n : ℤ) : ℝ) := by push_cast; ring
  rw [h, e_add, e_int, mul_one]

lemma V_sum_periodic (W : ℝ → ℝ) (N : ℕ) : Function.Periodic (V_sum W N) 1 := by
  intro β
  unfold V_sum
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : (n : ℝ) * (β + 1) = (n : ℝ) * β + ((n : ℤ) : ℝ) := by push_cast; ring
  rw [h, e_add, e_int, mul_one]

lemma integral_e_int_01 (k : ℤ) :
    intervalIntegral (fun α : ℝ => e ((k : ℝ) * α)) 0 1 volume =
      if k = 0 then (1 : ℂ) else 0 := by
  have hper : Function.Periodic (fun α : ℝ => e ((k : ℝ) * α)) 1 := by
    intro α
    dsimp only
    have h : (k : ℝ) * (α + 1) = (k : ℝ) * α + (k : ℝ) := by ring
    rw [h, e_add, e_int, mul_one]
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
    have hconj : starRingEnd ℂ (S α) = ∑ m ∈ Finset.Icc 1 N, (c m : ℂ) * e (-((m : ℝ) * α)) := by
      dsimp only [S]
      rw [map_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [map_mul, Complex.conj_ofReal, conj_e_aux]
    rw [hconj]
    dsimp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have heq : e ((n : ℝ) * α) * e (-((m : ℝ) * α)) = e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
      rw [← e_add]; congr 1; push_cast; ring
    calc (c n : ℂ) * e ((n : ℝ) * α) * ((c m : ℂ) * e (-((m : ℝ) * α)))
        = ((c n : ℂ) * (c m : ℂ)) * (e ((n : ℝ) * α) * e (-((m : ℝ) * α))) := by ring
      _ = ((c n * c m : ℝ) : ℂ) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
          rw [heq]; push_cast; ring
  have hC : ((intervalIntegral (fun α : ℝ => ‖S α‖ ^ 2) 0 1 volume : ℝ) : ℂ) =
      ((∑ n ∈ Finset.Icc 1 N, (c n) ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hcongr : intervalIntegral (fun α : ℝ => ((‖S α‖ ^ 2 : ℝ) : ℂ)) 0 1 volume =
        intervalIntegral (fun α : ℝ => ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          ((c n * c m : ℝ) : ℂ) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)) 0 1 volume :=
      intervalIntegral.integral_congr fun α _ => hnorm_eq α
    rw [hcongr, integral_finset_sum_complex]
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
          exact (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      · push_cast; rfl
    · intro n _
      exact (continuous_sum_complex _ fun m _ =>
        continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  exact Complex.ofReal_injective hC

lemma sum_log_primes_le (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) ≤ 2 * (N : ℝ) := by
  have hsub : (Finset.Icc 1 N).filter Nat.Prime ⊆ (Finset.range (N + 1)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp.2⟩
  have h1 : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) ≤
      ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
  have hprod : ∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, Real.log (p : ℝ) =
      Real.log ((primorial N : ℕ) : ℝ) := by
    unfold primorial
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
  have hprim : ((primorial N : ℕ) : ℝ) ≤ (4 : ℝ) ^ N := by exact_mod_cast primorial_le_four_pow N
  have hpos : (0 : ℝ) < ((primorial N : ℕ) : ℝ) := by exact_mod_cast primorial_pos N
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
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
      have hmul : Real.log (n : ℝ) * Real.log (n : ℝ) ≤ Real.log (N : ℝ) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hlnN hln0
      nlinarith [mul_nonneg hln0 hln0]
    · simp
  calc ∑ n ∈ Finset.Icc 1 N, (W_fn ((n : ℝ) / (N : ℝ)) * θw n) ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 N, if Nat.Prime n then Real.log (N : ℝ) * Real.log (n : ℝ) else 0 := hterm
    _ = Real.log (N : ℝ) * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        split_ifs <;> simp
    _ ≤ Real.log (N : ℝ) * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left (sum_log_primes_le N) hlogN
    _ = 2 * (N : ℝ) * Real.log (N : ℝ) := by ring

lemma parseval_Marc_le (N q : ℕ) (hq : 1 ≤ q) (Δ : ℝ) (hΔ0 : 0 ≤ Δ) (hΔhalf : Δ ≤ 1 / 2) :
    intervalIntegral (fun β : ℝ => ‖M_arc_fn W_fn N q β‖ ^ 2) (-Δ) Δ volume ≤
      (N : ℝ) / ((Nat.totient q : ℝ) ^ 2) := by
  have hmu_le : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    by_cases hsq : Squarefree q
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hpt : ∀ β : ℝ, ‖M_arc_fn W_fn N q β‖ ^ 2 ≤
      (1 / ((Nat.totient q : ℝ) ^ 2)) * ‖V_sum W_fn N β‖ ^ 2 := by
    intro β
    unfold M_arc_fn
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hphi_pos, div_pow]
    have hmsq : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg ((ArithmeticFunction.moebius q : ℤ) : ℝ)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmsq (sq_nonneg _)) (sq_nonneg _)
  have hVcont : Continuous (fun β : ℝ => ‖V_sum W_fn N β‖ ^ 2) :=
    (continuous_norm.comp (V_sum_continuous W_fn N)).pow 2
  have hMcont : Continuous (fun β : ℝ => ‖M_arc_fn W_fn N q β‖ ^ 2) :=
    (continuous_norm.comp (M_arc_continuous W_fn N q)).pow 2
  have hVper : Function.Periodic (fun β : ℝ => ‖V_sum W_fn N β‖ ^ 2) 1 := by
    intro β; simp [V_sum_periodic W_fn N β]
  have hmono : intervalIntegral (fun β : ℝ => ‖V_sum W_fn N β‖ ^ 2) (-Δ) Δ volume ≤
      intervalIntegral (fun β : ℝ => ‖V_sum W_fn N β‖ ^ 2) (-(1 / 2 : ℝ)) (1 / 2) volume :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hVcont.intervalIntegrable _ _)
  have hshift : intervalIntegral (fun β : ℝ => ‖V_sum W_fn N β‖ ^ 2) (-(1 / 2 : ℝ)) (1 / 2) volume =
      intervalIntegral (fun β : ℝ => ‖V_sum W_fn N β‖ ^ 2) 0 1 volume := by
    have h := hVper.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
    norm_num at h; exact h
  have hpar := parseval_trig_sum N (fun n => W_fn ((n : ℝ) / (N : ℝ)))
  have hsumW : ∑ n ∈ Finset.Icc 1 N, (W_fn ((n : ℝ) / (N : ℝ))) ^ 2 ≤ (N : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 N, (W_fn ((n : ℝ) / (N : ℝ))) ^ 2
        ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
          have := W_fn_nonneg ((n : ℝ) / (N : ℝ))
          have := W_fn_le_one ((n : ℝ) / (N : ℝ))
          nlinarith
      _ = (N : ℝ) := by simp
  calc intervalIntegral (fun β : ℝ => ‖M_arc_fn W_fn N q β‖ ^ 2) (-Δ) Δ volume
      ≤ intervalIntegral (fun β : ℝ => (1 / (Nat.totient q : ℝ) ^ 2) * ‖V_sum W_fn N β‖ ^ 2) (-Δ) Δ volume :=
        intervalIntegral.integral_mono_on (by linarith) (hMcont.intervalIntegrable _ _)
          ((continuous_const.mul hVcont).intervalIntegrable _ _) fun β _ => hpt β
    _ = (1 / (Nat.totient q : ℝ) ^ 2) * intervalIntegral (fun β : ℝ => ‖V_sum W_fn N β‖ ^ 2) (-Δ) Δ volume :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (1 / (Nat.totient q : ℝ) ^ 2) * intervalIntegral (fun β : ℝ => ‖V_sum W_fn N β‖ ^ 2) 0 1 volume := by
        rw [← hshift]; exact mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (1 / (Nat.totient q : ℝ) ^ 2) * ∑ n ∈ Finset.Icc 1 N, (W_fn ((n : ℝ) / (N : ℝ))) ^ 2 := by
        rw [← hpar]; rfl
    _ ≤ (1 / (Nat.totient q : ℝ) ^ 2) * (N : ℝ) := mul_le_mul_of_nonneg_left hsumW (by positivity)
    _ = (N : ℝ) / (Nat.totient q : ℝ) ^ 2 := by ring

lemma integral_mul_le_sqrt_mul_sqrt {a b : ℝ} (hab : a ≤ b)
    (f g : ℝ → ℝ) (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) :
    intervalIntegral (fun x => f x * g x) a b volume ≤
      Real.sqrt (intervalIntegral (fun x => f x ^ 2) a b volume) *
      Real.sqrt (intervalIntegral (fun x => g x ^ 2) a b volume) := by
  set If : ℝ := intervalIntegral (fun x => f x ^ 2) a b volume
  set Ig : ℝ := intervalIntegral (fun x => g x ^ 2) a b volume
  set Ifg : ℝ := intervalIntegral (fun x => f x * g x) a b volume
  have hIf : 0 ≤ If := intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
  have hIg : 0 ≤ Ig := intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
  have hIfg : 0 ≤ Ifg := intervalIntegral.integral_nonneg hab fun x _ => mul_nonneg (hf_nn x) (hg_nn x)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * If - 2 * t * Ifg + Ig := by
    intro t
    have h1 : 0 ≤ intervalIntegral (fun x => (t * f x - g x) ^ 2) a b volume :=
      intervalIntegral.integral_nonneg hab fun x _ => sq_nonneg _
    have h2 : (fun x => (t * f x - g x) ^ 2) =
        (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x) + g x ^ 2) := by ext x; ring
    rw [h2, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
    · exact h1
    · exact (continuous_const.mul (hf_cont.pow 2)).intervalIntegrable a b
    · exact (continuous_const.mul (hf_cont.mul hg_cont)).intervalIntegrable a b
    · exact ((continuous_const.mul (hf_cont.pow 2)).sub
        (continuous_const.mul (hf_cont.mul hg_cont))).intervalIntegrable a b
    · exact (hg_cont.pow 2).intervalIntegrable a b
  have hsq : Ifg ^ 2 ≤ If * Ig := by
    by_cases hIf0 : If = 0
    · have hlin : ∀ t : ℝ, 0 ≤ -2 * t * Ifg + Ig := fun t => by simpa [hIf0] using hquad t
      have hIfg0 : Ifg = 0 := by
        by_contra hne
        have hpos : 0 < Ifg := lt_of_le_of_ne hIfg (Ne.symm hne)
        have := hlin ((Ig + 1) / (2 * Ifg))
        have hcancel : -2 * ((Ig + 1) / (2 * Ifg)) * Ifg + Ig = -1 := by field_simp [hpos.ne']; ring
        linarith
      simp [hIf0, hIfg0]
    · have hIfpos : 0 < If := lt_of_le_of_ne hIf (Ne.symm hIf0)
      have := hquad (Ifg / If)
      have hsimp : (Ifg / If) ^ 2 * If - 2 * (Ifg / If) * Ifg + Ig = (If * Ig - Ifg ^ 2) / If := by
        field_simp [hIfpos.ne']; ring
      rw [hsimp, div_nonneg_iff] at this
      rcases this with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
  calc Ifg = Real.sqrt (Ifg ^ 2) := (Real.sqrt_sq hIfg).symm
    _ ≤ Real.sqrt (If * Ig) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt If * Real.sqrt Ig := Real.sqrt_mul hIf Ig

/-! ## Section 2: Standard disjoint major arcs inside `[-1 / Q, 1 - 1 / Q]` -/

def arcRad (Q q : ℕ) : ℝ := 1 / ((q : ℝ) * (Q : ℝ))

def arcSet (Q q a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / (q : ℝ) - arcRad Q q) ((a : ℝ) / (q : ℝ) + arcRad Q q)

def arcIndex (R₀ : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 1 R₀).sigma (fun q => (Finset.range q).filter (fun a => Nat.Coprime a q))

lemma mem_arcIndex {R₀ : ℕ} {x : Σ _ : ℕ, ℕ} :
    x ∈ arcIndex R₀ ↔ (1 ≤ x.1 ∧ x.1 ≤ R₀) ∧ (x.2 < x.1 ∧ Nat.Coprime x.2 x.1) := by
  simp [arcIndex, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]

lemma arcSet_disjoint {R₀ Q : ℕ} (hR₀ : 1 ≤ R₀) (h2RQ : 2 * R₀ < Q)
    {x y : Σ _ : ℕ, ℕ} (hx : x ∈ arcIndex R₀) (hy : y ∈ arcIndex R₀) (hne : x ≠ y) :
    Disjoint (arcSet Q x.1 x.2) (arcSet Q y.1 y.2) := by
  obtain ⟨⟨hx1, hxR⟩, hxa, hxcop⟩ := mem_arcIndex.mp hx
  obtain ⟨⟨hy1, hyR⟩, hya, hycop⟩ := mem_arcIndex.mp hy
  have hxpos : (0 : ℝ) < (x.1 : ℝ) := by positivity
  have hypos : (0 : ℝ) < (y.1 : ℝ) := by positivity
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hnum_ne : (x.2 : ℤ) * (y.1 : ℤ) ≠ (y.2 : ℤ) * (x.1 : ℤ) := by
    intro heq
    have hnat : x.2 * y.1 = y.2 * x.1 := by exact_mod_cast heq
    have hxy : x.1 ∣ y.1 := hxcop.symm.dvd_of_dvd_mul_left ⟨y.2, by linarith⟩
    have hyx : y.1 ∣ x.1 := hycop.symm.dvd_of_dvd_mul_left ⟨x.2, by linarith⟩
    have h1eq : x.1 = y.1 := Nat.dvd_antisymm hxy hyx
    have h2eq : x.2 = y.2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < y.1) (by rw [h1eq] at hnat; exact hnat)
    exact hne (Sigma.ext h1eq (heq_of_eq h2eq))
  have hdiff_ge : 1 / ((x.1 : ℝ) * (y.1 : ℝ)) ≤ |(x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ)| := by
    have hsub : (x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ) =
        (((x.2 : ℤ) * (y.1 : ℤ) - (y.2 : ℤ) * (x.1 : ℤ) : ℤ) : ℝ) / ((x.1 : ℝ) * (y.1 : ℝ)) := by
      push_cast; field_simp [hxpos.ne', hypos.ne']
    rw [hsub, abs_div, abs_of_pos (mul_pos hxpos hypos)]
    apply div_le_div_of_nonneg_right _ (mul_pos hxpos hypos).le
    have habs : (1 : ℤ) ≤ |(x.2 : ℤ) * (y.1 : ℤ) - (y.2 : ℤ) * (x.1 : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.mpr hnum_ne)
    exact_mod_cast habs
  have hrad_lt : arcRad Q x.1 + arcRad Q y.1 < 1 / ((x.1 : ℝ) * (y.1 : ℝ)) := by
    dsimp only [arcRad]
    have hsum : 1 / ((x.1 : ℝ) * (Q : ℝ)) + 1 / ((y.1 : ℝ) * (Q : ℝ)) =
        ((x.1 : ℝ) + (y.1 : ℝ)) / ((x.1 : ℝ) * (y.1 : ℝ) * (Q : ℝ)) := by
      field_simp [hxpos.ne', hypos.ne', hQpos.ne']; ring
    rw [hsum, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hxyR : (x.1 : ℝ) + (y.1 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : x.1 + y.1 < Q)
    nlinarith [mul_pos hxpos hypos]
  rw [Set.disjoint_left]
  intro α hαx hαy
  have h1 : |α - (x.2 : ℝ) / (x.1 : ℝ)| ≤ arcRad Q x.1 := abs_le.mpr ⟨by linarith [hαx.1], by linarith [hαx.2]⟩
  have h2 : |α - (y.2 : ℝ) / (y.1 : ℝ)| ≤ arcRad Q y.1 := abs_le.mpr ⟨by linarith [hαy.1], by linarith [hαy.2]⟩
  have htri : |(x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ)| ≤
      |α - (x.2 : ℝ) / (x.1 : ℝ)| + |α - (y.2 : ℝ) / (y.1 : ℝ)| := by
    have heq : (x.2 : ℝ) / (x.1 : ℝ) - (y.2 : ℝ) / (y.1 : ℝ) =
        -(α - (x.2 : ℝ) / (x.1 : ℝ)) + (α - (y.2 : ℝ) / (y.1 : ℝ)) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans (by rw [abs_neg])
  linarith

lemma arcSet_subset_base {R₀ Q : ℕ} (hR₀ : 1 ≤ R₀) (h2RQ : 2 * R₀ < Q)
    {x : Σ _ : ℕ, ℕ} (hx : x ∈ arcIndex R₀) :
    arcSet Q x.1 x.2 ⊆ Set.Icc (-arcRad Q 1) (1 - arcRad Q 1) := by
  obtain ⟨⟨hx1, hxR⟩, hxa, hxcop⟩ := mem_arcIndex.mp hx
  have hxpos : (0 : ℝ) < (x.1 : ℝ) := by positivity
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hQ2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 2 ≤ Q)
  intro α ⟨hlo, hhi⟩
  dsimp only [arcRad] at hlo hhi ⊢
  rw [Nat.cast_one, one_mul]
  by_cases hq1 : x.1 = 1
  · have ha0 : x.2 = 0 := by omega
    rw [hq1, ha0] at hlo hhi
    simp only [Nat.cast_zero, Nat.cast_one, zero_div, one_mul, zero_sub, zero_add] at hlo hhi
    refine ⟨hlo, hhi.trans ?_⟩
    have hhalf : 1 / (Q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hQ2
    linarith
  · have ha1 : 1 ≤ x.2 := by
      by_contra h0
      have ha0 : x.2 = 0 := by omega
      rw [ha0] at hxcop
      have := hxcop.gcd_eq_one
      simp at this
      omega
    have hlo' : -(1 / (Q : ℝ)) ≤ (x.2 : ℝ) / (x.1 : ℝ) - 1 / ((x.1 : ℝ) * (Q : ℝ)) := by
      have ha1R : (1 : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast ha1
      have h1 : 1 / ((x.1 : ℝ) * (Q : ℝ)) ≤ (x.2 : ℝ) / (x.1 : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos hxpos hQpos) hxpos]
        have hxQ : (x.1 : ℝ) ≤ (x.1 : ℝ) * (Q : ℝ) := le_mul_of_one_le_right hxpos.le (by linarith)
        have hmul : (x.1 : ℝ) * (Q : ℝ) ≤ (x.2 : ℝ) * ((x.1 : ℝ) * (Q : ℝ)) :=
          le_mul_of_one_le_left (mul_pos hxpos hQpos).le ha1R
        linarith
      linarith [show (0 : ℝ) < 1 / (Q : ℝ) by positivity]
    have hhi' : (x.2 : ℝ) / (x.1 : ℝ) + 1 / ((x.1 : ℝ) * (Q : ℝ)) ≤ 1 - 1 / (Q : ℝ) := by
      have hdiff : (1 - 1 / (Q : ℝ)) - ((x.2 : ℝ) / (x.1 : ℝ) + 1 / ((x.1 : ℝ) * (Q : ℝ))) =
          (((x.1 : ℝ) - (x.2 : ℝ)) * (Q : ℝ) - (x.1 : ℝ) - 1) / ((x.1 : ℝ) * (Q : ℝ)) := by
        field_simp [hxpos.ne', hQpos.ne']; ring
      have hnum : 0 ≤ ((x.1 : ℝ) - (x.2 : ℝ)) * (Q : ℝ) - (x.1 : ℝ) - 1 := by
        have h1 : (1 : ℝ) ≤ (x.1 : ℝ) - (x.2 : ℝ) := by
          have : x.2 + 1 ≤ x.1 := hxa
          have hcast : (x.2 : ℝ) + 1 ≤ (x.1 : ℝ) := by exact_mod_cast this
          linarith
        have hqQ : (x.1 : ℝ) + 1 ≤ (Q : ℝ) := by exact_mod_cast (by omega : x.1 + 1 ≤ Q)
        nlinarith
      have hnonneg : 0 ≤ (1 - 1 / (Q : ℝ)) - ((x.2 : ℝ) / (x.1 : ℝ) + 1 / ((x.1 : ℝ) * (Q : ℝ))) := by
        rw [hdiff]; exact div_nonneg hnum (mul_pos hxpos hQpos).le
      linarith
    exact ⟨hlo'.trans hlo, hhi.trans hhi'⟩

lemma major_minor_integral_split_fourth {R₀ Q : ℕ} (hR₀ : 1 ≤ R₀) (h2RQ : 2 * R₀ < Q)
    (F : ℝ → ℂ) (hFcont : Continuous F) (hFper : Function.Periodic F 1) :
    let majorSet : Set ℝ := ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2
    let minorSet : Set ℝ := Set.Icc (-arcRad Q 1) (1 - arcRad Q 1) \ majorSet
    intervalIntegral F 0 1 volume =
      (∑ q ∈ Finset.Icc 1 R₀,
        ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          intervalIntegral (fun β : ℝ => F ((a : ℝ) / (q : ℝ) + β))
            (-arcRad Q q) (arcRad Q q) volume) +
      ∫ α in minorSet, F α := by
  intro majorSet minorSet
  have hper_eq : intervalIntegral F 0 1 volume =
      intervalIntegral F (-arcRad Q 1) (1 - arcRad Q 1) volume := by
    have h := hFper.intervalIntegral_add_eq (-arcRad Q 1) 0
    have h1 : -arcRad Q 1 + 1 = 1 - arcRad Q 1 := by ring
    rw [h1, zero_add] at h
    exact h.symm
  rw [hper_eq]
  have hIcc_eq : intervalIntegral F (-arcRad Q 1) (1 - arcRad Q 1) volume =
      ∫ α in Set.Icc (-arcRad Q 1) (1 - arcRad Q 1), F α := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact MeasureTheory.integral_Icc_eq_integral_Ioc.symm
  rw [hIcc_eq]
  have hmaj_sub : majorSet ⊆ Set.Icc (-arcRad Q 1) (1 - arcRad Q 1) := by
    intro α hα
    rw [Set.mem_iUnion₂] at hα
    rcases hα with ⟨x, hx, hαx⟩
    exact arcSet_subset_base hR₀ h2RQ hx hαx
  have hmaj_meas : MeasurableSet majorSet :=
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc
  have hmin_meas : MeasurableSet minorSet := measurableSet_Icc.diff hmaj_meas
  have hunion : majorSet ∪ minorSet = Set.Icc (-arcRad Q 1) (1 - arcRad Q 1) :=
    Set.union_sdiff_cancel hmaj_sub
  have hint_Icc : IntegrableOn F (Set.Icc (-arcRad Q 1) (1 - arcRad Q 1)) volume :=
    hFcont.integrableOn_Icc
  rw [← hunion, MeasureTheory.setIntegral_union disjoint_sdiff_self_right hmin_meas
    (hint_Icc.mono_set hmaj_sub) (hint_Icc.mono_set Set.sdiff_subset)]
  congr 1
  have hbi : ∫ α in majorSet, F α =
      ∑ x ∈ arcIndex R₀, ∫ α in arcSet Q x.1 x.2, F α :=
    MeasureTheory.integral_biUnion_finset (arcIndex R₀)
      (fun _ _ => measurableSet_Icc)
      (fun x hx y hy hne => arcSet_disjoint hR₀ h2RQ hx hy hne)
      (fun x hx => hint_Icc.mono_set (arcSet_subset_base hR₀ h2RQ hx))
  rw [hbi, arcIndex, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ => ?_
  unfold arcSet
  have hrad0 : 0 ≤ arcRad Q q := by unfold arcRad; positivity
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hcomp := intervalIntegral.integral_comp_add_left (f := F) (a := -arcRad Q q)
    (b := arcRad Q q) (d := (a : ℝ) / (q : ℝ))
  have ha : (a : ℝ) / (q : ℝ) + -arcRad Q q = (a : ℝ) / (q : ℝ) - arcRad Q q := by ring
  rw [ha] at hcomp
  exact hcomp.symm

lemma minor_dirichlet_q_gt {R₀ Q : ℕ} (hR₀ : 1 ≤ R₀) (h2RQ : 2 * R₀ < Q)
    {α : ℝ} (hα : α ∈ Set.Icc (-arcRad Q 1) (1 - arcRad Q 1) \ ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2) :
    ∃ q : ℕ, ∃ a : ℤ, R₀ < q ∧ q ≤ Q ∧ Int.gcd a q = 1 ∧
      |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
  obtain ⟨⟨hα_lo, hα_hi⟩, hnot_maj⟩ := hα
  obtain ⟨q, a, hq1, hqQ, hcop, hlt⟩ := dirichlet_approx α Q (by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have happrox_sq : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
    have hqQ_R : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
    have h1 : 1 / ((q : ℝ) * (Q : ℝ)) ≤ 1 / ((q : ℝ) ^ 2) :=
      one_div_le_one_div_of_le (sq_pos_of_pos hqpos) (by nlinarith)
    exact hlt.le.trans h1
  refine ⟨q, a, ?_, hqQ, hcop, happrox_sq⟩
  by_contra hle
  push_neg at hle
  have hqR : (q : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hle
  have h2RQ_R : 2 * (R₀ : ℝ) < (Q : ℝ) := by exact_mod_cast h2RQ
  have ha_ge0 : 0 ≤ a := by
    by_contra hneg
    have ha_le : (a : ℝ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
    have haq : (a : ℝ) / (q : ℝ) ≤ -(1 / (q : ℝ)) := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right ha_le hqpos.le
    have h1q : 1 / (R₀ : ℝ) ≤ 1 / (q : ℝ) := one_div_le_one_div_of_le hqpos hqR
    have h1Q : 1 / ((q : ℝ) * (Q : ℝ)) ≤ 1 / (Q : ℝ) :=
      one_div_le_one_div_of_le hQpos (by nlinarith [show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq1])
    have h2Q : 2 / (Q : ℝ) < 1 / (R₀ : ℝ) := by
      rw [div_lt_div_iff₀ hQpos (by positivity)]; linarith
    dsimp only [arcRad] at hα_lo
    rw [Nat.cast_one, one_mul] at hα_lo
    have habs_ge : α - (a : ℝ) / (q : ℝ) ≤ |α - (a : ℝ) / (q : ℝ)| := le_abs_self _
    have h2eq : 2 / (Q : ℝ) = 1 / (Q : ℝ) + 1 / (Q : ℝ) := by ring
    linarith
  have ha_ltq : a < (q : ℤ) := by
    by_contra hge
    have ha_ge : (q : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : (q : ℤ) ≤ a)
    have haq : 1 ≤ (a : ℝ) / (q : ℝ) := (one_le_div hqpos).mpr ha_ge
    have h1Q : 1 / ((q : ℝ) * (Q : ℝ)) ≤ 1 / (Q : ℝ) :=
      one_div_le_one_div_of_le hQpos (by nlinarith [show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq1])
    dsimp only [arcRad] at hα_hi
    rw [Nat.cast_one, one_mul] at hα_hi
    have habs_ge : (a : ℝ) / (q : ℝ) - α ≤ |α - (a : ℝ) / (q : ℝ)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  set an : ℕ := a.toNat
  have han_eq : (an : ℤ) = a := Int.toNat_of_nonneg ha_ge0
  have han_lt : an < q := by omega
  have han_cop : Nat.Coprime an q := by
    unfold Nat.Coprime
    have h1 : Int.gcd (an : ℤ) (q : ℤ) = 1 := by rwa [han_eq]
    simpa [Int.gcd] using h1
  apply hnot_maj
  rw [Set.mem_iUnion₂]
  refine ⟨⟨q, an⟩, mem_arcIndex.mpr ⟨⟨hq1, hle⟩, han_lt, han_cop⟩, ?_⟩
  have hcast : (an : ℝ) = (a : ℝ) := by exact_mod_cast han_eq
  have hbounds := abs_le.mp hlt.le
  rw [← hcast] at hbounds
  exact ⟨by dsimp only [arcRad]; linarith [hbounds.1], by dsimp only [arcRad]; linarith [hbounds.2]⟩

/-! ## Section 3: Parity reduction for Ramanujan sums and Major-Arc Main Term -/

lemma ramanujan_sum_range_eq (q v : ℕ) (hq : 1 ≤ q) :
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      e (-((v : ℝ) * (a : ℝ) / (q : ℝ))) =
    ((∑ d ∈ q.divisors, ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) *
      (if d ∣ v then (d : ℝ) else 0) : ℝ) : ℂ) := by
  have hshift : ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      e (-((v : ℝ) * (a : ℝ) / (q : ℝ))) =
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        e (-((v : ℝ) * (a : ℝ) / (q : ℝ))) := by
    refine (Finset.sum_bij (fun c _ => c % q) ?_ ?_ ?_ ?_).symm
    · intro c hc
      obtain ⟨_, hcop⟩ := Finset.mem_filter.mp hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt c (by omega)), ?_⟩
      unfold Nat.Coprime at hcop ⊢
      rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hcop
    · intro a ha b hb hab
      obtain ⟨haI, _⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbI, _⟩ := Finset.mem_filter.mp hb
      obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp haI
      obtain ⟨hb1, hbq⟩ := Finset.mem_Icc.mp hbI
      by_cases haq' : a = q <;> by_cases hbq' : b = q
      · rw [haq', hbq']
      · rw [haq', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
      · rw [hbq', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab; exact hab
    · intro a ha
      obtain ⟨haR, hcop⟩ := Finset.mem_filter.mp ha
      have halt : a < q := Finset.mem_range.mp haR
      by_cases ha0 : a = 0
      · subst ha0
        have hq1 : q = 1 := by simpa using hcop.gcd_eq_one
        refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq, le_rfl⟩, by rw [hq1]; simp⟩, Nat.mod_self q⟩
      · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, halt.le⟩, hcop⟩, Nat.mod_eq_of_lt halt⟩
    · intro c hc
      obtain ⟨hcI, _⟩ := Finset.mem_filter.mp hc
      obtain ⟨_, hcq⟩ := Finset.mem_Icc.mp hcI
      by_cases hceq : c = q
      · rw [hceq]
        have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
        rw [Nat.mod_self, Nat.cast_zero, mul_zero, zero_div, neg_zero, e_zero]
        have heq : -((v : ℝ) * (q : ℝ) / (q : ℝ)) = ((-(v : ℤ) : ℤ) : ℝ) := by
          rw [Int.cast_neg, Int.cast_natCast]; field_simp [hqpos.ne']
        rw [heq, e_int]
      · rw [Nat.mod_eq_of_lt (by omega)]
  rw [hshift]
  exact ramanujan_sum_eq q v hq

lemma odd_ramanujan_two_mul_arg (r t : ℕ) (hodd : ¬ 2 ∣ r) :
    ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
      (if d ∣ 2 * t then (d : ℝ) else 0) =
    ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
      (if d ∣ t then (d : ℝ) else 0) := by
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdr : d ∣ r := Nat.dvd_of_mem_divisors hd
  have hd_odd : ¬ 2 ∣ d := fun h2d => hodd (h2d.trans hdr)
  have hcop2 : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hd_odd).symm
  have hiff : d ∣ 2 * t ↔ d ∣ t := ⟨fun h => hcop2.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h 2⟩
  simp [hiff]

lemma even_ramanujan_two_mul (r t : ℕ) (hr : 1 ≤ r) (hodd : ¬ 2 ∣ r) :
    ∑ d ∈ (2 * r).divisors, ((ArithmeticFunction.moebius ((2 * r) / d) : ℤ) : ℝ) *
      (if d ∣ 2 * t then (d : ℝ) else 0) =
    ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
      (if d ∣ t then (d : ℝ) else 0) := by
  have hdiv_eq : (2 * r).divisors = r.divisors ∪ r.divisors.image (fun d => 2 * d) := by
    ext x
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hx, _⟩
      by_cases h2x : 2 ∣ x
      · obtain ⟨d, rfl⟩ := h2x
        right
        refine ⟨d, ⟨?_, by omega⟩, rfl⟩
        exact (mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0)).mp hx
      · left
        have hcop2 : Nat.Coprime x 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2x).symm
        exact ⟨hcop2.dvd_of_dvd_mul_left hx, by omega⟩
    · rintro (⟨hxr, _⟩ | ⟨d, ⟨hdr, _⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right hxr 2, by omega⟩
      · exact ⟨mul_dvd_mul_left 2 hdr, by omega⟩
  have hdisj : Disjoint r.divisors (r.divisors.image (fun d => 2 * d)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx2
    exact hodd (dvd_trans ⟨d, rfl⟩ (Nat.dvd_of_mem_divisors hx1))
  rw [hdiv_eq, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ hab => by omega)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdr : d ∣ r := Nat.dvd_of_mem_divisors hd
  have hd_odd : ¬ 2 ∣ d := fun h2d => hodd (h2d.trans hdr)
  have hcop2d : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hd_odd).symm
  have hiff1 : d ∣ 2 * t ↔ d ∣ t := ⟨fun h => hcop2d.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h 2⟩
  have hiff2 : 2 * d ∣ 2 * t ↔ d ∣ t := mul_dvd_mul_iff_left (by norm_num)
  have hrd_odd : ¬ 2 ∣ (r / d) := fun h2 => hodd (h2.trans (Nat.div_dvd_of_dvd hdr))
  have hcop2rd : Nat.Coprime 2 (r / d) := Nat.prime_two.coprime_iff_not_dvd.mpr hrd_odd
  have hdiv1 : (2 * r) / d = 2 * (r / d) := Nat.mul_div_assoc 2 hdr
  have hdiv2 : (2 * r) / (2 * d) = r / d := Nat.mul_div_mul_left r d (by norm_num)
  have hmu2 : ArithmeticFunction.moebius (2 * (r / d)) = -ArithmeticFunction.moebius (r / d) := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop2rd,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two, neg_one_mul]
  simp only [hdiv1, hdiv2, hmu2, hiff1, hiff2]
  split_ifs <;> push_cast <;> ring

lemma moebius_totient_two_mul (r : ℕ) (hodd : ¬ 2 ∣ r) :
    (((ArithmeticFunction.moebius (2 * r) : ℤ) : ℝ) ^ 2 / ((2 * r).totient : ℝ) ^ 2) =
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) := by
  have hcop : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr hodd
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two, neg_one_mul,
    Nat.totient_mul hcop, Nat.totient_two, one_mul]
  push_cast; ring

lemma odd_block_singular_lower (K M R : ℕ) (hR : 36864 ≤ R) (hM4 : M ^ 4 ≤ K) :
    (1 / 4 : ℝ) * (M : ℝ) - Real.exp 88 * (Real.log (R : ℝ)) ^ 16 ≤
      ∑ r ∈ (Finset.Icc 1 R).filter (fun r => ¬ 2 ∣ r),
        (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
          ∑ m ∈ Finset.Icc 1 M,
            ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
              (if d ∣ (K - m ^ 4) then (d : ℝ) else 0) := by
  let mainSum : ℝ := ∑ r ∈ (Finset.Icc 1 R).filter (fun r => ¬ 2 ∣ r),
    (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
      ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (fourthRootCount K d : ℝ)
  have hmain_ge : (1 / 4 : ℝ) ≤ mainSum := fourth_singular_series_sum_lower K R hR
  have herr_le : ∑ r ∈ (Finset.Icc 1 R).filter (fun r => ¬ 2 ∣ r),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
        ∑ d ∈ r.divisors, (d : ℝ) * (fourthRootCount K d : ℝ) ≤
      Real.exp 88 * (Real.log (R : ℝ)) ^ 16 :=
    fourth_singular_error_sum_le K R (by omega)
  have hdiff : |(∑ r ∈ (Finset.Icc 1 R).filter (fun r => ¬ 2 ∣ r),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
        ∑ m ∈ Finset.Icc 1 M,
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
            (if d ∣ (K - m ^ 4) then (d : ℝ) else 0)) - (M : ℝ) * mainSum| ≤
      Real.exp 88 * (Real.log (R : ℝ)) ^ 16 := by
    have hMmain : (M : ℝ) * mainSum = ∑ r ∈ (Finset.Icc 1 R).filter (fun r => ¬ 2 ∣ r),
        (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
            ((d : ℝ) * (((M : ℝ) / (d : ℝ)) * (fourthRootCount K d : ℝ))) := by
      dsimp only [mainSum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr0 : r ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1; omega
      rw [← mul_assoc, mul_comm (M : ℝ), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
      field_simp [hdpos.ne']
    rw [hMmain, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ (Finset.Icc 1 R).filter (fun r => ¬ 2 ∣ r), _|
        ≤ ∑ r ∈ (Finset.Icc 1 R).filter (fun r => ¬ 2 ∣ r),
            |(((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
              (∑ m ∈ Finset.Icc 1 M,
                ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
                  (if d ∣ (K - m ^ 4) then (d : ℝ) else 0)) -
             (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
              ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
                ((d : ℝ) * (((M : ℝ) / (d : ℝ)) * (fourthRootCount K d : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ (Finset.Icc 1 R).filter (fun r => ¬ 2 ∣ r),
            (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
              ∑ d ∈ r.divisors, (d : ℝ) * (fourthRootCount K d : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hswap : ∑ m ∈ Finset.Icc 1 M,
              ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
                (if d ∣ (K - m ^ 4) then (d : ℝ) else 0) =
              ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
                ((d : ℝ) * (((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 4))).card : ℝ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm (d : ℝ)]
          rw [hswap, ← Finset.sum_sub_distrib]
          calc |∑ d ∈ r.divisors, _|
              ≤ ∑ d ∈ r.divisors,
                  |((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
                    ((d : ℝ) * (((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 4))).card : ℝ)) -
                   ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
                    ((d : ℝ) * (((M : ℝ) / (d : ℝ)) * (fourthRootCount K d : ℝ)))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ d ∈ r.divisors, (d : ℝ) * (fourthRootCount K d : ℝ) := by
                refine Finset.sum_le_sum fun d hd => ?_
                have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
                have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
                rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hd_nn]
                have hmu_le : |((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ)| ≤ 1 := by
                  by_cases hsq : Squarefree (r / d)
                  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
                    push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
                  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
                have hsub_le := card_Icc_fourth_dvd_sub_main_le M K d hdpos hM4
                calc |((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ)| *
                      ((d : ℝ) * |(((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 4))).card : ℝ) -
                        (M : ℝ) / (d : ℝ) * (fourthRootCount K d : ℝ)|)
                    ≤ 1 * ((d : ℝ) * (fourthRootCount K d : ℝ)) :=
                      mul_le_mul hmu_le (mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg d))
                        (by positivity) (by norm_num)
                  _ = (d : ℝ) * (fourthRootCount K d : ℝ) := one_mul _
      _ ≤ Real.exp 88 * (Real.log (R : ℝ)) ^ 16 := herr_le
  have h1 := (abs_le.mp hdiff).1
  nlinarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M]

lemma full_q_singular_lower (K M R₀ : ℕ) (hR₀ : 73728 ≤ R₀) (hM4 : M ^ 4 ≤ K) :
    (1 / 2 : ℝ) * (M : ℝ) - 2 * Real.exp 88 * (Real.log (R₀ : ℝ)) ^ 16 ≤
      ∑ q ∈ Finset.Icc 1 R₀,
        (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
          ∑ m ∈ Finset.Icc 1 M,
            ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) *
              (if d ∣ (2 * K - 2 * m ^ 4) then (d : ℝ) else 0) := by
  let f : ℕ → ℝ := fun q =>
    (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
      ∑ m ∈ Finset.Icc 1 M,
        ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) *
          (if d ∣ (2 * K - 2 * m ^ 4) then (d : ℝ) else 0)
  have hsplit : ∑ q ∈ Finset.Icc 1 R₀, f q =
      (∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r), f r) +
      (∑ r ∈ (Finset.Icc 1 (R₀ / 2)).filter (fun r => ¬ 2 ∣ r), f (2 * r)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 R₀) (fun q => ¬ 2 ∣ q)]
    congr 1
    have h4zero : ∀ q ∈ (Finset.Icc 1 R₀).filter (fun q => ¬ ¬ 2 ∣ q),
        4 ∣ q → f q = 0 := by
      intro q _ h4
      dsimp only [f]
      have hnsq : ¬ Squarefree q := by
        intro hsq
        obtain ⟨t, rfl⟩ := h4
        exact (by norm_num : ¬ IsUnit (2 : ℕ)) (hsq 2 ⟨t, by ring⟩)
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
    have heven_filt : ∑ q ∈ (Finset.Icc 1 R₀).filter (fun q => ¬ ¬ 2 ∣ q), f q =
        ∑ q ∈ ((Finset.Icc 1 R₀).filter (fun q => 2 ∣ q)).filter (fun q => ¬ 4 ∣ q), f q := by
      have h2eq : (Finset.Icc 1 R₀).filter (fun q => ¬ ¬ 2 ∣ q) =
          (Finset.Icc 1 R₀).filter (fun q => 2 ∣ q) := by
        ext q; simp only [Finset.mem_filter, not_not]
      rw [h2eq, ← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 R₀).filter (fun q => 2 ∣ q)) (fun q => ¬ 4 ∣ q)]
      have h0 : ∑ q ∈ ((Finset.Icc 1 R₀).filter (fun q => 2 ∣ q)).filter (fun q => ¬ ¬ 4 ∣ q), f q = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        obtain ⟨hq1, hq4⟩ := Finset.mem_filter.mp hq
        have hq4' : 4 ∣ q := not_not.mp hq4
        exact h4zero q (by rw [h2eq]; exact hq1) hq4'
      rw [h0, add_zero]
    rw [heven_filt]
    refine (Finset.sum_bij (fun r _ => 2 * r) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro r hr
      obtain ⟨hrIcc, hodd⟩ := Finset.mem_filter.mp hr
      obtain ⟨hr1, hrhi⟩ := Finset.mem_Icc.mp hrIcc
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨r, rfl⟩⟩, ?_⟩
      intro h4
      obtain ⟨t, ht⟩ := h4
      exact hodd ⟨t, by omega⟩
    · intro r1 _ r2 _ heq; omega
    · intro q hq
      obtain ⟨hq1, hnot4⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqIcc, h2q⟩ := Finset.mem_filter.mp hq1
      obtain ⟨hqpos, hqR⟩ := Finset.mem_Icc.mp hqIcc
      obtain ⟨r, rfl⟩ := h2q
      refine ⟨r, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, fun h2r => ?_⟩
      obtain ⟨t, rfl⟩ := h2r
      exact hnot4 ⟨t, by ring⟩
  have hf_odd : ∀ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      f r = (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
        ∑ m ∈ Finset.Icc 1 M,
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
            (if d ∣ (K - m ^ 4) then (d : ℝ) else 0) := by
    intro r hr
    have hodd := (Finset.mem_filter.mp hr).2
    dsimp only [f]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm4K : m ^ 4 ≤ K := (Nat.pow_le_pow_left (Finset.mem_Icc.mp hm).2 4).trans hM4
    have heq : 2 * K - 2 * m ^ 4 = 2 * (K - m ^ 4) := by omega
    rw [heq]
    exact odd_ramanujan_two_mul_arg r (K - m ^ 4) hodd
  have hf_even : ∀ r ∈ (Finset.Icc 1 (R₀ / 2)).filter (fun r => ¬ 2 ∣ r),
      f (2 * r) = (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
        ∑ m ∈ Finset.Icc 1 M,
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
            (if d ∣ (K - m ^ 4) then (d : ℝ) else 0) := by
    intro r hr
    obtain ⟨hrIcc, hodd⟩ := Finset.mem_filter.mp hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hrIcc).1
    dsimp only [f]
    rw [moebius_totient_two_mul r hodd]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm4K : m ^ 4 ≤ K := (Nat.pow_le_pow_left (Finset.mem_Icc.mp hm).2 4).trans hM4
    have heq : 2 * K - 2 * m ^ 4 = 2 * (K - m ^ 4) := by omega
    rw [heq]
    exact even_ramanujan_two_mul r (K - m ^ 4) hr1 hodd
  change _ ≤ ∑ q ∈ Finset.Icc 1 R₀, f q
  rw [hsplit, Finset.sum_congr rfl hf_odd, Finset.sum_congr rfl hf_even]
  have h1 := odd_block_singular_lower K M R₀ (by omega) hM4
  have h2 := odd_block_singular_lower K M (R₀ / 2) (by omega) hM4
  have hlog_le : Real.log ((R₀ / 2 : ℕ) : ℝ) ≤ Real.log (R₀ : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < R₀ / 2)) (by exact_mod_cast Nat.div_le_self R₀ 2)
  have hlog_nn : 0 ≤ Real.log ((R₀ / 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R₀ / 2))
  have hpow_le : (Real.log ((R₀ / 2 : ℕ) : ℝ)) ^ 16 ≤ (Real.log (R₀ : ℝ)) ^ 16 :=
    pow_le_pow_left₀ hlog_nn hlog_le 16
  nlinarith [Real.exp_pos 88]

lemma Jm4_diff_J0_le {KW0 KW1 : ℝ} (hKW0 : 0 ≤ KW0) (hKW1 : 0 ≤ KW1)
    (hWbdd : ∀ x, |W_fn x| ≤ KW0) (hWlip : ∀ x y, |W_fn x - W_fn y| ≤ KW1 * |x - y|)
    {N M : ℕ} (hNpos : (0 : ℝ) < (N : ℝ)) (hM4_le_sqrt : (M : ℝ) ^ 4 ≤ (N : ℝ) ^ (1 / 2 : ℝ))
    (h2M4_lt : 5 * (2 * M ^ 4) < N) (m : ℕ) (hm : m ∈ Finset.Icc 1 M) :
    let J : ℕ → ℝ := fun m =>
      ∑ n ∈ Finset.Icc 1 (N - 2 * m ^ 4),
        if n ≤ N ∧ (N - 2 * m ^ 4) - n ≤ N ∧ 1 ≤ (N - 2 * m ^ 4) - n then
          W_fn ((n : ℝ) / (N : ℝ)) * W_fn ((((N - 2 * m ^ 4) - n : ℕ) : ℝ) / (N : ℝ))
        else 0
    let J0 : ℝ := ∑ n ∈ Finset.Icc 1 N, W_fn ((n : ℝ) / (N : ℝ)) * W_fn (((N - n : ℕ) : ℝ) / (N : ℝ))
    |J m - J0| ≤ 2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) := by
  intro J J0
  have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
  have h2m4 : 5 * (2 * m ^ 4) < N :=
    (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hmM 4))).trans_lt h2M4_lt
  have h2m4_R : ((2 * m ^ 4 : ℕ) : ℝ) < (N : ℝ) / 5 := by
    have h3 : (5 : ℝ) * ((2 * m ^ 4 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast h2m4
    linarith
  have hzero_hi : ∀ n ∈ Finset.Icc 1 N, N - 2 * m ^ 4 ≤ n → W_fn ((n : ℝ) / (N : ℝ)) = 0 := by
    intro n _ hn
    apply Function.notMem_support.mp
    intro hmem
    have hhi := (div_le_iff₀ hNpos).mp (W_fn_support hmem).2
    have h1 : (N : ℝ) - ((2 * m ^ 4 : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [← Nat.cast_sub (by omega : 2 * m ^ 4 ≤ N)]; exact_mod_cast hn
    linarith
  have hJm_eq : J m = ∑ n ∈ Finset.Icc 1 N,
      W_fn ((n : ℝ) / (N : ℝ)) * W_fn ((((N - 2 * m ^ 4) - n : ℕ) : ℝ) / (N : ℝ)) := by
    dsimp only [J]
    have hsub : Finset.Icc 1 (N - 2 * m ^ 4) ⊆ Finset.Icc 1 N := fun n hn => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨h1, h2.trans (Nat.sub_le ..)⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨_, hnv⟩ := Finset.mem_Icc.mp hn
      by_cases hlt : n < N - 2 * m ^ 4
      · rw [if_pos ⟨hnv.trans (Nat.sub_le ..), (Nat.sub_le ..).trans (Nat.sub_le ..), by omega⟩]
      · rw [if_neg (by omega), hzero_hi n (hsub hn) (by omega), zero_mul]
    · intro n hn hnot
      have hge : N - 2 * m ^ 4 < n := by simp only [Finset.mem_Icc] at hn hnot; omega
      rw [hzero_hi n hn hge.le, zero_mul]
  rw [hJm_eq]
  dsimp only [J0]
  rw [← Finset.sum_sub_distrib]
  calc |∑ n ∈ Finset.Icc 1 N, (W_fn ((n : ℝ) / (N : ℝ)) * W_fn ((((N - 2 * m ^ 4) - n : ℕ) : ℝ) / (N : ℝ)) -
          W_fn ((n : ℝ) / (N : ℝ)) * W_fn (((N - n : ℕ) : ℝ) / (N : ℝ)))|
      ≤ ∑ n ∈ Finset.Icc 1 N, |W_fn ((n : ℝ) / (N : ℝ)) * W_fn ((((N - 2 * m ^ 4) - n : ℕ) : ℝ) / (N : ℝ)) -
          W_fn ((n : ℝ) / (N : ℝ)) * W_fn (((N - n : ℕ) : ℝ) / (N : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, (KW0 * KW1 * (2 * (M : ℝ) ^ 4 / (N : ℝ))) := by
        refine Finset.sum_le_sum fun n hn => ?_
        by_cases hge : N - 2 * m ^ 4 ≤ n
        · rw [hzero_hi n hn hge, zero_mul, zero_mul, sub_self, abs_zero]
          positivity
        · push_neg at hge
          rw [← mul_sub, abs_mul]
          have h1 : |W_fn ((n : ℝ) / (N : ℝ))| ≤ KW0 := hWbdd _
          have h2 : |W_fn ((((N - 2 * m ^ 4) - n : ℕ) : ℝ) / (N : ℝ)) - W_fn (((N - n : ℕ) : ℝ) / (N : ℝ))| ≤
              KW1 * |((((N - 2 * m ^ 4) - n : ℕ) : ℝ) / (N : ℝ)) - (((N - n : ℕ) : ℝ) / (N : ℝ))| :=
            hWlip _ _
          have harg : |((((N - 2 * m ^ 4) - n : ℕ) : ℝ) / (N : ℝ)) - (((N - n : ℕ) : ℝ) / (N : ℝ))| ≤
              2 * (M : ℝ) ^ 4 / (N : ℝ) := by
            have hnat : ((N - 2 * m ^ 4) - n : ℕ) + 2 * m ^ 4 = N - n := by omega
            have hcast : ((((N - 2 * m ^ 4) - n : ℕ) : ℝ) - ((N - n : ℕ) : ℝ)) = -(2 * (m : ℝ) ^ 4) := by
              have hR : (((N - 2 * m ^ 4) - n : ℕ) : ℝ) + 2 * (m : ℝ) ^ 4 = ((N - n : ℕ) : ℝ) := by
                exact_mod_cast hnat
              linarith
            rw [← sub_div, hcast, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos hNpos]
            apply div_le_div_of_nonneg_right _ hNpos.le
            have hm4 : (m : ℝ) ^ 4 ≤ (M : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hmM) 4
            linarith
          calc |W_fn ((n : ℝ) / (N : ℝ))| *
                |W_fn ((((N - 2 * m ^ 4) - n : ℕ) : ℝ) / (N : ℝ)) - W_fn (((N - n : ℕ) : ℝ) / (N : ℝ))|
              ≤ KW0 * (KW1 * (2 * (M : ℝ) ^ 4 / (N : ℝ))) :=
                mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left harg hKW1)) (abs_nonneg _) hKW0
            _ = KW0 * KW1 * (2 * (M : ℝ) ^ 4 / (N : ℝ)) := by ring
    _ = 2 * KW0 * KW1 * (M : ℝ) ^ 4 := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        field_simp [hNpos.ne']
    _ ≤ 2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) := by
        have hnn : 0 ≤ 2 * KW0 * KW1 := by positivity
        exact mul_le_mul_of_nonneg_left hM4_le_sqrt hnn

lemma major_arc_main_lower_fourth :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ KW2 KW0 KW1 : ℝ, 0 ≤ KW0 ∧ 0 ≤ KW1 ∧ 0 ≤ KW2 ∧
      ∃ N_main : ℕ, 100 ≤ N_main ∧
      ∀ N M R₀ Q : ℕ, N_main ≤ N → Even N → 73728 ≤ R₀ → 2 * R₀ < Q →
        (R₀ : ℝ) * (Q : ℝ) ≤ (M : ℝ) ^ 4 → 5 * (2 * M ^ 4) < N →
        (M : ℝ) ^ 4 ≤ (N : ℝ) ^ (1 / 2 : ℝ) →
        2 * Real.exp 88 * (Real.log (R₀ : ℝ)) ^ 16 ≤ (1 / 4 : ℝ) * (M : ℝ) →
        (R₀ : ℝ) * (M : ℝ) ^ 13 * KW2 ^ 2 / ((N : ℝ) ^ 2) +
          (R₀ : ℝ) * (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ)) ≤
            c₀ * (M : ℝ) * (N : ℝ) →
        c₀ * ((M : ℝ) * (N : ℝ)) ≤
          (∑ q ∈ Finset.Icc 1 R₀,
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              intervalIntegral (fun β : ℝ =>
                M_arc_fn W_fn N q β ^ 2 * F4 M ((a : ℝ) / (q : ℝ) + β) *
                  e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
                (-arcRad Q q) (arcRad Q q) volume).re := by
  obtain ⟨KW0, KW1, KW2, hKW0, hKW1, hKW2, hWbdd, hWlip, hW2nd⟩ :=
    bump_bounds W_fn_contDiff W_fn_support_01
  obtain ⟨cW, hcW, N_J0, _, hJ0_lo⟩ :=
    J0_lower (W_fn_contDiff 0).continuous W_fn_nonneg W_fn_half_pos
  refine ⟨cW / 8, by positivity, KW2, KW0, KW1, hKW0, hKW1, hKW2, max N_J0 100, le_max_right .., ?_⟩
  intro N M R₀ Q hN hEven hR₀ h2RQ hRQM h2M4_lt hM4_sqrt hlogR_err herr_small
  obtain ⟨K, hNK⟩ := hEven
  have hKeq : N = 2 * K := by omega
  have hN100 : 100 ≤ N := (le_max_right ..).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hM4K : M ^ 4 ≤ K := by omega
  let J0 : ℝ := ∑ n ∈ Finset.Icc 1 N, W_fn ((n : ℝ) / (N : ℝ)) * W_fn (((N - n : ℕ) : ℝ) / (N : ℝ))
  have hJ0_ge : cW * (N : ℝ) ≤ J0 := hJ0_lo N ((le_max_left ..).trans hN)
  let J : ℕ → ℝ := fun m =>
    ∑ n ∈ Finset.Icc 1 (N - 2 * m ^ 4),
      if n ≤ N ∧ (N - 2 * m ^ 4) - n ≤ N ∧ 1 ≤ (N - 2 * m ^ 4) - n then
        W_fn ((n : ℝ) / (N : ℝ)) * W_fn ((((N - 2 * m ^ 4) - n : ℕ) : ℝ) / (N : ℝ))
      else 0
  -- Exact decomposition per (q, a)
  let T : ℕ → ℕ → ℂ := fun q a =>
    intervalIntegral (fun β : ℝ =>
      M_arc_fn W_fn N q β ^ 2 * F4 M ((a : ℝ) / (q : ℝ) + β) *
        e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
      (-arcRad Q q) (arcRad Q q) volume
  let MainTerm : ℂ := ((J0 : ℝ) : ℂ) *
    ∑ q ∈ Finset.Icc 1 R₀,
      ((((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M,
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            e (-(((N - 2 * m ^ 4 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)))
  have hdiff_bound : ‖(∑ q ∈ Finset.Icc 1 R₀, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), T q a) -
      MainTerm‖ ≤
      (R₀ : ℝ) * (M : ℝ) ^ 13 * KW2 ^ 2 / ((N : ℝ) ^ 2) +
        (R₀ : ℝ) * (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ)) := by
    -- Express each ∑_a T q a via m-sum
    have hq_eq : ∀ q ∈ Finset.Icc 1 R₀,
        (∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), T q a) -
        ((J0 : ℝ) : ℂ) * ((((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M,
            ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
              e (-(((N - 2 * m ^ 4 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ))) =
        ((((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) *
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            ∑ m ∈ Finset.Icc 1 M,
              e (-(((N - 2 * m ^ 4 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ))) *
                ((intervalIntegral (fun β : ℝ => V_sum W_fn N β ^ 2 * e (-((N - 2 * m ^ 4 : ℕ) : ℝ) * β))
                    (-arcRad Q q) (arcRad Q q) volume - ((J m : ℝ) : ℂ)) +
                  (((J m : ℝ) : ℂ) - ((J0 : ℝ) : ℂ))) := by
      intro q _
      have hT_exp : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          T q a = ((((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) *
            ∑ m ∈ Finset.Icc 1 M,
              e (-(((N - 2 * m ^ 4 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ))) *
                intervalIntegral (fun β : ℝ => V_sum W_fn N β ^ 2 * e (-((N - 2 * m ^ 4 : ℕ) : ℝ) * β))
                  (-arcRad Q q) (arcRad Q q) volume := by
        intro a _
        dsimp only [T]
        have hint_eq : ∀ β : ℝ,
            M_arc_fn W_fn N q β ^ 2 * F4 M ((a : ℝ) / (q : ℝ) + β) *
              e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
            ∑ m ∈ Finset.Icc 1 M,
              (((((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) *
                e (-(((N - 2 * m ^ 4 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ)))) *
              (V_sum W_fn N β ^ 2 * e (-((N - 2 * m ^ 4 : ℕ) : ℝ) * β)) := by
          intro β
          unfold M_arc_fn F4
          rw [mul_pow, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm4 : 2 * m ^ 4 ≤ N := by
            have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
            have : m ^ 4 ≤ M ^ 4 := Nat.pow_le_pow_left hmM 4
            omega
          have he_split : e (2 * (m : ℝ) ^ 4 * ((a : ℝ) / (q : ℝ) + β)) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)) =
              e (-(((N - 2 * m ^ 4 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ))) * e (-((N - 2 * m ^ 4 : ℕ) : ℝ) * β) := by
            rw [← e_add, ← e_add]
            congr 1
            rw [Nat.cast_sub hm4]
            push_cast; ring
          have hmu_sq : (((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) : ℝ) : ℂ)) ^ 2 =
              ((((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
          calc (((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) ^ 2 * V_sum W_fn N β ^ 2) *
                e (2 * (m : ℝ) ^ 4 * ((a : ℝ) / (q : ℝ) + β)) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))
              = (((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) ^ 2 * V_sum W_fn N β ^ 2) *
                  (e (2 * (m : ℝ) ^ 4 * ((a : ℝ) / (q : ℝ) + β)) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β))) := by ring
            _ = _ := by rw [he_split, hmu_sq]; ring
        simp_rw [hint_eq]
        rw [integral_finset_sum_complex]
        · simp_rw [intervalIntegral.integral_const_mul, mul_assoc]
          rw [← Finset.mul_sum]
        · intro m _
          exact (continuous_const.mul ((V_sum_continuous W_fn N).pow 2 |>.mul
            (continuous_e.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
      rw [Finset.sum_congr rfl hT_exp, ← Finset.mul_sum]
      have hcomm : ∑ m ∈ Finset.Icc 1 M, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          e (-(((N - 2 * m ^ 4 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ))) =
          ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), ∑ m ∈ Finset.Icc 1 M,
            e (-(((N - 2 * m ^ 4 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ))) := Finset.sum_comm
      rw [hcomm, mul_comm ((J0 : ℝ) : ℂ), mul_assoc, ← mul_sub]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    have hMain_rw : MainTerm = ∑ q ∈ Finset.Icc 1 R₀,
        ((J0 : ℝ) : ℂ) * ((((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            e (-(((N - 2 * m ^ 4 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ))) := by
      dsimp only [MainTerm]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    rw [hMain_rw, ← Finset.sum_sub_distrib, Finset.sum_congr rfl hq_eq]
    calc ‖∑ q ∈ Finset.Icc 1 R₀, _‖
        ≤ ∑ q ∈ Finset.Icc 1 R₀,
            ‖((((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) *
              ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                ∑ m ∈ Finset.Icc 1 M,
                  e (-(((N - 2 * m ^ 4 : ℕ) : ℝ) * (a : ℝ) / (q : ℝ))) *
                    ((intervalIntegral (fun β : ℝ => V_sum W_fn N β ^ 2 * e (-((N - 2 * m ^ 4 : ℕ) : ℝ) * β))
                        (-arcRad Q q) (arcRad Q q) volume - ((J m : ℝ) : ℂ)) +
                      (((J m : ℝ) : ℂ) - ((J0 : ℝ) : ℂ)))‖ := norm_sum_le _ _
      _ ≤ ∑ _q ∈ Finset.Icc 1 R₀,
            ((M : ℝ) ^ 13 * KW2 ^ 2 / ((N : ℝ) ^ 2) +
              (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ))) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨hq1, hqR⟩ := Finset.mem_Icc.mp hq
          have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
          have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
          have hrad_pos : 0 < arcRad Q q := by dsimp only [arcRad]; positivity
          have hrad_half : arcRad Q q ≤ 1 / 2 := by
            dsimp only [arcRad]
            have hqQ2 : (2 : ℝ) ≤ (q : ℝ) * (Q : ℝ) := by
              have : 2 ≤ q * Q := by nlinarith
              exact_mod_cast this
            exact one_div_le_one_div_of_le (by norm_num) hqQ2
          have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
          have hmu_le : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 ≤ 1 := by
            by_cases hsq : Squarefree q
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
              push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
          have hcoeff_phi : (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) * (q.totient : ℝ) ≤ 1 := by
            have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
            rw [div_mul_eq_mul_div, div_le_one (sq_pos_of_pos hphi_pos)]
            nlinarith
          have hinner_m : ∀ m ∈ Finset.Icc 1 M,
              ‖(intervalIntegral (fun β : ℝ => V_sum W_fn N β ^ 2 * e (-((N - 2 * m ^ 4 : ℕ) : ℝ) * β))
                  (-arcRad Q q) (arcRad Q q) volume - ((J m : ℝ) : ℂ)) +
                (((J m : ℝ) : ℂ) - ((J0 : ℝ) : ℂ))‖ ≤
              (M : ℝ) ^ 12 * KW2 ^ 2 / ((N : ℝ) ^ 2) + 2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) := by
            intro m hm
            have hm4_le : 2 * m ^ 4 ≤ N := by
              have : m ^ 4 ≤ M ^ 4 := Nat.pow_le_pow_left (Finset.mem_Icc.mp hm).2 4
              omega
            have hJm_int := full_integral_V_sq (W := W_fn) N (N - 2 * m ^ 4) (Nat.sub_le ..)
            have htail_diff : ‖intervalIntegral (fun β : ℝ => V_sum W_fn N β ^ 2 * e (-((N - 2 * m ^ 4 : ℕ) : ℝ) * β))
                (-arcRad Q q) (arcRad Q q) volume - ((J m : ℝ) : ℂ)‖ ≤
                (M : ℝ) ^ 12 * KW2 ^ 2 / ((N : ℝ) ^ 2) := by
              let gβ : ℝ → ℂ := fun β => V_sum W_fn N β ^ 2 * e (-((N - 2 * m ^ 4 : ℕ) : ℝ) * β)
              have hg_cont : Continuous gβ := ((V_sum_continuous W_fn N).pow 2).mul
                (continuous_e.comp (continuous_const.mul continuous_id))
              have hsplit_int : intervalIntegral gβ (-(1 / 2 : ℝ)) (1 / 2) volume =
                  intervalIntegral gβ (-(1 / 2 : ℝ)) (-arcRad Q q) volume +
                  intervalIntegral gβ (-arcRad Q q) (arcRad Q q) volume +
                  intervalIntegral gβ (arcRad Q q) (1 / 2) volume := by
                have h1 := (intervalIntegral.integral_add_adjacent_intervals
                  (hg_cont.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) (-arcRad Q q))
                  (hg_cont.intervalIntegrable (μ := volume) (-arcRad Q q) (arcRad Q q))).symm
                have h2 := (intervalIntegral.integral_add_adjacent_intervals
                  (hg_cont.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) (arcRad Q q))
                  (hg_cont.intervalIntegrable (μ := volume) (arcRad Q q) (1 / 2))).symm
                rw [h2, h1]
              have hfull_eq : intervalIntegral gβ (-(1 / 2 : ℝ)) (1 / 2) volume = ((J m : ℝ) : ℂ) := hJm_int
              have hsub_eq : intervalIntegral gβ (-arcRad Q q) (arcRad Q q) volume - ((J m : ℝ) : ℂ) =
                  -(intervalIntegral gβ (-(1 / 2 : ℝ)) (-arcRad Q q) volume +
                    intervalIntegral gβ (arcRad Q q) (1 / 2) volume) := by
                rw [← hfull_eq, hsplit_int]; ring
              rw [hsub_eq, norm_neg]
              have hgnorm : ∀ β : ℝ, ‖gβ β‖ = ‖V_sum W_fn N β‖ ^ 2 := fun β => by
                dsimp only [gβ]; rw [norm_mul, norm_pow, norm_e, mul_one]
              have hL : ‖intervalIntegral gβ (-(1 / 2 : ℝ)) (-arcRad Q q) volume‖ ≤
                  intervalIntegral (fun β => ‖V_sum W_fn N β‖ ^ 2) (-(1 / 2 : ℝ)) (-arcRad Q q) volume := by
                have h := intervalIntegral.norm_integral_le_integral_norm (a := -(1 / 2 : ℝ)) (b := -arcRad Q q)
                  (f := gβ) (μ := volume) (by linarith)
                simpa [hgnorm] using h
              have hR : ‖intervalIntegral gβ (arcRad Q q) (1 / 2) volume‖ ≤
                  intervalIntegral (fun β => ‖V_sum W_fn N β‖ ^ 2) (arcRad Q q) (1 / 2) volume := by
                have h := intervalIntegral.norm_integral_le_integral_norm (a := arcRad Q q) (b := 1 / 2)
                  (f := gβ) (μ := volume) hrad_half
                simpa [hgnorm] using h
              have htail := tail_integral_V_sq_le hKW2 W_fn_support hW2nd (by omega : 20 ≤ N) hrad_pos hrad_half
              have hrad_inv : 1 / (arcRad Q q) ^ 3 ≤ (M : ℝ) ^ 12 := by
                dsimp only [arcRad]
                rw [div_pow, one_pow, one_div_one_div]
                have hqQ_le : (q : ℝ) * (Q : ℝ) ≤ (M : ℝ) ^ 4 :=
                  (mul_le_mul_of_nonneg_right (by exact_mod_cast hqR) hQpos.le).trans hRQM
                calc ((q : ℝ) * (Q : ℝ)) ^ 3 ≤ ((M : ℝ) ^ 4) ^ 3 := pow_le_pow_left₀ (by positivity) hqQ_le 3
                  _ = (M : ℝ) ^ 12 := by ring
              calc ‖intervalIntegral gβ (-(1 / 2 : ℝ)) (-arcRad Q q) volume +
                      intervalIntegral gβ (arcRad Q q) (1 / 2) volume‖
                  ≤ ‖intervalIntegral gβ (-(1 / 2 : ℝ)) (-arcRad Q q) volume‖ +
                      ‖intervalIntegral gβ (arcRad Q q) (1 / 2) volume‖ := norm_add_le _ _
                _ ≤ intervalIntegral (fun β => ‖V_sum W_fn N β‖ ^ 2) (-(1 / 2 : ℝ)) (-arcRad Q q) volume +
                      intervalIntegral (fun β => ‖V_sum W_fn N β‖ ^ 2) (arcRad Q q) (1 / 2) volume :=
                    (add_le_add hL hR)
                _ ≤ KW2 ^ 2 / (384 * (N : ℝ) ^ 2 * (arcRad Q q) ^ 3) := htail
                _ = (KW2 ^ 2 / (384 * (N : ℝ) ^ 2)) * (1 / (arcRad Q q) ^ 3) := by ring
                _ ≤ (KW2 ^ 2 / (384 * (N : ℝ) ^ 2)) * (M : ℝ) ^ 12 :=
                    mul_le_mul_of_nonneg_left hrad_inv (by positivity)
                _ ≤ (M : ℝ) ^ 12 * KW2 ^ 2 / ((N : ℝ) ^ 2) := by
                    have hnn : 0 ≤ (M : ℝ) ^ 12 * KW2 ^ 2 / ((N : ℝ) ^ 2) := by positivity
                    have heq : (KW2 ^ 2 / (384 * (N : ℝ) ^ 2)) * (M : ℝ) ^ 12 =
                        ((M : ℝ) ^ 12 * KW2 ^ 2 / ((N : ℝ) ^ 2)) / 384 := by ring
                    rw [heq]; linarith
            have hJ_diff : ‖((J m : ℝ) : ℂ) - ((J0 : ℝ) : ℂ)‖ ≤ 2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
              exact Jm4_diff_J0_le hKW0 hKW1 hWbdd hWlip hNpos hM4_sqrt h2M4_lt m hm
            exact (norm_add_le _ _).trans (add_le_add htail_diff hJ_diff)
          have hcard_a : (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ) = (q.totient : ℝ) := by
            have h1 : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = q.totient := by
              rw [Nat.totient_eq_card_coprime]
              congr 1; ext a; simp [Nat.coprime_comm]
            exact_mod_cast h1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          calc (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
                ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), _‖
              ≤ (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
                ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                  ∑ m ∈ Finset.Icc 1 M,
                    ((M : ℝ) ^ 12 * KW2 ^ 2 / ((N : ℝ) ^ 2) + 2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
                rw [norm_mul, norm_e, one_mul]
                exact hinner_m m hm
            _ = ((((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) * (q.totient : ℝ)) *
                ((M : ℝ) ^ 13 * KW2 ^ 2 / ((N : ℝ) ^ 2) + (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ))) := by
                simp_rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, hcard_a]
                ring
            _ ≤ 1 * ((M : ℝ) ^ 13 * KW2 ^ 2 / ((N : ℝ) ^ 2) + (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_right hcoeff_phi (by positivity)
            _ = _ := one_mul _
      _ = (R₀ : ℝ) * (M : ℝ) ^ 13 * KW2 ^ 2 / ((N : ℝ) ^ 2) +
            (R₀ : ℝ) * (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  -- MainTerm is real and ≥ (cW / 4) * M * N
  have hMain_re : (cW / 4) * ((M : ℝ) * (N : ℝ)) ≤ MainTerm.re := by
    have hMain_real : MainTerm = ((J0 * ∑ q ∈ Finset.Icc 1 R₀,
        (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
          ∑ m ∈ Finset.Icc 1 M,
            ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) *
              (if d ∣ (2 * K - 2 * m ^ 4) then (d : ℝ) else 0) : ℝ) : ℂ) := by
      dsimp only [MainTerm]
      rw [Complex.ofReal_mul]
      congr 1
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      rw [Complex.ofReal_mul]
      congr 1
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hKeq]
      exact ramanujan_sum_range_eq q (2 * K - 2 * m ^ 4) hq1
    rw [hMain_real, Complex.ofReal_re]
    have hsing := full_q_singular_lower K M R₀ hR₀ hM4K
    have hsing_ge : (1 / 4 : ℝ) * (M : ℝ) ≤ ∑ q ∈ Finset.Icc 1 R₀,
        (((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
          ∑ m ∈ Finset.Icc 1 M,
            ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius (q / d) : ℤ) : ℝ) *
              (if d ∣ (2 * K - 2 * m ^ 4) then (d : ℝ) else 0) := by linarith
    have h1 := mul_le_mul hJ0_ge hsing_ge (by positivity) (by linarith [mul_pos hcW hNpos])
    linarith
  have hre_diff : |(∑ q ∈ Finset.Icc 1 R₀, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), T q a).re -
      MainTerm.re| ≤
      ‖(∑ q ∈ Finset.Icc 1 R₀, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), T q a) - MainTerm‖ := by
    rw [← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have hlo := (abs_le.mp (hre_diff.trans (hdiff_bound.trans herr_small))).1
  dsimp only [T] at hlo
  linarith

/-! ## Section 4: Major-arc replacement error via Gallagher L2 -/

lemma sum_coprime_range_eq_Icc (q : ℕ) (hq : 1 ≤ q) (f : ℕ → ℝ) (hf_per : f 0 = f q) :
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), f a =
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q), f a := by
  refine (Finset.sum_bij (fun c _ => c % q) ?_ ?_ ?_ ?_).symm
  · intro c hc
    obtain ⟨_, hcop⟩ := Finset.mem_filter.mp hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt c (by omega)), ?_⟩
    unfold Nat.Coprime at hcop ⊢
    rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hcop
  · intro a ha b hb hab
    obtain ⟨haI, _⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbI, _⟩ := Finset.mem_filter.mp hb
    obtain ⟨ha1, haq⟩ := Finset.mem_Icc.mp haI
    obtain ⟨hb1, hbq⟩ := Finset.mem_Icc.mp hbI
    by_cases haq' : a = q <;> by_cases hbq' : b = q
    · rw [haq', hbq']
    · rw [haq', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
    · rw [hbq', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab; exact hab
  · intro a ha
    obtain ⟨haR, hcop⟩ := Finset.mem_filter.mp ha
    have halt : a < q := Finset.mem_range.mp haR
    by_cases ha0 : a = 0
    · subst ha0
      have hq1 : q = 1 := by simpa using hcop.gcd_eq_one
      refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq, le_rfl⟩, by rw [hq1]; simp⟩, Nat.mod_self q⟩
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, halt.le⟩, hcop⟩, Nat.mod_eq_of_lt halt⟩
  · intro c hc
    obtain ⟨hcI, _⟩ := Finset.mem_filter.mp hc
    obtain ⟨_, hcq⟩ := Finset.mem_Icc.mp hcI
    by_cases hceq : c = q
    · subst hceq; rw [Nat.mod_self, hf_per]
    · rw [Nat.mod_eq_of_lt (by omega)]

lemma major_arc_repl_bound_fourth {C_gal : ℝ} (hCgal : 0 < C_gal)
    {N M R₀ Q : ℕ} (hN : 2 ≤ N) (hR₀ : 1 ≤ R₀) (h2RQ : 2 * R₀ < Q)
    (hGalN : ∀ q : ℕ, 1 ≤ q → q ≤ R₀ →
      intervalIntegral (fun β : ℝ =>
        ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
          ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
        (-arcRad Q q) (arcRad Q q) volume ≤
      C_gal * (q : ℝ) * arcRad Q q * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :
    ‖∑ q ∈ Finset.Icc 1 R₀,
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        intervalIntegral (fun β : ℝ =>
          (P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
            F4 M ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
          (-arcRad Q q) (arcRad Q q) volume‖ ≤
      (M : ℝ) *
        Real.sqrt (C_gal * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * ((R₀ : ℝ) / (Q : ℝ))) *
        Real.sqrt (4 * (N : ℝ) * Real.log (N : ℝ) + 2 * (N : ℝ) * (R₀ : ℝ)) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hLnn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  -- Define L2 integrals per arc x = ⟨q, a⟩
  let A_arc : (Σ _ : ℕ, ℕ) → ℝ := fun x =>
    intervalIntegral (fun β : ℝ =>
      ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) - M_arc_fn W_fn N x.1 β‖ ^ 2)
      (-arcRad Q x.1) (arcRad Q x.1) volume
  let B_arc : (Σ _ : ℕ, ℕ) → ℝ := fun x =>
    intervalIntegral (fun β : ℝ =>
      ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) + M_arc_fn W_fn N x.1 β‖ ^ 2)
      (-arcRad Q x.1) (arcRad Q x.1) volume
  have hA_nn : ∀ x ∈ arcIndex R₀, 0 ≤ A_arc x := fun x _ =>
    intervalIntegral.integral_nonneg (by dsimp only [arcRad]; linarith [show (0 : ℝ) ≤ 1 / ((x.1 : ℝ) * (Q : ℝ)) by positivity])
      fun _ _ => sq_nonneg _
  have hB_nn : ∀ x ∈ arcIndex R₀, 0 ≤ B_arc x := fun x _ =>
    intervalIntegral.integral_nonneg (by dsimp only [arcRad]; linarith [show (0 : ℝ) ≤ 1 / ((x.1 : ℝ) * (Q : ℝ)) by positivity])
      fun _ _ => sq_nonneg _
  have hper_arc : ∀ x ∈ arcIndex R₀,
      ‖intervalIntegral (fun β : ℝ =>
        (P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) ^ 2 - M_arc_fn W_fn N x.1 β ^ 2) *
          F4 M ((x.2 : ℝ) / (x.1 : ℝ) + β) * e (-(N : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ) + β)))
        (-arcRad Q x.1) (arcRad Q x.1) volume‖ ≤
      (M : ℝ) * (Real.sqrt (A_arc x) * Real.sqrt (B_arc x)) := by
    intro x _
    have hrad0 : 0 ≤ arcRad Q x.1 := by dsimp only [arcRad]; positivity
    have hcont1 : Continuous (fun β : ℝ => ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) - M_arc_fn W_fn N x.1 β‖) :=
      continuous_norm.comp ((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id) |>.sub
        (M_arc_continuous W_fn N x.1))
    have hcont2 : Continuous (fun β : ℝ => ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) + M_arc_fn W_fn N x.1 β‖) :=
      continuous_norm.comp ((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id) |>.add
        (M_arc_continuous W_fn N x.1))
    have hpt : ∀ β : ℝ,
        ‖(P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) ^ 2 - M_arc_fn W_fn N x.1 β ^ 2) *
          F4 M ((x.2 : ℝ) / (x.1 : ℝ) + β) * e (-(N : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ) + β))‖ ≤
        (M : ℝ) * (‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) - M_arc_fn W_fn N x.1 β‖ *
          ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) + M_arc_fn W_fn N x.1 β‖) := by
      intro β
      have hsqdiff : P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) ^ 2 - M_arc_fn W_fn N x.1 β ^ 2 =
          (P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) - M_arc_fn W_fn N x.1 β) *
          (P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) + M_arc_fn W_fn N x.1 β) := by ring
      rw [norm_mul, norm_mul, norm_e, mul_one, hsqdiff, norm_mul]
      have hF4 := norm_F4_le M ((x.2 : ℝ) / (x.1 : ℝ) + β)
      have hmul := mul_le_mul_of_nonneg_left hF4
        (mul_nonneg (norm_nonneg (P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) - M_arc_fn W_fn N x.1 β))
          (norm_nonneg (P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) + M_arc_fn W_fn N x.1 β)))
      linarith
    have hcont_lhs : Continuous (fun β : ℝ =>
        ‖(P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) ^ 2 - M_arc_fn W_fn N x.1 β ^ 2) *
          F4 M ((x.2 : ℝ) / (x.1 : ℝ) + β) * e (-(N : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ) + β))‖) := by
      refine continuous_norm.comp ((((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)).pow 2 |>.sub
        ((M_arc_continuous W_fn N x.1).pow 2)).mul
        ((F4_continuous M).comp (continuous_const.add continuous_id)) |>.mul
        (continuous_e.comp (continuous_const.mul (continuous_const.add continuous_id))))
    calc ‖intervalIntegral _ (-arcRad Q x.1) (arcRad Q x.1) volume‖
        ≤ intervalIntegral (fun β => ‖(P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) ^ 2 - M_arc_fn W_fn N x.1 β ^ 2) *
            F4 M ((x.2 : ℝ) / (x.1 : ℝ) + β) * e (-(N : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ) + β))‖)
            (-arcRad Q x.1) (arcRad Q x.1) volume :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ intervalIntegral (fun β => (M : ℝ) *
            (‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) - M_arc_fn W_fn N x.1 β‖ *
             ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) + M_arc_fn W_fn N x.1 β‖))
            (-arcRad Q x.1) (arcRad Q x.1) volume :=
          intervalIntegral.integral_mono_on (by linarith) (hcont_lhs.intervalIntegrable _ _)
            ((continuous_const.mul (hcont1.mul hcont2)).intervalIntegrable _ _) fun β _ => hpt β
      _ = (M : ℝ) * intervalIntegral (fun β =>
            ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) - M_arc_fn W_fn N x.1 β‖ *
            ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) + M_arc_fn W_fn N x.1 β‖)
            (-arcRad Q x.1) (arcRad Q x.1) volume :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (M : ℝ) * (Real.sqrt (A_arc x) * Real.sqrt (B_arc x)) :=
          mul_le_mul_of_nonneg_left
            (integral_mul_le_sqrt_mul_sqrt (by linarith) _ _ hcont1 hcont2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
            (Nat.cast_nonneg M)
  -- Bound ∑_{x ∈ arcIndex R₀} A_arc x via Gallagher
  have hsumA : ∑ x ∈ arcIndex R₀, A_arc x ≤
      C_gal * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * ((R₀ : ℝ) / (Q : ℝ)) := by
    rw [arcIndex, Finset.sum_sigma]
    calc ∑ q ∈ Finset.Icc 1 R₀, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), A_arc ⟨q, a⟩
        ≤ ∑ q ∈ Finset.Icc 1 R₀, (C_gal * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (Q : ℝ)) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨hq1, hqR⟩ := Finset.mem_Icc.mp hq
          have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
          have hswap : ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), A_arc ⟨q, a⟩ =
              intervalIntegral (fun β : ℝ =>
                ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                  ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
                (-arcRad Q q) (arcRad Q q) volume := by
            have hint_sum : ∀ (s : Finset ℕ),
                intervalIntegral (fun β : ℝ => ∑ a ∈ s,
                  ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
                  (-arcRad Q q) (arcRad Q q) volume =
                ∑ a ∈ s, intervalIntegral (fun β : ℝ =>
                  ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
                  (-arcRad Q q) (arcRad Q q) volume := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | @insert a t hat ih =>
                have hrew : (fun β : ℝ => ∑ b ∈ insert a t,
                    ‖P_sum W_fn N ((b : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2) =
                    (fun β : ℝ => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2 +
                      ∑ b ∈ t, ‖P_sum W_fn N ((b : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2) := by
                  ext β; exact Finset.sum_insert hat
                rw [hrew, Finset.sum_insert hat, intervalIntegral.integral_add, ih]
                · exact ((continuous_norm.comp ((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id) |>.sub
                    (M_arc_continuous W_fn N q))).pow 2).intervalIntegrable _ _
                · have hcont_t : Continuous (fun β : ℝ => ∑ b ∈ t,
                      ‖P_sum W_fn N ((b : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2) := by
                    clear ih hat hrew
                    induction t using Finset.induction_on with
                    | empty => simp [continuous_const]
                    | @insert b u hbu ihu =>
                      have hr : (fun β : ℝ => ∑ c ∈ insert b u,
                          ‖P_sum W_fn N ((c : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2) =
                          (fun β : ℝ => ‖P_sum W_fn N ((b : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2 +
                            ∑ c ∈ u, ‖P_sum W_fn N ((c : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2) := by
                        ext β; exact Finset.sum_insert hbu
                      rw [hr]
                      exact ((continuous_norm.comp ((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id) |>.sub
                        (M_arc_continuous W_fn N q))).pow 2).add ihu
                  exact hcont_t.intervalIntegrable _ _
            exact (hint_sum _).symm
          have hcongr_a : ∀ β : ℝ,
              ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
                ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2 =
              ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
                ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2 := by
            intro β
            apply sum_coprime_range_eq_Icc q hq1
            simp only [Nat.cast_zero, zero_div, zero_add, div_self hqpos.ne']
            rw [add_comm (1 : ℝ) β, P_sum_periodic W_fn N β]
          rw [hswap, intervalIntegral.integral_congr fun β _ => hcongr_a β]
          have hg := hGalN q hq1 hqR
          have hcancel : C_gal * (q : ℝ) * arcRad Q q * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 =
              C_gal * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (Q : ℝ) := by
            dsimp only [arcRad]; field_simp [hqpos.ne', hQpos.ne']
          linarith
      _ = C_gal * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * ((R₀ : ℝ) / (Q : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  -- Bound ∑_{x ∈ arcIndex R₀} B_arc x ≤ 2 * ∫_ℳ ‖P‖^2 + 2 * ∫_ℳ ‖M_arc‖^2
  have hsumB : ∑ x ∈ arcIndex R₀, B_arc x ≤
      4 * (N : ℝ) * Real.log (N : ℝ) + 2 * (N : ℝ) * (R₀ : ℝ) := by
    have hptB : ∀ x ∈ arcIndex R₀, B_arc x ≤
        2 * intervalIntegral (fun β : ℝ => ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β)‖ ^ 2)
            (-arcRad Q x.1) (arcRad Q x.1) volume +
        2 * intervalIntegral (fun β : ℝ => ‖M_arc_fn W_fn N x.1 β‖ ^ 2)
            (-arcRad Q x.1) (arcRad Q x.1) volume := by
      intro x _
      have hrad0 : 0 ≤ arcRad Q x.1 := by dsimp only [arcRad]; positivity
      have hPcont : Continuous (fun β : ℝ => ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β)‖ ^ 2) :=
        (continuous_norm.comp ((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id))).pow 2
      have hMcont : Continuous (fun β : ℝ => ‖M_arc_fn W_fn N x.1 β‖ ^ 2) :=
        (continuous_norm.comp (M_arc_continuous W_fn N x.1)).pow 2
      have hBcont : Continuous (fun β : ℝ => ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) + M_arc_fn W_fn N x.1 β‖ ^ 2) :=
        (continuous_norm.comp (((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)).add
          (M_arc_continuous W_fn N x.1))).pow 2
      have hle_pt : ∀ β : ℝ,
          ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) + M_arc_fn W_fn N x.1 β‖ ^ 2 ≤
          2 * ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β)‖ ^ 2 + 2 * ‖M_arc_fn W_fn N x.1 β‖ ^ 2 := by
        intro β
        have h1 := norm_add_le (P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β)) (M_arc_fn W_fn N x.1 β)
        nlinarith [sq_nonneg (‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β)‖ - ‖M_arc_fn W_fn N x.1 β‖),
          norm_nonneg (P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) + M_arc_fn W_fn N x.1 β)]
      calc B_arc x
          ≤ intervalIntegral (fun β => 2 * ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β)‖ ^ 2 +
              2 * ‖M_arc_fn W_fn N x.1 β‖ ^ 2) (-arcRad Q x.1) (arcRad Q x.1) volume :=
            intervalIntegral.integral_mono_on (by linarith) (hBcont.intervalIntegrable _ _)
              (((continuous_const.mul hPcont).add (continuous_const.mul hMcont)).intervalIntegrable _ _)
              fun β _ => hle_pt β
        _ = _ := by
            have hadd := intervalIntegral.integral_add
              (f := fun β : ℝ => 2 * ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β)‖ ^ 2)
              (g := fun β : ℝ => 2 * ‖M_arc_fn W_fn N x.1 β‖ ^ 2)
              (a := -arcRad Q x.1) (b := arcRad Q x.1) (μ := volume)
              ((continuous_const.mul hPcont).intervalIntegrable _ _)
              ((continuous_const.mul hMcont).intervalIntegrable _ _)
            rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hP_sum_le : ∑ x ∈ arcIndex R₀,
        intervalIntegral (fun β : ℝ => ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β)‖ ^ 2)
          (-arcRad Q x.1) (arcRad Q x.1) volume ≤ 2 * (N : ℝ) * Real.log (N : ℝ) := by
      have hPcont_sq : Continuous (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) :=
        (continuous_norm.comp (P_sum_continuous W_fn N)).pow 2
      have hPper_sq : Function.Periodic (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) 1 := fun α => by
        simp [P_sum_periodic W_fn N α]
      have harc_eq : ∀ x ∈ arcIndex R₀,
          intervalIntegral (fun β : ℝ => ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β)‖ ^ 2)
            (-arcRad Q x.1) (arcRad Q x.1) volume =
          ∫ α in arcSet Q x.1 x.2, ‖P_sum W_fn N α‖ ^ 2 := by
        intro x _
        unfold arcSet
        have hrad0 : 0 ≤ arcRad Q x.1 := by dsimp only [arcRad]; positivity
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
        have hcomp := intervalIntegral.integral_comp_add_left (f := fun α => ‖P_sum W_fn N α‖ ^ 2)
          (a := -arcRad Q x.1) (b := arcRad Q x.1) (d := (x.2 : ℝ) / (x.1 : ℝ))
        have ha : (x.2 : ℝ) / (x.1 : ℝ) + -arcRad Q x.1 = (x.2 : ℝ) / (x.1 : ℝ) - arcRad Q x.1 := by ring
        rw [ha] at hcomp; exact hcomp
      rw [Finset.sum_congr rfl harc_eq]
      have hint_base : IntegrableOn (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2)
          (Set.Icc (-arcRad Q 1) (1 - arcRad Q 1)) volume := hPcont_sq.integrableOn_Icc
      have hbi : ∑ x ∈ arcIndex R₀, ∫ α in arcSet Q x.1 x.2, ‖P_sum W_fn N α‖ ^ 2 =
          ∫ α in ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2, ‖P_sum W_fn N α‖ ^ 2 :=
        (MeasureTheory.integral_biUnion_finset (arcIndex R₀)
          (fun _ _ => measurableSet_Icc)
          (fun x hx y hy hne => arcSet_disjoint hR₀ h2RQ hx hy hne)
          (fun x hx => hint_base.mono_set (arcSet_subset_base hR₀ h2RQ hx))).symm
      rw [hbi]
      have hsub : (⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2) ⊆ Set.Icc (-arcRad Q 1) (1 - arcRad Q 1) := by
        intro α hα; rw [Set.mem_iUnion₂] at hα; rcases hα with ⟨x, hx, hαx⟩
        exact arcSet_subset_base hR₀ h2RQ hx hαx
      calc ∫ α in ⋃ x ∈ arcIndex R₀, arcSet Q x.1 x.2, ‖P_sum W_fn N α‖ ^ 2
          ≤ ∫ α in Set.Icc (-arcRad Q 1) (1 - arcRad Q 1), ‖P_sum W_fn N α‖ ^ 2 :=
            MeasureTheory.setIntegral_mono_set hint_base (Filter.Eventually.of_forall fun _ => sq_nonneg _)
              (Filter.Eventually.of_forall fun _ h => hsub h)
        _ = intervalIntegral (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) (-arcRad Q 1) (1 - arcRad Q 1) volume := by
            rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
        _ = intervalIntegral (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) 0 1 volume := by
            have h := hPper_sq.intervalIntegral_add_eq (-arcRad Q 1) 0
            have h1 : -arcRad Q 1 + 1 = 1 - arcRad Q 1 := by ring
            rw [h1, zero_add] at h; exact h
        _ ≤ 2 * (N : ℝ) * Real.log (N : ℝ) := parseval_P_le N hN
    have hM_sum_le : ∑ x ∈ arcIndex R₀,
        intervalIntegral (fun β : ℝ => ‖M_arc_fn W_fn N x.1 β‖ ^ 2)
          (-arcRad Q x.1) (arcRad Q x.1) volume ≤ (N : ℝ) * (R₀ : ℝ) := by
      rw [arcIndex, Finset.sum_sigma]
      calc ∑ q ∈ Finset.Icc 1 R₀, ∑ _a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
            intervalIntegral (fun β : ℝ => ‖M_arc_fn W_fn N q β‖ ^ 2) (-arcRad Q q) (arcRad Q q) volume
          ≤ ∑ q ∈ Finset.Icc 1 R₀, (N : ℝ) := by
            refine Finset.sum_le_sum fun q hq => ?_
            obtain ⟨hq1, _⟩ := Finset.mem_Icc.mp hq
            have hrad0 : 0 ≤ arcRad Q q := by dsimp only [arcRad]; positivity
            have hrad_half : arcRad Q q ≤ 1 / 2 := by
              dsimp only [arcRad]
              have hqQ2 : (2 : ℝ) ≤ (q : ℝ) * (Q : ℝ) := by
                have : 2 ≤ q * Q := by nlinarith
                exact_mod_cast this
              exact one_div_le_one_div_of_le (by norm_num) hqQ2
            have hcard_a : (((Finset.range q).filter (fun a => Nat.Coprime a q)).card : ℝ) = (q.totient : ℝ) := by
              have h1 : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = q.totient := by
                rw [Nat.totient_eq_card_coprime]
                congr 1; ext a; simp [Nat.coprime_comm]
              exact_mod_cast h1
            have hphi1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
            rw [Finset.sum_const, nsmul_eq_mul, hcard_a]
            calc (q.totient : ℝ) * intervalIntegral (fun β : ℝ => ‖M_arc_fn W_fn N q β‖ ^ 2) (-arcRad Q q) (arcRad Q q) volume
                ≤ (q.totient : ℝ) * ((N : ℝ) / (q.totient : ℝ) ^ 2) :=
                  mul_le_mul_of_nonneg_left (parseval_Marc_le N q hq1 (arcRad Q q) hrad0 hrad_half) (by positivity)
              _ = (N : ℝ) / (q.totient : ℝ) := by field_simp [show (q.totient : ℝ) ≠ 0 by linarith]
              _ ≤ (N : ℝ) := div_le_self (Nat.cast_nonneg N) hphi1
        _ = (N : ℝ) * (R₀ : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    calc ∑ x ∈ arcIndex R₀, B_arc x
        ≤ ∑ x ∈ arcIndex R₀,
            (2 * intervalIntegral (fun β : ℝ => ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β)‖ ^ 2)
                (-arcRad Q x.1) (arcRad Q x.1) volume +
             2 * intervalIntegral (fun β : ℝ => ‖M_arc_fn W_fn N x.1 β‖ ^ 2)
                (-arcRad Q x.1) (arcRad Q x.1) volume) := Finset.sum_le_sum hptB
      _ = 2 * (∑ x ∈ arcIndex R₀, intervalIntegral (fun β : ℝ => ‖P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β)‖ ^ 2)
              (-arcRad Q x.1) (arcRad Q x.1) volume) +
          2 * (∑ x ∈ arcIndex R₀, intervalIntegral (fun β : ℝ => ‖M_arc_fn W_fn N x.1 β‖ ^ 2)
              (-arcRad Q x.1) (arcRad Q x.1) volume) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (2 * (N : ℝ) * Real.log (N : ℝ)) + 2 * ((N : ℝ) * (R₀ : ℝ)) :=
          (add_le_add (mul_le_mul_of_nonneg_left hP_sum_le (by norm_num))
            (mul_le_mul_of_nonneg_left hM_sum_le (by norm_num)))
      _ = 4 * (N : ℝ) * Real.log (N : ℝ) + 2 * (N : ℝ) * (R₀ : ℝ) := by ring
  -- Combine via discrete Cauchy-Schwarz over arcIndex R₀
  have hnested : ∑ q ∈ Finset.Icc 1 R₀, ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      intervalIntegral (fun β : ℝ =>
        (P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
          F4 M ((a : ℝ) / (q : ℝ) + β) * e (-(N : ℝ) * ((a : ℝ) / (q : ℝ) + β)))
        (-arcRad Q q) (arcRad Q q) volume =
      ∑ x ∈ arcIndex R₀,
        intervalIntegral (fun β : ℝ =>
          (P_sum W_fn N ((x.2 : ℝ) / (x.1 : ℝ) + β) ^ 2 - M_arc_fn W_fn N x.1 β ^ 2) *
            F4 M ((x.2 : ℝ) / (x.1 : ℝ) + β) * e (-(N : ℝ) * ((x.2 : ℝ) / (x.1 : ℝ) + β)))
          (-arcRad Q x.1) (arcRad Q x.1) volume := by
    rw [arcIndex, Finset.sum_sigma]
  rw [hnested]
  calc ‖∑ x ∈ arcIndex R₀, _‖
      ≤ ∑ x ∈ arcIndex R₀, ‖intervalIntegral _ (-arcRad Q x.1) (arcRad Q x.1) volume‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ arcIndex R₀, ((M : ℝ) * (Real.sqrt (A_arc x) * Real.sqrt (B_arc x))) :=
        Finset.sum_le_sum hper_arc
    _ = (M : ℝ) * ∑ x ∈ arcIndex R₀, (Real.sqrt (A_arc x) * Real.sqrt (B_arc x)) := by
        rw [← Finset.mul_sum]
    _ ≤ (M : ℝ) * (Real.sqrt (∑ x ∈ arcIndex R₀, (Real.sqrt (A_arc x)) ^ 2) *
          Real.sqrt (∑ x ∈ arcIndex R₀, (Real.sqrt (B_arc x)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt (arcIndex R₀) _ _) (Nat.cast_nonneg M)
    _ = (M : ℝ) * (Real.sqrt (∑ x ∈ arcIndex R₀, A_arc x) * Real.sqrt (∑ x ∈ arcIndex R₀, B_arc x)) := by
        congr 2
        · exact congrArg Real.sqrt (Finset.sum_congr rfl fun x hx => Real.sq_sqrt (hA_nn x hx))
        · exact congrArg Real.sqrt (Finset.sum_congr rfl fun x hx => Real.sq_sqrt (hB_nn x hx))
    _ ≤ (M : ℝ) * (Real.sqrt (C_gal * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * ((R₀ : ℝ) / (Q : ℝ))) *
          Real.sqrt (4 * (N : ℝ) * Real.log (N : ℝ) + 2 * (N : ℝ) * (R₀ : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.sqrt_le_sqrt hsumA) (Real.sqrt_le_sqrt hsumB) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (Nat.cast_nonneg M)
    _ = (M : ℝ) *
        Real.sqrt (C_gal * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 * ((R₀ : ℝ) / (Q : ℝ))) *
        Real.sqrt (4 * (N : ℝ) * Real.log (N : ℝ) + 2 * (N : ℝ) * (R₀ : ℝ)) := by ring

end

end Conjectures.Goldbach.SingleNFourthPowerShiftEightGrh.MajorArcMainAndRepl
