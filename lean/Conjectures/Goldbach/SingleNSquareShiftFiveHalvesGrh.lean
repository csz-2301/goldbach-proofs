import Mathlib
import Conjectures.Goldbach.SingleNSmoothQuadraticPoisson
import Conjectures.Goldbach.SingleNMajorMainAndSieveL2
import Conjectures.Goldbach.SingleNGallagherMajorArcGrh

/-!
# Positive density of Goldbach shifts `N - 2 m^2` for `m ≤ C₀ (log N)^(5/2)` under GRH

This module assembles `SingleNSmoothQuadraticPoisson`, `SingleNMajorMainAndSieveL2`,
and the Gallagher major-arc L2 input under GRH to prove that for every sufficiently
large even integer `N`, a positive proportion of `m ∈ [1, ⌊C₀ (log N)^(5/2)⌋]`
satisfies `N = p₁ + p₂ + 2 m^2` with primes `p₁, p₂`.
-/

open scoped BigOperators
open Complex MeasureTheory Filter Topology

namespace Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrhAux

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

/-- Continuity of a finite sum of continuous functions. -/
lemma cont_finset_sum {ι α β : Type*} [TopologicalSpace α] [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => Finset.sum s (fun i => f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Linearity of `intervalIntegral` over finite sums. -/
lemma int_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    intervalIntegral (fun x => Finset.sum s (fun i => f i x)) a b MeasureTheory.volume =
      Finset.sum s (fun i => intervalIntegral (f i) a b MeasureTheory.volume) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have hk_int := hf k (Finset.mem_insert_self k s)
    have hs_int : IntervalIntegrable (fun x => Finset.sum s (fun i => f i x))
        MeasureTheory.volume a b := by
      have h1 : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b :=
        fun i hi => hf i (Finset.mem_insert_of_mem hi)
      clear ih hk_int hf hk k
      induction s using Finset.induction_on with
      | empty => simp
      | insert j t hj iht =>
        simp only [Finset.sum_insert hj]
        exact (h1 j (Finset.mem_insert_self j t)).add
          (iht (fun i hi => h1 i (Finset.mem_insert_of_mem hi)))
    rw [intervalIntegral.integral_add hk_int hs_int,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-! ## Section 1: Explicit smooth bump functions `W` and `φ` -/

noncomputable def W_bump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 10, 1 / 4, by norm_num, by norm_num⟩

noncomputable def phi_bump : ContDiffBump (3 / 4 : ℝ) :=
  ⟨1 / 16, 1 / 5, by norm_num, by norm_num⟩

noncomputable def W_fn : ℝ → ℝ := W_bump
noncomputable def phi_fn : ℝ → ℝ := phi_bump

lemma W_fn_contDiff (j : ℕ) : ContDiff ℝ j W_fn := W_bump.contDiff
lemma W_fn_nonneg (x : ℝ) : 0 ≤ W_fn x := W_bump.nonneg
lemma W_fn_le_one (x : ℝ) : W_fn x ≤ 1 := W_bump.le_one

lemma W_fn_support : Function.support W_fn ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5) := by
  intro x hx
  have hball : x ∈ Metric.ball (1 / 2 : ℝ) (1 / 4) := by
    have := W_bump.support_eq
    change x ∈ Function.support W_bump at hx
    rw [this] at hx
    exact hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
  exact ⟨by linarith, by linarith⟩

lemma W_fn_half_pos : 0 < W_fn (1 / 2) := by
  have h1 : W_fn (1 / 2) = 1 :=
    W_bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [W_bump]; norm_num))
  linarith

lemma W_fn_zero : W_fn 0 = 0 := by
  by_contra h
  have hmem := W_fn_support h
  norm_num at hmem

lemma phi_fn_contDiff (j : ℕ) : ContDiff ℝ j phi_fn := phi_bump.contDiff
lemma phi_fn_nonneg (x : ℝ) : 0 ≤ phi_fn x := phi_bump.nonneg
lemma phi_fn_le_one (x : ℝ) : phi_fn x ≤ 1 := phi_bump.le_one

lemma phi_fn_support : Function.support phi_fn ⊆ Set.Icc (1 / 2 : ℝ) 1 := by
  intro x hx
  have hball : x ∈ Metric.ball (3 / 4 : ℝ) (1 / 5) := by
    have := phi_bump.support_eq
    change x ∈ Function.support phi_bump at hx
    rw [this] at hx
    exact hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
  exact ⟨by linarith, by linarith⟩

lemma phi_fn_three_quarters_pos : 0 < phi_fn (3 / 4) := by
  have h1 : phi_fn (3 / 4) = 1 :=
    phi_bump.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [phi_bump]; norm_num))
  linarith

/-! ## Section 2: Circle-method exponentials, Parseval, and orthogonality -/

noncomputable def e (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

noncomputable def θw (n : ℕ) : ℝ :=
  if Nat.Prime n then Real.log (n : ℝ) else 0

noncomputable def P_sum (W : ℝ → ℝ) (N : ℕ) (α : ℝ) : ℂ :=
  Finset.sum (Finset.Icc 1 N) (fun n =>
    ((W ((n : ℝ) / (N : ℝ)) * θw n : ℝ) : ℂ) * e ((n : ℝ) * α))

noncomputable def M_arc_fn (W : ℝ → ℝ) (N q : ℕ) (β : ℝ) : ℂ :=
  ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
    Finset.sum (Finset.Icc 1 N) (fun n => (W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β))

noncomputable def S_phi_fn (φ : ℝ → ℝ) (M : ℕ) (θ : ℝ) : ℂ :=
  Finset.sum (Finset.Icc 1 M) (fun m => (φ ((m : ℝ) / (M : ℝ)) : ℂ) * e ((m : ℝ) ^ 2 * θ))

noncomputable def R_W_fn (W : ℝ → ℝ) (N v : ℕ) : ℝ :=
  Finset.sum (Finset.range (v + 1)) (fun p =>
    (W ((p : ℝ) / (N : ℝ)) * θw p) * (W (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p)))

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_zero : e 0 = 1 := by
  unfold e
  simp

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + (k : ℝ)) = e x := by
  rw [e_add, e_int, mul_one]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  exact Complex.norm_exp_ofReal_mul_I _

lemma conj_e (x : ℝ) : starRingEnd ℂ (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma e_continuous : Continuous e := by
  unfold e
  fun_prop

lemma P_sum_continuous (W : ℝ → ℝ) (N : ℕ) : Continuous (P_sum W N) := by
  unfold P_sum
  refine cont_finset_sum _ (fun n _ => ?_)
  exact continuous_const.mul (e_continuous.comp (continuous_const.mul continuous_id))

lemma M_arc_continuous (W : ℝ → ℝ) (N q : ℕ) : Continuous (M_arc_fn W N q) := by
  unfold M_arc_fn
  refine continuous_const.mul (cont_finset_sum _ (fun n _ => ?_))
  exact continuous_const.mul (e_continuous.comp (continuous_const.mul continuous_id))

lemma S_phi_continuous (φ : ℝ → ℝ) (M : ℕ) : Continuous (S_phi_fn φ M) := by
  unfold S_phi_fn
  refine cont_finset_sum _ (fun m _ => ?_)
  exact continuous_const.mul (e_continuous.comp (continuous_const.mul continuous_id))

lemma P_sum_periodic (W : ℝ → ℝ) (N : ℕ) : Function.Periodic (P_sum W N) 1 := by
  intro α
  unfold P_sum
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have h : (n : ℝ) * (α + 1) = (n : ℝ) * α + ((n : ℤ) : ℝ) := by push_cast; ring
  rw [h, e_add_int]

lemma S_phi_periodic (φ : ℝ → ℝ) (M : ℕ) : Function.Periodic (S_phi_fn φ M) 1 := by
  intro θ
  unfold S_phi_fn
  refine Finset.sum_congr rfl (fun m _ => ?_)
  have h : (m : ℝ) ^ 2 * (θ + 1) = (m : ℝ) ^ 2 * θ + (((m ^ 2 : ℕ) : ℤ) : ℝ) := by
    push_cast; ring
  rw [h, e_add_int]

lemma integral_e_int (k : ℤ) :
    intervalIntegral (fun α : ℝ => e ((k : ℝ) * α)) 0 1 MeasureTheory.volume =
      if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [e_zero]
  · simp only [hk, ite_false]
    set c : ℂ := (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I)
    have hc : c ≠ 0 := by
      dsimp only [c]
      refine mul_ne_zero ?_ Complex.I_ne_zero
      norm_cast
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) (e ((k : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := h1.cexp.div_const c
      have h3 : Complex.exp (c * (x : ℂ)) * c / c = e ((k : ℝ) * x) := by
        rw [mul_div_cancel_right₀ _ hc]
        unfold e
        congr 1
        dsimp only [c]
        push_cast
        ring
      rwa [h3] at h2
    have hint : IntervalIntegrable (fun α : ℝ => e ((k : ℝ) * α)) MeasureTheory.volume 0 1 :=
      (e_continuous.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : Complex.exp (c * (1 : ℂ)) = 1 := by
      dsimp only [c]
      have : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) * 1 =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have h0 : Complex.exp (c * (0 : ℂ)) = 1 := by simp
    rw [show ((1 : ℝ) : ℂ) = (1 : ℂ) from rfl, show ((0 : ℝ) : ℂ) = (0 : ℂ) from rfl, h1, h0,
      sub_self]

lemma parseval_trig_sum (N : ℕ) (c : ℕ → ℝ) :
    intervalIntegral (fun α : ℝ =>
      ‖Finset.sum (Finset.Icc 1 N) (fun n => (c n : ℂ) * e ((n : ℝ) * α))‖ ^ 2)
      0 1 MeasureTheory.volume =
    Finset.sum (Finset.Icc 1 N) (fun n => (c n) ^ 2) := by
  let S : ℝ → ℂ := fun α => Finset.sum (Finset.Icc 1 N) (fun n => (c n : ℂ) * e ((n : ℝ) * α))
  have hnorm_eq : ∀ α : ℝ, ((‖S α‖ ^ 2 : ℝ) : ℂ) =
      Finset.sum (Finset.Icc 1 N) (fun n =>
        Finset.sum (Finset.Icc 1 N) (fun m =>
          ((c n * c m : ℝ) : ℂ) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α))) := by
    intro α
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    have hconj : starRingEnd ℂ (S α) =
        Finset.sum (Finset.Icc 1 N) (fun m => (c m : ℂ) * e (-((m : ℝ) * α))) := by
      dsimp only [S]
      rw [map_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [map_mul, Complex.conj_ofReal, conj_e]
    rw [hconj]
    dsimp only [S]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have heq : e ((n : ℝ) * α) * e (-((m : ℝ) * α)) =
        e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
      rw [← e_add]
      congr 1
      push_cast
      ring
    calc (c n : ℂ) * e ((n : ℝ) * α) * ((c m : ℂ) * e (-((m : ℝ) * α)))
        = ((c n : ℂ) * (c m : ℂ)) * (e ((n : ℝ) * α) * e (-((m : ℝ) * α))) := by ring
      _ = ((c n * c m : ℝ) : ℂ) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
          rw [heq]; push_cast; ring
  have hC : ((intervalIntegral (fun α : ℝ => ‖S α‖ ^ 2) 0 1 MeasureTheory.volume : ℝ) : ℂ) =
      ((Finset.sum (Finset.Icc 1 N) (fun n => (c n) ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    have hcongr : intervalIntegral (fun α : ℝ => ((‖S α‖ ^ 2 : ℝ) : ℂ)) 0 1 MeasureTheory.volume =
        intervalIntegral (fun α : ℝ =>
          Finset.sum (Finset.Icc 1 N) (fun n =>
            Finset.sum (Finset.Icc 1 N) (fun m =>
              ((c n * c m : ℝ) : ℂ) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α))))
          0 1 MeasureTheory.volume :=
      intervalIntegral.integral_congr (fun α _ => hnorm_eq α)
    rw [hcongr, int_finset_sum]
    · trans Finset.sum (Finset.Icc 1 N) (fun n => ((c n ^ 2 : ℝ) : ℂ))
      · refine Finset.sum_congr rfl (fun n hn => ?_)
        rw [int_finset_sum]
        · have hinner : Finset.sum (Finset.Icc 1 N) (fun m =>
              intervalIntegral (fun α : ℝ =>
                ((c n * c m : ℝ) : ℂ) * e ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α)) 0 1 MeasureTheory.volume) =
              Finset.sum (Finset.Icc 1 N) (fun m =>
                if m = n then ((c n * c m : ℝ) : ℂ) else 0) := by
            refine Finset.sum_congr rfl (fun m _ => ?_)
            rw [intervalIntegral.integral_const_mul]
            have hint := integral_e_int ((n : ℤ) - (m : ℤ))
            rw [hint]
            by_cases hmn : m = n
            · subst hmn; simp
            · have hne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
              simp [hmn, hne]
          rw [hinner, Finset.sum_ite_eq' (Finset.Icc 1 N) n]
          simp [hn, sq]
        · intro m _
          exact (continuous_const.mul
            (e_continuous.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
      · push_cast; rfl
    · intro n _
      refine (cont_finset_sum _ (fun m _ => ?_)).intervalIntegrable 0 1
      exact continuous_const.mul (e_continuous.comp (continuous_const.mul continuous_id))
  exact Complex.ofReal_injective hC

lemma sum_log_primes_le (N : ℕ) :
    Finset.sum ((Finset.Icc 1 N).filter Nat.Prime) (fun p => Real.log (p : ℝ)) ≤
      2 * (N : ℝ) := by
  have hsub : (Finset.Icc 1 N).filter Nat.Prime ⊆ (Finset.range (N + 1)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp.2⟩
  have hnonneg : ∀ p ∈ (Finset.range (N + 1)).filter Nat.Prime, 0 ≤ Real.log (p : ℝ) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
  have h1 : Finset.sum ((Finset.Icc 1 N).filter Nat.Prime) (fun p => Real.log (p : ℝ)) ≤
      Finset.sum ((Finset.range (N + 1)).filter Nat.Prime) (fun p => Real.log (p : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnonneg p hp)
  have hprod : Finset.sum ((Finset.range (N + 1)).filter Nat.Prime) (fun p => Real.log (p : ℝ)) =
      Real.log ((primorial N : ℕ) : ℝ) := by
    unfold primorial
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    rw [Finset.mem_filter] at hp
    exact Nat.cast_ne_zero.mpr hp.2.ne_zero
  have hprim : ((primorial N : ℕ) : ℝ) ≤ (4 : ℝ) ^ N := by
    exact_mod_cast primorial_le_four_pow N
  have hpos : (0 : ℝ) < ((primorial N : ℕ) : ℝ) := by
    exact_mod_cast primorial_pos N
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    have hlog2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    push_cast
    linarith
  calc Finset.sum ((Finset.Icc 1 N).filter Nat.Prime) (fun p => Real.log (p : ℝ))
      ≤ Real.log ((primorial N : ℕ) : ℝ) := hprod ▸ h1
    _ ≤ Real.log ((4 : ℝ) ^ N) := Real.log_le_log hpos hprim
    _ = (N : ℝ) * Real.log 4 := Real.log_pow 4 N
    _ ≤ (N : ℝ) * 2 := mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg N)
    _ = 2 * (N : ℝ) := by ring

lemma parseval_P_le (N : ℕ) (hN : 2 ≤ N) :
    intervalIntegral (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) 0 1 MeasureTheory.volume ≤
      2 * (N : ℝ) * Real.log (N : ℝ) := by
  have hpar := parseval_trig_sum N (fun n => W_fn ((n : ℝ) / (N : ℝ)) * θw n)
  change intervalIntegral (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) 0 1 MeasureTheory.volume =
      Finset.sum (Finset.Icc 1 N) (fun n => (W_fn ((n : ℝ) / (N : ℝ)) * θw n) ^ 2) at hpar
  rw [hpar]
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hterm : Finset.sum (Finset.Icc 1 N) (fun n => (W_fn ((n : ℝ) / (N : ℝ)) * θw n) ^ 2) ≤
      Finset.sum (Finset.Icc 1 N) (fun n =>
        if Nat.Prime n then Real.log (N : ℝ) * Real.log (n : ℝ) else 0) := by
    refine Finset.sum_le_sum (fun n hn => ?_)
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
  calc Finset.sum (Finset.Icc 1 N) (fun n => (W_fn ((n : ℝ) / (N : ℝ)) * θw n) ^ 2)
      ≤ Finset.sum (Finset.Icc 1 N) (fun n =>
          if Nat.Prime n then Real.log (N : ℝ) * Real.log (n : ℝ) else 0) := hterm
    _ = Real.log (N : ℝ) * Finset.sum ((Finset.Icc 1 N).filter Nat.Prime)
          (fun p => Real.log (p : ℝ)) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        split_ifs <;> simp
    _ ≤ Real.log (N : ℝ) * (2 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_log_primes_le N) hlogN
    _ = 2 * (N : ℝ) * Real.log (N : ℝ) := by ring

lemma parseval_Marc_le (N q : ℕ) (hq : 1 ≤ q) (Δ : ℝ) (hΔ0 : 0 ≤ Δ) (hΔhalf : Δ ≤ 1 / 2) :
    intervalIntegral (fun β : ℝ => ‖M_arc_fn W_fn N q β‖ ^ 2) (-Δ) Δ MeasureTheory.volume ≤
      (N : ℝ) / ((Nat.totient q : ℝ) ^ 2) := by
  let S : ℝ → ℂ := fun β =>
    Finset.sum (Finset.Icc 1 N) (fun n => (W_fn ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β))
  have hmu_le : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    by_cases hsq : Squarefree q
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      norm_num
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hpt : ∀ β : ℝ, ‖M_arc_fn W_fn N q β‖ ^ 2 ≤
      (1 / ((Nat.totient q : ℝ) ^ 2)) * ‖S β‖ ^ 2 := by
    intro β
    unfold M_arc_fn
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hphi_pos, div_pow]
    have hmsq : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg ((ArithmeticFunction.moebius q : ℤ) : ℝ)]
    have hSnn : 0 ≤ ‖S β‖ ^ 2 := sq_nonneg _
    have hcoeff : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ^ 2 / (Nat.totient q : ℝ) ^ 2 ≤
        1 / (Nat.totient q : ℝ) ^ 2 := div_le_div_of_nonneg_right hmsq (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right hcoeff hSnn
  have hScont : Continuous (fun β : ℝ => ‖S β‖ ^ 2) := by
    have hS : Continuous S := by
      dsimp only [S]
      refine cont_finset_sum _ (fun n _ => ?_)
      exact continuous_const.mul (e_continuous.comp (continuous_const.mul continuous_id))
    exact (continuous_norm.comp hS).pow 2
  have hMcont : Continuous (fun β : ℝ => ‖M_arc_fn W_fn N q β‖ ^ 2) :=
    (continuous_norm.comp (M_arc_continuous W_fn N q)).pow 2
  have hSper : Function.Periodic (fun β : ℝ => ‖S β‖ ^ 2) 1 := by
    intro β
    have hS1 : S (β + 1) = S β := by
      dsimp only [S]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      have h : (n : ℝ) * (β + 1) = (n : ℝ) * β + ((n : ℤ) : ℝ) := by push_cast; ring
      rw [h, e_add_int]
    simp only [hS1]
  have hmono : intervalIntegral (fun β : ℝ => ‖S β‖ ^ 2) (-Δ) Δ MeasureTheory.volume ≤
      intervalIntegral (fun β : ℝ => ‖S β‖ ^ 2) (-(1 / 2 : ℝ)) (1 / 2) MeasureTheory.volume := by
    refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) ?_
      (hScont.intervalIntegrable _ _)
    exact Filter.Eventually.of_forall (fun _ => sq_nonneg _)
  have hshift : intervalIntegral (fun β : ℝ => ‖S β‖ ^ 2) (-(1 / 2 : ℝ)) (1 / 2) MeasureTheory.volume =
      intervalIntegral (fun β : ℝ => ‖S β‖ ^ 2) 0 1 MeasureTheory.volume := by
    have h := hSper.intervalIntegral_add_eq (-(1 / 2 : ℝ)) 0
    norm_num at h
    exact h
  have hpar := parseval_trig_sum N (fun n => W_fn ((n : ℝ) / (N : ℝ)))
  have hsumW : Finset.sum (Finset.Icc 1 N) (fun n => (W_fn ((n : ℝ) / (N : ℝ))) ^ 2) ≤ (N : ℝ) := by
    calc Finset.sum (Finset.Icc 1 N) (fun n => (W_fn ((n : ℝ) / (N : ℝ))) ^ 2)
        ≤ Finset.sum (Finset.Icc 1 N) (fun _ => (1 : ℝ)) := by
          refine Finset.sum_le_sum (fun n _ => ?_)
          have h0 := W_fn_nonneg ((n : ℝ) / (N : ℝ))
          have h1 := W_fn_le_one ((n : ℝ) / (N : ℝ))
          nlinarith
      _ = (N : ℝ) := by simp
  calc intervalIntegral (fun β : ℝ => ‖M_arc_fn W_fn N q β‖ ^ 2) (-Δ) Δ MeasureTheory.volume
      ≤ intervalIntegral (fun β : ℝ => (1 / (Nat.totient q : ℝ) ^ 2) * ‖S β‖ ^ 2) (-Δ) Δ MeasureTheory.volume := by
        refine intervalIntegral.integral_mono_on (by linarith) (hMcont.intervalIntegrable _ _)
          ((continuous_const.mul hScont).intervalIntegrable _ _) (fun β _ => hpt β)
    _ = (1 / (Nat.totient q : ℝ) ^ 2) *
          intervalIntegral (fun β : ℝ => ‖S β‖ ^ 2) (-Δ) Δ MeasureTheory.volume :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (1 / (Nat.totient q : ℝ) ^ 2) *
          intervalIntegral (fun β : ℝ => ‖S β‖ ^ 2) 0 1 MeasureTheory.volume := by
        rw [← hshift]
        exact mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (1 / (Nat.totient q : ℝ) ^ 2) *
          Finset.sum (Finset.Icc 1 N) (fun n => (W_fn ((n : ℝ) / (N : ℝ))) ^ 2) := by
        rw [hpar]
    _ ≤ (1 / (Nat.totient q : ℝ) ^ 2) * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hsumW (by positivity)
    _ = (N : ℝ) / (Nat.totient q : ℝ) ^ 2 := by ring

lemma circle_identity (N M : ℕ) (hMN : 2 * M ^ 2 < N) :
    (intervalIntegral (fun α : ℝ =>
      P_sum W_fn N α ^ 2 * S_phi_fn phi_fn M (2 * α) * e (-(N : ℝ) * α))
      0 1 MeasureTheory.volume).re =
    Finset.sum (Finset.Icc 1 M) (fun m =>
      phi_fn ((m : ℝ) / (M : ℝ)) * R_W_fn W_fn N (N - 2 * m ^ 2)) := by
  let a : ℕ → ℝ := fun n => W_fn ((n : ℝ) / (N : ℝ)) * θw n
  have hexpand' : ∀ α : ℝ,
      P_sum W_fn N α ^ 2 * S_phi_fn phi_fn M (2 * α) * e (-(N : ℝ) * α) =
      Finset.sum (Finset.Icc 1 M) (fun m =>
        Finset.sum (Finset.Icc 1 N) (fun n₁ =>
          Finset.sum (Finset.Icc 1 N) (fun n₂ =>
            ((phi_fn ((m : ℝ) / (M : ℝ)) * (a n₁ * a n₂) : ℝ) : ℂ) *
              e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) : ℤ) : ℝ) * α)))) := by
    intro α
    unfold P_sum S_phi_fn
    rw [sq]
    have hstep1 :
        (Finset.sum (Finset.Icc 1 N) (fun n₁ => (a n₁ : ℂ) * e ((n₁ : ℝ) * α)) *
          Finset.sum (Finset.Icc 1 N) (fun n₂ => (a n₂ : ℂ) * e ((n₂ : ℝ) * α))) *
        Finset.sum (Finset.Icc 1 M) (fun m => (phi_fn ((m : ℝ) / (M : ℝ)) : ℂ) * e ((m : ℝ) ^ 2 * (2 * α))) *
        e (-(N : ℝ) * α) =
        Finset.sum (Finset.Icc 1 M) (fun m =>
          (Finset.sum (Finset.Icc 1 N) (fun n₁ => (a n₁ : ℂ) * e ((n₁ : ℝ) * α)) *
            Finset.sum (Finset.Icc 1 N) (fun n₂ => (a n₂ : ℂ) * e ((n₂ : ℝ) * α))) *
          ((phi_fn ((m : ℝ) / (M : ℝ)) : ℂ) * e ((m : ℝ) ^ 2 * (2 * α))) *
          e (-(N : ℝ) * α)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hstep1]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n₁ _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n₂ _ => ?_)
    have heq : e ((n₁ : ℝ) * α) * e ((n₂ : ℝ) * α) * e ((m : ℝ) ^ 2 * (2 * α)) *
          e (-(N : ℝ) * α) =
        e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) : ℤ) : ℝ) * α) := by
      rw [← e_add, ← e_add, ← e_add]
      congr 1
      push_cast
      ring
    calc ((a n₁ : ℂ) * e ((n₁ : ℝ) * α)) * ((a n₂ : ℂ) * e ((n₂ : ℝ) * α)) *
            ((phi_fn ((m : ℝ) / (M : ℝ)) : ℂ) * e ((m : ℝ) ^ 2 * (2 * α))) *
            e (-(N : ℝ) * α)
        = ((phi_fn ((m : ℝ) / (M : ℝ)) : ℂ) * ((a n₁ : ℂ) * (a n₂ : ℂ))) *
            (e ((n₁ : ℝ) * α) * e ((n₂ : ℝ) * α) * e ((m : ℝ) ^ 2 * (2 * α)) *
              e (-(N : ℝ) * α)) := by ring
      _ = ((phi_fn ((m : ℝ) / (M : ℝ)) * (a n₁ * a n₂) : ℝ) : ℂ) *
            e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) : ℤ) : ℝ) * α) := by
          rw [heq]; push_cast; ring
  have hC :
      intervalIntegral (fun α : ℝ =>
        P_sum W_fn N α ^ 2 * S_phi_fn phi_fn M (2 * α) * e (-(N : ℝ) * α))
        0 1 MeasureTheory.volume =
      ((Finset.sum (Finset.Icc 1 M) (fun m =>
        phi_fn ((m : ℝ) / (M : ℝ)) * R_W_fn W_fn N (N - 2 * m ^ 2)) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_congr (fun α _ => hexpand' α)]
    rw [int_finset_sum]
    · rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [Finset.mem_Icc] at hm
      have h2m2 : 2 * m ^ 2 < N := by
        have hm2 : m ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hm.2 2
        omega
      set v : ℕ := N - 2 * m ^ 2
      have hv_le : v ≤ N := Nat.sub_le N (2 * m ^ 2)
      rw [int_finset_sum]
      · have hstep :
            Finset.sum (Finset.Icc 1 N) (fun n₁ =>
              intervalIntegral (fun α : ℝ =>
                Finset.sum (Finset.Icc 1 N) (fun n₂ =>
                  ((phi_fn ((m : ℝ) / (M : ℝ)) * (a n₁ * a n₂) : ℝ) : ℂ) *
                    e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) : ℤ) : ℝ) * α)))
                0 1 MeasureTheory.volume) =
            Finset.sum (Finset.Icc 1 N) (fun n₁ =>
              if n₁ < v then ((phi_fn ((m : ℝ) / (M : ℝ)) * (a n₁ * a (v - n₁)) : ℝ) : ℂ) else 0) := by
          refine Finset.sum_congr rfl (fun n₁ hn₁ => ?_)
          rw [Finset.mem_Icc] at hn₁
          rw [int_finset_sum]
          · have hinner : Finset.sum (Finset.Icc 1 N) (fun n₂ =>
                intervalIntegral (fun α : ℝ =>
                  ((phi_fn ((m : ℝ) / (M : ℝ)) * (a n₁ * a n₂) : ℝ) : ℂ) *
                    e ((((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) : ℤ) : ℝ) * α))
                  0 1 MeasureTheory.volume) =
                Finset.sum (Finset.Icc 1 N) (fun n₂ =>
                  if n₁ < v ∧ n₂ = v - n₁ then
                    ((phi_fn ((m : ℝ) / (M : ℝ)) * (a n₁ * a n₂) : ℝ) : ℂ)
                  else 0) := by
              refine Finset.sum_congr rfl (fun n₂ hn₂ => ?_)
              rw [Finset.mem_Icc] at hn₂
              rw [intervalIntegral.integral_const_mul]
              have hint := integral_e_int ((n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ))
              rw [hint]
              have hiff : (n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) = 0 ↔
                  (n₁ < v ∧ n₂ = v - n₁) := by
                have hm2z : ((2 * m ^ 2 : ℕ) : ℤ) = 2 * (m : ℤ) ^ 2 := by push_cast; rfl
                rw [← hm2z]
                dsimp only [v]
                omega
              by_cases hc : n₁ < v ∧ n₂ = v - n₁
              · have hc' : (n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) = 0 := hiff.mpr hc
                rw [if_pos hc', if_pos hc, mul_one]
              · have hc' : (n₁ : ℤ) + (n₂ : ℤ) + 2 * (m : ℤ) ^ 2 - (N : ℤ) ≠ 0 :=
                  fun h => hc (hiff.mp h)
                rw [if_neg hc', if_neg hc, mul_zero]
            rw [hinner]
            by_cases hlt : n₁ < v
            · simp only [hlt, true_and, ite_true]
              rw [Finset.sum_ite_eq' (Finset.Icc 1 N) (v - n₁)]
              have hmem : v - n₁ ∈ Finset.Icc 1 N := by
                rw [Finset.mem_Icc]; omega
              simp [hmem]
            · simp [hlt]
          · intro n₂ _
            exact (continuous_const.mul
              (e_continuous.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
        rw [hstep]
        have ha0 : a 0 = 0 := by
          dsimp only [a]
          simp [W_fn_zero]
        have hRW : R_W_fn W_fn N v =
            Finset.sum (Finset.Icc 1 N) (fun n₁ => if n₁ < v then a n₁ * a (v - n₁) else 0) := by
          unfold R_W_fn
          change Finset.sum (Finset.range (v + 1)) (fun p => a p * a (v - p)) =
            Finset.sum (Finset.Icc 1 N) (fun n₁ => if n₁ < v then a n₁ * a (v - n₁) else 0)
          rw [← Finset.sum_filter]
          have hfilt : (Finset.Icc 1 N).filter (fun n₁ => n₁ < v) = Finset.Ico 1 v := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
            omega
          rw [hfilt]
          have hsub : Finset.Ico 1 v ⊆ Finset.range (v + 1) := by
            intro x hx
            rw [Finset.mem_Ico] at hx
            rw [Finset.mem_range]
            omega
          symm
          refine Finset.sum_subset hsub (fun x hx hxnot => ?_)
          rw [Finset.mem_range] at hx
          rw [Finset.mem_Ico] at hxnot
          have hcases : x = 0 ∨ x = v := by omega
          rcases hcases with rfl | rfl
          · simp [ha0]
          · simp [ha0]
        rw [hRW, Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl (fun n₁ _ => ?_)
        split_ifs <;> simp
      · intro n₁ _
        refine (cont_finset_sum _ (fun n₂ _ => ?_)).intervalIntegrable 0 1
        exact continuous_const.mul (e_continuous.comp (continuous_const.mul continuous_id))
    · intro m _
      refine (cont_finset_sum _ (fun n₁ _ => ?_)).intervalIntegrable 0 1
      refine cont_finset_sum _ (fun n₂ _ => ?_)
      exact continuous_const.mul (e_continuous.comp (continuous_const.mul continuous_id))
  rw [hC, Complex.ofReal_re]

/-! ## Section 3: Elementary totient and power-sum bounds -/

lemma totient_sq_ge_half (q : ℕ) (hq : 1 ≤ q) :
    q ≤ 2 * (Nat.totient q) ^ 2 := by
  have hq0 : q ≠ 0 := by omega
  have hfac := Nat.prod_factorization_pow_eq_self hq0
  have htot := Nat.totient_eq_prod_factorization hq0
  have hprod :
      q.factorization.prod (fun p e => p ^ e) ≤
      2 * (q.factorization.prod (fun p e => p ^ (e - 1) * (p - 1))) ^ 2 := by
    rw [Finsupp.prod, Finsupp.prod, ← Finset.prod_pow]
    by_cases h2 : 2 ∈ q.factorization.support
    · rw [← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase _ _ h2]
      have he2 : 1 ≤ q.factorization 2 := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h2)
      have h2le : 2 ^ q.factorization 2 ≤ 2 * (2 ^ (q.factorization 2 - 1) * (2 - 1)) ^ 2 := by
        have hsplit : q.factorization 2 = (q.factorization 2 - 1) + 1 := by omega
        have h1 : 2 ^ q.factorization 2 = 2 * 2 ^ (q.factorization 2 - 1) := by
          conv_lhs => rw [hsplit, pow_succ, mul_comm]
        rw [h1]
        have hpos : 1 ≤ 2 ^ (q.factorization 2 - 1) := Nat.one_le_pow _ _ (by norm_num)
        nlinarith
      have hrest :
          ∏ p ∈ q.factorization.support.erase 2, p ^ q.factorization p ≤
          ∏ p ∈ q.factorization.support.erase 2, (p ^ (q.factorization p - 1) * (p - 1)) ^ 2 := by
        refine Finset.prod_le_prod' (fun p hp => ?_)
        have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
        have hp_supp : p ∈ q.factorization.support := (Finset.mem_erase.mp hp).2
        have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors (by simpa using hp_supp)
        have hp3 : 3 ≤ p := by
          have := hp_prime.two_le; omega
        have he : 1 ≤ q.factorization p := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp_supp)
        have hsplit : q.factorization p = (q.factorization p - 1) + 1 := by omega
        have hpe : p ^ q.factorization p = p ^ (q.factorization p - 1) * p := by
          conv_lhs => rw [hsplit, pow_succ]
        have hp_sq : p ≤ (p - 1) ^ 2 := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp3
          have : 3 + k - 1 = 2 + k := by omega
          rw [this]; nlinarith
        have hpow_le : p ^ (q.factorization p - 1) ≤ (p ^ (q.factorization p - 1)) ^ 2 := by
          have h1 : 1 ≤ p ^ (q.factorization p - 1) := Nat.one_le_pow _ _ hp_prime.pos
          nlinarith
        calc p ^ q.factorization p
            = p ^ (q.factorization p - 1) * p := hpe
          _ ≤ (p ^ (q.factorization p - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul hpow_le hp_sq
          _ = (p ^ (q.factorization p - 1) * (p - 1)) ^ 2 := by ring
      calc 2 ^ q.factorization 2 * ∏ p ∈ q.factorization.support.erase 2, p ^ q.factorization p
          ≤ (2 * (2 ^ (q.factorization 2 - 1) * (2 - 1)) ^ 2) *
              ∏ p ∈ q.factorization.support.erase 2, (p ^ (q.factorization p - 1) * (p - 1)) ^ 2 :=
            Nat.mul_le_mul h2le hrest
        _ = 2 * ((2 ^ (q.factorization 2 - 1) * (2 - 1)) ^ 2 *
              ∏ p ∈ q.factorization.support.erase 2, (p ^ (q.factorization p - 1) * (p - 1)) ^ 2) := by
            ring
    · have hall :
          ∏ p ∈ q.factorization.support, p ^ q.factorization p ≤
          ∏ p ∈ q.factorization.support, (p ^ (q.factorization p - 1) * (p - 1)) ^ 2 := by
        refine Finset.prod_le_prod' (fun p hp => ?_)
        have hp_ne2 : p ≠ 2 := fun h => h2 (h ▸ hp)
        have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors (by simpa using hp)
        have hp3 : 3 ≤ p := by
          have := hp_prime.two_le; omega
        have he : 1 ≤ q.factorization p := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
        have hsplit : q.factorization p = (q.factorization p - 1) + 1 := by omega
        have hpe : p ^ q.factorization p = p ^ (q.factorization p - 1) * p := by
          conv_lhs => rw [hsplit, pow_succ]
        have hp_sq : p ≤ (p - 1) ^ 2 := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp3
          have : 3 + k - 1 = 2 + k := by omega
          rw [this]; nlinarith
        have hpow_le : p ^ (q.factorization p - 1) ≤ (p ^ (q.factorization p - 1)) ^ 2 := by
          have h1 : 1 ≤ p ^ (q.factorization p - 1) := Nat.one_le_pow _ _ hp_prime.pos
          nlinarith
        calc p ^ q.factorization p
            = p ^ (q.factorization p - 1) * p := hpe
          _ ≤ (p ^ (q.factorization p - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul hpow_le hp_sq
          _ = (p ^ (q.factorization p - 1) * (p - 1)) ^ 2 := by ring
      omega
  rw [hfac, ← htot] at hprod
  exact hprod

lemma inv_sqrt_totient_le (q : ℕ) (hq : 1 ≤ q) :
    1 / Real.sqrt (Nat.totient q : ℝ) ≤ 2 * (q : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hphipos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hsq : (q : ℝ) ≤ 2 * (Nat.totient q : ℝ) ^ 2 := by
    exact_mod_cast totient_sq_ge_half q hq
  have h4 : (q : ℝ) ≤ (2 * Real.sqrt (Nat.totient q : ℝ)) ^ 4 := by
    have h1 : (Real.sqrt (Nat.totient q : ℝ)) ^ 2 = (Nat.totient q : ℝ) :=
      Real.sq_sqrt hphipos.le
    have h2 : (2 * Real.sqrt (Nat.totient q : ℝ)) ^ 4 = 16 * (Nat.totient q : ℝ) ^ 2 := by
      calc (2 * Real.sqrt (Nat.totient q : ℝ)) ^ 4
          = 16 * ((Real.sqrt (Nat.totient q : ℝ)) ^ 2) ^ 2 := by ring
        _ = 16 * (Nat.totient q : ℝ) ^ 2 := by rw [h1]
    rw [h2]
    nlinarith
  have hpow : (q : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * Real.sqrt (Nat.totient q : ℝ) := by
    have h1 := Real.rpow_le_rpow hqpos.le h4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : ((2 * Real.sqrt (Nat.totient q : ℝ)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) =
        2 * Real.sqrt (Nat.totient q : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [h2] at h1
  have hsqrtpos : 0 < Real.sqrt (Nat.totient q : ℝ) := Real.sqrt_pos.mpr hphipos
  have hq4pos : 0 < (q : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hqpos _
  rw [Real.rpow_neg hqpos.le, div_le_iff₀ hsqrtpos]
  calc (1 : ℝ) = (q : ℝ) ^ (1 / 4 : ℝ) * ((q : ℝ) ^ (1 / 4 : ℝ))⁻¹ := (mul_inv_cancel₀ hq4pos.ne').symm
    _ ≤ (2 * Real.sqrt (Nat.totient q : ℝ)) * ((q : ℝ) ^ (1 / 4 : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = 2 * ((q : ℝ) ^ (1 / 4 : ℝ))⁻¹ * Real.sqrt (Nat.totient q : ℝ) := by ring

lemma sum_rpow_neg_quarter_le (L : ℕ) :
    Finset.sum (Finset.Icc 1 L) (fun q => (q : ℝ) ^ (-(1 / 4 : ℝ))) ≤
      2 * (L : ℝ) ^ ((3 : ℝ) / 4) := by
  have hstep : ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        (4 / 3 : ℝ) * ((q : ℝ) ^ ((3 : ℝ) / 4) - ((q - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := by
    intro q hq
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    set a : ℝ := (q : ℝ) ^ (1 / 4 : ℝ)
    set b : ℝ := ((q - 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
    have ha : 0 < a := Real.rpow_pos_of_pos hqpos _
    have hb : 0 ≤ b := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have ha4 : a ^ 4 = (q : ℝ) := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
      norm_num
    have hb4 : b ^ 4 = ((q - 1 : ℕ) : ℝ) := by
      dsimp only [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have ha3 : a ^ 3 = (q : ℝ) ^ ((3 : ℝ) / 4) := by
      dsimp only [a]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
      norm_num
    have hb3 : b ^ 3 = ((q - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
      dsimp only [b]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num
    have hdiff : a ^ 4 - b ^ 4 = 1 := by
      rw [ha4, hb4]
      have : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub hq]; simp
      linarith
    have hpoly : 3 ≤ 4 * a * (a ^ 3 - b ^ 3) := by
      have hnonneg : 0 ≤ (a - b) ^ 2 * (a ^ 2 + 2 * a * b + 3 * b ^ 2) := by positivity
      nlinarith
    rw [Real.rpow_neg hqpos.le]
    change a⁻¹ ≤ (4 / 3 : ℝ) * ((q : ℝ) ^ ((3 : ℝ) / 4) - ((q - 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4))
    rw [← ha3, ← hb3]
    have hinv : a⁻¹ * (4 * a * (a ^ 3 - b ^ 3)) = 4 * (a ^ 3 - b ^ 3) := by
      field_simp [ha.ne']
    nlinarith [inv_pos.mpr ha]
  have hIcc : Finset.sum (Finset.Icc 1 L) (fun q => (q : ℝ) ^ (-(1 / 4 : ℝ))) ≤
      (4 / 3 : ℝ) * Finset.sum (Finset.range L)
        (fun i => (((i + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - (i : ℝ) ^ ((3 : ℝ) / 4))) := by
    rw [Finset.mul_sum]
    have hbij : Finset.sum (Finset.Icc 1 L) (fun q => (q : ℝ) ^ (-(1 / 4 : ℝ))) =
        Finset.sum (Finset.range L) (fun i => ((i + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
      refine Finset.sum_bij (fun q _ => q - 1) ?_ ?_ ?_ ?_
      · intro q hq; rw [Finset.mem_Icc] at hq; rw [Finset.mem_range]; omega
      · intro q₁ hq₁ q₂ hq₂ heq
        rw [Finset.mem_Icc] at hq₁ hq₂; omega
      · intro i hi
        rw [Finset.mem_range] at hi
        exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro q hq
        rw [Finset.mem_Icc] at hq
        have : q - 1 + 1 = q := by omega
        rw [this]
    rw [hbij]
    refine Finset.sum_le_sum (fun i _ => ?_)
    simpa using hstep (i + 1) (by omega)
  have htel : Finset.sum (Finset.range L)
      (fun i => (((i + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) - (i : ℝ) ^ ((3 : ℝ) / 4))) =
      (L : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Finset.sum_range_sub (fun i => (i : ℝ) ^ ((3 : ℝ) / 4)) L]
    have h0 : ((0 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) = 0 := by
      simp [Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0)]
    linarith
  rw [htel] at hIcc
  have hnn : 0 ≤ (L : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg L) _
  linarith

lemma sum_inv_sqrt_totient_le (L : ℕ) :
    Finset.sum (Finset.Icc 1 L) (fun q => 1 / Real.sqrt (Nat.totient q : ℝ)) ≤
      4 * (L : ℝ) ^ ((3 : ℝ) / 4) := by
  calc Finset.sum (Finset.Icc 1 L) (fun q => 1 / Real.sqrt (Nat.totient q : ℝ))
      ≤ Finset.sum (Finset.Icc 1 L) (fun q => 2 * (q : ℝ) ^ (-(1 / 4 : ℝ))) :=
        Finset.sum_le_sum (fun q hq => inv_sqrt_totient_le q (Finset.mem_Icc.mp hq).1)
    _ = 2 * Finset.sum (Finset.Icc 1 L) (fun q => (q : ℝ) ^ (-(1 / 4 : ℝ))) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (2 * (L : ℝ) ^ ((3 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left (sum_rpow_neg_quarter_le L) (by norm_num)
    _ = 4 * (L : ℝ) ^ ((3 : ℝ) / 4) := by ring

lemma sum_sqrt_le (L : ℕ) :
    Finset.sum (Finset.Icc 1 L) (fun q => Real.sqrt (q : ℝ)) ≤
      (L : ℝ) * Real.sqrt (L : ℝ) := by
  calc Finset.sum (Finset.Icc 1 L) (fun q => Real.sqrt (q : ℝ))
      ≤ Finset.sum (Finset.Icc 1 L) (fun _ => Real.sqrt (L : ℝ)) :=
        Finset.sum_le_sum (fun q hq => Real.sqrt_le_sqrt (by exact_mod_cast (Finset.mem_Icc.mp hq).2))
    _ = (L : ℝ) * Real.sqrt (L : ℝ) := by simp

/-! ## Section 4: Major-arc geometry, disjointness, and integral decomposition -/

noncomputable def arcRad (M R₀ r : ℕ) : ℝ :=
  (R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)

noncomputable def arcCenter (r c : ℕ) (j : Fin 2) : ℝ :=
  if j = 0 then (c : ℝ) / (2 * (r : ℝ)) else ((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ))

noncomputable def arcSet (M R₀ r c : ℕ) (j : Fin 2) : Set ℝ :=
  Set.Icc (arcCenter r c j - arcRad M R₀ r) (arcCenter r c j + arcRad M R₀ r)

def arcIndex (R₀ : ℕ) : Finset (ℕ × ℕ × Fin 2) :=
  (Finset.Icc 1 R₀).biUnion (fun r =>
    ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)).biUnion (fun c =>
      Finset.univ.image (fun j : Fin 2 => (r, c, j))))

lemma mem_arcIndex {R₀ : ℕ} {x : ℕ × ℕ × Fin 2} :
    x ∈ arcIndex R₀ ↔
      1 ≤ x.1 ∧ x.1 ≤ R₀ ∧ 1 ≤ x.2.1 ∧ x.2.1 ≤ x.1 ∧ Nat.Coprime x.2.1 x.1 := by
  rcases x with ⟨r, c, j⟩
  unfold arcIndex
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨r', hr', c', ⟨hc', hcop⟩, j', rfl, rfl, rfl⟩
    exact ⟨hr'.1, hr'.2, hc'.1, hc'.2, hcop⟩
  · rintro ⟨hr1, hr2, hc1, hc2, hcop⟩
    exact ⟨r, ⟨hr1, hr2⟩, c, ⟨⟨hc1, hc2⟩, hcop⟩, j, rfl, rfl, rfl⟩

lemma arcCenter_diff_ge {R₀ : ℕ} {x y : ℕ × ℕ × Fin 2}
    (hx : x ∈ arcIndex R₀) (hy : y ∈ arcIndex R₀) (hne : x ≠ y) :
    1 / (2 * (x.1 : ℝ) * (y.1 : ℝ)) ≤ |arcCenter x.1 x.2.1 x.2.2 - arcCenter y.1 y.2.1 y.2.2| := by
  rcases x with ⟨r₁, c₁, j₁⟩
  rcases y with ⟨r₂, c₂, j₂⟩
  rw [mem_arcIndex] at hx hy
  dsimp only at hx hy ⊢
  set num₁ : ℕ := if j₁ = 0 then c₁ else c₁ + r₁
  set num₂ : ℕ := if j₂ = 0 then c₂ else c₂ + r₂
  have hc₁ : arcCenter r₁ c₁ j₁ = (num₁ : ℝ) / (2 * (r₁ : ℝ)) := by
    unfold arcCenter; dsimp only [num₁]; split_ifs <;> push_cast <;> rfl
  have hc₂ : arcCenter r₂ c₂ j₂ = (num₂ : ℝ) / (2 * (r₂ : ℝ)) := by
    unfold arcCenter; dsimp only [num₂]; split_ifs <;> push_cast <;> rfl
  have hr₁pos : (0 : ℝ) < (r₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr₂pos : (0 : ℝ) < (r₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum_ne : (num₁ : ℤ) * (r₂ : ℤ) ≠ (num₂ : ℤ) * (r₁ : ℤ) := by
    intro heq
    have hnat : num₁ * r₂ = num₂ * r₁ := by exact_mod_cast heq
    have hcop₁ : Nat.Coprime num₁ r₁ := by
      dsimp only [num₁]
      split_ifs
      · exact hx.2.2.2.2
      · simpa [Nat.coprime_add_self_right] using hx.2.2.2.2
    have hcop₂ : Nat.Coprime num₂ r₂ := by
      dsimp only [num₂]
      split_ifs
      · exact hy.2.2.2.2
      · simpa [Nat.coprime_add_self_right] using hy.2.2.2.2
    have hd1 : r₁ ∣ r₂ := hcop₁.symm.dvd_of_dvd_mul_left ⟨num₂, by linarith⟩
    have hd2 : r₂ ∣ r₁ := hcop₂.symm.dvd_of_dvd_mul_left ⟨num₁, by linarith⟩
    have hr_eq : r₁ = r₂ := Nat.dvd_antisymm hd1 hd2
    subst hr_eq
    have hnum_eq : num₁ = num₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < r₁) hnat
    have hcj : c₁ = c₂ ∧ j₁ = j₂ := by
      dsimp only [num₁, num₂] at hnum_eq
      fin_cases j₁ <;> fin_cases j₂ <;> simp_all <;> omega
    exact hne (by simp [hcj.1, hcj.2])
  have h1 : (1 : ℝ) ≤ |(((num₁ : ℤ) * (r₂ : ℤ) - (num₂ : ℤ) * (r₁ : ℤ) : ℤ) : ℝ)| := by
    have hne0 : (num₁ : ℤ) * (r₂ : ℤ) - (num₂ : ℤ) * (r₁ : ℤ) ≠ 0 := sub_ne_zero.mpr hnum_ne
    have h1z : (1 : ℤ) ≤ |(num₁ : ℤ) * (r₂ : ℤ) - (num₂ : ℤ) * (r₁ : ℤ)| := Int.one_le_abs hne0
    have h1r : (1 : ℝ) ≤ ((|(num₁ : ℤ) * (r₂ : ℤ) - (num₂ : ℤ) * (r₁ : ℤ)| : ℤ) : ℝ) := by
      exact_mod_cast h1z
    simpa [Int.cast_abs] using h1r
  rw [hc₁, hc₂]
  have hsub : (num₁ : ℝ) / (2 * (r₁ : ℝ)) - (num₂ : ℝ) / (2 * (r₂ : ℝ)) =
      (((num₁ : ℤ) * (r₂ : ℤ) - (num₂ : ℤ) * (r₁ : ℤ) : ℤ) : ℝ) / (2 * (r₁ : ℝ) * (r₂ : ℝ)) := by
    push_cast
    field_simp [hr₁pos.ne', hr₂pos.ne']
  rw [hsub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (r₁ : ℝ) * (r₂ : ℝ))]
  exact div_le_div_of_nonneg_right h1 (by positivity)

lemma arcSet_disjoint {M R₀ : ℕ} (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M)
    {x y : ℕ × ℕ × Fin 2} (hx : x ∈ arcIndex R₀) (hy : y ∈ arcIndex R₀) (hne : x ≠ y) :
    Disjoint (arcSet M R₀ x.1 x.2.1 x.2.2) (arcSet M R₀ y.1 y.2.1 y.2.2) := by
  rw [Set.disjoint_left]
  intro α hαx hαy
  unfold arcSet at hαx hαy
  rw [Set.mem_Icc] at hαx hαy
  have hdiff := arcCenter_diff_ge hx hy hne
  have htri : |arcCenter x.1 x.2.1 x.2.2 - arcCenter y.1 y.2.1 y.2.2| ≤
      arcRad M R₀ x.1 + arcRad M R₀ y.1 := by
    rw [abs_le]
    constructor <;> linarith
  have hx' := mem_arcIndex.mp hx
  have hy' := mem_arcIndex.mp hy
  have hx1pos : (0 : ℝ) < (x.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy1pos : (0 : ℝ) < (y.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrad : arcRad M R₀ x.1 + arcRad M R₀ y.1 < 1 / (2 * (x.1 : ℝ) * (y.1 : ℝ)) := by
    unfold arcRad
    have hsum : (R₀ : ℝ) / (8 * (x.1 : ℝ) * (M : ℝ) ^ 2) + (R₀ : ℝ) / (8 * (y.1 : ℝ) * (M : ℝ) ^ 2) =
        ((R₀ : ℝ) * ((x.1 : ℝ) + (y.1 : ℝ))) / (8 * (x.1 : ℝ) * (y.1 : ℝ) * (M : ℝ) ^ 2) := by
      field_simp [hx1pos.ne', hy1pos.ne', hMpos.ne']
      ring
    rw [hsum]
    have hle1 : (x.1 : ℝ) + (y.1 : ℝ) ≤ 2 * (R₀ : ℝ) := by
      have : (x.1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hx'.2.1
      have : (y.1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hy'.2.1
      linarith
    have h10R : 10 * (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10
    have hnum : (R₀ : ℝ) * ((x.1 : ℝ) + (y.1 : ℝ)) < 4 * (M : ℝ) ^ 2 := by
      have hRpos : (0 : ℝ) < (R₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hx1pos hy1pos]
  linarith

lemma arcSet_subset_Icc {M R₀ : ℕ} (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M)
    {x : ℕ × ℕ × Fin 2} (hx : x ∈ arcIndex R₀) :
    arcSet M R₀ x.1 x.2.1 x.2.2 ⊆
      Set.Icc ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2)) ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + 1) := by
  intro α hα
  unfold arcSet at hα
  rw [Set.mem_Icc] at hα ⊢
  have hx' := mem_arcIndex.mp hx
  have hrpos : (0 : ℝ) < (x.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrle : (x.1 : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hx'.2.1
  have h10R : 10 * (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10
  have hRpos : (0 : ℝ) < (R₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hcenter_lo : 1 / (2 * (x.1 : ℝ)) ≤ arcCenter x.1 x.2.1 x.2.2 := by
    unfold arcCenter
    split_ifs
    · have : (1 : ℝ) ≤ (x.2.1 : ℝ) := by exact_mod_cast hx'.2.2.1
      exact div_le_div_of_nonneg_right this (by positivity)
    · have : (1 : ℝ) ≤ (x.2.1 : ℝ) + (x.1 : ℝ) := by
        have h1 : (1 : ℝ) ≤ (x.2.1 : ℝ) := by exact_mod_cast hx'.2.2.1
        linarith
      exact div_le_div_of_nonneg_right this (by positivity)
  have hcenter_hi : arcCenter x.1 x.2.1 x.2.2 ≤ 1 := by
    unfold arcCenter
    split_ifs
    · rw [div_le_one (by positivity)]
      have : (x.2.1 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hx'.2.2.2.1
      linarith
    · rw [div_le_one (by positivity)]
      have : (x.2.1 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hx'.2.2.2.1
      linarith
  have hrad_le : arcRad M R₀ x.1 ≤ (R₀ : ℝ) / (8 * (M : ℝ) ^ 2) := by
    unfold arcRad
    have : 8 * (1 : ℝ) * (M : ℝ) ^ 2 ≤ 8 * (x.1 : ℝ) * (M : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hx'.1
      nlinarith
    simpa using div_le_div_of_nonneg_left hRpos.le (by positivity) this
  have hleft : (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + arcRad M R₀ x.1 ≤ 1 / (2 * (x.1 : ℝ)) := by
    have h1 : (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + (R₀ : ℝ) / (8 * (M : ℝ) ^ 2) =
        3 * (R₀ : ℝ) / (8 * (M : ℝ) ^ 2) := by ring
    have h2 : 3 * (R₀ : ℝ) / (8 * (M : ℝ) ^ 2) ≤ 1 / (2 * (x.1 : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hrad_lt_delta : (R₀ : ℝ) / (8 * (M : ℝ) ^ 2) ≤ (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) := by
    have : 0 ≤ (R₀ : ℝ) / (8 * (M : ℝ) ^ 2) := by positivity
    have h2 : (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) = 2 * ((R₀ : ℝ) / (8 * (M : ℝ) ^ 2)) := by ring
    linarith
  constructor <;> linarith

lemma sum_arcIndex_nested {α : Type*} [AddCommMonoid α] (R₀ : ℕ) (f : ℕ × ℕ × Fin 2 → α) :
    Finset.sum (arcIndex R₀) f =
      Finset.sum (Finset.Icc 1 R₀) (fun r =>
        Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) (fun c =>
          f (r, c, 0) + f (r, c, 1))) := by
  unfold arcIndex
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Finset.sum_image]
      · rw [Fin.sum_univ_two]
      · intro j₁ _ j₂ _ h; injection h with _ h'; injection h'
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hz₁ hz₂
      rcases hz₁ with ⟨_, rfl⟩
      rcases hz₂ with ⟨_, h⟩
      injection h with _ h'
      injection h' with hc' _
      exact hne hc'.symm
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hz₁ hz₂
    rcases hz₁ with ⟨_, _, _, rfl⟩
    rcases hz₂ with ⟨_, _, _, h⟩
    injection h with hr' _
    exact hne hr'.symm

lemma major_minor_integral_split {M R₀ : ℕ} (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M)
    (F : ℝ → ℂ) (hFcont : Continuous F) (hFper : Function.Periodic F 1) :
    let δ₀ : ℝ := (R₀ : ℝ) / (4 * (M : ℝ) ^ 2)
    let majorSet : Set ℝ := ⋃ x ∈ arcIndex R₀, arcSet M R₀ x.1 x.2.1 x.2.2
    let minorSet : Set ℝ := Set.Icc δ₀ (δ₀ + 1) \ majorSet
    intervalIntegral F 0 1 MeasureTheory.volume =
      (Finset.sum (Finset.Icc 1 R₀) (fun r =>
        Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) (fun c =>
          intervalIntegral (fun β : ℝ =>
            F ((c : ℝ) / (2 * (r : ℝ)) + β) +
              F (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))
            (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume))) +
      ∫ α in minorSet, F α := by
  intro δ₀ majorSet minorSet
  have hper_eq : intervalIntegral F 0 1 MeasureTheory.volume =
      intervalIntegral F δ₀ (δ₀ + 1) MeasureTheory.volume := by
    simpa using (hFper.intervalIntegral_add_eq δ₀ 0).symm
  rw [hper_eq]
  have hIcc_eq : intervalIntegral F δ₀ (δ₀ + 1) MeasureTheory.volume =
      ∫ α in Set.Icc δ₀ (δ₀ + 1), F α := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (MeasureTheory.integral_Icc_eq_integral_Ioc).symm
  rw [hIcc_eq]
  have hmaj_sub : majorSet ⊆ Set.Icc δ₀ (δ₀ + 1) := by
    intro α hα
    rw [Set.mem_iUnion₂] at hα
    rcases hα with ⟨x, hx, hαx⟩
    exact arcSet_subset_Icc hR₀ h10 hx hαx
  have hmaj_meas : MeasurableSet majorSet :=
    Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Icc)
  have hmin_meas : MeasurableSet minorSet := measurableSet_Icc.diff hmaj_meas
  have hunion : majorSet ∪ minorSet = Set.Icc δ₀ (δ₀ + 1) := Set.union_sdiff_cancel hmaj_sub
  have hdisj_mm : Disjoint majorSet minorSet := disjoint_sdiff_self_right
  have hint_Icc : IntegrableOn F (Set.Icc δ₀ (δ₀ + 1)) MeasureTheory.volume :=
    hFcont.integrableOn_Icc
  have hint_maj : IntegrableOn F majorSet MeasureTheory.volume := hint_Icc.mono_set hmaj_sub
  have hint_min : IntegrableOn F minorSet MeasureTheory.volume := hint_Icc.mono_set Set.sdiff_subset
  rw [← hunion, MeasureTheory.setIntegral_union hdisj_mm hmin_meas hint_maj hint_min]
  congr 1
  have hbi : ∫ α in majorSet, F α =
      Finset.sum (arcIndex R₀) (fun x => ∫ α in arcSet M R₀ x.1 x.2.1 x.2.2, F α) := by
    refine MeasureTheory.integral_biUnion_finset (arcIndex R₀)
      (fun _ _ => measurableSet_Icc)
      (fun x hx y hy hne => arcSet_disjoint hR₀ h10 hx hy hne)
      (fun x hx => hint_Icc.mono_set (arcSet_subset_Icc hR₀ h10 hx))
  rw [hbi, sum_arcIndex_nested]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have harc_int : ∀ j : Fin 2,
      ∫ α in arcSet M R₀ r c j, F α =
      intervalIntegral (fun β : ℝ => F (arcCenter r c j + β))
        (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume := by
    intro j
    unfold arcSet
    have hrad0 : 0 ≤ arcRad M R₀ r := by unfold arcRad; positivity
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hcomp := intervalIntegral.integral_comp_add_left (f := F) (a := -arcRad M R₀ r)
      (b := arcRad M R₀ r) (d := arcCenter r c j)
    have ha : arcCenter r c j + -arcRad M R₀ r = arcCenter r c j - arcRad M R₀ r := by ring
    rw [ha] at hcomp
    exact hcomp.symm
  rw [harc_int 0, harc_int 1]
  have hc0 : arcCenter r c 0 = (c : ℝ) / (2 * (r : ℝ)) := by simp [arcCenter]
  have hc1 : arcCenter r c 1 = ((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) := by simp [arcCenter]
  rw [hc0, hc1, ← intervalIntegral.integral_add]
  · exact (hFcont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  · exact (hFcont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _

/-! ## Section 5: Minor-arc bound via Dirichlet + `SingleNSmoothQuadraticPoisson` -/

lemma minor_S_phi_bound {C_pois : ℝ} (hCpois : 0 < C_pois)
    (hPois : ∀ (M q : ℕ) (a : ℤ) (θ : ℝ), 2 ≤ M → 1 ≤ q → q ≤ M → Int.gcd a q = 1 →
      let β : ℝ := θ - (a : ℝ) / (q : ℝ)
      (|β| ≤ 1 / ((q : ℝ) * (M : ℝ)) →
        ‖S_phi_fn phi_fn M θ‖ ≤
          C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ))) ∧
      (10 * q ≤ M → |β| ≤ 1 / (8 * (q : ℝ) * (M : ℝ)) →
        ‖S_phi_fn phi_fn M θ‖ ≤
          C_pois * ((M : ℝ) / (Real.sqrt (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2))))
    {M R₀ : ℕ} (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M)
    {α : ℝ}
    (hα_Icc : α ∈ Set.Icc ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2)) ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + 1))
    (hα_not : α ∉ ⋃ x ∈ arcIndex R₀, arcSet M R₀ x.1 x.2.1 x.2.2) :
    ‖S_phi_fn phi_fn M (2 * α)‖ ≤
      C_pois * (2 * (M : ℝ) / Real.sqrt (R₀ : ℝ) + Real.sqrt (M : ℝ)) := by
  have hM2 : 2 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨q_rat, hq_approx, hq_den⟩ :=
    Real.exists_rat_abs_sub_le_and_den_le (2 * α) (n := M) (by omega)
  set q : ℕ := q_rat.den
  set a : ℤ := q_rat.num
  have hq1 : 1 ≤ q := q_rat.pos
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  have hcop : Int.gcd a q = 1 := q_rat.reduced
  have hqcast : (q_rat : ℝ) = (a : ℝ) / (q : ℝ) := Rat.cast_def q_rat
  set β : ℝ := 2 * α - (a : ℝ) / (q : ℝ)
  have hβ_le : |β| ≤ 1 / ((q : ℝ) * (M : ℝ)) := by
    have h1 : |β| ≤ 1 / (((M : ℝ) + 1) * (q : ℝ)) := by
      simpa [β, hqcast, q] using hq_approx
    have h2 : 1 / (((M : ℝ) + 1) * (q : ℝ)) ≤ 1 / ((q : ℝ) * (M : ℝ)) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      nlinarith
    exact h1.trans h2
  have hP1 := (hPois M q a (2 * α) hM2 hq1 hq_den hcop).1 hβ_le
  have hden_ge : (R₀ : ℝ) / 4 ≤ (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) := by
    by_cases hqR : R₀ < q
    · have hqR' : (R₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqR.le
      have h1 : (0 : ℝ) ≤ (M : ℝ) ^ 2 * |β| := by positivity
      nlinarith
    · push Not at hqR
      set t : ℤ := (a - 1) / (2 * (q : ℤ))
      set rem_z : ℤ := (a - 1) % (2 * (q : ℤ)) + 1
      have h2qpos : (0 : ℤ) < 2 * (q : ℤ) := by omega
      have hdiv_eq : 2 * (q : ℤ) * t + rem_z = a := by
        dsimp only [t, rem_z]
        have h := Int.mul_ediv_add_emod (a - 1) (2 * (q : ℤ))
        linarith
      have hrem_lo : 1 ≤ rem_z := by
        dsimp only [rem_z]
        have := Int.emod_nonneg (a - 1) h2qpos.ne'
        linarith
      have hrem_hi : rem_z ≤ 2 * (q : ℤ) := by
        dsimp only [rem_z]
        have := Int.emod_lt_of_pos (a - 1) h2qpos
        linarith
      set rem : ℕ := rem_z.toNat
      have hrem_eq : (rem : ℤ) = rem_z := Int.toNat_of_nonneg (by omega)
      have hrem1 : 1 ≤ rem := by omega
      have hrem2q : rem ≤ 2 * q := by omega
      have ha_int : a = 2 * (q : ℤ) * t + (rem : ℤ) := by linarith
      have ha_eq : (a : ℝ) / (2 * (q : ℝ)) = (t : ℝ) + (rem : ℝ) / (2 * (q : ℝ)) := by
        have h1 : (a : ℝ) = 2 * (q : ℝ) * (t : ℝ) + (rem : ℝ) := by exact_mod_cast ha_int
        rw [h1]
        field_simp [hqpos.ne']
      have hγ_le : |α - ((t : ℝ) + (rem : ℝ) / (2 * (q : ℝ)))| ≤ 1 / (2 * (q : ℝ) * (M : ℝ)) := by
        have heq : α - ((t : ℝ) + (rem : ℝ) / (2 * (q : ℝ))) = β / 2 := by
          rw [← ha_eq]; dsimp only [β]; ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have : |β| / 2 ≤ (1 / ((q : ℝ) * (M : ℝ))) / 2 := by linarith
        calc |β| / 2 ≤ (1 / ((q : ℝ) * (M : ℝ))) / 2 := this
          _ = 1 / (2 * (q : ℝ) * (M : ℝ)) := by ring
      rcases Set.mem_Icc.mp hα_Icc with ⟨hα_lo, hα_hi⟩
      have h10R : 10 * (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10
      have hqR_real : (q : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hqR
      have hβ_ge : (R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2) ≤ |β| := by
        by_cases ht0 : t = 0
        · have hc_exists : ∃ (c : ℕ) (j : Fin 2), (q, c, j) ∈ arcIndex R₀ ∧
              arcCenter q c j = (rem : ℝ) / (2 * (q : ℝ)) := by
            have hcop_rem : Nat.Coprime rem q := by
              have h1 : Int.gcd (rem : ℤ) q = 1 := by
                have h2 : a = (rem : ℤ) + (2 * t) * (q : ℤ) := by linarith
                rw [h2] at hcop
                simpa [Int.gcd_add_mul_left_right] using hcop
              simpa [Int.gcd] using h1
            by_cases hle : rem ≤ q
            · refine ⟨rem, 0, ?_, by simp [arcCenter]⟩
              rw [mem_arcIndex]; dsimp only
              exact ⟨hq1, hqR, hrem1, hle, hcop_rem⟩
            · have hsub1 : 1 ≤ rem - q := by omega
              have hsub2 : rem - q ≤ q := by omega
              refine ⟨rem - q, 1, ?_, ?_⟩
              · rw [mem_arcIndex]; dsimp only
                refine ⟨hq1, hqR, hsub1, hsub2, ?_⟩
                have hsum : (rem - q) + q = rem := by omega
                rw [← hsum] at hcop_rem
                simpa [Nat.coprime_add_self_right] using hcop_rem
              · have h10f : (1 : Fin 2) ≠ 0 := by decide
                simp only [arcCenter, h10f, ite_false]
                have : ((rem - q : ℕ) : ℝ) + (q : ℝ) = (rem : ℝ) := by
                  rw [Nat.cast_sub (by omega)]; ring
                rw [this]
          obtain ⟨c, j, hmem, hcent⟩ := hc_exists
          have hnot_arc : α ∉ arcSet M R₀ q c j := fun h =>
            hα_not (Set.mem_iUnion₂.mpr ⟨(q, c, j), hmem, h⟩)
          unfold arcSet at hnot_arc
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot_arc
          have hradpos : 0 < arcRad M R₀ q := by unfold arcRad; positivity
          have hgt : arcRad M R₀ q < |α - arcCenter q c j| := by
            rcases hnot_arc with h1 | h2
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          have heq : |β| = 2 * |α - arcCenter q c j| := by
            have h1 : β = 2 * (α - arcCenter q c j) := by
              rw [show (t : ℝ) = 0 from by exact_mod_cast ht0, zero_add, ← hcent] at ha_eq
              dsimp only [β]
              rw [show (a : ℝ) / (q : ℝ) = 2 * ((a : ℝ) / (2 * (q : ℝ))) by ring, ha_eq]
              ring
            rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [heq]
          have h2rad : (R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2) = 2 * arcRad M R₀ q := by
            unfold arcRad; ring
          linarith
        · by_cases htpos : 1 ≤ t
          · exfalso
            have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast htpos
            have hremR : (1 : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hrem1
            have hlo : (1 : ℝ) + 1 / (2 * (q : ℝ)) ≤ (t : ℝ) + (rem : ℝ) / (2 * (q : ℝ)) := by
              have : 1 / (2 * (q : ℝ)) ≤ (rem : ℝ) / (2 * (q : ℝ)) :=
                div_le_div_of_nonneg_right hremR (by positivity)
              linarith
            have habs := (abs_le.mp hγ_le).1
            have hgap : (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + 1 / (2 * (q : ℝ) * (M : ℝ)) < 1 / (2 * (q : ℝ)) := by
              have h1 : 1 / (2 * (q : ℝ) * (M : ℝ)) ≤ 1 / (4 * (q : ℝ)) := by
                refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
                have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
                nlinarith
              have h2 : (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) < 1 / (4 * (q : ℝ)) := by
                rw [div_lt_div_iff₀ (by positivity) (by positivity)]
                nlinarith
              have hhalf : 1 / (4 * (q : ℝ)) + 1 / (4 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by ring
              linarith
            linarith
          · have htneg : t ≤ -1 := by omega
            by_cases hzero : t = -1 ∧ rem = 2 * q
            · have ha0 : a = 0 := by
                rcases hzero with ⟨ht1, hrem2⟩
                rw [ht1, hrem2] at ha_int
                push_cast at ha_int
                linarith
              have hβeq : β = 2 * α := by dsimp only [β]; rw [ha0]; simp
              have hδnn : (0 : ℝ) ≤ (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) := by positivity
              rw [hβeq, abs_of_nonneg (by linarith)]
              have h1 : (R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2) ≤ (R₀ : ℝ) / (2 * (M : ℝ) ^ 2) := by
                refine div_le_div_of_nonneg_left hR₀pos.le (by positivity) ?_
                have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
                nlinarith
              have h2 : (R₀ : ℝ) / (2 * (M : ℝ) ^ 2) = 2 * ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2)) := by ring
              linarith
            · exfalso
              have hiz : 2 * (q : ℤ) * t + (rem : ℤ) ≤ -1 := by
                by_cases ht1 : t = -1
                · have hne : rem ≠ 2 * q := fun h => hzero ⟨ht1, h⟩
                  have hlt : (rem : ℤ) < 2 * (q : ℤ) := by omega
                  rw [ht1]; linarith
                · have ht2 : t ≤ -2 := by omega
                  have hq0z : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq1
                  have hremz : (rem : ℤ) ≤ 2 * (q : ℤ) := by exact_mod_cast hrem2q
                  nlinarith
              have hir : 2 * (q : ℝ) * (t : ℝ) + (rem : ℝ) ≤ -1 := by exact_mod_cast hiz
              have hnum_le : (t : ℝ) + (rem : ℝ) / (2 * (q : ℝ)) ≤ -(1 / (2 * (q : ℝ))) := by
                have h1 : (t : ℝ) + (rem : ℝ) / (2 * (q : ℝ)) =
                    (2 * (q : ℝ) * (t : ℝ) + (rem : ℝ)) / (2 * (q : ℝ)) := by
                  field_simp [hqpos.ne']
                rw [h1]
                calc (2 * (q : ℝ) * (t : ℝ) + (rem : ℝ)) / (2 * (q : ℝ))
                    ≤ (-1 : ℝ) / (2 * (q : ℝ)) := div_le_div_of_nonneg_right hir (by positivity)
                  _ = -(1 / (2 * (q : ℝ))) := by ring
              have habs := (abs_le.mp hγ_le).2
              have hgap : 1 / (2 * (q : ℝ) * (M : ℝ)) < 1 / (2 * (q : ℝ)) := by
                refine div_lt_div_of_pos_left (by norm_num) (by positivity) ?_
                have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
                nlinarith
              have hδ0 : (0 : ℝ) < (R₀ : ℝ) / (4 * (M : ℝ) ^ 2) := by positivity
              linarith
      calc (R₀ : ℝ) / 4
          = (q : ℝ) * ((M : ℝ) ^ 2 * ((R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2))) := by
            field_simp [hqpos.ne', hMpos.ne']
        _ ≤ (q : ℝ) * ((M : ℝ) ^ 2 * |β|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hβ_ge (sq_nonneg _)) hqpos.le
        _ ≤ (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) := by nlinarith
  have hsqrt_ge : Real.sqrt (R₀ : ℝ) / 2 ≤ Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) := by
    have h1 : Real.sqrt ((R₀ : ℝ) / 4) = Real.sqrt (R₀ : ℝ) / 2 := by
      rw [Real.sqrt_div hR₀pos.le]
      norm_num
    rw [← h1]
    exact Real.sqrt_le_sqrt hden_ge
  have hdiv_le : (M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) ≤
      2 * (M : ℝ) / Real.sqrt (R₀ : ℝ) := by
    have h1 := div_le_div_of_nonneg_left hMpos.le (by positivity : (0 : ℝ) < Real.sqrt (R₀ : ℝ) / 2) hsqrt_ge
    calc (M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|))
        ≤ (M : ℝ) / (Real.sqrt (R₀ : ℝ) / 2) := h1
      _ = 2 * (M : ℝ) / Real.sqrt (R₀ : ℝ) := by ring
  calc ‖S_phi_fn phi_fn M (2 * α)‖
      ≤ C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ)) := hP1
    _ ≤ C_pois * (2 * (M : ℝ) / Real.sqrt (R₀ : ℝ) + Real.sqrt (M : ℝ)) := by nlinarith

lemma minor_integral_bound {C_pois : ℝ} (hCpois : 0 < C_pois)
    (hPois : ∀ (M q : ℕ) (a : ℤ) (θ : ℝ), 2 ≤ M → 1 ≤ q → q ≤ M → Int.gcd a q = 1 →
      let β : ℝ := θ - (a : ℝ) / (q : ℝ)
      (|β| ≤ 1 / ((q : ℝ) * (M : ℝ)) →
        ‖S_phi_fn phi_fn M θ‖ ≤
          C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ))) ∧
      (10 * q ≤ M → |β| ≤ 1 / (8 * (q : ℝ) * (M : ℝ)) →
        ‖S_phi_fn phi_fn M θ‖ ≤
          C_pois * ((M : ℝ) / (Real.sqrt (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2))))
    {N M R₀ : ℕ} (hN : 2 ≤ N) (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M) :
    let δ₀ : ℝ := (R₀ : ℝ) / (4 * (M : ℝ) ^ 2)
    let majorSet : Set ℝ := ⋃ x ∈ arcIndex R₀, arcSet M R₀ x.1 x.2.1 x.2.2
    let minorSet : Set ℝ := Set.Icc δ₀ (δ₀ + 1) \ majorSet
    ‖∫ α in minorSet, P_sum W_fn N α ^ 2 * S_phi_fn phi_fn M (2 * α) * e (-(N : ℝ) * α)‖ ≤
      C_pois * (2 * (M : ℝ) / Real.sqrt (R₀ : ℝ) + Real.sqrt (M : ℝ)) *
        (2 * (N : ℝ) * Real.log (N : ℝ)) := by
  intro δ₀ majorSet minorSet
  set B : ℝ := C_pois * (2 * (M : ℝ) / Real.sqrt (R₀ : ℝ) + Real.sqrt (M : ℝ))
  have hBnn : 0 ≤ B := by dsimp only [B]; positivity
  have hPcont : Continuous (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) :=
    (continuous_norm.comp (P_sum_continuous W_fn N)).pow 2
  have hFcont : Continuous (fun α : ℝ =>
      P_sum W_fn N α ^ 2 * S_phi_fn phi_fn M (2 * α) * e (-(N : ℝ) * α)) :=
    (((P_sum_continuous W_fn N).pow 2).mul
      ((S_phi_continuous phi_fn M).comp (continuous_const.mul continuous_id))).mul
      (e_continuous.comp (continuous_const.mul continuous_id))
  have hmin_sub : minorSet ⊆ Set.Icc δ₀ (δ₀ + 1) := Set.diff_subset
  have hmin_meas : MeasurableSet minorSet :=
    measurableSet_Icc.diff (Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Icc))
  have hint_P_Icc : IntegrableOn (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) (Set.Icc δ₀ (δ₀ + 1)) MeasureTheory.volume :=
    hPcont.integrableOn_Icc
  have hint_P_min : IntegrableOn (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) minorSet MeasureTheory.volume :=
    hint_P_Icc.mono_set hmin_sub
  have hint_F_min : IntegrableOn (fun α : ℝ =>
      ‖P_sum W_fn N α ^ 2 * S_phi_fn phi_fn M (2 * α) * e (-(N : ℝ) * α)‖)
      minorSet MeasureTheory.volume :=
    ((continuous_norm.comp hFcont).integrableOn_Icc).mono_set hmin_sub
  have h1 : ‖∫ α in minorSet, P_sum W_fn N α ^ 2 * S_phi_fn phi_fn M (2 * α) * e (-(N : ℝ) * α)‖ ≤
      ∫ α in minorSet, ‖P_sum W_fn N α ^ 2 * S_phi_fn phi_fn M (2 * α) * e (-(N : ℝ) * α)‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have h2 : ∫ α in minorSet, ‖P_sum W_fn N α ^ 2 * S_phi_fn phi_fn M (2 * α) * e (-(N : ℝ) * α)‖ ≤
      ∫ α in minorSet, B * ‖P_sum W_fn N α‖ ^ 2 := by
    refine MeasureTheory.setIntegral_mono_on hint_F_min (hint_P_min.const_mul B) hmin_meas ?_
    intro α hα
    rw [norm_mul, norm_mul, norm_pow, norm_e, mul_one]
    have hS := minor_S_phi_bound hCpois hPois hR₀ h10 hα.1 hα.2
    calc ‖P_sum W_fn N α‖ ^ 2 * ‖S_phi_fn phi_fn M (2 * α)‖
        ≤ ‖P_sum W_fn N α‖ ^ 2 * B := mul_le_mul_of_nonneg_left hS (sq_nonneg _)
      _ = B * ‖P_sum W_fn N α‖ ^ 2 := mul_comm _ _
  have h3 : ∫ α in minorSet, B * ‖P_sum W_fn N α‖ ^ 2 ≤
      B * ∫ α in Set.Icc δ₀ (δ₀ + 1), ‖P_sum W_fn N α‖ ^ 2 := by
    rw [MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hBnn
    exact MeasureTheory.setIntegral_mono_set hint_P_Icc
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      (Filter.Eventually.of_forall hmin_sub)
  have h4 : ∫ α in Set.Icc δ₀ (δ₀ + 1), ‖P_sum W_fn N α‖ ^ 2 =
      intervalIntegral (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) 0 1 MeasureTheory.volume := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hper : Function.Periodic (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) 1 := by
      intro α; dsimp only; rw [P_sum_periodic W_fn N α]
    simpa using hper.intervalIntegral_add_eq δ₀ 0
  calc ‖∫ α in minorSet, P_sum W_fn N α ^ 2 * S_phi_fn phi_fn M (2 * α) * e (-(N : ℝ) * α)‖
      ≤ B * ∫ α in Set.Icc δ₀ (δ₀ + 1), ‖P_sum W_fn N α‖ ^ 2 := (h1.trans h2).trans h3
    _ = B * intervalIntegral (fun α : ℝ => ‖P_sum W_fn N α‖ ^ 2) 0 1 MeasureTheory.volume := by
        rw [h4]
    _ ≤ B * (2 * (N : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (parseval_P_le N hN) hBnn

/-! ## Section 6: Dyadic decay bound and major-arc replacement error -/

lemma dyadic_decay_integral_le {M : ℕ} (hM : 1 ≤ M) {R : ℝ} (hR0 : 0 ≤ R)
    {K : ℕ} (hRK : R ≤ (2 : ℝ) ^ K / (M : ℝ) ^ 2)
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_nn : ∀ β, 0 ≤ g β) :
    intervalIntegral (fun β : ℝ => g β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) (-R) R MeasureTheory.volume ≤
      intervalIntegral g (-(1 / (M : ℝ) ^ 2)) (1 / (M : ℝ) ^ 2) MeasureTheory.volume +
      Finset.sum (Finset.range K) (fun k =>
        (4 / (4 : ℝ) ^ (k + 1)) *
          intervalIntegral g (-((2 : ℝ) ^ (k + 1) / (M : ℝ) ^ 2))
            ((2 : ℝ) ^ (k + 1) / (M : ℝ) ^ 2) MeasureTheory.volume) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hcont_w : Continuous (fun β : ℝ => g β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) := by
    refine hg_cont.div ((continuous_const.add (continuous_const.mul continuous_abs)).pow 2) (fun β => ?_)
    have : (0 : ℝ) < 1 + (M : ℝ) ^ 2 * |β| := by positivity
    exact pow_ne_zero 2 this.ne'
  have hstep0 :
      intervalIntegral (fun β : ℝ => g β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) (-R) R MeasureTheory.volume ≤
      intervalIntegral (fun β : ℝ => g β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2)
        (-((2 : ℝ) ^ K / (M : ℝ) ^ 2)) ((2 : ℝ) ^ K / (M : ℝ) ^ 2) MeasureTheory.volume := by
    refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) ?_
      (hcont_w.intervalIntegrable _ _)
    exact Filter.Eventually.of_forall (fun β => div_nonneg (hg_nn β) (sq_nonneg _))
  suffices hK : ∀ n : ℕ,
      intervalIntegral (fun β : ℝ => g β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2)
        (-((2 : ℝ) ^ n / (M : ℝ) ^ 2)) ((2 : ℝ) ^ n / (M : ℝ) ^ 2) MeasureTheory.volume ≤
      intervalIntegral g (-(1 / (M : ℝ) ^ 2)) (1 / (M : ℝ) ^ 2) MeasureTheory.volume +
      Finset.sum (Finset.range n) (fun k =>
        (4 / (4 : ℝ) ^ (k + 1)) *
          intervalIntegral g (-((2 : ℝ) ^ (k + 1) / (M : ℝ) ^ 2))
            ((2 : ℝ) ^ (k + 1) / (M : ℝ) ^ 2) MeasureTheory.volume) from
    hstep0.trans (hK K)
  intro n
  induction n with
  | zero =>
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, add_zero]
    refine intervalIntegral.integral_mono_on (by
      have : (0 : ℝ) ≤ 1 / (M : ℝ) ^ 2 := by positivity
      linarith)
      (hcont_w.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _) (fun β _ => ?_)
    have h1 : (1 : ℝ) ≤ (1 + (M : ℝ) ^ 2 * |β|) ^ 2 := by
      have : (0 : ℝ) ≤ (M : ℝ) ^ 2 * |β| := by positivity
      nlinarith
    exact div_le_self (hg_nn β) h1
  | succ m ih =>
    set A : ℝ := (2 : ℝ) ^ m / (M : ℝ) ^ 2
    set B : ℝ := (2 : ℝ) ^ (m + 1) / (M : ℝ) ^ 2
    have hApos : 0 < A := by dsimp only [A]; positivity
    have hAB : A ≤ B := by
      dsimp only [A, B]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
    have hsplit1 :
        intervalIntegral (fun β : ℝ => g β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) (-B) B MeasureTheory.volume =
        intervalIntegral (fun β : ℝ => g β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) (-B) (-A) MeasureTheory.volume +
        intervalIntegral (fun β : ℝ => g β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) (-A) A MeasureTheory.volume +
        intervalIntegral (fun β : ℝ => g β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) A B MeasureTheory.volume := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_w.intervalIntegrable (μ := MeasureTheory.volume) (-B) (-A))
        (hcont_w.intervalIntegrable (μ := MeasureTheory.volume) (-A) A)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_w.intervalIntegrable (μ := MeasureTheory.volume) (-B) A)
        (hcont_w.intervalIntegrable (μ := MeasureTheory.volume) A B)
      rw [← h2, ← h1]
    have hwt : ∀ β : ℝ, A ≤ |β| →
        g β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2 ≤ (4 / (4 : ℝ) ^ (m + 1)) * g β := by
      intro β hβ
      have h1 : (2 : ℝ) ^ m ≤ 1 + (M : ℝ) ^ 2 * |β| := by
        have h2 : (M : ℝ) ^ 2 * A ≤ (M : ℝ) ^ 2 * |β| :=
          mul_le_mul_of_nonneg_left hβ (sq_nonneg _)
        have h3 : (M : ℝ) ^ 2 * A = (2 : ℝ) ^ m := by
          dsimp only [A]; field_simp [hMpos.ne']
        linarith
      have hsq : (4 : ℝ) ^ m ≤ (1 + (M : ℝ) ^ 2 * |β|) ^ 2 := by
        have h2 : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [← h2]
        exact pow_le_pow_left₀ (by positivity) h1 2
      have hinv : 1 / (1 + (M : ℝ) ^ 2 * |β|) ^ 2 ≤ 4 / (4 : ℝ) ^ (m + 1) := by
        have h4 : 4 / (4 : ℝ) ^ (m + 1) = 1 / (4 : ℝ) ^ m := by
          rw [pow_succ]; field_simp
        rw [h4]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
      calc g β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2
          = (1 / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) * g β := by ring
        _ ≤ (4 / (4 : ℝ) ^ (m + 1)) * g β := mul_le_mul_of_nonneg_right hinv (hg_nn β)
    have hL :
        intervalIntegral (fun β : ℝ => g β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) (-B) (-A) MeasureTheory.volume ≤
        (4 / (4 : ℝ) ^ (m + 1)) * intervalIntegral g (-B) (-A) MeasureTheory.volume := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) (hcont_w.intervalIntegrable _ _)
        ((continuous_const.mul hg_cont).intervalIntegrable _ _) (fun β hβ => hwt β ?_)
      rw [Set.mem_Icc] at hβ
      rw [abs_of_neg (by linarith)]
      linarith
    have hR :
        intervalIntegral (fun β : ℝ => g β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) A B MeasureTheory.volume ≤
        (4 / (4 : ℝ) ^ (m + 1)) * intervalIntegral g A B MeasureTheory.volume := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) (hcont_w.intervalIntegrable _ _)
        ((continuous_const.mul hg_cont).intervalIntegrable _ _) (fun β hβ => hwt β ?_)
      rw [Set.mem_Icc] at hβ
      rw [abs_of_nonneg (by linarith)]
      exact hβ.1
    have hLR : intervalIntegral g (-B) (-A) MeasureTheory.volume +
          intervalIntegral g A B MeasureTheory.volume ≤
        intervalIntegral g (-B) B MeasureTheory.volume := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-B) (-A))
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-A) A)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) (-B) A)
        (hg_cont.intervalIntegrable (μ := MeasureTheory.volume) A B)
      have hmid : 0 ≤ intervalIntegral g (-A) A MeasureTheory.volume :=
        intervalIntegral.integral_nonneg (by linarith) (fun β _ => hg_nn β)
      linarith
    rw [hsplit1, Finset.sum_range_succ]
    have hc_nn : (0 : ℝ) ≤ 4 / (4 : ℝ) ^ (m + 1) := by positivity
    have houter : (4 / (4 : ℝ) ^ (m + 1)) * intervalIntegral g (-B) (-A) MeasureTheory.volume +
          (4 / (4 : ℝ) ^ (m + 1)) * intervalIntegral g A B MeasureTheory.volume ≤
        (4 / (4 : ℝ) ^ (m + 1)) * intervalIntegral g (-B) B MeasureTheory.volume := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hLR hc_nn
    linarith

lemma sum_geom_half_le (K : ℕ) :
    Finset.sum (Finset.range K) (fun k => (4 / (4 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ (k + 1)) ≤ 4 := by
  have h1 : ∀ k : ℕ, (4 / (4 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ (k + 1) = 4 * (1 / 2 : ℝ) ^ (k + 1) := by
    intro k
    have h4 : (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) := by
      rw [← mul_pow]; norm_num
    rw [h4]
    have h2ne : ((2 : ℝ) ^ (k + 1)) ≠ 0 := by positivity
    rw [one_div, inv_pow]
    field_simp [h2ne]
  have h2 : Finset.sum (Finset.range K) (fun k => (4 / (4 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ (k + 1)) =
      2 * Finset.sum (Finset.range K) (fun k => (1 / 2 : ℝ) ^ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [h1 k, pow_succ]
    ring
  rw [h2, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
  have heq : 2 * (((1 / 2 : ℝ) ^ K - 1) / (1 / 2 - 1)) = 4 - 4 * (1 / 2 : ℝ) ^ K := by ring
  linarith

lemma sum_geom_sqrt_le (K : ℕ) :
    Finset.sum (Finset.range K) (fun k => (4 / (4 : ℝ) ^ (k + 1)) * Real.sqrt ((2 : ℝ) ^ (k + 1))) ≤ 4 := by
  calc Finset.sum (Finset.range K) (fun k => (4 / (4 : ℝ) ^ (k + 1)) * Real.sqrt ((2 : ℝ) ^ (k + 1)))
      ≤ Finset.sum (Finset.range K) (fun k => (4 / (4 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ (k + 1)) := by
        refine Finset.sum_le_sum (fun k _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
        exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    _ ≤ 4 := sum_geom_half_le K

lemma dyadic_linear_bound {M : ℕ} (hM : 1 ≤ M) {R B : ℝ} (hR0 : 0 ≤ R) (hB0 : 0 ≤ B)
    {K : ℕ} (hRK : R ≤ (2 : ℝ) ^ K / (M : ℝ) ^ 2)
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_nn : ∀ β, 0 ≤ g β)
    (hg_int : ∀ k ≤ K, intervalIntegral g (-((2 : ℝ) ^ k / (M : ℝ) ^ 2))
      ((2 : ℝ) ^ k / (M : ℝ) ^ 2) MeasureTheory.volume ≤ B * ((2 : ℝ) ^ k / (M : ℝ) ^ 2)) :
    intervalIntegral (fun β : ℝ => g β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) (-R) R MeasureTheory.volume ≤
      5 * B / (M : ℝ) ^ 2 := by
  have h1 := dyadic_decay_integral_le hM hR0 hRK g hg_cont hg_nn
  have h0 := hg_int 0 (Nat.zero_le K)
  simp only [pow_zero] at h0
  have hsum :
      Finset.sum (Finset.range K) (fun k =>
        (4 / (4 : ℝ) ^ (k + 1)) *
          intervalIntegral g (-((2 : ℝ) ^ (k + 1) / (M : ℝ) ^ 2))
            ((2 : ℝ) ^ (k + 1) / (M : ℝ) ^ 2) MeasureTheory.volume) ≤
      (B / (M : ℝ) ^ 2) *
        Finset.sum (Finset.range K) (fun k => (4 / (4 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ (k + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hkK : k + 1 ≤ K := Finset.mem_range.mp hk
    have hgk := hg_int (k + 1) hkK
    calc (4 / (4 : ℝ) ^ (k + 1)) *
            intervalIntegral g (-((2 : ℝ) ^ (k + 1) / (M : ℝ) ^ 2))
              ((2 : ℝ) ^ (k + 1) / (M : ℝ) ^ 2) MeasureTheory.volume
        ≤ (4 / (4 : ℝ) ^ (k + 1)) * (B * ((2 : ℝ) ^ (k + 1) / (M : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hgk (by positivity)
      _ = (B / (M : ℝ) ^ 2) * ((4 / (4 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ (k + 1)) := by ring
  have hgeom := sum_geom_half_le K
  have hBM : 0 ≤ B / (M : ℝ) ^ 2 := by positivity
  calc intervalIntegral (fun β : ℝ => g β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) (-R) R MeasureTheory.volume
      ≤ B * (1 / (M : ℝ) ^ 2) + (B / (M : ℝ) ^ 2) * 4 := by nlinarith
    _ = 5 * B / (M : ℝ) ^ 2 := by ring

lemma dyadic_sqrt_bound {M : ℕ} (hM : 1 ≤ M) {R B : ℝ} (hR0 : 0 ≤ R) (hB0 : 0 ≤ B)
    {K : ℕ} (hRK : R ≤ (2 : ℝ) ^ K / (M : ℝ) ^ 2)
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_nn : ∀ β, 0 ≤ g β)
    (hg_int : ∀ k ≤ K, intervalIntegral g (-((2 : ℝ) ^ k / (M : ℝ) ^ 2))
      ((2 : ℝ) ^ k / (M : ℝ) ^ 2) MeasureTheory.volume ≤
        B * Real.sqrt ((2 : ℝ) ^ k / (M : ℝ) ^ 2)) :
    intervalIntegral (fun β : ℝ => g β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) (-R) R MeasureTheory.volume ≤
      5 * B / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1 := dyadic_decay_integral_le hM hR0 hRK g hg_cont hg_nn
  have hsqrt_div : ∀ k : ℕ, Real.sqrt ((2 : ℝ) ^ k / (M : ℝ) ^ 2) =
      Real.sqrt ((2 : ℝ) ^ k) / (M : ℝ) := by
    intro k
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hMpos.le]
  have h0 : intervalIntegral g (-(1 / (M : ℝ) ^ 2)) (1 / (M : ℝ) ^ 2) MeasureTheory.volume ≤
      B / (M : ℝ) := by
    have h0' := hg_int 0 (Nat.zero_le K)
    rw [hsqrt_div 0] at h0'
    simpa [pow_zero, div_eq_mul_inv] using h0'
  have hsum :
      Finset.sum (Finset.range K) (fun k =>
        (4 / (4 : ℝ) ^ (k + 1)) *
          intervalIntegral g (-((2 : ℝ) ^ (k + 1) / (M : ℝ) ^ 2))
            ((2 : ℝ) ^ (k + 1) / (M : ℝ) ^ 2) MeasureTheory.volume) ≤
      (B / (M : ℝ)) *
        Finset.sum (Finset.range K) (fun k =>
          (4 / (4 : ℝ) ^ (k + 1)) * Real.sqrt ((2 : ℝ) ^ (k + 1))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hkK : k + 1 ≤ K := Finset.mem_range.mp hk
    have hgk := hg_int (k + 1) hkK
    rw [hsqrt_div (k + 1)] at hgk
    calc (4 / (4 : ℝ) ^ (k + 1)) *
            intervalIntegral g (-((2 : ℝ) ^ (k + 1) / (M : ℝ) ^ 2))
              ((2 : ℝ) ^ (k + 1) / (M : ℝ) ^ 2) MeasureTheory.volume
        ≤ (4 / (4 : ℝ) ^ (k + 1)) * (B * (Real.sqrt ((2 : ℝ) ^ (k + 1)) / (M : ℝ))) :=
          mul_le_mul_of_nonneg_left hgk (by positivity)
      _ = (B / (M : ℝ)) * ((4 / (4 : ℝ) ^ (k + 1)) * Real.sqrt ((2 : ℝ) ^ (k + 1))) := by ring
  have hgeom := sum_geom_sqrt_le K
  have hBM : 0 ≤ B / (M : ℝ) := by positivity
  calc intervalIntegral (fun β : ℝ => g β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) (-R) R MeasureTheory.volume
      ≤ B / (M : ℝ) + (B / (M : ℝ)) * 4 := by nlinarith
    _ = 5 * B / (M : ℝ) := by ring

/-- Reduced fraction `(q, a)` associated with `(r, c, j)`. -/
def arcRed (x : ℕ × ℕ × Fin 2) : ℕ × ℕ :=
  let r := x.1
  let c := x.2.1
  let num := if x.2.2 = 0 then c else c + r
  let g := Nat.gcd num (2 * r)
  ((2 * r) / g, num / g)

lemma arcRed_props {R₀ : ℕ} {x : ℕ × ℕ × Fin 2} (hx : x ∈ arcIndex R₀) :
    let q := (arcRed x).1
    let a := (arcRed x).2
    1 ≤ q ∧ q ≤ 2 * R₀ ∧ 1 ≤ a ∧ a ≤ q ∧ Nat.Coprime a q ∧
      q ≤ 2 * x.1 ∧ x.1 ≤ q ∧
      arcCenter x.1 x.2.1 x.2.2 = (a : ℝ) / (q : ℝ) ∧
      q = (2 * x.1) / Nat.gcd (if x.2.2 = 0 then x.2.1 else x.2.1 + x.1) (2 * x.1) := by
  rcases x with ⟨r, c, j⟩
  rw [mem_arcIndex] at hx
  dsimp only [arcRed] at hx ⊢
  set num : ℕ := if j = 0 then c else c + r
  set g : ℕ := Nat.gcd num (2 * r)
  have hcop_num_r : Nat.Coprime num r := by
    dsimp only [num]; split_ifs
    · exact hx.2.2.2.2
    · simpa [Nat.coprime_add_self_right] using hx.2.2.2.2
  have hg_dvd_2 : g ∣ 2 := by
    have hd1 : g ∣ num := Nat.gcd_dvd_left num (2 * r)
    have hd2 : g ∣ 2 * r := Nat.gcd_dvd_right num (2 * r)
    have hcop_g_r : Nat.Coprime g r := hcop_num_r.coprime_dvd_left hd1
    exact hcop_g_r.dvd_of_dvd_mul_right hd2
  have hg_cases : g = 1 ∨ g = 2 := by
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_right num (by omega)
    have hle : g ≤ 2 := Nat.le_of_dvd (by norm_num) hg_dvd_2
    omega
  have hg_pos : 0 < g := by omega
  have hnum_lo : 1 ≤ num := by dsimp only [num]; split_ifs <;> omega
  have hnum_hi : num ≤ 2 * r := by dsimp only [num]; split_ifs <;> omega
  have hq_bounds : r ≤ (2 * r) / g ∧ (2 * r) / g ≤ 2 * r := by
    rcases hg_cases with h1 | h2
    · rw [h1, Nat.div_one]; omega
    · rw [h2, Nat.mul_div_cancel_left _ (by norm_num)]; omega
  have ha1 : 1 ≤ num / g := by
    have hd : g ∣ num := Nat.gcd_dvd_left num (2 * r)
    have : g ≤ num := Nat.le_of_dvd (by omega) hd
    exact Nat.div_pos this hg_pos
  have ha_le : num / g ≤ (2 * r) / g := Nat.div_le_div_right hnum_hi
  have hcop_aq : Nat.Coprime (num / g) ((2 * r) / g) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hcent : arcCenter r c j = ((num / g : ℕ) : ℝ) / (((2 * r) / g : ℕ) : ℝ) := by
    have h1 : arcCenter r c j = (num : ℝ) / (2 * (r : ℝ)) := by
      unfold arcCenter; dsimp only [num]; split_ifs <;> push_cast <;> rfl
    rw [h1]
    have hd1 : g ∣ num := Nat.gcd_dvd_left num (2 * r)
    have hd2 : g ∣ 2 * r := Nat.gcd_dvd_right num (2 * r)
    have hnum_mul : ((num / g : ℕ) : ℝ) * (g : ℝ) = (num : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hd1
    have hden_mul : (((2 * r) / g : ℕ) : ℝ) * (g : ℝ) = 2 * (r : ℝ) := by
      have : (2 * r) / g * g = 2 * r := Nat.div_mul_cancel hd2
      exact_mod_cast this
    have hqR : (((2 * r) / g : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrR : (2 * (r : ℝ)) ≠ 0 := by
      have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    rw [div_eq_div_iff hrR hqR]
    calc (num : ℝ) * (((2 * r) / g : ℕ) : ℝ)
        = (((num / g : ℕ) : ℝ) * (g : ℝ)) * (((2 * r) / g : ℕ) : ℝ) := by rw [hnum_mul]
      _ = ((num / g : ℕ) : ℝ) * ((((2 * r) / g : ℕ) : ℝ) * (g : ℝ)) := by ring
      _ = ((num / g : ℕ) : ℝ) * (2 * (r : ℝ)) := by rw [hden_mul]
  exact ⟨by omega, by omega, ha1, ha_le, hcop_aq, hq_bounds.2, hq_bounds.1, hcent, rfl⟩

lemma arcRed_injOn {R₀ : ℕ} : Set.InjOn arcRed (arcIndex R₀ : Set (ℕ × ℕ × Fin 2)) := by
  intro x hx y hy heq
  have hx' := arcRed_props hx
  have hy' := arcRed_props hy
  have hcent : arcCenter x.1 x.2.1 x.2.2 = arcCenter y.1 y.2.1 y.2.2 := by
    rw [hx'.2.2.2.2.2.2.2.1, hy'.2.2.2.2.2.2.2.1, heq]
  by_contra hne
  have hdiff := arcCenter_diff_ge hx hy hne
  rw [hcent, sub_self, abs_zero] at hdiff
  have hx1 := (mem_arcIndex.mp hx).1
  have hy1 := (mem_arcIndex.mp hy).1
  have hpos : (0 : ℝ) < 1 / (2 * (x.1 : ℝ) * (y.1 : ℝ)) := by positivity
  linarith

lemma card_coprime_Icc (q : ℕ) (hq : 1 ≤ q) :
    ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun a _ => a % q) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt a (by omega), ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
    exact ha.2.gcd_eq_one
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
    have h1 : a₁ % q = if a₁ = q then 0 else a₁ := by
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have h2 : a₂ % q = if a₂ = q then 0 else a₂ := by
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [h1, h2] at heq
    split_ifs at heq <;> omega
  · intro b hb
    rw [Finset.mem_filter, Finset.mem_range] at hb
    by_cases hb0 : b = 0
    · subst hb0
      have hq1' : q = 1 := by simpa using hb.2
      refine ⟨1, ?_, by rw [hq1']⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, by omega⟩, by simp⟩
    · refine ⟨b, ?_, Nat.mod_eq_of_lt hb.1⟩
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hb.2.symm⟩

/-- Cauchy-Schwarz for `intervalIntegral` of a product of continuous nonnegative functions. -/
lemma integral_mul_le_sqrt_mul_sqrt {a b : ℝ} (hab : a ≤ b)
    (f g : ℝ → ℝ) (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x) :
    intervalIntegral (fun x => f x * g x) a b MeasureTheory.volume ≤
      Real.sqrt (intervalIntegral (fun x => f x ^ 2) a b MeasureTheory.volume) *
      Real.sqrt (intervalIntegral (fun x => g x ^ 2) a b MeasureTheory.volume) := by
  set If : ℝ := intervalIntegral (fun x => f x ^ 2) a b MeasureTheory.volume
  set Ig : ℝ := intervalIntegral (fun x => g x ^ 2) a b MeasureTheory.volume
  set Ifg : ℝ := intervalIntegral (fun x => f x * g x) a b MeasureTheory.volume
  have hIf : 0 ≤ If := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have hIg : 0 ≤ Ig := intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have hIfg : 0 ≤ Ifg := intervalIntegral.integral_nonneg hab (fun x _ => mul_nonneg (hf_nn x) (hg_nn x))
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * If - 2 * t * Ifg + Ig := by
    intro t
    have h1 : 0 ≤ intervalIntegral (fun x => (t * f x - g x) ^ 2) a b MeasureTheory.volume :=
      intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
    have h2 : (fun x => (t * f x - g x) ^ 2) =
        (fun x => t ^ 2 * f x ^ 2 - 2 * t * (f x * g x) + g x ^ 2) := by
      ext x; ring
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
    · have hlin : ∀ t : ℝ, 0 ≤ -2 * t * Ifg + Ig := by
        intro t; simpa [hIf0] using hquad t
      have hIfg0 : Ifg = 0 := by
        by_contra hne
        have hpos : 0 < Ifg := lt_of_le_of_ne hIfg (Ne.symm hne)
        have := hlin ((Ig + 1) / (2 * Ifg))
        have hcancel : -2 * ((Ig + 1) / (2 * Ifg)) * Ifg + Ig = -1 := by
          field_simp [hpos.ne']
          ring
        linarith
      simp [hIf0, hIfg0]
    · have hIfpos : 0 < If := lt_of_le_of_ne hIf (Ne.symm hIf0)
      have := hquad (Ifg / If)
      have hsimp : (Ifg / If) ^ 2 * If - 2 * (Ifg / If) * Ifg + Ig = (If * Ig - Ifg ^ 2) / If := by
        field_simp [hIfpos.ne']; ring
      rw [hsimp, div_nonneg_iff] at this
      rcases this with ⟨h, _⟩ | ⟨_, h⟩
      · linarith
      · linarith
  calc Ifg = Real.sqrt (Ifg ^ 2) := (Real.sqrt_sq hIfg).symm
    _ ≤ Real.sqrt (If * Ig) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt If * Real.sqrt Ig := Real.sqrt_mul hIf Ig

noncomputable def radQ (M R₀ q : ℕ) : ℝ :=
  (R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2)

noncomputable def errQ (N q a : ℕ) (β : ℝ) : ℝ :=
  ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2 +
    2 * ‖M_arc_fn W_fn N q β‖ * ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖

noncomputable def termQA (C_pois : ℝ) (N M R₀ : ℕ) (p : ℕ × ℕ) : ℝ :=
  (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (p.1 : ℝ)) *
    intervalIntegral (fun β : ℝ => errQ N p.1 p.2 β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2)
      (-radQ M R₀ p.1) (radQ M R₀ p.1) MeasureTheory.volume

/-- Single-arc replacement error bound using `SingleNSmoothQuadraticPoisson` Case 2. -/
lemma single_arc_err_bound
    {C_pois : ℝ} (hCpois : 0 < C_pois)
    (hPois : ∀ (M q : ℕ) (a : ℤ) (θ : ℝ), 2 ≤ M → 1 ≤ q → q ≤ M → Int.gcd a q = 1 →
      let β : ℝ := θ - (a : ℝ) / (q : ℝ)
      (|β| ≤ 1 / ((q : ℝ) * (M : ℝ)) →
        ‖S_phi_fn phi_fn M θ‖ ≤
          C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ))) ∧
      (10 * q ≤ M → |β| ≤ 1 / (8 * (q : ℝ) * (M : ℝ)) →
        ‖S_phi_fn phi_fn M θ‖ ≤
          C_pois * ((M : ℝ) / (Real.sqrt (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2))))
    {N M R₀ : ℕ} (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M)
    {x : ℕ × ℕ × Fin 2} (hx : x ∈ arcIndex R₀) :
    let r := x.1
    let c := x.2.1
    let j := x.2.2
    let q := (arcRed x).1
    ‖intervalIntegral (fun β : ℝ =>
      (P_sum W_fn N (arcCenter r c j + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
        e (-(N : ℝ) * (arcCenter r c j + β)) *
        S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β))
      (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume‖ ≤
    termQA C_pois N M R₀ (arcRed x) := by
  rcases x with ⟨r, c, j⟩
  have hx' := mem_arcIndex.mp hx
  have hrp := arcRed_props hx
  dsimp only at hx' hrp ⊢
  set q : ℕ := (arcRed (r, c, j)).1
  set a : ℕ := (arcRed (r, c, j)).2
  have hM2 : 2 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have h10R : 10 * (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10
  have hrad0 : 0 ≤ arcRad M R₀ r := by unfold arcRad; positivity
  have hrad_le_q : arcRad M R₀ r ≤ radQ M R₀ q := by
    unfold arcRad radQ
    have hq2r : (q : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hrp.2.2.2.2.2.1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hRM : 0 < (R₀ : ℝ) * (M : ℝ) ^ 2 := by positivity
    nlinarith
  have hsqrt_r : 1 / Real.sqrt (r : ℝ) ≤ Real.sqrt 2 / Real.sqrt (q : ℝ) := by
    have hq2r : (q : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hrp.2.2.2.2.2.1
    have h1 : Real.sqrt (q : ℝ) ≤ Real.sqrt 2 * Real.sqrt (r : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt hq2r
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hrpos) (Real.sqrt_pos.mpr hqpos)]
    linarith
  have hpt : ∀ β ∈ Set.Icc (-arcRad M R₀ r) (arcRad M R₀ r),
      ‖(P_sum W_fn N (arcCenter r c j + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
        e (-(N : ℝ) * (arcCenter r c j + β)) *
        S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β)‖ ≤
      (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
        (errQ N q a β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) := by
    intro β hβ
    rw [Set.mem_Icc] at hβ
    have hβabs : |β| ≤ arcRad M R₀ r := abs_le.mpr hβ
    have h2β : |((c : ℝ) / (r : ℝ) + 2 * β) - ((c : ℤ) : ℝ) / (r : ℝ)| ≤
        1 / (8 * (r : ℝ) * (M : ℝ)) := by
      have hsub : ((c : ℝ) / (r : ℝ) + 2 * β) - ((c : ℤ) : ℝ) / (r : ℝ) = 2 * β := by
        push_cast; ring
      rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : 2 * |β| ≤ (R₀ : ℝ) / (4 * (r : ℝ) * (M : ℝ) ^ 2) := by
        have h2r : 2 * arcRad M R₀ r = (R₀ : ℝ) / (4 * (r : ℝ) * (M : ℝ) ^ 2) := by
          unfold arcRad; ring
        linarith
      have h2 : (R₀ : ℝ) / (4 * (r : ℝ) * (M : ℝ) ^ 2) ≤ 1 / (8 * (r : ℝ) * (M : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hrM : 0 < (r : ℝ) * (M : ℝ) := mul_pos hrpos hMpos
        nlinarith
      exact h1.trans h2
    have hcop_z : Int.gcd (c : ℤ) r = 1 := by simpa using hx'.2.2.2.2
    have hSbound := (hPois M r (c : ℤ) ((c : ℝ) / (r : ℝ) + 2 * β) hM2 hx'.1
      (by omega) hcop_z).2 (by omega) h2β
    have hsub2 : |((c : ℝ) / (r : ℝ) + 2 * β) - ((c : ℤ) : ℝ) / (r : ℝ)| = 2 * |β| := by
      have : ((c : ℝ) / (r : ℝ) + 2 * β) - ((c : ℤ) : ℝ) / (r : ℝ) = 2 * β := by push_cast; ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hsub2] at hSbound
    have hden_le : (1 + (M : ℝ) ^ 2 * |β|) ^ 2 ≤ (1 + (M : ℝ) ^ 2 * (2 * |β|)) ^ 2 := by
      have h1 : 1 + (M : ℝ) ^ 2 * |β| ≤ 1 + (M : ℝ) ^ 2 * (2 * |β|) := by
        have : 0 ≤ (M : ℝ) ^ 2 * |β| := by positivity
        linarith
      exact pow_le_pow_left₀ (by positivity) h1 2
    have hSbound' : ‖S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β)‖ ≤
        (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) / (1 + (M : ℝ) ^ 2 * |β|) ^ 2 := by
      have hpos_den : 0 < Real.sqrt (r : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2 :=
        mul_pos (Real.sqrt_pos.mpr hrpos) (by positivity)
      have h1 : (M : ℝ) / (Real.sqrt (r : ℝ) * (1 + (M : ℝ) ^ 2 * (2 * |β|)) ^ 2) ≤
          (M : ℝ) / (Real.sqrt (r : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2) :=
        div_le_div_of_nonneg_left hMpos.le hpos_den
          (mul_le_mul_of_nonneg_left hden_le (Real.sqrt_nonneg _))
      have h2 : C_pois * ((M : ℝ) / (Real.sqrt (r : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2)) =
          (C_pois * (M : ℝ) * (1 / Real.sqrt (r : ℝ))) / (1 + (M : ℝ) ^ 2 * |β|) ^ 2 := by
        have hrne : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hrpos).ne'
        have hdne : (1 + (M : ℝ) ^ 2 * |β|) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity : (0 : ℝ) < 1 + (M : ℝ) ^ 2 * |β|).ne'
        field_simp [hrne, hdne]
      have h3 : (C_pois * (M : ℝ) * (1 / Real.sqrt (r : ℝ))) / (1 + (M : ℝ) ^ 2 * |β|) ^ 2 ≤
          (C_pois * (M : ℝ) * (Real.sqrt 2 / Real.sqrt (q : ℝ))) / (1 + (M : ℝ) ^ 2 * |β|) ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt_r (mul_nonneg hCpois.le hMpos.le)) (sq_nonneg _)
      calc ‖S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β)‖
          ≤ C_pois * ((M : ℝ) / (Real.sqrt (r : ℝ) * (1 + (M : ℝ) ^ 2 * (2 * |β|)) ^ 2)) := hSbound
        _ ≤ C_pois * ((M : ℝ) / (Real.sqrt (r : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 hCpois.le
        _ ≤ (C_pois * (M : ℝ) * (Real.sqrt 2 / Real.sqrt (q : ℝ))) / (1 + (M : ℝ) ^ 2 * |β|) ^ 2 :=
            h2 ▸ h3
        _ = (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) / (1 + (M : ℝ) ^ 2 * |β|) ^ 2 := by ring
    have hdiff_sq : ‖P_sum W_fn N (arcCenter r c j + β) ^ 2 - M_arc_fn W_fn N q β ^ 2‖ ≤ errQ N q a β := by
      rw [hrp.2.2.2.2.2.2.2.1]
      unfold errQ
      set z₁ := P_sum W_fn N ((a : ℝ) / (q : ℝ) + β)
      set z₂ := M_arc_fn W_fn N q β
      have halg : z₁ ^ 2 - z₂ ^ 2 = (z₁ - z₂) ^ 2 + 2 * z₂ * (z₁ - z₂) := by ring
      rw [halg]
      calc ‖(z₁ - z₂) ^ 2 + 2 * z₂ * (z₁ - z₂)‖
          ≤ ‖(z₁ - z₂) ^ 2‖ + ‖2 * z₂ * (z₁ - z₂)‖ := norm_add_le _ _
        _ = ‖z₁ - z₂‖ ^ 2 + 2 * ‖z₂‖ * ‖z₁ - z₂‖ := by
            rw [norm_pow, norm_mul, norm_mul]; norm_num
    rw [norm_mul, norm_mul, norm_e, mul_one]
    calc ‖P_sum W_fn N (arcCenter r c j + β) ^ 2 - M_arc_fn W_fn N q β ^ 2‖ *
            ‖S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β)‖
        ≤ errQ N q a β * ((Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) /
            (1 + (M : ℝ) ^ 2 * |β|) ^ 2) :=
          mul_le_mul hdiff_sq hSbound' (norm_nonneg _) (by unfold errQ; positivity)
      _ = (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
            (errQ N q a β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) := by ring
  have hcont_err : Continuous (fun β : ℝ => errQ N q a β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) := by
    have h1 : Continuous (fun β : ℝ => errQ N q a β) := by
      unfold errQ
      have hP : Continuous (fun β : ℝ => P_sum W_fn N ((a : ℝ) / (q : ℝ) + β)) :=
        (P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)
      have hM : Continuous (fun β : ℝ => M_arc_fn W_fn N q β) := M_arc_continuous W_fn N q
      exact ((continuous_norm.comp (hP.sub hM)).pow 2).add
        ((continuous_const.mul (continuous_norm.comp hM)).mul (continuous_norm.comp (hP.sub hM)))
    refine h1.div ((continuous_const.add (continuous_const.mul continuous_abs)).pow 2) (fun β => ?_)
    have : (0 : ℝ) < 1 + (M : ℝ) ^ 2 * |β| := by positivity
    exact pow_ne_zero 2 this.ne'
  have hcont_L : Continuous (fun β : ℝ =>
      ‖(P_sum W_fn N (arcCenter r c j + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
        e (-(N : ℝ) * (arcCenter r c j + β)) *
        S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β)‖) := by
    refine continuous_norm.comp ?_
    have hP : Continuous (fun β : ℝ => P_sum W_fn N (arcCenter r c j + β)) :=
      (P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)
    have hM := M_arc_continuous W_fn N q
    have hE : Continuous (fun β : ℝ => e (-(N : ℝ) * (arcCenter r c j + β))) :=
      e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))
    have hS : Continuous (fun β : ℝ => S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β)) :=
      (S_phi_continuous phi_fn M).comp (continuous_const.add (continuous_const.mul continuous_id))
    exact (((hP.pow 2).sub (hM.pow 2)).mul hE).mul hS
  unfold termQA
  change ‖intervalIntegral (fun β : ℝ =>
      (P_sum W_fn N (arcCenter r c j + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
        e (-(N : ℝ) * (arcCenter r c j + β)) *
        S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β))
      (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume‖ ≤
    (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
      intervalIntegral (fun β : ℝ => errQ N q a β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2)
        (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume
  calc ‖intervalIntegral (fun β : ℝ =>
          (P_sum W_fn N (arcCenter r c j + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
            e (-(N : ℝ) * (arcCenter r c j + β)) *
            S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β))
          (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume‖
      ≤ intervalIntegral (fun β : ℝ =>
          ‖(P_sum W_fn N (arcCenter r c j + β) ^ 2 - M_arc_fn W_fn N q β ^ 2) *
            e (-(N : ℝ) * (arcCenter r c j + β)) *
            S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β)‖)
          (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ intervalIntegral (fun β : ℝ =>
          (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
            (errQ N q a β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2))
          (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume :=
        intervalIntegral.integral_mono_on (by linarith) (hcont_L.intervalIntegrable _ _)
          ((continuous_const.mul hcont_err).intervalIntegrable _ _) hpt
    _ = (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
          intervalIntegral (fun β : ℝ => errQ N q a β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2)
            (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
          intervalIntegral (fun β : ℝ => errQ N q a β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2)
            (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) ?_
          (hcont_err.intervalIntegrable _ _)
        exact Filter.Eventually.of_forall (fun β => div_nonneg (by unfold errQ; positivity) (sq_nonneg _))

/-- Per-modulus `q` dyadic replacement error bound. -/
lemma per_q_replacement_bound
    {C_pois C_gal : ℝ} (hCpois : 0 < C_pois) (hCgal : 0 < C_gal)
    {N M R₀ q : ℕ} (hN2 : 2 ≤ N) (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M)
    (hMN : (M : ℝ) ^ 4 ≤ (N : ℝ)) (hq1 : 1 ≤ q) (hq2 : q ≤ 2 * R₀)
    (hGalQ : ∀ Δ : ℝ, 1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) →
      intervalIntegral (fun β : ℝ =>
        Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) (fun a =>
          ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2))
        (-Δ) Δ MeasureTheory.volume ≤
      C_gal * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :
    Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) (fun a => termQA C_pois N M R₀ (q, a)) ≤
      5 * Real.sqrt 2 * C_pois * C_gal * (Real.sqrt (q : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ)) +
      10 * Real.sqrt 2 * C_pois * Real.sqrt C_gal * ((N : ℝ) * Real.log (N : ℝ) / Real.sqrt (Nat.totient q : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have h10R : 10 * (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hrad0 : 0 ≤ radQ M R₀ q := by unfold radQ; positivity
  have hK_exists : ∃ K : ℕ, radQ M R₀ q ≤ (2 : ℝ) ^ K / (M : ℝ) ^ 2 ∧
      (2 : ℝ) ^ K / (M : ℝ) ^ 2 ≤ 1 / (2 * (q : ℝ)) := by
    by_cases hsmall : radQ M R₀ q ≤ 1 / (M : ℝ) ^ 2
    · refine ⟨0, by simpa using hsmall, ?_⟩
      rw [pow_zero]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have hqle : (q : ℝ) ≤ 2 * (R₀ : ℝ) := by exact_mod_cast hq2
      nlinarith
    · push Not at hsmall
      have h4q : 4 * q < R₀ := by
        have : (4 : ℝ) * (q : ℝ) < (R₀ : ℝ) := by
          unfold radQ at hsmall
          rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hsmall
          nlinarith [sq_pos_of_pos hMpos]
        exact_mod_cast this
      have hdiv_pos : 0 < R₀ / (4 * q) := Nat.div_pos (by omega) (by omega)
      set K : ℕ := Nat.log 2 (R₀ / (4 * q)) + 1
      have hlt : R₀ / (4 * q) < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) _
      have hle : 2 ^ (K - 1) ≤ R₀ / (4 * q) := Nat.pow_log_le_self 2 hdiv_pos.ne'
      refine ⟨K, ?_, ?_⟩
      · unfold radQ
        have h1 : (R₀ : ℝ) / (4 * (q : ℝ)) ≤ (2 : ℝ) ^ K := by
          have hnat : R₀ < 4 * q * (2 ^ K) := by
            have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * q)).mp hlt
            linarith
          have hreal : (R₀ : ℝ) < 4 * (q : ℝ) * (2 : ℝ) ^ K := by exact_mod_cast hnat
          rw [div_le_iff₀ (by positivity)]
          linarith
        calc (R₀ : ℝ) / (4 * (q : ℝ) * (M : ℝ) ^ 2)
            = ((R₀ : ℝ) / (4 * (q : ℝ))) / (M : ℝ) ^ 2 := by ring
          _ ≤ (2 : ℝ) ^ K / (M : ℝ) ^ 2 := div_le_div_of_nonneg_right h1 (sq_nonneg _)
      · have h2K : (2 : ℝ) ^ K ≤ (R₀ : ℝ) / (2 * (q : ℝ)) := by
          have hnat : 2 ^ (K - 1) * (4 * q) ≤ R₀ :=
            (Nat.le_div_iff_mul_le (by omega : 0 < 4 * q)).mp hle
          have h2pow : 2 ^ K = 2 * 2 ^ (K - 1) := by
            have : K = (K - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ, mul_comm]
          have hnat2 : 2 ^ K * (2 * q) ≤ R₀ := by
            calc 2 ^ K * (2 * q) = 2 ^ (K - 1) * (4 * q) := by rw [h2pow]; ring
              _ ≤ R₀ := hnat
          have hreal : (2 : ℝ) ^ K * (2 * (q : ℝ)) ≤ (R₀ : ℝ) := by exact_mod_cast hnat2
          rw [le_div_iff₀ (by positivity)]
          exact hreal
        calc (2 : ℝ) ^ K / (M : ℝ) ^ 2
            ≤ ((R₀ : ℝ) / (2 * (q : ℝ))) / (M : ℝ) ^ 2 := div_le_div_of_nonneg_right h2K (sq_nonneg _)
          _ = (R₀ : ℝ) / (M : ℝ) ^ 2 * (1 / (2 * (q : ℝ))) := by ring
          _ ≤ 1 * (1 / (2 * (q : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [div_le_one (by positivity)]
              nlinarith
          _ = 1 / (2 * (q : ℝ)) := one_mul _
  obtain ⟨K, hRK, hK_upper⟩ := hK_exists
  set S_a : Finset ℕ := (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)
  let g_quad : ℝ → ℝ := fun β =>
    Finset.sum S_a (fun a => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)
  let g_cross : ℝ → ℝ := fun β =>
    Finset.sum S_a (fun a =>
      2 * ‖M_arc_fn W_fn N q β‖ * ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖)
  have hgq_cont : Continuous g_quad := by
    dsimp only [g_quad]
    refine cont_finset_sum _ (fun a _ => ?_)
    exact (continuous_norm.comp
      (((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)).sub
        (M_arc_continuous W_fn N q))).pow 2
  have hgc_cont : Continuous g_cross := by
    dsimp only [g_cross]
    refine cont_finset_sum _ (fun a _ => ?_)
    exact (continuous_const.mul (continuous_norm.comp (M_arc_continuous W_fn N q))).mul
      (continuous_norm.comp
        (((P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)).sub
          (M_arc_continuous W_fn N q)))
  have hsplit_sum :
      Finset.sum S_a (fun a => termQA C_pois N M R₀ (q, a)) =
      (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
        (intervalIntegral (fun β => g_quad β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2)
            (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume +
          intervalIntegral (fun β => g_cross β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2)
            (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume) := by
    unfold termQA
    dsimp only
    rw [← Finset.mul_sum]
    congr 1
    rw [← int_finset_sum, ← intervalIntegral.integral_add]
    · refine intervalIntegral.integral_congr (fun β _ => ?_)
      dsimp only [g_quad, g_cross]
      unfold errQ
      rw [← Finset.sum_div, ← add_div, ← Finset.sum_add_distrib]
    · exact (hgq_cont.div ((continuous_const.add (continuous_const.mul continuous_abs)).pow 2)
        (fun β => pow_ne_zero 2 (by positivity : (0 : ℝ) < 1 + (M : ℝ) ^ 2 * |β|).ne')).intervalIntegrable _ _
    · exact (hgc_cont.div ((continuous_const.add (continuous_const.mul continuous_abs)).pow 2)
        (fun β => pow_ne_zero 2 (by positivity : (0 : ℝ) < 1 + (M : ℝ) ^ 2 * |β|).ne')).intervalIntegrable _ _
    · intro a _
      have hP : Continuous (fun β : ℝ => P_sum W_fn N ((a : ℝ) / (q : ℝ) + β)) :=
        (P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)
      have hM := M_arc_continuous W_fn N q
      have hE : Continuous (fun β => errQ N q a β) := by
        unfold errQ
        exact ((continuous_norm.comp (hP.sub hM)).pow 2).add
          ((continuous_const.mul (continuous_norm.comp hM)).mul (continuous_norm.comp (hP.sub hM)))
      exact (hE.div ((continuous_const.add (continuous_const.mul continuous_abs)).pow 2)
        (fun β => pow_ne_zero 2 (by positivity : (0 : ℝ) < 1 + (M : ℝ) ^ 2 * |β|).ne')).intervalIntegrable _ _
  have hΔ_valid : ∀ k ≤ K, 1 / (N : ℝ) ≤ (2 : ℝ) ^ k / (M : ℝ) ^ 2 ∧
      (2 : ℝ) ^ k / (M : ℝ) ^ 2 ≤ 1 / (2 * (q : ℝ)) := by
    intro k hk
    constructor
    · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hM2_le_M4 : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 4 := by
        have hsq1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (M : ℝ)]
      have h2 : (M : ℝ) ^ 2 ≤ (N : ℝ) := hM2_le_M4.trans hMN
      calc 1 / (N : ℝ) ≤ 1 / (M : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
        _ ≤ (2 : ℝ) ^ k / (M : ℝ) ^ 2 := div_le_div_of_nonneg_right h1 (sq_nonneg _)
    · have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hk
      exact (div_le_div_of_nonneg_right h1 (sq_nonneg _)).trans hK_upper
  have hquad_int :
      intervalIntegral (fun β => g_quad β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2)
        (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume ≤
      5 * (C_gal * (q : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) / (M : ℝ) ^ 2 := by
    refine dyadic_linear_bound (by omega) hrad0 (by positivity) hRK g_quad hgq_cont
      (fun β => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (fun k hk => ?_)
    have hdv := hΔ_valid k hk
    have hG := hGalQ ((2 : ℝ) ^ k / (M : ℝ) ^ 2) hdv.1 hdv.2
    calc intervalIntegral g_quad (-((2 : ℝ) ^ k / (M : ℝ) ^ 2))
            ((2 : ℝ) ^ k / (M : ℝ) ^ 2) MeasureTheory.volume
        ≤ C_gal * (q : ℝ) * ((2 : ℝ) ^ k / (M : ℝ) ^ 2) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := hG
      _ = (C_gal * (q : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) * ((2 : ℝ) ^ k / (M : ℝ) ^ 2) := by ring
  have hcard_Sa : (S_a.card : ℝ) = (Nat.totient q : ℝ) := by
    exact_mod_cast card_coprime_Icc q hq1
  have hcross_int :
      intervalIntegral (fun β => g_cross β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2)
        (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume ≤
      5 * (2 * Real.sqrt C_gal * Real.sqrt ((q : ℝ) / (Nat.totient q : ℝ)) * (N : ℝ) * Real.log (N : ℝ)) /
        (M : ℝ) := by
    refine dyadic_sqrt_bound (by omega) hrad0 (by positivity) hRK g_cross hgc_cont
      (fun β => Finset.sum_nonneg (fun _ _ => by positivity)) (fun k hk => ?_)
    set Δ : ℝ := (2 : ℝ) ^ k / (M : ℝ) ^ 2
    have hdv := hΔ_valid k hk
    have hΔ0 : 0 ≤ Δ := by dsimp only [Δ]; positivity
    have hΔhalf : Δ ≤ 1 / 2 := by
      have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have : 1 / (2 * (q : ℝ)) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      exact hdv.2.trans this
    have hpt_cs : ∀ β : ℝ, g_cross β ≤
        (2 * Real.sqrt (Nat.totient q : ℝ) * ‖M_arc_fn W_fn N q β‖) * Real.sqrt (g_quad β) := by
      intro β
      dsimp only [g_cross, g_quad]
      have hsum_cs :
          (Finset.sum S_a (fun a => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖)) ^ 2 ≤
          (S_a.card : ℝ) * Finset.sum S_a (fun a =>
            ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq S_a (fun _ => (1 : ℝ))
          (fun a => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖)
        simpa using h
      have hsum_le :
          Finset.sum S_a (fun a => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖) ≤
          Real.sqrt (Nat.totient q : ℝ) *
            Real.sqrt (Finset.sum S_a (fun a =>
              ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← hcard_Sa]
        exact Real.le_sqrt_of_sq_le hsum_cs
      calc Finset.sum S_a (fun a =>
              2 * ‖M_arc_fn W_fn N q β‖ * ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖)
          = (2 * ‖M_arc_fn W_fn N q β‖) *
              Finset.sum S_a (fun a => ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖) := by
            rw [Finset.mul_sum]
        _ ≤ (2 * ‖M_arc_fn W_fn N q β‖) *
              (Real.sqrt (Nat.totient q : ℝ) *
                Real.sqrt (Finset.sum S_a (fun a =>
                  ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (2 * Real.sqrt (Nat.totient q : ℝ) * ‖M_arc_fn W_fn N q β‖) *
              Real.sqrt (Finset.sum S_a (fun a =>
                ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2)) := by ring
    have hcont_f : Continuous (fun β => 2 * Real.sqrt (Nat.totient q : ℝ) * ‖M_arc_fn W_fn N q β‖) :=
      continuous_const.mul (continuous_norm.comp (M_arc_continuous W_fn N q))
    have hcont_g : Continuous (fun β => Real.sqrt (g_quad β)) :=
      Real.continuous_sqrt.comp hgq_cont
    have h1 : intervalIntegral g_cross (-Δ) Δ MeasureTheory.volume ≤
        intervalIntegral (fun β =>
          (2 * Real.sqrt (Nat.totient q : ℝ) * ‖M_arc_fn W_fn N q β‖) * Real.sqrt (g_quad β))
          (-Δ) Δ MeasureTheory.volume :=
      intervalIntegral.integral_mono_on (by linarith) (hgc_cont.intervalIntegrable _ _)
        ((hcont_f.mul hcont_g).intervalIntegrable _ _) (fun β _ => hpt_cs β)
    have h2 := integral_mul_le_sqrt_mul_sqrt (by linarith : -Δ ≤ Δ)
      (fun β => 2 * Real.sqrt (Nat.totient q : ℝ) * ‖M_arc_fn W_fn N q β‖)
      (fun β => Real.sqrt (g_quad β))
      hcont_f hcont_g (fun _ => by positivity) (fun _ => Real.sqrt_nonneg _)
    have hIf_le : intervalIntegral (fun β =>
          (2 * Real.sqrt (Nat.totient q : ℝ) * ‖M_arc_fn W_fn N q β‖) ^ 2) (-Δ) Δ MeasureTheory.volume ≤
        4 * (N : ℝ) / (Nat.totient q : ℝ) := by
      have hphipos : (0 : ℝ) < (Nat.totient q : ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
      have heq : (fun β => (2 * Real.sqrt (Nat.totient q : ℝ) * ‖M_arc_fn W_fn N q β‖) ^ 2) =
          (fun β => (4 * (Nat.totient q : ℝ)) * ‖M_arc_fn W_fn N q β‖ ^ 2) := by
        ext β
        calc (2 * Real.sqrt (Nat.totient q : ℝ) * ‖M_arc_fn W_fn N q β‖) ^ 2
            = 4 * (Real.sqrt (Nat.totient q : ℝ)) ^ 2 * ‖M_arc_fn W_fn N q β‖ ^ 2 := by ring
          _ = (4 * (Nat.totient q : ℝ)) * ‖M_arc_fn W_fn N q β‖ ^ 2 := by
              rw [Real.sq_sqrt hphipos.le]
      rw [heq, intervalIntegral.integral_const_mul]
      calc (4 * (Nat.totient q : ℝ)) *
            intervalIntegral (fun β => ‖M_arc_fn W_fn N q β‖ ^ 2) (-Δ) Δ MeasureTheory.volume
          ≤ (4 * (Nat.totient q : ℝ)) * ((N : ℝ) / (Nat.totient q : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (parseval_Marc_le N q hq1 Δ hΔ0 hΔhalf) (by positivity)
        _ = 4 * (N : ℝ) / (Nat.totient q : ℝ) := by field_simp [hphipos.ne']
    have hIg_le : intervalIntegral (fun β => (Real.sqrt (g_quad β)) ^ 2) (-Δ) Δ MeasureTheory.volume ≤
        C_gal * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
      have heq : (fun β => (Real.sqrt (g_quad β)) ^ 2) = g_quad := by
        ext β; exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      rw [heq]
      exact hGalQ Δ hdv.1 hdv.2
    have hprod_sqrt :
        Real.sqrt (4 * (N : ℝ) / (Nat.totient q : ℝ)) *
          Real.sqrt (C_gal * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) =
        (2 * Real.sqrt C_gal * Real.sqrt ((q : ℝ) / (Nat.totient q : ℝ)) * (N : ℝ) * Real.log (N : ℝ)) *
          Real.sqrt Δ := by
      have hphipos : (0 : ℝ) < (Nat.totient q : ℝ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
      rw [← Real.sqrt_mul (by positivity)]
      have hrew : (4 * (N : ℝ) / (Nat.totient q : ℝ)) *
            (C_gal * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) =
          ((2 * (N : ℝ) * Real.log (N : ℝ)) ^ 2) * (C_gal * ((q : ℝ) / (Nat.totient q : ℝ)) * Δ) := by
        field_simp [hphipos.ne']; ring
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul hCgal.le]
      ring
    calc intervalIntegral g_cross (-Δ) Δ MeasureTheory.volume
        ≤ Real.sqrt (intervalIntegral (fun β =>
              (2 * Real.sqrt (Nat.totient q : ℝ) * ‖M_arc_fn W_fn N q β‖) ^ 2) (-Δ) Δ MeasureTheory.volume) *
          Real.sqrt (intervalIntegral (fun β => (Real.sqrt (g_quad β)) ^ 2) (-Δ) Δ MeasureTheory.volume) :=
          h1.trans h2
      _ ≤ Real.sqrt (4 * (N : ℝ) / (Nat.totient q : ℝ)) *
          Real.sqrt (C_gal * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt hIf_le) (Real.sqrt_le_sqrt hIg_le)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = (2 * Real.sqrt C_gal * Real.sqrt ((q : ℝ) / (Nat.totient q : ℝ)) * (N : ℝ) * Real.log (N : ℝ)) *
          Real.sqrt Δ := hprod_sqrt
  rw [hsplit_sum]
  have hphipos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hsimp_q :
      (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
        (5 * (C_gal * (q : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) / (M : ℝ) ^ 2) =
      5 * Real.sqrt 2 * C_pois * C_gal * (Real.sqrt (q : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ)) := by
    have hsq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hqpos.le
    have hsqne : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
    field_simp [hsqne, hMpos.ne']
    nlinarith [hsq]
  have hsimp_c :
      (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
        (5 * (2 * Real.sqrt C_gal * Real.sqrt ((q : ℝ) / (Nat.totient q : ℝ)) * (N : ℝ) * Real.log (N : ℝ)) /
          (M : ℝ)) =
      10 * Real.sqrt 2 * C_pois * Real.sqrt C_gal *
        ((N : ℝ) * Real.log (N : ℝ) / Real.sqrt (Nat.totient q : ℝ)) := by
    rw [Real.sqrt_div hqpos.le]
    have hsqne : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
    have hphne : Real.sqrt (Nat.totient q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hphipos).ne'
    field_simp [hsqne, hphne, hMpos.ne']
    ring
  have hcomb := mul_le_mul_of_nonneg_left (add_le_add hquad_int hcross_int)
    (by positivity : 0 ≤ Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ))
  calc (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
        (intervalIntegral (fun β => g_quad β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2)
            (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume +
          intervalIntegral (fun β => g_cross β / (1 + (M : ℝ) ^ 2 * |β|) ^ 2)
            (-radQ M R₀ q) (radQ M R₀ q) MeasureTheory.volume)
      ≤ (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
          (5 * (C_gal * (q : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) / (M : ℝ) ^ 2 +
            5 * (2 * Real.sqrt C_gal * Real.sqrt ((q : ℝ) / (Nat.totient q : ℝ)) * (N : ℝ) * Real.log (N : ℝ)) /
              (M : ℝ)) := hcomb
    _ = (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
          (5 * (C_gal * (q : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) / (M : ℝ) ^ 2) +
        (Real.sqrt 2 * C_pois * (M : ℝ) / Real.sqrt (q : ℝ)) *
          (5 * (2 * Real.sqrt C_gal * Real.sqrt ((q : ℝ) / (Nat.totient q : ℝ)) * (N : ℝ) * Real.log (N : ℝ)) /
            (M : ℝ)) := mul_add _ _ _
    _ = _ := by rw [hsimp_q, hsimp_c]

/-- Major-arc replacement error bound combining `SingleNGallagherMajorArcGrh` and
`SingleNSmoothQuadraticPoisson` Case 2. -/
lemma major_arc_replacement_error_bound
    {C_pois C_gal : ℝ} (hCpois : 0 < C_pois) (hCgal : 0 < C_gal)
    (hPois : ∀ (M q : ℕ) (a : ℤ) (θ : ℝ), 2 ≤ M → 1 ≤ q → q ≤ M → Int.gcd a q = 1 →
      let β : ℝ := θ - (a : ℝ) / (q : ℝ)
      (|β| ≤ 1 / ((q : ℝ) * (M : ℝ)) →
        ‖S_phi_fn phi_fn M θ‖ ≤
          C_pois * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ))) ∧
      (10 * q ≤ M → |β| ≤ 1 / (8 * (q : ℝ) * (M : ℝ)) →
        ‖S_phi_fn phi_fn M θ‖ ≤
          C_pois * ((M : ℝ) / (Real.sqrt (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2))))
    {N M R₀ : ℕ} (hN2 : 2 ≤ N) (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M)
    (hMN : (M : ℝ) ^ 4 ≤ (N : ℝ))
    (hGalN : ∀ (q : ℕ) (Δ : ℝ), 1 ≤ q → q ≤ 2 * R₀ → 1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) →
      intervalIntegral (fun β : ℝ =>
        Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) (fun a =>
          ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2))
        (-Δ) Δ MeasureTheory.volume ≤
      C_gal * (q : ℝ) * Δ * (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :
    ‖Finset.sum (Finset.Icc 1 R₀) (fun r =>
      Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) (fun c =>
        let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
        let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
        let rad : ℝ := arcRad M R₀ r
        intervalIntegral (fun β : ℝ =>
          ((P_sum W_fn N ((c : ℝ) / (2 * (r : ℝ)) + β) ^ 2 - M_arc_fn W_fn N q₁ β ^ 2) *
              e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            (P_sum W_fn N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 - M_arc_fn W_fn N q₂ β ^ 2) *
              e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
            S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β))
          (-rad) rad MeasureTheory.volume))‖ ≤
      40 * C_pois * C_gal * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) +
      160 * C_pois * Real.sqrt C_gal * (R₀ : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) * Real.log (N : ℝ) := by
  have hR₀pos : (0 : ℝ) < (R₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  let qaSet : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 (2 * R₀)).biUnion (fun q =>
      ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a)))
  have htri1 :
      ‖Finset.sum (Finset.Icc 1 R₀) (fun r =>
        Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) (fun c =>
          let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
          let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
          let rad : ℝ := arcRad M R₀ r
          intervalIntegral (fun β : ℝ =>
            ((P_sum W_fn N ((c : ℝ) / (2 * (r : ℝ)) + β) ^ 2 - M_arc_fn W_fn N q₁ β ^ 2) *
                e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
              (P_sum W_fn N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 - M_arc_fn W_fn N q₂ β ^ 2) *
                e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
              S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β))
            (-rad) rad MeasureTheory.volume))‖ ≤
      Finset.sum (arcIndex R₀) (fun x => termQA C_pois N M R₀ (arcRed x)) := by
    rw [sum_arcIndex_nested]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r hr => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun c hc => ?_))
    have hmem0 : (r, c, 0) ∈ arcIndex R₀ :=
      mem_arcIndex.mpr ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2,
        (Finset.mem_filter.mp hc).2⟩
    have hmem1 : (r, c, 1) ∈ arcIndex R₀ :=
      mem_arcIndex.mpr ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1,
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).2,
        (Finset.mem_filter.mp hc).2⟩
    have hs0 := single_arc_err_bound (N := N) hCpois hPois hR₀ h10 hmem0
    have hs1 := single_arc_err_bound (N := N) hCpois hPois hR₀ h10 hmem1
    have hq0 : (arcRed (r, c, 0)).1 = (2 * r) / Nat.gcd c (2 * r) := by simp [arcRed]
    have hq1 : (arcRed (r, c, 1)).1 = (2 * r) / Nat.gcd (c + r) (2 * r) := by simp [arcRed]
    have hc0 : arcCenter r c 0 = (c : ℝ) / (2 * (r : ℝ)) := by simp [arcCenter]
    have hc1 : arcCenter r c 1 = ((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) := by simp [arcCenter]
    dsimp only at hs0 hs1 ⊢
    rw [hq0, hc0] at hs0
    rw [hq1, hc1] at hs1
    have hadd :
        intervalIntegral (fun β : ℝ =>
          ((P_sum W_fn N ((c : ℝ) / (2 * (r : ℝ)) + β) ^ 2 -
              M_arc_fn W_fn N ((2 * r) / Nat.gcd c (2 * r)) β ^ 2) *
              e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            (P_sum W_fn N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 -
              M_arc_fn W_fn N ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2) *
              e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
            S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β))
          (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume =
        intervalIntegral (fun β : ℝ =>
          (P_sum W_fn N ((c : ℝ) / (2 * (r : ℝ)) + β) ^ 2 -
              M_arc_fn W_fn N ((2 * r) / Nat.gcd c (2 * r)) β ^ 2) *
            e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) *
            S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β))
          (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume +
        intervalIntegral (fun β : ℝ =>
          (P_sum W_fn N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 -
              M_arc_fn W_fn N ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2) *
            e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β)) *
            S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β))
          (-arcRad M R₀ r) (arcRad M R₀ r) MeasureTheory.volume := by
      rw [← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr (fun β _ => by ring)
      · have hP : Continuous (fun β : ℝ => P_sum W_fn N ((c : ℝ) / (2 * (r : ℝ)) + β)) :=
          (P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)
        have hM : Continuous (fun β : ℝ => M_arc_fn W_fn N ((2 * r) / Nat.gcd c (2 * r)) β) :=
          M_arc_continuous W_fn N ((2 * r) / Nat.gcd c (2 * r))
        have hE : Continuous (fun β : ℝ => e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β))) :=
          e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))
        have hS : Continuous (fun β : ℝ => S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β)) :=
          (S_phi_continuous phi_fn M).comp (continuous_const.add (continuous_const.mul continuous_id))
        exact ((((hP.pow 2).sub (hM.pow 2)).mul hE).mul hS).intervalIntegrable _ _
      · have hP : Continuous (fun β : ℝ => P_sum W_fn N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β)) :=
          (P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)
        have hM : Continuous (fun β : ℝ => M_arc_fn W_fn N ((2 * r) / Nat.gcd (c + r) (2 * r)) β) :=
          M_arc_continuous W_fn N ((2 * r) / Nat.gcd (c + r) (2 * r))
        have hE : Continuous (fun β : ℝ => e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) :=
          e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))
        have hS : Continuous (fun β : ℝ => S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β)) :=
          (S_phi_continuous phi_fn M).comp (continuous_const.add (continuous_const.mul continuous_id))
        exact ((((hP.pow 2).sub (hM.pow 2)).mul hE).mul hS).intervalIntegrable _ _
    rw [hadd]
    exact (norm_add_le _ _).trans (add_le_add hs0 hs1)
  have hmap : Finset.sum (arcIndex R₀) (fun x => termQA C_pois N M R₀ (arcRed x)) ≤
      Finset.sum (Finset.Icc 1 (2 * R₀)) (fun q =>
        Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) (fun a =>
          termQA C_pois N M R₀ (q, a))) := by
    have h1 : Finset.sum (arcIndex R₀) (fun x => termQA C_pois N M R₀ (arcRed x)) ≤
        Finset.sum qaSet (termQA C_pois N M R₀) := by
      rw [← Finset.sum_image (fun x hx y hy h => arcRed_injOn hx hy h)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro p hp
        rw [Finset.mem_image] at hp
        rcases hp with ⟨x, hx, rfl⟩
        have hrp := arcRed_props hx
        dsimp only [qaSet]
        rw [Finset.mem_biUnion]
        refine ⟨(arcRed x).1, Finset.mem_Icc.mpr ⟨hrp.1, hrp.2.1⟩, ?_⟩
        rw [Finset.mem_image]
        exact ⟨(arcRed x).2, Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hrp.2.2.1, hrp.2.2.2.1⟩, hrp.2.2.2.2.1⟩, rfl⟩
      · intro p _ _
        unfold termQA
        have hrad0 : 0 ≤ radQ M R₀ p.1 := by unfold radQ; positivity
        refine mul_nonneg (by positivity) ?_
        exact intervalIntegral.integral_nonneg (by linarith)
          (fun β _ => div_nonneg (by unfold errQ; positivity) (sq_nonneg _))
    have hqa_eq : Finset.sum qaSet (termQA C_pois N M R₀) =
        Finset.sum (Finset.Icc 1 (2 * R₀)) (fun q =>
          Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) (fun a =>
            termQA C_pois N M R₀ (q, a))) := by
      dsimp only [qaSet]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [Finset.sum_image]
        intro a₁ _ a₂ _ h; injection h
      · intro q₁ _ q₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        simp only [Finset.mem_image] at hz₁ hz₂
        rcases hz₁ with ⟨_, _, rfl⟩; rcases hz₂ with ⟨_, _, h⟩
        injection h with hq' _; exact hne hq'.symm
    exact h1.trans hqa_eq.le
  have hsum_q :
      Finset.sum (Finset.Icc 1 (2 * R₀)) (fun q =>
        Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) (fun a =>
          termQA C_pois N M R₀ (q, a))) ≤
      5 * Real.sqrt 2 * C_pois * C_gal *
          ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ)) *
          Finset.sum (Finset.Icc 1 (2 * R₀)) (fun q => Real.sqrt (q : ℝ)) +
      10 * Real.sqrt 2 * C_pois * Real.sqrt C_gal *
          ((N : ℝ) * Real.log (N : ℝ)) *
          Finset.sum (Finset.Icc 1 (2 * R₀)) (fun q => 1 / Real.sqrt (Nat.totient q : ℝ)) := by
    calc Finset.sum (Finset.Icc 1 (2 * R₀)) (fun q =>
            Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) (fun a =>
              termQA C_pois N M R₀ (q, a)))
        ≤ Finset.sum (Finset.Icc 1 (2 * R₀)) (fun q =>
            5 * Real.sqrt 2 * C_pois * C_gal * (Real.sqrt (q : ℝ) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ)) +
            10 * Real.sqrt 2 * C_pois * Real.sqrt C_gal * ((N : ℝ) * Real.log (N : ℝ) / Real.sqrt (Nat.totient q : ℝ))) := by
          refine Finset.sum_le_sum (fun q hq => ?_)
          rw [Finset.mem_Icc] at hq
          exact per_q_replacement_bound hCpois hCgal hN2 hR₀ h10 hMN hq.1 hq.2
            (fun Δ h1 h2 => hGalN q Δ hq.1 hq.2 h1 h2)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl (fun q _ => by ring)
  have hsqrt_sum := sum_sqrt_le (2 * R₀)
  have htot_sum := sum_inv_sqrt_totient_le (2 * R₀)
  have h2R_sqrt : ((2 * R₀ : ℕ) : ℝ) * Real.sqrt ((2 * R₀ : ℕ) : ℝ) =
      2 * Real.sqrt 2 * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ)) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num)]
    ring
  have h2R_34 : ((2 * R₀ : ℕ) : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 * (R₀ : ℝ) ^ ((3 : ℝ) / 4) := by
    push_cast
    rw [Real.mul_rpow (by norm_num) hR₀pos.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hR₀pos.le _)
    have h1 : (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    simpa using h1
  have hsqrt2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by
    calc Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := by norm_num
  have hterm1 :
      5 * Real.sqrt 2 * C_pois * C_gal * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ)) *
          Finset.sum (Finset.Icc 1 (2 * R₀)) (fun q => Real.sqrt (q : ℝ)) ≤
      40 * C_pois * C_gal * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt_sum
      (by positivity : 0 ≤ 5 * Real.sqrt 2 * C_pois * C_gal * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ)))
    rw [h2R_sqrt] at h1
    have heq : 5 * Real.sqrt 2 * C_pois * C_gal * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ)) *
          (2 * Real.sqrt 2 * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ))) =
        20 * C_pois * C_gal * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) := by
      calc 5 * Real.sqrt 2 * C_pois * C_gal * ((N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ)) *
              (2 * Real.sqrt 2 * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ)))
          = 10 * (Real.sqrt 2 * Real.sqrt 2) * C_pois * C_gal *
              ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) := by ring
        _ = 20 * C_pois * C_gal * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) := by
            rw [hsqrt2_sq]; ring
    rw [heq] at h1
    have hnn : 0 ≤ C_pois * C_gal * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) := by
      positivity
    have h20 : 20 * C_pois * C_gal * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) =
        20 * (C_pois * C_gal * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ)) := by ring
    have h40 : 40 * C_pois * C_gal * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ) =
        40 * (C_pois * C_gal * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ)) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 / (M : ℝ)) := by ring
    linarith
  have hterm2 :
      10 * Real.sqrt 2 * C_pois * Real.sqrt C_gal * ((N : ℝ) * Real.log (N : ℝ)) *
          Finset.sum (Finset.Icc 1 (2 * R₀)) (fun q => 1 / Real.sqrt (Nat.totient q : ℝ)) ≤
      160 * C_pois * Real.sqrt C_gal * (R₀ : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) * Real.log (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (htot_sum.trans (mul_le_mul_of_nonneg_left h2R_34 (by norm_num)))
      (by positivity : 0 ≤ 10 * Real.sqrt 2 * C_pois * Real.sqrt C_gal * ((N : ℝ) * Real.log (N : ℝ)))
    have h2 : 10 * Real.sqrt 2 * C_pois * Real.sqrt C_gal * ((N : ℝ) * Real.log (N : ℝ)) *
          (4 * (2 * (R₀ : ℝ) ^ ((3 : ℝ) / 4))) =
        (80 * Real.sqrt 2) * (C_pois * Real.sqrt C_gal * (R₀ : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) * Real.log (N : ℝ)) := by
      ring
    rw [h2] at h1
    have hnn : 0 ≤ C_pois * Real.sqrt C_gal * (R₀ : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) * Real.log (N : ℝ) := by
      positivity
    nlinarith
  exact ((htri1.trans hmap).trans hsum_q).trans (add_le_add hterm1 hterm2)

/-! ## Section 7: Final assembly and Cauchy-Schwarz positive density -/

lemma eventually_log_bounds (A B : ℝ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      B ≤ Real.log (N : ℝ) ∧
      A * (Real.log (N : ℝ)) ^ (10 : ℕ) ≤ (N : ℝ) := by
  have h1 : ∀ᶠ x : ℝ in atTop, B ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop B)
  have h2 : ∀ᶠ x : ℝ in atTop, A * (Real.log x) ^ (10 : ℕ) ≤ x := by
    have ht := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 10 one_ne_zero
    obtain ⟨X, hX⟩ := Metric.tendsto_atTop.mp ht (1 / (max A 1)) (by positivity)
    filter_upwards [eventually_ge_atTop (max X 2)] with x hx
    have hxX : X ≤ x := (le_max_left _ _).trans hx
    have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
    have hdist := hX x hxX
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      positivity)] at hdist
    simp only [one_mul, add_zero] at hdist
    have hA : A ≤ max A 1 := le_max_left _ _
    have hmpos : 0 < max A 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hmul : max A 1 * (Real.log x) ^ 10 < x := by
      have := (div_lt_div_iff₀ (by linarith : (0 : ℝ) < x) hmpos).mp hdist
      linarith
    have hlognn : 0 ≤ (Real.log x) ^ 10 := pow_nonneg (Real.log_nonneg (by linarith)) 10
    nlinarith
  have hboth := h1.and h2
  rw [Filter.eventually_atTop] at hboth
  obtain ⟨X, hX⟩ := hboth
  refine ⟨⌈max X 2⌉₊, fun N hN => ?_⟩
  have hNX : X ≤ (N : ℝ) := (le_max_left X 2).trans ((Nat.le_ceil _).trans (by exact_mod_cast hN))
  exact hX (N : ℝ) hNX

lemma cauchy_schwarz_positive_density {N M : ℕ} {c₀ C₁ C₂ : ℝ}
    (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hMpos : 0 < M) (hNpos : 0 < N)
    (h2M2 : 2 * M ^ 2 < N)
    (hsum_lower : (c₀ / 2) * ((M : ℝ) * (N : ℝ)) ≤
      Finset.sum (Finset.Icc 1 M) (fun m =>
        phi_fn ((m : ℝ) / (M : ℝ)) * R_W_fn W_fn N (N - 2 * m ^ 2)))
    (S : ℕ → ℝ)
    (hS_bound : ∀ m ∈ Finset.Icc 1 M, 0 ≤ S m ∧ R_W_fn W_fn N (N - 2 * m ^ 2) ≤ C₁ * (N : ℝ) * S m)
    (hS_L2 : Finset.sum (Finset.Icc 1 M) (fun m => S m ^ 2) ≤ C₂ * (M : ℝ)) :
    let _ := Classical.propDecidable
    (c₀ ^ 2 / (4 * C₁ ^ 2 * C₂)) * (M : ℝ) ≤
      (((Finset.Icc 1 M).filter (fun m =>
        ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * m ^ 2)).card : ℝ) := by
  classical
  set Good : Finset ℕ := (Finset.Icc 1 M).filter (fun m =>
    ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * m ^ 2)
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  have hRW_zero_outside : ∀ m ∈ Finset.Icc 1 M, m ∉ Good → R_W_fn W_fn N (N - 2 * m ^ 2) = 0 := by
    intro m hm hnot
    unfold R_W_fn
    refine Finset.sum_eq_zero (fun p hp => ?_)
    rw [Finset.mem_range] at hp
    unfold θw
    split_ifs with hp1 hp2
    · exfalso
      apply hnot
      rw [Finset.mem_filter]
      refine ⟨hm, p, N - 2 * m ^ 2 - p, hp1, hp2, ?_⟩
      have hm2 : 2 * m ^ 2 < N := by
        have := Nat.pow_le_pow_left (Finset.mem_Icc.mp hm).2 2
        omega
      omega
    · ring
    · ring
    · ring
  have hsum_good : (c₀ / 2) * ((M : ℝ) * (N : ℝ)) ≤
      (C₁ * (N : ℝ)) * Finset.sum Good S := by
    have h1 : Finset.sum (Finset.Icc 1 M) (fun m =>
          phi_fn ((m : ℝ) / (M : ℝ)) * R_W_fn W_fn N (N - 2 * m ^ 2)) =
        Finset.sum Good (fun m =>
          phi_fn ((m : ℝ) / (M : ℝ)) * R_W_fn W_fn N (N - 2 * m ^ 2)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) (fun m hm hnot => ?_)
      rw [hRW_zero_outside m hm hnot, mul_zero]
    rw [h1] at hsum_lower
    have h2 : Finset.sum Good (fun m =>
          phi_fn ((m : ℝ) / (M : ℝ)) * R_W_fn W_fn N (N - 2 * m ^ 2)) ≤
        Finset.sum Good (fun m => C₁ * (N : ℝ) * S m) := by
      refine Finset.sum_le_sum (fun m hm => ?_)
      have hmIcc : m ∈ Finset.Icc 1 M := (Finset.mem_filter.mp hm).1
      have hRW_nn : 0 ≤ R_W_fn W_fn N (N - 2 * m ^ 2) := by
        unfold R_W_fn
        refine Finset.sum_nonneg (fun p _ => ?_)
        have hθ : ∀ k, 0 ≤ θw k := fun k => by
          unfold θw; split_ifs with hk
          · exact Real.log_nonneg (by exact_mod_cast hk.one_lt.le)
          · exact le_rfl
        exact mul_nonneg (mul_nonneg (W_fn_nonneg _) (hθ _)) (mul_nonneg (W_fn_nonneg _) (hθ _))
      have hphi1 : phi_fn ((m : ℝ) / (M : ℝ)) ≤ 1 := phi_fn_le_one _
      calc phi_fn ((m : ℝ) / (M : ℝ)) * R_W_fn W_fn N (N - 2 * m ^ 2)
          ≤ 1 * R_W_fn W_fn N (N - 2 * m ^ 2) := mul_le_mul_of_nonneg_right hphi1 hRW_nn
        _ = R_W_fn W_fn N (N - 2 * m ^ 2) := one_mul _
        _ ≤ C₁ * (N : ℝ) * S m := (hS_bound m hmIcc).2
    rw [← Finset.mul_sum] at h2
    exact hsum_lower.trans h2
  have hS_lower : (c₀ / (2 * C₁)) * (M : ℝ) ≤ Finset.sum Good S := by
    have hCN : 0 < C₁ * (N : ℝ) := mul_pos hC₁ hNposR
    have h1 : ((c₀ / (2 * C₁)) * (M : ℝ)) * (C₁ * (N : ℝ)) = (c₀ / 2) * ((M : ℝ) * (N : ℝ)) := by
      field_simp [hC₁.ne']
    nlinarith
  have hCS : (Finset.sum Good S) ^ 2 ≤ (Good.card : ℝ) * Finset.sum Good (fun m => S m ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Good (fun _ => (1 : ℝ)) S
    simpa using h
  have hS_sq_good : Finset.sum Good (fun m => S m ^ 2) ≤ C₂ * (M : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)).trans hS_L2
  have hsq_le : ((c₀ / (2 * C₁)) * (M : ℝ)) ^ 2 ≤ (Good.card : ℝ) * (C₂ * (M : ℝ)) :=
    (pow_le_pow_left₀ (by positivity) hS_lower 2).trans
      (hCS.trans (mul_le_mul_of_nonneg_left hS_sq_good (Nat.cast_nonneg _)))
  have hfinal : (c₀ ^ 2 / (4 * C₁ ^ 2 * C₂)) * (M : ℝ) * (C₂ * (M : ℝ)) =
      ((c₀ / (2 * C₁)) * (M : ℝ)) ^ 2 := by
    field_simp [hC₁.ne', hC₂.ne']
    ring
  have hC₂M : 0 < C₂ * (M : ℝ) := mul_pos hC₂ hMposR
  nlinarith

/-- Decomposition of `∫₀¹ P^2 S_φ e(-Nα)` into major-arc main term, replacement error, and minor-arc error. -/
lemma circle_split_into_three {N M R₀ : ℕ} (hR₀ : 1 ≤ R₀) (h10 : 10 * R₀ ≤ M) :
    intervalIntegral (fun α : ℝ =>
      P_sum W_fn N α ^ 2 * S_phi_fn phi_fn M (2 * α) * e (-(N : ℝ) * α))
      0 1 MeasureTheory.volume =
    (Finset.sum (Finset.Icc 1 R₀) (fun r =>
      Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) (fun c =>
        let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
        let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
        let rad : ℝ := arcRad M R₀ r
        intervalIntegral (fun β : ℝ =>
          (M_arc_fn W_fn N q₁ β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            M_arc_fn W_fn N q₂ β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
            S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β))
          (-rad) rad MeasureTheory.volume))) +
    (Finset.sum (Finset.Icc 1 R₀) (fun r =>
      Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) (fun c =>
        let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
        let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
        let rad : ℝ := arcRad M R₀ r
        intervalIntegral (fun β : ℝ =>
          ((P_sum W_fn N ((c : ℝ) / (2 * (r : ℝ)) + β) ^ 2 - M_arc_fn W_fn N q₁ β ^ 2) *
              e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            (P_sum W_fn N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 - M_arc_fn W_fn N q₂ β ^ 2) *
              e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
            S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β))
          (-rad) rad MeasureTheory.volume))) +
    ∫ α in (Set.Icc ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2)) ((R₀ : ℝ) / (4 * (M : ℝ) ^ 2) + 1) \
      ⋃ x ∈ arcIndex R₀, arcSet M R₀ x.1 x.2.1 x.2.2),
      P_sum W_fn N α ^ 2 * S_phi_fn phi_fn M (2 * α) * e (-(N : ℝ) * α) := by
  let F : ℝ → ℂ := fun α => P_sum W_fn N α ^ 2 * S_phi_fn phi_fn M (2 * α) * e (-(N : ℝ) * α)
  have hFcont : Continuous F :=
    (((P_sum_continuous W_fn N).pow 2).mul
      ((S_phi_continuous phi_fn M).comp (continuous_const.mul continuous_id))).mul
      (e_continuous.comp (continuous_const.mul continuous_id))
  have hFper : Function.Periodic F 1 := by
    intro α
    dsimp only [F]
    rw [P_sum_periodic W_fn N α]
    have h2 : 2 * (α + 1) = (2 * α + 1) + 1 := by ring
    rw [h2, S_phi_periodic phi_fn M (2 * α + 1), S_phi_periodic phi_fn M (2 * α)]
    have he : -(N : ℝ) * (α + 1) = -(N : ℝ) * α + ((-(N : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [he, e_add_int (-(N : ℝ) * α) (-(N : ℤ))]
  have hsplit := major_minor_integral_split hR₀ h10 F hFcont hFper
  dsimp only at hsplit
  rw [hsplit]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have hrad_cont1 : Continuous (fun β : ℝ =>
      (M_arc_fn W_fn N ((2 * r) / Nat.gcd c (2 * r)) β ^ 2 *
          e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
        M_arc_fn W_fn N ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2 *
          e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
        S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β)) := by
    have hM1 := M_arc_continuous W_fn N ((2 * r) / Nat.gcd c (2 * r))
    have hM2 := M_arc_continuous W_fn N ((2 * r) / Nat.gcd (c + r) (2 * r))
    have hE1 : Continuous (fun β : ℝ => e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β))) :=
      e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))
    have hE2 : Continuous (fun β : ℝ => e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) :=
      e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))
    have hS : Continuous (fun β : ℝ => S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β)) :=
      (S_phi_continuous phi_fn M).comp (continuous_const.add (continuous_const.mul continuous_id))
    exact (((hM1.pow 2).mul hE1).add ((hM2.pow 2).mul hE2)).mul hS
  have hrad_cont2 : Continuous (fun β : ℝ =>
      ((P_sum W_fn N ((c : ℝ) / (2 * (r : ℝ)) + β) ^ 2 -
          M_arc_fn W_fn N ((2 * r) / Nat.gcd c (2 * r)) β ^ 2) *
          e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
        (P_sum W_fn N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) ^ 2 -
          M_arc_fn W_fn N ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2) *
          e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
        S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β)) := by
    have hP1 : Continuous (fun β : ℝ => P_sum W_fn N ((c : ℝ) / (2 * (r : ℝ)) + β)) :=
      (P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)
    have hP2 : Continuous (fun β : ℝ => P_sum W_fn N (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β)) :=
      (P_sum_continuous W_fn N).comp (continuous_const.add continuous_id)
    have hM1 := M_arc_continuous W_fn N ((2 * r) / Nat.gcd c (2 * r))
    have hM2 := M_arc_continuous W_fn N ((2 * r) / Nat.gcd (c + r) (2 * r))
    have hE1 : Continuous (fun β : ℝ => e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β))) :=
      e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))
    have hE2 : Continuous (fun β : ℝ => e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) :=
      e_continuous.comp (continuous_const.mul (continuous_const.add continuous_id))
    have hS : Continuous (fun β : ℝ => S_phi_fn phi_fn M ((c : ℝ) / (r : ℝ) + 2 * β)) :=
      (S_phi_continuous phi_fn M).comp (continuous_const.add (continuous_const.mul continuous_id))
    exact ((((hP1.pow 2).sub (hM1.pow 2)).mul hE1).add (((hP2.pow 2).sub (hM2.pow 2)).mul hE2)).mul hS
  rw [← intervalIntegral.integral_add (hrad_cont1.intervalIntegrable _ _)
    (hrad_cont2.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr (fun β _ => ?_)
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hr).1
  have h2_0 : 2 * ((c : ℝ) / (2 * (r : ℝ)) + β) = (c : ℝ) / (r : ℝ) + 2 * β := by
    field_simp [hrpos.ne']
  have h2_1 : 2 * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) = ((c : ℝ) / (r : ℝ) + 2 * β) + 1 := by
    field_simp [hrpos.ne']; ring
  dsimp only [F]
  rw [h2_0, h2_1, S_phi_periodic phi_fn M]
  ring

lemma minor_err_estimate {C_pois c₀ A₀ L : ℝ} {N M R₀ : ℕ} {x : ℂ}
    (hCpois : 0 < C_pois) (hc₀ : 0 < c₀) (hA₀pos : 0 < A₀) (hlog_pos : 0 < L)
    (hNpos : (0 : ℝ) < (N : ℝ))
    (hA₀_minor : 4 * C_pois / Real.sqrt A₀ ≤ c₀ / 16)
    (hR₀_lo : A₀ * L ^ 2 ≤ (R₀ : ℝ))
    (hLbig : (64 * C_pois / c₀) ^ 4 ≤ L)
    (hM_ge_half52 : (1 / 2 : ℝ) * (L ^ 2 * Real.sqrt L) ≤ (M : ℝ))
    (hM_bound : ‖x‖ ≤
      C_pois * (2 * (M : ℝ) / Real.sqrt (R₀ : ℝ) + Real.sqrt (M : ℝ)) * (2 * (N : ℝ) * L)) :
    ‖x‖ ≤ (c₀ / 4) * ((M : ℝ) * (N : ℝ)) := by
  have h1 : 2 * (M : ℝ) / Real.sqrt (R₀ : ℝ) ≤ 2 * (M : ℝ) / (Real.sqrt A₀ * L) := by
    have hsq : Real.sqrt A₀ * L ≤ Real.sqrt (R₀ : ℝ) := by
      rw [← Real.sqrt_sq hlog_pos.le, ← Real.sqrt_mul hA₀pos.le]
      exact Real.sqrt_le_sqrt hR₀_lo
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
  have h2 : C_pois * (2 * (M : ℝ) / Real.sqrt (R₀ : ℝ)) * (2 * (N : ℝ) * L) ≤
      (c₀ / 8) * ((M : ℝ) * (N : ℝ)) := by
    calc C_pois * (2 * (M : ℝ) / Real.sqrt (R₀ : ℝ)) * (2 * (N : ℝ) * L)
        ≤ C_pois * (2 * (M : ℝ) / (Real.sqrt A₀ * L)) * (2 * (N : ℝ) * L) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hCpois.le) (by positivity)
      _ = (4 * C_pois / Real.sqrt A₀) * ((M : ℝ) * (N : ℝ)) := by
          field_simp [hlog_pos.ne', (Real.sqrt_pos.mpr hA₀pos).ne']; ring
      _ ≤ (c₀ / 16) * ((M : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hA₀_minor (by positivity)
      _ ≤ (c₀ / 8) * ((M : ℝ) * (N : ℝ)) := by
          have hMNnn : (0 : ℝ) ≤ (M : ℝ) * (N : ℝ) := by positivity
          nlinarith only [hc₀, hMNnn]
  have h3 : C_pois * Real.sqrt (M : ℝ) * (2 * (N : ℝ) * L) ≤ (c₀ / 8) * ((M : ℝ) * (N : ℝ)) := by
    have hL14 : 64 * C_pois / c₀ ≤ L ^ (1 / 4 : ℝ) := by
      have h1' := Real.rpow_le_rpow (by positivity) hLbig (by norm_num : (0 : ℝ) ≤ 1 / 4)
      have h2' : ((64 * C_pois / c₀) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 64 * C_pois / c₀ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rwa [h2'] at h1'
    have hsqrtM : (16 * C_pois / c₀) * L ≤ Real.sqrt (M : ℝ) := by
      have hsq : ((16 * C_pois / c₀) * L) ^ 2 ≤ (M : ℝ) := by
        have h1' : (64 * C_pois / c₀) ^ 2 ≤ Real.sqrt L := by
          have h2' := pow_le_pow_left₀ (by positivity) hL14 2
          have h3' : (L ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt L := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le, Real.sqrt_eq_rpow]
            norm_num
          rwa [h3'] at h2'
        have h2' : (16 * C_pois / c₀) ^ 2 ≤ (1 / 2 : ℝ) * Real.sqrt L := by
          have heq : (16 * C_pois / c₀) ^ 2 = (1 / 16 : ℝ) * (64 * C_pois / c₀) ^ 2 := by ring
          have hsqnn : 0 ≤ (64 * C_pois / c₀) ^ 2 := sq_nonneg _
          nlinarith only [heq, h1', hsqnn]
        calc ((16 * C_pois / c₀) * L) ^ 2
            = (16 * C_pois / c₀) ^ 2 * L ^ 2 := by ring
          _ ≤ ((1 / 2 : ℝ) * Real.sqrt L) * L ^ 2 :=
              mul_le_mul_of_nonneg_right h2' (sq_nonneg _)
          _ = (1 / 2 : ℝ) * (L ^ 2 * Real.sqrt L) := by ring
          _ ≤ (M : ℝ) := hM_ge_half52
      exact Real.le_sqrt_of_sq_le hsq
    have hMsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg M)
    have hstep : 2 * C_pois * L * Real.sqrt (M : ℝ) ≤ (c₀ / 8) * (M : ℝ) := by
      have h1' := mul_le_mul_of_nonneg_right hsqrtM (Real.sqrt_nonneg (M : ℝ))
      rw [hMsq] at h1'
      have h2' : (16 * C_pois / c₀) * L * Real.sqrt (M : ℝ) * (c₀ / 8) =
          2 * C_pois * L * Real.sqrt (M : ℝ) := by field_simp [hc₀.ne']; ring
      have h3' := mul_le_mul_of_nonneg_right h1' (by positivity : 0 ≤ c₀ / 8)
      linarith only [h2', h3']
    calc C_pois * Real.sqrt (M : ℝ) * (2 * (N : ℝ) * L)
        = (2 * C_pois * L * Real.sqrt (M : ℝ)) * (N : ℝ) := by ring
      _ ≤ ((c₀ / 8) * (M : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_right hstep hNpos.le
      _ = (c₀ / 8) * ((M : ℝ) * (N : ℝ)) := by ring
  calc ‖x‖
      ≤ C_pois * (2 * (M : ℝ) / Real.sqrt (R₀ : ℝ) + Real.sqrt (M : ℝ)) * (2 * (N : ℝ) * L) := hM_bound
    _ = C_pois * (2 * (M : ℝ) / Real.sqrt (R₀ : ℝ)) * (2 * (N : ℝ) * L) +
          C_pois * Real.sqrt (M : ℝ) * (2 * (N : ℝ) * L) := by ring
    _ ≤ (c₀ / 8) * ((M : ℝ) * (N : ℝ)) + (c₀ / 8) * ((M : ℝ) * (N : ℝ)) := add_le_add h2 h3
    _ = (c₀ / 4) * ((M : ℝ) * (N : ℝ)) := by ring

lemma repl_err_estimate {C_pois C_gal c₀ A₀ K_quad K_cross C₀ L : ℝ} {N M R₀ : ℕ} {y : ℂ}
    (hCpois : 0 < C_pois) (hCgal : 0 < C_gal) (hc₀ : 0 < c₀) (hA₀pos : 0 < A₀)
    (hC₀pos : 0 < C₀) (hlog_pos : 0 < L) (hNpos : (0 : ℝ) < (N : ℝ)) (hM_pos_nat : 0 < M)
    (hKq_def : K_quad = 40 * C_pois * C_gal * ((2 * A₀) * Real.sqrt (2 * A₀)))
    (hKc_def : K_cross = 160 * C_pois * Real.sqrt C_gal * (2 * A₀) ^ ((3 : ℝ) / 4))
    (hC₀_quad : Real.sqrt (64 * K_quad / c₀) ≤ C₀)
    (hC₀_cross : 32 * K_cross / c₀ ≤ C₀)
    (hR₀_hi : (R₀ : ℝ) ≤ 2 * A₀ * L ^ 2)
    (hM_real_lo : (1 / 2 : ℝ) * C₀ * L ^ ((5 : ℝ) / 2) ≤ (M : ℝ))
    (hR : ‖y‖ ≤
      40 * C_pois * C_gal * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ)) * (N : ℝ) * L ^ 2 / (M : ℝ) +
      160 * C_pois * Real.sqrt C_gal * (R₀ : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) * L) :
    ‖y‖ ≤ (c₀ / 4) * ((M : ℝ) * (N : ℝ)) := by
  have hKq_nn : 0 ≤ K_quad := by rw [hKq_def]; positivity
  have hKc_nn : 0 ≤ K_cross := by rw [hKc_def]; positivity
  have hterm1 :
      40 * C_pois * C_gal * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ)) * (N : ℝ) * L ^ 2 / (M : ℝ) ≤
      (c₀ / 8) * ((M : ℝ) * (N : ℝ)) := by
    have hR32 : (R₀ : ℝ) * Real.sqrt (R₀ : ℝ) ≤ (2 * A₀ * Real.sqrt (2 * A₀)) * L ^ 3 := by
      have hsq : Real.sqrt (R₀ : ℝ) ≤ Real.sqrt (2 * A₀) * L := by
        rw [← Real.sqrt_sq hlog_pos.le, ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hR₀_hi
      calc (R₀ : ℝ) * Real.sqrt (R₀ : ℝ)
          ≤ (2 * A₀ * L ^ 2) * (Real.sqrt (2 * A₀) * L) :=
            mul_le_mul hR₀_hi hsq (Real.sqrt_nonneg _) (by positivity)
        _ = (2 * A₀ * Real.sqrt (2 * A₀)) * L ^ 3 := by ring
    have hM2_lo : (1 / 4 : ℝ) * C₀ ^ 2 * L ^ 5 ≤ (M : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hM_real_lo 2
      have h2 : ((1 / 2 : ℝ) * C₀ * L ^ ((5 : ℝ) / 2)) ^ 2 = (1 / 4 : ℝ) * C₀ ^ 2 * L ^ 5 := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast (L ^ ((5 : ℝ) / 2)) 2, ← Real.rpow_mul hlog_pos.le]
        norm_num
      rwa [h2] at h1
    have hK_le : 4 * K_quad / C₀ ^ 2 ≤ c₀ / 8 := by
      have h2 : 64 * K_quad / c₀ ≤ C₀ ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hC₀_quad 2
        rwa [Real.sq_sqrt (by positivity)] at this
      rw [div_le_iff₀ (pow_pos hC₀pos 2)]
      have h3 : 4 * K_quad = (c₀ / 8) * (32 * K_quad / c₀) := by field_simp [hc₀.ne']; ring
      have h4 : 32 * K_quad / c₀ ≤ C₀ ^ 2 :=
        (div_le_div_of_nonneg_right (by linarith only [hKq_nn]) hc₀.le).trans h2
      rw [h3]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos_nat
    rw [div_le_iff₀ hMposR]
    calc 40 * C_pois * C_gal * ((R₀ : ℝ) * Real.sqrt (R₀ : ℝ)) * (N : ℝ) * L ^ 2
        ≤ 40 * C_pois * C_gal * ((2 * A₀ * Real.sqrt (2 * A₀)) * L ^ 3) * (N : ℝ) * L ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hR32 (by positivity)) hNpos.le) (sq_nonneg L)
      _ = K_quad * (L ^ 5 * (N : ℝ)) := by rw [hKq_def]; ring
      _ = (4 * K_quad / C₀ ^ 2) * ((1 / 4 : ℝ) * C₀ ^ 2 * L ^ 5) * (N : ℝ) := by
          field_simp [hC₀pos.ne']
      _ ≤ (c₀ / 8) * (M : ℝ) ^ 2 * (N : ℝ) := by
          have h1 := mul_le_mul hK_le hM2_lo (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h1 hNpos.le
      _ = (c₀ / 8) * ((M : ℝ) * (N : ℝ)) * (M : ℝ) := by ring
  have hterm2 :
      160 * C_pois * Real.sqrt C_gal * (R₀ : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) * L ≤
      (c₀ / 8) * ((M : ℝ) * (N : ℝ)) := by
    have hR34 : (R₀ : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 * A₀) ^ ((3 : ℝ) / 4) * L ^ ((3 : ℝ) / 2) := by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg R₀) hR₀_hi (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rw [Real.mul_rpow (by positivity) (sq_nonneg L)] at h1
      have h2 : (L ^ (2 : ℕ)) ^ ((3 : ℝ) / 4) = L ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hlog_pos.le]
        norm_num
      rwa [h2] at h1
    have hL32 : L ^ ((3 : ℝ) / 2) * L = L ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_add_one hlog_pos.ne']
      norm_num
    have hKc_le : 2 * K_cross / C₀ ≤ c₀ / 8 := by
      rw [div_le_iff₀ hC₀pos]
      have h2 : 2 * K_cross = (c₀ / 8) * (16 * K_cross / c₀) := by field_simp [hc₀.ne']; ring
      have h3 : 16 * K_cross / c₀ ≤ C₀ :=
        (div_le_div_of_nonneg_right (by linarith only [hKc_nn]) hc₀.le).trans hC₀_cross
      rw [h2]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    calc 160 * C_pois * Real.sqrt C_gal * (R₀ : ℝ) ^ ((3 : ℝ) / 4) * (N : ℝ) * L
        ≤ 160 * C_pois * Real.sqrt C_gal * ((2 * A₀) ^ ((3 : ℝ) / 4) * L ^ ((3 : ℝ) / 2)) * (N : ℝ) * L :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hR34 (by positivity)) hNpos.le) hlog_pos.le
      _ = K_cross * (L ^ ((3 : ℝ) / 2) * L) * (N : ℝ) := by rw [hKc_def]; ring
      _ = K_cross * L ^ ((5 : ℝ) / 2) * (N : ℝ) := by rw [hL32]
      _ = (2 * K_cross / C₀) * ((1 / 2 : ℝ) * C₀ * L ^ ((5 : ℝ) / 2)) * (N : ℝ) := by
          field_simp [hC₀pos.ne']
      _ ≤ (c₀ / 8) * (M : ℝ) * (N : ℝ) := by
          have h1 := mul_le_mul hKc_le hM_real_lo (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h1 hNpos.le
      _ = (c₀ / 8) * ((M : ℝ) * (N : ℝ)) := by ring
  linarith only [hR, hterm1, hterm2]

lemma combine_three_terms {a b c : ℂ} {c₀ MN : ℝ}
    (ha : c₀ * MN ≤ a.re)
    (hb : ‖b‖ ≤ (c₀ / 4) * MN)
    (hc : ‖c‖ ≤ (c₀ / 4) * MN) :
    (c₀ / 2) * MN ≤ (a + b + c).re := by
  simp only [Complex.add_re]
  have hRe_b : -(‖b‖) ≤ b.re := neg_le.mp (le_trans (neg_le_abs _) (Complex.abs_re_le_norm b))
  have hRe_c : -(‖c‖) ≤ c.re := neg_le.mp (le_trans (neg_le_abs _) (Complex.abs_re_le_norm c))
  linarith only [ha, hb, hc, hRe_b, hRe_c]

lemma q_pow4_le_N {A₀ A_pow L : ℝ} {N R₀ q : ℕ}
    (hA₀pos : 0 < A₀) (hlog100 : 100 ≤ L)
    (hR₀_hi : (R₀ : ℝ) ≤ 2 * A₀ * L ^ 2)
    (hApow_right : (4 * A₀ + 1) ^ 4 + 1 ≤ A_pow)
    (hpow_le : A_pow * L ^ (10 : ℕ) ≤ (N : ℝ))
    (hq2 : q ≤ 2 * R₀) :
    q ^ 4 ≤ N := by
  have hlog_pos : 0 < L := by linarith only [hlog100]
  have h1 : (q : ℝ) ^ 4 ≤ (N : ℝ) := by
    have hqle : (q : ℝ) ≤ 4 * A₀ * L ^ 2 := by
      have hq2r : (q : ℝ) ≤ 2 * (R₀ : ℝ) := by exact_mod_cast hq2
      linarith only [hq2r, hR₀_hi]
    have hpow1 : (q : ℝ) ^ 4 ≤ (4 * A₀ * L ^ 2) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg q) hqle 4
    have hpow2 : (4 * A₀ * L ^ 2) ^ 4 = (4 * A₀) ^ 4 * L ^ (8 : ℕ) := by ring
    have hL8_le : L ^ (8 : ℕ) ≤ L ^ (10 : ℕ) := by
      have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hlog100]
      calc L ^ 8 = L ^ 8 * 1 := (mul_one _).symm
        _ ≤ L ^ 8 * L ^ 2 := mul_le_mul_of_nonneg_left hL2 (pow_nonneg hlog_pos.le 8)
        _ = L ^ 10 := by ring
    have hA4 : (4 * A₀) ^ 4 ≤ A_pow := by
      have hle : (4 * A₀) ^ 4 ≤ (4 * A₀ + 1) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hA₀pos]) 4
      linarith only [hle, hApow_right]
    have hApow_nn : 0 ≤ A_pow :=
      le_trans (pow_nonneg (by positivity : 0 ≤ 4 * A₀) 4) hA4
    calc (q : ℝ) ^ 4 ≤ (4 * A₀) ^ 4 * L ^ 8 := hpow2 ▸ hpow1
      _ ≤ A_pow * L ^ 10 := mul_le_mul hA4 hL8_le (pow_nonneg hlog_pos.le 8) hApow_nn
      _ ≤ (N : ℝ) := hpow_le
  exact Nat.cast_le (α := ℝ).mp (by rw [Nat.cast_pow]; exact h1)

/-- Main assembly parameterized by `GallagherMajorArcGrhProp`. -/
theorem main_with_gallagher (hGalProp : GallagherMajorArcGrhProp) :
    (by
      classical
      exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
        0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) →
      ∃ C₀ c₁ : ℝ, 0 < C₀ ∧ 0 < c₁ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        let M : ℕ := ⌊C₀ * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2)⌋₊;
        c₁ * (M : ℝ) ≤ (((Finset.Icc 1 M).filter (fun m =>
          ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * m ^ 2)).card : ℝ)) := by
  classical
  intro hGRH
  obtain ⟨C_pois, hCpois, hPois⟩ :=
    Conjectures.Goldbach.SingleNSmoothQuadraticPoisson phi_fn phi_fn_contDiff phi_fn_nonneg phi_fn_support
  obtain ⟨c₀, C₁, C₂, hc₀, hC₁, hC₂, N_main, hMain⟩ :=
    Conjectures.Goldbach.SingleNMajorMainAndSieveL2 W_fn phi_fn
      W_fn_contDiff W_fn_nonneg W_fn_support W_fn_half_pos
      phi_fn_contDiff phi_fn_nonneg phi_fn_support phi_fn_three_quarters_pos
  obtain ⟨C_gal, hCgal, N_gal, _hNgal16, hGal⟩ :=
    hGalProp hGRH W_fn W_fn_contDiff W_fn_nonneg W_fn_support
  set A₀ : ℝ := max 1 ((64 * C_pois / c₀) ^ 2)
  have hA₀1 : 1 ≤ A₀ := le_max_left _ _
  have hA₀pos : 0 < A₀ := by linarith only [hA₀1]
  have hA₀_minor : 4 * C_pois / Real.sqrt A₀ ≤ c₀ / 16 := by
    have h1 : (64 * C_pois / c₀) ^ 2 ≤ A₀ := le_max_right _ _
    have h2 : 64 * C_pois / c₀ ≤ Real.sqrt A₀ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 64 * C_pois / c₀)]
      exact Real.sqrt_le_sqrt h1
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hA₀pos)]
    have h3 : 4 * C_pois = (c₀ / 16) * (64 * C_pois / c₀) := by field_simp [hc₀.ne']; ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  set K_quad : ℝ := 40 * C_pois * C_gal * ((2 * A₀) * Real.sqrt (2 * A₀))
  set K_cross : ℝ := 160 * C_pois * Real.sqrt C_gal * (2 * A₀) ^ ((3 : ℝ) / 4)
  set C₀ : ℝ := max 1 (max (Real.sqrt (64 * K_quad / c₀)) (32 * K_cross / c₀))
  have hC₀1 : 1 ≤ C₀ := le_max_left _ _
  have hC₀pos : 0 < C₀ := by linarith only [hC₀1]
  have hC₀_quad : Real.sqrt (64 * K_quad / c₀) ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₀_cross : 32 * K_cross / c₀ ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  set c₁ : ℝ := c₀ ^ 2 / (4 * C₁ ^ 2 * C₂)
  have hc₁pos : 0 < c₁ := by dsimp only [c₁]; positivity
  set L_min : ℝ := max 100 (max ((40 * A₀) ^ 2) (max ((64 * C_pois / c₀) ^ 4) ((2 / C₀) ^ 2)))
  set A_pow : ℝ := max (C₀ ^ 4 + 1) ((4 * A₀ + 1) ^ 4 + 1)
  have hApow_left : C₀ ^ 4 + 1 ≤ A_pow := le_max_left _ _
  have hApow_right : (4 * A₀ + 1) ^ 4 + 1 ≤ A_pow := le_max_right _ _
  obtain ⟨N_asym, hAsym⟩ := eventually_log_bounds A_pow L_min
  refine ⟨C₀, c₁, hC₀pos, hc₁pos, max (max N_main N_gal) (max N_asym 100), ?_⟩
  intro N hN hNeven
  dsimp only
  have hN_main : N_main ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN_gal : N_gal ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN_asym : N_asym ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN100 : 100 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hlog_ge, hpow_le⟩ := hAsym N hN_asym
  have hlog100 : 100 ≤ Real.log (N : ℝ) := (le_max_left _ _).trans hlog_ge
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith only [hlog100]
  set L : ℝ := Real.log (N : ℝ)
  set M : ℕ := ⌊C₀ * L ^ ((5 : ℝ) / 2)⌋₊
  set R₀ : ℕ := ⌈A₀ * L ^ 2⌉₊
  have hL_rpow52 : L ^ ((5 : ℝ) / 2) = L ^ 2 * Real.sqrt L := by
    have h1 : ((5 : ℝ) / 2) = (2 : ℝ) + (1 / 2 : ℝ) := by norm_num
    rw [h1, Real.rpow_add hlog_pos, Real.rpow_two, Real.sqrt_eq_rpow]
  have hL_sqrt_ge : 10 ≤ Real.sqrt L := by
    calc (10 : ℝ) = Real.sqrt 100 := by norm_num
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hlog100
  have hL52_ge : 1000 ≤ L ^ 2 * Real.sqrt L := by
    have hL2 : 100 ≤ L ^ 2 := by nlinarith only [hlog100]
    nlinarith only [hL2, hL_sqrt_ge]
  have hM_real_hi : (M : ℝ) ≤ C₀ * L ^ ((5 : ℝ) / 2) := Nat.floor_le (by positivity)
  have hM_real_lo : (1 / 2 : ℝ) * C₀ * L ^ ((5 : ℝ) / 2) ≤ (M : ℝ) := by
    have hlt : C₀ * L ^ ((5 : ℝ) / 2) - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hbig : 2 ≤ C₀ * L ^ ((5 : ℝ) / 2) := by
      rw [hL_rpow52]; nlinarith only [hC₀1, hL52_ge]
    linarith only [hlt, hbig]
  have hM_ge_half52 : (1 / 2 : ℝ) * (L ^ 2 * Real.sqrt L) ≤ (M : ℝ) := by
    have hlo : (1 / 2 : ℝ) * C₀ * (L ^ 2 * Real.sqrt L) ≤ (M : ℝ) := hL_rpow52 ▸ hM_real_lo
    nlinarith only [hlo, hC₀1, hL52_ge]
  have hM_ge_L2 : L ^ 2 ≤ (M : ℝ) := by
    have h1 : 5 * L ^ 2 ≤ (1 / 2 : ℝ) * (L ^ 2 * Real.sqrt L) := by
      nlinarith only [hL_sqrt_ge, sq_nonneg L]
    nlinarith only [h1, hM_ge_half52, sq_nonneg L]
  have hM_pos_nat : 0 < M :=
    Nat.cast_pos (α := ℝ).mp (by nlinarith only [hM_ge_L2, hlog100])
  have hM4_le_N : (M : ℝ) ^ 4 ≤ (N : ℝ) := by
    have h1 : (M : ℝ) ^ 4 ≤ (C₀ * L ^ ((5 : ℝ) / 2)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg M) hM_real_hi 4
    have h2 : (C₀ * L ^ ((5 : ℝ) / 2)) ^ 4 = C₀ ^ 4 * L ^ (10 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast (L ^ ((5 : ℝ) / 2)) 4, ← Real.rpow_mul hlog_pos.le]
      norm_num
    have h3 : C₀ ^ 4 ≤ A_pow := by linarith only [hApow_left]
    have h4 : C₀ ^ 4 * L ^ (10 : ℕ) ≤ A_pow * L ^ (10 : ℕ) :=
      mul_le_mul_of_nonneg_right h3 (pow_nonneg hlog_pos.le 10)
    exact (h1.trans (h2 ▸ h4)).trans hpow_le
  have hR₀_lo : A₀ * L ^ 2 ≤ (R₀ : ℝ) := Nat.le_ceil _
  have hR₀_ge_L2 : L ^ 2 ≤ (R₀ : ℝ) := by nlinarith only [hA₀1, hR₀_lo, sq_nonneg L]
  have hR₀_hi : (R₀ : ℝ) ≤ 2 * A₀ * L ^ 2 := by
    have h1 : (R₀ : ℝ) < A₀ * L ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ A₀ * L ^ 2 := by nlinarith only [hA₀1, hlog100]
    linarith only [h1, h2]
  have hR₀1 : 1 ≤ R₀ := by
    have h1 : (1 : ℝ) ≤ (R₀ : ℝ) := by nlinarith only [hA₀1, hlog100, hR₀_lo]
    exact Nat.cast_le (α := ℝ).mp (by rw [Nat.cast_one]; exact h1)
  have h10R₀_le_M : 10 * R₀ ≤ M := by
    have h40sq : (40 * A₀) ^ 2 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hlog_ge)
    have h40 : 40 * A₀ ≤ Real.sqrt L := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 40 * A₀)]
      exact Real.sqrt_le_sqrt h40sq
    have h20 : 20 * A₀ * L ^ 2 ≤ (1 / 2 : ℝ) * (L ^ 2 * Real.sqrt L) := by
      nlinarith only [h40, sq_nonneg L]
    have hreal : 10 * (R₀ : ℝ) ≤ (M : ℝ) := by
      linarith only [hR₀_hi, h20, hM_ge_half52]
    exact Nat.cast_le (α := ℝ).mp (by rw [Nat.cast_mul, Nat.cast_ofNat]; exact hreal)
  have h2M2_lt_N : 2 * M ^ 2 < N := by
    have hM10 : (10 : ℝ) ≤ (M : ℝ) := by nlinarith only [hM_ge_L2, hlog100]
    have hM2_gt : (10 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith only [hM10]
    have hM2_le : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 4 := by nlinarith only [hM2_gt]
    have h1 : 2 * (M : ℝ) ^ 2 < (N : ℝ) := by nlinarith only [hM2_gt, hM2_le, hM4_le_N]
    exact Nat.cast_lt (α := ℝ).mp (by rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; exact h1)
  obtain ⟨hMain_lower, S, hS_bound, hS_L2⟩ :=
    hMain N M R₀ hN_main hNeven hM_ge_L2 hM4_le_N hR₀_ge_L2 h10R₀_le_M
  have hLbig : (64 * C_pois / c₀) ^ 4 ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlog_ge))
  have hMinor_le := minor_err_estimate hCpois hc₀ hA₀pos hlog_pos hNpos hA₀_minor
    hR₀_lo hLbig hM_ge_half52
    (minor_integral_bound hCpois hPois (by omega : 2 ≤ N) hR₀1 h10R₀_le_M)
  have hGalN : ∀ (q : ℕ) (Δ : ℝ), 1 ≤ q → q ≤ 2 * R₀ → 1 / (N : ℝ) ≤ Δ → Δ ≤ 1 / (2 * (q : ℝ)) →
      intervalIntegral (fun β : ℝ =>
        Finset.sum ((Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)) (fun a =>
          ‖P_sum W_fn N ((a : ℝ) / (q : ℝ) + β) - M_arc_fn W_fn N q β‖ ^ 2))
        (-Δ) Δ MeasureTheory.volume ≤
      C_gal * (q : ℝ) * Δ * (N : ℝ) * L ^ 2 := by
    intro q Δ hq1 hq2 hΔ1 hΔ2
    exact hGal N q Δ hN_gal hq1
      (q_pow4_le_N hA₀pos hlog100 hR₀_hi hApow_right hpow_le hq2) hΔ1 hΔ2
  have hRepl_le := repl_err_estimate hCpois hCgal hc₀ hA₀pos hC₀pos hlog_pos hNpos hM_pos_nat
    rfl rfl hC₀_quad hC₀_cross hR₀_hi hM_real_lo
    (major_arc_replacement_error_bound hCpois hCgal hPois (by omega) hR₀1 h10R₀_le_M hM4_le_N hGalN)
  have hsum_lower : (c₀ / 2) * ((M : ℝ) * (N : ℝ)) ≤
      Finset.sum (Finset.Icc 1 M) (fun m =>
        phi_fn ((m : ℝ) / (M : ℝ)) * R_W_fn W_fn N (N - 2 * m ^ 2)) := by
    rw [← circle_identity N M h2M2_lt_N, circle_split_into_three (N := N) hR₀1 h10R₀_le_M]
    exact combine_three_terms hMain_lower hRepl_le hMinor_le
  exact cauchy_schwarz_positive_density hc₀ hC₁ hC₂ hM_pos_nat (by omega) h2M2_lt_N
    hsum_lower S hS_bound hS_L2

end Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrhAux

theorem Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrh : (by
  classical
  exact (∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) → ∃ C₀ c₁ : ℝ, 0 < C₀ ∧ 0 < c₁ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → let M : ℕ := ⌊C₀ * (Real.log (N : ℝ)) ^ ((5 : ℝ) / 2)⌋₊; c₁ * (M : ℝ) ≤ (((Finset.Icc 1 M).filter (fun m => ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ N = p₁ + p₂ + 2 * m ^ 2)).card : ℝ)) :=
  Conjectures.Goldbach.SingleNSquareShiftFiveHalvesGrhAux.main_with_gallagher
    Conjectures.Goldbach.SingleNGallagherMajorArcGrh
