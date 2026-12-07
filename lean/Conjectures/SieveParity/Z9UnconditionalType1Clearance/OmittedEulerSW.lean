import Mathlib
import Conjectures.Goldbach.RoughFifthMass

/-!
Omitted-Euler unconditional Siegel-Walfisz bound for the Moebius function
twisted by primitive Dirichlet characters, reusing the Re(s) >= 1 strip
lower bounds and Riesz-mean Mellin inversion engine of
`Conjectures.Goldbach.CosetLograngeAp`.
-/

namespace Z9OmittedEulerSW

open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform BigOperators

noncomputable def omittedEulerFactor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ S, (1 - χ (p : ZMod q) * (p : ℂ) ^ (-s))

noncomputable def omittedMobiusCoeffs {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (n : ℕ) : ℂ :=
  if ∀ p ∈ S, ¬ p ∣ n then (ArithmeticFunction.moebius n : ℂ) * χ (n : ZMod q) else 0

noncomputable def mobiusRiesz {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (s : ℂ) : ℂ :=
  ((if χ = 1 then s - 1 else 1) /
    (OAI.LargePrimeGaps.poleRemovedL χ s * omittedEulerFactor χ S s)) / (s * (s + 1))

lemma moebius_norm_le_one (n : ℕ) : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  by_cases hsf : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
    simp

lemma omittedMobiusCoeffs_norm_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (n : ℕ) : ‖omittedMobiusCoeffs χ S n‖ ≤ 1 := by
  unfold omittedMobiusCoeffs
  split_ifs
  · rw [norm_mul]
    have h1 : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := moebius_norm_le_one n
    have h2 : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ (n : ZMod q)
    nlinarith [norm_nonneg (ArithmeticFunction.moebius n : ℂ), norm_nonneg (χ (n : ZMod q))]
  · simp

lemma omittedMobiusCoeffs_summable {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (omittedMobiusCoeffs χ S) s := by
  have h1 : LSeriesSummable (fun n : ℕ => (1 : DirichletCharacter ℂ 1) (n : ZMod 1)) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re (1 : DirichletCharacter ℂ 1) hs
  refine Summable.of_norm_bounded h1.norm (fun n => ?_)
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term]
  · simp only [LSeries.term_of_ne_zero hn, norm_div]
    have htriv : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
      have hu : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
      exact MulChar.one_apply hu
    rw [htriv, norm_one]
    exact div_le_div_of_nonneg_right (omittedMobiusCoeffs_norm_le χ S n) (norm_nonneg _)

lemma omittedMobiusCoeffs_mul_prime {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) {p : ℕ} (hp : Nat.Prime p) (hpS : p ∉ S)
    (hS : ∀ r ∈ S, Nat.Prime r) (m : ℕ) :
    omittedMobiusCoeffs χ S (p * m) =
      -χ (p : ZMod q) * omittedMobiusCoeffs χ (insert p S) m := by
  by_cases hm0 : m = 0
  · subst hm0
    simp [omittedMobiusCoeffs]
  by_cases hpm : p ∣ m
  · have hsq : ¬ Squarefree (p * m) := by
      intro hsf
      rcases hpm with ⟨k, rfl⟩
      have hpp : p * p ∣ p * (p * k) := ⟨k, by ring⟩
      have hu := hsf p hpp
      exact hp.not_isUnit hu
    have hmu : ArithmeticFunction.moebius (p * m) = 0 :=
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
    have hcond : ¬ (∀ r ∈ insert p S, ¬ r ∣ m) := by
      intro h
      exact h p (Finset.mem_insert_self p S) hpm
    unfold omittedMobiusCoeffs
    rw [if_neg hcond, mul_zero]
    split_ifs <;> simp [hmu]
  · have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
    have hcond_iff : (∀ r ∈ S, ¬ r ∣ p * m) ↔ (∀ r ∈ insert p S, ¬ r ∣ m) := by
      constructor
      · intro h r hr
        rcases Finset.mem_insert.mp hr with rfl | hrS
        · exact hpm
        · intro hrm
          exact h r hrS (dvd_mul_of_dvd_right hrm p)
      · intro h r hrS hrpm
        have hrp := hS r hrS
        rcases hrp.dvd_mul.mp hrpm with hr_dvd_p | hr_dvd_m
        · have heq : r = p := (Nat.prime_dvd_prime_iff_eq hrp hp).mp hr_dvd_p
          exact hpS (heq ▸ hrS)
        · exact h r (Finset.mem_insert_of_mem hrS) hr_dvd_m
    unfold omittedMobiusCoeffs
    by_cases hcond : ∀ r ∈ insert p S, ¬ r ∣ m
    · have hcond' : ∀ r ∈ S, ¬ r ∣ p * m := hcond_iff.mpr hcond
      rw [if_pos hcond', if_pos hcond]
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
      rw [ArithmeticFunction.moebius_apply_prime hp]
      push_cast
      rw [map_mul]
      ring
    · have hcond' : ¬ (∀ r ∈ S, ¬ r ∣ p * m) := fun h => hcond (hcond_iff.mp h)
      rw [if_neg hcond', if_neg hcond, mul_zero]

lemma LSeries_omittedMobius_insert {q : ℕ} (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) {p : ℕ} (hp : Nat.Prime p) (hpS : p ∉ S)
    (hS : ∀ r ∈ S, Nat.Prime r) {s : ℂ} (hs : 1 < s.re) :
    LSeries (omittedMobiusCoeffs χ S) s =
      (1 - χ (p : ZMod q) * (p : ℂ) ^ (-s)) * LSeries (omittedMobiusCoeffs χ (insert p S)) s := by
  have hsS : Summable (LSeries.term (omittedMobiusCoeffs χ S) s) :=
    omittedMobiusCoeffs_summable χ S hs
  have hsI : Summable (LSeries.term (omittedMobiusCoeffs χ (insert p S)) s) :=
    omittedMobiusCoeffs_summable χ (insert p S) hs
  have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hsplit : LSeries (omittedMobiusCoeffs χ S) s =
      (∑' n : ℕ, if ¬ p ∣ n then LSeries.term (omittedMobiusCoeffs χ S) s n else 0) +
      (∑' n : ℕ, if p ∣ n then LSeries.term (omittedMobiusCoeffs χ S) s n else 0) := by
    unfold LSeries
    have h1 : Summable (fun n : ℕ => if ¬ p ∣ n then LSeries.term (omittedMobiusCoeffs χ S) s n else 0) :=
      Summable.of_norm_bounded hsS.norm (fun n => by split_ifs <;> simp)
    have h2 : Summable (fun n : ℕ => if p ∣ n then LSeries.term (omittedMobiusCoeffs χ S) s n else 0) :=
      Summable.of_norm_bounded hsS.norm (fun n => by split_ifs <;> simp)
    rw [← h1.tsum_add h2]
    apply tsum_congr
    intro n
    by_cases h : p ∣ n <;> simp [h]
  have hnotdvd : (∑' n : ℕ, if ¬ p ∣ n then LSeries.term (omittedMobiusCoeffs χ S) s n else 0) =
      LSeries (omittedMobiusCoeffs χ (insert p S)) s := by
    unfold LSeries
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · by_cases hpn : p ∣ n
      · have hc : ¬ (∀ r ∈ insert p S, ¬ r ∣ n) := fun h => h p (Finset.mem_insert_self p S) hpn
        simp [hpn, LSeries.term_of_ne_zero hn, omittedMobiusCoeffs, hc]
      · simp only [hpn, not_false_eq_true, ↓reduceIte, LSeries.term_of_ne_zero hn]
        congr 1
        unfold omittedMobiusCoeffs
        have hiff : (∀ r ∈ S, ¬ r ∣ n) ↔ (∀ r ∈ insert p S, ¬ r ∣ n) := by
          simp [hpn]
        by_cases hc : ∀ r ∈ S, ¬ r ∣ n
        · rw [if_pos hc, if_pos (hiff.mp hc)]
        · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
  have hdvd : (∑' n : ℕ, if p ∣ n then LSeries.term (omittedMobiusCoeffs χ S) s n else 0) =
      -(χ (p : ZMod q) * (p : ℂ) ^ (-s)) * LSeries (omittedMobiusCoeffs χ (insert p S)) s := by
    have hinj : Function.Injective (fun m : ℕ => p * m) := mul_right_injective₀ hp.ne_zero
    have hts : (∑' n : ℕ, if p ∣ n then LSeries.term (omittedMobiusCoeffs χ S) s n else 0) =
        ∑' m : ℕ, LSeries.term (omittedMobiusCoeffs χ S) s (p * m) := by
      symm
      have heq := hinj.tsum_eq (f := fun n : ℕ => if p ∣ n then LSeries.term (omittedMobiusCoeffs χ S) s n else 0)
        (fun n hn => by
          have hpd : p ∣ n := by
            by_contra hnd
            exact hn (by simp [hnd])
          rcases hpd with ⟨m, rfl⟩
          exact ⟨m, rfl⟩)
      refine (tsum_congr (fun m => ?_)).trans heq
      simp
    rw [hts]
    unfold LSeries
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    by_cases hm : m = 0
    · subst hm; simp [LSeries.term]
    · have hpm0 : p * m ≠ 0 := mul_ne_zero hp.ne_zero hm
      rw [LSeries.term_of_ne_zero hpm0, LSeries.term_of_ne_zero hm]
      rw [omittedMobiusCoeffs_mul_prime χ S hp hpS hS m]
      have hcpow : ((p * m : ℕ) : ℂ) ^ s = (p : ℂ) ^ s * (m : ℂ) ^ s := by
        push_cast
        exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg m) s
      rw [hcpow, Complex.cpow_neg]
      have hps_ne : (p : ℂ) ^ s ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hp_ne]
        exact Complex.exp_ne_zero _
      field_simp [hps_ne]
  rw [hsplit, hnotdvd, hdvd]
  ring

lemma LSeries_omittedMobius_mul_euler {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (hS : ∀ r ∈ S, Nat.Prime r) {s : ℂ} (hs : 1 < s.re) :
    LSeries (omittedMobiusCoeffs χ S) s * omittedEulerFactor χ S s =
      LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ) * χ (n : ZMod q)) s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [omittedEulerFactor, Finset.prod_empty, mul_one]
    unfold LSeries
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp [LSeries.term_of_ne_zero hn, omittedMobiusCoeffs]
  | insert p T hpT ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p T)
    have hT : ∀ r ∈ T, Nat.Prime r := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    rw [omittedEulerFactor, Finset.prod_insert hpT]
    have hstep := LSeries_omittedMobius_insert χ T hp hpT hT hs
    calc
      LSeries (omittedMobiusCoeffs χ (insert p T)) s *
          ((1 - χ (p : ZMod q) * (p : ℂ) ^ (-s)) * ∏ r ∈ T, (1 - χ (r : ZMod q) * (r : ℂ) ^ (-s)))
        = ((1 - χ (p : ZMod q) * (p : ℂ) ^ (-s)) * LSeries (omittedMobiusCoeffs χ (insert p T)) s) *
            omittedEulerFactor χ T s := by
          unfold omittedEulerFactor; ring
      _ = LSeries (omittedMobiusCoeffs χ T) s * omittedEulerFactor χ T s := by rw [← hstep]
      _ = LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ) * χ (n : ZMod q)) s := ih hT

lemma LSeries_omittedMobius_mul_LFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (hS : ∀ r ∈ S, Nat.Prime r) {s : ℂ} (hs : 1 < s.re) :
    LSeries (omittedMobiusCoeffs χ S) s * (χ.LFunction s * omittedEulerFactor χ S s) = 1 := by
  have h1 := LSeries_omittedMobius_mul_euler χ S hS hs
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hL : χ.LFunction s = LSeries (fun n : ℕ => χ (n : ZMod q)) s :=
    DirichletCharacter.LFunction_eq_LSeries χ hs
  calc
    LSeries (omittedMobiusCoeffs χ S) s * (χ.LFunction s * omittedEulerFactor χ S s)
      = χ.LFunction s * (LSeries (omittedMobiusCoeffs χ S) s * omittedEulerFactor χ S s) := by ring
    _ = LSeries (fun n : ℕ => χ (n : ZMod q)) s *
          LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ) * χ (n : ZMod q)) s := by
        rw [hL, h1]
    _ = 1 := by
        have hfn : (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ) * χ (n : ZMod q)) =
            (fun n : ℕ => χ (n : ZMod q)) * (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) := by
          ext n; simp [Pi.mul_apply, mul_comm]
        rw [hfn]
        exact hmul

lemma mobiusRiesz_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (hS : ∀ r ∈ S, Nat.Prime r) {s : ℂ} (hs : 1 < s.re) :
    mobiusRiesz χ S s = LSeries (omittedMobiusCoeffs χ S) s / (s * (s + 1)) := by
  have hprod := LSeries_omittedMobius_mul_LFunction χ S hS hs
  have hne : χ.LFunction s * omittedEulerFactor χ S s ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact zero_ne_one hprod
  have hinv : 1 / (χ.LFunction s * omittedEulerFactor χ S s) =
      LSeries (omittedMobiusCoeffs χ S) s := by
    rw [div_eq_iff hne]
    simpa [mul_comm] using hprod.symm
  unfold mobiusRiesz
  congr 1
  by_cases hχ : χ = 1
  · subst hχ
    have hs1 : s ≠ 1 := by intro h; simp [h] at hs
    simp only [↓reduceIte, OAI.LargePrimeGaps.poleRemovedL]
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [div_mul_eq_div_div, div_mul_eq_div_div, div_self hs1']
    change 1 / (1 : DirichletCharacter ℂ q).LFunction s / omittedEulerFactor (1 : DirichletCharacter ℂ q) S s = _
    rw [div_div]
    exact hinv
  · simp only [hχ, ↓reduceIte, OAI.LargePrimeGaps.poleRemovedL]
    exact hinv

lemma inv_one_sub_le_exp_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 3 / 5) :
    (1 - u)⁻¹ ≤ Real.exp (2 * u) := by
  have h1u : 0 < 1 - u := by linarith
  rw [inv_le_iff_one_le_mul₀' h1u]
  have hexp : 1 + 2 * u + 2 * u ^ 2 ≤ Real.exp (2 * u) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * u by linarith) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hpoly : 1 ≤ (1 - u) * (1 + 2 * u + 2 * u ^ 2) := by
    have hsq : u ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by nlinarith
    nlinarith
  exact hpoly.trans (mul_le_mul_of_nonneg_left hexp h1u.le)

lemma sum_inv_nat_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hih := ih hm1
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hpos : 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hmpos hm1pos
        have hle := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div hmpos.ne' hm1pos.ne'] at hle
        have hdiff : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith

lemma two_rpow_neg_three_fourths_le : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 5 := by
  have h1 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) = ((2 : ℝ) ^ (3 / 4 : ℝ))⁻¹ := by
    rw [Real.rpow_neg (by norm_num)]
  rw [h1]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (3 / 4 : ℝ) := by positivity
  rw [inv_le_iff_one_le_mul₀ hpos]
  have hpow : ((5 / 3 : ℝ) ^ (4 : ℕ)) ≤ ((2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h53 : (5 / 3 : ℝ) ≤ (2 : ℝ) ^ (3 / 4 : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hpos.le hpow
  linarith

lemma omittedEulerFactor_analyticAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (w : ℂ) :
    AnalyticAt ℂ (omittedEulerFactor χ S) w := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : omittedEulerFactor χ ∅ = fun _ => (1 : ℂ) := by
      ext z; simp [omittedEulerFactor]
    rw [heq]
    exact analyticAt_const
  | insert p T hpT ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p T)
    have hT : ∀ r ∈ T, Nat.Prime r := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have heq : omittedEulerFactor χ (insert p T) =
        fun z => (1 - χ (p : ZMod q) * (p : ℂ) ^ (-z)) * omittedEulerFactor χ T z := by
      ext z; simp [omittedEulerFactor, Finset.prod_insert hpT]
    rw [heq]
    have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hcpow : AnalyticAt ℂ (fun z : ℂ => (p : ℂ) ^ (-z)) w := by
      have heq2 : (fun z : ℂ => (p : ℂ) ^ (-z)) = (fun z : ℂ => Complex.exp (Complex.log (p : ℂ) * (-z))) := by
        ext z; exact Complex.cpow_def_of_ne_zero hp_ne (-z)
      rw [heq2]
      exact (analyticAt_const.mul analyticAt_id.neg).cexp
    exact (analyticAt_const.sub (analyticAt_const.mul hcpow)).mul (ih hT)

lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga (ih hft hfgt) (Finset.prod_nonneg hft) (hfa.trans hga)

lemma omittedEulerFactor_lower_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N : ℕ} (hN : 2 ≤ N) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (hprod : (∏ p ∈ S, p) ≤ N)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 4)
    (hrL : r ≤ 1 / (8 * Real.log (Real.log (N : ℝ) + 4) + 4))
    {w : ℂ} (hw : 1 - r ≤ w.re) :
    omittedEulerFactor χ S w ≠ 0 ∧
      ‖(omittedEulerFactor χ S w)⁻¹‖ ≤ Real.exp 5 * (Real.log (N : ℝ) + 4) ^ (8 : ℕ) := by
  let L0 : ℝ := Real.log (N : ℝ) + 4
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have hL0_ge : 4 ≤ L0 := by dsimp [L0]; linarith
  have hL0_pos : 0 < L0 := by linarith
  have hlogL0_ge : 1 ≤ Real.log L0 := by
    have h4 : Real.exp 1 ≤ L0 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) h4
  have hterm : ∀ p ∈ S,
      1 - (p : ℝ) ^ (-(1 - r)) ≤ ‖1 - χ (p : ZMod q) * (p : ℂ) ^ (-w)‖ ∧
      (p : ℝ) ^ (-(1 - r)) ≤ 3 / 5 ∧
      0 < 1 - (p : ℝ) ^ (-(1 - r)) := by
    intro p hp
    have hp2 : 2 ≤ p := (hS p hp).two_le
    have hpr : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hpp : (0 : ℝ) < (p : ℝ) := by linarith
    have hnorm_cpow : ‖(p : ℂ) ^ (-w)‖ = (p : ℝ) ^ (-w.re) := by
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos hpp (-w)
    have hnorm_prod : ‖χ (p : ZMod q) * (p : ℂ) ^ (-w)‖ ≤ (p : ℝ) ^ (-(1 - r)) := by
      rw [norm_mul, hnorm_cpow]
      have hχ : ‖χ (p : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ (p : ZMod q)
      have hexp : (p : ℝ) ^ (-w.re) ≤ (p : ℝ) ^ (-(1 - r)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      calc
        ‖χ (p : ZMod q)‖ * (p : ℝ) ^ (-w.re) ≤ 1 * (p : ℝ) ^ (-w.re) :=
          mul_le_mul_of_nonneg_right hχ (by positivity)
        _ = (p : ℝ) ^ (-w.re) := one_mul _
        _ ≤ (p : ℝ) ^ (-(1 - r)) := hexp
    have hle35 : (p : ℝ) ^ (-(1 - r)) ≤ 3 / 5 := by
      calc
        (p : ℝ) ^ (-(1 - r)) ≤ (p : ℝ) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hpr (by norm_num)
        _ ≤ 3 / 5 := two_rpow_neg_three_fourths_le
    have hrev := norm_sub_norm_le (1 : ℂ) (χ (p : ZMod q) * (p : ℂ) ^ (-w))
    rw [norm_one] at hrev
    refine ⟨by linarith, hle35, by linarith⟩
  have hne : omittedEulerFactor χ S w ≠ 0 := by
    unfold omittedEulerFactor
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have ht := hterm p hp
    intro h0
    rw [h0, norm_zero] at ht
    linarith
  refine ⟨hne, ?_⟩
  rw [norm_inv]
  have hinv_le_exp : ‖omittedEulerFactor χ S w‖⁻¹ ≤ Real.exp (2 * ∑ p ∈ S, (p : ℝ) ^ (-(1 - r))) := by
    unfold omittedEulerFactor
    rw [norm_prod, ← Finset.prod_inv_distrib, Finset.mul_sum, Real.exp_sum]
    apply finset_prod_le_prod_real
    · intro p _; exact inv_nonneg.mpr (norm_nonneg _)
    · intro p hp
      have ht := hterm p hp
      calc
        ‖1 - χ (p : ZMod q) * (p : ℂ) ^ (-w)‖⁻¹ ≤ (1 - (p : ℝ) ^ (-(1 - r)))⁻¹ :=
          inv_anti₀ ht.2.2 ht.1
        _ ≤ Real.exp (2 * (p : ℝ) ^ (-(1 - r))) :=
          inv_one_sub_le_exp_two_mul (by positivity) ht.2.1
  let Y : ℝ := L0 ^ (2 : ℕ)
  let S_small : Finset ℕ := S.filter (fun p : ℕ => (p : ℝ) ≤ Y)
  let S_large : Finset ℕ := S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Y)
  have hsum_split : ∑ p ∈ S, (p : ℝ) ^ (-(1 - r)) =
      (∑ p ∈ S_small, (p : ℝ) ^ (-(1 - r))) + (∑ p ∈ S_large, (p : ℝ) ^ (-(1 - r))) := by
    exact (Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => (p : ℝ) ≤ Y)
      (fun p : ℕ => (p : ℝ) ^ (-(1 - r)))).symm
  have hsmall : ∑ p ∈ S_small, (p : ℝ) ^ (-(1 - r)) ≤ 2 + 4 * Real.log L0 := by
    have hterm_small : ∀ p ∈ S_small, (p : ℝ) ^ (-(1 - r)) ≤ 2 * ((1 : ℝ) / (p : ℝ)) := by
      intro p hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hpY : (p : ℝ) ≤ Y := (Finset.mem_filter.mp hp).2
      have hpp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hpS).pos
      have hpr_eq : (p : ℝ) ^ (-(1 - r)) = (p : ℝ) ^ r * ((1 : ℝ) / (p : ℝ)) := by
        rw [show -(1 - r) = r + (-1 : ℝ) by ring, Real.rpow_add hpp, Real.rpow_neg_one, one_div]
      rw [hpr_eq]
      have hpr_le : (p : ℝ) ^ r ≤ 2 := by
        have hY_pos : 0 < Y := by dsimp [Y]; positivity
        have h1 : (p : ℝ) ^ r ≤ Y ^ r := Real.rpow_le_rpow hpp.le hpY hr0.le
        have h2 : Y ^ r = Real.exp (r * (2 * Real.log L0)) := by
          rw [Real.rpow_def_of_pos hY_pos]
          dsimp [Y]
          rw [Real.log_pow]
          push_cast; ring_nf
        have h3 : r * (2 * Real.log L0) ≤ 1 / 4 := by
          have hden : 0 < 8 * Real.log L0 + 4 := by linarith
          calc
            r * (2 * Real.log L0) ≤ (1 / (8 * Real.log L0 + 4)) * (2 * Real.log L0) :=
              mul_le_mul_of_nonneg_right hrL (by linarith)
            _ ≤ 1 / 4 := by
              rw [one_div_mul_eq_div, div_le_iff₀ hden]; linarith
        have h4 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
          have hsq : Real.exp (1 / 4 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
          have he1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
        exact h1.trans (h2 ▸ (Real.exp_le_exp.mpr h3).trans h4)
      exact mul_le_mul_of_nonneg_right hpr_le (by positivity)
    have hsub : S_small ⊆ Finset.Icc 1 ⌊Y⌋₊ := by
      intro p hp
      have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
      have hpY : (p : ℝ) ≤ Y := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_Icc]
      exact ⟨(hS p hpS).one_le, Nat.le_floor hpY⟩
    have hY_ge1 : 1 ≤ ⌊Y⌋₊ := by
      apply Nat.le_floor
      dsimp [Y]; push_cast; nlinarith
    have hlog_floor : Real.log (⌊Y⌋₊ : ℝ) ≤ 2 * Real.log L0 := by
      have hfl_pos : (0 : ℝ) < (⌊Y⌋₊ : ℝ) := by exact_mod_cast hY_ge1
      have hfl_le : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le (by dsimp [Y]; positivity)
      calc
        Real.log (⌊Y⌋₊ : ℝ) ≤ Real.log Y := Real.log_le_log hfl_pos hfl_le
        _ = 2 * Real.log L0 := by dsimp [Y]; rw [Real.log_pow]; push_cast; ring
    calc
      ∑ p ∈ S_small, (p : ℝ) ^ (-(1 - r))
        ≤ ∑ p ∈ S_small, 2 * ((1 : ℝ) / (p : ℝ)) := Finset.sum_le_sum hterm_small
      _ = 2 * ∑ p ∈ S_small, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ k ∈ Finset.Icc 1 ⌊Y⌋₊, (1 : ℝ) / (k : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by norm_num)
      _ ≤ 2 * (1 + Real.log (⌊Y⌋₊ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_nat_le_one_add_log ⌊Y⌋₊ hY_ge1) (by norm_num)
      _ ≤ 2 * (1 + 2 * Real.log L0) := by linarith
      _ = 2 + 4 * Real.log L0 := by ring
  have hlarge : ∑ p ∈ S_large, (p : ℝ) ^ (-(1 - r)) ≤ 1 / 2 := by
    have hY_pos : 0 < Y := by dsimp [Y]; positivity
    have hcard_bound : (S_large.card : ℝ) * Real.log Y ≤ Real.log (N : ℝ) := by
      have hsub : S_large ⊆ S := Finset.filter_subset _ _
      have hprod_sub : (∏ p ∈ S_large, (p : ℝ)) ≤ (N : ℝ) := by
        have hnat : (∏ p ∈ S_large, p) ≤ ∏ p ∈ S, p := by
          refine Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ => (hS p hp).one_le)
        rw [← Nat.cast_prod]
        exact_mod_cast hnat.trans hprod
      have hprod_ge : Y ^ S_large.card ≤ ∏ p ∈ S_large, (p : ℝ) := by
        rw [← Finset.prod_const]
        apply finset_prod_le_prod_real
        · intro _ _; exact hY_pos.le
        · intro p hp; exact le_of_not_ge (Finset.mem_filter.mp hp).2
      have hlog := Real.log_le_log (pow_pos hY_pos S_large.card) (hprod_ge.trans hprod_sub)
      rwa [Real.log_pow] at hlog
    have hlogY : 2 ≤ Real.log Y := by
      dsimp [Y]
      rw [Real.log_pow]
      push_cast; linarith
    have hcard : (S_large.card : ℝ) ≤ L0 / 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) S_large.card]
    have hterm_large : ∀ p ∈ S_large, (p : ℝ) ^ (-(1 - r)) ≤ L0 ^ (-(3 / 2 : ℝ)) := by
      intro p hp
      have hpY : Y < (p : ℝ) := lt_of_not_ge (Finset.mem_filter.mp hp).2
      have hY_ge1 : 1 ≤ Y := by dsimp [Y]; nlinarith
      calc
        (p : ℝ) ^ (-(1 - r)) ≤ (p : ℝ) ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ Y ^ (-(3 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hY_pos hpY.le (by norm_num)
        _ = L0 ^ (-(3 / 2 : ℝ)) := by
          dsimp [Y]
          rw [← Real.rpow_natCast L0 2, ← Real.rpow_mul hL0_pos.le]
          norm_num
    have hL0_inv_sqrt : L0 * L0 ^ (-(3 / 2 : ℝ)) ≤ 1 := by
      have hmul : L0 * L0 ^ (-(3 / 2 : ℝ)) = L0 ^ (-(1 / 2 : ℝ)) := by
        conv_lhs => enter [1]; rw [← Real.rpow_one L0]
        rw [← Real.rpow_add hL0_pos]
        norm_num
      rw [hmul]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    calc
      ∑ p ∈ S_large, (p : ℝ) ^ (-(1 - r))
        ≤ ∑ _p ∈ S_large, L0 ^ (-(3 / 2 : ℝ)) := Finset.sum_le_sum hterm_large
      _ = (S_large.card : ℝ) * L0 ^ (-(3 / 2 : ℝ)) := by simp
      _ ≤ (L0 / 2) * L0 ^ (-(3 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (L0 * L0 ^ (-(3 / 2 : ℝ))) / 2 := by ring
      _ ≤ 1 / 2 := by linarith
  have hsum_tot : 2 * ∑ p ∈ S, (p : ℝ) ^ (-(1 - r)) ≤ 5 + 8 * Real.log L0 := by
    rw [hsum_split]; linarith
  calc
    ‖omittedEulerFactor χ S w‖⁻¹ ≤ Real.exp (2 * ∑ p ∈ S, (p : ℝ) ^ (-(1 - r))) := hinv_le_exp
    _ ≤ Real.exp (5 + 8 * Real.log L0) := Real.exp_le_exp.mpr hsum_tot
    _ = Real.exp 5 * L0 ^ (8 : ℕ) := by
      rw [Real.exp_add, show (8 : ℝ) * Real.log L0 = Real.log (L0 ^ (8 : ℕ)) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_log (pow_pos hL0_pos 8)]

lemma mobiusRiesz_local {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N : ℕ} (hN : 2 ≤ N) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (hprod : (∏ p ∈ S, p) ≤ N)
    {z : ℂ} {r m M : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1 / 4)
    (hrL : r ≤ 1 / (8 * Real.log (Real.log (N : ℝ) + 4) + 4))
    (hm : 0 < m) (hM : 0 ≤ M) (hz : 1 ≤ z.re) (hz2 : z.re ≤ 2)
    (hb : ∀ w ∈ Metric.closedBall z r, ‖deriv (OAI.LargePrimeGaps.poleRemovedL χ) w‖ ≤ M)
    (hl : m ≤ ‖OAI.LargePrimeGaps.poleRemovedL χ z‖) (hMr : M * r ≤ m / 2) :
    DiffContOnCl ℂ (mobiusRiesz χ S) (Metric.ball z r) ∧
      ∀ w ∈ Metric.closedBall z r,
        ‖mobiusRiesz χ S w‖ ≤
          ((if χ = 1 then 4 * (|z.im| + 2) else 1) * (32 * Real.exp 5 * (Real.log (N : ℝ) + 4) ^ (8 : ℕ) / m)) /
            (|z.im| + 2) ^ 2 := by
  have hmem : z ∈ Metric.closedBall z r := Metric.mem_closedBall_self hr.le
  have hlo : ∀ w ∈ Metric.closedBall z r, m / 2 ≤ ‖OAI.LargePrimeGaps.poleRemovedL χ w‖ := by
    intro w hw
    have hd := Convex.norm_image_sub_le_of_norm_deriv_le
      (fun u _ => (OAI.LargePrimeGaps.poleRemovedL_differentiable χ).differentiableAt)
      hb (convex_closedBall z r) hw hmem
    have hdist : ‖z - w‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hw
    have hd' := hd.trans (mul_le_mul_of_nonneg_left hdist hM)
    have ht := norm_add_le (OAI.LargePrimeGaps.poleRemovedL χ z - OAI.LargePrimeGaps.poleRemovedL χ w)
      (OAI.LargePrimeGaps.poleRemovedL χ w)
    rw [sub_add_cancel] at ht
    linarith
  have hw_re : ∀ w ∈ Metric.closedBall z r, 1 - r ≤ w.re := by
    intro w hw
    have hdist : ‖z - w‖ ≤ r := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hw
    have hre := Complex.re_le_norm (z - w)
    rw [Complex.sub_re] at hre
    linarith
  have h_analytic : ∀ w ∈ Metric.closedBall z r, AnalyticAt ℂ (mobiusRiesz χ S) w := by
    intro w hw
    have hPne : OAI.LargePrimeGaps.poleRemovedL χ w ≠ 0 := by
      intro h0
      have h1 := hlo w hw
      rw [h0, norm_zero] at h1
      linarith
    have hE := omittedEulerFactor_lower_bound χ hN S hS hprod hr hr1 hrL (hw_re w hw)
    have hden := OAI.LargePrimeGaps.near_line_denominator hz hr1 hw
    have hnum : AnalyticAt ℂ (fun u : ℂ => if χ = 1 then u - 1 else 1) w := by
      by_cases hχ : χ = 1
      · simp only [hχ, ↓reduceIte]; exact analyticAt_id.sub analyticAt_const
      · simp only [hχ, ↓reduceIte]; exact analyticAt_const
    have hPR : AnalyticAt ℂ (OAI.LargePrimeGaps.poleRemovedL χ) w :=
      (OAI.LargePrimeGaps.poleRemovedL_differentiable χ).analyticAt w
    have hEF : AnalyticAt ℂ (omittedEulerFactor χ S) w :=
      omittedEulerFactor_analyticAt χ S hS w
    exact (hnum.div (hPR.mul hEF) (mul_ne_zero hPne hE.1)).div
      (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hden.1 hden.2.1)
  have hdiff : DiffContOnCl ℂ (mobiusRiesz χ S) (Metric.ball z r) := by
    constructor
    · intro w hw
      exact (h_analytic w (Metric.ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt
    · intro w hw
      have hw' : w ∈ Metric.closedBall z r := Metric.closure_ball_subset_closedBall hw
      exact (h_analytic w hw').continuousAt.continuousWithinAt
  refine ⟨hdiff, fun w hw => ?_⟩
  have hlo_w := hlo w hw
  have hE := omittedEulerFactor_lower_bound χ hN S hS hprod hr hr1 hrL (hw_re w hw)
  have hden := OAI.LargePrimeGaps.near_line_denominator hz hr1 hw
  have hnum_le : ‖(if χ = 1 then w - 1 else (1 : ℂ))‖ ≤ (if χ = 1 then 4 * (|z.im| + 2) else 1) := by
    by_cases hχ : χ = 1
    · simp only [hχ, ↓reduceIte]
      have hdist : ‖w - z‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
      have hnz := Complex.norm_le_abs_re_add_abs_im z
      have hre_abs : |z.re| = z.re := abs_of_nonneg (by linarith)
      have h1 : ‖w - 1‖ ≤ ‖w - z‖ + ‖z‖ + 1 := by
        have htri := norm_add_le (w - z) (z - 1)
        rw [sub_add_sub_cancel] at htri
        have htri2 := norm_sub_le z (1 : ℂ)
        rw [norm_one] at htri2
        linarith
      linarith [abs_nonneg z.im]
    · simp [hχ]
  have hinv_den : ‖w * (w + 1)‖⁻¹ ≤ 16 / (|z.im| + 2) ^ 2 := by
    rw [norm_mul]
    have hpos : 0 < ‖w‖ * ‖w + 1‖ := mul_pos (norm_pos_iff.mpr hden.1) (norm_pos_iff.mpr hden.2.1)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (|z.im| + 2) ^ 2), inv_mul_le_iff₀ hpos]
    linarith [hden.2.2]
  have hinv_PR : ‖OAI.LargePrimeGaps.poleRemovedL χ w‖⁻¹ ≤ 2 / m := by
    have hpos : 0 < ‖OAI.LargePrimeGaps.poleRemovedL χ w‖ := by linarith
    rw [le_div_iff₀ hm, inv_mul_le_iff₀ hpos]
    linarith
  unfold mobiusRiesz
  rw [norm_div, norm_div, norm_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  have hEinv : ‖omittedEulerFactor χ S w‖⁻¹ ≤ Real.exp 5 * (Real.log (N : ℝ) + 4) ^ (8 : ℕ) := by
    simpa [norm_inv] using hE.2
  calc
    ‖if χ = 1 then w - 1 else 1‖ *
        (‖OAI.LargePrimeGaps.poleRemovedL χ w‖⁻¹ * ‖omittedEulerFactor χ S w‖⁻¹) *
        ‖w * (w + 1)‖⁻¹
      ≤ (if χ = 1 then 4 * (|z.im| + 2) else 1) *
          ((2 / m) * (Real.exp 5 * (Real.log (N : ℝ) + 4) ^ (8 : ℕ))) *
          (16 / (|z.im| + 2) ^ 2) := by
        have hnum_nn : 0 ≤ (if χ = 1 then 4 * (|z.im| + 2) else (1 : ℝ)) := by
          split_ifs <;> positivity
        have hprod_le : ‖OAI.LargePrimeGaps.poleRemovedL χ w‖⁻¹ * ‖omittedEulerFactor χ S w‖⁻¹ ≤
            (2 / m) * (Real.exp 5 * (Real.log (N : ℝ) + 4) ^ (8 : ℕ)) :=
          mul_le_mul hinv_PR hEinv (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
        have hmid_le : ‖if χ = 1 then w - 1 else 1‖ *
            (‖OAI.LargePrimeGaps.poleRemovedL χ w‖⁻¹ * ‖omittedEulerFactor χ S w‖⁻¹) ≤
            (if χ = 1 then 4 * (|z.im| + 2) else 1) *
              ((2 / m) * (Real.exp 5 * (Real.log (N : ℝ) + 4) ^ (8 : ℕ))) :=
          mul_le_mul hnum_le hprod_le
            (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr (norm_nonneg _))) hnum_nn
        exact mul_le_mul hmid_le hinv_den (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
    _ = ((if χ = 1 then 4 * (|z.im| + 2) else 1) * (32 * Real.exp 5 * (Real.log (N : ℝ) + 4) ^ (8 : ℕ) / m)) /
          (|z.im| + 2) ^ 2 := by ring

lemma mobiusRiesz_iteratedDeriv_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (S : Finset ℕ),
      2 ≤ N → χ.IsPrimitive → (∀ p ∈ S, Nat.Prime p) → (∏ p ∈ S, p) ≤ N →
      ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        ‖iteratedDeriv n (mobiusRiesz χ S) ((σ : ℂ) + I * t)‖ ≤
          D * (Real.log (N : ℝ) + 4) ^ (8 : ℕ) *
            (8 * Real.log (Real.log (N : ℝ) + 4) + 4) ^ n *
            ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
  let ε : ℝ := 1 / (4 * ((n + 1 : ℕ) : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : (0 : ℝ) < 4 * ((n + 1 : ℕ) : ℝ))).mpr
    have hn : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (Nat.succ_pos n)
    linarith
  obtain ⟨c_np, hc_np, hl_np⟩ := OAI.LargePrimeGaps.nonprincipal_strip_lower hε hε1
  obtain ⟨K0_np, hK0_np, hb_np⟩ := OAI.LargePrimeGaps.LFunction_deriv_norm_small_power
    (by linarith : 0 < ε / 2) (by linarith : ε / 2 ≤ 1 / 2)
  obtain ⟨c_p, hc_p, hl_p⟩ := OAI.LargePrimeGaps.principal_strip_lower hε hε1
  obtain ⟨K0_p, hK0_p, hb_p⟩ := OAI.LargePrimeGaps.principal_deriv_growth hε hε1
  let K_np : ℝ := K0_np * 3 ^ ε
  let K_p : ℝ := 3 * K0_p * 3 ^ ε
  have hK_np : 0 < K_np := by dsimp [K_np]; positivity
  have hK_p : 0 < K_p := by dsimp [K_p]; positivity
  let d_np : ℝ := min (min (1 / 4) (ε / 4)) (c_np / (2 * K_np))
  let d_p : ℝ := min (min (1 / 4) (ε / 4)) (c_p / (2 * K_p))
  have hd_np : 0 < d_np := by dsimp [d_np]; positivity
  have hd_p : 0 < d_p := by dsimp [d_p]; positivity
  let D_np : ℝ := (n.factorial : ℝ) * (32 * Real.exp 5 / c_np) / d_np ^ n
  let D_p : ℝ := (n.factorial : ℝ) * (4 * 32 * Real.exp 5 / c_p) / d_p ^ n
  refine ⟨max D_np D_p, lt_of_lt_of_le (by dsimp [D_np]; positivity) (le_max_left _ _), ?_⟩
  intro N q _ χ S hN hχp hS hprod σ t hσ hσ2
  let L0 : ℝ := Real.log (N : ℝ) + 4
  let Rlog : ℝ := 8 * Real.log L0 + 4
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL0_ge : 4 ≤ L0 := by dsimp [L0]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ N by linarith)]
  have hlogL0_ge : 1 ≤ Real.log L0 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hRlog_ge : 4 ≤ Rlog := by dsimp [Rlog]; linarith
  have hRlog_pos : 0 < Rlog := by linarith
  have hz_re : ((σ : ℂ) + I * t).re = σ := by simp
  have hz_im : ((σ : ℂ) + I * t).im = t := by simp
  have hexp_le : (2 * (n : ℝ) + 1) * ε ≤ 1 / 2 := by
    dsimp [ε]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast; linarith
  by_cases hχ : χ = 1
  · subst hχ
    have hq1 : q = 1 := by
      simpa [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] using hχp.symm
    subst q
    let X : ℝ := |t| + 2
    let P : ℝ := X ^ ε
    have hX_ge : 2 ≤ X := by dsimp [X]; linarith [abs_nonneg t]
    have hX_pos : 0 < X := by linarith
    have hP_ge1 : 1 ≤ P := Real.one_le_rpow (by linarith) hε.le
    have hP_pos : 0 < P := by linarith
    let r : ℝ := min (d_p / P ^ 2) (1 / Rlog)
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hd_p1 : d_p ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hd_pε : d_p ≤ ε / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hd_pK : K_p * d_p ≤ c_p / 2 := by
      have hle : d_p ≤ c_p / (2 * K_p) := min_le_right _ _
      exact (mul_le_mul_of_nonneg_left hle hK_p.le).trans_eq (by field_simp)
    have hr1 : r ≤ 1 / 4 := (min_le_left _ _).trans ((div_le_self hd_p.le (one_le_pow₀ hP_ge1)).trans hd_p1)
    have hrL : r ≤ 1 / Rlog := min_le_right _ _
    have hball_sub : Metric.closedBall ((σ : ℂ) + I * t) r ⊆
        Metric.closedBall ((σ : ℂ) + I * t) (d_p / P ^ 2) :=
      Metric.closedBall_subset_closedBall (min_le_left _ _)
    have hderiv_bd : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) r,
        ‖deriv (OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1)) w‖ ≤ K_p * X * P := by
      intro w hw
      have hgeom := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP_ge1 hd_p.le hd_p1 hd_pε (hball_sub hw)
      have hbw := hb_p w hgeom.1
      have h1 : (‖w‖ + 2) ^ ε ≤ (3 * X) ^ ε :=
        Real.rpow_le_rpow (by positivity) hgeom.2 hε.le
      rw [Real.mul_rpow (by norm_num) hX_pos.le] at h1
      calc
        ‖deriv (OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1)) w‖
          ≤ K0_p * (‖w‖ + 2) * (‖w‖ + 2) ^ ε := hbw
        _ ≤ K0_p * (3 * X) * (3 ^ ε * P) := by gcongr; exact hgeom.2
        _ = K_p * X * P := by dsimp [K_p]; ring
    have hlow : c_p * X / P ≤ ‖OAI.LargePrimeGaps.poleRemovedL (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + I * t)‖ :=
      hl_p σ t hσ hσ2
    have hMr : (K_p * X * P) * r ≤ (c_p * X / P) / 2 := by
      calc
        (K_p * X * P) * r ≤ (K_p * X * P) * (d_p / P ^ 2) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = (K_p * d_p) * X / P := by field_simp
        _ ≤ (c_p / 2) * X / P := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd_pK hX_pos.le) hP_pos.le
        _ = (c_p * X / P) / 2 := by ring
    have hloc := mobiusRiesz_local (1 : DirichletCharacter ℂ 1) hN S hS hprod hr_pos hr1 hrL
      (by positivity : 0 < c_p * X / P) (by positivity : 0 ≤ K_p * X * P)
      (by rwa [hz_re]) (by rwa [hz_re]) hderiv_bd hlow hMr
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr_pos hloc.1
      (fun w hw => hloc.2 w (Metric.sphere_subset_closedBall hw))
    have hinv_r : r⁻¹ ≤ (P ^ 2 / d_p) * Rlog := by
      have h1 : 1 ≤ P ^ 2 / d_p := by
        rw [le_div_iff₀ hd_p]
        have : d_p ≤ 1 := by linarith
        nlinarith [one_le_pow₀ hP_ge1 (n := 2)]
      have h2 : 1 ≤ Rlog := by linarith
      dsimp only [r]
      rcases min_cases (d_p / P ^ 2) (1 / Rlog) with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq, inv_div]
        exact le_mul_of_one_le_right (by positivity) h2
      · rw [heq, one_div, inv_inv]
        exact le_mul_of_one_le_left hRlog_pos.le h1
    have hinv_r_pow : (r ^ n)⁻¹ ≤ (P ^ 2 / d_p) ^ n * Rlog ^ n := by
      rw [← inv_pow, ← mul_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hr_pos.le) hinv_r n
    have hP_pow : P ^ (2 * n + 1) ≤ X ^ (1 / 2 : ℝ) := by
      dsimp [P]
      rw [← Real.rpow_natCast (X ^ ε) (2 * n + 1), ← Real.rpow_mul hX_pos.le]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      push_cast; linarith
    have hq_ge1 : (1 : ℝ) ≤ ((1 : ℕ) + 2 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    have hX_split : X ^ (1 / 2 : ℝ) / X ^ (2 : ℕ) = X ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast X 2, ← Real.rpow_sub hX_pos]
      norm_num
    simp only [↓reduceIte, hz_im] at hcauchy
    calc
      ‖iteratedDeriv n (mobiusRiesz (1 : DirichletCharacter ℂ 1) S) ((σ : ℂ) + I * t)‖
        ≤ (n.factorial : ℝ) *
            ((4 * X * (32 * Real.exp 5 * L0 ^ (8 : ℕ) / (c_p * X / P))) / X ^ 2) * (r ^ n)⁻¹ := by
          simpa [div_eq_mul_inv, mul_assoc] using hcauchy
      _ ≤ (n.factorial : ℝ) *
            ((4 * X * (32 * Real.exp 5 * L0 ^ (8 : ℕ) / (c_p * X / P))) / X ^ 2) *
            ((P ^ 2 / d_p) ^ n * Rlog ^ n) := by
          gcongr
      _ = D_p * L0 ^ (8 : ℕ) * Rlog ^ n * (P ^ (2 * n + 1) / X ^ (2 : ℕ)) := by
          dsimp [D_p]
          have hP_pow_eq : P * (P ^ 2) ^ n = P ^ (2 * n + 1) := by
            rw [← pow_mul, ← pow_succ']
          rw [div_pow, ← hP_pow_eq]
          field_simp [hX_pos.ne', hP_pos.ne', hc_p.ne', hd_p.ne']
      _ ≤ D_p * L0 ^ (8 : ℕ) * Rlog ^ n * (X ^ (1 / 2 : ℝ) / X ^ (2 : ℕ)) := by
          gcongr
      _ = D_p * L0 ^ (8 : ℕ) * Rlog ^ n * X ^ (-(3 / 2 : ℝ)) := by rw [hX_split]
      _ ≤ max D_np D_p * L0 ^ (8 : ℕ) * Rlog ^ n * ((1 : ℕ) + 2 : ℝ) ^ (1 / 2 : ℝ) * X ^ (-(3 / 2 : ℝ)) := by
          have h1 : D_p ≤ max D_np D_p * ((1 : ℕ) + 2 : ℝ) ^ (1 / 2 : ℝ) :=
            (le_max_right D_np D_p).trans (le_mul_of_one_le_right (le_trans (by dsimp [D_np]; positivity) (le_max_left _ _)) hq_ge1)
          have hnonneg : 0 ≤ L0 ^ (8 : ℕ) * Rlog ^ n * X ^ (-(3 / 2 : ℝ)) := by positivity
          calc
            D_p * L0 ^ (8 : ℕ) * Rlog ^ n * X ^ (-(3 / 2 : ℝ))
              = D_p * (L0 ^ (8 : ℕ) * Rlog ^ n * X ^ (-(3 / 2 : ℝ))) := by ring
            _ ≤ (max D_np D_p * ((1 : ℕ) + 2 : ℝ) ^ (1 / 2 : ℝ)) *
                  (L0 ^ (8 : ℕ) * Rlog ^ n * X ^ (-(3 / 2 : ℝ))) := mul_le_mul_of_nonneg_right h1 hnonneg
            _ = _ := by ring
  · let X : ℝ := ((q : ℝ) + 2) * (|t| + 2)
    let P : ℝ := X ^ ε
    have hq_pos : (0 : ℝ) < (q : ℝ) + 2 := by positivity
    have ht_pos : (0 : ℝ) < |t| + 2 := by positivity
    have hX_ge : 4 ≤ X := by
      dsimp [X]; nlinarith [Nat.cast_nonneg (α := ℝ) q, abs_nonneg t]
    have hX_pos : 0 < X := by linarith
    have hP_ge1 : 1 ≤ P := Real.one_le_rpow (by linarith) hε.le
    have hP_pos : 0 < P := by linarith
    let r : ℝ := min (d_np / P ^ 2) (1 / Rlog)
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hd_np1 : d_np ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hd_npε : d_np ≤ ε / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hd_npK : K_np * d_np ≤ c_np / 2 := by
      have hle : d_np ≤ c_np / (2 * K_np) := min_le_right _ _
      exact (mul_le_mul_of_nonneg_left hle hK_np.le).trans_eq (by field_simp)
    have hr1 : r ≤ 1 / 4 := (min_le_left _ _).trans ((div_le_self hd_np.le (one_le_pow₀ hP_ge1)).trans hd_np1)
    have hrL : r ≤ 1 / Rlog := min_le_right _ _
    have hball_sub : Metric.closedBall ((σ : ℂ) + I * t) r ⊆
        Metric.closedBall ((σ : ℂ) + I * t) (d_np / P ^ 2) :=
      Metric.closedBall_subset_closedBall (min_le_left _ _)
    have hderiv_bd : ∀ w ∈ Metric.closedBall ((σ : ℂ) + I * t) r,
        ‖deriv (OAI.LargePrimeGaps.poleRemovedL χ) w‖ ≤ K_np * P := by
      intro w hw
      simp only [OAI.LargePrimeGaps.poleRemovedL, hχ, ↓reduceIte]
      have hgeom := OAI.LargePrimeGaps.near_strip_geometry hσ hσ2 hP_ge1 hd_np.le hd_np1 hd_npε (hball_sub hw)
      have hbw := hb_np q χ hχ w (by linarith : 1 - (ε / 2) / 2 ≤ w.re)
      rw [show 2 * (ε / 2) = ε by ring] at hbw
      have h1 : (((q : ℝ) + 2) * (‖w‖ + 2)) ^ ε ≤ (3 * X) ^ ε := by
        apply Real.rpow_le_rpow (by positivity) _ hε.le
        dsimp [X]
        nlinarith [hgeom.2]
      rw [Real.mul_rpow (by norm_num) hX_pos.le] at h1
      calc
        ‖deriv χ.LFunction w‖ ≤ K0_np * (((q : ℝ) + 2) * (‖w‖ + 2)) ^ ε := hbw
        _ ≤ K0_np * (3 ^ ε * P) := mul_le_mul_of_nonneg_left h1 hK0_np.le
        _ = K_np * P := by dsimp [K_np]; ring
    have hlow : c_np / P ≤ ‖OAI.LargePrimeGaps.poleRemovedL χ ((σ : ℂ) + I * t)‖ := by
      simp only [OAI.LargePrimeGaps.poleRemovedL, hχ, ↓reduceIte]
      have h := hl_np q χ hχp hχ σ t hσ hσ2
      rwa [Real.rpow_neg hX_pos.le, ← div_eq_mul_inv] at h
    have hMr : (K_np * P) * r ≤ (c_np / P) / 2 := by
      calc
        (K_np * P) * r ≤ (K_np * P) * (d_np / P ^ 2) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = (K_np * d_np) / P := by field_simp
        _ ≤ (c_np / 2) / P := div_le_div_of_nonneg_right hd_npK hP_pos.le
        _ = (c_np / P) / 2 := by ring
    have hloc := mobiusRiesz_local χ hN S hS hprod hr_pos hr1 hrL
      (by positivity : 0 < c_np / P) (by positivity : 0 ≤ K_np * P)
      (by rwa [hz_re]) (by rwa [hz_re]) hderiv_bd hlow hMr
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr_pos hloc.1
      (fun w hw => hloc.2 w (Metric.sphere_subset_closedBall hw))
    have hinv_r : r⁻¹ ≤ (P ^ 2 / d_np) * Rlog := by
      have h1 : 1 ≤ P ^ 2 / d_np := by
        rw [le_div_iff₀ hd_np]
        have : d_np ≤ 1 := by linarith
        nlinarith [one_le_pow₀ hP_ge1 (n := 2)]
      have h2 : 1 ≤ Rlog := by linarith
      dsimp only [r]
      rcases min_cases (d_np / P ^ 2) (1 / Rlog) with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq, inv_div]
        exact le_mul_of_one_le_right (by positivity) h2
      · rw [heq, one_div, inv_inv]
        exact le_mul_of_one_le_left hRlog_pos.le h1
    have hinv_r_pow : (r ^ n)⁻¹ ≤ (P ^ 2 / d_np) ^ n * Rlog ^ n := by
      rw [← inv_pow, ← mul_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hr_pos.le) hinv_r n
    have hP_pow : P ^ (2 * n + 1) ≤ X ^ (1 / 2 : ℝ) := by
      dsimp [P]
      rw [← Real.rpow_natCast (X ^ ε) (2 * n + 1), ← Real.rpow_mul hX_pos.le]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      push_cast; linarith
    have hX_factor : X ^ (1 / 2 : ℝ) / (|t| + 2) ^ (2 : ℕ) =
        ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
      dsimp [X]
      rw [Real.mul_rpow hq_pos.le ht_pos.le, mul_div_assoc]
      congr 1
      rw [← Real.rpow_natCast (|t| + 2) 2, ← Real.rpow_sub ht_pos]
      norm_num
    simp only [hχ, ↓reduceIte, one_mul, hz_im] at hcauchy
    calc
      ‖iteratedDeriv n (mobiusRiesz χ S) ((σ : ℂ) + I * t)‖
        ≤ (n.factorial : ℝ) *
            ((32 * Real.exp 5 * L0 ^ (8 : ℕ) / (c_np / P)) / (|t| + 2) ^ 2) * (r ^ n)⁻¹ := by
          simpa [div_eq_mul_inv, mul_assoc] using hcauchy
      _ ≤ (n.factorial : ℝ) *
            ((32 * Real.exp 5 * L0 ^ (8 : ℕ) / (c_np / P)) / (|t| + 2) ^ 2) *
            ((P ^ 2 / d_np) ^ n * Rlog ^ n) := by
          gcongr
      _ = D_np * L0 ^ (8 : ℕ) * Rlog ^ n * (P ^ (2 * n + 1) / (|t| + 2) ^ (2 : ℕ)) := by
          dsimp [D_np]
          have hP_pow_eq : P * (P ^ 2) ^ n = P ^ (2 * n + 1) := by
            rw [← pow_mul, ← pow_succ']
          rw [div_pow, ← hP_pow_eq]
          field_simp [ht_pos.ne', hP_pos.ne', hc_np.ne', hd_np.ne']
      _ ≤ D_np * L0 ^ (8 : ℕ) * Rlog ^ n * (X ^ (1 / 2 : ℝ) / (|t| + 2) ^ (2 : ℕ)) := by
          gcongr
      _ = D_np * L0 ^ (8 : ℕ) * Rlog ^ n * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
          rw [hX_factor]; ring
      _ ≤ max D_np D_p * L0 ^ (8 : ℕ) * Rlog ^ n * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * (|t| + 2) ^ (-(3 / 2 : ℝ)) := by
          gcongr; exact le_max_left _ _

lemma mobiusRiesz_analyticAt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (mobiusRiesz χ S) s := by
  have h0 : s ≠ 0 := by intro h; simp [h] at hs; norm_num at hs
  have h1 : s + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh; linarith
  have hPne := OAI.LargePrimeGaps.poleRemovedL_ne_zero χ hs
  have hEne : omittedEulerFactor χ S s ≠ 0 := by
    unfold omittedEulerFactor
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hS p hp).two_le
    have hpp : (0 : ℝ) < (p : ℝ) := by linarith
    have hnorm : ‖χ (p : ZMod q) * (p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
      rw [norm_mul, show ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) by
        simpa using Complex.norm_cpow_eq_rpow_re_of_pos hpp (-s)]
      have hχ := DirichletCharacter.norm_le_one χ (p : ZMod q)
      have hpow : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [Real.rpow_neg_one] at hpow
      have hhalf : (p : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hp2
      calc
        ‖χ (p : ZMod q)‖ * (p : ℝ) ^ (-s.re) ≤ 1 * (p : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right hχ (by positivity)
        _ ≤ 1 / 2 := by linarith
    intro h0'
    have hrev := norm_sub_norm_le (1 : ℂ) (χ (p : ZMod q) * (p : ℂ) ^ (-s))
    rw [h0', norm_zero, norm_one] at hrev
    linarith
  have hnum : AnalyticAt ℂ (fun u : ℂ => if χ = 1 then u - 1 else 1) s := by
    by_cases hχ : χ = 1
    · simp only [hχ, ↓reduceIte]; exact analyticAt_id.sub analyticAt_const
    · simp only [hχ, ↓reduceIte]; exact analyticAt_const
  have hPR := (OAI.LargePrimeGaps.poleRemovedL_differentiable χ).analyticAt s
  have hEF := omittedEulerFactor_analyticAt χ S hS s
  exact (hnum.div (hPR.mul hEF) (mul_ne_zero hPne hEne)).div
    (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h0 h1)

noncomputable def mobiusRieszVertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (σ t : ℝ) : ℂ :=
  mobiusRiesz χ S ((σ : ℂ) + 2 * π * t * I)

lemma mobiusRieszVertical_contDiff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) {σ : ℝ} (hσ : 1 ≤ σ) :
    ContDiff ℝ ⊤ (mobiusRieszVertical χ S σ) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (mobiusRiesz χ S) ((σ : ℂ) + (2 * π * I) * (t : ℂ)) := by
    intro t
    apply mobiusRiesz_analyticAt χ S hS
    simpa using hσ
  convert OAI.LargePrimeGaps.vertical_contDiff h using 1
  ext t
  dsimp [mobiusRieszVertical]
  congr 1; ring

lemma mobiusRieszVertical_iteratedDeriv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) {σ : ℝ} (hσ : 1 ≤ σ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (mobiusRieszVertical χ S σ) t =
      ((2 : ℂ) * π * I) ^ n * iteratedDeriv n (mobiusRiesz χ S) ((σ : ℂ) + 2 * π * t * I) := by
  have h : ∀ t : ℝ, AnalyticAt ℂ (mobiusRiesz χ S) ((σ : ℂ) + (2 * π * I) * (t : ℂ)) := by
    intro t
    apply mobiusRiesz_analyticAt χ S hS
    simpa using hσ
  have he : mobiusRieszVertical χ S σ =
      (fun t : ℝ => mobiusRiesz χ S ((σ : ℂ) + (2 * π * I) * (t : ℂ))) := by
    ext t; dsimp [mobiusRieszVertical]; congr 1; ring
  simpa only [he, mul_assoc, mul_comm, mul_left_comm] using
    congrFun (OAI.LargePrimeGaps.vertical_iteratedDeriv h n) t

lemma mobiusRiesz_mellinInv_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (S : Finset ℕ),
      2 ≤ N → χ.IsPrimitive → (∀ p ∈ S, Nat.Prime p) → (∏ p ∈ S, p) ≤ N →
      ∀ σ x : ℝ, 1 ≤ σ → σ ≤ 2 → 1 < x →
        ‖mellinInv σ (mobiusRiesz χ S) (1 / x)‖ ≤
          D * (Real.log (N : ℝ) + 4) ^ (8 : ℕ) *
            (8 * Real.log (Real.log (N : ℝ) + 4) + 4) ^ n *
            ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * x ^ σ / (Real.log x) ^ n := by
  obtain ⟨D0, hD0, hb0⟩ := mobiusRiesz_iteratedDeriv_bound n
  let J : ℝ := ∫ t, OAI.LargePrimeGaps.decayMajorant t
  refine ⟨(2 * π) ^ n * D0 * (|J| + 1), by positivity, ?_⟩
  intro N q _ χ S hN hχp hS hprod σ x hσ hσ2 hx
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hg := mobiusRieszVertical_contDiff χ S hS hσ
  have hvert_bound : ∀ m : ℕ, ∃ Dm : ℝ, 0 < Dm ∧
      ∀ t : ℝ, ‖iteratedDeriv m (mobiusRieszVertical χ S σ) t‖ ≤
        Dm * OAI.LargePrimeGaps.decayMajorant t := by
    intro m
    obtain ⟨Dm0, hDm0, hbm⟩ := mobiusRiesz_iteratedDeriv_bound m
    let Cfac : ℝ := (2 * π) ^ m * Dm0 * (Real.log (N : ℝ) + 4) ^ (8 : ℕ) *
      (8 * Real.log (Real.log (N : ℝ) + 4) + 4) ^ m * ((q : ℝ) + 2) ^ (1 / 2 : ℝ)
    have hL0_ge : 4 ≤ Real.log (N : ℝ) + 4 := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN)]
    have hRlog_pos : 0 < 8 * Real.log (Real.log (N : ℝ) + 4) + 4 := by
      have : 0 ≤ Real.log (Real.log (N : ℝ) + 4) := Real.log_nonneg (by linarith)
      linarith
    refine ⟨Cfac, by dsimp [Cfac]; positivity, fun t => ?_⟩
    have he : (σ : ℂ) + 2 * π * t * I = (σ : ℂ) + I * ((2 * π * t : ℝ) : ℂ) := by push_cast; ring
    rw [mobiusRieszVertical_iteratedDeriv χ S hS hσ m t, norm_mul, norm_pow, he]
    have hc : ‖(2 : ℂ) * π * I‖ = 2 * π := by simp [abs_of_pos pi_pos]
    rw [hc]
    have ht : (|2 * π * t| + 2) ^ (-(3 / 2 : ℝ)) ≤ OAI.LargePrimeGaps.decayMajorant t := by
      dsimp [OAI.LargePrimeGaps.decayMajorant]
      apply Real.rpow_le_rpow_of_nonpos (by positivity)
      · rw [abs_mul, abs_mul, abs_of_pos pi_pos]
        norm_num; nlinarith [abs_nonneg t, pi_gt_three]
      · norm_num
    have h1 := hbm N q χ S hN hχp hS hprod σ (2 * π * t) hσ hσ2
    calc
      (2 * π) ^ m * ‖iteratedDeriv m (mobiusRiesz χ S) ((σ : ℂ) + I * ((2 * π * t : ℝ) : ℂ))‖
        ≤ (2 * π) ^ m * (Dm0 * (Real.log (N : ℝ) + 4) ^ (8 : ℕ) *
            (8 * Real.log (Real.log (N : ℝ) + 4) + 4) ^ m *
            ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * (|2 * π * t| + 2) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ Cfac * OAI.LargePrimeGaps.decayMajorant t := by
          dsimp [Cfac]
          have hnn : 0 ≤ (2 * π) ^ m * Dm0 * (Real.log (N : ℝ) + 4) ^ (8 : ℕ) *
              (8 * Real.log (Real.log (N : ℝ) + 4) + 4) ^ m * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) := by positivity
          calc
            (2 * π) ^ m * (Dm0 * (Real.log (N : ℝ) + 4) ^ (8 : ℕ) *
                (8 * Real.log (Real.log (N : ℝ) + 4) + 4) ^ m *
                ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * (|2 * π * t| + 2) ^ (-(3 / 2 : ℝ)))
              = ((2 * π) ^ m * Dm0 * (Real.log (N : ℝ) + 4) ^ (8 : ℕ) *
                  (8 * Real.log (Real.log (N : ℝ) + 4) + 4) ^ m *
                  ((q : ℝ) + 2) ^ (1 / 2 : ℝ)) * (|2 * π * t| + 2) ^ (-(3 / 2 : ℝ)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left ht hnn
  have hi : ∀ m : ℕ, Integrable (iteratedDeriv m (mobiusRieszVertical χ S σ)) := by
    intro m
    obtain ⟨Dm, _, hbm⟩ := hvert_bound m
    exact OAI.LargePrimeGaps.integrable_of_decay_bound
      (hg.continuous_iteratedDeriv m (by simp)) hbm
  let Cfac_n : ℝ := (2 * π) ^ n * D0 * (Real.log (N : ℝ) + 4) ^ (8 : ℕ) *
    (8 * Real.log (Real.log (N : ℝ) + 4) + 4) ^ n * ((q : ℝ) + 2) ^ (1 / 2 : ℝ)
  have hL0_ge : 4 ≤ Real.log (N : ℝ) + 4 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN)]
  have hRlog_pos : 0 < 8 * Real.log (Real.log (N : ℝ) + 4) + 4 := by
    have : 0 ≤ Real.log (Real.log (N : ℝ) + 4) := Real.log_nonneg (by linarith)
    linarith
  have hbn_pt : ∀ t : ℝ, ‖iteratedDeriv n (mobiusRieszVertical χ S σ) t‖ ≤
      Cfac_n * OAI.LargePrimeGaps.decayMajorant t := by
    intro t
    have he : (σ : ℂ) + 2 * π * t * I = (σ : ℂ) + I * ((2 * π * t : ℝ) : ℂ) := by push_cast; ring
    rw [mobiusRieszVertical_iteratedDeriv χ S hS hσ n t, norm_mul, norm_pow, he]
    have hc : ‖(2 : ℂ) * π * I‖ = 2 * π := by simp [abs_of_pos pi_pos]
    rw [hc]
    have ht : (|2 * π * t| + 2) ^ (-(3 / 2 : ℝ)) ≤ OAI.LargePrimeGaps.decayMajorant t := by
      dsimp [OAI.LargePrimeGaps.decayMajorant]
      apply Real.rpow_le_rpow_of_nonpos (by positivity)
      · rw [abs_mul, abs_mul, abs_of_pos pi_pos]
        norm_num; nlinarith [abs_nonneg t, pi_gt_three]
      · norm_num
    have h1 := hb0 N q χ S hN hχp hS hprod σ (2 * π * t) hσ hσ2
    have hnn : 0 ≤ Cfac_n := by dsimp [Cfac_n]; positivity
    calc
      (2 * π) ^ n * ‖iteratedDeriv n (mobiusRiesz χ S) ((σ : ℂ) + I * ((2 * π * t : ℝ) : ℂ))‖
        ≤ Cfac_n * (|2 * π * t| + 2) ^ (-(3 / 2 : ℝ)) := by
          dsimp [Cfac_n]
          calc
            _ ≤ (2 * π) ^ n * (D0 * (Real.log (N : ℝ) + 4) ^ (8 : ℕ) *
                  (8 * Real.log (Real.log (N : ℝ) + 4) + 4) ^ n *
                  ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * (|2 * π * t| + 2) ^ (-(3 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = _ := by ring
      _ ≤ Cfac_n * OAI.LargePrimeGaps.decayMajorant t := mul_le_mul_of_nonneg_left ht hnn
  have hb_int : (∫ t, ‖iteratedDeriv n (mobiusRieszVertical χ S σ) t‖) ≤ Cfac_n * J :=
    OAI.LargePrimeGaps.integral_norm_le_of_decay_bound (hg.continuous_iteratedDeriv n (by simp)) hbn_pt
  have hf := OAI.LargePrimeGaps.fourierInv_decay hg hi n hb_int (u := Real.log x)
    (by rwa [abs_of_pos hlog])
  rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0), norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
  have he : -(Real.log (1 / x)) = Real.log x := by simp
  rw [he]
  change (1 / x) ^ (-σ) * ‖𝓕⁻ (mobiusRieszVertical χ S σ) (Real.log x)‖ ≤ _
  rw [one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, neg_neg]
  have hJ : J ≤ |J| + 1 := by linarith [le_abs_self J]
  have hCnn : 0 ≤ Cfac_n := by dsimp [Cfac_n]; positivity
  calc
    x ^ σ * ‖𝓕⁻ (mobiusRieszVertical χ S σ) (Real.log x)‖
      ≤ x ^ σ * (Cfac_n * J / |Real.log x| ^ n) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ ≤ x ^ σ * (Cfac_n * (|J| + 1) / (Real.log x) ^ n) := by
        rw [abs_of_pos hlog]
        gcongr
    _ = ((2 * π) ^ n * D0 * (|J| + 1)) * (Real.log (N : ℝ) + 4) ^ (8 : ℕ) *
          (8 * Real.log (Real.log (N : ℝ) + 4) + 4) ^ n *
          ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * x ^ σ / (Real.log x) ^ n := by
        dsimp [Cfac_n]; ring

lemma mellinInv_congr_line (σ y : ℝ) (f g : ℂ → ℂ)
    (h : ∀ t : ℝ, f ((σ : ℂ) + (t : ℂ) * I) = g ((σ : ℂ) + (t : ℂ) * I)) :
    mellinInv σ f y = mellinInv σ g y := by
  simp only [mellinInv, h]

lemma mobius_weightedPrefix_bound (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (S : Finset ℕ),
      2 ≤ N → χ.IsPrimitive → (∀ p ∈ S, Nat.Prime p) → (∏ p ∈ S, p) ≤ N →
      ∀ y : ℝ, Real.exp 1 ≤ y →
        ‖OAI.LargePrimeGaps.weightedPrefix (omittedMobiusCoeffs χ S) y‖ ≤
          D * (Real.log (N : ℝ) + 4) ^ (8 : ℕ) *
            (8 * Real.log (Real.log (N : ℝ) + 4) + 4) ^ n *
            ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * y ^ 2 / (Real.log y) ^ n := by
  obtain ⟨D0, hD0, hb⟩ := mobiusRiesz_mellinInv_bound n
  refine ⟨Real.exp 1 * D0, by positivity, ?_⟩
  intro N q _ χ S hN hχp hS hprod y hy
  have hy1 : 1 < y := lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9]) hy
  have hy0 : 0 < y := by linarith
  have hlog_ge1 : 1 ≤ Real.log y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hy
  let σ : ℝ := 1 + 1 / Real.log y
  have hσ_gt : 1 < σ := by dsimp [σ]; linarith [div_pos one_pos (by linarith : 0 < Real.log y)]
  have hσ_le2 : σ ≤ 2 := by
    dsimp [σ]
    have : 1 / Real.log y ≤ 1 := (div_le_one (by linarith)).mpr hlog_ge1
    linarith
  have hriesz_eq : OAI.LargePrimeGaps.rieszSum (omittedMobiusCoeffs χ S) y =
      mellinInv σ (mobiusRiesz χ S) (1 / y) := by
    have h1 := OAI.LargePrimeGaps.rieszSum_mellinInv hσ_gt.le hy0 (omittedMobiusCoeffs χ S)
      (omittedMobiusCoeffs_summable χ S (by simpa using hσ_gt))
    rw [← h1]
    exact mellinInv_congr_line σ (1 / y) _ _ (fun t => by
      have hre : (1 : ℝ) < ((σ : ℂ) + (t : ℂ) * I).re := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
          Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
        exact hσ_gt
      exact (mobiusRiesz_eq_LSeries χ S hS hre).symm)
  rw [OAI.LargePrimeGaps.weightedPrefix_eq_mul_rieszSum _ hy0, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0, hriesz_eq]
  have hmb := hb N q χ S hN hχp hS hprod σ y hσ_gt.le hσ_le2 hy1
  have hrpow := OAI.LargePrimeGaps.rpow_one_add_inv_log hy1
  calc
    y * ‖mellinInv σ (mobiusRiesz χ S) (1 / y)‖
      ≤ y * (D0 * (Real.log (N : ℝ) + 4) ^ (8 : ℕ) *
          (8 * Real.log (Real.log (N : ℝ) + 4) + 4) ^ n *
          ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * y ^ σ / (Real.log y) ^ n) :=
        mul_le_mul_of_nonneg_left hmb hy0.le
    _ = (Real.exp 1 * D0) * (Real.log (N : ℝ) + 4) ^ (8 : ℕ) *
          (8 * Real.log (Real.log (N : ℝ) + 4) + 4) ^ n *
          ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * y ^ 2 / (Real.log y) ^ n := by
        dsimp [σ]
        rw [hrpow]; ring

lemma log_le_four_rpow_quarter {u : ℝ} (hu : 1 ≤ u) : Real.log u ≤ 4 * u ^ (1 / 4 : ℝ) := by
  have hu0 : 0 < u := by linarith
  have h1 := Real.log_le_sub_one_of_pos (show 0 < u ^ (1 / 4 : ℝ) by positivity)
  rw [Real.log_rpow hu0] at h1
  linarith

theorem omitted_euler_moebius_sw (δ A B₀ : ℝ) (hδ : 0 < δ) (hA : 0 < A) (hB₀ : 0 ≤ B₀) :
    ∃ C N₀ : ℝ, 0 < C ∧ Real.exp 2 ≤ N₀ ∧
      ∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (x : ℝ),
        N₀ ≤ (N : ℝ) → χ.IsPrimitive → (q : ℝ) ≤ (Real.log (N : ℝ)) ^ B₀ →
        (∀ p ∈ S, Nat.Prime p) → (∏ p ∈ S, p) ≤ N →
        (N : ℝ) ^ δ ≤ x → x ≤ (N : ℝ) →
        ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, omittedMobiusCoeffs χ S n‖ ≤
          C * x / (Real.log (N : ℝ)) ^ A := by
  let m : ℕ := ⌈2 * (A + B₀ / 2 + 12)⌉₊
  have hm_ge : 2 * (A + B₀ / 2 + 12) ≤ (m : ℝ) := Nat.le_ceil _
  let n : ℕ := 2 * m
  obtain ⟨Dw, hDw, hwp⟩ := mobius_weightedPrefix_bound n
  obtain ⟨N_log, hN_log⟩ := Filter.eventually_atTop.mp (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow A hδ)
  let N₀ : ℝ := max (Real.exp 2) (max (Real.exp (4 / δ)) (max N_log 2))
  have hN₀_e2 : Real.exp 2 ≤ N₀ := le_max_left _ _
  have hδ_inv : 0 < 1 / δ := by positivity
  let C1 : ℝ := (2 * Dw * 5 * 5 ^ (8 : ℕ) * (36 * 5 ^ (1 / 4 : ℝ)) ^ n * 3 ^ (1 / 2 : ℝ)) / δ ^ m
  let C2 : ℝ := 1 / δ ^ m + 1
  let C : ℝ := C1 + C2
  have hC : 0 < C := by dsimp [C, C1, C2]; positivity
  refine ⟨C, N₀, hC, hN₀_e2, ?_⟩
  intro N q _ χ S x hN hχp hq hS hprod hx_lo hx_hi
  have hN_ge_e2 : Real.exp 2 ≤ (N : ℝ) := hN₀_e2.trans hN
  have hN_ge_2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ (N : ℝ) := by
      have := Real.exp_one_gt_d9
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) hN_ge_e2
  have hlogN_ge4δ : 4 / δ ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp (4 / δ) ≤ (N : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    rw [← Real.log_exp (4 / δ)]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hlogN_le_pow : (Real.log (N : ℝ)) ^ A ≤ (N : ℝ) ^ δ :=
    hN_log (N : ℝ) (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN)
  have hx_ge_e4 : Real.exp 4 ≤ x := by
    have h1 : Real.exp 4 ≤ (N : ℝ) ^ δ := by
      rw [Real.rpow_def_of_pos hN_pos]
      apply Real.exp_le_exp.mpr
      have : 4 ≤ Real.log (N : ℝ) * δ := by
        have := (div_le_iff₀ hδ).mp hlogN_ge4δ
        linarith
      linarith
    exact h1.trans hx_lo
  have hx_ge_e1 : Real.exp 1 ≤ x :=
    (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 4)).trans hx_ge_e4
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx_ge_e1
  have hlogx_ge4 : 4 ≤ Real.log x := by
    rw [← Real.log_exp 4]
    exact Real.log_le_log (Real.exp_pos 4) hx_ge_e4
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogx_ge_δ : δ * Real.log (N : ℝ) ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN_pos δ) hx_lo
    rw [Real.log_rpow hN_pos] at h1
    linarith
  let h : ℝ := x / (Real.log x) ^ m
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le_x : h ≤ x := by
    dsimp [h]
    exact div_le_self hx_pos.le (one_le_pow₀ (by linarith))
  have huns := OAI.LargePrimeGaps.prefix_unsmoothing (x := x) (h := h) (L := 1)
    hx_pos.le hh_pos zero_le_one (omittedMobiusCoeffs χ S) 0
    (fun k _ => omittedMobiusCoeffs_norm_le χ S k)
  simp only [zero_mul, sub_zero, norm_zero, mul_one, zero_div, add_zero] at huns
  have hlog_xh : Real.log x ≤ Real.log (x + h) :=
    Real.log_le_log hx_pos (by linarith)
  have hwp_x := hwp N q χ S hN_ge_2 hχp hS hprod x hx_ge_e1
  have hwp_xh := hwp N q χ S hN_ge_2 hχp hS hprod (x + h) (by linarith)
  let L0 : ℝ := Real.log (N : ℝ) + 4
  let Rlog : ℝ := 8 * Real.log L0 + 4
  have hL0_le : L0 ≤ 5 * Real.log (N : ℝ) := by dsimp [L0]; linarith
  have hL0_ge1 : 1 ≤ L0 := by dsimp [L0]; linarith
  have hRlog_le : Rlog ≤ 36 * L0 ^ (1 / 4 : ℝ) := by
    have h1 := log_le_four_rpow_quarter hL0_ge1
    have h2 : (1 : ℝ) ≤ L0 ^ (1 / 4 : ℝ) := Real.one_le_rpow hL0_ge1 (by norm_num)
    dsimp [Rlog]; linarith
  have hRlog_le2 : Rlog ≤ 36 * 5 ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by
    calc
      Rlog ≤ 36 * L0 ^ (1 / 4 : ℝ) := hRlog_le
      _ ≤ 36 * (5 * Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by
          gcongr
      _ = 36 * 5 ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by linarith)]; ring
  have hq2_le : ((q : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ 3 ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (B₀ / 2) := by
    have hlogB_ge1 : 1 ≤ (Real.log (N : ℝ)) ^ B₀ :=
      Real.one_le_rpow (by linarith) hB₀
    have hq2 : (q : ℝ) + 2 ≤ 3 * (Real.log (N : ℝ)) ^ B₀ := by linarith
    calc
      ((q : ℝ) + 2) ^ (1 / 2 : ℝ) ≤ (3 * (Real.log (N : ℝ)) ^ B₀) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hq2 (by norm_num)
      _ = 3 ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (B₀ / 2) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by linarith)]
        ring_nf
  have hP_comb :
      Dw * L0 ^ (8 : ℕ) * Rlog ^ n * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) ≤
        (Dw * 5 ^ (8 : ℕ) * (36 * 5 ^ (1 / 4 : ℝ)) ^ n * 3 ^ (1 / 2 : ℝ)) *
          (Real.log (N : ℝ)) ^ ((8 : ℝ) + (m : ℝ) / 2 + B₀ / 2) := by
    have hL0_pow : L0 ^ (8 : ℕ) ≤ 5 ^ (8 : ℕ) * (Real.log (N : ℝ)) ^ (8 : ℕ) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hL0_le 8
    have hRlog_pow : Rlog ^ n ≤ (36 * 5 ^ (1 / 4 : ℝ)) ^ n * (Real.log (N : ℝ)) ^ ((m : ℝ) / 2) := by
      have h1 : Rlog ^ n ≤ (36 * 5 ^ (1 / 4 : ℝ) * (Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) ^ n :=
        pow_le_pow_left₀ (by dsimp [Rlog]; linarith [Real.log_nonneg hL0_ge1]) hRlog_le2 n
      rw [mul_pow, ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ (1 / 4 : ℝ)) n,
        ← Real.rpow_mul (by linarith)] at h1
      have hne : (1 / 4 : ℝ) * (n : ℝ) = (m : ℝ) / 2 := by
        dsimp [n]; push_cast; ring
      rwa [hne] at h1
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
    calc
      Dw * L0 ^ (8 : ℕ) * Rlog ^ n * ((q : ℝ) + 2) ^ (1 / 2 : ℝ)
        ≤ Dw * (5 ^ (8 : ℕ) * (Real.log (N : ℝ)) ^ (8 : ℕ)) *
            ((36 * 5 ^ (1 / 4 : ℝ)) ^ n * (Real.log (N : ℝ)) ^ ((m : ℝ) / 2)) *
            (3 ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (B₀ / 2)) := by
          have hRnn : 0 ≤ Rlog := by dsimp [Rlog]; linarith [Real.log_nonneg hL0_ge1]
          gcongr
      _ = (Dw * 5 ^ (8 : ℕ) * (36 * 5 ^ (1 / 4 : ℝ)) ^ n * 3 ^ (1 / 2 : ℝ)) *
            ((Real.log (N : ℝ)) ^ (8 : ℕ) * (Real.log (N : ℝ)) ^ ((m : ℝ) / 2) *
              (Real.log (N : ℝ)) ^ (B₀ / 2)) := by ring
      _ = (Dw * 5 ^ (8 : ℕ) * (36 * 5 ^ (1 / 4 : ℝ)) ^ n * 3 ^ (1 / 2 : ℝ)) *
            (Real.log (N : ℝ)) ^ ((8 : ℝ) + (m : ℝ) / 2 + B₀ / 2) := by
          congr 1
          rw [← Real.rpow_natCast (Real.log (N : ℝ)) 8, ← Real.rpow_add hlogN_pos,
            ← Real.rpow_add hlogN_pos]
          norm_num
  have hwp_sum :
      (‖OAI.LargePrimeGaps.weightedPrefix (omittedMobiusCoeffs χ S) (x + h)‖ +
        ‖OAI.LargePrimeGaps.weightedPrefix (omittedMobiusCoeffs χ S) x‖) / h ≤
        C1 * x / (Real.log (N : ℝ)) ^ A := by
    have hxh_sq : (x + h) ^ 2 + x ^ 2 ≤ 5 * x ^ 2 := by nlinarith
    have hlogx_pow : (Real.log x) ^ n = (Real.log x) ^ m * (Real.log x) ^ m := by
      dsimp [n]; rw [two_mul, pow_add]
    have hterm_xh :
        ‖OAI.LargePrimeGaps.weightedPrefix (omittedMobiusCoeffs χ S) (x + h)‖ ≤
          Dw * L0 ^ (8 : ℕ) * Rlog ^ n * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * (x + h) ^ 2 / (Real.log x) ^ n := by
      apply hwp_xh.trans
      have hRnn : 0 ≤ Rlog := by dsimp [Rlog]; linarith [Real.log_nonneg hL0_ge1]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hlogx_pos n)
        (pow_le_pow_left₀ hlogx_pos.le hlog_xh n)
    have hnum_sum :
        ‖OAI.LargePrimeGaps.weightedPrefix (omittedMobiusCoeffs χ S) (x + h)‖ +
          ‖OAI.LargePrimeGaps.weightedPrefix (omittedMobiusCoeffs χ S) x‖ ≤
          Dw * L0 ^ (8 : ℕ) * Rlog ^ n * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * (5 * x ^ 2) / (Real.log x) ^ n := by
      have hfac_nn : 0 ≤ Dw * L0 ^ (8 : ℕ) * Rlog ^ n * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) := by
        have hRnn : 0 ≤ Rlog := by dsimp [Rlog]; linarith [Real.log_nonneg hL0_ge1]
        positivity
      calc
        _ ≤ Dw * L0 ^ (8 : ℕ) * Rlog ^ n * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * (x + h) ^ 2 / (Real.log x) ^ n +
            Dw * L0 ^ (8 : ℕ) * Rlog ^ n * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * x ^ 2 / (Real.log x) ^ n := by
          exact add_le_add hterm_xh hwp_x
        _ = Dw * L0 ^ (8 : ℕ) * Rlog ^ n * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * ((x + h) ^ 2 + x ^ 2) / (Real.log x) ^ n := by
          ring
        _ ≤ _ := by gcongr
    have hdiv_h :
        (Dw * L0 ^ (8 : ℕ) * Rlog ^ n * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * (5 * x ^ 2) / (Real.log x) ^ n) / h =
          Dw * L0 ^ (8 : ℕ) * Rlog ^ n * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * (5 * x) / (Real.log x) ^ m := by
      dsimp [h]
      rw [hlogx_pow]
      field_simp [hx_pos.ne', hlogx_pos.ne']
    have hlogx_m : δ ^ m * (Real.log (N : ℝ)) ^ m ≤ (Real.log x) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hlogx_ge_δ m
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
    have hexp_drop :
        (Real.log (N : ℝ)) ^ ((8 : ℝ) + (m : ℝ) / 2 + B₀ / 2) / (Real.log (N : ℝ)) ^ m ≤
          1 / (Real.log (N : ℝ)) ^ A := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      rw [← Real.rpow_natCast (Real.log (N : ℝ)) m, ← Real.rpow_add hlogN_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc
      (‖OAI.LargePrimeGaps.weightedPrefix (omittedMobiusCoeffs χ S) (x + h)‖ +
          ‖OAI.LargePrimeGaps.weightedPrefix (omittedMobiusCoeffs χ S) x‖) / h
        ≤ (Dw * L0 ^ (8 : ℕ) * Rlog ^ n * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * (5 * x ^ 2) / (Real.log x) ^ n) / h :=
          div_le_div_of_nonneg_right hnum_sum hh_pos.le
      _ = Dw * L0 ^ (8 : ℕ) * Rlog ^ n * ((q : ℝ) + 2) ^ (1 / 2 : ℝ) * (5 * x) / (Real.log x) ^ m := hdiv_h
      _ ≤ ((Dw * 5 ^ (8 : ℕ) * (36 * 5 ^ (1 / 4 : ℝ)) ^ n * 3 ^ (1 / 2 : ℝ)) *
            (Real.log (N : ℝ)) ^ ((8 : ℝ) + (m : ℝ) / 2 + B₀ / 2)) * (5 * x) /
            (δ ^ m * (Real.log (N : ℝ)) ^ m) := by
          apply div_le_div₀ (by positivity) _ (by positivity) hlogx_m
          exact mul_le_mul_of_nonneg_right hP_comb (by positivity)
      _ = ((Dw * 5 * 5 ^ (8 : ℕ) * (36 * 5 ^ (1 / 4 : ℝ)) ^ n * 3 ^ (1 / 2 : ℝ)) / δ ^ m) * x *
            ((Real.log (N : ℝ)) ^ ((8 : ℝ) + (m : ℝ) / 2 + B₀ / 2) / (Real.log (N : ℝ)) ^ m) := by
          ring
      _ ≤ ((Dw * 5 * 5 ^ (8 : ℕ) * (36 * 5 ^ (1 / 4 : ℝ)) ^ n * 3 ^ (1 / 2 : ℝ)) / δ ^ m) * x *
            (1 / (Real.log (N : ℝ)) ^ A) := by
          gcongr
      _ ≤ C1 * x / (Real.log (N : ℝ)) ^ A := by
          dsimp [C1]
          have hnn : 0 ≤ (Dw * 5 * 5 ^ (8 : ℕ) * (36 * 5 ^ (1 / 4 : ℝ)) ^ n * 3 ^ (1 / 2 : ℝ)) / δ ^ m *
              x / (Real.log (N : ℝ)) ^ A := by positivity
          have heq1 : ((Dw * 5 * 5 ^ (8 : ℕ) * (36 * 5 ^ (1 / 4 : ℝ)) ^ n * 3 ^ (1 / 2 : ℝ)) / δ ^ m) * x *
              (1 / (Real.log (N : ℝ)) ^ A) =
              ((Dw * 5 * 5 ^ (8 : ℕ) * (36 * 5 ^ (1 / 4 : ℝ)) ^ n * 3 ^ (1 / 2 : ℝ)) / δ ^ m) * x /
              (Real.log (N : ℝ)) ^ A := by ring
          have heq2 : (2 * Dw * 5 * 5 ^ (8 : ℕ) * (36 * 5 ^ (1 / 4 : ℝ)) ^ n * 3 ^ (1 / 2 : ℝ)) / δ ^ m * x /
              (Real.log (N : ℝ)) ^ A =
              2 * (((Dw * 5 * 5 ^ (8 : ℕ) * (36 * 5 ^ (1 / 4 : ℝ)) ^ n * 3 ^ (1 / 2 : ℝ)) / δ ^ m) * x /
              (Real.log (N : ℝ)) ^ A) := by ring
          rw [heq1, heq2]
          linarith
  have hh_bound : h + 1 ≤ C2 * x / (Real.log (N : ℝ)) ^ A := by
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
    have hlogx_m : δ ^ m * (Real.log (N : ℝ)) ^ m ≤ (Real.log x) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hlogx_ge_δ m
    have hpow_A : (Real.log (N : ℝ)) ^ A ≤ (Real.log (N : ℝ)) ^ m := by
      rw [← Real.rpow_natCast (Real.log (N : ℝ)) m]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hh_le : h ≤ (1 / δ ^ m) * x / (Real.log (N : ℝ)) ^ A := by
      dsimp [h]
      have hden : δ ^ m * (Real.log (N : ℝ)) ^ A ≤ (Real.log x) ^ m :=
        (mul_le_mul_of_nonneg_left hpow_A (by positivity)).trans hlogx_m
      calc
        x / (Real.log x) ^ m ≤ x / (δ ^ m * (Real.log (N : ℝ)) ^ A) :=
          div_le_div_of_nonneg_left hx_pos.le (by positivity) hden
        _ = (1 / δ ^ m) * x / (Real.log (N : ℝ)) ^ A := by ring
    have h1_le : 1 ≤ x / (Real.log (N : ℝ)) ^ A := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact hlogN_le_pow.trans hx_lo
    dsimp [C2]
    have hsum : (1 / δ ^ m) * x / (Real.log (N : ℝ)) ^ A + x / (Real.log (N : ℝ)) ^ A =
        (1 / δ ^ m + 1) * x / (Real.log (N : ℝ)) ^ A := by ring
    linarith
  calc
    ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, omittedMobiusCoeffs χ S n‖
      ≤ (‖OAI.LargePrimeGaps.weightedPrefix (omittedMobiusCoeffs χ S) (x + h)‖ +
          ‖OAI.LargePrimeGaps.weightedPrefix (omittedMobiusCoeffs χ S) x‖) / h + (h + 1) := huns
    _ ≤ C1 * x / (Real.log (N : ℝ)) ^ A + C2 * x / (Real.log (N : ℝ)) ^ A := by
        exact add_le_add hwp_sum hh_bound
    _ = C * x / (Real.log (N : ℝ)) ^ A := by dsimp [C]; ring

theorem omitted_euler_moebius_sw_Ioc (δ A B₀ : ℝ) (hδ : 0 < δ) (hA : 0 < A) (hB₀ : 0 ≤ B₀) :
    ∃ C N₀ : ℝ, 0 < C ∧ Real.exp 2 ≤ N₀ ∧
      ∀ (N q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (x : ℝ),
        N₀ ≤ (N : ℝ) → χ.IsPrimitive → (q : ℝ) ≤ (Real.log (N : ℝ)) ^ B₀ →
        (∀ p ∈ S, Nat.Prime p) → (∏ p ∈ S, p) ≤ N →
        (N : ℝ) ^ δ ≤ x → 2 * x ≤ (N : ℝ) →
        ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, omittedMobiusCoeffs χ S n‖ ≤
          C * x / (Real.log (N : ℝ)) ^ A := by
  obtain ⟨C0, N₀, hC0, hN₀, hsw⟩ := omitted_euler_moebius_sw δ A B₀ hδ hA hB₀
  refine ⟨3 * C0, N₀, by positivity, hN₀, ?_⟩
  intro N q _ χ S x hN hχp hq hS hprod hx_lo h2x_hi
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [Real.exp_pos 2]) δ) hx_lo
  have hx_hi : x ≤ (N : ℝ) := by linarith
  have h2x_lo : (N : ℝ) ^ δ ≤ 2 * x := by linarith
  have hfloor : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
  have hsplit : Finset.Ioc 0 ⌊2 * x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊ := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ioc 0 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Ioc] at hk1 hk2
    omega
  have hdiff : ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, omittedMobiusCoeffs χ S n =
      (∑ n ∈ Finset.Ioc 0 ⌊2 * x⌋₊, omittedMobiusCoeffs χ S n) -
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, omittedMobiusCoeffs χ S n) := by
    rw [hsplit, Finset.sum_union hdisj]
    ring
  rw [hdiff]
  have h1 := hsw N q χ S (2 * x) hN hχp hq hS hprod h2x_lo h2x_hi
  have h2 := hsw N q χ S x hN hχp hq hS hprod hx_lo hx_hi
  calc
    ‖(∑ n ∈ Finset.Ioc 0 ⌊2 * x⌋₊, omittedMobiusCoeffs χ S n) -
        (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, omittedMobiusCoeffs χ S n)‖
      ≤ ‖∑ n ∈ Finset.Ioc 0 ⌊2 * x⌋₊, omittedMobiusCoeffs χ S n‖ +
        ‖∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, omittedMobiusCoeffs χ S n‖ := norm_sub_le _ _
    _ ≤ C0 * (2 * x) / (Real.log (N : ℝ)) ^ A + C0 * x / (Real.log (N : ℝ)) ^ A := by
        exact add_le_add h1 h2
    _ = 3 * C0 * x / (Real.log (N : ℝ)) ^ A := by ring

theorem moebius_dyadic_sum_bound (δ A : ℝ) (hδ : 0 < δ) (hA : 0 < A) :
    ∃ C N₀ : ℝ, 0 < C ∧ Real.exp 2 ≤ N₀ ∧
      ∀ (N L : ℕ), N₀ ≤ (N : ℝ) → (N : ℝ) ^ δ ≤ (L : ℝ) → 2 * (L : ℝ) ≤ (N : ℝ) →
        |∑ n ∈ Finset.Ioc L (2 * L), (ArithmeticFunction.moebius n : ℝ)| ≤
          C * (L : ℝ) / (Real.log (N : ℝ)) ^ A := by
  obtain ⟨C, N₀, hC, hN₀, hsw⟩ := omitted_euler_moebius_sw_Ioc δ A 0 hδ hA le_rfl
  refine ⟨C, N₀, hC, hN₀, ?_⟩
  intro N L hN hL_lo h2L_hi
  have hN_ge_2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ (N : ℝ) := by
      have := Real.exp_one_gt_d9
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [hN₀.trans hN]
    exact_mod_cast this
  have hq1 : ((1 : ℕ) : ℝ) ≤ (Real.log (N : ℝ)) ^ (0 : ℝ) := by simp
  have hprim : (1 : DirichletCharacter ℂ 1).IsPrimitive := by
    simp [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one]
  have h := hsw N 1 (1 : DirichletCharacter ℂ 1) ∅ (L : ℝ) hN hprim hq1
    (by simp) (by simp; omega) hL_lo h2L_hi
  have hfl1 : ⌊(L : ℝ)⌋₊ = L := Nat.floor_natCast L
  have hfl2 : ⌊2 * (L : ℝ)⌋₊ = 2 * L := by
    rw [show 2 * (L : ℝ) = ((2 * L : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  rw [hfl1, hfl2] at h
  have hsum_eq : ∑ n ∈ Finset.Ioc L (2 * L), omittedMobiusCoeffs (1 : DirichletCharacter ℂ 1) ∅ n =
      ((∑ n ∈ Finset.Ioc L (2 * L), (ArithmeticFunction.moebius n : ℝ) : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro n _
    simp [omittedMobiusCoeffs]
  rw [hsum_eq, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

end Z9OmittedEulerSW
