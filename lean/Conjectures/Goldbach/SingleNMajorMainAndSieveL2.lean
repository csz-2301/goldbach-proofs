import Mathlib
import Conjectures.Goldbach.CentralSieveUpper

/-!
# Major-arc main term and Selberg sieve L2 bound for single-N quadratic shifts

Proves `Conjectures.Goldbach.SingleNMajorMainAndSieveL2` using:
1. Double summation by parts for the smooth major-arc exponential sum `V(β)`,
   exact parity reduction of the `(q₁, q₂)` Ramanujan weights, block-averaging
   for smooth sums in quadratic residue classes, and telescoping Euler-product
   lower bounds for the singular series.
2. `Conjectures.Goldbach.CentralSieveUpper` for the pointwise Goldbach Selberg
   sieve upper bound `R_W(N - 2m^2) ≤ C₁ * N * singular(N - 2m^2)`, combined with
   a three-zone prime split (`p ≤ (log log N)^20`, `(log log N)^20 < p ≤ log N`,
   `p > log N`) for the L2 moment `∑_{m=1}^M singular(N - 2m^2)^2 ≤ C₂ * M`.
-/

namespace Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux

open scoped BigOperators
open Finset Filter Topology MeasureTheory

noncomputable section

/-! ## Section 1: Exponential character, prime reciprocal sums, and quadratic roots -/

def e (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * e (-y) := by
  rw [sub_eq_add_neg, e_add]

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : (((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I) = (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_nat (k : ℕ) : e (k : ℝ) = 1 := by
  simpa using e_int (k : ℤ)

lemma continuous_e : Continuous e := by
  unfold e
  fun_prop

lemma continuous_sum_complex {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s his ih =>
    have hrew : (fun x => ∑ j ∈ insert i s, f j x) =
        (fun x => f i x + ∑ j ∈ s, f j x) := by
      ext x; exact Finset.sum_insert his
    rw [hrew]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)

lemma squarefree_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p t hpt ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpt]
    have hcop : p.Coprime (∏ q ∈ t, q) := Nat.Coprime.prod_right fun q hq =>
      (hp.coprime_iff_not_dvd).mpr fun hdvd =>
        hpt ((Nat.prime_dvd_prime_iff_eq hp (ht q hq)).mp hdvd ▸ hq)
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih ht⟩

lemma primeFactors_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p t hpt ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have ht0 : (∏ q ∈ t, q) ≠ 0 := (Finset.prod_pos fun q hq => (ht q hq).pos).ne'
    rw [Finset.prod_insert hpt, Nat.primeFactors_mul hp.ne_zero ht0, hp.primeFactors, ih ht]
    ext x; simp

lemma prime_dvd_finset_prod_iff {p : ℕ} (hp : p.Prime) {s : Finset ℕ} :
    p ∣ (∏ q ∈ s, q) ↔ ∃ q ∈ s, p ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, hp.dvd_mul, ih]
    simp

lemma moebius_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ((ArithmeticFunction.moebius (∏ p ∈ s, p) : ℤ) : ℝ) = ∏ _p ∈ s, (-1 : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p t hpt ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p t)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ t, q) := Nat.Coprime.prod_right fun q hq =>
      (hp.coprime_iff_not_dvd).mpr fun hdvd =>
        hpt ((Nat.prime_dvd_prime_iff_eq hp (ht q hq)).mp hdvd ▸ hq)
    rw [Finset.prod_insert hpt, Finset.prod_insert hpt,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp]
    push_cast
    rw [ih ht]

lemma intervalIntegrable_finset_sum_complex {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IntervalIntegrable.zero]
  | @insert i s his ih =>
    have hrew : (fun x => ∑ j ∈ insert i s, f j x) = (fun x => f i x + ∑ j ∈ s, f j x) := by
      ext x; exact Finset.sum_insert his
    rw [hrew]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma integral_finset_sum_complex {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    intervalIntegral (fun x => ∑ i ∈ s, f i x) a b volume =
      ∑ i ∈ s, intervalIntegral (f i) a b volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, IntervalIntegrable (f j) volume a b :=
      fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hsum : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b :=
      intervalIntegrable_finset_sum_complex s hs
    have hrew : (fun x => ∑ j ∈ insert i s, f j x) =
        (fun x => f i x + ∑ j ∈ s, f j x) := by
      ext x; exact Finset.sum_insert his
    rw [hrew, intervalIntegral.integral_add hi hsum, Finset.sum_insert his, ih hs]

lemma integral_e_int (k : ℤ) :
    intervalIntegral (fun β : ℝ => e ((k : ℝ) * β)) (-(1 / 2 : ℝ)) (1 / 2 : ℝ) volume =
      if k = 0 then (1 : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, zero_mul, e_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    norm_num
  · set c : ℂ := ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := by
      apply mul_ne_zero _ Complex.I_ne_zero
      norm_cast
      have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) hk'
    have hderiv : ∀ x ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2 : ℝ),
        HasDerivAt (fun β : ℝ => Complex.exp (c * (β : ℂ)) / c) (e ((k : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun β : ℝ => c * (β : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := h1.cexp
      have h3 := h2.div_const c
      have hval : Complex.exp (c * (x : ℂ)) * c / c = e ((k : ℝ) * x) := by
        rw [mul_div_cancel_right₀ _ hc]
        unfold e
        congr 1
        dsimp only [c]
        push_cast
        ring
      rwa [hval] at h3
    have hint : IntervalIntegrable (fun β : ℝ => e ((k : ℝ) * β)) volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
      (continuous_e.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hval1 : Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) = (-1 : ℂ) ^ k := by
      have harg : c * ((1 / 2 : ℝ) : ℂ) = (k : ℂ) * (↑Real.pi * Complex.I) := by
        dsimp [c]; push_cast; ring
      rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hval2 : Complex.exp (c * ((-(1 / 2 : ℝ) : ℝ) : ℂ)) = (-1 : ℂ) ^ (-k) := by
      have harg : c * ((-(1 / 2 : ℝ) : ℝ) : ℂ) = ((-k : ℤ) : ℂ) * (↑Real.pi * Complex.I) := by
        dsimp [c]; push_cast; ring
      rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [hval1, hval2]
    have hneg : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    rw [hneg, sub_self]

lemma norm_e_sub_one_ge {β : ℝ} (hβ : |β| ≤ 1 / 2) : 4 * |β| ≤ ‖e β - 1‖ := by
  have hnorm : ‖e β - 1‖ = 2 * |Real.sin (Real.pi * β)| := by
    have h1 : e β - 1 = e (β / 2) * (e (β / 2) - e (-(β / 2))) := by
      rw [mul_sub, ← e_add, ← e_add]
      have ha : β / 2 + β / 2 = β := by ring
      have hb : β / 2 + -(β / 2) = 0 := by ring
      rw [ha, hb, e_zero]
    rw [h1, norm_mul, norm_e, one_mul]
    have h2 : e (β / 2) - e (-(β / 2)) = (2 * Complex.I) * (Real.sin (Real.pi * β) : ℂ) := by
      unfold e
      set t : ℝ := Real.pi * β
      have ha : (((2 * Real.pi * (β / 2) : ℝ) : ℂ) * Complex.I) = (t : ℂ) * Complex.I := by
        dsimp only [t]; push_cast; ring
      have hb : (((2 * Real.pi * (-(β / 2)) : ℝ) : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I := by
        dsimp only [t]; push_cast; ring
      rw [ha, hb, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
      ring
    rw [h2, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [hnorm]
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : |Real.sin (Real.pi * β)| = Real.sin (Real.pi * |β|) := by
    rcases le_total 0 β with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi.le h)
      have hle : β ≤ 1 / 2 := by simpa [abs_of_nonneg h] using hβ
      nlinarith
    · rw [abs_of_nonpos h]
      have hsin_neg : Real.sin (Real.pi * β) = -Real.sin (Real.pi * (-β)) := by
        rw [mul_neg, Real.sin_neg, neg_neg]
      rw [hsin_neg, abs_neg, abs_of_nonneg]
      apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi.le (neg_nonneg.mpr h))
      have hle : -β ≤ 1 / 2 := by simpa [abs_of_nonpos h] using hβ
      nlinarith
  rw [habs]
  have harg_nn : 0 ≤ Real.pi * |β| := mul_nonneg hpi.le (abs_nonneg β)
  have harg_le : Real.pi * |β| ≤ Real.pi / 2 := by nlinarith
  have hsin := Real.mul_le_sin harg_nn harg_le
  have hsimp : 2 / Real.pi * (Real.pi * |β|) = 2 * |β| := by
    field_simp [Real.pi_ne_zero]
  linarith

/-! ### Elementary Chebyshev bound for dyadic prime reciprocal sums -/

lemma centralBinom_le_four_pow (m : ℕ) : Nat.choose (2 * m) m ≤ 4 ^ m := by
  have h1 : Nat.choose (2 * m) m ≤ ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  rw [Nat.sum_range_choose (2 * m)] at h1
  have h2 : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  omega

lemma prod_primes_Ioc_dvd_centralBinom (m : ℕ) :
    (∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p) ∣ Nat.choose (2 * m) m := by
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.prime
  · intro p hp
    obtain ⟨hmem, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hmem
    have hdvd_num : p ∣ (2 * m).factorial := hprime.dvd_factorial.mpr hle
    have hndvd_den : ¬ p ∣ m.factorial := by
      rw [hprime.dvd_factorial]
      omega
    have hndvd_den2 : ¬ p ∣ (m.factorial * m.factorial) := by
      intro h
      rcases hprime.dvd_mul.mp h with h1 | h1 <;> exact hndvd_den h1
    have hfac : Nat.choose (2 * m) m * (m.factorial * m.factorial) = (2 * m).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      have hsub : 2 * m - m = m := by omega
      rw [hsub] at h
      linarith [mul_assoc (Nat.choose (2 * m) m) m.factorial m.factorial]
    rw [← hfac] at hdvd_num
    rcases hprime.dvd_mul.mp hdvd_num with h1 | h2
    · exact h1
    · exact (hndvd_den2 h2).elim

lemma sum_prime_inv_dyadic (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      2 / (k : ℝ) := by
  set S := (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  have h2k_eq : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hdvd : (∏ p ∈ S, p) ∣ Nat.choose (2 * 2 ^ k) (2 ^ k) := by
    simpa only [S, h2k_eq] using prod_primes_Ioc_dvd_centralBinom (2 ^ k)
  have hcb_pos : 0 < Nat.choose (2 * 2 ^ k) (2 ^ k) :=
    Nat.choose_pos (by omega)
  have hprod_le : (∏ p ∈ S, p) ≤ 4 ^ (2 ^ k) :=
    (Nat.le_of_dvd hcb_pos hdvd).trans (centralBinom_le_four_pow (2 ^ k))
  have hpow_le : (2 ^ k) ^ S.card ≤ ∏ p ∈ S, p := by
    calc (2 ^ k) ^ S.card = ∏ _p ∈ S, (2 ^ k) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp =>
        le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have h2pow : 2 ^ (k * S.card) ≤ 2 ^ (2 * 2 ^ k) := by
    have h1 : (2 ^ k) ^ S.card = 2 ^ (k * S.card) := by rw [← pow_mul]
    have h2 : 4 ^ (2 ^ k) = 2 ^ (2 * 2 ^ k) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [← h1, ← h2]
    exact hpow_le.trans hprod_le
  have hcard : k * S.card ≤ 2 * 2 ^ k :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2pow
  have hsum_le : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ≤ (S.card : ℝ) / (2 ^ k : ℝ) := by
    calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
        ≤ ∑ _p ∈ S, (1 : ℝ) / (2 ^ k : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hgt : 2 ^ k < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hgt.le)
      _ = (S.card : ℝ) / (2 ^ k : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
      ≤ (S.card : ℝ) / (2 ^ k : ℝ) := hsum_le
    _ ≤ 2 / (k : ℝ) := by
        rw [div_le_div_iff₀ h2k_pos hk_pos]
        have hcardR : (k : ℝ) * (S.card : ℝ) ≤ 2 * (2 ^ k : ℝ) := by exact_mod_cast hcard
        linarith

lemma harmonic_sum_le_log_add_one (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ≤ Real.log (K : ℝ) + 1 := by
  induction K with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · norm_num
    · have hm : 1 ≤ m + 1 := by omega
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hm2.ne' hm1.ne']
        have h1 : 1 - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) = 1 / ((m + 2 : ℕ) : ℝ) := by
          field_simp [hm2.ne']; push_cast; ring
        have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hm2 hm1)
        rw [inv_div, h1] at hlog
        exact hlog
      linarith [ih hm]

lemma sum_prime_inv_le (x : ℕ) (hx : 4 ≤ x) :
    ∑ p ∈ (Finset.Icc 2 x).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      2 * Real.log (Real.log (x : ℝ)) + 6 := by
  set K := Nat.log 2 x
  have hK2 : 2 ≤ K := by
    have : 2 ^ 2 ≤ x := by omega
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr this
  have hx_lt : x < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hsub : (Finset.Icc 2 x).filter Nat.Prime ⊆
      {2} ∪ (Finset.Icc 1 K).biUnion (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
    intro p hp
    obtain ⟨hmem, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp2, hpx⟩ := Finset.mem_Icc.mp hmem
    by_cases hp2eq : p = 2
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr hp2eq)
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      have hp3 : 3 ≤ p := by omega
      set j := Nat.log 2 (p - 1)
      have hj_pos : 1 ≤ j := by
        have : 2 ^ 1 ≤ p - 1 := by omega
        exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr this
      have hj_le : j ≤ K := by
        exact Nat.log_mono_right (by omega : p - 1 ≤ x)
      have hj_lo : 2 ^ j < p := by
        have h1 : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
        omega
      have hj_hi : p ≤ 2 ^ (j + 1) := by
        have h1 : p - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (p - 1)
        omega
      exact ⟨j, Finset.mem_Icc.mpr ⟨hj_pos, hj_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hj_lo, hj_hi⟩, hprime⟩⟩
  have hsum1 : ∑ p ∈ (Finset.Icc 2 x).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      (1 : ℝ) / 2 + ∑ k ∈ Finset.Icc 1 K,
        ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    calc ∑ p ∈ (Finset.Icc 2 x).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ ({2} ∪ (Finset.Icc 1 K).biUnion (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime)),
            (1 : ℝ) / (p : ℝ) := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (∑ p ∈ ({2} : Finset ℕ), (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ (Finset.Icc 1 K).biUnion (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime),
            (1 : ℝ) / (p : ℝ) := sum_union_le_of_nonneg (fun _ => by positivity)
      _ ≤ (1 : ℝ) / 2 + ∑ k ∈ Finset.Icc 1 K,
            ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
          simp only [Finset.sum_singleton, Nat.cast_ofNat]
          gcongr
          exact sum_biUnion_le_of_nonneg (fun _ => by positivity)
  have hsum2 : ∑ k ∈ Finset.Icc 1 K,
      ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      2 * (Real.log (K : ℝ) + 1) := by
    calc _ ≤ ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum fun k hk => sum_prime_inv_dyadic k (Finset.mem_Icc.mp hk).1
      _ = 2 * ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 2 * (Real.log (K : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_sum_le_log_add_one K (by omega)) (by norm_num)
  have hK_le : (K : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 := by
    have h2K : (2 : ℝ) ^ K ≤ (x : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : x ≠ 0)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog := Real.log_le_log (by positivity) h2K
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hlog2).mpr hlog
  have hlogK : Real.log (K : ℝ) ≤ Real.log (Real.log (x : ℝ)) + 1 := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
    have hlx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    have hle2 : (K : ℝ) ≤ 2 * Real.log (x : ℝ) := by
      calc (K : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 := hK_le
        _ ≤ Real.log (x : ℝ) / (1 / 2) := div_le_div_of_nonneg_left hlx_pos.le (by norm_num) hlog2.le
        _ = 2 * Real.log (x : ℝ) := by ring
    calc Real.log (K : ℝ) ≤ Real.log (2 * Real.log (x : ℝ)) := Real.log_le_log hK_pos hle2
      _ = Real.log 2 + Real.log (Real.log (x : ℝ)) := Real.log_mul two_ne_zero hlx_pos.ne'
      _ ≤ Real.log (Real.log (x : ℝ)) + 1 := by linarith [Real.log_two_lt_d9]
  linarith

lemma sum_inv_sq_tail (z L : ℕ) (hz : 1 ≤ z) :
    ∑ n ∈ Finset.Ioc z L, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / (z : ℝ) := by
  by_cases h : z ≤ L
  · have hstep : ∀ n ∈ Finset.Ioc z L,
        (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      obtain ⟨hgt, _⟩ := Finset.mem_Ioc.mp hn
      have hn1 : 1 ≤ n - 1 := by omega
      have ha : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn1
      have hb : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [div_sub_div _ _ ha.ne' hb.ne', hcast]
      have hnum : 1 * (n : ℝ) - ((n : ℝ) - 1) * 1 = 1 := by ring
      rw [hnum]
      apply one_div_le_one_div_of_le (by nlinarith)
      nlinarith
    have htele : ∀ m : ℕ, ∑ n ∈ Finset.Ioc z (z + m),
        (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
        1 / (z : ℝ) - 1 / ((z + m : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.Ioc z (z + (k + 1)) = insert (z + k + 1) (Finset.Ioc z (z + k)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih]
        have hsub : z + k + 1 - 1 = z + k := by omega
        rw [hsub]
        have heq : z + (k + 1) = z + k + 1 := by omega
        rw [heq]; ring
    have hL : L = z + (L - z) := by omega
    calc ∑ n ∈ Finset.Ioc z L, (1 : ℝ) / ((n : ℝ) ^ 2)
        ≤ ∑ n ∈ Finset.Ioc z L, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := Finset.sum_le_sum hstep
      _ = 1 / (z : ℝ) - 1 / ((L : ℕ) : ℝ) := by
          conv_lhs => rw [hL]
          rw [htele (L - z), ← hL]
      _ ≤ 1 / (z : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (L : ℝ) by positivity]
  · have hemp : Finset.Ioc z L = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

lemma sum_inv_sq_Icc_le_two (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 2 := by
  by_cases hM : M = 0
  · subst hM; simp
  · have hsplit : Finset.Icc 1 M = insert 1 (Finset.Ioc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail := sum_inv_sq_tail 1 M le_rfl
    norm_num at htail ⊢
    linarith

lemma sum_inv_cube_tail (z L : ℕ) (hz : 1 ≤ z) :
    ∑ n ∈ Finset.Ioc z L, (1 : ℝ) / ((n : ℝ) ^ 3) ≤ 1 / ((z : ℝ) ^ 2) := by
  calc ∑ n ∈ Finset.Ioc z L, (1 : ℝ) / ((n : ℝ) ^ 3)
      ≤ ∑ n ∈ Finset.Ioc z L, (1 / (z : ℝ)) * (1 / ((n : ℝ) ^ 2)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hgt : z < n := (Finset.mem_Ioc.mp hn).1
        have hzR : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hzn : (z : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt.le
        rw [one_div_mul_one_div]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [sq_nonneg (n : ℝ)]
    _ = (1 / (z : ℝ)) * ∑ n ∈ Finset.Ioc z L, (1 : ℝ) / ((n : ℝ) ^ 2) := by
        rw [← Finset.mul_sum]
    _ ≤ (1 / (z : ℝ)) * (1 / (z : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_tail z L hz) (by positivity)
    _ = 1 / ((z : ℝ) ^ 2) := by ring

/-! ### Quadratic root counting mod d and residue class counting -/

def quadRootCount (K d : ℕ) : ℕ :=
  ((Finset.range d).filter (fun x => (x * x) % d = K % d)).card

lemma quadRootCount_one (K : ℕ) : quadRootCount K 1 = 1 := by
  simp [quadRootCount, Nat.mod_one]

lemma quadRootCount_eq_zmod_card (K d : ℕ) [NeZero d] :
    quadRootCount K d = (Finset.univ.filter (fun x : ZMod d => x * x = (K : ZMod d))).card := by
  unfold quadRootCount
  refine Finset.card_bij (fun x _ => (x : ZMod d)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨hxr, hmod⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
    exact hmod
  · intro a ha b hb hab
    have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have h1 : a % d = b % d := (ZMod.natCast_eq_natCast_iff a b d).mp hab
    rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h1
  · intro y hy
    have hy' := (Finset.mem_filter.mp hy).2
    refine ⟨y.val, ?_, ZMod.natCast_zmod_val y⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_range.mpr (ZMod.val_lt y), ?_⟩
    change (y.val * y.val) ≡ K [MOD d]
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact hy'

lemma quadRootCount_prime_le (K p : ℕ) (hp : p.Prime) : quadRootCount K p ≤ 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [quadRootCount_eq_zmod_card]
  set S := Finset.univ.filter (fun x : ZMod p => x * x = (K : ZMod p))
  by_cases hne : S.Nonempty
  · obtain ⟨a, ha⟩ := hne
    have ha_eq : a * a = (K : ZMod p) := (Finset.mem_filter.mp ha).2
    have hsub : S ⊆ ({a, -a} : Finset (ZMod p)) := by
      intro x hx
      have hx_eq : x * x = (K : ZMod p) := (Finset.mem_filter.mp hx).2
      have hzero : (x - a) * (x + a) = 0 := by linear_combination hx_eq - ha_eq
      rcases mul_eq_zero.mp hzero with h1 | h2
      · have hxa : x = a := sub_eq_zero.mp h1
        simp [hxa]
      · have hxa : x = -a := eq_neg_of_add_eq_zero_left h2
        simp [hxa]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

lemma quadRootCount_mul (K a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    quadRootCount K (a * b) = quadRootCount K a * quadRootCount K b := by
  haveI : NeZero a := ⟨ha.ne'⟩
  haveI : NeZero b := ⟨hb.ne'⟩
  haveI : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  rw [quadRootCount_eq_zmod_card, quadRootCount_eq_zmod_card, quadRootCount_eq_zmod_card]
  rw [← Finset.card_product]
  let eCR := ZMod.chineseRemainder hab
  refine Finset.card_bij (fun x _ => eCR x) ?_ ?_ ?_
  · intro x hx
    have hxx : x * x = (K : ZMod (a * b)) := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    have hmap : eCR (x * x) = eCR (K : ZMod (a * b)) := congrArg eCR hxx
    rw [map_mul, map_natCast] at hmap
    have h1 := congrArg Prod.fst hmap
    have h2 := congrArg Prod.snd hmap
    exact ⟨⟨Finset.mem_univ _, h1⟩, ⟨Finset.mem_univ _, h2⟩⟩
  · intro x _ y _ hxy
    exact eCR.injective hxy
  · intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    refine ⟨eCR.symm p, ?_, eCR.apply_symm_apply p⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    apply eCR.injective
    rw [map_mul, map_natCast, eCR.apply_symm_apply]
    exact Prod.ext hp.1.2 hp.2.2

lemma quadRootCount_eq_prod_primes (K d : ℕ) (hd0 : 0 < d) (hsq : Squarefree d) :
    quadRootCount K d = ∏ p ∈ d.primeFactors, quadRootCount K p := by
  have hprod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hsq
  have hmain : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      quadRootCount K (∏ p ∈ s, p) = ∏ p ∈ s, quadRootCount K p := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [quadRootCount_one]
    | @insert p s hps ih =>
      intro hall
      have hp : p.Prime := hall p (Finset.mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq => hall q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hps, Finset.prod_insert hps]
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        have hqp : q.Prime := hs q hq
        exact (hp.coprime_iff_not_dvd).mpr fun hdvd =>
          hps ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hdvd ▸ hq)
      have hprod_pos : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (hs q hq).pos
      rw [quadRootCount_mul K p _ hp.pos hprod_pos hcop, ih hs]
  conv_lhs => rw [← hprod]
  exact hmain d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

lemma quadRootCount_le_two_pow (K d : ℕ) (hd0 : 0 < d) (hsq : Squarefree d) :
    quadRootCount K d ≤ 2 ^ d.primeFactors.card := by
  rw [quadRootCount_eq_prod_primes K d hd0 hsq]
  calc ∏ p ∈ d.primeFactors, quadRootCount K p
      ≤ ∏ _p ∈ d.primeFactors, 2 := Finset.prod_le_prod' fun p hp =>
        quadRootCount_prime_le K p (Nat.prime_of_mem_primeFactors hp)
    _ = 2 ^ d.primeFactors.card := by rw [Finset.prod_const]

lemma card_Icc_mod_eq_le (M d r : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 M).filter (fun m => m % d = r % d)).card ≤ M / d + 1 := by
  have hsub : ((Finset.Icc 1 M).filter (fun m => m % d = r % d)) ⊆
      (Finset.range (M / d + 1)).image (fun q => q * d + r % d) := by
    intro m hm
    obtain ⟨hIcc, hmod⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, hmM⟩ := Finset.mem_Icc.mp hIcc
    rw [Finset.mem_image]
    refine ⟨m / d, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hmM)), ?_⟩
    rw [← hmod, mul_comm]
    exact Nat.div_add_mod m d
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

lemma card_Icc_quad_dvd_le (M K d : ℕ) (hd : 0 < d) (hsq : Squarefree d) (hM2 : M ^ 2 ≤ K) :
    ((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 2))).card ≤
      (M / d + 1) * 2 ^ d.primeFactors.card := by
  set R := (Finset.range d).filter (fun x => (x * x) % d = K % d)
  have hsub : (Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 2)) ⊆
      R.biUnion (fun r => (Finset.Icc 1 M).filter (fun m => m % d = r % d)) := by
    intro m hm
    obtain ⟨hIcc, hdvd⟩ := Finset.mem_filter.mp hm
    obtain ⟨_, hmM⟩ := Finset.mem_Icc.mp hIcc
    have hm2K : m ^ 2 ≤ K := (Nat.pow_le_pow_left hmM 2).trans hM2
    have hmod_eq : (m * m) % d = K % d := by
      have h1 : m ^ 2 ≡ K [MOD d] := (Nat.modEq_iff_dvd' hm2K).mpr hdvd
      rw [sq] at h1
      exact h1
    apply Finset.mem_biUnion.mpr
    refine ⟨m % d, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (Nat.mod_lt m hd), ?_⟩
      rw [← Nat.mul_mod]
      exact hmod_eq
    · rw [Finset.mem_filter]
      exact ⟨hIcc, (Nat.mod_mod m d).symm⟩
  calc ((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 2))).card
      ≤ (R.biUnion (fun r => (Finset.Icc 1 M).filter (fun m => m % d = r % d))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ r ∈ R, ((Finset.Icc 1 M).filter (fun m => m % d = r % d)).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ R, (M / d + 1) := Finset.sum_le_sum fun r _ => card_Icc_mod_eq_le M d r hd
    _ = R.card * (M / d + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ = (M / d + 1) * quadRootCount K d := by rw [mul_comm]; rfl
    _ ≤ (M / d + 1) * 2 ^ d.primeFactors.card :=
        Nat.mul_le_mul_left _ (quadRootCount_le_two_pow K d hd hsq)

lemma card_Icc_quad_dvd_le_real (M K d : ℕ) (hd : 0 < d) (hdM : d ≤ M)
    (hsq : Squarefree d) (hM2 : M ^ 2 ≤ K) :
    (((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 2))).card : ℝ) ≤
      2 * (M : ℝ) * ((2 : ℝ) ^ d.primeFactors.card) / (d : ℝ) := by
  have h1 : (((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 2))).card : ℝ) ≤
      ((M / d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ d.primeFactors.card) := by
    exact_mod_cast card_Icc_quad_dvd_le M K d hd hsq hM2
  have hdiv : ((M / d + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) / (d : ℝ) := by
    have hdR : (0 : ℝ) < (d : ℝ) := by positivity
    rw [le_div_iff₀ hdR]
    have hnat : (M / d) * d ≤ M := Nat.div_mul_le_self M d
    have h2 : (M / d + 1) * d ≤ 2 * M := by
      rw [Nat.add_mul, one_mul]
      omega
    exact_mod_cast h2
  calc (((Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 2))).card : ℝ)
      ≤ ((M / d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ d.primeFactors.card) := h1
    _ ≤ (2 * (M : ℝ) / (d : ℝ)) * ((2 : ℝ) ^ d.primeFactors.card) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
    _ = 2 * (M : ℝ) * ((2 : ℝ) ^ d.primeFactors.card) / (d : ℝ) := by ring

/-! ## Section 2: Conjunct 2 — Selberg sieve upper bound and L2 moment of singular(N - 2m^2) -/

lemma primePairs_mul_log_sq_le :
    ∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ v : ℕ, X₀ ≤ v → Even v →
      ((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) * (Real.log (v : ℝ)) ^ 2 ≤
        4114 * (v : ℝ) * CentralSelberg.singular v := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp CentralSelberg.scales
  refine ⟨max X 4, le_max_right .., ?_⟩
  intro n hn he
  have hn2 : 2 ≤ n := le_trans (by omega) ((le_max_right X 4).trans hn)
  have hn0 : 0 < n := by omega
  obtain ⟨y, hy, hlog, herr⟩ := hX n ((le_max_left X 4).trans hn)
  have he' : 2 ∣ n := even_iff_two_dvd.mp he
  have zpos : 1 ≤ y ^ 8 := Nat.one_le_pow _ _ (by omega)
  let D := OAI.Problem337.GoldbachSelberg.denominator n (primorial y) (y ^ 8)
  have hD : 0 < D :=
    OAI.Problem337.GoldbachSelberg.denominator_pos n _ he' (squarefree_primorial _) zpos
  have hsing := CentralSelberg.singular_one_le n
  have hDen : (Real.log (n : ℝ)) ^ 2 ≤ 4096 * CentralSelberg.singular n * D := by
    have hp : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
    have hsq := pow_le_pow_left₀ hp hlog 2
    have hEu := CentralSelberg.euler_mass n y he' hn0
    have hcut := CentralSelberg.retained n y he' hy
    change _ ≤ 2 * CentralSelberg.singular n * CentralSelberg.mass n y at hEu
    change CentralSelberg.mass n y ≤ 2 * D at hcut
    nlinarith only [hsq, hEu, mul_le_mul_of_nonneg_left hcut (a := CentralSelberg.singular n) (by linarith)]
  have first : (((n - 1 : ℕ) : ℝ) / D) * (Real.log (n : ℝ)) ^ 2 ≤
      4096 * (n : ℝ) * CentralSelberg.singular n := by
    have hnle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    calc
      (((n - 1 : ℕ) : ℝ) / D) * (Real.log (n : ℝ)) ^ 2
          ≤ ((n : ℝ) / D) * (Real.log (n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnle hD.le) (sq_nonneg _)
      _ ≤ ((n : ℝ) / D) * (4096 * CentralSelberg.singular n * D) :=
            mul_le_mul_of_nonneg_left hDen (by positivity)
      _ = 4096 * (n : ℝ) * CentralSelberg.singular n := by field_simp [hD.ne']
  have hcard : ((Nat.primesLE y).card : ℝ) ≤ (y : ℝ) := by
    exact_mod_cast (Finset.card_le_card (s := y.primesLE) (t := Finset.Icc 1 y) (fun p hp =>
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, (Nat.mem_primesLE.mp hp).1⟩)).trans_eq
      (by simp)
  have hs := OAI.Problem337.GoldbachSelberg.primePairs_le n (primorial y)
    he' (squarefree_primorial _) zpos
  rw [primeFactors_primorial] at hs
  change ((OAI.Problem337.PrimePairSieve.primePairs n).card : ℝ) ≤
    ((n - 1 : ℕ) : ℝ) / D + _ + _ at hs
  have heP := mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.log (n : ℝ)))
  have hbc := mul_le_mul_of_nonneg_right hcard (sq_nonneg (Real.log (n : ℝ)))
  have hsn := mul_le_mul_of_nonneg_left hsing (Nat.cast_nonneg (α := ℝ) n)
  nlinarith only [heP, hbc, herr, first, hsn]

lemma factorial_mul_powersetCard_prod_le {S : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) :
    ∀ j : ℕ, ((j.factorial : ℕ) : ℝ) * ∑ s ∈ S.powersetCard j, ∏ x ∈ s, f x ≤
      (∑ x ∈ S, f x) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * ∑ s ∈ S.powersetCard (k + 1), ∏ x ∈ s, f x ≤
        (∑ x ∈ S, f x) * ∑ t ∈ S.powersetCard k, ∏ y ∈ t, f y := by
      have hlhs : ((k + 1 : ℕ) : ℝ) * ∑ s ∈ S.powersetCard (k + 1), ∏ x ∈ s, f x =
          ∑ s ∈ S.powersetCard (k + 1), ∑ x ∈ s, f x * ∏ y ∈ s.erase x, f y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hcard : s.card = k + 1 := (Finset.mem_powersetCard.mp hs).2
        have hterm : ∀ x ∈ s, f x * ∏ y ∈ s.erase x, f y = ∏ y ∈ s, f y := fun x hx =>
          Finset.mul_prod_erase s f hx
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
      rw [hlhs]
      have hrhs : (∑ x ∈ S, f x) * ∑ t ∈ S.powersetCard k, ∏ y ∈ t, f y =
          ∑ p ∈ S ×ˢ S.powersetCard k, f p.1 * ∏ y ∈ p.2, f y := by
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
      rw [hrhs]
      have hleft_sigma : ∑ s ∈ S.powersetCard (k + 1), ∑ x ∈ s, f x * ∏ y ∈ s.erase x, f y =
          ∑ p ∈ (S.powersetCard (k + 1)).sigma (fun s => s),
            f p.2 * ∏ y ∈ p.1.erase p.2, f y :=
        (Finset.sum_sigma (S.powersetCard (k + 1)) (fun s => s)
          (fun p => f p.2 * ∏ y ∈ p.1.erase p.2, f y)).symm
      rw [hleft_sigma]
      let inj : (Σ _ : Finset ℕ, ℕ) → ℕ × Finset ℕ := fun p => (p.2, p.1.erase p.2)
      have hinj : Set.InjOn inj ↑((S.powersetCard (k + 1)).sigma (fun s => s)) := by
        intro p hp q hq hpq
        have hp' := Finset.mem_sigma.mp hp
        have hq' := Finset.mem_sigma.mp hq
        have h2 : p.2 = q.2 := congrArg Prod.fst hpq
        have h1e : p.1.erase p.2 = q.1.erase q.2 := congrArg Prod.snd hpq
        have h1 : p.1 = q.1 := by
          rw [← Finset.insert_erase hp'.2, ← Finset.insert_erase hq'.2, h1e, h2]
        cases p; cases q
        dsimp only at h1 h2
        subst h1; subst h2; rfl
      have hmaps : Finset.image inj ((S.powersetCard (k + 1)).sigma (fun s => s)) ⊆
          S ×ˢ S.powersetCard k := by
        intro u hu
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨hs, hx⟩ := Finset.mem_sigma.mp hp
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
        rw [Finset.mem_product, Finset.mem_powersetCard]
        exact ⟨hsub hx, (Finset.erase_subset p.2 p.1).trans hsub, by rw [Finset.card_erase_of_mem hx, hcard]; omega⟩
      calc ∑ p ∈ (S.powersetCard (k + 1)).sigma (fun s => s), f p.2 * ∏ y ∈ p.1.erase p.2, f y
          = ∑ u ∈ Finset.image inj ((S.powersetCard (k + 1)).sigma (fun s => s)),
              f u.1 * ∏ y ∈ u.2, f y := by
            rw [Finset.sum_image hinj]
        _ ≤ ∑ u ∈ S ×ˢ S.powersetCard k, f u.1 * ∏ y ∈ u.2, f y := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hmaps fun u hu _ => ?_
            rw [Finset.mem_product, Finset.mem_powersetCard] at hu
            exact mul_nonneg (hf u.1 hu.1) (Finset.prod_nonneg fun y hy => hf y (hu.2.1 hy))
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    calc ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) * ∑ s ∈ S.powersetCard (k + 1), ∏ x ∈ s, f x
        = (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ s ∈ S.powersetCard (k + 1), ∏ x ∈ s, f x) := by ring
      _ ≤ (k.factorial : ℝ) * ((∑ x ∈ S, f x) * ∑ t ∈ S.powersetCard k, ∏ y ∈ t, f y) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (∑ x ∈ S, f x) * ((k.factorial : ℝ) * ∑ t ∈ S.powersetCard k, ∏ y ∈ t, f y) := by ring
      _ ≤ (∑ x ∈ S, f x) * (∑ x ∈ S, f x) ^ k :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg hf)

lemma pow_div_factorial_le_exp (j : ℕ) : ((j : ℝ) ^ j) / (j.factorial : ℝ) ≤ Real.exp (j : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (j : ℝ) by positivity) (j + 1)
  have hsingle : (j : ℝ) ^ j / (j.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (j + 1), (j : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (j : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self j))
  exact hsingle.trans h

lemma prod_one_add_le_trunc_add_one {S : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x)
    (J : ℕ) (hJ : 2 * Real.exp 1 * (∑ x ∈ S, f x) ≤ (J : ℝ)) (hJ1 : 1 ≤ J) :
    ∏ x ∈ S, (1 + f x) ≤
      1 + ∑ s ∈ S.powerset.filter (fun s => s.card ≤ J), ∏ x ∈ s, f x := by
  rw [Finset.prod_one_add]
  have hsplit : ∑ s ∈ S.powerset, ∏ x ∈ s, f x =
      (∑ s ∈ S.powerset.filter (fun s => s.card ≤ J), ∏ x ∈ s, f x) +
      (∑ s ∈ S.powerset.filter (fun s => J < s.card), ∏ x ∈ s, f x) := by
    rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun s => s.card ≤ J)]
    congr 2; ext s; simp [not_le]
  rw [hsplit]
  suffices htail : ∑ s ∈ S.powerset.filter (fun s => J < s.card), ∏ x ∈ s, f x ≤ 1 by linarith
  set X := ∑ x ∈ S, f x
  have hXnn : 0 ≤ X := Finset.sum_nonneg hf
  have htail_eq : ∑ s ∈ S.powerset.filter (fun s => J < s.card), ∏ x ∈ s, f x =
      ∑ j ∈ Finset.Ioc J S.card, ∑ s ∈ S.powersetCard j, ∏ x ∈ s, f x := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Ioc,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsub, hgt⟩
        exact ⟨s.card, ⟨hgt, Finset.card_le_card hsub⟩, hsub, rfl⟩
      · rintro ⟨j, ⟨hgt, _⟩, hsub, rfl⟩
        exact ⟨hsub, hgt⟩
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hsa hsb
      exact hab ((Finset.mem_powersetCard.mp hsa).2.symm.trans (Finset.mem_powersetCard.mp hsb).2)
  rw [htail_eq]
  have hterm : ∀ j ∈ Finset.Ioc J S.card,
      ∑ s ∈ S.powersetCard j, ∏ x ∈ s, f x ≤ (1 / 2 : ℝ) ^ j := by
    intro j hj
    have hjgt : J < j := (Finset.mem_Ioc.mp hj).1
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have h1 := factorial_mul_powersetCard_prod_le hf j
    have h2 : ∑ s ∈ S.powersetCard j, ∏ x ∈ s, f x ≤ X ^ j / (j.factorial : ℝ) :=
      (le_div_iff₀' hfac_pos).mpr h1
    have h3 : X ^ j / (j.factorial : ℝ) ≤ (Real.exp 1 * X / (j : ℝ)) ^ j := by
      have hpow := pow_div_factorial_le_exp j
      rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one]
      have hXpow : 0 ≤ X ^ j := pow_nonneg hXnn j
      have h4 : (1 : ℝ) / (j.factorial : ℝ) ≤ Real.exp (j : ℝ) / (j : ℝ) ^ j := by
        rw [div_le_div_iff₀ hfac_pos (pow_pos hjpos j), one_mul]
        exact (div_le_iff₀ hfac_pos).mp hpow
      calc X ^ j / (j.factorial : ℝ) = X ^ j * (1 / (j.factorial : ℝ)) := by ring
        _ ≤ X ^ j * (Real.exp (j : ℝ) / (j : ℝ) ^ j) := mul_le_mul_of_nonneg_left h4 hXpow
        _ = Real.exp (j : ℝ) * X ^ j / (j : ℝ) ^ j := by ring
    have h4 : Real.exp 1 * X / (j : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hjpos]
      have hJj : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjgt.le
      linarith
    exact h2.trans (h3.trans (pow_le_pow_left₀ (by positivity) h4 j))
  calc ∑ j ∈ Finset.Ioc J S.card, ∑ s ∈ S.powersetCard j, ∏ x ∈ s, f x
      ≤ ∑ j ∈ Finset.Ioc J S.card, (1 / 2 : ℝ) ^ j := Finset.sum_le_sum hterm
    _ ≤ ∑ j ∈ Finset.range (S.card + 1), (1 / 2 : ℝ) ^ (j + 1) := by
        have hsub : Finset.Ioc J S.card ⊆ (Finset.range (S.card + 1)).image (· + 1) := by
          intro j hj
          obtain ⟨hgt, hle⟩ := Finset.mem_Ioc.mp hj
          rw [Finset.mem_image]
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        calc ∑ j ∈ Finset.Ioc J S.card, (1 / 2 : ℝ) ^ j
            ≤ ∑ j ∈ (Finset.range (S.card + 1)).image (· + 1), (1 / 2 : ℝ) ^ j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = ∑ j ∈ Finset.range (S.card + 1), (1 / 2 : ℝ) ^ (j + 1) := by
              rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
    _ ≤ 1 := by
        have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ k ih => rw [Finset.sum_range_succ, ih]; ring
        rw [hgeom]
        linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (S.card + 1) by positivity]

lemma zone3_prod_bound (N v : ℕ) (hN : 10000 ≤ N) (hv0 : 0 < v) (hvN : v ≤ N) :
    let L := ⌊Real.log (N : ℝ)⌋₊
    ∏ p ∈ v.primeFactors.filter (fun p => L < p), (1 + 1 / ((p : ℝ) - 2)) ^ 2 ≤ Real.exp 6 := by
  intro L
  have hlogN : 9 ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 9 ≤ (10000 : ℝ) := by
      have he3 : Real.exp 3 ≤ 21 := by
        have hlt : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
        have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h3]
        calc (Real.exp 1) ^ 3 ≤ (2.72 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le hlt 3
          _ ≤ 21 := by norm_num
      have h9 : Real.exp 9 = (Real.exp 3) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h9]
      calc (Real.exp 3) ^ 3 ≤ (21 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 3).le he3 3
        _ ≤ 10000 := by norm_num
    have h2 : (10000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc (9 : ℝ) = Real.log (Real.exp 9) := (Real.log_exp 9).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 9) (h1.trans h2)
  have hL9 : 9 ≤ L := Nat.le_floor hlogN
  have hL_ge : Real.log (N : ℝ) / 2 ≤ (L : ℝ) := by
    have h1 : Real.log (N : ℝ) - 1 < (L : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hlogL : 2 ≤ Real.log (L : ℝ) := by
    have he2 : Real.exp 2 ≤ 9 := by
      have h := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]; nlinarith [Real.exp_pos 1]
    calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
      _ ≤ Real.log (L : ℝ) := Real.log_le_log (Real.exp_pos 2) (he2.trans (by exact_mod_cast hL9))
  set S := v.primeFactors.filter (fun p => L < p)
  have hcard : (S.card : ℝ) * Real.log (L : ℝ) ≤ Real.log (N : ℝ) := by
    have hpow : L ^ S.card ≤ v := by
      calc L ^ S.card = ∏ _p ∈ S, L := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2.le
        _ ≤ ∏ p ∈ v.primeFactors, p :=
            Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset ..) fun p hp _ =>
              (Nat.prime_of_mem_primeFactors hp).one_le
        _ ≤ v := Nat.le_of_dvd hv0 (Nat.prod_primeFactors_dvd v)
    have hpowR : (L : ℝ) ^ S.card ≤ (N : ℝ) := by exact_mod_cast hpow.trans hvN
    have hlog := Real.log_le_log (pow_pos (by exact_mod_cast (by omega : 0 < L)) _) hpowR
    rwa [Real.log_pow] at hlog
  have hterm : ∀ p ∈ S, (1 + 1 / ((p : ℝ) - 2)) ^ 2 ≤ Real.exp (3 / (L : ℝ)) := by
    intro p hp
    have hpL : L < p := (Finset.mem_filter.mp hp).2
    have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
    have hp2 : (2 / 3 : ℝ) * (L : ℝ) ≤ (p : ℝ) - 2 := by
      have hpL' : (L : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpL.le
      have hL9' : (9 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL9
      linarith
    have hp2pos : 0 < (p : ℝ) - 2 := by linarith
    have hinv : 1 / ((p : ℝ) - 2) ≤ (3 / 2 : ℝ) / (L : ℝ) := by
      rw [div_le_div_iff₀ hp2pos hLpos]
      linarith
    calc (1 + 1 / ((p : ℝ) - 2)) ^ 2
        ≤ (Real.exp (1 / ((p : ℝ) - 2))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 2))]) 2
      _ = Real.exp (2 * (1 / ((p : ℝ) - 2))) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ Real.exp (3 / (L : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have h2eq : 2 * ((3 / 2 : ℝ) / (L : ℝ)) = 3 / (L : ℝ) := by ring
          linarith
  calc ∏ p ∈ S, (1 + 1 / ((p : ℝ) - 2)) ^ 2
      ≤ ∏ _p ∈ S, Real.exp (3 / (L : ℝ)) :=
        Finset.prod_le_prod₀ (fun p hp => by positivity) hterm
    _ = Real.exp ((S.card : ℝ) * (3 / (L : ℝ))) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]
    _ ≤ Real.exp 6 := by
        apply Real.exp_le_exp.mpr
        have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
        have hcard_le : (S.card : ℝ) ≤ Real.log (N : ℝ) / 2 := by nlinarith
        calc (S.card : ℝ) * (3 / (L : ℝ))
            ≤ (Real.log (N : ℝ) / 2) * (3 / (Real.log (N : ℝ) / 2)) := by
              apply mul_le_mul hcard_le (div_le_div_of_nonneg_left (by norm_num) (by linarith) hL_ge)
                (by positivity) (by linarith)
          _ = 3 := by field_simp [show Real.log (N : ℝ) ≠ 0 by linarith]
          _ ≤ 6 := by norm_num

lemma four_pow_one_add_le_one_add_twelve_div {p : ℕ} (hp : 5 ≤ p) :
    (1 + 1 / ((p : ℝ) - 2)) ^ 4 ≤ 1 + 12 / (p : ℝ) := by
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have h1 : 1 / ((p : ℝ) - 2) ≤ (5 / 3 : ℝ) / (p : ℝ) := by
    rw [div_le_div_iff₀ hp2 (by linarith)]
    linarith
  have h2 : (1 + 1 / ((p : ℝ) - 2)) ^ 4 ≤ (1 + (5 / 3 : ℝ) / (p : ℝ)) ^ 4 := by
    gcongr
  refine h2.trans ?_
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hdiff : (1 + 12 / (p : ℝ)) - (1 + (5 / 3 : ℝ) / (p : ℝ)) ^ 4 =
      (1 / (81 * (p : ℝ) ^ 4)) * ((p : ℝ) * (432 * (p : ℝ) ^ 2 - 1350 * (p : ℝ) - 1500) - 625) := by
    field_simp [hp0]; ring
  have hpoly : 0 ≤ (p : ℝ) * (432 * (p : ℝ) ^ 2 - 1350 * (p : ℝ) - 1500) - 625 := by
    nlinarith
  have hpos : 0 ≤ (1 / (81 * (p : ℝ) ^ 4)) *
      ((p : ℝ) * (432 * (p : ℝ) ^ 2 - 1350 * (p : ℝ) - 1500) - 625) :=
    mul_nonneg (by positivity) hpoly
  linarith

lemma log_log_poly_lt_log (C A : ℝ) (hC : 0 < C) (hA : 0 < A) :
    ∀ᶠ N : ℕ in atTop,
      (Real.log (Real.log (Real.log (N : ℝ))) + C) ^ 2 * A ≤ Real.log (Real.log (N : ℝ)) := by
  have ht1 : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht2 : Tendsto (fun u : ℝ => (Real.log u + C) ^ 2 * A / u) atTop (𝓝 0) := by
    have hlog := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 (by norm_num : (1 : ℝ) ≠ 0)
    have h1 : Tendsto (fun u : ℝ => (Real.log u) ^ 2 / u) atTop (𝓝 0) := by
      have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 (by norm_num : (1 : ℝ) ≠ 0)
      simpa using this
    have h2 : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
      have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num : (1 : ℝ) ≠ 0)
      simpa using this
    have h3 : Tendsto (fun u : ℝ => (1 : ℝ) / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hcomb : Tendsto (fun u : ℝ =>
        A * ((Real.log u) ^ 2 / u) + (2 * C * A) * (Real.log u / u) + (C ^ 2 * A) * (1 / u))
        atTop (𝓝 (A * 0 + (2 * C * A) * 0 + (C ^ 2 * A) * 0)) :=
      ((h1.const_mul A).add (h2.const_mul (2 * C * A))).add (h3.const_mul (C ^ 2 * A))
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    field_simp [hu.ne']; ring
  have hcomp := ht2.comp ht1
  filter_upwards [hcomp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    ht1.eventually (eventually_gt_atTop (0 : ℝ))] with N hN hpos
  exact (div_le_one hpos).mp hN.le

def zone1Prod (v z : ℕ) : ℝ :=
  ∏ p ∈ Finset.filter (fun p : ℕ => 5 ≤ p ∧ p ≤ z) v.primeFactors,
    (1 + 1 / (((p : ℕ) : ℝ) - 2)) ^ 2

def zone2Prod (v z L : ℕ) : ℝ :=
  ∏ p ∈ Finset.filter (fun p : ℕ => z < p ∧ p ≤ L) v.primeFactors,
    (1 + 1 / (((p : ℕ) : ℝ) - 2)) ^ 2

lemma zone1_sum_sq_le (N M K z J : ℕ)
    (hKeq : N = 2 * K) (hM2K : M ^ 2 ≤ K) (hz4 : 4 ≤ z) (hJ1 : 1 ≤ J)
    (hzJ_pow : (z : ℝ) ^ J ≤ (M : ℝ))
    (hJ_ge : 2 * Real.exp 1 * (∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ)) ≤ (J : ℝ)) :
    ∑ m ∈ Finset.Icc 1 M, (zone1Prod (N - 2 * m ^ 2) z) ^ 2 ≤
      (1 + 2 * Real.exp 48) * (M : ℝ) := by
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  set U : Finset (Finset ℕ) :=
    (((Finset.Icc 5 z).filter Nat.Prime).powerset).filter (fun s => s.card ≤ J)
  have hA_sq_le : ∀ m ∈ Finset.Icc 1 M,
      (zone1Prod (N - 2 * m ^ 2) z) ^ 2 ≤
      1 + ∑ s ∈ U,
        if (∏ p ∈ s, p) ∣ (K - m ^ 2) then ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) else 0 := by
    intro m hm
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    have hm2K : m ^ 2 ≤ K := (Nat.pow_le_pow_left hmM 2).trans hM2K
    set S := Finset.filter (fun p : ℕ => 5 ≤ p ∧ p ≤ z) (N - 2 * m ^ 2).primeFactors
    have hS_sub : S ⊆ (Finset.Icc 2 z).filter Nat.Prime := fun p hp => by
      obtain ⟨hpf, hp5, hpz⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hpz⟩, Nat.prime_of_mem_primeFactors hpf⟩
    have hS_sum : 2 * Real.exp 1 * (∑ p ∈ S, (12 : ℝ) / (p : ℝ)) ≤ (J : ℝ) := by
      have h1 : ∑ p ∈ S, (12 : ℝ) / (p : ℝ) ≤ ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
      nlinarith [Real.exp_pos 1]
    have hA_step : (zone1Prod (N - 2 * m ^ 2) z) ^ 2 ≤
        ∏ p ∈ S, (1 + (12 : ℝ) / (p : ℝ)) := by
      dsimp only [zone1Prod]
      rw [← Finset.prod_pow]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
      have hp5 : 5 ≤ p := (Finset.mem_filter.mp hp).2.1
      rw [← pow_mul]
      exact four_pow_one_add_le_one_add_twelve_div hp5
    have htrunc := prod_one_add_le_trunc_add_one (S := S) (f := fun p => (12 : ℝ) / (p : ℝ))
      (fun _ _ => by positivity) J hS_sum hJ1
    refine hA_step.trans (htrunc.trans ?_)
    gcongr
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    intro s hs
    obtain ⟨hspow, hscard⟩ := Finset.mem_filter.mp hs
    have hssub : s ⊆ S := Finset.mem_powerset.mp hspow
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun p hp => ?_, hscard⟩, ?_⟩
    · obtain ⟨hpf, hp5, hpz⟩ := Finset.mem_filter.mp (hssub hp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp5, hpz⟩, Nat.prime_of_mem_primeFactors hpf⟩
    · apply Finset.prod_primes_dvd
      · intro p hp
        exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hssub hp)).1).prime
      · intro p hp
        obtain ⟨hpf, hp5, _⟩ := Finset.mem_filter.mp (hssub hp)
        have hp_pr := Nat.prime_of_mem_primeFactors hpf
        have hdvd2 : p ∣ (2 * (K - m ^ 2)) := by
          have h := Nat.dvd_of_mem_primeFactors hpf
          have heq : N - 2 * m ^ 2 = 2 * (K - m ^ 2) := by omega
          rwa [heq] at h
        have hcop2 : p.Coprime 2 := (hp_pr.coprime_iff_not_dvd).mpr fun h => by
          have := Nat.le_of_dvd (by norm_num) h; omega
        exact hcop2.dvd_of_dvd_mul_left hdvd2
  calc ∑ m ∈ Finset.Icc 1 M, (zone1Prod (N - 2 * m ^ 2) z) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M,
          (1 + ∑ s ∈ U, if (∏ p ∈ s, p) ∣ (K - m ^ 2) then ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) else 0) :=
        Finset.sum_le_sum hA_sq_le
    _ = (M : ℝ) + ∑ s ∈ U,
          (((Finset.Icc 1 M).filter (fun m => (∏ p ∈ s, p) ∣ (K - m ^ 2))).card : ℝ) *
            ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (M : ℝ) + ∑ s ∈ U, (2 * (M : ℝ)) * ∏ p ∈ s, ((24 : ℝ) / ((p : ℝ) ^ 2)) := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun s hs => ?_)
        obtain ⟨hspow, hscard⟩ := Finset.mem_filter.mp hs
        have hssub := Finset.mem_powerset.mp hspow
        have hspr : ∀ p ∈ s, p.Prime := fun p hp => (Finset.mem_filter.mp (hssub hp)).2
        set D := ∏ p ∈ s, p
        have hD_pos : 0 < D := Finset.prod_pos fun p hp => (hspr p hp).pos
        have hD_sqf : Squarefree D := squarefree_prod_primes hspr
        have hD_pf : D.primeFactors = s := primeFactors_prod_primes hspr
        have hDcast : (D : ℝ) = ∏ p ∈ s, (p : ℝ) := by dsimp only [D]; push_cast; rfl
        have hD_le_M : D ≤ M := by
          have hDR : (D : ℝ) ≤ (M : ℝ) := by
            calc (D : ℝ) = ∏ p ∈ s, (p : ℝ) := hDcast
              _ ≤ ∏ _p ∈ s, (z : ℝ) := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp =>
                  by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (hssub hp)).1).2
              _ = (z : ℝ) ^ s.card := by rw [Finset.prod_const]
              _ ≤ (z : ℝ) ^ J := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ z)) hscard
              _ ≤ (M : ℝ) := hzJ_pow
          exact_mod_cast hDR
        have hcnt := card_Icc_quad_dvd_le_real M K D hD_pos hD_le_M hD_sqf hM2K
        rw [hD_pf] at hcnt
        calc (((Finset.Icc 1 M).filter (fun m => D ∣ (K - m ^ 2))).card : ℝ) *
              ∏ p ∈ s, ((12 : ℝ) / (p : ℝ))
            ≤ (2 * (M : ℝ) * ((2 : ℝ) ^ s.card) / (D : ℝ)) * ∏ p ∈ s, ((12 : ℝ) / (p : ℝ)) :=
              mul_le_mul_of_nonneg_right hcnt (Finset.prod_nonneg fun _ _ => by positivity)
          _ = (2 * (M : ℝ)) * ∏ p ∈ s, ((24 : ℝ) / ((p : ℝ) ^ 2)) := by
              have h2pow : (2 : ℝ) ^ s.card = ∏ _p ∈ s, (2 : ℝ) := (Finset.prod_const _).symm
              have hprod12 : (∏ p ∈ s, ((12 : ℝ) / (p : ℝ))) =
                  (∏ _p ∈ s, (12 : ℝ)) / (∏ p ∈ s, (p : ℝ)) :=
                Finset.prod_div_distrib (fun _ : ℕ => (12 : ℝ)) (fun p : ℕ => (p : ℝ))
              have hprod24 : (∏ p ∈ s, ((24 : ℝ) / ((p : ℝ) ^ 2))) =
                  (∏ _p ∈ s, (24 : ℝ)) / (∏ p ∈ s, (p : ℝ) ^ 2) :=
                Finset.prod_div_distrib (fun _ : ℕ => (24 : ℝ)) (fun p : ℕ => (p : ℝ) ^ 2)
              rw [hDcast, h2pow, hprod12, hprod24, Finset.prod_pow]
              have h24 : (∏ _p ∈ s, (2 : ℝ)) * (∏ _p ∈ s, (12 : ℝ)) = ∏ _p ∈ s, (24 : ℝ) := by
                rw [← Finset.prod_mul_distrib]; norm_num
              have hDne : (∏ p ∈ s, (p : ℝ)) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (hspr p hp).ne_zero
              field_simp [hDne]
              linarith [congrArg (fun x => (2 * (M : ℝ)) * x) h24]
    _ ≤ (M : ℝ) + 2 * (M : ℝ) * ∏ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (1 + (24 : ℝ) / ((p : ℝ) ^ 2)) := by
        rw [← Finset.mul_sum]
        gcongr
        rw [Finset.prod_one_add]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
          (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    _ ≤ (1 + 2 * Real.exp 48) * (M : ℝ) := by
        have hprod_le : ∏ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (1 + (24 : ℝ) / ((p : ℝ) ^ 2)) ≤
            Real.exp 48 := by
          calc _ ≤ ∏ p ∈ (Finset.Icc 5 z).filter Nat.Prime, Real.exp ((24 : ℝ) / ((p : ℝ) ^ 2)) :=
                Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by
                  linarith [Real.add_one_le_exp ((24 : ℝ) / ((p : ℝ) ^ 2))]
            _ = Real.exp (∑ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (24 : ℝ) / ((p : ℝ) ^ 2)) :=
                (Real.exp_sum ..).symm
            _ ≤ Real.exp 48 := by
                apply Real.exp_le_exp.mpr
                have hsub : (Finset.Icc 5 z).filter Nat.Prime ⊆ Finset.Icc 1 z := fun p hp => by
                  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
                  exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
                calc ∑ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (24 : ℝ) / ((p : ℝ) ^ 2)
                    = 24 * ∑ p ∈ (Finset.Icc 5 z).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
                  _ ≤ 24 * ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / ((n : ℝ) ^ 2) :=
                      mul_le_mul_of_nonneg_left
                        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
                  _ ≤ 24 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two z) (by norm_num)
                  _ = 48 := by norm_num
        nlinarith

lemma zone2_sum_sq_le (N M K z L : ℕ)
    (hKeq : N = 2 * K) (hM2K : M ^ 2 ≤ K) (hz4 : 4 ≤ z) (hL4 : 4 ≤ L)
    (hL_le_log : (L : ℝ) ≤ Real.log (N : ℝ)) (hMlo : (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ))
    (hll10 : (10 : ℝ) ≤ Real.log (Real.log (N : ℝ)))
    (hz_ge : (Real.log (Real.log (N : ℝ))) ^ 20 / 2 ≤ (z : ℝ))
    (hzone2 : Real.exp 48 * 3072 ≤ (Real.log (Real.log (N : ℝ))) ^ 24) :
    ∑ m ∈ Finset.Icc 1 M, (zone2Prod (N - 2 * m ^ 2) z L) ^ 2 ≤
      (Real.exp 1 + 1) * (M : ℝ) := by
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  set P2all := (Finset.Ioc z L).filter Nat.Prime
  let Y : ℕ → ℝ := fun m =>
    ∑ p ∈ P2all, if p ∣ (K - m ^ 2) then (8 : ℝ) / (p : ℝ) else 0
  have hB_le_expY : ∀ m ∈ Finset.Icc 1 M, (zone2Prod (N - 2 * m ^ 2) z L) ^ 2 ≤ Real.exp (Y m) := by
    intro m hm
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    have hm2K : m ^ 2 ≤ K := (Nat.pow_le_pow_left hmM 2).trans hM2K
    dsimp only [zone2Prod, Y]
    rw [← Finset.prod_pow, ← Finset.sum_filter]
    set S2 := Finset.filter (fun p : ℕ => z < p ∧ p ≤ L) (N - 2 * m ^ 2).primeFactors
    have hS2_sub : S2 ⊆ P2all.filter (fun p => p ∣ (K - m ^ 2)) := by
      intro p hp
      obtain ⟨hpf, hzlt, hpL⟩ := Finset.mem_filter.mp hp
      have hp_pr := Nat.prime_of_mem_primeFactors hpf
      have hp5 : 5 ≤ p := by omega
      have hdvd2 : p ∣ 2 * (K - m ^ 2) := by
        have h := Nat.dvd_of_mem_primeFactors hpf
        have heq : N - 2 * m ^ 2 = 2 * (K - m ^ 2) := by omega
        rwa [heq] at h
      have hcop2 : p.Coprime 2 := (hp_pr.coprime_iff_not_dvd).mpr fun h => by
        have := Nat.le_of_dvd (by norm_num) h; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hzlt, hpL⟩, hp_pr⟩,
        hcop2.dvd_of_dvd_mul_left hdvd2⟩
    calc ∏ p ∈ S2, ((1 + 1 / (((p : ℕ) : ℝ) - 2)) ^ 2) ^ 2
        ≤ ∏ p ∈ S2, Real.exp ((8 : ℝ) / (p : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
          have hp5 : 5 ≤ p := by have := (Finset.mem_filter.mp hp).2.1; omega
          have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
          have hp2pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
          have hinv : 1 / ((p : ℝ) - 2) ≤ 2 / (p : ℝ) := by
            rw [div_le_div_iff₀ hp2pos (by linarith)]; linarith
          rw [← pow_mul]
          calc (1 + 1 / ((p : ℝ) - 2)) ^ 4
              ≤ (Real.exp (1 / ((p : ℝ) - 2))) ^ 4 :=
                pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 2))]) 4
            _ = Real.exp (4 * (1 / ((p : ℝ) - 2))) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
            _ ≤ Real.exp (8 / (p : ℝ)) := by
                apply Real.exp_le_exp.mpr
                have h4eq : 4 * (2 / (p : ℝ)) = 8 / (p : ℝ) := by ring
                linarith
      _ = Real.exp (∑ p ∈ S2, (8 : ℝ) / (p : ℝ)) := (Real.exp_sum ..).symm
      _ ≤ Real.exp (∑ p ∈ P2all.filter (fun p => p ∣ (K - m ^ 2)), (8 : ℝ) / (p : ℝ)) :=
          Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg hS2_sub fun _ _ _ => by positivity)
  have hY_pt : ∀ m, Real.exp (Y m) ≤ Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 := by
    intro m
    have hY_le : Y m ≤ 16 * Real.log (Real.log (Real.log (N : ℝ))) + 48 := by
      have hsub : P2all ⊆ (Finset.Icc 2 L).filter Nat.Prime := fun p hp => by
        obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, (Finset.mem_Ioc.mp hIoc).2⟩, hpr⟩
      have h1 : Y m ≤ 8 * ∑ p ∈ (Finset.Icc 2 L).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        calc Y m ≤ ∑ p ∈ P2all, (8 : ℝ) / (p : ℝ) := Finset.sum_le_sum fun p _ => by
              split_ifs
              · exact le_rfl
              · positivity
          _ = 8 * ∑ p ∈ P2all, (1 : ℝ) / (p : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ 8 * ∑ p ∈ (Finset.Icc 2 L).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity) (by norm_num)
      have h2 := sum_prime_inv_le L hL4
      have hlogL : Real.log (Real.log (L : ℝ)) ≤ Real.log (Real.log (Real.log (N : ℝ))) := by
        have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
        have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
        exact Real.log_le_log hlogL_pos (Real.log_le_log hLpos hL_le_log)
      linarith
    calc Real.exp (Y m) ≤ Real.exp (16 * Real.log (Real.log (Real.log (N : ℝ))) + 48) :=
          Real.exp_le_exp.mpr hY_le
      _ = Real.exp 48 * Real.exp (16 * Real.log (Real.log (Real.log (N : ℝ)))) := by
          rw [Real.exp_add, mul_comm]
      _ = Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 := by
          congr 1
          have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
          rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hll_pos]
  have hY_sq : ∑ m ∈ Finset.Icc 1 M, (Y m) ^ 2 ≤ 768 * (M : ℝ) / ((z : ℝ) ^ 2) := by
    have hexp : ∑ m ∈ Finset.Icc 1 M, (Y m) ^ 2 =
        ∑ p ∈ P2all, ∑ q ∈ P2all,
          ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 2) ∧ q ∣ (K - m ^ 2))).card : ℝ) := by
      have h1 : ∀ m, (Y m) ^ 2 = ∑ p ∈ P2all, ∑ q ∈ P2all,
          (if p ∣ (K - m ^ 2) ∧ q ∣ (K - m ^ 2) then ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) else 0) := by
        intro m
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp_all
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hexp]
    have hL2M : L * L ≤ M := by
      have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      have : (L : ℝ) * (L : ℝ) ≤ (M : ℝ) := by nlinarith
      exact_mod_cast this
    have hsplit_pq : ∀ p ∈ P2all,
        ∑ q ∈ P2all, ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
          (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 2) ∧ q ∣ (K - m ^ 2))).card : ℝ) ≤
        256 * (M : ℝ) / ((p : ℝ) ^ 3) +
          ∑ q ∈ P2all, 512 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) := by
      intro p hp
      obtain ⟨hpIoc, hpPr⟩ := Finset.mem_filter.mp hp
      have hp_le_L : p ≤ L := (Finset.mem_Ioc.mp hpIoc).2
      have hpM : p ≤ M := by nlinarith
      have hdiag_term : ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (p : ℝ)) *
          (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 2) ∧ p ∣ (K - m ^ 2))).card : ℝ) ≤
          256 * (M : ℝ) / ((p : ℝ) ^ 3) := by
        have hfilt : (Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 2) ∧ p ∣ (K - m ^ 2)) =
            (Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 2)) := by ext m; simp
        rw [hfilt]
        have hcnt := card_Icc_quad_dvd_le_real M K p hpPr.pos hpM hpPr.squarefree hM2K
        rw [hpPr.primeFactors, Finset.card_singleton, pow_one] at hcnt
        calc ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (p : ℝ)) *
              (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 2))).card : ℝ)
            ≤ ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (p : ℝ)) * (2 * (M : ℝ) * 2 / (p : ℝ)) :=
              mul_le_mul_of_nonneg_left hcnt (by positivity)
          _ = 256 * (M : ℝ) / ((p : ℝ) ^ 3) := by ring
      have hoff : ∀ q ∈ P2all, q ≠ p →
          ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 2) ∧ q ∣ (K - m ^ 2))).card : ℝ) ≤
          512 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) := by
        intro q hq hqp
        obtain ⟨hqIoc, hqPr⟩ := Finset.mem_filter.mp hq
        have hq_le_L : q ≤ L := (Finset.mem_Ioc.mp hqIoc).2
        have hcop : p.Coprime q := (hpPr.coprime_iff_not_dvd).mpr fun hdvd =>
          hqp ((Nat.prime_dvd_prime_iff_eq hpPr hqPr).mp hdvd).symm
        have hpq_le_M : p * q ≤ M := (Nat.mul_le_mul hp_le_L hq_le_L).trans hL2M
        have hpq_sqf : Squarefree (p * q) :=
          (Nat.squarefree_mul hcop).mpr ⟨hpPr.squarefree, hqPr.squarefree⟩
        have hfilt : (Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 2) ∧ q ∣ (K - m ^ 2)) =
            (Finset.Icc 1 M).filter (fun m => p * q ∣ (K - m ^ 2)) := by
          ext m
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro _
          exact ⟨fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2,
            fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩⟩
        rw [hfilt]
        have hcnt := card_Icc_quad_dvd_le_real M K (p * q) (Nat.mul_pos hpPr.pos hqPr.pos)
          hpq_le_M hpq_sqf hM2K
        have hpf : (p * q).primeFactors.card = 2 := by
          rw [Nat.primeFactors_mul hpPr.ne_zero hqPr.ne_zero, hpPr.primeFactors, hqPr.primeFactors,
            Finset.card_union_of_disjoint (by simp [Ne.symm hqp])]
          simp
        rw [hpf] at hcnt
        calc ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
              (((Finset.Icc 1 M).filter (fun m => p * q ∣ (K - m ^ 2))).card : ℝ)
            ≤ ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) * (2 * (M : ℝ) * 2 ^ 2 / ((p * q : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hcnt (by positivity)
          _ = 512 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) := by push_cast; ring
      have hsum_er : ∑ q ∈ P2all,
          ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 2) ∧ q ∣ (K - m ^ 2))).card : ℝ) =
          ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (p : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 2) ∧ p ∣ (K - m ^ 2))).card : ℝ) +
          ∑ q ∈ P2all.erase p, ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
            (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 2) ∧ q ∣ (K - m ^ 2))).card : ℝ) :=
        (Finset.add_sum_erase _ _ hp).symm
      rw [hsum_er]
      have h2 : ∑ q ∈ P2all.erase p, ((8 : ℝ) / (p : ℝ)) * ((8 : ℝ) / (q : ℝ)) *
          (((Finset.Icc 1 M).filter (fun m => p ∣ (K - m ^ 2) ∧ q ∣ (K - m ^ 2))).card : ℝ) ≤
          ∑ q ∈ P2all, 512 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) := by
        calc _ ≤ ∑ q ∈ P2all.erase p, 512 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) :=
              Finset.sum_le_sum fun q hq => hoff q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
          _ ≤ ∑ q ∈ P2all, 512 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..) fun _ _ _ => by positivity
      linarith
    calc ∑ p ∈ P2all, ∑ q ∈ P2all, _
        ≤ ∑ p ∈ P2all, (256 * (M : ℝ) / ((p : ℝ) ^ 3) +
            ∑ q ∈ P2all, 512 * (M : ℝ) / (((p : ℝ) ^ 2) * ((q : ℝ) ^ 2))) :=
          Finset.sum_le_sum hsplit_pq
      _ = (256 * (M : ℝ)) * (∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 3)) +
          (512 * (M : ℝ)) * (∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 2)) ^ 2 := by
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          · rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
      _ ≤ (256 * (M : ℝ)) * (1 / ((z : ℝ) ^ 2)) + (512 * (M : ℝ)) * (1 / (z : ℝ)) ^ 2 := by
          have hcube : ∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 3) ≤ 1 / ((z : ℝ) ^ 2) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => by positivity).trans
              (sum_inv_cube_tail z L (by omega))
          have hsq : ∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / (z : ℝ) :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => by positivity).trans
              (sum_inv_sq_tail z L (by omega))
          have hsq_nn : 0 ≤ ∑ p ∈ P2all, (1 : ℝ) / ((p : ℝ) ^ 2) := Finset.sum_nonneg fun _ _ => by positivity
          have hsq2 := pow_le_pow_left₀ hsq_nn hsq 2
          nlinarith
      _ = 768 * (M : ℝ) / ((z : ℝ) ^ 2) := by ring
  have hsplit_m : ∀ m ∈ Finset.Icc 1 M,
      (zone2Prod (N - 2 * m ^ 2) z L) ^ 2 ≤
      Real.exp 1 + Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (Y m) ^ 2 := by
    intro m hm
    have h1 := hB_le_expY m hm
    by_cases hY1 : Y m ≤ 1
    · have h2 : Real.exp (Y m) ≤ Real.exp 1 := Real.exp_le_exp.mpr hY1
      have h3 : 0 ≤ Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (Y m) ^ 2 := by positivity
      linarith
    · have hYgt : 1 < Y m := not_le.mp hY1
      have hYsq1 : 1 ≤ (Y m) ^ 2 := by nlinarith
      have h2 := hY_pt m
      have h3 : Real.exp (Y m) ≤ Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (Y m) ^ 2 := by
        nlinarith [Real.exp_pos 48, show 0 ≤ (Real.log (Real.log (N : ℝ))) ^ 16 by positivity]
      linarith [Real.exp_pos 1]
  calc ∑ m ∈ Finset.Icc 1 M, (zone2Prod (N - 2 * m ^ 2) z L) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M,
          (Real.exp 1 + Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (Y m) ^ 2) :=
        Finset.sum_le_sum hsplit_m
    _ = Real.exp 1 * (M : ℝ) +
        Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * ∑ m ∈ Finset.Icc 1 M, (Y m) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
          nsmul_eq_mul, mul_comm (M : ℝ), ← Finset.mul_sum]
    _ ≤ Real.exp 1 * (M : ℝ) +
        Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (768 * (M : ℝ) / ((z : ℝ) ^ 2)) := by
        gcongr
    _ ≤ (Real.exp 1 + 1) * (M : ℝ) := by
        have hz_sq_ge : (Real.log (Real.log (N : ℝ))) ^ 40 / 4 ≤ (z : ℝ) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hz_ge 2
          calc (Real.log (Real.log (N : ℝ))) ^ 40 / 4
              = ((Real.log (Real.log (N : ℝ))) ^ 20 / 2) ^ 2 := by ring
            _ ≤ (z : ℝ) ^ 2 := h1
        have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
        have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
        have hratio : Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * 768 / ((z : ℝ) ^ 2) ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos hz_pos)]
          have h40 : (Real.log (Real.log (N : ℝ))) ^ 40 =
              (Real.log (Real.log (N : ℝ))) ^ 16 * (Real.log (Real.log (N : ℝ))) ^ 24 := by ring
          nlinarith [pow_pos hll_pos 16]
        have hmul : Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * (768 * (M : ℝ) / ((z : ℝ) ^ 2)) =
            (Real.exp 48 * (Real.log (Real.log (N : ℝ))) ^ 16 * 768 / ((z : ℝ) ^ 2)) * (M : ℝ) := by ring
        rw [hmul]
        nlinarith

lemma sum_singular_sq_le :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∃ N₂ : ℕ, 10000 ≤ N₂ ∧
      ∀ N M : ℕ, N₂ ≤ N → Even N → (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ) → (M : ℝ) ^ 4 ≤ (N : ℝ) →
        ∑ m ∈ Finset.Icc 1 M, (CentralSelberg.singular (N - 2 * m ^ 2)) ^ 2 ≤ C₂ * (M : ℝ) := by
  have ht_ll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht_lll : Tendsto (fun N : ℕ => Real.log (Real.log (Real.log (N : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp ht_ll
  have hev_zJ : ∀ᶠ N : ℕ in atTop,
      (600 * Real.log (Real.log (Real.log (N : ℝ))) + 1500) *
        (20 * Real.log (Real.log (Real.log (N : ℝ))) + 1) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
    filter_upwards [log_log_poly_lt_log 3 10000 (by norm_num) (by norm_num),
      ht_lll.eventually (eventually_ge_atTop (2 : ℝ))] with N hN h3
    nlinarith
  have hev_zone2 : ∀ᶠ N : ℕ in atTop,
      Real.exp 48 * 3072 ≤ (Real.log (Real.log (N : ℝ))) ^ 24 := by
    have hpow : Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ 24) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 24 ≠ 0)).comp ht_ll
    exact hpow.eventually (eventually_ge_atTop (Real.exp 48 * 3072))
  have hev_small : ∀ᶠ N : ℕ in atTop,
      (10 : ℝ) ≤ Real.log (Real.log (N : ℝ)) ∧
      (2 : ℝ) ≤ Real.log (Real.log (Real.log (N : ℝ))) ∧
      (Real.log (Real.log (N : ℝ))) ^ 20 + 2 ≤ Real.log (N : ℝ) ∧
      2 * (N : ℝ) ^ (1 / 2 : ℝ) + 4 ≤ (N : ℝ) / 2 := by
    have hll_log : Tendsto (fun N : ℕ => ((Real.log (Real.log (N : ℝ))) ^ 20 + 2) / Real.log (N : ℝ))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => (Real.log u) ^ 20 / u) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 20 (by norm_num : (1 : ℝ) ≠ 0)
      have h2 : Tendsto (fun u : ℝ => (2 : ℝ) / u) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h3 : Tendsto (fun u : ℝ => ((Real.log u) ^ 20 + 2) / u) atTop (𝓝 0) := by
        simpa [add_div] using h1.add h2
      exact h3.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hsqrt : Tendsto (fun N : ℕ => (2 * (N : ℝ) ^ (1 / 2 : ℝ) + 4) / (N : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => 2 * x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
      have h2 : Tendsto (fun x : ℝ => (4 : ℝ) / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h12 : Tendsto (fun x : ℝ => 2 * x ^ (-(1 / 2 : ℝ)) + 4 / x) atTop (𝓝 0) := by
        simpa using h1.add h2
      have h3 : Tendsto (fun x : ℝ => (2 * x ^ (1 / 2 : ℝ) + 4) / x) atTop (𝓝 0) := by
        refine h12.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [add_div, mul_div_assoc]
        congr 1
        rw [← Real.rpow_sub_one hx.ne']
        norm_num
      exact h3.comp tendsto_natCast_atTop_atTop
    filter_upwards [ht_ll.eventually (eventually_ge_atTop (10 : ℝ)),
      ht_lll.eventually (eventually_ge_atTop (2 : ℝ)),
      hll_log.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hsqrt.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      eventually_ge_atTop 10000] with N h1 h2 h3 h4 h5
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    refine ⟨h1, h2, (div_le_one hlogN_pos).mp h3.le, ?_⟩
    have h4' := (div_lt_iff₀ hN_pos).mp h4
    linarith
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hev_zJ.and (hev_zone2.and hev_small))
  refine ⟨4 * Real.exp 6 * Real.sqrt ((1 + 2 * Real.exp 48) * (Real.exp 1 + 1)), by positivity,
    max N₂ 10000, le_max_right .., ?_⟩
  intro N M hN hEven hMlo hMhi
  obtain ⟨hzJ, hzone2, hll10, hlll2, hzL, hsqrtN⟩ := hN₂ N ((le_max_left ..).trans hN)
  have hN10000 : 10000 ≤ N := (le_max_right ..).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    nlinarith
  obtain ⟨K, hNK⟩ := hEven
  have hKeq : N = 2 * K := by omega
  have hM2_le : 2 * M ^ 2 < N := by
    have hM2R : (M : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : ((M : ℝ) ^ 2) ^ 2 ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← pow_mul, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
        norm_num
        exact hMhi
      nlinarith [sq_nonneg ((M : ℝ) ^ 2), Real.rpow_nonneg hN_pos.le (1 / 2 : ℝ)]
    have hNgt : 2 * (M : ℝ) ^ 2 < (N : ℝ) := by linarith
    exact_mod_cast hNgt
  have hM2K : M ^ 2 ≤ K := by omega
  set L : ℕ := ⌊Real.log (N : ℝ)⌋₊
  set z : ℕ := ⌊(Real.log (Real.log (N : ℝ))) ^ 20⌋₊
  set J : ℕ := ⌊600 * Real.log (Real.log (Real.log (N : ℝ))) + 1400⌋₊
  have hz_ge : (Real.log (Real.log (N : ℝ))) ^ 20 / 2 ≤ (z : ℝ) := by
    have h1 : (Real.log (Real.log (N : ℝ))) ^ 20 - 1 < (z : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (10 : ℝ) ^ 20 ≤ (Real.log (Real.log (N : ℝ))) ^ 20 :=
      pow_le_pow_left₀ (by norm_num) hll10 20
    linarith
  have hz4 : 4 ≤ z := by
    apply Nat.le_floor
    have h2 : (10 : ℝ) ^ 20 ≤ (Real.log (Real.log (N : ℝ))) ^ 20 :=
      pow_le_pow_left₀ (by norm_num) hll10 20
    push_cast
    linarith [show (4 : ℝ) ≤ 10 ^ 20 by norm_num]
  have hz_le_L : z ≤ L := Nat.floor_mono (by linarith)
  have hL4 : 4 ≤ L := hz4.trans hz_le_L
  have hL_le_log : (L : ℝ) ≤ Real.log (N : ℝ) :=
    Nat.floor_le (by linarith [Real.log_pos (show (1 : ℝ) < N by exact_mod_cast (by omega : 1 < N))])
  let A : ℕ → ℝ := fun m => zone1Prod (N - 2 * m ^ 2) z
  let B : ℕ → ℝ := fun m => zone2Prod (N - 2 * m ^ 2) z L
  have hpt : ∀ m ∈ Finset.Icc 1 M,
      (CentralSelberg.singular (N - 2 * m ^ 2)) ^ 2 ≤ 4 * Real.exp 6 * (A m * B m) := by
    intro m hm
    have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
    have hv_pos : 0 < N - 2 * m ^ 2 := by
      have : m ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hmM 2
      omega
    have hv_le : N - 2 * m ^ 2 ≤ N := Nat.sub_le ..
    set v := N - 2 * m ^ 2
    unfold CentralSelberg.singular
    rw [← Finset.prod_pow]
    set P := v.primeFactors.filter (fun p : ℕ => 2 < p)
    set P3 := P.filter (fun p : ℕ => p = 3)
    set P1 := v.primeFactors.filter (fun p : ℕ => 5 ≤ p ∧ p ≤ z)
    set P2 := v.primeFactors.filter (fun p : ℕ => z < p ∧ p ≤ L)
    set P4 := v.primeFactors.filter (fun p : ℕ => L < p)
    have hP_sub : P ⊆ P3 ∪ (P1 ∪ (P2 ∪ P4)) := by
      intro p hp
      obtain ⟨hpf, hgt2⟩ := Finset.mem_filter.mp hp
      have hpr := Nat.prime_of_mem_primeFactors hpf
      by_cases h3 : p = 3
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h3⟩)
      · have hp5 : 5 ≤ p := by
          have := hpr.ne_one
          by_contra hlt
          have h4 : p = 4 := by omega
          subst h4
          exact (by decide : ¬ Nat.Prime 4) hpr
        apply Finset.mem_union_right
        by_cases h1 : p ≤ z
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpf, hp5, h1⟩)
        · apply Finset.mem_union_right
          by_cases h2 : p ≤ L
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpf, by omega, h2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpf, by omega⟩)
    have hone_le : ∀ p ∈ P3 ∪ (P1 ∪ (P2 ∪ P4)), 1 ≤ (1 + 1 / ((p : ℝ) - 2)) ^ 2 := by
      intro p hp
      have hp_gt2 : 2 < p := by
        simp only [Finset.mem_union, Finset.mem_filter, P3, P, P1, P2, P4] at hp
        rcases hp with ⟨⟨_, h⟩, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩ <;> omega
      have hpos : 0 ≤ 1 / ((p : ℝ) - 2) := by
        have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt2
        positivity
      nlinarith
    have hdisj1 : Disjoint P3 (P1 ∪ (P2 ∪ P4)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h3 : p = 3 := (Finset.mem_filter.mp hp1).2
      simp only [Finset.mem_union, Finset.mem_filter, P1, P2, P4] at hp2
      rcases hp2 with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩ <;> omega
    have hdisj2 : Disjoint P1 (P2 ∪ P4) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hle : p ≤ z := (Finset.mem_filter.mp hp1).2.2
      simp only [Finset.mem_union, Finset.mem_filter, P2, P4] at hp2
      rcases hp2 with ⟨_, h, _⟩ | ⟨_, h⟩ <;> omega
    have hdisj3 : Disjoint P2 P4 := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hle : p ≤ L := (Finset.mem_filter.mp hp1).2.2
      have hgt : L < p := (Finset.mem_filter.mp hp2).2
      omega
    have hP3_le : ∏ p ∈ P3, (1 + 1 / ((p : ℝ) - 2)) ^ 2 ≤ 4 := by
      by_cases hmem3 : 3 ∈ P3
      · have heq : P3 = {3} := by
          ext p; simp only [Finset.mem_singleton]
          exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => h ▸ hmem3⟩
        rw [heq]; norm_num
      · have hemp : P3 = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          exact hmem3 ((Finset.mem_filter.mp hp).2 ▸ hp)
        rw [hemp]; norm_num
    have hP4_le : ∏ p ∈ P4, (1 + 1 / ((p : ℝ) - 2)) ^ 2 ≤ Real.exp 6 :=
      zone3_prod_bound N v hN10000 hv_pos hv_le
    have hA_nn : 0 ≤ A m := Finset.prod_nonneg fun _ _ => sq_nonneg _
    have hB_nn : 0 ≤ B m := Finset.prod_nonneg fun _ _ => sq_nonneg _
    calc ∏ p ∈ P, (1 + 1 / ((p : ℝ) - 2)) ^ 2
        ≤ ∏ p ∈ P3 ∪ (P1 ∪ (P2 ∪ P4)), (1 + 1 / ((p : ℝ) - 2)) ^ 2 :=
          Finset.prod_le_prod_of_subset_of_one_le₀ hP_sub (fun _ _ => sq_nonneg _)
            (fun p hp _ => hone_le p hp)
      _ = (∏ p ∈ P3, (1 + 1 / ((p : ℝ) - 2)) ^ 2) *
          (A m * (B m * ∏ p ∈ P4, (1 + 1 / ((p : ℝ) - 2)) ^ 2)) := by
          rw [Finset.prod_union hdisj1, Finset.prod_union hdisj2, Finset.prod_union hdisj3]
          dsimp only [A, B, zone1Prod, zone2Prod]
      _ ≤ 4 * (A m * (B m * Real.exp 6)) := by
          have hP4_nn : 0 ≤ ∏ p ∈ P4, (1 + 1 / ((p : ℝ) - 2)) ^ 2 := Finset.prod_nonneg fun _ _ => sq_nonneg _
          apply mul_le_mul hP3_le _ (mul_nonneg hA_nn (mul_nonneg hB_nn hP4_nn)) (by norm_num)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP4_le hB_nn) hA_nn
      _ = 4 * Real.exp 6 * (A m * B m) := by ring
  have hzJ_pow : (z : ℝ) ^ J ≤ (M : ℝ) := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hlog_z : Real.log (z : ℝ) ≤ 20 * Real.log (Real.log (Real.log (N : ℝ))) := by
      have hz_le : (z : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 20 := Nat.floor_le (by positivity)
      calc Real.log (z : ℝ) ≤ Real.log ((Real.log (Real.log (N : ℝ))) ^ 20) := Real.log_le_log hz_pos hz_le
        _ = 20 * Real.log (Real.log (Real.log (N : ℝ))) := by rw [Real.log_pow]; norm_num
    have hJ_le : (J : ℝ) ≤ 600 * Real.log (Real.log (Real.log (N : ℝ))) + 1400 :=
      Nat.floor_le (by linarith)
    have hlog_prod : (J : ℝ) * Real.log (z : ℝ) ≤ Real.log (M : ℝ) := by
      have hM_log : 2 * Real.log (Real.log (N : ℝ)) ≤ Real.log (M : ℝ) := by
        have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        have h := Real.log_le_log (sq_pos_of_pos hlogN_pos) hMlo
        rw [Real.log_pow] at h
        norm_num at h
        linarith
      have h1 : (J : ℝ) * Real.log (z : ℝ) ≤
          (600 * Real.log (Real.log (Real.log (N : ℝ))) + 1500) *
            (20 * Real.log (Real.log (Real.log (N : ℝ))) + 1) := by
        have hlogz_nn : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z))
        have hJ_nn : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
        nlinarith
      exact h1.trans (hzJ.trans hM_log)
    rw [← Real.exp_log (pow_pos hz_pos J), ← Real.exp_log hM_pos]
    apply Real.exp_le_exp.mpr
    rwa [Real.log_pow]
  have hJ_ge : 2 * Real.exp 1 * (∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ)) ≤ (J : ℝ) := by
    have hsum := sum_prime_inv_le z hz4
    have hsum12 : ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ) ≤
        24 * Real.log (Real.log (z : ℝ)) + 72 := by
      have h1 : ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ) =
          12 * ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      linarith
    have hllz : Real.log (Real.log (z : ℝ)) ≤ Real.log (Real.log (Real.log (N : ℝ))) + 4 := by
      have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
      have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
      have hlogz_le : Real.log (z : ℝ) ≤ 20 * Real.log (Real.log (Real.log (N : ℝ))) := by
        have hz_le : (z : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ 20 := Nat.floor_le (by positivity)
        calc Real.log (z : ℝ) ≤ Real.log ((Real.log (Real.log (N : ℝ))) ^ 20) := Real.log_le_log hz_pos hz_le
          _ = 20 * Real.log (Real.log (Real.log (N : ℝ))) := by rw [Real.log_pow]; norm_num
      have hll_ne : Real.log (Real.log (N : ℝ)) ≠ 0 := by linarith
      calc Real.log (Real.log (z : ℝ))
          ≤ Real.log (20 * Real.log (Real.log (Real.log (N : ℝ)))) := Real.log_le_log hlogz_pos hlogz_le
        _ = Real.log 20 + Real.log (Real.log (Real.log (Real.log (N : ℝ)))) :=
            Real.log_mul (by norm_num) (by linarith)
        _ ≤ Real.log (Real.log (Real.log (N : ℝ))) + 4 := by
            have h20 : Real.log 20 ≤ 4 := by
              rw [Real.log_le_iff_le_exp (by norm_num)]
              have hgt : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
              have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
              rw [h4]
              calc (20 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
                _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hgt 4
            have hlog_le : Real.log (Real.log (Real.log (Real.log (N : ℝ)))) ≤
                Real.log (Real.log (Real.log (N : ℝ))) := by
              have h1 := Real.log_le_sub_one_of_pos (show 0 < Real.log (Real.log (Real.log (N : ℝ))) by linarith)
              linarith
            linarith
    have hJ_lo : 600 * Real.log (Real.log (Real.log (N : ℝ))) + 1399 ≤ (J : ℝ) := by
      have := Nat.sub_one_lt_floor (600 * Real.log (Real.log (Real.log (N : ℝ))) + 1400)
      linarith
    have he_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hsum_nn : 0 ≤ ∑ p ∈ (Finset.Icc 2 z).filter Nat.Prime, (12 : ℝ) / (p : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    nlinarith
  have hJ1 : 1 ≤ J := by
    apply Nat.le_floor
    push_cast
    linarith
  have hZone1 : ∑ m ∈ Finset.Icc 1 M, (A m) ^ 2 ≤ (1 + 2 * Real.exp 48) * (M : ℝ) :=
    zone1_sum_sq_le N M K z J hKeq hM2K hz4 hJ1 hzJ_pow hJ_ge
  have hZone2 : ∑ m ∈ Finset.Icc 1 M, (B m) ^ 2 ≤ (Real.exp 1 + 1) * (M : ℝ) :=
    zone2_sum_sq_le N M K z L hKeq hM2K hz4 hL4 hL_le_log hMlo hll10 hz_ge hzone2
  have hCS : ∑ m ∈ Finset.Icc 1 M, A m * B m ≤
      Real.sqrt ((1 + 2 * Real.exp 48) * (Real.exp 1 + 1)) * (M : ℝ) := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.Icc 1 M) A B
    have h2 : Real.sqrt (∑ m ∈ Finset.Icc 1 M, (A m) ^ 2) * Real.sqrt (∑ m ∈ Finset.Icc 1 M, (B m) ^ 2) ≤
        Real.sqrt ((1 + 2 * Real.exp 48) * (M : ℝ)) * Real.sqrt ((Real.exp 1 + 1) * (M : ℝ)) :=
      mul_le_mul (Real.sqrt_le_sqrt hZone1) (Real.sqrt_le_sqrt hZone2)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h3 : Real.sqrt ((1 + 2 * Real.exp 48) * (M : ℝ)) * Real.sqrt ((Real.exp 1 + 1) * (M : ℝ)) =
        Real.sqrt ((1 + 2 * Real.exp 48) * (Real.exp 1 + 1)) * (M : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      calc Real.sqrt (1 + 2 * Real.exp 48) * Real.sqrt (M : ℝ) *
            (Real.sqrt (Real.exp 1 + 1) * Real.sqrt (M : ℝ))
          = (Real.sqrt (1 + 2 * Real.exp 48) * Real.sqrt (Real.exp 1 + 1)) *
            (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) := by ring
        _ = Real.sqrt ((1 + 2 * Real.exp 48) * (Real.exp 1 + 1)) * (M : ℝ) := by
            rw [← Real.sqrt_mul (by positivity), Real.mul_self_sqrt hM_pos.le]
    exact h1.trans (h2.trans_eq h3)
  calc ∑ m ∈ Finset.Icc 1 M, (CentralSelberg.singular (N - 2 * m ^ 2)) ^ 2
      ≤ ∑ m ∈ Finset.Icc 1 M, 4 * Real.exp 6 * (A m * B m) := Finset.sum_le_sum hpt
    _ = 4 * Real.exp 6 * ∑ m ∈ Finset.Icc 1 M, A m * B m := by rw [← Finset.mul_sum]
    _ ≤ 4 * Real.exp 6 * (Real.sqrt ((1 + 2 * Real.exp 48) * (Real.exp 1 + 1)) * (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hCS (by positivity)
    _ = 4 * Real.exp 6 * Real.sqrt ((1 + 2 * Real.exp 48) * (Real.exp 1 + 1)) * (M : ℝ) := by ring

/-! ## Section 3: Conjunct 1 — Smooth major-arc integral and singular series lower bound -/

lemma bump_bounds {f : ℝ → ℝ} (hf : ∀ j : ℕ, ContDiff ℝ j f)
    (hsupp : Function.support f ⊆ Set.Icc (0 : ℝ) 1) :
    ∃ K0 K1 K2 : ℝ, 0 ≤ K0 ∧ 0 ≤ K1 ∧ 0 ≤ K2 ∧
      (∀ x : ℝ, |f x| ≤ K0) ∧
      (∀ x y : ℝ, |f x - f y| ≤ K1 * |x - y|) ∧
      (∀ x h : ℝ, |f (x + 2 * h) - 2 * f (x + h) + f x| ≤ K2 * h ^ 2) := by
  have h0 : Continuous f := (hf 0).continuous
  have h1c : ContDiff ℝ (0 + 1) (deriv f) := (contDiff_succ_iff_deriv.mp (hf 2)).2.2
  have h1 : Continuous (deriv f) := h1c.continuous
  have h2 : Continuous (deriv (deriv f)) := ((contDiff_succ_iff_deriv.mp h1c).2.2).continuous
  have hd1 : Differentiable ℝ f := (hf 1).differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv f) := h1c.differentiable (by norm_num)
  have hzero_out : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f x = 0 := fun x hx =>
    Function.notMem_support.mp fun h => hx (hsupp h)
  have hd1_out : ∀ x : ℝ, x < 0 ∨ 1 < x → deriv f x = 0 := by
    intro x hx
    have hnhds : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      rcases hx with hlt | hgt
      · filter_upwards [Iio_mem_nhds hlt] with y hy
        exact hzero_out y (fun h => not_le.mpr hy h.1)
      · filter_upwards [Ioi_mem_nhds hgt] with y hy
        exact hzero_out y (fun h => not_le.mpr hy h.2)
    rw [hnhds.deriv_eq, deriv_const]
  have hd2_out : ∀ x : ℝ, x < 0 ∨ 1 < x → deriv (deriv f) x = 0 := by
    intro x hx
    have hnhds : deriv f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      rcases hx with hlt | hgt
      · filter_upwards [Iio_mem_nhds hlt] with y hy
        exact hd1_out y (Or.inl hy)
      · filter_upwards [Ioi_mem_nhds hgt] with y hy
        exact hd1_out y (Or.inr hy)
    rw [hnhds.deriv_eq, deriv_const]
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn h0.continuousOn
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn h1.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn h2.continuousOn
  refine ⟨max M0 0, max M1 0, max M2 0, le_max_right .., le_max_right .., le_max_right .., ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have h := hM0 x hx
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left ..)
    · rw [hzero_out x hx, abs_zero]; exact le_max_right ..
  · have hd1_bdd : ∀ x : ℝ, ‖deriv f x‖ ≤ max M1 0 := by
      intro x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · exact (hM1 x hx).trans (le_max_left ..)
      · have hlt : x < 0 ∨ 1 < x := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hx; exact hx
        rw [hd1_out x hlt, norm_zero]; exact le_max_right ..
    intro x y
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => hd1 t)
      (fun t _ => hd1_bdd t) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa only [Real.norm_eq_abs] using h
  · have hd2_bdd : ∀ x : ℝ, ‖deriv (deriv f) x‖ ≤ max M2 0 := by
      intro x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · exact (hM2 x hx).trans (le_max_left ..)
      · have hlt : x < 0 ∨ 1 < x := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hx; exact hx
        rw [hd2_out x hlt, norm_zero]; exact le_max_right ..
    intro x h
    let g : ℝ → ℝ := fun t => f (t + h) - f t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (deriv f (t + h) - deriv f t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => f (s + h)) (deriv f (t + h)) t := by
        have hc := (hd1 (t + h)).hasDerivAt.comp t ((hasDerivAt_id t).add_const h)
        rw [mul_one] at hc
        exact hc
      exact h1.sub (hd1 t).hasDerivAt
    have hg_bdd : ∀ t : ℝ, ‖deriv g t‖ ≤ max M2 0 * |h| := by
      intro t
      rw [(hg_deriv t).deriv]
      have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (fun u _ => hd2 u)
        (fun u _ => hd2_bdd u) convex_univ (Set.mem_univ t) (Set.mem_univ (t + h))
      simpa only [add_sub_cancel_left, Real.norm_eq_abs] using hlip
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => (hg_deriv t).differentiableAt)
      (fun t _ => hg_bdd t) convex_univ (Set.mem_univ x) (Set.mem_univ (x + h))
    have heq : g (x + h) - g x = f (x + 2 * h) - 2 * f (x + h) + f x := by
      dsimp [g]; ring_nf
    rw [heq, add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    calc |f (x + 2 * h) - 2 * f (x + h) + f x|
        ≤ max M2 0 * |h| * |h| := hmv
      _ = max M2 0 * h ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

lemma sum_phi_lower {φ : ℝ → ℝ} (hcont : Continuous φ) (hnn : ∀ x, 0 ≤ φ x)
    (hpos : 0 < φ (3 / 4 : ℝ)) :
    ∃ cφ : ℝ, 0 < cφ ∧ ∃ M0 : ℕ, 1 ≤ M0 ∧ ∀ M : ℕ, M0 ≤ M →
      cφ * (M : ℝ) ≤ ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) := by
  have hopen : ∀ᶠ x in 𝓝 (3 / 4 : ℝ), φ (3 / 4 : ℝ) / 2 < φ x :=
    hcont.continuousAt.eventually (lt_mem_nhds (half_lt_self hpos))
  obtain ⟨δ, hδpos, hδball⟩ := Metric.eventually_nhds_iff.mp hopen
  set δ' := min δ (1 / 8 : ℝ)
  have hδ'pos : 0 < δ' := lt_min hδpos (by norm_num)
  refine ⟨(φ (3 / 4 : ℝ) / 2) * (δ' / 2), by positivity, max (⌈4 / δ'⌉₊) 16,
    le_trans (by norm_num : 1 ≤ 16) (le_max_right ..), ?_⟩
  intro M hM
  have hM16 : 16 ≤ M := (le_max_right ..).trans hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hMδ : 4 ≤ δ' * (M : ℝ) := by
    have h1 : 4 / δ' ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left ..).trans hM)
    have h2 := (div_le_iff₀ hδ'pos).mp h1
    linarith
  set a := ⌈((3 / 4 : ℝ) - δ' / 2) * (M : ℝ)⌉₊
  set b := ⌊((3 / 4 : ℝ) + δ' / 2) * (M : ℝ)⌋₊
  have ha1 : 1 ≤ a := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro h0
    have hle : ((3 / 4 : ℝ) - δ' / 2) * (M : ℝ) ≤ 0 := Nat.ceil_eq_zero.mp h0
    have hpos1 : 0 < (3 / 4 : ℝ) - δ' / 2 := by
      have : δ' ≤ 1 / 8 := min_le_right ..
      linarith
    linarith [mul_pos hpos1 hMpos]
  have hbM : b ≤ M := by
    apply Nat.floor_le_of_le
    have : δ' ≤ 1 / 8 := min_le_right ..
    nlinarith
  have hsub : Finset.Icc a b ⊆ Finset.Icc 1 M := fun m hm => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨ha1.trans h1, h2.trans hbM⟩
  have hcard : δ' / 2 * (M : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := by
    have ha_lt : (a : ℝ) < ((3 / 4 : ℝ) - δ' / 2) * (M : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by
        have : δ' ≤ 1 / 8 := min_le_right ..
        nlinarith)
    have hb_gt : ((3 / 4 : ℝ) + δ' / 2) * (M : ℝ) - 1 < (b : ℝ) := Nat.sub_one_lt_floor _
    have hab : a ≤ b := by
      have : (a : ℝ) ≤ (b : ℝ) := by linarith
      exact_mod_cast this
    rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    linarith
  calc (φ (3 / 4 : ℝ) / 2) * (δ' / 2) * (M : ℝ)
      = (φ (3 / 4 : ℝ) / 2) * (δ' / 2 * (M : ℝ)) := by ring
    _ ≤ (φ (3 / 4 : ℝ) / 2) * ((Finset.Icc a b).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = ∑ _m ∈ Finset.Icc a b, (φ (3 / 4 : ℝ) / 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ m ∈ Finset.Icc a b, φ ((m : ℝ) / (M : ℝ)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
        have hlo : (3 / 4 : ℝ) - δ' / 2 ≤ (m : ℝ) / (M : ℝ) := by
          rw [le_div_iff₀ hMpos]
          exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
        have hhi : (m : ℝ) / (M : ℝ) ≤ (3 / 4 : ℝ) + δ' / 2 := by
          rw [div_le_iff₀ hMpos]
          exact (by exact_mod_cast h2 : (m : ℝ) ≤ (b : ℝ)).trans (Nat.floor_le (by positivity))
        have hdist : dist ((m : ℝ) / (M : ℝ)) (3 / 4 : ℝ) < δ := by
          rw [Real.dist_eq, abs_lt]
          have hle : δ' ≤ δ := min_le_left ..
          constructor <;> linarith
        exact (hδball hdist).le
    _ ≤ ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hnn _

lemma J0_lower {W : ℝ → ℝ} (hcont : Continuous W) (hnn : ∀ x, 0 ≤ W x)
    (hpos : 0 < W (1 / 2 : ℝ)) :
    ∃ cW : ℝ, 0 < cW ∧ ∃ N1 : ℕ, 16 ≤ N1 ∧ ∀ N : ℕ, N1 ≤ N →
      cW * (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ)) := by
  have hopen : ∀ᶠ x in 𝓝 (1 / 2 : ℝ), W (1 / 2 : ℝ) / 2 < W x :=
    hcont.continuousAt.eventually (lt_mem_nhds (half_lt_self hpos))
  obtain ⟨δ, hδpos, hδball⟩ := Metric.eventually_nhds_iff.mp hopen
  set δ' := min δ (1 / 8 : ℝ)
  have hδ'pos : 0 < δ' := lt_min hδpos (by norm_num)
  refine ⟨(W (1 / 2 : ℝ) / 2) ^ 2 * (δ' / 2), by positivity, max (⌈4 / δ'⌉₊) 16, le_max_right .., ?_⟩
  intro N hN
  have hN16 : 16 ≤ N := (le_max_right ..).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNδ : 4 ≤ δ' * (N : ℝ) := by
    have h1 : 4 / δ' ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left ..).trans hN)
    have h2 := (div_le_iff₀ hδ'pos).mp h1
    linarith
  set a := ⌈((1 / 2 : ℝ) - δ' / 2) * (N : ℝ)⌉₊
  set b := ⌊((1 / 2 : ℝ) + δ' / 2) * (N : ℝ)⌋₊
  have ha1 : 1 ≤ a := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro h0
    have hle : ((1 / 2 : ℝ) - δ' / 2) * (N : ℝ) ≤ 0 := Nat.ceil_eq_zero.mp h0
    have : δ' ≤ 1 / 8 := min_le_right ..
    nlinarith
  have hbN : b ≤ N := by
    apply Nat.floor_le_of_le
    have : δ' ≤ 1 / 8 := min_le_right ..
    nlinarith
  have hsub : Finset.Icc a b ⊆ Finset.Icc 1 N := fun n hn => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨ha1.trans h1, h2.trans hbN⟩
  have hcard : δ' / 2 * (N : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := by
    have ha_lt : (a : ℝ) < ((1 / 2 : ℝ) - δ' / 2) * (N : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by have : δ' ≤ 1 / 8 := min_le_right ..; nlinarith)
    have hb_gt : ((1 / 2 : ℝ) + δ' / 2) * (N : ℝ) - 1 < (b : ℝ) := Nat.sub_one_lt_floor _
    have hab : a ≤ b := by
      have : (a : ℝ) ≤ (b : ℝ) := by linarith
      exact_mod_cast this
    rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    linarith
  calc (W (1 / 2 : ℝ) / 2) ^ 2 * (δ' / 2) * (N : ℝ)
      = (W (1 / 2 : ℝ) / 2) ^ 2 * (δ' / 2 * (N : ℝ)) := by ring
    _ ≤ (W (1 / 2 : ℝ) / 2) ^ 2 * ((Finset.Icc a b).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = ∑ _n ∈ Finset.Icc a b, (W (1 / 2 : ℝ) / 2) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ n ∈ Finset.Icc a b, W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        have hnN : n ≤ N := h2.trans hbN
        have hlo : (1 / 2 : ℝ) - δ' / 2 ≤ (n : ℝ) / (N : ℝ) := by
          rw [le_div_iff₀ hNpos]
          exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
        have hhi : (n : ℝ) / (N : ℝ) ≤ (1 / 2 : ℝ) + δ' / 2 := by
          rw [div_le_iff₀ hNpos]
          exact (by exact_mod_cast h2 : (n : ℝ) ≤ (b : ℝ)).trans (Nat.floor_le (by positivity))
        have hle : δ' ≤ δ := min_le_left ..
        have hd1 : dist ((n : ℝ) / (N : ℝ)) (1 / 2 : ℝ) < δ := by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        have hcast : ((N - n : ℕ) : ℝ) / (N : ℝ) = 1 - (n : ℝ) / (N : ℝ) := by
          rw [Nat.cast_sub hnN, sub_div, div_self hNpos.ne']
        have hd2 : dist (((N - n : ℕ) : ℝ) / (N : ℝ)) (1 / 2 : ℝ) < δ := by
          rw [hcast, Real.dist_eq, abs_lt]; constructor <;> linarith
        rw [sq]
        exact mul_le_mul (hδball hd1).le (hδball hd2).le (by positivity) (hnn _)
    _ ≤ ∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => mul_nonneg (hnn _) (hnn _)

/-! ### Double summation by parts for V(β) and tail integral bound -/

lemma norm_V_le {W : ℝ → ℝ} {K2 : ℝ} (hK2 : 0 ≤ K2)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (h2nd : ∀ x h : ℝ, |W (x + 2 * h) - 2 * W (x + h) + W x| ≤ K2 * h ^ 2)
    {N : ℕ} (hN : 20 ≤ N) {β : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ 1 / 2) :
    ‖∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β)‖ ≤
      K2 / (16 * (N : ℝ) * β ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  let w : ℤ → ℝ := fun n => W ((n : ℝ) / (N : ℝ))
  have hw_zero_lo : ∀ n : ℤ, n ≤ 2 → w n = 0 := by
    intro n hn
    apply Function.notMem_support.mp
    intro hmem
    have hlo : (1 / 5 : ℝ) ≤ (n : ℝ) / (N : ℝ) := (hsupp hmem).1
    have hnR : (n : ℝ) ≤ 2 := by exact_mod_cast hn
    have hNR : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have := (le_div_iff₀ hNpos).mp hlo
    linarith
  have hw_zero_hi : ∀ n : ℤ, (N : ℤ) - 2 ≤ n → w n = 0 := by
    intro n hn
    apply Function.notMem_support.mp
    intro hmem
    have hhi : (n : ℝ) / (N : ℝ) ≤ 4 / 5 := (hsupp hmem).2
    have hnR : (N : ℝ) - 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have hNR : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have := (div_le_iff₀ hNpos).mp hhi
    linarith
  set V : ℂ := ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β)
  -- First Abel summation: (e β - 1) * V = ∑ n ∈ Icc 1 N, (w(n-1) - w(n)) * e(n β)
  have habel1 : (e β - 1) * V =
      ∑ n ∈ Finset.Icc 1 N, ((w ((n : ℤ) - 1) - w (n : ℤ) : ℝ) : ℂ) * e ((n : ℝ) * β) := by
    have hshift : e β * V = ∑ n ∈ Finset.Icc 1 N, (w ((n : ℤ) - 1) : ℂ) * e ((n : ℝ) * β) := by
      dsimp only [V]
      rw [Finset.mul_sum]
      have h1 : ∀ n ∈ Finset.Icc 1 N,
          e β * ((W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β)) =
          (w (n : ℤ) : ℂ) * e (((n + 1 : ℕ) : ℝ) * β) := by
        intro n _
        have heq : β + (n : ℝ) * β = ((n + 1 : ℕ) : ℝ) * β := by push_cast; ring
        have hw : w (n : ℤ) = W ((n : ℝ) / (N : ℝ)) := by dsimp only [w]; simp
        rw [hw, ← mul_assoc, mul_comm (e β), mul_assoc, ← e_add, heq]
      rw [Finset.sum_congr rfl h1]
      have h2 : ∑ n ∈ Finset.Icc 1 N, (w (n : ℤ) : ℂ) * e (((n + 1 : ℕ) : ℝ) * β) =
          ∑ m ∈ Finset.Icc 2 (N + 1), (w ((m : ℤ) - 1) : ℂ) * e ((m : ℝ) * β) := by
        refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
        · intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a _ b _ h; omega
        · intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
          exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n _; congr 2; push_cast; ring
      rw [h2]
      have hsplit1 : Finset.Icc 2 (N + 1) = insert (N + 1) (Finset.Icc 2 N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit2 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp)]
      have hzero_N : w (((N + 1 : ℕ) : ℤ) - 1) = 0 := hw_zero_hi _ (by omega)
      have hzero_0 : w ((1 : ℤ) - 1) = 0 := hw_zero_lo _ (by omega)
      have hzero_1 : w (((1 : ℕ) : ℤ) - 1) = 0 := hzero_0
      rw [hzero_N, hzero_1]
      simp
    rw [sub_mul, one_mul, hshift]
    dsimp only [V]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hw : w (n : ℤ) = W ((n : ℝ) / (N : ℝ)) := by dsimp only [w]; simp
    rw [hw]; push_cast; ring
  -- Second Abel summation
  let d1 : ℤ → ℝ := fun n => w (n - 1) - w n
  have hd1_zero_lo : ∀ n : ℤ, n ≤ 2 → d1 n = 0 := fun n hn => by
    dsimp only [d1]; rw [hw_zero_lo (n - 1) (by omega), hw_zero_lo n hn, sub_self]
  have hd1_zero_hi : ∀ n : ℤ, (N : ℤ) - 1 ≤ n → d1 n = 0 := fun n hn => by
    dsimp only [d1]; rw [hw_zero_hi (n - 1) (by omega), hw_zero_hi n (by omega), sub_self]
  have habel2 : (e β - 1) ^ 2 * V =
      ∑ n ∈ Finset.Icc 1 N, ((w ((n : ℤ) - 2) - 2 * w ((n : ℤ) - 1) + w (n : ℤ) : ℝ) : ℂ) * e ((n : ℝ) * β) := by
    rw [sq, mul_assoc, habel1]
    have hshift2 : e β * (∑ n ∈ Finset.Icc 1 N, (d1 (n : ℤ) : ℂ) * e ((n : ℝ) * β)) =
        ∑ n ∈ Finset.Icc 1 N, (d1 ((n : ℤ) - 1) : ℂ) * e ((n : ℝ) * β) := by
      rw [Finset.mul_sum]
      have h1 : ∀ n ∈ Finset.Icc 1 N,
          e β * ((d1 (n : ℤ) : ℂ) * e ((n : ℝ) * β)) =
          (d1 (n : ℤ) : ℂ) * e (((n + 1 : ℕ) : ℝ) * β) := by
        intro n _
        have heq : β + (n : ℝ) * β = ((n + 1 : ℕ) : ℝ) * β := by push_cast; ring
        rw [← mul_assoc, mul_comm (e β), mul_assoc, ← e_add, heq]
      rw [Finset.sum_congr rfl h1]
      have h2 : ∑ n ∈ Finset.Icc 1 N, (d1 (n : ℤ) : ℂ) * e (((n + 1 : ℕ) : ℝ) * β) =
          ∑ m ∈ Finset.Icc 2 (N + 1), (d1 ((m : ℤ) - 1) : ℂ) * e ((m : ℝ) * β) := by
        refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
        · intro n hn; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a _ b _ h; omega
        · intro m hm; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
          exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n _; congr 2; push_cast; ring
      rw [h2]
      have hsplit1 : Finset.Icc 2 (N + 1) = insert (N + 1) (Finset.Icc 2 N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit2 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp)]
      have hzero_N : d1 (((N + 1 : ℕ) : ℤ) - 1) = 0 := hd1_zero_hi _ (by omega)
      have hzero_0 : d1 (((1 : ℕ) : ℤ) - 1) = 0 := hd1_zero_lo _ (by omega)
      rw [hzero_N, hzero_0]
      simp
    change (e β - 1) * (∑ n ∈ Finset.Icc 1 N, (d1 (n : ℤ) : ℂ) * e ((n : ℝ) * β)) = _
    rw [sub_mul, one_mul, hshift2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hdiff : d1 ((n : ℤ) - 1) - d1 (n : ℤ) = w ((n : ℤ) - 2) - 2 * w ((n : ℤ) - 1) + w (n : ℤ) := by
      dsimp only [d1]; ring_nf
    rw [← sub_mul, ← Complex.ofReal_sub, hdiff]
  have hnorm_lhs : ‖(e β - 1) ^ 2 * V‖ ≤ K2 / (N : ℝ) := by
    rw [habel2]
    calc ‖∑ n ∈ Finset.Icc 1 N, ((w ((n : ℤ) - 2) - 2 * w ((n : ℤ) - 1) + w (n : ℤ) : ℝ) : ℂ) * e ((n : ℝ) * β)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖((w ((n : ℤ) - 2) - 2 * w ((n : ℤ) - 1) + w (n : ℤ) : ℝ) : ℂ) * e ((n : ℝ) * β)‖ :=
          norm_sum_le ..
      _ ≤ ∑ _n ∈ Finset.Icc 1 N, K2 * (1 / (N : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have h := h2nd (((n : ℝ) - 2) / (N : ℝ)) (1 / (N : ℝ))
          have ha : ((n : ℝ) - 2) / (N : ℝ) + 2 * (1 / (N : ℝ)) = (n : ℝ) / (N : ℝ) := by
            field_simp [hNpos.ne']; ring
          have hb : ((n : ℝ) - 2) / (N : ℝ) + 1 / (N : ℝ) = ((n : ℝ) - 1) / (N : ℝ) := by
            field_simp [hNpos.ne']; ring
          rw [ha, hb] at h
          have hc : w ((n : ℤ) - 2) - 2 * w ((n : ℤ) - 1) + w (n : ℤ) =
              W ((n : ℝ) / (N : ℝ)) - 2 * W (((n : ℝ) - 1) / (N : ℝ)) + W (((n : ℝ) - 2) / (N : ℝ)) := by
            dsimp only [w]; push_cast; ring
          rw [hc]
          exact h
      _ = (N : ℝ) * (K2 * (1 / (N : ℝ)) ^ 2) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = K2 / (N : ℝ) := by field_simp [hNpos.ne']
  have hden : 16 * β ^ 2 ≤ ‖e β - 1‖ ^ 2 := by
    have h1 := norm_e_sub_one_ge hβ
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    calc 16 * β ^ 2 = (4 * |β|) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
      _ ≤ ‖e β - 1‖ ^ 2 := h2
  have hβ2_pos : 0 < 16 * β ^ 2 := by positivity
  rw [norm_mul, norm_pow] at hnorm_lhs
  have hV_le : ‖V‖ * (16 * β ^ 2) ≤ K2 / (N : ℝ) :=
    (mul_le_mul_of_nonneg_left hden (norm_nonneg V)).trans (by linarith)
  rw [le_div_iff₀ (by positivity)]
  have h1 := (le_div_iff₀ hNpos).mp hV_le
  linarith

lemma tail_integral_V_sq_le {W : ℝ → ℝ} {K2 : ℝ} (hK2 : 0 ≤ K2)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (h2nd : ∀ x h : ℝ, |W (x + 2 * h) - 2 * W (x + h) + W x| ≤ K2 * h ^ 2)
    {N : ℕ} (hN : 20 ≤ N) {rad : ℝ} (hrad0 : 0 < rad) (hrad : rad ≤ 1 / 2) :
    let V : ℝ → ℂ := fun β => ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β)
    (intervalIntegral (fun β => ‖V β‖ ^ 2) (-(1 / 2 : ℝ)) (-rad) volume) +
      (intervalIntegral (fun β => ‖V β‖ ^ 2) rad (1 / 2 : ℝ) volume) ≤
      K2 ^ 2 / (384 * (N : ℝ) ^ 2 * rad ^ 3) := by
  intro V
  have hVcont : Continuous V := continuous_sum_complex _ fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
  have hbound : ∀ β : ℝ, β ≠ 0 → |β| ≤ 1 / 2 →
      ‖V β‖ ^ 2 ≤ (K2 ^ 2 / (256 * (N : ℝ) ^ 2)) * (β ^ 4)⁻¹ := by
    intro β hβ0 hβ
    have h1 := norm_V_le hK2 hsupp h2nd hN hβ0 hβ
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine h2.trans_eq ?_
    have hNne : (N : ℝ) ≠ 0 := by positivity
    field_simp [hNne, hβ0]; ring
  have hpos_int : intervalIntegral (fun β : ℝ => (β ^ 4)⁻¹) rad (1 / 2 : ℝ) volume ≤
      1 / (3 * rad ^ 3) := by
    have hderiv : ∀ x ∈ Set.uIcc rad (1 / 2 : ℝ),
        HasDerivAt (fun t : ℝ => -(1 / (3 * t ^ 3))) ((x ^ 4)⁻¹) x := by
      intro x hx
      rw [Set.uIcc_of_le hrad] at hx
      have hx0 : x ≠ 0 := (hrad0.trans_le hx.1).ne'
      have h1 : HasDerivAt (fun t : ℝ => (-(1 / 3 : ℝ)) * t ^ (-3 : ℤ))
          ((-(1 / 3 : ℝ)) * ((-3 : ℤ) * x ^ (-3 - 1 : ℤ))) x :=
        (hasDerivAt_zpow (-3) x (Or.inl hx0)).const_mul _
      convert h1 using 1
      · ext t; rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]; ring
      · rw [show (-3 - 1 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]; push_cast; ring
    have hint : IntervalIntegrable (fun β : ℝ => (β ^ 4)⁻¹) volume rad (1 / 2 : ℝ) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hrad]
      intro x hx
      exact ((continuous_pow 4).continuousAt.inv₀ (pow_ne_zero 4 (hrad0.trans_le hx.1).ne')).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : 0 ≤ 1 / (3 * (1 / 2 : ℝ) ^ 3) := by positivity
    linarith
  have hright : intervalIntegral (fun β => ‖V β‖ ^ 2) rad (1 / 2 : ℝ) volume ≤
      (K2 ^ 2 / (256 * (N : ℝ) ^ 2)) * (1 / (3 * rad ^ 3)) := by
    have hint1 : IntervalIntegrable (fun β => ‖V β‖ ^ 2) volume rad (1 / 2 : ℝ) :=
      ((continuous_norm.comp hVcont).pow 2).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun β : ℝ => (K2 ^ 2 / (256 * (N : ℝ) ^ 2)) * (β ^ 4)⁻¹)
        volume rad (1 / 2 : ℝ) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hrad]
      intro x hx
      exact (continuousAt_const.mul ((continuous_pow 4).continuousAt.inv₀
        (pow_ne_zero 4 (hrad0.trans_le hx.1).ne'))).continuousWithinAt
    calc intervalIntegral (fun β => ‖V β‖ ^ 2) rad (1 / 2 : ℝ) volume
        ≤ intervalIntegral (fun β : ℝ => (K2 ^ 2 / (256 * (N : ℝ) ^ 2)) * (β ^ 4)⁻¹)
            rad (1 / 2 : ℝ) volume :=
          intervalIntegral.integral_mono_on hrad hint1 hint2 fun β hβ =>
            hbound β (hrad0.trans_le hβ.1).ne' (abs_le.mpr ⟨by linarith [hβ.1], hβ.2⟩)
      _ = (K2 ^ 2 / (256 * (N : ℝ) ^ 2)) * intervalIntegral (fun β : ℝ => (β ^ 4)⁻¹) rad (1 / 2 : ℝ) volume :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (K2 ^ 2 / (256 * (N : ℝ) ^ 2)) * (1 / (3 * rad ^ 3)) :=
          mul_le_mul_of_nonneg_left hpos_int (by positivity)
  have hleft : intervalIntegral (fun β => ‖V β‖ ^ 2) (-(1 / 2 : ℝ)) (-rad) volume ≤
      (K2 ^ 2 / (256 * (N : ℝ) ^ 2)) * (1 / (3 * rad ^ 3)) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -(1 / 2 : ℝ)) (b := -rad)
      (f := fun β => ‖V β‖ ^ 2)
    simp only [neg_neg] at hcomp
    have hsymm : ∀ β : ℝ, ‖V (-β)‖ ^ 2 = ‖V β‖ ^ 2 := by
      intro β
      have hconj : V (-β) = starRingEnd ℂ (V β) := by
        dsimp only [V]
        rw [map_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_mul, Complex.conj_ofReal]
        congr 1
        unfold e
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
        congr 1; push_cast; ring
      rw [hconj, RCLike.norm_conj]
    have hrew : intervalIntegral (fun β => ‖V β‖ ^ 2) (-(1 / 2 : ℝ)) (-rad) volume =
        intervalIntegral (fun β => ‖V β‖ ^ 2) rad (1 / 2 : ℝ) volume := by
      rw [← hcomp]
      exact intervalIntegral.integral_congr fun β _ => (hsymm β).symm
    rw [hrew]
    exact hright
  have hsum := add_le_add hleft hright
  refine hsum.trans_eq ?_
  have hNne : (N : ℝ) ≠ 0 := by positivity
  field_simp [hNne, hrad0.ne']; ring

lemma full_integral_V_sq {W : ℝ → ℝ} (N v : ℕ) (hv : v ≤ N) :
    let V : ℝ → ℂ := fun β => ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β)
    intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(v : ℝ) * β)) (-(1 / 2 : ℝ)) (1 / 2 : ℝ) volume =
      ((∑ n ∈ Finset.Icc 1 v,
        if n ≤ N ∧ v - n ≤ N ∧ 1 ≤ v - n then
          W ((n : ℝ) / (N : ℝ)) * W (((v - n : ℕ) : ℝ) / (N : ℝ))
        else 0 : ℝ) : ℂ) := by
  intro V
  have hexp : ∀ β : ℝ, V β ^ 2 * e (-(v : ℝ) * β) =
      ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
        ((W ((p.1 : ℝ) / (N : ℝ)) * W ((p.2 : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
          e (((((p.1 : ℤ) + (p.2 : ℤ) - (v : ℤ)) : ℤ) : ℝ) * β) := by
    intro β
    dsimp only [V]
    rw [sq, Finset.sum_mul, Finset.sum_mul, Finset.sum_product]
    refine Finset.sum_congr rfl fun n1 _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n2 _ => ?_
    have heq : (n1 : ℝ) * β + (n2 : ℝ) * β + -(v : ℝ) * β =
        ((((n1 : ℤ) + (n2 : ℤ) - (v : ℤ)) : ℤ) : ℝ) * β := by push_cast; ring
    calc (W ((n1 : ℝ) / (N : ℝ)) : ℂ) * e ((n1 : ℝ) * β) *
          ((W ((n2 : ℝ) / (N : ℝ)) : ℂ) * e ((n2 : ℝ) * β)) * e (-(v : ℝ) * β)
        = ((W ((n1 : ℝ) / (N : ℝ)) * W ((n2 : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
            (e ((n1 : ℝ) * β) * e ((n2 : ℝ) * β) * e (-(v : ℝ) * β)) := by push_cast; ring
      _ = _ := by rw [← e_add, ← e_add, heq]
  simp_rw [hexp]
  rw [integral_finset_sum_complex]
  · simp_rw [intervalIntegral.integral_const_mul, integral_e_int]
    rw [Complex.ofReal_sum]
    have hleft : ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
        ((W ((p.1 : ℝ) / (N : ℝ)) * W ((p.2 : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
          (if ((p.1 : ℤ) + (p.2 : ℤ) - (v : ℤ)) = 0 then (1 : ℂ) else 0) =
        ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 = v),
          ((W ((p.1 : ℝ) / (N : ℝ)) * W ((p.2 : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hiff : (p.1 : ℤ) + (p.2 : ℤ) - (v : ℤ) = 0 ↔ p.1 + p.2 = v := by omega
      by_cases h : p.1 + p.2 = v
      · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
      · rw [if_neg (mt hiff.mp h), if_neg h, mul_zero]
    simp_rw [apply_ite Complex.ofReal, Complex.ofReal_zero]
    rw [hleft, ← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hprod, hsum⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
      obtain ⟨h1lo, h1hi⟩ := Finset.mem_Icc.mp h1
      obtain ⟨h2lo, h2hi⟩ := Finset.mem_Icc.mp h2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_Icc.mpr ⟨h1lo, by omega⟩, h1hi, by omega, by omega⟩
    · intro p hp q hq heq
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      exact Prod.ext heq (by omega)
    · intro n hn
      obtain ⟨hIcc, hnN, hsubN, hsub1⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnv⟩ := Finset.mem_Icc.mp hIcc
      refine ⟨(n, v - n), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨Finset.mem_Icc.mpr ⟨hn1, hnN⟩, Finset.mem_Icc.mpr ⟨hsub1, hsubN⟩⟩, by omega⟩
    · intro p hp
      have hsum := (Finset.mem_filter.mp hp).2
      have hp2 : p.2 = v - p.1 := by omega
      rw [hp2]
  · intro p _
    exact (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

/-! ### Parity reduction of (q₁, q₂) and Ramanujan sum -/

lemma even_r_arc_coeff_zero {r c : ℕ} (hr : 1 ≤ r) (heven : 2 ∣ r) (hcop : Nat.Coprime c r) :
    let q₁ := (2 * r) / Nat.gcd c (2 * r)
    let q₂ := (2 * r) / Nat.gcd (c + r) (2 * r)
    (((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ)) ^ 2 +
      (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) ^ 2 = 0 := by
  have hc_odd : ¬ 2 ∣ c := fun h => by
    have h2 : 2 ∣ Nat.gcd c r := Nat.dvd_gcd h heven
    rw [hcop.gcd_eq_one] at h2; omega
  have hcr_odd : ¬ 2 ∣ (c + r) := fun h => by
    have : 2 ∣ c := (Nat.dvd_add_left heven).mp h
    exact hc_odd this
  have hg1 : Nat.gcd c (2 * r) = 1 := by
    have hcop2 : Nat.Coprime c 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hc_odd).symm
    exact (hcop2.mul_right hcop).gcd_eq_one
  have hg2 : Nat.gcd (c + r) (2 * r) = 1 := by
    have hcop2 : Nat.Coprime (c + r) 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hcr_odd).symm
    have hcopr : Nat.Coprime (c + r) r := by
      exact (Nat.coprime_add_self_right.mpr hcop.symm).symm
    exact (hcop2.mul_right hcopr).gcd_eq_one
  have hnsq : ¬ Squarefree (2 * r) := by
    obtain ⟨t, rfl⟩ := heven
    intro hsq
    have h4 : 2 * 2 ∣ 2 * (2 * t) := ⟨t, by ring⟩
    exact absurd (hsq 2 h4) (by norm_num)
  have hmu : ArithmeticFunction.moebius (2 * r) = 0 :=
    ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq
  simp [hg1, hg2, hmu]

lemma odd_r_arc_coeff_eq {r c : ℕ} (hodd : ¬ 2 ∣ r) (hcop : Nat.Coprime c r) :
    let q₁ := (2 * r) / Nat.gcd c (2 * r)
    let q₂ := (2 * r) / Nat.gcd (c + r) (2 * r)
    (((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ)) ^ 2 +
      (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) ^ 2 =
      2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 := by
  have hcop2r : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr hodd
  have hmu2r : ((ArithmeticFunction.moebius (2 * r) : ℤ) : ℝ) ^ 2 =
      ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 := by
    have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop2r
    have hm2 : ArithmeticFunction.moebius 2 = -1 := by
      rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    rw [hm, hm2, neg_one_mul]
    push_cast; ring
  have hphi2r : Nat.totient (2 * r) = Nat.totient r := by
    rw [Nat.totient_mul hcop2r, Nat.totient_two, one_mul]
  have hval2r : (((ArithmeticFunction.moebius (2 * r) : ℤ) : ℝ) / (Nat.totient (2 * r) : ℝ)) ^ 2 =
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 := by
    rw [div_pow, div_pow, hmu2r, hphi2r]
  have hcop_cr : Nat.Coprime (c + r) r :=
    (Nat.coprime_add_self_right.mpr hcop.symm).symm
  by_cases hc2 : 2 ∣ c
  · have hg1 : Nat.gcd c (2 * r) = 2 := by
      obtain ⟨k, rfl⟩ := hc2
      have hkr : Nat.Coprime k r := (Nat.coprime_mul_iff_left.mp hcop).2
      rw [Nat.gcd_mul_left, hkr.gcd_eq_one, mul_one]
    have hcr2 : ¬ 2 ∣ (c + r) := fun h => hodd ((Nat.dvd_add_right hc2).mp h)
    have hg2 : Nat.gcd (c + r) (2 * r) = 1 :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr hcr2).symm.mul_right hcop_cr).gcd_eq_one
    dsimp only
    rw [hg1, hg2, Nat.mul_div_right r (by norm_num), Nat.div_one, hval2r]
    ring
  · have hg1 : Nat.gcd c (2 * r) = 1 :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr hc2).symm.mul_right hcop).gcd_eq_one
    have hcr2 : 2 ∣ (c + r) := by omega
    have hg2 : Nat.gcd (c + r) (2 * r) = 2 := by
      obtain ⟨k, hk⟩ := hcr2
      have hkr : Nat.Coprime k r := by
        rw [hk] at hcop_cr
        exact (Nat.coprime_mul_iff_left.mp hcop_cr).2
      rw [hk, Nat.gcd_mul_left, hkr.gcd_eq_one, mul_one]
    dsimp only
    rw [hg1, hg2, Nat.div_one, Nat.mul_div_right r (by norm_num), hval2r]
    ring

lemma sum_e_div_eq (d : ℕ) (hd : 0 < d) (k : ℕ) :
    ∑ j ∈ Finset.range d, e (-((k : ℝ) * (j : ℝ) / (d : ℝ))) =
      if d ∣ k then (d : ℂ) else 0 := by
  by_cases hdk : d ∣ k
  · obtain ⟨q, rfl⟩ := hdk
    rw [if_pos ⟨q, rfl⟩]
    have hterm : ∀ j ∈ Finset.range d, e (-(((d * q : ℕ) : ℝ) * (j : ℝ) / (d : ℝ))) = 1 := by
      intro j _
      have hdne : (d : ℝ) ≠ 0 := by positivity
      have heq : -(((d * q : ℕ) : ℝ) * (j : ℝ) / (d : ℝ)) = ((-(q * j : ℕ) : ℤ) : ℝ) := by
        push_cast; field_simp [hdne]
      rw [heq]
      exact e_int _
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [if_neg hdk]
    set ζ : ℂ := e (-((k : ℝ) / (d : ℝ)))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have harg : ∃ m : ℤ, (((2 * Real.pi * (-((k : ℝ) / (d : ℝ))) : ℝ) : ℂ) * Complex.I) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp only [ζ, e] at h1
        exact Complex.exp_eq_one_iff.mp h1
      obtain ⟨m, hm⟩ := harg
      have hrew : (m : ℂ) * (2 * ↑Real.pi * Complex.I) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrew] at hm
      have him := congrArg Complex.im hm
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, zero_mul] at him
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hdne : (d : ℝ) ≠ 0 := by positivity
      have heq : -(k : ℝ) = (m : ℝ) * (d : ℝ) := by
        have h2 : -((k : ℝ) / (d : ℝ)) = (m : ℝ) := by
          have h3 : (2 * Real.pi) * (-((k : ℝ) / (d : ℝ))) = (2 * Real.pi) * (m : ℝ) := by linarith
          exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hpi) h3
        have h4 : (k : ℝ) / (d : ℝ) = -(m : ℝ) := by linarith
        have h5 : (k : ℝ) = -(m : ℝ) * (d : ℝ) := (div_eq_iff hdne).mp h4
        linarith
      have hint : -(k : ℤ) = m * (d : ℤ) := by exact_mod_cast heq
      have hdvdZ : (d : ℤ) ∣ (k : ℤ) := ⟨-m, by linarith⟩
      exact hdk (Int.ofNat_dvd.mp hdvdZ)
    have hpow : ∑ j ∈ Finset.range d, e (-((k : ℝ) * (j : ℝ) / (d : ℝ))) =
        ∑ j ∈ Finset.range d, ζ ^ j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [ζ, e]
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hpow, geom_sum_eq hζ_ne]
    have hζd : ζ ^ d = 1 := by
      dsimp only [ζ, e]
      rw [← Complex.exp_nat_mul]
      have hdne : (d : ℝ) ≠ 0 := by positivity
      have hreal : (d : ℝ) * (2 * Real.pi * -((k : ℝ) / (d : ℝ))) = ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hdne]
      have harg : (d : ℂ) * ((((2 * Real.pi * -((k : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I)) =
          ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have h1 : (d : ℂ) * ((((2 * Real.pi * -((k : ℝ) / (d : ℝ)) : ℝ) : ℂ) * Complex.I)) =
            (((d : ℝ) * (2 * Real.pi * -((k : ℝ) / (d : ℝ))) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [h1, hreal]
        push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (-k)
    rw [hζd, sub_self, zero_div]

lemma ramanujan_sum_eq (r k : ℕ) (hr : 1 ≤ r) :
    ∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
        e (-((k : ℝ) * (c : ℝ) / (r : ℝ))) =
      ((∑ d ∈ r.divisors, (ArithmeticFunction.moebius (r / d) : ℝ) *
        (if d ∣ k then (d : ℝ) else 0) : ℝ) : ℂ) := by
  have hr0 : r ≠ 0 := by omega
  -- Shift Icc 1 r to range r (since c = r gives same value as c = 0 mod r)
  have hshift : ∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
        e (-((k : ℝ) * (c : ℝ) / (r : ℝ))) =
      ∑ c ∈ (Finset.range r).filter (fun c => Nat.Coprime c r),
        e (-((k : ℝ) * (c : ℝ) / (r : ℝ))) := by
    refine Finset.sum_bij (fun c _ => c % r) ?_ ?_ ?_ ?_
    · intro c hc
      obtain ⟨_, hcop⟩ := Finset.mem_filter.mp hc
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (Nat.mod_lt c (by omega)), ?_⟩
      unfold Nat.Coprime at hcop ⊢
      rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact hcop
    · intro a ha b hb hab
      obtain ⟨haI, _⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbI, _⟩ := Finset.mem_filter.mp hb
      obtain ⟨ha1, har⟩ := Finset.mem_Icc.mp haI
      obtain ⟨hb1, hbr⟩ := Finset.mem_Icc.mp hbI
      by_cases har' : a = r <;> by_cases hbr' : b = r
      · rw [har', hbr']
      · rw [har', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
      · rw [hbr', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab; exact hab
    · intro c hc
      obtain ⟨hcr, hcop⟩ := Finset.mem_filter.mp hc
      have hlt := Finset.mem_range.mp hcr
      by_cases hc0 : c = 0
      · subst hc0
        refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr, le_rfl⟩, ?_⟩, Nat.mod_self r⟩
        simpa using hcop
      · refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop⟩,
          Nat.mod_eq_of_lt hlt⟩
    · intro c hc
      obtain ⟨hIcc, _⟩ := Finset.mem_filter.mp hc
      obtain ⟨_, hcr⟩ := Finset.mem_Icc.mp hIcc
      by_cases heq : c = r
      · rw [heq, Nat.mod_self, Nat.cast_zero, mul_zero, zero_div, neg_zero, e_zero]
        have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast hr0
        have harg : -((k : ℝ) * (r : ℝ) / (r : ℝ)) = ((-k : ℤ) : ℝ) := by
          push_cast; field_simp [hrne]
        rw [harg]
        exact e_int (-k)
      · rw [Nat.mod_eq_of_lt (by omega)]
  rw [hshift]
  -- Replace Coprime indicator by ∑_{g ∣ gcd(c, r)} μ(g)
  have hmob : ∀ c ∈ Finset.range r,
      (if Nat.Coprime c r then e (-((k : ℝ) * (c : ℝ) / (r : ℝ))) else 0) =
      ∑ g ∈ r.divisors, (if g ∣ c then ((ArithmeticFunction.moebius g : ℤ) : ℂ) *
        e (-((k : ℝ) * (c : ℝ) / (r : ℝ))) else 0) := by
    intro c _
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hfilt : r.divisors.filter (· ∣ c) = (Nat.gcd c r).divisors := by
      ext g
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      have hg0 : Nat.gcd c r ≠ 0 := by
        intro h; exact hr0 (Nat.eq_zero_of_gcd_eq_zero_right h)
      exact ⟨fun ⟨⟨hgr, _⟩, hgc⟩ => ⟨⟨hgc, hgr⟩, hg0⟩, fun ⟨⟨hgc, hgr⟩, _⟩ => ⟨⟨hgr, hr0⟩, hgc⟩⟩
    rw [hfilt]
    have hsum_mu : ∑ g ∈ (Nat.gcd c r).divisors, ((ArithmeticFunction.moebius g : ℤ) : ℂ) =
        if Nat.gcd c r = 1 then (1 : ℂ) else 0 := by
      have h1 : ∑ g ∈ (Nat.gcd c r).divisors, (ArithmeticFunction.moebius g : ℤ) =
          if Nat.gcd c r = 1 then 1 else 0 := by
        have h2 := ArithmeticFunction.moebius_mul_coe_zeta
        have h3 := congrArg (fun f : ArithmeticFunction ℤ => f (Nat.gcd c r)) h2
        rw [ArithmeticFunction.mul_apply] at h3
        simp only [ArithmeticFunction.one_apply, ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply] at h3
        have h4 : ∑ x ∈ (Nat.gcd c r).divisorsAntidiagonal,
            ArithmeticFunction.moebius x.1 * ((if x.2 = 0 then (0 : ℕ) else 1 : ℕ) : ℤ) =
            ∑ g ∈ (Nat.gcd c r).divisors, ArithmeticFunction.moebius g := by
          rw [Nat.sum_divisorsAntidiagonal (fun a b =>
            ArithmeticFunction.moebius a * ((if b = 0 then (0 : ℕ) else 1 : ℕ) : ℤ))]
          refine Finset.sum_congr rfl fun g hg => ?_
          have hne : Nat.gcd c r / g ≠ 0 := by
            obtain ⟨hdvd, hg0⟩ := Nat.mem_divisors.mp hg
            have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) hdvd
            exact (Nat.div_pos hle (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hg0))).ne'
          simp [hne]
        rw [← h4]
        exact h3
      have hcast := congrArg (Int.cast (R := ℂ)) h1
      simpa using hcast
    rw [hsum_mu]
    unfold Nat.Coprime
    split_ifs <;> simp
  rw [Finset.sum_filter, Finset.sum_congr rfl hmob, Finset.sum_comm]
  have hinner : ∀ g ∈ r.divisors,
      ∑ c ∈ Finset.range r, (if g ∣ c then ((ArithmeticFunction.moebius g : ℤ) : ℂ) *
        e (-((k : ℝ) * (c : ℝ) / (r : ℝ))) else 0) =
      ((ArithmeticFunction.moebius g : ℤ) : ℂ) *
        (if (r / g) ∣ k then ((r / g : ℕ) : ℂ) else 0) := by
    intro g hg
    obtain ⟨hgr, _⟩ := Nat.mem_divisors.mp hg
    have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hgr (by omega)
    have hd0 : 0 < r / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgr) hg0
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    have hbij : ∑ c ∈ (Finset.range r).filter (g ∣ ·), e (-((k : ℝ) * (c : ℝ) / (r : ℝ))) =
        ∑ j ∈ Finset.range (r / g), e (-((k : ℝ) * (j : ℝ) / ((r / g : ℕ) : ℝ))) := by
      refine Finset.sum_bij (fun c _ => c / g) ?_ ?_ ?_ ?_
      · intro c hc
        exact Finset.mem_range.mpr (Nat.div_lt_div_of_lt_of_dvd hgr (Finset.mem_range.mp (Finset.mem_filter.mp hc).1))
      · intro a ha b hb hab
        have hga := (Finset.mem_filter.mp ha).2
        have hgb := (Finset.mem_filter.mp hb).2
        rw [← Nat.mul_div_cancel' hga, ← Nat.mul_div_cancel' hgb, hab]
      · intro j hj
        refine ⟨g * j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right g j⟩,
          Nat.mul_div_cancel_left j hg0⟩
        have hjlt := Finset.mem_range.mp hj
        calc g * j < g * (r / g) := Nat.mul_lt_mul_of_pos_left hjlt hg0
          _ = r := Nat.mul_div_cancel' hgr
      · intro c hc
        have hgc := (Finset.mem_filter.mp hc).2
        have hgrR : (r : ℝ) = (g : ℝ) * ((r / g : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hgr).symm
        have hgcR : (c : ℝ) = (g : ℝ) * ((c / g : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hgc).symm
        have hgne : (g : ℝ) ≠ 0 := by positivity
        have hdne : ((r / g : ℕ) : ℝ) ≠ 0 := by positivity
        congr 1
        rw [hgrR, hgcR]
        field_simp [hgne, hdne]
    rw [hbij]
    exact sum_e_div_eq (r / g) hd0 k
  rw [Finset.sum_congr rfl hinner]
  rw [Complex.ofReal_sum]
  refine Finset.sum_bij (fun g _ => r / g) ?_ ?_ ?_ ?_
  · intro g hg
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hg), hr0⟩
  · intro a ha b hb hab
    have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
    have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb)
    have hpos : 0 < r / a := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors ha))
      (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors ha) (by omega))
    rw [hab] at h1
    exact Nat.eq_of_mul_eq_mul_right (by omega) (h1.trans h2.symm)
  · intro d hd
    refine ⟨r / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hr0⟩,
      Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hr0⟩
  · intro g hg
    have hdd : r / (r / g) = g := Nat.div_div_self (Nat.dvd_of_mem_divisors hg) hr0
    rw [hdd]
    split_ifs <;> simp

/-! ### Block averaging of φ in residue classes and singular series lower bound -/

lemma sum_phi_mod_diff {φ : ℝ → ℝ} {K0 K1 : ℝ} (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1)
    (hbdd : ∀ x, |φ x| ≤ K0) (hlip : ∀ x y, |φ x - φ y| ≤ K1 * |x - y|)
    (M d x : ℕ) (hM : 1 ≤ M) (hd : 1 ≤ d) :
    |(∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % d = x % d), φ ((m : ℝ) / (M : ℝ))) -
        (∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ))) / (d : ℝ)| ≤ K1 + 2 * K0 := by
  by_cases hd1 : d = 1
  · subst hd1
    have hfilt : (Finset.Icc 1 M).filter (fun m => m % 1 = x % 1) = Finset.Icc 1 M := by
      ext m; simp [Nat.mod_one]
    rw [hfilt, Nat.cast_one, div_one, sub_self, abs_zero]
    linarith
  have hd2 : 2 ≤ d := by omega
  have hd_pos : 0 < d := by omega
  have hdR : (0 : ℝ) < (d : ℝ) := by positivity
  have hMR : (0 : ℝ) < (M : ℝ) := by positivity
  set Q := M / d
  -- Split [1, M] into [1, Q*d] (full blocks) and (Q*d, M] (remainder block of size < d)
  have hQM : Q * d ≤ M := Nat.div_mul_le_self M d
  have hsplit_all : Finset.Icc 1 M = Finset.Icc 1 (Q * d) ∪ Finset.Ioc (Q * d) M := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj_all : Disjoint (Finset.Icc 1 (Q * d)) (Finset.Ioc (Q * d) M) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
  have hdisj_filt : Disjoint ((Finset.Icc 1 (Q * d)).filter (fun m => m % d = x % d))
      ((Finset.Ioc (Q * d) M).filter (fun m => m % d = x % d)) :=
    hdisj_all.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  rw [hsplit_all, Finset.filter_union, Finset.sum_union hdisj_all, add_div, Finset.sum_union hdisj_filt]
  -- Remainder block bound: ≤ 2 * K0
  have hrem_card : ((Finset.Ioc (Q * d) M).filter (fun m => m % d = x % d)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨haI, ham⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbI, hbm⟩ := Finset.mem_filter.mp hb
    obtain ⟨ha1, ha2⟩ := Finset.mem_Ioc.mp haI
    obtain ⟨hb1, hb2⟩ := Finset.mem_Ioc.mp hbI
    have hlt : M < Q * d + d := by
      have := Nat.div_add_mod M d
      have := Nat.mod_lt M hd_pos
      have : Q * d = d * (M / d) := mul_comm ..
      omega
    have hmod : a % d = b % d := ham.trans hbm.symm
    rcases le_total a b with hab | hba
    · have hdvd : d ∣ (b - a) := (Nat.modEq_iff_dvd' hab).mp hmod
      have hsub_lt : b - a < d := by omega
      have hzero : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hsub_lt
      omega
    · have hdvd : d ∣ (a - b) := (Nat.modEq_iff_dvd' hba).mp hmod.symm
      have hsub_lt : a - b < d := by omega
      have hzero : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hsub_lt
      omega
  have hrem1 : |∑ m ∈ (Finset.Ioc (Q * d) M).filter (fun m => m % d = x % d), φ ((m : ℝ) / (M : ℝ))| ≤ K0 := by
    calc _ ≤ ∑ m ∈ (Finset.Ioc (Q * d) M).filter (fun m => m % d = x % d), |φ ((m : ℝ) / (M : ℝ))| :=
          Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _m ∈ (Finset.Ioc (Q * d) M).filter (fun m => m % d = x % d), K0 :=
          Finset.sum_le_sum fun m _ => hbdd _
      _ = (((Finset.Ioc (Q * d) M).filter (fun m => m % d = x % d)).card : ℝ) * K0 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * K0 := mul_le_mul_of_nonneg_right (by exact_mod_cast hrem_card) hK0
      _ = K0 := one_mul K0
  have hrem2 : |(∑ m ∈ Finset.Ioc (Q * d) M, φ ((m : ℝ) / (M : ℝ))) / (d : ℝ)| ≤ K0 := by
    rw [abs_div, abs_of_pos hdR, div_le_iff₀ hdR]
    have hcard_rem : (Finset.Ioc (Q * d) M).card ≤ d := by
      rw [Nat.card_Ioc]
      have := Nat.div_add_mod M d
      have := Nat.mod_lt M hd_pos
      have : Q * d = d * (M / d) := mul_comm ..
      omega
    calc |∑ m ∈ Finset.Ioc (Q * d) M, φ ((m : ℝ) / (M : ℝ))|
        ≤ ∑ m ∈ Finset.Ioc (Q * d) M, |φ ((m : ℝ) / (M : ℝ))| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _m ∈ Finset.Ioc (Q * d) M, K0 := Finset.sum_le_sum fun _ _ => hbdd _
      _ = ((Finset.Ioc (Q * d) M).card : ℝ) * K0 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * K0 := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_rem) hK0
      _ = K0 * (d : ℝ) := mul_comm ..
  -- Full blocks bound: ≤ K1
  set r0 := if x % d = 0 then d else x % d
  have hr0_Icc : 1 ≤ r0 ∧ r0 ≤ d := by
    dsimp only [r0]; split_ifs with h
    · exact ⟨hd, le_rfl⟩
    · have := Nat.mod_lt x hd_pos; omega
  have hr0_mod : r0 % d = x % d := by
    dsimp only [r0]; split_ifs with h
    · rw [Nat.mod_self, h]
    · exact Nat.mod_eq_of_lt (Nat.mod_lt x hd_pos)
  have hfull_filt : ∑ m ∈ (Finset.Icc 1 (Q * d)).filter (fun m => m % d = x % d), φ ((m : ℝ) / (M : ℝ)) =
      ∑ j ∈ Finset.range Q, φ (((j * d + r0 : ℕ) : ℝ) / (M : ℝ)) := by
    refine Finset.sum_bij (fun m _ => (m - 1) / d) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hd_pos).mpr (by omega))
    · intro a ha b hb hab
      obtain ⟨haI, ham⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbI, hbm⟩ := Finset.mem_filter.mp hb
      have ha1 := (Finset.mem_Icc.mp haI).1
      have hb1 := (Finset.mem_Icc.mp hbI).1
      have hrem_eq : (a - 1) % d = (b - 1) % d := by
        have hma : a % d = b % d := ham.trans hbm.symm
        have ha' : a = (a - 1) + 1 := by omega
        have hb' : b = (b - 1) + 1 := by omega
        have h1mod : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
        have ha_lt := Nat.mod_lt (a - 1) hd_pos
        have hb_lt := Nat.mod_lt (b - 1) hd_pos
        have h1 : a % d = ((a - 1) % d + 1) % d := by
          conv_lhs => rw [ha']
          rw [Nat.add_mod, h1mod]
        have h2 : b % d = ((b - 1) % d + 1) % d := by
          conv_lhs => rw [hb']
          rw [Nat.add_mod, h1mod]
        rw [h1, h2] at hma
        by_cases hca : (a - 1) % d + 1 = d <;> by_cases hcb : (b - 1) % d + 1 = d
        · omega
        · rw [hca, Nat.mod_self, Nat.mod_eq_of_lt (show (b - 1) % d + 1 < d by omega)] at hma; omega
        · rw [hcb, Nat.mod_self, Nat.mod_eq_of_lt (show (a - 1) % d + 1 < d by omega)] at hma; omega
        · rw [Nat.mod_eq_of_lt (show (a - 1) % d + 1 < d by omega),
            Nat.mod_eq_of_lt (show (b - 1) % d + 1 < d by omega)] at hma; omega
      have hsub_eq : a - 1 = b - 1 := by
        rw [← Nat.div_add_mod (a - 1) d, ← Nat.div_add_mod (b - 1) d, hab, hrem_eq]
      omega
    · intro j hj
      have hjQ := Finset.mem_range.mp hj
      refine ⟨j * d + r0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩, ?_⟩
      · calc j * d + r0 ≤ j * d + d := by omega
          _ = (j + 1) * d := by ring
          _ ≤ Q * d := Nat.mul_le_mul_right d (by omega)
      · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, hr0_mod]
      · have hcomm : j * d = d * j := mul_comm j d
        have heq : j * d + r0 - 1 = (r0 - 1) + d * j := by omega
        rw [heq, Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt (by omega), zero_add]
    · intro m hm
      obtain ⟨hIcc, hmod⟩ := Finset.mem_filter.mp hm
      have hm1 := (Finset.mem_Icc.mp hIcc).1
      congr 2
      have hrem : (m - 1) % d = r0 - 1 := by
        have hm' : m = (m - 1) + 1 := by omega
        have h1mod : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
        have h1 : m % d = ((m - 1) % d + 1) % d := by
          conv_lhs => rw [hm']
          rw [Nat.add_mod, h1mod]
        have hlt := Nat.mod_lt (m - 1) hd_pos
        rw [h1] at hmod
        rw [← hr0_mod] at hmod
        dsimp only [r0] at hmod ⊢
        split_ifs at hmod ⊢ with hx0
        · rw [Nat.mod_self] at hmod
          by_cases hcase : (m - 1) % d + 1 = d
          · omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · have hxlt := Nat.mod_lt x hd_pos
          rw [Nat.mod_eq_of_lt hxlt] at hmod
          by_cases hcase : (m - 1) % d + 1 = d
          · rw [hcase, Nat.mod_self] at hmod; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
      have hrec := Nat.div_add_mod (m - 1) d
      have : (m - 1) / d * d + r0 = m := by
        have := mul_comm ((m - 1) / d) d
        omega
      exact_mod_cast this.symm
  have hfull_all : ∑ m ∈ Finset.Icc 1 (Q * d), φ ((m : ℝ) / (M : ℝ)) =
      ∑ j ∈ Finset.range Q, ∑ t ∈ Finset.Icc 1 d, φ (((j * d + t : ℕ) : ℝ) / (M : ℝ)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun m _ => ((m - 1) / d, (m - 1) % d + 1)) ?_ ?_ ?_ ?_
    · intro m hm
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
      rw [Finset.mem_product]
      exact ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hd_pos).mpr (by omega)),
        Finset.mem_Icc.mpr ⟨by omega, by have := Nat.mod_lt (m - 1) hd_pos; omega⟩⟩
    · intro a ha b hb hab
      have ha1 := (Finset.mem_Icc.mp ha).1
      have hb1 := (Finset.mem_Icc.mp hb).1
      have h1 : (a - 1) / d = (b - 1) / d := congrArg Prod.fst hab
      have h2 : (a - 1) % d + 1 = (b - 1) % d + 1 := congrArg Prod.snd hab
      have h2' : (a - 1) % d = (b - 1) % d := by omega
      have hsub_eq : a - 1 = b - 1 := by
        rw [← Nat.div_add_mod (a - 1) d, ← Nat.div_add_mod (b - 1) d, h1, h2']
      omega
    · intro p hp
      obtain ⟨hj, ht⟩ := Finset.mem_product.mp hp
      have hjQ := Finset.mem_range.mp hj
      obtain ⟨ht1, htd⟩ := Finset.mem_Icc.mp ht
      refine ⟨p.1 * d + p.2, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
      · calc p.1 * d + p.2 ≤ p.1 * d + d := by omega
          _ = (p.1 + 1) * d := by ring
          _ ≤ Q * d := Nat.mul_le_mul_right d (by omega)
      · have hcomm : p.1 * d = d * p.1 := mul_comm p.1 d
        have heq : p.1 * d + p.2 - 1 = (p.2 - 1) + d * p.1 := by omega
        apply Prod.ext
        · dsimp only; rw [heq, Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt (by omega), zero_add]
        · dsimp only; rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
    · intro m hm
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hrec := Nat.div_add_mod (m - 1) d
      have : (m - 1) / d * d + ((m - 1) % d + 1) = m := by
        have := mul_comm ((m - 1) / d) d
        omega
      congr 2
      exact_mod_cast this.symm
  have hfull_diff : |∑ m ∈ (Finset.Icc 1 (Q * d)).filter (fun m => m % d = x % d), φ ((m : ℝ) / (M : ℝ)) -
      (∑ m ∈ Finset.Icc 1 (Q * d), φ ((m : ℝ) / (M : ℝ))) / (d : ℝ)| ≤ K1 := by
    rw [hfull_filt, hfull_all, Finset.sum_div, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range Q,
            (φ (((j * d + r0 : ℕ) : ℝ) / (M : ℝ)) -
              (∑ t ∈ Finset.Icc 1 d, φ (((j * d + t : ℕ) : ℝ) / (M : ℝ))) / (d : ℝ))|
        ≤ ∑ j ∈ Finset.range Q,
            |φ (((j * d + r0 : ℕ) : ℝ) / (M : ℝ)) -
              (∑ t ∈ Finset.Icc 1 d, φ (((j * d + t : ℕ) : ℝ) / (M : ℝ))) / (d : ℝ)| :=
          Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _j ∈ Finset.range Q, K1 * ((d : ℝ) / (M : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hrew : φ (((j * d + r0 : ℕ) : ℝ) / (M : ℝ)) -
              (∑ t ∈ Finset.Icc 1 d, φ (((j * d + t : ℕ) : ℝ) / (M : ℝ))) / (d : ℝ) =
              (∑ t ∈ Finset.Icc 1 d, (φ (((j * d + r0 : ℕ) : ℝ) / (M : ℝ)) -
                φ (((j * d + t : ℕ) : ℝ) / (M : ℝ)))) / (d : ℝ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
              nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ hdR.ne']
          rw [hrew, abs_div, abs_of_pos hdR, div_le_iff₀ hdR]
          calc |∑ t ∈ Finset.Icc 1 d, (φ (((j * d + r0 : ℕ) : ℝ) / (M : ℝ)) -
                  φ (((j * d + t : ℕ) : ℝ) / (M : ℝ)))|
              ≤ ∑ t ∈ Finset.Icc 1 d, |φ (((j * d + r0 : ℕ) : ℝ) / (M : ℝ)) -
                  φ (((j * d + t : ℕ) : ℝ) / (M : ℝ))| := Finset.abs_sum_le_sum_abs ..
            _ ≤ ∑ _t ∈ Finset.Icc 1 d, K1 * ((d : ℝ) / (M : ℝ)) := by
                refine Finset.sum_le_sum fun t ht => ?_
                obtain ⟨ht1, htd⟩ := Finset.mem_Icc.mp ht
                refine (hlip _ _).trans (mul_le_mul_of_nonneg_left ?_ hK1)
                rw [← sub_div, abs_div, abs_of_pos hMR]
                apply div_le_div_of_nonneg_right _ hMR.le
                rw [abs_le]
                have h1 : ((j * d + r0 : ℕ) : ℝ) - ((j * d + t : ℕ) : ℝ) = (r0 : ℝ) - (t : ℝ) := by
                  push_cast; ring
                rw [h1]
                have hr0R1 : (1 : ℝ) ≤ (r0 : ℝ) := by exact_mod_cast hr0_Icc.1
                have hr0R2 : (r0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr0_Icc.2
                have htR1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
                have htR2 : (t : ℝ) ≤ (d : ℝ) := by exact_mod_cast htd
                constructor <;> linarith
            _ = (d : ℝ) * (K1 * ((d : ℝ) / (M : ℝ))) := by
                rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            _ = K1 * ((d : ℝ) / (M : ℝ)) * (d : ℝ) := mul_comm ..
      _ = (Q : ℝ) * (K1 * ((d : ℝ) / (M : ℝ))) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = K1 * (((Q * d : ℕ) : ℝ) / (M : ℝ)) := by push_cast; ring
      _ ≤ K1 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hMR).mpr (by exact_mod_cast hQM)) hK1
      _ = K1 := mul_one K1
  have htri : ∀ a b c d : ℝ, |(a + b) - (c + d)| ≤ |a - c| + |b| + |d| := fun a b c d => by
    have : (a + b) - (c + d) = (a - c) + b + (-d) := by ring
    rw [this]
    calc |(a - c) + b + (-d)| ≤ |(a - c) + b| + |-d| := abs_add_le ..
      _ ≤ |a - c| + |b| + |d| := by rw [abs_neg]; linarith [abs_add_le (a - c) b]
  exact (htri _ _ _ _).trans (by linarith)

lemma odd_sqf_totient_sq_ge (r : ℕ) (hodd : ¬ 2 ∣ r) (hsq : Squarefree r) :
    (r : ℝ) ^ (3 / 2 : ℝ) ≤ 2 * (r.totient : ℝ) ^ 2 := by
  have hr0 : r ≠ 0 := hsq.ne_zero
  have h4 : (r : ℝ) ^ 3 ≤ 4 * (r.totient : ℝ) ^ 4 := by
    have hnat : r ^ 3 ≤ 4 * r.totient ^ 4 := by
      have hprod : ∏ p ∈ r.primeFactors, p = r := Nat.prod_primeFactors_of_squarefree hsq
      have hphi : ∏ p ∈ r.primeFactors, (p - 1) = r.totient := by
        rw [Nat.totient_eq_prod_factorization hr0]
        rw [Finsupp.prod, Nat.support_factorization]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hfac1 : r.factorization p = 1 := by
          have hge1 : 1 ≤ r.factorization p := Nat.Prime.dvd_iff_one_le_factorization
            (Nat.prime_of_mem_primeFactors hp) hr0 |>.mp (Nat.dvd_of_mem_primeFactors hp)
          have hle1 : r.factorization p ≤ 1 := by
            by_contra hgt
            have hsqp : p * p ∣ r := by
              rw [← sq]
              exact (Nat.Prime.pow_dvd_iff_le_factorization (Nat.prime_of_mem_primeFactors hp) hr0).mpr (by omega)
            exact (Nat.prime_of_mem_primeFactors hp).not_isUnit (hsq p hsqp)
          omega
        rw [hfac1]; simp
      rw [← hphi]
      conv_lhs => rw [← hprod]
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      have h5 : ∀ p ∈ r.primeFactors, p ≠ 3 → p ^ 3 ≤ (p - 1) ^ 4 := by
        intro p hp hp3
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hp2 : p ≠ 2 := fun h => hodd (h ▸ Nat.dvd_of_mem_primeFactors hp)
        have hp5 : 5 ≤ p := by
          by_contra hlt
          have : p = 4 := by have := hpr.two_le; omega
          exact (by decide : ¬ Nat.Prime 4) (this ▸ hpr)
        have hsub : (p - 1) ^ 4 ≥ p ^ 3 := by
          set t := p - 5
          have hp_eq : p = t + 5 := by omega
          rw [hp_eq]
          have : t + 5 - 1 = t + 4 := by omega
          rw [this]
          nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
        exact hsub
      by_cases h3 : 3 ∈ r.primeFactors
      · rw [← Finset.mul_prod_erase _ _ h3, ← Finset.mul_prod_erase _ _ h3]
        have hrest : (∏ p ∈ r.primeFactors.erase 3, p ^ 3) ≤
            ∏ p ∈ r.primeFactors.erase 3, (p - 1) ^ 4 :=
          Finset.prod_le_prod' fun p hp =>
            h5 p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
        calc 3 ^ 3 * ∏ p ∈ r.primeFactors.erase 3, p ^ 3
            ≤ 4 * (3 - 1) ^ 4 * ∏ p ∈ r.primeFactors.erase 3, (p - 1) ^ 4 :=
              Nat.mul_le_mul (by norm_num) hrest
          _ = 4 * ((3 - 1) ^ 4 * ∏ p ∈ r.primeFactors.erase 3, (p - 1) ^ 4) := by ring
      · calc ∏ p ∈ r.primeFactors, p ^ 3
            ≤ ∏ p ∈ r.primeFactors, (p - 1) ^ 4 :=
              Finset.prod_le_prod' fun p hp => h5 p hp (fun heq => h3 (heq ▸ hp))
          _ ≤ 4 * ∏ p ∈ r.primeFactors, (p - 1) ^ 4 := Nat.le_mul_of_pos_left _ (by norm_num)
    exact_mod_cast hnat
  have hsq_eq : ((r : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (r : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg r)]
    norm_num
  have hsq_rhs : (2 * (r.totient : ℝ) ^ 2) ^ 2 = 4 * (r.totient : ℝ) ^ 4 := by ring
  nlinarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) r) (3 / 2 : ℝ),
    sq_nonneg ((r.totient : ℝ) ^ 2)]

lemma sum_inv_rpow_three_halves_tail (R₀ : ℕ) (hR : 1 ≤ R₀) (M : ℕ) :
    ∑ r ∈ Finset.Ioc R₀ M, (1 : ℝ) / ((r : ℝ) ^ (3 / 2 : ℝ)) ≤ 2 / Real.sqrt (R₀ : ℝ) := by
  by_cases h : R₀ ≤ M
  · have hstep : ∀ r ∈ Finset.Ioc R₀ M,
        (1 : ℝ) / ((r : ℝ) ^ (3 / 2 : ℝ)) ≤
          2 / Real.sqrt ((r - 1 : ℕ) : ℝ) - 2 / Real.sqrt (r : ℝ) := by
      intro r hr
      have hgt : R₀ < r := (Finset.mem_Ioc.mp hr).1
      have hr1 : 1 ≤ r - 1 := by omega
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      have ha : (0 : ℝ) < Real.sqrt ((r - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hr1)
      have hb : (0 : ℝ) < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr_pos
      have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      have hdiff_sq : (Real.sqrt (r : ℝ)) ^ 2 - (Real.sqrt ((r - 1 : ℕ) : ℝ)) ^ 2 = 1 := by
        rw [Real.sq_sqrt hr_pos.le, Real.sq_sqrt (by positivity), hcast]; ring
      have hsum_pos : 0 < Real.sqrt (r : ℝ) + Real.sqrt ((r - 1 : ℕ) : ℝ) := by linarith
      have hsub_eq : 2 / Real.sqrt ((r - 1 : ℕ) : ℝ) - 2 / Real.sqrt (r : ℝ) =
          2 / (Real.sqrt ((r - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ) *
            (Real.sqrt (r : ℝ) + Real.sqrt ((r - 1 : ℕ) : ℝ))) := by
        rw [div_sub_div _ _ ha.ne' hb.ne']
        rw [div_eq_div_iff (mul_ne_zero ha.ne' hb.ne') (mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hsum_pos.ne')]
        linear_combination 2 * Real.sqrt ((r - 1 : ℕ) : ℝ) * Real.sqrt (r : ℝ) * hdiff_sq
      rw [hsub_eq]
      have hr32 : (r : ℝ) ^ (3 / 2 : ℝ) = (r : ℝ) * Real.sqrt (r : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hr_pos.le (by norm_num)]
        norm_num
      rw [hr32]
      have hale : Real.sqrt ((r - 1 : ℕ) : ℝ) ≤ Real.sqrt (r : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le r 1)
      rw [div_le_div_iff₀ (mul_pos hr_pos hb) (mul_pos (mul_pos ha hb) hsum_pos)]
      have hsq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
      nlinarith
    have htele : ∀ m : ℕ, ∑ r ∈ Finset.Ioc R₀ (R₀ + m),
        (2 / Real.sqrt ((r - 1 : ℕ) : ℝ) - 2 / Real.sqrt (r : ℝ)) =
        2 / Real.sqrt (R₀ : ℝ) - 2 / Real.sqrt ((R₀ + m : ℕ) : ℝ) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.Ioc R₀ (R₀ + (k + 1)) = insert (R₀ + k + 1) (Finset.Ioc R₀ (R₀ + k)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih]
        have hsub : R₀ + k + 1 - 1 = R₀ + k := by omega
        have heq : R₀ + (k + 1) = R₀ + k + 1 := by omega
        rw [hsub, heq]; ring
    have hM : M = R₀ + (M - R₀) := by omega
    calc ∑ r ∈ Finset.Ioc R₀ M, (1 : ℝ) / ((r : ℝ) ^ (3 / 2 : ℝ))
        ≤ ∑ r ∈ Finset.Ioc R₀ M, (2 / Real.sqrt ((r - 1 : ℕ) : ℝ) - 2 / Real.sqrt (r : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = 2 / Real.sqrt (R₀ : ℝ) - 2 / Real.sqrt (M : ℝ) := by
          conv_lhs => rw [hM]
          rw [htele (M - R₀), ← hM]
      _ ≤ 2 / Real.sqrt (R₀ : ℝ) := by linarith [show (0 : ℝ) ≤ 2 / Real.sqrt (M : ℝ) by positivity]
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

lemma telescoping_one_sub_inv_sq (M : ℕ) (hM : 2 ≤ M) :
    (1 / 2 : ℝ) ≤ ∏ n ∈ Finset.Icc 2 M, (1 - 1 / ((n : ℝ) ^ 2)) := by
  have hval : ∀ k : ℕ, ∏ n ∈ Finset.Icc 2 (k + 2), (1 - 1 / ((n : ℝ) ^ 2)) =
      (((k + 2 : ℕ) : ℝ) + 1) / (2 * ((k + 2 : ℕ) : ℝ)) := by
    intro k
    induction k with
    | zero => norm_num
    | succ m ih =>
      have hsplit : Finset.Icc 2 (m + 1 + 2) = insert (m + 3) (Finset.Icc 2 (m + 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.prod_insert (by simp), ih]
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm3 : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      have heq1 : ((m + 1 + 2 : ℕ) : ℝ) = ((m + 3 : ℕ) : ℝ) := by push_cast; ring
      have heq2 : ((m + 3 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [heq1]
      field_simp [hm2, hm3]
      rw [heq2]; ring
  have hM' : M = (M - 2) + 2 := by omega
  conv_rhs => rw [hM']
  rw [hval (M - 2), ← hM']
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma singular_series_sum_lower (K R₀ : ℕ) (hR : 1024 ≤ R₀) :
    (1 / 4 : ℝ) ≤ ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
        ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (quadRootCount K d : ℝ) := by
  let aK : ℕ → ℝ := fun r =>
    (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
      ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (quadRootCount K d : ℝ)
  -- For odd squarefree r, aK r = ∏ p ∈ r.primeFactors, (quadRootCount K p - 1) / (p - 1)^2
  have haK_prod : ∀ r : ℕ, ¬ 2 ∣ r → Squarefree r →
      aK r = ∏ p ∈ r.primeFactors, (((quadRootCount K p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2)) := by
    intro r hodd hsq
    have hr0 : r ≠ 0 := hsq.ne_zero
    have hmu2 : ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hphi : (r.totient : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
      rw [Nat.totient_eq_prod_factorization hr0, Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hfac1 : r.factorization p = 1 := by
        have hge1 := (hpr.dvd_iff_one_le_factorization hr0).mp (Nat.dvd_of_mem_primeFactors hp)
        have hle1 : r.factorization p ≤ 1 := by
          by_contra hgt
          exact hpr.not_isUnit (hsq p (by
            rw [← sq]; exact (hpr.pow_dvd_iff_le_factorization hr0).mpr (by omega)))
        omega
      rw [hfac1, Nat.sub_self, pow_zero, one_mul, Nat.cast_sub hpr.one_le, Nat.cast_one]
    -- Show ∑_{d ∣ r} μ(r/d) * quadRootCount K d = ∏_{p ∈ r.primeFactors} (quadRootCount K p - 1)
    have hconv : ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (quadRootCount K d : ℝ) =
        ∏ p ∈ r.primeFactors, ((quadRootCount K p : ℝ) - 1) := by
      have hprod_eq : ∏ p ∈ r.primeFactors, p = r := Nat.prod_primeFactors_of_squarefree hsq
      have hbij : ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (quadRootCount K d : ℝ) =
          ∑ s ∈ r.primeFactors.powerset,
            ((ArithmeticFunction.moebius (∏ p ∈ r.primeFactors \ s, p) : ℤ) : ℝ) *
              (quadRootCount K (∏ p ∈ s, p) : ℝ) := by
        refine (Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_).symm
        · intro s hs
          have hsub := Finset.mem_powerset.mp hs
          rw [Nat.mem_divisors]
          refine ⟨?_, hr0⟩
          rw [← hprod_eq]
          exact Finset.prod_dvd_prod_of_subset s r.primeFactors (fun p => p) hsub
        · intro s1 hs1 s2 hs2 heq
          have h1 := Finset.mem_powerset.mp hs1
          have h2 := Finset.mem_powerset.mp hs2
          ext p
          have hmem : ∀ s ⊆ r.primeFactors, p ∈ s ↔ p.Prime ∧ p ∣ ∏ q ∈ s, q := by
            intro s hs
            constructor
            · intro hps
              exact ⟨Nat.prime_of_mem_primeFactors (hs hps), Finset.dvd_prod_of_mem _ hps⟩
            · rintro ⟨hp, hdvd⟩
              obtain ⟨q, hqs, hpq⟩ := (prime_dvd_finset_prod_iff hp).mp hdvd
              exact (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hs hqs))).mp hpq ▸ hqs
          rw [hmem s1 h1, hmem s2 h2, heq]
        · intro d hd
          obtain ⟨hdr, _⟩ := Nat.mem_divisors.mp hd
          have hd_sqf : Squarefree d := hsq.squarefree_of_dvd hdr
          refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdr hr0),
            Nat.prod_primeFactors_of_squarefree hd_sqf⟩
        · intro s hs
          have hsub := Finset.mem_powerset.mp hs
          have hmul : (∏ p ∈ r.primeFactors \ s, p) * (∏ p ∈ s, p) = r := by
            rw [Finset.prod_sdiff hsub, hprod_eq]
          have hpos : 0 < ∏ p ∈ s, p :=
            Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).pos
          have hdiv : r / (∏ p ∈ s, p) = ∏ p ∈ r.primeFactors \ s, p := by
            conv_lhs => rw [← hmul]
            exact Nat.mul_div_cancel _ hpos
          rw [hdiv]
      rw [hbij]
      have hterm : ∀ s ∈ r.primeFactors.powerset,
          ((ArithmeticFunction.moebius (∏ p ∈ r.primeFactors \ s, p) : ℤ) : ℝ) *
            (quadRootCount K (∏ p ∈ s, p) : ℝ) =
          (∏ _p ∈ r.primeFactors \ s, (-1 : ℝ)) * (∏ p ∈ s, (quadRootCount K p : ℝ)) := by
        intro s hs
        have hsub := Finset.mem_powerset.mp hs
        have hds_dvd : (∏ p ∈ s, p) ∣ r := by
          rw [← hprod_eq]; exact Finset.prod_dvd_prod_of_subset s r.primeFactors (fun p => p) hsub
        have hds : Squarefree (∏ p ∈ s, p) := hsq.squarefree_of_dvd hds_dvd
        have hds_pos : 0 < ∏ p ∈ s, p :=
          Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).pos
        have hpf_s : (∏ p ∈ s, p).primeFactors = s :=
          primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
        have hqr : (quadRootCount K (∏ p ∈ s, p) : ℝ) = ∏ p ∈ s, (quadRootCount K p : ℝ) := by
          rw [quadRootCount_eq_prod_primes K _ hds_pos hds, hpf_s, Nat.cast_prod]
        have hdt_dvd : (∏ p ∈ r.primeFactors \ s, p) ∣ r := by
          conv_rhs => rw [← hprod_eq]
          exact Finset.prod_dvd_prod_of_subset _ r.primeFactors (fun p => p) Finset.sdiff_subset
        have hmu_t : ((ArithmeticFunction.moebius (∏ p ∈ r.primeFactors \ s, p) : ℤ) : ℝ) =
            ∏ _p ∈ r.primeFactors \ s, (-1 : ℝ) :=
          moebius_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)
        rw [hqr, hmu_t]
      rw [Finset.sum_congr rfl hterm]
      have hsub_add : ∏ p ∈ r.primeFactors, ((quadRootCount K p : ℝ) - 1) =
          ∏ p ∈ r.primeFactors, ((quadRootCount K p : ℝ) + (-1 : ℝ)) := by
        refine Finset.prod_congr rfl fun _ _ => by ring
      rw [hsub_add, Finset.prod_add]
      refine Finset.sum_congr rfl fun s _ => mul_comm ..
    dsimp only [aK]
    rw [hmu2, hphi, hconv, one_div, inv_mul_eq_div, Finset.prod_div_distrib, Finset.prod_pow]
  -- Compare with the Euler product over odd primes ≤ R₀
  set P := (Finset.Icc 3 R₀).filter Nat.Prime
  set E : ℝ := ∏ p ∈ P, (1 + ((quadRootCount K p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2))
  have hE_lower : (1 / 2 : ℝ) ≤ E := by
    have h1 : ∏ p ∈ P, (1 - 1 / (((p : ℝ) - 1) ^ 2)) ≤ E := by
      refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
      · have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
        have hle : 1 / (((p : ℝ) - 1) ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
        linarith
      · have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        have hden : 0 < ((p : ℝ) - 1) ^ 2 := by nlinarith
        have hqnn : (0 : ℝ) ≤ (quadRootCount K p : ℝ) := Nat.cast_nonneg _
        have hdiv : -1 / (((p : ℝ) - 1) ^ 2) ≤ ((quadRootCount K p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2) :=
          div_le_div_of_nonneg_right (by linarith) hden.le
        have heq : 1 - 1 / (((p : ℝ) - 1) ^ 2) = 1 + -1 / (((p : ℝ) - 1) ^ 2) := by ring
        linarith
    have h2 : ∏ n ∈ Finset.Icc 2 (R₀ - 1), (1 - 1 / ((n : ℝ) ^ 2)) ≤
        ∏ p ∈ P, (1 - 1 / (((p : ℝ) - 1) ^ 2)) := by
      have himg : P.image (fun p : ℕ => p - 1) ⊆ Finset.Icc 2 (R₀ - 1) := by
        intro n hn
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
        obtain ⟨hp3, hpR⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hprod_eq : ∏ p ∈ P, (1 - 1 / (((p : ℝ) - 1) ^ 2)) =
          ∏ n ∈ P.image (fun p : ℕ => p - 1), (1 - 1 / (((n : ℕ) : ℝ) ^ 2)) := by
        rw [Finset.prod_image]
        · refine Finset.prod_congr rfl fun p hp => ?_
          have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
        · intro a ha b hb hab
          dsimp only at hab
          have ha3 : 3 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).1
          have hb3 : 3 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).1
          omega
      rw [hprod_eq]
      have hle1 : ∀ n ∈ Finset.Icc 2 (R₀ - 1), (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) ^ 2) ∧ 1 - 1 / ((n : ℝ) ^ 2) ≤ 1 := by
        intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hpos : 0 < 1 / ((n : ℝ) ^ 2) := by positivity
        have hle : 1 / ((n : ℝ) ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        exact ⟨by linarith, by linarith⟩
      rw [← Finset.prod_sdiff himg]
      have hsdiff_le1 : ∏ n ∈ Finset.Icc 2 (R₀ - 1) \ P.image (fun p : ℕ => p - 1), (1 - 1 / ((n : ℝ) ^ 2)) ≤ 1 :=
        Finset.prod_le_one₀ (fun n hn => (hle1 n (Finset.sdiff_subset hn)).1)
          (fun n hn => (hle1 n (Finset.sdiff_subset hn)).2)
      have himg_nn : 0 ≤ ∏ n ∈ P.image (fun p : ℕ => p - 1), (1 - 1 / (((n : ℕ) : ℝ) ^ 2)) :=
        Finset.prod_nonneg fun n hn => (hle1 n (himg hn)).1
      nlinarith
    exact (telescoping_one_sub_inv_sq (R₀ - 1) (by omega)).trans (h2.trans h1)
  -- Expand E as a sum over P.powerset, map to integers r = ∏ p ∈ s, p
  set R_smooth := P.powerset.image (fun s => ∏ p ∈ s, p)
  have hE_eq : E = ∑ r ∈ R_smooth, aK r := by
    dsimp only [E]
    rw [Finset.prod_one_add]
    refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
    · intro s hs; exact Finset.mem_image.mpr ⟨s, hs, rfl⟩
    · intro s1 hs1 s2 hs2 heq
      have h1 := Finset.mem_powerset.mp hs1
      have h2 := Finset.mem_powerset.mp hs2
      ext p
      have hmem : ∀ s ⊆ P, p ∈ s ↔ p.Prime ∧ p ∣ ∏ q ∈ s, q := by
        intro s hs
        constructor
        · intro hps
          exact ⟨(Finset.mem_filter.mp (hs hps)).2, Finset.dvd_prod_of_mem _ hps⟩
        · rintro ⟨hp, hdvd⟩
          obtain ⟨q, hqs, hpq⟩ := (prime_dvd_finset_prod_iff hp).mp hdvd
          exact (Nat.prime_dvd_prime_iff_eq hp (Finset.mem_filter.mp (hs hqs)).2).mp hpq ▸ hqs
      rw [hmem s1 h1, hmem s2 h2, heq]
    · intro r hr; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr; exact ⟨s, hs, rfl⟩
    · intro s hs
      have hsub := Finset.mem_powerset.mp hs
      have hpos : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hsub hp)).2.pos
      have hodd : ¬ 2 ∣ ∏ p ∈ s, p := by
        intro hdvd
        obtain ⟨q, hqs, h2q⟩ := (prime_dvd_finset_prod_iff Nat.prime_two).mp hdvd
        have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hqs)).1).1
        have hqpr := (Finset.mem_filter.mp (hsub hqs)).2
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqpr).mp h2q
        omega
      have hsq : Squarefree (∏ p ∈ s, p) :=
        squarefree_prod_primes fun p hp => (Finset.mem_filter.mp (hsub hp)).2
      have hpf : (∏ p ∈ s, p).primeFactors = s :=
        primeFactors_prod_primes fun p hp => (Finset.mem_filter.mp (hsub hp)).2
      rw [haK_prod _ hodd hsq, hpf]
  -- Every odd squarefree r ≤ R₀ lies in R_smooth
  have hsum_eq_filt : ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r), aK r =
      ∑ r ∈ R_smooth.filter (fun r => r ≤ R₀), aK r := by
    have hsub1 : R_smooth.filter (fun r => r ≤ R₀) ⊆ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r) := by
      intro r hr
      obtain ⟨hRs, hrR⟩ := Finset.mem_filter.mp hr
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hRs
      have hsub := Finset.mem_powerset.mp hs
      have hpos : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hsub hp)).2.pos
      have hodd : ¬ 2 ∣ ∏ p ∈ s, p := by
        intro hdvd
        obtain ⟨q, hqs, h2q⟩ := (prime_dvd_finset_prod_iff Nat.prime_two).mp hdvd
        have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hqs)).1).1
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Finset.mem_filter.mp (hsub hqs)).2).mp h2q
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hrR⟩, hodd⟩
    refine (Finset.sum_subset hsub1 fun r hr hnot => ?_).symm
    obtain ⟨hrIcc, hodd⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr1, hrR⟩ := Finset.mem_Icc.mp hrIcc
    by_cases hsq : Squarefree r
    · exfalso
      apply hnot
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨r.primeFactors, Finset.mem_powerset.mpr fun p hp => ?_,
        Nat.prod_primeFactors_of_squarefree hsq⟩, hrR⟩
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      have hp_le : p ≤ R₀ := (Nat.le_of_dvd hr1 hp_dvd).trans hrR
      have hp_ne2 : p ≠ 2 := fun h => hodd (h ▸ hp_dvd)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := hpr.two_le; omega, hp_le⟩, hpr⟩
    · dsimp only [aK]
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      simp
  -- Tail of R_smooth with r > R₀ has absolute sum ≤ 4 / √R₀ ≤ 1/4
  have hsplit_E : E = (∑ r ∈ R_smooth.filter (fun r => r ≤ R₀), aK r) +
      (∑ r ∈ R_smooth.filter (fun r => R₀ < r), aK r) := by
    rw [hE_eq, ← Finset.sum_filter_add_sum_filter_not R_smooth (fun r => r ≤ R₀)]
    congr 2; ext r; simp [not_le]
  have htail_le : |∑ r ∈ R_smooth.filter (fun r => R₀ < r), aK r| ≤ 1 / 4 := by
    set Mmax := R_smooth.sup id
    have hsub_Ioc : R_smooth.filter (fun r => R₀ < r) ⊆ Finset.Ioc R₀ Mmax := fun r hr =>
      Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hr).2, Finset.le_sup (f := id) (Finset.mem_filter.mp hr).1⟩
    have habs_term : ∀ r ∈ R_smooth.filter (fun r => R₀ < r),
        |aK r| ≤ 2 / ((r : ℝ) ^ (3 / 2 : ℝ)) := by
      intro r hr
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hr).1
      have hsub := Finset.mem_powerset.mp hs
      have hpos : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hsub hp)).2.pos
      have hodd : ¬ 2 ∣ ∏ p ∈ s, p := by
        intro hdvd
        obtain ⟨q, hqs, h2q⟩ := (prime_dvd_finset_prod_iff Nat.prime_two).mp hdvd
        have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hqs)).1).1
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Finset.mem_filter.mp (hsub hqs)).2).mp h2q
        omega
      have hsq : Squarefree (∏ p ∈ s, p) :=
        squarefree_prod_primes fun p hp => (Finset.mem_filter.mp (hsub hp)).2
      rw [haK_prod _ hodd hsq, Finset.abs_prod]
      have hprod_le : ∏ p ∈ (∏ q ∈ s, q).primeFactors, |((quadRootCount K p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2)| ≤
          1 / ((∏ q ∈ s, q).totient : ℝ) ^ 2 := by
        have hphi : ((∏ q ∈ s, q).totient : ℝ) = ∏ p ∈ (∏ q ∈ s, q).primeFactors, ((p : ℝ) - 1) := by
          rw [Nat.totient_eq_prod_factorization hpos.ne', Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hfac1 : (∏ q ∈ s, q).factorization p = 1 := by
            have hge1 := (hpr.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors hp)
            have hle1 : (∏ q ∈ s, q).factorization p ≤ 1 := by
              by_contra hgt
              exact hpr.not_isUnit (hsq p (by
                rw [← sq]; exact (hpr.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)))
            omega
          rw [hfac1, Nat.sub_self, pow_zero, one_mul, Nat.cast_sub hpr.one_le, Nat.cast_one]
        rw [hphi, ← Finset.prod_pow, one_div, ← Finset.prod_inv_distrib]
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hqle : quadRootCount K p ≤ 2 := quadRootCount_prime_le K p hpr
        have habs1 : |(quadRootCount K p : ℝ) - 1| ≤ 1 := by
          rw [abs_le]
          have hqR : (quadRootCount K p : ℝ) ≤ 2 := by exact_mod_cast hqle
          have hqnn : (0 : ℝ) ≤ (quadRootCount K p : ℝ) := Nat.cast_nonneg _
          constructor <;> linarith
        rw [abs_div, abs_of_nonneg (sq_nonneg ((p : ℝ) - 1)), ← one_div]
        exact div_le_div_of_nonneg_right habs1 (sq_nonneg _)
      have htot := odd_sqf_totient_sq_ge _ hodd hsq
      have htot_pos : (0 : ℝ) < ((∏ q ∈ s, q).totient : ℝ) ^ 2 := by
        have : 0 < (∏ q ∈ s, q).totient := Nat.totient_pos.mpr hpos
        positivity
      have hr32_pos : (0 : ℝ) < ((∏ q ∈ s, q : ℕ) : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      refine hprod_le.trans ?_
      rw [div_le_div_iff₀ htot_pos hr32_pos]
      linarith
    calc |∑ r ∈ R_smooth.filter (fun r => R₀ < r), aK r|
        ≤ ∑ r ∈ R_smooth.filter (fun r => R₀ < r), |aK r| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ r ∈ R_smooth.filter (fun r => R₀ < r), 2 / ((r : ℝ) ^ (3 / 2 : ℝ)) :=
          Finset.sum_le_sum habs_term
      _ ≤ ∑ r ∈ Finset.Ioc R₀ Mmax, 2 / ((r : ℝ) ^ (3 / 2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc fun _ _ _ => by positivity
      _ = 2 * ∑ r ∈ Finset.Ioc R₀ Mmax, (1 : ℝ) / ((r : ℝ) ^ (3 / 2 : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * (2 / Real.sqrt (R₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_rpow_three_halves_tail R₀ (by omega) Mmax) (by norm_num)
      _ ≤ 1 / 4 := by
          have hsq : (32 : ℝ) ≤ Real.sqrt (R₀ : ℝ) := by
            rw [Real.le_sqrt (by norm_num) (by positivity)]
            exact_mod_cast hR
          have hpos : 0 < Real.sqrt (R₀ : ℝ) := by linarith
          rw [show 2 * (2 / Real.sqrt (R₀ : ℝ)) = 4 / Real.sqrt (R₀ : ℝ) by ring,
            div_le_div_iff₀ hpos (by norm_num)]
          linarith
  have habs_le := (abs_le.mp htail_le).2
  change _ ≤ ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r), aK r
  rw [hsum_eq_filt]
  linarith

lemma singular_error_sum_le (K R₀ : ℕ) (hR : 4 ≤ R₀) :
    ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
        ∑ d ∈ r.divisors, (d : ℝ) * (quadRootCount K d : ℝ) ≤
      Real.exp 44 * (Real.log (R₀ : ℝ)) ^ 8 := by
  set P := (Finset.Icc 3 R₀).filter Nat.Prime
  have hterm_le : ∀ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
        ∑ d ∈ r.divisors, (d : ℝ) * (quadRootCount K d : ℝ) ≤
      if Squarefree r then ∏ p ∈ r.primeFactors, ((1 + 2 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) else 0 := by
    intro r hr
    by_cases hsq : Squarefree r
    · rw [if_pos hsq]
      have hr0 : r ≠ 0 := hsq.ne_zero
      have hmu2 : ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
        push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hphi : (r.totient : ℝ) = ∏ p ∈ r.primeFactors, ((p : ℝ) - 1) := by
        rw [Nat.totient_eq_prod_factorization hr0, Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hfac1 : r.factorization p = 1 := by
          have hge1 := (hpr.dvd_iff_one_le_factorization hr0).mp (Nat.dvd_of_mem_primeFactors hp)
          have hle1 : r.factorization p ≤ 1 := by
            by_contra hgt
            exact hpr.not_isUnit (hsq p (by
              rw [← sq]; exact (hpr.pow_dvd_iff_le_factorization hr0).mpr (by omega)))
          omega
        rw [hfac1, Nat.sub_self, pow_zero, one_mul, Nat.cast_sub hpr.one_le, Nat.cast_one]
      have hdiv_le : ∑ d ∈ r.divisors, (d : ℝ) * (quadRootCount K d : ℝ) ≤
          ∏ p ∈ r.primeFactors, (1 + 2 * (p : ℝ)) := by
        rw [Finset.prod_one_add]
        have hprod_eq : ∏ p ∈ r.primeFactors, p = r := Nat.prod_primeFactors_of_squarefree hsq
        have hbij : ∑ d ∈ r.divisors, (d : ℝ) * (quadRootCount K d : ℝ) =
            ∑ s ∈ r.primeFactors.powerset, ((∏ p ∈ s, p : ℕ) : ℝ) * (quadRootCount K (∏ p ∈ s, p) : ℝ) := by
          refine (Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_).symm
          · intro s hs
            rw [Nat.mem_divisors]
            exact ⟨hprod_eq ▸ Finset.prod_dvd_prod_of_subset s r.primeFactors id (Finset.mem_powerset.mp hs), hr0⟩
          · intro s1 hs1 s2 hs2 heq
            have h1 := Finset.mem_powerset.mp hs1
            have h2 := Finset.mem_powerset.mp hs2
            ext p
            have hmem : ∀ s ⊆ r.primeFactors, p ∈ s ↔ p.Prime ∧ p ∣ ∏ q ∈ s, q := by
              intro s hs
              constructor
              · intro hps; exact ⟨Nat.prime_of_mem_primeFactors (hs hps), Finset.dvd_prod_of_mem _ hps⟩
              · rintro ⟨hp, hdvd⟩
                obtain ⟨q, hqs, hpq⟩ := (prime_dvd_finset_prod_iff hp).mp hdvd
                exact (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hs hqs))).mp hpq ▸ hqs
            rw [hmem s1 h1, hmem s2 h2, heq]
          · intro d hd
            obtain ⟨hdr, _⟩ := Nat.mem_divisors.mp hd
            exact ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdr hr0),
              Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hdr)⟩
          · intro _ _; rfl
        rw [hbij]
        refine Finset.sum_le_sum fun s hs => ?_
        have hsub := Finset.mem_powerset.mp hs
        have hds_dvd : (∏ p ∈ s, p) ∣ r := by
          rw [← hprod_eq]; exact Finset.prod_dvd_prod_of_subset s r.primeFactors (fun p => p) hsub
        have hds : Squarefree (∏ p ∈ s, p) := hsq.squarefree_of_dvd hds_dvd
        have hds_pos : 0 < ∏ p ∈ s, p :=
          Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).pos
        have hpf_s : (∏ p ∈ s, p).primeFactors = s :=
          primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
        have hqle : (quadRootCount K (∏ p ∈ s, p) : ℝ) ≤ (2 : ℝ) ^ s.card := by
          have := quadRootCount_le_two_pow K (∏ p ∈ s, p) hds_pos hds
          rw [hpf_s] at this
          exact_mod_cast this
        calc ((∏ p ∈ s, p : ℕ) : ℝ) * (quadRootCount K (∏ p ∈ s, p) : ℝ)
            ≤ (∏ p ∈ s, (p : ℝ)) * ((2 : ℝ) ^ s.card) := by
              rw [Nat.cast_prod]
              exact mul_le_mul_of_nonneg_left hqle (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
          _ = ∏ p ∈ s, (2 * (p : ℝ)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, mul_comm]
      rw [hmu2, hphi, one_div, inv_mul_eq_div, Finset.prod_div_distrib, Finset.prod_pow]
      exact div_le_div_of_nonneg_right hdiv_le (sq_nonneg _)
    · rw [if_neg hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
  calc ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
        (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
          ∑ d ∈ r.divisors, (d : ℝ) * (quadRootCount K d : ℝ)
      ≤ ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
          if Squarefree r then ∏ p ∈ r.primeFactors, ((1 + 2 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) else 0 :=
        Finset.sum_le_sum hterm_le
    _ = ∑ r ∈ ((Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r)).filter Squarefree,
          ∏ p ∈ r.primeFactors, ((1 + 2 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) := (Finset.sum_filter ..).symm
    _ ≤ ∑ s ∈ P.powerset, ∏ p ∈ s, ((1 + 2 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) := by
        have hinj : Set.InjOn Nat.primeFactors
            ↑(((Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r)).filter Squarefree) := by
          intro a ha b hb hab
          have ha_sq : Squarefree a := (Finset.mem_filter.mp ha).2
          have hb_sq : Squarefree b := (Finset.mem_filter.mp hb).2
          rw [← Nat.prod_primeFactors_of_squarefree ha_sq, ← Nat.prod_primeFactors_of_squarefree hb_sq, hab]
        have hmaps : (((Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r)).filter Squarefree).image Nat.primeFactors ⊆
            P.powerset := by
          intro s hs
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
          obtain ⟨hr1, _⟩ := Finset.mem_filter.mp hr
          obtain ⟨hrIcc, hodd⟩ := Finset.mem_filter.mp hr1
          obtain ⟨hrpos, hrR⟩ := Finset.mem_Icc.mp hrIcc
          rw [Finset.mem_powerset]
          intro p hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hdvd := Nat.dvd_of_mem_primeFactors hp
          have hpne2 : p ≠ 2 := fun h => hodd (h ▸ hdvd)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := hpr.two_le; omega,
            (Nat.le_of_dvd hrpos hdvd).trans hrR⟩, hpr⟩
        have himg_sum : ∑ s ∈ (((Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r)).filter Squarefree).image Nat.primeFactors,
              ∏ p ∈ s, ((1 + 2 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) =
            ∑ r ∈ ((Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r)).filter Squarefree,
              ∏ p ∈ r.primeFactors, ((1 + 2 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) :=
          Finset.sum_image hinj
        rw [← himg_sum]
        exact Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => div_nonneg (by positivity) (sq_nonneg _)
    _ = ∏ p ∈ P, (1 + (1 + 2 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) := (Finset.prod_one_add _).symm
    _ ≤ ∏ p ∈ P, Real.exp ((1 + 2 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) fun p _ => by
          linarith [Real.add_one_le_exp ((1 + 2 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2))]
    _ = Real.exp (∑ p ∈ P, (1 + 2 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)) := (Real.exp_sum ..).symm
    _ ≤ Real.exp (8 * Real.log (Real.log (R₀ : ℝ)) + 44) := by
        apply Real.exp_le_exp.mpr
        have hterm2 : ∀ p ∈ P, (1 + 2 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2) ≤
            4 / (p : ℝ) + 10 / ((p : ℝ) ^ 2) := by
          intro p hp
          have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          have hden1 : 0 < ((p : ℝ) - 1) ^ 2 := by nlinarith
          have hden2 : 0 < (p : ℝ) ^ 2 := by positivity
          rw [show 4 / (p : ℝ) + 10 / ((p : ℝ) ^ 2) = (4 * (p : ℝ) + 10) / ((p : ℝ) ^ 2) by
            field_simp [show (p : ℝ) ≠ 0 by linarith]]
          rw [div_le_div_iff₀ hden1 hden2]
          nlinarith
        have hPsub1 : P ⊆ (Finset.Icc 2 R₀).filter Nat.Prime := fun p hp => by
          obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hIcc
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, hpr⟩
        have hPsub2 : P ⊆ Finset.Icc 1 R₀ := fun p hp => by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
        calc ∑ p ∈ P, (1 + 2 * (p : ℝ)) / (((p : ℝ) - 1) ^ 2)
            ≤ ∑ p ∈ P, (4 / (p : ℝ) + 10 / ((p : ℝ) ^ 2)) := Finset.sum_le_sum hterm2
          _ = 4 * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + 10 * (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) ^ 2)) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ 4 * (2 * Real.log (Real.log (R₀ : ℝ)) + 6) + 10 * 2 := by
              have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hPsub1 fun _ _ _ => by positivity).trans
                (sum_prime_inv_le R₀ hR)
              have h2 := (Finset.sum_le_sum_of_subset_of_nonneg hPsub2 fun _ _ _ => by positivity).trans
                (sum_inv_sq_Icc_le_two R₀)
              linarith
          _ = 8 * Real.log (Real.log (R₀ : ℝ)) + 44 := by ring
    _ = Real.exp 44 * (Real.log (R₀ : ℝ)) ^ 8 := by
        rw [Real.exp_add, mul_comm]
        congr 1
        have hlogR_pos : 0 < Real.log (R₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R₀))
        rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hlogR_pos]

/-! ## Section 4: Assembly of both conjuncts and final theorem -/

lemma major_arc_rc_sum_eq (W φ : ℝ → ℝ) (N M R₀ K r : ℕ)
    (hKeq : N = 2 * K) (hM2K : M ^ 2 ≤ K) (hr1 : 1 ≤ r) :
    let V : ℝ → ℂ := fun β => ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β)
    let M_arc : ℕ → ℝ → ℂ := fun q β =>
      ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * V β
    let S_phi : ℝ → ℂ := fun θ =>
      ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) * e ((m : ℝ) ^ 2 * θ)
    ∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
      (intervalIntegral (fun β : ℝ =>
        (M_arc ((2 * r) / Nat.gcd c (2 * r)) β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
          M_arc ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
        S_phi ((c : ℝ) / (r : ℝ) + 2 * β))
        (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
        ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume) =
    if ¬ 2 ∣ r then
      ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
          (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
            e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) *
          intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
            (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
            ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume
    else 0 := by
  intro V M_arc S_phi
  have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hVcont : Continuous V := continuous_sum_complex _ fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
  have hinteg_eq : ∀ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r), ∀ β : ℝ,
      (M_arc ((2 * r) / Nat.gcd c (2 * r)) β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
        M_arc ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
      S_phi ((c : ℝ) / (r : ℝ) + 2 * β) =
      (if ¬ 2 ∣ r then
        ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ))) *
            (V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
      else 0) := by
    intro c hc β
    have hcop : Nat.Coprime c r := (Finset.mem_filter.mp hc).2
    have he_shift : e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β)) =
        e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) := by
      have harg : -(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β) =
          -(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β) + ((-K : ℤ) : ℝ) := by
        have hNR : (N : ℝ) = 2 * (K : ℝ) := by exact_mod_cast hKeq
        rw [hNR]; push_cast; field_simp [hrne]; ring
      rw [harg, e_add, e_int, mul_one]
    rw [he_shift]
    set q₁ := (2 * r) / Nat.gcd c (2 * r)
    set q₂ := (2 * r) / Nat.gcd (c + r) (2 * r)
    have hfactor : M_arc q₁ β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
        M_arc q₂ β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) =
        (((((ArithmeticFunction.moebius q₁ : ℤ) : ℝ) / (Nat.totient q₁ : ℝ)) ^ 2 +
          (((ArithmeticFunction.moebius q₂ : ℤ) : ℝ) / (Nat.totient q₂ : ℝ)) ^ 2 : ℝ) : ℂ) *
        (V β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β))) := by
      dsimp only [M_arc]; push_cast; ring
    rw [hfactor]
    by_cases hodd : ¬ 2 ∣ r
    · rw [if_pos hodd, odd_r_arc_coeff_eq hodd hcop]
      dsimp only [S_phi]
      rw [mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
      have hm2K : m ^ 2 ≤ K := (Nat.pow_le_pow_left hmM 2).trans hM2K
      have h2m2N : 2 * m ^ 2 ≤ N := by omega
      have hNR : (N : ℝ) = 2 * (K : ℝ) := by exact_mod_cast hKeq
      have harg : -(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β) + (m : ℝ) ^ 2 * ((c : ℝ) / (r : ℝ) + 2 * β) =
          -(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)) + -(((N - 2 * m ^ 2 : ℕ) : ℝ) * β) := by
        rw [Nat.cast_sub hm2K, Nat.cast_sub h2m2N, hNR]
        push_cast; field_simp [hrne]; ring
      calc V β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) *
            ((φ ((m : ℝ) / (M : ℝ)) : ℂ) * e ((m : ℝ) ^ 2 * ((c : ℝ) / (r : ℝ) + 2 * β)))
          = (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
              (e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) * e ((m : ℝ) ^ 2 * ((c : ℝ) / (r : ℝ) + 2 * β))) *
              V β ^ 2 := by ring
        _ = (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
              (e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ))) * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β))) *
              V β ^ 2 := by rw [← e_add, harg, e_add]
        _ = (φ ((m : ℝ) / (M : ℝ)) : ℂ) * e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ))) *
              (V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β))) := by ring
    · rw [if_neg hodd]
      have hev : 2 ∣ r := by tauto
      rw [even_r_arc_coeff_zero hr1 hev hcop]
      simp
  by_cases hodd : ¬ 2 ∣ r
  · rw [if_pos hodd]
    have hsum1 : ∀ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
        intervalIntegral (fun β : ℝ =>
          (M_arc ((2 * r) / Nat.gcd c (2 * r)) β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            M_arc ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
          S_phi ((c : ℝ) / (r : ℝ) + 2 * β))
          (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
          ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume =
        ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ))) *
            intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
              (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
              ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume := by
      intro c hc
      have hcongr : intervalIntegral (fun β : ℝ =>
          (M_arc ((2 * r) / Nat.gcd c (2 * r)) β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            M_arc ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
          S_phi ((c : ℝ) / (r : ℝ) + 2 * β))
          (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
          ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume =
          intervalIntegral (fun β : ℝ =>
            ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
              ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
                e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ))) *
                (V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β))))
          (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
          ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume :=
        intervalIntegral.integral_congr fun β _ => by rw [hinteg_eq c hc β, if_pos hodd]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_finset_sum_complex]
      · congr 1
        refine Finset.sum_congr rfl fun m _ => intervalIntegral.integral_const_mul _ _
      · intro m _
        have h1 : Continuous (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β))) :=
          (hVcont.pow 2).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)
        exact (continuous_const.mul h1).intervalIntegrable _ _
    rw [Finset.sum_congr rfl hsum1, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun m _ => by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
  · rw [if_neg hodd]
    have hzero : ∀ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
        intervalIntegral (fun β : ℝ =>
          (M_arc ((2 * r) / Nat.gcd c (2 * r)) β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            M_arc ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
          S_phi ((c : ℝ) / (r : ℝ) + 2 * β))
          (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
          ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume = 0 := by
      intro c hc
      have hcongr : intervalIntegral (fun β : ℝ =>
          (M_arc ((2 * r) / Nat.gcd c (2 * r)) β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
            M_arc ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
          S_phi ((c : ℝ) / (r : ℝ) + 2 * β))
          (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
          ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume =
          intervalIntegral (fun _ : ℝ => (0 : ℂ))
          (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
          ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume :=
        intervalIntegral.integral_congr fun β _ => by rw [hinteg_eq c hc β, if_neg hodd]
      rw [hcongr, intervalIntegral.integral_zero]
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]

lemma sieve_conjunct_bound {W : ℝ → ℝ} {KW0 : ℝ} (hKW0 : 0 ≤ KW0)
    (hWnn : ∀ x, 0 ≤ W x) (hWbdd : ∀ x, |W x| ≤ KW0)
    {X₀ N M K : ℕ} (hN100 : 100 ≤ N) (h2X0 : 2 * X₀ ≤ N)
    (hKeq : N = 2 * K) (h2M2_lt : 5 * (2 * M ^ 2) < N)
    (hSelberg : ∀ v : ℕ, X₀ ≤ v → Even v →
      ((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) * (Real.log (v : ℝ)) ^ 2 ≤
        4114 * (v : ℝ) * CentralSelberg.singular v)
    (m : ℕ) (hm : m ∈ Finset.Icc 1 M) :
    let θw : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0
    let R_W : ℕ → ℝ := fun v =>
      ∑ p ∈ Finset.range (v + 1),
        (W ((p : ℝ) / (N : ℝ)) * θw p) * (W (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p))
    0 ≤ CentralSelberg.singular (N - 2 * m ^ 2) ∧
      R_W (N - 2 * m ^ 2) ≤ (4 * 4114 * (KW0 ^ 2 + 1)) * (N : ℝ) * CentralSelberg.singular (N - 2 * m ^ 2) := by
  intro θw R_W
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
  have h2m2 : 5 * (2 * m ^ 2) < N :=
    (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hmM 2))).trans_lt h2M2_lt
  set v := N - 2 * m ^ 2
  have hv_ge : N / 2 ≤ v := by omega
  have hv_le : v ≤ N := Nat.sub_le ..
  have hv_X0 : X₀ ≤ v := by omega
  have hv_even : Even v := ⟨K - m ^ 2, by omega⟩
  refine ⟨le_trans (by norm_num) (CentralSelberg.singular_one_le v), ?_⟩
  have hRW_le : R_W v ≤
      KW0 ^ 2 * ((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by
    dsimp only [R_W, θw]
    calc ∑ p ∈ Finset.range (v + 1), _
        ≤ ∑ p ∈ Finset.range (v + 1),
            if p ∈ OAI.Problem337.PrimePairSieve.primePairs v then
              KW0 ^ 2 * (Real.log (N : ℝ)) ^ 2
            else 0 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpv : p ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          by_cases hpP : p.Prime
          · by_cases hqP : (v - p).Prime
            · have hmem : p ∈ OAI.Problem337.PrimePairSieve.primePairs v :=
                Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_le, by have := hqP.one_le; omega⟩, hpP, hqP⟩
              rw [if_pos hmem, if_pos hpP, if_pos hqP]
              have hWp : W ((p : ℝ) / (N : ℝ)) ≤ KW0 := (le_abs_self _).trans (hWbdd _)
              have hWq : W (((v - p : ℕ) : ℝ) / (N : ℝ)) ≤ KW0 := (le_abs_self _).trans (hWbdd _)
              have hlp : Real.log (p : ℝ) ≤ Real.log (N : ℝ) :=
                Real.log_le_log (by exact_mod_cast hpP.pos) (by exact_mod_cast (hpv.trans hv_le))
              have hlq : Real.log ((v - p : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
                Real.log_le_log (by exact_mod_cast hqP.pos) (by exact_mod_cast ((Nat.sub_le v p).trans hv_le))
              have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_le)
              have hlq_nn : 0 ≤ Real.log ((v - p : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hqP.one_le)
              have h1 : W ((p : ℝ) / (N : ℝ)) * Real.log (p : ℝ) ≤ KW0 * Real.log (N : ℝ) :=
                mul_le_mul hWp hlp hlp_nn hKW0
              have h2 : W (((v - p : ℕ) : ℝ) / (N : ℝ)) * Real.log ((v - p : ℕ) : ℝ) ≤ KW0 * Real.log (N : ℝ) :=
                mul_le_mul hWq hlq hlq_nn hKW0
              calc (W ((p : ℝ) / (N : ℝ)) * Real.log (p : ℝ)) *
                    (W (((v - p : ℕ) : ℝ) / (N : ℝ)) * Real.log ((v - p : ℕ) : ℝ))
                  ≤ (KW0 * Real.log (N : ℝ)) * (KW0 * Real.log (N : ℝ)) :=
                    mul_le_mul h1 h2 (mul_nonneg (hWnn _) hlq_nn) (mul_nonneg hKW0 (hlp_nn.trans hlp))
                _ = KW0 ^ 2 * (Real.log (N : ℝ)) ^ 2 := by ring
            · rw [if_neg hqP, mul_zero, mul_zero]; split_ifs
              · positivity
              · exact le_rfl
          · rw [if_neg hpP, mul_zero, zero_mul]; split_ifs
            · positivity
            · exact le_rfl
      _ = (((Finset.range (v + 1)).filter (· ∈ OAI.Problem337.PrimePairSieve.primePairs v)).card : ℝ) *
            (KW0 ^ 2 * (Real.log (N : ℝ)) ^ 2) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) *
            (KW0 ^ 2 * (Real.log (N : ℝ)) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Finset.card_le_card fun p hp => (Finset.mem_filter.mp hp).2
      _ = KW0 ^ 2 * ((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
  have hlog_cmp : (Real.log (N : ℝ)) ^ 2 ≤ 4 * (Real.log (v : ℝ)) ^ 2 := by
    have hv_sq : (N : ℝ) ≤ (v : ℝ) ^ 2 := by
      have hN2v : N ≤ 2 * v := by omega
      have hv50 : 50 ≤ v := by omega
      have : N ≤ v * v := by nlinarith
      exact_mod_cast (by simpa [sq] using this)
    have h1 : Real.log (N : ℝ) ≤ 2 * Real.log (v : ℝ) := by
      have h := Real.log_le_log hNpos hv_sq
      rw [Real.log_pow] at h; simpa using h
    have h2 := pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) h1 2
    nlinarith
  have hsel := hSelberg v hv_X0 hv_even
  have hvN_R : (v : ℝ) ≤ (N : ℝ) := by exact_mod_cast hv_le
  have hsing_nn : 0 ≤ CentralSelberg.singular v := le_trans (by norm_num) (CentralSelberg.singular_one_le v)
  calc R_W v ≤ KW0 ^ 2 * ((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) * (Real.log (N : ℝ)) ^ 2 := hRW_le
    _ ≤ KW0 ^ 2 * ((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) * (4 * (Real.log (v : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hlog_cmp (by positivity)
    _ = 4 * KW0 ^ 2 * (((OAI.Problem337.PrimePairSieve.primePairs v).card : ℝ) * (Real.log (v : ℝ)) ^ 2) := by ring
    _ ≤ 4 * KW0 ^ 2 * (4114 * (v : ℝ) * CentralSelberg.singular v) :=
        mul_le_mul_of_nonneg_left hsel (by positivity)
    _ ≤ 4 * (KW0 ^ 2 + 1) * (4114 * (N : ℝ) * CentralSelberg.singular v) := by
        have h1 : 4114 * (v : ℝ) * CentralSelberg.singular v ≤ 4114 * (N : ℝ) * CentralSelberg.singular v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvN_R (by norm_num)) hsing_nn
        nlinarith [sq_nonneg KW0, mul_nonneg (by positivity : 0 ≤ 4114 * (N : ℝ)) hsing_nn]
    _ = (4 * 4114 * (KW0 ^ 2 + 1)) * (N : ℝ) * CentralSelberg.singular v := by ring

lemma Jm_diff_J0_le {W : ℝ → ℝ} {KW0 KW1 : ℝ} (hKW0 : 0 ≤ KW0) (hKW1 : 0 ≤ KW1)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hWbdd : ∀ x, |W x| ≤ KW0) (hWlip : ∀ x y, |W x - W y| ≤ KW1 * |x - y|)
    {N M : ℕ} (hNpos : (0 : ℝ) < (N : ℝ)) (hM2_le_sqrt : (M : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ))
    (h2M2_lt : 5 * (2 * M ^ 2) < N) (m : ℕ) (hm : m ∈ Finset.Icc 1 M) :
    let J : ℕ → ℝ := fun m =>
      ∑ n ∈ Finset.Icc 1 (N - 2 * m ^ 2),
        if n ≤ N ∧ (N - 2 * m ^ 2) - n ≤ N ∧ 1 ≤ (N - 2 * m ^ 2) - n then
          W ((n : ℝ) / (N : ℝ)) * W ((((N - 2 * m ^ 2) - n : ℕ) : ℝ) / (N : ℝ))
        else 0
    let J0 : ℝ := ∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ))
    |J m - J0| ≤ 2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) := by
  intro J J0
  have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
  have h2m2 : 5 * (2 * m ^ 2) < N :=
    (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hmM 2))).trans_lt h2M2_lt
  have h2m2_R : ((2 * m ^ 2 : ℕ) : ℝ) < (N : ℝ) / 5 := by
    have h3 : (5 : ℝ) * ((2 * m ^ 2 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast h2m2
    linarith
  have hzero_hi : ∀ n ∈ Finset.Icc 1 N, N - 2 * m ^ 2 ≤ n → W ((n : ℝ) / (N : ℝ)) = 0 := by
    intro n _ hn
    apply Function.notMem_support.mp
    intro hmem
    have hhi := (div_le_iff₀ hNpos).mp (hWsupp hmem).2
    have h1 : (N : ℝ) - ((2 * m ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      rw [← Nat.cast_sub (by omega : 2 * m ^ 2 ≤ N)]
      exact_mod_cast hn
    linarith
  have hJm_eq : J m = ∑ n ∈ Finset.Icc 1 N,
      W ((n : ℝ) / (N : ℝ)) * W ((((N - 2 * m ^ 2) - n : ℕ) : ℝ) / (N : ℝ)) := by
    dsimp only [J]
    have hsub : Finset.Icc 1 (N - 2 * m ^ 2) ⊆ Finset.Icc 1 N := fun n hn => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨h1, h2.trans (Nat.sub_le ..)⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hn1, hnv⟩ := Finset.mem_Icc.mp hn
      by_cases hlt : n < N - 2 * m ^ 2
      · rw [if_pos ⟨hnv.trans (Nat.sub_le ..), (Nat.sub_le ..).trans (Nat.sub_le ..), by omega⟩]
      · rw [if_neg (by omega), hzero_hi n (hsub hn) (by omega), zero_mul]
    · intro n hn hnot
      have hge : N - 2 * m ^ 2 < n := by simp only [Finset.mem_Icc] at hn hnot; omega
      rw [hzero_hi n hn hge.le, zero_mul]
  rw [hJm_eq]
  dsimp only [J0]
  rw [← Finset.sum_sub_distrib]
  calc |∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) * W ((((N - 2 * m ^ 2) - n : ℕ) : ℝ) / (N : ℝ)) -
          W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ)))|
      ≤ ∑ n ∈ Finset.Icc 1 N, |W ((n : ℝ) / (N : ℝ)) *
          (W ((((N - 2 * m ^ 2) - n : ℕ) : ℝ) / (N : ℝ)) - W (((N - n : ℕ) : ℝ) / (N : ℝ)))| := by
        refine (Finset.abs_sum_le_sum_abs ..).trans_eq ?_
        refine Finset.sum_congr rfl fun _ _ => by ring_nf
    _ ≤ ∑ _n ∈ Finset.Icc 1 N, KW0 * (KW1 * (2 * (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ))) := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
        rw [abs_mul]
        by_cases hlt : n ≤ N - 2 * m ^ 2
        · apply mul_le_mul (hWbdd _) _ (abs_nonneg _) hKW0
          refine (hWlip _ _).trans (mul_le_mul_of_nonneg_left ?_ hKW1)
          have hdiff : (((N - 2 * m ^ 2 - n : ℕ) : ℝ) / (N : ℝ)) - (((N - n : ℕ) : ℝ) / (N : ℝ)) =
              -((2 * (m : ℝ) ^ 2) / (N : ℝ)) := by
            rw [Nat.cast_sub hlt, Nat.cast_sub (by omega : 2 * m ^ 2 ≤ N), Nat.cast_sub hnN]
            push_cast; field_simp [hNpos.ne']; ring
          rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
          have hm2M2 : (m : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hmM 2
          exact div_le_div_of_nonneg_right (by linarith) hNpos.le
        · rw [hzero_hi n hn (by omega), abs_zero, zero_mul]
          positivity
    _ = 2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
        field_simp [hNne]

lemma major_arc_repl_err_le {W φ : ℝ → ℝ} {KW0 KW1 KW2 Kφ0 cW cφ : ℝ}
    (hKW0 : 0 ≤ KW0) (hKW1 : 0 ≤ KW1) (hKW2 : 0 ≤ KW2) (hKφ0 : 0 ≤ Kφ0)
    (hWsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hWbdd : ∀ x, |W x| ≤ KW0) (hWlip : ∀ x y, |W x - W y| ≤ KW1 * |x - y|)
    (hW2nd : ∀ x h : ℝ, |W (x + 2 * h) - 2 * W (x + h) + W x| ≤ KW2 * h ^ 2)
    (hφbdd : ∀ x, |φ x| ≤ Kφ0)
    {N M R₀ K : ℕ} (hN100 : 100 ≤ N) (hM1 : 1 ≤ M) (h10R0 : 10 * R₀ ≤ M)
    (hR0_ge_1 : 1 ≤ R₀) (hM2_le_sqrt : (M : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ))
    (hM_le_N14 : (M : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ)) (h2M2_lt : 5 * (2 * M ^ 2) < N)
    (hpow_err : 4 * KW0 * KW1 * Kφ0 * (N : ℝ) ^ (3 / 4 : ℝ) +
      (2 * Kφ0 * KW2 ^ 2 * 512 / 384) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (cW * cφ / 12) * (N : ℝ)) :
    let V : ℝ → ℂ := fun β => ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β)
    let J0 : ℝ := ∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ))
    let totalC : ℂ :=
      ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
        ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
              e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) *
            intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
              (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
              ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume
    let mainC : ℂ :=
      ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
        ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
              e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) * (J0 : ℂ)
    ‖totalC - mainC‖ ≤ (cW * cφ / 12) * ((M : ℝ) * (N : ℝ)) := by
  intro V J0 totalC mainC
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hR0pos : (0 : ℝ) < (R₀ : ℝ) := by positivity
  have hVcont : Continuous V := continuous_sum_complex _ fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))
  let J : ℕ → ℝ := fun m =>
    ∑ n ∈ Finset.Icc 1 (N - 2 * m ^ 2),
      if n ≤ N ∧ (N - 2 * m ^ 2) - n ≤ N ∧ 1 ≤ (N - 2 * m ^ 2) - n then
        W ((n : ℝ) / (N : ℝ)) * W ((((N - 2 * m ^ 2) - n : ℕ) : ℝ) / (N : ℝ))
      else 0
  have hInt_diff : ∀ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r), ∀ m ∈ Finset.Icc 1 M,
      ‖intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
        (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
        ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume - (J0 : ℂ)‖ ≤
        2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
          KW2 ^ 2 / (384 * (N : ℝ) ^ 2 * ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) ^ 3) := by
    intro r hr m hm
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    set rad : ℝ := (R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)
    have hrad0 : 0 < rad := by positivity
    have hrad_le : rad ≤ 1 / 2 := by
      dsimp only [rad]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h10 : (10 : ℝ) * (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10R0
      have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      nlinarith
    let fβ : ℝ → ℂ := fun β => V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β))
    have hfcont : Continuous fβ :=
      (hVcont.pow 2).mul (continuous_e.comp (continuous_const.mul continuous_id).neg)
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hfcont.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) (-rad))
      (hfcont.intervalIntegrable (μ := volume) (-rad) rad)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hfcont.intervalIntegrable (μ := volume) (-(1 / 2 : ℝ)) rad)
      (hfcont.intervalIntegrable (μ := volume) rad (1 / 2 : ℝ))
    have hfull := full_integral_V_sq (W := W) N (N - 2 * m ^ 2) (Nat.sub_le ..)
    have hdiff_tail : intervalIntegral fβ (-rad) rad volume - (J m : ℂ) =
        -(intervalIntegral fβ (-(1 / 2 : ℝ)) (-rad) volume + intervalIntegral fβ rad (1 / 2 : ℝ) volume) := by
      have hJeq : (J m : ℂ) = intervalIntegral fβ (-(1 / 2 : ℝ)) (1 / 2 : ℝ) volume := by
        rw [← hfull]
        exact intervalIntegral.integral_congr fun β _ => by dsimp only [fβ]; rw [neg_mul]
      rw [hJeq, ← hsplit2, ← hsplit1]
      ring
    have htail_norm : ‖intervalIntegral fβ (-rad) rad volume - (J m : ℂ)‖ ≤
        KW2 ^ 2 / (384 * (N : ℝ) ^ 2 * rad ^ 3) := by
      rw [hdiff_tail, norm_neg]
      have htri := norm_add_le (intervalIntegral fβ (-(1 / 2 : ℝ)) (-rad) volume)
        (intervalIntegral fβ rad (1 / 2 : ℝ) volume)
      have hL : ‖intervalIntegral fβ (-(1 / 2 : ℝ)) (-rad) volume‖ ≤
          intervalIntegral (fun β => ‖V β‖ ^ 2) (-(1 / 2 : ℝ)) (-rad) volume := by
        refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq ?_
        refine intervalIntegral.integral_congr fun β _ => ?_
        rw [norm_mul, norm_pow, norm_e, mul_one]
      have hR : ‖intervalIntegral fβ rad (1 / 2 : ℝ) volume‖ ≤
          intervalIntegral (fun β => ‖V β‖ ^ 2) rad (1 / 2 : ℝ) volume := by
        refine (intervalIntegral.norm_integral_le_integral_norm hrad_le).trans_eq ?_
        refine intervalIntegral.integral_congr fun β _ => ?_
        rw [norm_mul, norm_pow, norm_e, mul_one]
      exact htri.trans ((add_le_add hL hR).trans
        (tail_integral_V_sq_le hKW2 hWsupp hW2nd (by omega) hrad0 hrad_le))
    have hJmJ0 : ‖(J m : ℂ) - (J0 : ℂ)‖ ≤ 2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact Jm_diff_J0_le hKW0 hKW1 hWsupp hWbdd hWlip hNpos hM2_le_sqrt h2M2_lt m hm
    calc ‖intervalIntegral fβ (-rad) rad volume - (J0 : ℂ)‖
        = ‖(intervalIntegral fβ (-rad) rad volume - (J m : ℂ)) + ((J m : ℂ) - (J0 : ℂ))‖ := by ring_nf
      _ ≤ ‖intervalIntegral fβ (-rad) rad volume - (J m : ℂ)‖ + ‖(J m : ℂ) - (J0 : ℂ)‖ := norm_add_le ..
      _ ≤ KW2 ^ 2 / (384 * (N : ℝ) ^ 2 * rad ^ 3) + 2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) :=
          (add_le_add htail_norm hJmJ0)
      _ = 2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) + KW2 ^ 2 / (384 * (N : ℝ) ^ 2 * rad ^ 3) := by ring
  have hdiff_eq : totalC - mainC =
      ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
        ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
              e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) *
            (intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
              (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
              ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume - (J0 : ℂ)) := by
    dsimp only [totalC, mainC]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hdiff_eq]
  have hram_triv : ∀ r : ℕ, 1 ≤ r → ∀ m : ℕ,
      ‖∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
        e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))‖ ≤ (r.totient : ℝ) := by
    intro r hr m
    calc _ ≤ ∑ _c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r), (1 : ℝ) :=
          (norm_sum_le ..).trans (Finset.sum_le_sum fun c _ => (norm_e _).le)
      _ = (((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (r.totient : ℝ) := by
          congr 1
          rw [Nat.totient_eq_card_coprime]
          refine Finset.card_bij (fun c _ => c % r) ?_ ?_ ?_
          · intro c hc
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt c (by omega)), ?_⟩
            have hcop := (Finset.mem_filter.mp hc).2
            unfold Nat.Coprime at hcop ⊢
            rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
            exact hcop
          · intro a ha b hb hab
            obtain ⟨ha1, har⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
            obtain ⟨hb1, hbr⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
            by_cases ha' : a = r <;> by_cases hb' : b = r
            · rw [ha', hb']
            · rw [ha', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
            · rw [hb', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab; exact hab
          · intro c hc
            have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
            have hcop := (Finset.mem_filter.mp hc).2
            by_cases hc0 : c = 0
            · subst hc0
              exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr, le_rfl⟩, by simpa using hcop.symm⟩, Nat.mod_self r⟩
            · exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop.symm⟩, Nat.mod_eq_of_lt hlt⟩
  have hterm_r : ∀ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      ‖((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
          (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
            e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) *
          (intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
            (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
            ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume - (J0 : ℂ))‖ ≤
      2 * Kφ0 * (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
        KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2)) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hrR : r ≤ R₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
    have hphi1 : (1 : ℝ) ≤ (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < r)
    have hmu_le : ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 ≤ 1 := by
      by_cases hsq : Squarefree r
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; norm_num
    have hrad_inv : KW2 ^ 2 / (384 * (N : ℝ) ^ 2 * ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) ^ 3) ≤
        KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2) := by
      have hrR' : (r : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hrR
      have heq : KW2 ^ 2 / (384 * (N : ℝ) ^ 2 * ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) ^ 3) =
          (KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2)) * ((r : ℝ) / (R₀ : ℝ)) ^ 3 := by
        field_simp [hNpos.ne', hR0pos.ne', hMpos.ne', show (r : ℝ) ≠ 0 by positivity]; ring
      rw [heq]
      have hfrac : ((r : ℝ) / (R₀ : ℝ)) ^ 3 ≤ 1 := by
        have h1 : (r : ℝ) / (R₀ : ℝ) ≤ 1 := (div_le_one hR0pos).mpr hrR'
        exact (pow_le_pow_left₀ (by positivity) h1 3).trans_eq (one_pow 3)
      calc _ ≤ (KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ = _ := mul_one _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsum_m : ‖∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
          (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
            e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) *
          (intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
            (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
            ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume - (J0 : ℂ))‖ ≤
        (M : ℝ) * (Kφ0 * (r.totient : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
          KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2))) := by
      calc _ ≤ ∑ m ∈ Finset.Icc 1 M,
            ‖(φ ((m : ℝ) / (M : ℝ)) : ℂ)‖ *
            ‖∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
              e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))‖ *
            ‖intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
              (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
              ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume - (J0 : ℂ)‖ :=
            (norm_sum_le ..).trans (Finset.sum_le_sum fun m _ => by rw [norm_mul, norm_mul])
        _ ≤ ∑ _m ∈ Finset.Icc 1 M,
            (Kφ0 * (r.totient : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
              KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2))) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have h1 : ‖(φ ((m : ℝ) / (M : ℝ)) : ℂ)‖ ≤ Kφ0 := by
              rw [Complex.norm_real, Real.norm_eq_abs]; exact hφbdd _
            have h2 := hram_triv r hr1 m
            have h3 := (hInt_diff r hr m hm).trans (add_le_add le_rfl hrad_inv)
            exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hKφ0) h3 (norm_nonneg _) (by positivity)
        _ = _ := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    have hcoef : 2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) ^ 2 * (r.totient : ℝ) ≤ 2 := by
      rw [div_pow]
      have hne : (r.totient : ℝ) ≠ 0 := by linarith
      have heq : 2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) * (r.totient : ℝ) =
          2 * ((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) := by
        field_simp [hne]
      rw [heq, div_le_iff₀ (by linarith)]
      nlinarith
    calc _ ≤ 2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) ^ 2 *
          ((M : ℝ) * (Kφ0 * (r.totient : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
            KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2)))) :=
          mul_le_mul_of_nonneg_left hsum_m (by positivity)
      _ = (2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (r.totient : ℝ)) ^ 2 * (r.totient : ℝ)) *
          (Kφ0 * (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
            KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2))) := by ring
      _ ≤ 2 * (Kφ0 * (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
            KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by ring
  have hcard_R0 : (((Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r)).card : ℝ) ≤ (R₀ : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset ..)).trans_eq (by rw [Nat.card_Icc]; omega)
  have hR0_le_N14 : (R₀ : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have : (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : R₀ ≤ M)
    exact this.trans hM_le_N14
  have hR0M6 : (R₀ : ℝ) * (M : ℝ) ^ 6 / (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    have hM7 : (R₀ : ℝ) * (M : ℝ) ^ 6 ≤ (N : ℝ) ^ (7 / 4 : ℝ) := by
      have h1 : (M : ℝ) ^ 6 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 6 := pow_le_pow_left₀ hMpos.le hM_le_N14 6
      have h2 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 6 = (N : ℝ) ^ (6 / 4 : ℝ) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 6, ← Real.rpow_mul hNpos.le]; norm_num
      rw [h2] at h1
      calc (R₀ : ℝ) * (M : ℝ) ^ 6 ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (6 / 4 : ℝ) :=
            mul_le_mul hR0_le_N14 h1 (by positivity) (by positivity)
        _ = (N : ℝ) ^ (7 / 4 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    rw [div_le_iff₀ (sq_pos_of_pos hNpos)]
    have h2 : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ 2 = (N : ℝ) ^ (7 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNpos]; norm_num
    rw [h2]; exact hM7
  calc ‖∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r), _‖
      ≤ ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
          2 * Kφ0 * (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
            KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2)) :=
        (norm_sum_le ..).trans (Finset.sum_le_sum hterm_r)
    _ = (((Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r)).card : ℝ) *
          (2 * Kφ0 * (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
            KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (R₀ : ℝ) * (2 * Kφ0 * (M : ℝ) * (2 * KW0 * KW1 * (N : ℝ) ^ (1 / 2 : ℝ) +
          KW2 ^ 2 * 512 * (M : ℝ) ^ 6 / (384 * (N : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_right hcard_R0 (by positivity)
    _ = (M : ℝ) * (4 * KW0 * KW1 * Kφ0 * ((R₀ : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) +
          (2 * Kφ0 * KW2 ^ 2 * 512 / 384) * ((R₀ : ℝ) * (M : ℝ) ^ 6 / (N : ℝ) ^ 2)) := by ring
    _ ≤ (M : ℝ) * (4 * KW0 * KW1 * Kφ0 * (N : ℝ) ^ (3 / 4 : ℝ) +
          (2 * Kφ0 * KW2 ^ 2 * 512 / 384) * (N : ℝ) ^ (-(1 / 4 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ hMpos.le
        have hRN : (R₀ : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
          calc (R₀ : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_right hR0_le_N14 (by positivity)
            _ = (N : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
        exact add_le_add (mul_le_mul_of_nonneg_left hRN (by positivity))
          (mul_le_mul_of_nonneg_left hR0M6 (by positivity))
    _ ≤ (M : ℝ) * ((cW * cφ / 12) * (N : ℝ)) := mul_le_mul_of_nonneg_left hpow_err hMpos.le
    _ = (cW * cφ / 12) * ((M : ℝ) * (N : ℝ)) := by ring

lemma major_arc_mainC_lower {φ : ℝ → ℝ} {Kφ0 Kφ1 cW cφ J0 : ℝ}
    (hKφ0 : 0 ≤ Kφ0) (hKφ1 : 0 ≤ Kφ1) (hcW : 0 < cW) (hcφ : 0 < cφ)
    (hφnn : ∀ x, 0 ≤ φ x) (hφbdd : ∀ x, |φ x| ≤ Kφ0) (hφlip : ∀ x y, |φ x - φ y| ≤ Kφ1 * |x - y|)
    {N M R₀ K : ℕ} (hNpos : (0 : ℝ) < (N : ℝ))
    (hR0_ge_1024 : 1024 ≤ R₀) (h10R0 : 10 * R₀ ≤ M) (hM2K : M ^ 2 ≤ K)
    (hMlo : (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ))
    (hlog_e8 : Real.exp 8 ≤ (Real.log (N : ℝ)) ^ 2)
    (hJ0_ge : cW * (N : ℝ) ≤ J0)
    (hΦ_ge : cφ * (M : ℝ) ≤ ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ)))
    (herr1_log : 2 * (Kφ1 + 2 * Kφ0) * (Real.exp 44 * (Real.log ((Real.log (N : ℝ)) ^ 2)) ^ 8) ≤
      (cφ / 4) * (Real.log (N : ℝ)) ^ 2) :
    let mainC : ℂ :=
      ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
        ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
              e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) * (J0 : ℂ)
    (cW * cφ / 4) * ((M : ℝ) * (N : ℝ)) ≤ mainC.re := by
  intro mainC
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hR0pos : (0 : ℝ) < (R₀ : ℝ) := by exact_mod_cast (by omega : 0 < R₀)
  have hJ0_pos : 0 < J0 := lt_of_lt_of_le (mul_pos hcW hNpos) hJ0_ge
  let Φ : ℝ := ∑ m ∈ Finset.Icc 1 M, φ ((m : ℝ) / (M : ℝ))
  have hmain_real : mainC =
      ((J0 * (∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
        2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
            (d : ℝ) * ∑ m ∈ (Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 2)), φ ((m : ℝ) / (M : ℝ))) : ℝ) : ℂ) := by
    dsimp only [mainC]
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hram_m : ∀ m ∈ Finset.Icc 1 M,
        (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
          (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
            e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) * (J0 : ℂ) =
        (J0 : ℂ) * ((∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
          (if d ∣ (K - m ^ 2) then (d : ℝ) else 0) * φ ((m : ℝ) / (M : ℝ)) : ℝ) : ℂ) := by
      intro m _
      rw [ramanujan_sum_eq r (K - m ^ 2) hr1, ← Complex.ofReal_mul, mul_comm _ (J0 : ℂ)]
      congr 1
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [Finset.sum_congr rfl hram_m, ← Finset.mul_sum, ← Complex.ofReal_sum]
    rw [Finset.sum_comm]
    have hswap : ∑ d ∈ r.divisors, ∑ m ∈ Finset.Icc 1 M,
          ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
            (if d ∣ (K - m ^ 2) then (d : ℝ) else 0) * φ ((m : ℝ) / (M : ℝ)) =
        ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (d : ℝ) *
          ∑ m ∈ (Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 2)), φ ((m : ℝ) / (M : ℝ)) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
    rw [hswap]
    push_cast; ring
  have hd_approx : ∀ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r), ∀ d ∈ r.divisors,
      |(∑ m ∈ (Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 2)), φ ((m : ℝ) / (M : ℝ))) -
        (quadRootCount K d : ℝ) * (Φ / (d : ℝ))| ≤ (Kφ1 + 2 * Kφ0) * (quadRootCount K d : ℝ) := by
    intro r hr d hd
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)
    set Rset := (Finset.range d).filter (fun x => (x * x) % d = K % d)
    have hpart : (Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 2)) =
        Rset.biUnion (fun x => (Finset.Icc 1 M).filter (fun m => m % d = x % d)) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_biUnion, Rset, Finset.mem_range]
      constructor
      · rintro ⟨hmI, hdvd⟩
        have hm2K : m ^ 2 ≤ K := (Nat.pow_le_pow_left (Finset.mem_Icc.mp hmI).2 2).trans hM2K
        have hmod_eq : (m * m) % d = K % d := by
          have h1 := (Nat.modEq_iff_dvd' hm2K).mpr hdvd
          rw [sq] at h1
          exact h1
        refine ⟨m % d, ⟨Nat.mod_lt m hd1, ?_⟩, hmI, (Nat.mod_mod m d).symm⟩
        rw [← Nat.mul_mod]; exact hmod_eq
      · rintro ⟨x, ⟨hxlt, hxsq⟩, hmI, hmx⟩
        have hm2K : m ^ 2 ≤ K := (Nat.pow_le_pow_left (Finset.mem_Icc.mp hmI).2 2).trans hM2K
        refine ⟨hmI, (Nat.modEq_iff_dvd' hm2K).mp ?_⟩
        change (m ^ 2) % d = K % d
        rw [sq, Nat.mul_mod, hmx, ← Nat.mul_mod]
        exact hxsq
    have hdisj : Set.PairwiseDisjoint (Rset : Set ℕ)
        (fun x => (Finset.Icc 1 M).filter (fun m => m % d = x % d)) := by
      intro a ha b hb hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro m hma hmb
      have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hma' := (Finset.mem_filter.mp hma).2
      have hmb' := (Finset.mem_filter.mp hmb).2
      have heq : a % d = b % d := hma'.symm.trans hmb'
      rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at heq
      exact hab heq
    rw [hpart, Finset.sum_biUnion hdisj]
    have hRcard : (Rset.card : ℝ) = (quadRootCount K d : ℝ) := rfl
    rw [← hRcard, show (Rset.card : ℝ) * (Φ / (d : ℝ)) = ∑ _x ∈ Rset, (Φ / (d : ℝ)) by
      rw [Finset.sum_const, nsmul_eq_mul], ← Finset.sum_sub_distrib]
    calc |∑ x ∈ Rset, ((∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % d = x % d), φ ((m : ℝ) / (M : ℝ))) -
            Φ / (d : ℝ))|
        ≤ ∑ x ∈ Rset, |(∑ m ∈ (Finset.Icc 1 M).filter (fun m => m % d = x % d), φ ((m : ℝ) / (M : ℝ))) -
            Φ / (d : ℝ)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _x ∈ Rset, (Kφ1 + 2 * Kφ0) := Finset.sum_le_sum fun x _ =>
          sum_phi_mod_diff hKφ0 hKφ1 hφbdd hφlip M d x (by omega) hd1
      _ = (Kφ1 + 2 * Kφ0) * (Rset.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hmain_real, Complex.ofReal_re]
  set S_main : ℝ :=
    ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
        ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (quadRootCount K d : ℝ)
  have hS_main_ge : (1 / 4 : ℝ) ≤ S_main := singular_series_sum_lower K R₀ hR0_ge_1024
  set S_actual : ℝ :=
    ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
      2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
        ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) *
          (d : ℝ) * ∑ m ∈ (Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 2)), φ ((m : ℝ) / (M : ℝ))
  have hS_diff : |S_actual - 2 * Φ * S_main| ≤
      2 * (Kφ1 + 2 * Kφ0) * (Real.exp 44 * (Real.log (R₀ : ℝ)) ^ 8) := by
    have hrew : S_actual - 2 * Φ * S_main =
        ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
          2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
            ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (d : ℝ) *
              ((∑ m ∈ (Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 2)), φ ((m : ℝ) / (M : ℝ))) -
                (quadRootCount K d : ℝ) * (Φ / (d : ℝ))) := by
      dsimp only [S_actual, S_main]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
      rw [show 2 * Φ * ((((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (quadRootCount K d : ℝ)) =
          2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
          ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (d : ℝ) *
            ((quadRootCount K d : ℝ) * (Φ / (d : ℝ))) by
        have hreord : 2 * Φ * ((((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
            ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (quadRootCount K d : ℝ)) =
            2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
            (Φ * ∑ d ∈ r.divisors, ((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ) * (quadRootCount K d : ℝ)) := by ring
        rw [hreord]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdne : (d : ℝ) ≠ 0 := by
          have := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)
          positivity
        field_simp [hdne]]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hrew]
    have hmu_abs : ∀ k : ℕ, |((ArithmeticFunction.moebius k : ℤ) : ℝ)| ≤ 1 := fun k => by
      by_cases hsq : Squarefree k
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]; push_cast
        rw [abs_pow, abs_neg, abs_one, one_pow]
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
    calc |∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r), _|
        ≤ ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
            2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
              ∑ d ∈ r.divisors, (Kφ1 + 2 * Kφ0) * ((d : ℝ) * (quadRootCount K d : ℝ)) := by
          refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun r hr => ?_)
          rw [abs_mul, abs_of_nonneg (by positivity)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun d hd => ?_)
          rw [abs_mul, abs_mul, Nat.abs_cast]
          calc |((ArithmeticFunction.moebius (r / d) : ℤ) : ℝ)| * (d : ℝ) *
                |(∑ m ∈ (Finset.Icc 1 M).filter (fun m => d ∣ (K - m ^ 2)), φ ((m : ℝ) / (M : ℝ))) -
                  (quadRootCount K d : ℝ) * (Φ / (d : ℝ))|
              ≤ 1 * (d : ℝ) * ((Kφ1 + 2 * Kφ0) * (quadRootCount K d : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (hmu_abs _) (Nat.cast_nonneg d))
                  (hd_approx r hr d hd) (abs_nonneg _) (by positivity)
            _ = (Kφ1 + 2 * Kφ0) * ((d : ℝ) * (quadRootCount K d : ℝ)) := by ring
      _ = 2 * (Kφ1 + 2 * Kφ0) * ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
            (((ArithmeticFunction.moebius r : ℤ) : ℝ) ^ 2 / (r.totient : ℝ) ^ 2) *
              ∑ d ∈ r.divisors, (d : ℝ) * (quadRootCount K d : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum]; ring
      _ ≤ 2 * (Kφ1 + 2 * Kφ0) * (Real.exp 44 * (Real.log (R₀ : ℝ)) ^ 8) :=
          mul_le_mul_of_nonneg_left (singular_error_sum_le K R₀ (by omega)) (by positivity)
  have hlogR0_div : (Real.log (R₀ : ℝ)) ^ 8 / (M : ℝ) ≤
      (Real.log ((Real.log (N : ℝ)) ^ 2)) ^ 8 / (Real.log (N : ℝ)) ^ 2 := by
    have hR0leM : (R₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : R₀ ≤ M)
    have h1 : (Real.log (R₀ : ℝ)) ^ 8 / (M : ℝ) ≤ (Real.log (M : ℝ)) ^ 8 / (M : ℝ) := by
      apply div_le_div_of_nonneg_right _ hMpos.le
      exact pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R₀)))
        (Real.log_le_log hR0pos hR0leM) 8
    refine h1.trans ?_
    have hanti : AntitoneOn (fun x : ℝ => (Real.log x) ^ 8 / x) (Set.Ici (Real.exp 8)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      · intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 8) hx
        exact (((Real.continuousAt_log hxpos.ne').pow 8).div continuousAt_id hxpos.ne').continuousWithinAt
      · intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 8) (interior_subset hx)
        exact (((Real.differentiableAt_log hxpos.ne').pow 8).div differentiableAt_id hxpos.ne').differentiableWithinAt
      · intro x hx
        have hx_ge : Real.exp 8 ≤ x := interior_subset hx
        have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 8) hx_ge
        have hlog_ge : 8 ≤ Real.log x := by
          calc (8 : ℝ) = Real.log (Real.exp 8) := (Real.log_exp 8).symm
            _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 8) hx_ge
        have hd : HasDerivAt (fun t : ℝ => (Real.log t) ^ 8 / t)
            ((8 * (Real.log x) ^ 7 * x⁻¹ * x - (Real.log x) ^ 8 * 1) / x ^ 2) x :=
          ((Real.hasDerivAt_log hxpos.ne').pow 8).div (hasDerivAt_id x) hxpos.ne'
        rw [hd.deriv]
        apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg x)
        have hinv : x⁻¹ * x = 1 := inv_mul_cancel₀ hxpos.ne'
        have hrew : 8 * (Real.log x) ^ 7 * x⁻¹ * x - (Real.log x) ^ 8 * 1 =
            (Real.log x) ^ 7 * (8 - Real.log x) := by
          rw [mul_assoc (8 * (Real.log x) ^ 7), hinv]; ring
        rw [hrew]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    exact hanti hlog_e8 (hlog_e8.trans hMlo) hMlo
  have herr_M : 2 * (Kφ1 + 2 * Kφ0) * (Real.exp 44 * (Real.log (R₀ : ℝ)) ^ 8) ≤ (cφ / 4) * (M : ℝ) := by
    have h1 : (Real.log (R₀ : ℝ)) ^ 8 ≤
        ((Real.log ((Real.log (N : ℝ)) ^ 2)) ^ 8 / (Real.log (N : ℝ)) ^ 2) * (M : ℝ) :=
      (div_le_iff₀ hMpos).mp hlogR0_div
    have hu_pos : 0 < (Real.log (N : ℝ)) ^ 2 := lt_of_lt_of_le (Real.exp_pos 8) hlog_e8
    have hscale : 2 * (Kφ1 + 2 * Kφ0) * Real.exp 44 *
        ((Real.log ((Real.log (N : ℝ)) ^ 2)) ^ 8 / (Real.log (N : ℝ)) ^ 2) ≤ cφ / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hu_pos]
      linarith [herr1_log]
    calc 2 * (Kφ1 + 2 * Kφ0) * (Real.exp 44 * (Real.log (R₀ : ℝ)) ^ 8)
        ≤ 2 * (Kφ1 + 2 * Kφ0) * (Real.exp 44 *
            (((Real.log ((Real.log (N : ℝ)) ^ 2)) ^ 8 / (Real.log (N : ℝ)) ^ 2) * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
      _ = (2 * (Kφ1 + 2 * Kφ0) * Real.exp 44 *
            ((Real.log ((Real.log (N : ℝ)) ^ 2)) ^ 8 / (Real.log (N : ℝ)) ^ 2)) * (M : ℝ) := by ring
      _ ≤ (cφ / 4) * (M : ℝ) := mul_le_mul_of_nonneg_right hscale hMpos.le
  have hS_actual_ge : (cφ / 4) * (M : ℝ) ≤ S_actual := by
    have hlo := (abs_le.mp (hS_diff.trans herr_M)).1
    have h2Phi : (cφ / 2) * (M : ℝ) ≤ 2 * Φ * S_main := by
      have hΦ_nn : 0 ≤ Φ := Finset.sum_nonneg fun _ _ => hφnn _
      nlinarith
    linarith
  change (cW * cφ / 4) * ((M : ℝ) * (N : ℝ)) ≤ J0 * S_actual
  nlinarith [mul_le_mul hJ0_ge hS_actual_ge (by positivity) hJ0_pos.le]

theorem main_proof :
    ∀ W φ : ℝ → ℝ,
      (∀ j : ℕ, ContDiff ℝ j W) →
      (∀ x : ℝ, 0 ≤ W x) →
      Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5) →
      0 < W (1 / 2) →
      (∀ j : ℕ, ContDiff ℝ j φ) →
      (∀ x : ℝ, 0 ≤ φ x) →
      Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1 →
      0 < φ (3 / 4) →
      ∃ c₀ C₁ C₂ : ℝ, 0 < c₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ ∃ N₀ : ℕ,
        ∀ N M R₀ : ℕ,
          N₀ ≤ N → Even N →
          (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ) →
          (M : ℝ) ^ 4 ≤ (N : ℝ) →
          (Real.log (N : ℝ)) ^ 2 ≤ (R₀ : ℝ) →
          10 * R₀ ≤ M →
          let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
          let M_arc : ℕ → ℝ → ℂ := fun q β =>
            ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
              Finset.sum (Finset.Icc 1 N) (fun n => (W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β))
          let S_phi : ℝ → ℂ := fun θ =>
            Finset.sum (Finset.Icc 1 M) (fun m => (φ ((m : ℝ) / (M : ℝ)) : ℂ) * e ((m : ℝ) ^ 2 * θ))
          let θw : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0
          let R_W : ℕ → ℝ := fun v =>
            Finset.sum (Finset.range (v + 1))
              (fun p => (W ((p : ℝ) / (N : ℝ)) * θw p) * (W (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p)))
          (c₀ * ((M : ℝ) * (N : ℝ)) ≤
            (Finset.sum (Finset.Icc 1 R₀) (fun r =>
              Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) (fun c =>
                let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r)
                let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r)
                let rad : ℝ := (R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)
                intervalIntegral (fun β : ℝ =>
                  (M_arc q₁ β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
                    M_arc q₂ β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
                  S_phi ((c : ℝ) / (r : ℝ) + 2 * β)) (-rad) rad MeasureTheory.volume))).re) ∧
          (∃ S : ℕ → ℝ,
            (∀ m ∈ Finset.Icc 1 M, 0 ≤ S m ∧ R_W (N - 2 * m ^ 2) ≤ C₁ * (N : ℝ) * S m) ∧
            Finset.sum (Finset.Icc 1 M) (fun m => (S m) ^ 2) ≤ C₂ * (M : ℝ)) := by
  intro W φ hW hWnn hWsupp hWpos hφ hφnn hφsupp hφpos
  have hWsupp01 : Function.support W ⊆ Set.Icc (0 : ℝ) 1 :=
    hWsupp.trans fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hφsupp01 : Function.support φ ⊆ Set.Icc (0 : ℝ) 1 :=
    hφsupp.trans fun x hx => ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨KW0, KW1, KW2, hKW0, hKW1, hKW2, hWbdd, hWlip, hW2nd⟩ := bump_bounds hW hWsupp01
  obtain ⟨Kφ0, Kφ1, _, hKφ0, hKφ1, _, hφbdd, hφlip, _⟩ := bump_bounds hφ hφsupp01
  obtain ⟨cφ, hcφ, M0_φ, hM0_φ, hsum_φ⟩ := sum_phi_lower (hφ 0).continuous hφnn hφpos
  obtain ⟨cW, hcW, N1_W, hN1_W, hJ0_lo⟩ := J0_lower (hW 0).continuous hWnn hWpos
  obtain ⟨X₀, hX₀, hSelberg⟩ := primePairs_mul_log_sq_le
  obtain ⟨C₂, hC₂, N₂, hN₂, hL2⟩ := sum_singular_sq_le
  -- Choose final constants
  set c₀ : ℝ := cW * cφ / 6
  set C₁ : ℝ := 4 * 4114 * (KW0 ^ 2 + 1)
  have hc₀_pos : 0 < c₀ := by positivity
  have hC₁_pos : 0 < C₁ := by positivity
  -- Eventual thresholds on N so all error terms are < (cW * cφ / 12) * M * N
  have ht_log : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_R0 : ∀ᶠ N : ℕ in atTop,
      (max 1024 M0_φ : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by
    have h := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ht_log
    exact h.eventually (eventually_ge_atTop (max 1024 M0_φ : ℝ))
  have hev_err1 : ∀ᶠ N : ℕ in atTop,
      2 * (Kφ1 + 2 * Kφ0) * (Real.exp 44 * (Real.log ((Real.log (N : ℝ)) ^ 2)) ^ 8) ≤
        (cφ / 4) * (Real.log (N : ℝ)) ^ 2 := by
    have ht_poly : Tendsto (fun u : ℝ => (Real.log u) ^ 8 / u) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 8 (by norm_num : (1 : ℝ) ≠ 0)
    have hcomp := ht_poly.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ht_log)
    set A := 2 * (Kφ1 + 2 * Kφ0) * Real.exp 44
    have hpos_eps : 0 < (cφ / 4) / (A + 1) := by positivity
    filter_upwards [hcomp.eventually (gt_mem_nhds hpos_eps),
      ht_log.eventually (eventually_gt_atTop (1 : ℝ))] with N hN hlog1
    have hu_pos : 0 < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos (by linarith)
    have h1 := (div_lt_iff₀ hu_pos).mp hN
    have hA_le : A ≤ A + 1 := by linarith
    have h2 : A * (Real.log ((Real.log (N : ℝ)) ^ 2)) ^ 8 ≤ (A + 1) * ((cφ / 4) / (A + 1) * (Real.log (N : ℝ)) ^ 2) := by
      have hnn : 0 ≤ (Real.log ((Real.log (N : ℝ)) ^ 2)) ^ 8 := by positivity
      calc A * (Real.log ((Real.log (N : ℝ)) ^ 2)) ^ 8
          ≤ (A + 1) * (Real.log ((Real.log (N : ℝ)) ^ 2)) ^ 8 := mul_le_mul_of_nonneg_right hA_le hnn
        _ ≤ (A + 1) * ((cφ / 4) / (A + 1) * (Real.log (N : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left h1.le (by positivity)
    have h3 : (A + 1) * ((cφ / 4) / (A + 1) * (Real.log (N : ℝ)) ^ 2) = (cφ / 4) * (Real.log (N : ℝ)) ^ 2 := by
      have hne : A + 1 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  -- Also need (log M)^8 / M monotone for M ≥ (log N)^2 ≥ e^8!
  have hev_log_e8 : ∀ᶠ N : ℕ in atTop, Real.exp 8 ≤ (Real.log (N : ℝ)) ^ 2 :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp ht_log).eventually (eventually_ge_atTop (Real.exp 8))
  -- Also need N large enough for tail error + J(m)-J0 error + 2 M^2 < N/5
  have hev_powN : ∀ᶠ N : ℕ in atTop,
      2 * (N : ℝ) ^ (1 / 2 : ℝ) < (N : ℝ) / 5 ∧
      4 * KW0 * KW1 * Kφ0 * (N : ℝ) ^ (3 / 4 : ℝ) +
        (2 * Kφ0 * KW2 ^ 2 * 512 / 384) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        (cW * cφ / 12) * (N : ℝ) := by
    have h1 : Tendsto (fun x : ℝ => 2 * x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
    have h2 : Tendsto (fun x : ℝ => 4 * KW0 * KW1 * Kφ0 * x ^ (-(1 / 4 : ℝ)) +
        (2 * Kφ0 * KW2 ^ 2 * 512 / 384) * x ^ (-(5 / 4 : ℝ))) atTop (𝓝 0) := by
      have ha := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul (4 * KW0 * KW1 * Kφ0)
      have hb := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 4)).const_mul (2 * Kφ0 * KW2 ^ 2 * 512 / 384)
      simpa using ha.add hb
    filter_upwards [(h1.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5)),
      (h2.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (show 0 < cW * cφ / 12 by positivity)),
      eventually_ge_atTop 100] with N hn1 hn2 hN100
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    dsimp only [Function.comp_apply] at hn1 hn2
    constructor
    · have hmul := mul_lt_mul_of_pos_right hn1 hNpos
      have hr : 2 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) = 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add_one hNpos.ne']; norm_num
      linarith
    · have hmul := mul_le_mul_of_nonneg_right hn2.le hNpos.le
      have hr1 : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) = (N : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add_one hNpos.ne']; norm_num
      have hr2 : (N : ℝ) ^ (-(5 / 4 : ℝ)) * (N : ℝ) = (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add_one hNpos.ne']; norm_num
      rw [add_mul, mul_assoc (4 * KW0 * KW1 * Kφ0), mul_assoc (2 * Kφ0 * KW2 ^ 2 * 512 / 384), hr1, hr2] at hmul
      exact hmul
  obtain ⟨N_ev, hN_ev⟩ := eventually_atTop.mp (hev_R0.and (hev_err1.and (hev_log_e8.and hev_powN)))
  refine ⟨c₀, C₁, C₂, hc₀_pos, hC₁_pos, hC₂, max (max N_ev (max (2 * X₀) N₂)) (max N1_W 100), ?_⟩
  intro N M R₀ hN hEven hMlo hMhi hR0lo h10R0
  have hNev : N_ev ≤ N := (le_max_left ..).trans ((le_max_left ..).trans hN)
  have h2X0 : 2 * X₀ ≤ N := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_left ..).trans hN))
  have hN2 : N₂ ≤ N := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_left ..).trans hN))
  have hN1 : N1_W ≤ N := (le_max_left ..).trans ((le_max_right ..).trans hN)
  have hN100 : 100 ≤ N := (le_max_right ..).trans ((le_max_right ..).trans hN)
  obtain ⟨hR0_big, herr1_log, hlog_e8, h2sqrt, hpow_err⟩ := hN_ev N hNev
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hM_ge_max : (max 1024 M0_φ : ℝ) ≤ (M : ℝ) := hR0_big.trans hMlo
  have hR0_ge_1024 : 1024 ≤ R₀ := by
    have : (1024 : ℝ) ≤ (R₀ : ℝ) := (le_max_left ..).trans (hR0_big.trans hR0lo)
    exact_mod_cast this
  have hM_ge_M0 : M0_φ ≤ M := by
    have : (M0_φ : ℝ) ≤ (M : ℝ) := (le_max_right ..).trans hM_ge_max
    exact_mod_cast this
  have hM_ge_1024 : 1024 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hR0pos : (0 : ℝ) < (R₀ : ℝ) := by positivity
  have hM2_le_sqrt : (M : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : ((M : ℝ) ^ 2) ^ 2 ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [← pow_mul, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hNpos.le]
      norm_num; exact hMhi
    nlinarith [sq_nonneg ((M : ℝ) ^ 2), Real.rpow_nonneg hNpos.le (1 / 2 : ℝ)]
  have hM_le_N14 : (M : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (M : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hNpos.le]
      norm_num; exact hMhi
    have h4 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 4 ≤ b ^ 4 → a ≤ b := fun a b ha hb h => by
      by_contra hlt
      push Not at hlt
      have h2 : b ^ 2 < a ^ 2 := by nlinarith
      nlinarith [sq_nonneg a, sq_nonneg b]
    exact h4 _ _ hMpos.le (Real.rpow_nonneg hNpos.le _) h1
  have h2M2_lt : 5 * (2 * M ^ 2) < N := by
    have h1 : 2 * (M : ℝ) ^ 2 < (N : ℝ) / 5 := by linarith
    have : (5 : ℝ) * ((2 * M ^ 2 : ℕ) : ℝ) < (N : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨K, hNK⟩ := hEven
  have hEven' : Even N := ⟨K, hNK⟩
  have hKeq : N = 2 * K := by omega
  have hM2K : M ^ 2 ≤ K := by omega
  dsimp only
  constructor
  · -- CONJUNCT 1: Major-arc main term lower bound
    let V : ℝ → ℂ := fun β => ∑ n ∈ Finset.Icc 1 N, (W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β)
    let M_arc : ℕ → ℝ → ℂ := fun q β =>
      ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * V β
    let S_phi : ℝ → ℂ := fun θ =>
      ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) * e ((m : ℝ) ^ 2 * θ)
    -- Step 1: Simplify each (r, c) summand
    have hrc_eq : ∀ r ∈ Finset.Icc 1 R₀,
        ∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
          (intervalIntegral (fun β : ℝ =>
            (M_arc ((2 * r) / Nat.gcd c (2 * r)) β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
              M_arc ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
            S_phi ((c : ℝ) / (r : ℝ) + 2 * β))
            (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
            ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume) =
        if ¬ 2 ∣ r then
          ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
            ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
              (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
                e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) *
              intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
                (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
                ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume
        else 0 := fun r hr => major_arc_rc_sum_eq W φ N M R₀ K r hKeq hM2K (Finset.mem_Icc.mp hr).1
    change c₀ * ((M : ℝ) * (N : ℝ)) ≤
      (∑ r ∈ Finset.Icc 1 R₀,
        ∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
          intervalIntegral (fun β : ℝ =>
            (M_arc ((2 * r) / Nat.gcd c (2 * r)) β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) +
              M_arc ((2 * r) / Nat.gcd (c + r) (2 * r)) β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) *
            S_phi ((c : ℝ) / (r : ℝ) + 2 * β))
            (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
            ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume).re
    rw [Finset.sum_congr rfl hrc_eq, ← Finset.sum_filter]
    let J0 : ℝ := ∑ n ∈ Finset.Icc 1 N, W ((n : ℝ) / (N : ℝ)) * W (((N - n : ℕ) : ℝ) / (N : ℝ))
    let totalC : ℂ :=
      ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
        ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
              e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) *
            intervalIntegral (fun β : ℝ => V β ^ 2 * e (-(((N - 2 * m ^ 2 : ℕ) : ℝ) * β)))
              (-((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)))
              ((R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2)) volume
    let mainC : ℂ :=
      ∑ r ∈ (Finset.Icc 1 R₀).filter (fun r => ¬ 2 ∣ r),
        ((2 * (((ArithmeticFunction.moebius r : ℤ) : ℝ) / (Nat.totient r : ℝ)) ^ 2 : ℝ) : ℂ) *
          ∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            (∑ c ∈ (Finset.Icc 1 r).filter (fun c => Nat.Coprime c r),
              e (-(((K - m ^ 2 : ℕ) : ℝ) * (c : ℝ) / (r : ℝ)))) * (J0 : ℂ)
    have hrepl_err : ‖totalC - mainC‖ ≤ (cW * cφ / 12) * ((M : ℝ) * (N : ℝ)) :=
      major_arc_repl_err_le hKW0 hKW1 hKW2 hKφ0 hWsupp hWbdd hWlip hW2nd hφbdd hN100
        (by omega) h10R0 (by omega) hM2_le_sqrt hM_le_N14 h2M2_lt hpow_err
    have hmain_ge : (cW * cφ / 4) * ((M : ℝ) * (N : ℝ)) ≤ mainC.re :=
      major_arc_mainC_lower hKφ0 hKφ1 hcW hcφ hφnn hφbdd hφlip hNpos hR0_ge_1024 h10R0
        hM2K hMlo hlog_e8 (hJ0_lo N hN1) (hsum_φ M hM_ge_M0) herr1_log
    have hre_diff : |totalC.re - mainC.re| ≤ ‖totalC - mainC‖ := by
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    have hlow := (abs_le.mp (hre_diff.trans hrepl_err)).1
    change c₀ * ((M : ℝ) * (N : ℝ)) ≤ totalC.re
    dsimp only [c₀]
    linarith
  · -- CONJUNCT 2: Selberg sieve upper bound and L2 moment
    exact ⟨fun m => CentralSelberg.singular (N - 2 * m ^ 2),
      fun m hm => sieve_conjunct_bound hKW0 hWnn hWbdd hN100 h2X0 hKeq h2M2_lt hSelberg m hm,
      hL2 N M hN2 hEven' hMlo hMhi⟩

end

end Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux

theorem Conjectures.Goldbach.SingleNMajorMainAndSieveL2 : (∀ W φ : ℝ → ℝ, (∀ j : ℕ, ContDiff ℝ j W) → (∀ x : ℝ, 0 ≤ W x) → Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5) → 0 < W (1 / 2) → (∀ j : ℕ, ContDiff ℝ j φ) → (∀ x : ℝ, 0 ≤ φ x) → Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1 → 0 < φ (3 / 4) → ∃ c₀ C₁ C₂ : ℝ, 0 < c₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ ∃ N₀ : ℕ, ∀ N M R₀ : ℕ, N₀ ≤ N → Even N → (Real.log (N : ℝ)) ^ 2 ≤ (M : ℝ) → (M : ℝ) ^ 4 ≤ (N : ℝ) → (Real.log (N : ℝ)) ^ 2 ≤ (R₀ : ℝ) → 10 * R₀ ≤ M → let e : ℝ → ℂ := fun t => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I); let M_arc : ℕ → ℝ → ℂ := fun q β => ((((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) * Finset.sum (Finset.Icc 1 N) (fun n => (W ((n : ℝ) / (N : ℝ)) : ℂ) * e ((n : ℝ) * β)); let S_phi : ℝ → ℂ := fun θ => Finset.sum (Finset.Icc 1 M) (fun m => (φ ((m : ℝ) / (M : ℝ)) : ℂ) * e ((m : ℝ) ^ 2 * θ)); let θw : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0; let R_W : ℕ → ℝ := fun v => Finset.sum (Finset.range (v + 1)) (fun p => (W ((p : ℝ) / (N : ℝ)) * θw p) * (W (((v - p : ℕ) : ℝ) / (N : ℝ)) * θw (v - p))); (c₀ * ((M : ℝ) * (N : ℝ)) ≤ (Finset.sum (Finset.Icc 1 R₀) (fun r => Finset.sum ((Finset.Icc 1 r).filter (fun c => Nat.Coprime c r)) (fun c => let q₁ : ℕ := (2 * r) / Nat.gcd c (2 * r); let q₂ : ℕ := (2 * r) / Nat.gcd (c + r) (2 * r); let rad : ℝ := (R₀ : ℝ) / (8 * (r : ℝ) * (M : ℝ) ^ 2); intervalIntegral (fun β : ℝ => (M_arc q₁ β ^ 2 * e (-(N : ℝ) * ((c : ℝ) / (2 * (r : ℝ)) + β)) + M_arc q₂ β ^ 2 * e (-(N : ℝ) * (((c : ℝ) + (r : ℝ)) / (2 * (r : ℝ)) + β))) * S_phi ((c : ℝ) / (r : ℝ) + 2 * β)) (-rad) rad MeasureTheory.volume))).re) ∧ (∃ S : ℕ → ℝ, (∀ m ∈ Finset.Icc 1 M, 0 ≤ S m ∧ R_W (N - 2 * m ^ 2) ≤ C₁ * (N : ℝ) * S m) ∧ Finset.sum (Finset.Icc 1 M) (fun m => (S m) ^ 2) ≤ C₂ * (M : ℝ))) :=
  Conjectures.Goldbach.SingleNMajorMainAndSieveL2Aux.main_proof
