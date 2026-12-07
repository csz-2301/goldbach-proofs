import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

/-
Erdős problem 1059

The factorial-shift sieve uses the mathematical argument in Johan Land's
preprint A proposed solution to Erdős Problem 1059.
https://github.com/beetree/math_erdos_1059/blob/main/erdos_1059_full_proof.pdf

The prime-window estimate uses Goldbach's verified GrhProgressionError
and the pinned grh_show_term theorem LFunction_eq_zero_re.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/35392c1/lean/Conjectures/Goldbach/GrhProgressionError.lean
-/

/- Sieve coefficients -/
section
/-
Adapted from OpenAI's formalization of Improved Long Gaps Between Primes.
https://github.com/openai/LongGapsBetweenPrimes/tree/03a1190d0bc5502d9f54eeb60ad3e45e22b0df0b
The initial normalizer lemmas are ported to the version 4.36.0 checker.

Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/



namespace LongGapsBetweenPrimes
noncomputable section

/-- The j-fold natural logarithm used in the statement of Theorem 1.1. -/
def iteratedLog (j : ℕ) (x : ℝ) : ℝ := (Real.log^[j]) x

/-- The function on the right hand side of Theorem 1.1, without its constant. -/
def gapScale (x : ℝ) : ℝ :=
  Real.log x * (iteratedLog 2 x) ^ 2 * iteratedLog 4 x / (iteratedLog 3 x) ^ 2

/-- Consecutive primes, specified without choosing an enumeration. -/
def ConsecutivePrimes (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬r.Prime

/-- The precise conclusion to be proved. -/
def LongGapTheorem : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in Filter.atTop,
    ∃ p q : ℕ, ConsecutivePrimes p q ∧ (q : ℝ) ≤ X ∧ c * gapScale X ≤ (q - p : ℕ)

/-- The short-translate assertion of Proposition 1.2. -/
def ShortTranslates : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ ∀ᶠ x : ℝ in Filter.atTop,
    ∀ H : ℕ, x < H → (H : ℝ) ≤ x * (Real.log x) ^ 2 →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 H → (S.card : ℝ) ≤ δ * x →
    ∀ b : ℕ, b < primorial ⌊x⌋₊ →
    ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ Real.exp x ∧
      ∀ s ∈ S, ¬Nat.Prime (b + primorial ⌊x⌋₊ * t + s)

/-- The normalization B in (3.1). -/
def normalizer (P : ℕ) : ℝ :=
  ∑ d ∈ P.divisors.erase 1, 1 / ((d.totient : ℝ) * Real.log d)

/-- The coefficient a(d) in (3.1). -/
def coefficient (P d : ℕ) : ℝ :=
  if d = 1 then 1 else -1 / (normalizer P * Real.log d)

/-- A divisor other than one is greater than one. -/
lemma one_lt_of_mem_divisors_erase_one {P d : ℕ}
    (hd : d ∈ P.divisors.erase 1) : 1 < d := by
  exact lt_of_le_of_ne (Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd))
    (Finset.ne_of_mem_erase hd).symm

/-- The normalizer is positive when `P > 1`. -/
lemma normalizer_pos {P : ℕ} (hP : 1 < P) : 0 < normalizer P := by
  unfold normalizer
  apply Finset.sum_pos
  · intro d hd
    have hd' := one_lt_of_mem_divisors_erase_one hd
    have ht : 0 < (d.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
    exact one_div_pos.mpr (mul_pos ht (Real.log_pos (by exact_mod_cast hd')))
  · exact ⟨P, Finset.mem_erase.mpr ⟨ne_of_gt hP, Nat.mem_divisors_self P (by omega)⟩⟩

/-- For `P > 1`, coefficients at `d > 1` are negative. -/
lemma coefficient_neg {P d : ℕ} (hP : 1 < P) (hd : 1 < d) :
    coefficient P d < 0 := by
  rw [coefficient, ite_eq_right (ne_of_gt hd)]
  exact div_neg_of_neg_of_pos (by norm_num)
    (mul_pos (normalizer_pos hP) (Real.log_pos (by exact_mod_cast hd)))

/-- Exact cancellation, equations (3.2) and (3.5). -/
theorem coefficient_cancellation {P : ℕ} (hP : 1 < P) :
    ∑ d ∈ P.divisors, coefficient P d / d.totient = 0 := by
  have hB : normalizer P ≠ 0 := ne_of_gt (normalizer_pos hP)
  have hsum : ∑ d ∈ P.divisors.erase 1, coefficient P d / d.totient =
      -(normalizer P)⁻¹ * normalizer P := by
    change _ = -(normalizer P)⁻¹ *
      ∑ d ∈ P.divisors.erase 1, 1 / ((d.totient : ℝ) * Real.log d)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [coefficient, ite_eq_right (Finset.ne_of_mem_erase hd)]
    ring
  rw [← Finset.sum_erase_add _ _ (Nat.one_mem_divisors.mpr (by omega : P ≠ 0)),
    hsum]
  simp [coefficient, hB]

/-- The omitted terms in (3.11) have positive total mass. -/
theorem partial_cancellation {P : ℕ} (hP : 1 < P)
    (E : Finset ℕ) (hE : E ⊆ P.divisors) (h1 : 1 ∈ E) :
    ∑ d ∈ E, coefficient P d / d.totient =
      ∑ d ∈ P.divisors \ E, |coefficient P d| / d.totient := by
  have hsum := Finset.sum_sdiff hE (f := fun d => coefficient P d / d.totient)
  rw [coefficient_cancellation hP] at hsum
  rw [eq_neg_of_add_eq_zero_right hsum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  rcases Finset.mem_sdiff.mp hd with ⟨hd, hdE⟩
  have hd1 : d ≠ 1 := by
    rintro rfl
    exact hdE h1
  rw [abs_of_neg (coefficient_neg hP
    (one_lt_of_mem_divisors_erase_one (Finset.mem_erase.mpr ⟨hd1, hd⟩))), neg_div]

/-- A divisor subsum containing one has nonnegative weighted coefficient sum. -/
lemma partial_cancellation_nonneg {P : ℕ} (hP : 1 < P)
    (E : Finset ℕ) (hE : E ⊆ P.divisors) (h1 : 1 ∈ E) :
    0 ≤ ∑ d ∈ E, coefficient P d / d.totient := by
  rw [partial_cancellation hP E hE h1]
  positivity

/-- The local factor as a function of a residue class with specified root. -/
def residueFactor {p : ℕ} (a t : Fin p) : ℝ :=
  if t = a then -1 else 1 / ((p : ℝ) - 1)

/-- Sum a constant function with one exceptional value. -/
lemma sum_one_exception {p : ℕ} (a : Fin p) (c d : ℝ) :
    (∑ t : Fin p, if t = a then c else d) = c + ((p : ℝ) - 1) * d := by
  simp [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne',
    Nat.cast_sub (Nat.succ_le_of_lt (Fin.pos a))]

/-- The local mean is zero (Section 3.1). -/
theorem sum_residueFactor {p : ℕ} (hp : 1 < p) (a : Fin p) :
    ∑ t : Fin p, residueFactor a t = 0 := by
  have hp' : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne_of_gt hp)
  simp [residueFactor, sum_one_exception, hp']

/-- The local square mean is 1/(p-1), before dividing the sum by p. -/
theorem sum_residueFactor_sq {p : ℕ} (hp : 1 < p) (a : Fin p) :
    (∑ t : Fin p, (residueFactor a t) ^ 2) = (p : ℝ) / ((p : ℝ) - 1) := by
  have hp' : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ne_of_gt hp)
  simp only [residueFactor, ite_pow, neg_one_sq, sum_one_exception]
  field_simp
  ring

/-- Distinct roots have negative covariance, as used in (3.9). -/
theorem sum_residueFactor_mul {p : ℕ} (hp : 1 < p) (a b : Fin p) (hab : a ≠ b) :
    (∑ t : Fin p, residueFactor a t * residueFactor b t) =
      -(p : ℝ) / ((p : ℝ) - 1) ^ 2 := by
  have hmul (t : Fin p) :
      residueFactor a t * residueFactor b t =
        (1 / ((p : ℝ) - 1)) * (residueFactor a t + residueFactor b t) -
          (1 / ((p : ℝ) - 1)) ^ 2 := by
    unfold residueFactor
    split_ifs with ha hb
    · exact (hab (ha.symm.trans hb)).elim
    all_goals ring
  simp_rw [hmul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
    sum_residueFactor hp a, sum_residueFactor hp b]
  simp
  ring

/-- For squarefree `d`, its totient is the product of `p - 1` over its prime factors. -/
lemma totient_eq_prod_sub_one_of_squarefree {d : ℕ} (hd : Squarefree d) :
    d.totient = ∏ p ∈ d.primeFactors, (p - 1) := by
  have h := Nat.totient_mul_prod_primeFactors d
  rw [Nat.prod_primeFactors_of_squarefree hd] at h
  exact mul_right_cancel₀ hd.ne_zero (h.trans (mul_comm _ _))

/-- A_gamma in Lemma 3.1; A is its value at gamma = 0. -/
def coefficientMoment (P : ℕ) (γ : ℝ) : ℝ :=
  ∑ d ∈ P.divisors, coefficient P d ^ 2 * (d : ℝ) ^ γ / d.totient

/-- The absolute coefficient moment over nontrivial divisors. -/
def coefficientAbsMoment (P : ℕ) (γ : ℝ) : ℝ :=
  ∑ d ∈ P.divisors.erase 1, |coefficient P d| * (d : ℝ) ^ γ / d.totient

/-- Expand the coefficient moment at exponent zero. -/
lemma coefficientMoment_zero (P : ℕ) :
    coefficientMoment P 0 = ∑ d ∈ P.divisors, coefficient P d ^ 2 / d.totient := by
  simp [coefficientMoment]

/-- The divisor one gives a lower bound of one for the coefficient moment. -/
lemma coefficientMoment_ge_one {P : ℕ} (hP : P ≠ 0) (γ : ℝ) :
    1 ≤ coefficientMoment P γ := by
  have h := Finset.single_le_sum
    (f := fun d => coefficient P d ^ 2 * (d : ℝ) ^ γ / d.totient)
    (fun d _ => div_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Nat.cast_nonneg _)) (Nat.one_mem_divisors.mpr hP)
  simpa [coefficientMoment, coefficient] using h

/-- The exponential increment is at most `x * exp x`. -/
lemma exp_sub_one_le_mul_exp (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_nonneg x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith

/-- The power increment is at most `γ * v ^ γ * log v`. -/
lemma rpow_sub_one_le {v γ : ℝ} (hv : 0 < v) :
    v ^ γ - 1 ≤ γ * v ^ γ * Real.log v := by
  rw [Real.rpow_def_of_pos hv]
  nlinarith [exp_sub_one_le_mul_exp (Real.log v * γ)]

/-- A squared coefficient times `log d` equals its normalized absolute value. -/
lemma coefficient_sq_mul_log {P d : ℕ} (hP : 1 < P) (hd : 1 < d) :
    coefficient P d ^ 2 * Real.log d = |coefficient P d| / normalizer P := by
  rw [abs_of_neg (coefficient_neg hP hd), coefficient, ite_eq_right (ne_of_gt hd)]
  have hB := ne_of_gt (normalizer_pos hP)
  have hlog := ne_of_gt (Real.log_pos (by exact_mod_cast hd : (1 : ℝ) < d))
  field_simp

/-- Control the change in the squared moment by the absolute moment. -/
lemma coefficientMoment_sub_le {P : ℕ} (hP : 1 < P) (γ : ℝ) :
    coefficientMoment P γ - coefficientMoment P 0 ≤
      (γ / normalizer P) * coefficientAbsMoment P γ := by
  rw [coefficientMoment, coefficientMoment_zero, ← Finset.sum_sub_distrib,
    ← Finset.sum_erase_add _ _ (Nat.one_mem_divisors.mpr (by omega : P ≠ 0))]
  simp only [Nat.cast_one, Real.one_rpow, Nat.totient_one, mul_one, div_one,
    sub_self, add_zero]
  unfold coefficientAbsMoment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  have hd' := one_lt_of_mem_divisors_erase_one hd
  calc
    coefficient P d ^ 2 * (d : ℝ) ^ γ / d.totient -
        coefficient P d ^ 2 / d.totient =
        coefficient P d ^ 2 * ((d : ℝ) ^ γ - 1) / d.totient := by ring
    _ ≤ coefficient P d ^ 2 * (γ * (d : ℝ) ^ γ * Real.log d) / d.totient :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (rpow_sub_one_le (by exact_mod_cast (zero_lt_one.trans hd'))) (sq_nonneg _))
        (Nat.cast_nonneg _)
    _ = (coefficient P d ^ 2 * Real.log d) * (γ * (d : ℝ) ^ γ) / d.totient := by ring
    _ = (γ / normalizer P) * (|coefficient P d| * (d : ℝ) ^ γ / d.totient) := by
      rw [coefficient_sq_mul_log hP hd']
      ring

/-- Rankin's tail estimate, in the finite form needed for (3.10). -/
theorem moment_tail_le {α : Type*} (s : Finset α) (f v : α → ℝ) (D β : ℝ)
    (hD : 0 < D) (hβ : 0 ≤ β) (hf : ∀ a ∈ s, 0 ≤ f a)
    (hv : ∀ a ∈ s, 0 ≤ v a) :
    (∑ a ∈ s.filter (fun a => D < v a), f a) ≤
      D ^ (-β) * ∑ a ∈ s, f a * (v a) ^ β := by
  rw [Real.rpow_neg hD.le, ← div_eq_inv_mul]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hD β)).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ a ∈ s.filter (fun a => D < v a), f a * (v a) ^ β := by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨has, hav⟩ := Finset.mem_filter.mp ha
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hD.le hav.le hβ) (hf a has)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun a ha _ => mul_nonneg (hf a ha) (Real.rpow_nonneg (hv a ha) _))

/-- Divisors regarded as a finite index type. -/
abbrev DivisorIndex (P : ℕ) := {d : ℕ // d ∈ P.divisors}

/-- Tuples of `k` divisors of `P`. -/
abbrev DivisorTuple (P k : ℕ) := Fin k → DivisorIndex P

/-- The product of the divisors in a tuple. -/
def tupleProduct {P k : ℕ} (r : DivisorTuple P k) : ℕ := ∏ i, (r i).val

/-- The common truncated region R_k of (3.3). -/
def tupleRegion (P k : ℕ) (D : ℝ) : Finset (DivisorTuple P k) := by
  classical
  exact Finset.univ.filter fun r =>
    (∀ i j, i ≠ j → Nat.Coprime (r i).val (r j).val) ∧ (tupleProduct r : ℝ) ≤ D

/-- The diagonal mass attached to one tuple in (3.9). -/
def tupleMass {P k : ℕ} (r : DivisorTuple P k) : ℝ :=
  ∏ i, coefficient P (r i).val ^ 2 / ((r i).val.totient : ℝ)

/-- The diagonal mass of a divisor tuple is nonnegative. -/
lemma tupleMass_nonneg {P k : ℕ} (r : DivisorTuple P k) : 0 ≤ tupleMass r := by
  unfold tupleMass
  positivity

/-- Rewrite a sum over divisor indices as a sum over the divisor finset. -/
lemma sum_divisorIndex (P : ℕ) (f : ℕ → ℝ) :
    (∑ d : DivisorIndex P, f d.val) = ∑ d ∈ P.divisors, f d := by
  exact Finset.sum_attach P.divisors f

/-- The total tuple mass is the `k`th power of the zero coefficient moment. -/
lemma sum_tupleMass (P k : ℕ) :
    (∑ r : DivisorTuple P k, tupleMass r) = coefficientMoment P 0 ^ k := by
  classical
  unfold tupleMass
  rw [← Fintype.prod_sum (fun (_ : Fin k) (d : DivisorIndex P) =>
    coefficient P d.val ^ 2 / (d.val.totient : ℝ))]
  rw [sum_divisorIndex P (fun d => coefficient P d ^ 2 / (d.totient : ℝ)),
    ← coefficientMoment_zero]
  simp

/-- The tilted tuple mass factors as a power of the coefficient moment. -/
lemma sum_tupleMass_mul_rpow (P k : ℕ) (γ : ℝ) :
    (∑ r : DivisorTuple P k, tupleMass r * (tupleProduct r : ℝ) ^ γ) =
      coefficientMoment P γ ^ k := by
  classical
  unfold tupleMass tupleProduct
  simp_rw [Nat.cast_prod,
    ← Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _),
    ← Finset.prod_mul_distrib, div_mul_eq_mul_div]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (d : DivisorIndex P) =>
    coefficient P d.val ^ 2 * (d.val : ℝ) ^ γ / (d.val.totient : ℝ))]
  rw [sum_divisorIndex P (fun d => coefficient P d ^ 2 * (d : ℝ) ^ γ / d.totient)]
  simp [coefficientMoment]

/-- The first inequality in (3.10), with no asymptotic assumptions. -/
theorem diagonal_tail_le (P k : ℕ) {D β : ℝ} (hD : 0 < D) (hβ : 0 ≤ β) :
    (∑ r ∈ (Finset.univ : Finset (DivisorTuple P k)).filter
        (fun r => D < (tupleProduct r : ℝ)), tupleMass r) ≤
      D ^ (-β) * coefficientMoment P β ^ k := by
  classical
  simpa only [sum_tupleMass_mul_rpow] using
    moment_tail_le Finset.univ tupleMass (fun r : DivisorTuple P k => (tupleProduct r : ℝ))
      D β hD hβ (fun r _ => tupleMass_nonneg r) (fun r _ => Nat.cast_nonneg _)

/-- Convert an additive bound into an exponential bound on powers. -/
lemma pow_le_mul_exp {A B t : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    (ht : 0 ≤ t) (hBA : B ≤ A + t) (k : ℕ) :
    B ^ k ≤ A ^ k * Real.exp ((k : ℝ) * t) := by
  have hbase : B ≤ A * Real.exp t := by
    have he := Real.add_one_le_exp t
    nlinarith [mul_nonneg (sub_nonneg.mpr hA) ht,
      mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ A)]
  calc
    B ^ k ≤ (A * Real.exp t) ^ k := pow_le_pow_left₀ hB hbase k
    _ = A ^ k * Real.exp ((k : ℝ) * t) := by rw [mul_pow, Real.exp_nat_mul]

/-- Bound powers of a tilted coefficient moment relative to the zero moment. -/
lemma coefficientMoment_pow_le {P : ℕ} (hP : 1 < P) {C γ : ℝ}
    (hC : 0 ≤ C) (hγ : 0 ≤ γ)
    (hM : coefficientAbsMoment P γ ≤ C * normalizer P) (k : ℕ) :
    coefficientMoment P γ ^ k ≤
      coefficientMoment P 0 ^ k * Real.exp ((k : ℝ) * C * γ) := by
  have hP0 : P ≠ 0 := by omega
  have hB := normalizer_pos hP
  have hbound : coefficientMoment P γ - coefficientMoment P 0 ≤ C * γ := by
    calc
      _ ≤ γ / normalizer P * coefficientAbsMoment P γ := coefficientMoment_sub_le hP γ
      _ ≤ γ / normalizer P * (C * normalizer P) :=
        mul_le_mul_of_nonneg_left hM (div_nonneg hγ hB.le)
      _ = C * γ := by field_simp
  simpa [mul_assoc] using pow_le_mul_exp (coefficientMoment_ge_one hP0 0)
    (zero_le_one.trans (coefficientMoment_ge_one hP0 γ)) (mul_nonneg hC hγ)
    (by linarith : coefficientMoment P γ ≤ coefficientMoment P 0 + C * γ) k

/-- The elementary passage from a prime-free interval to consecutive primes.
Bertrand's postulate supplies the upper endpoint bound used in Section 2. -/
theorem consecutivePrimes_of_composite_interval {N H : ℕ} (hN : 2 ≤ N)
    (hcomposite : ∀ n : ℕ, N < n → n ≤ N + H → ¬n.Prime) :
    ∃ p q : ℕ, ConsecutivePrimes p q ∧ p ≤ N ∧ N + H < q ∧ q ≤ 2 * N ∧ H < q - p := by
  have hex := Nat.exists_prime_lt_and_le_two_mul N (by omega)
  let q := Nat.find hex
  obtain ⟨hq, hNq, hqN⟩ : q.Prime ∧ N < q ∧ q ≤ 2 * N := Nat.find_spec hex
  let p := Nat.findGreatest Nat.Prime N
  have hp : p.Prime := Nat.findGreatest_spec hN Nat.prime_two
  have hpN : p ≤ N := Nat.findGreatest_le N
  have hNHq : N + H < q := by
    by_contra! h
    exact hcomposite q hNq h hq
  refine ⟨p, q, ⟨hp, hq, hpN.trans_lt hNq, ?_⟩, hpN, hNHq, hqN, by omega⟩
  intro r hpr hrq hr
  by_cases hrN : r ≤ N
  · exact Nat.findGreatest_is_greatest hpr hrN hr
  · exact Nat.find_min hex hrq ⟨hr, by omega, by omega⟩

/-- The initial zero-residue sieve leaves only primes and z-smooth integers. -/
theorem prime_or_smooth_of_survives {n H : ℕ} {x w z : ℝ}
    (hn : 1 ≤ n) (hnH : n ≤ H) (hx : 0 < x) (hsmall : 2 * (H : ℝ) < x * w)
    (hsurvives : ∀ p : ℕ, p.Prime → ((p : ℝ) ≤ w ∨ (z < p ∧ (p : ℝ) ≤ x / 2)) → ¬p ∣ n) :
    n.Prime ∨ ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ z := by
  by_cases hprime : n.Prime
  · exact Or.inl hprime
  right
  intro p hp hpn
  by_contra! hpz
  have hpbig : x / 2 < (p : ℝ) := by
    by_contra! hpx
    exact hsurvives p hp (Or.inr ⟨hpz, hpx⟩) hpn
  obtain ⟨k, rfl⟩ := hpn
  have hk1 : k ≠ 1 := by
    intro hk
    simp [hk, hp] at hprime
  obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk1
  have hqn : q ∣ p * k := dvd_mul_of_dvd_right hqk p
  have hqbig : w < (q : ℝ) := by
    by_contra! hqw
    exact hsurvives q hq (Or.inl hqw) hqn
  have hkn : q ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero (by rintro rfl; simp at hn)) hqk
  have hpkH : (p : ℝ) * k ≤ H := by exact_mod_cast hnH
  have hqk' : (q : ℝ) ≤ k := by exact_mod_cast hkn
  have hp0 : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  nlinarith [mul_le_mul_of_nonneg_left hqk' hp0,
    mul_lt_mul_of_pos_right hpbig hq0,
    mul_lt_mul_of_pos_left hqbig hx]

/-- Elements of `S` avoiding the selected residue classes. -/
def survivors (S ps : Finset ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  S.filter fun n => ∀ p ∈ ps, n % p ≠ a p

/-- The greedy product bound in (2.1), before applying Mertens' estimate. -/
theorem greedy_residue_classes (S ps : Finset ℕ) (hpos : ∀ p ∈ ps, 0 < p) :
    ∃ a : ℕ → ℕ, (∀ p ∈ ps, a p < p) ∧
      ((survivors S ps a).card : ℝ) ≤ (S.card : ℝ) * ∏ p ∈ ps, (1 - 1 / (p : ℝ)) := by
  classical
  induction ps using Finset.induction_on with
  | empty =>
      exact ⟨fun _ => 0, by simp, by simp [survivors]⟩
  | @insert p ps hp ih =>
      have hp0 : 0 < p := hpos p (Finset.mem_insert_self p ps)
      have hpR : 0 < (p : ℝ) := by exact_mod_cast hp0
      obtain ⟨a, ha, hcard⟩ := ih (fun q hq => hpos q (Finset.mem_insert_of_mem hq))
      let T := survivors S ps a
      have hsum : (∑ r ∈ Finset.range p,
          ((T.filter fun n => n % p = r).card : ℝ)) = T.card := by
        exact_mod_cast (Finset.card_eq_sum_card_fiberwise
          (f := fun n => n % p) (s := T) (t := Finset.range p)
          (by intro n _; exact Finset.mem_range.mpr (Nat.mod_lt n hp0))).symm
      obtain ⟨r, hr, hlarge⟩ : ∃ r ∈ Finset.range p,
          (T.card : ℝ) / p ≤ ((T.filter fun n => n % p = r).card : ℝ) := by
        apply Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hp0.ne')
        rw [hsum]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact le_of_eq (by field_simp)
      have hsplit : ((T.filter fun n => n % p = r).card : ℝ) +
          ((T.filter fun n => n % p ≠ r).card : ℝ) = T.card := by
        exact_mod_cast T.card_filter_add_card_filter_not (fun n => n % p = r)
      have hstep : ((T.filter fun n => n % p ≠ r).card : ℝ) ≤
          (T.card : ℝ) * (1 - 1 / (p : ℝ)) := by
        rw [div_eq_mul_inv] at hlarge
        simp only [one_div]
        nlinarith
      refine ⟨Function.update a p r, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · simpa using Finset.mem_range.mp hr
        · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hq hp)] using ha q hq
      · have hsurvivors : survivors S (insert p ps) (Function.update a p r) =
            T.filter (fun n => n % p ≠ r) := by
          have hupdate : ∀ q ∈ ps, Function.update a p r q = a q := by
            intro q hq
            exact Function.update_of_ne (ne_of_mem_of_not_mem hq hp) r a
          ext n
          simp (config := { contextual := true }) only [survivors, Finset.mem_filter,
            Finset.mem_insert, forall_eq_or_imp, Function.update_self, T, hupdate]
          tauto
        rw [hsurvivors, Finset.prod_insert hp]
        calc
          _ ≤ (T.card : ℝ) * (1 - 1 / (p : ℝ)) := hstep
          _ ≤ ((S.card : ℝ) * ∏ q ∈ ps, (1 - 1 / (q : ℝ))) *
              (1 - 1 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (by
              have : (1 : ℝ) ≤ p := by exact_mod_cast hp0
              exact sub_nonneg.mpr ((div_le_one hpR).mpr this))
          _ = _ := by ring

/-- A symmetric matrix is controlled by its absolute row sums. This is the
2|ab| ≤ a²+b² argument invoked in the proof of (3.9). -/
theorem abs_quadratic_form_le_rows {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (K : ι → ι → ℝ) (hK : ∀ i j, |K i j| = |K j i|) :
    |∑ i, ∑ j, c i * c j * K i j| ≤ ∑ i, c i ^ 2 * ∑ j, |K i j| := by
  calc
    |∑ i, ∑ j, c i * c j * K i j| ≤ ∑ i, ∑ j, |c i * c j * K i j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, (c i ^ 2 + c j ^ 2) / 2 * |K i j| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      nlinarith [sq_nonneg (|c i| - |c j|), sq_abs (c i), sq_abs (c j)]
    _ = ∑ i, c i ^ 2 * ∑ j, |K i j| := by
      simp_rw [add_div, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => c j ^ 2 / 2 * |K i j|)]
      simp_rw [← hK, ← Finset.mul_sum, ← Finset.sum_add_distrib, ← add_mul, add_halves]

/-- Row sums away from the diagonal bound the quadratic error from the identity. -/
lemma quadratic_form_near_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (K : ι → ι → ℝ) (ε : ℝ)
    (hsym : ∀ i j, K i j = K j i) (hdiag : ∀ i, K i i = 1)
    (hrow : ∀ i, (∑ j, if j = i then 0 else |K i j|) ≤ ε) :
    |(∑ i, ∑ j, c i * c j * K i j) - ∑ i, c i ^ 2| ≤ ε * ∑ i, c i ^ 2 := by
  let L : ι → ι → ℝ := fun i j => if j = i then 0 else K i j
  have hL (i j : ι) : c i * c j * L i j =
      c i * c j * K i j - if j = i then c i ^ 2 else 0 := by
    by_cases hij : j = i <;> simp [L, hij, hdiag, pow_two]
  calc
    _ = |∑ i, ∑ j, c i * c j * L i j| := by
      simp_rw [hL, Finset.sum_sub_distrib]
      simp
    _ ≤ ∑ i, c i ^ 2 * ∑ j, |L i j| :=
      abs_quadratic_form_le_rows c L (by
        intro i j
        simp only [L, eq_comm, hsym i j])
    _ ≤ ∑ i, c i ^ 2 * ε := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa only [L, apply_ite abs, abs_zero] using hrow i
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- The product of selected local basis functions over all coordinates. -/
def productBasis {α : Type*} [Fintype α] {Ω J : α → Type*}
    (f : (p : α) → J p → Ω p → ℝ) (σ : (p : α) → J p) (t : (p : α) → Ω p) : ℝ :=
  ∏ p, f p (σ p) (t p)

/-- The residue factor has mean zero. -/
lemma average_residueFactor {p : ℕ} (hp : 1 < p) (a : Fin p) :
    Finset.expect Finset.univ (residueFactor a) = 0 := by
  simp [Finset.expect, sum_residueFactor hp]

/-- The residue factor has second moment `1 / (p - 1)`. -/
lemma average_residueFactor_sq {p : ℕ} (hp : 1 < p) (a : Fin p) :
    Finset.expect Finset.univ (fun t => residueFactor a t ^ 2) = 1 / ((p : ℝ) - 1) := by
  have hp0 : p ≠ 0 := by omega
  simp [Finset.expect_eq_sum_div_card, sum_residueFactor_sq hp, div_eq_mul_inv,
    mul_right_comm, hp0]

/-- Distinct residue factors have covariance `-1 / (p - 1)^2`. -/
lemma average_residueFactor_mul {p : ℕ} (hp : 1 < p) (a b : Fin p) (hab : a ≠ b) :
    Finset.expect Finset.univ (fun t => residueFactor a t * residueFactor b t) =
      -1 / ((p : ℝ) - 1) ^ 2 := by
  have hp0 : p ≠ 0 := by omega
  simp [Finset.expect_eq_sum_div_card, sum_residueFactor_mul hp a b hab,
    div_eq_mul_inv, mul_right_comm, hp0]

/-- The constant function and residue factors scaled to have variance one. -/
def localBasis {p k : ℕ} (root : Fin k → Fin p) (i : Option (Fin k)) (t : Fin p) : ℝ :=
  match i with
  | none => 1
  | some j => Real.sqrt ((p : ℝ) - 1) * residueFactor (root j) t

/-- The Gram kernel for the normalized local basis. -/
def localKernel (p : ℕ) {k : ℕ} (i j : Option (Fin k)) : ℝ :=
  match i, j with
  | none, none => 1
  | none, some _ => 0
  | some _, none => 0
  | some a, some b => if a = b then 1 else -1 / ((p : ℝ) - 1)

/-- The local Gram matrix, with the nonconstant factors normalized to variance one. -/
theorem average_localBasis_mul {p k : ℕ} (hp : 1 < p) (root : Fin k → Fin p)
    (hroot : Function.Injective root) (i j : Option (Fin k)) :
    Finset.expect Finset.univ (fun t => localBasis root i t * localBasis root j t) =
      localKernel p i j := by
  classical
  have hpR : 0 < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp)
  have : NeZero p := ⟨by omega⟩
  cases i with
  | none =>
      cases j <;>
        simp [localBasis, localKernel, ← Finset.mul_expect, average_residueFactor hp,
          Finset.expect_const Finset.univ_nonempty]
  | some a =>
      cases j with
      | none =>
          simp [localBasis, localKernel, ← Finset.mul_expect, average_residueFactor hp]
      | some b =>
          simp_rw [localBasis, mul_mul_mul_comm (Real.sqrt _) _ (Real.sqrt _) _]
          rw [← Finset.mul_expect, ← pow_two, Real.sq_sqrt hpR.le]
          by_cases hab : a = b
          · subst b
            simp only [localKernel, ← pow_two, average_residueFactor_sq hp]
            exact mul_one_div_cancel (ne_of_gt hpR)
          · rw [average_residueFactor_mul hp _ _ (hroot.ne hab)]
            simp only [localKernel, ite_eq_right hab]
            field_simp

/-- The absolute row sum of the local Gram kernel. -/
def localRow (p k : ℕ) (i : Option (Fin k)) : ℝ :=
  match i with
  | none => 1
  | some _ => 1 + ((k : ℝ) - 1) / ((p : ℝ) - 1)

/-- The local Gram kernel is symmetric. -/
lemma localKernel_symm (p : ℕ) {k : ℕ} (i j : Option (Fin k)) :
    localKernel p i j = localKernel p j i := by
  cases i <;> cases j <;> simp [localKernel, eq_comm]

/-- The local Gram kernel has diagonal entries equal to one. -/
lemma localKernel_diag (p : ℕ) {k : ℕ} (i : Option (Fin k)) :
    localKernel p i i = 1 := by cases i <;> simp [localKernel]

/-- Summing the absolute local kernel entries gives `localRow`. -/
lemma sum_abs_localKernel {p k : ℕ} (hp : 1 < p) (i : Option (Fin k)) :
    (∑ j, |localKernel p i j|) = localRow p k i := by
  have hpR : 0 ≤ (p : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hp.le)
  cases i with
  | none => simp [localKernel, localRow, Fintype.sum_option]
  | some a =>
      simp only [Fintype.sum_option, localKernel, abs_zero, zero_add, apply_ite abs,
        abs_one, abs_div, abs_neg, abs_of_nonneg hpR]
      simpa [localRow, eq_comm, div_eq_mul_inv] using
        sum_one_exception a 1 (1 / ((p : ℝ) - 1))

/-- The product of local Gram kernels over all coordinates. -/
def productKernel {α : Type*} [Fintype α] (size : α → ℕ) {k : ℕ}
    (σ τ : α → Option (Fin k)) : ℝ := ∏ p, localKernel (size p) (σ p) (τ p)

/-- The product Gram kernel is symmetric. -/
lemma productKernel_symm {α : Type*} [Fintype α] (size : α → ℕ) {k : ℕ}
    (σ τ : α → Option (Fin k)) : productKernel size σ τ = productKernel size τ σ := by
  exact Finset.prod_congr rfl fun p _ => localKernel_symm (size p) (σ p) (τ p)

/-- The product Gram kernel has diagonal entries equal to one. -/
lemma productKernel_diag {α : Type*} [Fintype α] (size : α → ℕ) {k : ℕ}
    (σ : α → Option (Fin k)) : productKernel size σ σ = 1 := by
  simp [productKernel, localKernel_diag]

/-- The product of local row sums from the proof of (3.9). -/
theorem sum_abs_productKernel {α : Type*} [Fintype α] [DecidableEq α]
    (size : α → ℕ) (hsize : ∀ p, 1 < size p) {k : ℕ} (σ : α → Option (Fin k)) :
    (∑ τ, |productKernel size σ τ|) = ∏ p, localRow (size p) k (σ p) := by
  simp only [productKernel, Finset.abs_prod]
  rw [← Fintype.prod_sum (fun p (j : Option (Fin k)) =>
    |localKernel (size p) (σ p) j|)]
  simp_rw [sum_abs_localKernel (hsize _)]

/-- Products of local basis functions have Gram kernel `productKernel`. -/
lemma average_productBasis_localBasis {α : Type*} [Fintype α] [DecidableEq α]
    (size : α → ℕ) (hsize : ∀ p, 1 < size p) {k : ℕ}
    (root : (p : α) → Fin k → Fin (size p)) (hroot : ∀ p, Function.Injective (root p))
    (σ τ : α → Option (Fin k)) :
    Finset.expect Finset.univ (fun t => productBasis (fun p => localBasis (root p)) σ t *
      productBasis (fun p => localBasis (root p)) τ t) = productKernel size σ τ := by
  classical
  simp only [productBasis, ← Finset.prod_mul_distrib]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_pi,
    Nat.cast_prod, ← Fintype.prod_sum (fun p t =>
      localBasis (root p) (σ p) t * localBasis (root p) (τ p) t),
    ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun p _ =>
    (Finset.expect_eq_sum_div_card _ _).symm.trans
      (average_localBasis_mul (hsize p) (root p) (hroot p) (σ p) (τ p))

/-- Coordinates assigned to a nonconstant local basis function. -/
def assignmentSupport {α : Type*} [Fintype α] {k : ℕ}
    (σ : α → Option (Fin k)) : Finset α := Finset.univ.filter fun p => (σ p).isSome

/-- The product of coordinate sizes on an assignment's support. -/
def assignmentProduct {α : Type*} [Fintype α] (size : α → ℕ) {k : ℕ}
    (σ : α → Option (Fin k)) : ℕ := ∏ p ∈ assignmentSupport σ, size p

/-- The cutoff controls the row sums uniformly, independently of the
number of auxiliary primes in P. -/
theorem assignment_row_bound {α : Type*} [Fintype α]
    (size : α → ℕ) {k : ℕ} (hk : 1 ≤ k) (σ : α → Option (Fin k))
    {z D : ℝ} (hz : 1 < z) (hsize : ∀ p, z ≤ (size p : ℝ))
    (hcut : (assignmentProduct size σ : ℝ) ≤ D) :
    (∏ p, localRow (size p) k (σ p)) ≤
      Real.exp ((k : ℝ) * Real.log D / ((z - 1) * Real.log z)) := by
  classical
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hz1 : 0 < z - 1 := sub_pos.mpr hz
  have hk1 : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
  have hpos (p : α) : 0 < (size p : ℝ) := hz0.trans_le (hsize p)
  have hlog : ((assignmentSupport σ).card : ℝ) * Real.log z ≤ Real.log D := by
    calc
      _ = ∑ p ∈ assignmentSupport σ, Real.log z := by simp
      _ ≤ ∑ p ∈ assignmentSupport σ, Real.log (size p) :=
        Finset.sum_le_sum fun p _ => Real.log_le_log hz0 (hsize p)
      _ = Real.log (assignmentProduct size σ) := by
        rw [assignmentProduct, Nat.cast_prod, Real.log_prod (fun p _ => (hpos p).ne')]
      _ ≤ Real.log D := Real.log_le_log (by
        rw [assignmentProduct, Nat.cast_prod]
        exact Finset.prod_pos fun p _ => hpos p) hcut
  calc
    (∏ p, localRow (size p) k (σ p)) =
        ∏ p ∈ assignmentSupport σ, (1 + ((k : ℝ) - 1) / ((size p : ℝ) - 1)) := by
      simp only [assignmentSupport, Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro p _
      cases σ p <;> simp [localRow]
    _ ≤ ∏ _ ∈ assignmentSupport σ, Real.exp ((k : ℝ) / (z - 1)) := by
      apply Finset.prod_le_prod₀
      · intro p _
        exact add_nonneg zero_le_one
          (div_nonneg hk1 (hz1.le.trans (sub_le_sub_right (hsize p) 1)))
      · intro p _
        calc
          _ ≤ 1 + (k : ℝ) / (z - 1) := add_le_add (le_refl 1)
            (div_le_div₀ (Nat.cast_nonneg k) (sub_le_self _ zero_le_one) hz1
              (sub_le_sub_right (hsize p) 1))
          _ ≤ Real.exp ((k : ℝ) / (z - 1)) := by
            simpa [add_comm] using Real.add_one_le_exp ((k : ℝ) / (z - 1))
    _ = Real.exp (((assignmentSupport σ).card : ℝ) * ((k : ℝ) / (z - 1))) := by
      simp [Real.exp_nat_mul]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hcount := (le_div_iff₀ (Real.log_pos hz)).mpr hlog
      have hbound := mul_le_mul_of_nonneg_right hcount
        (div_nonneg (Nat.cast_nonneg k) hz1.le)
      calc
        _ ≤ Real.log D / Real.log z * ((k : ℝ) / (z - 1)) := hbound
        _ = _ := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring

/-- The indicator of the residue class `a` modulo `m`. -/
def residueIndicator (m a n : ℕ) : ℝ := if n % m = a then 1 else 0

/-- The error of counting one congruence class is at most one. -/
theorem residue_count_error_le_one {m a : ℕ} (ha : a < m) (T : ℕ) :
    |(∑ n ∈ Finset.range T, residueIndicator m a n) - (T : ℝ) / m| ≤ 1 := by
  have hlo : ((T / m : ℕ) : ℝ) ≤ (T : ℝ) / m := Nat.cast_div_le
  have hhi : (T : ℝ) / m < ((T / m : ℕ) : ℝ) + 1 := by
    simpa only [Nat.floor_div_natCast, Nat.floor_natCast] using Nat.lt_floor_add_one ((T : ℝ) / m)
  have hcount := congrArg (fun n : ℕ => (n : ℝ))
    (Nat.count_modEq_card T (by omega : 0 < m) a)
  simp only [Nat.count_eq_card_filter_range, Nat.ModEq, Nat.mod_eq_of_lt ha,
    Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hcount
  simp only [residueIndicator, Finset.sum_boole]
  rw [hcount]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- A residue class has frequency error at most `1 / T` on an interval of length `T`. -/
lemma residue_average_error {m a T : ℕ} (ha : a < m) (hT : 0 < T) :
    |(∑ n ∈ Finset.range T, residueIndicator m a n) / (T : ℝ) - 1 / (m : ℝ)| ≤
      1 / (T : ℝ) := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have he : (∑ n ∈ Finset.range T, residueIndicator m a n) / (T : ℝ) - 1 / (m : ℝ) =
      ((∑ n ∈ Finset.range T, residueIndicator m a n) - (T : ℝ) / m) / T := by
    field_simp [ne_of_gt hTr]
  rw [he, abs_div, abs_of_pos hTr]
  exact div_le_div_of_nonneg_right (residue_count_error_le_one ha T) hTr.le

/-- A weighted union bound, stated without a probability-space interface. -/
theorem weighted_union_bound {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (w : Ω → ℝ) (event : ι → Ω → Prop) [∀ i, DecidablePred (event i)]
    (hw : ∀ t, 0 ≤ w t) :
    (∑ t, w t * if ∃ i, event i t then 1 else 0) ≤
      ∑ i, ∑ t, w t * if event i t then 1 else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro t _
  by_cases h : ∃ i, event i t
  · obtain ⟨i, hi⟩ := h
    simpa [show ∃ j, event j t from ⟨i, hi⟩, hi] using
      (Finset.single_le_sum (s := Finset.univ)
        (f := fun j => w t * if event j t then 1 else 0)
        (fun j _ => by split_ifs <;> simp [hw]) (Finset.mem_univ i))
  · simp [not_exists.mp h]

/-- Independence of two marked coordinates under a product of normalized masses. -/
theorem sum_pair_marked_product {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Ω] (w : Ω → ℝ) (hw : ∑ d, w d = 1)
    (mark : Ω → Prop) [DecidablePred mark] (i j : ι) (hij : i ≠ j) :
    (∑ r : ι → Ω, (∏ ℓ, w (r ℓ)) * if mark (r i) ∧ mark (r j) then 1 else 0) =
      (∑ d, w d * if mark d then 1 else 0) ^ 2 := by
  classical
  calc
    _ = ∏ ℓ, ∑ d, w d * if (ℓ = i ∨ ℓ = j) → mark d then 1 else 0 := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.prod_mul_distrib, Finset.prod_boole]
      congr 1
      simp only [Finset.mem_univ, forall_true_left, or_imp, forall_and, forall_eq]
    _ = ∏ ℓ ∈ ({i, j} : Finset ι), ∑ d, w d * if mark d then 1 else 0 := by
      rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset ι))]
      · simp [hij, Finset.prod_pair hij]
      · intro ℓ _ hℓ
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hℓ
        simp [hℓ.1, hℓ.2, hw]
    _ = _ := by simp [Finset.prod_pair hij, pow_two]

/-- The collision estimate for independently chosen divisors: a common mark
in two coordinates costs at most the square of its one-coordinate mass. -/
theorem product_collision_bound {α Ω : Type*} [Fintype α] [Fintype Ω]
    (w : Ω → ℝ) (hw : ∀ d, 0 ≤ w d) (hsum : ∑ d, w d = 1)
    (mark : α → Ω → Prop) [∀ p, DecidablePred (mark p)] (k : ℕ) :
    (∑ r : Fin k → Ω, (∏ i, w (r i)) *
      if ∃ p i j, i ≠ j ∧ mark p (r i) ∧ mark p (r j) then 1 else 0) ≤
        (k : ℝ) ^ 2 * ∑ p, (∑ d, w d * if mark p d then 1 else 0) ^ 2 := by
  classical
  have h := weighted_union_bound
    (fun r : Fin k → Ω => ∏ i, w (r i))
    (fun (x : α × Fin k × Fin k) r =>
      x.2.1 ≠ x.2.2 ∧ mark x.1 (r x.2.1) ∧ mark x.1 (r x.2.2))
    (fun r => Finset.prod_nonneg fun i _ => hw (r i))
  calc
    _ ≤ ∑ p, ∑ i : Fin k, ∑ j : Fin k,
        ∑ r : Fin k → Ω, (∏ ℓ, w (r ℓ)) *
          if i ≠ j ∧ mark p (r i) ∧ mark p (r j) then 1 else 0 := by
      simpa only [Prod.exists, Fintype.sum_prod_type] using h
    _ ≤ ∑ p, ∑ _i : Fin k, ∑ _j : Fin k,
        (∑ d, w d * if mark p d then 1 else 0) ^ 2 := by
      apply Finset.sum_le_sum
      intro p _
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i = j
      · simp [hij, sq_nonneg]
      · simpa only [hij, ne_eq, not_false_eq_true, true_and] using
          (sum_pair_marked_product w hsum (mark p) i j hij).le
    _ = _ := by simp [Finset.mul_sum, pow_two, mul_assoc]

/-- Divisors divisible by p are parametrized by the divisors of P/p. -/
theorem sum_divisors_dvd_eq {P p : ℕ} (hP : P ≠ 0) (hp : 0 < p) (hpP : p ∣ P)
    (f : ℕ → ℝ) :
    (∑ d ∈ P.divisors.filter (fun d => p ∣ d), f d) =
      ∑ e ∈ (P / p).divisors, f (p * e) := by
  symm
  refine Finset.sum_bij (fun e _ => p * e) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e he
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr
        ⟨(Nat.dvd_div_iff_mul_dvd hpP).mp (Nat.dvd_of_mem_divisors he), hP⟩,
        dvd_mul_right p e⟩
  · intro e₁ _ e₂ _ h
    exact Nat.mul_left_cancel hp h
  · intro d hd
    obtain ⟨hd, hpd⟩ := Finset.mem_filter.mp hd
    refine ⟨d / p, Nat.mem_divisors.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hpd⟩
    · exact Nat.div_dvd_div hpd (Nat.dvd_of_mem_divisors hd)
    · intro h
      apply hP
      rw [← Nat.mul_div_cancel' hpP, h, mul_zero]

/-- Multiplying a nontrivial divisor by a prime decreases the absolute coefficient. -/
theorem abs_coefficient_mul_le {P p e : ℕ} (hP : 1 < P) (hp : 1 ≤ p) (he : 1 < e) :
    |coefficient P (p * e)| ≤ |coefficient P e| := by
  have hpe : e ≤ p * e := by simpa using Nat.mul_le_mul_right e hp
  have hpe1 : 1 < p * e := he.trans_le hpe
  rw [abs_of_neg (coefficient_neg hP hpe1), abs_of_neg (coefficient_neg hP he)]
  simp only [coefficient, ite_eq_right (ne_of_gt hpe1), ite_eq_right (ne_of_gt he),
    neg_div, neg_neg]
  apply one_div_le_one_div_of_le
  · exact mul_pos (normalizer_pos hP) (Real.log_pos (by exact_mod_cast he))
  · exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (zero_lt_one.trans he))
        (by exact_mod_cast hpe)) (normalizer_pos hP).le

/-- The absolute coefficient moment at exponent zero equals one. -/
lemma coefficientAbsMoment_zero {P : ℕ} (hP : 1 < P) : coefficientAbsMoment P 0 = 1 := by
  have h := partial_cancellation hP {1}
    (by simpa using Nat.one_mem_divisors.mpr (by omega : P ≠ 0)) (by simp)
  simpa [coefficientAbsMoment, coefficient, Finset.sdiff_singleton_eq_erase] using h.symm

/-- The sum of absolute coefficients divided by totients equals two. -/
lemma sum_abs_coefficient_div_totient {P : ℕ} (hP : 1 < P) :
    (∑ d ∈ P.divisors, |coefficient P d| / d.totient) = 2 := by
  rw [← Finset.sum_erase_add _ _ (Nat.one_mem_divisors.mpr (by omega : P ≠ 0))]
  have h := coefficientAbsMoment_zero hP
  simp only [coefficientAbsMoment, Real.rpow_zero, mul_one] at h
  rw [h]
  norm_num [coefficient]

/-- The incidence bound (3.7), with an explicit constant once |a(p)| ≤ 1. -/
theorem coefficient_prime_incidence {P p : ℕ} (hP : 1 < P) (hsq : Squarefree P)
    (hp : p.Prime) (hpP : p ∣ P) (hcoeff : |coefficient P p| ≤ 1) :
    (∑ d ∈ P.divisors.filter (fun d => p ∣ d), |coefficient P d| / d.totient) ≤
      4 / (p : ℝ) := by
  have hP0 : P ≠ 0 := by omega
  have hpR : 0 < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  rw [sum_divisors_dvd_eq hP0 hp.pos hpP]
  calc
    _ ≤ ∑ e ∈ (P / p).divisors,
        (|coefficient P e| / e.totient) / ((p : ℝ) - 1) := by
      apply Finset.sum_le_sum
      intro e he
      have hcop : p.Coprime e := by
        apply hp.coprime_iff_not_dvd.mpr
        intro hpe
        have hpeP := (Nat.dvd_div_iff_mul_dvd hpP).mp (Nat.dvd_of_mem_divisors he)
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p ((mul_dvd_mul_left p hpe).trans hpeP)))
      have hcoeff' : |coefficient P (p * e)| ≤ |coefficient P e| := by
        by_cases he1 : e = 1
        · simpa [he1, coefficient] using hcoeff
        · exact abs_coefficient_mul_le hP hp.one_le
            (by have := Nat.pos_of_mem_divisors he; omega)
      rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul,
        Nat.cast_sub hp.one_le, Nat.cast_one]
      calc
        _ ≤ |coefficient P e| / (((p : ℝ) - 1) * e.totient) :=
          div_le_div_of_nonneg_right hcoeff' (mul_nonneg hpR.le (Nat.cast_nonneg _))
        _ = _ := by rw [mul_comm, div_mul_eq_div_div]
    _ = (∑ e ∈ (P / p).divisors, |coefficient P e| / e.totient) /
        ((p : ℝ) - 1) := by rw [Finset.sum_div]
    _ ≤ 2 / ((p : ℝ) - 1) := by
      apply div_le_div_of_nonneg_right _ hpR.le
      calc
        _ ≤ ∑ e ∈ P.divisors, |coefficient P e| / e.totient :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Nat.divisors_subset_of_dvd hP0 (Nat.div_dvd_of_dvd hpP))
            (fun _ _ _ => by positivity)
        _ = 2 := sum_abs_coefficient_div_totient hP
    _ ≤ 4 / (p : ℝ) := by
      apply (div_le_div_iff₀ hpR (by exact_mod_cast hp.pos)).mpr
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      linarith

/-- The logarithms of distinct prime divisors sum to at most `log n`. -/
lemma sum_log_prime_divisors_le_log {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    (∑ p ∈ N.primesLE, if p ∣ n then Real.log p else 0) ≤ Real.log n := by
  have hfilter : N.primesLE.filter (fun p => p ∣ n) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.2, h.2, hn.ne'⟩,
      fun h => ⟨⟨(Nat.le_of_dvd hn h.2.1).trans hnN, h.1⟩, h.2.1⟩⟩
  rw [← Finset.sum_filter, hfilter, ← Real.log_prod (fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)]
  apply Real.log_le_log
  · exact Finset.prod_pos fun p hp =>
      Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos
  · rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

/-- An elementary upper bound for the logarithmically weighted prime harmonic sum. -/
theorem sum_prime_log_div_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ N.primesLE, Real.log p / p) ≤ Real.log N + Real.log 4 := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcount (p : ℕ) (_hp : p ∈ N.primesLE) :
      (N : ℝ) / p - 1 ≤ (N / p : ℕ) := by
    simpa only [Nat.floor_div_natCast, Nat.floor_natCast] using
      (Nat.sub_one_lt_floor ((N : ℝ) / p)).le
  have hsum : (∑ p ∈ N.primesLE, ((N / p : ℕ) : ℝ) * Real.log p) ≤
      (N : ℝ) * Real.log N := by
    calc
      _ = ∑ p ∈ N.primesLE, ∑ n ∈ Finset.range N,
          if p ∣ n + 1 then Real.log p else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← Nat.card_multiples N p, ← Finset.sum_boole]
        simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
      _ = ∑ n ∈ Finset.range N, ∑ p ∈ N.primesLE,
          if p ∣ n + 1 then Real.log p else 0 := Finset.sum_comm
      _ ≤ ∑ n ∈ Finset.range N, Real.log N := by
        apply Finset.sum_le_sum
        intro n hn
        have hnN : n + 1 ≤ N := by simpa using Finset.mem_range.mp hn
        exact (sum_log_prime_divisors_le_log (by omega : 0 < n + 1) hnN).trans
          (Real.log_le_log (by positivity) (by exact_mod_cast hnN))
      _ = (N : ℝ) * Real.log N := by simp
  have hlower : (N : ℝ) * (∑ p ∈ N.primesLE, Real.log p / p) -
      Chebyshev.theta N ≤ (N : ℝ) * Real.log N := by
    apply le_trans _ hsum
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have h := mul_le_mul_of_nonneg_right (hcount p hp)
      (Nat.mem_primesLE.mp hp).2.log_pos.le
    calc
      (N : ℝ) * (Real.log p / p) - Real.log p =
        ((N : ℝ) / p - 1) * Real.log p := by ring
      _ ≤ _ := h
  have htheta := Chebyshev.theta_le_log4_mul_x hNr.le
  apply (mul_le_mul_iff_right₀ hNr).mp
  nlinarith

/-- The finite Euler product over primes at most N. -/
def eulerProduct (N : ℕ) (σ : ℝ) : ℝ :=
  ∏ p ∈ N.primesLE, (1 - (p : ℝ) ^ (-σ))⁻¹

/-- The multiplicative weight `n ↦ n ^ (-σ)`. -/
def natPowerHom (σ : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-σ)
  map_one' := by simp
  map_mul' a b := by
    simp only [Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The weighted sum over smooth numbers is bounded by the finite Euler product. -/
lemma sum_smooth_le_eulerProduct {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n ∈ (N + 1).smoothNumbers) :
    (∑ n ∈ S, (n : ℝ) ^ (-σ)) ≤ eulerProduct N σ := by
  classical
  have hprime {p : ℕ} (hp : p.Prime) : ‖natPowerHom σ p‖ < 1 := by
    change ‖(p : ℝ) ^ (-σ)‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hσ)
  have hsum :=
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := natPowerHom σ) hprime (N + 1)).2
  rw [← Finset.sum_subtype_of_mem _ hS]
  exact sum_le_hasSum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hsum

/-- The lower half of the weak Mertens product estimate. -/
theorem log_le_eulerProduct_one (N : ℕ) : Real.log N ≤ eulerProduct N 1 := by
  have h := sum_smooth_le_eulerProduct (N := N) (by norm_num : (0 : ℝ) < 1)
    (Finset.Icc 1 N) (fun n hn => Nat.mem_smoothNumbers_of_lt
      (by have := Finset.mem_Icc.mp hn; omega)
      (by have := Finset.mem_Icc.mp hn; omega))
  have hlog := log_le_harmonic_floor (N : ℝ) (Nat.cast_nonneg _)
  rw [Nat.floor_natCast, harmonic_eq_sum_Icc] at hlog
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hlog
  simp only [Real.rpow_neg_one] at h
  exact hlog.trans h

/-- The elementary zeta-function bound obtained by integrating t^(-σ). -/
theorem tsum_succ_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hexp : -σ < -1 := neg_lt_neg hσ
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Ici 1) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by linarith)
  have htail := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ (-σ)) 1
    (by simpa using hanti)
    (integrableOn_Ioi_rpow_of_lt hexp (by norm_num))
    (fun x hx => by
      change (1 : ℝ) < x at hx
      exact Real.rpow_nonneg (by linarith) _)
  rw [integral_Ioi_rpow_of_lt hexp (by norm_num), Nat.cast_one, Real.one_rpow,
    show -σ + 1 = -(σ - 1) by ring, neg_div_neg_eq] at htail
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-σ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hexp)
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, Real.one_rpow]
  apply add_le_add le_rfl
  simpa only [Nat.cast_add, Nat.cast_one] using htail

/-- For `σ > 1`, the finite Euler product is at most `1 + 1 / (σ - 1)`. -/
lemma eulerProduct_le_zeta_bound {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    eulerProduct N σ ≤ 1 + 1 / (σ - 1) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have ht := Summable.tsum_subtype_le (fun n : ℕ => (n : ℝ) ^ (-σ))
    ((N + 1).smoothNumbers) (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _) hs
  have hseries := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := natPowerHom σ) (fun {p} hp => by
      change ‖(p : ℝ) ^ (-σ)‖ < 1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
        (by linarith)) (N + 1)).2
  change HasSum (fun n : (N + 1).smoothNumbers => (n.val : ℝ) ^ (-σ))
    (eulerProduct N σ) at hseries
  rw [hseries.tsum_eq] at ht
  rw [hs.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow (by linarith : -σ ≠ 0), zero_add] at ht
  simp only [Nat.cast_add, Nat.cast_one] at ht
  exact ht.trans (tsum_succ_rpow_le hσ)

/-- Compare an Euler factor at exponent one with its shift by `r`. -/
lemma euler_factor_comparison {p r : ℝ} (hp : 2 ≤ p) (hr : 0 ≤ r) :
    (1 - p ^ (-(1 : ℝ)))⁻¹ ≤
      (1 - p ^ (-(1 + r)))⁻¹ * Real.exp (2 * r * Real.log p / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp
  have hden : 0 < 1 - p ^ (-(1 + r)) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
  have hpm : 0 < p - 1 := sub_pos.mpr hp1
  have hlog : 0 ≤ r * Real.log p := mul_nonneg hr (Real.log_pos hp1).le
  have hpow : 1 - p ^ (-r) ≤ r * Real.log p := by
    rw [Real.rpow_def_of_pos hp0]
    have h := Real.add_one_le_exp (Real.log p * -r)
    nlinarith
  rw [Real.rpow_neg_one, ← div_eq_inv_mul]
  apply (le_div_iff₀ hden).mpr
  rw [← div_eq_inv_mul]
  calc
    (1 - p ^ (-(1 + r))) / (1 - p⁻¹) =
        1 + (1 - p ^ (-r)) / (p - 1) := by
      rw [neg_add, Real.rpow_add hp0, Real.rpow_neg_one]
      field_simp
      ring
    _ ≤ 1 + (r * Real.log p) / (p - 1) := by
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hpow hpm.le)
    _ ≤ 1 + 2 * r * Real.log p / p := by
      apply add_le_add le_rfl
      apply (div_le_div_iff₀ hpm hp0).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) hlog]
    _ ≤ Real.exp (2 * r * Real.log p / p) := by
      simpa [add_comm] using Real.add_one_le_exp (2 * r * Real.log p / p)

/-- Moving the Euler product to the right of its pole has bounded cost. -/
theorem eulerProduct_comparison (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    eulerProduct N 1 ≤ eulerProduct N (1 + r) *
      Real.exp (2 * r * ∑ p ∈ N.primesLE, Real.log p / p) := by
  unfold eulerProduct
  calc
    _ ≤ ∏ p ∈ N.primesLE,
        (1 - (p : ℝ) ^ (-(1 + r)))⁻¹ * Real.exp (2 * r * Real.log p / p) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        apply inv_nonneg.mpr
        apply sub_nonneg.mpr
        exact (Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt)
          (by norm_num : -(1 : ℝ) < 0)).le
      · intro p hp
        exact euler_factor_comparison
          (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le) hr
    _ = _ := by
      simp_rw [mul_div_assoc]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]

/-- An explicit weak Mertens upper bound, sufficient throughout the proof. -/
theorem eulerProduct_one_le {N : ℕ} (hN : 2 ≤ N) :
    eulerProduct N 1 ≤ Real.exp 6 * (1 + Real.log N) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog4 : Real.log 4 ≤ 2 * Real.log N := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by norm_num : (0 : ℝ) < 4)
        (show (4 : ℝ) ≤ (N : ℝ) ^ 2 by nlinarith)
  have hsum : (∑ p ∈ N.primesLE, Real.log p / p) ≤ 3 * Real.log N := by
    linarith [sum_prime_log_div_le (by omega : 1 ≤ N)]
  have hcost : 2 * (Real.log N)⁻¹ * (∑ p ∈ N.primesLE, Real.log p / p) ≤ 6 := by
    calc
      _ ≤ 2 * (Real.log N)⁻¹ * (3 * Real.log N) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 6 := by field_simp; norm_num
  have hzeta : eulerProduct N (1 + (Real.log N)⁻¹) ≤ 1 + Real.log N := by
    simpa using eulerProduct_le_zeta_bound
      (lt_add_of_pos_right 1 (inv_pos.mpr hlog)) N
  calc
    _ ≤ eulerProduct N (1 + (Real.log N)⁻¹) *
        Real.exp (2 * (Real.log N)⁻¹ * ∑ p ∈ N.primesLE, Real.log p / p) :=
      eulerProduct_comparison N (inv_nonneg.mpr hlog.le)
    _ ≤ (1 + Real.log N) * Real.exp 6 :=
      mul_le_mul hzeta (Real.exp_le_exp.mpr hcost) (Real.exp_nonneg _) (by positivity)
    _ = _ := mul_comm _ _

/-- The power moment of divisors weighted by reciprocal totients. -/
def divisorEulerMoment (P : ℕ) (γ : ℝ) : ℝ :=
  ∑ d ∈ P.divisors, (d : ℝ) ^ γ / d.totient

/-- Factor the divisor Euler moment of a product of distinct primes. -/
lemma divisorEulerMoment_primeProduct (ps : Finset ℕ) (hps : ∀ p ∈ ps, p.Prime) (γ : ℝ) :
    divisorEulerMoment (∏ p ∈ ps, p) γ =
      ∏ p ∈ ps, (1 + (p : ℝ) ^ γ / ((p : ℝ) - 1)) := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun n => (n : ℝ) ^ γ / n.totient, by simp⟩
  have hf : f.IsMultiplicative := by
    constructor
    · simp [f]
    · intro a b hab
      change ((a * b : ℕ) : ℝ) ^ γ / ((a * b).totient : ℝ) =
        ((a : ℝ) ^ γ / a.totient) * ((b : ℝ) ^ γ / b.totient)
      rw [Nat.totient_mul hab, Nat.cast_mul, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact (div_mul_div_comm _ _ _ _).symm
  have hsq : Squarefree (∏ p ∈ ps, p) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hps p hp) (hps q hq)).mpr hpq))
      (fun p hp => (hps p hp).squarefree)
  have h := hf.prodPrimeFactors_one_add_of_squarefree hsq
  rw [Nat.primeFactors_prod hps] at h
  calc
    _ = ∏ p ∈ ps, (1 + f p) := h.symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      change 1 + (p : ℝ) ^ γ / p.totient = _
      rw [Nat.totient_prime (hps p hp), Nat.cast_sub (hps p hp).one_le, Nat.cast_one]

/-- The finite Euler product is positive at every positive exponent. -/
lemma eulerProduct_pos (N : ℕ) {σ : ℝ} (hσ : 0 < σ) : 0 < eulerProduct N σ := by
  apply Finset.prod_pos
  intro p hp
  exact inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt) (by linarith)))

/-- The finite Euler product decreases as its positive exponent increases. -/
lemma eulerProduct_antitone (N : ℕ) {σ τ : ℝ} (hσ : 0 < σ) (hστ : σ ≤ τ) :
    eulerProduct N τ ≤ eulerProduct N σ := by
  apply Finset.prod_le_prod₀
  · intro p hp
    exact inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt) (by linarith)).le)
  · intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    have hden : 0 < 1 - (p : ℝ) ^ (-σ) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
    rw [← one_div, ← one_div]
    apply one_div_le_one_div_of_le hden
    have h := Real.rpow_le_rpow_of_exponent_le hp1.le (show -τ ≤ -σ by linarith)
    linarith

/-- Primes in the interval `(Z, Y]`. -/
def auxiliaryPrimes (Z Y : ℕ) : Finset ℕ := Y.primesLE \ Z.primesLE

/-- The product of primes in the interval `(Z, Y]`. -/
def auxiliaryProduct (Z Y : ℕ) : ℕ := ∏ p ∈ auxiliaryPrimes Z Y, p

/-- Every auxiliary prime is prime. -/
lemma auxiliaryPrimes_prime {Z Y p : ℕ} (hp : p ∈ auxiliaryPrimes Z Y) : p.Prime :=
  (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2

/-- Membership in the auxiliary primes means primality and `Z < p ≤ Y`. -/
lemma mem_auxiliaryPrimes {Z Y p : ℕ} :
    p ∈ auxiliaryPrimes Z Y ↔ p.Prime ∧ Z < p ∧ p ≤ Y := by
  simp only [auxiliaryPrimes, Finset.mem_sdiff, Nat.mem_primesLE, not_and_or, not_le]
  tauto

/-- The auxiliary prime product is squarefree. -/
lemma auxiliaryProduct_squarefree (Z Y : ℕ) : Squarefree (auxiliaryProduct Z Y) := by
  exact Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (auxiliaryPrimes_prime hp) (auxiliaryPrimes_prime hq)).mpr hpq))
    (fun p hp => (auxiliaryPrimes_prime hp).squarefree)

/-- The auxiliary prime product is positive. -/
lemma auxiliaryProduct_pos (Z Y : ℕ) : 0 < auxiliaryProduct Z Y :=
  Finset.prod_pos (fun _ hp => (auxiliaryPrimes_prime hp).pos)

/-- Split the Euler product at the lower cutoff `Z`. -/
lemma auxiliary_euler_factorization {Z Y : ℕ} (hZY : Z ≤ Y) (σ : ℝ) :
    (∏ p ∈ auxiliaryPrimes Z Y, (1 - (p : ℝ) ^ (-σ))⁻¹) * eulerProduct Z σ =
      eulerProduct Y σ := Finset.prod_sdiff (Nat.primesLE_mono hZY)

/-- A squarefree Euler factor dominates the corresponding shifted geometric factor. -/
lemma squarefree_euler_factor_ge {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    (1 - p ^ (-(1 + t)))⁻¹ ≤ 1 + p ^ (-t) / (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpow : p ^ (-t) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos ht)
  have hden : 0 < 1 - p ^ (-(1 + t)) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith))
  rw [← one_div, div_le_iff₀ hden, neg_add, Real.rpow_add hp0, Real.rpow_neg_one]
  have hpm : 0 < p - 1 := sub_pos.mpr hp
  field_simp
  nlinarith [mul_nonneg (Real.rpow_nonneg hp0.le (-t)) (sub_nonneg.mpr hpow.le)]

/-- A lower bound for the squarefree-divisor Euler product by a usual Euler product. -/
theorem divisorEulerMoment_ge_eulerProduct {Z Y : ℕ} (hZY : Z ≤ Y) {t : ℝ} (ht : 0 < t) :
    eulerProduct Y (1 + t) ≤
      divisorEulerMoment (auxiliaryProduct Z Y) (-t) * eulerProduct Z (1 + t) := by
  classical
  rw [← auxiliary_euler_factorization hZY (1 + t)]
  apply mul_le_mul_of_nonneg_right _ (eulerProduct_pos Z (by linarith)).le
  rw [auxiliaryProduct, divisorEulerMoment_primeProduct _
    (fun _ hp => auxiliaryPrimes_prime hp)]
  apply Finset.prod_le_prod₀
  · intro p hp
    exact (inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (auxiliaryPrimes_prime hp).one_lt) (by linarith)))).le
  · intro p hp
    exact squarefree_euler_factor_ge
      (by exact_mod_cast (auxiliaryPrimes_prime hp).one_lt) ht

/-- Bound the Euler product below by an integral of a negative power. -/
lemma eulerProduct_ge_power_integral (Y : ℕ) {t : ℝ} (ht : 0 < t) :
    (1 - ((Y : ℝ) + 1) ^ (-t)) / t ≤ eulerProduct Y (1 + t) := by
  calc
    _ = ∫ x : ℝ in 1..(Y : ℝ) + 1, x ^ (-(1 + t)) := by
      rw [integral_rpow (Or.inr ⟨by linarith, ?_⟩)]
      · rw [show -(1 + t) + 1 = -t by ring, Real.one_rpow]
        ring
      · rw [Set.uIcc_of_le (le_add_of_nonneg_left (Nat.cast_nonneg Y))]
        norm_num
    _ ≤ ∑ n ∈ Finset.Ico 1 (Y + 1), (n : ℝ) ^ (-(1 + t)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        AntitoneOn.integral_le_sum_Ico (a := 1) (b := Y + 1)
          (f := fun x : ℝ => x ^ (-(1 + t))) (by omega) (by
            intro x hx y _ hxy
            exact Real.rpow_le_rpow_of_nonpos
              (lt_of_lt_of_le (by norm_num) hx.1) hxy (by linarith))
    _ ≤ _ := sum_smooth_le_eulerProduct (by linarith)
      (Finset.Ico 1 (Y + 1)) (fun n hn => Nat.mem_smoothNumbers_of_lt
        (by have := Finset.mem_Ico.mp hn; omega) (Finset.mem_Ico.mp hn).2)

/-- The Euler product at `1 + t` is at least `1 / (2 * t)` when `t * log (Y + 1) ≥ 1`. -/
lemma eulerProduct_ge_one_div_two_mul (Y : ℕ) {t : ℝ} (ht : 0 < t)
    (hscale : 1 ≤ t * Real.log ((Y : ℝ) + 1)) :
    1 / (2 * t) ≤ eulerProduct Y (1 + t) := by
  have hpow : ((Y : ℝ) + 1) ^ (-t) ≤ 1 / 2 := by
    rw [Real.rpow_def_of_pos (by positivity),
      show Real.log ((Y : ℝ) + 1) * -t = -(t * Real.log ((Y : ℝ) + 1)) by ring,
      Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (by linarith [Real.add_one_le_exp (t * Real.log ((Y : ℝ) + 1))])
  calc
    1 / (2 * t) = (1 / 2) / t := by ring
    _ ≤ (1 - ((Y : ℝ) + 1) ^ (-t)) / t :=
      div_le_div_of_nonneg_right (by linarith) ht.le
    _ ≤ eulerProduct Y (1 + t) := eulerProduct_ge_power_integral Y ht

/-- The divisor Euler moment is nonnegative. -/
lemma divisorEulerMoment_nonneg (P : ℕ) (γ : ℝ) : 0 ≤ divisorEulerMoment P γ :=
  Finset.sum_nonneg (fun _d _ => div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Nat.cast_nonneg _))

/-- The lower bound whose integral supplies a positive normalization B. -/
theorem divisorEulerMoment_lower {Z Y : ℕ} (hZY : Z ≤ Y) {t A : ℝ}
    (ht : 0 < t) (hA : 0 < A) (hZA : eulerProduct Z 1 ≤ A)
    (hscale : 1 ≤ t * Real.log ((Y : ℝ) + 1)) :
    1 / (2 * t * A) ≤ divisorEulerMoment (auxiliaryProduct Z Y) (-t) := by
  have hZ := (eulerProduct_antitone Z (by norm_num : (0 : ℝ) < 1)
    (by linarith : 1 ≤ 1 + t)).trans hZA
  have h := (eulerProduct_ge_one_div_two_mul Y ht hscale).trans
    ((divisorEulerMoment_ge_eulerProduct hZY ht).trans
      (mul_le_mul_of_nonneg_left hZ (divisorEulerMoment_nonneg _ _)))
  calc
    1 / (2 * t * A) = (1 / (2 * t)) / A := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ divisorEulerMoment (auxiliaryProduct Z Y) (-t) := (div_le_iff₀ hA).mpr h

/-- The negatively tilted divisor Euler moment is continuous. -/
lemma continuous_divisorEulerMoment (P : ℕ) :
    Continuous (fun t : ℝ => divisorEulerMoment P (-t)) := by
  unfold divisorEulerMoment
  apply continuous_finsetSum
  intro d hd
  have hdpos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
  simp only [Real.rpow_def_of_pos hdpos]
  fun_prop

/-- An exponential decay integral starting at a nonnegative point is at most `1 / L`. -/
lemma integral_exp_decay_le {L a : ℝ} (hL : 0 < L) (ha : 0 ≤ a) (b : ℝ) :
    (∫ t : ℝ in a..b, Real.exp (-L * t)) ≤ 1 / L := by
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hL.ne'),
    integral_exp, smul_eq_mul, inv_neg, neg_mul, ← mul_neg, neg_sub, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right
    ((sub_le_self _ (Real.exp_nonneg _)).trans
      (Real.exp_le_one_iff.mpr (by nlinarith))) hL.le

/-- The normalizer dominates every positive-half-line integral of U_(-t)-1. -/
theorem normalizer_integral_le {P : ℕ} (hP : P ≠ 0) {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    (∫ t : ℝ in a..b, divisorEulerMoment P (-t) - 1) ≤ normalizer P := by
  have hsum (t : ℝ) : divisorEulerMoment P (-t) - 1 =
      ∑ d ∈ P.divisors.erase 1, (d : ℝ) ^ (-t) / d.totient := by
    rw [divisorEulerMoment,
      ← Finset.sum_erase_add _ _ (Nat.one_mem_divisors.mpr hP)]
    simp
  simp_rw [hsum]
  rw [intervalIntegral.integral_finsetSum]
  · unfold normalizer
    apply Finset.sum_le_sum
    intro d hd
    have hd1 : (1 : ℝ) < d := by
      exact_mod_cast one_lt_of_mem_divisors_erase_one hd
    have hlog : 0 < Real.log d := Real.log_pos hd1
    simp_rw [Real.rpow_def_of_pos (zero_lt_one.trans hd1), mul_neg,
      ← neg_mul]
    rw [intervalIntegral.integral_div]
    calc
      (∫ t : ℝ in a..b, Real.exp (-Real.log d * t)) / (d.totient : ℝ) ≤
          (1 / Real.log d) / (d.totient : ℝ) :=
        div_le_div_of_nonneg_right (integral_exp_decay_le hlog ha b) (Nat.cast_nonneg _)
      _ = 1 / ((d.totient : ℝ) * Real.log d) := by ring
  · intro d hd
    have hdpos : 0 < (d : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd))
    apply Continuous.intervalIntegrable
    simp_rw [Real.rpow_def_of_pos hdpos]
    fun_prop

/-- Integrating the lower Euler-product bound gives a completely finite
lower bound for B; no sieve asymptotic is assumed. -/
theorem normalizer_lower_integral {Z Y : ℕ} (hZY : Z ≤ Y) {A a b : ℝ}
    (hA : 0 < A) (ha : 0 < a) (hab : a ≤ b) (hZA : eulerProduct Z 1 ≤ A)
    (hscale : 1 ≤ a * Real.log ((Y : ℝ) + 1)) :
    (Real.log b - Real.log a) / (2 * A) - (b - a) ≤ normalizer (auxiliaryProduct Z Y) := by
  have hpos : ∀ t ∈ Set.uIcc a b, 0 < t := by
    rw [Set.uIcc_of_le hab]
    exact fun t ht => ha.trans_le ht.1
  have hinv : IntervalIntegrable (fun t : ℝ => 1 / t) MeasureTheory.volume a b :=
    (continuousOn_const.div continuousOn_id (fun t ht => (hpos t ht).ne')).intervalIntegrable
  calc
    _ = ∫ t : ℝ in a..b, (1 / t) / (2 * A) - 1 := by
      rw [intervalIntegral.integral_sub (hinv.div_const _) intervalIntegrable_const,
        intervalIntegral.integral_div, integral_one_div (by
          intro ht
          exact (hpos 0 ht).false),
        Real.log_div (ha.trans_le hab).ne' ha.ne']
      simp
    _ ≤ ∫ t : ℝ in a..b, divisorEulerMoment (auxiliaryProduct Z Y) (-t) - 1 := by
      apply intervalIntegral.integral_mono_on hab
        ((hinv.div_const _).sub intervalIntegrable_const)
        (((continuous_divisorEulerMoment _).sub continuous_const).intervalIntegrable a b)
      intro t ht
      have htpos := ha.trans_le ht.1
      have htscale : 1 ≤ t * Real.log ((Y : ℝ) + 1) :=
        hscale.trans (mul_le_mul_of_nonneg_right ht.1
          (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg Y))))
      calc
        (1 / t) / (2 * A) - 1 = 1 / (2 * t * A) - 1 := by ring
        _ ≤ _ := sub_le_sub_right (divisorEulerMoment_lower hZY htpos hA hZA htscale) 1
    _ ≤ normalizer (auxiliaryProduct Z Y) :=
      normalizer_integral_le (auxiliaryProduct_pos Z Y).ne' ha.le b

/-- A logarithmic lower bound for the auxiliary normalizer. -/
lemma normalizer_lower_bound {Z Y : ℕ} (hZY : Z ≤ Y) {A : ℝ}
    (hA : 0 < A) (hZA : eulerProduct Z 1 ≤ A)
    (hAY : A ≤ Real.log ((Y : ℝ) + 1)) :
    Real.log (Real.log ((Y : ℝ) + 1)) - Real.log A - 2 ≤
      2 * A * normalizer (auxiliaryProduct Z Y) := by
  have hlog : 0 < Real.log ((Y : ℝ) + 1) := hA.trans_le hAY
  have h := normalizer_lower_integral hZY hA (one_div_pos.mpr hlog)
    (one_div_le_one_div_of_le hA hAY) hZA
    (by rw [one_div_mul_cancel hlog.ne'])
  simp only [one_div, Real.log_inv] at h
  have hmul := (div_le_iff₀ (show 0 < 2 * A by positivity)).mp
    (sub_le_iff_le_add.mp h)
  nlinarith [mul_inv_cancel₀ hA.ne',
    mul_nonneg hA.le (inv_nonneg.mpr hlog.le)]

end
end LongGapsBetweenPrimes



namespace P1059Research

open Finset Real

noncomputable def primeEulerMoment (P : Finset ℕ) (γ : ℝ) : ℝ :=
  ∏ q ∈ P, (1 + exp (γ * log q) / ((q : ℝ) - 2))

private theorem exp_sub_one_bound (u : ℝ) : exp u - 1 ≤ u * exp u := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-u)) (exp_pos u).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  linarith

theorem primeEulerMoment_le (P : Finset ℕ) (γ : ℝ)
    (hP : ∀ q ∈ P, 4 ≤ q) (hγ : 0 ≤ γ) (hscale : ∀ q ∈ P, γ * log q ≤ 1) :
    primeEulerMoment P γ ≤ primeEulerMoment P 0 *
      exp (2 * exp 1 * γ * ∑ q ∈ P, log q / (q : ℝ)) := by
  unfold primeEulerMoment
  simp only [zero_mul, exp_zero]
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro q hq
    have hqR : (4 : ℝ) ≤ q := by exact_mod_cast hP q hq
    have hqden : (0 : ℝ) < q - 2 := by linarith
    positivity
  · intro q hq
    have hqR : (4 : ℝ) ≤ q := by exact_mod_cast hP q hq
    have hq0 : 0 < (q : ℝ) := by linarith
    have hq1 : 0 < (q : ℝ) - 1 := by linarith
    have hq2 : 0 < (q : ℝ) - 2 := by linarith
    have hqHalf : (q : ℝ) / 2 ≤ q - 1 := by linarith
    have hlog : 0 ≤ log q := log_nonneg (by linarith)
    have hγlog : 0 ≤ γ * log q := mul_nonneg hγ hlog
    have hfactor : 1 + exp (γ * log q) / ((q : ℝ) - 2) =
        (1 + 1 / ((q : ℝ) - 2)) * (1 + (exp (γ * log q) - 1) / ((q : ℝ) - 1)) := by
      field_simp [hq1.ne', hq2.ne']
      ring
    rw [hfactor]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ 1 + γ * log q * exp (γ * log q) / ((q : ℝ) - 1) := by
        exact add_le_add_right (div_le_div_of_nonneg_right (exp_sub_one_bound _) hq1.le) _
      _ ≤ 1 + γ * log q * exp 1 / ((q : ℝ) / 2) := by
        apply add_le_add_right
        refine (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hscale q hq)) hγlog) hq1.le).trans ?_
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hqHalf
      _ = 1 + 2 * exp 1 * γ * (log q / (q : ℝ)) := by ring
      _ ≤ _ := by simpa [add_comm] using add_one_le_exp (2 * exp 1 * γ * (log q / (q : ℝ)))

noncomputable def eulerCorrection : ℝ :=
  2 * ∑' n : ℕ, 1 / (n : ℝ) ^ 2

theorem primeEulerMoment_zero_le (P : Finset ℕ) (hP : ∀ q ∈ P, 4 ≤ q) :
    primeEulerMoment P 0 ≤ exp eulerCorrection *
      ∏ q ∈ P, (1 - (1 : ℝ) / q)⁻¹ := by
  let u : ℕ → ℝ := fun q => 1 / ((q : ℝ) * ((q : ℝ) - 2))
  have hsum : ∑ q ∈ P, u q ≤ eulerCorrection := by
    have hs : Summable (fun q : ℕ => 1 / (q : ℝ) ^ 2) :=
      summable_one_div_nat_pow.mpr (by norm_num)
    calc
      ∑ q ∈ P, u q ≤ ∑ q ∈ P, 2 * (1 / (q : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqR : (4 : ℝ) ≤ q := by exact_mod_cast hP q hq
        have hq : 0 < (q : ℝ) := by linarith
        have hq₂ : 0 < (q : ℝ) - 2 := by linarith
        have hqHalf : (q : ℝ) / 2 ≤ (q : ℝ) - 2 := by linarith
        calc
          u q ≤ 1 / ((q : ℝ) * ((q : ℝ) / 2)) :=
            one_div_le_one_div_of_le (by positivity)
              (mul_le_mul_of_nonneg_left hqHalf hq.le)
          _ = _ := by ring
      _ = 2 * ∑ q ∈ P, 1 / (q : ℝ) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ eulerCorrection := mul_le_mul_of_nonneg_left
        (hs.sum_le_tsum P (fun _ _ => by positivity)) (by norm_num)
  have hFactor (q : ℕ) (hq : q ∈ P) :
      1 + 1 / ((q : ℝ) - 2) = (1 - (1 : ℝ) / q)⁻¹ * (1 + u q) := by
    have hqR : (4 : ℝ) ≤ q := by exact_mod_cast hP q hq
    have hq : 0 < (q : ℝ) := by linarith
    have hq₁ : 0 < (q : ℝ) - 1 := by linarith
    have hq₂ : 0 < (q : ℝ) - 2 := by linarith
    have hq₃ : 0 < 1 - (1 : ℝ) / q :=
      sub_pos.mpr ((div_lt_iff₀ hq).mpr (by linarith))
    unfold u
    field_simp [hq.ne', hq₁.ne', hq₂.ne', hq₃.ne']; ring
  have hProd : (∏ q ∈ P, (1 - (1 : ℝ) / q)⁻¹) ≥ 0 := by
    apply Finset.prod_nonneg
    intro q hq
    have hqR : (4 : ℝ) ≤ q := by exact_mod_cast hP q hq
    have hq : 0 < (q : ℝ) := by linarith
    apply inv_nonneg.mpr
    exact sub_nonneg.mpr ((div_le_iff₀ hq).mpr (by linarith))
  unfold primeEulerMoment
  simp only [zero_mul, exp_zero]
  rw [Finset.prod_congr rfl hFactor, Finset.prod_mul_distrib, mul_comm (exp eulerCorrection)]
  apply mul_le_mul_of_nonneg_left _ hProd
  calc
    (∏ q ∈ P, (1 + u q)) ≤ ∏ q ∈ P, exp (u q) := by
      apply Finset.prod_le_prod₀
      · intro q hq
        have hqR : (4 : ℝ) ≤ q := by exact_mod_cast hP q hq
        have hq : 0 < (q : ℝ) := by linarith
        have hq₂ : 0 < (q : ℝ) - 2 := by linarith
        dsimp [u]
        positivity
      · intro q _
        simpa [add_comm] using add_one_le_exp (u q)
    _ = exp (∑ q ∈ P, u q) := (Real.exp_sum _ _).symm
    _ ≤ _ := exp_le_exp.mpr hsum

end P1059Research

namespace P1059Research

open Finset Real LongGapsBetweenPrimes

theorem primeEulerMoment_powerset (P : Finset ℕ) (γ : ℝ) :
    (∑ S ∈ P.powerset, (∏ q ∈ S, 1 / ((q : ℝ) - 2)) *
      exp (γ * ∑ q ∈ S, log q)) = primeEulerMoment P γ := by
  unfold primeEulerMoment
  rw [Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun q _ => by ring

theorem eulerProduct_log_lower {Z : ℕ} (hZ : 1 ≤ Z) :
    log ((Z : ℝ) + 1) / 2 ≤ eulerProduct Z 1 := by
  let L := log ((Z : ℝ) + 1)
  have hL : 0 < L := by
    have hZR : (1 : ℝ) ≤ Z := by exact_mod_cast hZ
    exact log_pos (by linarith)
  have ht : 0 < 1 / L := one_div_pos.mpr hL
  have hScale : 1 ≤ (1 / L) * L := by rw [one_div_mul_cancel hL.ne']
  calc
    _ = 1 / (2 * (1 / L)) := by change L / 2 = _; field_simp
    _ ≤ eulerProduct Z (1 + 1 / L) :=
      eulerProduct_ge_one_div_two_mul Z ht hScale
    _ ≤ _ := eulerProduct_antitone Z (by norm_num) (by linarith)

theorem eulerInterval_inverse_le {Z Y : ℕ} (hZ : 2 ≤ Z) (hZY : Z ≤ Y) :
    (∏ q ∈ auxiliaryPrimes Z Y, (1 - (1 : ℝ) / q)⁻¹) ≤
      (2 * exp 6 * (1 + log Y)) / log ((Z : ℝ) + 1) := by
  let V := ∏ q ∈ auxiliaryPrimes Z Y, (1 - (1 : ℝ) / q)⁻¹
  have hV : 0 ≤ V := by
    apply Finset.prod_nonneg
    intro q hq
    have hq1 : (1 : ℝ) < q := by exact_mod_cast (auxiliaryPrimes_prime hq).one_lt
    exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by simpa using hq1.le)))
  have hL : 0 < log ((Z : ℝ) + 1) := by
    have hZR : (2 : ℝ) ≤ Z := by exact_mod_cast hZ
    exact log_pos (by linarith)
  have hSplit := auxiliary_euler_factorization hZY 1
  have hSplit' : V * eulerProduct Z 1 = eulerProduct Y 1 := by
    simpa [V, Real.rpow_neg_one, one_div] using hSplit
  apply (le_div_iff₀ hL).mpr
  calc
    V * log ((Z : ℝ) + 1) ≤ V * (2 * eulerProduct Z 1) :=
      mul_le_mul_of_nonneg_left (by linarith [eulerProduct_log_lower (by omega : 1 ≤ Z)]) hV
    _ = 2 * (V * eulerProduct Z 1) := by ring
    _ ≤ _ := by
      rw [hSplit']
      linarith [eulerProduct_one_le (hZ.trans hZY)]

noncomputable def intervalTiltConstant : ℝ :=
  exp eulerCorrection * (2 * exp 6) * exp (6 * exp 1)

theorem primeEulerInterval_le {Z Y : ℕ} (hZ : 4 ≤ Z) (hZY : Z ≤ Y)
    {P : Finset ℕ} (hP : P ⊆ auxiliaryPrimes Z Y)
    {γ : ℝ} (hγ : 0 ≤ γ) (hγY : γ * log Y ≤ 1) :
    primeEulerMoment P γ ≤ intervalTiltConstant *
      ((1 + log Y) / log ((Z : ℝ) + 1)) := by
  let W := auxiliaryPrimes Z Y
  have hq (q : ℕ) (hq : q ∈ W) : 4 ≤ q :=
    hZ.trans (mem_auxiliaryPrimes.mp hq).2.1.le
  have hqR (q : ℕ) (hq' : q ∈ W) : (4 : ℝ) ≤ q := by exact_mod_cast hq q hq'
  have hProdOn (q : ℕ) (hq' : q ∈ W) : 1 ≤ (1 - (1 : ℝ) / q)⁻¹ := by
    have hqr := hqR q hq'
    have hqpos : 0 < (q : ℝ) := by linarith
    have hloc : 0 < 1 - (1 : ℝ) / q :=
      sub_pos.mpr ((div_lt_iff₀ hqpos).mpr (by linarith))
    have hlocUpper : 1 - (1 : ℝ) / q ≤ 1 :=
      sub_le_self _ (by positivity)
    simpa [one_div] using one_div_le_one_div_of_le hloc hlocUpper
  have hPProd :
      (∏ q ∈ P, (1 - (1 : ℝ) / q)⁻¹) ≤ ∏ q ∈ W, (1 - (1 : ℝ) / q)⁻¹ :=
    Finset.prod_le_prod_of_subset_of_one_le₀ hP
      (fun q hqp => (hProdOn q (hP hqp)).trans' zero_le_one)
      (fun q hqw _ => hProdOn q hqw)
  have hlog (q : ℕ) (hq' : q ∈ W) : log q ≤ log Y := by
    apply log_le_log
    · linarith [hqR q hq']
    · exact_mod_cast (mem_auxiliaryPrimes.mp hq').2.2
  have hSum : (∑ q ∈ P, log q / (q : ℝ)) ≤ 3 * log Y := by
    have hs : P ⊆ Y.primesLE := hP.trans Finset.sdiff_subset
    have hl : log 4 ≤ log Y := log_le_log (by norm_num) (by exact_mod_cast hZ.trans hZY)
    calc
      _ ≤ ∑ q ∈ Y.primesLE, log q / (q : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun q hqp _ =>
          div_nonneg (log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hqp).2.one_lt.le))
            (by positivity))
      _ ≤ _ := by
        have hp := sum_prime_log_div_le (show 1 ≤ Y by omega)
        linarith [show 0 ≤ log Y from log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega))]
  have h0 : 0 ≤ primeEulerMoment P 0 := by
    apply Finset.prod_nonneg
    intro q hqp
    have hqd : (0 : ℝ) < q - 2 := by linarith [hqR q (hP hqp)]
    positivity
  have hE : 2 * exp 1 * γ * (∑ q ∈ P, log q / (q : ℝ)) ≤ 6 * exp 1 := by
    calc
      _ ≤ 2 * exp 1 * γ * (3 * log Y) :=
        mul_le_mul_of_nonneg_left hSum (by positivity)
      _ = (6 * exp 1) * (γ * log Y) := by ring
      _ ≤ _ := by
        have hc : 0 ≤ 6 * exp 1 := by positivity
        simpa using mul_le_mul_of_nonneg_left hγY hc
  calc
    _ ≤ primeEulerMoment P 0 * exp (2 * exp 1 * γ * (∑ q ∈ P, log q / (q : ℝ))) :=
      primeEulerMoment_le P γ (fun q hp => hq q (hP hp)) hγ (fun q hp =>
        (mul_le_mul_of_nonneg_left (hlog q (hP hp)) hγ).trans hγY)
    _ ≤ primeEulerMoment P 0 * exp (6 * exp 1) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr hE) h0
    _ ≤ exp eulerCorrection * (∏ q ∈ P, (1 - (1 : ℝ) / q)⁻¹) * exp (6 * exp 1) :=
      mul_le_mul_of_nonneg_right (primeEulerMoment_zero_le P (fun q hp => hq q (hP hp)))
        (exp_pos _).le
    _ ≤ exp eulerCorrection * (∏ q ∈ W, (1 - (1 : ℝ) / q)⁻¹) * exp (6 * exp 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPProd (exp_pos _).le) (exp_pos _).le
    _ ≤ exp eulerCorrection * ((2 * exp 6 * (1 + log Y)) / log ((Z : ℝ) + 1)) *
        exp (6 * exp 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (eulerInterval_inverse_le (by omega) hZY) (exp_pos _).le)
        (exp_pos _).le
    _ = _ := by unfold intervalTiltConstant; ring

end P1059Research



namespace P1059Research

open Finset Real

noncomputable def normalizer {ι : Type*} (P : Finset ι) (w t : ι → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, (∏ q ∈ S, w q) / (∑ q ∈ S, t q)

theorem normalizer_nonneg {ι : Type*} (P : Finset ι) (w t : ι → ℝ)
    (hw : ∀ q ∈ P, 0 ≤ w q) (ht : ∀ q ∈ P, 0 ≤ t q) :
    0 ≤ normalizer P w t := by
  refine Finset.sum_nonneg fun S hS => ?_
  have hsub := Finset.mem_powerset.mp hS
  exact div_nonneg
    (Finset.prod_nonneg fun q hq => hw q (hsub hq))
    (Finset.sum_nonneg fun q hq => ht q (hsub hq))

theorem normalizer_insert_le {ι : Type*} [DecidableEq ι]
    (P : Finset ι) {q : ι} (hq : q ∉ P) (w t : ι → ℝ)
    (hw : ∀ i ∈ insert q P, 0 ≤ w i) (ht : ∀ i ∈ insert q P, 0 < t i) :
    normalizer (insert q P) w t ≤ normalizer P w t + w q * (1 / t q + normalizer P w t) := by
  have hwq := hw q (Finset.mem_insert_self q P)
  have htq := ht q (Finset.mem_insert_self q P)
  unfold normalizer
  rw [Finset.sum_powerset_insert hq]
  apply add_le_add_right
  have hEmpty : ∅ ∈ P.powerset := Finset.empty_mem_powerset P
  let score : Finset ι → ℝ := fun S => (∏ i ∈ S, w i) / (∑ i ∈ S, t i)
  change (∑ S ∈ P.powerset, score (insert q S)) ≤
    w q * (1 / t q + ∑ S ∈ P.powerset, score S)
  rw [← Finset.sum_erase_add _ _ hEmpty, ← Finset.sum_erase_add _ _ hEmpty]
  have hSingleton : insert q (∅ : Finset ι) = {q} := by simp
  simp only [score, hSingleton, Finset.prod_empty, Finset.sum_empty, div_zero, add_zero,
    Finset.prod_singleton, Finset.sum_singleton]
  rw [mul_add, Finset.mul_sum]
  have hz : w q * (1 / t q) = w q / t q := by ring
  rw [hz, add_comm (w q / t q)]
  apply add_le_add_left
  refine Finset.sum_le_sum fun S hS => ?_
  have hsub := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS)
  have hSq : q ∉ S := fun h => hq (hsub h)
  have htS (i : ι) (hi : i ∈ S) : 0 < t i :=
    ht i (Finset.mem_insert_of_mem (hsub hi))
  have hSum := Finset.sum_pos htS hne
  have hProd : 0 ≤ ∏ i ∈ S, w i :=
    Finset.prod_nonneg fun i hi => hw i (Finset.mem_insert_of_mem (hsub hi))
  rw [Finset.prod_insert hSq, Finset.sum_insert hSq, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg hwq hProd) hSum (by linarith)

theorem normalizer_union_le {ι : Type*} [DecidableEq ι]
    (P D : Finset ι) (hDisjoint : Disjoint P D) (w t : ι → ℝ)
    (L : ℝ) (hL : 0 < L) (hw : ∀ q ∈ P ∪ D, 0 ≤ w q)
    (ht : ∀ q ∈ P ∪ D, L ≤ t q) :
    normalizer (P ∪ D) w t + 1 / L ≤
      exp (∑ q ∈ D, w q) * (normalizer P w t + 1 / L) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert q D hq ih =>
    have hqP : q ∉ P := fun h => (Finset.disjoint_left.mp hDisjoint h) (Finset.mem_insert_self _ _)
    have hDPS : Disjoint P D := Finset.disjoint_right.mpr fun i hi =>
      Finset.disjoint_right.mp hDisjoint (Finset.mem_insert_of_mem hi)
    have hqNot : q ∉ P ∪ D := by
      simp only [Finset.mem_union, not_or]
      exact ⟨hqP, hq⟩
    have hSubP : P ⊆ P ∪ insert q D := Finset.subset_union_left
    have hHwP (i) (hi : i ∈ P) : 0 ≤ w i := hw i (hSubP hi)
    have hHtP (i) (hi : i ∈ P) : 0 ≤ t i := hL.le.trans (ht i (hSubP hi))
    have hNormP := normalizer_nonneg P w t hHwP hHtP
    rw [Finset.union_insert] at hw ht
    have hOld := ih hDPS (fun i hi => hw i (Finset.mem_insert_of_mem hi))
      (fun i hi => ht i (Finset.mem_insert_of_mem hi))
    have hqL := ht q (Finset.mem_insert_self _ _)
    have hwq := hw q (Finset.mem_insert_self _ _)
    have hNew := normalizer_insert_le (P ∪ D) hqNot w t hw
      (fun i hi => hL.trans_le (ht i hi))
    have hqInv := one_div_le_one_div_of_le hL hqL
    rw [Finset.union_insert, Finset.sum_insert hq, Real.exp_add]
    calc
      _ ≤ (1 + w q) * (normalizer (P ∪ D) w t + 1 / L) := by
        nlinarith [mul_le_mul_of_nonneg_left hqInv hwq]
      _ ≤ (1 + w q) * (exp (∑ q ∈ D, w q) * (normalizer P w t + 1 / L)) :=
        mul_le_mul_of_nonneg_left hOld (by positivity)
      _ ≤ exp (w q) * (exp (∑ q ∈ D, w q) * (normalizer P w t + 1 / L)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [add_one_le_exp (w q)]
      _ = _ := by ring

end P1059Research

namespace P1059Research

open Finset Real LongGapsBetweenPrimes

theorem normalizer_weight_mono {ι : Type*}
    (P : Finset ι) (w w' t : ι → ℝ)
    (hw : ∀ q ∈ P, 0 ≤ w q) (ht : ∀ q ∈ P, 0 ≤ t q)
    (hww : ∀ q ∈ P, w q ≤ w' q) :
    P1059Research.normalizer P w t ≤ P1059Research.normalizer P w' t := by
  unfold P1059Research.normalizer
  refine Finset.sum_le_sum fun S hS => ?_
  have hs := Finset.mem_powerset.mp hS
  exact div_le_div_of_nonneg_right
    (Finset.prod_le_prod₀ (fun q hq => hw q (hs hq)) (fun q hq => hww q (hs hq)))
    (Finset.sum_nonneg fun q hq => ht q (hs hq))

theorem normalizer_totient_eq (P : Finset ℕ) (hp : ∀ q ∈ P, q.Prime) :
    P1059Research.normalizer P (fun q => 1 / ((q : ℝ) - 1)) (fun q => log q) =
      LongGapsBetweenPrimes.normalizer (∏ q ∈ P, q) := by
  let a (S : Finset ℕ) : ℕ := ∏ q ∈ S, q
  have hapos (S : Finset ℕ) (hs : S ⊆ P) : 0 < a S :=
    Finset.prod_pos fun q hq => (hp q (hs hq)).pos
  have hprimes (S : Finset ℕ) (hs : S ⊆ P) : (a S).primeFactors = S :=
    Nat.primeFactors_prod (fun q hq => hp q (hs hq))
  have hsq (S : Finset ℕ) (hs : S ⊆ P) : Squarefree (a S) := by
    exact Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp' q hq' hpq => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hp p (hs hp')) (hp q (hs hq'))).mpr hpq))
      (fun q hq => (hp q (hs hq)).squarefree)
  unfold P1059Research.normalizer LongGapsBetweenPrimes.normalizer
  have he : ∅ ∈ P.powerset := Finset.empty_mem_powerset P
  rw [← Finset.sum_erase_add _ _ he]
  simp only [Finset.prod_empty, Finset.sum_empty, div_zero, add_zero]
  refine Finset.sum_bij (fun S _ => a S) ?_ ?_ ?_ ?_
  · intro S hS
    have hs := (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS))
    apply Finset.mem_erase.mpr
    constructor
    · intro h
      have hn := Finset.ne_of_mem_erase hS
      apply hn
      rw [← hprimes S hs, h, Nat.primeFactors_one]
    · apply Nat.mem_divisors.mpr
      exact ⟨Finset.prod_dvd_prod_of_subset S P id hs, (hapos P Finset.Subset.rfl).ne'⟩
  · intro S hS T hT hST
    rw [← hprimes S (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)),
      ← hprimes T (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)), hST]
  · intro d hd
    have hdiv := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
    have hpd : d.primeFactors ⊆ P := by
      rw [← hprimes P Finset.Subset.rfl]
      exact Nat.primeFactors_mono hdiv (hapos P Finset.Subset.rfl).ne'
    have hdSq := (hsq P Finset.Subset.rfl).squarefree_of_dvd hdiv
    have hdPos := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd)
    have hdOne := Finset.ne_of_mem_erase hd
    have hdGt : 1 < d := by omega
    refine ⟨d.primeFactors, Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr hpd⟩,
      Nat.prod_primeFactors_of_squarefree hdSq⟩
    exact (Nat.nonempty_primeFactors.mpr hdGt).ne_empty
  · intro S hS
    have hs := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
    have hTotNat : (a S).totient = ∏ q ∈ S, (q - 1) := by
      have h := Nat.totient_mul_prod_primeFactors (a S)
      rw [hprimes S hs] at h
      exact mul_right_cancel₀ (hapos S hs).ne' (h.trans (mul_comm _ _))
    have hTot : ((a S).totient : ℝ) = ∏ q ∈ S, ((q : ℝ) - 1) := by
      rw [hTotNat, Nat.cast_prod]
      exact Finset.prod_congr rfl fun q hq => by
        rw [Nat.cast_sub (hp q (hs hq)).one_lt.le, Nat.cast_one]
    have hLog : log (a S : ℝ) = ∑ q ∈ S, log q := by
      unfold a
      rw [Nat.cast_prod, Real.log_prod]
      exact fun q hq => Nat.cast_ne_zero.mpr (hp q (hs hq)).ne_zero
    rw [hTot, hLog, one_div]
    simp only [one_div]
    rw [Finset.prod_inv_distrib]
    ring

theorem fullPrimeNormalizer_lower {Z Y : ℕ} (hZ : 4 ≤ Z) (hZY : Z ≤ Y)
    (hsize : exp 6 * (1 + log Z) ≤ log ((Y : ℝ) + 1)) :
    log (log ((Y : ℝ) + 1)) - log (exp 6 * (1 + log Z)) - 2 ≤
      2 * (exp 6 * (1 + log Z)) *
        P1059Research.normalizer (auxiliaryPrimes Z Y)
          (fun q => 1 / ((q : ℝ) - 2)) (fun q => log q) := by
  let A := exp 6 * (1 + log Z)
  have hlogZ : 0 ≤ log Z := log_nonneg (by exact_mod_cast (show 1 ≤ Z by omega))
  have hA : 0 < A := by dsimp [A]; positivity
  have h0 := normalizer_lower_bound hZY hA (eulerProduct_one_le (by omega)) hsize
  have hP (q : ℕ) (hq : q ∈ auxiliaryPrimes Z Y) : (4 : ℝ) ≤ q := by
    exact_mod_cast hZ.trans (mem_auxiliaryPrimes.mp hq).2.1.le
  have h1 : LongGapsBetweenPrimes.normalizer (auxiliaryProduct Z Y) ≤
      P1059Research.normalizer (auxiliaryPrimes Z Y)
        (fun q => 1 / ((q : ℝ) - 2)) (fun q => log q) := by
    rw [auxiliaryProduct, ← normalizer_totient_eq _ (fun _ => auxiliaryPrimes_prime)]
    apply normalizer_weight_mono
    · intro q hq
      have := hP q hq
      exact div_nonneg zero_le_one (by linarith)
    · intro q hq
      exact log_nonneg (by linarith [hP q hq])
    · intro q hq
      have := hP q hq
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
  exact h0.trans (mul_le_mul_of_nonneg_left h1 (by positivity))

end P1059Research



namespace P1059Research

open Finset Real

noncomputable def divisorNormalizer {ι : Type*} (s : Finset ι) (w t : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i / t i

noncomputable def divisorMass {ι : Type*}
    (s : Finset ι) (w t : ι → ℝ) (b γ : ℝ) : ℝ :=
  ∑ i ∈ s, w i / (b * t i) * exp (γ * t i)

noncomputable def divisorMoment {ι : Type*}
    (s : Finset ι) (w t : ι → ℝ) (b γ : ℝ) : ℝ :=
  1 + ∑ i ∈ s, w i / (b * t i) ^ 2 * exp (γ * t i)

theorem divisorNormalizer_mass {ι : Type*}
    (s : Finset ι) (w t : ι → ℝ) (b : ℝ)
    (hb : 0 < b) (hNorm : divisorNormalizer s w t = b) :
    (∑ i ∈ s, w i / (b * t i)) = 1 := by
  simp_rw [mul_comm b, ← div_div]
  rw [← Finset.sum_div, ← divisorNormalizer, hNorm, div_self hb.ne']

theorem divisorMoment_change_le {ι : Type*}
    (s : Finset ι) (w t : ι → ℝ) (b γ : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∀ i ∈ s, 0 < t i) (hb : 0 < b) :
    divisorMoment s w t b γ ≤ divisorMoment s w t b 0 + γ / b * divisorMass s w t b γ := by
  unfold divisorMoment divisorMass
  simp only [zero_mul, exp_zero, mul_one]
  rw [add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply add_le_add_right
  refine Finset.sum_le_sum fun i hi => ?_
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-(γ * t i))) (exp_pos (γ * t i)).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  have hexp : exp (γ * t i) ≤ 1 + γ * t i * exp (γ * t i) := by linarith
  calc
    _ ≤ w i / (b * t i) ^ 2 * (1 + γ * t i * exp (γ * t i)) :=
      mul_le_mul_of_nonneg_left hexp (div_nonneg (hw i hi) (sq_nonneg _))
    _ = _ := by
      field_simp [hb.ne', (ht i hi).ne']

theorem divisorMass_le {ι : Type*}
    (s : Finset ι) (w t : ι → ℝ) (b γ L : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∀ i ∈ s, 0 < t i)
    (hb : 0 < b) (hγ : 0 ≤ γ) (hL : 0 < L)
    (hNorm : divisorNormalizer s w t = b) :
    divisorMass s w t b γ ≤ exp (γ * L) +
      (∑ i ∈ s, w i * exp (γ * t i)) / (b * L) := by
  calc
    _ ≤ ∑ i ∈ s, (exp (γ * L) * (w i / (b * t i)) +
        w i * exp (γ * t i) / (b * L)) := by
      unfold divisorMass
      refine Finset.sum_le_sum fun i hi => ?_
      have hwi := hw i hi
      have hti := ht i hi
      by_cases hiL : t i ≤ L
      · have hexp := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hiL hγ)
        apply le_add_of_le_of_nonneg
        · calc
            _ ≤ w i / (b * t i) * exp (γ * L) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = _ := mul_comm _ _
        · positivity
      · have hdiv : w i / (b * t i) ≤ w i / (b * L) :=
          div_le_div_of_nonneg_left hwi (by positivity)
            (mul_le_mul_of_nonneg_left (le_of_not_ge hiL) hb.le)
        apply le_add_of_nonneg_of_le
        · positivity
        calc
          _ ≤ w i / (b * L) * exp (γ * t i) :=
            mul_le_mul_of_nonneg_right hdiv (exp_pos _).le
          _ = _ := div_mul_eq_mul_div _ _ _
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
          divisorNormalizer_mass s w t b hb hNorm, mul_one]

theorem divisorMoment_le_uniform {ι : Type*}
    (s : Finset ι) (w t : ι → ℝ) (b γ L b0 K C : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∀ i ∈ s, 0 < t i)
    (hb0 : 0 < b0) (hb : b0 ≤ b) (hγ : 0 ≤ γ) (hL : 0 < L)
    (hNorm : divisorNormalizer s w t = b)
    (hExp : γ * L ≤ K) (hEuler : (∑ i ∈ s, w i * exp (γ * t i)) ≤ C * L) :
    divisorMoment s w t b γ ≤ divisorMoment s w t b 0 +
      γ * ((exp K + C / b0) / b0) := by
  have hbPos := lt_of_lt_of_le hb0 hb
  have hSum : 0 ≤ ∑ i ∈ s, w i * exp (γ * t i) :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (exp_pos _).le)
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left (hSum.trans hEuler) hL
  have hMass : divisorMass s w t b γ ≤ exp K + C / b0 := by
    refine (divisorMass_le s w t b γ L hw ht hbPos hγ hL hNorm).trans ?_
    apply add_le_add (exp_le_exp.mpr hExp)
    calc
      _ ≤ C * L / (b * L) := div_le_div_of_nonneg_right hEuler (by positivity)
      _ = C / b := by field_simp
      _ ≤ C / b0 := div_le_div_of_nonneg_left hC hb0 hb
  refine (divisorMoment_change_le s w t b γ hw ht hbPos).trans ?_
  apply add_le_add_right
  calc
    _ ≤ (γ / b) * (exp K + C / b0) :=
      mul_le_mul_of_nonneg_left hMass (by positivity)
    _ ≤ (γ / b0) * (exp K + C / b0) := by
      apply mul_le_mul_of_nonneg_right
      · exact div_le_div_of_nonneg_left hγ hb0 hb
      · positivity
    _ = _ := by ring

theorem divisorMoment_zero_le {ι : Type*}
    (s : Finset ι) (w t : ι → ℝ) (b L : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∀ i ∈ s, L ≤ t i)
    (hb : 0 < b) (hL : 0 < L) (hNorm : divisorNormalizer s w t = b) :
    divisorMoment s w t b 0 ≤ 1 + 1 / (b * L) := by
  unfold divisorMoment
  simp only [zero_mul, exp_zero, mul_one]
  apply add_le_add_right
  calc
    _ ≤ ∑ i ∈ s, (w i / (b * t i)) * (1 / (b * L)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hti : 0 < t i := hL.trans_le (ht i hi)
      calc
        _ = (w i / (b * t i)) * (1 / (b * t i)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (ht i hi) hb.le))
          (by positivity [hw i hi])
    _ = _ := by rw [← Finset.sum_mul, divisorNormalizer_mass s w t b hb hNorm, one_mul]

theorem moment_pow_exp_le {A T δ : ℝ} (hA : 1 ≤ A) (hT : 0 ≤ T)
    (hδ : 0 ≤ δ) (hbound : T ≤ A + δ) (n : ℕ) :
    T ^ n ≤ A ^ n * exp ((n : ℝ) * δ) := by
  have h : T ≤ A * exp δ := by
    calc
      T ≤ A + δ := hbound
      _ ≤ A * (1 + δ) := by nlinarith
      _ ≤ A * exp δ := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp δ]) (by linarith)
  calc
    T ^ n ≤ (A * exp δ) ^ n := pow_le_pow_left₀ hT h n
    _ = _ := by rw [mul_pow, exp_nat_mul]

end P1059Research


open scoped Chebyshev Topology
open Filter

namespace P1059Research

noncomputable def primeWindow (x : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊3 * x⌋₊ \ Nat.primesLE ⌊2 * x⌋₊

theorem mem_primeWindow {x : ℝ} (hx : 0 ≤ x) {p : ℕ} :
    p ∈ primeWindow x ↔ p.Prime ∧ 2 * x < p ∧ p ≤ 3 * x := by
  simp only [primeWindow, Finset.mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hupper, hprime⟩, hnot⟩
    refine ⟨hprime, lt_of_not_ge fun hlower => hnot ⟨Nat.le_floor hlower, hprime⟩, ?_⟩
    exact (Nat.cast_le.mpr hupper).trans (Nat.floor_le (by positivity))
  · rintro ⟨hprime, hlower, hupper⟩
    refine ⟨⟨Nat.le_floor hupper, hprime⟩, ?_⟩
    intro hp
    exact (not_le_of_gt hlower)
      ((Nat.cast_le.mpr hp.1).trans (Nat.floor_le (by positivity)))

noncomputable def primeLogMass (x : ℝ) : ℝ :=
  ∑ p ∈ primeWindow x, Real.log p

theorem primeLogMass_eq {x : ℝ} (hx : 0 ≤ x) :
    primeLogMass x = θ (3 * x) - θ (2 * x) := by
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
  unfold primeLogMass primeWindow
  have hsub : Nat.primesLE ⌊2 * x⌋₊ ⊆ Nat.primesLE ⌊3 * x⌋₊ :=
    Nat.primesLE_mono (Nat.floor_le_floor (by linarith))
  have hsum := Finset.sum_sdiff (f := fun p : ℕ => Real.log p) hsub
  linarith

theorem tendsto_primeLogMass_div :
    Tendsto (fun x : ℝ => primeLogMass x / x) atTop (𝓝 1) := by
  have h2 : Tendsto (fun x : ℝ => θ (2 * x) / (2 * x)) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp
      (tendsto_id.const_mul_atTop (by norm_num : 0 < (2 : ℝ)))
  have h3 : Tendsto (fun x : ℝ => θ (3 * x) / (3 * x)) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp
      (tendsto_id.const_mul_atTop (by norm_num : 0 < (3 : ℝ)))
  have hl : Tendsto (fun x : ℝ => 3 * (θ (3 * x) / (3 * x)) -
      2 * (θ (2 * x) / (2 * x))) atTop (𝓝 1) := by
    convert (h3.const_mul 3).sub (h2.const_mul 2) using 1
    norm_num
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [primeLogMass_eq hx.le]
  field_simp [hx.ne']

theorem eventually_primeLogMass_bounds :
    ∀ᶠ x : ℝ in atTop, x / 2 ≤ primeLogMass x ∧ primeLogMass x ≤ 2 * x := by
  have hLower := (tendsto_order.mp tendsto_primeLogMass_div).1 (1 / 2) (by norm_num)
  have hUpper := (tendsto_order.mp tendsto_primeLogMass_div).2 2 (by norm_num)
  filter_upwards [hLower, hUpper, eventually_gt_atTop (0 : ℝ)] with x hlo hup hx
  have hl := (lt_div_iff₀ hx).mp hlo
  have hu := (div_lt_iff₀ hx).mp hup
  constructor <;> linarith

end P1059Research

namespace P1059Research

open Finset Real

theorem omitPrimeCost_le {Z N : ℕ} (hZ : 4 ≤ Z) (hN : 0 < N)
    (D : Finset ℕ) (hPrime : ∀ q ∈ D, q.Prime)
    (hAbove : ∀ q ∈ D, Z ≤ q) (hDiv : ∀ q ∈ D, q ∣ N) :
    (∑ q ∈ D, 1 / ((q : ℝ) - 2)) ≤
      log N / (((Z : ℝ) - 2) * log Z) := by
  have hZr : (4 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hz0 : 0 < (Z : ℝ) := by linarith
  have hlogZ : 0 < log Z := log_pos (by linarith)
  have hZ2 : 0 < (Z : ℝ) - 2 := by linarith
  have hDsub : D ⊆ N.primeFactors := fun q hq =>
    Nat.mem_primeFactors.mpr ⟨hPrime q hq, hDiv q hq, hN.ne'⟩
  have hNprod : (∏ q ∈ D, q) ∣ N :=
    (Finset.prod_dvd_prod_of_subset D N.primeFactors id hDsub).trans N.prod_primeFactors_dvd
  have hsum : (∑ q ∈ D, log q) ≤ log N := by
    have hpos : 0 < (∏ q ∈ D, (q : ℝ)) :=
      Finset.prod_pos fun q hq => Nat.cast_pos.mpr (hPrime q hq).pos
    rw [← Real.log_prod (fun q hq => Nat.cast_ne_zero.mpr (hPrime q hq).ne_zero)]
    exact log_le_log hpos (by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hN hNprod)
  have hCard : (D.card : ℝ) * log Z ≤ log N := by
    calc
      _ = ∑ _q ∈ D, log Z := by simp
      _ ≤ ∑ q ∈ D, log q :=
        Finset.sum_le_sum fun q hq => log_le_log hz0 (by exact_mod_cast hAbove q hq)
      _ ≤ _ := hsum
  calc
    _ ≤ ∑ _q ∈ D, 1 / ((Z : ℝ) - 2) :=
      Finset.sum_le_sum fun q hq => one_div_le_one_div_of_le hZ2
        (sub_le_sub_right (by exact_mod_cast hAbove q hq) 2)
    _ = (D.card : ℝ) / ((Z : ℝ) - 2) := by simp [div_eq_mul_inv]
    _ ≤ (log N / log Z) / ((Z : ℝ) - 2) :=
      div_le_div_of_nonneg_right ((le_div_iff₀ hlogZ).mpr hCard) hZ2.le
    _ = _ := by rw [div_div, mul_comm (log Z)]

end P1059Research

namespace P1059Research

open Filter Finset Real Asymptotics Topology LongGapsBetweenPrimes

def lowPrimeCutoff (m : ℕ) : ℕ := m ^ 10

noncomputable def highPrimeCutoff (m : ℕ) : ℕ :=
  ⌊exp ((m : ℝ) / 1000)⌋₊

noncomputable def fullPrimeWindow (m : ℕ) : Finset ℕ :=
  auxiliaryPrimes (lowPrimeCutoff m) (highPrimeCutoff m)

noncomputable def coefficientPrimeWeight (q : ℕ) : ℝ :=
  1 / ((q : ℝ) - 2)

private theorem tendsto_log_natCast :
    Tendsto (fun m : ℕ => log (m : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem eventually_primeCutoffs :
    ∀ᶠ m : ℕ in atTop, 4 ≤ lowPrimeCutoff m ∧
      lowPrimeCutoff m ≤ highPrimeCutoff m ∧
      exp 6 * (1 + log (lowPrimeCutoff m : ℝ)) ≤
        log ((highPrimeCutoff m : ℝ) + 1) := by
  have ht := tendsto_log_natCast.eventually_ge_atTop 1
  have hLogSmall : ∀ᶠ m : ℕ in atTop, log (m : ℝ) ≤ (11000 * exp 6)⁻¹ * m := by
    have hlow := (Real.isLittleO_log_id_atTop.comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).bound
        (show 0 < (11000 * exp 6)⁻¹ by positivity)
    filter_upwards [hlow] with m hm
    simpa only [Function.comp_apply, id_eq, norm_of_nonneg (log_natCast_nonneg m),
      norm_of_nonneg (Nat.cast_nonneg m)] using hm
  filter_upwards [eventually_ge_atTop (4 : ℕ), ht, hLogSmall] with m hm hlog hsmall
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hZle : m ≤ lowPrimeCutoff m := Nat.le_pow (by norm_num)
  have hZ := hm.trans hZle
  have hZpos : (0 : ℝ) < lowPrimeCutoff m :=
    Nat.cast_pos.mpr (by omega)
  have hZlog : log (lowPrimeCutoff m : ℝ) = 10 * log (m : ℝ) := by
    simp [lowPrimeCutoff, Nat.cast_pow, log_pow]
  let A := exp 6 * (1 + log (lowPrimeCutoff m : ℝ))
  have hAupper : A ≤ exp 6 * (11 * log (m : ℝ)) := by
    dsimp [A]
    rw [hZlog]
    exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  have hASmall : A ≤ (m : ℝ) / 1000 := by
    have hq : log (m : ℝ) ≤ (m : ℝ) / (11000 * exp 6) := by
      rw [div_eq_mul_inv, mul_comm (m : ℝ)]
      exact hsmall
    have h := (le_div_iff₀ (show 0 < 11000 * exp 6 by positivity)).mp hq
    exact hAupper.trans (by linarith)
  have hlogA : log (lowPrimeCutoff m : ℝ) ≤ A := by
    have hAfac : 1 ≤ exp 6 := one_le_exp_iff.mpr (by norm_num)
    have hlogZ : 0 ≤ log (lowPrimeCutoff m : ℝ) :=
      log_natCast_nonneg _
    calc
      _ ≤ 1 + log (lowPrimeCutoff m : ℝ) := by linarith
      _ ≤ _ := by
        dsimp [A]
        simpa using mul_le_mul_of_nonneg_right hAfac (show 0 ≤ 1 + log (lowPrimeCutoff m : ℝ) by positivity)
  have hZY : lowPrimeCutoff m ≤ highPrimeCutoff m := by
    apply Nat.le_floor
    rw [← exp_log hZpos]
    exact exp_le_exp.mpr (hlogA.trans hASmall)
  have hYlog : (m : ℝ) / 1000 ≤ log ((highPrimeCutoff m : ℝ) + 1) := by
    have hfloor : exp ((m : ℝ) / 1000) < (highPrimeCutoff m : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    simpa only [log_exp] using log_le_log (exp_pos _) hfloor.le
  exact ⟨hZ, hZY, hASmall.trans hYlog⟩

theorem eventually_fullFactorialNormalizer_lower :
    ∀ᶠ m : ℕ in atTop,
      1 / (44 * exp 6) ≤
        P1059Research.normalizer (fullPrimeWindow m) coefficientPrimeWeight
          (fun q => log q) := by
  have hLargeLog := tendsto_log_natCast.eventually_ge_atTop 1
  have hConstants := tendsto_log_natCast.eventually_ge_atTop
    (4 * (log 1000 + 6 + log 11 + 2))
  have hLogLog : ∀ᶠ m : ℕ in atTop, log (log (m : ℝ)) ≤ (1 / 4 : ℝ) * log (m : ℝ) := by
    have hs := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_log_natCast).bound
      (show 0 < (1 / 4 : ℝ) by norm_num)
    filter_upwards [hs] with m hm
    have hh : log (log (m : ℝ)) ≤ ‖log (log (m : ℝ))‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    exact hh.trans (by
      simpa only [Function.comp_apply, id_eq, norm_of_nonneg (log_natCast_nonneg m)] using hm)
  filter_upwards [eventually_primeCutoffs, hLargeLog, hConstants, hLogLog,
    eventually_ge_atTop (4 : ℕ)] with m hm hL hC hLL h4
  let Z := lowPrimeCutoff m
  let Y := highPrimeCutoff m
  let A := exp 6 * (1 + log Z)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hLpos : 0 < log (m : ℝ) := by linarith
  have hZlog : log (Z : ℝ) = 10 * log (m : ℝ) := by
    simp [Z, lowPrimeCutoff, Nat.cast_pow, log_pow]
  have hApos : 0 < A := by
    dsimp [A]
    have := log_natCast_nonneg Z
    positivity
  have hAupper : A ≤ exp 6 * (11 * log (m : ℝ)) := by
    dsimp [A]
    rw [hZlog]
    exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  have hAlog : log A ≤ 6 + log 11 + log (log (m : ℝ)) := by
    have hu := log_le_log hApos hAupper
    have hEq : log (exp 6 * (11 * log (m : ℝ))) =
        6 + log 11 + log (log (m : ℝ)) := by
      rw [log_mul (exp_pos _).ne' (by positivity), log_exp,
        log_mul (by norm_num : (11 : ℝ) ≠ 0) hLpos.ne']
      ring
    exact hu.trans_eq hEq
  have hYlog : (m : ℝ) / 1000 ≤ log ((Y : ℝ) + 1) := by
    have hfloor : exp ((m : ℝ) / 1000) < (Y : ℝ) + 1 := Nat.lt_floor_add_one _
    simpa only [log_exp] using log_le_log (exp_pos _) hfloor.le
  have hYloglog := log_le_log (by positivity : 0 < (m : ℝ) / 1000) hYlog
  rw [log_div hmpos.ne' (by norm_num)] at hYloglog
  have hB := fullPrimeNormalizer_lower hm.1 hm.2.1 hm.2.2
  change log (log ((Y : ℝ) + 1)) - log A - 2 ≤
    2 * A * P1059Research.normalizer (fullPrimeWindow m) coefficientPrimeWeight
      (fun q => log q) at hB
  have hNumerator : log (m : ℝ) / 2 ≤ log (log ((Y : ℝ) + 1)) - log A - 2 := by linarith
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * A by positivity)).mp
  calc
    _ ≤ (2 * (exp 6 * (11 * log (m : ℝ)))) * (1 / (44 * exp 6)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAupper (by norm_num))
        (by positivity)
    _ = log (m : ℝ) / 2 := by
      field_simp
      norm_num
    _ ≤ _ := hNumerator.trans hB

end P1059Research

namespace P1059Research

open Filter Finset Real Asymptotics Topology LongGapsBetweenPrimes

def factorialCollisionPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun v => v.1.val < v.2.val

def factorialCollisionProduct (m : ℕ) : ℕ :=
  ∏ v ∈ factorialCollisionPairs m, ((v.2.val + 1).factorial - (v.1.val + 1).factorial)

noncomputable def retainedPrimeWindow (m : ℕ) : Finset ℕ :=
  (fullPrimeWindow m).filter fun q =>
    ¬ ∃ v ∈ factorialCollisionPairs m,
        q ∣ (v.2.val + 1).factorial - (v.1.val + 1).factorial

theorem factorialCollisionProduct_pos (m : ℕ) : 0 < factorialCollisionProduct m := by
  unfold factorialCollisionProduct
  refine Finset.prod_pos fun v hv => ?_
  have hlt := Nat.factorial_lt_of_lt (Nat.succ_pos v.1.val)
    (Nat.succ_lt_succ (Finset.mem_filter.mp hv).2)
  exact Nat.sub_pos_of_lt hlt

theorem factorialCollisionProduct_log_le {m : ℕ} (hm : 0 < m) :
    log (factorialCollisionProduct m : ℝ) ≤ (m : ℝ) ^ 3 * log (m : ℝ) := by
  let s := factorialCollisionPairs m
  have hs : s.card ≤ m * m := by
    have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin m × Fin m))) (fun v => v.1.val < v.2.val)
    simpa [s, factorialCollisionPairs] using h
  have hprod : factorialCollisionProduct m ≤ (m.factorial) ^ s.card := by
    unfold factorialCollisionProduct
    change (∏ v ∈ s, ((v.2.val + 1).factorial - (v.1.val + 1).factorial)) ≤ _
    rw [← Finset.prod_const (s := s)]
    exact Finset.prod_le_prod fun v _ =>
      (Nat.sub_le _ _).trans (Nat.factorial_le (by have := v.2.isLt; omega))
  have hlogFact : log (m.factorial : ℝ) ≤ m * log (m : ℝ) := by
    have h : log (m.factorial : ℝ) ≤ log (((m ^ m : ℕ) : ℝ)) :=
      log_le_log (by exact_mod_cast m.factorial_pos) (by exact_mod_cast m.factorial_le_pow)
    simpa [Nat.cast_pow, Real.log_pow] using h
  have hcast : (s.card : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast (by simpa [pow_two] using hs)
  calc
    _ ≤ log (((m.factorial ^ s.card : ℕ) : ℝ)) :=
      log_le_log (by exact_mod_cast factorialCollisionProduct_pos m) (by exact_mod_cast hprod)
    _ = (s.card : ℝ) * log (m.factorial : ℝ) := by rw [Nat.cast_pow, Real.log_pow]
    _ ≤ (m : ℝ) ^ 2 * ((m : ℝ) * log (m : ℝ)) :=
      mul_le_mul hcast hlogFact (log_natCast_nonneg _) (by positivity)
    _ = _ := by ring

theorem omittedPrimeCost_le {m : ℕ} (hm : 4 ≤ m) :
    (∑ q ∈ fullPrimeWindow m \ retainedPrimeWindow m, coefficientPrimeWeight q) ≤
      1 / (5 * (m : ℝ) ^ 7) := by
  let D := fullPrimeWindow m \ retainedPrimeWindow m
  have hZ : 4 ≤ lowPrimeCutoff m := hm.trans (Nat.le_pow (by norm_num))
  have hPrime (q : ℕ) (hq : q ∈ D) : q.Prime :=
    auxiliaryPrimes_prime (Finset.mem_sdiff.mp hq).1
  have hAbove (q : ℕ) (hq : q ∈ D) : lowPrimeCutoff m ≤ q :=
    (mem_auxiliaryPrimes.mp (Finset.mem_sdiff.mp hq).1).2.1.le
  have hDiv (q : ℕ) (hq : q ∈ D) : q ∣ factorialCollisionProduct m := by
    obtain ⟨hFull, hNot⟩ := Finset.mem_sdiff.mp hq
    have hCollision : ∃ v ∈ factorialCollisionPairs m,
        q ∣ (v.2.val + 1).factorial - (v.1.val + 1).factorial := by
      classical
      by_contra h
      exact hNot (Finset.mem_filter.mpr ⟨hFull, h⟩)
    obtain ⟨v, hv, h⟩ := hCollision
    exact h.trans (Finset.dvd_prod_of_mem
      (fun v => (v.2.val + 1).factorial - (v.1.val + 1).factorial) hv)
  have hCost := omitPrimeCost_le hZ (factorialCollisionProduct_pos m) D hPrime hAbove hDiv
  have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hlogm : 0 < log (m : ℝ) := log_pos (by linarith)
  have hZr : (4 : ℝ) ≤ lowPrimeCutoff m := by exact_mod_cast hZ
  have hLogZ : log (lowPrimeCutoff m : ℝ) = 10 * log (m : ℝ) := by
    simp [lowPrimeCutoff, Nat.cast_pow, Real.log_pow]
  have hden : 5 * (m : ℝ)^10 * log (m : ℝ) ≤
      ((lowPrimeCutoff m : ℝ) - 2) * log (lowPrimeCutoff m : ℝ) := by
    rw [hLogZ]
    have hh : 5 * (m : ℝ)^10 ≤ ((lowPrimeCutoff m : ℝ) - 2) * 10 := by
      have hv : (lowPrimeCutoff m : ℝ) = (m : ℝ)^10 := by simp [lowPrimeCutoff]
      linarith
    have hh' := mul_le_mul_of_nonneg_right hh hlogm.le
    linarith
  calc
    _ ≤ log (factorialCollisionProduct m : ℝ) /
        (((lowPrimeCutoff m : ℝ) - 2) * log (lowPrimeCutoff m : ℝ)) := hCost
    _ ≤ (m : ℝ)^3 * log (m : ℝ) /
        (((lowPrimeCutoff m : ℝ) - 2) * log (lowPrimeCutoff m : ℝ)) :=
      div_le_div_of_nonneg_right (factorialCollisionProduct_log_le (by omega))
        (by rw [hLogZ]; exact mul_nonneg (by linarith) (by positivity))
    _ ≤ (m : ℝ)^3 * log (m : ℝ) / (5 * (m : ℝ)^10 * log (m : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by field_simp

noncomputable def retainedNormalizerFloor : ℝ :=
  (1 / (44 * exp 6)) / (2 * exp 1)

theorem retainedNormalizerFloor_pos : 0 < retainedNormalizerFloor := by
  unfold retainedNormalizerFloor
  positivity

theorem eventually_retainedNormalizer_lower :
    ∀ᶠ m : ℕ in atTop, retainedNormalizerFloor ≤
      P1059Research.normalizer (retainedPrimeWindow m) coefficientPrimeWeight
        (fun q => log q) := by
  let b : ℝ := 1 / (44 * exp 6)
  let c := retainedNormalizerFloor
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 < c := retainedNormalizerFloor_pos
  have hLogs := tendsto_log_natCast.eventually_ge_atTop (1 / c)
  filter_upwards [eventually_fullFactorialNormalizer_lower, hLogs,
    eventually_ge_atTop (4 : ℕ)] with m hFull hLogs hm
  let P := retainedPrimeWindow m
  let W := fullPrimeWindow m
  let L := log (lowPrimeCutoff m : ℝ)
  let D := W \ P
  have hSub : P ⊆ W := Finset.filter_subset _ _
  have hUnion : P ∪ D = W := Finset.union_sdiff_of_subset hSub
  have hDisjoint : Disjoint P D := Finset.disjoint_sdiff
  have hZ := hm.trans (Nat.le_pow (by norm_num) : m ≤ lowPrimeCutoff m)
  have hZr : (4 : ℝ) ≤ lowPrimeCutoff m := by exact_mod_cast hZ
  have hL0 : 0 < L := log_pos (by linarith)
  have hInv : 1 / L ≤ c := by
    have hEq : L = 10 * log (m : ℝ) := by simp [L, lowPrimeCutoff, Nat.cast_pow, log_pow]
    have hh : 1 / c ≤ L := by
      rw [hEq]
      linarith [log_natCast_nonneg m]
    simpa [one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hc) hh
  have hw (q : ℕ) (hq : q ∈ P ∪ D) : 0 ≤ coefficientPrimeWeight q := by
    rw [hUnion] at hq
    have hqq : (4 : ℝ) ≤ q := by
      exact_mod_cast hZ.trans (mem_auxiliaryPrimes.mp hq).2.1.le
    exact div_nonneg zero_le_one (by linarith)
  have ht (q : ℕ) (hq : q ∈ P ∪ D) : L ≤ log q := by
    rw [hUnion] at hq
    exact log_le_log (by linarith) (by exact_mod_cast (mem_auxiliaryPrimes.mp hq).2.1.le)
  have hOmit : ∑ q ∈ D, coefficientPrimeWeight q ≤ 1 := by
    have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have hBound : 1 ≤ 5 * (m : ℝ)^7 := by
      calc
        (1 : ℝ) ≤ 5 * 1^7 := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by norm_num)
    exact (omittedPrimeCost_le hm).trans (by rw [div_le_iff₀ (by positivity)]; simpa using hBound)
  have hNormalize := normalizer_union_le P D hDisjoint coefficientPrimeWeight
    (fun q => log q) L hL0 hw ht
  rw [hUnion] at hNormalize
  have hPnonneg :
      0 ≤ P1059Research.normalizer P coefficientPrimeWeight (fun q => log q) :=
    normalizer_nonneg P coefficientPrimeWeight (fun q => log q)
      (fun q hq => hw q (Finset.mem_union_left _ hq))
      (fun q hq => hL0.le.trans (ht q (Finset.mem_union_left _ hq)))
  have hCombined : b ≤ exp 1 *
      (P1059Research.normalizer P coefficientPrimeWeight (fun q => log q) + 1 / L) :=
    (hFull.trans
      (le_add_of_nonneg_right (one_div_pos.mpr hL0).le)).trans
      (hNormalize.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hOmit) (by positivity)))
  have hTwice : b = exp 1 * (2 * c) := by
    unfold c retainedNormalizerFloor b
    field_simp
  rw [hTwice] at hCombined
  have hClear := (mul_le_mul_iff_right₀ (exp_pos (1 : ℝ))).mp hCombined
  change c ≤ P1059Research.normalizer P coefficientPrimeWeight (fun q => log q)
  linarith

end P1059Research

namespace P1059Research

open Filter Finset Real LongGapsBetweenPrimes

noncomputable def coefficientLogHeight (m : ℕ) : ℝ := (m : ℝ) / 1000

theorem intervalTiltConstant_pos : 0 < intervalTiltConstant := by
  unfold intervalTiltConstant
  positivity

theorem eventually_primeEulerMoment_le :
    ∀ᶠ m : ℕ in atTop, ∀ P ⊆ fullPrimeWindow m, ∀ γ : ℝ,
      0 ≤ γ → γ ≤ 1000 / (m : ℝ) →
      primeEulerMoment P γ ≤ 2 * intervalTiltConstant * coefficientLogHeight m := by
  filter_upwards [eventually_primeCutoffs, tendsto_log_natCast.eventually_ge_atTop 1,
    eventually_ge_atTop (1000 : ℕ)] with m h hLog hm
  intro P hP γ hγ hγm
  let Z := lowPrimeCutoff m
  let Y := highPrimeCutoff m
  let L := coefficientLogHeight m
  have hmR : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hL : 1 ≤ L := by dsimp [L, coefficientLogHeight]; linarith
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast (show 0 < Z from by omega)
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y from by omega)
  have hLogY : log (Y : ℝ) ≤ L := by
    have hf : (Y : ℝ) ≤ exp L := Nat.floor_le (exp_pos L).le
    simpa only [Real.log_exp] using log_le_log hY0 hf
  have hLogZ : 1 ≤ log ((Z : ℝ) + 1) := by
    have hZeq : log (Z : ℝ) = 10 * log (m : ℝ) := by
      simp [Z, lowPrimeCutoff, Nat.cast_pow, log_pow]
    have hZle := log_le_log hZ0 (le_add_of_nonneg_right (b := (1 : ℝ)) zero_le_one)
    linarith
  have hγL : γ * L ≤ 1 := by
    calc
      _ ≤ (1000 / (m : ℝ)) * L := mul_le_mul_of_nonneg_right hγm (by linarith)
      _ = 1 := by dsimp [L, coefficientLogHeight]; field_simp
  have hγY : γ * log Y ≤ 1 := (mul_le_mul_of_nonneg_left hLogY hγ).trans hγL
  have hFraction : (1 + log Y) / log ((Z : ℝ) + 1) ≤ 2 * L := by
    rw [div_le_iff₀ (show 0 < log ((Z : ℝ) + 1) by linarith)]
    have hMul := mul_le_mul_of_nonneg_left hLogZ (show 0 ≤ 2 * L by linarith)
    linarith
  calc
    _ ≤ intervalTiltConstant * ((1 + log Y) / log ((Z : ℝ) + 1)) :=
      primeEulerInterval_le h.1 h.2.1 hP hγ hγY
    _ ≤ intervalTiltConstant * (2 * L) :=
      mul_le_mul_of_nonneg_left hFraction intervalTiltConstant_pos.le
    _ = _ := by change _ = 2 * intervalTiltConstant * L; ring

noncomputable def retainedDivisorSets (m : ℕ) : Finset (Finset ℕ) :=
  (retainedPrimeWindow m).powerset.erase ∅

noncomputable def coefficientDivisorWeight (S : Finset ℕ) : ℝ :=
  ∏ q ∈ S, coefficientPrimeWeight q

noncomputable def coefficientDivisorLog (S : Finset ℕ) : ℝ := ∑ q ∈ S, log q

theorem retainedDivisorNormalizer_eq (m : ℕ) :
    divisorNormalizer (retainedDivisorSets m) coefficientDivisorWeight coefficientDivisorLog =
      P1059Research.normalizer (retainedPrimeWindow m) coefficientPrimeWeight (fun q => log q) := by
  classical
  unfold divisorNormalizer retainedDivisorSets coefficientDivisorWeight coefficientDivisorLog
    P1059Research.normalizer
  have h := Finset.sum_erase_add (s := (retainedPrimeWindow m).powerset)
    (fun S => (∏ q ∈ S, coefficientPrimeWeight q) / (∑ q ∈ S, log q))
    (Finset.empty_mem_powerset (s := retainedPrimeWindow m))
  simpa only [Finset.sum_empty, div_zero, add_zero] using h

theorem retainedDivisorBounds {m : ℕ} (hm : 4 ≤ m) :
    (∀ S ∈ retainedDivisorSets m, 0 ≤ coefficientDivisorWeight S) ∧
      (∀ S ∈ retainedDivisorSets m, log (lowPrimeCutoff m : ℝ) ≤ coefficientDivisorLog S) := by
  let Z := lowPrimeCutoff m
  have hZ := hm.trans (Nat.le_pow (by norm_num) : m ≤ Z)
  have hZr : (4 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hLow (S : Finset ℕ) (hS : S ∈ retainedDivisorSets m) (q : ℕ) (hq : q ∈ S) :
      Z ≤ q := by
    have hs := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
    have hQ := (Finset.mem_filter.mp (hs hq)).1
    exact (mem_auxiliaryPrimes.mp hQ).2.1.le
  constructor
  · intro S hS
    refine Finset.prod_nonneg (fun q hq => div_nonneg zero_le_one ?_)
    have hqR : (Z : ℝ) ≤ q := by exact_mod_cast hLow S hS q hq
    linarith
  · intro S hS
    obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1
    calc
      _ ≤ log (q : ℝ) := log_le_log (by linarith) (by exact_mod_cast hLow S hS q hq)
      _ ≤ _ := Finset.single_le_sum (fun r _ => log_natCast_nonneg r) hq

noncomputable def retainedTiltConstant : ℝ :=
  exp 1 + 2 * intervalTiltConstant / retainedNormalizerFloor

theorem eventually_retainedTilt_bounds :
    ∀ᶠ m : ℕ in atTop, ∀ γ : ℝ, 0 ≤ γ → γ ≤ 1000 / (m : ℝ) →
      let s := retainedDivisorSets m
      let w := coefficientDivisorWeight
      let t := coefficientDivisorLog
      let b := divisorNormalizer s w t
      divisorMass s w t b γ ≤ retainedTiltConstant ∧
        divisorMoment s w t b γ ≤ divisorMoment s w t b 0 +
          γ * (retainedTiltConstant / retainedNormalizerFloor) := by
  filter_upwards [eventually_retainedNormalizer_lower, eventually_primeEulerMoment_le,
    eventually_ge_atTop (4 : ℕ)] with m hN hEuler hm
  intro γ hγ hγm
  dsimp only
  let s := retainedDivisorSets m
  let w := coefficientDivisorWeight
  let t := coefficientDivisorLog
  let b := divisorNormalizer s w t
  let b0 := retainedNormalizerFloor
  let L := coefficientLogHeight m
  let C := 2 * intervalTiltConstant
  have hb0 : 0 < b0 := retainedNormalizerFloor_pos
  have hb : b0 ≤ b := by dsimp [b, s, w, t]; rwa [retainedDivisorNormalizer_eq]
  have hbPos := hb0.trans_le hb
  have hC : 0 ≤ C := by dsimp [C]; positivity [intervalTiltConstant_pos]
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hL : 0 < L := by dsimp [L, coefficientLogHeight]; positivity
  have hγL : γ * L ≤ 1 := by
    calc
      _ ≤ (1000 / (m : ℝ)) * L := mul_le_mul_of_nonneg_right hγm hL.le
      _ = 1 := by dsimp [L, coefficientLogHeight]; field_simp
  have hZ := hm.trans (Nat.le_pow (by norm_num) : m ≤ lowPrimeCutoff m)
  have hZr : (4 : ℝ) ≤ lowPrimeCutoff m := by exact_mod_cast hZ
  have hw : ∀ S ∈ s, 0 ≤ w S := (retainedDivisorBounds hm).1
  have ht (S : Finset ℕ) (hS : S ∈ s) : 0 < t S :=
    (log_pos (by linarith : 1 < (lowPrimeCutoff m : ℝ))).trans_le
      ((retainedDivisorBounds hm).2 S hS)
  have hEulerSum : (∑ S ∈ s, w S * exp (γ * t S)) ≤ C * L := by
    calc
      _ ≤ ∑ S ∈ (retainedPrimeWindow m).powerset, w S * exp (γ * t S) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        intro S hS _
        refine mul_nonneg (Finset.prod_nonneg (fun q hq => div_nonneg zero_le_one ?_))
          (exp_pos _).le
        have hQ : (lowPrimeCutoff m : ℝ) ≤ q := by
          exact_mod_cast (mem_auxiliaryPrimes.mp
            ((Finset.mem_filter.mp ((Finset.mem_powerset.mp hS) hq)).1)).2.1.le
        linarith
      _ = primeEulerMoment (retainedPrimeWindow m) γ := primeEulerMoment_powerset _ _
      _ ≤ _ := hEuler _ (Finset.filter_subset _ _) _ hγ hγm
  change divisorMass s w t b γ ≤ retainedTiltConstant ∧
    divisorMoment s w t b γ ≤ divisorMoment s w t b 0 + γ * (retainedTiltConstant / b0)
  constructor
  · apply (divisorMass_le s w t b γ L hw ht hbPos hγ hL rfl).trans
    apply add_le_add (exp_le_exp.mpr hγL)
    calc
      _ ≤ C * L / (b * L) := div_le_div_of_nonneg_right hEulerSum (by positivity)
      _ = C / b := by field_simp
      _ ≤ C / b0 := div_le_div_of_nonneg_left hC hb0 hb
  · exact divisorMoment_le_uniform s w t b γ L b0 1 C hw ht hb0 hb hγ hL rfl hγL hEulerSum

end P1059Research

namespace P1059Research

open Finset LongGapsBetweenPrimes

theorem retainedFactorials_ne_zero {m q : ℕ} (hq : q ∈ retainedPrimeWindow m) (i : Fin m) :
    (((i.val + 1).factorial : ℕ) : ZMod q) ≠ 0 := by
  have h := mem_auxiliaryPrimes.mp (Finset.mem_filter.mp hq).1
  have hMq : m < q := (Nat.le_pow (by norm_num) : m ≤ lowPrimeCutoff m).trans_lt h.2.1
  intro hi
  have hle := h.1.dvd_factorial.mp ((ZMod.natCast_eq_zero_iff _ _).mp hi)
  have hBound := i.isLt
  omega

theorem retainedFactorials_injective {m q : ℕ} (hq : q ∈ retainedPrimeWindow m) :
    Function.Injective (fun i : Fin m => (((i.val + 1).factorial : ℕ) : ZMod q)) := by
  have hNo := (Finset.mem_filter.mp hq).2
  have hOrdered (i j : Fin m) (hij : i < j) :
      (((i.val + 1).factorial : ℕ) : ZMod q) ≠ (((j.val + 1).factorial : ℕ) : ZMod q) := by
    intro hEq
    have hle : (i.val + 1).factorial ≤ (j.val + 1).factorial :=
      Nat.factorial_le (Nat.succ_le_succ (show i.val ≤ j.val from le_of_lt hij))
    have hDiv := (Nat.modEq_iff_dvd' hle).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp hEq)
    exact hNo ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hDiv⟩
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (hOrdered i j hij h)
  · exact hij
  · exact False.elim (hOrdered j i hij h.symm)

end P1059Research

namespace P1059Research

open Filter Finset Real LongGapsBetweenPrimes

theorem subsetOccurrence_le {P : Finset ℕ} (w : ℕ → ℝ) (c : Finset ℕ → ℝ)
    {q : ℕ} (hq : q ∈ P) (hw : ∀ p ∈ P, 0 ≤ w p)
    (hc : ∀ S ∈ P.powerset, 0 ≤ c S)
    (hErase : ∀ S ∈ P.powerset, q ∈ S → c S ≤ c (S.erase q)) :
    (∑ S ∈ P.powerset.filter (fun S => q ∈ S), c S * ∏ p ∈ S, w p) ≤
      w q * ∑ S ∈ P.powerset, c S * ∏ p ∈ S, w p := by
  let W := P.powerset.filter (fun S => q ∈ S)
  let ρ (S : Finset ℕ) := ∏ p ∈ S, w p
  have hNonneg (S : Finset ℕ) (hS : S ∈ P.powerset) : 0 ≤ ρ S :=
    Finset.prod_nonneg (fun p hp => hw p (Finset.mem_powerset.mp hS hp))
  have hEraseMem (S : Finset ℕ) (hS : S ∈ P.powerset) : S.erase q ∈ P.powerset :=
    Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp hS))
  have hInjective : Set.InjOn (fun S : Finset ℕ => S.erase q) W :=
    (Finset.erase_injOn' q).mono (fun _ hS => (Finset.mem_filter.mp hS).2)
  have hImage : W.image (fun S => S.erase q) ⊆ P.powerset := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
    exact hEraseMem S (Finset.mem_filter.mp hS).1
  change (∑ S ∈ W, c S * ρ S) ≤ w q * ∑ S ∈ P.powerset, c S * ρ S
  calc
    _ ≤ ∑ S ∈ W, w q * (c (S.erase q) * ρ (S.erase q)) := by
      refine Finset.sum_le_sum (fun S hS => ?_)
      obtain ⟨hSP, hSq⟩ := Finset.mem_filter.mp hS
      have hRho : ρ S = w q * ρ (S.erase q) := (Finset.mul_prod_erase S w hSq).symm
      rw [hRho, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hErase S hSP hSq) (hNonneg _ (hEraseMem S hSP)))
        (hw q hq)
    _ = w q * ∑ T ∈ W.image (fun S => S.erase q), c T * ρ T := by
      rw [Finset.mul_sum, Finset.sum_image hInjective]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hImage (fun S hS _ => mul_nonneg (hc S hS) (hNonneg S hS)))
      (hw q hq)

noncomputable def signedDivisorCoefficient (b : ℝ) (S : Finset ℕ) : ℝ :=
  if S = ∅ then 1 else -(1 / (b * coefficientDivisorLog S))

theorem signedDivisorCoefficient_abs_of_nonempty {m : ℕ} (hm : 4 ≤ m)
    {b : ℝ} (hb : 0 < b) {S : Finset ℕ} (hS : S ∈ retainedDivisorSets m) :
    |signedDivisorCoefficient b S| = 1 / (b * coefficientDivisorLog S) := by
  have hZ := hm.trans (Nat.le_pow (by norm_num) : m ≤ lowPrimeCutoff m)
  have hZr : (4 : ℝ) ≤ lowPrimeCutoff m := by exact_mod_cast hZ
  have ht := (log_pos (by linarith : 1 < (lowPrimeCutoff m : ℝ))).trans_le
    ((retainedDivisorBounds hm).2 S hS)
  rw [signedDivisorCoefficient, ite_eq_right (Finset.mem_erase.mp hS).1, abs_neg,
    abs_of_pos (one_div_pos.mpr (mul_pos hb ht))]

theorem retainedCoefficientMass {m : ℕ} (hm : 4 ≤ m) {b : ℝ} (hb : 0 < b)
    (hNorm : divisorNormalizer (retainedDivisorSets m) coefficientDivisorWeight coefficientDivisorLog = b) :
    (∑ S ∈ (retainedPrimeWindow m).powerset,
      |signedDivisorCoefficient b S| * coefficientDivisorWeight S) = 2 ∧
    (∑ S ∈ (retainedPrimeWindow m).powerset,
      signedDivisorCoefficient b S * coefficientDivisorWeight S) = 0 := by
  let P := (retainedPrimeWindow m).powerset
  have hEmpty : (∅ : Finset ℕ) ∈ P := Finset.empty_mem_powerset _
  have hMass := divisorNormalizer_mass (retainedDivisorSets m) coefficientDivisorWeight
    coefficientDivisorLog b hb hNorm
  have hAbs : (∑ S ∈ retainedDivisorSets m,
      |signedDivisorCoefficient b S| * coefficientDivisorWeight S) = 1 := by
    rw [← hMass]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    rw [signedDivisorCoefficient_abs_of_nonempty hm hb hS]
    ring
  have hSigned : (∑ S ∈ retainedDivisorSets m,
      signedDivisorCoefficient b S * coefficientDivisorWeight S) = -1 := by
    rw [← hMass, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun S hS => ?_)
    rw [signedDivisorCoefficient, ite_eq_right (Finset.mem_erase.mp hS).1]
    ring
  constructor
  · rw [← Finset.sum_erase_add _ _ hEmpty]
    change (∑ S ∈ retainedDivisorSets m,
      |signedDivisorCoefficient b S| * coefficientDivisorWeight S) + _ = 2
    rw [hAbs]
    norm_num [signedDivisorCoefficient, coefficientDivisorWeight]
  · rw [← Finset.sum_erase_add _ _ hEmpty]
    change (∑ S ∈ retainedDivisorSets m,
      signedDivisorCoefficient b S * coefficientDivisorWeight S) + _ = 0
    rw [hSigned]
    norm_num [signedDivisorCoefficient, coefficientDivisorWeight]

theorem retainedTiltedCoefficientSums {m : ℕ} (hm : 4 ≤ m) {b : ℝ} (hb : 0 < b) (γ : ℝ) :
    (∑ S ∈ (retainedPrimeWindow m).powerset, |signedDivisorCoefficient b S| *
      coefficientDivisorWeight S * exp (γ * coefficientDivisorLog S)) =
      1 + divisorMass (retainedDivisorSets m) coefficientDivisorWeight coefficientDivisorLog b γ ∧
    (∑ S ∈ (retainedPrimeWindow m).powerset, (signedDivisorCoefficient b S)^2 *
      coefficientDivisorWeight S * exp (γ * coefficientDivisorLog S)) =
      divisorMoment (retainedDivisorSets m) coefficientDivisorWeight coefficientDivisorLog b γ := by
  let P := (retainedPrimeWindow m).powerset
  have hEmpty : (∅ : Finset ℕ) ∈ P := Finset.empty_mem_powerset _
  have hAbs : (∑ S ∈ retainedDivisorSets m, |signedDivisorCoefficient b S| *
      coefficientDivisorWeight S * exp (γ * coefficientDivisorLog S)) =
      divisorMass (retainedDivisorSets m) coefficientDivisorWeight coefficientDivisorLog b γ := by
    refine Finset.sum_congr rfl (fun S hS => ?_)
    rw [signedDivisorCoefficient_abs_of_nonempty hm hb hS]
    ring
  have hSquared : (∑ S ∈ retainedDivisorSets m, (signedDivisorCoefficient b S)^2 *
      coefficientDivisorWeight S * exp (γ * coefficientDivisorLog S)) =
      ∑ S ∈ retainedDivisorSets m, coefficientDivisorWeight S / (b * coefficientDivisorLog S)^2 *
        exp (γ * coefficientDivisorLog S) := by
    refine Finset.sum_congr rfl (fun S hS => ?_)
    rw [signedDivisorCoefficient, ite_eq_right (Finset.mem_erase.mp hS).1]
    ring
  constructor
  · rw [← Finset.sum_erase_add _ _ hEmpty]
    change (∑ S ∈ retainedDivisorSets m, |signedDivisorCoefficient b S| *
      coefficientDivisorWeight S * exp (γ * coefficientDivisorLog S)) + _ = _
    rw [hAbs]
    simp [signedDivisorCoefficient, coefficientDivisorWeight, coefficientDivisorLog, add_comm]
  · rw [← Finset.sum_erase_add _ _ hEmpty]
    change (∑ S ∈ retainedDivisorSets m, (signedDivisorCoefficient b S)^2 *
      coefficientDivisorWeight S * exp (γ * coefficientDivisorLog S)) + _ = _
    rw [hSquared]
    simp [add_comm, signedDivisorCoefficient, coefficientDivisorWeight, coefficientDivisorLog,
      divisorMoment]

theorem eventually_retainedCoefficientOccurrence_le :
    ∀ᶠ m : ℕ in atTop,
      let P := retainedPrimeWindow m
      let b := divisorNormalizer (retainedDivisorSets m) coefficientDivisorWeight coefficientDivisorLog
      let a := signedDivisorCoefficient b
      (∀ S ∈ P.powerset, |a S| ≤ 1) ∧
      (∀ q ∈ P,
        (∑ S ∈ P.powerset.filter (fun S => q ∈ S), |a S| * coefficientDivisorWeight S) ≤
          2 * coefficientPrimeWeight q ∧
        (∑ S ∈ P.powerset.filter (fun S => q ∈ S), (a S)^2 * coefficientDivisorWeight S) ≤
          2 * coefficientPrimeWeight q) := by
  filter_upwards [eventually_retainedNormalizer_lower, eventually_ge_atTop (4 : ℕ),
    tendsto_log_natCast.eventually_ge_atTop (1 / retainedNormalizerFloor)] with m hB hm hLog
  dsimp only
  let P := retainedPrimeWindow m
  let b := divisorNormalizer (retainedDivisorSets m) coefficientDivisorWeight coefficientDivisorLog
  let a := signedDivisorCoefficient b
  let b0 := retainedNormalizerFloor
  have hb0 : 0 < b0 := retainedNormalizerFloor_pos
  have hbB : b0 ≤ b := by dsimp [b]; rwa [retainedDivisorNormalizer_eq]
  have hb := hb0.trans_le hbB
  have hLogZ : 1 / b0 ≤ log (lowPrimeCutoff m : ℝ) := by
    simp only [lowPrimeCutoff, Nat.cast_pow, log_pow, Nat.cast_ofNat]
    linarith [log_natCast_nonneg m]
  have hWeight (q : ℕ) (hq : q ∈ P) : 0 ≤ coefficientPrimeWeight q := by
    have hZ := hm.trans (Nat.le_pow (by norm_num) : m ≤ lowPrimeCutoff m)
    have hqR : (4 : ℝ) ≤ q := by
      exact_mod_cast hZ.trans (mem_auxiliaryPrimes.mp (Finset.mem_filter.mp hq).1).2.1.le
    exact div_nonneg zero_le_one (by linarith)
  have hUnit (S : Finset ℕ) (hS : S ∈ P.powerset) : |a S| ≤ 1 := by
    by_cases hEmpty : S = ∅
    · simp [a, signedDivisorCoefficient, hEmpty]
    have hs : S ∈ retainedDivisorSets m := Finset.mem_erase.mpr ⟨hEmpty, hS⟩
    rw [show a S = signedDivisorCoefficient b S from rfl,
      signedDivisorCoefficient_abs_of_nonempty hm hb hs]
    have ht := hLogZ.trans ((retainedDivisorBounds hm).2 S hs)
    have ht0 := (one_div_pos.mpr hb0).trans_le ht
    have hMul : 1 ≤ b * coefficientDivisorLog S := by
      calc
        _ = b0 * (1 / b0) := by field_simp
        _ ≤ b0 * coefficientDivisorLog S := mul_le_mul_of_nonneg_left ht hb0.le
        _ ≤ _ := mul_le_mul_of_nonneg_right hbB ht0.le
    exact (div_le_iff₀ (mul_pos hb ht0)).mpr (by simpa using hMul)
  refine ⟨hUnit, ?_⟩
  intro q hq
  have hErase (S : Finset ℕ) (hS : S ∈ P.powerset) (hqS : q ∈ S) :
      |a S| ≤ |a (S.erase q)| := by
    by_cases he : S.erase q = ∅
    · simpa [a, signedDivisorCoefficient, he] using hUnit S hS
    have hS0 : S ≠ ∅ := Finset.ne_empty_of_mem hqS
    have hSN : S ∈ retainedDivisorSets m := Finset.mem_erase.mpr ⟨hS0, hS⟩
    have hEN : S.erase q ∈ retainedDivisorSets m :=
      Finset.mem_erase.mpr ⟨he, Finset.mem_powerset.mpr
        ((Finset.erase_subset _ _).trans (Finset.mem_powerset.mp hS))⟩
    have hLog := (retainedDivisorBounds hm).2 (S.erase q) hEN
    have ht0 := (one_div_pos.mpr hb0).trans_le (hLogZ.trans hLog)
    have hMono : coefficientDivisorLog (S.erase q) ≤ coefficientDivisorLog S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun p _ _ => log_natCast_nonneg p)
    simp only [a, signedDivisorCoefficient_abs_of_nonempty hm hb hSN,
      signedDivisorCoefficient_abs_of_nonempty hm hb hEN]
    exact one_div_le_one_div_of_le (mul_pos hb ht0) (mul_le_mul_of_nonneg_left hMono hb.le)
  have hAbs := subsetOccurrence_le coefficientPrimeWeight (fun S => |a S|) hq hWeight
    (fun S _ => abs_nonneg _) hErase
  change (∑ S ∈ P.powerset.filter (fun S => q ∈ S), |a S| * coefficientDivisorWeight S) ≤
    coefficientPrimeWeight q * ∑ S ∈ P.powerset, |a S| * coefficientDivisorWeight S at hAbs
  rw [(retainedCoefficientMass hm hb rfl).1, mul_comm] at hAbs
  refine ⟨hAbs, (Finset.sum_le_sum ?_).trans hAbs⟩
  intro S hS
  have hs := (Finset.mem_filter.mp hS).1
  have hSq : (a S)^2 ≤ |a S| := calc
    _ = |a S| * |a S| := by rw [← pow_two, sq_abs]
    _ ≤ |a S| * 1 := mul_le_mul_of_nonneg_left (hUnit S hs) (abs_nonneg _)
    _ = _ := mul_one _
  exact mul_le_mul_of_nonneg_right hSq (Finset.prod_nonneg
    (fun p hp => hWeight p (Finset.mem_powerset.mp hs hp)))

end P1059Research

namespace P1059Research

open Filter Finset Real LongGapsBetweenPrimes

def underlyingPrimeSet (P : Finset ℕ) (s : Finset (↥P)) : Finset ℕ :=
  s.map (Function.Embedding.subtype fun q => q ∈ P)

theorem underlyingPrimeSet_mem {P : Finset ℕ} (s : Finset (↥P)) :
    underlyingPrimeSet P s ∈ P.powerset :=
  Finset.mem_powerset.mpr (Finset.map_subtype_subset s)

theorem mem_underlyingPrimeSet {P : Finset ℕ} (q : ↥P) (s : Finset (↥P)) :
    q.val ∈ underlyingPrimeSet P s ↔ q ∈ s := by
  constructor
  · intro hq
    obtain ⟨p, hp, he⟩ := Finset.mem_map.mp hq
    exact (Subtype.ext he) ▸ hp
  · intro hq
    exact Finset.mem_map.mpr ⟨q, hq, rfl⟩

theorem sum_underlyingPrimeSet (P : Finset ℕ) (f : Finset ℕ → ℝ) :
    ∑ s : Finset (↥P), f (underlyingPrimeSet P s) = ∑ S ∈ P.powerset, f S := by
  classical
  refine Finset.sum_bij (fun s _ => underlyingPrimeSet P s) (fun s _ => underlyingPrimeSet_mem s)
    (fun _ _ _ _ h => Finset.map_injective _ h) ?_ (fun _ _ => rfl)
  intro S hS
  let e := Equiv.finsetSubtypeComm (fun q => q ∈ P)
  obtain ⟨s, hs⟩ := e.surjective ⟨S, Finset.mem_powerset.mp hS⟩
  exact ⟨s, Finset.mem_univ _, congrArg Subtype.val hs⟩

theorem sum_underlyingPrimeSet_filter {P : Finset ℕ} (q : ↥P) (f : Finset ℕ → ℝ) :
    ∑ s : Finset (↥P) with q ∈ s, f (underlyingPrimeSet P s) =
      ∑ S ∈ P.powerset.filter (fun S => q.val ∈ S), f S := by
  classical
  simp only [Finset.sum_filter, ← mem_underlyingPrimeSet q]
  exact sum_underlyingPrimeSet P (fun S => if q.val ∈ S then f S else 0)

noncomputable def labeledSieveCoefficient (m : ℕ) (s : Finset (↥(retainedPrimeWindow m))) : ℝ :=
  signedDivisorCoefficient
    (divisorNormalizer (retainedDivisorSets m) coefficientDivisorWeight coefficientDivisorLog)
    (underlyingPrimeSet _ s)

theorem underlyingPrimeSet_weight {P : Finset ℕ} (s : Finset (↥P)) :
    coefficientDivisorWeight (underlyingPrimeSet P s) = ∏ q ∈ s, coefficientPrimeWeight q.val :=
  Finset.prod_map _ _ _

theorem underlyingPrimeSet_log {P : Finset ℕ} (s : Finset (↥P)) :
    coefficientDivisorLog (underlyingPrimeSet P s) = ∑ q ∈ s, log (q.val : ℝ) :=
  Finset.sum_map _ _ _

theorem labeledSieveCoefficient_empty (m : ℕ) : labeledSieveCoefficient m ∅ = 1 := by
  simp [labeledSieveCoefficient, signedDivisorCoefficient, underlyingPrimeSet]

theorem labeledSieveCoefficient_nonpos {m : ℕ} (hm : 4 ≤ m)
    (hB : 0 < divisorNormalizer (retainedDivisorSets m) coefficientDivisorWeight coefficientDivisorLog)
    {s : Finset (↥(retainedPrimeWindow m))} (hs : s ≠ ∅) : labeledSieveCoefficient m s ≤ 0 := by
  let S := underlyingPrimeSet (retainedPrimeWindow m) s
  have hS : S ≠ ∅ := by simpa [S, underlyingPrimeSet] using hs
  have hN : S ∈ retainedDivisorSets m := Finset.mem_erase.mpr ⟨hS, underlyingPrimeSet_mem s⟩
  have hLog := (retainedDivisorBounds hm).2 S hN
  have hZ := hm.trans (Nat.le_pow (by norm_num) : m ≤ lowPrimeCutoff m)
  have hZr : (4 : ℝ) ≤ lowPrimeCutoff m := by exact_mod_cast hZ
  have ht := (log_pos (show 1 < (lowPrimeCutoff m : ℝ) by linarith)).trans_le hLog
  rw [labeledSieveCoefficient, signedDivisorCoefficient, ite_eq_right hS]
  exact neg_nonpos.mpr (one_div_pos.mpr (mul_pos hB ht)).le

set_option maxHeartbeats 800000 in
theorem eventually_labeledSieveCoefficient_bounds :
    ∀ᶠ m : ℕ in atTop,
      let Q := ↥(retainedPrimeWindow m)
      let c := labeledSieveCoefficient m
      let mass (s : Finset Q) := ∏ q ∈ s, coefficientPrimeWeight q.val
      let cost (s : Finset Q) := ∑ q ∈ s, log (q.val : ℝ)
      c ∅ = 1 ∧ (∀ s, s ≠ ∅ → c s ≤ 0) ∧ (∀ s, |c s| ≤ 1) ∧
      (∑ s, c s * mass s) = 0 ∧ (∑ s, |c s| * mass s) = 2 ∧
      (∀ q : Q,
        (∑ s : Finset Q with q ∈ s, |c s| * mass s) ≤ 2 * coefficientPrimeWeight q.val ∧
        (∑ s : Finset Q with q ∈ s, (c s)^2 * mass s) ≤ 2 * coefficientPrimeWeight q.val) ∧
      (∀ γ : ℝ, 0 ≤ γ → γ ≤ 1000 / (m : ℝ) →
        (∑ s, |c s| * mass s * exp (γ * cost s)) ≤ 1 + retainedTiltConstant ∧
        (∑ s, (c s)^2 * mass s * exp (γ * cost s)) ≤ (∑ s, (c s)^2 * mass s) +
          γ * (retainedTiltConstant / retainedNormalizerFloor)) := by
  classical
  filter_upwards [eventually_retainedNormalizer_lower, eventually_retainedCoefficientOccurrence_le,
    eventually_retainedTilt_bounds, eventually_ge_atTop (4 : ℕ)] with m hB hOcc hTilt hm
  dsimp only
  let P := retainedPrimeWindow m
  let Q := ↥P
  let c := labeledSieveCoefficient m
  let mass (s : Finset Q) := ∏ q ∈ s, coefficientPrimeWeight q.val
  let cost (s : Finset Q) := ∑ q ∈ s, log (q.val : ℝ)
  let b := divisorNormalizer (retainedDivisorSets m) coefficientDivisorWeight coefficientDivisorLog
  have hb : 0 < b := retainedNormalizerFloor_pos.trans_le (by dsimp [b]; rwa [retainedDivisorNormalizer_eq])
  have hc (s : Finset Q) : c s = signedDivisorCoefficient b (underlyingPrimeSet P s) := rfl
  have hMass (s : Finset Q) : mass s = coefficientDivisorWeight (underlyingPrimeSet P s) :=
    (underlyingPrimeSet_weight s).symm
  have hCost (s : Finset Q) : cost s = coefficientDivisorLog (underlyingPrimeSet P s) :=
    (underlyingPrimeSet_log s).symm
  have hSignedAbs := retainedCoefficientMass hm hb rfl
  refine ⟨labeledSieveCoefficient_empty m, fun s hs => labeledSieveCoefficient_nonpos hm hb hs,
    fun s => hOcc.1 _ (underlyingPrimeSet_mem s), ?_, ?_, ?_, ?_⟩
  · change (∑ s, c s * mass s) = 0
    simp_rw [hc, hMass]
    rw [sum_underlyingPrimeSet P (fun S => signedDivisorCoefficient b S * coefficientDivisorWeight S)]
    exact hSignedAbs.2
  · change (∑ s, |c s| * mass s) = 2
    simp_rw [hc, hMass]
    rw [sum_underlyingPrimeSet P (fun S => |signedDivisorCoefficient b S| * coefficientDivisorWeight S)]
    exact hSignedAbs.1
  · intro q
    change (∑ s : Finset Q with q ∈ s, |c s| * mass s) ≤ 2 * coefficientPrimeWeight q.val ∧
      (∑ s : Finset Q with q ∈ s, (c s)^2 * mass s) ≤ 2 * coefficientPrimeWeight q.val
    simp_rw [hc, hMass]
    rw [sum_underlyingPrimeSet_filter q (fun S => |signedDivisorCoefficient b S| * coefficientDivisorWeight S),
      sum_underlyingPrimeSet_filter q (fun S => (signedDivisorCoefficient b S)^2 * coefficientDivisorWeight S)]
    exact hOcc.2 q.val q.property
  · intro γ hγ hγm
    change (∑ s, |c s| * mass s * exp (γ * cost s)) ≤ 1 + retainedTiltConstant ∧
      (∑ s, (c s)^2 * mass s * exp (γ * cost s)) ≤ (∑ s, (c s)^2 * mass s) +
        γ * (retainedTiltConstant / retainedNormalizerFloor)
    have hAbsTilt (δ : ℝ) : (∑ s, |c s| * mass s * exp (δ * cost s)) =
        1 + divisorMass (retainedDivisorSets m) coefficientDivisorWeight coefficientDivisorLog b δ := by
      simp_rw [hc, hMass, hCost]
      rw [sum_underlyingPrimeSet P (fun S => |signedDivisorCoefficient b S| *
        coefficientDivisorWeight S * exp (δ * coefficientDivisorLog S))]
      exact (retainedTiltedCoefficientSums hm hb δ).1
    have hSqTilt (δ : ℝ) : (∑ s, (c s)^2 * mass s * exp (δ * cost s)) =
        divisorMoment (retainedDivisorSets m) coefficientDivisorWeight coefficientDivisorLog b δ := by
      simp_rw [hc, hMass, hCost]
      rw [sum_underlyingPrimeSet P (fun S => (signedDivisorCoefficient b S)^2 *
        coefficientDivisorWeight S * exp (δ * coefficientDivisorLog S))]
      exact (retainedTiltedCoefficientSums hm hb δ).2
    have hSqZero := hSqTilt 0
    simp only [zero_mul, exp_zero, mul_one] at hSqZero
    rw [hAbsTilt, hSqTilt, hSqZero]
    exact ⟨add_le_add_right (hTilt γ hγ hγm).1 1, (hTilt γ hγ hγm).2⟩

end P1059Research

namespace P1059Research

open Filter Finset Real LongGapsBetweenPrimes

theorem retainedPrimeBounds {m : ℕ} (hm : 4 ≤ m) (q : ↥(retainedPrimeWindow m)) :
    q.val.Prime ∧ m < q.val ∧ lowPrimeCutoff m < q.val ∧ q.val ≤ highPrimeCutoff m ∧
      0 < coefficientPrimeWeight q.val ∧ coefficientPrimeWeight q.val ≤ 1 ∧
      coefficientPrimeWeight q.val ≤ 2 / (m : ℝ)^10 := by
  have hq := mem_auxiliaryPrimes.mp (Finset.mem_filter.mp q.property).1
  have hmZ : m ≤ lowPrimeCutoff m := Nat.le_pow (by norm_num)
  have hZ : (4 : ℝ) ≤ lowPrimeCutoff m := by exact_mod_cast hm.trans hmZ
  have hqz : (lowPrimeCutoff m : ℝ) ≤ q.val := by exact_mod_cast hq.2.1.le
  have hden : 0 < (q.val : ℝ) - 2 := by linarith
  have hZ0 : (0 : ℝ) < lowPrimeCutoff m := by linarith
  refine ⟨hq.1, hmZ.trans_lt hq.2.1, hq.2.1, hq.2.2, one_div_pos.mpr hden, ?_, ?_⟩
  · change 1 / ((q.val : ℝ) - 2) ≤ 1
    exact (div_le_iff₀ hden).mpr (by linarith)
  · have hBound : 1 / ((q.val : ℝ) - 2) ≤ 2 / (lowPrimeCutoff m : ℝ) :=
      (div_le_div_iff₀ hden hZ0).mpr (by linarith)
    simpa only [coefficientPrimeWeight, lowPrimeCutoff, Nat.cast_pow] using hBound

theorem primeWeightSquareSum_le {Z Y : ℕ} (hZ : 4 ≤ Z) (hZY : Z ≤ Y)
    {P : Finset ℕ} (hP : P ⊆ auxiliaryPrimes Z Y) :
    (∑ q ∈ P, (2 * coefficientPrimeWeight q)^2) ≤ 8 / (Z : ℝ) := by
  let f (n : ℕ) : ℝ := 1 / ((n : ℝ) - 3)
  let I := Ico (Z + 1) (Y + 1)
  have hZR : (4 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hY : (4 : ℝ) ≤ Y := by exact_mod_cast hZ.trans hZY
  have hPI : P ⊆ I := by
    intro q hq
    exact Finset.mem_Ico.mpr ⟨(mem_auxiliaryPrimes.mp (hP hq)).2.1,
      Nat.lt_succ_of_le (mem_auxiliaryPrimes.mp (hP hq)).2.2⟩
  have hTel : (∑ q ∈ I, (f q - f (q + 1))) = f (Z + 1) - f (Y + 1) := by
    change (∑ q ∈ Ico (Z+1) (Y+1), (f q - f (q+1))) = _
    rw [Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hZY), Finset.sum_range_sub', Finset.sum_range_sub']
    ring
  calc
    _ ≤ ∑ q ∈ I, (2 * coefficientPrimeWeight q)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hPI (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ q ∈ I, 4 * (f q - f (q + 1)) := by
      refine Finset.sum_le_sum (fun q hq => ?_)
      have hqR : (Z : ℝ) ≤ q := by exact_mod_cast (Nat.le_of_succ_le (Finset.mem_Ico.mp hq).1)
      have h2 : (0 : ℝ) < q - 2 := by linarith
      have h3 : (0 : ℝ) < q - 3 := by linarith
      calc
        _ = 4 / ((q : ℝ) - 2)^2 := by
          unfold coefficientPrimeWeight
          rw [mul_pow, div_pow, one_pow, ← mul_div_assoc]
          norm_num
        _ ≤ 4 / (((q : ℝ) - 3) * ((q : ℝ) - 2)) :=
          div_le_div_of_nonneg_left (by norm_num) (mul_pos h3 h2) (by nlinarith)
        _ = _ := by
          simp only [f, Nat.cast_add, Nat.cast_one]
          rw [show (q : ℝ) + 1 - 3 = q - 2 by ring]
          field_simp
          ring
    _ = 4 * (f (Z + 1) - f (Y + 1)) := by rw [← Finset.mul_sum, hTel]
    _ ≤ 4 * f (Z + 1) := by
      have hf : 0 ≤ f (Y + 1) := by
        simp only [f, Nat.cast_add, Nat.cast_one]
        exact div_nonneg zero_le_one (by linarith)
      linarith
    _ = 4 / ((Z : ℝ) - 2) := by
      simp only [f, Nat.cast_add, Nat.cast_one]
      rw [show (Z : ℝ) + 1 - 3 = Z - 2 by ring]
      ring
    _ ≤ 8 / (Z : ℝ) := by
      have hDen : (0 : ℝ) < (Z : ℝ) - 2 := by linarith
      have hZ0 : (0 : ℝ) < Z := by linarith
      exact (div_le_div_iff₀ hDen hZ0).mpr (by linarith)

theorem eventually_retainedPrimeWeightSquareSum_le :
    ∀ᶠ m : ℕ in atTop,
      (∑ q : ↥(retainedPrimeWindow m), (2 * coefficientPrimeWeight q.val)^2) ≤ 8 / (m : ℝ)^10 := by
  filter_upwards [eventually_primeCutoffs] with m hm
  change ∑ q ∈ (retainedPrimeWindow m).attach, (2 * coefficientPrimeWeight q.val)^2 ≤ _
  rw [Finset.sum_attach (retainedPrimeWindow m) (fun q => (2 * coefficientPrimeWeight q)^2)]
  simpa only [lowPrimeCutoff, Nat.cast_pow] using
    primeWeightSquareSum_le (P := retainedPrimeWindow m) hm.1 hm.2.1 (Finset.filter_subset _ _)

theorem eventually_labeledSquaredOccurrenceSum_le :
    ∀ᶠ m : ℕ in atTop,
      let Q := ↥(retainedPrimeWindow m)
      let w (s : Finset Q) := (labeledSieveCoefficient m s)^2 * ∏ q ∈ s, coefficientPrimeWeight q.val
      (∑ q : Q, (∑ s : Finset Q with q ∈ s, w s)^2) ≤ 8 / (m : ℝ)^10 := by
  filter_upwards [eventually_labeledSieveCoefficient_bounds,
    eventually_retainedPrimeWeightSquareSum_le, eventually_ge_atTop (4 : ℕ)] with m hC hSum hm
  obtain ⟨_, _, _, _, _, hOcc, _⟩ := hC
  dsimp only
  refine (Finset.sum_le_sum (fun q _ => ?_)).trans hSum
  apply pow_le_pow_left₀ _ (hOcc q).2
  apply Finset.sum_nonneg
  intro s _
  refine mul_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun r _ => ?_))
  obtain ⟨_, _, _, _, hr, _, _⟩ := retainedPrimeBounds hm r
  exact hr.le

end P1059Research
end

/- Comparison with primes in the factorial window -/
section
open scoped BigOperators
open Finset

namespace FactorialAvoidance

def primeWindow (X : ℕ) : Finset ℕ :=
  (Ioc (2 * X) (3 * X)).filter Nat.Prime

def reducedResidues (m : ℕ) : Finset ℕ :=
  (range m).filter fun a => a.Coprime m

noncomputable def windowTheta (X m a : ℕ) : ℝ :=
  ∑ p ∈ (primeWindow X).filter (fun p => Nat.mod p m = a), Real.log (p : ℝ)

private def prefixClass (y m a : ℕ) : Finset ℕ :=
  (range (y + 1)).filter (fun n => Nat.mod n m = a)

private def windowClass (X m a : ℕ) : Finset ℕ :=
  (Ioc (2 * X) (3 * X)).filter (fun n => Nat.mod n m = a)

private theorem prefix_partition (X m a : ℕ) :
    prefixClass (3 * X) m a = prefixClass (2 * X) m a ∪ windowClass X m a := by
  ext n
  simp only [prefixClass, windowClass, mem_filter, mem_range, mem_union, mem_Ioc]
  omega

private theorem prefix_window_disjoint (X m a : ℕ) :
    Disjoint (prefixClass (2 * X) m a) (windowClass X m a) := by
  rw [Finset.disjoint_left]
  intro n hn hw
  simp only [prefixClass, mem_filter, mem_range] at hn
  simp only [windowClass, mem_filter, mem_Ioc] at hw
  omega

private theorem window_theta_difference (X m a : ℕ) :
    (∑ n ∈ windowClass X m a, ArithmeticFunction.vonMangoldt n) -
        windowTheta X m a =
      ∑ n ∈ (windowClass X m a).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n := by
  classical
  have hset :
      (primeWindow X).filter (fun p => Nat.mod p m = a) =
        (windowClass X m a).filter Nat.Prime := by
    ext n
    simp only [primeWindow, windowClass, mem_filter, mem_Ioc]
    tauto
  rw [windowTheta, hset, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : n.Prime
  · simp [hn, ArithmeticFunction.vonMangoldt_apply_prime]
  · simp [hn]

theorem window_progression_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X m a : ℕ, 2 ≤ X → 0 < m → a < m → a.Coprime m →
      |windowTheta X m a - (X : ℝ) / (m.totient : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (6 * (m : ℝ) * (X : ℝ))) ^ 2 := by
  obtain ⟨C, hC, hprog⟩ :=
    Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨4 * C + 4, by positivity, ?_⟩
  intro X m a hX hm ha hcop
  let L := Real.log (6 * (m : ℝ) * (X : ℝ))
  let H := Real.sqrt (X : ℝ)
  let D : ℝ := ∑ n ∈ windowClass X m a, ArithmeticFunction.vonMangoldt n
  let E : ℝ := D - windowTheta X m a
  let u : ℝ := (X : ℝ) / (m.totient : ℝ)
  have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hL : 1 ≤ L := by
    have hlo := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlo
    have h4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact h4.trans (Real.log_le_log (by norm_num) (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hmR) (by linarith : 0 ≤ (X : ℝ))]))
  have hLnn : 0 ≤ L := by linarith
  have hL2 : L ≤ L ^ 2 := by
    nlinarith [mul_nonneg hLnn (sub_nonneg.mpr hL)]
  have h3log : Real.log (3 * (X : ℝ)) ≤ L := by
    apply Real.log_le_log (by positivity)
    nlinarith
  have h3sqrt : Real.sqrt (3 * (X : ℝ)) ≤ 2 * H := by
    calc
      _ ≤ Real.sqrt (4 * (X : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num [H]
  have hProg (b : ℕ) (hb : b = 2 ∨ b = 3) :
      |(∑ n ∈ prefixClass (b * X) m a, ArithmeticFunction.vonMangoldt n) -
          (b : ℝ) * u| ≤ 2 * C * H * L ^ 2 := by
    have hb2 : 2 ≤ b := by omega
    have hb3 : b ≤ 3 := by omega
    have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb2
    have hbR' : (b : ℝ) ≤ 3 := by exact_mod_cast hb3
    have hxb : 2 ≤ b * X := by
      nlinarith
    have hp := hprog m a (b * X) hm hcop hxb
    rw [Nat.mod_eq_of_lt ha] at hp
    change |(∑ n ∈ prefixClass (b * X) m a, ArithmeticFunction.vonMangoldt n) -
      ((b * X : ℕ) : ℝ) / (m.totient : ℝ)| ≤ _ at hp
    push_cast at hp
    rw [mul_div_assoc] at hp
    have hsqrt : Real.sqrt ((b : ℝ) * (X : ℝ)) ≤ 2 * H :=
      (Real.sqrt_le_sqrt (by gcongr)).trans h3sqrt
    have hlog : Real.log (2 * (m : ℝ) * ((b : ℝ) * (X : ℝ))) ≤ L := by
      apply Real.log_le_log (by positivity)
      calc
        _ ≤ 2 * (m : ℝ) * (3 * (X : ℝ)) := by gcongr
        _ = _ := by ring
    have hlognn : 0 ≤ Real.log (2 * (m : ℝ) * ((b : ℝ) * (X : ℝ))) := by
      apply Real.log_nonneg
      calc
        _ ≤ 2 * (1 : ℝ) * (2 * 2) := by norm_num
        _ ≤ _ := by gcongr
    calc
      _ ≤ C * Real.sqrt ((b : ℝ) * (X : ℝ)) *
          (Real.log (2 * (m : ℝ) * ((b : ℝ) * (X : ℝ)))) ^ 2 := by
        simpa only [u] using hp
      _ ≤ C * (2 * H) * L ^ 2 := by gcongr
      _ = _ := by ring
  have hDiscrepancy : |D - u| ≤ 4 * C * H * L ^ 2 := by
    let hsplit (b : ℕ) : ℝ := ∑ n ∈ prefixClass (b * X) m a, ArithmeticFunction.vonMangoldt n
    have hD : hsplit 3 = hsplit 2 + D := by
      dsimp only [hsplit, D]
      rw [prefix_partition, Finset.sum_union (prefix_window_disjoint X m a)]
    have heq : D - u = (hsplit 3 - 3 * u) - (hsplit 2 - 2 * u) := by
      rw [hD]
      ring
    rw [heq]
    calc
      _ ≤ |hsplit 3 - 3 * u| + |hsplit 2 - 2 * u| := abs_sub _ _
      _ ≤ 2 * C * H * L ^ 2 + 2 * C * H * L ^ 2 := by
        exact add_le_add (by simpa only [hsplit, Nat.cast_ofNat] using hProg 3 (Or.inr rfl))
          (by simpa only [hsplit, Nat.cast_ofNat] using hProg 2 (Or.inl rfl))
      _ = _ := by ring
  have hEeq : E =
      ∑ n ∈ (windowClass X m a).filter (fun n => ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n := window_theta_difference X m a
  have hEnn : 0 ≤ E := by
    rw [hEeq]
    exact Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hEbound : E ≤ 4 * H * L ^ 2 := by
    have hsub : (windowClass X m a).filter (fun n => ¬ n.Prime) ⊆
        (Ioc 0 ⌊(3 * (X : ℝ))⌋₊).filter (fun n => ¬ n.Prime) := by
      intro n hn
      simp only [windowClass, mem_filter, mem_Ioc] at hn ⊢
      rw [show (3 : ℝ) * X = ((3 * X : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
      exact ⟨⟨by omega, hn.1.1.2⟩, hn.2⟩
    have hp3 : 1 ≤ 3 * (X : ℝ) := by linarith
    calc
      E ≤ Chebyshev.psi (3 * (X : ℝ)) - Chebyshev.theta (3 * (X : ℝ)) := by
        rw [hEeq, Chebyshev.psi_sub_theta_eq_sum_not_prime]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ ≤ 2 * Real.sqrt (3 * (X : ℝ)) * Real.log (3 * (X : ℝ)) :=
        Chebyshev.psi_sub_theta_le hp3
      _ ≤ 2 * (2 * H) * L ^ 2 := by
        have hlog : Real.log (3 * (X : ℝ)) ≤ L ^ 2 := h3log.trans hL2
        have hlognn : 0 ≤ Real.log (3 * (X : ℝ)) := Real.log_nonneg hp3
        gcongr
      _ = _ := by ring
  calc
    _ = |(D - u) - E| := by
      congr 1
      dsimp only [D, u, E]
      ring
    _ ≤ |D - u| + |E| := abs_sub _ _
    _ ≤ 4 * C * H * L ^ 2 + 4 * H * L ^ 2 := by
      exact add_le_add hDiscrepancy (by rwa [abs_of_nonneg hEnn])
    _ = _ := by ring

theorem transfer_to_window_primes (X m : ℕ) (E : ℝ) (f : ℕ → ℝ)
    (hm : 0 < m) (hmX : m ≤ 2 * X) (hE : 0 ≤ E)
    (hbound : ∀ a ∈ reducedResidues m, |f a| ≤ 1)
    (hperiodic : ∀ p ∈ primeWindow X, f p = f (Nat.mod p m))
    (hAP : ∀ a ∈ reducedResidues m,
      |windowTheta X m a - (X : ℝ) / (m.totient : ℝ)| ≤ E) :
    |(∑ p ∈ primeWindow X, Real.log (p : ℝ) * f p) -
        ((X : ℝ) / (m.totient : ℝ)) * (∑ a ∈ reducedResidues m, f a)| ≤
      (m : ℝ) * E := by
  classical
  have hres : ∀ p ∈ primeWindow X, Nat.mod p m ∈ reducedResidues m := by
    intro p hp
    obtain ⟨hpW, hpP⟩ := Finset.mem_filter.mp hp
    have hpGt : m < p := hmX.trans_lt (Finset.mem_Ioc.mp hpW).1
    have hCoprime : p.Coprime m :=
      hpP.coprime_iff_not_dvd.mpr (fun hpdvd => (Nat.not_lt_of_ge (Nat.le_of_dvd hm hpdvd)) hpGt)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt p hm), ?_⟩
    exact Nat.coprime_iff_gcd_eq_one.mpr
      ((Nat.gcd_rec m p).symm.trans (Nat.coprime_iff_gcd_eq_one.mp hCoprime.symm))
  have hsum :
      (∑ p ∈ primeWindow X, Real.log (p : ℝ) * f p) =
        ∑ a ∈ reducedResidues m, f a * windowTheta X m a := by
    calc
      _ = ∑ p ∈ primeWindow X, Real.log (p : ℝ) * f (Nat.mod p m) := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [hperiodic p hp]
      _ = ∑ a ∈ reducedResidues m, ∑ p ∈ (primeWindow X).filter (fun p => Nat.mod p m = a),
          Real.log (p : ℝ) * f (Nat.mod p m) := by
        exact (Finset.sum_fiberwise_of_maps_to hres _).symm
      _ = _ := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [windowTheta, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2, mul_comm]
  rw [hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ reducedResidues m, |f a * windowTheta X m a -
          ((X : ℝ) / (m.totient : ℝ)) * f a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ reducedResidues m, E := by
      apply Finset.sum_le_sum
      intro a ha
      rw [mul_comm ((X : ℝ) / (m.totient : ℝ)), ← mul_sub, abs_mul]
      calc
        _ ≤ 1 * E := mul_le_mul (hbound a ha) (hAP a ha) (abs_nonneg _) (by norm_num)
        _ = E := one_mul _
    _ = ((reducedResidues m).card : ℝ) * E := by simp
    _ ≤ (m : ℝ) * E := by
      have hcard : (reducedResidues m).card ≤ m := by
        simpa [reducedResidues] using
          Finset.card_filter_le (s := range m) (fun a => a.Coprime m)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hE


private theorem weighted_window_comparison_of_AP {ι : Type*} (terms : Finset ι) (X U : ℕ)
    (q : ι → ℕ) (c : ι → ℝ) (f : ι → ℕ → ℝ)
    (hX : 2 ≤ X) (hU : U ≤ 2 * X)
    (hq : ∀ i ∈ terms, 0 < q i ∧ q i ≤ U)
    (hc : ∀ i ∈ terms, |c i| ≤ 1)
    (hf : ∀ i ∈ terms, ∀ a ∈ reducedResidues (q i), |f i a| ≤ 1)
    (hperiodic : ∀ i ∈ terms, ∀ p ∈ primeWindow X, f i p = f i (Nat.mod p (q i)))
    (C : ℝ) (hC : 0 < C)
    (hAP : ∀ X m a : ℕ, 2 ≤ X → 0 < m → a < m → a.Coprime m →
      |windowTheta X m a - (X : ℝ) / (m.totient : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (6 * (m : ℝ) * (X : ℝ))) ^ 2) :
      |(∑ p ∈ primeWindow X, Real.log (p : ℝ) * ∑ i ∈ terms, c i * f i p) -
          (∑ i ∈ terms, c i * (((X : ℝ) / ((q i).totient : ℝ)) *
            ∑ a ∈ reducedResidues (q i), f i a))| ≤
        (terms.card : ℝ) * U *
          (C * Real.sqrt (X : ℝ) * (Real.log (6 * (U : ℝ) * (X : ℝ))) ^ 2) := by
  let E := C * Real.sqrt (X : ℝ) * (Real.log (6 * (U : ℝ) * (X : ℝ))) ^ 2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hdecomp :
      (∑ p ∈ primeWindow X, Real.log (p : ℝ) * ∑ i ∈ terms, c i * f i p) =
        ∑ i ∈ terms, c i * ∑ p ∈ primeWindow X, Real.log (p : ℝ) * f i p := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    refine Finset.sum_congr rfl fun p hp => ?_
    ring
  rw [hdecomp, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ terms, |c i * (∑ p ∈ primeWindow X, Real.log (p : ℝ) * f i p) -
          c i * (((X : ℝ) / ((q i).totient : ℝ)) *
            ∑ a ∈ reducedResidues (q i), f i a)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ terms, (U : ℝ) * E := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← mul_sub, abs_mul]
      obtain ⟨hqi, hqU⟩ := hq i hi
      have hUni (a : ℕ) (ha : a ∈ reducedResidues (q i)) :
          |windowTheta X (q i) a - (X : ℝ) / ((q i).totient : ℝ)| ≤ E := by
        obtain ⟨haL, haC⟩ := Finset.mem_filter.mp ha
        refine (hAP X (q i) a hX hqi (Finset.mem_range.mp haL) haC).trans ?_
        have hmR : (1 : ℝ) ≤ q i := by exact_mod_cast hqi
        have hXR : (2 : ℝ) ≤ X := by exact_mod_cast hX
        have hqUR : (q i : ℝ) ≤ U := by exact_mod_cast hqU
        have hlog0 : 0 ≤ Real.log (6 * (q i : ℝ) * (X : ℝ)) :=
          Real.log_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hmR) (by positivity : 0 ≤ (X : ℝ))])
        unfold E
        gcongr
      have hterm := transfer_to_window_primes X (q i) E (f i) hqi (hqU.trans hU) hE
        (hf i hi) (hperiodic i hi) hUni
      calc
        _ ≤ 1 * ((q i : ℝ) * E) :=
          mul_le_mul (hc i hi) hterm (abs_nonneg _) zero_le_one
        _ = (q i : ℝ) * E := one_mul _
        _ ≤ (U : ℝ) * E := mul_le_mul_of_nonneg_right (by exact_mod_cast hqU) hE
    _ = _ := by simp [E, mul_assoc]

theorem weighted_window_comparison {ι : Type*} (terms : Finset ι) (X U : ℕ)
    (q : ι → ℕ) (c : ι → ℝ) (f : ι → ℕ → ℝ)
    (hX : 2 ≤ X) (hU : U ≤ 2 * X)
    (hq : ∀ i ∈ terms, 0 < q i ∧ q i ≤ U)
    (hc : ∀ i ∈ terms, |c i| ≤ 1)
    (hf : ∀ i ∈ terms, ∀ a ∈ reducedResidues (q i), |f i a| ≤ 1)
    (hperiodic : ∀ i ∈ terms, ∀ p ∈ primeWindow X, f i p = f i (Nat.mod p (q i))) :
    ∃ C : ℝ, 0 < C ∧
      |(∑ p ∈ primeWindow X, Real.log (p : ℝ) * ∑ i ∈ terms, c i * f i p) -
          (∑ i ∈ terms, c i * (((X : ℝ) / ((q i).totient : ℝ)) *
            ∑ a ∈ reducedResidues (q i), f i a))| ≤
        (terms.card : ℝ) * U *
          (C * Real.sqrt (X : ℝ) * (Real.log (6 * (U : ℝ) * (X : ℝ))) ^ 2) := by
  obtain ⟨C, hC, hAP⟩ := window_progression_bound
  exact ⟨C, hC, weighted_window_comparison_of_AP terms X U q c f hX hU hq hc hf hperiodic C hC hAP⟩

def supportModulus (Q : Finset ℕ) : ℕ :=
  ∏ q ∈ Q, q

theorem supportModulus_pos (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    0 < supportModulus Q :=
  Finset.prod_pos fun q hq => (hQ q hq).pos

theorem reduction_at_support_prime (Q : Finset ℕ) (q : Q) (n : ℕ) :
    (Nat.mod n (supportModulus Q) : ZMod (q : ℕ)) = (n : ZMod (q : ℕ)) := by
  rw [ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq n (supportModulus Q)).of_dvd (dvd_prod_of_mem id q.property)

private def residuesToUnits (m : ℕ) [NeZero m] :
    reducedResidues m ≃ (ZMod m)ˣ where
  toFun a := ZMod.unitOfCoprime a.val (Finset.mem_filter.mp a.prop).2
  invFun u := ⟨(u : ZMod m).val,
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime u⟩⟩
  left_inv a := by
    apply Subtype.ext
    change (a.val : ZMod m).val = a.val
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp a.prop).1)
  right_inv u := by
    apply Units.ext
    exact ZMod.natCast_zmod_val (u : ZMod m)

open scoped Function in
private noncomputable def supportRingEquiv (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    ZMod (supportModulus Q) ≃+* ((q : Q) → ZMod (q : ℕ)) :=
  (ZMod.ringEquivCongr (Finset.prod_coe_sort (s := Q) (f := id)).symm).trans
    (ZMod.prodEquivPi (fun q : Q => q.val) (by
      intro p q hne
      apply (Nat.coprime_primes (hQ p.val p.prop) (hQ q.val q.prop)).mpr
      exact fun heq => hne (Subtype.ext heq)))

noncomputable def supportUnitEquiv (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime) :
    (ZMod (supportModulus Q))ˣ ≃* ((q : Q) → (ZMod (q : ℕ))ˣ) :=
  (Units.mapEquiv (supportRingEquiv Q hQ).toMulEquiv).trans MulEquiv.piUnits

theorem supportUnitEquiv_apply_nat (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (a : ℕ) (ha : a.Coprime (supportModulus Q)) (q : Q) :
    (supportUnitEquiv Q hQ (ZMod.unitOfCoprime a ha) q : ZMod (q : ℕ)) =
      (a : ZMod (q : ℕ)) := by
  change supportRingEquiv Q hQ (a : ZMod (supportModulus Q)) q = _
  exact map_natCast ((Pi.evalRingHom (fun i : Q => ZMod (i : ℕ)) q).comp
    (supportRingEquiv Q hQ).toRingHom) a

private theorem support_sum_product_coordinates (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (F : ((q : Q) → ZMod (q : ℕ)) → ℝ) :
    letI : ∀ q : Q, NeZero (q : ℕ) := fun q => ⟨(hQ q.val q.prop).ne_zero⟩
    (∑ a ∈ reducedResidues (supportModulus Q), F (fun q => (a : ZMod (q : ℕ)))) =
      ∑ u : ((q : Q) → (ZMod (q : ℕ))ˣ), F (fun q => (u q : ZMod (q : ℕ))) := by
  classical
  letI : ∀ q : Q, NeZero (q : ℕ) := fun q => ⟨(hQ q.val q.prop).ne_zero⟩
  letI : NeZero (supportModulus Q) := ⟨(supportModulus_pos Q hQ).ne'⟩
  let e := (residuesToUnits (supportModulus Q)).trans (supportUnitEquiv Q hQ).toEquiv
  calc
    _ = ∑ a : reducedResidues (supportModulus Q), F (fun q => (a.val : ZMod (q : ℕ))) :=
      (Finset.sum_attach _ _).symm
    _ = _ := Fintype.sum_equiv e _ _ (by
      intro a
      congr 1
      funext q
      exact (supportUnitEquiv_apply_nat Q hQ a.val (Finset.mem_filter.mp a.prop).2 q).symm)

theorem support_average_CRT (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (F : ((q : Q) → ZMod (q : ℕ)) → ℝ) :
    letI : ∀ q : Q, NeZero (q : ℕ) := fun q => ⟨(hQ q.val q.prop).ne_zero⟩
    (∑ a ∈ reducedResidues (supportModulus Q), F (fun q => (a : ZMod (q : ℕ)))) /
      ((supportModulus Q).totient : ℝ) =
    (∑ u : ((q : Q) → (ZMod (q : ℕ))ˣ), F (fun q => (u q : ZMod (q : ℕ)))) /
      (Fintype.card ((q : Q) → (ZMod (q : ℕ))ˣ) : ℝ) := by
  classical
  letI : ∀ q : Q, NeZero (q : ℕ) := fun q => ⟨(hQ q.val q.prop).ne_zero⟩
  letI : NeZero (supportModulus Q) := ⟨(supportModulus_pos Q hQ).ne'⟩
  rw [support_sum_product_coordinates Q hQ F]
  rw [← Fintype.card_congr (supportUnitEquiv Q hQ).toEquiv, ZMod.card_units_eq_totient]

theorem support_average_product (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (f : (q : Q) → ZMod (q : ℕ) → ℝ) :
    letI : ∀ q : Q, NeZero (q : ℕ) := fun q => ⟨(hQ q.val q.prop).ne_zero⟩
    (∑ a ∈ reducedResidues (supportModulus Q), ∏ q : Q, f q (a : ZMod (q : ℕ))) /
      ((supportModulus Q).totient : ℝ) =
    ∏ q : Q, (∑ v : (ZMod (q : ℕ))ˣ, f q (v : ZMod (q : ℕ))) /
      ((q.val.totient : ℕ) : ℝ) := by
  classical
  letI : ∀ q : Q, NeZero (q : ℕ) := fun q => ⟨(hQ q.val q.prop).ne_zero⟩
  rw [support_average_CRT Q hQ (fun v => ∏ q : Q, f q (v q))]
  change (∑ u : ((q : Q) → (ZMod (q : ℕ))ˣ), ∏ q : Q, f q (u q : ZMod (q : ℕ))) / _ = _
  rw [← Fintype.prod_sum (fun (q : Q) (u : (ZMod (q : ℕ))ˣ) => f q (u : ZMod (q : ℕ)))]
  simp only [Fintype.card_pi, Nat.cast_prod, ZMod.card_units_eq_totient, Finset.prod_div_distrib]

def activeIndices {Q : Finset ℕ} {k : ℕ} (label : Q → Option (Fin k)) : Finset Q :=
  univ.filter fun q => (label q).isSome

def activeSupport {Q : Finset ℕ} {k : ℕ} (label : Q → Option (Fin k)) : Finset ℕ :=
  (activeIndices label).image Subtype.val

theorem activeSupport_subset {Q : Finset ℕ} {k : ℕ} (label : Q → Option (Fin k)) :
    activeSupport label ⊆ Q := by
  intro q hq
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
  exact p.property

theorem mem_activeSupport {Q : Finset ℕ} {k : ℕ} (label : Q → Option (Fin k)) (q : Q) :
    q.val ∈ activeSupport label ↔ (label q).isSome := by
  constructor
  · intro hq
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hq
    have h : p = q := Subtype.ext heq
    subst p
    exact (Finset.mem_filter.mp hp).2
  · intro hq
    exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩

theorem activeSupport_product {Q : Finset ℕ} {k : ℕ} (label : Q → Option (Fin k)) :
    supportModulus (activeSupport label) = ∏ q ∈ activeIndices label, q.val := by
  classical
  exact Finset.prod_image (fun _ _ _ _ h => Subtype.ext h)

private theorem activeSupport_eq_of_modulus_eq {Q : Finset ℕ} {k : ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) {l r : Q → Option (Fin k)}
    (h : supportModulus (activeSupport l) = supportModulus (activeSupport r)) :
    activeSupport l = activeSupport r := by
  have hfact (a : Q → Option (Fin k)) :
      (supportModulus (activeSupport a)).primeFactors = activeSupport a :=
    Nat.primeFactors_prod fun q hq => hQ q (activeSupport_subset a hq)
  rw [← hfact l, ← hfact r, h]

private theorem labels_card_le_common_modulus (Q : Finset ℕ) (k d : ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) (hlarge : ∀ q ∈ Q, k ≤ q)
    (labels : Finset (Q → Option (Fin k)))
    (hlabels : ∀ lab ∈ labels, supportModulus (activeSupport lab) = d) :
    labels.card ≤ d := by
  classical
  by_cases hne : labels.Nonempty
  · obtain ⟨l₀, hl₀⟩ := hne
    let A := activeSupport l₀
    have hA : A ⊆ Q := activeSupport_subset l₀
    have hSame (lab : labels) : activeSupport lab.val = A :=
      activeSupport_eq_of_modulus_eq hQ
        ((hlabels lab.val lab.prop).trans (hlabels l₀ hl₀).symm)
    let base (a : A) : Q := ⟨a.val, hA a.prop⟩
    have hActive (lab : labels) (a : A) : (lab.val (base a)).isSome :=
      (mem_activeSupport lab.val (base a)).mp (by
        change a.val ∈ activeSupport lab.val
        rw [hSame lab]
        exact a.prop)
    let digit (lab : labels) (a : A) : Fin k := (lab.val (base a)).get (hActive lab a)
    let encode (lab : labels) (a : A) : Fin a.val :=
      (digit lab a).castLE (hlarge a.val (hA a.prop))
    have hInjective : Function.Injective encode := by
      intro l r h
      apply Subtype.ext
      funext q
      by_cases hq : q.val ∈ A
      · let a : A := ⟨q.val, hq⟩
        have hEq : digit l a = digit r a := by
          apply Fin.ext
          exact congrArg (fun v : Fin a.val => v.val) (congr_fun h a)
        calc
          l.val q = some (digit l a) := (Option.some_get (hActive l a)).symm
          _ = some (digit r a) := congrArg some hEq
          _ = r.val q := Option.some_get (hActive r a)
      · have hnone (lab : labels) : lab.val q = none := by
          apply Option.not_isSome_iff_eq_none.mp
          intro h
          apply hq
          rw [← hSame lab]
          exact (mem_activeSupport lab.val q).mpr h
        rw [hnone l, hnone r]
    have hcard : Fintype.card ((a : A) → Fin a.val) = d := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_fin]
      exact (Finset.prod_coe_sort (s := A) (f := id)).trans (hlabels l₀ hl₀)
    have h := Fintype.card_le_of_injective encode hInjective
    rwa [Fintype.card_coe, hcard] at h
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

noncomputable def truncatedLabels (Q : Finset ℕ) (k D : ℕ) :
    Finset (Q → Option (Fin k)) := by
  classical
  exact univ.filter (fun lab => supportModulus (activeSupport lab) ≤ D)

theorem truncatedLabels_card_le (Q : Finset ℕ) (k D : ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) (hlarge : ∀ q ∈ Q, k ≤ q) :
    (truncatedLabels Q k D).card ≤ D ^ 2 := by
  classical
  let S := truncatedLabels Q k D
  let T := Icc 1 D
  let modulus (lab : Q → Option (Fin k)) := supportModulus (activeSupport lab)
  have hmaps : (S : Set (Q → Option (Fin k))).MapsTo modulus T := by
    intro lab hlab
    change lab ∈ (univ : Finset (Q → Option (Fin k))).filter
      (fun lab => supportModulus (activeSupport lab) ≤ D) at hlab
    have hp := supportModulus_pos (activeSupport lab)
      (fun q hq => hQ q (activeSupport_subset lab hq))
    exact Finset.mem_Icc.mpr ⟨hp, (Finset.mem_filter.mp hlab).2⟩
  change S.card ≤ D ^ 2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  calc
    _ ≤ ∑ d ∈ T, D := by
      apply Finset.sum_le_sum
      intro d hd
      exact (labels_card_le_common_modulus Q k d hQ hlarge _ (fun lab h =>
        (Finset.mem_filter.mp h).2)).trans (Finset.mem_Icc.mp hd).2
    _ = D ^ 2 := by simp [T, Nat.card_Icc, pow_two]

def labelFiber {Q : Finset ℕ} {k : ℕ} (b : Q → Option (Fin k)) (i : Fin k) : Finset Q :=
  univ.filter (fun q => b q = some i)

def eraseLabel {Q : Finset ℕ} {k : ℕ} (i : Fin k) (b : Q → Option (Fin k)) :
    Q → Option (Fin k) :=
  fun q => if b q = some i then none else b q

def fillLabel {Q : Finset ℕ} {k : ℕ} (i : Fin k) (s : Finset Q) (b : Q → Option (Fin k)) :
    Q → Option (Fin k) :=
  fun q => if q ∈ s then some i else b q

def labelModulus {Q : Finset ℕ} {k : ℕ} (b : Q → Option (Fin k)) : ℕ :=
  supportModulus (activeSupport b)

theorem eraseLabel_free {Q : Finset ℕ} {k : ℕ} (i : Fin k) (b : Q → Option (Fin k)) :
    ∀ q, eraseLabel i b q ≠ some i := by
  intro q
  by_cases h : b q = some i <;> simp [eraseLabel, h]

theorem fill_eraseLabel {Q : Finset ℕ} {k : ℕ} (i : Fin k) (b : Q → Option (Fin k)) :
    fillLabel i (labelFiber b i) (eraseLabel i b) = b := by
  funext q
  by_cases h : b q = some i <;> simp [fillLabel, eraseLabel, labelFiber, h]

private theorem option_eq_none_of_not_active {Q : Finset ℕ} {k : ℕ}
    (b : Q → Option (Fin k)) (q : Q) (hq : q ∉ activeIndices b) : b q = none := by
  apply Option.not_isSome_iff_eq_none.mp
  intro h
  exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem erase_fillLabel_of_disjoint {Q : Finset ℕ} {k : ℕ} (i : Fin k) (s : Finset Q)
    (b : Q → Option (Fin k)) (hfree : ∀ q, b q ≠ some i)
    (hdisj : Disjoint (activeIndices b) s) :
    eraseLabel i (fillLabel i s b) = b := by
  funext q
  by_cases h : q ∈ s
  · have hnone := option_eq_none_of_not_active b q (fun hact => Finset.disjoint_left.mp hdisj hact h)
    simp [eraseLabel, fillLabel, h, hnone]
  · simp [eraseLabel, fillLabel, h, hfree]

theorem fiber_fillLabel_same {Q : Finset ℕ} {k : ℕ}
    (i : Fin k) (s : Finset Q) (b : Q → Option (Fin k)) (hfree : ∀ q, b q ≠ some i) :
    labelFiber (fillLabel i s b) i = s := by
  ext q
  by_cases h : q ∈ s <;> simp [labelFiber, fillLabel, h, hfree]

theorem fiber_fillLabel_other {Q : Finset ℕ} {k : ℕ}
    (i j : Fin k) (hji : j ≠ i) (s : Finset Q) (b : Q → Option (Fin k))
    (hdisj : Disjoint (activeIndices b) s) :
    labelFiber (fillLabel i s b) j = labelFiber b j := by
  ext q
  simp only [labelFiber, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : q ∈ s
  · have hnone := option_eq_none_of_not_active b q (fun hact => Finset.disjoint_left.mp hdisj hact h)
    simp [fillLabel, h, hnone, hji.symm]
  · simp [fillLabel, h]

theorem eraseLabel_disjoint {Q : Finset ℕ} {k : ℕ}
    (i : Fin k) (b : Q → Option (Fin k)) :
    Disjoint (activeIndices (eraseLabel i b)) (labelFiber b i) := by
  rw [Finset.disjoint_left]
  intro q hq hs
  have heq : b q = some i := (Finset.mem_filter.mp hs).2
  have hnone : eraseLabel i b q = none := by simp [eraseLabel, heq]
  simpa [hnone] using (Finset.mem_filter.mp hq).2

theorem eraseLabel_modulus_le {Q : Finset ℕ} {k : ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (i : Fin k) (b : Q → Option (Fin k)) :
    labelModulus (eraseLabel i b) ≤ labelModulus b := by
  simp only [labelModulus, activeSupport_product]
  apply Finset.prod_le_prod_of_subset_of_one_le
  · intro q hq
    have hact := (Finset.mem_filter.mp hq).2
    by_cases h : b q = some i
    · simpa [eraseLabel, h] using hact
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [eraseLabel, h] using hact⟩
  · intro q _ _
    exact (hQ q.val q.prop).one_lt.le

theorem fillLabel_modulus {Q : Finset ℕ} {k : ℕ}
    (i : Fin k) (s : Finset Q) (b : Q → Option (Fin k))
    (hdisj : Disjoint (activeIndices b) s) :
    labelModulus (fillLabel i s b) = labelModulus b * ∏ q ∈ s, q.val := by
  classical
  simp only [labelModulus, activeSupport_product]
  have hAct : activeIndices (fillLabel i s b) = activeIndices b ∪ s := by
    ext q
    simp only [activeIndices, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hq : q ∈ s <;> simp [fillLabel, hq]
  rw [hAct, Finset.prod_union hdisj]

noncomputable def reducedLabels (Q : Finset ℕ) {k : ℕ} (D : ℕ) (i : Fin k) :
    Finset (Q → Option (Fin k)) := by
  classical
  exact (truncatedLabels Q k D).filter (fun b => ∀ q, b q ≠ some i)

noncomputable def residualChoices {Q : Finset ℕ} {k : ℕ} (D : ℕ)
    (b : Q → Option (Fin k)) : Finset (Finset Q) := by
  classical
  exact (powerset (univ : Finset Q)).filter (fun s =>
    Disjoint (activeIndices b) s ∧ labelModulus b * (∏ q ∈ s, q.val) ≤ D)

theorem sum_labels_by_residual {M : Type*} [AddCommMonoid M]
    (Q : Finset ℕ) {k : ℕ} (D : ℕ) (i : Fin k) (hQ : ∀ q ∈ Q, q.Prime)
    (term : (Q → Option (Fin k)) → M) :
    (∑ b ∈ truncatedLabels Q k D, term b) =
      ∑ b ∈ reducedLabels Q D i, ∑ s ∈ residualChoices D b, term (fillLabel i s b) := by
  classical
  have hMaps : ∀ b ∈ truncatedLabels Q k D, eraseLabel i b ∈ reducedLabels Q D i := by
    intro b hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, eraseLabel_free i b⟩
    exact (eraseLabel_modulus_le hQ i b).trans (Finset.mem_filter.mp hb).2
  rw [← Finset.sum_fiberwise_of_maps_to hMaps term]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hfree := (Finset.mem_filter.mp hb).2
  refine Finset.sum_bij' (fun l _ => labelFiber l i) (fun s _ => fillLabel i s b) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    obtain ⟨htrunc, hbEq⟩ := Finset.mem_filter.mp hl
    have hDis := eraseLabel_disjoint i l
    rw [hbEq] at hDis
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hDis, ?_⟩
    rw [← fillLabel_modulus i _ _ hDis, ← hbEq, fill_eraseLabel]
    exact (Finset.mem_filter.mp htrunc).2
  · intro s hs
    obtain ⟨_, hDis, hBnd⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        erase_fillLabel_of_disjoint i s b hfree hDis⟩
    exact (fillLabel_modulus i s b hDis).trans_le hBnd
  · intro l hl
    rw [← (Finset.mem_filter.mp hl).2, fill_eraseLabel]
  · intro s hs
    exact fiber_fillLabel_same i s b hfree
  · intro l hl
    rw [← (Finset.mem_filter.mp hl).2, fill_eraseLabel]

noncomputable def labelWeight {Q : Finset ℕ} {k : ℕ} (a : Finset Q → ℝ)
    (b : Q → Option (Fin k)) : ℝ :=
  ∏ j : Fin k, a (labelFiber b j)

noncomputable def labelEvaluation {Q : Finset ℕ} {k : ℕ} (f : Q → Fin k → ℝ)
    (b : Q → Option (Fin k)) : ℝ :=
  ∏ q : Q, (b q).elim 1 (f q)

private theorem labelWeight_fillLabel {Q : Finset ℕ} {k : ℕ}
    (a : Finset Q → ℝ) (ha : a ∅ = 1) (i : Fin k) (s : Finset Q)
    (b : Q → Option (Fin k)) (hfree : ∀ q, b q ≠ some i)
    (hdis : Disjoint (activeIndices b) s) :
    labelWeight a (fillLabel i s b) = labelWeight a b * a s := by
  have hbEmpty : labelFiber b i = ∅ := by
    ext q
    simp [labelFiber, hfree]
  unfold labelWeight
  rw [← Finset.prod_erase_mul univ (fun j => a (labelFiber (fillLabel i s b) j))
    (Finset.mem_univ i), ← Finset.prod_erase_mul univ (fun j => a (labelFiber b j))
    (Finset.mem_univ i), fiber_fillLabel_same i s b hfree, hbEmpty, ha, mul_one]
  refine congrArg (fun v : ℝ => v * a s) ?_
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [fiber_fillLabel_other i j (Finset.mem_erase.mp hj).1 s b hdis]

private theorem labelEvaluation_fillLabel {Q : Finset ℕ} {k : ℕ}
    (f : Q → Fin k → ℝ) (r : Q → ℝ) (i : Fin k) (s : Finset Q)
    (b : Q → Option (Fin k)) (hF : ∀ q, f q i = r q)
    (hdis : Disjoint (activeIndices b) s) :
    labelEvaluation f (fillLabel i s b) = labelEvaluation f b * ∏ q ∈ s, r q := by
  classical
  have hfilter : (univ : Finset Q).filter (fun q => q ∈ s) = s := by
    ext q
    simp
  have hprod : (∏ q ∈ s, r q) = ∏ q : Q, if q ∈ s then r q else 1 := by
    rw [← Finset.prod_filter, hfilter]
  unfold labelEvaluation
  rw [hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases h : q ∈ s
  · have hnone := option_eq_none_of_not_active b q (fun hact => Finset.disjoint_left.mp hdis hact h)
    simp [fillLabel, h, hnone, hF]
  · simp [fillLabel, h]

theorem labeled_polynomial_residual (Q : Finset ℕ) {k : ℕ} (D : ℕ) (i : Fin k)
    (hQ : ∀ q ∈ Q, q.Prime)
    (a : Finset Q → ℝ) (ha : a ∅ = 1)
    (f : Q → Fin k → ℝ) (r : Q → ℝ) (hF : ∀ q, f q i = r q) :
    (∑ b ∈ truncatedLabels Q k D, labelWeight a b * labelEvaluation f b) =
      ∑ b ∈ reducedLabels Q D i, labelWeight a b * labelEvaluation f b *
        ∑ s ∈ residualChoices D b, a s * ∏ q ∈ s, r q := by
  rw [sum_labels_by_residual Q D i hQ]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hfree := (Finset.mem_filter.mp hb).2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdis := (Finset.mem_filter.mp hs).2.1
  rw [labelWeight_fillLabel a ha i s b hfree hdis,
    labelEvaluation_fillLabel f r i s b hF hdis]
  ring

noncomputable def residualMass {Q : Finset ℕ} {k : ℕ} (D : ℕ)
    (b : Q → Option (Fin k)) (a : Finset Q → ℝ) (r : Q → ℝ) : ℝ :=
  ∑ s ∈ residualChoices D b, a s * ∏ q ∈ s, r q

theorem residualMass_eq_excluded {Q : Finset ℕ} {k : ℕ} (D : ℕ)
    (b : Q → Option (Fin k)) (hcut : labelModulus b ≤ D)
    (a : Finset Q → ℝ) (ha : a ∅ = 1) (han : ∀ s : Finset Q, s ≠ ∅ → a s ≤ 0)
    (r : Q → ℝ) (hr : ∀ q, 0 ≤ r q)
    (hcancel : (∑ s ∈ powerset (univ : Finset Q), a s * ∏ q ∈ s, r q) = 0) :
    0 ≤ residualMass D b a r ∧ residualMass D b a r ≤ 1 ∧
      residualMass D b a r =
        ∑ s ∈ powerset (univ : Finset Q) \ residualChoices D b, |a s| * ∏ q ∈ s, r q := by
  classical
  let T := powerset (univ : Finset Q)
  let R := residualChoices D b
  let w (s : Finset Q) := a s * ∏ q ∈ s, r q
  have hEmpty : ∅ ∈ R := by
    exact Finset.mem_filter.mpr ⟨by simp, by simpa using hcut⟩
  have hsub : R ⊆ T := Finset.filter_subset _ _
  have hsplit : (∑ s ∈ T \ R, w s) + (∑ s ∈ R, w s) = 0 :=
    (Finset.sum_sdiff hsub).trans hcancel
  have hnegEq (s : Finset Q) (hs : s ∈ T \ R) :
      -w s = |a s| * ∏ q ∈ s, r q := by
    have hs0 : s ≠ ∅ := fun h => (Finset.mem_sdiff.mp hs).2 (h.symm ▸ hEmpty)
    unfold w
    rw [abs_of_nonpos (han s hs0), neg_mul]
  have heq : residualMass D b a r = ∑ s ∈ T \ R, |a s| * ∏ q ∈ s, r q := by
    change (∑ s ∈ R, w s) = _
    calc
      _ = -(∑ s ∈ T \ R, w s) := by linarith [hsplit]
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl hnegEq
  refine ⟨?_, ?_, heq⟩
  · rw [heq]
    exact Finset.sum_nonneg (fun s _ => mul_nonneg (abs_nonneg _) (Finset.prod_nonneg (by simp [hr])))
  · change (∑ s ∈ R, w s) ≤ 1
    rw [← Finset.sum_erase_add R w hEmpty]
    have hRest : (∑ s ∈ R.erase ∅, w s) ≤ 0 :=
      Finset.sum_nonpos fun s hs =>
        mul_nonpos_of_nonpos_of_nonneg (han s (Finset.mem_erase.mp hs).1)
          (Finset.prod_nonneg (by simp [hr]))
    have hzero : w ∅ = 1 := by simp [w, ha]
    linarith [hRest, hzero]

theorem residualMass_le_tilted {Q : Finset ℕ} {k : ℕ} (D : ℕ) (hD : 0 < D)
    (b : Q → Option (Fin k)) (hcut : labelModulus b ≤ D)
    (a : Finset Q → ℝ) (ha : a ∅ = 1) (han : ∀ s : Finset Q, s ≠ ∅ → a s ≤ 0)
    (r : Q → ℝ) (hr : ∀ q, 0 ≤ r q)
    (hcancel : (∑ s ∈ powerset (univ : Finset Q), a s * ∏ q ∈ s, r q) = 0)
    (η C : ℝ) (hη : 0 ≤ η) (coverBound : Q → ℝ)
    (hTilt : (∑ s ∈ powerset (univ : Finset Q),
      (|a s| * ∏ q ∈ s, r q) * ((∏ q ∈ s, q.val : ℕ) : ℝ) ^ η) ≤ C)
    (hCover : ∀ q ∈ activeIndices b,
      (∑ s ∈ (powerset (univ : Finset Q)).filter (fun s => q ∈ s),
        |a s| * ∏ p ∈ s, r p) ≤ coverBound q) :
    residualMass D b a r ≤
      ((labelModulus b : ℝ) / (D : ℝ)) ^ η * C + ∑ q ∈ activeIndices b, coverBound q := by
  classical
  let T := powerset (univ : Finset Q)
  let L := activeIndices b
  let R := residualChoices D b
  let w (s : Finset Q) := |a s| * ∏ q ∈ s, r q
  let d (s : Finset Q) := ∏ q ∈ s, q.val
  let α := ((labelModulus b : ℝ) / (D : ℝ)) ^ η
  let T₁ := T.filter (fun s => D < labelModulus b * d s)
  let T₂ := T.filter (fun s => ¬ Disjoint L s)
  have hw (s : Finset Q) : 0 ≤ w s :=
    mul_nonneg (abs_nonneg _) (Finset.prod_nonneg (by simp [hr]))
  have hα : 0 ≤ α := Real.rpow_nonneg (by positivity) _
  have hexcluded := (residualMass_eq_excluded D b hcut a ha han r hr hcancel).2.2
  have hsub : T \ R ⊆ T₁ ∪ T₂ := by
    intro s hs
    obtain ⟨hsT, hsR⟩ := Finset.mem_sdiff.mp hs
    by_cases hbnd : labelModulus b * d s ≤ D
    · apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨hsT, ?_⟩
      intro hDis
      exact hsR (Finset.mem_filter.mpr ⟨hsT, hDis, hbnd⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hsT, lt_of_not_ge hbnd⟩)
  have hTail : (∑ s ∈ T₁, w s) ≤ α * C := by
    have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
    calc
      _ ≤ ∑ s ∈ T₁, α * (w s * (d s : ℝ) ^ η) := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hbnd : (D : ℝ) ≤ (labelModulus b : ℝ) * (d s : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp hs).2.le
        have hRatio : 1 ≤ (labelModulus b : ℝ) / (D : ℝ) * (d s : ℝ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hDpos, one_mul]
          exact hbnd
        have hFac : 1 ≤ α * (d s : ℝ) ^ η := by
          unfold α
          rw [← Real.mul_rpow (by positivity : 0 ≤ (labelModulus b : ℝ) / (D : ℝ))
            (Nat.cast_nonneg (d s))]
          exact Real.one_le_rpow hRatio hη
        calc
          w s = w s * 1 := (mul_one _).symm
          _ ≤ w s * (α * (d s : ℝ) ^ η) := mul_le_mul_of_nonneg_left hFac (hw s)
          _ = _ := by ring
      _ = α * ∑ s ∈ T₁, w s * (d s : ℝ) ^ η := (Finset.mul_sum ..).symm
      _ ≤ α * ∑ s ∈ T, w s * (d s : ℝ) ^ η := by
        apply mul_le_mul_of_nonneg_left _ hα
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro s _ _
        exact mul_nonneg (hw s) (Real.rpow_nonneg (by positivity) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hTilt hα
  have hOverlaps :
      (∑ s ∈ T₂, w s) ≤ ∑ q ∈ L, ∑ s ∈ T.filter (fun s => q ∈ s), w s := by
    simp only [T₂, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun s hs => ?_
    by_cases hDis : Disjoint L s
    · simp only [hDis, not_true_eq_false, ite_false]
      exact Finset.sum_nonneg fun q _ => by split_ifs <;> simp [hw s]
    · obtain ⟨q, hqL, hqs⟩ := Finset.not_disjoint_iff.mp hDis
      rw [ite_eq_left hDis]
      have hsingle := Finset.single_le_sum
        (f := fun q : Q => if q ∈ s then w s else 0)
        (fun j _ => by split_ifs <;> simp [hw s]) hqL
      simpa [hqs] using hsingle
  calc
    residualMass D b a r = ∑ s ∈ T \ R, w s := hexcluded
    _ ≤ ∑ s ∈ T₁ ∪ T₂, w s :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => hw s)
    _ ≤ (∑ s ∈ T₁, w s) + ∑ s ∈ T₂, w s := by
      rw [← Finset.sum_union_inter]
      exact le_add_of_nonneg_right (Finset.sum_nonneg (fun s _ => hw s))
    _ ≤ α * C + ∑ q ∈ L, ∑ s ∈ T.filter (fun s => q ∈ s), w s :=
      (add_le_add hTail hOverlaps)
    _ ≤ _ := add_le_add (le_refl _) (Finset.sum_le_sum hCover)


theorem residual_square_bound (x C T ε β : ℝ) (hx : 0 ≤ x) (hε : 0 ≤ ε)
    (h : ε ≤ x ^ (β / 2) * C + T) :
    ε ^ 2 ≤ 2 * C ^ 2 * x ^ β + 2 * T ^ 2 := by
  have hpow : (x ^ (β / 2)) ^ 2 = x ^ β := by
    calc
      _ = x ^ ((β / 2) * (2 : ℝ)) := by rw [Real.rpow_mul hx, Real.rpow_two]
      _ = _ := by congr 1; ring
  calc
    _ ≤ (x ^ (β / 2) * C + T) ^ 2 := by gcongr
    _ ≤ 2 * (x ^ (β / 2) * C) ^ 2 + 2 * T ^ 2 := by
      nlinarith [sq_nonneg (x ^ (β / 2) * C - T)]
    _ = _ := by rw [mul_pow, hpow]; ring


private def supportInclusion {S Q : Finset ℕ} (hS : S ⊆ Q) : S ↪ Q where
  toFun q := ⟨q.val, hS q.prop⟩
  inj' _ _ h := Subtype.ext (congrArg (fun q : Q => q.val) h)

private theorem supportInclusion_map_univ {S Q : Finset ℕ} (hS : S ⊆ Q) :
    (univ : Finset S).map (supportInclusion hS) =
      (univ : Finset Q).filter (fun q => q.val ∈ S) := by
  classical
  ext q
  constructor
  · rintro h
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.prop⟩
  · intro h
    refine Finset.mem_map.mpr ⟨⟨q.val, (Finset.mem_filter.mp h).2⟩, Finset.mem_univ _, ?_⟩
    exact Subtype.ext rfl

private theorem prod_support_restrict {S Q : Finset ℕ} (hS : S ⊆ Q)
    (m : Q → ℝ) (hm : ∀ q : Q, q.val ∉ S → m q = 1) :
    (∏ q : S, m (supportInclusion hS q)) = ∏ q : Q, m q := by
  classical
  rw [← Finset.prod_map, supportInclusion_map_univ hS]
  exact Finset.prod_subset (Finset.filter_subset _ _) fun q _ hq =>
    hm q fun hs => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)

theorem support_product_periodic {S Q : Finset ℕ}
    (f : (q : Q) → ZMod (q : ℕ) → ℝ)
    (hone : ∀ q : Q, q.val ∉ S → ∀ x, f q x = 1) (n : ℕ) :
    (∏ q : Q, f q (Nat.mod n (supportModulus S) : ZMod (q : ℕ))) =
      ∏ q : Q, f q (n : ZMod (q : ℕ)) := by
  apply Finset.prod_congr rfl
  intro q _
  by_cases hq : q.val ∈ S
  · exact congrArg (f q) (reduction_at_support_prime S ⟨q.val, hq⟩ n)
  · rw [hone q hq, hone q hq]

theorem support_product_mean {S Q : Finset ℕ} (hS : S ⊆ Q)
    (hQ : ∀ q ∈ Q, q.Prime) (f : (q : Q) → ZMod (q : ℕ) → ℝ)
    (hone : ∀ q : Q, q.val ∉ S → ∀ x, f q x = 1) :
    letI : ∀ q : Q, NeZero (q : ℕ) := fun q => ⟨(hQ q.val q.prop).ne_zero⟩
    (∑ a ∈ reducedResidues (supportModulus S), ∏ q : Q, f q (a : ZMod (q : ℕ))) /
      ((supportModulus S).totient : ℝ) =
    (∑ a ∈ reducedResidues (supportModulus Q), ∏ q : Q, f q (a : ZMod (q : ℕ))) /
      ((supportModulus Q).totient : ℝ) := by
  classical
  let hSp : ∀ q ∈ S, q.Prime := fun q hq => hQ q (hS hq)
  letI : ∀ q : Q, NeZero (q : ℕ) := fun q => ⟨(hQ q.val q.prop).ne_zero⟩
  letI : ∀ q : S, NeZero (q : ℕ) := fun q => ⟨(hSp q.val q.prop).ne_zero⟩
  let fS (q : S) (x : ZMod (q : ℕ)) := f (supportInclusion hS q) x
  have hrestrict :
      (∑ a ∈ reducedResidues (supportModulus S), ∏ q : Q, f q (a : ZMod (q : ℕ))) =
      ∑ a ∈ reducedResidues (supportModulus S), ∏ q : S, fS q (a : ZMod (q : ℕ)) := by
    apply Finset.sum_congr rfl
    intro a _
    exact (prod_support_restrict hS (fun q => f q (a : ZMod (q : ℕ)))
      (fun q hq => hone q hq _)).symm
  rw [hrestrict, support_average_product S hSp fS, support_average_product Q hQ f]
  apply prod_support_restrict hS
    (fun q => (∑ v : (ZMod (q : ℕ))ˣ, f q (v : ZMod (q : ℕ))) / (q.val.totient : ℝ))
  intro q hq
  simp only [hone q hq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ZMod.card_units_eq_totient]
  exact div_self (by exact_mod_cast (Nat.totient_pos.mpr (hQ q.val q.prop).pos).ne')

private theorem supportModulus_union_le (S T : Finset ℕ) :
    supportModulus (S ∪ T) ≤ supportModulus S * supportModulus T := by
  classical
  have h := Finset.prod_union_inter (s₁ := S) (s₂ := T) (f := id)
  change supportModulus (S ∪ T) * supportModulus (S ∩ T) =
    supportModulus S * supportModulus T at h
  by_cases hzero : 0 ∈ S ∩ T
  · have hu : 0 ∈ S ∪ T := Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hzero).1)
    have : supportModulus (S ∪ T) = 0 := Finset.prod_eq_zero hu rfl
    rw [this]
    exact Nat.zero_le _
  · have hn : 1 ≤ supportModulus (S ∩ T) :=
      Finset.prod_pos (fun q hq => Nat.pos_of_ne_zero (fun he => hzero (he ▸ hq)))
    rw [← h]
    simpa using Nat.mul_le_mul_left (supportModulus (S ∪ T)) hn

noncomputable def labeledPolynomial {Q : Finset ℕ} {k : ℕ}
    (labels : Finset (Q → Option (Fin k))) (c : (Q → Option (Fin k)) → ℝ)
    (f : (q : Q) → Fin k → ZMod (q : ℕ) → ℝ) (x : (q : Q) → ZMod (q : ℕ)) : ℝ :=
  ∑ b ∈ labels, c b * labelEvaluation (fun q i => f q i (x q)) b

private noncomputable def pairCoordinate {Q : Finset ℕ} {k : ℕ}
    (f : (q : Q) → Fin k → ZMod (q : ℕ) → ℝ)
    (b : (Q → Option (Fin k)) × (Q → Option (Fin k)))
    (q : Q) (x : ZMod (q : ℕ)) : ℝ :=
  (b.1 q).elim 1 (fun i => f q i x) * (b.2 q).elim 1 (fun i => f q i x)

private theorem pairCoordinate_one_outside {Q : Finset ℕ} {k : ℕ}
    (f : (q : Q) → Fin k → ZMod (q : ℕ) → ℝ)
    (b : (Q → Option (Fin k)) × (Q → Option (Fin k))) (q : Q)
    (hq : q.val ∉ activeSupport b.1 ∪ activeSupport b.2) (x : ZMod (q : ℕ)) :
    pairCoordinate f b q x = 1 := by
  have h₁ : q ∉ activeIndices b.1 := fun h =>
    hq (Finset.mem_union.mpr (Or.inl ((mem_activeSupport b.1 q).mpr (Finset.mem_filter.mp h).2)))
  have h₂ : q ∉ activeIndices b.2 := fun h =>
    hq (Finset.mem_union.mpr (Or.inr ((mem_activeSupport b.2 q).mpr (Finset.mem_filter.mp h).2)))
  simp [pairCoordinate, option_eq_none_of_not_active b.1 q h₁,
    option_eq_none_of_not_active b.2 q h₂]

private theorem abs_pairCoordinate_le {Q : Finset ℕ} {k : ℕ}
    (f : (q : Q) → Fin k → ZMod (q : ℕ) → ℝ)
    (hf : ∀ q i x, |f q i x| ≤ 1)
    (b : (Q → Option (Fin k)) × (Q → Option (Fin k)))
    (q : Q) (x : ZMod (q : ℕ)) : |pairCoordinate f b q x| ≤ 1 := by
  unfold pairCoordinate
  rw [abs_mul]
  have localBound (a : Option (Fin k)) : |a.elim 1 (fun i => f q i x)| ≤ 1 := by
    cases a with
    | none => simp
    | some i => exact hf q i x
  simpa using mul_le_mul (localBound (b.1 q)) (localBound (b.2 q))
    (abs_nonneg _) zero_le_one

private theorem labeledPolynomial_sq {Q : Finset ℕ} {k : ℕ}
    (labels : Finset (Q → Option (Fin k))) (c : (Q → Option (Fin k)) → ℝ)
    (f : (q : Q) → Fin k → ZMod (q : ℕ) → ℝ) (x : (q : Q) → ZMod (q : ℕ)) :
    (labeledPolynomial labels c f x) ^ 2 =
      ∑ b ∈ labels ×ˢ labels, (c b.1 * c b.2) * ∏ q : Q, pairCoordinate f b q (x q) := by
  rw [labeledPolynomial, pow_two, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => ?_
  refine Finset.sum_congr rfl fun b hb => ?_
  simp only [labelEvaluation, pairCoordinate, Finset.prod_mul_distrib]
  ring

theorem labeledPolynomial_nat_eq_units {Q : Finset ℕ} {k : ℕ}
    (labels : Finset (Q → Option (Fin k))) (c : (Q → Option (Fin k)) → ℝ)
    (f : (q : Q) → Fin k → ZMod (q : ℕ) → ℝ) (n : ℕ)
    (hn : ∀ q : Q, n.Coprime q.val) :
    labeledPolynomial labels c f (fun q => (n : ZMod (q : ℕ))) =
      labeledPolynomial labels c f (fun q => (ZMod.unitOfCoprime n (hn q) : ZMod (q : ℕ))) :=
  rfl

theorem labeledPolynomial_square_window_comparison :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Q : Finset ℕ) (k D X : ℕ) (hQ : ∀ q ∈ Q, q.Prime),
      (∀ q ∈ Q, k ≤ q) → 2 ≤ X → D ^ 2 ≤ 2 * X →
      ∀ (labels : Finset (Q → Option (Fin k))) (c : (Q → Option (Fin k)) → ℝ)
        (f : (q : Q) → Fin k → ZMod (q : ℕ) → ℝ),
      labels ⊆ truncatedLabels Q k D →
      (∀ b ∈ labels, |c b| ≤ 1) → (∀ q i x, |f q i x| ≤ 1) →
      letI : ∀ q : Q, NeZero (q : ℕ) := fun q => ⟨(hQ q.val q.prop).ne_zero⟩
      |(∑ p ∈ primeWindow X, Real.log (p : ℝ) *
           (labeledPolynomial labels c f (fun q => (p : ZMod (q : ℕ)))) ^ 2) -
          (X : ℝ) *
           ((∑ u : ((q : Q) → (ZMod (q : ℕ))ˣ),
               (labeledPolynomial labels c f (fun q => (u q : ZMod (q : ℕ)))) ^ 2) /
             (Fintype.card ((q : Q) → (ZMod (q : ℕ))ˣ) : ℝ))| ≤
        (D : ℝ) ^ 6 * (C * Real.sqrt (X : ℝ) * (Real.log (6 * (D : ℝ) ^ 2 * (X : ℝ))) ^ 2) := by
  classical
  obtain ⟨C, hC, hAP⟩ := window_progression_bound
  refine ⟨C, hC, ?_⟩
  intro Q k D X hQ hk hX hD labels c f hlabels hc hf
  letI : ∀ q : Q, NeZero (q : ℕ) := fun q => ⟨(hQ q.val q.prop).ne_zero⟩
  let terms := labels ×ˢ labels
  let S (b : (Q → Option (Fin k)) × (Q → Option (Fin k))) :=
    activeSupport b.1 ∪ activeSupport b.2
  let modulus b := supportModulus (S b)
  let coeff (b : (Q → Option (Fin k)) × (Q → Option (Fin k))) := c b.1 * c b.2
  let ev b (n : ℕ) := ∏ q : Q, pairCoordinate f b q (n : ZMod (q : ℕ))
  have hS (b) : S b ⊆ Q := Finset.union_subset (activeSupport_subset b.1) (activeSupport_subset b.2)
  have hL {b} (hb : b ∈ labels) : supportModulus (activeSupport b) ≤ D :=
    (Finset.mem_filter.mp (hlabels hb)).2
  have hmod : ∀ b ∈ terms, 0 < modulus b ∧ modulus b ≤ D ^ 2 := by
    intro b hb
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hb
    refine ⟨supportModulus_pos (S b) (fun q hq => hQ q (hS b hq)), ?_⟩
    exact (supportModulus_union_le _ _).trans (by simpa [pow_two] using Nat.mul_le_mul (hL h₁) (hL h₂))
  have hcoeff : ∀ b ∈ terms, |coeff b| ≤ 1 := by
    intro b hb
    obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hb
    unfold coeff
    rw [abs_mul]
    simpa using mul_le_mul (hc b.1 h₁) (hc b.2 h₂) (abs_nonneg _) zero_le_one
  have hev : ∀ b ∈ terms, ∀ a ∈ reducedResidues (modulus b), |ev b a| ≤ 1 := by
    intro b _ a _
    unfold ev
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun q _ => abs_nonneg _)
      (fun q _ => abs_pairCoordinate_le f hf b q (a : ZMod (q : ℕ)))
  have hperiodic : ∀ b ∈ terms, ∀ p ∈ primeWindow X, ev b p = ev b (Nat.mod p (modulus b)) := by
    intro b _ p _
    exact (support_product_periodic (S := S b) (pairCoordinate f b)
      (pairCoordinate_one_outside f b) p).symm
  have htransfer := weighted_window_comparison_of_AP terms X (D ^ 2) modulus coeff ev
    hX hD hmod hcoeff hev hperiodic C hC hAP
  have hnatural (n : ℕ) :
      (labeledPolynomial labels c f (fun q => (n : ZMod (q : ℕ)))) ^ 2 =
        ∑ b ∈ terms, coeff b * ev b n :=
    labeledPolynomial_sq labels c f (fun q => (n : ZMod (q : ℕ)))
  have hmeans (b) :
      ((X : ℝ) / ((modulus b).totient : ℝ)) * (∑ a ∈ reducedResidues (modulus b), ev b a) =
      ((X : ℝ) / ((supportModulus Q).totient : ℝ)) *
        (∑ a ∈ reducedResidues (supportModulus Q), ev b a) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
    exact congrArg (fun y : ℝ => (X : ℝ) * y)
      (support_product_mean (hS b) hQ (pairCoordinate f b) (pairCoordinate_one_outside f b))
  have hmain :
      (X : ℝ) * ((∑ u : ((q : Q) → (ZMod (q : ℕ))ˣ),
            (labeledPolynomial labels c f (fun q => (u q : ZMod (q : ℕ)))) ^ 2) /
          (Fintype.card ((q : Q) → (ZMod (q : ℕ))ˣ) : ℝ)) =
        ∑ b ∈ terms, coeff b * (((X : ℝ) / ((modulus b).totient : ℝ)) *
          ∑ a ∈ reducedResidues (modulus b), ev b a) := by
    rw [← support_average_CRT Q hQ (fun x => (labeledPolynomial labels c f x) ^ 2)]
    simp_rw [hnatural, hmeans]
    rw [← mul_div_assoc, ← div_mul_eq_mul_div, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← Finset.mul_sum]
    ring
  have hcard₀ : labels.card ≤ D ^ 2 :=
    (Finset.card_le_card hlabels).trans (truncatedLabels_card_le Q k D hQ hk)
  have hcard : terms.card ≤ D ^ 4 := by
    unfold terms
    rw [Finset.card_product]
    calc
      _ ≤ (D ^ 2) * (D ^ 2) := Nat.mul_le_mul hcard₀ hcard₀
      _ = _ := by ring
  rw [hmain]
  simp_rw [hnatural]
  calc
    _ ≤ (terms.card : ℝ) * (D ^ 2 : ℕ) *
        (C * Real.sqrt (X : ℝ) * (Real.log (6 * (D ^ 2 : ℕ) * (X : ℝ))) ^ 2) := htransfer
    _ ≤ (D : ℝ) ^ 4 * (D : ℝ) ^ 2 *
        (C * Real.sqrt (X : ℝ) * (Real.log (6 * (D : ℝ) ^ 2 * (X : ℝ))) ^ 2) := by
      push_cast
      gcongr
      exact_mod_cast hcard
    _ = _ := by ring

theorem reducedLabels_subset_truncated {Q : Finset ℕ} {k D : ℕ} (i : Fin k) :
    reducedLabels Q D i ⊆ truncatedLabels Q k D :=
  Finset.filter_subset _ _

theorem labelWeight_abs_le {Q : Finset ℕ} {k : ℕ} (a : Finset Q → ℝ)
    (ha : ∀ s, |a s| ≤ 1) (b : Q → Option (Fin k)) : |labelWeight a b| ≤ 1 := by
  rw [labelWeight, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun j _ => abs_nonneg _) (fun j _ => ha _)

noncomputable def extendUnitScore {m : ℕ} (f : (ZMod m)ˣ → ℝ) (x : ZMod m) : ℝ := by
  classical
  exact if h : IsUnit x then f h.unit else 0

@[simp] theorem extendUnitScore_coe {m : ℕ} (f : (ZMod m)ˣ → ℝ) (u : (ZMod m)ˣ) :
    extendUnitScore f (u : ZMod m) = f u := by
  unfold extendUnitScore
  rw [dite_eq_left u.isUnit]
  congr 1
  exact Units.ext (IsUnit.unit_spec u.isUnit)

theorem abs_extendUnitScore_le {m : ℕ} (f : (ZMod m)ˣ → ℝ) (h : ∀ u, |f u| ≤ 1)
    (x : ZMod m) : |extendUnitScore f x| ≤ 1 := by
  classical
  unfold extendUnitScore
  by_cases hx : IsUnit x
  · rw [dite_eq_left hx]
    exact h _
  · rw [dite_eq_right hx]
    norm_num

end FactorialAvoidance
end

/- Correlations and the diagonal of the sieve moment -/
section
open scoped BigOperators
open Filter Topology

namespace P1059Research

theorem factorial_index_over_log_tendsTo_zero :
    Tendsto (fun m : ℕ => (m : ℝ) / Real.log m.factorial) atTop (𝓝 0) := by
  have log_limit : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have denominator_limit :
      Tendsto (fun m : ℕ => Real.log (m : ℝ) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using (tendsto_atTop_add_const_right atTop (-1 : ℝ) log_limit)
  have upper_limit :
      Tendsto (fun m : ℕ => (Real.log (m : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp denominator_limit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper_limit ?_ ?_
  · exact .of_forall (fun m => div_nonneg (by positivity) (Real.log_natCast_nonneg _))
  · filter_upwards [eventually_ge_atTop (1 : ℕ), denominator_limit.eventually_gt_atTop 0] with
      m hm hlog
    have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg m
    have hp : 0 ≤ Real.log (2 * Real.pi) :=
      Real.log_nonneg (by nlinarith [Real.pi_gt_three])
    have hStirling := Stirling.le_log_factorial_stirling (by omega : m ≠ 0)
    have hbound : (m : ℝ) * (Real.log (m : ℝ) - 1) ≤ Real.log m.factorial := by
      linarith
    have hpositive : 0 < Real.log m.factorial :=
      (mul_pos (by exact_mod_cast (show 0 < m by omega)) hlog).trans_le hbound
    rw [inv_eq_one_div]
    exact (div_le_div_iff₀ hpositive hlog).2 (by simpa using hbound)

theorem exists_covered_of_weighted_margins
    {A I : Type*} [Fintype I] (P : Finset A) (weight : A → ℝ)
    (covered : A → I → Prop) [∀ p i, Decidable (covered p i)]
    (hwt : ∀ p ∈ P, 0 ≤ weight p)
    (hmargin : (∑ p ∈ P, ∑ i : I, if covered p i then 0 else weight p) <
      ∑ p ∈ P, weight p) :
    ∃ p ∈ P, 0 < weight p ∧ ∀ i, covered p i := by
  classical
  by_contra! hnone
  apply (not_le.mpr hmargin)
  apply Finset.sum_le_sum
  intro p hp
  by_cases hpos : 0 < weight p
  · obtain ⟨i, hi⟩ := hnone p hp hpos
    calc
      weight p = (if covered p i then 0 else weight p) := by simp [hi]
      _ ≤ ∑ j, if covered p j then 0 else weight p := by
        refine Finset.single_le_sum (f := fun j => if covered p j then 0 else weight p)
          (fun j _ => ?_) (Finset.mem_univ i)
        split <;> first | exact le_rfl | exact hwt p hp
  · exact (le_of_not_gt hpos).trans (Finset.sum_nonneg (fun j _ => by
      split <;> first | exact le_rfl | exact hwt p hp))

theorem composite_of_proper_prime_divisor
    {p n : ℕ} (hp : p.Prime) (hpn : p < n) (hdvd : p ∣ n) : 1 < n ∧ ¬n.Prime := by
  refine ⟨(Nat.Prime.one_lt hp).trans hpn, fun hn => ?_⟩
  exact hpn.ne ((Nat.dvd_prime hn).mp hdvd |>.resolve_left hp.ne_one)

noncomputable def pointMass {A : Type*} [DecidableEq A] (a x : A) : ℝ :=
  if x = a then 1 else 0

noncomputable def localScore {A : Type*} [DecidableEq A] (r : ℝ) (a x : A) : ℝ :=
  r - (r + 1) * pointMass a x

lemma sum_pointMass {A : Type*} [Fintype A] [DecidableEq A] (a : A) :
    (∑ x, pointMass a x) = 1 := by
  simp [pointMass]

lemma sum_pointMass_product {A : Type*} [Fintype A] [DecidableEq A] (a b : A) :
    (∑ x, pointMass a x * pointMass b x) = if a = b then 1 else 0 := by
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b <;> simp [pointMass, h]
  · intro x _ hx
    simp [pointMass, hx]
  · simp

lemma sum_localScore {A : Type*} [Fintype A] [DecidableEq A] (r : ℝ) (a : A) :
    (∑ x, localScore r a x) = Fintype.card A * r - (r + 1) := by
  simp [localScore, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_pointMass]

lemma sum_localScore_product {A : Type*} [Fintype A] [DecidableEq A] (r : ℝ) (a b : A) :
    (∑ x, localScore r a x * localScore r b x) =
      Fintype.card A * r ^ 2 - 2 * r * (r + 1) +
        (r + 1) ^ 2 * (if a = b then 1 else 0) := by
  calc
    _ = ∑ x, (r ^ 2 - (r * (r + 1)) * pointMass a x -
      (r * (r + 1)) * pointMass b x + (r + 1) ^ 2 * (pointMass a x * pointMass b x)) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      unfold localScore
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, sum_pointMass, sum_pointMass_product,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      ring

lemma mean_localScore_zero {A : Type*} [Fintype A] [DecidableEq A] (hA : 2 ≤ Fintype.card A)
    (a : A) :
    (∑ x, localScore (1 / ((Fintype.card A : ℝ) - 1)) a x) / Fintype.card A = 0 := by
  have hA' : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast hA
  rw [sum_localScore]
  field_simp [show (Fintype.card A : ℝ) - 1 ≠ 0 by linarith]
  ring

lemma mean_localScore_product
    {A : Type*} [Fintype A] [DecidableEq A] (hA : 2 ≤ Fintype.card A) (a b : A) :
    let r : ℝ := 1 / ((Fintype.card A : ℝ) - 1)
    (∑ x, localScore r a x * localScore r b x) / Fintype.card A =
      if a = b then r else -r ^ 2 := by
  have hA' : (2 : ℝ) ≤ Fintype.card A := by exact_mod_cast hA
  have hc : (Fintype.card A : ℝ) ≠ 0 := by linarith
  have hd : (Fintype.card A : ℝ) - 1 ≠ 0 := by linarith
  dsimp
  rw [sum_localScore_product]
  by_cases h : a = b <;> simp only [h, ite_true, ite_false] <;> field_simp [hc, hd] <;> ring

theorem average_product_coordinates {Q : Type*} [Fintype Q] [DecidableEq Q]
    {U : Q → Type*} [∀ i, Fintype (U i)] (g : ∀ i, U i → ℝ) :
    (∑ k : ∀ i, U i, ∏ i, g i (k i)) / Fintype.card (∀ i, U i) =
      ∏ i, (∑ t : U i, g i t) / Fintype.card (U i) := by
  classical
  rw [← Fintype.prod_sum g, Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib]

theorem abs_quadratic_form_le_of_row_sum
    {A : Type*} [Fintype A] (K : A → A → ℝ) (c : A → ℝ) (ε : ℝ)
    (hsymm : ∀ a b, |K a b| = |K b a|)
    (hrow : ∀ a, ∑ b, |K a b| ≤ ε) :
    |∑ a, ∑ b, c a * c b * K a b| ≤ ε * ∑ a, (c a) ^ 2 := by
  have hAbs : |∑ a, ∑ b, c a * c b * K a b| ≤ ∑ a, ∑ b, |c a * c b * K a b| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
  have hpoint (a b : A) : 2 * |c a * c b * K a b| ≤
      ((c a) ^ 2 + (c b) ^ 2) * |K a b| := by
    have htwo : 2 * |c a| * |c b| ≤ (c a) ^ 2 + (c b) ^ 2 := by
      nlinarith [sq_nonneg (|c a| - |c b|), sq_abs (c a), sq_abs (c b)]
    simpa only [abs_mul, mul_assoc] using mul_le_mul_of_nonneg_right htwo (abs_nonneg (K a b))
  have hswap : (∑ a, ∑ b, (c b) ^ 2 * |K a b|) = ∑ a, ∑ b, (c a) ^ 2 * |K a b| := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun b _ => by rw [hsymm b a]))
  have hmajor : (∑ a, ∑ b, ((c a) ^ 2 + (c b) ^ 2) * |K a b|) =
      2 * ∑ a, (c a) ^ 2 * ∑ b, |K a b| := by
    simp only [add_mul, Finset.sum_add_distrib]
    rw [hswap, two_mul]
    simp only [Finset.mul_sum]
  have bound_two : 2 * |∑ a, ∑ b, c a * c b * K a b| ≤ 2 * (ε * ∑ a, (c a) ^ 2) :=
    calc
      _ ≤ 2 * ∑ a, ∑ b, |c a * c b * K a b| :=
        mul_le_mul_of_nonneg_left hAbs (by norm_num)
      _ = ∑ a, ∑ b, 2 * |c a * c b * K a b| := by simp only [Finset.mul_sum]
      _ ≤ ∑ a, ∑ b, ((c a) ^ 2 + (c b) ^ 2) * |K a b| :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpoint a b
      _ = 2 * ∑ a, (c a) ^ 2 * ∑ b, |K a b| := hmajor
      _ ≤ 2 * (ε * ∑ a, (c a) ^ 2) := by
        gcongr
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun a _ => by
          rw [mul_comm ε]
          exact mul_le_mul_of_nonneg_left (hrow a) (sq_nonneg _)
  linarith

noncomputable def normalizedPair {I : Type*} [DecidableEq I]
    (r : ℝ) (a b : Option I) : ℝ :=
  match a, b with
  | none, none => 1
  | some i, some j => if i = j then 1 else -r
  | _, _ => 0

lemma normalizedPair_diagonal {I : Type*} [DecidableEq I] (r : ℝ) (a : Option I) :
    normalizedPair r a a = 1 := by
  cases a <;> simp [normalizedPair]

lemma normalizedPair_comm {I : Type*} [DecidableEq I] (r : ℝ) (a b : Option I) :
    normalizedPair r a b = normalizedPair r b a := by
  cases a <;> cases b <;> simp [normalizedPair, eq_comm]

lemma sum_abs_normalizedPair_le {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (hr : 0 ≤ r) (a : Option I) :
    ∑ b, |normalizedPair r a b| ≤
      if a.isSome then 1 + Fintype.card I * r else 1 := by
  cases a with
  | none => simp [Fintype.sum_option, normalizedPair]
  | some i =>
    simp only [Fintype.sum_option, normalizedPair, abs_zero, zero_add,
      Option.isSome_some, ite_true]
    calc
      _ ≤ ∑ b : I, (pointMass i b + r) := by
        apply Finset.sum_le_sum
        intro b _
        by_cases h : i = b
        · simp [h, pointMass, hr]
        · simp [h, Ne.symm h, pointMass, abs_of_nonneg hr]
      _ = _ := by
        simp [Finset.sum_add_distrib, sum_pointMass, nsmul_eq_mul]

noncomputable def normalizedKernel {Q I : Type*} [Fintype Q] [DecidableEq I]
    (r : Q → ℝ) (a b : Q → Option I) : ℝ :=
  ∏ q, normalizedPair (r q) (a q) (b q)

lemma normalizedKernel_diag {Q I : Type*} [Fintype Q] [DecidableEq I]
    (r : Q → ℝ) (a : Q → Option I) : normalizedKernel r a a = 1 := by
  simp [normalizedKernel, normalizedPair_diagonal]

lemma normalizedKernel_symm {Q I : Type*} [Fintype Q] [DecidableEq I]
    (r : Q → ℝ) (a b : Q → Option I) : normalizedKernel r a b = normalizedKernel r b a := by
  exact Finset.prod_congr rfl (fun q _ => normalizedPair_comm _ _ _)

lemma normalizedKernel_row_le {Q I : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]
    (r : Q → ℝ) (hr : ∀ q, 0 ≤ r q) (a : Q → Option I) :
    ∑ b : Q → Option I, |normalizedKernel r a b| ≤
      ∏ q, if (a q).isSome then 1 + Fintype.card I * r q else 1 := by
  simp only [normalizedKernel, Finset.abs_prod]
  rw [← Fintype.prod_sum (fun q b => |normalizedPair (r q) (a q) b|)]
  exact Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (fun q _ => sum_abs_normalizedPair_le (r q) (hr q) (a q))

end P1059Research
namespace P1059Research

noncomputable def evaluateLocal {I U : Type*} [DecidableEq U] (r : ℝ)
    (label : I → U) (a : Option I) (x : U) : ℝ :=
  match a with
  | none => 1
  | some i => localScore r (label i) x

def localMass {I : Type*} (r : ℝ) (a : Option I) : ℝ :=
  a.elim 1 (fun _ => r)

lemma abs_localScore_le_one {U : Type*} [DecidableEq U] {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) (u x : U) : |localScore r u x| ≤ 1 := by
  by_cases h : x = u
  · have hvalue : localScore r u x = -1 := by
      simp [localScore, pointMass, h]
    rw [hvalue]
    norm_num
  · simp [localScore, pointMass, h, abs_of_nonneg hr, hr']

lemma local_correlation {I U : Type*} [DecidableEq I] [Fintype U] [DecidableEq U]
    (label : I → U) (hinj : Function.Injective label) (hU : 2 ≤ Fintype.card U)
    (a b : Option I) :
    let r : ℝ := 1 / ((Fintype.card U : ℝ) - 1)
    (∑ x, evaluateLocal r label a x * evaluateLocal r label b x) / Fintype.card U =
      localMass r a * normalizedPair r a b := by
  have hc : (Fintype.card U : ℝ) ≠ 0 := by
    exact_mod_cast (show Fintype.card U ≠ 0 by omega)
  cases a with
  | none =>
    cases b with
    | none => simp [evaluateLocal, localMass, normalizedPair, hc]
    | some j =>
      simpa [evaluateLocal, localMass, normalizedPair] using
        mean_localScore_zero hU (label j)
  | some i =>
    cases b with
    | none =>
      simpa [evaluateLocal, localMass, normalizedPair] using
        mean_localScore_zero hU (label i)
    | some j =>
      have huv := mean_localScore_product hU (label i) (label j)
      by_cases h : i = j
      · subst j
        simpa [evaluateLocal, localMass, normalizedPair] using huv
      · have hl : label i ≠ label j := fun h' => h (hinj h')
        simpa [evaluateLocal, localMass, normalizedPair, hl, h, pow_two] using huv

noncomputable def subgroupMass {Q I : Type*} [Fintype Q] (r : Q → ℝ)
    (a : Q → Option I) : ℝ :=
  ∏ q, localMass (r q) (a q)

lemma subgroupMass_nonneg {Q I : Type*} [Fintype Q] (r : Q → ℝ)
    (hr : ∀ q, 0 ≤ r q) (a : Q → Option I) : 0 ≤ subgroupMass r a := by
  apply Finset.prod_nonneg
  intro q _
  cases h : a q <;> simp [localMass, hr]

lemma subgroupMass_eq_of_kernel_ne_zero
    {Q I : Type*} [Fintype Q] [DecidableEq I] (r : Q → ℝ) {a b : Q → Option I}
    (hab : normalizedKernel r a b ≠ 0) : subgroupMass r a = subgroupMass r b := by
  classical
  apply Finset.prod_congr rfl
  intro q _
  have hn : normalizedPair (r q) (a q) (b q) ≠ 0 := by
    intro h
    exact hab (Finset.prod_eq_zero (Finset.mem_univ q) h)
  cases ha : a q <;> cases hb : b q <;> simp_all [localMass, normalizedPair]

noncomputable def evaluateTerm {Q I : Type*} {U : Q → Type*} [Fintype Q]
    [∀ q, DecidableEq (U q)] (r : Q → ℝ) (label : ∀ q, I → U q)
    (a : Q → Option I) (x : ∀ q, U q) : ℝ :=
  ∏ q, evaluateLocal (r q) (label q) (a q) (x q)

theorem product_correlation
    {Q I : Type*} {U : Q → Type*} [Fintype Q] [DecidableEq Q] [DecidableEq I]
    [∀ q, Fintype (U q)] [∀ q, DecidableEq (U q)]
    (label : ∀ q, I → U q) (hinj : ∀ q, Function.Injective (label q))
    (hU : ∀ q, 2 ≤ Fintype.card (U q)) (a b : Q → Option I) :
    let r : Q → ℝ := fun q => 1 / ((Fintype.card (U q) : ℝ) - 1)
    (∑ x, evaluateTerm r label a x * evaluateTerm r label b x) / Fintype.card (∀ q, U q) =
      subgroupMass r a * normalizedKernel r a b := by
  dsimp
  simp only [evaluateTerm, subgroupMass, normalizedKernel, ← Finset.prod_mul_distrib]
  rw [average_product_coordinates (U := U) (fun q x =>
    evaluateLocal (1 / ((Fintype.card (U q) : ℝ) - 1)) (label q) (a q) x *
    evaluateLocal (1 / ((Fintype.card (U q) : ℝ) - 1)) (label q) (b q) x)]
  exact Finset.prod_congr rfl (fun q _ => local_correlation (label q) (hinj q) (hU q) (a q) (b q))

end P1059Research
namespace P1059Research

def labelFiber {Q I : Type*} [Fintype Q] [DecidableEq I]
    (a : Q → Option I) (i : I) : Finset Q :=
  Finset.univ.filter (fun q => a q = some i)

def labelSupport {Q I : Type*} [Fintype Q] (a : Q → Option I) : Finset Q :=
  Finset.univ.filter (fun q => (a q).isSome)

@[simp] lemma mem_labelFiber {Q I : Type*} [Fintype Q] [DecidableEq I]
    (a : Q → Option I) (i : I) (q : Q) :
    q ∈ labelFiber a i ↔ a q = some i := by
  simp [labelFiber]

lemma labelFiber_injective {Q I : Type*} [Fintype Q] [DecidableEq I] :
    Function.Injective (labelFiber : (Q → Option I) → I → Finset Q) := by
  intro a b h
  funext q
  have hiff (i : I) : a q = some i ↔ b q = some i :=
    (mem_labelFiber a i q).symm.trans ((congrArg (q ∈ ·) (congrFun h i)).to_iff.trans
      (mem_labelFiber b i q))
  cases ha : a q with
  | none =>
    cases hb : b q with
    | none => rfl
    | some j =>
      have := (hiff j).mpr hb
      simp [ha] at this
  | some i => exact ((hiff i).mp ha).symm

lemma labelFiber_disjoint {Q I : Type*} [Fintype Q] [DecidableEq I] [DecidableEq Q]
    (a : Q → Option I) {i j : I} (hij : i ≠ j) :
    Disjoint (labelFiber a i) (labelFiber a j) := by
  refine Finset.disjoint_left.mpr (fun q hi hj => ?_)
  rw [mem_labelFiber] at hi hj
  exact hij (Option.some.inj (hi.symm.trans hj))

noncomputable def packFiber {Q I : Type*} (s : I → Finset Q) (q : Q) : Option I := by
  classical
  exact if h : ∃ i, q ∈ s i then some (Classical.choose h) else none

lemma labelFiber_packFiber
    {Q I : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq I]
    (s : I → Finset Q) (hd : ∀ i j, i ≠ j → Disjoint (s i) (s j)) (i : I) :
    labelFiber (packFiber s) i = s i := by
  classical
  ext q
  rw [mem_labelFiber, packFiber]
  by_cases h : ∃ j, q ∈ s j
  · rw [dif_pos h, Option.some.injEq]
    refine ⟨?_, ?_⟩
    · intro heq
      simpa [heq] using Classical.choose_spec h
    · intro hqi
      by_contra hne
      exact (Finset.disjoint_left.mp (hd _ _ hne)) (Classical.choose_spec h) hqi
  · rw [dif_neg h]
    simp only [reduceCtorEq, false_iff]
    exact fun hqi => h ⟨i, hqi⟩

lemma sum_labelFibers
    {Q I R : Type*} [Fintype Q] [Fintype I] [DecidableEq I] [AddCommMonoid R]
    (a : Q → Option I) (f : Q → R) :
    ∑ i, ∑ q ∈ labelFiber a i, f q = ∑ q ∈ labelSupport a, f q := by
  classical
  simp only [labelFiber, labelSupport, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  cases h : a q with
  | none => simp [h]
  | some j => simp [h, eq_comm]

lemma prod_labelFibers
    {Q I R : Type*} [Fintype Q] [Fintype I] [DecidableEq I] [CommMonoid R]
    (a : Q → Option I) (f : Q → R) :
    ∏ i, ∏ q ∈ labelFiber a i, f q = ∏ q ∈ labelSupport a, f q := by
  classical
  simp only [labelFiber, labelSupport, Finset.prod_filter]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro q _
  cases h : a q with
  | none => simp [h]
  | some j => simp [h, eq_comm]

noncomputable def labelCoeff {Q I : Type*} [Fintype Q] [DecidableEq I] [Fintype I]
    (c : Finset Q → ℝ) (a : Q → Option I) : ℝ :=
  ∏ i, c (labelFiber a i)

lemma label_diagonal_mass
    {Q I : Type*} [Fintype Q] [Fintype I] [DecidableEq I]
    (c : Finset Q → ℝ) (r : Q → ℝ) (a : Q → Option I) :
    ∏ i, (c (labelFiber a i)) ^ 2 * (∏ q ∈ labelFiber a i, r q) =
      (labelCoeff c a) ^ 2 * subgroupMass r a := by
  simp only [Finset.prod_mul_distrib, ← Finset.prod_pow, prod_labelFibers, labelCoeff,
    subgroupMass, labelSupport, Finset.prod_filter]
  congr 1
  apply Finset.prod_congr rfl
  intro q _
  cases h : a q <;> simp [h, localMass]

end P1059Research
namespace P1059Research

noncomputable def residueRho {Q : Type*} (U : Q → Type*) [∀ q, Fintype (U q)]
    (q : Q) : ℝ :=
  1 / ((Fintype.card (U q) : ℝ) - 1)

noncomputable def finitePolynomial
    {Q I V : Type*} {U : Q → Type*} [Fintype Q] [Fintype V]
    [∀ q, Fintype (U q)] [∀ q, DecidableEq (U q)]
    (label : ∀ q, I → U q) (a : V → Q → Option I) (c : V → ℝ) (x : ∀ q, U q) : ℝ :=
  ∑ v, c v * evaluateTerm (residueRho U) label (a v) x

noncomputable def polynomialDiagonal
    {Q I V : Type*} [Fintype Q] [Fintype V]
    (r : Q → ℝ) (a : V → Q → Option I) (c : V → ℝ) : ℝ :=
  ∑ v, (c v) ^ 2 * subgroupMass r (a v)

theorem polynomial_mean_square_eq
    {Q I V : Type*} {U : Q → Type*}
    [Fintype Q] [DecidableEq Q] [Fintype V] [DecidableEq I]
    [∀ q, Fintype (U q)] [∀ q, DecidableEq (U q)]
    (label : ∀ q, I → U q) (hinj : ∀ q, Function.Injective (label q))
    (hU : ∀ q, 2 ≤ Fintype.card (U q))
    (a : V → Q → Option I) (c : V → ℝ) :
    (∑ x, (finitePolynomial label a c x) ^ 2) / Fintype.card (∀ q, U q) =
      ∑ v, ∑ w, c v * c w * subgroupMass (residueRho U) (a v) *
        normalizedKernel (residueRho U) (a v) (a w) := by
  let E (v : V) (x : ∀ q, U q) := evaluateTerm (residueRho U) label (a v) x
  let D : ℝ := Fintype.card (∀ q, U q)
  change (∑ x, (∑ v, c v * E v x) ^ 2) / D = _
  simp only [pow_two, Finset.sum_mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset V))]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset V))]
  apply Finset.sum_congr rfl
  intro w _
  calc
    _ = (c v * c w) * ((∑ x, E v x * E w x) / D) := by
      rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      ring
    _ = _ := by
      have hcorr := product_correlation label hinj hU (a v) (a w)
      change (∑ x, E v x * E w x) / D =
        subgroupMass (residueRho U) (a v) *
          normalizedKernel (residueRho U) (a v) (a w) at hcorr
      rw [hcorr]
      ring

noncomputable def offDiagonalKernel
    {Q I V : Type*} [Fintype Q] [DecidableEq I] [DecidableEq V]
    (r : Q → ℝ) (a : V → Q → Option I) (v w : V) : ℝ :=
  if v = w then 0 else normalizedKernel r (a v) (a w)

lemma offDiagonalKernel_symm
    {Q I V : Type*} [Fintype Q] [DecidableEq I] [DecidableEq V]
    (r : Q → ℝ) (a : V → Q → Option I) (v w : V) :
    offDiagonalKernel r a v w = offDiagonalKernel r a w v := by
  by_cases h : v = w
  · subst w
    simp [offDiagonalKernel]
  · simp [offDiagonalKernel, h, Ne.symm h, normalizedKernel_symm]

theorem polynomial_mean_square_close
    {Q I V : Type*} {U : Q → Type*}
    [Fintype Q] [DecidableEq Q] [Fintype V] [DecidableEq I] [DecidableEq V]
    [∀ q, Fintype (U q)] [∀ q, DecidableEq (U q)]
    (label : ∀ q, I → U q) (hinj : ∀ q, Function.Injective (label q))
    (hU : ∀ q, 2 ≤ Fintype.card (U q))
    (a : V → Q → Option I) (c : V → ℝ) (δ : ℝ)
    (hrow : ∀ v, ∑ w, |offDiagonalKernel (residueRho U) a v w| ≤ δ) :
    |(∑ x, (finitePolynomial label a c x) ^ 2) / Fintype.card (∀ q, U q) -
      polynomialDiagonal (residueRho U) a c| ≤
      δ * polynomialDiagonal (residueRho U) a c := by
  let r := residueRho U
  let mass (v : V) := subgroupMass r (a v)
  let scaled (v : V) := c v * Real.sqrt (mass v)
  have hr : ∀ q, 0 ≤ r q := by
    intro q
    have hc : (2 : ℝ) ≤ Fintype.card (U q) := by exact_mod_cast hU q
    exact div_nonneg zero_le_one (by show 0 ≤ (Fintype.card (U q) : ℝ) - 1; linarith)
  have hmass (v : V) : 0 ≤ mass v := subgroupMass_nonneg r hr (a v)
  have hsplit (v w : V) :
      c v * c w * mass v * normalizedKernel r (a v) (a w) =
        (if v = w then (c v) ^ 2 * mass v else 0) +
          scaled v * scaled w * offDiagonalKernel r a v w := by
    by_cases h : v = w
    · subst w
      simp [normalizedKernel_diag, offDiagonalKernel, pow_two]
    · by_cases hK : normalizedKernel r (a v) (a w) = 0
      · simp [offDiagonalKernel, h, hK]
      · have hm : mass v = mass w := subgroupMass_eq_of_kernel_ne_zero r hK
        simp only [h, ite_false, zero_add, scaled, offDiagonalKernel, ← hm]
        calc
          _ = c v * c w * (Real.sqrt (mass v)) ^ 2 * normalizedKernel r (a v) (a w) := by
            rw [Real.sq_sqrt (hmass v)]
          _ = _ := by ring
  rw [polynomial_mean_square_eq label hinj hU a c]
  change |(∑ v, ∑ w, c v * c w * mass v * normalizedKernel r (a v) (a w)) -
    ∑ v, (c v) ^ 2 * mass v| ≤ δ * ∑ v, (c v) ^ 2 * mass v
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_sub_cancel_left]
  have hκ (v w : V) : |offDiagonalKernel r a v w| = |offDiagonalKernel r a w v| :=
    congrArg abs (offDiagonalKernel_symm r a v w)
  have hq := abs_quadratic_form_le_of_row_sum (offDiagonalKernel r a) scaled δ hκ hrow
  refine hq.trans_eq (congrArg (δ * ·) (Finset.sum_congr rfl (fun v _ => ?_)))
  simp [scaled, mul_pow, Real.sq_sqrt (hmass v)]

end P1059Research

open scoped BigOperators

namespace P1059Research

noncomputable def tupleMass {T : Type*} {k : ℕ} (w : T → ℝ) (a : Fin k → T) : ℝ :=
  ∏ i, w (a i)

noncomputable def tupleEnergy {T : Type*} {k : ℕ} (energy : T → ℝ) (a : Fin k → T) : ℝ :=
  ∑ i, energy (a i)

lemma tupleMass_nonneg {T : Type*} {k : ℕ} (w : T → ℝ) (hw : ∀ t, 0 ≤ w t)
    (a : Fin k → T) : 0 ≤ tupleMass w a :=
  Finset.prod_nonneg fun i _ => hw (a i)

lemma total_tuple_mass {T : Type*} [Fintype T] (k : ℕ) (w : T → ℝ) :
    ∑ a : Fin k → T, tupleMass w a = (∑ t, w t) ^ k := by
  simpa only [tupleMass, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Fintype.prod_sum (fun _ : Fin k => w)).symm

open scoped Classical in
noncomputable def tupleTail {T : Type*} [Fintype T] (k : ℕ) (energy : T → ℝ) (D : ℝ) :
    Finset (Fin k → T) :=
  Finset.univ.filter (fun a => D < tupleEnergy energy a)

theorem high_energy_mass_le
    {T : Type*} [Fintype T] (k : ℕ) (w energy : T → ℝ)
    (hw : ∀ t, 0 ≤ w t) (D β : ℝ) (hβ : 0 ≤ β) :
    (∑ a ∈ tupleTail k energy D, tupleMass w a) ≤
      Real.exp (-β * D) * (∑ t, w t * Real.exp (β * energy t)) ^ k := by
  classical
  unfold tupleTail
  let tilted (t : T) : ℝ := w t * Real.exp (β * energy t)
  have ht (t : T) : 0 ≤ tilted t := mul_nonneg (hw t) (Real.exp_pos _).le
  have hpoint (a : Fin k → T) (ha : D < tupleEnergy energy a) :
      tupleMass w a ≤ Real.exp (-β * D) * tupleMass tilted a := by
    have hfac : Real.exp (-β * D) * tupleMass tilted a =
        tupleMass w a * Real.exp (β * (tupleEnergy energy a - D)) := by
      simp only [tupleMass, tilted, Finset.prod_mul_distrib, ← Real.exp_sum,
        ← Finset.mul_sum, ← mul_assoc]
      rw [mul_comm (Real.exp (-β * D)), mul_assoc, ← Real.exp_add]
      congr 2
      unfold tupleEnergy
      ring
    rw [hfac]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.one_le_exp_iff.mpr (mul_nonneg hβ (sub_nonneg.mpr ha.le))) (tupleMass_nonneg w hw a)
  calc
    _ ≤ ∑ a : Fin k → T with D < tupleEnergy energy a,
        Real.exp (-β * D) * tupleMass tilted a :=
      Finset.sum_le_sum fun a ha => hpoint a (Finset.mem_filter.mp ha).2
    _ ≤ ∑ a : Fin k → T, Real.exp (-β * D) * tupleMass tilted a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun a _ _ =>
        mul_nonneg (Real.exp_nonneg _) (tupleMass_nonneg tilted ht a)
    _ = _ := by
      rw [← Finset.mul_sum, total_tuple_mass]

open scoped Classical in
theorem joint_label_mass_le
    {T : Type*} [Fintype T] {k : ℕ} (i j : Fin k) (hij : i ≠ j)
    (P : T → Prop) (w : T → ℝ) (_hw : ∀ t, 0 ≤ w t) (hA : 1 ≤ ∑ t, w t) :
    (∑ a : Fin k → T with P (a i) ∧ P (a j), tupleMass w a) ≤
      (∑ t : T with P t, w t) ^ 2 * (∑ t, w t) ^ k := by
  classical
  let marked (l : Fin k) (t : T) : ℝ :=
    if l = i ∨ l = j then if P t then w t else 0 else w t
  have hterm (a : Fin k → T) :
      (if P (a i) ∧ P (a j) then tupleMass w a else 0) = ∏ l, marked l (a l) := by
    by_cases h : P (a i) ∧ P (a j)
    · rw [ite_eq_left h]
      apply Finset.prod_congr rfl
      intro l _
      by_cases hl : l = i ∨ l = j
      · rcases hl with rfl | rfl
        · simp [marked, h.1]
        · simp [marked, h.2]
      · simp [marked, hl]
    · rw [ite_eq_right h]
      by_cases hi : P (a i)
      · have hj : ¬ P (a j) := fun hj => h ⟨hi, hj⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [marked, hj])).symm
      · exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [marked, hi])).symm
  rw [Finset.sum_filter]
  simp_rw [hterm]
  rw [← Fintype.prod_sum marked]
  let A : ℝ := ∑ t, w t
  let B : ℝ := ∑ t : T with P t, w t
  let R : Finset (Fin k) := (Finset.univ.erase i).erase j
  let F (l : Fin k) : ℝ := ∑ t : T, marked l t
  have hj : j ∈ (Finset.univ : Finset (Fin k)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have hsplit : (∏ l : Fin k, F l) = (∏ l ∈ R, F l) * F j * F i := by
    simp only [R, Finset.prod_erase_mul _ F hj, Finset.prod_erase_mul _ F (Finset.mem_univ i)]
  have hFi : F i = B := by simp [F, B, marked, Finset.sum_filter]
  have hFj : F j = B := by simp [F, B, marked, Finset.sum_filter]
  have hprod : (∏ l ∈ R, F l) = A ^ R.card := by
    calc
      _ = ∏ _l ∈ R, A := by
        refine Finset.prod_congr rfl (fun l hl => ?_)
        have hjl : l ≠ j := (Finset.mem_erase.mp hl).1
        have hil : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        simp [F, A, marked, hil, hjl]
      _ = _ := Finset.prod_const A
  have hR : R.card ≤ k := by
    simpa using Finset.card_le_univ R
  change (∏ l, F l) ≤ B ^ 2 * A ^ k
  rw [hsplit, hFi, hFj, hprod]
  calc
    _ = B ^ 2 * A ^ R.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hR) (sq_nonneg B)

open scoped Classical in
theorem mass_of_union_le
    {A J : Type*} [Fintype J] (S : Finset A) (f : A → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (P : J → A → Prop) :
    (∑ x ∈ S with ∃ j, P j x, f x) ≤ ∑ j : J, ∑ x ∈ S with P j x, f x := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x hx
  by_cases h : ∃ j, P j x
  · obtain ⟨j, hj⟩ := h
    have hle := Finset.single_le_sum
      (f := fun a : J => if P a x then f x else 0)
      (fun a _ => by by_cases ha : P a x <;> simp [ha, hf x hx])
      (Finset.mem_univ j)
    simpa [hj, show ∃ j, P j x from ⟨j, hj⟩] using hle
  · simp only [h, ite_false]
    exact Finset.sum_nonneg (fun j _ => by by_cases hj : P j x <;> simp [hj, hf x hx])

open scoped Classical in
noncomputable def overlappingTuples {T Q : Type*} [Fintype T] [Fintype Q]
    (k : ℕ) (F : Q → T → Prop) : Finset (Fin k → T) :=
  Finset.univ.filter (fun a => ∃ q i j, i ≠ j ∧ F q (a i) ∧ F q (a j))

open scoped Classical in
noncomputable def occurrenceMass {T Q : Type*} [Fintype T]
    (F : Q → T → Prop) (w : T → ℝ) (q : Q) : ℝ :=
  ∑ t : T with F q t, w t

theorem overlapping_tuple_mass_le
    {T Q : Type*} [Fintype T] [Fintype Q] (k : ℕ)
    (F : Q → T → Prop) (w : T → ℝ)
    (hw : ∀ t, 0 ≤ w t) (hA : 1 ≤ ∑ t, w t) :
    (∑ a ∈ overlappingTuples k F, tupleMass w a) ≤
      (∑ q : Q, (occurrenceMass F w q) ^ 2) * (k : ℝ) ^ 2 * (∑ t, w t) ^ k := by
  classical
  unfold overlappingTuples occurrenceMass
  let P (b : Q × Fin k × Fin k) (a : Fin k → T) : Prop :=
    b.2.1 ≠ b.2.2 ∧ F b.1 (a b.2.1) ∧ F b.1 (a b.2.2)
  have hunion := mass_of_union_le (Finset.univ : Finset (Fin k → T)) (tupleMass w)
    (fun a _ => tupleMass_nonneg w hw a) P
  simp only [P, Prod.exists] at hunion
  refine hunion.trans ?_
  calc
    _ ≤ ∑ b : Q × Fin k × Fin k, (∑ t : T with F b.1 t, w t) ^ 2 * (∑ t, w t) ^ k := by
      apply Finset.sum_le_sum
      intro b _
      by_cases h : b.2.1 = b.2.2
      · simp only [h, ne_eq, not_true_eq_false, false_and, Finset.filter_false, Finset.sum_empty]
        refine mul_nonneg (sq_nonneg _) (pow_nonneg ?_ _)
        exact Finset.sum_nonneg fun t _ => hw t
      · simpa [h] using
          joint_label_mass_le b.2.1 b.2.2 h (F b.1) w hw hA
    _ = _ := by
      simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
        nsmul_eq_mul]
      simp only [← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
      ring

end P1059Research
namespace P1059Research

open scoped Classical in
noncomputable def cutLabels {Q : Type*} [Fintype Q] [DecidableEq Q] (k : ℕ)
    (energy : Q → ℝ) (D : ℝ) : Finset (Q → Option (Fin k)) :=
  Finset.univ.filter fun a => (∑ q ∈ labelSupport a, energy q) ≤ D

open scoped Classical in
noncomputable def belowOverlap {Q : Type*} [Fintype Q] [DecidableEq Q] (k : ℕ)
    (energy : Q → ℝ) (D : ℝ) : Finset (Fin k → Finset Q) :=
  Finset.univ.filter fun s =>
    (∑ i, ∑ q ∈ s i, energy q) ≤ D ∧ ∀ i j, i ≠ j → Disjoint (s i) (s j)

noncomputable def squaredMass {Q : Type*} (c : Finset Q → ℝ)
    (r : Q → ℝ) (s : Finset Q) : ℝ :=
  (c s) ^ 2 * ∏ q ∈ s, r q

theorem sum_label_diagonal_eq
    {Q : Type*} [Fintype Q] [DecidableEq Q] (k : ℕ) (energy : Q → ℝ) (D : ℝ)
    (c : Finset Q → ℝ) (r : Q → ℝ) :
    ∑ a ∈ cutLabels k energy D, (labelCoeff c a) ^ 2 * subgroupMass r a =
      ∑ s ∈ belowOverlap k energy D, tupleMass (squaredMass c r) s := by
  classical
  refine Finset.sum_bij (fun a _ => labelFiber a) ?_ ?_ ?_ ?_
  · intro a ha
    have hcut : (∑ q ∈ labelSupport a, energy q) ≤ D :=
      (Finset.mem_filter.mp ha).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · simpa only [sum_labelFibers] using hcut
    · exact fun _ _ hij => labelFiber_disjoint a hij
  · intro a _ b _ h
    exact labelFiber_injective h
  · intro s hs
    obtain ⟨hD, hdisj⟩ := (Finset.mem_filter.mp hs).2
    let a := packFiber s
    have heq : labelFiber a = s :=
      funext (fun i => labelFiber_packFiber s hdisj i)
    have ha : a ∈ cutLabels k energy D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← sum_labelFibers a, heq]; exact hD⟩
    exact ⟨a, ha, heq⟩
  · intro a _
    exact (label_diagonal_mass c r a).symm

lemma pairwise_disjoint_iff_no_collision
    {Q I : Type*} [DecidableEq Q] (s : I → Finset Q) :
    (∀ i j, i ≠ j → Disjoint (s i) (s j)) ↔
      ¬∃ q i j, i ≠ j ∧ q ∈ s i ∧ q ∈ s j := by
  constructor
  · rintro h ⟨q, i, j, hne, hi, hj⟩
    exact Finset.disjoint_left.mp (h i j hne) hi hj
  · intro h i j hne
    exact Finset.disjoint_left.mpr (fun q hi hj => h ⟨q, i, j, hne, hi, hj⟩)

private theorem covered_sum_le_three {T : Type*} [DecidableEq T]
    (S G H J : Finset T) (w : T → ℝ) (hw : ∀ a, 0 ≤ w a)
    (hcover : ∀ a ∈ S, a ∈ G ∨ a ∈ H ∨ a ∈ J) :
    (∑ a ∈ S, w a) ≤ ((∑ a ∈ G, w a) + ∑ a ∈ H, w a) + ∑ a ∈ J, w a := by
  have hsum (A B : Finset T) :
      (∑ a ∈ A ∪ B, w a) ≤ (∑ a ∈ A, w a) + ∑ a ∈ B, w a := by
    have hab : A ∪ B = A ∪ (B \ A) := by
      ext a
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    have hd : Disjoint A (B \ A) :=
      Finset.disjoint_left.mpr (fun a h ha => (Finset.mem_sdiff.mp ha).2 h)
    rw [hab, Finset.sum_union hd]
    exact add_le_add_right
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun a _ _ => hw a)) _
  have hsub : S ⊆ (G ∪ H) ∪ J := by
    intro a ha
    simp only [Finset.mem_union]
    exact or_assoc.mpr (hcover a ha)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hw a)).trans
    ((hsum (G ∪ H) J).trans (add_le_add_left (hsum G H) _))

open scoped Classical in
theorem sum_good_tuple_mass_lower
    {Q : Type*} [Fintype Q] [DecidableEq Q] (k : ℕ)
    (energy : Q → ℝ) (D : ℝ) (w : Finset Q → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hA : 1 ≤ ∑ s, w s) (β : ℝ) (hβ : 0 ≤ β) :
    (∑ s, w s) ^ k ≤
      (∑ a ∈ belowOverlap k energy D, tupleMass w a) +
        Real.exp (-β * D) * (∑ s, w s * Real.exp (β * (∑ q ∈ s, energy q))) ^ k +
        (∑ q : Q, (∑ s : Finset Q with q ∈ s, w s) ^ 2) * (k : ℝ) ^ 2 * (∑ s, w s) ^ k := by
  classical
  let cost (s : Finset Q) := ∑ q ∈ s, energy q
  let F (q : Q) (s : Finset Q) : Prop := q ∈ s
  let G := belowOverlap k energy D
  let H := tupleTail k cost D
  let J := overlappingTuples k F
  have hcover (a : Fin k → Finset Q) (_ : a ∈ Finset.univ) :
      a ∈ G ∨ a ∈ H ∨ a ∈ J := by
    by_cases hD : D < tupleEnergy cost a
    · right
      left
      simp only [H, tupleTail, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hD
    · by_cases hj : ∃ q i j, i ≠ j ∧ q ∈ a i ∧ q ∈ a j
      · right
        right
        simp only [J, overlappingTuples, F, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hj
      · left
        simp only [G, belowOverlap, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨le_of_not_gt hD, (pairwise_disjoint_iff_no_collision a).mpr hj⟩
  have hCover := covered_sum_le_three (Finset.univ : Finset (Fin k → Finset Q))
    G H J (tupleMass w) (tupleMass_nonneg w hw) hcover
  have hTail := high_energy_mass_le k w cost hw D β hβ
  have hOcc (q : Q) : occurrenceMass F w q = ∑ s : Finset Q with q ∈ s, w s := by
    unfold occurrenceMass
    apply Finset.sum_congr
    · ext s
      simp only [Finset.mem_filter, F]
    · intro s _
      rfl
  have hOverlap := overlapping_tuple_mass_le k F w hw hA
  simp only [hOcc] at hOverlap
  calc
    (∑ s : Finset Q, w s)^k = ∑ a : Fin k → Finset Q, tupleMass w a :=
      (total_tuple_mass k w).symm
    _ ≤ ((∑ a ∈ G, tupleMass w a) + ∑ a ∈ H, tupleMass w a) +
        ∑ a ∈ J, tupleMass w a := hCover
    _ ≤ _ := add_le_add (add_le_add_right hTail (∑ a ∈ G, tupleMass w a)) hOverlap

end P1059Research

namespace P1059Research

theorem label_tilted_diagonal_le
    {Q : Type*} [Fintype Q] [DecidableEq Q] (k : ℕ)
    (R : Finset (Q → Option (Fin k))) (energy r : Q → ℝ) (hr : ∀ q, 0 ≤ r q)
    (c : Finset Q → ℝ) (β : ℝ) :
    ∑ a ∈ R, Real.exp (β * (∑ q ∈ labelSupport a, energy q)) *
        ((labelCoeff c a) ^ 2 * subgroupMass r a) ≤
      (∑ s : Finset Q, squaredMass c r s * Real.exp (β * (∑ q ∈ s, energy q))) ^ k := by
  classical
  let w (s : Finset Q) := squaredMass c r s * Real.exp (β * (∑ q ∈ s, energy q))
  rw [← total_tuple_mass k w]
  refine Finset.sum_le_sum_of_injOn
    (labelFiber : (Q → Option (Fin k)) → Fin k → Finset Q)
    labelFiber_injective.injOn (Finset.subset_univ _) ?_ ?_
  · intro a _
    rw [show tupleMass w (labelFiber a) =
        (labelCoeff c a) ^ 2 * subgroupMass r a * Real.exp (β * (∑ q ∈ labelSupport a, energy q)) by
      simp only [tupleMass, w, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum,
        sum_labelFibers]
      rw [← label_diagonal_mass c r a]
      simp only [Finset.prod_mul_distrib, squaredMass]]
    exact le_of_eq (mul_comm _ _)
  · intro s _ _
    apply tupleMass_nonneg
    intro t
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun q _ => hr q))
      (Real.exp_nonneg _)

theorem residual_diagonal_majorant
    {Q : Type*} [Fintype Q] [DecidableEq Q] (k : ℕ)
    (R : Finset (Q → Option (Fin k))) (energy r : Q → ℝ) (hr : ∀ q, 0 ≤ r q)
    (c : Finset Q → ℝ) (adjust : (Q → Option (Fin k)) → ℝ)
    (β B T : ℝ) (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hadj : ∀ a ∈ R, (adjust a) ^ 2 ≤
      B * Real.exp (β * (∑ q ∈ labelSupport a, energy q)) + T) :
    ∑ a ∈ R, (adjust a * labelCoeff c a) ^ 2 * subgroupMass r a ≤
      B * (∑ s : Finset Q, squaredMass c r s * Real.exp (β * (∑ q ∈ s, energy q))) ^ k +
        T * (∑ s : Finset Q, squaredMass c r s) ^ k := by
  classical
  let W (a : Q → Option (Fin k)) := (labelCoeff c a) ^ 2 * subgroupMass r a
  let E (a : Q → Option (Fin k)) := Real.exp (β * (∑ q ∈ labelSupport a, energy q))
  have hh : ∑ a ∈ R, W a ≤ (∑ s : Finset Q, squaredMass c r s) ^ k := by
    simpa [W] using label_tilted_diagonal_le k R energy r hr c 0
  calc
    _ = ∑ a ∈ R, (adjust a) ^ 2 * W a := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp [W, mul_pow, mul_assoc]
    _ ≤ ∑ a ∈ R, (B * E a + T) * W a := by
      apply Finset.sum_le_sum
      intro a ha
      exact mul_le_mul_of_nonneg_right (hadj a ha)
        (mul_nonneg (sq_nonneg _) (subgroupMass_nonneg r hr a))
    _ = B * (∑ a ∈ R, E a * W a) + T * ∑ a ∈ R, W a := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (label_tilted_diagonal_le k R energy r hr c β) hB)
      (mul_le_mul_of_nonneg_left hh hT)

end P1059Research
end

/- Off-diagonal row estimates -/
section
namespace P1059Research

theorem cut_row_bound {Q I V : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (r : Q → ℝ) (R H : ℝ) (hR : 0 ≤ R)
    (hr : ∀ q, 0 ≤ r q) (hcap : ∀ q, r q ≤ R)
    (a : V → Q → Option I) (hinj : Function.Injective a)
    (hsize : ∀ v, ((labelSupport (a v)).card : ℝ) ≤ H) (v : V) :
    ∑ w, |offDiagonalKernel r a v w| ≤
      Real.exp ((Fintype.card I : ℝ) * R * H) - 1 := by
  classical
  let B := Q → Option I
  let K (b : B) := normalizedKernel r (a v) b
  let Koff (b : B) := if a v = b then 0 else |K b|
  have hrestr : ∑ w, |offDiagonalKernel r a v w| ≤ ∑ b, Koff b := by
    refine Finset.sum_le_sum_of_injOn a hinj.injOn (Finset.subset_univ _) ?_ ?_
    · intro w _
      by_cases h : v = w
      · subst w; simp [offDiagonalKernel, Koff]
      · have hn : a v ≠ a w := fun he => h (hinj he)
        simp [offDiagonalKernel, h, Koff, K, hn]
    · intro b _ _
      unfold Koff
      split <;> first | exact le_rfl | exact abs_nonneg _
  have hsplit : (∑ b, |K b|) = 1 + ∑ b, Koff b := by
    calc
      _ = ∑ b, ((if a v = b then 1 else 0) + Koff b) := by
        apply Finset.sum_congr rfl
        intro b _
        by_cases h : a v = b
        · subst b; simp [Koff, K, normalizedKernel_diag]
        · simp [Koff, h, K]
      _ = _ := by
        have hOne : (∑ b : B, if a v = b then (1 : ℝ) else 0) = 1 := by simp
        rw [Finset.sum_add_distrib, hOne]
  have hprod : (∏ q, if (a v q).isSome then 1 + Fintype.card I * r q else 1) ≤
      Real.exp ((Fintype.card I : ℝ) * R * H) := by
    have hc : 0 ≤ (Fintype.card I : ℝ) * R := mul_nonneg (by positivity) hR
    calc
      _ ≤ ∏ q, Real.exp (if (a v q).isSome then (Fintype.card I : ℝ) * R else 0) := by
        apply Finset.prod_le_prod₀
        · intro q _
          split
          · exact add_nonneg zero_le_one (mul_nonneg (by positivity) (hr q))
          · exact zero_le_one
        · intro q _
          cases a v q with
          | none => simp
          | some i =>
            simp only [Option.isSome_some, ite_true]
            linarith [Real.add_one_le_exp ((Fintype.card I : ℝ) * R),
              mul_le_mul_of_nonneg_left (hcap q) (show (0 : ℝ) ≤ Fintype.card I by positivity)]
      _ = Real.exp ((Fintype.card I : ℝ) * R * (labelSupport (a v)).card) := by
        rw [← Real.exp_sum]
        congr 1
        rw [← Finset.sum_filter]
        change (∑ _q ∈ labelSupport (a v), (Fintype.card I : ℝ) * R) = _
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsize v) hc)
  have hK := (normalizedKernel_row_le r hr (a v)).trans hprod
  change (∑ b, |K b|) ≤ _ at hK
  rw [hsplit] at hK
  linarith

end P1059Research
end

/- Factorial window and cutoff -/
section
open Filter Topology

namespace P1059Research

def cutoff (m : ℕ) : ℕ := m ^ (m / 100)

noncomputable def smoothingExponent (m : ℕ) : ℝ := 1000 / m

lemma factorial_log_lower {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * (Real.log (m : ℝ) - 1) ≤ Real.log m.factorial := by
  have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg m
  have hpi : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have hStirling := Stirling.le_log_factorial_stirling (by omega : m ≠ 0)
  linarith

lemma log_cutoff_upper {m : ℕ} (hm : 1 ≤ m) (hlog : 2 ≤ Real.log (m : ℝ)) :
    Real.log (cutoff m : ℝ) ≤ Real.log m.factorial / 50 := by
  have hdiv : ((m / 100 : ℕ) : ℝ) ≤ (m : ℝ) / 100 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).2
    exact_mod_cast Nat.div_mul_le_self m 100
  have hlog_nonneg : 0 ≤ Real.log (m : ℝ) := by linarith
  have hlo := factorial_log_lower hm
  have hmul : 0 ≤ (m : ℝ) * (Real.log (m : ℝ) - 2) := by positivity
  rw [cutoff, Nat.cast_pow, Real.log_pow]
  calc
    _ ≤ (m : ℝ) / 100 * Real.log m :=
      mul_le_mul_of_nonneg_right hdiv hlog_nonneg
    _ ≤ Real.log m.factorial / 50 := by linarith

lemma log_cutoff_exponent_lower {m : ℕ} (hm : 200 ≤ m) :
    5 * Real.log (m : ℝ) ≤ smoothingExponent m * Real.log (cutoff m : ℝ) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hdiv : (m : ℝ) / 200 ≤ ((m / 100 : ℕ) : ℝ) := by
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 200)).2
    exact_mod_cast (show m ≤ (m / 100) * 200 by omega)
  have h1 : (5 : ℝ) ≤ smoothingExponent m * ((m / 100 : ℕ) : ℝ) := by
    unfold smoothingExponent
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hmpos).2
    have hmul := (div_le_iff₀ (by norm_num : (0 : ℝ) < 200)).mp hdiv
    linarith
  rw [cutoff, Nat.cast_pow, Real.log_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (Real.log_natCast_nonneg m)

lemma cutoff_power_bound
    {m : ℕ} (hm : 1 ≤ m) (hlog : 2 ≤ Real.log (m : ℝ)) (j : ℕ) :
    (cutoff m : ℝ) ^ j ≤ (m.factorial : ℝ) ^ ((j : ℝ) / 50) := by
  have hD : (0 : ℝ) < cutoff m := by
    exact_mod_cast (show 0 < cutoff m from pow_pos (by omega) _)
  have hX : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  apply (Real.log_le_log_iff (pow_pos hD j) (Real.rpow_pos_of_pos hX _)).mp
  rw [Real.log_pow, Real.log_rpow hX]
  calc
    (j : ℝ) * Real.log (cutoff m : ℝ) ≤ j * (Real.log (m.factorial : ℝ) / 50) :=
      mul_le_mul_of_nonneg_left (log_cutoff_upper hm hlog) (by positivity)
    _ = _ := by ring

lemma cutoff_error_factor
    {m : ℕ} (hm : 200 ≤ m) :
    Real.exp (-(smoothingExponent m * Real.log (cutoff m : ℝ))) ≤
      ((m : ℝ) ^ 5)⁻¹ := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  calc
    _ ≤ Real.exp (-(5 * Real.log (m : ℝ))) :=
      Real.exp_le_exp.mpr (neg_le_neg (log_cutoff_exponent_lower hm))
    _ = _ := by
      rw [Real.exp_neg, show (5 : ℝ) * Real.log (m : ℝ) = Real.log ((m : ℝ) ^ 5) by
        simp [Real.log_pow], Real.exp_log (pow_pos hmpos _)]

end P1059Research
end

/- Bounds for the eventual sieve losses -/
section
open Filter Topology

namespace P1059Research

lemma inv_nat_pow_tendsto_zero (n : ℕ) (hn : 0 < n) :
    Tendsto (fun m : ℕ => ((m : ℝ) ^ n)⁻¹) atTop (𝓝 0) := by
  have hpow : Tendsto (fun m : ℕ => (m : ℝ) ^ n) atTop atTop := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      (tendsto_rpow_atTop (show (0 : ℝ) < n by exact_mod_cast hn)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  exact tendsto_inv_atTop_zero.comp hpow

theorem eventual_small_sieve_losses (C B : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      B / (m : ℝ) ^ 5 + 8 / (m : ℝ) ^ 8 ≤ 1 / 4 ∧
      4 * C ^ 2 * B / (m : ℝ) ^ 4 + 64 / (m : ℝ) ^ 15 ≤ 1 / 8 ∧
      Real.exp (2 / (m : ℝ) ^ 7) - 1 ≤ 1 / 4 := by
  have hp : Tendsto (fun m : ℕ => B / (m : ℝ) ^ 5 + 8 / (m : ℝ) ^ 8) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((inv_nat_pow_tendsto_zero 5 (by decide)).const_mul B).add
        ((inv_nat_pow_tendsto_zero 8 (by decide)).const_mul 8)
  have hm : Tendsto (fun m : ℕ => 4 * C ^ 2 * B / (m : ℝ) ^ 4 + 64 / (m : ℝ) ^ 15) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      ((inv_nat_pow_tendsto_zero 4 (by decide)).const_mul (4 * C ^ 2 * B)).add
        ((inv_nat_pow_tendsto_zero 15 (by decide)).const_mul 64)
  have he : Tendsto (fun m : ℕ => Real.exp (2 / (m : ℝ) ^ 7) - 1) atTop (𝓝 0) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp
      ((inv_nat_pow_tendsto_zero 7 (by decide)).const_mul 2)
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa [div_eq_mul_inv] using h.sub hone
  filter_upwards [hp.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4),
    hm.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8),
    he.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with m hp hm he
  exact ⟨hp.le, hm.le, he.le⟩

end P1059Research
end

/- Error in the comparison with primes -/
section
namespace P1059Research

open Filter Topology


theorem prime_moment_margin
    {I : Type*} [Fintype I] {X M error model : ℝ}
    (measured : ℝ) (baseline residual : I → ℝ)
    (hX : 0 < X) (hM : 1 ≤ M)
    (hmain : M / 2 ≤ model)
    (hres : ∑ i, baseline i ≤ M / 8)
    (happrox : |measured - X * model| ≤ error)
    (happroxRes : ∀ i, |residual i - X * baseline i| ≤ error)
    (herror : ((Fintype.card I : ℝ) + 1) * error ≤ X / 8) :
    ∑ i, residual i < measured := by
  have hlower : X * (M / 2) - error ≤ measured := by
    have hmodel := mul_le_mul_of_nonneg_left hmain hX.le
    have hleft := (abs_le.mp happrox).1
    linarith
  have hupper : (∑ i, residual i) ≤ X * (M / 8) + (Fintype.card I : ℝ) * error :=
    calc
      _ ≤ ∑ i, (X * baseline i + error) :=
        Finset.sum_le_sum (fun i _ => by
          have hi := (abs_le.mp (happroxRes i)).2
          linarith)
      _ = X * (∑ i, baseline i) + (Fintype.card I : ℝ) * error := by
        simp [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hres hX.le) (le_refl _)
  have hXM : X ≤ X * M := by simpa using mul_le_mul_of_nonneg_left hM hX.le
  linarith

lemma eventual_large_factorial
    (C : ℝ) (hC : 0 < C) :
    ∀ᶠ m : ℕ in atTop,
      ((m : ℝ) + 1) * C * (cutoff m : ℝ) ^ 6 * Real.sqrt (m.factorial : ℝ) *
          (Real.log (6 * (cutoff m : ℝ) ^ 2 * (m.factorial : ℝ))) ^ 2 ≤
        (m.factorial : ℝ) / 8 := by
  let X : ℕ → ℝ := fun m => m.factorial
  have hXat : Tendsto X atTop atTop :=
    tendsto_atTop_mono (fun m => by dsimp [X]; exact_mod_cast m.self_le_factorial)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlogat : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogGrowth : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ (1 / 100 : ℝ) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).def (by norm_num : (0 : ℝ) < 1)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    exact hx
  have hsmall : ∀ᶠ x : ℝ in atTop, x ^ (-(7 / 20 : ℝ)) < (144 * C)⁻¹ :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 20)).eventually_lt_const
      (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlogat.eventually_ge_atTop 2,
    hXat.eventually_ge_atTop 6, hXat.eventually hlogGrowth, hXat.eventually hsmall] with
    m hm hlogm hX6 hlogX hsmallX
  let d : ℝ := cutoff m
  let x : ℝ := X m
  have hx : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hd0 : 0 ≤ d := by positivity
  have hD2 : d ^ 2 ≤ x := by
    calc
      _ ≤ x ^ ((2 : ℝ) / 50) := by simpa [d, x, X] using cutoff_power_bound hm hlogm 2
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x
  have hD6 : d ^ 6 ≤ x ^ (6 / 50 : ℝ) := by
    simpa [d, x, X] using cutoff_power_bound hm hlogm 6
  have hlogArg : Real.log (6 * d ^ 2 * x) ≤ 3 * Real.log x := by
    have hd : 0 < d := by
      dsimp [d]
      exact_mod_cast (show 0 < cutoff m from pow_pos (by omega) _)
    rw [show (3 : ℝ) * Real.log x = Real.log (x ^ 3) by simp [Real.log_pow]]
    exact Real.log_le_log (by positivity) (by
      calc
        _ ≤ 6 * x * x := by gcongr
        _ ≤ x ^ 3 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hX6)]
      )
  have hlogArg0 : 0 ≤ Real.log (6 * d ^ 2 * x) := by
    have hd1 : 1 ≤ d := by
      dsimp [d]
      exact_mod_cast (show 1 ≤ cutoff m from Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega)))
    have hd2 : 1 ≤ d ^ 2 := by
      simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hd1 2
    have hx6 : 6 ≤ x := hX6
    apply Real.log_nonneg
    calc
      _ ≤ (6 : ℝ) * 1 * 6 := by norm_num
      _ ≤ _ := by gcongr
  have hm_log : (m : ℝ) ≤ Real.log x := by
    calc
      (m : ℝ) = (m : ℝ) * 1 := (mul_one _).symm
      _ ≤ (m : ℝ) * (Real.log (m : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg m)
      _ ≤ _ := factorial_log_lower hm
  have hm_bound : (m : ℝ) + 1 ≤ 2 * x ^ (1 / 100 : ℝ) := by
    have hxpow := Real.one_le_rpow hx1 (show 0 ≤ (1 / 100 : ℝ) by norm_num)
    linarith
  have hlog_bound : Real.log (6 * d ^ 2 * x) ^ 2 ≤ (3 * x ^ (1 / 100 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlogArg0 (hlogArg.trans (by linarith)) _
  change ((m : ℝ) + 1) * C * d ^ 6 * Real.sqrt x * Real.log (6 * d ^ 2 * x) ^ 2 ≤ x / 8
  calc
    _ ≤ (2 * x ^ (1 / 100 : ℝ)) * C * x ^ (6 / 50 : ℝ) * Real.sqrt x *
        (3 * x ^ (1 / 100 : ℝ)) ^ 2 := by gcongr
    _ = (18 * C) * x ^ (13 / 20 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      rw [show (3 * x ^ (1 / 100 : ℝ)) ^ 2 = 9 * x ^ (2 / 100 : ℝ) by
        have hpow : (x ^ (1 / 100 : ℝ)) ^ 2 = x ^ (2 / 100 : ℝ) := by
          calc
            _ = x ^ ((1 / 100 : ℝ) * 2) := by rw [Real.rpow_mul hx.le, Real.rpow_two]
            _ = _ := by congr 1; ring
        rw [mul_pow, hpow]
        norm_num]
      rw [show (2 * x ^ (1 / 100 : ℝ)) * C * x ^ (6 / 50 : ℝ) * x ^ (1 / 2 : ℝ) *
          (9 * x ^ (2 / 100 : ℝ)) =
          (18 * C) * (x ^ (1 / 100 : ℝ) * x ^ (6 / 50 : ℝ) * x ^ (1 / 2 : ℝ) * x ^ (2 / 100 : ℝ)) by ring]
      rw [← Real.rpow_add hx, ← Real.rpow_add hx, ← Real.rpow_add hx]
      norm_num
    _ ≤ _ := by
      have hproduct : x ^ (13 / 20 : ℝ) = x * x ^ (-(7 / 20 : ℝ)) := by
        calc
          _ = x ^ ((1 : ℝ) + -(7 / 20 : ℝ)) := by norm_num
          _ = x ^ (1 : ℝ) * x ^ (-(7 / 20 : ℝ)) := Real.rpow_add hx _ _
          _ = _ := by rw [Real.rpow_one]
      rw [hproduct]
      have hsmallScaled : (18 * C) * x ^ (-(7 / 20 : ℝ)) ≤ (1 : ℝ) / 8 := by
        have hle := mul_le_mul_of_nonneg_left hsmallX.le (show 0 ≤ 18 * C by positivity)
        have hid : (18 * C) * (144 * C)⁻¹ = (1 : ℝ) / 8 := by
          field_simp [hC.ne']
          <;> ring
        rwa [hid] at hle
      calc
        _ = x * ((18 * C) * x ^ (-(7 / 20 : ℝ))) := by ring
        _ ≤ x * (1 / 8) := mul_le_mul_of_nonneg_left hsmallScaled hx.le
        _ = _ := by ring

end P1059Research
end

/- Factorial coverage from the prime moments -/
section
namespace P1059Research

def primeFactorialWindow (m : ℕ) : Finset ℕ :=
  (Finset.Ioc (2 * m.factorial) (3 * m.factorial)).filter Nat.Prime

def acceptsShift {m : ℕ} (Q : Finset ℕ) (p : ℕ) (i : Fin m) : Prop :=
  ∃ q ∈ Q, (i.val + 1).factorial ≡ p [MOD q]

open scoped Classical in
theorem window_from_sieve_moments
    {m : ℕ} (hm : 1 ≤ m) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≤ m.factorial)
    (R : ℕ → ℝ) (Rmiss : Fin m → ℕ → ℝ)
    (hmiss : ∀ p ∈ primeFactorialWindow m, ∀ i,
      ¬acceptsShift Q p i → (R p) ^ 2 ≤ (Rmiss i p) ^ 2)
    (hmoment :
      (∑ p ∈ primeFactorialWindow m, ∑ i : Fin m, Real.log p * (Rmiss i p) ^ 2) <
      ∑ p ∈ primeFactorialWindow m, Real.log p * (R p) ^ 2) :
    ∃ p : ℕ, p.Prime ∧ 2 * m.factorial < p ∧ p ≤ 3 * m.factorial ∧
      ∀ k ≤ m, 1 < p - k.factorial ∧ ¬ (p - k.factorial).Prime := by
  classical
  let P := primeFactorialWindow m
  let weight (p : ℕ) := Real.log p * (R p) ^ 2
  have hwt : ∀ p ∈ P, 0 ≤ weight p := by
    intro p _
    exact mul_nonneg (Real.log_natCast_nonneg p) (sq_nonneg _)
  have hmass :
      (∑ p ∈ P, ∑ i : Fin m, if acceptsShift Q p i then 0 else weight p) <
      ∑ p ∈ P, weight p := by
    apply lt_of_le_of_lt ?_ hmoment
    apply Finset.sum_le_sum
    intro p hp
    apply Finset.sum_le_sum
    intro i _
    by_cases h : acceptsShift Q p i
    · simpa only [if_pos h] using mul_nonneg (Real.log_natCast_nonneg p) (sq_nonneg (Rmiss i p))
    · simpa only [if_neg h] using
        mul_le_mul_of_nonneg_left (hmiss p hp i h) (Real.log_natCast_nonneg p)
  obtain ⟨p, hp, _hw, hcover⟩ :=
    exists_covered_of_weighted_margins P weight (acceptsShift Q) hwt hmass
  rcases Finset.mem_filter.mp hp with ⟨hwindow, hprime⟩
  obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hwindow
  refine ⟨p, hprime, hl, hu, ?_⟩
  have hpositive : ∀ k : ℕ, 0 < k → k ≤ m →
      1 < p - k.factorial ∧ ¬ (p - k.factorial).Prime := by
    intro k hk hkm
    let i : Fin m := ⟨k - 1, by omega⟩
    obtain ⟨q, hqmem, hcong⟩ := hcover i
    obtain ⟨hq, hql⟩ := hQ q hqmem
    have hki : i.val + 1 = k := by dsimp [i]; omega
    rw [hki] at hcong
    have hkfac : k.factorial ≤ m.factorial := Nat.factorial_le hkm
    exact composite_of_proper_prime_divisor hq (by omega) hcong.dvd'
  intro k hkm
  by_cases hk : k = 0
  · subst k
    simpa using hpositive 1 (by decide) hm
  · exact hpositive k (by omega) hkm

end P1059Research
end

/- Reduction to the frozen infinitude statement -/
section
namespace P1059Reduction

theorem ofPrimeFactorialWindows
    (h : ∃ M : ℕ, ∀ m ≥ M, ∃ p : ℕ, p.Prime ∧
      2 * Nat.factorial m < p ∧ p ≤ 3 * Nat.factorial m ∧
      ∀ k ≤ m, 1 < p - Nat.factorial k ∧ ¬ (p - Nat.factorial k).Prime) :
(
open scoped Classical in
letI := Classical.propDecidable;
let Composite (m : ℕ) : Prop := 1 < m ∧ ¬ m.Prime;
let IsFactorial (d : ℕ) : Prop :=
  d ∈ Set.range Nat.factorial;
let factorialsLessThanN (n : ℕ) : Set ℕ :=
  { d | d < n ∧ IsFactorial d };
let AllFactorialSubtractionsComposite (n : ℕ) : Prop :=
  ∀d ∈ factorialsLessThanN n, Composite (n - d);
Set.Infinite {p | p.Prime ∧ AllFactorialSubtractionsComposite p}
) := by
  obtain ⟨M, hwindow⟩ := h
  apply Set.infinite_of_forall_exists_gt
  intro b
  let m := max (max M b) 3
  have hMm : M ≤ m := (le_max_left M b).trans (le_max_left _ _)
  have hbm : b ≤ m := (le_max_right M b).trans (le_max_left _ _)
  have h3m : 3 ≤ m := le_max_right _ _
  obtain ⟨p, hp, hlo, hhi, havoid⟩ := hwindow m hMm
  refine ⟨p, ⟨hp, ?_⟩, ?_⟩
  · rintro d ⟨hd, ⟨k, rfl⟩⟩
    have hsucc : 3 * m.factorial ≤ (m + 1).factorial := by
      rw [Nat.factorial_succ]
      exact Nat.mul_le_mul_right m.factorial (by omega)
    have hk : k ≤ m := by
      by_contra! hmk
      have hfact : (m + 1).factorial ≤ k.factorial :=
        Nat.factorial_le (Nat.succ_le_of_lt hmk)
      exact (not_lt_of_ge (hhi.trans (hsucc.trans hfact))) hd
    exact havoid k hk
  · have hbf : b ≤ m.factorial := hbm.trans m.self_le_factorial
    omega

end P1059Reduction
end

/- Sieve polynomial on the prime residue groups -/
section
namespace FactorialAvoidance

theorem labeledPolynomial_residual_at {Q : Finset ℕ} {k D : ℕ} (i : Fin k)
    (hQ : ∀ q ∈ Q, q.Prime) (a : Finset Q → ℝ) (ha : a ∅ = 1)
    (f : (q : Q) → Fin k → ZMod (q : ℕ) → ℝ)
    (x : (q : Q) → ZMod (q : ℕ)) (r : Q → ℝ) (hi : ∀ q, f q i (x q) = r q) :
    labeledPolynomial (truncatedLabels Q k D) (labelWeight a) f x =
      labeledPolynomial (reducedLabels Q D i)
        (fun b => labelWeight a b * residualMass D b a r) f x := by
  unfold labeledPolynomial
  rw [labeled_polynomial_residual Q D i hQ a ha (fun q j => f q j (x q)) r hi]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold residualMass
  ring

end FactorialAvoidance

namespace P1059Research

open Finset FactorialAvoidance

theorem units_card_eq_sub_one {q : ℕ} [NeZero q] (hq : q.Prime) :
    Fintype.card (ZMod q)ˣ = q - 1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]

theorem residueRho_units_eq {Q : Finset ℕ} [∀ q : Q, NeZero (q : ℕ)]
    (hQ : ∀ q ∈ Q, q.Prime) (q : Q) :
    residueRho (fun q : Q => (ZMod (q : ℕ))ˣ) q = 1 / ((q.val : ℝ) - 2) := by
  unfold residueRho
  rw [units_card_eq_sub_one (hQ q.val q.prop), Nat.cast_sub (hQ q.val q.prop).one_lt.le]
  push_cast
  ring

noncomputable def zmodCenteredScore {Q : Finset ℕ} [∀ q : Q, NeZero (q : ℕ)] {k : ℕ}
    (label : ∀ q : Q, Fin k → (ZMod (q : ℕ))ˣ)
    (q : Q) (i : Fin k) (x : ZMod (q : ℕ)) : ℝ :=
  localScore (residueRho (fun q : Q => (ZMod (q : ℕ))ˣ) q) (label q i : ZMod (q : ℕ)) x

theorem zmodCenteredScore_eq {Q : Finset ℕ} [∀ q : Q, NeZero (q : ℕ)] {k : ℕ}
    (label : ∀ q : Q, Fin k → (ZMod (q : ℕ))ˣ)
    (q : Q) (i : Fin k) (x : ZMod (q : ℕ)) :
    let r := residueRho (fun q : Q => (ZMod (q : ℕ))ˣ) q
    zmodCenteredScore label q i x =
      r - (r + 1) * if x = (label q i : ZMod (q : ℕ)) then 1 else 0 :=
  rfl

@[simp] theorem zmodCenteredScore_coe_unit {Q : Finset ℕ}
    [∀ q : Q, NeZero (q : ℕ)] {k : ℕ}
    (label : ∀ q : Q, Fin k → (ZMod (q : ℕ))ˣ)
    (q : Q) (i : Fin k) (u : (ZMod (q : ℕ))ˣ) :
    zmodCenteredScore label q i (u : ZMod (q : ℕ)) =
      localScore (residueRho (fun q : Q => (ZMod (q : ℕ))ˣ) q) (label q i) u := by
  by_cases h : u = label q i
  · simp [zmodCenteredScore, localScore, pointMass, h]
  · have hx : (u : ZMod (q : ℕ)) ≠ (label q i : ZMod (q : ℕ)) := fun e => h (Units.ext e)
    simp [zmodCenteredScore, localScore, pointMass, h, hx]

theorem abs_zmodCenteredScore_le {Q : Finset ℕ} [∀ q : Q, NeZero (q : ℕ)] {k : ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (h3 : ∀ q ∈ Q, 3 ≤ q)
    (label : ∀ q : Q, Fin k → (ZMod (q : ℕ))ˣ)
    (q : Q) (i : Fin k) (x : ZMod (q : ℕ)) :
    |zmodCenteredScore label q i x| ≤ 1 := by
  unfold zmodCenteredScore
  rw [residueRho_units_eq hQ]
  have hq : (3 : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast h3 q.val q.prop
  have hd : 0 < (q.val : ℝ) - 2 := by linarith
  exact abs_localScore_le_one (one_div_nonneg.mpr hd.le) ((div_le_one₀ hd).2 (by linarith)) _ _

theorem finitePolynomial_eq_labeledPolynomial {Q : Finset ℕ}
    [∀ q : Q, NeZero (q : ℕ)] {k : ℕ}
    (labels : Finset (Q → Option (Fin k))) (c : (Q → Option (Fin k)) → ℝ)
    (label : ∀ q : Q, Fin k → (ZMod (q : ℕ))ˣ) (u : ∀ q : Q, (ZMod (q : ℕ))ˣ) :
    finitePolynomial label (fun b : labels => b.val) (fun b : labels => c b.val) u =
      labeledPolynomial labels c (zmodCenteredScore label) (fun q => (u q : ZMod (q : ℕ))) := by
  classical
  unfold finitePolynomial labeledPolynomial
  rw [← Finset.sum_attach labels]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  unfold evaluateTerm labelEvaluation
  refine Finset.prod_congr rfl fun q _ => ?_
  cases h : b.val q <;> simp [evaluateLocal, h]

noncomputable def normalizedMean {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card A

theorem primeWindow_square_comparison :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Q : Finset ℕ) (k D X : ℕ) (hQ : ∀ q ∈ Q, q.Prime),
      (∀ q ∈ Q, k ≤ q) → (∀ q ∈ Q, 3 ≤ q) → 2 ≤ X → D ^ 2 ≤ 2 * X →
      ∀ (labels : Finset (Q → Option (Fin k))) (c : (Q → Option (Fin k)) → ℝ)
        (label : ∀ q : Q, Fin k → (ZMod (q : ℕ))ˣ),
      labels ⊆ truncatedLabels Q k D → (∀ b ∈ labels, |c b| ≤ 1) →
      letI : ∀ q : Q, NeZero (q : ℕ) := fun q => ⟨(hQ q.val q.prop).ne_zero⟩
      |(∑ p ∈ FactorialAvoidance.primeWindow X, Real.log (p : ℝ) *
           (labeledPolynomial labels c (zmodCenteredScore label) (fun q => (p : ZMod (q : ℕ)))) ^ 2) -
          (X : ℝ) * normalizedMean (fun u : ((q : Q) → (ZMod (q : ℕ))ˣ) =>
            (finitePolynomial label (fun b : labels => b.val) (fun b : labels => c b.val) u) ^ 2)| ≤
        (D : ℝ) ^ 6 * (C * Real.sqrt (X : ℝ) * (Real.log (6 * (D : ℝ) ^ 2 * (X : ℝ))) ^ 2) := by
  obtain ⟨C, hC, hAP⟩ := labeledPolynomial_square_window_comparison
  refine ⟨C, hC, ?_⟩
  intro Q k D X hQ hk h3 hX hD labels c label hsub hc
  letI : ∀ q : Q, NeZero (q : ℕ) := fun q => ⟨(hQ q.val q.prop).ne_zero⟩
  simpa only [normalizedMean, finitePolynomial_eq_labeledPolynomial] using
    hAP Q k D X hQ hk hX hD labels c (zmodCenteredScore label) hsub hc
      (abs_zmodCenteredScore_le hQ h3 label)

theorem zmodCenteredScore_eq_rho_of_nondiv {Q : Finset ℕ}
    [∀ q : Q, NeZero (q : ℕ)] {k : ℕ}
    (label : ∀ q : Q, Fin k → (ZMod (q : ℕ))ˣ)
    (q : Q) (i : Fin k) {p s : ℕ}
    (hlabel : (label q i : ZMod (q : ℕ)) = (s : ZMod (q : ℕ)))
    (hsp : s ≤ p) (hn : ¬ q.val ∣ p - s) :
    zmodCenteredScore label q i (p : ZMod (q : ℕ)) =
      residueRho (fun q : Q => (ZMod (q : ℕ))ˣ) q := by
  have hne : (p : ZMod (q : ℕ)) ≠ (label q i : ZMod (q : ℕ)) := by
    intro he
    have heq := (ZMod.natCast_eq_natCast_iff _ _ _).mp (hlabel.symm.trans he.symm)
    exact hn ((Nat.modEq_iff_dvd' hsp).mp heq)
  simp [zmodCenteredScore, localScore, pointMass, hne]

theorem labeledPolynomial_residual_of_nondiv {Q : Finset ℕ}
    [∀ q : Q, NeZero (q : ℕ)] {k D : ℕ}
    (hQ : ∀ q ∈ Q, q.Prime)
    (label : ∀ q : Q, Fin k → (ZMod (q : ℕ))ˣ)
    (a : Finset Q → ℝ) (ha : a ∅ = 1) (i : Fin k) {p s : ℕ}
    (hlabel : ∀ q : Q, (label q i : ZMod (q : ℕ)) = (s : ZMod (q : ℕ)))
    (hsp : s ≤ p) (hn : ∀ q : Q, ¬ q.val ∣ p - s) :
    labeledPolynomial (truncatedLabels Q k D) (labelWeight a) (zmodCenteredScore label)
        (fun q => (p : ZMod (q : ℕ))) =
      labeledPolynomial (reducedLabels Q D i)
        (fun b => labelWeight a b * residualMass D b a (residueRho (fun q : Q => (ZMod (q : ℕ))ˣ)))
        (zmodCenteredScore label) (fun q => (p : ZMod (q : ℕ))) :=
  labeledPolynomial_residual_at i hQ a ha _ _ _
    (fun q => zmodCenteredScore_eq_rho_of_nondiv label q i (hlabel q) hsp (hn q))

end P1059Research
end

/- Sieve residual for a missed factorial shift -/
section
namespace FactorialAvoidance

theorem abs_residualCoefficient_le {Q : Finset ℕ} {k D : ℕ} (i : Fin k)
    (a : Finset Q → ℝ) (ha : a ∅ = 1) (han : ∀ s : Finset Q, s ≠ ∅ → a s ≤ 0)
    (hab : ∀ s, |a s| ≤ 1) (r : Q → ℝ) (hr : ∀ q, 0 ≤ r q)
    (hcancel : (∑ s : Finset Q, a s * ∏ q ∈ s, r q) = 0)
    (b : Q → Option (Fin k)) (hb : b ∈ reducedLabels Q D i) :
    |labelWeight a b * residualMass D b a r| ≤ 1 := by
  classical
  have hcut : labelModulus b ≤ D :=
    (Finset.mem_filter.mp (reducedLabels_subset_truncated i hb)).2
  have hpow : Finset.powerset (Finset.univ : Finset Q) = (Finset.univ : Finset (Finset Q)) := by
    ext s
    exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
  obtain ⟨h₀, h₁, _⟩ := residualMass_eq_excluded D b hcut a ha han r hr (hpow ▸ hcancel)
  rw [abs_mul, abs_of_nonneg h₀]
  simpa using mul_le_mul (labelWeight_abs_le a hab b) h₁ h₀ zero_le_one

end FactorialAvoidance

namespace P1059Research

open Finset FactorialAvoidance

theorem labelCoeff_eq_labelWeight {Q : Finset ℕ} {k : ℕ} (a : Finset Q → ℝ)
    (b : Q → Option (Fin k)) : labelCoeff a b = labelWeight a b :=
  rfl

theorem log_labelModulus_eq_cost {Q : Finset ℕ} {k : ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (b : Q → Option (Fin k)) :
    Real.log (labelModulus b : ℝ) = ∑ q ∈ labelSupport b, Real.log (q.val : ℝ) := by
  rw [labelModulus, activeSupport_product, Nat.cast_prod]
  exact Real.log_prod (fun q _ => by exact_mod_cast (hQ q.val q.prop).ne_zero)

theorem cutLabels_eq_truncatedLabels {Q : Finset ℕ} {k D : ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (hD : 0 < D) :
    cutLabels k (fun q : Q => Real.log (q.val : ℝ)) (Real.log (D : ℝ)) = truncatedLabels Q k D := by
  classical
  ext b
  have hdPos : (0 : ℝ) < D := by exact_mod_cast hD
  have hmPos : (0 : ℝ) < labelModulus b := by
    exact_mod_cast supportModulus_pos (activeSupport b)
      (fun p hp => hQ p (activeSupport_subset b hp))
  simp only [cutLabels, truncatedLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← log_labelModulus_eq_cost hQ b, Real.log_le_log_iff hmPos hdPos]
  unfold labelModulus
  norm_cast

theorem primeProduct_rpow_eq_exp {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    (s : Finset Q) (γ : ℝ) :
    ((∏ q ∈ s, q.val : ℕ) : ℝ) ^ γ =
      Real.exp (γ * ∑ q ∈ s, Real.log (q.val : ℝ)) := by
  have hp : 0 < ∏ q ∈ s, (q.val : ℝ) :=
    Finset.prod_pos fun q _ => by exact_mod_cast (hQ q.val q.prop).pos
  rw [Nat.cast_prod, Real.rpow_def_of_pos hp,
    Real.log_prod (fun q _ => by exact_mod_cast (hQ q.val q.prop).ne_zero), mul_comm]

theorem labelModulus_div_rpow_eq_exp {Q : Finset ℕ} {k D : ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (hD : 0 < D)
    (b : Q → Option (Fin k)) (β : ℝ) :
    ((labelModulus b : ℝ) / (D : ℝ)) ^ β =
      Real.exp (-β * Real.log (D : ℝ)) *
        Real.exp (β * (∑ q ∈ labelSupport b, Real.log (q.val : ℝ))) := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hm : (0 : ℝ) < labelModulus b := by
    exact_mod_cast supportModulus_pos (activeSupport b)
      (fun p hp => hQ p (activeSupport_subset b hp))
  rw [Real.rpow_def_of_pos (div_pos hm hd), Real.log_div hm.ne' hd.ne',
    log_labelModulus_eq_cost hQ b, ← Real.exp_add]
  congr 1
  ring

def factorialUnitLabel {Q : Finset ℕ} {m : ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (hlarge : ∀ q ∈ Q, m < q)
    (q : Q) (i : Fin m) : (ZMod (q : ℕ))ˣ :=
  ZMod.unitOfCoprime (i.val + 1).factorial
    (((hQ q.val q.prop).coprime_iff_not_dvd.mpr (fun h =>
      (not_le_of_gt (hlarge q.val q.prop)) ((hQ q.val q.prop).dvd_factorial.mp h |>.trans
        (Nat.succ_le_of_lt i.isLt)))).symm)

@[simp] theorem factorialUnitLabel_coe {Q : Finset ℕ} {m : ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (hlarge : ∀ q ∈ Q, m < q)
    (q : Q) (i : Fin m) :
    (factorialUnitLabel hQ hlarge q i : ZMod (q : ℕ)) = ((i.val + 1).factorial : ZMod (q : ℕ)) :=
  rfl

theorem factorialUnitLabel_injective {Q : Finset ℕ} {m : ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (hlarge : ∀ q ∈ Q, m < q)
    (q : Q)
    (hinj : Function.Injective (fun i : Fin m => ((i.val + 1).factorial : ZMod (q : ℕ)))) :
    Function.Injective (factorialUnitLabel hQ hlarge q) := by
  intro i j h
  apply hinj
  exact congrArg (fun u : (ZMod (q : ℕ))ˣ => (u : ZMod (q : ℕ))) h

theorem units_card_ge_two {q : ℕ} [NeZero q] (hq : q.Prime) (h3 : 3 ≤ q) :
    2 ≤ Fintype.card (ZMod q)ˣ := by
  rw [units_card_eq_sub_one hq]
  omega

theorem labeledPolynomial_residual_of_missed_shift {Q : Finset ℕ}
    [∀ q : Q, NeZero (q : ℕ)] {m D p : ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (hlarge : ∀ q ∈ Q, m < q)
    (a : Finset Q → ℝ) (ha : a ∅ = 1) (i : Fin m)
    (hsp : (i.val + 1).factorial ≤ p) (hmiss : ¬ acceptsShift Q p i) :
    labeledPolynomial (truncatedLabels Q m D) (labelWeight a)
      (zmodCenteredScore (factorialUnitLabel hQ hlarge)) (fun q => (p : ZMod (q : ℕ))) =
    labeledPolynomial (reducedLabels Q D i)
      (fun b => labelWeight a b * residualMass D b a (residueRho (fun q : Q => (ZMod (q : ℕ))ˣ)))
      (zmodCenteredScore (factorialUnitLabel hQ hlarge)) (fun q => (p : ZMod (q : ℕ))) := by
  apply labeledPolynomial_residual_of_nondiv hQ _ a ha i (fun q => factorialUnitLabel_coe hQ hlarge q i) hsp
  intro q hq
  exact hmiss ⟨q.val, q.prop, (Nat.modEq_iff_dvd' hsp).mpr hq⟩

end P1059Research
end

/- Sizes of the retained primes and cutoffs -/
section
namespace P1059Research

open Finset FactorialAvoidance LongGapsBetweenPrimes

theorem cutoff_sq_le_factorial {m : ℕ} (hm : 1 ≤ m) (hlog : 2 ≤ Real.log (m : ℝ)) :
    cutoff m ^ 2 ≤ m.factorial := by
  have hmR : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h : (cutoff m : ℝ) ^ 2 ≤ (m.factorial : ℝ) := calc
    _ ≤ (m.factorial : ℝ) ^ ((2 : ℝ) / 50) := by
      simpa only [Nat.cast_ofNat] using cutoff_power_bound hm hlog 2
    _ ≤ (m.factorial : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hmR (by norm_num)
    _ = _ := Real.rpow_one _
  exact_mod_cast h

theorem retainedPrimeWindow_geometry {m : ℕ} (hm : 4 ≤ m)
    (hlog : 2 ≤ Real.log (m : ℝ)) {q : ℕ} (hq : q ∈ retainedPrimeWindow m) :
    q.Prime ∧ 3 ≤ q ∧ m < q ∧ q ≤ m.factorial := by
  have h := mem_auxiliaryPrimes.mp (Finset.mem_filter.mp hq).1
  have hlarge : m < q := (Nat.le_pow (by decide) : m ≤ lowPrimeCutoff m).trans_lt h.2.1
  have hY : (highPrimeCutoff m : ℝ) ≤ Real.exp ((m : ℝ) / 1000) := by
    unfold highPrimeCutoff
    exact Nat.floor_le (Real.exp_nonneg _)
  have hf := factorial_log_lower (show 1 ≤ m from by omega)
  have hdiv : (m : ℝ) / 1000 ≤ Real.log (m.factorial : ℝ) := by
    have hmR : (0 : ℝ) ≤ m := by positivity
    calc
      _ ≤ (m : ℝ) * 1 := by linarith
      _ ≤ (m : ℝ) * (Real.log (m : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hmR
      _ ≤ _ := hf
  have hYf : Real.exp ((m : ℝ) / 1000) ≤ (m.factorial : ℝ) := by
    have hfpos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    rw [← Real.exp_log hfpos]
    exact Real.exp_le_exp.mpr hdiv
  have hlim : highPrimeCutoff m ≤ m.factorial := by exact_mod_cast hY.trans hYf
  exact ⟨h.1, by omega, hlarge, h.2.2.trans hlim⟩

theorem labelSupport_card_le_cutoffExponent {Q : Finset ℕ} {k m : ℕ}
    (hm : 2 ≤ m) (hlarge : ∀ q ∈ Q, m ≤ q)
    (b : Q → Option (Fin k)) (hb : b ∈ truncatedLabels Q k (cutoff m)) :
    (labelSupport b).card ≤ m / 100 := by
  classical
  have hproduct : m ^ (activeIndices b).card ≤ labelModulus b := by
    rw [← Finset.prod_const, labelModulus, activeSupport_product]
    exact Finset.prod_le_prod (fun q _ => hlarge q.val q.prop)
  have hcut : labelModulus b ≤ cutoff m := (Finset.mem_filter.mp hb).2
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < m)).mp (hproduct.trans hcut)

theorem coefficientPrimeWeight_le_of_retained {m q : ℕ} (hm : 4 ≤ m)
    (hq : q ∈ retainedPrimeWindow m) :
    coefficientPrimeWeight q ≤ 2 / (m : ℝ) ^ 10 := by
  have h := mem_auxiliaryPrimes.mp (Finset.mem_filter.mp hq).1
  have hbound : (m : ℝ) ^ 10 ≤ (q : ℝ) := by
    exact_mod_cast (show m ^ 10 ≤ q from h.2.1.le)
  have hpow : (4 : ℝ) ≤ (m : ℝ) ^ 10 := by
    exact_mod_cast hm.trans (Nat.le_pow (by decide) : m ≤ m ^ 10)
  have hqR : 0 < (q : ℝ) - 2 := by linarith
  have hmR : 0 < (m : ℝ) ^ 10 := by linarith
  unfold coefficientPrimeWeight
  exact (div_le_div_iff₀ hqR hmR).2 (by linarith)

end P1059Research
end

/- Row bound for the factorial shifts -/
section
namespace P1059Research

theorem factorialCutoffLog_le_sq (m : ℕ) : Real.log (cutoff m : ℝ) ≤ (m : ℝ)^2 := by
  rw [cutoff, Nat.cast_pow, Real.log_pow, pow_two]
  exact mul_le_mul (by exact_mod_cast Nat.div_le_self m 100)
    (Real.log_le_self (Nat.cast_nonneg m)) (Real.log_natCast_nonneg m) (Nat.cast_nonneg m)

theorem retainedLabelSupport_card_le {m : ℕ} (hm : 4 ≤ m)
    {I : Type*} (b : ↥(retainedPrimeWindow m) → Option I)
    (hcut : (∑ q ∈ labelSupport b, Real.log (q.val : ℝ)) ≤ Real.log (cutoff m : ℝ)) :
    ((labelSupport b).card : ℝ) ≤ (m : ℝ)^2 := by
  calc
    _ = ∑ _q ∈ labelSupport b, (1 : ℝ) := by simp
    _ ≤ ∑ q ∈ labelSupport b, Real.log (q.val : ℝ) := by
      refine Finset.sum_le_sum (fun q _ => ?_)
      have hq : (4 : ℝ) ≤ q.val := by exact_mod_cast hm.trans (retainedPrimeBounds hm q).2.1.le
      have h := Real.log_le_log (Real.exp_pos (1 : ℝ)) (show Real.exp 1 ≤ q.val by
        linarith [Real.exp_one_lt_three])
      simpa only [Real.log_exp] using h
    _ ≤ _ := hcut.trans (factorialCutoffLog_le_sq m)

theorem factorialCutRow_bound {m : ℕ} (hm : 4 ≤ m)
    {V : Type*} [Fintype V] [DecidableEq V]
    (a : V → ↥(retainedPrimeWindow m) → Option (Fin m)) (hinj : Function.Injective a)
    (hcut : ∀ v, (∑ q ∈ labelSupport (a v), Real.log (q.val : ℝ)) ≤ Real.log (cutoff m : ℝ))
    (v : V) :
    ∑ w, |offDiagonalKernel (fun q => coefficientPrimeWeight q.val) a v w| ≤
      Real.exp (2 / (m : ℝ)^7) - 1 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hrow := cut_row_bound (fun (q : ↥(retainedPrimeWindow m)) => coefficientPrimeWeight q.val)
    (2 / (m : ℝ)^10) ((m : ℝ)^2) (by positivity)
    (fun q => (retainedPrimeBounds hm q).2.2.2.2.1.le)
    (fun q => (retainedPrimeBounds hm q).2.2.2.2.2.2) a hinj
    (fun w => retainedLabelSupport_card_le hm (a w) (hcut w)) v
  have hExponent : (Fintype.card (Fin m) : ℝ) * (2 / (m : ℝ)^10) * (m : ℝ)^2 =
      2 / (m : ℝ)^7 := by
    rw [Fintype.card_fin]
    field_simp
  rwa [hExponent] at hrow

end P1059Research
end

/- Prime existence from the normalized moments -/
section
namespace P1059Research

open Finset FactorialAvoidance

noncomputable def polynomialMeanSquare {Q : Finset ℕ}
    [∀ q : Q, NeZero (q : ℕ)] {m : ℕ}
    (label : ∀ q : Q, Fin m → (ZMod (q : ℕ))ˣ)
    (labels : Finset (Q → Option (Fin m))) (c : (Q → Option (Fin m)) → ℝ) : ℝ :=
  normalizedMean (fun u : ∀ q : Q, (ZMod (q : ℕ))ˣ =>
    (finitePolynomial label (fun b : labels => b.val) (fun b : labels => c b.val) u) ^ 2)

noncomputable def primeWindowError (C : ℝ) (D X : ℕ) : ℝ :=
  (D : ℝ) ^ 6 * (C * Real.sqrt (X : ℝ) * (Real.log (6 * (D : ℝ) ^ 2 * (X : ℝ))) ^ 2)

theorem factorial_window_of_sieve_means :
    ∃ C : ℝ, 0 < C ∧
      ∀ (m D : ℕ) (Q : Finset ℕ)
        (hQ : ∀ q ∈ Q, q.Prime) (hlarge : ∀ q ∈ Q, m < q),
      1 ≤ m → 0 < D → D ^ 2 ≤ 2 * m.factorial →
      (∀ q ∈ Q, 3 ≤ q) → (∀ q ∈ Q, q ≤ m.factorial) →
      ∀ (a : Finset Q → ℝ) (M : ℝ),
      a ∅ = 1 → (∀ s, s ≠ ∅ → a s ≤ 0) → (∀ s, |a s| ≤ 1) → 1 ≤ M →
      letI : ∀ q : Q, NeZero (q : ℕ) := fun q => ⟨(hQ q.val q.prop).ne_zero⟩
      let label := factorialUnitLabel hQ hlarge
      let r := residueRho (fun q : Q => (ZMod (q : ℕ))ˣ)
      (∑ s : Finset Q, a s * ∏ q ∈ s, r q) = 0 →
      ((m : ℝ) + 1) * primeWindowError C D m.factorial ≤ (m.factorial : ℝ) / 8 →
      M / 2 ≤ polynomialMeanSquare label (truncatedLabels Q m D) (labelWeight a) →
      (∑ i : Fin m, polynomialMeanSquare label (reducedLabels Q D i)
        (fun b => labelWeight a b * residualMass D b a r)) ≤ M / 8 →
      ∃ p : ℕ, p.Prime ∧ 2 * m.factorial < p ∧ p ≤ 3 * m.factorial ∧
        ∀ k ≤ m, 1 < p - k.factorial ∧ ¬ (p - k.factorial).Prime := by
  classical
  obtain ⟨C, hC, hAP⟩ := primeWindow_square_comparison
  refine ⟨C, hC, ?_⟩
  intro m D Q hQ hlarge hm _hDpos hD h3 hsmall a M ha han hab hM
  letI : ∀ q : Q, NeZero (q : ℕ) := fun q => ⟨(hQ q.val q.prop).ne_zero⟩
  intro label r hcancel herror hmain hres
  have hr (q : Q) : 0 ≤ r q := by
    have hq : (3 : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast h3 q.val q.prop
    dsimp [r]
    rw [residueRho_units_eq hQ]
    exact one_div_nonneg.mpr (by linarith)
  have hX : 2 ≤ m.factorial := by
    by_contra! h
    letI : IsEmpty (↥Q) := ⟨fun q => by
      have h₁ := h3 q.val q.prop
      have h₂ := hsmall q.val q.prop
      omega⟩
    have hs : (Finset.univ : Finset (Finset Q)) = {∅} := by
      ext s
      exact ⟨fun _ => Finset.mem_singleton.mpr (Finset.eq_empty_of_isEmpty s),
        fun _ => Finset.mem_univ _⟩
    rw [hs, Finset.sum_singleton, ha, Finset.prod_empty, mul_one] at hcancel
    norm_num at hcancel
  let X := m.factorial
  let L := truncatedLabels Q m D
  let Lmiss (i : Fin m) := reducedLabels Q D i
  let cmiss (i : Fin m) (b : Q → Option (Fin m)) := labelWeight a b * residualMass D b a r
  let f := zmodCenteredScore label
  let R (p : ℕ) := labeledPolynomial L (labelWeight a) f (fun q => (p : ZMod (q : ℕ)))
  let Rmiss (i : Fin m) (p : ℕ) :=
    labeledPolynomial (Lmiss i) (cmiss i) f (fun q => (p : ZMod (q : ℕ)))
  let measured := ∑ p ∈ FactorialAvoidance.primeWindow X, Real.log (p : ℝ) * (R p) ^ 2
  let residual (i : Fin m) := ∑ p ∈ FactorialAvoidance.primeWindow X, Real.log (p : ℝ) * (Rmiss i p) ^ 2
  let baseline (i : Fin m) := polynomialMeanSquare label (Lmiss i) (cmiss i)
  let model := polynomialMeanSquare label L (labelWeight a)
  have hk : ∀ q ∈ Q, m ≤ q := fun q hq => (hlarge q hq).le
  have happ : |measured - (X : ℝ) * model| ≤ primeWindowError C D X := by
    simpa only [measured, model, polynomialMeanSquare, R, f, primeWindowError] using
      hAP Q m D X hQ hk h3 hX hD L (labelWeight a) label (Finset.Subset.rfl)
        (fun b _ => labelWeight_abs_le a hab b)
  have happMiss (i : Fin m) :
      |residual i - (X : ℝ) * baseline i| ≤ primeWindowError C D X := by
    simpa only [residual, baseline, polynomialMeanSquare, Rmiss, f, primeWindowError] using
      hAP Q m D X hQ hk h3 hX hD (Lmiss i) (cmiss i) label (reducedLabels_subset_truncated i)
        (fun b hb => abs_residualCoefficient_le i a ha han hab r hr hcancel b hb)
  have hXpos : (0 : ℝ) < X := by
    dsimp [X]
    exact_mod_cast Nat.factorial_pos m
  have hmargin : ∑ i : Fin m, residual i < measured :=
    prime_moment_margin measured baseline residual hXpos hM hmain hres happ happMiss
      (by simpa only [Fintype.card_fin] using herror)
  refine window_from_sieve_moments hm Q (fun q hq => ⟨hQ q hq, hsmall q hq⟩)
    R Rmiss ?_ ?_
  · intro p hp i hmiss
    have hpX : 2 * m.factorial < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hsp : (i.val + 1).factorial ≤ p :=
      (Nat.factorial_le (Nat.succ_le_of_lt i.isLt)).trans (by omega)
    have he := labeledPolynomial_residual_of_missed_shift (D := D) hQ hlarge a ha i hsp hmiss
    exact le_of_eq (congrArg (fun x : ℝ => x ^ 2) he)
  · change (∑ p ∈ FactorialAvoidance.primeWindow X, ∑ i : Fin m, Real.log (p : ℝ) * (Rmiss i p) ^ 2) < measured
    rw [Finset.sum_comm]
    exact hmargin

end P1059Research
end

/- Diagonal upper bound for the residual -/
section
namespace P1059Research

open Filter Finset FactorialAvoidance

set_option maxHeartbeats 1200000 in
theorem eventually_factorialResidualDiagonal_le (B : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      let Q := retainedPrimeWindow m
      let c := labeledSieveCoefficient m
      let r (q : ↥Q) := coefficientPrimeWeight q.val
      let energy (q : ↥Q) := Real.log (q.val : ℝ)
      let β := smoothingExponent m
      let M := (∑ s : Finset (↥Q), squaredMass c r s) ^ m
      let C := 1 + retainedTiltConstant
      (∑ s : Finset (↥Q), squaredMass c r s * Real.exp (β * ∑ q ∈ s, energy q)) ^ m ≤ M * B →
      ∀ i : Fin m,
        (∑ a ∈ reducedLabels Q (cutoff m) i,
          (residualMass (cutoff m) a c r * labelCoeff c a) ^ 2 * subgroupMass r a) ≤
          (2 * C ^ 2 * B / (m : ℝ)^5 + 32 / (m : ℝ)^16) * M := by
  classical
  filter_upwards [eventually_labeledSieveCoefficient_bounds, eventually_ge_atTop (200 : ℕ)] with m hc hm
  dsimp only
  intro hPow i
  let Q := retainedPrimeWindow m
  let c := labeledSieveCoefficient m
  let r (q : ↥Q) := coefficientPrimeWeight q.val
  let energy (q : ↥Q) := Real.log (q.val : ℝ)
  let D := cutoff m
  let β := smoothingExponent m
  let C := 1 + retainedTiltConstant
  let M := (∑ s : Finset (↥Q), squaredMass c r s) ^ m
  let R := reducedLabels Q D i
  let coverBound : ℝ := 4 / (m : ℝ)^10
  let T : ℝ := 4 / (m : ℝ)^8
  let U : ℝ := 2 * C^2 / (m : ℝ)^5
  let V : ℝ := 32 / (m : ℝ)^16
  have hm4 : 4 ≤ m := by omega
  have hmPos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hD : 0 < D := pow_pos (show 0 < m by omega) _
  have hQ (q : ℕ) (hq : q ∈ Q) : q.Prime := (retainedPrimeBounds hm4 ⟨q, hq⟩).1
  have hr (q : ↥Q) : 0 ≤ r q := (retainedPrimeBounds hm4 q).2.2.2.2.1.le
  have hβ : 0 ≤ β := by unfold β smoothingExponent; positivity
  have hβ2 : 0 ≤ β / 2 := by positivity
  have hβcap : β / 2 ≤ 1000 / (m : ℝ) := by change β / 2 ≤ β; linarith
  obtain ⟨hcEmpty, hcSign, _, hcCancel, _, hcCover, hcTilt⟩ := hc
  have hCancel : (∑ s ∈ (Finset.univ : Finset (↥Q)).powerset, c s * ∏ q ∈ s, r q) = 0 := by
    simpa only [Finset.powerset_univ] using hcCancel
  have hTilt : (∑ s ∈ (Finset.univ : Finset (↥Q)).powerset,
      (|c s| * ∏ q ∈ s, r q) * ((∏ q ∈ s, q.val : ℕ) : ℝ) ^ (β / 2)) ≤ C := by
    simp only [Finset.powerset_univ, primeProduct_rpow_eq_exp hQ]
    exact (hcTilt (β / 2) hβ2 hβcap).1
  have hCover (q : ↥Q) : (∑ s ∈ (Finset.univ : Finset (↥Q)).powerset.filter (fun s => q ∈ s),
      |c s| * ∏ p ∈ s, r p) ≤ coverBound := by
    calc
      _ ≤ 2 * r q := by simpa only [Finset.powerset_univ] using (hcCover q).1
      _ ≤ 2 * (2 / (m : ℝ)^10) := mul_le_mul_of_nonneg_left
        (retainedPrimeBounds hm4 q).2.2.2.2.2.2 (by norm_num)
      _ = _ := by unfold coverBound; ring
  have hDecay : Real.exp (-β * Real.log (D : ℝ)) ≤ 1 / (m : ℝ)^5 := by
    rw [neg_mul, one_div]
    exact cutoff_error_factor hm
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 0 ≤ V := by unfold V; positivity
  have hFactor : 2 * C^2 * Real.exp (-β * Real.log (D : ℝ)) ≤ U := by
    calc
      _ ≤ 2 * C^2 * (1 / (m : ℝ)^5) := mul_le_mul_of_nonneg_left hDecay (by positivity)
      _ = _ := by unfold U; ring
  have hT2 : 2 * T^2 = V := by
    unfold T V
    rw [div_pow, ← mul_div_assoc, ← pow_mul]
    norm_num
  have hAdjust (a : ↥Q → Option (Fin m)) (ha : a ∈ R) :
      (residualMass D a c r)^2 ≤ U * Real.exp (β * ∑ q ∈ labelSupport a, energy q) + V := by
    have hTruncated : a ∈ truncatedLabels Q m D := (Finset.mem_filter.mp ha).1
    have hCut : labelModulus a ≤ D := (Finset.mem_filter.mp hTruncated).2
    have hEnergy : a ∈ cutLabels m energy (Real.log (D : ℝ)) := by
      rwa [cutLabels_eq_truncatedLabels hQ hD]
    have hSize : ((activeIndices a).card : ℝ) ≤ (m : ℝ)^2 :=
      retainedLabelSupport_card_le hm4 a (Finset.mem_filter.mp hEnergy).2
    have hCoverSum : (∑ _q ∈ activeIndices a, coverBound) ≤ T := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ (m : ℝ)^2 * coverBound := mul_le_mul_of_nonneg_right hSize (by unfold coverBound; positivity)
        _ = _ := by unfold coverBound T; field_simp
    have hRel := residualMass_le_tilted D hD a hCut c hcEmpty hcSign r hr hCancel (β / 2) C
      hβ2 (fun _ => coverBound) hTilt (fun q _ => hCover q)
    have hε := (residualMass_eq_excluded D a hCut c hcEmpty hcSign r hr hCancel).1
    have hSq := residual_square_bound (((labelModulus a : ℝ) / (D : ℝ))) C T
      (residualMass D a c r) β (by positivity) hε (hRel.trans (add_le_add_right hCoverSum _))
    rw [labelModulus_div_rpow_eq_exp hQ hD a β, hT2, ← mul_assoc] at hSq
    exact hSq.trans (add_le_add_left
      (mul_le_mul_of_nonneg_right hFactor (Real.exp_nonneg _)) V)
  have hDiagonal := residual_diagonal_majorant m R energy r hr c (fun a => residualMass D a c r)
    β U V hU hV hAdjust
  calc
    _ ≤ U * (∑ s : Finset (↥Q), squaredMass c r s * Real.exp (β * ∑ q ∈ s, energy q))^m + V * M :=
      hDiagonal
    _ ≤ U * (M * B) + V * M := add_le_add_left (mul_le_mul_of_nonneg_left hPow hU) _
    _ = _ := by unfold U V; change _ = _ * M; ring

end P1059Research
end

/- Control of the exponentially weighted diagonal -/
section
namespace P1059Research

open Filter Finset

noncomputable def factorialTiltPowerConstant : ℝ :=
  Real.exp (1000 * (retainedTiltConstant / retainedNormalizerFloor))

theorem factorialTiltPowerConstant_pos : 0 < factorialTiltPowerConstant := Real.exp_pos _

theorem eventually_factorialTiltPower_le :
    ∀ᶠ m : ℕ in atTop,
      let Q := ↥(retainedPrimeWindow m)
      let c := labeledSieveCoefficient m
      let r (q : Q) := coefficientPrimeWeight q.val
      let energy (q : Q) := Real.log (q.val : ℝ)
      let β := smoothingExponent m
      (∑ s : Finset Q, squaredMass c r s * Real.exp (β * ∑ q ∈ s, energy q)) ^ m ≤
        (∑ s : Finset Q, squaredMass c r s) ^ m * factorialTiltPowerConstant := by
  filter_upwards [eventually_labeledSieveCoefficient_bounds, eventually_ge_atTop (4 : ℕ)] with m hc hm
  dsimp only
  let Q := ↥(retainedPrimeWindow m)
  let c := labeledSieveCoefficient m
  let r (q : Q) := coefficientPrimeWeight q.val
  let energy (q : Q) := Real.log (q.val : ℝ)
  let β := smoothingExponent m
  let K := retainedTiltConstant / retainedNormalizerFloor
  let A : ℝ := ∑ s : Finset Q, squaredMass c r s
  let T : ℝ := ∑ s : Finset Q, squaredMass c r s * Real.exp (β * ∑ q ∈ s, energy q)
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hβ : 0 ≤ β := by unfold β smoothingExponent; positivity
  have hK : 0 ≤ K := by
    unfold K retainedTiltConstant
    positivity [retainedNormalizerFloor_pos, intervalTiltConstant_pos]
  have hw (s : Finset Q) : 0 ≤ squaredMass c r s :=
    mul_nonneg (sq_nonneg _) (Finset.prod_nonneg (fun q _ => (retainedPrimeBounds hm q).2.2.2.2.1.le))
  have hA : 1 ≤ A := by
    calc
      _ = squaredMass c r ∅ := by simp [squaredMass, c, labeledSieveCoefficient_empty]
      _ ≤ _ := Finset.single_le_sum (fun s _ => hw s) (Finset.mem_univ _)
  have hT : 0 ≤ T := Finset.sum_nonneg (fun s _ => mul_nonneg (hw s) (Real.exp_nonneg _))
  obtain ⟨_, _, _, _, _, _, hTilt⟩ := hc
  have hTilted : T ≤ A + β * K := (hTilt β hβ le_rfl).2
  have hScale : (m : ℝ) * (β * K) = 1000 * K := by
    unfold β smoothingExponent
    field_simp
  have hBound := moment_pow_exp_le hA hT (mul_nonneg hβ hK) hTilted m
  rw [hScale] at hBound
  exact hBound

end P1059Research
end

/- Diagonal lower bound for the full sieve -/
section
open Filter Topology
open scoped BigOperators

namespace P1059Research

lemma principal_diagonal_lower
    {Q : Type*} [Fintype Q] [DecidableEq Q] (k : ℕ)
    (c : Finset Q → ℝ) (r energy : Q → ℝ) (hr : ∀ q, 0 ≤ r q)
    (D β B : ℝ) (hβ : 0 ≤ β) (hB : 0 ≤ B)
    (hk : 0 < k)
    (hA : 1 ≤ ∑ s : Finset Q, squaredMass c r s)
    (htilt :
      (∑ s : Finset Q, squaredMass c r s * Real.exp (β * ∑ q ∈ s, energy q)) ^ k ≤
        (∑ s : Finset Q, squaredMass c r s) ^ k * B)
    (htail : Real.exp (-β * D) ≤ ((k : ℝ) ^ 5)⁻¹)
    (hcollision : ∑ q : Q, (∑ s : Finset Q with q ∈ s, squaredMass c r s)^2 ≤ 8/(k : ℝ)^10)
    (hsmall : B / (k : ℝ)^5 + 8 / (k : ℝ)^8 ≤ 1 / 4) :
    (3 / 4) * (∑ s : Finset Q, squaredMass c r s)^k ≤
      ∑ b ∈ cutLabels k energy D, (labelCoeff c b)^2 * subgroupMass r b := by
  classical
  let M := (∑ s : Finset Q, squaredMass c r s)^k
  let T := (∑ s : Finset Q, squaredMass c r s * Real.exp (β * ∑ q ∈ s, energy q)) ^ k
  let S := ∑ q : Q, (∑ s : Finset Q with q ∈ s, squaredMass c r s)^2
  have hM : 0 ≤ M := pow_nonneg (zero_le_one.trans hA) _
  have hw (s : Finset Q) : 0 ≤ squaredMass c r s :=
    mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun q _ => hr q)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have ht : Real.exp (-β * D) * T ≤ (B / (k : ℝ)^5) * M := by
    calc
      _ ≤ Real.exp (-β*D) * (M*B) :=
        mul_le_mul_of_nonneg_left htilt (Real.exp_nonneg _)
      _ ≤ ((k : ℝ)^5)⁻¹ * (M * B) :=
        mul_le_mul_of_nonneg_right htail (mul_nonneg hM hB)
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hc : S * (k : ℝ)^2 * M ≤ (8 / (k : ℝ)^8) * M := by
    calc
      _ ≤ (8 / (k : ℝ)^10) * (k : ℝ)^2 * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcollision (sq_nonneg _)) hM
      _ = _ := by field_simp [hk0] <;> ring
  have hdiag := sum_good_tuple_mass_lower k energy D (squaredMass c r) hw hA β hβ
  rw [← sum_label_diagonal_eq k energy D c r] at hdiag
  change M ≤ _ + Real.exp (-β * D) * T + S * (k : ℝ)^2 * M at hdiag
  have hsmall' := mul_le_mul_of_nonneg_right hsmall hM
  change 3/4*M ≤ _
  linarith

end P1059Research
end

/- Bounds for the normalized moments on residue groups -/
section
namespace P1059Research

open Finset FactorialAvoidance

lemma retained_polynomial_mean_close {m : ℕ} (hm : 4 ≤ m)
    {Q : Finset ℕ} (hQr : Q = retainedPrimeWindow m)
    (hQ : ∀ q ∈ Q, q.Prime) (hlarge : ∀ q ∈ Q, m < q)
    [∀ q : Q, NeZero (q : ℕ)]
    (L : Finset (Q → Option (Fin m))) (hL : L ⊆ truncatedLabels Q m (cutoff m))
    (c : (Q → Option (Fin m)) → ℝ)
    (hsmall : Real.exp (2 / (m : ℝ)^7) - 1 ≤ 1/4) :
    let r (q : Q) := coefficientPrimeWeight q.val
    let diagonal := ∑ b ∈ L, (c b)^2 * subgroupMass r b
    |polynomialMeanSquare (factorialUnitLabel hQ hlarge) L c - diagonal| ≤ (1/4) * diagonal := by
  classical
  subst Q
  dsimp only
  let Q := retainedPrimeWindow m
  let U (q : Q) := (ZMod (q : ℕ))ˣ
  let r (q : Q) := coefficientPrimeWeight q.val
  let bLabel (b : L) := b.val
  have hρ : residueRho U = r := funext (residueRho_units_eq hQ)
  have hD : 0 < cutoff m := pow_pos (by omega) _
  have hcut (b : L) : (∑ q ∈ labelSupport (bLabel b), Real.log (q.val : ℝ)) ≤
      Real.log (cutoff m : ℝ) := by
    have hb : bLabel b ∈ cutLabels m (fun q : Q => Real.log (q.val : ℝ))
        (Real.log (cutoff m : ℝ)) := by
      rw [cutLabels_eq_truncatedLabels hQ hD]
      exact hL b.prop
    exact (Finset.mem_filter.mp hb).2
  have hrow (b : L) :
      ∑ d, |offDiagonalKernel (residueRho U) bLabel b d| ≤ (1/4 : ℝ) := by
    rw [hρ]
    exact (factorialCutRow_bound hm bLabel Subtype.val_injective hcut b).trans hsmall
  have hU (q : Q) : 2 ≤ Fintype.card (U q) :=
    units_card_ge_two (hQ q.val q.prop) (by have h := hlarge q.val q.prop; omega)
  have h := polynomial_mean_square_close (factorialUnitLabel hQ hlarge)
    (fun q => factorialUnitLabel_injective hQ hlarge q (retainedFactorials_injective q.prop)) hU bLabel (fun b => c b.val) (1/4) hrow
  change |polynomialMeanSquare (factorialUnitLabel hQ hlarge) L c -
      polynomialDiagonal (residueRho U) bLabel (fun b => c b.val)| ≤
    (1/4) * polynomialDiagonal (residueRho U) bLabel (fun b => c b.val) at h
  rw [hρ, polynomialDiagonal] at h
  change |polynomialMeanSquare _ L c - (∑ b : L, (c b.val)^2 * subgroupMass r b.val)| ≤ _ at h
  rwa [Finset.sum_coe_sort L (fun b => (c b)^2 * subgroupMass r b)] at h

end P1059Research
end

/- Factorial windows for all sufficiently large parameters -/
section
namespace P1059Research

open Filter Finset FactorialAvoidance

theorem eventually_prime_factorial_windows :
    ∀ᶠ m : ℕ in atTop,
      ∃ p : ℕ, p.Prime ∧ 2 * m.factorial < p ∧ p ≤ 3 * m.factorial ∧
        ∀ k ≤ m, 1 < p - k.factorial ∧ ¬ (p - k.factorial).Prime := by
  classical
  obtain ⟨C, hC, hwindow⟩ := factorial_window_of_sieve_means
  let B := factorialTiltPowerConstant
  let A := 1 + retainedTiltConstant
  have hlogLimit : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (200 : ℕ), hlogLimit.eventually_ge_atTop 2,
    eventually_labeledSieveCoefficient_bounds, eventually_labeledSquaredOccurrenceSum_le,
    eventually_factorialTiltPower_le, eventual_small_sieve_losses A B,
    eventually_factorialResidualDiagonal_le B, eventual_large_factorial C hC] with
    m hm hlog hc hcollision htilt hsmall hres hAP
  let Q := retainedPrimeWindow m
  let c := labeledSieveCoefficient m
  let r (q : Q) := coefficientPrimeWeight q.val
  let E (q : Q) := Real.log (q.val : ℝ)
  let D := cutoff m
  let β := smoothingExponent m
  let L := truncatedLabels Q m D
  let A₀ := ∑ s : Finset Q, squaredMass c r s
  let M := A₀ ^ m
  have hmpos : 0 < m := by omega
  have hm4 : 4 ≤ m := by omega
  have hD : 0 < D := pow_pos hmpos _
  have hgeo (q : ℕ) (hq : q ∈ Q) := retainedPrimeWindow_geometry hm4 hlog hq
  have hQ (q : ℕ) (hq : q ∈ Q) : q.Prime := (hgeo q hq).1
  have hthree (q : ℕ) (hq : q ∈ Q) : 3 ≤ q := (hgeo q hq).2.1
  have hlarge (q : ℕ) (hq : q ∈ Q) : m < q := (hgeo q hq).2.2.1
  have hqX (q : ℕ) (hq : q ∈ Q) : q ≤ m.factorial := (hgeo q hq).2.2.2
  have hr (q : Q) : 0 ≤ r q := (retainedPrimeBounds hm4 q).2.2.2.2.1.le
  letI : ∀ q : Q, NeZero (q : ℕ) := fun q => ⟨(hQ q.val q.prop).ne_zero⟩
  let label := factorialUnitLabel hQ hlarge
  let R (i : Fin m) := reducedLabels Q D i
  let cmiss (b : Q → Option (Fin m)) := labelWeight c b * residualMass D b c r
  have hρ : residueRho (fun q : Q => (ZMod (q : ℕ))ˣ) = r :=
    funext (residueRho_units_eq hQ)
  have hA₀ : 1 ≤ A₀ := by
    calc
      _ = squaredMass c r ∅ := by simp [squaredMass, c, labeledSieveCoefficient_empty]
      _ ≤ _ := Finset.single_le_sum (f := squaredMass c r)
        (fun s _ => mul_nonneg (sq_nonneg (c s)) (Finset.prod_nonneg fun q _ => hr q))
        (Finset.mem_univ ∅)
  have hM : 1 ≤ M := one_le_pow₀ hA₀
  have hβ : 0 ≤ β := by unfold β smoothingExponent; positivity
  obtain ⟨hc0, hcSign, hcAbs, hcCancel, _, _, _⟩ := hc
  obtain ⟨hsmallMain, hsmallRes, hsmallRow⟩ := hsmall
  have htail : Real.exp (-β * Real.log (D : ℝ)) ≤ ((m : ℝ)^5)⁻¹ := by
    rw [neg_mul]
    exact cutoff_error_factor hm
  let diagonal := ∑ b ∈ L, (labelWeight c b)^2 * subgroupMass r b
  have hd : (3/4) * M ≤ diagonal := by
    have h := principal_diagonal_lower m c r E hr (Real.log (D : ℝ)) β B hβ
      factorialTiltPowerConstant_pos.le hmpos hA₀ htilt htail hcollision hsmallMain
    rw [show E = (fun q : Q => Real.log (q.val : ℝ)) from rfl,
      cutLabels_eq_truncatedLabels hQ hD] at h
    simpa only [diagonal, L, labelCoeff_eq_labelWeight] using h
  have hmain : M / 2 ≤ polynomialMeanSquare label L (labelWeight c) := by
    have hclose : |polynomialMeanSquare label L (labelWeight c) - diagonal| ≤ (1/4) * diagonal :=
      retained_polynomial_mean_close hm4 rfl hQ hlarge L (Finset.Subset.rfl)
        (labelWeight c) hsmallRow
    linarith [(abs_le.mp hclose).1]
  let bound := 2 * A^2 * B / (m : ℝ)^5 + 32 / (m : ℝ)^16
  have hmiss (i : Fin m) : polynomialMeanSquare label (R i) cmiss ≤ 2 * (bound * M) := by
    let diagonalMiss := ∑ b ∈ R i, (cmiss b)^2 * subgroupMass r b
    have hdNonneg : 0 ≤ diagonalMiss := Finset.sum_nonneg
      (fun b _ => mul_nonneg (sq_nonneg _) (subgroupMass_nonneg r hr b))
    have hdUpper : diagonalMiss ≤ bound * M := by
      have h := hres htilt i
      change (∑ b ∈ R i, (residualMass D b c r * labelCoeff c b)^2 * subgroupMass r b) ≤
        bound * M at h
      convert h using 1
      apply Finset.sum_congr rfl
      intro b _
      change (labelWeight c b * residualMass D b c r)^2 * subgroupMass r b =
        (residualMass D b c r * labelCoeff c b)^2 * subgroupMass r b
      rw [labelCoeff_eq_labelWeight, mul_comm (residualMass D b c r)]
    have hclose : |polynomialMeanSquare label (R i) cmiss - diagonalMiss| ≤
        (1/4) * diagonalMiss :=
      retained_polynomial_mean_close hm4 rfl hQ hlarge (R i) (reducedLabels_subset_truncated i)
        cmiss hsmallRow
    linarith [(abs_le.mp hclose).2]
  have hresidual : (∑ i : Fin m, polynomialMeanSquare label (R i) cmiss) ≤ M / 8 := by
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hmpos.ne'
    calc
      _ ≤ ∑ _i : Fin m, 2 * (bound * M) := Finset.sum_le_sum fun i _ => hmiss i
      _ = (4 * A^2 * B / (m : ℝ)^4 + 64 / (m : ℝ)^15) * M := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        unfold bound
        field_simp <;> ring
      _ ≤ (1/8) * M := mul_le_mul_of_nonneg_right hsmallRes (by linarith)
      _ = M / 8 := by ring
  refine hwindow m D Q hQ hlarge hmpos hD
    ((cutoff_sq_le_factorial hmpos hlog).trans (by omega)) hthree hqX c M
    hc0 hcSign hcAbs hM ?_ ?_ hmain ?_
  · rw [hρ]
    exact hcCancel
  · unfold primeWindowError D
    convert hAP using 1 <;> ring
  · rw [hρ]
    exact hresidual

end P1059Research
end

/- Goldbach frozen statement -/
section
theorem Conjectures.Erdos.P1059 :
(
open scoped Classical in
letI := Classical.propDecidable;
let Composite (m : ℕ) : Prop := 1 < m ∧ ¬ m.Prime;
let IsFactorial (d : ℕ) : Prop :=
  d ∈ Set.range Nat.factorial;
let factorialsLessThanN (n : ℕ) : Set ℕ :=
  { d | d < n ∧ IsFactorial d };
let AllFactorialSubtractionsComposite (n : ℕ) : Prop :=
  ∀d ∈ factorialsLessThanN n, Composite (n - d);
Set.Infinite {p | p.Prime ∧ AllFactorialSubtractionsComposite p}
) := by
  apply P1059Reduction.ofPrimeFactorialWindows
  exact Filter.eventually_atTop.mp P1059Research.eventually_prime_factorial_windows
end
