import Mathlib

theorem Conjectures.Goldbach.Red2WindowPolyPrimeDerivative : (by
  classical
  exact
    let poly : ℕ → ℕ → Finset ℕ → Bool → Polynomial ℝ := fun N d S b =>
      ∑ n ∈ S,
        let m := (N - n) / d ^ 2
        if b then
          Polynomial.C (ArithmeticFunction.moebius m : ℝ) *
            Polynomial.X ^ ArithmeticFunction.cardFactors m
        else
          (-Polynomial.X) ^ ArithmeticFunction.cardFactors m
    ∀ (N d : ℕ) (S : Finset ℕ) (b : Bool),
      (∀ t : ℝ, (poly N d S b).eval t =
        ∑ n ∈ S,
          let m := (N - n) / d ^ 2
          if b then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
          else (-t) ^ ArithmeticFunction.cardFactors m) ∧
      (1 ≤ d → (∀ n ∈ S, n < N) → (poly N d S b).natDegree ≤ Nat.log 2 N) ∧
      (d = 1 → (∀ n ∈ S, n < N) →
        (Polynomial.derivative (poly N 1 S b)).eval 0 =
          -(((S.filter (fun n => (N - n).Prime)).card : ℝ)))) := by
  classical
  intro poly N d S b
  have hlist : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x) → 2 ^ l.length ≤ l.prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
        intro h
        have ha : 2 ≤ a := h a List.mem_cons_self
        have ht : ∀ x ∈ t, 2 ≤ x := fun x hx => h x (List.mem_cons_of_mem a hx)
        calc 2 ^ (a :: t).length = 2 ^ t.length * 2 := by rw [List.length_cons, pow_succ]
          _ ≤ t.prod * a := Nat.mul_le_mul (ih ht) ha
          _ = (a :: t).prod := by rw [List.prod_cons, Nat.mul_comm]
  have hΩ_le : ∀ m : ℕ, m ≠ 0 → ArithmeticFunction.cardFactors m ≤ Nat.log 2 m := by
    intro m hm
    rw [ArithmeticFunction.cardFactors_apply]
    have hpow : 2 ^ m.primeFactorsList.length ≤ m := by
      calc 2 ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod :=
            hlist _ (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)
        _ = m := Nat.prod_primeFactorsList hm
    exact Nat.le_log_of_pow_le (by norm_num) hpow
  constructor
  · intro t
    simp only [poly]
    rw [Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro n hn
    cases b
    · simp [Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X]
    · simp [Polynomial.eval_pow, Polynomial.eval_X]
  constructor
  · intro hd hS
    simp only [poly]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro n hn
    have hnN : n < N := hS n hn
    have hmle : (N - n) / d ^ 2 ≤ N := (Nat.div_le_self _ _).trans (by omega)
    have hmlog : ArithmeticFunction.cardFactors ((N - n) / d ^ 2) ≤ Nat.log 2 N := by
      rcases eq_or_ne ((N - n) / d ^ 2) 0 with h0 | h0
      · rw [h0, ArithmeticFunction.cardFactors_zero]
        exact Nat.zero_le _
      · exact (hΩ_le _ h0).trans (Nat.log_mono_right hmle)
    cases b
    · calc ((-Polynomial.X : Polynomial ℝ) ^
              ArithmeticFunction.cardFactors ((N - n) / d ^ 2)).natDegree
            ≤ ArithmeticFunction.cardFactors ((N - n) / d ^ 2) * (-Polynomial.X).natDegree :=
              Polynomial.natDegree_pow_le
        _ ≤ ArithmeticFunction.cardFactors ((N - n) / d ^ 2) * 1 := by
              gcongr
              rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
        _ = ArithmeticFunction.cardFactors ((N - n) / d ^ 2) := by ring
        _ ≤ Nat.log 2 N := hmlog
    · calc (Polynomial.C (ArithmeticFunction.moebius ((N - n) / d ^ 2) : ℝ) *
              Polynomial.X ^ ArithmeticFunction.cardFactors ((N - n) / d ^ 2)).natDegree
            ≤ ArithmeticFunction.cardFactors ((N - n) / d ^ 2) :=
              Polynomial.natDegree_C_mul_X_pow_le _ _
        _ ≤ Nat.log 2 N := hmlog
  · intro hd hS
    simp only [poly, Nat.reducePow, Nat.div_one]
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum]
      have hterm : ∀ n : ℕ,
          (Polynomial.derivative ((-Polynomial.X : Polynomial ℝ) ^
            ArithmeticFunction.cardFactors (N - n))).eval 0 =
          if (N - n).Prime then (-1 : ℝ) else 0 := by
        intro n
        by_cases hc1 : ArithmeticFunction.cardFactors (N - n) = 1
        · rw [hc1, if_pos (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hc1), pow_one]
          simp [Polynomial.derivative_neg, Polynomial.derivative_X]
        · rw [if_neg (fun hp => hc1 (ArithmeticFunction.cardFactors_apply_prime hp))]
          rcases Nat.eq_zero_or_pos (ArithmeticFunction.cardFactors (N - n)) with h0 | hpos
          · rw [h0, pow_zero]
            simp
          · have h2 : 2 ≤ ArithmeticFunction.cardFactors (N - n) := by omega
            rw [Polynomial.derivative_pow, Polynomial.derivative_neg, Polynomial.derivative_X]
            have hpos1 : ArithmeticFunction.cardFactors (N - n) - 1 ≠ 0 := by omega
            simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X, zero_pow hpos1]
      rw [Finset.sum_congr rfl (fun n hn => hterm n)]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      push_cast
      ring
    · simp only [reduceIte]
      rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum]
      have hterm : ∀ n : ℕ,
          (Polynomial.derivative (Polynomial.C (ArithmeticFunction.moebius (N - n) : ℝ) *
            Polynomial.X ^ ArithmeticFunction.cardFactors (N - n))).eval 0 =
          if (N - n).Prime then (-1 : ℝ) else 0 := by
        intro n
        by_cases hc1 : ArithmeticFunction.cardFactors (N - n) = 1
        · rw [hc1, if_pos (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hc1)]
          rw [Polynomial.derivative_C_mul_X_pow]
          simp [Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
            ArithmeticFunction.moebius_apply_prime (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hc1)]
        · rw [if_neg (fun hp => hc1 (ArithmeticFunction.cardFactors_apply_prime hp))]
          rcases Nat.eq_zero_or_pos (ArithmeticFunction.cardFactors (N - n)) with h0 | hpos
          · rw [h0]
            simp
          · have h2 : 2 ≤ ArithmeticFunction.cardFactors (N - n) := by omega
            rw [Polynomial.derivative_C_mul_X_pow]
            have hpos1 : ArithmeticFunction.cardFactors (N - n) - 1 ≠ 0 := by omega
            simp [Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow hpos1]
      rw [Finset.sum_congr rfl (fun n hn => hterm n)]
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
      push_cast
      ring

