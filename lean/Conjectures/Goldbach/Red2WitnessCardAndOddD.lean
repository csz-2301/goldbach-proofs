import Mathlib

namespace Red2WitnessAux

lemma term_le_one (mu : Bool) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    |(if mu then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
      else (-t) ^ ArithmeticFunction.cardFactors m)| ≤ 1 := by
  have hpow : t ^ ArithmeticFunction.cardFactors m ≤ 1 := pow_le_one₀ ht0 ht1
  cases mu with
  | true =>
      rw [if_pos rfl, abs_mul]
      have hmu : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by
        have h1 : |ArithmeticFunction.moebius m| ≤ 1 := ArithmeticFunction.abs_moebius_le_one (n := m)
        exact_mod_cast h1
      have htabs : |t ^ ArithmeticFunction.cardFactors m| = t ^ ArithmeticFunction.cardFactors m :=
        abs_of_nonneg (pow_nonneg ht0 _)
      rw [htabs]
      have hpow0 : (0 : ℝ) ≤ t ^ ArithmeticFunction.cardFactors m := pow_nonneg ht0 _
      have hmu0 : (0 : ℝ) ≤ |(ArithmeticFunction.moebius m : ℝ)| := abs_nonneg _
      nlinarith [hpow, hpow0, hmu, hmu0]
  | false =>
      rw [if_neg (by simp)]
      rw [abs_pow, abs_neg, abs_of_nonneg ht0]
      exact hpow

lemma sum_le_card (S : Finset ℕ) (b : Bool) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (N d : ℕ) :
    |∑ n ∈ S, (let m := (N - n) / d ^ 2
      if b then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
      else (-t) ^ ArithmeticFunction.cardFactors m)| ≤ (S.card : ℝ) := by
  calc |∑ n ∈ S, (let m := (N - n) / d ^ 2
        if b then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
        else (-t) ^ ArithmeticFunction.cardFactors m)|
      ≤ ∑ n ∈ S, |(let m := (N - n) / d ^ 2
          if b then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
          else (-t) ^ ArithmeticFunction.cardFactors m)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ S, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro n _
        exact term_le_one b t ht0 ht1 ((N - n) / d ^ 2)
    _ = (S.card : ℝ) := by simp

end Red2WitnessAux


open Red2WitnessAux in
theorem Conjectures.Goldbach.Red2WitnessCardAndOddD : (by
  classical
  exact
    let scale := fun X : ℕ => (((Finset.range X).filter Nat.Prime).card : ℝ) / Real.log (Real.log ((X : ℝ) + 16))
    let pass := fun (X : ℕ) (w : ℕ → ℝ) (mu : Bool) (E : ℝ) =>
      ∀ l u : ℕ, l ≤ u → u ≤ X → ∀ q d : ℕ, 0 < q → 0 < d →
        (q : ℝ) ≤ Real.log ((X : ℝ) + 2) → (d : ℝ) ≤ Real.log ((X : ℝ) + 2) →
        ∀ r : ℕ, r < q → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
          let value := fun n : ℕ => X - n
          let S := (Finset.Ioc l u).filter (fun n => n.Prime ∧ n < X ∧ n % q = r ∧ d^2 ∣ value n)
          |∑ n ∈ S, w n * (let m := value n / d^2
            if mu then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
            else (-t) ^ ArithmeticFunction.cardFactors m)| ≤ E
    ∀ (N : ℕ) (b : Bool), 4 ≤ N → Even N → ¬ pass N (fun _ => 1) b (scale N) →
      ∃ l u q d r : ℕ, ∃ t : ℝ,
        l ≤ u ∧ u ≤ N ∧ 0 < q ∧ 0 < d ∧
        (q : ℝ) ≤ Real.log ((N : ℝ) + 2) ∧ (d : ℝ) ≤ Real.log ((N : ℝ) + 2) ∧
        r < q ∧ 0 ≤ t ∧ t ≤ 1 ∧
        let S := (Finset.Ioc l u).filter (fun n => n.Prime ∧ n < N ∧ n % q = r ∧ d^2 ∣ N - n)
        scale N < |∑ n ∈ S, (let m := (N - n) / d^2
          if b then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
          else (-t) ^ ArithmeticFunction.cardFactors m)| ∧
        scale N < (S.card : ℝ) ∧
        (1 ≤ scale N → Odd d)) := by
  intro scaleDef passDef N b hN hEven h
  dsimp only [passDef] at h
  push_neg at h
  obtain ⟨l, u, hlu, huN, q, d, hq, hd, hqlog, hdlog, r, hr, t, ht0, ht1, hsum⟩ := h
  have hsum' : scaleDef N < |∑ n ∈ (Finset.Ioc l u).filter (fun n => n.Prime ∧ n < N ∧ n % q = r ∧ d ^ 2 ∣ N - n),
      (let m := (N - n) / d ^ 2
       if b then (ArithmeticFunction.moebius m : ℝ) * t ^ ArithmeticFunction.cardFactors m
       else (-t) ^ ArithmeticFunction.cardFactors m)| := by
    simpa using hsum
  refine ⟨l, u, q, d, r, t, hlu, huN, hq, hd, hqlog, hdlog, hr, ht0, ht1, hsum', ?_, ?_⟩
  · exact lt_of_lt_of_le hsum' (sum_le_card _ b t ht0 ht1 N d)
  · intro hscale
    have hcard : (scaleDef N) < (((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < N ∧ n % q = r ∧ d ^ 2 ∣ N - n)).card : ℝ) :=
      lt_of_lt_of_le hsum' (sum_le_card _ b t ht0 ht1 N d)
    have h2 : 2 ≤ ((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < N ∧ n % q = r ∧ d ^ 2 ∣ N - n)).card := by
      have h1 : (1 : ℝ) < (((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < N ∧ n % q = r ∧ d ^ 2 ∣ N - n)).card : ℝ) :=
        lt_of_le_of_lt hscale hcard
      exact_mod_cast h1
    by_contra hodd
    have hEvenD : Even d := by
      rcases Nat.even_or_odd d with h | h
      · exact h
      · exact absurd h hodd
    have hsub : (Finset.Ioc l u).filter (fun n => n.Prime ∧ n < N ∧ n % q = r ∧ d ^ 2 ∣ N - n) ⊆ {2} := by
      intro n hn
      obtain ⟨-, hprime, hlt, -, hdiv⟩ := Finset.mem_filter.mp hn
      have heven_sq : Even (d ^ 2) := by
        obtain ⟨r, hr⟩ := hEvenD
        exact ⟨2 * r ^ 2, by rw [hr]; ring⟩
      obtain ⟨k, hk⟩ := hdiv
      have heven_sub : Even (N - n) := by
        rw [hk]
        exact heven_sq.mul_right k
      have heven_n : Even n := by
        obtain ⟨a, ha⟩ := hEven
        obtain ⟨b, hb⟩ := heven_sub
        have hle : n ≤ N := Nat.le_of_lt hlt
        exact ⟨a - b, by omega⟩
      have hn2 : n = 2 := by
        rcases hprime.eq_two_or_odd with h | h
        · exact h
        · obtain ⟨a, ha⟩ := heven_n
          omega
      simp [hn2]
    have hle1 : ((Finset.Ioc l u).filter (fun n => n.Prime ∧ n < N ∧ n % q = r ∧ d ^ 2 ∣ N - n)).card ≤ 1 := by
      have hc := Finset.card_le_card hsub
      simpa using hc
    omega
