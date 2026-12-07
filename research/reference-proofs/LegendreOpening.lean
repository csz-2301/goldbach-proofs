import Mathlib

namespace LegendreOpening

def window (n : ℕ) : Finset ℕ := Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n)

def roughTwo (n : ℕ) : Finset ℕ :=
  (window n).filter fun m => n ≤ m.minFac ^ 4 ∧ m.primeFactorsList.length ≤ 2

def roughFour (n : ℕ) : Finset ℕ :=
  (window n).filter fun m => (n + 1) ^ 2 ≤ m.minFac ^ 5

def hasPrime (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

private theorem fromWindow {n p : ℕ} (hp : p.Prime) (hm : p ∈ window n) : hasPrime n := by
  obtain ⟨ha, hb⟩ := Finset.mem_Ioc.mp hm
  have hright : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  exact ⟨p, hp, ha, by omega⟩

private theorem one_lt_of_mem {n m : ℕ} (hn : 1 ≤ n) (hm : m ∈ window n) : 1 < m :=
  (Nat.one_le_pow 2 n hn).trans_lt (Finset.mem_Ioc.mp hm).1

private theorem factors_eq_one_iff (m : ℕ) : m.primeFactorsList.length = 1 ↔ m.Prime := by
  simpa only [ArithmeticFunction.cardFactors_apply] using
    (ArithmeticFunction.cardFactors_eq_one_iff_prime (n := m))

-- The same least-factor argument as RoughFifthBridge, with the square-window endpoint.
private theorem minFac_pow_le_self {m : ℕ} (hm : 1 < m) :
    m.minFac ^ m.primeFactorsList.length ≤ m := by
  have hprod (l : List ℕ) (hle : ∀ a ∈ l, m.minFac ≤ a) : m.minFac ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
        have ha : m.minFac ≤ a := hle a (List.mem_cons_self ..)
        have hl : ∀ b ∈ l, m.minFac ≤ b := fun b hb => hle b (List.mem_cons_of_mem _ hb)
        simpa [pow_succ', List.prod_cons] using Nat.mul_le_mul ha (ih hl)
  calc
    m.minFac ^ m.primeFactorsList.length ≤ m.primeFactorsList.prod := by
      exact hprod _ fun p hp =>
        Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
          (Nat.dvd_of_mem_primeFactorsList hp)
    _ = m := Nat.prod_primeFactorsList (by omega)

theorem fromRoughTwo {n : ℕ} (hn : 1 ≤ n) (hM : 0 < (roughTwo n).card)
    (hL : (∑ m ∈ roughTwo n, (-1 : ℝ) ^ m.primeFactorsList.length) ≤
      (7 / 8 : ℝ) * (roughTwo n).card) : hasPrime n := by
  by_contra h
  have hterm (m : ℕ) (hm : m ∈ roughTwo n) :
      (-1 : ℝ) ^ m.primeFactorsList.length = 1 := by
    have hmem := Finset.mem_filter.mp hm
    have hmOne := one_lt_of_mem hn hmem.1
    have hnoPrime : ¬ m.Prime := fun hmp => h (fromWindow hmp hmem.1)
    have hpos : 1 ≤ m.primeFactorsList.length := by
      exact Nat.succ_le_of_lt (by
        simpa only [ArithmeticFunction.cardFactors_apply] using
          (ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hmOne))
    have hne : m.primeFactorsList.length ≠ 1 := fun he =>
      hnoPrime ((factors_eq_one_iff m).mp he)
    have hcount : m.primeFactorsList.length = 2 := by
      have := hmem.2.2
      omega
    norm_num [hcount]
  rw [Finset.sum_congr rfl hterm] at hL
  simp at hL
  have hpos : 0 < ((roughTwo n).card : ℝ) := by exact_mod_cast hM
  linarith

private theorem fourthRootIdentity {m : ℕ} (h1 : 1 ≤ m.primeFactorsList.length)
    (h4 : m.primeFactorsList.length ≤ 4) :
    (4 : ℝ) * (if m.Prime then 1 else 0) =
      1 - (-1 : ℝ) ^ m.primeFactorsList.length + 2 * (Complex.I ^ m.primeFactorsList.length).im := by
  simp only [← factors_eq_one_iff m]
  interval_cases h : m.primeFactorsList.length <;>
    norm_num [pow_succ, Complex.mul_re, Complex.mul_im]

theorem fromRoughFour {n : ℕ} (hn : 1 ≤ n) (hM : 0 < (roughFour n).card)
    (hL : (∑ m ∈ roughFour n, (-1 : ℝ) ^ m.primeFactorsList.length) ≤
      ((roughFour n).card : ℝ) / 3)
    (hI : -((roughFour n).card : ℝ) / 4 ≤
      (∑ m ∈ roughFour n, Complex.I ^ m.primeFactorsList.length).im) : hasPrime n := by
  classical
  by_contra h
  have hterm (m : ℕ) (hm : m ∈ roughFour n) :
      (0 : ℝ) = 1 - (-1 : ℝ) ^ m.primeFactorsList.length +
        2 * (Complex.I ^ m.primeFactorsList.length).im := by
    have hmWindow := (Finset.mem_filter.mp hm).1
    have hmOne := one_lt_of_mem hn hmWindow
    have hnoPrime : ¬ m.Prime := fun hmp => h (fromWindow hmp hmWindow)
    have hpos : 1 ≤ m.primeFactorsList.length := by
      exact Nat.succ_le_of_lt (by
        simpa only [ArithmeticFunction.cardFactors_apply] using
          (ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr hmOne))
    have hright : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    have hlt : m < (n + 1) ^ 2 := by
      have := (Finset.mem_Ioc.mp hmWindow).2
      omega
    have hp5 := (Finset.mem_filter.mp hm).2
    have hpow := (minFac_pow_le_self hmOne).trans_lt (hlt.trans_le hp5)
    have hfac : 1 < m.minFac := (Nat.minFac_prime (by omega)).one_lt
    have hcount := (Nat.pow_lt_pow_iff_right hfac).mp hpow
    simpa [hnoPrime] using fourthRootIdentity hpos (by omega)
  have heq := Finset.sum_congr (s₁ := roughFour n) rfl hterm
  simp only [Finset.sum_const_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, ← Complex.im_sum] at heq
  have hpos : 0 < ((roughFour n).card : ℝ) := by exact_mod_cast hM
  linarith

theorem fromFiniteAndTail {N : ℕ}
    (hprefix : ∀ n : ℕ, 1 ≤ n → n < N → hasPrime n)
    (htail : ∀ n : ℕ, N ≤ n → hasPrime n) :
    ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  intro n hn
  by_cases hN : n < N
  · exact hprefix n hn hN
  · exact htail n (by omega)

end LegendreOpening
