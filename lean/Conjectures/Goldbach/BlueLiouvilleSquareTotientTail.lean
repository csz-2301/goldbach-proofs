import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Conjectures.Goldbach.BlueLiouvilleSquareTotientTailAux

private lemma totient_sq_eq (a : ℕ) (ha : 0 < a) : (a ^ 2).totient = a * a.totient := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h1 : a = 1
    · subst h1; decide
    · set p := a.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ a := Nat.minFac_dvd a
      set k := a.factorization p
      have hk : 1 ≤ k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩))
      set m := a / p ^ k
      have hpk_dvd : p ^ k ∣ a := Nat.ordProj_dvd a p
      have ham : a = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at ham; omega)
      have hndvd : ¬ p ∣ m := by
        intro hpm
        have hpk1 : p ^ (k + 1) ∣ a := by
          rcases hpm with ⟨r, hr⟩
          exact ⟨r, by rw [ham, hr, pow_succ]; ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).1 hpk1
        omega
      have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
      have hcop2 : Nat.Coprime ((p ^ k) ^ 2) (m ^ 2) := hcop.pow 2 2
      have hmlt : m < a := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm_pos
          _ = a := ham.symm
      have ihm := ih m hmlt hm_pos
      have hpk_sq : ((p ^ k) ^ 2).totient = p ^ k * (p ^ k).totient := by
        rw [← pow_mul, Nat.totient_prime_pow hp (by omega : 0 < k * 2), Nat.totient_prime_pow hp hk]
        have heq : k * 2 - 1 = k + (k - 1) := by omega
        rw [heq, pow_add]
        ring
      calc (a ^ 2).totient = ((p ^ k) ^ 2 * m ^ 2).totient := by rw [ham, mul_pow]
        _ = ((p ^ k) ^ 2).totient * (m ^ 2).totient := Nat.totient_mul hcop2
        _ = (p ^ k * (p ^ k).totient) * (m * m.totient) := by rw [hpk_sq, ihm]
        _ = (p ^ k * m) * ((p ^ k).totient * m.totient) := by ring
        _ = a * a.totient := by rw [← ham, ← Nat.totient_mul hcop, ← ham]

private lemma odd_le_totient_sq (n : ℕ) (hn : 1 ≤ n) (hodd : Odd n) : n ≤ n.totient ^ 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; decide
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      have hpodd : Odd p := hodd.of_dvd_nat hpdvd
      have hp3 : 3 ≤ p := by
        have h2 := hp.two_le
        rcases hpodd with ⟨r, hr⟩
        omega
      set k := n.factorization p
      have hk : 1 ≤ k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩))
      set m := n / p ^ k
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hnm : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hnm; omega)
      have hm_odd : Odd m := hodd.of_dvd_nat ⟨p ^ k, by rw [mul_comm]; exact hnm⟩
      have hcop : Nat.Coprime (p ^ k) m := by
        have hndvd : ¬ p ∣ m := by
          intro hpm
          have hpk1 : p ^ (k + 1) ∣ n := by
            rcases hpm with ⟨r, hr⟩
            exact ⟨r, by rw [hnm, hr, pow_succ]; ring⟩
          have hle := (hp.pow_dvd_iff_le_factorization (by omega)).1 hpk1
          omega
        exact (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
      have htot_mul : n.totient = (p ^ k).totient * m.totient := by
        rw [hnm, Nat.totient_mul hcop]
      have htot_pk : (p ^ k).totient = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow hp hk
      have hmlt : m < n := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm_pos
          _ = n := hnm.symm
      have ihm : m ≤ m.totient ^ 2 := ih m hmlt hm_pos hm_odd
      have hpk_sq : p ^ k ≤ (p ^ k).totient ^ 2 := by
        rw [htot_pk]
        have h1' : p ≤ (p - 1) ^ 2 := by
          have hp1 : 1 ≤ p := by omega
          zify [hp1] at hp3 ⊢
          nlinarith
        have h2' : p ^ k = p ^ (k - 1) * p := by
          conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ]
        calc p ^ k = p ^ (k - 1) * p := h2'
          _ ≤ p ^ (k - 1) * (p - 1) ^ 2 := Nat.mul_le_mul_left _ h1'
          _ ≤ p ^ (k - 1) * (p ^ (k - 1) * (p - 1) ^ 2) :=
              Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
          _ = (p ^ (k - 1) * (p - 1)) ^ 2 := by ring
      calc n = p ^ k * m := hnm
        _ ≤ (p ^ k).totient ^ 2 * m.totient ^ 2 := Nat.mul_le_mul hpk_sq ihm
        _ = ((p ^ k).totient * m.totient) ^ 2 := by ring
        _ = n.totient ^ 2 := by rw [← htot_mul]

private lemma two_mul_totient_sq_ge (n : ℕ) (hn : 1 ≤ n) : n ≤ 2 * n.totient ^ 2 := by
  set k := n.factorization 2
  set m := n / 2 ^ k
  have h2k_dvd : 2 ^ k ∣ n := Nat.ordProj_dvd n 2
  have hnm : n = 2 ^ k * m := (Nat.mul_div_cancel' h2k_dvd).symm
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hnm; omega)
  have hm_ndvd2 : ¬ 2 ∣ m := by
    intro h2m
    have h2k1 : 2 ^ (k + 1) ∣ n := by
      rcases h2m with ⟨r, hr⟩
      exact ⟨r, by rw [hnm, hr, pow_succ]; ring⟩
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1 h2k1
    omega
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    omega
  have hcop : Nat.Coprime (2 ^ k) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hm_ndvd2).pow_left k
  have htot_mul : n.totient = (2 ^ k).totient * m.totient := by
    rw [hnm, Nat.totient_mul hcop]
  have hm_sq : m ≤ m.totient ^ 2 := odd_le_totient_sq m hm_pos hm_odd
  have h2k_le : 2 ^ k ≤ 2 * (2 ^ k).totient ^ 2 := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · rw [hk0]; decide
    · rw [Nat.totient_prime_pow Nat.prime_two hk]
      have h1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ]
        ring
      have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
      calc 2 ^ k = 2 * 2 ^ (k - 1) := h1
        _ ≤ 2 * (2 ^ (k - 1) * 2 ^ (k - 1)) :=
            Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left _ hpos)
        _ = 2 * (2 ^ (k - 1) * (2 - 1)) ^ 2 := by ring
  calc n = 2 ^ k * m := hnm
    _ ≤ (2 * (2 ^ k).totient ^ 2) * m.totient ^ 2 := Nat.mul_le_mul h2k_le hm_sq
    _ = 2 * ((2 ^ k).totient * m.totient) ^ 2 := by ring
    _ = 2 * n.totient ^ 2 := by rw [← htot_mul]

private lemma ratio_le_divisor_sum (a : ℕ) (ha : 1 ≤ a) :
    (a : ℝ) / (a.totient : ℝ) ≤ ∑ d ∈ a.divisors, (1 : ℝ) / (d.totient : ℝ) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h1 : a = 1
    · subst h1; simp
    · set p := a.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ a := Nat.minFac_dvd a
      set k := a.factorization p
      have hk : 1 ≤ k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
        (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩))
      set m := a / p ^ k
      have hpk_dvd : p ^ k ∣ a := Nat.ordProj_dvd a p
      have ham : a = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at ham; omega)
      have hndvd : ¬ p ∣ m := by
        intro hpm
        have hpk1 : p ^ (k + 1) ∣ a := by
          rcases hpm with ⟨r, hr⟩
          exact ⟨r, by rw [ham, hr, pow_succ]; ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).1 hpk1
        omega
      have hcop : Nat.Coprime (p ^ k) m := (hp.coprime_iff_not_dvd.mpr hndvd).pow_left k
      have hmlt : m < a := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm_pos
          _ = a := ham.symm
      have ihm := ih m hmlt hm_pos
      have htot_a : a.totient = (p ^ k).totient * m.totient := by
        rw [ham, Nat.totient_mul hcop]
      have htot_pk : (p ^ k).totient = p ^ (k - 1) * (p - 1) := Nat.totient_prime_pow hp hk
      have hp_ratio : ((p ^ k : ℕ) : ℝ) / ((p ^ k).totient : ℝ) = 1 + 1 / ((p - 1 : ℕ) : ℝ) := by
        rw [htot_pk]
        have hp2 : 2 ≤ p := hp.two_le
        have hpm1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
        have hpk1 : (p ^ k : ℕ) = p ^ (k - 1) * p := by
          conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ]
        have hpk_pos : (0 : ℝ) < ((p ^ (k - 1) : ℕ) : ℝ) := by positivity
        have hp_eq : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by
          have : p = (p - 1) + 1 := by omega
          exact_mod_cast this
        rw [hpk1]
        push_cast
        rw [hp_eq]
        field_simp
      have hlhs : (a : ℝ) / (a.totient : ℝ) =
          (1 + 1 / ((p - 1 : ℕ) : ℝ)) * ((m : ℝ) / (m.totient : ℝ)) := by
        rw [htot_a, ham]
        push_cast
        have : ((p ^ k : ℕ) : ℝ) * (m : ℝ) / (((p ^ k).totient : ℝ) * (m.totient : ℝ)) =
            (((p ^ k : ℕ) : ℝ) / ((p ^ k).totient : ℝ)) * ((m : ℝ) / (m.totient : ℝ)) := by
          ring
        rw [← hp_ratio]
        simpa [Nat.cast_pow] using this
      -- Disjoint subsets of a.divisors: m.divisors and m.divisors.image (p * ·)
      let S₁ := m.divisors
      let S₂ := m.divisors.image (fun d => p * d)
      have hsub1 : S₁ ⊆ a.divisors := by
        intro d hd
        exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hd) ⟨p ^ k, by rw [mul_comm]; exact ham⟩, by omega⟩
      have hsub2 : S₂ ⊆ a.divisors := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
        have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
        have hpk' : p ∣ p ^ k := dvd_pow_self p (by omega)
        exact Nat.mem_divisors.mpr ⟨by rw [ham]; exact mul_dvd_mul hpk' hdm, by omega⟩
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨d, _, rfl⟩
        have hpx : p * d ∣ m := Nat.dvd_of_mem_divisors hx1
        exact hndvd (dvd_trans (dvd_mul_right p d) hpx)
      have hsum2 : ∑ x ∈ S₂, (1 : ℝ) / (x.totient : ℝ) =
          (1 / ((p - 1 : ℕ) : ℝ)) * ∑ d ∈ m.divisors, (1 : ℝ) / (d.totient : ℝ) := by
        rw [Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hp.pos hxy), Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
        have hcop_pd : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr fun hpd => hndvd (dvd_trans hpd hdm)
        rw [Nat.totient_mul hcop_pd, Nat.totient_prime hp]
        push_cast
        ring
      have hsum_union : (1 + 1 / ((p - 1 : ℕ) : ℝ)) * ∑ d ∈ m.divisors, (1 : ℝ) / (d.totient : ℝ) =
          ∑ x ∈ S₁ ∪ S₂, (1 : ℝ) / (x.totient : ℝ) := by
        rw [Finset.sum_union hdisj, hsum2]
        ring
      have hsum_le : ∑ x ∈ S₁ ∪ S₂, (1 : ℝ) / (x.totient : ℝ) ≤
          ∑ d ∈ a.divisors, (1 : ℝ) / (d.totient : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsub1 hsub2) (fun _ _ _ => by positivity)
      have hpos_fac : (0 : ℝ) ≤ 1 + 1 / ((p - 1 : ℕ) : ℝ) := by positivity
      calc (a : ℝ) / (a.totient : ℝ)
          = (1 + 1 / ((p - 1 : ℕ) : ℝ)) * ((m : ℝ) / (m.totient : ℝ)) := hlhs
        _ ≤ (1 + 1 / ((p - 1 : ℕ) : ℝ)) * ∑ d ∈ m.divisors, (1 : ℝ) / (d.totient : ℝ) :=
            mul_le_mul_of_nonneg_left ihm hpos_fac
        _ = ∑ x ∈ S₁ ∪ S₂, (1 : ℝ) / (x.totient : ℝ) := hsum_union
        _ ≤ ∑ d ∈ a.divisors, (1 : ℝ) / (d.totient : ℝ) := hsum_le

private lemma sum_inv_sq_Ioc_le (k M : ℕ) (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Ioc k M, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / (k : ℝ) := by
  have hstep : ∀ m ∈ Finset.Ioc k M, (1 : ℝ) / ((m : ℝ) ^ 2) ≤
      1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
    intro m hm
    have hm2 : 2 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
    have hmm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hdiff : (1 : ℝ) / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / (((m : ℝ) - 1) * (m : ℝ)) := by
      field_simp; ring
    rw [hdiff]
    apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hmm1 hm0)
    nlinarith
  refine (Finset.sum_le_sum hstep).trans ?_
  by_cases hle : M ≤ k
  · rw [Finset.Ioc_eq_empty (by omega : ¬ k < M), Finset.sum_empty]
    positivity
  · push Not at hle
    have htele : ∀ n : ℕ, k ≤ n →
        ∑ m ∈ Finset.Ioc k n, ((1 : ℝ) / ((m : ℝ) - 1) - 1 / (m : ℝ)) = 1 / (k : ℝ) - 1 / (n : ℝ) := by
      intro n hkn
      induction n with
      | zero => omega
      | succ r ihr =>
        rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
        · simp
        · have hkr : k ≤ r := Nat.le_of_lt_succ hlt
          have hIoc : Finset.Ioc k (r + 1) = insert (r + 1) (Finset.Ioc k r) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnotmem : r + 1 ∉ Finset.Ioc k r := by simp
          rw [hIoc, Finset.sum_insert hnotmem, ihr hkr]
          push_cast
          ring
    rw [htele M hle.le]
    have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith

private lemma sum_inv_sq_Ioc_zero_le (M : ℕ) :
    ∑ m ∈ Finset.Ioc 0 M, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 := by
  by_cases hM : M = 0
  · subst hM; simp
  · have hsplit : Finset.Ioc 0 M = insert 1 (Finset.Ioc 1 M) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnotmem : (1 : ℕ) ∉ Finset.Ioc 1 M := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have htail := sum_inv_sq_Ioc_le 1 M le_rfl
    norm_num at htail ⊢
    linarith

private lemma inner_sum_bound (A B d : ℕ) (hA : 1 ≤ A) (hd : 1 ≤ d) :
    (1 / ((d : ℝ) ^ 2)) * ∑ m ∈ Finset.Ioc (A / d) (B / d), (1 : ℝ) / ((m : ℝ) ^ 2) ≤
      (2 / (A : ℝ)) * (1 / (d : ℝ)) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hA0 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  by_cases hdA : d ≤ A
  · have hq : 1 ≤ A / d := Nat.div_pos hdA hd
    have htail := sum_inv_sq_Ioc_le (A / d) (B / d) hq
    have h2q : A < 2 * (d * (A / d)) := by
      have hmod := Nat.div_add_mod A d
      have hlt := Nat.mod_lt A hd
      have hdq : d ≤ d * (A / d) := Nat.le_mul_of_pos_right d hq
      omega
    have h2qR : (A : ℝ) ≤ 2 * ((d : ℝ) * ((A / d : ℕ) : ℝ)) := by exact_mod_cast h2q.le
    have hq0 : (0 : ℝ) < ((A / d : ℕ) : ℝ) := by exact_mod_cast hq
    have hinv : (1 : ℝ) / ((A / d : ℕ) : ℝ) ≤ 2 * (d : ℝ) / (A : ℝ) := by
      rw [div_le_div_iff₀ hq0 hA0]
      linarith
    calc (1 / ((d : ℝ) ^ 2)) * ∑ m ∈ Finset.Ioc (A / d) (B / d), (1 : ℝ) / ((m : ℝ) ^ 2)
        ≤ (1 / ((d : ℝ) ^ 2)) * (1 / ((A / d : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ (1 / ((d : ℝ) ^ 2)) * (2 * (d : ℝ) / (A : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (2 / (A : ℝ)) * (1 / (d : ℝ)) := by field_simp
  · have hq0 : A / d = 0 := Nat.div_eq_of_lt (by omega)
    rw [hq0]
    have htail := sum_inv_sq_Ioc_zero_le (B / d)
    have hAd : (A : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show A ≤ d by omega)
    have hinv : (1 : ℝ) / (d : ℝ) ≤ 1 / (A : ℝ) := div_le_div_of_nonneg_left (by norm_num) hA0 hAd
    calc (1 / ((d : ℝ) ^ 2)) * ∑ m ∈ Finset.Ioc 0 (B / d), (1 : ℝ) / ((m : ℝ) ^ 2)
        ≤ (1 / ((d : ℝ) ^ 2)) * 2 := mul_le_mul_of_nonneg_left htail (by positivity)
      _ = (2 * (1 / (d : ℝ))) * (1 / (d : ℝ)) := by ring
      _ ≤ (2 * (1 / (A : ℝ))) * (1 / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (by norm_num)) (by positivity)
      _ = (2 / (A : ℝ)) * (1 / (d : ℝ)) := by ring

private lemma sum_inv_d_totient_le (B : ℕ) :
    ∑ d ∈ Finset.Icc 1 B, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤ 4 := by
  by_cases hB : B = 0
  · subst hB; simp
  · have hsplit : Finset.Icc 1 B = insert 1 (Finset.Ioc 1 B) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnotmem : (1 : ℕ) ∉ Finset.Ioc 1 B := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hterm : ∀ d ∈ Finset.Ioc 1 B,
        (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤
          3 * (1 / Real.sqrt ((d : ℝ) - 1) - 1 / Real.sqrt (d : ℝ)) := by
      intro d hd
      have hd2 : 2 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
      have hd1 : 1 ≤ d := by omega
      have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
      have hdm1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      have hsq : (d : ℝ) ≤ 2 * (d.totient : ℝ) ^ 2 := by exact_mod_cast two_mul_totient_sq_ge d hd1
      have htot_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
      have hs_le : Real.sqrt (d : ℝ) ≤ Real.sqrt 2 * (d.totient : ℝ) := by
        have h1 : Real.sqrt (d : ℝ) ≤ Real.sqrt (2 * (d.totient : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq htot_pos.le] at h1
        exact h1
      have hsqrt2 : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      have hs_le3 : Real.sqrt (d : ℝ) ≤ (3 / 2 : ℝ) * (d.totient : ℝ) :=
        hs_le.trans (mul_le_mul_of_nonneg_right hsqrt2 htot_pos.le)
      have hstep1 : (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤ (3 / 2 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) := by
        rw [div_le_div_iff₀ (mul_pos hd0 htot_pos) (mul_pos hd0 (Real.sqrt_pos.mpr hd0))]
        nlinarith
      have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd0
      have hsd1 : 0 < Real.sqrt ((d : ℝ) - 1) := Real.sqrt_pos.mpr hdm1
      have hsd_le : Real.sqrt ((d : ℝ) - 1) ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have hdiff : Real.sqrt (d : ℝ) - Real.sqrt ((d : ℝ) - 1) =
          1 / (Real.sqrt (d : ℝ) + Real.sqrt ((d : ℝ) - 1)) := by
        rw [eq_div_iff (by linarith)]
        have hsq1 : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd0.le
        have hsq2 : Real.sqrt ((d : ℝ) - 1) ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt hdm1.le
        nlinarith
      have hstep2 : (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) ≤
          2 * (1 / Real.sqrt ((d : ℝ) - 1) - 1 / Real.sqrt (d : ℝ)) := by
        have hrhs : 1 / Real.sqrt ((d : ℝ) - 1) - 1 / Real.sqrt (d : ℝ) =
            (Real.sqrt (d : ℝ) - Real.sqrt ((d : ℝ) - 1)) / (Real.sqrt ((d : ℝ) - 1) * Real.sqrt (d : ℝ)) := by
          field_simp
        rw [hrhs, hdiff]
        have hden_pos : 0 < (Real.sqrt (d : ℝ) + Real.sqrt ((d : ℝ) - 1)) *
            (Real.sqrt ((d : ℝ) - 1) * Real.sqrt (d : ℝ)) := by positivity
        have hrew : 2 * (1 / (Real.sqrt (d : ℝ) + Real.sqrt ((d : ℝ) - 1)) /
            (Real.sqrt ((d : ℝ) - 1) * Real.sqrt (d : ℝ))) =
            2 / ((Real.sqrt (d : ℝ) + Real.sqrt ((d : ℝ) - 1)) *
              (Real.sqrt ((d : ℝ) - 1) * Real.sqrt (d : ℝ))) := by field_simp
        rw [hrew, div_le_div_iff₀ (mul_pos hd0 hsd) hden_pos]
        have hprod1 : (Real.sqrt (d : ℝ) + Real.sqrt ((d : ℝ) - 1)) * Real.sqrt ((d : ℝ) - 1) ≤
            2 * (d : ℝ) := by
          have hsq1 : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd0.le
          nlinarith
        nlinarith
      have hcomb : (3 / 2 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) =
          (3 / 2 : ℝ) * ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) := by ring
      linarith
    have htele : ∀ n : ℕ, 1 ≤ n →
        ∑ d ∈ Finset.Ioc 1 n, (1 / Real.sqrt ((d : ℝ) - 1) - 1 / Real.sqrt (d : ℝ)) =
          1 - 1 / Real.sqrt (n : ℝ) := by
      intro n hn
      induction n with
      | zero => omega
      | succ r ihr =>
        rcases Nat.eq_or_lt_of_le hn with h1 | hlt
        · rw [← h1]; simp
        · have hr1 : 1 ≤ r := Nat.le_of_lt_succ hlt
          have hIoc : Finset.Ioc 1 (r + 1) = insert (r + 1) (Finset.Ioc 1 r) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnotmem' : r + 1 ∉ Finset.Ioc 1 r := by simp
          rw [hIoc, Finset.sum_insert hnotmem', ihr hr1]
          push_cast
          ring
    have htail : ∑ d ∈ Finset.Ioc 1 B, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) ≤ 3 := by
      calc ∑ d ∈ Finset.Ioc 1 B, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ))
          ≤ ∑ d ∈ Finset.Ioc 1 B, 3 * (1 / Real.sqrt ((d : ℝ) - 1) - 1 / Real.sqrt (d : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = 3 * ∑ d ∈ Finset.Ioc 1 B, (1 / Real.sqrt ((d : ℝ) - 1) - 1 / Real.sqrt (d : ℝ)) := by
            rw [← Finset.mul_sum]
        _ = 3 * (1 - 1 / Real.sqrt (B : ℝ)) := by rw [htele B (by omega)]
        _ ≤ 3 := by
            have : (0 : ℝ) ≤ 1 / Real.sqrt (B : ℝ) := by positivity
            linarith
    norm_num at htail ⊢
    linarith

private lemma main_bound (A B : ℕ) (hA : 1 ≤ A) :
    ∑ a ∈ Finset.Ioc A B, (1 : ℝ) / ((a ^ 2).totient : ℝ) ≤ 8 / (A : ℝ) := by
  have hstep1 : ∑ a ∈ Finset.Ioc A B, (1 : ℝ) / ((a ^ 2).totient : ℝ) ≤
      ∑ a ∈ Finset.Ioc A B, ∑ d ∈ a.divisors, (1 : ℝ) / ((a : ℝ) ^ 2 * (d.totient : ℝ)) := by
    refine Finset.sum_le_sum fun a ha => ?_
    have ha1 : 1 ≤ a := by have := (Finset.mem_Ioc.mp ha).1; omega
    have ha0 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    rw [totient_sq_eq a ha1]
    have hrat := ratio_le_divisor_sum a ha1
    have hmul := mul_le_mul_of_nonneg_left hrat (show (0 : ℝ) ≤ 1 / ((a : ℝ) ^ 2) by positivity)
    rw [Finset.mul_sum] at hmul
    have hlhs : (1 : ℝ) / ((a * a.totient : ℕ) : ℝ) = (1 / ((a : ℝ) ^ 2)) * ((a : ℝ) / (a.totient : ℝ)) := by
      push_cast
      field_simp
    rw [hlhs]
    refine hmul.trans_eq (Finset.sum_congr rfl fun d _ => by ring)
  have hswap : ∑ a ∈ Finset.Ioc A B, ∑ d ∈ a.divisors, (1 : ℝ) / ((a : ℝ) ^ 2 * (d.totient : ℝ)) ≤
      ∑ d ∈ Finset.Icc 1 B, (1 / (d.totient : ℝ)) *
        ((1 / ((d : ℝ) ^ 2)) * ∑ m ∈ Finset.Ioc (A / d) (B / d), (1 : ℝ) / ((m : ℝ) ^ 2)) := by
    -- Rewrite LHS as sum over pairs (a, d) and inject into sum over (d, m) with a = d * m
    have h1 : ∑ a ∈ Finset.Ioc A B, ∑ d ∈ a.divisors, (1 : ℝ) / ((a : ℝ) ^ 2 * (d.totient : ℝ)) =
        ∑ d ∈ Finset.Icc 1 B, ∑ a ∈ (Finset.Ioc A B).filter (fun a => d ∣ a),
          (1 : ℝ) / ((a : ℝ) ^ 2 * (d.totient : ℝ)) := by
      trans (∑ a ∈ Finset.Ioc A B, ∑ d ∈ (Finset.Icc 1 B).filter (fun d => d ∣ a),
          (1 : ℝ) / ((a : ℝ) ^ 2 * (d.totient : ℝ)))
      · refine Finset.sum_congr rfl fun a ha => ?_
        have haB : a ≤ B := (Finset.mem_Ioc.mp ha).2
        have ha0 : a ≠ 0 := by have := (Finset.mem_Ioc.mp ha).1; omega
        have heq : a.divisors = (Finset.Icc 1 B).filter (fun d => d ∣ a) := by
          ext d
          simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨hda, _⟩
            have hd0 : 1 ≤ d := Nat.pos_of_dvd_of_pos hda (Nat.pos_of_ne_zero ha0)
            have hda_le : d ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hda
            exact ⟨⟨hd0, hda_le.trans haB⟩, hda⟩
          · rintro ⟨_, hda⟩
            exact ⟨hda, ha0⟩
        rw [heq]
      · simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
    rw [h1]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hbi : (Finset.Ioc A B).filter (fun a => d ∣ a) =
        (Finset.Ioc (A / d) (B / d)).image (fun m => d * m) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hAa, haB⟩, ⟨m, rfl⟩⟩
        refine ⟨m, ⟨?_, ?_⟩, rfl⟩
        · exact (Nat.div_lt_iff_lt_mul hd1).mpr (by rw [mul_comm]; exact hAa)
        · exact (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm]; exact haB)
      · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, ⟨m, rfl⟩⟩
        · have := (Nat.div_lt_iff_lt_mul hd1).mp hm1
          rw [mul_comm] at this
          exact this
        · have := (Nat.le_div_iff_mul_le hd1).mp hm2
          rw [mul_comm] at this
          exact this
    rw [hbi, Finset.sum_image (fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hd1 hxy)]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun m _ => ?_)
    push_cast
    ring
  calc ∑ a ∈ Finset.Ioc A B, (1 : ℝ) / ((a ^ 2).totient : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 B, (1 / (d.totient : ℝ)) *
          ((1 / ((d : ℝ) ^ 2)) * ∑ m ∈ Finset.Ioc (A / d) (B / d), (1 : ℝ) / ((m : ℝ) ^ 2)) :=
        hstep1.trans hswap
    _ ≤ ∑ d ∈ Finset.Icc 1 B, (1 / (d.totient : ℝ)) * ((2 / (A : ℝ)) * (1 / (d : ℝ))) := by
        refine Finset.sum_le_sum fun d hd => ?_
        exact mul_le_mul_of_nonneg_left (inner_sum_bound A B d hA (Finset.mem_Icc.mp hd).1) (by positivity)
    _ = (2 / (A : ℝ)) * ∑ d ∈ Finset.Icc 1 B, (1 : ℝ) / ((d : ℝ) * (d.totient : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ (2 / (A : ℝ)) * 4 :=
        mul_le_mul_of_nonneg_left (sum_inv_d_totient_le B) (by positivity)
    _ = 8 / (A : ℝ) := by ring

end Conjectures.Goldbach.BlueLiouvilleSquareTotientTailAux

theorem Conjectures.Goldbach.BlueLiouvilleSquareTotientTail : (by
  classical
  exact
    ∃ K : ℝ, 0 < K ∧ ∀ A B : ℕ, 1 ≤ A → ∑ a ∈ Finset.Ioc A B, (1:ℝ)/(a^2).totient ≤ K/A) := by
  classical
  refine ⟨8, by norm_num, ?_⟩
  intro A B hA
  exact Conjectures.Goldbach.BlueLiouvilleSquareTotientTailAux.main_bound A B hA
