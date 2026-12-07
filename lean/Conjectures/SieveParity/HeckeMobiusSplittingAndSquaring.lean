import Mathlib

namespace Conjectures.SieveParity.HeckeMobiusSplittingAndSquaringAux

open Finset

private lemma hecke_pp_one (lam χ : ℕ → ℂ)
    (hlam1 : lam 1 = 1) (hχ1 : χ 1 = 1)
    (hrec : ∀ p r : ℕ, p.Prime → lam (p ^ (r + 2)) = lam p * lam (p ^ (r + 1)) - χ p * lam (p ^ r))
    {p : ℕ} (hp : p.Prime) (b : ℕ) :
    lam (p ^ 1) * lam (p ^ b) =
      ∑ k ∈ Finset.range (min 1 b + 1), χ (p ^ k) * lam (p ^ (1 + b - 2 * k)) := by
  cases b with
  | zero =>
    simp [hlam1, hχ1]
  | succ r =>
    have hmin : min 1 (r + 1) = 1 := by omega
    rw [hmin]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, hχ1,
      one_mul]
    have h1 : 1 + (r + 1) - 2 * 0 = r + 2 := by omega
    have h2 : 1 + (r + 1) - 2 * 1 = r := by omega
    rw [h1, h2, hrec p r hp]
    ring

private lemma hecke_pp (lam χ : ℕ → ℂ)
    (hlam1 : lam 1 = 1) (hχ1 : χ 1 = 1)
    (hχ_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → χ (a * b) = χ a * χ b)
    (hrec : ∀ p r : ℕ, p.Prime → lam (p ^ (r + 2)) = lam p * lam (p ^ (r + 1)) - χ p * lam (p ^ r))
    {p : ℕ} (hp : p.Prime) :
    ∀ a b : ℕ,
      lam (p ^ a) * lam (p ^ b) =
        ∑ k ∈ Finset.range (min a b + 1), χ (p ^ k) * lam (p ^ (a + b - 2 * k)) := by
  intro a
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b
    match a with
    | 0 =>
      simp [hlam1, hχ1]
    | 1 =>
      exact hecke_pp_one lam χ hlam1 hχ1 hrec hp b
    | k + 2 =>
      match b with
      | 0 =>
        simp [hlam1, hχ1]
      | s + 1 =>
        have hstep1 : lam (p ^ (k + 2)) * lam (p ^ (s + 1)) =
            lam (p ^ (k + 1)) * (lam p * lam (p ^ (s + 1))) -
              χ p * (lam (p ^ k) * lam (p ^ (s + 1))) := by
          rw [hrec p k hp]
          ring
        have hmul_p : lam p * lam (p ^ (s + 1)) =
            lam (p ^ (s + 2)) + χ p * lam (p ^ s) := by
          have := hrec p s hp
          linear_combination -this
        rw [hstep1, hmul_p, mul_add]
        have h1 := ih (k + 1) (by omega) (s + 2)
        have h2 := ih (k + 1) (by omega) s
        have h3 := ih k (by omega) (s + 1)
        rw [h1, show lam (p ^ (k + 1)) * (χ p * lam (p ^ s)) =
            χ p * (lam (p ^ (k + 1)) * lam (p ^ s)) by ring, h2, h3]
        have hχ_shift : ∀ j : ℕ, χ p * χ (p ^ j) = χ (p ^ (j + 1)) := by
          intro j
          rw [pow_succ', hχ_mul p (p ^ j) hp.one_le (Nat.one_le_pow _ _ hp.pos)]
        have hsum2 : χ p * ∑ j ∈ Finset.range (min (k + 1) s + 1),
              χ (p ^ j) * lam (p ^ (k + 1 + s - 2 * j)) =
            ∑ j ∈ Finset.range (min (k + 1) s + 1),
              χ (p ^ (j + 1)) * lam (p ^ (k + 2 + (s + 1) - 2 * (j + 1))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc, hχ_shift j]
          congr 3
          omega
        have hsum3 : χ p * ∑ j ∈ Finset.range (min k (s + 1) + 1),
              χ (p ^ j) * lam (p ^ (k + (s + 1) - 2 * j)) =
            ∑ j ∈ Finset.range (min k (s + 1) + 1),
              χ (p ^ (j + 1)) * lam (p ^ (k + 1 + (s + 2) - 2 * (j + 1))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc, hχ_shift j]
          congr 3
          omega
        rw [hsum2, hsum3]
        have hmin1 : min (k + 1) (s + 2) = min k (s + 1) + 1 := by omega
        have hmin2 : min (k + 2) (s + 1) = min (k + 1) s + 1 := by omega
        rw [hmin1, hmin2]
        rw [Finset.sum_range_succ' (f := fun j => χ (p ^ j) * lam (p ^ (k + 1 + (s + 2) - 2 * j)))
              (min k (s + 1) + 1)]
        rw [Finset.sum_range_succ' (f := fun j => χ (p ^ j) * lam (p ^ (k + 2 + (s + 1) - 2 * j)))
              (min (k + 1) s + 1)]
        have heq0 : k + 1 + (s + 2) - 2 * 0 = k + 2 + (s + 1) - 2 * 0 := by omega
        rw [heq0]
        ring

private lemma gcd_pow_prime {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    Nat.gcd (p ^ a) (p ^ b) = p ^ min a b := by
  apply Nat.dvd_antisymm
  · have h1 : Nat.gcd (p ^ a) (p ^ b) ∣ p ^ a := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (p ^ a) (p ^ b) ∣ p ^ b := Nat.gcd_dvd_right _ _
    rcases (Nat.dvd_prime_pow hp).mp h1 with ⟨k, hka, hk⟩
    rw [hk] at h2 ⊢
    have hkb : k ≤ b := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h2
    exact Nat.pow_dvd_pow p (le_min hka hkb)
  · exact Nat.dvd_gcd (Nat.pow_dvd_pow p (min_le_left a b)) (Nat.pow_dvd_pow p (min_le_right a b))

private lemma hecke_pp_divisors (lam χ : ℕ → ℂ)
    (hlam1 : lam 1 = 1) (hχ1 : χ 1 = 1)
    (hχ_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → χ (a * b) = χ a * χ b)
    (hrec : ∀ p r : ℕ, p.Prime → lam (p ^ (r + 2)) = lam p * lam (p ^ (r + 1)) - χ p * lam (p ^ r))
    {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    lam (p ^ a) * lam (p ^ b) =
      ∑ d ∈ (Nat.gcd (p ^ a) (p ^ b)).divisors, χ d * lam (p ^ a * p ^ b / (d * d)) := by
  rw [hecke_pp lam χ hlam1 hχ1 hχ_mul hrec hp a b, gcd_pow_prime hp a b, Nat.divisors_prime_pow hp]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Function.Embedding.coeFn_mk]
  have hk_le : k ≤ min a b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h2k : 2 * k ≤ a + b := by omega
  have hdiv : p ^ a * p ^ b / (p ^ k * p ^ k) = p ^ (a + b - 2 * k) := by
    rw [← pow_add, ← pow_add, show k + k = 2 * k by omega]
    have hmul : p ^ (a + b) = p ^ (a + b - 2 * k) * p ^ (2 * k) := by
      rw [← pow_add, Nat.sub_add_cancel h2k]
    rw [hmul, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
  rw [hdiv]

private lemma hecke_coprime_mul (lam χ : ℕ → ℂ)
    (hχ_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → χ (a * b) = χ a * χ b)
    (hlam_coprime : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → lam (a * b) = lam a * lam b)
    {m₁ n₁ m₂ n₂ : ℕ} (hm₁ : 1 ≤ m₁) (hn₁ : 1 ≤ n₁) (hm₂ : 1 ≤ m₂) (hn₂ : 1 ≤ n₂)
    (hcop : Nat.Coprime (m₁ * n₁) (m₂ * n₂))
    (h1 : lam m₁ * lam n₁ = ∑ d ∈ (Nat.gcd m₁ n₁).divisors, χ d * lam (m₁ * n₁ / (d * d)))
    (h2 : lam m₂ * lam n₂ = ∑ d ∈ (Nat.gcd m₂ n₂).divisors, χ d * lam (m₂ * n₂ / (d * d))) :
    lam (m₁ * m₂) * lam (n₁ * n₂) =
      ∑ d ∈ (Nat.gcd (m₁ * m₂) (n₁ * n₂)).divisors, χ d * lam ((m₁ * m₂) * (n₁ * n₂) / (d * d)) := by
  have hcop_mm : Nat.Coprime m₁ m₂ :=
    (hcop.coprime_dvd_left (dvd_mul_right m₁ n₁)).coprime_dvd_right (dvd_mul_right m₂ n₂)
  have hcop_nn : Nat.Coprime n₁ n₂ :=
    (hcop.coprime_dvd_left (dvd_mul_left n₁ m₁)).coprime_dvd_right (dvd_mul_left n₂ m₂)
  have hcop_mn : Nat.Coprime m₁ n₂ :=
    (hcop.coprime_dvd_left (dvd_mul_right m₁ n₁)).coprime_dvd_right (dvd_mul_left n₂ m₂)
  have hcop_nm : Nat.Coprime n₁ m₂ :=
    (hcop.coprime_dvd_left (dvd_mul_left n₁ m₁)).coprime_dvd_right (dvd_mul_right m₂ n₂)
  rw [hlam_coprime m₁ m₂ hm₁ hm₂ hcop_mm, hlam_coprime n₁ n₂ hn₁ hn₂ hcop_nn]
  rw [show lam m₁ * lam m₂ * (lam n₁ * lam n₂) = (lam m₁ * lam n₁) * (lam m₂ * lam n₂) by ring]
  rw [h1, h2, Finset.sum_mul_sum]
  have hgcd : Nat.gcd (m₁ * m₂) (n₁ * n₂) = Nat.gcd m₁ n₁ * Nat.gcd m₂ n₂ := by
    have h_l : Nat.gcd (m₁ * m₂) n₁ = Nat.gcd m₁ n₁ := by
      rw [mul_comm, hcop_nm.symm.gcd_mul_left_cancel]
    have h_r : Nat.gcd (m₁ * m₂) n₂ = Nat.gcd m₂ n₂ := by
      rw [hcop_mn.gcd_mul_left_cancel]
    rw [← h_l, ← h_r]
    apply Nat.dvd_antisymm
    · obtain ⟨g₁, g₂, hg₁, hg₂, hg⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_right (m₁ * m₂) (n₁ * n₂))
      rw [← hg]
      exact mul_dvd_mul
        (Nat.dvd_gcd ((dvd_mul_right g₁ g₂).trans (hg.symm ▸ Nat.gcd_dvd_left _ _)) hg₁)
        (Nat.dvd_gcd ((dvd_mul_left g₂ g₁).trans (hg.symm ▸ Nat.gcd_dvd_left _ _)) hg₂)
    · have hcop_lr : Nat.Coprime (Nat.gcd (m₁ * m₂) n₁) (Nat.gcd (m₁ * m₂) n₂) :=
        (hcop_nn.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
      exact Nat.dvd_gcd
        (hcop_lr.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        (mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  have hcop_g : Nat.Coprime (Nat.gcd m₁ n₁) (Nat.gcd m₂ n₂) :=
    hcop_mm.coprime_dvd_left (Nat.gcd_dvd_left m₁ n₁) |>.coprime_dvd_right (Nat.gcd_dvd_left m₂ n₂)
  rw [hgcd, Nat.divisors_mul, ← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_mul.mpr ⟨p.1, (Finset.mem_product.mp hp).1, p.2, (Finset.mem_product.mp hp).2, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_product.mp hp₁ with ⟨h1a, h1b⟩
    rcases Finset.mem_product.mp hp₂ with ⟨h2a, h2b⟩
    have hd1a : p₁.1 ∣ Nat.gcd m₁ n₁ := Nat.dvd_of_mem_divisors h1a
    have hd1b : p₁.2 ∣ Nat.gcd m₂ n₂ := Nat.dvd_of_mem_divisors h1b
    have hd2a : p₂.1 ∣ Nat.gcd m₁ n₁ := Nat.dvd_of_mem_divisors h2a
    have hd2b : p₂.2 ∣ Nat.gcd m₂ n₂ := Nat.dvd_of_mem_divisors h2b
    have hc12 : Nat.Coprime p₁.1 p₂.2 := (hcop_g.coprime_dvd_left hd1a).coprime_dvd_right hd2b
    have hc21 : Nat.Coprime p₂.1 p₁.2 := (hcop_g.coprime_dvd_left hd2a).coprime_dvd_right hd1b
    have ha : p₁.1 = p₂.1 := Nat.dvd_antisymm
      (hc12.dvd_of_dvd_mul_right ⟨p₁.2, by linarith⟩)
      (hc21.dvd_of_dvd_mul_right ⟨p₂.2, by linarith⟩)
    have hp1_pos : 0 < p₁.1 := Nat.pos_of_mem_divisors h1a
    have hb : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hp1_pos (ha ▸ heq)
    exact Prod.ext ha hb
  · intro d hd
    rcases Finset.mem_mul.mp hd with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
    exact ⟨(d₁, d₂), Finset.mem_product.mpr ⟨hd₁, hd₂⟩, rfl⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hd₁, hd₂⟩
    have hp1_pos : 1 ≤ p.1 := Nat.pos_of_mem_divisors hd₁
    have hp2_pos : 1 ≤ p.2 := Nat.pos_of_mem_divisors hd₂
    have hdiv1 : p.1 * p.1 ∣ m₁ * n₁ :=
      mul_dvd_mul ((Nat.dvd_of_mem_divisors hd₁).trans (Nat.gcd_dvd_left m₁ n₁))
        ((Nat.dvd_of_mem_divisors hd₁).trans (Nat.gcd_dvd_right m₁ n₁))
    have hdiv2 : p.2 * p.2 ∣ m₂ * n₂ :=
      mul_dvd_mul ((Nat.dvd_of_mem_divisors hd₂).trans (Nat.gcd_dvd_left m₂ n₂))
        ((Nat.dvd_of_mem_divisors hd₂).trans (Nat.gcd_dvd_right m₂ n₂))
    rcases hdiv1 with ⟨q₁, hq₁⟩
    rcases hdiv2 with ⟨q₂, hq₂⟩
    have hq1_eq : m₁ * n₁ / (p.1 * p.1) = q₁ := by
      rw [hq₁, Nat.mul_div_cancel_left _ (by positivity)]
    have hq2_eq : m₂ * n₂ / (p.2 * p.2) = q₂ := by
      rw [hq₂, Nat.mul_div_cancel_left _ (by positivity)]
    have hq12_eq : (m₁ * m₂) * (n₁ * n₂) / ((p.1 * p.2) * (p.1 * p.2)) = q₁ * q₂ := by
      have hprod : (m₁ * m₂) * (n₁ * n₂) = ((p.1 * p.2) * (p.1 * p.2)) * (q₁ * q₂) := by
        calc (m₁ * m₂) * (n₁ * n₂) = (m₁ * n₁) * (m₂ * n₂) := by ring
          _ = (p.1 * p.1 * q₁) * (p.2 * p.2 * q₂) := by rw [hq₁, hq₂]
          _ = ((p.1 * p.2) * (p.1 * p.2)) * (q₁ * q₂) := by ring
      rw [hprod, Nat.mul_div_cancel_left _ (by positivity)]
    have hq1_pos : 1 ≤ q₁ := by
      by_contra h0
      have : q₁ = 0 := by omega
      rw [this, mul_zero] at hq₁
      have : 1 ≤ m₁ * n₁ := Nat.mul_pos hm₁ hn₁
      omega
    have hq2_pos : 1 ≤ q₂ := by
      by_contra h0
      have : q₂ = 0 := by omega
      rw [this, mul_zero] at hq₂
      have : 1 ≤ m₂ * n₂ := Nat.mul_pos hm₂ hn₂
      omega
    have hcop_q : Nat.Coprime q₁ q₂ :=
      (hcop.coprime_dvd_left ⟨p.1 * p.1, by linarith⟩).coprime_dvd_right ⟨p.2 * p.2, by linarith⟩
    rw [hq1_eq, hq2_eq, hq12_eq, hχ_mul p.1 p.2 hp1_pos hp2_pos,
      hlam_coprime q₁ q₂ hq1_pos hq2_pos hcop_q]
    ring

private lemma hecke_full (lam χ : ℕ → ℂ)
    (hlam1 : lam 1 = 1) (hχ1 : χ 1 = 1)
    (hχ_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → χ (a * b) = χ a * χ b)
    (hlam_coprime : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → lam (a * b) = lam a * lam b)
    (hrec : ∀ p r : ℕ, p.Prime → lam (p ^ (r + 2)) = lam p * lam (p ^ (r + 1)) - χ p * lam (p ^ r)) :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      lam m * lam n = ∑ d ∈ (Nat.gcd m n).divisors, χ d * lam (m * n / (d * d)) := by
  suffices h : ∀ N m n : ℕ, m * n = N → 1 ≤ m → 1 ≤ n →
      lam m * lam n = ∑ d ∈ (Nat.gcd m n).divisors, χ d * lam (m * n / (d * d)) by
    intro m n hm hn
    exact h (m * n) m n rfl hm hn
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro m n hmn hm hn
    by_cases h1 : m * n = 1
    · have hm1 : m = 1 := by nlinarith
      have hn1 : n = 1 := by nlinarith
      subst hm1; subst hn1
      simp [hlam1, hχ1]
    · obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd h1
      let a := m.factorization p
      let b := n.factorization p
      let m' := m / p ^ a
      let n' := n / p ^ b
      have hpa_dvd : p ^ a ∣ m := Nat.ordProj_dvd m p
      have hpb_dvd : p ^ b ∣ n := Nat.ordProj_dvd n p
      have hm_eq : p ^ a * m' = m := Nat.mul_div_cancel' hpa_dvd
      have hn_eq : p ^ b * n' = n := Nat.mul_div_cancel' hpb_dvd
      have hm'_pos : 1 ≤ m' :=
        Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hm_eq; omega)
      have hn'_pos : 1 ≤ n' :=
        Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hn_eq; omega)
      have hnot_m' : ¬ p ∣ m' := Nat.not_dvd_ordCompl hp (by omega)
      have hnot_n' : ¬ p ∣ n' := Nat.not_dvd_ordCompl hp (by omega)
      have hcop_pm' : Nat.Coprime p m' := hp.coprime_iff_not_dvd.mpr hnot_m'
      have hcop_pn' : Nat.Coprime p n' := hp.coprime_iff_not_dvd.mpr hnot_n'
      have hcop_all : Nat.Coprime (p ^ a * p ^ b) (m' * n') := by
        rw [← pow_add]
        exact (hcop_pm'.mul_right hcop_pn').pow_left (a + b)
      have hab_pos : 1 ≤ a + b := by
        rcases hp.dvd_mul.mp hpdvd with hpm | hpn
        · have : 0 < a := (hp.dvd_iff_one_le_factorization (by omega)).mp hpm
          omega
        · have : 0 < b := (hp.dvd_iff_one_le_factorization (by omega)).mp hpn
          omega
      have hpab_ge2 : 2 ≤ p ^ a * p ^ b := by
        rw [← pow_add]
        exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have hlt : m' * n' < N := by
        have hprod : m * n = (p ^ a * p ^ b) * (m' * n') := by
          calc m * n = (p ^ a * m') * (p ^ b * n') := by rw [hm_eq, hn_eq]
            _ = (p ^ a * p ^ b) * (m' * n') := by ring
        have hpos_mn' : 1 ≤ m' * n' := Nat.mul_pos hm'_pos hn'_pos
        nlinarith
      have h_pp := hecke_pp_divisors lam χ hlam1 hχ1 hχ_mul hrec hp a b
      have h_rest := ih (m' * n') hlt m' n' rfl hm'_pos hn'_pos
      have h_comb := hecke_coprime_mul lam χ hχ_mul hlam_coprime
        (Nat.one_le_pow a p hp.pos) (Nat.one_le_pow b p hp.pos) hm'_pos hn'_pos hcop_all h_pp h_rest
      rwa [hm_eq, hn_eq] at h_comb

private lemma hecke_mul_prime_of_dvd (lam χ : ℕ → ℂ)
    (hχ1 : χ 1 = 1)
    (hfull : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      lam m * lam n = ∑ d ∈ (Nat.gcd m n).divisors, χ d * lam (m * n / (d * d)))
    {x p : ℕ} (hx : 1 ≤ x) (hp : p.Prime) (hpx : p ∣ x) :
    lam (x * p) = lam x * lam p - χ p * lam (x / p) := by
  have h1 := hfull x p hx hp.one_le
  have hgcd : Nat.gcd x p = p := Nat.gcd_eq_right hpx
  rw [hgcd, hp.divisors, Finset.sum_pair hp.ne_one.symm] at h1
  simp only [hχ1, one_mul, mul_one, Nat.div_one] at h1
  have hdiv : x * p / (p * p) = x / p := by
    rcases hpx with ⟨k, rfl⟩
    have h1' : p * k * p = (p * p) * k := by ring
    rw [h1', Nat.mul_div_cancel_left _ (mul_pos hp.pos hp.pos), Nat.mul_div_cancel_left _ hp.pos]
  rw [hdiv] at h1
  linear_combination -h1

private lemma mobius_splitting (lam χ : ℕ → ℂ)
    (hχ1 : χ 1 = 1)
    (hχ_mul : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → χ (a * b) = χ a * χ b)
    (hlam_coprime : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → lam (a * b) = lam a * lam b)
    (hfull : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      lam m * lam n = ∑ d ∈ (Nat.gcd m n).divisors, χ d * lam (m * n / (d * d))) :
    ∀ b D₂ : ℕ, 1 ≤ b → 1 ≤ D₂ → Squarefree D₂ →
      lam (b * D₂) = ∑ g ∈ (Nat.gcd b D₂).divisors,
        (ArithmeticFunction.moebius g : ℂ) * χ g * lam (b / g) * lam (D₂ / g) := by
  suffices h : ∀ G b D₂ : ℕ, Nat.gcd b D₂ = G → 1 ≤ b → 1 ≤ D₂ → Squarefree D₂ →
      lam (b * D₂) = ∑ g ∈ G.divisors,
        (ArithmeticFunction.moebius g : ℂ) * χ g * lam (b / g) * lam (D₂ / g) by
    intro b D₂ hb hD hsq
    exact h (Nat.gcd b D₂) b D₂ rfl hb hD hsq
  intro G
  induction G using Nat.strong_induction_on with
  | ind G ih =>
    intro b D₂ hG hb hD hsq
    by_cases hG1 : G = 1
    · subst hG1
      have hcop : Nat.Coprime b D₂ := hG
      simp [hlam_coprime b D₂ hb hD hcop, hχ1]
    · obtain ⟨p, hp, hpG⟩ := Nat.exists_prime_and_dvd hG1
      have hpb : p ∣ b := hpG.trans (hG ▸ Nat.gcd_dvd_left b D₂)
      have hpD : p ∣ D₂ := hpG.trans (hG ▸ Nat.gcd_dvd_right b D₂)
      rcases hpD with ⟨D₂', rfl⟩
      have hD'_pos : 1 ≤ D₂' := by
        by_contra h0
        have : D₂' = 0 := by omega
        rw [this, mul_zero] at hD
        omega
      have hsq' : Squarefree D₂' := hsq.squarefree_of_dvd ⟨p, mul_comm p D₂'⟩
      have hnot_pD' : ¬ p ∣ D₂' := by
        intro hdiv
        rcases hdiv with ⟨k, rfl⟩
        have hpp : p * p ∣ p * (p * k) := ⟨k, by ring⟩
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
      have hcop_pD' : Nat.Coprime p D₂' := hp.coprime_iff_not_dvd.mpr hnot_pD'
      let G' := Nat.gcd (b * p) D₂'
      have hG'_eq : G' = Nat.gcd b D₂' := by
        dsimp only [G']
        rw [mul_comm, hcop_pD'.gcd_mul_left_cancel]
      have hG_eq : G = p * G' := by
        rw [← hG, hG'_eq]
        rcases hpb with ⟨b₀, rfl⟩
        rw [Nat.gcd_mul_left]
        congr 1
        rw [hcop_pD'.gcd_mul_left_cancel]
      have hG_pos : 0 < G := by
        rw [← hG]
        exact Nat.gcd_pos_of_pos_left _ (by omega)
      have hG'_lt : G' < G := by
        have hG'_pos : 0 < G' := by
          rw [hG'_eq]
          exact Nat.gcd_pos_of_pos_left _ (by omega)
        have : 2 ≤ p := hp.two_le
        nlinarith
      have hbp_pos : 1 ≤ b * p := Nat.mul_pos hb hp.one_le
      have hIH := ih G' hG'_lt (b * p) D₂' rfl hbp_pos hD'_pos hsq'
      have hmul_eq : b * (p * D₂') = (b * p) * D₂' := by ring
      rw [hmul_eq, hIH]
      have hcop_pG' : Nat.Coprime p G' :=
        hcop_pD'.coprime_dvd_right (hG'_eq ▸ Nat.gcd_dvd_right b D₂')
      have hterm : ∀ g ∈ G'.divisors,
          (ArithmeticFunction.moebius g : ℂ) * χ g * lam (b * p / g) * lam (D₂' / g) =
          (ArithmeticFunction.moebius g : ℂ) * χ g * lam (b / g) * lam (p * D₂' / g) +
          (ArithmeticFunction.moebius (p * g) : ℂ) * χ (p * g) * lam (b / (p * g)) *
            lam (p * D₂' / (p * g)) := by
        intro g hg
        have hg_pos : 1 ≤ g := Nat.pos_of_mem_divisors hg
        have hgG' : g ∣ G' := Nat.dvd_of_mem_divisors hg
        have hgb : g ∣ b := hgG'.trans (hG'_eq ▸ Nat.gcd_dvd_left b D₂')
        have hgD' : g ∣ D₂' := hgG'.trans (hG'_eq ▸ Nat.gcd_dvd_right b D₂')
        have hcop_pg : Nat.Coprime p g := hcop_pG'.coprime_dvd_right hgG'
        have hbg_pos : 1 ≤ b / g := by
          rcases hgb with ⟨k, hk⟩
          have : b / g = k := by rw [hk, Nat.mul_div_cancel_left _ (by omega)]
          rw [this]
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, mul_zero] at hk
          omega
        have hDg_pos : 1 ≤ D₂' / g := by
          rcases hgD' with ⟨k, hk⟩
          have : D₂' / g = k := by rw [hk, Nat.mul_div_cancel_left _ (by omega)]
          rw [this]
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, mul_zero] at hk
          omega
        have hp_dvd_bg : p ∣ b / g := by
          rcases hgb with ⟨k, hk⟩
          have hbg_eq : b / g = k := by rw [hk, Nat.mul_div_cancel_left _ (by omega)]
          rw [hbg_eq]
          rw [hk] at hpb
          exact hcop_pg.dvd_of_dvd_mul_left hpb
        have hbp_div : b * p / g = (b / g) * p := (Nat.div_mul_right_comm hgb p).symm
        have hD_div : p * D₂' / g = p * (D₂' / g) := by
          rw [mul_comm p D₂', ← Nat.div_mul_right_comm hgD' p, mul_comm]
        have hcop_pDg : Nat.Coprime p (D₂' / g) :=
          hcop_pD'.coprime_dvd_right (Nat.div_dvd_of_dvd hgD')
        have hlam_D : lam (p * D₂' / g) = lam p * lam (D₂' / g) := by
          rw [hD_div, hlam_coprime p (D₂' / g) hp.one_le hDg_pos hcop_pDg]
        have hlam_bp : lam (b * p / g) = lam (b / g) * lam p - χ p * lam (b / g / p) := by
          rw [hbp_div]
          exact hecke_mul_prime_of_dvd lam χ hχ1 hfull hbg_pos hp hp_dvd_bg
        have hdiv_bpg : b / (p * g) = b / g / p := by
          rw [mul_comm p g, Nat.div_div_eq_div_mul]
        have hdiv_Dpg : p * D₂' / (p * g) = D₂' / g :=
          Nat.mul_div_mul_left D₂' g hp.pos
        have hmoeb : (ArithmeticFunction.moebius (p * g) : ℂ) =
            -(ArithmeticFunction.moebius g : ℂ) := by
          have hm1 := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pg
          have hmp : ArithmeticFunction.moebius p = -1 := ArithmeticFunction.moebius_apply_prime hp
          rw [hm1, hmp]
          push_cast
          ring
        rw [hlam_bp, hlam_D, hdiv_bpg, hdiv_Dpg, hmoeb, hχ_mul p g hp.one_le hg_pos]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hdiv_split : G.divisors = G'.divisors ∪ G'.divisors.image (p * ·) := by
        rw [hG_eq, Nat.divisors_mul, hp.divisors]
        ext d
        simp only [Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
          Finset.mem_image]
        constructor
        · rintro ⟨a, ha, c, hc, rfl⟩
          rcases ha with rfl | rfl
          · exact Or.inl (by simpa using hc)
          · exact Or.inr ⟨c, hc, rfl⟩
        · rintro (hd | ⟨c, hc, rfl⟩)
          · exact ⟨1, Or.inl rfl, d, hd, one_mul d⟩
          · exact ⟨p, Or.inr rfl, c, hc, rfl⟩
      have hdisj : Disjoint G'.divisors (G'.divisors.image (p * ·)) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        rcases Finset.mem_image.mp hd2 with ⟨c, _, rfl⟩
        have hpd : p ∣ G' := (dvd_mul_right p c).trans (Nat.dvd_of_mem_divisors hd1)
        exact hp.ne_one (Nat.eq_one_of_dvd_one (hcop_pG'.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpd))
      rw [hdiv_split, Finset.sum_union hdisj]
      congr 1
      rw [Finset.sum_image]
      intro a _ c _ hac
      exact Nat.eq_of_mul_eq_mul_left hp.pos hac

end Conjectures.SieveParity.HeckeMobiusSplittingAndSquaringAux

theorem Conjectures.SieveParity.HeckeMobiusSplittingAndSquaring : (∀ (lam χ : ℕ → ℂ), lam 1 = 1 → χ 1 = 1 → (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → χ (a * b) = χ a * χ b) → (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → lam (a * b) = lam a * lam b) → (∀ p r : ℕ, p.Prime → lam (p ^ (r + 2)) = lam p * lam (p ^ (r + 1)) - χ p * lam (p ^ r)) → (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → lam m * lam n = ∑ d ∈ (Nat.gcd m n).divisors, χ d * lam (m * n / (d * d))) ∧ (∀ b D₂ : ℕ, 1 ≤ b → 1 ≤ D₂ → Squarefree D₂ → lam (b * D₂) = ∑ g ∈ (Nat.gcd b D₂).divisors, (ArithmeticFunction.moebius g : ℂ) * χ g * lam (b / g) * lam (D₂ / g))) := by
  intro lam χ hlam1 hχ1 hχ_mul hlam_coprime hrec
  have hfull := Conjectures.SieveParity.HeckeMobiusSplittingAndSquaringAux.hecke_full
    lam χ hlam1 hχ1 hχ_mul hlam_coprime hrec
  exact ⟨hfull, Conjectures.SieveParity.HeckeMobiusSplittingAndSquaringAux.mobius_splitting
    lam χ hχ1 hχ_mul hlam_coprime hfull⟩
