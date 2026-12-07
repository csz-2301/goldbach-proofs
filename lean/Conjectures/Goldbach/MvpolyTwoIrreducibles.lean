import Mathlib

namespace MvPolyTwoIrr

private lemma isPrimitive_of_isUnit_coeff {R : Type*} [CommRing R] {f : Polynomial R} {k : ℕ}
    (hu : IsUnit (f.coeff k)) : f.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
  exact isUnit_of_dvd_unit (hr k) hu

private noncomputable def evalAt {K : Type} [Field K] {k : ℕ} (i₀ : Fin k) (c : K) :
    MvPolynomial (Fin k) K →+* MvPolynomial (Fin k) K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => if i = i₀ then MvPolynomial.C c else MvPolynomial.X i)

private lemma evalAt_sub_dvd {K : Type} [Field K] {k : ℕ} (i₀ : Fin k) (c : K)
    (f : MvPolynomial (Fin k) K) :
    (MvPolynomial.X i₀ - MvPolynomial.C c) ∣ f - evalAt i₀ c f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [evalAt]
  | add f₁ f₂ h₁ h₂ =>
    have heq : f₁ + f₂ - evalAt i₀ c (f₁ + f₂) =
        (f₁ - evalAt i₀ c f₁) + (f₂ - evalAt i₀ c f₂) := by
      rw [map_add]; ring
    rw [heq]
    exact dvd_add h₁ h₂
  | mul_X f i hf =>
    by_cases hi : i = i₀
    · subst hi
      have heq : f * MvPolynomial.X i - evalAt i c (f * MvPolynomial.X i) =
          (f - evalAt i c f) * MvPolynomial.C c + f * (MvPolynomial.X i - MvPolynomial.C c) := by
        rw [map_mul]
        simp only [evalAt, MvPolynomial.eval₂Hom_X', ite_true]
        ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_left _ _)
    · have heq : f * MvPolynomial.X i - evalAt i₀ c (f * MvPolynomial.X i) =
          (f - evalAt i₀ c f) * MvPolynomial.X i := by
        rw [map_mul]
        simp only [evalAt, MvPolynomial.eval₂Hom_X', hi, ite_false]
        ring
      rw [heq]
      exact dvd_mul_of_dvd_left hf _

private lemma span_X_sub_C_eq_ker {K : Type} [Field K] {k : ℕ} (i₀ : Fin k) (c : K) :
    Ideal.span {MvPolynomial.X i₀ - MvPolynomial.C c} = RingHom.ker (evalAt i₀ c) := by
  ext f
  rw [Ideal.mem_span_singleton, RingHom.mem_ker]
  constructor
  · rintro ⟨t, rfl⟩
    rw [map_mul, map_sub]
    simp [evalAt]
  · intro hf
    have hd := evalAt_sub_dvd i₀ c f
    rwa [hf, sub_zero] at hd

private lemma span_X_sub_C_isPrime {K : Type} [Field K] {k : ℕ} (i₀ : Fin k) (c : K) :
    (Ideal.span {MvPolynomial.X i₀ - MvPolynomial.C c}).IsPrime := by
  rw [span_X_sub_C_eq_ker]
  exact RingHom.ker_isPrime (evalAt i₀ c)

private lemma X_sub_C_ne_zero {K : Type} [Field K] {k : ℕ} (i₀ : Fin k) (c : K) :
    (MvPolynomial.X i₀ - MvPolynomial.C c : MvPolynomial (Fin k) K) ≠ 0 := by
  intro h0
  have h1 := congrArg (evalAt i₀ (c + 1)) h0
  rw [map_sub, map_zero] at h1
  simp only [evalAt, MvPolynomial.eval₂Hom_X', ite_true, MvPolynomial.eval₂Hom_C,
    ← map_sub, add_sub_cancel_left] at h1
  simp at h1

private lemma not_sq_dvd_X_sub_C {K : Type} [Field K] {k : ℕ} (i₀ : Fin k) (c : K) :
    ¬ (MvPolynomial.X i₀ - MvPolynomial.C c) ^ 2 ∣ (MvPolynomial.X i₀ - MvPolynomial.C c) := by
  intro hd
  rcases hd with ⟨t, ht⟩
  have hne := X_sub_C_ne_zero (K := K) i₀ c
  have h1 : (1 : MvPolynomial (Fin k) K) = (MvPolynomial.X i₀ - MvPolynomial.C c) * t := by
    apply mul_left_cancel₀ hne
    calc
      (MvPolynomial.X i₀ - MvPolynomial.C c) * 1 = MvPolynomial.X i₀ - MvPolynomial.C c := mul_one _
      _ = (MvPolynomial.X i₀ - MvPolynomial.C c) ^ 2 * t := ht
      _ = (MvPolynomial.X i₀ - MvPolynomial.C c) * ((MvPolynomial.X i₀ - MvPolynomial.C c) * t) := by ring
  have h2 := congrArg (evalAt i₀ c) h1
  rw [map_one, map_mul, map_sub] at h2
  simp [evalAt] at h2

private lemma poly_over_mvpoly_two_irreducibles {K : Type} [Field K] {k : ℕ} (hk : 1 ≤ k)
    (f : Polynomial (MvPolynomial (Fin k) K)) :
    ∃ g h : Polynomial (MvPolynomial (Fin k) K), Irreducible g ∧ Irreducible h ∧ f = g + h := by
  let R := MvPolynomial (Fin k) K
  let i₀ : Fin k := ⟨0, by omega⟩
  let Y : R := MvPolynomial.X i₀
  have hY_eq : Y = MvPolynomial.X i₀ - MvPolynomial.C (0 : K) := by simp [Y]
  have hY1_eq : Y + 1 = MvPolynomial.X i₀ - MvPolynomial.C (-1 : K) := by
    simp [Y, sub_neg_eq_add]
  have hP_prime : (Ideal.span {Y}).IsPrime := by
    rw [hY_eq]; exact span_X_sub_C_isPrime i₀ 0
  have hQ_prime : (Ideal.span {Y + 1}).IsPrime := by
    rw [hY1_eq]; exact span_X_sub_C_isPrime i₀ (-1)
  let m : ℕ := f.natDegree + 1
  have hm : 1 ≤ m := by omega
  let b₀ : R := Y * (1 - 2 * Y) * (Y + 1) ^ 2 + (f.coeff 0 - (Y + 1)) * (2 * Y + 3) * Y ^ 2
  let c₀ : R := f.coeff 0 - b₀
  let b : ℕ → R := fun j =>
    if j = 0 then b₀
    else if j = m then 1
    else if j < m then (-Y) * f.coeff j
    else 0
  let c : ℕ → R := fun j =>
    if j = 0 then c₀
    else if j = m then -1
    else if j < m then (Y + 1) * f.coeff j
    else 0
  let g : Polynomial R := ∑ j ∈ Finset.range (m + 1), Polynomial.monomial j (b j)
  let h : Polynomial R := ∑ j ∈ Finset.range (m + 1), Polynomial.monomial j (c j)
  have hg_coeff : ∀ j : ℕ, g.coeff j = b j := by
    intro j
    dsimp only [g]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    by_cases hjm : j ≤ m
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl; simp [Polynomial.coeff_monomial, hl]
      · intro hj'; exact absurd (Finset.mem_range.mpr (by omega)) hj'
    · rw [Finset.sum_eq_zero]
      · dsimp only [b]
        have h1 : j ≠ 0 := by omega
        have h2 : j ≠ m := by omega
        have h3 : ¬ j < m := by omega
        simp [h1, h2, h3]
      · intro l hl
        have hllt : l < m + 1 := Finset.mem_range.mp hl
        have hne : l ≠ j := by omega
        simp [Polynomial.coeff_monomial, hne]
  have hh_coeff : ∀ j : ℕ, h.coeff j = c j := by
    intro j
    dsimp only [h]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    by_cases hjm : j ≤ m
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hl; simp [Polynomial.coeff_monomial, hl]
      · intro hj'; exact absurd (Finset.mem_range.mpr (by omega)) hj'
    · rw [Finset.sum_eq_zero]
      · dsimp only [c]
        have h1 : j ≠ 0 := by omega
        have h2 : j ≠ m := by omega
        have h3 : ¬ j < m := by omega
        simp [h1, h2, h3]
      · intro l hl
        have hllt : l < m + 1 := Finset.mem_range.mp hl
        have hne : l ≠ j := by omega
        simp [Polynomial.coeff_monomial, hne]
  have hg_natDeg : g.natDegree = m := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hg_coeff]; dsimp only [b]
      have h1 : j ≠ 0 := by omega
      have h2 : j ≠ m := by omega
      have h3 : ¬ j < m := by omega
      simp [h1, h2, h3]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hg_coeff]; dsimp only [b]
      have hm0 : m ≠ 0 := by omega
      simp [hm0]
  have hh_natDeg : h.natDegree = m := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [hh_coeff]; dsimp only [c]
      have h1 : j ≠ 0 := by omega
      have h2 : j ≠ m := by omega
      have h3 : ¬ j < m := by omega
      simp [h1, h2, h3]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hh_coeff]; dsimp only [c]
      have hm0 : m ≠ 0 := by omega
      simp [hm0]
  have hg0 : g ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hg_natDeg; omega
  have hh0 : h ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hh_natDeg; omega
  have hg_lead : g.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hg_natDeg, hg_coeff]; dsimp only [b]
    have hm0 : m ≠ 0 := by omega
    simp [hm0]
  have hh_lead : h.leadingCoeff = -1 := by
    rw [Polynomial.leadingCoeff, hh_natDeg, hh_coeff]; dsimp only [c]
    have hm0 : m ≠ 0 := by omega
    simp [hm0]
  have hbez : (1 - 2 * Y) * (Y + 1) ^ 2 + (2 * Y + 3) * Y ^ 2 = (1 : R) := by ring
  have hg_irr : Irreducible g := by
    apply Polynomial.irreducible_of_eisenstein_criterion hP_prime
    · rw [hg_lead, Ideal.mem_span_singleton]
      rintro ⟨t, ht⟩
      have h1 := congrArg (evalAt i₀ (0 : K)) ht
      rw [map_one, map_mul] at h1
      simp [Y, evalAt] at h1
    · intro j hj
      rw [Polynomial.degree_eq_natDegree hg0, hg_natDeg] at hj
      have hjlt : j < m := by exact_mod_cast hj
      rw [hg_coeff, Ideal.mem_span_singleton]
      dsimp only [b]
      by_cases hj0 : j = 0
      · simp only [hj0, ite_true]
        refine ⟨(1 - 2 * Y) * (Y + 1) ^ 2 + (f.coeff 0 - (Y + 1)) * (2 * Y + 3) * Y, ?_⟩
        dsimp only [b₀]; ring
      · have hjm : j ≠ m := by omega
        simp only [hj0, ite_false, hjm, hjlt, ite_true]
        exact ⟨-(f.coeff j), by ring⟩
    · rw [Polynomial.degree_eq_natDegree hg0, hg_natDeg]
      exact_mod_cast (show 0 < m by omega)
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hg_coeff]
      dsimp only [b]
      simp only [ite_true]
      intro hd
      have hdiff : Y ^ 2 ∣ b₀ - Y := by
        refine ⟨-Y * (2 * Y + 3) + (f.coeff 0 - (Y + 1)) * (2 * Y + 3), ?_⟩
        dsimp only [b₀]
        linear_combination Y * hbez
      have hY2_dvd_Y : Y ^ 2 ∣ Y := by
        have hsub := dvd_sub hd hdiff
        simpa using hsub
      rw [hY_eq] at hY2_dvd_Y
      exact not_sq_dvd_X_sub_C i₀ 0 hY2_dvd_Y
    · apply isPrimitive_of_isUnit_coeff (k := m)
      rw [hg_coeff m]; dsimp only [b]
      have hm0 : m ≠ 0 := by omega
      simp [hm0]
  have hh_irr : Irreducible h := by
    apply Polynomial.irreducible_of_eisenstein_criterion hQ_prime
    · rw [hh_lead, Ideal.mem_span_singleton]
      rintro ⟨t, ht⟩
      have h1 := congrArg (evalAt i₀ (-1 : K)) ht
      rw [map_neg, map_one, map_mul, map_add] at h1
      simp [Y, evalAt] at h1
    · intro j hj
      rw [Polynomial.degree_eq_natDegree hh0, hh_natDeg] at hj
      have hjlt : j < m := by exact_mod_cast hj
      rw [hh_coeff, Ideal.mem_span_singleton]
      dsimp only [c]
      by_cases hj0 : j = 0
      · simp only [hj0, ite_true]
        have hdiff : (Y + 1) ^ 2 ∣ c₀ - (Y + 1) := by
          refine ⟨(f.coeff 0 - (Y + 1)) * (1 - 2 * Y) - Y * (1 - 2 * Y), ?_⟩
          dsimp only [c₀, b₀]
          linear_combination (f.coeff 0 - (Y + 1)) * hbez
        have hq_sub : (Y + 1) ∣ c₀ - (Y + 1) := dvd_trans ⟨Y + 1, by ring⟩ hdiff
        have hadd := dvd_add hq_sub (dvd_refl (Y + 1))
        simpa using hadd
      · have hjm : j ≠ m := by omega
        simp only [hj0, ite_false, hjm, hjlt, ite_true]
        exact ⟨f.coeff j, by ring⟩
    · rw [Polynomial.degree_eq_natDegree hh0, hh_natDeg]
      exact_mod_cast (show 0 < m by omega)
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hh_coeff]
      dsimp only [c]
      simp only [ite_true]
      intro hd
      have hdiff : (Y + 1) ^ 2 ∣ c₀ - (Y + 1) := by
        refine ⟨(f.coeff 0 - (Y + 1)) * (1 - 2 * Y) - Y * (1 - 2 * Y), ?_⟩
        dsimp only [c₀, b₀]
        linear_combination (f.coeff 0 - (Y + 1)) * hbez
      have hQ2_dvd_Q : (Y + 1) ^ 2 ∣ (Y + 1) := by
        have hsub := dvd_sub hd hdiff
        simpa using hsub
      rw [hY1_eq] at hQ2_dvd_Q
      exact not_sq_dvd_X_sub_C i₀ (-1) hQ2_dvd_Q
    · apply isPrimitive_of_isUnit_coeff (k := m)
      rw [hh_coeff m]; dsimp only [c]
      have hm0 : m ≠ 0 := by omega
      simp [hm0, IsUnit.neg isUnit_one]
  refine ⟨g, h, hg_irr, hh_irr, ?_⟩
  apply Polynomial.ext
  intro j
  rw [Polynomial.coeff_add, hg_coeff, hh_coeff]
  dsimp only [b, c]
  by_cases hj0 : j = 0
  · simp [hj0, c₀]
  · by_cases hjm : j = m
    · have hm0 : m ≠ 0 := by omega
      simp only [hjm, hm0, ite_false, ite_true, add_neg_cancel]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (show f.natDegree < m by dsimp only [m]; omega)
    · by_cases hjlt : j < m
      · simp only [hj0, ite_false, hjm, hjlt, ite_true]
        ring
      · simp only [hj0, ite_false, hjm, hjlt, add_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (show f.natDegree < j by dsimp only [m] at hjlt; omega)

end MvPolyTwoIrr

theorem Conjectures.Goldbach.MvpolyTwoIrreducibles : (by
    classical
    exact ∀ (K : Type) [Field K] (n : ℕ), 2 ≤ n →
      ∀ H : MvPolynomial (Fin n) K,
        ∃ g h : MvPolynomial (Fin n) K, Irreducible g ∧ Irreducible h ∧ H = g + h) := by
  intro K _ n hn H
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  let e := MvPolynomial.finSuccEquiv K k
  obtain ⟨g, h, hg, hh, hsum⟩ := MvPolyTwoIrr.poly_over_mvpoly_two_irreducibles hk (e H)
  refine ⟨e.symm g, e.symm h, ?_, ?_, ?_⟩
  · exact (MulEquiv.irreducible_iff e.symm.toMulEquiv).mpr hg
  · exact (MulEquiv.irreducible_iff e.symm.toMulEquiv).mpr hh
  · rw [← map_add, ← hsum, AlgEquiv.symm_apply_apply]
