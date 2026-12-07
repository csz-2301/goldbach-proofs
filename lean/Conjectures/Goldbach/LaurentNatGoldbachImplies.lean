import Mathlib

namespace LaurentNatGoldbachImpliesProof

open LaurentPolynomial

private def wt (f : LaurentPolynomial ℕ) : ℕ :=
  Finsupp.sum f.coeff (fun _ c => c)

private lemma wt_eq_sum (f : LaurentPolynomial ℕ) :
    wt f = ∑ k ∈ f.coeff.support, f.coeff k := rfl

private lemma wt_zero : wt 0 = 0 := by
  simp [wt]

private lemma wt_C_mul_T (n : ℤ) (a : ℕ) :
    wt (LaurentPolynomial.C a * LaurentPolynomial.T n) = a := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  change Finsupp.sum (Finsupp.single n a) (fun _ c => c) = a
  exact Finsupp.sum_single_index rfl

private lemma wt_one : wt 1 = 1 := by
  have h1 : (1 : LaurentPolynomial ℕ) = LaurentPolynomial.C 1 * LaurentPolynomial.T 0 := by
    simp [LaurentPolynomial.T_zero]
  rw [h1]
  exact wt_C_mul_T 0 1

private lemma wt_add (f g : LaurentPolynomial ℕ) : wt (f + g) = wt f + wt g := by
  change Finsupp.sum (f.coeff + g.coeff) (fun _ c => c) =
    Finsupp.sum f.coeff (fun _ c => c) + Finsupp.sum g.coeff (fun _ c => c)
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma wt_mul (f g : LaurentPolynomial ℕ) : wt (f * g) = wt f * wt g := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul, wt_add, wt_add, hp, hq, add_mul]
  | C_mul_T m a =>
    induction g using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      rw [mul_add, wt_add, wt_add, hp, hq, mul_add]
    | C_mul_T n b =>
      have hmul : (C a * T m) * (C b * T n) = C (a * b) * T (m + n) := by
        rw [map_mul, T_add]
        ring
      rw [hmul, wt_C_mul_T, wt_C_mul_T, wt_C_mul_T]

private lemma isUnit_of_wt_eq_one (f : LaurentPolynomial ℕ) (h : wt f = 1) : IsUnit f := by
  have hne : f.coeff.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [wt_eq_sum, hempty, Finset.sum_empty] at h
    omega
  have hcard_le : f.coeff.support.card ≤ 1 := by
    calc
      f.coeff.support.card = ∑ _k ∈ f.coeff.support, 1 := by simp
      _ ≤ ∑ k ∈ f.coeff.support, f.coeff k := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hpos : f.coeff k ≠ 0 := Finsupp.mem_support_iff.mp hk
        omega
      _ = 1 := h
  have hcard_eq : f.coeff.support.card = 1 := by
    have hpos : 0 < f.coeff.support.card := Finset.Nonempty.card_pos hne
    omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard_eq
  have hfk : f.coeff k = 1 := by
    rw [wt_eq_sum, hk, Finset.sum_singleton] at h
    exact h
  have hf_eq : f = LaurentPolynomial.T k := by
    ext j
    rw [LaurentPolynomial.T_apply]
    by_cases hjk : k = j
    · subst hjk
      simp [hfk]
    · simp only [hjk, ↓reduceIte]
      have hnot : j ∉ f.coeff.support := by
        rw [hk]
        simp [Ne.symm hjk]
      exact Finsupp.notMem_support_iff.mp hnot
  rw [hf_eq]
  exact LaurentPolynomial.isUnit_T k

private lemma not_isUnit_of_one_lt_wt (f : LaurentPolynomial ℕ) (h : 1 < wt f) : ¬ IsUnit f := by
  intro hu
  rcases hu with ⟨U, hU⟩
  have hmul : wt f * wt (U⁻¹ : (LaurentPolynomial ℕ)ˣ) = 1 := by
    rw [← wt_mul, ← hU]
    have : (U : LaurentPolynomial ℕ) * (U⁻¹ : (LaurentPolynomial ℕ)ˣ) = 1 := Units.mul_inv U
    rw [this, wt_one]
  have hle : wt f ≤ 1 := by
    have hpos : 0 < wt (U⁻¹ : (LaurentPolynomial ℕ)ˣ) := by
      by_contra h0
      have hz : wt (U⁻¹ : (LaurentPolynomial ℕ)ˣ) = 0 := by omega
      rw [hz, mul_zero] at hmul
      omega
    nlinarith
  omega

private lemma irreducible_of_prime_wt (f : LaurentPolynomial ℕ) (hp : Nat.Prime (wt f)) :
    Irreducible f := by
  refine ⟨not_isUnit_of_one_lt_wt f hp.one_lt, fun a b hab => ?_⟩
  have hmul : wt a * wt b = wt f := by
    rw [← wt_mul, ← hab]
  rcases hp.eq_one_or_self_of_dvd (wt a) ⟨wt b, hmul.symm⟩ with ha | ha
  · exact Or.inl (isUnit_of_wt_eq_one a ha)
  · have hb : wt b = 1 := by
      have hpos : 0 < wt f := hp.pos
      rw [ha] at hmul
      nlinarith
    exact Or.inr (isUnit_of_wt_eq_one b hb)

private lemma exists_split_of_wt_eq_add (f : LaurentPolynomial ℕ) :
    ∀ p q : ℕ, wt f = p + q →
      ∃ g h : LaurentPolynomial ℕ, f = g + h ∧ wt g = p ∧ wt h = q := by
  induction f using LaurentPolynomial.induction_on' with
  | add f1 f2 ih1 ih2 =>
    intro p q hsum
    rw [wt_add] at hsum
    by_cases hle : wt f1 ≤ p
    · obtain ⟨g2, h2, hf2, hwg2, hwh2⟩ := ih2 (p - wt f1) q (by omega)
      refine ⟨f1 + g2, h2, ?_, ?_, hwh2⟩
      · rw [hf2, add_assoc]
      · rw [wt_add, hwg2]
        omega
    · obtain ⟨g1, h1, hf1, hwg1, hwh1⟩ := ih1 p (wt f1 - p) (by omega)
      refine ⟨g1, h1 + f2, ?_, hwg1, ?_⟩
      · rw [hf1, add_assoc]
      · rw [wt_add, hwh1]
        omega
  | C_mul_T n a =>
    intro p q hsum
    rw [wt_C_mul_T] at hsum
    refine ⟨C p * T n, C q * T n, ?_, wt_C_mul_T n p, wt_C_mul_T n q⟩
    rw [hsum, map_add, add_mul]

end LaurentNatGoldbachImpliesProof

theorem Conjectures.Goldbach.LaurentNatGoldbachImplies : (by
    classical
    exact (∀ m : ℕ, 4 ≤ m → Even m → ∃ p q : ℕ, Prime p ∧ Prime q ∧ m = p + q) →
      ∀ (f : LaurentPolynomial ℕ),
        2 < Finsupp.sum f.coeff (fun _ c => c) ∧
          Even (Finsupp.sum f.coeff (fun _ c => c)) →
        ∃ g h : LaurentPolynomial ℕ, Irreducible g ∧ Irreducible h ∧ f = g + h) := by
  classical
  intro hGB f ⟨hgt2, heven⟩
  have hge4 : 4 ≤ LaurentNatGoldbachImpliesProof.wt f := by
    obtain ⟨t, ht⟩ := heven
    change 4 ≤ Finsupp.sum f.coeff (fun _ c => c)
    omega
  obtain ⟨p, q, hp, hq, hsum⟩ := hGB (LaurentNatGoldbachImpliesProof.wt f) hge4 heven
  obtain ⟨g, h, hfg, hwg, hwh⟩ :=
    LaurentNatGoldbachImpliesProof.exists_split_of_wt_eq_add f p q hsum
  refine ⟨g, h, ?_, ?_, hfg⟩
  · apply LaurentNatGoldbachImpliesProof.irreducible_of_prime_wt
    rw [hwg]
    exact Nat.prime_iff.mpr hp
  · apply LaurentNatGoldbachImpliesProof.irreducible_of_prime_wt
    rw [hwh]
    exact Nat.prime_iff.mpr hq
