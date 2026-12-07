import Mathlib
import Conjectures.Goldbach.LiLiuMissErhSplitPairCubicIndicator
import Conjectures.Goldbach.GrhProgressionError

open scoped BigOperators ComplexConjugate

namespace LiLiuApAsympAux

private lemma grh_all_of_primitive
    (hGRH : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2)
    (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ)
    (hs0 : 0 < s.re) (hs1 : s.re < 1) (hzero : χ.LFunction s = 0) : s.re = 1 / 2 := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hs_ne1 : s ≠ 1 := by intro h; subst h; norm_num at hs1
  rw [← χ.changeLevel_primitiveCharacter,
    DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
      (Or.inr hs_ne1)] at hzero
  have hprod : ∏ p ∈ Q.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hnorm : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ < 1 := by
      calc ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖
          = ‖χ.primitiveCharacter p‖ * ‖(p : ℂ) ^ (-s)‖ := norm_mul _ _
        _ ≤ 1 * ‖(p : ℂ) ^ (-s)‖ :=
            mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (norm_nonneg _)
        _ = (p : ℝ) ^ (-s.re) := by
            rw [one_mul, Complex.norm_natCast_cpow_of_pos hp_prime.pos, Complex.neg_re]
        _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp_prime.one_lt) (by linarith)
    intro hz
    have hone : χ.primitiveCharacter p * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hz).symm
    rw [hone, norm_one] at hnorm
    exact lt_irrefl 1 hnorm
  have hprim0 : χ.primitiveCharacter.LFunction s = 0 :=
    (mul_eq_zero.mp hzero).resolve_right hprod
  exact hGRH χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive s hs0 hs1 hprim0

private lemma log_229_le_six : Real.log 229 ≤ 6 := by
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : (229 : ℝ) ≤ Real.exp 6 := by
    have hpow : (2.7 : ℝ) ^ 6 < Real.exp 1 ^ 6 := pow_lt_pow_left₀ h1 (by norm_num) (by decide)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr h2

private lemma one_le_log_two_q_X {Q X : ℕ} (hQ : 1 ≤ Q) (hX : 2 ≤ X) :
    1 ≤ Real.log (2 * (Q : ℝ) * (X : ℝ)) := by
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have h4 : (4 : ℝ) ≤ 2 * (Q : ℝ) * (X : ℝ) := by nlinarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog4 : (1 : ℝ) < Real.log 4 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    push_cast
    linarith
  exact hlog4.le.trans (Real.log_le_log (by norm_num) h4)

private lemma prime_powers_sum_le (Q X : ℕ) (hQ : 1 ≤ Q) (hX : 2 ≤ X) :
    ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ k.Prime),
      ArithmeticFunction.vonMangoldt k ≤
      6 * Real.sqrt (X : ℝ) * Real.log (2 * (Q : ℝ) * (X : ℝ)) ^ 2 := by
  classical
  let S := (Finset.range (X + 1)).filter (fun k => ¬ k.Prime ∧ ArithmeticFunction.vonMangoldt k ≠ 0)
  have hEq : ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ k.Prime),
      ArithmeticFunction.vonMangoldt k = ∑ k ∈ S, ArithmeticFunction.vonMangoldt k := by
    symm
    apply Finset.sum_subset
    · intro k hk
      simp only [S, Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hk.2.1⟩
    · intro k hk hnot
      simp only [S, Finset.mem_filter] at hk hnot
      push Not at hnot
      exact hnot hk.1 hk.2
  rw [hEq]
  let B := (Finset.range (Nat.sqrt X + 1) ×ˢ Finset.range (Nat.log 2 X + 1)).image
    (fun z : ℕ × ℕ => z.1 ^ z.2)
  have hsub : S ⊆ B := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_range] at hk
    have hk_le : k ≤ X := by omega
    have hpp : IsPrimePow k := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hk.2.2
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, e, hp, he_pos, rfl⟩ := hpp
    have he2 : 2 ≤ e := by
      by_contra hlt
      have he1 : e = 1 := by omega
      subst he1
      simp only [pow_one] at hk
      exact hk.2.1 hp
    have hp_le : p ≤ Nat.sqrt X := by
      rw [Nat.le_sqrt]
      have hsq : p * p ≤ p ^ e := by
        rw [← pow_two]
        exact Nat.pow_le_pow_right hp.pos he2
      omega
    have he_le : e ≤ Nat.log 2 X := by
      exact Nat.le_log_of_pow_le (by decide : 1 < 2)
        ((Nat.pow_le_pow_left hp.two_le e).trans hk_le)
    refine Finset.mem_image.mpr ⟨(p, e), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr (by omega)
  have hcard : S.card ≤ (Nat.sqrt X + 1) * (Nat.log 2 X + 1) := by
    calc S.card ≤ B.card := Finset.card_le_card hsub
      _ ≤ (Finset.range (Nat.sqrt X + 1) ×ˢ Finset.range (Nat.log 2 X + 1)).card :=
          Finset.card_image_le
      _ = (Nat.sqrt X + 1) * (Nat.log 2 X + 1) := by simp
  have hterm : ∀ k ∈ S, ArithmeticFunction.vonMangoldt k ≤ Real.log (X : ℝ) := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_range] at hk
    have hk_pos : 0 < k := by
      by_contra h0
      have : k = 0 := by omega
      subst this
      exact hk.2.2 (by simp)
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast hk_pos) (by exact_mod_cast (show k ≤ X by omega)))
  have hsum_le : ∑ k ∈ S, ArithmeticFunction.vonMangoldt k ≤ (S.card : ℝ) * Real.log (X : ℝ) := by
    calc ∑ k ∈ S, ArithmeticFunction.vonMangoldt k
        ≤ ∑ _k ∈ S, Real.log (X : ℝ) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) * Real.log (X : ℝ) := by simp
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hsqrt_le : (Nat.sqrt X : ℝ) + 1 ≤ 2 * Real.sqrt (X : ℝ) := by
    have h1 : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      rw [pow_two]
      exact_mod_cast Nat.sqrt_le X
    have h2 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hlogX_le : Real.log (X : ℝ) ≤ Real.log (2 * (Q : ℝ) * (X : ℝ)) :=
    Real.log_le_log hXpos (by nlinarith)
  have hlog1 : 1 ≤ Real.log (2 * (Q : ℝ) * (X : ℝ)) := one_le_log_two_q_X hQ hX
  have hnatlog : (Nat.log 2 X : ℝ) + 1 ≤ 3 * Real.log (2 * (Q : ℝ) * (X : ℝ)) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    have hlg := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlg
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hle : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by nlinarith
    linarith
  have hcardR : (S.card : ℝ) ≤ ((Nat.sqrt X : ℝ) + 1) * ((Nat.log 2 X : ℝ) + 1) := by
    exact_mod_cast hcard
  have hlogX_nonneg : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
  calc ∑ k ∈ S, ArithmeticFunction.vonMangoldt k
      ≤ (S.card : ℝ) * Real.log (X : ℝ) := hsum_le
    _ ≤ (((Nat.sqrt X : ℝ) + 1) * ((Nat.log 2 X : ℝ) + 1)) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right hcardR hlogX_nonneg
    _ ≤ ((2 * Real.sqrt (X : ℝ)) * (3 * Real.log (2 * (Q : ℝ) * (X : ℝ)))) *
          Real.log (2 * (Q : ℝ) * (X : ℝ)) := by
        apply mul_le_mul _ hlogX_le hlogX_nonneg (by positivity)
        exact mul_le_mul hsqrt_le hnatlog (by positivity) (by positivity)
    _ = 6 * Real.sqrt (X : ℝ) * Real.log (2 * (Q : ℝ) * (X : ℝ)) ^ 2 := by ring

private lemma thetaNo229_error
    {C : ℝ}
    (hpsi : ∀ Q b X : ℕ, 0 < Q → Nat.Coprime b Q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % Q = b % Q),
          ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Q.totient : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * Real.log (2 * (Q : ℝ) * (X : ℝ)) ^ 2)
    (Q b X : ℕ) (hQ : 1 ≤ Q) (hcop : b.Coprime Q) (hX : 2 ≤ X) :
    |(∑ p ∈ (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p % Q = b % Q), Real.log p) -
      (X : ℝ) / (Q.totient : ℝ)| ≤
      (C + 12) * Real.sqrt (X : ℝ) * Real.log (2 * (Q : ℝ) * (X : ℝ)) ^ 2 := by
  let A := (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p % Q = b % Q)
  let B := (Finset.range (X + 1)).filter (fun k => k % Q = b % Q)
  have hsub : A ⊆ B := by
    intro p hp
    simp only [A, B, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2.2.2⟩
  have hA_eq : ∑ p ∈ A, Real.log p = ∑ k ∈ A, ArithmeticFunction.vonMangoldt k := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2.1
    exact (ArithmeticFunction.vonMangoldt_apply_prime hp_prime).symm
  have hdiff_eq : (∑ k ∈ B, ArithmeticFunction.vonMangoldt k) - (∑ p ∈ A, Real.log p) =
      ∑ k ∈ B \ A, ArithmeticFunction.vonMangoldt k := by
    rw [hA_eq, ← Finset.sum_sdiff hsub]
    ring
  have hdiff_nonneg : 0 ≤ ∑ k ∈ B \ A, ArithmeticFunction.vonMangoldt k :=
    Finset.sum_nonneg fun k _ => ArithmeticFunction.vonMangoldt_nonneg
  have hdiff_sub : B \ A ⊆
      insert 229 ((Finset.range (X + 1)).filter (fun k => ¬ k.Prime)) := by
    intro k hk
    rw [Finset.mem_sdiff] at hk
    simp only [B, A, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hk
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    by_cases h229 : k = 229
    · exact Or.inl h229
    · right
      refine ⟨hk.1.1, fun hp => hk.2 ⟨⟨hp.two_le, by omega⟩, hp, h229, hk.1.2⟩⟩
  have hdiff_le : ∑ k ∈ B \ A, ArithmeticFunction.vonMangoldt k ≤
      12 * Real.sqrt (X : ℝ) * Real.log (2 * (Q : ℝ) * (X : ℝ)) ^ 2 := by
    have h1 : ∑ k ∈ B \ A, ArithmeticFunction.vonMangoldt k ≤
        ∑ k ∈ insert 229 ((Finset.range (X + 1)).filter (fun k => ¬ k.Prime)),
          ArithmeticFunction.vonMangoldt k :=
      Finset.sum_le_sum_of_subset_of_nonneg hdiff_sub
        (fun k _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have h2 : ∑ k ∈ insert 229 ((Finset.range (X + 1)).filter (fun k => ¬ k.Prime)),
        ArithmeticFunction.vonMangoldt k ≤
        ArithmeticFunction.vonMangoldt 229 +
          ∑ k ∈ (Finset.range (X + 1)).filter (fun k => ¬ k.Prime),
            ArithmeticFunction.vonMangoldt k := by
      by_cases hmem : 229 ∈ (Finset.range (X + 1)).filter (fun k => ¬ k.Prime)
      · rw [Finset.insert_eq_of_mem hmem]
        linarith [ArithmeticFunction.vonMangoldt_nonneg (n := 229)]
      · rw [Finset.sum_insert hmem]
    have h229 : ArithmeticFunction.vonMangoldt 229 ≤ 6 := by
      have hp229 : Nat.Prime 229 := by norm_num
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp229]
      exact log_229_le_six
    have hpp := prime_powers_sum_le Q X hQ hX
    have hlog1 : 1 ≤ Real.log (2 * (Q : ℝ) * (X : ℝ)) := one_le_log_two_q_X hQ hX
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ X by omega))
    have h6le : (6 : ℝ) ≤ 6 * Real.sqrt (X : ℝ) * Real.log (2 * (Q : ℝ) * (X : ℝ)) ^ 2 := by
      have hsq : 1 ≤ Real.log (2 * (Q : ℝ) * (X : ℝ)) ^ 2 := by nlinarith
      nlinarith
    linarith
  have hpsiB := hpsi Q b X (by omega) hcop hX
  have htri : |(∑ p ∈ A, Real.log p) - (X : ℝ) / (Q.totient : ℝ)| ≤
      |(∑ k ∈ B, ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Q.totient : ℝ)| +
      |(∑ k ∈ B, ArithmeticFunction.vonMangoldt k) - (∑ p ∈ A, Real.log p)| := by
    have : (∑ p ∈ A, Real.log p) - (X : ℝ) / (Q.totient : ℝ) =
        ((∑ k ∈ B, ArithmeticFunction.vonMangoldt k) - (X : ℝ) / (Q.totient : ℝ)) -
        ((∑ k ∈ B, ArithmeticFunction.vonMangoldt k) - (∑ p ∈ A, Real.log p)) := by ring
    rw [this]
    exact abs_sub _ _
  rw [hdiff_eq, abs_of_nonneg hdiff_nonneg] at htri
  linarith

private lemma card_dirichletChar_eq_totient (q : ℕ) [NeZero q] :
    (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one : IsUnit (1 : ZMod q)) 1
  have hinv : (1 : ZMod q)⁻¹ = 1 := by
    rw [← one_mul (1 : ZMod q)⁻¹, ZMod.mul_inv_of_unit 1 isUnit_one]
  simp only [hinv, map_one, mul_one, ite_true, Finset.sum_const, nsmul_eq_mul] at h
  exact_mod_cast h

private lemma twist_ap_bound
    {q a X : ℕ} [NeZero q] (ha : a < q) (hcop : a.Coprime q)
    (w : ℕ → ℝ) {E : ℝ} (_hE : 0 ≤ E)
    (hchar : ∀ χ : DirichletCharacter ℂ q,
      ‖∑ p ∈ (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229), (w p : ℂ) * χ p‖ ≤ E) :
    |∑ p ∈ (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p % q = a), w p| ≤ E := by
  let P := (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229)
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
  have hphi_pos : 0 < q.totient := Nat.totient_pos.mpr (NeZero.pos q)
  have hphi_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
  have horth : ∀ p : ℕ,
      (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ p) =
        if p % q = a then (q.totient : ℂ) else 0 := by
    intro p
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (p : ZMod q)]
    have hiff : ((a : ZMod q) = (p : ZMod q)) ↔ p % q = a := by
      rw [eq_comm, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha]
    simp only [hiff]
  have hsum_eq :
      ((∑ p ∈ (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p % q = a), w p : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        χ (a : ZMod q)⁻¹ * ∑ p ∈ P, (w p : ℂ) * χ p := by
    have hfilt : (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p % q = a) =
        P.filter (fun p => p % q = a) := by
      ext p; simp [P, and_assoc]
    rw [hfilt, Complex.ofReal_sum, Finset.sum_filter]
    have hrhs : ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * ∑ p ∈ P, (w p : ℂ) * χ p =
        ∑ p ∈ P, (w p : ℂ) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ p := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Finset.sum_congr rfl fun χ _ => ?_
      ring
    rw [hrhs]
    simp_rw [horth]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : p % q = a
    · rw [ite_eq_left hp, ite_eq_left hp]
      field_simp [hphi_ne]
    · rw [ite_eq_right hp, ite_eq_right hp]
      simp
  have hnorm : ‖((∑ p ∈ (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p % q = a), w p : ℝ) : ℂ)‖ ≤ E := by
    rw [hsum_eq, norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ‖∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * ∑ p ∈ P, (w p : ℂ) * χ p‖ ≤
        ∑ χ : DirichletCharacter ℂ q, ‖χ (a : ZMod q)⁻¹ * ∑ p ∈ P, (w p : ℂ) * χ p‖ :=
      norm_sum_le _ _
    have h2 : ∑ χ : DirichletCharacter ℂ q, ‖χ (a : ZMod q)⁻¹ * ∑ p ∈ P, (w p : ℂ) * χ p‖ ≤
        (q.totient : ℝ) * E := by
      calc ∑ χ : DirichletCharacter ℂ q, ‖χ (a : ZMod q)⁻¹ * ∑ p ∈ P, (w p : ℂ) * χ p‖
          ≤ ∑ _χ : DirichletCharacter ℂ q, E := by
            refine Finset.sum_le_sum fun χ _ => ?_
            rw [norm_mul]
            calc ‖χ (a : ZMod q)⁻¹‖ * ‖∑ p ∈ P, (w p : ℂ) * χ p‖
                ≤ 1 * E := mul_le_mul (DirichletCharacter.norm_le_one χ _) (hchar χ)
                    (norm_nonneg _) zero_le_one
              _ = E := one_mul E
        _ = ((Finset.univ : Finset (DirichletCharacter ℂ q)).card : ℝ) * E := by simp
        _ = (q.totient : ℝ) * E := by rw [card_dirichletChar_eq_totient q]
    have htot_pos : (0 : ℝ) < q.totient := by exact_mod_cast hphi_pos
    calc (q.totient : ℝ)⁻¹ * ‖∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * ∑ p ∈ P, (w p : ℂ) * χ p‖
        ≤ (q.totient : ℝ)⁻¹ * ((q.totient : ℝ) * E) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = E := by field_simp [htot_pos.ne']
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact hnorm

private lemma jacobiSym_sum_229_int :
    ∑ r ∈ Finset.Ico (1 : ℕ) 229, jacobiSym (r : ℤ) 229 = 0 := by
  have : Fact (Nat.Prime 229) := ⟨by norm_num⟩
  have h1 : ∑ r ∈ Finset.Ico (1 : ℕ) 229, jacobiSym (r : ℤ) 229 =
      ∑ r ∈ Finset.range 229, jacobiSym (r : ℤ) 229 := by
    have hsplit : ∑ r ∈ Finset.range 229, jacobiSym (r : ℤ) 229 =
        jacobiSym (0 : ℤ) 229 + ∑ r ∈ Finset.Ico (1 : ℕ) 229, jacobiSym (r : ℤ) 229 := by
      have hU : Finset.range 229 = insert 0 (Finset.Ico (1 : ℕ) 229) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hU, Finset.sum_insert (by simp), Nat.cast_zero]
    rw [hsplit, jacobiSym.zero_left (by decide : 1 < 229), zero_add]
  rw [h1]
  have h2 : ∑ r ∈ Finset.range 229, jacobiSym (r : ℤ) 229 =
      ∑ a : ZMod 229, quadraticChar (ZMod 229) a := by
    refine Finset.sum_bij (fun r _ => (r : ZMod 229)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro r₁ hr₁ r₂ hr₂ heq
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₁),
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hr₂)] at hv
    · intro a _
      exact ⟨a.val, Finset.mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩
    · intro r _
      rw [← jacobiSym.legendreSym.to_jacobiSym 229 (r : ℤ), legendreSym]
      simp
  rw [h2]
  exact quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; decide)

private lemma jacobiSym_sum_229_real :
    ∑ r ∈ Finset.Ico (1 : ℕ) 229, (jacobiSym (r : ℤ) 229 : ℝ) = 0 := by
  exact_mod_cast jacobiSym_sum_229_int

private lemma jacobiSym_abs_le_one (a : ℤ) (b : ℕ) : |(jacobiSym a b : ℝ)| ≤ 1 := by
  rcases jacobiSym.trichotomy a b with h | h | h <;> simp [h]

private lemma sqrt_log2_le_rpow_log4 {Q X : ℕ} (hQ : 1 ≤ Q) (hX : 2 ≤ X) :
    Real.sqrt (X : ℝ) * Real.log (2 * (Q : ℝ) * (X : ℝ)) ^ 2 ≤
      Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (Q : ℝ) * (X : ℝ)) ^ 4 := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hlog1 : 1 ≤ Real.log (2 * (Q : ℝ) * (X : ℝ)) := one_le_log_two_q_X hQ hX
  have hXr : 0 ≤ Real.rpow (X : ℝ) (3 / 4) := Real.rpow_nonneg (Nat.cast_nonneg X) _
  have h1 : Real.sqrt (X : ℝ) ≤ Real.rpow (X : ℝ) (3 / 4) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have h2 : Real.log (2 * (Q : ℝ) * (X : ℝ)) ^ 2 ≤ Real.log (2 * (Q : ℝ) * (X : ℝ)) ^ 4 := by
    have hsq : 1 ≤ Real.log (2 * (Q : ℝ) * (X : ℝ)) ^ 2 := by nlinarith
    nlinarith
  exact mul_le_mul h1 h2 (sq_nonneg _) hXr

end LiLiuApAsympAux


theorem Conjectures.Goldbach.LiLiuMissErhSplitPairApAsymptotic : (by
  classical
  exact
    let rootCount : ℕ → ℕ := fun p =>
      ((Finset.range p).filter (fun a => (a ^ 3 + 1) % p = (4 * a) % p)).card
    let normTwistError : Prop :=
      ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
        (X : ℕ), 2 ≤ X → (q : ℝ) ≤ (Real.log X) ^ 8 →
        ‖∑ p ∈ (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229),
          (↑(((rootCount p : ℝ) - 1) * Real.log p) : ℂ) * chi p‖ ≤
            C * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 4
    let grh : Prop :=
      ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
    let mainFactor : ℕ → ℕ → ℝ := fun q a =>
      if 229 ∣ q then (1 + (jacobiSym (a : ℤ) 229 : ℝ)) / 6 else 1 / 6
    normTwistError → grh →
      ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (q a X : ℕ), 1 ≤ q → a < q → a.Coprime q →
        2 ≤ X → (q : ℝ) ≤ (Real.log X) ^ 8 →
        |∑ p ∈ (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p % q = a ∧ rootCount p = 3),
            Real.log p - mainFactor q a * (X : ℝ) / (q.totient : ℝ)| ≤
          C₁ * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 4) := by
  classical
  dsimp only
  rintro ⟨C_nt, hC_nt, hNT⟩ hGRH
  have hGRH_all := LiLiuApAsympAux.grh_all_of_primitive hGRH
  obtain ⟨C_grh, hC_grh, hPsi⟩ := Conjectures.Goldbach.GrhProgressionError hGRH_all
  have hCubic := (Conjectures.Goldbach.LiLiuMissErhSplitPairCubicIndicator).2
  let C_tot : ℝ := C_nt + 2000 * (C_grh + 12)
  refine ⟨C_tot, by positivity, ?_⟩
  intro q a X hq ha hcop hX hqlog
  have : NeZero q := ⟨by omega⟩
  let S := (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p % q = a)
  let rootCount : ℕ → ℕ := fun p =>
    ((Finset.range p).filter (fun b => (b ^ 3 + 1) % p = (4 * b) % p)).card
  let E : ℝ := Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 4
  have hXr_nn : 0 ≤ Real.rpow (X : ℝ) (3 / 4) := Real.rpow_nonneg (Nat.cast_nonneg X) _
  have hE_nn : 0 ≤ E := mul_nonneg hXr_nn (by positivity)
  have hdecomp :
      ∑ p ∈ (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p % q = a ∧ rootCount p = 3),
        Real.log p =
      (1 / 6 : ℝ) * (∑ p ∈ S, Real.log p) +
      (1 / 3 : ℝ) * (∑ p ∈ S, ((rootCount p : ℝ) - 1) * Real.log p) +
      (1 / 6 : ℝ) * (∑ p ∈ S, (jacobiSym (p : ℤ) 229 : ℝ) * Real.log p) := by
    have hfilt : (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p % q = a ∧ rootCount p = 3) =
        S.filter (fun p => rootCount p = 3) := by
      ext p; simp [S, and_assoc]
    rw [hfilt, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_mem := Finset.mem_filter.mp hp
    have hind := (hCubic p hp_mem.2.1 hp_mem.2.2.1).2
    have hterm : (if rootCount p = 3 then Real.log p else 0) =
        (if rootCount p = 3 then (1 : ℝ) else 0) * Real.log p := by split_ifs <;> ring
    rw [hterm, hind]
    ring
  have hB : |∑ p ∈ S, ((rootCount p : ℝ) - 1) * Real.log p| ≤ C_nt * E := by
    have hCE_nn : 0 ≤ C_nt * E := mul_nonneg hC_nt.le hE_nn
    refine LiLiuApAsympAux.twist_ap_bound ha hcop
      (fun p => ((rootCount p : ℝ) - 1) * Real.log p) hCE_nn fun χ => ?_
    simpa only [E, mul_assoc] using hNT q χ X hX hqlog
  have hA : |(∑ p ∈ S, Real.log p) - (X : ℝ) / (q.totient : ℝ)| ≤
      (C_grh + 12) * Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 := by
    have hS_eq : S = (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p % q = a % q) := by
      ext p; simp [S, Nat.mod_eq_of_lt ha]
    rw [hS_eq]
    exact LiLiuApAsympAux.thetaNo229_error hPsi q a X hq hcop hX
  have hscale : Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 ≤ E :=
    LiLiuApAsympAux.sqrt_log2_le_rpow_log4 hq hX
  have hA' : |(∑ p ∈ S, Real.log p) - (X : ℝ) / (q.totient : ℝ)| ≤ (C_grh + 12) * E := by
    have h1 := mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ C_grh + 12)
    rw [mul_assoc] at hA
    exact hA.trans h1
  rw [hdecomp]
  change _ ≤ C_tot * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 4
  rw [mul_assoc]
  change _ ≤ C_tot * E
  by_cases hdvd : 229 ∣ q
  · rw [ite_eq_left hdvd]
    have hC_const : ∑ p ∈ S, (jacobiSym (p : ℤ) 229 : ℝ) * Real.log p =
        (jacobiSym (a : ℤ) 229 : ℝ) * ∑ p ∈ S, Real.log p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hmod : p % q = a := (Finset.mem_filter.mp hp).2.2.2
      have hmod229 : p % 229 = a % 229 := by
        rw [← Nat.mod_mod_of_dvd p hdvd, hmod]
      have hj : jacobiSym (p : ℤ) 229 = jacobiSym (a : ℤ) 229 :=
        jacobiSym.mod_left' (by exact_mod_cast hmod229)
      rw [hj]
    rw [hC_const]
    have hrew :
        (1 / 6 : ℝ) * (∑ p ∈ S, Real.log p) +
        (1 / 3 : ℝ) * (∑ p ∈ S, ((rootCount p : ℝ) - 1) * Real.log p) +
        (1 / 6 : ℝ) * ((jacobiSym (a : ℤ) 229 : ℝ) * ∑ p ∈ S, Real.log p) -
        (1 + (jacobiSym (a : ℤ) 229 : ℝ)) / 6 * (X : ℝ) / (q.totient : ℝ) =
        ((1 + (jacobiSym (a : ℤ) 229 : ℝ)) / 6) *
          ((∑ p ∈ S, Real.log p) - (X : ℝ) / (q.totient : ℝ)) +
        (1 / 3 : ℝ) * (∑ p ∈ S, ((rootCount p : ℝ) - 1) * Real.log p) := by ring
    rw [hrew]
    have hmf : |(1 + (jacobiSym (a : ℤ) 229 : ℝ)) / 6| ≤ 1 := by
      have hj := LiLiuApAsympAux.jacobiSym_abs_le_one (a : ℤ) 229
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have : |1 + (jacobiSym (a : ℤ) 229 : ℝ)| ≤ 2 := by
        calc |1 + (jacobiSym (a : ℤ) 229 : ℝ)|
            ≤ |1| + |(jacobiSym (a : ℤ) 229 : ℝ)| := abs_add_le _ _
          _ ≤ 1 + 1 := by norm_num; linarith
          _ = 2 := by norm_num
      linarith
    have htri := abs_add_le
      (((1 + (jacobiSym (a : ℤ) 229 : ℝ)) / 6) * ((∑ p ∈ S, Real.log p) - (X : ℝ) / (q.totient : ℝ)))
      ((1 / 3 : ℝ) * (∑ p ∈ S, ((rootCount p : ℝ) - 1) * Real.log p))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at htri
    have h1 : |(1 + (jacobiSym (a : ℤ) 229 : ℝ)) / 6| *
        |(∑ p ∈ S, Real.log p) - (X : ℝ) / (q.totient : ℝ)| ≤ (C_grh + 12) * E := by
      calc |(1 + (jacobiSym (a : ℤ) 229 : ℝ)) / 6| *
            |(∑ p ∈ S, Real.log p) - (X : ℝ) / (q.totient : ℝ)|
          ≤ 1 * ((C_grh + 12) * E) := mul_le_mul hmf hA' (abs_nonneg _) zero_le_one
        _ = (C_grh + 12) * E := one_mul _
    have hCtot : (C_grh + 12) * E + (1 / 3 : ℝ) * (C_nt * E) ≤ C_tot * E := by
      dsimp [C_tot]; nlinarith [hE_nn, hC_nt, hC_grh]
    linarith
  · rw [ite_eq_right hdvd]
    have hp229 : Nat.Prime 229 := by norm_num
    have hcop229 : q.Coprime 229 := (hp229.coprime_iff_not_dvd.mpr hdvd).symm
    let Q := q * 229
    have hQ : 1 ≤ Q := by dsimp [Q]; omega
    let bOf : ℕ → ℕ := fun r => (Nat.chineseRemainder hcop229 a r).val
    have hb_q : ∀ r : ℕ, bOf r % q = a := fun r => by
      have h := (Nat.chineseRemainder hcop229 a r).property.1
      change bOf r % q = a % q at h
      rwa [Nat.mod_eq_of_lt ha] at h
    have hb_229 : ∀ r ∈ Finset.Ico (1 : ℕ) 229, bOf r % 229 = r := fun r hr => by
      have h := (Nat.chineseRemainder hcop229 a r).property.2
      change bOf r % 229 = r % 229 at h
      rwa [Nat.mod_eq_of_lt (Finset.mem_Ico.mp hr).2] at h
    have hb_cop : ∀ r ∈ Finset.Ico (1 : ℕ) 229, (bOf r).Coprime Q := fun r hr => by
      have hrc : r.Coprime 229 := by
        refine (hp229.coprime_iff_not_dvd.mpr ?_).symm
        intro hd
        have hpos : 0 < r := (Finset.mem_Ico.mp hr).1
        have hle := Nat.le_of_dvd hpos hd
        have hlt := (Finset.mem_Ico.mp hr).2
        omega
      have hc1 : (bOf r).Coprime q := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hb_q r]
        exact hcop.gcd_eq_one
      have hc2 : (bOf r).Coprime 229 := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hb_229 r hr]
        exact hrc.gcd_eq_one
      exact hc1.mul_right hc2
    have hpart : ∑ p ∈ S, (jacobiSym (p : ℤ) 229 : ℝ) * Real.log p =
        ∑ r ∈ Finset.Ico (1 : ℕ) 229, (jacobiSym (r : ℤ) 229 : ℝ) *
          ∑ p ∈ (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p % Q = bOf r % Q),
            Real.log p := by
      have hmap : ∀ p ∈ S, p % 229 ∈ Finset.Ico (1 : ℕ) 229 := by
        intro p hp
        have hp_mem := Finset.mem_filter.mp hp
        have hndvd : ¬ 229 ∣ p := fun hd =>
          hp_mem.2.2.1 ((Nat.prime_dvd_prime_iff_eq hp229 hp_mem.2.1).mp hd).symm
        have hne0 : p % 229 ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
        exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hne0, Nat.mod_lt p (by decide)⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hfib : S.filter (fun p => p % 229 = r) =
          (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p % Q = bOf r % Q) := by
        ext p
        simp only [S, Finset.mem_filter, and_assoc]
        refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
        have hiff := (Nat.modEq_and_modEq_iff_modEq_mul hcop229 (a := p) (b := bOf r)).symm
        change p % Q = bOf r % Q ↔ p % q = bOf r % q ∧ p % 229 = bOf r % 229 at hiff
        rw [hb_q r, hb_229 r hr] at hiff
        exact hiff.symm
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hmodQ : p % Q = bOf r % Q := (Finset.mem_filter.mp hp).2.2.2
      have hmod229 : p % 229 = r := by
        have h := ((Nat.modEq_and_modEq_iff_modEq_mul hcop229 (a := p) (b := bOf r)).mpr hmodQ).2
        change p % 229 = bOf r % 229 at h
        rwa [hb_229 r hr] at h
      have hj : jacobiSym (p : ℤ) 229 = jacobiSym (r : ℤ) 229 := by
        have hrlt : r < 229 := (Finset.mem_Ico.mp hr).2
        exact jacobiSym.mod_left' (by exact_mod_cast (hmod229.trans (Nat.mod_eq_of_lt hrlt).symm))
      rw [hj]
    have hlogQ : Real.log (2 * (Q : ℝ) * (X : ℝ)) ≤ 7 * Real.log (2 * (q : ℝ) * (X : ℝ)) := by
      have h1 : 2 * (Q : ℝ) * (X : ℝ) = 229 * (2 * (q : ℝ) * (X : ℝ)) := by
        dsimp [Q]; push_cast; ring
      have hpos : 0 < 2 * (q : ℝ) * (X : ℝ) := by positivity
      rw [h1, Real.log_mul (by norm_num) hpos.ne']
      linarith [LiLiuApAsympAux.log_229_le_six, LiLiuApAsympAux.one_le_log_two_q_X hq hX]
    have hC_bound : |∑ p ∈ S, (jacobiSym (p : ℤ) 229 : ℝ) * Real.log p| ≤
        228 * 49 * (C_grh + 12) * E := by
      rw [hpart]
      have hzero : ∑ r ∈ Finset.Ico (1 : ℕ) 229,
          (jacobiSym (r : ℤ) 229 : ℝ) * ((X : ℝ) / (Q.totient : ℝ)) = 0 := by
        rw [← Finset.sum_mul, LiLiuApAsympAux.jacobiSym_sum_229_real, zero_mul]
      have hsub_main :
          (∑ r ∈ Finset.Ico (1 : ℕ) 229, (jacobiSym (r : ℤ) 229 : ℝ) *
            ∑ p ∈ (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p % Q = bOf r % Q),
              Real.log p) =
          ∑ r ∈ Finset.Ico (1 : ℕ) 229, (jacobiSym (r : ℤ) 229 : ℝ) *
            ((∑ p ∈ (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p % Q = bOf r % Q),
              Real.log p) - (X : ℝ) / (Q.totient : ℝ)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hzero, sub_zero]
      rw [hsub_main]
      calc |∑ r ∈ Finset.Ico (1 : ℕ) 229, (jacobiSym (r : ℤ) 229 : ℝ) *
            ((∑ p ∈ (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p % Q = bOf r % Q),
              Real.log p) - (X : ℝ) / (Q.totient : ℝ))|
          ≤ ∑ r ∈ Finset.Ico (1 : ℕ) 229, |(jacobiSym (r : ℤ) 229 : ℝ) *
            ((∑ p ∈ (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p % Q = bOf r % Q),
              Real.log p) - (X : ℝ) / (Q.totient : ℝ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.Ico (1 : ℕ) 229, (49 * (C_grh + 12) * E) := by
            refine Finset.sum_le_sum fun r hr => ?_
            rw [abs_mul]
            have herr := LiLiuApAsympAux.thetaNo229_error hPsi Q (bOf r) X hQ (hb_cop r hr) hX
            have hlog_nn : 0 ≤ Real.log (2 * (Q : ℝ) * (X : ℝ)) :=
              (LiLiuApAsympAux.one_le_log_two_q_X hQ hX).trans' zero_le_one
            have hsq : Real.log (2 * (Q : ℝ) * (X : ℝ)) ^ 2 ≤
                49 * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2 := by nlinarith only [hlogQ, hlog_nn]
            have herr2 :
                |(∑ p ∈ (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p % Q = bOf r % Q),
                  Real.log p) - (X : ℝ) / (Q.totient : ℝ)| ≤ 49 * (C_grh + 12) * E := by
              have hm1 : (C_grh + 12) * Real.sqrt (X : ℝ) * Real.log (2 * (Q : ℝ) * (X : ℝ)) ^ 2 ≤
                  (C_grh + 12) * Real.sqrt (X : ℝ) * (49 * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
              have hm2 := mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ 49 * (C_grh + 12))
              have heq1 : (C_grh + 12) * Real.sqrt (X : ℝ) * (49 * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2) =
                  49 * (C_grh + 12) * (Real.sqrt (X : ℝ) * Real.log (2 * (q : ℝ) * (X : ℝ)) ^ 2) := by ring
              linarith
            calc |(jacobiSym (r : ℤ) 229 : ℝ)| *
                  |(∑ p ∈ (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229 ∧ p % Q = bOf r % Q),
                    Real.log p) - (X : ℝ) / (Q.totient : ℝ)|
                ≤ 1 * (49 * (C_grh + 12) * E) :=
                  mul_le_mul (LiLiuApAsympAux.jacobiSym_abs_le_one (r : ℤ) 229) herr2
                    (abs_nonneg _) zero_le_one
              _ = 49 * (C_grh + 12) * E := one_mul _
        _ = 228 * 49 * (C_grh + 12) * E := by
            simp only [Finset.sum_const, Nat.card_Ico, show 229 - 1 = 228 by decide, nsmul_eq_mul]
            push_cast
            ring
    have hrew :
        (1 / 6 : ℝ) * (∑ p ∈ S, Real.log p) +
        (1 / 3 : ℝ) * (∑ p ∈ S, ((rootCount p : ℝ) - 1) * Real.log p) +
        (1 / 6 : ℝ) * (∑ p ∈ S, (jacobiSym (p : ℤ) 229 : ℝ) * Real.log p) -
        1 / 6 * (X : ℝ) / (q.totient : ℝ) =
        (1 / 6 : ℝ) * ((∑ p ∈ S, Real.log p) - (X : ℝ) / (q.totient : ℝ)) +
        ((1 / 3 : ℝ) * (∑ p ∈ S, ((rootCount p : ℝ) - 1) * Real.log p) +
         (1 / 6 : ℝ) * (∑ p ∈ S, (jacobiSym (p : ℤ) 229 : ℝ) * Real.log p)) := by ring
    rw [hrew]
    have ht1 := abs_add_le
      ((1 / 6 : ℝ) * ((∑ p ∈ S, Real.log p) - (X : ℝ) / (q.totient : ℝ)))
      ((1 / 3 : ℝ) * (∑ p ∈ S, ((rootCount p : ℝ) - 1) * Real.log p) +
       (1 / 6 : ℝ) * (∑ p ∈ S, (jacobiSym (p : ℤ) 229 : ℝ) * Real.log p))
    have ht2 := abs_add_le
      ((1 / 3 : ℝ) * (∑ p ∈ S, ((rootCount p : ℝ) - 1) * Real.log p))
      ((1 / 6 : ℝ) * (∑ p ∈ S, (jacobiSym (p : ℤ) 229 : ℝ) * Real.log p))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)] at ht1
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)] at ht2
    dsimp [C_tot]
    nlinarith only [ht1, ht2, hA', hB, hC_bound, hE_nn, hC_nt, hC_grh]
