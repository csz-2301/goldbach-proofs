import Mathlib
import Conjectures.SieveParity.Z9UnconditionalType1Clearance.DivisorMoments
import Conjectures.SieveParity.Z9UnconditionalType1Clearance.OmittedEulerSW

/-!
Box truncation bounds (`A_D^4`, `rowMean`, high-`tau(m)`, high-`tau(r)`),
exact `(a, b, t, r')` non-coprime stratification, primitive character expansion,
and pointwise small-conductor (`q <= Q0`) clearance for `Z9UnconditionalType1Clearance`.
-/

namespace Z9Stratification

open Complex Real
open scoped BigOperators
open Z9DivisorMoments Z9OmittedEulerSW

noncomputable def A_D (D N : ℕ) (c : ℕ → ℝ) (m n : ℕ) : ℝ :=
  ∑ r ∈ (Finset.Icc 1 D).filter (fun r => r ∣ (N - m * n)), c r

noncomputable def primSet (q : ℕ) [NeZero q] : Finset (DirichletCharacter ℂ q) := by
  classical
  exact (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (·.IsPrimitive)

lemma mem_primSet {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} :
    χ ∈ primSet q ↔ χ.IsPrimitive := by
  classical
  simp [primSet]

private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

lemma moebius_real_sq_le_one (n : ℕ) : (ArithmeticFunction.moebius n : ℝ) ^ 2 ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]

lemma card_dirichletCharacter (l : ℕ) [NeZero l] :
    Fintype.card (DirichletCharacter ℂ l) = Nat.totient l := by
  have h1 := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one : IsUnit (1 : ZMod l)) 1
  simp only [ZMod.inv_one, map_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ite_true] at h1
  exact_mod_cast h1

lemma primSet_card_le (l : ℕ) [NeZero l] : (primSet l).card ≤ Nat.totient l := by
  have h1 : (primSet l).card ≤ Fintype.card (DirichletCharacter ℂ l) := Finset.card_le_univ _
  rwa [card_dirichletCharacter l] at h1

lemma sum_all_eq_sum_divisors_prim {r' : ℕ} [NeZero r'] {α : Type*} [AddCommMonoid α]
    (F : DirichletCharacter ℂ r' → α) :
    (∑ ψ : DirichletCharacter ℂ r', F ψ) =
      ∑ q ∈ r'.divisors,
        if hq : q ∣ r' then
          letI : NeZero q := ⟨(Nat.pos_of_dvd_of_pos hq (Nat.pos_of_ne_zero (NeZero.ne r'))).ne'⟩
          ∑ χ ∈ primSet q, F (DirichletCharacter.changeLevel hq χ)
        else 0 := by
  classical
  have hmaps : ∀ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r')), ψ.conductor ∈ r'.divisors := by
    intro ψ _
    exact Nat.mem_divisors.mpr ⟨ψ.conductor_dvd_level, NeZero.ne r'⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun q hq_mem => ?_
  have hq : q ∣ r' := Nat.dvd_of_mem_divisors hq_mem
  have hq_pos : 0 < q := Nat.pos_of_mem_divisors hq_mem
  let : NeZero q := ⟨hq_pos.ne'⟩
  rw [dif_pos hq]
  symm
  refine Finset.sum_bij (fun χ _ => DirichletCharacter.changeLevel hq χ) ?_ ?_ ?_ ?_
  · intro χ hχ
    rw [mem_primSet] at hχ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [DirichletCharacter.conductor_changeLevel χ hq]
    exact hχ
  · intro χ₁ _ χ₂ _ heq
    exact DirichletCharacter.changeLevel_injective hq heq
  · intro ψ hψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ
    refine ⟨DirichletCharacter.changeLevel (dvd_of_eq hψ) ψ.primitiveCharacter, ?_, ?_⟩
    · rw [mem_primSet, DirichletCharacter.isPrimitive_def]
      rw [DirichletCharacter.conductor_changeLevel ψ.primitiveCharacter (dvd_of_eq hψ),
        ψ.primitiveCharacter_isPrimitive, hψ]
    · rw [← DirichletCharacter.changeLevel_trans]
      exact ψ.changeLevel_primitiveCharacter
  · intro _ _; rfl

lemma changeLevel_natCast {q r' : ℕ} [NeZero q] [NeZero r'] (hq : q ∣ r')
    (χ : DirichletCharacter ℂ q) (x : ℕ) :
    DirichletCharacter.changeLevel hq χ (x : ZMod r') =
      if Nat.Coprime x r' then χ (x : ZMod q) else 0 := by
  by_cases hcop : Nat.Coprime x r'
  · rw [if_pos hcop]
    have h := DirichletCharacter.changeLevel_eq_cast_of_dvd χ hq (ZMod.unitOfCoprime x hcop)
    simp only [ZMod.coe_unitOfCoprime, hq, ZMod.cast_natCast] at h
    exact h
  · rw [if_neg hcop]
    exact (DirichletCharacter.changeLevel hq χ).map_nonunit
      (fun hu => hcop ((ZMod.isUnit_iff_coprime x r').mp hu))

lemma changeLevel_inv_natCast {q r' : ℕ} [NeZero q] [NeZero r'] (hq : q ∣ r')
    (χ : DirichletCharacter ℂ q) {x : ℕ} (hcop : Nat.Coprime x r') :
    DirichletCharacter.changeLevel hq χ (x : ZMod r')⁻¹ = χ (x : ZMod q)⁻¹ := by
  have hcop_q : Nat.Coprime x q := hcop.coprime_dvd_right hq
  have hu_r : IsUnit (x : ZMod r') := (ZMod.isUnit_iff_coprime x r').mpr hcop
  have hu_q : IsUnit (x : ZMod q) := (ZMod.isUnit_iff_coprime x q).mpr hcop_q
  let ur := ZMod.unitOfCoprime x hcop
  have hur : (ur : ZMod r') = (x : ZMod r') := ZMod.coe_unitOfCoprime x hcop
  have hinv_r : (x : ZMod r')⁻¹ = ((ur⁻¹ : (ZMod r')ˣ) : ZMod r') := by
    rw [← hur, ZMod.inv_coe_unit]
  have h := DirichletCharacter.changeLevel_eq_cast_of_dvd χ hq ur⁻¹
  rw [hinv_r, h]
  congr 1
  have hcast_mul : ZMod.castHom hq (ZMod q) ((ur⁻¹ : (ZMod r')ˣ) : ZMod r') * (x : ZMod q) = 1 := by
    rw [← map_natCast (ZMod.castHom hq (ZMod q)) x, ← map_mul, ← hur, Units.inv_mul, map_one]
  have hinv_q : (x : ZMod q)⁻¹ * (x : ZMod q) = 1 := ZMod.inv_mul_of_unit _ hu_q
  have hcancel : ZMod.castHom hq (ZMod q) ((ur⁻¹ : (ZMod r')ˣ) : ZMod r') =
      ZMod.castHom hq (ZMod q) ((ur⁻¹ : (ZMod r')ˣ) : ZMod r') * ((x : ZMod q) * (x : ZMod q)⁻¹) := by
    rw [mul_comm (x : ZMod q), hinv_q, mul_one]
  change ZMod.castHom hq (ZMod q) ((ur⁻¹ : (ZMod r')ˣ) : ZMod r') = (x : ZMod q)⁻¹
  rw [hcancel, ← mul_assoc, hcast_mul, one_mul]

lemma mod_eq_char_expand {r' N' : ℕ} (hr' : 1 ≤ r') (hcop : Nat.Coprime r' N') (m' n' : ℕ) :
    (if ((m' * n' : ℕ) : ZMod r') = (N' : ZMod r') then (1 : ℂ) else 0) =
      (1 / (Nat.totient r' : ℂ)) *
        ∑ q ∈ r'.divisors,
          if hq : q ∣ r' then
            letI : NeZero q := ⟨(Nat.pos_of_dvd_of_pos hq hr').ne'⟩
            ∑ χ ∈ primSet q,
              χ (N' : ZMod q)⁻¹ *
              (if Nat.Coprime m' r' then χ (m' : ZMod q) else 0) *
              (if Nat.Coprime n' r' then χ (n' : ZMod q) else 0)
          else 0 := by
  letI : NeZero r' := ⟨by omega⟩
  have htot_ne : (Nat.totient r' : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr hr').ne'
  have huN : IsUnit (N' : ZMod r') := (ZMod.isUnit_iff_coprime N' r').mpr hcop.symm
  have horth := DirichletCharacter.sum_char_inv_mul_char_eq ℂ huN ((m' * n' : ℕ) : ZMod r')
  have hlhs : (if ((m' * n' : ℕ) : ZMod r') = (N' : ZMod r') then (1 : ℂ) else 0) =
      (1 / (Nat.totient r' : ℂ)) *
        ∑ ψ : DirichletCharacter ℂ r',
          ψ (N' : ZMod r')⁻¹ * ψ (m' : ZMod r') * ψ (n' : ZMod r') := by
    have hsum : ∑ ψ : DirichletCharacter ℂ r',
          ψ (N' : ZMod r')⁻¹ * ψ (m' : ZMod r') * ψ (n' : ZMod r') =
        if ((m' * n' : ℕ) : ZMod r') = (N' : ZMod r') then (Nat.totient r' : ℂ) else 0 := by
      have heq : ∑ ψ : DirichletCharacter ℂ r',
            ψ (N' : ZMod r')⁻¹ * ψ (m' : ZMod r') * ψ (n' : ZMod r') =
          if (N' : ZMod r') = ((m' * n' : ℕ) : ZMod r') then (Nat.totient r' : ℂ) else 0 := by
        rw [← horth]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        rw [Nat.cast_mul, map_mul, mul_assoc]
      rw [heq]
      by_cases h1 : ((m' * n' : ℕ) : ZMod r') = (N' : ZMod r')
      · rw [if_pos h1, if_pos h1.symm]
      · rw [if_neg h1, if_neg (fun h => h1 h.symm)]
    rw [hsum]
    split_ifs <;> (field_simp [htot_ne]; try ring)
  rw [hlhs]
  congr 1
  rw [sum_all_eq_sum_divisors_prim]
  refine Finset.sum_congr rfl fun q hq_mem => ?_
  have hq : q ∣ r' := Nat.dvd_of_mem_divisors hq_mem
  letI : NeZero q := ⟨(Nat.pos_of_dvd_of_pos hq hr').ne'⟩
  rw [dif_pos hq, dif_pos hq]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [changeLevel_inv_natCast hq χ hcop.symm, changeLevel_natCast hq χ m', changeLevel_natCast hq χ n']

lemma dvd_sub_mul_iff_strat {r N m n : ℕ} (hr : 1 ≤ r) (hmn : m * n ≤ N) :
    let t := Nat.gcd r N
    let r' := r / t
    let N' := N / t
    r ∣ (N - m * n) ↔
      ∃ a ∈ t.divisors, a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ (t / a) ∣ m ∧
        (((m / (t / a)) * (n / a) : ℕ) : ZMod r') = (N' : ZMod r') := by
  intro t r' N'
  have ht_pos : 1 ≤ t := Nat.gcd_pos_of_pos_left N hr
  have ht_dvd_r : t ∣ r := Nat.gcd_dvd_left r N
  have ht_dvd_N : t ∣ N := Nat.gcd_dvd_right r N
  have hr_eq : r = t * r' := (Nat.mul_div_cancel' ht_dvd_r).symm
  have hN_eq : N = t * N' := (Nat.mul_div_cancel' ht_dvd_N).symm
  constructor
  · intro hdvd
    have ht_dvd_sub : t ∣ (N - m * n) := dvd_trans ht_dvd_r hdvd
    have ht_dvd_mn : t ∣ m * n := by
      have h1 : N - (N - m * n) = m * n := Nat.sub_sub_self hmn
      rw [← h1]
      exact Nat.dvd_sub ht_dvd_N ht_dvd_sub
    let a := Nat.gcd t n
    have ha_pos : 1 ≤ a := Nat.gcd_pos_of_pos_left n ht_pos
    have ha_dvd_t : a ∣ t := Nat.gcd_dvd_left t n
    have ha_dvd_n : a ∣ n := Nat.gcd_dvd_right t n
    have hcop_na : Nat.Coprime (n / a) (t / a) := (Nat.coprime_div_gcd_div_gcd ha_pos).symm
    have hta_dvd_m : (t / a) ∣ m := by
      have ht_eq : t = a * (t / a) := (Nat.mul_div_cancel' ha_dvd_t).symm
      have hn_eq : n = a * (n / a) := (Nat.mul_div_cancel' ha_dvd_n).symm
      rw [ht_eq, hn_eq, mul_left_comm] at ht_dvd_mn
      have h1 : (t / a) ∣ m * (n / a) := (mul_dvd_mul_iff_left (by omega : a ≠ 0)).mp ht_dvd_mn
      exact hcop_na.symm.dvd_of_dvd_mul_right h1
    have hmn_eq : m * n = t * ((m / (t / a)) * (n / a)) := by
      have ht_eq : t = a * (t / a) := (Nat.mul_div_cancel' ha_dvd_t).symm
      have hn_eq : n = a * (n / a) := (Nat.mul_div_cancel' ha_dvd_n).symm
      have hm_eq : m = (t / a) * (m / (t / a)) := (Nat.mul_div_cancel' hta_dvd_m).symm
      calc
        m * n = ((t / a) * (m / (t / a))) * (a * (n / a)) := by rw [← hm_eq, ← hn_eq]
        _ = (a * (t / a)) * ((m / (t / a)) * (n / a)) := by ring
        _ = t * ((m / (t / a)) * (n / a)) := by rw [← ht_eq]
    have hsub_eq : N - m * n = t * (N' - (m / (t / a)) * (n / a)) := by
      rw [hN_eq, hmn_eq, ← Nat.mul_sub_left_distrib]
    have hr'_dvd : r' ∣ (N' - (m / (t / a)) * (n / a)) := by
      rw [hr_eq, hsub_eq] at hdvd
      exact (mul_dvd_mul_iff_left (by omega : t ≠ 0)).mp hdvd
    have hle_N' : (m / (t / a)) * (n / a) ≤ N' := by
      rw [hN_eq, hmn_eq] at hmn
      exact Nat.le_of_mul_le_mul_left hmn ht_pos
    have hmod : ((m / (t / a)) * (n / a)) ≡ N' [MOD r'] :=
      (Nat.modEq_iff_dvd' hle_N').mpr hr'_dvd
    refine ⟨a, Nat.mem_divisors.mpr ⟨ha_dvd_t, by omega⟩, ha_dvd_n, hcop_na, hta_dvd_m, ?_⟩
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  · rintro ⟨a, ha_mem, ha_dvd_n, _, hta_dvd_m, hmod⟩
    have ha_dvd_t : a ∣ t := (Nat.mem_divisors.mp ha_mem).1
    have ht_eq : t = a * (t / a) := (Nat.mul_div_cancel' ha_dvd_t).symm
    have hn_eq : n = a * (n / a) := (Nat.mul_div_cancel' ha_dvd_n).symm
    have hm_eq : m = (t / a) * (m / (t / a)) := (Nat.mul_div_cancel' hta_dvd_m).symm
    have hmn_eq : m * n = t * ((m / (t / a)) * (n / a)) := by
      calc
        m * n = ((t / a) * (m / (t / a))) * (a * (n / a)) := by rw [← hm_eq, ← hn_eq]
        _ = (a * (t / a)) * ((m / (t / a)) * (n / a)) := by ring
        _ = t * ((m / (t / a)) * (n / a)) := by rw [← ht_eq]
    have hle_N' : (m / (t / a)) * (n / a) ≤ N' := by
      rw [hN_eq, hmn_eq] at hmn
      exact Nat.le_of_mul_le_mul_left hmn ht_pos
    have hmod_nat : ((m / (t / a)) * (n / a)) ≡ N' [MOD r'] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp hmod
    have hr'_dvd : r' ∣ (N' - (m / (t / a)) * (n / a)) :=
      (Nat.modEq_iff_dvd' hle_N').mp hmod_nat
    have hsub_eq : N - m * n = t * (N' - (m / (t / a)) * (n / a)) := by
      rw [hN_eq, hmn_eq, ← Nat.mul_sub_left_distrib]
    rw [hr_eq, hsub_eq]
    exact mul_dvd_mul_left t hr'_dvd

lemma strat_a_unique {t n a₁ a₂ : ℕ} (ha₁_t : a₁ ∣ t) (ha₂_t : a₂ ∣ t)
    (ha₁_n : a₁ ∣ n) (ha₂_n : a₂ ∣ n)
    (hcop₁ : Nat.Coprime (n / a₁) (t / a₁)) (hcop₂ : Nat.Coprime (n / a₂) (t / a₂)) :
    a₁ = a₂ := by
  have h1 : Nat.gcd t n = a₁ := by
    have ht_eq : t = a₁ * (t / a₁) := (Nat.mul_div_cancel' ha₁_t).symm
    have hn_eq : n = a₁ * (n / a₁) := (Nat.mul_div_cancel' ha₁_n).symm
    calc
      Nat.gcd t n = Nat.gcd (a₁ * (t / a₁)) (a₁ * (n / a₁)) := by rw [← ht_eq, ← hn_eq]
      _ = a₁ * Nat.gcd (t / a₁) (n / a₁) := Nat.gcd_mul_left _ _ _
      _ = a₁ * 1 := by rw [hcop₁.symm.gcd_eq_one]
      _ = a₁ := mul_one _
  have h2 : Nat.gcd t n = a₂ := by
    have ht_eq : t = a₂ * (t / a₂) := (Nat.mul_div_cancel' ha₂_t).symm
    have hn_eq : n = a₂ * (n / a₂) := (Nat.mul_div_cancel' ha₂_n).symm
    calc
      Nat.gcd t n = Nat.gcd (a₂ * (t / a₂)) (a₂ * (n / a₂)) := by rw [← ht_eq, ← hn_eq]
      _ = a₂ * Nat.gcd (t / a₂) (n / a₂) := Nat.gcd_mul_left _ _ _
      _ = a₂ * 1 := by rw [hcop₂.symm.gcd_eq_one]
      _ = a₂ := mul_one _
  exact h1.symm.trans h2

lemma dvd_sub_mul_eq_strat_sum {r N m n : ℕ} (hr : 1 ≤ r) (hmn : m * n ≤ N) :
    let t := Nat.gcd r N
    let r' := r / t
    let N' := N / t
    (if r ∣ (N - m * n) then (1 : ℂ) else 0) =
      ∑ a ∈ t.divisors,
        if a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ (t / a) ∣ m ∧
           (((m / (t / a)) * (n / a) : ℕ) : ZMod r') = (N' : ZMod r')
        then (1 : ℂ) else 0 := by
  intro t r' N'
  have hiff := dvd_sub_mul_iff_strat hr hmn
  dsimp only at hiff
  by_cases hd : r ∣ (N - m * n)
  · rw [if_pos hd]
    obtain ⟨a₀, ha₀_mem, ha₀_n, ha₀_cop, ha₀_m, ha₀_mod⟩ := hiff.mp hd
    rw [Finset.sum_eq_single a₀]
    · rw [if_pos ⟨ha₀_n, ha₀_cop, ha₀_m, ha₀_mod⟩]
    · intro a ha_mem hne
      rw [if_neg]
      rintro ⟨ha_n, ha_cop, _, _⟩
      exact hne (strat_a_unique (Nat.mem_divisors.mp ha_mem).1 (Nat.mem_divisors.mp ha₀_mem).1
        ha_n ha₀_n ha_cop ha₀_cop)
    · intro hnot; exact absurd ha₀_mem hnot
  · rw [if_neg hd]
    symm
    apply Finset.sum_eq_zero
    intro a ha_mem
    rw [if_neg]
    intro hcond
    exact hd (hiff.mpr ⟨a, ha_mem, hcond⟩)

/-- Corner-pair (`m * n = N`) trivial bound on `A_D`. -/
lemma corner_A_D_abs_le {D N k : ℕ} {C_coef : ℝ} {c : ℕ → ℝ}
    (hN2 : 2 ≤ N) (hD_le_N : D ≤ N)
    (hc : ∀ r : ℕ, 1 ≤ r → |c r| ≤ ((tau r : ℝ) ^ k) * (Real.log (N : ℝ)) ^ C_coef)
    (m n : ℕ) :
    |A_D D N c m n| ≤ (D : ℝ) * (Real.log (N : ℝ)) ^ C_coef * (1 + Real.log (N : ℝ)) ^ (2 ^ k) := by
  unfold A_D
  by_cases hD0 : D = 0
  · subst hD0; simp
  have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr hD0
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN2)
  have hsum_le : ∑ r ∈ Finset.Icc 1 D, ((tau r : ℝ) ^ k) ≤ (D : ℝ) * (1 + Real.log (N : ℝ)) ^ (2 ^ k) := by
    have h1 : ∑ r ∈ Finset.Icc 1 D, ((tau r : ℝ) ^ k) ≤
        (D : ℝ) * ∑ r ∈ Finset.Icc 1 D, ((tau r : ℝ) ^ k) / (r : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hrD : r ≤ D := (Finset.mem_Icc.mp hr).2
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
      have hD_ge_r : (1 : ℝ) ≤ (D : ℝ) / (r : ℝ) := (one_le_div hrpos).mpr (by exact_mod_cast hrD)
      calc
        ((tau r : ℝ) ^ k) = 1 * ((tau r : ℝ) ^ k) := (one_mul _).symm
        _ ≤ ((D : ℝ) / (r : ℝ)) * ((tau r : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_right hD_ge_r (by positivity)
        _ = (D : ℝ) * (((tau r : ℝ) ^ k) / (r : ℝ)) := by ring
    have h2 := sum_tau_pow_div_le k D hD1
    have hlogD : 1 + Real.log (D : ℝ) ≤ 1 + Real.log (N : ℝ) := by
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
      have hD_le_Nr : (D : ℝ) ≤ (N : ℝ) := by exact_mod_cast hD_le_N
      have := Real.log_le_log hD_pos hD_le_Nr
      linarith
    have h3 : (1 + Real.log (D : ℝ)) ^ (2 ^ k) ≤ (1 + Real.log (N : ℝ)) ^ (2 ^ k) :=
      pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ D by exact_mod_cast hD1)]) hlogD _
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity))
  calc
    |∑ r ∈ (Finset.Icc 1 D).filter (fun r => r ∣ (N - m * n)), c r|
      ≤ ∑ r ∈ (Finset.Icc 1 D).filter (fun r => r ∣ (N - m * n)), |c r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.Icc 1 D, |c r| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)
    _ ≤ ∑ r ∈ Finset.Icc 1 D, ((tau r : ℝ) ^ k) * (Real.log (N : ℝ)) ^ C_coef := by
        apply Finset.sum_le_sum; intro r hr
        exact hc r (Finset.mem_Icc.mp hr).1
    _ = (Real.log (N : ℝ)) ^ C_coef * ∑ r ∈ Finset.Icc 1 D, ((tau r : ℝ) ^ k) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    _ ≤ (Real.log (N : ℝ)) ^ C_coef * ((D : ℝ) * (1 + Real.log (N : ℝ)) ^ (2 ^ k)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (D : ℝ) * (Real.log (N : ℝ)) ^ C_coef * (1 + Real.log (N : ℝ)) ^ (2 ^ k) := by ring

lemma A_D_abs_le_tau_shifted {D N k : ℕ} {C_coef : ℝ} {c : ℕ → ℝ}
    (hN2 : 2 ≤ N)
    (hc : ∀ r : ℕ, 1 ≤ r → |c r| ≤ ((tau r : ℝ) ^ k) * (Real.log (N : ℝ)) ^ C_coef)
    {m n : ℕ} (hmn : m * n < N) :
    |A_D D N c m n| ≤ (tau (N - m * n) : ℝ) ^ (k + 1) * (Real.log (N : ℝ)) ^ C_coef := by
  have hv_pos : 1 ≤ N - m * n := by omega
  have hv_ne : N - m * n ≠ 0 := by omega
  unfold A_D
  calc
    |∑ r ∈ (Finset.Icc 1 D).filter (fun r => r ∣ (N - m * n)), c r|
      ≤ ∑ r ∈ (Finset.Icc 1 D).filter (fun r => r ∣ (N - m * n)), |c r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ (N - m * n).divisors, ((tau r : ℝ) ^ k) * (Real.log (N : ℝ)) ^ C_coef := by
        have hsub : (Finset.Icc 1 D).filter (fun r => r ∣ (N - m * n)) ⊆ (N - m * n).divisors := by
          intro r hr
          rw [Finset.mem_filter] at hr
          exact Nat.mem_divisors.mpr ⟨hr.2, hv_ne⟩
        calc
          ∑ r ∈ (Finset.Icc 1 D).filter (fun r => r ∣ (N - m * n)), |c r|
            ≤ ∑ r ∈ (Finset.Icc 1 D).filter (fun r => r ∣ (N - m * n)),
                ((tau r : ℝ) ^ k) * (Real.log (N : ℝ)) ^ C_coef := by
              apply Finset.sum_le_sum; intro r hr
              exact hc r (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
          _ ≤ ∑ r ∈ (N - m * n).divisors, ((tau r : ℝ) ^ k) * (Real.log (N : ℝ)) ^ C_coef := by
              have hlog_nn : 0 ≤ Real.log (N : ℝ) :=
                Real.log_nonneg (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN2)
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ _r ∈ (N - m * n).divisors, ((tau (N - m * n) : ℝ) ^ k) * (Real.log (N : ℝ)) ^ C_coef := by
        apply Finset.sum_le_sum; intro r hr
        have hr_dvd : r ∣ (N - m * n) := (Nat.mem_divisors.mp hr).1
        have htle : (tau r : ℝ) ≤ (tau (N - m * n) : ℝ) := by
          exact_mod_cast tau_le_of_dvd hr_dvd hv_ne
        have hlog_nn : 0 ≤ Real.log (N : ℝ) :=
          Real.log_nonneg (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN2)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) htle k) (by positivity)
    _ = (tau (N - m * n) : ℝ) ^ (k + 1) * (Real.log (N : ℝ)) ^ C_coef := by
        rw [Finset.sum_const, nsmul_eq_mul]
        unfold tau
        rw [pow_succ', mul_assoc]

/-- Truncation of `A_D` to high `tau(r) > R_0`. -/
theorem box_high_tau_r_tail (δ A C_coef : ℝ) (k : ℕ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hA : 0 < A) (hC : 0 ≤ C_coef) :
    ∃ (B_τ K N₀ : ℝ), 0 < B_τ ∧ 0 < K ∧ Real.exp 2 ≤ N₀ ∧
      ∀ (N M L D : ℕ) (c : ℕ → ℝ),
        N₀ ≤ (N : ℝ) → (N : ℝ) ^ δ ≤ (M : ℝ) → (N : ℝ) ^ δ ≤ (L : ℝ) →
        (M : ℝ) * (L : ℝ) ≤ (N : ℝ) / 4 →
        (D : ℝ) ≤ Real.sqrt ((M * L : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ (C_coef + (2 ^ k : ℕ) + A / 2 + 2) →
        (∀ r : ℕ, 1 ≤ r → |c r| ≤ ((tau r : ℝ) ^ k) * (Real.log (N : ℝ)) ^ C_coef) →
        let c_hi (r : ℕ) : ℝ := if (Real.log (N : ℝ)) ^ B_τ < (tau r : ℝ) then c r else 0
        (∑ m ∈ Finset.Ioc M (2 * M),
            (∑ n ∈ Finset.Ioc L (2 * L), A_D D N c_hi m n * (ArithmeticFunction.moebius n : ℝ)) ^ 2) / (M : ℝ) ≤
          K * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by
  obtain ⟨Cm, Em, N0m, hCm, hN0m, hmom⟩ := box_shifted_divisor_moment δ (2 * k + 3) hδ0 hδ1
  let B_τ : ℝ := (Em : ℝ) + 2 * C_coef + A + 2
  refine ⟨B_τ, Cm + 2 ^ (2 ^ (k + 1) + 2), N0m, by dsimp [B_τ]; positivity, by positivity, hN0m, ?_⟩
  intro N M L D c hN hM hL hML hD hc c_hi
  have hN_e2 : Real.exp 2 ≤ (N : ℝ) := hN0m.trans hN
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hN_e2
  have hN_ge2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ (N : ℝ) := by
      have := Real.exp_one_gt_d9
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact_mod_cast this
  have hM_pos : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN_ge2) hδ0.le
    exact_mod_cast h1.trans hM
  have hL_pos : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN_ge2) hδ0.le
    exact_mod_cast h1.trans hL
  have h4ML : 4 * M * L ≤ N := by
    have : (4 * M * L : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hD_le_N : D ≤ N := by
    have h1 : (D : ℝ) ≤ Real.sqrt ((M * L : ℕ) : ℝ) := by
      have hden : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (C_coef + (2 ^ k : ℕ) + A / 2 + 2) :=
        Real.one_le_rpow (by linarith) (by positivity)
      exact hD.trans (div_le_self (Real.sqrt_nonneg _) hden)
    have h2 : Real.sqrt ((M * L : ℕ) : ℝ) ≤ (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN_ge2
      have hsq : ((M * L : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by push_cast; nlinarith
      exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
    exact_mod_cast h1.trans h2
  have hc_hi : ∀ r : ℕ, 1 ≤ r → |c_hi r| ≤ ((tau r : ℝ) ^ k) * (Real.log (N : ℝ)) ^ C_coef := by
    intro r hr
    dsimp [c_hi]
    split_ifs
    · exact hc r hr
    · rw [abs_zero]; positivity
  -- Split each row sum by Cauchy-Schwarz on n into mn < N and mn = N!
  have hcs_m : ∀ m ∈ Finset.Ioc M (2 * M),
      (∑ n ∈ Finset.Ioc L (2 * L), A_D D N c_hi m n * (ArithmeticFunction.moebius n : ℝ)) ^ 2 ≤
        (L : ℝ) * ∑ n ∈ Finset.Ioc L (2 * L), (A_D D N c_hi m n) ^ 2 := by
    intro m _
    have h1 := sq_sum_le_card_mul_sum_sq' (Finset.Ioc L (2 * L))
      (fun n => A_D D N c_hi m n * (ArithmeticFunction.moebius n : ℝ))
    have hcard : (Finset.Ioc L (2 * L)).card = L := by rw [Nat.card_Ioc]; omega
    rw [hcard] at h1
    apply h1.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum; intro n _
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (moebius_real_sq_le_one n)
  -- Bound (A_D c_hi m n)^2 for mn < N vs mn = N
  have hlt_bd : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc L (2 * L), m * n < N →
      (A_D D N c_hi m n) ^ 2 ≤
        ((Real.log (N : ℝ)) ^ (2 * C_coef) / (Real.log (N : ℝ)) ^ B_τ) *
          (tau (N - m * n) : ℝ) ^ (2 * k + 3) := by
    intro m _ n _ hlt
    by_cases hgt : (Real.log (N : ℝ)) ^ B_τ < (tau (N - m * n) : ℝ)
    · have habs := A_D_abs_le_tau_shifted (D := D) hN_ge2 hc_hi hlt
      have hsq : (A_D D N c_hi m n) ^ 2 ≤
          (tau (N - m * n) : ℝ) ^ (2 * k + 2) * (Real.log (N : ℝ)) ^ (2 * C_coef) := by
        have h1 : (A_D D N c_hi m n) ^ 2 = |A_D D N c_hi m n| ^ 2 := (sq_abs _).symm
        rw [h1]
        calc
          |A_D D N c_hi m n| ^ 2 ≤ ((tau (N - m * n) : ℝ) ^ (k + 1) * (Real.log (N : ℝ)) ^ C_coef) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = (tau (N - m * n) : ℝ) ^ (2 * k + 2) * (Real.log (N : ℝ)) ^ (2 * C_coef) := by
              rw [mul_pow, ← pow_mul, show (k + 1) * 2 = 2 * k + 2 by ring,
                ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ C_coef) 2,
                ← Real.rpow_mul (by linarith)]
              ring_nf
      have hmarkov : (1 : ℝ) ≤ (tau (N - m * n) : ℝ) / (Real.log (N : ℝ)) ^ B_τ :=
        (one_le_div (by positivity)).mpr hgt.le
      calc
        (A_D D N c_hi m n) ^ 2
          ≤ ((tau (N - m * n) : ℝ) ^ (2 * k + 2) * (Real.log (N : ℝ)) ^ (2 * C_coef)) *
              ((tau (N - m * n) : ℝ) / (Real.log (N : ℝ)) ^ B_τ) :=
            hsq.trans (le_mul_of_one_le_right (by positivity) hmarkov)
        _ = ((Real.log (N : ℝ)) ^ (2 * C_coef) / (Real.log (N : ℝ)) ^ B_τ) *
              (tau (N - m * n) : ℝ) ^ (2 * k + 3) := by
            rw [show 2 * k + 3 = (2 * k + 2) + 1 by ring, pow_succ]; ring
    · have hzero : A_D D N c_hi m n = 0 := by
        unfold A_D
        apply Finset.sum_eq_zero; intro r hr
        have hdvd : r ∣ (N - m * n) := (Finset.mem_filter.mp hr).2
        have hle : (tau r : ℝ) ≤ (tau (N - m * n) : ℝ) := by
          exact_mod_cast tau_le_of_dvd hdvd (by omega)
        dsimp [c_hi]
        rw [if_neg (by linarith)]
      rw [hzero]; simp; positivity
  have heq_bd : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc L (2 * L),
      ¬ m * n < N →
      (A_D D N c_hi m n) ^ 2 ≤
        (if m = 2 * M ∧ n = 2 * L then
          ((M * L : ℕ) : ℝ) * (2 ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A)
         else 0) := by
    intro m hm n hn hnotlt
    have hm_le : m ≤ 2 * M := (Finset.mem_Ioc.mp hm).2
    have hn_le : n ≤ 2 * L := (Finset.mem_Ioc.mp hn).2
    have h4eq : (2 * M) * (2 * L) = 4 * M * L := by ring
    have hcorner : m = 2 * M ∧ n = 2 * L := by
      constructor
      · by_contra hne
        have hlt_m : m < 2 * M := lt_of_le_of_ne hm_le hne
        have hlt : m * n < (2 * M) * (2 * L) :=
          (Nat.mul_lt_mul_of_pos_right hlt_m (by have := (Finset.mem_Ioc.mp hn).1; omega)).trans_le
            (Nat.mul_le_mul_left (2 * M) hn_le)
        omega
      · by_contra hne
        have hlt_n : n < 2 * L := lt_of_le_of_ne hn_le hne
        have hlt : m * n < (2 * M) * (2 * L) :=
          (Nat.mul_le_mul_right n hm_le).trans_lt
            (Nat.mul_lt_mul_of_pos_left hlt_n (by omega))
        omega
    rw [if_pos hcorner]
    have habs := corner_A_D_abs_le hN_ge2 hD_le_N hc_hi m n
    have h1log : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
    have habs2 : |A_D D N c_hi m n| ≤
        Real.sqrt ((M * L : ℕ) : ℝ) * (2 ^ (2 ^ k)) / (Real.log (N : ℝ)) ^ (A / 2) := by
      have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
      have h1 : (1 + Real.log (N : ℝ)) ^ (2 ^ k) ≤ (2 ^ (2 ^ k)) * (Real.log (N : ℝ)) ^ (2 ^ k) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) h1log _
      calc
        |A_D D N c_hi m n|
          ≤ (D : ℝ) * (Real.log (N : ℝ)) ^ C_coef * ((2 ^ (2 ^ k)) * (Real.log (N : ℝ)) ^ (2 ^ k)) :=
            habs.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
        _ ≤ (Real.sqrt ((M * L : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ (C_coef + (2 ^ k : ℕ) + A / 2 + 2)) *
              (Real.log (N : ℝ)) ^ C_coef * ((2 ^ (2 ^ k)) * (Real.log (N : ℝ)) ^ (2 ^ k)) := by
            gcongr
        _ = Real.sqrt ((M * L : ℕ) : ℝ) * (2 ^ (2 ^ k)) *
              (((Real.log (N : ℝ)) ^ C_coef * (Real.log (N : ℝ)) ^ (2 ^ k)) /
                (Real.log (N : ℝ)) ^ (C_coef + (2 ^ k : ℕ) + A / 2 + 2)) := by ring
        _ ≤ Real.sqrt ((M * L : ℕ) : ℝ) * (2 ^ (2 ^ k)) * (1 / (Real.log (N : ℝ)) ^ (A / 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            rw [← Real.rpow_natCast (Real.log (N : ℝ)) (2 ^ k), ← Real.rpow_add hlogN_pos,
              ← Real.rpow_add hlogN_pos]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = Real.sqrt ((M * L : ℕ) : ℝ) * (2 ^ (2 ^ k)) / (Real.log (N : ℝ)) ^ (A / 2) := by ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs2 2
    rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul,
      show 2 ^ k * 2 = 2 ^ (k + 1) by rw [pow_succ],
      ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ (A / 2)) 2,
      ← Real.rpow_mul (by linarith), show A / 2 * (2 : ℕ) = A by push_cast; ring] at hsq
    have hpow_le : (2 : ℝ) ^ (2 ^ (k + 1)) ≤ (2 : ℝ) ^ (2 ^ (k + 1) + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc
      (A_D D N c_hi m n) ^ 2 ≤ ((M * L : ℕ) : ℝ) * (2 : ℝ) ^ (2 ^ (k + 1)) / (Real.log (N : ℝ)) ^ A := hsq
      _ ≤ ((M * L : ℕ) : ℝ) * (2 : ℝ) ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A := by gcongr
      _ = ((M * L : ℕ) : ℝ) * ((2 : ℝ) ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A) := by ring
  -- Combine both sums over the box!
  have hbox_sum :
      (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L), (A_D D N c_hi m n) ^ 2) / ((M * L : ℕ) : ℝ) ≤
        (Cm + 2 ^ (2 ^ (k + 1) + 2)) / (Real.log (N : ℝ)) ^ A := by
    have hpt : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc L (2 * L),
        (A_D D N c_hi m n) ^ 2 ≤
          ((Real.log (N : ℝ)) ^ (2 * C_coef) / (Real.log (N : ℝ)) ^ B_τ) *
            (if m * n < N then (tau (N - m * n) : ℝ) ^ (2 * k + 3) else 0) +
          (if m = 2 * M ∧ n = 2 * L then
            ((M * L : ℕ) : ℝ) * ((2 : ℝ) ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A)
           else 0) := by
      intro m hm n hn
      by_cases hlt : m * n < N
      · rw [if_pos hlt]
        have h1 := hlt_bd m hm n hn hlt
        have h2 : (0 : ℝ) ≤ (if m = 2 * M ∧ n = 2 * L then
            ((M * L : ℕ) : ℝ) * ((2 : ℝ) ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A) else 0) := by
          split_ifs <;> positivity
        linarith
      · rw [if_neg hlt, mul_zero, zero_add]
        exact heq_bd m hm n hn hlt
    have h1 := Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun n hn => hpt m hm n hn))
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hcorner_sum :
        ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L),
            (if m = 2 * M ∧ n = 2 * L then
              ((M * L : ℕ) : ℝ) * ((2 : ℝ) ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A) else 0) =
          ((M * L : ℕ) : ℝ) * ((2 : ℝ) ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A) := by
      have hm2 : 2 * M ∈ Finset.Ioc M (2 * M) := Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩
      have hn2 : 2 * L ∈ Finset.Ioc L (2 * L) := Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩
      rw [Finset.sum_eq_single (2 * M)]
      · rw [Finset.sum_eq_single (2 * L)]
        · simp
        · intro n _ hne; simp [hne]
        · intro hnot; exact absurd hn2 hnot
      · intro m _ hne
        apply Finset.sum_eq_zero; intro n _; simp [hne]
      · intro hnot; exact absurd hm2 hnot
    have hML_pos : (0 : ℝ) < ((M * L : ℕ) : ℝ) := by positivity
    have hmom_bd := hmom N M L hN hM hL hML
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
    have hexp_drop :
        ((Real.log (N : ℝ)) ^ (2 * C_coef) / (Real.log (N : ℝ)) ^ B_τ) * (Real.log (N : ℝ)) ^ Em ≤
          1 / (Real.log (N : ℝ)) ^ A := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      rw [← Real.rpow_natCast (Real.log (N : ℝ)) Em, ← Real.rpow_add hlogN_pos, ← Real.rpow_add hlogN_pos]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [B_τ]; linarith)
    calc
      (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L), (A_D D N c_hi m n) ^ 2) / ((M * L : ℕ) : ℝ)
        ≤ (((Real.log (N : ℝ)) ^ (2 * C_coef) / (Real.log (N : ℝ)) ^ B_τ) *
              (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L),
                if m * n < N then (tau (N - m * n) : ℝ) ^ (2 * k + 3) else 0) +
            ((M * L : ℕ) : ℝ) * ((2 : ℝ) ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A)) / ((M * L : ℕ) : ℝ) := by
          rw [← hcorner_sum]
          exact div_le_div_of_nonneg_right h1 hML_pos.le
      _ = ((Real.log (N : ℝ)) ^ (2 * C_coef) / (Real.log (N : ℝ)) ^ B_τ) *
            ((∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L),
                if m * n < N then (tau (N - m * n) : ℝ) ^ (2 * k + 3) else 0) / ((M * L : ℕ) : ℝ)) +
          (2 : ℝ) ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A := by
          field_simp [hML_pos.ne']
      _ ≤ ((Real.log (N : ℝ)) ^ (2 * C_coef) / (Real.log (N : ℝ)) ^ B_τ) *
            (Cm * (Real.log (N : ℝ)) ^ Em) +
          (2 : ℝ) ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A := by gcongr
      _ = Cm * (((Real.log (N : ℝ)) ^ (2 * C_coef) / (Real.log (N : ℝ)) ^ B_τ) * (Real.log (N : ℝ)) ^ Em) +
          (2 : ℝ) ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A := by ring
      _ ≤ Cm * (1 / (Real.log (N : ℝ)) ^ A) + (2 : ℝ) ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A := by gcongr
      _ = (Cm + (2 : ℝ) ^ (2 ^ (k + 1) + 2)) / (Real.log (N : ℝ)) ^ A := by ring
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  calc
    (∑ m ∈ Finset.Ioc M (2 * M),
        (∑ n ∈ Finset.Ioc L (2 * L), A_D D N c_hi m n * (ArithmeticFunction.moebius n : ℝ)) ^ 2) / (M : ℝ)
      ≤ ((L : ℝ) * ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L), (A_D D N c_hi m n) ^ 2) / (M : ℝ) := by
        apply div_le_div_of_nonneg_right _ hM_rpos.le
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hcs_m
    _ = ((L : ℝ) ^ 2) *
          ((∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L), (A_D D N c_hi m n) ^ 2) / ((M * L : ℕ) : ℝ)) := by
        push_cast; field_simp [hM_rpos.ne', hL_rpos.ne']
    _ ≤ ((L : ℝ) ^ 2) * ((Cm + (2 : ℝ) ^ (2 ^ (k + 1) + 2)) / (Real.log (N : ℝ)) ^ A) :=
        mul_le_mul_of_nonneg_left hbox_sum (by positivity)
    _ = (Cm + (2 : ℝ) ^ (2 ^ (k + 1) + 2)) * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by ring

private lemma corner_A_D_sq_bound {A C_coef : ℝ} {k N M L D : ℕ} {c : ℕ → ℝ}
    (hA : 0 < A) (hC : 0 ≤ C_coef) (hN_ge2 : 2 ≤ N) (hlogN_ge2 : 2 ≤ Real.log (N : ℝ))
    (hD_le_N : D ≤ N)
    (hD : (D : ℝ) ≤ Real.sqrt ((M * L : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ (C_coef + (2 ^ k : ℕ) + A / 2 + 2))
    (hc : ∀ r : ℕ, 1 ≤ r → |c r| ≤ ((tau r : ℝ) ^ k) * (Real.log (N : ℝ)) ^ C_coef) :
    (A_D D N c (2 * M) (2 * L)) ^ 2 ≤
      ((M * L : ℕ) : ℝ) * ((2 : ℝ) ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A) := by
  have habs := corner_A_D_abs_le hN_ge2 hD_le_N hc (2 * M) (2 * L)
  have h1log : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith only [hlogN_ge2]
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN_ge2]
  have habs2 : |A_D D N c (2 * M) (2 * L)| ≤
      Real.sqrt ((M * L : ℕ) : ℝ) * (2 ^ (2 ^ k)) / (Real.log (N : ℝ)) ^ (A / 2) := by
    have h1 : (1 + Real.log (N : ℝ)) ^ (2 ^ k) ≤ (2 ^ (2 ^ k)) * (Real.log (N : ℝ)) ^ (2 ^ k) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith only [hlogN_ge2]) h1log _
    calc
      |A_D D N c (2 * M) (2 * L)|
        ≤ (D : ℝ) * (Real.log (N : ℝ)) ^ C_coef * ((2 ^ (2 ^ k)) * (Real.log (N : ℝ)) ^ (2 ^ k)) :=
          habs.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ ≤ (Real.sqrt ((M * L : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ (C_coef + (2 ^ k : ℕ) + A / 2 + 2)) *
            (Real.log (N : ℝ)) ^ C_coef * ((2 ^ (2 ^ k)) * (Real.log (N : ℝ)) ^ (2 ^ k)) := by gcongr
      _ = Real.sqrt ((M * L : ℕ) : ℝ) * (2 ^ (2 ^ k)) *
            (((Real.log (N : ℝ)) ^ C_coef * (Real.log (N : ℝ)) ^ (2 ^ k)) /
              (Real.log (N : ℝ)) ^ (C_coef + (2 ^ k : ℕ) + A / 2 + 2)) := by ring
      _ ≤ Real.sqrt ((M * L : ℕ) : ℝ) * (2 ^ (2 ^ k)) * (1 / (Real.log (N : ℝ)) ^ (A / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          rw [← Real.rpow_natCast (Real.log (N : ℝ)) (2 ^ k), ← Real.rpow_add hlogN_pos,
            ← Real.rpow_add hlogN_pos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogN_ge2]) (by linarith only [hA, hC])
      _ = Real.sqrt ((M * L : ℕ) : ℝ) * (2 ^ (2 ^ k)) / (Real.log (N : ℝ)) ^ (A / 2) := by ring
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs2 2
  rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul,
    show 2 ^ k * 2 = 2 ^ (k + 1) by rw [pow_succ],
    ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ (A / 2)) 2,
    ← Real.rpow_mul hlogN_pos.le, show A / 2 * (2 : ℕ) = A by push_cast; ring] at hsq
  have hpow_le : (2 : ℝ) ^ (2 ^ (k + 1)) ≤ (2 : ℝ) ^ (2 ^ (k + 1) + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    (A_D D N c (2 * M) (2 * L)) ^ 2 ≤ ((M * L : ℕ) : ℝ) * (2 : ℝ) ^ (2 ^ (k + 1)) / (Real.log (N : ℝ)) ^ A := hsq
    _ ≤ ((M * L : ℕ) : ℝ) * (2 : ℝ) ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A := by gcongr
    _ = ((M * L : ℕ) : ℝ) * ((2 : ℝ) ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A) := by ring

private lemma sum_tau_Ioc_le {N M : ℕ} (hM_pos : 1 ≤ M) (h2M_le_N : 2 * M ≤ N)
    (hlogN_ge2 : 2 ≤ Real.log (N : ℝ)) :
    ∑ m ∈ Finset.Ioc M (2 * M), (tau m : ℝ) ≤ 6 * (M : ℝ) * Real.log (N : ℝ) := by
  have h1 : ∑ m ∈ Finset.Ioc M (2 * M), (tau m : ℝ) =
      ∑ m ∈ Finset.Ioc M (2 * M), ∑ d ∈ Finset.Icc 1 (2 * M), if d ∣ m then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl; intro m hm
    have hm1 : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
    have hm2 : m ≤ 2 * M := (Finset.mem_Ioc.mp hm).2
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    unfold tau
    congr 2
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨hdvd, _⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hm1, (Nat.le_of_dvd hm1 hdvd).trans hm2⟩, hdvd⟩
    · rintro ⟨_, hdvd⟩; exact ⟨hdvd, by omega⟩
  rw [h1, Finset.sum_comm]
  have hd_bd : ∀ d ∈ Finset.Icc 1 (2 * M),
      (∑ m ∈ Finset.Ioc M (2 * M), if d ∣ m then (1 : ℝ) else 0) ≤ 2 * (M : ℝ) / (d : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfil : (Finset.Ioc M (2 * M)).filter (fun m => d ∣ m) ⊆
        (Finset.Icc 1 (2 * M)).filter (fun m => d ∣ m) := by
      intro m hm; rw [Finset.mem_filter] at hm ⊢
      exact ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hm.1).1; omega, (Finset.mem_Ioc.mp hm.1).2⟩, hm.2⟩
    have hcard_le : ((Finset.Icc 1 (2 * M)).filter (fun m => d ∣ m)).card ≤ (2 * M) / d := by
      have hsub : ((Finset.Icc 1 (2 * M)).filter (fun m => d ∣ m)).image (fun m => m / d) ⊆
          Finset.Icc 1 ((2 * M) / d) := by
        intro k hk; rw [Finset.mem_image] at hk; rcases hk with ⟨m, hm, rfl⟩
        rw [Finset.mem_filter, Finset.mem_Icc] at hm
        rw [Finset.mem_Icc]
        exact ⟨Nat.div_pos (Nat.le_of_dvd hm.1.1 hm.2) hd1, Nat.div_le_div_right hm.1.2⟩
      have hinj : Set.InjOn (fun m : ℕ => m / d) (((Finset.Icc 1 (2 * M)).filter (fun m => d ∣ m)) : Set ℕ) := by
        intro a ha b hb hab
        have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
        dsimp only at hab
        rw [← Nat.mul_div_cancel' ha'.2, ← Nat.mul_div_cancel' hb'.2, hab]
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hle1 : (((Finset.Ioc M (2 * M)).filter (fun m => d ∣ m)).card : ℝ) ≤ (((2 * M) / d : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hfil).trans hcard_le
    have hdiv_r : (((2 * M) / d : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) / (d : ℝ) := Nat.cast_div_le
    push_cast at hdiv_r
    linarith only [hle1, hdiv_r]
  have hsum_inv := sum_inv_le_one_add_log (2 * M) (by omega)
  have hlog2M : Real.log ((2 * M : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h2M_le_N)
  calc
    ∑ d ∈ Finset.Icc 1 (2 * M), ∑ m ∈ Finset.Ioc M (2 * M), (if d ∣ m then (1 : ℝ) else 0)
      ≤ ∑ d ∈ Finset.Icc 1 (2 * M), (2 * (M : ℝ) / (d : ℝ)) := Finset.sum_le_sum hd_bd
    _ = 2 * (M : ℝ) * ∑ d ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (d : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
    _ ≤ 2 * (M : ℝ) * (1 + Real.log ((2 * M : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_inv (by positivity)
    _ ≤ 2 * (M : ℝ) * (3 * Real.log (N : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith only [hlog2M, hlogN_ge2]
    _ = 6 * (M : ℝ) * Real.log (N : ℝ) := by ring

private lemma box_rowMean_second_moment_part (δ A C_coef : ℝ) (k : ℕ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hA : 0 < A) (hC : 0 ≤ C_coef) :
    ∃ (K_row E_row N₀ : ℝ), 0 < K_row ∧ 0 ≤ E_row ∧ Real.exp 2 ≤ N₀ ∧
      ∀ (N M L D : ℕ) (c : ℕ → ℝ),
        N₀ ≤ (N : ℝ) → (N : ℝ) ^ δ ≤ (M : ℝ) → (N : ℝ) ^ δ ≤ (L : ℝ) →
        (M : ℝ) * (L : ℝ) ≤ (N : ℝ) / 4 →
        (D : ℝ) ≤ Real.sqrt ((M * L : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ (C_coef + (2 ^ k : ℕ) + A / 2 + 2) →
        (∀ r : ℕ, 1 ≤ r → |c r| ≤ ((tau r : ℝ) ^ k) * (Real.log (N : ℝ)) ^ C_coef) →
        (∑ m ∈ Finset.Ioc M (2 * M),
            ((∑ n ∈ Finset.Ioc L (2 * L), A_D D N c m n) / (L : ℝ)) ^ 2) / (M : ℝ) ≤
          K_row * (Real.log (N : ℝ)) ^ E_row := by
  obtain ⟨Cm2, Em2, N02, hCm2, hN02, hmom2⟩ := box_shifted_divisor_moment δ (2 * k + 2) hδ0 hδ1
  let E_row : ℝ := (Em2 : ℝ) + 2 * C_coef
  let K_row : ℝ := Cm2 + (2 : ℝ) ^ (2 ^ (k + 1) + 2)
  refine ⟨K_row, E_row, N02, by dsimp [K_row]; positivity, by dsimp [E_row]; positivity, hN02, ?_⟩
  intro N M L D c hN hM hL hML hD hc
  have hN_e2 : Real.exp 2 ≤ (N : ℝ) := hN02.trans hN
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hN_e2
  have hN_ge2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ (N : ℝ) := by
      have := Real.exp_one_gt_d9
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact_mod_cast this
  have hM_pos : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN_ge2) hδ0.le
    exact_mod_cast h1.trans hM
  have hL_pos : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN_ge2) hδ0.le
    exact_mod_cast h1.trans hL
  have h4ML : 4 * M * L ≤ N := by
    have : (4 * M * L : ℝ) ≤ (N : ℝ) := by linarith only [hML]
    exact_mod_cast this
  have hD_le_N : D ≤ N := by
    have h1 : (D : ℝ) ≤ Real.sqrt ((M * L : ℕ) : ℝ) := by
      have hden : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (C_coef + (2 ^ k : ℕ) + A / 2 + 2) :=
        Real.one_le_rpow (by linarith only [hlogN_ge2]) (by positivity)
      exact hD.trans (div_le_self (Real.sqrt_nonneg _) hden)
    have h2 : Real.sqrt ((M * L : ℕ) : ℝ) ≤ (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN_ge2
      have hsq : ((M * L : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by push_cast; nlinarith only [hML, hN1]
      exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
    exact_mod_cast h1.trans h2
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hML_pos : (0 : ℝ) < ((M * L : ℕ) : ℝ) := by positivity
  have hcorner_sq := corner_A_D_sq_bound hA hC hN_ge2 hlogN_ge2 hD_le_N hD hc
  have hcs_row : ∀ m ∈ Finset.Ioc M (2 * M),
      ((∑ n ∈ Finset.Ioc L (2 * L), A_D D N c m n) / (L : ℝ)) ^ 2 ≤
        (∑ n ∈ Finset.Ioc L (2 * L), (A_D D N c m n) ^ 2) / (L : ℝ) := by
    intro m _
    have h1 := sq_sum_le_card_mul_sum_sq' (Finset.Ioc L (2 * L)) (fun n => A_D D N c m n)
    have hcard : (Finset.Ioc L (2 * L)).card = L := by rw [Nat.card_Ioc]; omega
    rw [hcard] at h1
    rw [div_pow, div_le_div_iff₀ (pow_pos hL_rpos 2) hL_rpos]
    nlinarith only [h1, hL_rpos]
  have hbox2 :
      (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L), (A_D D N c m n) ^ 2) / ((M * L : ℕ) : ℝ) ≤
        K_row * (Real.log (N : ℝ)) ^ E_row := by
    have hpt : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc L (2 * L),
        (A_D D N c m n) ^ 2 ≤
          (Real.log (N : ℝ)) ^ (2 * C_coef) *
            (if m * n < N then (tau (N - m * n) : ℝ) ^ (2 * k + 2) else 0) +
          (if m = 2 * M ∧ n = 2 * L then (A_D D N c (2 * M) (2 * L)) ^ 2 else 0) := by
      intro m hm n hn
      by_cases hlt : m * n < N
      · rw [if_pos hlt]
        have habs := A_D_abs_le_tau_shifted (D := D) hN_ge2 hc hlt
        have hsq : (A_D D N c m n) ^ 2 ≤
            (Real.log (N : ℝ)) ^ (2 * C_coef) * (tau (N - m * n) : ℝ) ^ (2 * k + 2) := by
          rw [← sq_abs]
          calc
            |A_D D N c m n| ^ 2 ≤ ((tau (N - m * n) : ℝ) ^ (k + 1) * (Real.log (N : ℝ)) ^ C_coef) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = (Real.log (N : ℝ)) ^ (2 * C_coef) * (tau (N - m * n) : ℝ) ^ (2 * k + 2) := by
                rw [mul_pow, ← pow_mul, show (k + 1) * 2 = 2 * k + 2 by ring,
                  ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ C_coef) 2,
                  ← Real.rpow_mul (by linarith only [hlogN_ge2])]
                ring_nf
        have hnn : (0 : ℝ) ≤ if m = 2 * M ∧ n = 2 * L then (A_D D N c (2 * M) (2 * L)) ^ 2 else 0 := by
          split_ifs <;> positivity
        linarith only [hsq, hnn]
      · have hm_le : m ≤ 2 * M := (Finset.mem_Ioc.mp hm).2
        have hn_le : n ≤ 2 * L := (Finset.mem_Ioc.mp hn).2
        have h4eq : (2 * M) * (2 * L) = 4 * M * L := by ring
        have hc2 : m = 2 * M ∧ n = 2 * L := by
          constructor
          · by_contra hne
            have hlt_m : m < 2 * M := lt_of_le_of_ne hm_le hne
            have hlt' : m * n < (2 * M) * (2 * L) :=
              (Nat.mul_lt_mul_of_pos_right hlt_m (by have := (Finset.mem_Ioc.mp hn).1; omega)).trans_le
                (Nat.mul_le_mul_left (2 * M) hn_le)
            omega
          · by_contra hne
            have hlt_n : n < 2 * L := lt_of_le_of_ne hn_le hne
            have hlt' : m * n < (2 * M) * (2 * L) :=
              (Nat.mul_le_mul_right n hm_le).trans_lt
                (Nat.mul_lt_mul_of_pos_left hlt_n (by omega))
            omega
        rw [if_neg hlt, mul_zero, zero_add, if_pos hc2, hc2.1, hc2.2]
    have h1 := Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun n hn => hpt m hm n hn))
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hcsum :
        ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L),
            (if m = 2 * M ∧ n = 2 * L then (A_D D N c (2 * M) (2 * L)) ^ 2 else 0) =
          (A_D D N c (2 * M) (2 * L)) ^ 2 := by
      have hm2 : 2 * M ∈ Finset.Ioc M (2 * M) := Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩
      have hn2 : 2 * L ∈ Finset.Ioc L (2 * L) := Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩
      rw [Finset.sum_eq_single (2 * M)]
      · rw [Finset.sum_eq_single (2 * L)]
        · simp
        · intro n _ hne; simp [hne]
        · intro hnot; exact absurd hn2 hnot
      · intro m _ hne; apply Finset.sum_eq_zero; intro n _; simp [hne]
      · intro hnot; exact absurd hm2 hnot
    have hmom2_bd := hmom2 N M L hN hM hL hML
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN_ge2]
    have h1_le_E : (1 : ℝ) / (Real.log (N : ℝ)) ^ A ≤ (Real.log (N : ℝ)) ^ E_row := by
      have h1 : (1 : ℝ) / (Real.log (N : ℝ)) ^ A ≤ 1 :=
        (div_le_one (by positivity)).mpr (Real.one_le_rpow (by linarith only [hlogN_ge2]) hA.le)
      have h2 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ E_row :=
        Real.one_le_rpow (by linarith only [hlogN_ge2]) (by dsimp [E_row]; positivity)
      linarith only [h1, h2]
    calc
      (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L), (A_D D N c m n) ^ 2) / ((M * L : ℕ) : ℝ)
        ≤ ((Real.log (N : ℝ)) ^ (2 * C_coef) *
              (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L),
                if m * n < N then (tau (N - m * n) : ℝ) ^ (2 * k + 2) else 0) +
            (A_D D N c (2 * M) (2 * L)) ^ 2) / ((M * L : ℕ) : ℝ) := by
          rw [← hcsum]; exact div_le_div_of_nonneg_right h1 hML_pos.le
      _ = (Real.log (N : ℝ)) ^ (2 * C_coef) *
            ((∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L),
                if m * n < N then (tau (N - m * n) : ℝ) ^ (2 * k + 2) else 0) / ((M * L : ℕ) : ℝ)) +
          (A_D D N c (2 * M) (2 * L)) ^ 2 / ((M * L : ℕ) : ℝ) := by
          field_simp [hML_pos.ne']
      _ ≤ (Real.log (N : ℝ)) ^ (2 * C_coef) * (Cm2 * (Real.log (N : ℝ)) ^ Em2) +
          (2 : ℝ) ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A := by
          have hc_div : (A_D D N c (2 * M) (2 * L)) ^ 2 / ((M * L : ℕ) : ℝ) ≤
              (2 : ℝ) ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A := by
            rw [div_le_iff₀ hML_pos]; linarith only [hcorner_sq]
          exact add_le_add (mul_le_mul_of_nonneg_left hmom2_bd (by positivity)) hc_div
      _ = Cm2 * (Real.log (N : ℝ)) ^ E_row + (2 : ℝ) ^ (2 ^ (k + 1) + 2) * (1 / (Real.log (N : ℝ)) ^ A) := by
          dsimp [E_row]
          rw [← Real.rpow_natCast (Real.log (N : ℝ)) Em2, add_comm (Em2 : ℝ),
            Real.rpow_add hlogN_pos]
          ring
      _ ≤ Cm2 * (Real.log (N : ℝ)) ^ E_row + (2 : ℝ) ^ (2 ^ (k + 1) + 2) * (Real.log (N : ℝ)) ^ E_row :=
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1_le_E (by positivity)))
      _ = K_row * (Real.log (N : ℝ)) ^ E_row := by dsimp [K_row]; ring
  calc
    (∑ m ∈ Finset.Ioc M (2 * M),
        ((∑ n ∈ Finset.Ioc L (2 * L), A_D D N c m n) / (L : ℝ)) ^ 2) / (M : ℝ)
      ≤ (∑ m ∈ Finset.Ioc M (2 * M),
          (∑ n ∈ Finset.Ioc L (2 * L), (A_D D N c m n) ^ 2) / (L : ℝ)) / (M : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum hcs_row) hM_rpos.le
    _ = (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L), (A_D D N c m n) ^ 2) / ((M * L : ℕ) : ℝ) := by
        rw [← Finset.sum_div, div_div, Nat.cast_mul, mul_comm (L : ℝ)]
    _ ≤ K_row * (Real.log (N : ℝ)) ^ E_row := hbox2

private lemma box_high_tau_m_tail_part (δ A C_coef : ℝ) (k : ℕ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hA : 0 < A) (hC : 0 ≤ C_coef) :
    ∃ (B_m K_tail N₀ : ℝ), 0 < B_m ∧ 0 < K_tail ∧ Real.exp 2 ≤ N₀ ∧
      ∀ (N M L D : ℕ) (c : ℕ → ℝ),
        N₀ ≤ (N : ℝ) → (N : ℝ) ^ δ ≤ (M : ℝ) → (N : ℝ) ^ δ ≤ (L : ℝ) →
        (M : ℝ) * (L : ℝ) ≤ (N : ℝ) / 4 →
        (D : ℝ) ≤ Real.sqrt ((M * L : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ (C_coef + (2 ^ k : ℕ) + A / 2 + 2) →
        (∀ r : ℕ, 1 ≤ r → |c r| ≤ ((tau r : ℝ) ^ k) * (Real.log (N : ℝ)) ^ C_coef) →
        (∑ m ∈ (Finset.Ioc M (2 * M)).filter (fun m => (Real.log (N : ℝ)) ^ B_m < (tau m : ℝ)),
            (∑ n ∈ Finset.Ioc L (2 * L), A_D D N c m n * (ArithmeticFunction.moebius n : ℝ)) ^ 2) / (M : ℝ) ≤
          K_tail * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by
  obtain ⟨Cm4, Em4, N04, hCm4, hN04, hmom4⟩ := box_shifted_divisor_moment δ (4 * k + 4) hδ0 hδ1
  let E4 : ℝ := (Em4 : ℝ) + 4 * C_coef
  let B_m : ℝ := E4 + 2 * A + 2
  let K_tail : ℝ := 2 * Real.sqrt (6 * Cm4) + 2 * (2 : ℝ) ^ (2 ^ (k + 1) + 2)
  refine ⟨B_m, K_tail, N04, by dsimp [B_m, E4]; positivity, by dsimp [K_tail]; positivity, hN04, ?_⟩
  intro N M L D c hN4_le hM hL hML hD hc
  have hN_e2 : Real.exp 2 ≤ (N : ℝ) := hN04.trans hN4_le
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hN_e2
  have hN_ge2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ (N : ℝ) := by
      have := Real.exp_one_gt_d9
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact_mod_cast this
  have hM_pos : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN_ge2) hδ0.le
    exact_mod_cast h1.trans hM
  have hL_pos : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN_ge2) hδ0.le
    exact_mod_cast h1.trans hL
  have h4ML : 4 * M * L ≤ N := by
    have : (4 * M * L : ℝ) ≤ (N : ℝ) := by linarith only [hML]
    exact_mod_cast this
  have hD_le_N : D ≤ N := by
    have h1 : (D : ℝ) ≤ Real.sqrt ((M * L : ℕ) : ℝ) := by
      have hden : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (C_coef + (2 ^ k : ℕ) + A / 2 + 2) :=
        Real.one_le_rpow (by linarith only [hlogN_ge2]) (by positivity)
      exact hD.trans (div_le_self (Real.sqrt_nonneg _) hden)
    have h2 : Real.sqrt ((M * L : ℕ) : ℝ) ≤ (N : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN_ge2
      have hsq : ((M * L : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by push_cast; nlinarith only [hML, hN1]
      exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
    exact_mod_cast h1.trans h2
  have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hML_pos : (0 : ℝ) < ((M * L : ℕ) : ℝ) := by positivity
  have hcorner_sq := corner_A_D_sq_bound hA hC hN_ge2 hlogN_ge2 hD_le_N hD hc
  let S_hi := (Finset.Ioc M (2 * M)).filter (fun m => (Real.log (N : ℝ)) ^ B_m < (tau m : ℝ))
  have h2M_le_N : 2 * M ≤ N := by nlinarith only [h4ML, hL_pos]
  have htau_m_sum : ∑ m ∈ Finset.Ioc M (2 * M), (tau m : ℝ) ≤ 6 * (M : ℝ) * Real.log (N : ℝ) :=
    sum_tau_Ioc_le hM_pos h2M_le_N hlogN_ge2
  have hcard_hi : (S_hi.card : ℝ) / (M : ℝ) ≤ 6 * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ B_m := by
    have h1 : (S_hi.card : ℝ) * (Real.log (N : ℝ)) ^ B_m ≤ ∑ m ∈ S_hi, (tau m : ℝ) := by
      calc
        (S_hi.card : ℝ) * (Real.log (N : ℝ)) ^ B_m
          = ∑ _m ∈ S_hi, (Real.log (N : ℝ)) ^ B_m := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ S_hi, (tau m : ℝ) :=
            Finset.sum_le_sum (fun m hm => (Finset.mem_filter.mp hm).2.le)
    have h2 : ∑ m ∈ S_hi, (tau m : ℝ) ≤ 6 * (M : ℝ) * Real.log (N : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans htau_m_sum
    rw [div_le_div_iff₀ hM_rpos (by positivity)]
    nlinarith only [h1, h2]
  let A' (m n : ℕ) : ℝ := if m * n < N then A_D D N c m n else 0
  let A_eq (m n : ℕ) : ℝ := if m * n < N then 0 else A_D D N c m n
  have hrow_split : ∀ m ∈ S_hi,
      (∑ n ∈ Finset.Ioc L (2 * L), A_D D N c m n * (ArithmeticFunction.moebius n : ℝ)) ^ 2 ≤
        2 * ((L : ℝ) * ∑ n ∈ Finset.Ioc L (2 * L), (A' m n) ^ 2) +
        2 * (if m = 2 * M then (A_D D N c (2 * M) (2 * L)) ^ 2 else 0) := by
    intro m hm
    have hmI : m ∈ Finset.Ioc M (2 * M) := (Finset.mem_filter.mp hm).1
    have hsum_eq : ∑ n ∈ Finset.Ioc L (2 * L), A_D D N c m n * (ArithmeticFunction.moebius n : ℝ) =
        (∑ n ∈ Finset.Ioc L (2 * L), A' m n * (ArithmeticFunction.moebius n : ℝ)) +
        (∑ n ∈ Finset.Ioc L (2 * L), A_eq m n * (ArithmeticFunction.moebius n : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro n _
      dsimp [A', A_eq]; split_ifs <;> ring
    rw [hsum_eq]
    have hsq2 : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := fun u v => by
      nlinarith [sq_nonneg (u - v)]
    have hcs1 : (∑ n ∈ Finset.Ioc L (2 * L), A' m n * (ArithmeticFunction.moebius n : ℝ)) ^ 2 ≤
        (L : ℝ) * ∑ n ∈ Finset.Ioc L (2 * L), (A' m n) ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq' (Finset.Ioc L (2 * L))
        (fun n => A' m n * (ArithmeticFunction.moebius n : ℝ))
      have hcard : (Finset.Ioc L (2 * L)).card = L := by rw [Nat.card_Ioc]; omega
      rw [hcard] at h1
      apply h1.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum; intro n _
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (moebius_real_sq_le_one n)
    have h4eq : (2 * M) * (2 * L) = 4 * M * L := by ring
    have hcs2 : (∑ n ∈ Finset.Ioc L (2 * L), A_eq m n * (ArithmeticFunction.moebius n : ℝ)) ^ 2 ≤
        if m = 2 * M then (A_D D N c (2 * M) (2 * L)) ^ 2 else 0 := by
      by_cases hm2 : m = 2 * M
      · rw [if_pos hm2]
        have hsingle : ∑ n ∈ Finset.Ioc L (2 * L), A_eq m n * (ArithmeticFunction.moebius n : ℝ) =
            A_eq (2 * M) (2 * L) * (ArithmeticFunction.moebius (2 * L) : ℝ) := by
          have hn2 : 2 * L ∈ Finset.Ioc L (2 * L) := Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩
          rw [Finset.sum_eq_single (2 * L)]
          · rw [hm2]
          · intro n hn hne
            have hn_lt : n < 2 * L := lt_of_le_of_ne (Finset.mem_Ioc.mp hn).2 hne
            have hlt : m * n < N := by
              rw [hm2]
              exact (Nat.mul_lt_mul_of_pos_left hn_lt (by omega)).trans_le (h4eq.le.trans h4ML)
            simp [A_eq, hlt]
          · intro hnot; exact absurd hn2 hnot
        rw [hsingle, mul_pow]
        have hAeq_le : (A_eq (2 * M) (2 * L)) ^ 2 ≤ (A_D D N c (2 * M) (2 * L)) ^ 2 := by
          dsimp [A_eq]
          by_cases hlt : (2 * M) * (2 * L) < N
          · rw [if_pos hlt, zero_pow (by norm_num)]; exact sq_nonneg _
          · rw [if_neg hlt]
        exact (mul_le_of_le_one_right (sq_nonneg _) (moebius_real_sq_le_one _)).trans hAeq_le
      · rw [if_neg hm2]
        have hzero : ∑ n ∈ Finset.Ioc L (2 * L), A_eq m n * (ArithmeticFunction.moebius n : ℝ) = 0 := by
          apply Finset.sum_eq_zero; intro n hn
          have hm_lt : m < 2 * M := lt_of_le_of_ne (Finset.mem_Ioc.mp hmI).2 hm2
          have hn_le : n ≤ 2 * L := (Finset.mem_Ioc.mp hn).2
          have hlt : m * n < N :=
            ((Nat.mul_lt_mul_of_pos_right hm_lt (by have := (Finset.mem_Ioc.mp hn).1; omega)).trans_le
              (Nat.mul_le_mul_left (2 * M) hn_le)).trans_le (h4eq.le.trans h4ML)
          simp [A_eq, hlt]
        rw [hzero]; simp
    exact (hsq2 _ _).trans (add_le_add (mul_le_mul_of_nonneg_left hcs1 (by norm_num))
      (mul_le_mul_of_nonneg_left hcs2 (by norm_num)))
  have hA4_box :
      (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L), (A' m n) ^ 4) / ((M * L : ℕ) : ℝ) ≤
        Cm4 * (Real.log (N : ℝ)) ^ E4 := by
    have hpt4 : ∀ m ∈ Finset.Ioc M (2 * M), ∀ n ∈ Finset.Ioc L (2 * L),
        (A' m n) ^ 4 ≤ (Real.log (N : ℝ)) ^ (4 * C_coef) *
          (if m * n < N then (tau (N - m * n) : ℝ) ^ (4 * k + 4) else 0) := by
      intro m _ n _
      dsimp [A']
      split_ifs with hlt
      · have habs := A_D_abs_le_tau_shifted (D := D) hN_ge2 hc hlt
        have h4 : (A_D D N c m n) ^ 4 = |A_D D N c m n| ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
        rw [h4]
        calc
          |A_D D N c m n| ^ 4 ≤ ((tau (N - m * n) : ℝ) ^ (k + 1) * (Real.log (N : ℝ)) ^ C_coef) ^ 4 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 4
          _ = (Real.log (N : ℝ)) ^ (4 * C_coef) * (tau (N - m * n) : ℝ) ^ (4 * k + 4) := by
              rw [mul_pow, ← pow_mul, show (k + 1) * 4 = 4 * k + 4 by ring,
                ← Real.rpow_natCast ((Real.log (N : ℝ)) ^ C_coef) 4,
                ← Real.rpow_mul (by linarith only [hlogN_ge2])]
              ring_nf
      · simp
    have hmom4_bd := hmom4 N M L hN4_le hM hL hML
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN_ge2]
    calc
      (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L), (A' m n) ^ 4) / ((M * L : ℕ) : ℝ)
        ≤ ((Real.log (N : ℝ)) ^ (4 * C_coef) *
            ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L),
              if m * n < N then (tau (N - m * n) : ℝ) ^ (4 * k + 4) else 0) / ((M * L : ℕ) : ℝ) := by
          apply div_le_div_of_nonneg_right _ hML_pos.le
          have h1 := Finset.sum_le_sum (fun m hm => Finset.sum_le_sum (fun n hn => hpt4 m hm n hn))
          simp_rw [← Finset.mul_sum] at h1
          exact h1
      _ = (Real.log (N : ℝ)) ^ (4 * C_coef) *
            ((∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L),
              if m * n < N then (tau (N - m * n) : ℝ) ^ (4 * k + 4) else 0) / ((M * L : ℕ) : ℝ)) := by ring
      _ ≤ (Real.log (N : ℝ)) ^ (4 * C_coef) * (Cm4 * (Real.log (N : ℝ)) ^ Em4) :=
          mul_le_mul_of_nonneg_left hmom4_bd (by positivity)
      _ = Cm4 * (Real.log (N : ℝ)) ^ E4 := by
          dsimp [E4]
          rw [← Real.rpow_natCast (Real.log (N : ℝ)) Em4, add_comm (Em4 : ℝ), Real.rpow_add hlogN_pos]
          ring
  have hA2_hi :
      (∑ m ∈ S_hi, ∑ n ∈ Finset.Ioc L (2 * L), (A' m n) ^ 2) / ((M * L : ℕ) : ℝ) ≤
        Real.sqrt (6 * Cm4) / (Real.log (N : ℝ)) ^ A := by
    have hcs := sq_sum_le_card_mul_sum_sq' (S_hi ×ˢ Finset.Ioc L (2 * L))
      (fun p : ℕ × ℕ => (A' p.1 p.2) ^ 2)
    rw [Finset.sum_product, Finset.sum_product, Finset.card_product] at hcs
    have hcardL : (Finset.Ioc L (2 * L)).card = L := by rw [Nat.card_Ioc]; omega
    rw [hcardL] at hcs
    have hsub_A4 :
        ∑ m ∈ S_hi, ∑ n ∈ Finset.Ioc L (2 * L), ((A' m n) ^ 2) ^ 2 ≤
          ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L), (A' m n) ^ 4 := by
      calc
        ∑ m ∈ S_hi, ∑ n ∈ Finset.Ioc L (2 * L), ((A' m n) ^ 2) ^ 2
          = ∑ m ∈ S_hi, ∑ n ∈ Finset.Ioc L (2 * L), (A' m n) ^ 4 := by
            apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl; intro n _; ring
        _ ≤ ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L), (A' m n) ^ 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith only [hlogN_ge2]
    have hsq_div :
        ((∑ m ∈ S_hi, ∑ n ∈ Finset.Ioc L (2 * L), (A' m n) ^ 2) / ((M * L : ℕ) : ℝ)) ^ 2 ≤
          (6 * Cm4) / ((Real.log (N : ℝ)) ^ A) ^ 2 := by
      have h1 : ((∑ m ∈ S_hi, ∑ n ∈ Finset.Ioc L (2 * L), (A' m n) ^ 2) / ((M * L : ℕ) : ℝ)) ^ 2 ≤
          ((S_hi.card : ℝ) / (M : ℝ)) *
            ((∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L), (A' m n) ^ 4) / ((M * L : ℕ) : ℝ)) := by
        rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (pow_pos hML_pos 2) (mul_pos hM_rpos hML_pos)]
        have h2 := hcs.trans (mul_le_mul_of_nonneg_left hsub_A4 (by positivity))
        push_cast at h2 ⊢
        calc
          (∑ m ∈ S_hi, ∑ n ∈ Finset.Ioc L (2 * L), A' m n ^ 2) ^ 2 * ((M : ℝ) * ((M : ℝ) * (L : ℝ)))
            ≤ ((S_hi.card : ℝ) * (L : ℝ) *
                ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L), A' m n ^ 4) *
                ((M : ℝ) * ((M : ℝ) * (L : ℝ))) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (S_hi.card : ℝ) * (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L), A' m n ^ 4) *
                ((M : ℝ) * (L : ℝ)) ^ 2 := by ring
      have hexp_drop :
          (Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ B_m) * (Real.log (N : ℝ)) ^ E4 ≤
            1 / ((Real.log (N : ℝ)) ^ A) ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        rw [← Real.rpow_natCast ((Real.log (N : ℝ)) ^ A) 2, ← Real.rpow_mul hlogN_pos.le]
        conv_lhs => enter [1, 1]; rw [← Real.rpow_one (Real.log (N : ℝ))]
        rw [← Real.rpow_add hlogN_pos, ← Real.rpow_add hlogN_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogN_ge2])
          (by dsimp [B_m]; push_cast; linarith only [hA, hC])
      have hA4_nn : 0 ≤ (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc L (2 * L), (A' m n) ^ 4) / ((M * L : ℕ) : ℝ) :=
        div_nonneg (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))) hML_pos.le
      have hcard_rhs_nn : 0 ≤ 6 * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ B_m :=
        div_nonneg (mul_nonneg (by norm_num) hlogN_pos.le) (Real.rpow_nonneg hlogN_pos.le _)
      calc
        _ ≤ (6 * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ B_m) * (Cm4 * (Real.log (N : ℝ)) ^ E4) :=
            h1.trans (mul_le_mul hcard_hi hA4_box hA4_nn hcard_rhs_nn)
        _ = (6 * Cm4) * ((Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ B_m) * (Real.log (N : ℝ)) ^ E4) := by ring
        _ ≤ (6 * Cm4) * (1 / ((Real.log (N : ℝ)) ^ A) ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_drop (mul_nonneg (by norm_num) hCm4.le)
        _ = (6 * Cm4) / ((Real.log (N : ℝ)) ^ A) ^ 2 := by ring
    have hsqrt := Real.sqrt_le_sqrt hsq_div
    rw [Real.sqrt_sq (div_nonneg (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))) hML_pos.le),
      Real.sqrt_div (mul_nonneg (by norm_num) hCm4.le), Real.sqrt_sq (Real.rpow_nonneg hlogN_pos.le _)] at hsqrt
    exact hsqrt
  have hcorner_hi :
      (∑ m ∈ S_hi, if m = 2 * M then (A_D D N c (2 * M) (2 * L)) ^ 2 else 0) / (M : ℝ) ≤
        (2 : ℝ) ^ (2 ^ (k + 1) + 2) * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by
    have hsum_le : (∑ m ∈ S_hi, if m = 2 * M then (A_D D N c (2 * M) (2 * L)) ^ 2 else 0) ≤
        (A_D D N c (2 * M) (2 * L)) ^ 2 := by
      by_cases hm2 : 2 * M ∈ S_hi
      · rw [Finset.sum_eq_single (2 * M)]
        · simp
        · intro m _ hne; simp [hne]
        · intro hnot; exact absurd hm2 hnot
      · rw [Finset.sum_eq_zero]
        · exact sq_nonneg _
        · intro m hm; rw [if_neg (fun (heq : m = 2 * M) => hm2 (heq ▸ hm))]
    have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
    calc
      _ ≤ (A_D D N c (2 * M) (2 * L)) ^ 2 / (M : ℝ) := div_le_div_of_nonneg_right hsum_le hM_rpos.le
      _ ≤ (((M * L : ℕ) : ℝ) * ((2 : ℝ) ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A)) / (M : ℝ) :=
          div_le_div_of_nonneg_right hcorner_sq hM_rpos.le
      _ = (L : ℝ) * ((2 : ℝ) ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A) := by
          push_cast; field_simp [hM_rpos.ne']
      _ ≤ ((L : ℝ) ^ 2) * ((2 : ℝ) ^ (2 ^ (k + 1) + 2) / (Real.log (N : ℝ)) ^ A) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith only [hL_ge1]
      _ = (2 : ℝ) ^ (2 ^ (k + 1) + 2) * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by ring
  have hsum_row := Finset.sum_le_sum hrow_split
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_row
  calc
    (∑ m ∈ S_hi,
        (∑ n ∈ Finset.Ioc L (2 * L), A_D D N c m n * (ArithmeticFunction.moebius n : ℝ)) ^ 2) / (M : ℝ)
      ≤ (2 * ((L : ℝ) * ∑ m ∈ S_hi, ∑ n ∈ Finset.Ioc L (2 * L), (A' m n) ^ 2) +
          2 * ∑ m ∈ S_hi, if m = 2 * M then (A_D D N c (2 * M) (2 * L)) ^ 2 else 0) / (M : ℝ) :=
        div_le_div_of_nonneg_right hsum_row hM_rpos.le
    _ = 2 * ((L : ℝ) ^ 2) * ((∑ m ∈ S_hi, ∑ n ∈ Finset.Ioc L (2 * L), (A' m n) ^ 2) / ((M * L : ℕ) : ℝ)) +
        2 * ((∑ m ∈ S_hi, if m = 2 * M then (A_D D N c (2 * M) (2 * L)) ^ 2 else 0) / (M : ℝ)) := by
        push_cast; field_simp [hM_rpos.ne', hL_rpos.ne']
    _ ≤ 2 * ((L : ℝ) ^ 2) * (Real.sqrt (6 * Cm4) / (Real.log (N : ℝ)) ^ A) +
        2 * ((2 : ℝ) ^ (2 ^ (k + 1) + 2) * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A) :=
        (add_le_add (mul_le_mul_of_nonneg_left hA2_hi (by positivity))
          (mul_le_mul_of_nonneg_left hcorner_hi (by norm_num)))
    _ = K_tail * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A := by dsimp [K_tail]; ring

/-- Box fourth-moment and high-`tau(m)` + `rowMean` bounds via Landrat. -/
theorem box_rowMean_and_high_tau_m_bounds (δ A C_coef : ℝ) (k : ℕ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hA : 0 < A) (hC : 0 ≤ C_coef) :
    ∃ (B_m K_row E_row K_tail N₀ : ℝ),
      0 < B_m ∧ 0 < K_row ∧ 0 ≤ E_row ∧ 0 < K_tail ∧ Real.exp 2 ≤ N₀ ∧
      ∀ (N M L D : ℕ) (c : ℕ → ℝ),
        N₀ ≤ (N : ℝ) → (N : ℝ) ^ δ ≤ (M : ℝ) → (N : ℝ) ^ δ ≤ (L : ℝ) →
        (M : ℝ) * (L : ℝ) ≤ (N : ℝ) / 4 →
        (D : ℝ) ≤ Real.sqrt ((M * L : ℕ) : ℝ) / (Real.log (N : ℝ)) ^ (C_coef + (2 ^ k : ℕ) + A / 2 + 2) →
        (∀ r : ℕ, 1 ≤ r → |c r| ≤ ((tau r : ℝ) ^ k) * (Real.log (N : ℝ)) ^ C_coef) →
        ((∑ m ∈ Finset.Ioc M (2 * M),
            ((∑ n ∈ Finset.Ioc L (2 * L), A_D D N c m n) / (L : ℝ)) ^ 2) / (M : ℝ) ≤
            K_row * (Real.log (N : ℝ)) ^ E_row) ∧
        ((∑ m ∈ (Finset.Ioc M (2 * M)).filter (fun m => (Real.log (N : ℝ)) ^ B_m < (tau m : ℝ)),
            (∑ n ∈ Finset.Ioc L (2 * L), A_D D N c m n * (ArithmeticFunction.moebius n : ℝ)) ^ 2) / (M : ℝ) ≤
            K_tail * ((L : ℝ) ^ 2) / (Real.log (N : ℝ)) ^ A) := by
  obtain ⟨K_row, E_row, N01, hKrow, hErow, hN01, hp1⟩ :=
    box_rowMean_second_moment_part δ A C_coef k hδ0 hδ1 hA hC
  obtain ⟨B_m, K_tail, N02, hBm, hKtail, hN02, hp2⟩ :=
    box_high_tau_m_tail_part δ A C_coef k hδ0 hδ1 hA hC
  refine ⟨B_m, K_row, E_row, K_tail, max N01 N02, hBm, hKrow, hErow, hKtail,
    le_trans hN01 (le_max_left _ _), fun N M L D c hN hM hL hML hD hc =>
      ⟨hp1 N M L D c ((le_max_left _ _).trans hN) hM hL hML hD hc,
       hp2 N M L D c ((le_max_right _ _).trans hN) hM hL hML hD hc⟩⟩

/-- Filtered character-conductor band of `∑_{n ∈ Ioc L (2L)} A_D(m, n) * μ(n)`. -/
noncomputable def H_band (D N L : ℕ) (P : ℕ → Prop) [DecidablePred P] (c : ℕ → ℝ) (m : ℕ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 D,
    let t := Nat.gcd r N
    let r' := r / t
    let N' := N / t
    ((c r : ℂ) / (Nat.totient r' : ℂ)) *
      ∑ a ∈ t.divisors,
        if (t / a) ∣ m then
          ∑ q ∈ r'.divisors.filter P,
            if hq0 : q = 0 then 0 else
              letI : NeZero q := ⟨hq0⟩
              ∑ χ ∈ primSet q,
                χ (N' : ZMod q)⁻¹ *
                (if Nat.Coprime (m / (t / a)) r' then χ ((m / (t / a) : ℕ) : ZMod q) else 0) *
                ∑ n ∈ Finset.Ioc L (2 * L),
                  if a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ Nat.Coprime (n / a) r' then
                    (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q)
                  else 0
        else 0

lemma H_full_eq_band_split {D N L Q₀ m : ℕ} {c : ℕ → ℝ} (hmN : m * (2 * L) ≤ N) :
    ((∑ n ∈ Finset.Ioc L (2 * L), A_D D N c m n * (ArithmeticFunction.moebius n : ℝ) : ℝ) : ℂ) =
      H_band D N L (fun q => q ≤ Q₀) c m + H_band D N L (fun q => ¬ q ≤ Q₀) c m := by
  classical
  have hband_add :
      H_band D N L (fun q => q ≤ Q₀) c m + H_band D N L (fun q => ¬ q ≤ Q₀) c m =
        H_band D N L (fun _ => True) c m := by
    unfold H_band
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hm_dvd : (Nat.gcd r N / a) ∣ m
    · rw [if_pos hm_dvd, if_pos hm_dvd, if_pos hm_dvd, Finset.filter_true]
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    · rw [if_neg hm_dvd, if_neg hm_dvd, if_neg hm_dvd, add_zero]
  rw [hband_add]
  -- Expand LHS into ∑ r ∈ Icc 1 D, c r * ∑ n, (if r ∣ N - mn then 1 else 0) * μ(n)
  have hlhs :
      ((∑ n ∈ Finset.Ioc L (2 * L), A_D D N c m n * (ArithmeticFunction.moebius n : ℝ) : ℝ) : ℂ) =
        ∑ r ∈ Finset.Icc 1 D, (c r : ℂ) *
          ∑ n ∈ Finset.Ioc L (2 * L),
            (if r ∣ (N - m * n) then (1 : ℂ) else 0) * (ArithmeticFunction.moebius n : ℂ) := by
    push_cast
    calc
      ∑ n ∈ Finset.Ioc L (2 * L),
          ((∑ r ∈ (Finset.Icc 1 D).filter (fun r => r ∣ (N - m * n)), c r : ℝ) : ℂ) *
            (ArithmeticFunction.moebius n : ℂ)
        = ∑ n ∈ Finset.Ioc L (2 * L), ∑ r ∈ Finset.Icc 1 D,
            (c r : ℂ) * ((if r ∣ (N - m * n) then (1 : ℂ) else 0) * (ArithmeticFunction.moebius n : ℂ)) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          push_cast
          rw [Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> ring
      _ = ∑ r ∈ Finset.Icc 1 D, ∑ n ∈ Finset.Ioc L (2 * L),
            (c r : ℂ) * ((if r ∣ (N - m * n) then (1 : ℂ) else 0) * (ArithmeticFunction.moebius n : ℂ)) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
  rw [hlhs]
  unfold H_band
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  let t := Nat.gcd r N
  let r' := r / t
  let N' := N / t
  have ht_pos : 1 ≤ t := Nat.gcd_pos_of_pos_left N hr1
  have hr'_pos : 1 ≤ r' := Nat.div_pos (Nat.le_of_dvd hr1 (Nat.gcd_dvd_left r N)) ht_pos
  have hcop_rN : Nat.Coprime r' N' := Nat.coprime_div_gcd_div_gcd ht_pos
  -- Rewrite each n term using dvd_sub_mul_eq_strat_sum + mod_eq_char_expand
  have hinner_n :
      ∑ n ∈ Finset.Ioc L (2 * L),
          (if r ∣ (N - m * n) then (1 : ℂ) else 0) * (ArithmeticFunction.moebius n : ℂ) =
        (1 / (Nat.totient r' : ℂ)) *
          ∑ a ∈ t.divisors,
            if (t / a) ∣ m then
              ∑ q ∈ r'.divisors.filter (fun _ => True),
                if hq0 : q = 0 then 0 else
                  letI : NeZero q := ⟨hq0⟩
                  ∑ χ ∈ primSet q,
                    χ (N' : ZMod q)⁻¹ *
                    (if Nat.Coprime (m / (t / a)) r' then χ ((m / (t / a) : ℕ) : ZMod q) else 0) *
                    ∑ n ∈ Finset.Ioc L (2 * L),
                      if a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ Nat.Coprime (n / a) r' then
                        (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q)
                      else 0
            else 0 := by
    calc
      ∑ n ∈ Finset.Ioc L (2 * L),
          (if r ∣ (N - m * n) then (1 : ℂ) else 0) * (ArithmeticFunction.moebius n : ℂ)
        = ∑ n ∈ Finset.Ioc L (2 * L), ∑ a ∈ t.divisors,
            (if a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ (t / a) ∣ m then
              (if (((m / (t / a)) * (n / a) : ℕ) : ZMod r') = (N' : ZMod r') then (1 : ℂ) else 0) *
                (ArithmeticFunction.moebius n : ℂ)
             else 0) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hmn : m * n ≤ N := (Nat.mul_le_mul_left m (Finset.mem_Ioc.mp hn).2).trans hmN
          rw [dvd_sub_mul_eq_strat_sum hr1 hmn, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs <;> simp_all [t, r', N']
      _ = ∑ a ∈ t.divisors, ∑ n ∈ Finset.Ioc L (2 * L),
            (if a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ (t / a) ∣ m then
              ((1 / (Nat.totient r' : ℂ)) *
                ∑ q ∈ r'.divisors,
                  if hq0 : q = 0 then 0 else
                    letI : NeZero q := ⟨hq0⟩
                    ∑ χ ∈ primSet q,
                      χ (N' : ZMod q)⁻¹ *
                      (if Nat.Coprime (m / (t / a)) r' then χ ((m / (t / a) : ℕ) : ZMod q) else 0) *
                      (if Nat.Coprime (n / a) r' then χ ((n / a : ℕ) : ZMod q) else 0)) *
                (ArithmeticFunction.moebius n : ℂ)
             else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun n _ => ?_
          by_cases hcond : a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ (t / a) ∣ m
          · rw [if_pos hcond, if_pos hcond]
            congr 1
            rw [mod_eq_char_expand hr'_pos hcop_rN (m / (t / a)) (n / a)]
            congr 1
            refine Finset.sum_congr rfl fun q hq_mem => ?_
            have hq : q ∣ r' := Nat.dvd_of_mem_divisors hq_mem
            have hq_ne : q ≠ 0 := (Nat.pos_of_dvd_of_pos hq hr'_pos).ne'
            rw [dif_pos hq, dif_neg hq_ne]
          · rw [if_neg hcond, if_neg hcond]
      _ = (1 / (Nat.totient r' : ℂ)) * ∑ a ∈ t.divisors,
            if (t / a) ∣ m then
              ∑ q ∈ r'.divisors.filter (fun _ => True),
                if hq0 : q = 0 then 0 else
                  letI : NeZero q := ⟨hq0⟩
                  ∑ χ ∈ primSet q,
                    χ (N' : ZMod q)⁻¹ *
                    (if Nat.Coprime (m / (t / a)) r' then χ ((m / (t / a) : ℕ) : ZMod q) else 0) *
                    ∑ n ∈ Finset.Ioc L (2 * L),
                      if a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ Nat.Coprime (n / a) r' then
                        (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q)
                      else 0
            else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases hm_dvd : (t / a) ∣ m
          · rw [if_pos hm_dvd, Finset.filter_true]
            have hpull :
                ∑ n ∈ Finset.Ioc L (2 * L),
                    (if a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ (t / a) ∣ m then
                      ((1 / (Nat.totient r' : ℂ)) *
                        ∑ q ∈ r'.divisors,
                          if hq0 : q = 0 then 0 else
                            letI : NeZero q := ⟨hq0⟩
                            ∑ χ ∈ primSet q,
                              χ (N' : ZMod q)⁻¹ *
                              (if Nat.Coprime (m / (t / a)) r' then χ ((m / (t / a) : ℕ) : ZMod q) else 0) *
                              (if Nat.Coprime (n / a) r' then χ ((n / a : ℕ) : ZMod q) else 0)) *
                        (ArithmeticFunction.moebius n : ℂ)
                     else 0) =
                  (1 / (Nat.totient r' : ℂ)) *
                    ∑ n ∈ Finset.Ioc L (2 * L), ∑ q ∈ r'.divisors,
                      if hq0 : q = 0 then 0 else
                        letI : NeZero q := ⟨hq0⟩
                        ∑ χ ∈ primSet q,
                          χ (N' : ZMod q)⁻¹ *
                          (if Nat.Coprime (m / (t / a)) r' then χ ((m / (t / a) : ℕ) : ZMod q) else 0) *
                          (if a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ Nat.Coprime (n / a) r' then
                            (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q)
                           else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => ?_
              by_cases hna : a ∣ n ∧ Nat.Coprime (n / a) (t / a)
              · rw [if_pos ⟨hna.1, hna.2, hm_dvd⟩, mul_assoc, Finset.sum_mul]
                congr 1
                refine Finset.sum_congr rfl fun q _ => ?_
                by_cases hq0 : q = 0
                · rw [dif_pos hq0, dif_pos hq0, zero_mul]
                · rw [dif_neg hq0, dif_neg hq0, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun χ _ => ?_
                  by_cases hcr : Nat.Coprime (n / a) r'
                  · have hcond3 : a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ Nat.Coprime (n / a) r' :=
                      ⟨hna.1, hna.2, hcr⟩
                    rw [if_pos hcr, if_pos hcond3]; ring
                  · have hnot3 : ¬ (a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ Nat.Coprime (n / a) r') :=
                      fun h => hcr h.2.2
                    rw [if_neg hcr, if_neg hnot3]; ring
              · have hnot1 : ¬ (a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ (t / a) ∣ m) :=
                  fun ⟨h1, h2, _⟩ => hna ⟨h1, h2⟩
                rw [if_neg hnot1]
                symm
                rw [mul_eq_zero]
                right
                apply Finset.sum_eq_zero; intro q _
                by_cases hq0 : q = 0
                · rw [dif_pos hq0]
                · rw [dif_neg hq0]
                  apply Finset.sum_eq_zero; intro χ _
                  have hnot2 : ¬ (a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ Nat.Coprime (n / a) r') :=
                    fun ⟨h1, h2, _⟩ => hna ⟨h1, h2⟩
                  rw [if_neg hnot2, mul_zero]
            rw [hpull]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hq0 : q = 0
            · simp_rw [dif_pos hq0]; simp
            · simp_rw [dif_neg hq0]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun χ _ => (Finset.mul_sum _ _ _).symm
          · rw [if_neg hm_dvd, mul_zero]
            apply Finset.sum_eq_zero; intro n _
            have hnot : ¬ (a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ (t / a) ∣ m) :=
              fun ⟨_, _, h3⟩ => hm_dvd h3
            simp [hnot]
  rw [hinner_n]
  dsimp only [t, r', N']
  ring

/-- Inner `n`-sum reindexed as an omitted-Euler Moebius sum for `S = r.primeFactors`. -/
lemma inner_n_sum_eq_omitted_mobius {L r a q : ℕ} [NeZero q] (hr : 1 ≤ r) (ha : 1 ≤ a)
    (t r' : ℕ) (hfac : r = a * (t / a) * r') (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ Finset.Ioc L (2 * L),
        if a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ Nat.Coprime (n / a) r' then
          (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q)
        else 0) =
      (ArithmeticFunction.moebius a : ℂ) *
        ∑ k ∈ Finset.Ioc ⌊(L : ℝ) / (a : ℝ)⌋₊ ⌊2 * ((L : ℝ) / (a : ℝ))⌋₊,
          omittedMobiusCoeffs χ r.primeFactors k := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hfl1 : ⌊(L : ℝ) / (a : ℝ)⌋₊ = L / a := Nat.floor_div_eq_div L a
  have hfl2 : ⌊2 * ((L : ℝ) / (a : ℝ))⌋₊ = (2 * L) / a := by
    rw [show 2 * ((L : ℝ) / (a : ℝ)) = ((2 * L : ℕ) : ℝ) / (a : ℝ) by push_cast; ring]
    exact Nat.floor_div_eq_div (2 * L) a
  rw [hfl1, hfl2, Finset.mul_sum]
  have hbij :
      ∑ n ∈ (Finset.Ioc L (2 * L)).filter (fun n => a ∣ n),
          (if Nat.Coprime (n / a) (t / a) ∧ Nat.Coprime (n / a) r' then
            (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q) else 0) =
        ∑ k ∈ Finset.Ioc (L / a) ((2 * L) / a),
          (ArithmeticFunction.moebius a : ℂ) * omittedMobiusCoeffs χ r.primeFactors k := by
    refine Finset.sum_bij (fun n _ => n / a) ?_ ?_ ?_ ?_
    · intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hnI := Finset.mem_Ioc.mp hn'.1
      rw [Finset.mem_Ioc]
      rcases hn'.2 with ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left k (by omega)]
      constructor
      · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hnI.1)
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hnI.2)
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 := (Finset.mem_filter.mp hn₁).2
      have h2 := (Finset.mem_filter.mp hn₂).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro k hk
      have hkI := Finset.mem_Ioc.mp hk
      refine ⟨a * k, ?_, Nat.mul_div_cancel_left k (by omega)⟩
      rw [Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right a k⟩
      · have := (Nat.div_lt_iff_lt_mul (by omega)).mp hkI.1; linarith
      · have := (Nat.le_div_iff_mul_le (by omega)).mp hkI.2; linarith
    · intro n hn
      have hdvd : a ∣ n := (Finset.mem_filter.mp hn).2
      set k := n / a
      have hnk : n = a * k := (Nat.mul_div_cancel' hdvd).symm
      rw [hnk]
      have hcop_r_iff : (∀ p ∈ r.primeFactors, ¬ p ∣ k) ↔
          Nat.Coprime k a ∧ Nat.Coprime k (t / a) ∧ Nat.Coprime k r' := by
        have hcop_all : (∀ p ∈ r.primeFactors, ¬ p ∣ k) ↔ Nat.Coprime k r := by
          constructor
          · intro h
            rw [Nat.coprime_iff_gcd_eq_one]
            by_contra hne
            let p := (Nat.gcd k r).minFac
            have hp : Nat.Prime p := Nat.minFac_prime hne
            have hpk : p ∣ k := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left k r)
            have hpr : p ∣ r := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right k r)
            exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpr, by omega⟩) hpk
          · intro hcop p hp hpk
            have hpr : p ∣ r := Nat.dvd_of_mem_primeFactors hp
            have hpg : p ∣ Nat.gcd k r := Nat.dvd_gcd hpk hpr
            rw [hcop.gcd_eq_one] at hpg
            exact (Nat.prime_of_mem_primeFactors hp).not_isUnit (isUnit_of_dvd_one hpg)
        rw [hcop_all, hfac, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
        tauto
      unfold omittedMobiusCoeffs
      by_cases hcop_ka : Nat.Coprime k a
      · by_cases hrest : Nat.Coprime k (t / a) ∧ Nat.Coprime k r'
        · have hall : ∀ p ∈ r.primeFactors, ¬ p ∣ k := hcop_r_iff.mpr ⟨hcop_ka, hrest.1, hrest.2⟩
          rw [if_pos hrest, if_pos hall,
            ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_ka.symm]
          push_cast; ring
        · have hnot : ¬ (∀ p ∈ r.primeFactors, ¬ p ∣ k) := fun h =>
            let ⟨_, h2, h3⟩ := hcop_r_iff.mp h
            hrest ⟨h2, h3⟩
          rw [if_neg hrest, if_neg hnot, mul_zero]
      · have hnot_sf : ¬ Squarefree (a * k) := by
          intro hsf
          have hne : Nat.gcd k a ≠ 1 := fun h => hcop_ka (Nat.coprime_iff_gcd_eq_one.mpr h)
          let p := (Nat.gcd k a).minFac
          have hp : Nat.Prime p := Nat.minFac_prime hne
          have hpk : p ∣ k := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left k a)
          have hpa : p ∣ a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right k a)
          exact hp.not_isUnit (hsf p (mul_dvd_mul hpa hpk))
        have hmu0 : ArithmeticFunction.moebius (a * k) = 0 :=
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sf
        have hnot : ¬ (∀ p ∈ r.primeFactors, ¬ p ∣ k) := fun h => hcop_ka (hcop_r_iff.mp h).1
        rw [if_neg hnot, mul_zero]
        split_ifs <;> simp [hmu0]
  rw [← hbij, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases ha_n : a ∣ n
  · by_cases hrest : Nat.Coprime (n / a) (t / a) ∧ Nat.Coprime (n / a) r'
    · simp [ha_n, hrest.1, hrest.2]
    · have hnot : ¬ (a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ Nat.Coprime (n / a) r') :=
        fun ⟨_, h2, h3⟩ => hrest ⟨h2, h3⟩
      simp [ha_n, hrest, hnot]
  · simp [ha_n]

/-- Pointwise bound on `H_band` for small conductors `q ≤ Q₀` when `tau m ≤ (log N)^B_m`. -/
theorem H_small_pointwise_bound (δ A B_m B₀ C_star : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (hA : 0 < A) (hBm : 0 ≤ B_m) (hB₀ : 0 ≤ B₀) (hCs : 0 ≤ C_star) :
    ∃ (K N₀ : ℝ), 0 < K ∧ Real.exp 2 ≤ N₀ ∧
      ∀ (N M L D : ℕ) (c : ℕ → ℝ) (m : ℕ),
        N₀ ≤ (N : ℝ) → (N : ℝ) ^ δ ≤ (M : ℝ) → (N : ℝ) ^ δ ≤ (L : ℝ) →
        (M : ℝ) * (L : ℝ) ≤ (N : ℝ) / 4 → D ≤ N →
        (∀ r : ℕ, 1 ≤ r → |c r| ≤ (Real.log (N : ℝ)) ^ C_star) →
        m ∈ Finset.Ioc M (2 * M) → (tau m : ℝ) ≤ (Real.log (N : ℝ)) ^ B_m →
        ‖H_band D N L (fun q => q ≤ ⌊(Real.log (N : ℝ)) ^ B₀⌋₊) c m‖ ≤
          K * (L : ℝ) / (Real.log (N : ℝ)) ^ A := by
  let A_sw : ℝ := B_m + B₀ + C_star + A + 6
  obtain ⟨Csw, Nsw, hCsw, hNsw, hsw⟩ := omitted_euler_moebius_sw_Ioc (δ / 2) A_sw B₀
    (by linarith) (by dsimp [A_sw]; positivity) hB₀
  obtain ⟨Cdiv, hCdiv, hdiv⟩ := tau_le_rpow (δ / 4) (by linarith)
  obtain ⟨Npow, hNpow⟩ := Filter.eventually_atTop.mp
    (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow A_sw (by linarith : 0 < δ / 4))
  let N₀ : ℝ := max Nsw (max Npow (Real.exp 2))
  let K : ℝ := 12 * (Csw + Cdiv)
  refine ⟨K, N₀, by dsimp [K]; positivity, (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  intro N M L D c m hN hM hL hML hDN hc hm htaum
  have hN_sw : Nsw ≤ (N : ℝ) := (le_max_left _ _).trans hN
  have hN_pow : Npow ≤ (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN_e2 : Real.exp 2 ≤ (N : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hN_e2
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hN_ge2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ (N : ℝ) := by
      have := Real.exp_one_gt_d9
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hM_pos : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN_ge2) hδ0.le
    exact_mod_cast h1.trans hM
  have hL_pos : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast le_trans (by norm_num : 1 ≤ 2) hN_ge2) hδ0.le
    exact_mod_cast h1.trans hL
  have hm_pos : 1 ≤ m := by have := (Finset.mem_Ioc.mp hm).1; omega
  let Q₀ : ℕ := ⌊(Real.log (N : ℝ)) ^ B₀⌋₊
  have hQ₀_le : (Q₀ : ℝ) ≤ (Real.log (N : ℝ)) ^ B₀ := Nat.floor_le (by positivity)
  have hlog_pow_le : (Real.log (N : ℝ)) ^ A_sw ≤ (N : ℝ) ^ (δ / 4) := hNpow (N : ℝ) hN_pow
  -- Step 1: triangle inequality in H_band, bounding each (r, a, q, χ) inner n-sum
  have hinner_bd : ∀ r ∈ Finset.Icc 1 D, ∀ a ∈ (Nat.gcd r N).divisors,
      ∀ q ∈ (r / Nat.gcd r N).divisors.filter (fun q => q ≤ Q₀),
      ∀ (hq0 : q ≠ 0), letI : NeZero q := ⟨hq0⟩; ∀ χ ∈ primSet q,
      ‖∑ n ∈ Finset.Ioc L (2 * L),
          if a ∣ n ∧ Nat.Coprime (n / a) (Nat.gcd r N / a) ∧ Nat.Coprime (n / a) (r / Nat.gcd r N) then
            (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q)
          else 0‖ ≤
        (if (a : ℝ) ≤ (N : ℝ) ^ (δ / 2) then
          Csw * ((L : ℝ) / (a : ℝ)) / (Real.log (N : ℝ)) ^ A_sw
         else
          2 * (L : ℝ) / (N : ℝ) ^ (δ / 2)) := by
    intro r hr a ha q hq hq0 χ hχ
    letI : NeZero q := ⟨hq0⟩
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hrD : r ≤ D := (Finset.mem_Icc.mp hr).2
    have hrN : r ≤ N := hrD.trans hDN
    have ht_pos : 1 ≤ Nat.gcd r N := Nat.gcd_pos_of_pos_left N hr1
    have ha_dvd_t : a ∣ Nat.gcd r N := (Nat.mem_divisors.mp ha).1
    have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos ha_dvd_t ht_pos
    have hfac : r = a * (Nat.gcd r N / a) * (r / Nat.gcd r N) := by
      rw [Nat.mul_div_cancel' ha_dvd_t, Nat.mul_div_cancel' (Nat.gcd_dvd_left r N)]
    split_ifs with ha_sm
    · rw [inner_n_sum_eq_omitted_mobius hr1 ha1 (Nat.gcd r N) (r / Nat.gcd r N) hfac χ, norm_mul]
      have hmu_le : ‖(ArithmeticFunction.moebius a : ℂ)‖ ≤ 1 := moebius_norm_le_one a
      have hq_le : (q : ℝ) ≤ (Real.log (N : ℝ)) ^ B₀ :=
        (by exact_mod_cast (Finset.mem_filter.mp hq).2 : (q : ℝ) ≤ (Q₀ : ℝ)).trans hQ₀_le
      have hprim : χ.IsPrimitive := mem_primSet.mp hχ
      have hprod_pf : (∏ p ∈ r.primeFactors, p) ≤ N :=
        (Nat.le_of_dvd hr1 (Nat.prod_primeFactors_dvd r)).trans hrN
      have hx_lo : (N : ℝ) ^ (δ / 2) ≤ (L : ℝ) / (a : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast ha1 : (0 : ℝ) < (a : ℝ))]
        calc
          (N : ℝ) ^ (δ / 2) * (a : ℝ) ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2) :=
            mul_le_mul_of_nonneg_left ha_sm (by positivity)
          _ = (N : ℝ) ^ δ := by rw [← Real.rpow_add hN_pos]; ring_nf
          _ ≤ (L : ℝ) := hL
      have h2x_hi : 2 * ((L : ℝ) / (a : ℝ)) ≤ (N : ℝ) := by
        have h1 : (L : ℝ) / (a : ℝ) ≤ (L : ℝ) := div_le_self (by positivity) (by exact_mod_cast ha1)
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
        nlinarith
      have hsw_bd := hsw N q χ r.primeFactors ((L : ℝ) / (a : ℝ)) hN_sw hprim hq_le
        (fun p hp => Nat.prime_of_mem_primeFactors hp) hprod_pf hx_lo h2x_hi
      calc
        ‖(ArithmeticFunction.moebius a : ℂ)‖ *
            ‖∑ k ∈ Finset.Ioc ⌊(L : ℝ) / (a : ℝ)⌋₊ ⌊2 * ((L : ℝ) / (a : ℝ))⌋₊,
                omittedMobiusCoeffs χ r.primeFactors k‖
          ≤ 1 * (Csw * ((L : ℝ) / (a : ℝ)) / (Real.log (N : ℝ)) ^ A_sw) :=
            mul_le_mul hmu_le hsw_bd (norm_nonneg _) zero_le_one
        _ = Csw * ((L : ℝ) / (a : ℝ)) / (Real.log (N : ℝ)) ^ A_sw := one_mul _
    · have ha_big : (N : ℝ) ^ (δ / 2) < (a : ℝ) := lt_of_not_ge ha_sm
      have htri : ‖∑ n ∈ Finset.Ioc L (2 * L),
            if a ∣ n ∧ Nat.Coprime (n / a) (Nat.gcd r N / a) ∧ Nat.Coprime (n / a) (r / Nat.gcd r N) then
              (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q)
            else 0‖ ≤
          (((Finset.Ioc L (2 * L)).filter (fun n => a ∣ n)).card : ℝ) := by
        calc
          _ ≤ ∑ n ∈ Finset.Ioc L (2 * L),
                ‖if a ∣ n ∧ Nat.Coprime (n / a) (Nat.gcd r N / a) ∧ Nat.Coprime (n / a) (r / Nat.gcd r N) then
                  (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q) else 0‖ := norm_sum_le _ _
          _ ≤ ∑ n ∈ Finset.Ioc L (2 * L), (if a ∣ n then (1 : ℝ) else 0) := by
                apply Finset.sum_le_sum; intro n _
                split_ifs with h1 h2
                · rw [norm_mul]
                  have hm1 := moebius_norm_le_one n
                  have hχ1 := χ.norm_le_one ((n / a : ℕ) : ZMod q)
                  nlinarith [norm_nonneg (ArithmeticFunction.moebius n : ℂ), norm_nonneg (χ ((n / a : ℕ) : ZMod q))]
                · exact absurd h1.1 h2
                · simp
                · simp
          _ = (((Finset.Ioc L (2 * L)).filter (fun n => a ∣ n)).card : ℝ) := by
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_le : (((Finset.Ioc L (2 * L)).filter (fun n => a ∣ n)).card : ℝ) ≤ 2 * (L : ℝ) / (a : ℝ) := by
        by_cases ha2L : 2 * L < a
        · have hemp : (Finset.Ioc L (2 * L)).filter (fun n => a ∣ n) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro n hn hdvd
            have hnI := Finset.mem_Ioc.mp hn
            have : a ≤ n := Nat.le_of_dvd (by omega) hdvd
            omega
          rw [hemp]; simp; positivity
        · have ha_le_2L : (a : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast (not_lt.mp ha2L)
          have hfil : (Finset.Ioc L (2 * L)).filter (fun n => a ∣ n) =
              (Finset.Ioc L (2 * L)).filter (fun n => n % a = 0) := by
            ext n; simp [Nat.dvd_iff_mod_eq_zero]
          rw [hfil]
          have hc := card_Ioc_mod_eq_le L a 0 ha1
          have h1 : (1 : ℝ) ≤ 2 * (L : ℝ) / (a : ℝ) := (one_le_div (by exact_mod_cast ha1)).mpr ha_le_2L
          -- Actually use L/a + 1 ≤ 3L/a? Wait: if a = 2L, L/a + 1 = 1.5 > 2L/a = 1!
          -- Better: count directly in Ioc L (2L) gives ≤ (2L)/a ≤ 2L/a!
          have hsub : ((Finset.Ioc L (2 * L)).filter (fun n => n % a = 0)).image (fun n => n / a) ⊆
              Finset.Icc 1 ((2 * L) / a) := by
            intro k hk; rw [Finset.mem_image] at hk; rcases hk with ⟨n, hn, rfl⟩
            rw [Finset.mem_filter, Finset.mem_Ioc] at hn
            rw [Finset.mem_Icc]
            have hd : a ∣ n := Nat.dvd_of_mod_eq_zero hn.2
            exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) ha1, Nat.div_le_div_right hn.1.2⟩
          have hinj : Set.InjOn (fun n : ℕ => n / a)
              (((Finset.Ioc L (2 * L)).filter (fun n => n % a = 0)) : Set ℕ) := by
            intro x hx y hy hxy
            have hx' := Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
            have hy' := Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
            dsimp only at hxy
            rw [← Nat.mul_div_cancel' hx', ← Nat.mul_div_cancel' hy', hxy]
          have hcard2 : ((Finset.Ioc L (2 * L)).filter (fun n => n % a = 0)).card ≤ (2 * L) / a := by
            rw [← Finset.card_image_of_injOn hinj]
            exact (Finset.card_le_card hsub).trans (by simp)
          have hcast : (((Finset.Ioc L (2 * L)).filter (fun n => n % a = 0)).card : ℝ) ≤ (((2 * L) / a : ℕ) : ℝ) := by
            exact_mod_cast hcard2
          have hdiv_r : (((2 * L) / a : ℕ) : ℝ) ≤ ((2 * L : ℕ) : ℝ) / (a : ℝ) := Nat.cast_div_le
          push_cast at hdiv_r; linarith
      exact htri.trans (hcard_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ha_big.le))
  -- Step 2: Reindex r = a * b * q * u cleanly!
  let F_inner (a : ℕ) : ℝ :=
    if (a : ℝ) ≤ (N : ℝ) ^ (δ / 2) then
      Csw * ((L : ℝ) / (a : ℝ)) / (Real.log (N : ℝ)) ^ A_sw
    else
      2 * (L : ℝ) / (N : ℝ) ^ (δ / 2)
  have hF_nn : ∀ a, 0 ≤ F_inner a := fun a => by dsimp [F_inner]; split_ifs <;> positivity
  have htot_bound :
      ‖H_band D N L (fun q => q ≤ Q₀) c m‖ ≤
        (Real.log (N : ℝ)) ^ C_star *
          ∑ b ∈ m.divisors, ∑ a ∈ N.divisors, ∑ q ∈ Finset.Icc 1 Q₀, ∑ u ∈ Finset.Icc 1 D,
            ((1 : ℝ) / (Nat.totient u : ℝ)) * F_inner a := by
    -- Bound H_band by sum over (r, a, q)
    have h1 : ‖H_band D N L (fun q => q ≤ Q₀) c m‖ ≤
        (Real.log (N : ℝ)) ^ C_star *
          ∑ r ∈ Finset.Icc 1 D,
            ∑ a ∈ (Nat.gcd r N).divisors,
              if (Nat.gcd r N / a) ∣ m then
                ∑ q ∈ (r / Nat.gcd r N).divisors.filter (fun q => q ≤ Q₀),
                  ((1 : ℝ) / (Nat.totient (r / Nat.gcd r N / q) : ℝ)) * F_inner a
              else 0 := by
      unfold H_band
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      let t := Nat.gcd r N
      let r' := r / t
      have ht_pos : 1 ≤ t := Nat.gcd_pos_of_pos_left N hr1
      have hr'_pos : 1 ≤ r' := Nat.div_pos (Nat.le_of_dvd hr1 (Nat.gcd_dvd_left r N)) ht_pos
      have htot_pos : (0 : ℝ) < (Nat.totient r' : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr'_pos
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      have hcr := hc r hr1
      calc
        |c r| / (Nat.totient r' : ℝ) * ‖∑ a ∈ t.divisors, _‖
          ≤ ((Real.log (N : ℝ)) ^ C_star / (Nat.totient r' : ℝ)) *
              ∑ a ∈ t.divisors,
                if (t / a) ∣ m then
                  ∑ q ∈ r'.divisors.filter (fun q => q ≤ Q₀),
                    (Nat.totient q : ℝ) * F_inner a
                else 0 := by
            apply mul_le_mul (div_le_div_of_nonneg_right hcr htot_pos.le) _ (norm_nonneg _) (by positivity)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
            by_cases hm_dvd : (t / a) ∣ m
            · rw [if_pos hm_dvd, if_pos hm_dvd]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
              by_cases hq0 : q = 0
              · rw [dif_pos hq0, norm_zero]; positivity
              · rw [dif_neg hq0]
                letI : NeZero q := ⟨hq0⟩
                refine (norm_sum_le _ _).trans ?_
                have hχ_bd : ∀ χ ∈ primSet q,
                    ‖χ ((N / t : ℕ) : ZMod q)⁻¹ *
                      (if Nat.Coprime (m / (t / a)) r' then χ ((m / (t / a) : ℕ) : ZMod q) else 0) *
                      ∑ n ∈ Finset.Ioc L (2 * L),
                        if a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ Nat.Coprime (n / a) r' then
                          (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q)
                        else 0‖ ≤ F_inner a := by
                  intro χ hχ
                  rw [norm_mul, norm_mul]
                  have h1 : ‖χ ((N / t : ℕ) : ZMod q)⁻¹‖ ≤ 1 := χ.norm_le_one _
                  have h2 : ‖(if Nat.Coprime (m / (t / a)) r' then χ ((m / (t / a) : ℕ) : ZMod q) else 0)‖ ≤ 1 := by
                    by_cases hcm : Nat.Coprime (m / (t / a)) r'
                    · rw [if_pos hcm]; exact χ.norm_le_one _
                    · rw [if_neg hcm, norm_zero]; exact zero_le_one
                  have h3 : ‖∑ n ∈ Finset.Ioc L (2 * L),
                        if a ∣ n ∧ Nat.Coprime (n / a) (t / a) ∧ Nat.Coprime (n / a) r' then
                          (ArithmeticFunction.moebius n : ℂ) * χ ((n / a : ℕ) : ZMod q)
                        else 0‖ ≤ F_inner a := hinner_bd r hr a ha q hq hq0 χ hχ
                  have h12 : ‖χ ((N / t : ℕ) : ZMod q)⁻¹‖ *
                      ‖if Nat.Coprime (m / (t / a)) r' then χ ((m / (t / a) : ℕ) : ZMod q) else 0‖ ≤ 1 :=
                    mul_le_one₀ h1 (norm_nonneg _) h2
                  exact (mul_le_mul h12 h3 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
                exact (Finset.sum_le_sum hχ_bd).trans (by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast primSet_card_le q) (hF_nn a))
            · rw [if_neg hm_dvd, if_neg hm_dvd, norm_zero]
        _ ≤ (Real.log (N : ℝ)) ^ C_star *
              ∑ a ∈ t.divisors,
                if (t / a) ∣ m then
                  ∑ q ∈ r'.divisors.filter (fun q => q ≤ Q₀),
                    ((1 : ℝ) / (Nat.totient (r' / q) : ℝ)) * F_inner a
                else 0 := by
            rw [div_eq_mul_inv, mul_assoc, Finset.mul_sum]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply Finset.sum_le_sum; intro a _
            by_cases hm_dvd : (t / a) ∣ m
            · rw [if_pos hm_dvd, if_pos hm_dvd, Finset.mul_sum]
              apply Finset.sum_le_sum; intro q hq
              have hqdvd : q ∣ r' := (Nat.mem_divisors.mp (Finset.mem_filter.mp hq).1).1
              have hq1 : 1 ≤ q := Nat.pos_of_dvd_of_pos hqdvd hr'_pos
              have hu1 : 1 ≤ r' / q := Nat.div_pos (Nat.le_of_dvd hr'_pos hqdvd) hq1
              have htot_mul : (Nat.totient q : ℝ) * (Nat.totient (r' / q) : ℝ) ≤ (Nat.totient r' : ℝ) := by
                have h := totient_mul_ge q (r' / q)
                rw [Nat.mul_div_cancel' hqdvd] at h
                exact_mod_cast h
              have htot_u_pos : (0 : ℝ) < (Nat.totient (r' / q) : ℝ) := by
                exact_mod_cast Nat.totient_pos.mpr hu1
              have hratio : (Nat.totient r' : ℝ)⁻¹ * (Nat.totient q : ℝ) ≤ (1 : ℝ) / (Nat.totient (r' / q) : ℝ) := by
                rw [one_div, ← div_eq_inv_mul, div_le_iff₀ htot_pos, inv_mul_eq_div, le_div_iff₀ htot_u_pos]
                linarith only [htot_mul]
              calc
                (Nat.totient r' : ℝ)⁻¹ * ((Nat.totient q : ℝ) * F_inner a)
                  = ((Nat.totient r' : ℝ)⁻¹ * (Nat.totient q : ℝ)) * F_inner a := by ring
                _ ≤ ((1 : ℝ) / (Nat.totient (r' / q) : ℝ)) * F_inner a :=
                    mul_le_mul_of_nonneg_right hratio (hF_nn a)
            · rw [if_neg hm_dvd, if_neg hm_dvd, mul_zero]
    -- Step 2b: Injective map (r, a, q) ↦ (b = gcd(r,N)/a, a, q, u = (r/gcd(r,N))/q) into m.divisors × N.divisors × Icc 1 Q₀ × Icc 1 D!
    apply h1.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    let Dom := (Finset.Icc 1 D).sigma (fun r =>
      ((Nat.gcd r N).divisors.filter (fun a => (Nat.gcd r N / a) ∣ m)).sigma
        (fun _ => (r / Nat.gcd r N).divisors.filter (fun q => q ≤ Q₀)))
    let Cod := (m.divisors ×ˢ N.divisors) ×ˢ (Finset.Icc 1 Q₀ ×ˢ Finset.Icc 1 D)
    let φ : (Σ r : ℕ, Σ _a : ℕ, ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
      fun x => ((Nat.gcd x.1 N / x.2.1, x.2.1), (x.2.2, (x.1 / Nat.gcd x.1 N) / x.2.2))
    let G : ((ℕ × ℕ) × (ℕ × ℕ)) → ℝ := fun p => ((1 : ℝ) / (Nat.totient p.2.2 : ℝ)) * F_inner p.1.2
    have hdom_eq :
        ∑ r ∈ Finset.Icc 1 D, ∑ a ∈ (Nat.gcd r N).divisors,
            (if (Nat.gcd r N / a) ∣ m then
              ∑ q ∈ (r / Nat.gcd r N).divisors.filter (fun q => q ≤ Q₀),
                ((1 : ℝ) / (Nat.totient (r / Nat.gcd r N / q) : ℝ)) * F_inner a
             else 0) =
          ∑ x ∈ Dom, G (φ x) := by
      symm
      dsimp [Dom, G, φ]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_sigma, Finset.sum_filter]
    have hcod_eq :
        ∑ b ∈ m.divisors, ∑ a ∈ N.divisors, ∑ q ∈ Finset.Icc 1 Q₀, ∑ u ∈ Finset.Icc 1 D,
            ((1 : ℝ) / (Nat.totient u : ℝ)) * F_inner a =
          ∑ p ∈ Cod, G p := by
      dsimp [Cod, G]
      rw [Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_product]
    have hinj : Set.InjOn φ (Dom : Set (Σ r : ℕ, Σ _a : ℕ, ℕ)) := by
      intro x hx y hy hxy
      have hx' := Finset.mem_sigma.mp (Finset.mem_coe.mp hx)
      have hy' := Finset.mem_sigma.mp (Finset.mem_coe.mp hy)
      have hx2 := Finset.mem_sigma.mp hx'.2
      have hy2 := Finset.mem_sigma.mp hy'.2
      have hxa : x.2.1 ∣ Nat.gcd x.1 N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hx2.1).1).1
      have hya : y.2.1 ∣ Nat.gcd y.1 N := (Nat.mem_divisors.mp (Finset.mem_filter.mp hy2.1).1).1
      have hxq : x.2.2 ∣ (x.1 / Nat.gcd x.1 N) := (Nat.mem_divisors.mp (Finset.mem_filter.mp hx2.2).1).1
      have hyq : y.2.2 ∣ (y.1 / Nat.gcd y.1 N) := (Nat.mem_divisors.mp (Finset.mem_filter.mp hy2.2).1).1
      have hb_eq : Nat.gcd x.1 N / x.2.1 = Nat.gcd y.1 N / y.2.1 := congrArg (fun p => p.1.1) hxy
      have ha_eq : x.2.1 = y.2.1 := congrArg (fun p => p.1.2) hxy
      have hq_eq : x.2.2 = y.2.2 := congrArg (fun p => p.2.1) hxy
      have hu_eq : (x.1 / Nat.gcd x.1 N) / x.2.2 = (y.1 / Nat.gcd y.1 N) / y.2.2 := congrArg (fun p => p.2.2) hxy
      have hx_eq : x.1 = x.2.1 * (Nat.gcd x.1 N / x.2.1) * (x.2.2 * ((x.1 / Nat.gcd x.1 N) / x.2.2)) := by
        rw [Nat.mul_div_cancel' hxa, Nat.mul_div_cancel' hxq, Nat.mul_div_cancel' (Nat.gcd_dvd_left x.1 N)]
      have hy_eq : y.1 = y.2.1 * (Nat.gcd y.1 N / y.2.1) * (y.2.2 * ((y.1 / Nat.gcd y.1 N) / y.2.2)) := by
        rw [Nat.mul_div_cancel' hya, Nat.mul_div_cancel' hyq, Nat.mul_div_cancel' (Nat.gcd_dvd_left y.1 N)]
      have hr_eq : x.1 = y.1 := by rw [hx_eq, hy_eq, hb_eq, ha_eq, hu_eq, hq_eq]
      rcases x with ⟨xr, xa, xq⟩
      rcases y with ⟨yr, ya, yq⟩
      simp only at hr_eq ha_eq hq_eq
      subst hr_eq; subst ha_eq; subst hq_eq; rfl
    have hmaps : ∀ x ∈ Dom, φ x ∈ Cod := by
      intro x hx
      have hx' := Finset.mem_sigma.mp hx
      have hx1 := Finset.mem_Icc.mp hx'.1
      have hx2 := Finset.mem_sigma.mp hx'.2
      have hx_af := Finset.mem_filter.mp hx2.1
      have hx_qf := Finset.mem_filter.mp hx2.2
      have hxa : x.2.1 ∣ Nat.gcd x.1 N := (Nat.mem_divisors.mp hx_af.1).1
      have hxq : x.2.2 ∣ (x.1 / Nat.gcd x.1 N) := (Nat.mem_divisors.mp hx_qf.1).1
      have ht_pos : 1 ≤ Nat.gcd x.1 N := Nat.gcd_pos_of_pos_left N hx1.1
      have hr'_pos : 1 ≤ x.1 / Nat.gcd x.1 N := Nat.div_pos (Nat.le_of_dvd hx1.1 (Nat.gcd_dvd_left x.1 N)) ht_pos
      have hq1 : 1 ≤ x.2.2 := Nat.pos_of_dvd_of_pos hxq hr'_pos
      have hu1 : 1 ≤ (x.1 / Nat.gcd x.1 N) / x.2.2 := Nat.div_pos (Nat.le_of_dvd hr'_pos hxq) hq1
      have huD : (x.1 / Nat.gcd x.1 N) / x.2.2 ≤ D :=
        (Nat.div_le_self _ _).trans ((Nat.div_le_self _ _).trans hx1.2)
      dsimp [Cod, φ]
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_product,
        Nat.mem_divisors, Nat.mem_divisors, Finset.mem_Icc, Finset.mem_Icc]
      exact ⟨⟨⟨hx_af.2, by omega⟩, ⟨dvd_trans hxa (Nat.gcd_dvd_right x.1 N), by omega⟩⟩,
        ⟨⟨hq1, hx_qf.2⟩, ⟨hu1, huD⟩⟩⟩
    rw [hdom_eq, hcod_eq, ← Finset.sum_image (g := φ) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
      (fun p _ _ => mul_nonneg (by positivity) (hF_nn p.1.2))
  -- Step 3: Evaluate the factored product of the 4 independent sums!
  have hsum_b : (m.divisors.card : ℝ) ≤ (Real.log (N : ℝ)) ^ B_m := htaum
  have hsum_q : ((Finset.Icc 1 Q₀).card : ℝ) ≤ (Real.log (N : ℝ)) ^ B₀ := by
    rw [Nat.card_Icc]; simpa using hQ₀_le
  have hsum_u : ∑ u ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient u : ℝ) ≤ 6 * (Real.log (N : ℝ)) ^ 2 := by
    by_cases hD0 : D = 0
    · subst hD0; simp; positivity
    · have hD1 : 1 ≤ D := Nat.one_le_iff_ne_zero.mpr hD0
      have h1 := sum_inv_totient_le D hD1
      have hlogD_nn : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD1)
      have hlogD : Real.log (D : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast hD1) (by exact_mod_cast hDN)
      nlinarith only [h1, hlogD_nn, hlogD, hlogN_ge2]
  have hsum_a :
      ∑ a ∈ N.divisors, F_inner a ≤
        (2 * Csw + 2 * Cdiv) * (L : ℝ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ A_sw := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not N.divisors
      (fun a : ℕ => (a : ℝ) ≤ (N : ℝ) ^ (δ / 2)) F_inner).symm
    rw [hsplit]
    have hsm :
        ∑ a ∈ N.divisors.filter (fun a : ℕ => (a : ℝ) ≤ (N : ℝ) ^ (δ / 2)), F_inner a ≤
          2 * Csw * (L : ℝ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ A_sw := by
      have heq :
          ∑ a ∈ N.divisors.filter (fun a : ℕ => (a : ℝ) ≤ (N : ℝ) ^ (δ / 2)), F_inner a =
            (Csw * (L : ℝ) / (Real.log (N : ℝ)) ^ A_sw) *
              ∑ a ∈ N.divisors.filter (fun a : ℕ => (a : ℝ) ≤ (N : ℝ) ^ (δ / 2)), (1 : ℝ) / (a : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        dsimp [F_inner]
        rw [if_pos (Finset.mem_filter.mp ha).2]; ring
      rw [heq]
      have hsub : N.divisors.filter (fun a : ℕ => (a : ℝ) ≤ (N : ℝ) ^ (δ / 2)) ⊆ Finset.Icc 1 N := by
        intro a ha
        have ha' := Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1
        rw [Finset.mem_Icc]
        exact ⟨Nat.pos_of_dvd_of_pos ha'.1 (by omega), Nat.le_of_dvd (by omega) ha'.1⟩
      have hinv := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (sum_inv_le_one_add_log N (by omega))
      have hinv2 : ∑ a ∈ N.divisors.filter (fun a : ℕ => (a : ℝ) ≤ (N : ℝ) ^ (δ / 2)), (1 : ℝ) / (a : ℝ) ≤
          2 * Real.log (N : ℝ) := by linarith only [hinv, hlogN_ge2]
      calc
        (Csw * (L : ℝ) / (Real.log (N : ℝ)) ^ A_sw) * _
          ≤ (Csw * (L : ℝ) / (Real.log (N : ℝ)) ^ A_sw) * (2 * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv2 (by positivity)
        _ = 2 * Csw * (L : ℝ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ A_sw := by ring
    have hbg :
        ∑ a ∈ N.divisors.filter (fun a : ℕ => ¬ (a : ℝ) ≤ (N : ℝ) ^ (δ / 2)), F_inner a ≤
          2 * Cdiv * (L : ℝ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ A_sw := by
      have heq :
          ∑ a ∈ N.divisors.filter (fun a : ℕ => ¬ (a : ℝ) ≤ (N : ℝ) ^ (δ / 2)), F_inner a =
            ((N.divisors.filter (fun a : ℕ => ¬ (a : ℝ) ≤ (N : ℝ) ^ (δ / 2))).card : ℝ) *
              (2 * (L : ℝ) / (N : ℝ) ^ (δ / 2)) := by
        calc
          _ = ∑ _a ∈ N.divisors.filter (fun a : ℕ => ¬ (a : ℝ) ≤ (N : ℝ) ^ (δ / 2)),
                (2 * (L : ℝ) / (N : ℝ) ^ (δ / 2)) := by
              refine Finset.sum_congr rfl fun a ha => ?_
              dsimp [F_inner]
              exact if_neg (Finset.mem_filter.mp ha).2
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [heq]
      have hcard : ((N.divisors.filter (fun a : ℕ => ¬ (a : ℝ) ≤ (N : ℝ) ^ (δ / 2))).card : ℝ) ≤
          Cdiv * (N : ℝ) ^ (δ / 4) := by
        have h1 : ((N.divisors.filter (fun a : ℕ => ¬ (a : ℝ) ≤ (N : ℝ) ^ (δ / 2))).card : ℝ) ≤ (tau N : ℝ) := by
          unfold tau; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        exact h1.trans (hdiv N (by omega))
      have hpow_split : (N : ℝ) ^ (δ / 2) = (N : ℝ) ^ (δ / 4) * (N : ℝ) ^ (δ / 4) := by
        rw [← Real.rpow_add hN_pos]; ring_nf
      calc
        ((N.divisors.filter (fun a : ℕ => ¬ (a : ℝ) ≤ (N : ℝ) ^ (δ / 2))).card : ℝ) *
            (2 * (L : ℝ) / (N : ℝ) ^ (δ / 2))
          ≤ (Cdiv * (N : ℝ) ^ (δ / 4)) * (2 * (L : ℝ) / (N : ℝ) ^ (δ / 2)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * Cdiv * (L : ℝ) / (N : ℝ) ^ (δ / 4) := by
            rw [hpow_split]; field_simp [(Real.rpow_pos_of_pos hN_pos (δ / 4)).ne']
        _ ≤ 2 * Cdiv * (L : ℝ) / (Real.log (N : ℝ)) ^ A_sw :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hlog_pow_le
        _ ≤ 2 * Cdiv * (L : ℝ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ A_sw := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact le_mul_of_one_le_right (by positivity) (by linarith only [hlogN_ge2])
    calc
      (∑ a ∈ N.divisors.filter (fun a : ℕ => (a : ℝ) ≤ (N : ℝ) ^ (δ / 2)), F_inner a) +
          (∑ a ∈ N.divisors.filter (fun a : ℕ => ¬ (a : ℝ) ≤ (N : ℝ) ^ (δ / 2)), F_inner a)
        ≤ 2 * Csw * (L : ℝ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ A_sw +
            2 * Cdiv * (L : ℝ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ A_sw := add_le_add hsm hbg
      _ = (2 * Csw + 2 * Cdiv) * (L : ℝ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ A_sw := by ring
  -- Factor the 4-fold sum and combine exponents!
  have hfactor :
      ∑ b ∈ m.divisors, ∑ a ∈ N.divisors, ∑ q ∈ Finset.Icc 1 Q₀, ∑ u ∈ Finset.Icc 1 D,
          ((1 : ℝ) / (Nat.totient u : ℝ)) * F_inner a =
        (m.divisors.card : ℝ) * ((Finset.Icc 1 Q₀).card : ℝ) *
          (∑ u ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient u : ℝ)) *
          (∑ a ∈ N.divisors, F_inner a) := by
    have h1 : ∀ a, ∑ q ∈ Finset.Icc 1 Q₀, ∑ u ∈ Finset.Icc 1 D,
          ((1 : ℝ) / (Nat.totient u : ℝ)) * F_inner a =
        ((Finset.Icc 1 Q₀).card : ℝ) * (∑ u ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient u : ℝ)) *
          F_inner a := by
      intro a
      simp_rw [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  have hexp_drop :
      (Real.log (N : ℝ)) ^ C_star * (Real.log (N : ℝ)) ^ B_m * (Real.log (N : ℝ)) ^ B₀ *
          (Real.log (N : ℝ)) ^ (2 : ℕ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ A_sw ≤
        1 / (Real.log (N : ℝ)) ^ A := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [← Real.rpow_natCast (Real.log (N : ℝ)) 2]
    have h1 : (Real.log (N : ℝ)) ^ C_star * (Real.log (N : ℝ)) ^ B_m * (Real.log (N : ℝ)) ^ B₀ *
        (Real.log (N : ℝ)) ^ ((2 : ℕ) : ℝ) * Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ A =
        (Real.log (N : ℝ)) ^ (C_star + B_m + B₀ + 3 + A) := by
      conv_lhs => enter [1, 2]; rw [← Real.rpow_one (Real.log (N : ℝ))]
      rw [← Real.rpow_add hlogN_pos, ← Real.rpow_add hlogN_pos, ← Real.rpow_add hlogN_pos,
        ← Real.rpow_add hlogN_pos, ← Real.rpow_add hlogN_pos]
      push_cast; ring_nf
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogN_ge2]) (by dsimp [A_sw]; linarith only [hA, hBm, hB₀, hCs])
  have hprod4 :
      (m.divisors.card : ℝ) * ((Finset.Icc 1 Q₀).card : ℝ) *
          (∑ u ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient u : ℝ)) *
          (∑ a ∈ N.divisors, F_inner a) ≤
        (Real.log (N : ℝ)) ^ B_m * (Real.log (N : ℝ)) ^ B₀ *
          (6 * (Real.log (N : ℝ)) ^ 2) *
          ((2 * Csw + 2 * Cdiv) * (L : ℝ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ A_sw) := by
    have hnn_u : 0 ≤ ∑ u ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient u : ℝ) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have hnn_a : 0 ≤ ∑ a ∈ N.divisors, F_inner a :=
      Finset.sum_nonneg (fun a _ => hF_nn a)
    have h12 := mul_le_mul hsum_b hsum_q (by positivity) (by positivity)
    have h123 := mul_le_mul h12 hsum_u hnn_u (by positivity)
    exact mul_le_mul h123 hsum_a hnn_a (by positivity)
  calc
    ‖H_band D N L (fun q => q ≤ Q₀) c m‖
      ≤ (Real.log (N : ℝ)) ^ C_star *
          ((m.divisors.card : ℝ) * ((Finset.Icc 1 Q₀).card : ℝ) *
            (∑ u ∈ Finset.Icc 1 D, (1 : ℝ) / (Nat.totient u : ℝ)) *
            (∑ a ∈ N.divisors, F_inner a)) := by
        rw [← hfactor]; exact htot_bound
    _ ≤ (Real.log (N : ℝ)) ^ C_star *
          ((Real.log (N : ℝ)) ^ B_m * (Real.log (N : ℝ)) ^ B₀ *
            (6 * (Real.log (N : ℝ)) ^ 2) *
            ((2 * Csw + 2 * Cdiv) * (L : ℝ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ A_sw)) :=
        mul_le_mul_of_nonneg_left hprod4 (by positivity)
    _ = K * (L : ℝ) *
          ((Real.log (N : ℝ)) ^ C_star * (Real.log (N : ℝ)) ^ B_m * (Real.log (N : ℝ)) ^ B₀ *
            (Real.log (N : ℝ)) ^ (2 : ℕ) * Real.log (N : ℝ) / (Real.log (N : ℝ)) ^ A_sw) := by
        dsimp [K]; ring
    _ ≤ K * (L : ℝ) * (1 / (Real.log (N : ℝ)) ^ A) :=
        mul_le_mul_of_nonneg_left hexp_drop (by positivity)
    _ = K * (L : ℝ) / (Real.log (N : ℝ)) ^ A := by ring

end Z9Stratification
