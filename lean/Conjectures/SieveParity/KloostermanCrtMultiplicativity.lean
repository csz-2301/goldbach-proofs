import Mathlib

namespace Conjectures.SieveParity.KloostermanCrtMultiplicativity_aux

noncomputable def ee (q k : ℕ) : ℂ :=
  Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) / (q : ℂ)))

lemma ee_add_mul (q k t : ℕ) (hq : q ≠ 0) : ee q (k + q * t) = ee q k := by
  unfold ee
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have h : (2 * (Real.pi : ℂ) * Complex.I) * (((k + q * t : ℕ) : ℂ) / (q : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I) * ((k : ℂ) / (q : ℂ)) +
        (t : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp
  rw [h, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma ee_mod (q k : ℕ) (hq : q ≠ 0) : ee q k = ee q (Nat.mod k q) := by
  conv_lhs => rw [← Nat.mod_add_div k q]
  exact ee_add_mul q _ _ hq

lemma ee_congr (q k k' : ℕ) (hq : q ≠ 0) (h : (k : ZMod q) = (k' : ZMod q)) :
    ee q k = ee q k' := by
  rw [ee_mod q k hq, ee_mod q k' hq]
  have := (ZMod.natCast_eq_natCast_iff' k k' q).1 h
  rw [show Nat.mod k q = Nat.mod k' q from this]

lemma ee_split (c₁ c₂ inv₁ inv₂ k : ℕ) (h1 : c₁ ≠ 0) (h2 : c₂ ≠ 0)
    (hco : Nat.Coprime c₁ c₂)
    (hi1 : ((c₂ * inv₁ : ℕ) : ZMod c₁) = 1) (hi2 : ((c₁ * inv₂ : ℕ) : ZMod c₂) = 1) :
    ee (c₁ * c₂) k = ee c₁ (inv₁ * k) * ee c₂ (inv₂ * k) := by
  have hc : c₁ * c₂ ≠ 0 := Nat.mul_ne_zero h1 h2
  have hmod : (c₂ * inv₁ + c₁ * inv₂) ≡ 1 [MOD c₁ * c₂] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hco]
    constructor
    · rw [← ZMod.natCast_eq_natCast_iff]
      push_cast at hi1 ⊢
      rw [hi1]
      simp
    · rw [← ZMod.natCast_eq_natCast_iff]
      push_cast at hi2 ⊢
      rw [hi2]
      simp
  have hk : ee (c₁ * c₂) k = ee (c₁ * c₂) (k * (c₂ * inv₁ + c₁ * inv₂)) := by
    apply ee_congr _ _ _ hc
    rw [Nat.cast_mul k, (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod]
    simp
  rw [hk]
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  have h1' : (c₁ : ℂ) ≠ 0 := by exact_mod_cast h1
  have h2' : (c₂ : ℂ) ≠ 0 := by exact_mod_cast h2
  push_cast
  field_simp

lemma phi_fst (c₁ c₂ : ℕ) [NeZero c₁] [NeZero c₂] (hco : Nat.Coprime c₁ c₂)
    (x : (ZMod (c₁ * c₂))ˣ) :
    ((((Units.mapEquiv (ZMod.chineseRemainder hco).toMulEquiv).trans
        (MulEquiv.prodUnits) x).1 : (ZMod c₁)ˣ) : ZMod c₁) =
      ZMod.castHom (dvd_mul_right c₁ c₂) (ZMod c₁) (x : ZMod (c₁ * c₂)) := by
  have := RingHom.ext_zmod
    ((RingHom.fst (ZMod c₁) (ZMod c₂)).comp (ZMod.chineseRemainder hco).toRingHom)
    (ZMod.castHom (dvd_mul_right c₁ c₂) (ZMod c₁))
  rw [← this]
  simp [MulEquiv.prodUnits]

lemma phi_snd (c₁ c₂ : ℕ) [NeZero c₁] [NeZero c₂] (hco : Nat.Coprime c₁ c₂)
    (x : (ZMod (c₁ * c₂))ˣ) :
    ((((Units.mapEquiv (ZMod.chineseRemainder hco).toMulEquiv).trans
        (MulEquiv.prodUnits) x).2 : (ZMod c₂)ˣ) : ZMod c₂) =
      ZMod.castHom (dvd_mul_left c₂ c₁) (ZMod c₂) (x : ZMod (c₁ * c₂)) := by
  have := RingHom.ext_zmod
    ((RingHom.snd (ZMod c₁) (ZMod c₂)).comp (ZMod.chineseRemainder hco).toRingHom)
    (ZMod.castHom (dvd_mul_left c₂ c₁) (ZMod c₂))
  rw [← this]
  simp [MulEquiv.prodUnits]

lemma sum_split (c₁ c₂ m n inv₁ inv₂ : ℕ) [NeZero c₁] [NeZero c₂] [NeZero (c₁ * c₂)]
    (hco : Nat.Coprime c₁ c₂)
    (hi1 : ((c₂ * inv₁ : ℕ) : ZMod c₁) = 1) (hi2 : ((c₁ * inv₂ : ℕ) : ZMod c₂) = 1) :
    (∑ x : (ZMod (c₁ * c₂))ˣ, ee (c₁ * c₂)
        (m * (x : ZMod (c₁ * c₂)).val + n * ((x⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)).val)) =
      (∑ u : (ZMod c₁)ˣ, ee c₁
        (m * inv₁ * (u : ZMod c₁).val + n * inv₁ * ((u⁻¹ : (ZMod c₁)ˣ) : ZMod c₁).val)) *
      (∑ v : (ZMod c₂)ˣ, ee c₂
        (m * inv₂ * (v : ZMod c₂).val + n * inv₂ * ((v⁻¹ : (ZMod c₂)ˣ) : ZMod c₂).val)) := by
  have h1z : c₁ ≠ 0 := NeZero.ne c₁
  have h2z : c₂ ≠ 0 := NeZero.ne c₂
  let φ : (ZMod (c₁ * c₂))ˣ ≃* (ZMod c₁)ˣ × (ZMod c₂)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hco).toMulEquiv).trans (MulEquiv.prodUnits)
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv φ.toEquiv _ _ ?_
  intro x
  have hφ1 : (((φ x).1 : (ZMod c₁)ˣ) : ZMod c₁) =
      ZMod.castHom (dvd_mul_right c₁ c₂) (ZMod c₁) (x : ZMod (c₁ * c₂)) := phi_fst c₁ c₂ hco x
  have hφ2 : (((φ x).2 : (ZMod c₂)ˣ) : ZMod c₂) =
      ZMod.castHom (dvd_mul_left c₂ c₁) (ZMod c₂) (x : ZMod (c₁ * c₂)) := phi_snd c₁ c₂ hco x
  have hinv1 : ((((φ x).1)⁻¹ : (ZMod c₁)ˣ) : ZMod c₁) =
      ZMod.castHom (dvd_mul_right c₁ c₂) (ZMod c₁)
        ((x⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)) := by
    rw [← Prod.fst_inv, ← map_inv]
    exact phi_fst c₁ c₂ hco x⁻¹
  have hinv2 : ((((φ x).2)⁻¹ : (ZMod c₂)ˣ) : ZMod c₂) =
      ZMod.castHom (dvd_mul_left c₂ c₁) (ZMod c₂)
        ((x⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)) := by
    rw [← Prod.snd_inv, ← map_inv]
    exact phi_snd c₁ c₂ hco x⁻¹
  rw [ee_split c₁ c₂ inv₁ inv₂ _ h1z h2z hco hi1 hi2]
  rw [show φ.toEquiv x = φ x from rfl]
  refine congrArg₂ (fun a b => a * b) ?_ ?_
  · apply ee_congr _ _ _ h1z
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hφ1, hinv1]
    simp only [ZMod.castHom_apply, ZMod.cast_eq_val]
    ring
  · apply ee_congr _ _ _ h2z
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hφ2, hinv2]
    simp only [ZMod.castHom_apply, ZMod.cast_eq_val]
    ring

end Conjectures.SieveParity.KloostermanCrtMultiplicativity_aux

open Conjectures.SieveParity.KloostermanCrtMultiplicativity_aux in
theorem Conjectures.SieveParity.KloostermanCrtMultiplicativity :
    ∀ (c₁ c₂ m n : ℕ), 1 ≤ c₁ → 1 ≤ c₂ → Nat.Coprime c₁ c₂ → let kl (a b q : ℕ) : ℂ := if hq : q = 0 then 0 else let _ : NeZero q := ⟨hq⟩; ∑ x : (ZMod q)ˣ, Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (((a * (x : ZMod q).val + b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℂ) / (q : ℂ))); ∃ inv₁ inv₂ : ℕ, (c₂ * inv₁) % c₁ = 1 % c₁ ∧ (c₁ * inv₂) % c₂ = 1 % c₂ ∧ kl m n (c₁ * c₂) = kl (m * inv₁) (n * inv₁) c₁ * kl (m * inv₂) (n * inv₂) c₂ := by
  intro c₁ c₂ m n h1 h2 hco kl
  have h1z : c₁ ≠ 0 := by omega
  have h2z : c₂ ≠ 0 := by omega
  have hcz : c₁ * c₂ ≠ 0 := Nat.mul_ne_zero h1z h2z
  have : NeZero c₁ := ⟨h1z⟩
  have : NeZero c₂ := ⟨h2z⟩
  have : NeZero (c₁ * c₂) := ⟨hcz⟩
  have hkl : ∀ a b q (hq : q ≠ 0), kl a b q =
      (haveI : NeZero q := ⟨hq⟩
       ∑ x : (ZMod q)ˣ, ee q (a * (x : ZMod q).val + b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q).val)) := by
    intro a b q hq
    exact dite_cond_eq_false (eq_false hq)
  have hi1 : ((c₂ * ((c₂ : ZMod c₁)⁻¹).val : ℕ) : ZMod c₁) = 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one c₂ hco.symm
  have hi2 : ((c₁ * ((c₁ : ZMod c₂)⁻¹).val : ℕ) : ZMod c₂) = 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact ZMod.coe_mul_inv_eq_one c₁ hco
  refine ⟨((c₂ : ZMod c₁)⁻¹).val, ((c₁ : ZMod c₂)⁻¹).val, ?_, ?_, ?_⟩
  · exact (ZMod.natCast_eq_natCast_iff' _ 1 c₁).1 (by rw [hi1]; simp)
  · exact (ZMod.natCast_eq_natCast_iff' _ 1 c₂).1 (by rw [hi2]; simp)
  rw [hkl _ _ _ hcz, hkl _ _ _ h1z, hkl _ _ _ h2z]
  exact sum_split c₁ c₂ m n _ _ hco hi1 hi2
