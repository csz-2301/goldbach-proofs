import Mathlib

open scoped BigOperators

namespace Conjectures.JoshiAbc.RedATameSevenTensorIndex_aux

lemma eight_le_of_prime_mod7 {p₀ : ℕ} (hp : p₀.Prime) (hp7 : Nat.mod p₀ 7 = 1) : 8 ≤ p₀ := by
  have h2 := hp.two_le
  have hdiv : 7 * (p₀ / 7) + Nat.mod p₀ 7 = p₀ := Nat.div_add_mod p₀ 7
  rw [hp7] at hdiv
  omega

lemma p₀_pos_real (p₀ : ℕ) [Fact p₀.Prime] : (0 : ℝ) < (p₀ : ℝ) :=
  Nat.cast_pos.mpr (Fact.out : p₀.Prime).pos

lemma inv_p₀_pos (p₀ : ℕ) [Fact p₀.Prime] : (0 : ℝ) < (p₀ : ℝ)⁻¹ :=
  inv_pos.mpr (p₀_pos_real p₀)

lemma inv_p₀_lt_one (p₀ : ℕ) [Fact p₀.Prime] : (p₀ : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p₀.Prime).one_lt)

/-! ### 1. Ultrametric, p-adic embedding, and primitive root helpers -/

lemma norm_add_le_max {K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    (x y : K) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  have h := IsUltrametricDist.dist_triangle_max (x + y) y 0
  simpa [dist_eq_norm] using h

lemma norm_sub_le_max {K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_le_max x (-y)

lemma norm_add_eq_left {K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    {x y : K} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  apply le_antisymm
  · exact (norm_add_le_max x y).trans (max_le le_rfl h.le)
  · by_contra hlt
    push Not at hlt
    have h1 : ‖x‖ ≤ max ‖x + y‖ ‖y‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le_max (x + y) y
    exact not_lt_of_ge h1 (max_lt hlt h)

lemma norm_finset_sum_le {ι K : Type*} [SeminormedAddCommGroup K] [IsUltrametricDist K]
    (s : Finset ι) (f : ι → K) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma norm_algMap_eq {p₀ : ℕ} [Fact p₀.Prime] {K : Type*}
    [NontriviallyNormedField K] [NormedAlgebra (Padic p₀) K] (a : Padic p₀) :
    ‖algebraMap (Padic p₀) K a‖ = ‖a‖ := by
  by_cases ha : a = 0
  · simp [ha]
  · have hle : ∀ b : Padic p₀, ‖algebraMap (Padic p₀) K b‖ ≤ ‖b‖ := fun b => by
      rw [Algebra.algebraMap_eq_smul_one]
      have hsm := norm_smul_le b (1 : K)
      simp only [norm_one, mul_one] at hsm
      exact hsm
    have h1 := hle a
    have h2 := hle a⁻¹
    have hmul : ‖algebraMap (Padic p₀) K a‖ * ‖algebraMap (Padic p₀) K a⁻¹‖ = 1 := by
      rw [← norm_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, norm_one]
    have hmul' : ‖a‖ * ‖a⁻¹‖ = 1 := by
      rw [← norm_mul, mul_inv_cancel₀ ha, norm_one]
    have hpos : 0 < ‖a⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero ha)
    apply le_antisymm h1
    by_contra hlt
    push Not at hlt
    have hlt1 : ‖algebraMap (Padic p₀) K a‖ * ‖algebraMap (Padic p₀) K a⁻¹‖ ≤
        ‖algebraMap (Padic p₀) K a‖ * ‖a⁻¹‖ :=
      mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    have hlt2 : ‖algebraMap (Padic p₀) K a‖ * ‖a⁻¹‖ < ‖a‖ * ‖a⁻¹‖ :=
      mul_lt_mul_of_pos_right hlt hpos
    linarith

noncomputable def embHom (p₀ : ℕ) [Fact p₀.Prime] (E : Type*) [NontriviallyNormedField E]
    [NormedAlgebra (Padic p₀) E] : PadicInt p₀ →+* E where
  toFun a := algebraMap (Padic p₀) E (a : Padic p₀)
  map_one' := by simp
  map_mul' a b := by simp
  map_zero' := by simp
  map_add' a b := by simp

lemma norm_embHom {p₀ : ℕ} [Fact p₀.Prime] {E : Type*} [NontriviallyNormedField E] [NormedAlgebra (Padic p₀) E]
    (a : PadicInt p₀) : ‖embHom p₀ E a‖ = ‖a‖ := by
  change ‖algebraMap (Padic p₀) E (a : Padic p₀)‖ = ‖a‖
  rw [norm_algMap_eq, PadicInt.norm_coe]

lemma norm_embHom_le_one {p₀ : ℕ} [Fact p₀.Prime] {E : Type*} [NontriviallyNormedField E] [NormedAlgebra (Padic p₀) E]
    (a : PadicInt p₀) : ‖embHom p₀ E a‖ ≤ 1 := by
  rw [norm_embHom]
  exact PadicInt.norm_le_one a

lemma continuous_embHom {p₀ : ℕ} [Fact p₀.Prime] {E : Type*} [NontriviallyNormedField E] [NormedAlgebra (Padic p₀) E] :
    Continuous (embHom p₀ E) := by
  rw [Metric.continuous_iff]
  intro a ε hε
  refine ⟨ε, hε, fun b hb => ?_⟩
  rw [dist_eq_norm, ← map_sub, norm_embHom, ← dist_eq_norm]
  exact hb

lemma isUnit_of_pow7_eq_one {R : Type*} [CommMonoid R] {x : R} (h : x ^ 7 = 1) : IsUnit x :=
  isUnit_iff_exists_inv.mpr ⟨x ^ 6, by rw [← pow_succ', h]⟩

lemma continuous_finset_sum_aux {ι X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma norm_p₀_E {p₀ : ℕ} [Fact p₀.Prime] {E : Type*} [NontriviallyNormedField E] [NormedAlgebra (Padic p₀) E] :
    ‖(p₀ : E)‖ = (p₀ : ℝ)⁻¹ := by
  have h : (p₀ : E) = algebraMap (Padic p₀) E (p₀ : Padic p₀) := (map_natCast (algebraMap (Padic p₀) E) p₀).symm
  rw [h, norm_algMap_eq, Padic.norm_p]

lemma isUnit_seven_padicInt {p₀ : ℕ} [Fact p₀.Prime] (hp8 : 8 ≤ p₀) : IsUnit (7 : PadicInt p₀) := by
  rw [PadicInt.isUnit_iff]
  have hcoe : ‖(7 : PadicInt p₀)‖ = ‖((7 : ℕ) : Padic p₀)‖ := by
    rw [← PadicInt.norm_coe]; norm_cast
  rw [hcoe, Padic.norm_eq_zpow_neg_valuation (by norm_num : ((7 : ℕ) : Padic p₀) ≠ 0),
    Padic.valuation_natCast]
  have hndvd : ¬ p₀ ∣ 7 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hm : multiplicity p₀ 7 = 0 := by
    by_contra h0
    exact hndvd ((dvd_pow_self p₀ h0).trans (pow_multiplicity_dvd p₀ 7))
  simp [hm]

lemma isUnit_z_sq_add_one {p₀ : ℕ} [Fact p₀.Prime] (hp8 : 8 ≤ p₀)
    {ζ : PadicInt p₀} (hζ : IsPrimitiveRoot ζ 7) :
    IsUnit (ζ ^ 2 + 1) := by
  by_contra hnu
  have hlt : ‖ζ ^ 2 + 1‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _)
    (fun h => hnu (PadicInt.isUnit_iff.mpr h))
  have hle : ‖ζ ^ 2 + 1‖ ≤ ((p₀ : ℝ)⁻¹) ^ 1 := by
    by_cases h0 : ζ ^ 2 + 1 = 0
    · rw [h0, norm_zero]; exact pow_nonneg (inv_p₀_pos p₀).le 1
    · rw [PadicInt.norm_eq_zpow_neg_valuation h0, zpow_neg, zpow_natCast, ← inv_pow, pow_one]
      have hv : 1 ≤ (ζ ^ 2 + 1).valuation := by
        by_contra hv0
        have hvz : (ζ ^ 2 + 1).valuation = 0 := by omega
        rw [PadicInt.norm_eq_zpow_neg_valuation h0, hvz, Nat.cast_zero, neg_zero, zpow_zero] at hlt
        exact lt_irrefl 1 hlt
      simpa using pow_le_pow_of_le_one (inv_p₀_pos p₀).le (inv_p₀_lt_one p₀).le hv
  have hmem : ζ ^ 2 + 1 ∈ RingHom.ker (PadicInt.toZModPow (p := p₀) 1) := by
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg, zpow_natCast, ← inv_pow]
    exact hle
  have h0 : PadicInt.toZModPow (p := p₀) 1 (ζ ^ 2 + 1) = 0 := hmem
  let zmod : ZMod (p₀ ^ 1) := PadicInt.toZModPow (p := p₀) 1 ζ
  have hz2 : zmod ^ 2 = -1 := by
    have h1 : zmod ^ 2 + 1 = 0 := by simpa [zmod, map_add, map_pow, map_one] using h0
    exact eq_neg_of_add_eq_zero_left h1
  have hz4 : zmod ^ 4 = 1 := by
    calc zmod ^ 4 = (zmod ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hz2]
      _ = 1 := by ring
  have hz7 : zmod ^ 7 = 1 := by
    have : PadicInt.toZModPow (p := p₀) 1 (ζ ^ 7) = 1 := by rw [hζ.pow_eq_one, map_one]
    simpa [zmod, map_pow] using this
  have hz1 : zmod = 1 := by
    calc zmod = zmod ^ 7 * zmod := by rw [hz7, one_mul]
      _ = (zmod ^ 4) ^ 2 := by ring
      _ = 1 := by rw [hz4, one_pow]
  have h2zero : (2 : ZMod (p₀ ^ 1)) = 0 := by
    have h1 : zmod ^ 2 + 1 = 0 := by simpa [zmod, map_add, map_pow, map_one] using h0
    rw [hz1] at h1
    norm_num at h1
    exact h1
  have hdvd : p₀ ^ 1 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p₀ ^ 1)).mp (by simpa using h2zero)
  rw [pow_one] at hdvd
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) hdvd

lemma norm_logTerm_coeff_le_one {p₀ : ℕ} [Fact p₀.Prime] (n : ℕ) :
    ‖(p₀ : Padic p₀) ^ n / ((n + 1 : ℕ) : Padic p₀)‖ ≤ 1 := by
  have hn_ne : ((n + 1 : ℕ) : Padic p₀) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hp_norm : ‖(p₀ : Padic p₀)‖ = (p₀ : ℝ)⁻¹ := Padic.norm_p
  rw [norm_div, norm_pow, hp_norm,
    Padic.norm_eq_zpow_neg_valuation hn_ne, Padic.valuation_natCast,
    zpow_neg, zpow_natCast, inv_pow]
  have hv_le : multiplicity p₀ (n + 1) ≤ n := by
    have hdvd : p₀ ^ multiplicity p₀ (n + 1) ∣ n + 1 := pow_multiplicity_dvd p₀ (n + 1)
    have hle : p₀ ^ multiplicity p₀ (n + 1) ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdvd
    have hp2 : 2 ≤ p₀ := (Fact.out : p₀.Prime).two_le
    have hpow : ∀ v : ℕ, v + 1 ≤ p₀ ^ v := by
      intro v
      induction v with
      | zero => simp
      | succ v ih => rw [pow_succ]; nlinarith
    have := hpow (multiplicity p₀ (n + 1))
    omega
  have hpos : (0 : ℝ) < ((p₀ : ℝ)⁻¹) ^ multiplicity p₀ (n + 1) := pow_pos (inv_p₀_pos p₀) _
  rw [← inv_pow, ← inv_pow, div_le_one hpos]
  exact pow_le_pow_of_le_one (inv_p₀_pos p₀).le (inv_p₀_lt_one p₀).le hv_le

lemma tsum_mem_closed_addSubgroup {ι E : Type*} [AddCommGroup E] [TopologicalSpace E]
    {S : AddSubgroup E} (hS : IsClosed (S : Set E)) {f : ι → E} (hf : Summable f)
    (hmem : ∀ n : ι, f n ∈ S) : (∑' n : ι, f n) ∈ S :=
  hS.mem_of_tendsto hf.hasSum (Filter.Eventually.of_forall fun _ => S.sum_mem fun n _ => hmem n)

/-! ### 2. Structure of the 7-dimensional tame extension E / Q_p₀ and Galois isometries -/

lemma zpow_strictAnti_of_pos_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {a b : ℤ}
    (hab : a < b) : x ^ b < x ^ a := by
  have hk_pos : 0 < (b - a).toNat := by omega
  have hb : b = a + ((b - a).toNat : ℤ) := by omega
  rw [hb, zpow_add₀ hx0.ne', zpow_natCast]
  have hlt1 : x ^ (b - a).toNat < 1 := pow_lt_one₀ hx0.le hx1 hk_pos.ne'
  have hxa : 0 < x ^ a := zpow_pos hx0 a
  nlinarith

lemma zpow_le_iff_of_pos_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {a b : ℤ} :
    x ^ a ≤ x ^ b ↔ b ≤ a := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge h (zpow_strictAnti_of_pos_lt_one hx0 hx1 hlt)
  · intro h
    rcases eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact (zpow_strictAnti_of_pos_lt_one hx0 hx1 hlt).le

lemma padic_norm_eq_zpow_w {p₀ : ℕ} [Fact p₀.Prime] {w : ℝ} (hw7 : w ^ 7 = (p₀ : ℝ)⁻¹)
    {c : Padic p₀} (hc : c ≠ 0) :
    ‖c‖ = w ^ ((7 : ℤ) * c.valuation) := by
  rw [Padic.norm_eq_zpow_neg_valuation hc, zpow_neg, ← inv_zpow, ← hw7,
    ← zpow_natCast w 7, ← zpow_mul]
  norm_cast

lemma strict_norm_basis_eq_max {p₀ : ℕ} [Fact p₀.Prime] {E : Type*}
    [NontriviallyNormedField E] [NormedAlgebra (Padic p₀) E] [IsUltrametricDist E]
    {w : E} (hw0 : 0 < ‖w‖) (hw1 : ‖w‖ < 1) (hw7 : ‖w‖ ^ 7 = (p₀ : ℝ)⁻¹)
    (c : Fin 7 → Padic p₀) :
    ‖∑ u : Fin 7, algebraMap (Padic p₀) E (c u) * w ^ u.val‖ =
      Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ (fun u : Fin 7 => ‖c u‖ * ‖w‖ ^ u.val) := by
  classical
  have hterm : ∀ u : Fin 7, ‖algebraMap (Padic p₀) E (c u) * w ^ u.val‖ = ‖c u‖ * ‖w‖ ^ u.val :=
    fun u => by rw [norm_mul, norm_algMap_eq, norm_pow]
  by_cases hall : ∀ u : Fin 7, c u = 0
  · have hzero : ∑ u : Fin 7, algebraMap (Padic p₀) E (c u) * w ^ u.val = 0 := by
      simp [hall]
    rw [hzero, norm_zero]
    symm
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun u _ => by simp [hall u])
    · exact Finset.le_sup'_of_le _ (Finset.mem_univ (0 : Fin 7)) (by simp [hall 0])
  · push Not at hall
    let S : Finset (Fin 7) := Finset.univ.filter (fun u => c u ≠ 0)
    have hSne : S.Nonempty := by
      rcases hall with ⟨u, hu⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    obtain ⟨j₀, hj₀S, hj₀_max⟩ :=
      Finset.exists_max_image S (fun u => ‖c u‖ * ‖w‖ ^ u.val) hSne
    have hj₀_ne : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
    have hj₀_pos : 0 < ‖c j₀‖ * ‖w‖ ^ j₀.val :=
      mul_pos (norm_pos_iff.mpr hj₀_ne) (pow_pos hw0 _)
    have hstrict : ∀ u : Fin 7, u ≠ j₀ →
        ‖algebraMap (Padic p₀) E (c u) * w ^ u.val‖ <
          ‖algebraMap (Padic p₀) E (c j₀) * w ^ j₀.val‖ := by
      intro u hu
      rw [hterm u, hterm j₀]
      by_cases hcu : c u = 0
      · simp [hcu, hj₀_pos]
      · have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcu⟩
        apply lt_of_le_of_ne (hj₀_max u huS)
        intro heq
        rw [padic_norm_eq_zpow_w hw7 hcu, padic_norm_eq_zpow_w hw7 hj₀_ne,
          ← zpow_natCast ‖w‖ u.val, ← zpow_natCast ‖w‖ j₀.val,
          ← zpow_add₀ hw0.ne', ← zpow_add₀ hw0.ne'] at heq
        have hexp : (7 : ℤ) * (c u).valuation + (u.val : ℤ) =
            (7 : ℤ) * (c j₀).valuation + (j₀.val : ℤ) := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (zpow_strictAnti_of_pos_lt_one hw0 hw1 hlt).ne' heq
          · exact (zpow_strictAnti_of_pos_lt_one hw0 hw1 hgt).ne heq
        have hu7 : u.val < 7 := u.isLt
        have hj7 : j₀.val < 7 := j₀.isLt
        have hval : u.val = j₀.val := by omega
        exact hu (Fin.ext hval)
    have hrest : ‖∑ u ∈ Finset.univ.erase j₀, algebraMap (Padic p₀) E (c u) * w ^ u.val‖ <
        ‖algebraMap (Padic p₀) E (c j₀) * w ^ j₀.val‖ := by
      let T := Finset.univ.erase j₀
      by_cases hT : T.Nonempty
      · obtain ⟨k, hkT, hkmax⟩ :=
          Finset.exists_max_image T (fun u => ‖algebraMap (Padic p₀) E (c u) * w ^ u.val‖) hT
        have hsum_le : ‖∑ u ∈ T, algebraMap (Padic p₀) E (c u) * w ^ u.val‖ ≤
            ‖algebraMap (Padic p₀) E (c k) * w ^ k.val‖ :=
          norm_finset_sum_le T _ _ (norm_nonneg _) (fun u hu => hkmax u hu)
        exact lt_of_le_of_lt hsum_le (hstrict k (Finset.ne_of_mem_erase hkT))
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        change ‖∑ u ∈ T, algebraMap (Padic p₀) E (c u) * w ^ u.val‖ < _
        rw [hT, Finset.sum_empty, norm_zero, hterm j₀]
        exact hj₀_pos
    have hsplit : ∑ u : Fin 7, algebraMap (Padic p₀) E (c u) * w ^ u.val =
        (algebraMap (Padic p₀) E (c j₀) * w ^ j₀.val) +
          ∑ u ∈ Finset.univ.erase j₀, algebraMap (Padic p₀) E (c u) * w ^ u.val := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    rw [hsplit, norm_add_eq_left hrest, hterm j₀]
    symm
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun u _ => ?_
      by_cases hcu : c u = 0
      · simp [hcu, hj₀_pos.le]
      · exact hj₀_max u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hcu⟩)
    · exact Finset.le_sup'_of_le _ (Finset.mem_univ j₀) le_rfl

lemma pi_norm_props {p₀ : ℕ} [Fact p₀.Prime] {E : Type*} [NontriviallyNormedField E] [NormedAlgebra (Padic p₀) E]
    {π : E} (hπ7 : π ^ 7 = (p₀ : E)) :
    ‖π‖ ^ 7 = (p₀ : ℝ)⁻¹ ∧ 0 < ‖π‖ ∧ ‖π‖ < 1 := by
  have h7 : ‖π‖ ^ 7 = (p₀ : ℝ)⁻¹ := by
    rw [← norm_pow, hπ7, norm_p₀_E]
  have hpos : 0 < ‖π‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖π‖ = 0 := le_antisymm hle (norm_nonneg π)
    rw [h0, zero_pow (by decide)] at h7
    exact (inv_p₀_pos p₀).ne h7
  have hlt1 : ‖π‖ < 1 := by
    by_contra hge
    push Not at hge
    have h1 : (1 : ℝ) ≤ ‖π‖ ^ 7 := one_le_pow₀ hge
    rw [h7] at h1
    exact not_lt_of_ge h1 (inv_p₀_lt_one p₀)
  exact ⟨h7, hpos, hlt1⟩

noncomputable def piBasis {p₀ : ℕ} [Fact p₀.Prime] {E : Type*} [NontriviallyNormedField E] [NormedAlgebra (Padic p₀) E]
    [IsUltrametricDist E] (hfin : Module.finrank (Padic p₀) E = 7)
    {π : E} (hπ7 : π ^ 7 = (p₀ : E)) : Module.Basis (Fin 7) (Padic p₀) E := by
  have ⟨h7, hpos, hlt1⟩ := pi_norm_props hπ7
  have hli : LinearIndependent (Padic p₀) (fun u : Fin 7 => π ^ u.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hc' : ∑ u : Fin 7, algebraMap (Padic p₀) E (c u) * π ^ u.val = 0 := by
      simpa [Algebra.smul_def] using hc
    have hmax := strict_norm_basis_eq_max hpos hlt1 h7 c
    rw [hc', norm_zero] at hmax
    have hle : ‖c j‖ * ‖π‖ ^ j.val ≤ 0 := by
      rw [hmax]
      exact Finset.le_sup'_of_le (fun u : Fin 7 => ‖c u‖ * ‖π‖ ^ u.val) (Finset.mem_univ j) le_rfl
    have hcj0 : ‖c j‖ ≤ 0 := nonpos_of_mul_nonpos_left hle (pow_pos hpos j.val)
    exact norm_eq_zero.mp (le_antisymm hcj0 (norm_nonneg _))
  exact basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hfin])

lemma piBasis_apply {p₀ : ℕ} [Fact p₀.Prime] {E : Type*} [NontriviallyNormedField E] [NormedAlgebra (Padic p₀) E]
    [IsUltrametricDist E] (hfin : Module.finrank (Padic p₀) E = 7)
    {π : E} (hπ7 : π ^ 7 = (p₀ : E)) (u : Fin 7) :
    piBasis hfin hπ7 u = π ^ u.val := by
  simp [piBasis]

lemma piBasis_sum_repr {p₀ : ℕ} [Fact p₀.Prime] {E : Type*} [NontriviallyNormedField E] [NormedAlgebra (Padic p₀) E]
    [IsUltrametricDist E] (hfin : Module.finrank (Padic p₀) E = 7)
    {π : E} (hπ7 : π ^ 7 = (p₀ : E)) (x : E) :
    ∑ u : Fin 7, algebraMap (Padic p₀) E ((piBasis hfin hπ7).repr x u) * π ^ u.val = x := by
  have h := (piBasis hfin hπ7).sum_repr x
  simpa [piBasis_apply, Algebra.smul_def] using h

def closedBallSub {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    (ρ : ℝ) (hρ : 0 < ρ) : AddSubgroup K :=
  (IsUltrametricDist.closedBall_openAddSubgroup K hρ).toAddSubgroup

lemma mem_closedBallSub {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {ρ : ℝ} (hρ : 0 < ρ) {x : K} : x ∈ closedBallSub ρ hρ ↔ ‖x‖ ≤ ρ := by
  change x ∈ Metric.closedBall (0 : K) ρ ↔ ‖x‖ ≤ ρ
  simp [Metric.mem_closedBall, dist_zero_right]

noncomputable def piCoordAddEquiv {p₀ : ℕ} [Fact p₀.Prime] {E : Type*} [NontriviallyNormedField E]
    [NormedAlgebra (Padic p₀) E] [IsUltrametricDist E]
    (hfin : Module.finrank (Padic p₀) E = 7) {π : E} (hπ7 : π ^ 7 = (p₀ : E)) :
    (Fin 7 → PadicInt p₀) ≃+ closedBallSub (1 : ℝ) zero_lt_one (K := E) := by
  have ⟨h7, hpos, hlt1⟩ := pi_norm_props hπ7
  let f : (Fin 7 → PadicInt p₀) →+ closedBallSub (1 : ℝ) zero_lt_one (K := E) :=
    { toFun := fun a => ⟨∑ u : Fin 7, embHom p₀ E (a u) * π ^ u.val, by
        rw [mem_closedBallSub]
        refine norm_finset_sum_le _ _ _ zero_le_one fun u _ => ?_
        rw [norm_mul, norm_embHom, norm_pow]
        calc ‖a u‖ * ‖π‖ ^ u.val ≤ 1 * 1 :=
              mul_le_mul (PadicInt.norm_le_one _) (pow_le_one₀ hpos.le hlt1.le)
                (pow_nonneg hpos.le _) zero_le_one
          _ = 1 := one_mul 1⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp [map_add, add_mul, Finset.sum_add_distrib] }
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    have hdiff : ∑ u : Fin 7, algebraMap (Padic p₀) E ((a u - b u : PadicInt p₀) : Padic p₀) * π ^ u.val = 0 := by
      have hval : ∑ u : Fin 7, embHom p₀ E (a u) * π ^ u.val = ∑ u : Fin 7, embHom p₀ E (b u) * π ^ u.val :=
        congrArg Subtype.val hab
      calc ∑ u : Fin 7, algebraMap (Padic p₀) E ((a u - b u : PadicInt p₀) : Padic p₀) * π ^ u.val
          = ∑ u : Fin 7, (embHom p₀ E (a u) * π ^ u.val - embHom p₀ E (b u) * π ^ u.val) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            change embHom p₀ E (a u - b u) * π ^ u.val = _
            rw [map_sub, sub_mul]
        _ = (∑ u : Fin 7, embHom p₀ E (a u) * π ^ u.val) - ∑ u : Fin 7, embHom p₀ E (b u) * π ^ u.val :=
            Finset.sum_sub_distrib _ _
        _ = 0 := sub_eq_zero.mpr hval
    have hmax := strict_norm_basis_eq_max hpos hlt1 h7 (fun u => ((a u - b u : PadicInt p₀) : Padic p₀))
    rw [hdiff, norm_zero] at hmax
    ext j
    have hle : ‖((a j - b j : PadicInt p₀) : Padic p₀)‖ * ‖π‖ ^ j.val ≤ 0 := by
      rw [hmax]
      exact Finset.le_sup'_of_le _ (Finset.mem_univ j) le_rfl
    have h0 : ‖a j - b j‖ = 0 := by
      rw [← PadicInt.norm_coe]
      exact le_antisymm (nonpos_of_mul_nonpos_left hle (pow_pos hpos j.val)) (norm_nonneg _)
    have hsub0 : a j - b j = 0 := norm_eq_zero.mp h0
    exact congrArg (fun x : PadicInt p₀ => (x : Padic p₀)) (sub_eq_zero.mp hsub0)
  · rintro ⟨x, hx⟩
    rw [mem_closedBallSub] at hx
    let c : Fin 7 → Padic p₀ := fun u => (piBasis hfin hπ7).repr x u
    have hsum : ∑ u : Fin 7, algebraMap (Padic p₀) E (c u) * π ^ u.val = x :=
      piBasis_sum_repr hfin hπ7 x
    have hmax := strict_norm_basis_eq_max hpos hlt1 h7 c
    rw [hsum] at hmax
    have hc_le : ∀ j : Fin 7, ‖c j‖ ≤ 1 := by
      intro j
      by_cases hcj : c j = 0
      · simp [hcj]
      · have hle1 : ‖c j‖ * ‖π‖ ^ j.val ≤ 1 := by
          have h1 : ‖c j‖ * ‖π‖ ^ j.val ≤ ‖x‖ := by
            rw [hmax]
            exact Finset.le_sup'_of_le (fun u : Fin 7 => ‖c u‖ * ‖π‖ ^ u.val) (Finset.mem_univ j) le_rfl
          exact h1.trans hx
        rw [padic_norm_eq_zpow_w h7 hcj, ← zpow_natCast ‖π‖ j.val, ← zpow_add₀ hpos.ne'] at hle1
        have hle0 : (0 : ℤ) ≤ (7 : ℤ) * (c j).valuation + (j.val : ℤ) := by
          have h1 : ‖π‖ ^ ((7 : ℤ) * (c j).valuation + (j.val : ℤ)) ≤ ‖π‖ ^ (0 : ℤ) := by
            simpa using hle1
          exact (zpow_le_iff_of_pos_lt_one hpos hlt1).mp h1
        have hj7 : j.val < 7 := j.isLt
        have hv0 : (0 : ℤ) ≤ (c j).valuation := by omega
        rw [padic_norm_eq_zpow_w h7 hcj]
        have h2 : (0 : ℤ) ≤ (7 : ℤ) * (c j).valuation := by omega
        simpa using (zpow_le_iff_of_pos_lt_one hpos hlt1).mpr h2
    refine ⟨fun u => ⟨c u, hc_le u⟩, ?_⟩
    ext
    exact hsum

/-- Galois automorphism sending `π ↦ π * (embHom p₀ E ζ) ^ k.val` and fixing `Padic p₀`. -/
noncomputable def galoisAut {p₀ : ℕ} [Fact p₀.Prime] {E : Type*} [NontriviallyNormedField E]
    [NormedAlgebra (Padic p₀) E] [IsUltrametricDist E]
    (hfin : Module.finrank (Padic p₀) E = 7) {π : E} (hπ7 : π ^ 7 = (p₀ : E))
    {ζ : PadicInt p₀} (hζ : IsPrimitiveRoot ζ 7) (k : Fin 7) : E →+* E := by
  let b := piBasis hfin hπ7
  let z : E := embHom p₀ E ζ
  let w : E := π * z ^ k.val
  have hw7 : w ^ 7 = (p₀ : E) := by
    dsimp only [w, z]
    rw [mul_pow, hπ7, ← pow_mul, mul_comm k.val 7, pow_mul, ← map_pow, hζ.pow_eq_one,
      map_one, one_pow, mul_one]
  let f : E →ₗ[Padic p₀] E := b.constr (Padic p₀) (fun u => w ^ u.val)
  have hf_pow : ∀ u : Fin 7, f (π ^ u.val) = w ^ u.val := fun u => by
    have := b.constr_basis (Padic p₀) (fun u : Fin 7 => w ^ u.val) u
    simpa [f, b, piBasis_apply] using this
  have hf_nat : ∀ n : ℕ, f (π ^ n) = w ^ n := by
    intro n
    have hdiv : 7 * (n / 7) + Nat.mod n 7 = n := Nat.div_add_mod n 7
    have hlt : Nat.mod n 7 < 7 := Nat.mod_lt n (by decide)
    have hπ_n : π ^ n = ((p₀ : Padic p₀) ^ (n / 7)) • π ^ (Nat.mod n 7) := by
      rw [Algebra.smul_def, map_pow, map_natCast, ← hπ7, ← pow_mul, ← pow_add, hdiv]
    rw [hπ_n, map_smul, hf_pow ⟨Nat.mod n 7, hlt⟩, Algebra.smul_def, map_pow, map_natCast,
      ← hw7, ← pow_mul, ← pow_add]
    exact congrArg (w ^ ·) hdiv
  refine
    { toFun := f
      map_one' := by simpa using hf_nat 0
      map_zero' := map_zero f
      map_add' := map_add f
      map_mul' := ?_ }
  intro x y
  have hx : x = ∑ u : Fin 7, (b.repr x u) • π ^ u.val := by
    simpa [b, piBasis_apply] using (b.sum_repr x).symm
  have hy : y = ∑ v : Fin 7, (b.repr y v) • π ^ v.val := by
    simpa [b, piBasis_apply] using (b.sum_repr y).symm
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  rw [Finset.sum_mul_sum, map_sum, map_sum, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [smul_mul_smul_comm, map_smul, ← pow_add, hf_nat, map_smul, map_smul,
    smul_mul_smul_comm, hf_pow u, hf_pow v, ← pow_add]

lemma galoisAut_algMap {p₀ : ℕ} [Fact p₀.Prime] {E : Type*} [NontriviallyNormedField E]
    [NormedAlgebra (Padic p₀) E] [IsUltrametricDist E]
    (hfin : Module.finrank (Padic p₀) E = 7) {π : E} (hπ7 : π ^ 7 = (p₀ : E))
    {ζ : PadicInt p₀} (hζ : IsPrimitiveRoot ζ 7) (k : Fin 7) (c : Padic p₀) :
    galoisAut hfin hπ7 hζ k (algebraMap (Padic p₀) E c) = algebraMap (Padic p₀) E c := by
  rw [Algebra.algebraMap_eq_smul_one]
  change (piBasis hfin hπ7).constr (Padic p₀) (fun u => (π * (embHom p₀ E ζ) ^ k.val) ^ u.val) (c • (1 : E)) = _
  rw [map_smul]
  have h1 : (piBasis hfin hπ7).constr (Padic p₀) (fun u => (π * (embHom p₀ E ζ) ^ k.val) ^ u.val) (1 : E) = 1 :=
    (galoisAut hfin hπ7 hζ k).map_one
  rw [h1]

lemma galoisAut_emb {p₀ : ℕ} [Fact p₀.Prime] {E : Type*} [NontriviallyNormedField E]
    [NormedAlgebra (Padic p₀) E] [IsUltrametricDist E]
    (hfin : Module.finrank (Padic p₀) E = 7) {π : E} (hπ7 : π ^ 7 = (p₀ : E))
    {ζ : PadicInt p₀} (hζ : IsPrimitiveRoot ζ 7) (k : Fin 7) (a : PadicInt p₀) :
    galoisAut hfin hπ7 hζ k (embHom p₀ E a) = embHom p₀ E a :=
  galoisAut_algMap hfin hπ7 hζ k (a : Padic p₀)

lemma galoisAut_pi {p₀ : ℕ} [Fact p₀.Prime] {E : Type*} [NontriviallyNormedField E]
    [NormedAlgebra (Padic p₀) E] [IsUltrametricDist E]
    (hfin : Module.finrank (Padic p₀) E = 7) {π : E} (hπ7 : π ^ 7 = (p₀ : E))
    {ζ : PadicInt p₀} (hζ : IsPrimitiveRoot ζ 7) (k : Fin 7) :
    galoisAut hfin hπ7 hζ k π = π * (embHom p₀ E ζ) ^ k.val := by
  have h := (piBasis hfin hπ7).constr_basis (Padic p₀) (fun u => (π * (embHom p₀ E ζ) ^ k.val) ^ u.val) (1 : Fin 7)
  simpa [galoisAut, piBasis_apply] using h

lemma galoisAut_norm {p₀ : ℕ} [Fact p₀.Prime] {E : Type*} [NontriviallyNormedField E]
    [NormedAlgebra (Padic p₀) E] [IsUltrametricDist E]
    (hfin : Module.finrank (Padic p₀) E = 7) {π : E} (hπ7 : π ^ 7 = (p₀ : E))
    {ζ : PadicInt p₀} (hζ : IsPrimitiveRoot ζ 7) (k : Fin 7) (x : E) :
    ‖galoisAut hfin hπ7 hζ k x‖ = ‖x‖ := by
  have ⟨h7, hpos, hlt1⟩ := pi_norm_props hπ7
  have hζ_u : IsUnit ζ := isUnit_of_pow7_eq_one hζ.pow_eq_one
  have hz_norm : ‖embHom p₀ E ζ‖ = 1 := by
    rw [norm_embHom, PadicInt.isUnit_iff.mp hζ_u]
  let w : E := π * (embHom p₀ E ζ) ^ k.val
  have hw_norm : ‖w‖ = ‖π‖ := by
    dsimp only [w]
    rw [norm_mul, norm_pow, hz_norm, one_pow, mul_one]
  let c : Fin 7 → Padic p₀ := fun u => (piBasis hfin hπ7).repr x u
  have hx : x = ∑ u : Fin 7, algebraMap (Padic p₀) E (c u) * π ^ u.val :=
    (piBasis_sum_repr hfin hπ7 x).symm
  have hgx : galoisAut hfin hπ7 hζ k x = ∑ u : Fin 7, algebraMap (Padic p₀) E (c u) * w ^ u.val := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, map_pow, galoisAut_algMap, galoisAut_pi]
  rw [hgx, strict_norm_basis_eq_max (hw_norm.symm ▸ hpos) (hw_norm.symm ▸ hlt1) (hw_norm.symm ▸ h7) c,
    hw_norm, ← strict_norm_basis_eq_max hpos hlt1 h7 c, ← hx]

lemma galoisAut_continuous {p₀ : ℕ} [Fact p₀.Prime] {E : Type*} [NontriviallyNormedField E]
    [NormedAlgebra (Padic p₀) E] [IsUltrametricDist E]
    (hfin : Module.finrank (Padic p₀) E = 7) {π : E} (hπ7 : π ^ 7 = (p₀ : E))
    {ζ : PadicInt p₀} (hζ : IsPrimitiveRoot ζ 7) (k : Fin 7) :
    Continuous (galoisAut hfin hπ7 hζ k) := by
  rw [Metric.continuous_iff]
  intro a ε hε
  refine ⟨ε, hε, fun b hb => ?_⟩
  rw [dist_eq_norm, ← map_sub, galoisAut_norm, ← dist_eq_norm]
  exact hb

lemma galoisAut_hasSum {p₀ : ℕ} [Fact p₀.Prime] {ι E : Type*} [NontriviallyNormedField E]
    [NormedAlgebra (Padic p₀) E] [IsUltrametricDist E]
    (hfin : Module.finrank (Padic p₀) E = 7) {π : E} (hπ7 : π ^ 7 = (p₀ : E))
    {ζ : PadicInt p₀} (hζ : IsPrimitiveRoot ζ 7) (k : Fin 7)
    {f : ι → E} {a : E} (hf : HasSum f a) :
    HasSum (fun n => galoisAut hfin hπ7 hζ k (f n)) (galoisAut hfin hπ7 hζ k a) := by
  have ht := ((galoisAut_continuous hfin hπ7 hζ k).tendsto a).comp hf
  exact ht.congr fun s => by simp [map_sum]

lemma galoisAut_summable {p₀ : ℕ} [Fact p₀.Prime] {ι E : Type*} [NontriviallyNormedField E]
    [NormedAlgebra (Padic p₀) E] [IsUltrametricDist E]
    (hfin : Module.finrank (Padic p₀) E = 7) {π : E} (hπ7 : π ^ 7 = (p₀ : E))
    {ζ : PadicInt p₀} (hζ : IsPrimitiveRoot ζ 7) (k : Fin 7)
    {f : ι → E} (hf : Summable f) :
    Summable (fun n => galoisAut hfin hπ7 hζ k (f n)) :=
  ⟨galoisAut hfin hπ7 hζ k (∑' n, f n), galoisAut_hasSum hfin hπ7 hζ k hf.hasSum⟩

lemma galoisAut_tsum {p₀ : ℕ} [Fact p₀.Prime] {ι E : Type*} [NontriviallyNormedField E]
    [NormedAlgebra (Padic p₀) E] [IsUltrametricDist E]
    (hfin : Module.finrank (Padic p₀) E = 7) {π : E} (hπ7 : π ^ 7 = (p₀ : E))
    {ζ : PadicInt p₀} (hζ : IsPrimitiveRoot ζ 7) (k : Fin 7)
    {f : ι → E} (hf : Summable f) :
    galoisAut hfin hπ7 hζ k (∑' n, f n) = ∑' n, galoisAut hfin hπ7 hζ k (f n) :=
  (galoisAut_hasSum hfin hπ7 hζ k hf.hasSum).tsum_eq.symm

/-! ### 3. Polynomial multiplication mod `w^7 = emb c` and order arithmetic -/

noncomputable def polyMul {p₀ : ℕ} [Fact p₀.Prime] (c : PadicInt p₀) (a b : Fin 7 → PadicInt p₀) : Fin 7 → PadicInt p₀ :=
  fun m => ∑ u : Fin 7, ∑ v : Fin 7,
    if u.val + v.val = m.val then a u * b v
    else if u.val + v.val = m.val + 7 then c * a u * b v
    else 0

lemma eval_polyMul {p₀ : ℕ} [Fact p₀.Prime] {E : Type*} [NontriviallyNormedField E] [NormedAlgebra (Padic p₀) E]
    {w : E} {c : PadicInt p₀} (hw7 : w ^ 7 = embHom p₀ E c)
    (a b : Fin 7 → PadicInt p₀) :
    (∑ u : Fin 7, embHom p₀ E (a u) * w ^ u.val) * (∑ v : Fin 7, embHom p₀ E (b v) * w ^ v.val) =
      ∑ m : Fin 7, embHom p₀ E (polyMul c a b m) * w ^ m.val := by
  classical
  rw [Finset.sum_mul_sum]
  have hterm : ∀ u v : Fin 7,
      (embHom p₀ E (a u) * w ^ u.val) * (embHom p₀ E (b v) * w ^ v.val) =
        ∑ m : Fin 7,
          embHom p₀ E (if u.val + v.val = m.val then a u * b v
            else if u.val + v.val = m.val + 7 then c * a u * b v else 0) * w ^ m.val := by
    intro u v
    by_cases hlt : u.val + v.val < 7
    · let m₀ : Fin 7 := ⟨u.val + v.val, hlt⟩
      rw [Finset.sum_eq_single m₀]
      · simp only [m₀, ↓reduceIte, map_mul, pow_add]
        ring
      · intro m _ hm
        have h1 : u.val + v.val ≠ m.val := fun h => hm (Fin.ext h.symm)
        have h2 : u.val + v.val ≠ m.val + 7 := by omega
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ m₀) h
    · have hge : 7 ≤ u.val + v.val := Nat.le_of_not_lt hlt
      have hsub : u.val + v.val - 7 < 7 := by omega
      let m₀ : Fin 7 := ⟨u.val + v.val - 7, hsub⟩
      rw [Finset.sum_eq_single m₀]
      · have h1 : u.val + v.val ≠ m₀.val := by dsimp [m₀]; omega
        have h2 : u.val + v.val = m₀.val + 7 := by dsimp [m₀]; omega
        have hite : (if u.val + v.val = m₀.val then a u * b v
            else if u.val + v.val = m₀.val + 7 then c * a u * b v else 0) = c * a u * b v := by
          simp [h2]
        rw [hite, map_mul, map_mul]
        have hpow : w ^ u.val * w ^ v.val = embHom p₀ E c * w ^ m₀.val := by
          rw [← pow_add, h2, pow_add, hw7, mul_comm]
        calc (embHom p₀ E (a u) * w ^ u.val) * (embHom p₀ E (b v) * w ^ v.val)
            = embHom p₀ E (a u) * embHom p₀ E (b v) * (w ^ u.val * w ^ v.val) := by ring
          _ = embHom p₀ E (a u) * embHom p₀ E (b v) * (embHom p₀ E c * w ^ m₀.val) := by rw [hpow]
          _ = embHom p₀ E c * embHom p₀ E (a u) * embHom p₀ E (b v) * w ^ m₀.val := by ring
      · intro m _ hm
        have h1 : u.val + v.val ≠ m.val := by omega
        have h2 : u.val + v.val ≠ m.val + 7 := fun h => hm (Fin.ext (by dsimp [m₀]; omega))
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ m₀) h
  calc ∑ u : Fin 7, ∑ v : Fin 7, (embHom p₀ E (a u) * w ^ u.val) * (embHom p₀ E (b v) * w ^ v.val)
      = ∑ u : Fin 7, ∑ v : Fin 7, ∑ m : Fin 7,
          embHom p₀ E (if u.val + v.val = m.val then a u * b v
            else if u.val + v.val = m.val + 7 then c * a u * b v else 0) * w ^ m.val :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hterm u v
    _ = ∑ m : Fin 7, ∑ u : Fin 7, ∑ v : Fin 7,
          embHom p₀ E (if u.val + v.val = m.val then a u * b v
            else if u.val + v.val = m.val + 7 then c * a u * b v else 0) * w ^ m.val := by
        trans ∑ u : Fin 7, ∑ m : Fin 7, ∑ v : Fin 7,
            embHom p₀ E (if u.val + v.val = m.val then a u * b v
              else if u.val + v.val = m.val + 7 then c * a u * b v else 0) * w ^ m.val
        · exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
        · exact Finset.sum_comm
    _ = ∑ m : Fin 7, embHom p₀ E (polyMul c a b m) * w ^ m.val := by
        refine Finset.sum_congr rfl fun m _ => ?_
        dsimp only [polyMul]
        simp only [map_sum, Finset.sum_mul]

/-! ### 4. Theta series, ratio, and tau unit factorization in Z_p₀[r] -/

lemma theta_and_tau_at_r {p₀ : ℕ} [Fact p₀.Prime] (hp8 : 8 ≤ p₀) {E : Type*}
    [NontriviallyNormedField E] [NormedAlgebra (Padic p₀) E]
    [CompleteSpace E] [IsUltrametricDist E] [CharZero E]
    {π : E} (hπ7 : π ^ 7 = (p₀ : E))
    {ζ α : PadicInt p₀} (hζ : IsPrimitiveRoot ζ 7) (hα : ‖(α : Padic p₀)‖ = 1)
    (t : ℕ) :
    let emb := embHom p₀ E
    let z := emb ζ
    let r : E := (p₀ : E) ^ t * emb α * π
    let q : E := r ^ 14
    let term := fun (x : E) (n : ℤ) => q ^ (n * (n + 1) / 2) * x ^ (2 * n + 1)
    let theta := fun (x : E) => ∑' n : ℤ, term x n
    let logTerm := fun (x : E) (n : ℕ) => (-1 : E) ^ n * ((p₀ : E) * x) ^ (n + 1) / ((n + 1 : ℕ) : E)
    let tau := fun (x : E) => (∑' n : ℕ, logTerm x n) / (p₀ : E)
    let ratio := fun (j : Fin 3) (y : E) => theta z / theta (y ^ (j.val + 1) * z)
    0 < ‖r‖ ∧ ‖r‖ < 1 ∧
    Summable (term z) ∧ theta z ≠ 0 ∧
    (∀ j : Fin 3,
      Summable (term (r ^ (j.val + 1) * z)) ∧
      theta (r ^ (j.val + 1) * z) ≠ 0 ∧
      Summable (logTerm (ratio j r)) ∧
      ∃ c d : Fin 7 → PadicInt p₀,
        tau (ratio j r) = r ^ (j.val + 1) * (∑ u : Fin 7, emb (c u) * r ^ u.val) ∧
        (∑ u : Fin 7, emb (c u) * r ^ u.val) * (∑ u : Fin 7, emb (d u) * r ^ u.val) = 1) := by
  classical
  dsimp only
  let emb := embHom p₀ E
  let z := emb ζ
  let r : E := (p₀ : E) ^ t * emb α * π
  let q : E := r ^ 14
  let term := fun (x : E) (n : ℤ) => q ^ (n * (n + 1) / 2) * x ^ (2 * n + 1)
  let theta := fun (x : E) => ∑' n : ℤ, term x n
  let logTerm := fun (x : E) (n : ℕ) => (-1 : E) ^ n * ((p₀ : E) * x) ^ (n + 1) / ((n + 1 : ℕ) : E)
  let tau := fun (x : E) => (∑' n : ℕ, logTerm x n) / (p₀ : E)
  let ratio := fun (j : Fin 3) (y : E) => theta z / theta (y ^ (j.val + 1) * z)
  have ⟨hπ_norm7, hπ_pos, hπ_lt1⟩ := pi_norm_props hπ7
  have hα_u : IsUnit α := PadicInt.isUnit_iff.mpr (by rw [← PadicInt.norm_coe]; exact hα)
  have hζ_u : IsUnit ζ := isUnit_of_pow7_eq_one hζ.pow_eq_one
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z, emb]; rw [norm_embHom, PadicInt.isUnit_iff.mp hζ_u]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz_norm]; norm_num)
  have hz7 : z ^ 7 = 1 := by
    dsimp only [z, emb]; rw [← map_pow, hζ.pow_eq_one, map_one]
  have hr_norm : ‖r‖ = ((p₀ : ℝ)⁻¹) ^ t * ‖π‖ := by
    dsimp only [r, emb]
    rw [norm_mul, norm_mul, norm_pow, norm_p₀_E, norm_embHom, ← PadicInt.norm_coe, hα, mul_one]
  have hr_pos : 0 < ‖r‖ := by
    rw [hr_norm]
    exact mul_pos (pow_pos (inv_p₀_pos p₀) t) hπ_pos
  have hr_lt1 : ‖r‖ < 1 := by
    rw [hr_norm]
    calc ((p₀ : ℝ)⁻¹) ^ t * ‖π‖ ≤ 1 * ‖π‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (inv_p₀_pos p₀).le (inv_p₀_lt_one p₀).le) hπ_pos.le
      _ = ‖π‖ := one_mul _
      _ < 1 := hπ_lt1
  have hr_ne : r ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  let c₇ : PadicInt p₀ := (p₀ : PadicInt p₀) ^ (7 * t + 1) * α ^ 7
  have hp₀e : emb (p₀ : PadicInt p₀) = (p₀ : E) := map_natCast (embHom p₀ E) p₀
  have hr7 : r ^ 7 = emb c₇ := by
    dsimp only [r, c₇]
    rw [mul_pow, mul_pow, ← pow_mul, hπ7, map_mul, map_pow, map_pow, hp₀e,
      show t * 7 = 7 * t by ring, pow_succ]
    ring
  -- Subgroups A_sub = Z_p₀[r] and M_sub = r * Z_p₀[r]
  let linA : (Fin 7 → PadicInt p₀) → E := fun a => ∑ u : Fin 7, emb (a u) * r ^ u.val
  let linM : (Fin 7 → PadicInt p₀) → E := fun a => ∑ u : Fin 7, emb (a u) * r ^ (u.val + 1)
  have hlinA_cont : Continuous linA :=
    continuous_finset_sum_aux Finset.univ (fun (u : Fin 7) (a : Fin 7 → PadicInt p₀) => emb (a u) * r ^ u.val) fun u _ =>
      (continuous_embHom.comp (continuous_apply u)).mul continuous_const
  have hlinM_cont : Continuous linM :=
    continuous_finset_sum_aux Finset.univ (fun (u : Fin 7) (a : Fin 7 → PadicInt p₀) => emb (a u) * r ^ (u.val + 1)) fun u _ =>
      (continuous_embHom.comp (continuous_apply u)).mul continuous_const
  let linAHom : (Fin 7 → PadicInt p₀) →+ E :=
    AddMonoidHom.mk' linA fun a b => by
      dsimp only [linA]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by simp only [Pi.add_apply, map_add, add_mul]
  let linMHom : (Fin 7 → PadicInt p₀) →+ E :=
    AddMonoidHom.mk' linM fun a b => by
      dsimp only [linM]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by simp only [Pi.add_apply, map_add, add_mul]
  let A_sub : AddSubgroup E := linAHom.range
  let M_sub : AddSubgroup E := linMHom.range
  have hM_closed : IsClosed (M_sub : Set E) := (isCompact_range hlinM_cont).isClosed
  have hA_emb : ∀ a : PadicInt p₀, emb a ∈ A_sub := fun a => by
    refine ⟨fun u => if u = 0 then a else 0, ?_⟩
    change ∑ u : Fin 7, emb (if u = 0 then a else 0) * r ^ u.val = emb a
    rw [Finset.sum_eq_single (0 : Fin 7)]
    · simp
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hA_one : (1 : E) ∈ A_sub := by simpa using hA_emb 1
  have hA_mul : ∀ {x y : E}, x ∈ A_sub → y ∈ A_sub → x * y ∈ A_sub := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨polyMul c₇ a b, ?_⟩
    exact (eval_polyMul hr7 a b).symm
  have hA_r : r ∈ A_sub := by
    refine ⟨fun u => if u = (1 : Fin 7) then 1 else 0, ?_⟩
    change ∑ u : Fin 7, emb (if u = (1 : Fin 7) then 1 else 0) * r ^ u.val = r
    rw [Finset.sum_eq_single (1 : Fin 7)]
    · simp
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ 1) h
  have hA_pow : ∀ {x : E}, x ∈ A_sub → ∀ n : ℕ, x ^ n ∈ A_sub := by
    intro x hx n
    induction n with
    | zero => simpa using hA_emb 1
    | succ n ih => rw [pow_succ]; exact hA_mul ih hx
  have hM_iff : ∀ x : E, x ∈ M_sub ↔ ∃ w ∈ A_sub, x = r * w := by
    intro x
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨linA a, ⟨a, rfl⟩, ?_⟩
      change ∑ u : Fin 7, emb (a u) * r ^ (u.val + 1) = r * ∑ u : Fin 7, emb (a u) * r ^ u.val
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [pow_succ']
      ring
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      refine ⟨a, ?_⟩
      change ∑ u : Fin 7, emb (a u) * r ^ (u.val + 1) = r * ∑ u : Fin 7, emb (a u) * r ^ u.val
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [pow_succ']
      ring
  have hM_le_A : M_sub ≤ A_sub := by
    intro x hx
    rcases (hM_iff x).mp hx with ⟨w, hw, rfl⟩
    exact hA_mul hA_r hw
  have hM_mul_A : ∀ {x y : E}, x ∈ A_sub → y ∈ M_sub → x * y ∈ M_sub := by
    intro x y hx hy
    rcases (hM_iff y).mp hy with ⟨w, hw, rfl⟩
    exact (hM_iff _).mpr ⟨x * w, hA_mul hx hw, by ring⟩
  have hM_rpow : ∀ n : ℕ, 1 ≤ n → r ^ n ∈ M_sub := by
    intro n hn
    rw [← Nat.sub_add_cancel hn, pow_succ']
    exact (hM_iff _).mpr ⟨r ^ (n - 1), hA_pow hA_r _, rfl⟩
  have hM_norm : ∀ {x : E}, x ∈ M_sub → ‖x‖ ≤ ‖r‖ := by
    rintro _ ⟨a, rfl⟩
    change ‖∑ u : Fin 7, emb (a u) * r ^ (u.val + 1)‖ ≤ ‖r‖
    refine norm_finset_sum_le _ _ _ hr_pos.le fun u _ => ?_
    rw [norm_mul, norm_embHom, norm_pow, pow_succ']
    calc ‖a u‖ * (‖r‖ * ‖r‖ ^ u.val) ≤ 1 * (‖r‖ * 1) :=
          mul_le_mul (PadicInt.norm_le_one _)
            (mul_le_mul_of_nonneg_left (pow_le_one₀ hr_pos.le hr_lt1.le) hr_pos.le)
            (mul_nonneg hr_pos.le (pow_nonneg hr_pos.le _)) zero_le_one
      _ = ‖r‖ := by ring
  -- Geometric inverse: for δ ∈ M_sub, 1 + δ ≠ 0 and (1 + δ)⁻¹ = 1 + δ' with δ' ∈ M_sub
  have hinv_one_add : ∀ {δ : E}, δ ∈ M_sub → 1 + δ ≠ 0 ∧ ∃ δ' ∈ M_sub, (1 + δ)⁻¹ = 1 + δ' := by
    intro δ hδ
    have hδ_lt1 : ‖δ‖ < 1 := (hM_norm hδ).trans_lt hr_lt1
    have h1_ne : 1 + δ ≠ 0 := by
      apply norm_ne_zero_iff.mp
      rw [norm_add_eq_left (by simpa using hδ_lt1), norm_one]
      norm_num
    have hgeom : Summable (fun n : ℕ => ‖δ‖ ^ n) := summable_geometric_of_lt_one (norm_nonneg δ) hδ_lt1
    have hsumm : Summable (fun n : ℕ => (-δ) ^ n) :=
      Summable.of_norm_bounded hgeom fun n => by rw [norm_pow, norm_neg]
    have hsumm_shift : Summable (fun n : ℕ => (-δ) ^ (n + 1)) :=
      (hsumm.mul_left (-δ)).congr fun n => by rw [pow_succ']
    have hmul_eq : (1 + δ) * (∑' n : ℕ, (-δ) ^ n) = 1 := by
      have h1 : (∑' n : ℕ, (-δ) ^ n) = 1 + ∑' n : ℕ, (-δ) ^ (n + 1) := by
        rw [hsumm.tsum_eq_zero_add, pow_zero]
      have h2 : ∑' n : ℕ, (-δ) ^ (n + 1) = (-δ) * ∑' n : ℕ, (-δ) ^ n := by
        rw [← hsumm.tsum_mul_left]
        exact tsum_congr fun n => by rw [pow_succ']
      linear_combination h1 + h2
    have hinv_eq : (1 + δ)⁻¹ = 1 + ∑' n : ℕ, (-δ) ^ (n + 1) := by
      have h3 : (1 + δ)⁻¹ = ∑' n : ℕ, (-δ) ^ n :=
        inv_eq_of_mul_eq_one_right hmul_eq
      rw [h3, hsumm.tsum_eq_zero_add, pow_zero]
    have htail_M : (∑' n : ℕ, (-δ) ^ (n + 1)) ∈ M_sub := by
      refine tsum_mem_closed_addSubgroup hM_closed hsumm_shift fun n => ?_
      rw [pow_succ]
      exact hM_mul_A (hA_pow (A_sub.neg_mem (hM_le_A hδ)) n) (M_sub.neg_mem hδ)
    exact ⟨h1_ne, _, htail_M, hinv_eq⟩
  -- Helper: z⁻¹ = emb (ζ^6)
  have hz_inv : z ^ (-1 : ℤ) = emb (ζ ^ 6) := by
    rw [zpow_neg_one]
    apply inv_eq_of_mul_eq_one_right
    dsimp only [z]
    rw [← map_mul, show ζ * ζ ^ 6 = ζ ^ 7 by ring, hζ.pow_eq_one, map_one]
  -- Helper: integer power of z lies in emb(PadicInt p₀)
  have hz_zpow_emb : ∀ k : ℤ, ∃ u : PadicInt p₀, IsUnit u ∧ z ^ k = emb u := by
    intro k
    cases k with
    | ofNat n =>
      refine ⟨ζ ^ n, hζ_u.pow n, ?_⟩
      rw [Int.ofNat_eq_natCast, zpow_natCast, map_pow]
    | negSucc n =>
      refine ⟨(ζ ^ 6) ^ (n + 1), (hζ_u.pow 6).pow (n + 1), ?_⟩
      rw [zpow_negSucc, ← inv_pow, ← zpow_neg_one, hz_inv, ← map_pow]
  -- Helper: rewrite term (r^m * z) n cleanly
  have hterm_eq : ∀ (m : ℕ) (n : ℤ),
      term (r ^ m * z) n = r ^ (7 * n * (n + 1) + (m : ℤ) * (2 * n + 1)) * z ^ (2 * n + 1) := by
    intro m n
    dsimp only [term, q]
    have heven : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hmul : (k + k) * (k + k + 1) = 2 * (k * (2 * k + 1)) := by ring
        rw [hmul, Int.mul_ediv_cancel_left _ (by decide)]
      · have hmul : (2 * k + 1) * (2 * k + 1 + 1) = 2 * ((2 * k + 1) * (k + 1)) := by ring
        rw [hmul, Int.mul_ediv_cancel_left _ (by decide)]
    have hq_pow : (r ^ (14 : ℕ)) ^ (n * (n + 1) / 2) = r ^ (7 * n * (n + 1)) := by
      rw [← zpow_natCast r 14, ← zpow_mul]
      congr 1
      calc (14 : ℤ) * (n * (n + 1) / 2) = 7 * (2 * (n * (n + 1) / 2)) := by ring
        _ = 7 * (n * (n + 1)) := by rw [heven]
        _ = 7 * n * (n + 1) := by ring
    rw [hq_pow, mul_zpow (r ^ m) z, ← zpow_natCast r m, ← zpow_mul, ← mul_assoc, ← zpow_add₀ hr_ne]
  have hterm_norm : ∀ (m : ℕ) (n : ℤ),
      ‖term (r ^ m * z) n‖ = ‖r‖ ^ (7 * n * (n + 1) + (m : ℤ) * (2 * n + 1)) := by
    intro m n
    rw [hterm_eq, norm_mul, norm_zpow, norm_zpow, hz_norm, one_zpow, mul_one]
  -- Helper: summability of term (r^m * z) for m ≤ 3
  have hterm_summ : ∀ m : ℕ, m ≤ 3 → Summable (term (r ^ m * z)) := by
    intro m hm
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine Summable.of_norm_bounded (summable_geometric_of_lt_one hr_pos.le hr_lt1) fun n => ?_
      rw [hterm_norm]
      have hexp : (n : ℤ) ≤ 7 * (n : ℤ) * ((n : ℤ) + 1) + (m : ℤ) * (2 * (n : ℤ) + 1) := by nlinarith
      rw [← zpow_natCast ‖r‖ n]
      exact (zpow_le_iff_of_pos_lt_one hr_pos hr_lt1).mpr hexp
    · let C : ℝ := max 1 (max ‖term (r ^ m * z) 0‖ (‖term (r ^ m * z) (-1)‖ / ‖r‖))
      have hC1 : 1 ≤ C := le_max_left _ _
      refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left C) fun n => ?_
      by_cases hn0 : n = 0
      · subst hn0
        simp only [Nat.cast_zero, neg_zero, pow_zero, mul_one]
        exact (le_max_left _ _).trans (le_max_right _ _)
      · by_cases hn1 : n = 1
        · subst hn1
          simp only [Nat.cast_one, pow_one]
          have hle : ‖term (r ^ m * z) (-1)‖ / ‖r‖ ≤ C :=
            (le_max_right _ _).trans (le_max_right _ _)
          exact (div_le_iff₀ hr_pos).mp hle
        · have hn2 : 2 ≤ n := by omega
          rw [hterm_norm]
          have hexp : (n : ℤ) ≤ 7 * (-(n : ℤ)) * (-(n : ℤ) + 1) + (m : ℤ) * (2 * (-(n : ℤ)) + 1) := by
            have hn2Z : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn2
            have hm3Z : (m : ℤ) ≤ 3 := by exact_mod_cast hm
            nlinarith
          have h1 : ‖r‖ ^ (7 * (-(n : ℤ)) * (-(n : ℤ) + 1) + (m : ℤ) * (2 * (-(n : ℤ)) + 1)) ≤ ‖r‖ ^ n := by
            rw [← zpow_natCast ‖r‖ n]
            exact (zpow_le_iff_of_pos_lt_one hr_pos hr_lt1).mpr hexp
          calc ‖r‖ ^ (7 * (-(n : ℤ)) * (-(n : ℤ) + 1) + (m : ℤ) * (2 * (-(n : ℤ)) + 1))
              ≤ 1 * ‖r‖ ^ n := by rw [one_mul]; exact h1
            _ ≤ C * ‖r‖ ^ n := mul_le_mul_of_nonneg_right hC1 (pow_nonneg hr_pos.le n)
  -- Helper: shifted term r^m * term (r^m * z) n ∈ M_sub when exponent ≥ 1
  have hshift_M : ∀ (m : ℕ) (n : ℤ),
      1 ≤ 7 * n * (n + 1) + (m : ℤ) * (2 * n + 2) →
      r ^ m * term (r ^ m * z) n ∈ M_sub := by
    intro m n hge
    rw [hterm_eq, ← mul_assoc, ← zpow_natCast r m, ← zpow_add₀ hr_ne]
    let e : ℕ := (7 * n * (n + 1) + (m : ℤ) * (2 * n + 2)).toNat
    have he1 : 1 ≤ e := by omega
    have he_eq : (m : ℤ) + (7 * n * (n + 1) + (m : ℤ) * (2 * n + 1)) = (e : ℤ) := by
      dsimp only [e]
      rw [Int.toNat_of_nonneg (by omega)]
      ring
    rw [he_eq, zpow_natCast]
    obtain ⟨u, _, hu⟩ := hz_zpow_emb (2 * n + 1)
    rw [hu, mul_comm]
    exact hM_mul_A (hA_emb u) (hM_rpow e he1)
  -- Unit factorization of theta z
  have hsumm_z : Summable (term z) := by
    simpa [pow_zero, one_mul] using hterm_summ 0 (by decide)
  have htheta_z_fac : ∃ δ₀ ∈ M_sub, theta z = emb (ζ + ζ ^ 6) * (1 + δ₀) := by
    let tail0 : ℤ → E := fun n => if n = 0 ∨ n = -1 then 0 else term z n
    have hhs1 : Summable (fun n : ℤ => if n = 0 then (0 : E) else term z n) :=
      hsumm_z.congr_cofinite (Filter.eventually_cofinite.mpr
        ((Set.finite_singleton (0 : ℤ)).subset fun n hn => by
          by_contra hne
          rw [Set.mem_singleton_iff] at hne
          exact hn (by simp [hne])))
    have hsumm_tail0 : Summable tail0 :=
      hhs1.congr_cofinite (Filter.eventually_cofinite.mpr
        ((Set.finite_singleton (-1 : ℤ)).subset fun n hn => by
          by_contra hne
          rw [Set.mem_singleton_iff] at hne
          exact hn (by simp [tail0, hne])))
    have hsplit : theta z = emb (ζ + ζ ^ 6) + ∑' n : ℤ, tail0 n := by
      dsimp only [theta]
      rw [hsumm_z.tsum_eq_add_tsum_ite (0 : ℤ), hhs1.tsum_eq_add_tsum_ite (-1 : ℤ)]
      have ht0 : term z 0 = z := by simp [term]
      have htm1 : (if (-1 : ℤ) = 0 then (0 : E) else term z (-1)) = emb (ζ ^ 6) := by
        simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte]
        have : term z (-1) = z ^ (-1 : ℤ) := by simp [term]
        rw [this, hz_inv]
      have htail_eq : (fun n : ℤ => if n = -1 then (0 : E) else if n = 0 then 0 else term z n) = tail0 := by
        ext n
        by_cases h1 : n = -1 <;> by_cases h0 : n = 0 <;> simp [tail0, h1, h0]
      rw [ht0, htm1, htail_eq, ← add_assoc, map_add]
    have htail0_M : (∑' n : ℤ, tail0 n) ∈ M_sub := by
      refine tsum_mem_closed_addSubgroup hM_closed hsumm_tail0 fun n => ?_
      dsimp only [tail0]
      by_cases h01 : n = 0 ∨ n = -1
      · simp [h01]
      · simp only [h01, ↓reduceIte]
        have hge : 1 ≤ 7 * n * (n + 1) + (0 : ℤ) * (2 * n + 2) := by
          rcases (show n ≤ -2 ∨ 1 ≤ n by omega) with hle | hge <;> nlinarith
        simpa [pow_zero, one_mul] using hshift_M 0 n hge
    have hu_sum : IsUnit (ζ + ζ ^ 6) := by
      have heq : ζ + ζ ^ 6 = ζ ^ 6 * (ζ ^ 2 + 1) := by
        calc ζ + ζ ^ 6 = ζ ^ 7 * ζ + ζ ^ 6 := by rw [hζ.pow_eq_one, one_mul]
          _ = ζ ^ 6 * (ζ ^ 2 + 1) := by ring
      rw [heq]
      exact (hζ_u.pow 6).mul (isUnit_z_sq_add_one hp8 hζ)
    rcases hu_sum with ⟨uu, huu⟩
    refine ⟨emb (↑uu⁻¹ : PadicInt p₀) * ∑' n : ℤ, tail0 n, hM_mul_A (hA_emb _) htail0_M, ?_⟩
    rw [hsplit, mul_add, mul_one, ← mul_assoc, ← map_mul, ← huu,
      show (uu : PadicInt p₀) * (↑uu⁻¹ : PadicInt p₀) = 1 by simp, map_one, one_mul]
  have htheta_z_ne : theta z ≠ 0 := by
    rcases htheta_z_fac with ⟨δ₀, hδ₀, htz⟩
    rw [htz]
    have hu_sum : IsUnit (ζ + ζ ^ 6) := by
      have heq : ζ + ζ ^ 6 = ζ ^ 6 * (ζ ^ 2 + 1) := by
        calc ζ + ζ ^ 6 = ζ ^ 7 * ζ + ζ ^ 6 := by rw [hζ.pow_eq_one, one_mul]
          _ = ζ ^ 6 * (ζ ^ 2 + 1) := by ring
      rw [heq]; exact (hζ_u.pow 6).mul (isUnit_z_sq_add_one hp8 hζ)
    have hne1 : emb (ζ + ζ ^ 6) ≠ 0 := norm_ne_zero_iff.mp (by
      rw [norm_embHom, PadicInt.isUnit_iff.mp hu_sum]; norm_num)
    exact mul_ne_zero hne1 (hinv_one_add hδ₀).1
  -- Log series and tau factorization for any x ∈ M_sub
  let coeffInt : ℕ → PadicInt p₀ := fun n =>
    ⟨(p₀ : Padic p₀) ^ n / ((n + 1 : ℕ) : Padic p₀), norm_logTerm_coeff_le_one n⟩
  have hlog_tau : ∀ x : E, x ∈ M_sub →
      Summable (logTerm x) ∧ ∃ η ∈ M_sub, tau x = x * (1 + η) := by
    intro x hx
    have hx_norm : ‖x‖ ≤ ‖r‖ := hM_norm hx
    have hlog_eq : ∀ n : ℕ, logTerm x n =
        (p₀ : E) * ((-1 : E) ^ n * emb (coeffInt n) * x ^ (n + 1)) := by
      intro n
      dsimp only [logTerm]
      have hcoeff : emb (coeffInt n) = (p₀ : E) ^ n / ((n + 1 : ℕ) : E) := by
        change algebraMap (Padic p₀) E ((p₀ : Padic p₀) ^ n / ((n + 1 : ℕ) : Padic p₀)) = _
        rw [map_div₀, map_pow, map_natCast, map_natCast]
      rw [hcoeff, mul_pow]
      have hn_ne : ((n + 1 : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      field_simp [hn_ne]
      rw [pow_succ']
      ring
    have hsumm_div : Summable (fun n : ℕ => (-1 : E) ^ n * emb (coeffInt n) * x ^ (n + 1)) := by
      have hgeom : Summable (fun n : ℕ => ‖r‖ ^ (n + 1)) :=
        ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left ‖r‖).congr fun n => by rw [pow_succ']
      refine Summable.of_norm_bounded hgeom fun n => ?_
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg x) _) (norm_embHom_le_one _)).trans
        (pow_le_pow_left₀ (norm_nonneg x) hx_norm (n + 1))
    have hsumm_log : Summable (logTerm x) :=
      (hsumm_div.mul_left (p₀ : E)).congr fun n => (hlog_eq n).symm
    have htau_eq : tau x = ∑' n : ℕ, (-1 : E) ^ n * emb (coeffInt n) * x ^ (n + 1) := by
      dsimp only [tau]
      rw [tsum_congr hlog_eq, hsumm_div.tsum_mul_left]
      have hp₀_ne : (p₀ : E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p₀.Prime).ne_zero
      exact mul_div_cancel_left₀ _ hp₀_ne
    let tail : ℕ → E := fun n => (-1 : E) ^ (n + 1) * emb (coeffInt (n + 1)) * x ^ (n + 1)
    have hsumm_tail : Summable tail := by
      have hgeom : Summable (fun n : ℕ => ‖r‖ ^ (n + 1)) :=
        ((summable_geometric_of_lt_one hr_pos.le hr_lt1).mul_left ‖r‖).congr fun n => by rw [pow_succ']
      refine Summable.of_norm_bounded hgeom fun n => ?_
      dsimp only [tail]
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg x) _) (norm_embHom_le_one _)).trans
        (pow_le_pow_left₀ (norm_nonneg x) hx_norm (n + 1))
    have hη_M : (∑' n : ℕ, tail n) ∈ M_sub := by
      refine tsum_mem_closed_addSubgroup hM_closed hsumm_tail fun n => ?_
      dsimp only [tail]
      have hxn : x ^ (n + 1) ∈ M_sub := by
        rw [pow_succ]; exact hM_mul_A (hA_pow (hM_le_A hx) n) hx
      exact hM_mul_A (hA_mul (hA_pow (A_sub.neg_mem hA_one) (n + 1)) (hA_emb (coeffInt (n + 1)))) hxn
    have hcoeff0 : emb (coeffInt 0) = 1 := by
      change algebraMap (Padic p₀) E ((p₀ : Padic p₀) ^ 0 / ((0 + 1 : ℕ) : Padic p₀)) = 1
      simp
    have htau_fac : tau x = x * (1 + ∑' n : ℕ, tail n) := by
      rw [htau_eq, hsumm_div.tsum_eq_zero_add]
      have h0 : (-1 : E) ^ 0 * emb (coeffInt 0) * x ^ (0 + 1) = x := by
        rw [pow_zero, one_mul, hcoeff0, one_mul, pow_one]
      have hshift : (∑' n : ℕ, (-1 : E) ^ (n + 1) * emb (coeffInt (n + 1)) * x ^ (n + 1 + 1)) =
          x * ∑' n : ℕ, tail n := by
        rw [← hsumm_tail.tsum_mul_left]
        refine tsum_congr fun n => ?_
        dsimp only [tail]
        rw [pow_succ']
        ring
      rw [h0, hshift]
      ring
    exact ⟨hsumm_log, _, hη_M, htau_fac⟩
  -- Main claim for each j : Fin 3
  refine ⟨hr_pos, hr_lt1, hsumm_z, htheta_z_ne, ?_⟩
  intro j
  let m : ℕ := j.val + 1
  have hm1 : 1 ≤ m := by omega
  have hm3 : m ≤ 3 := by omega
  have hsumm_m : Summable (term (r ^ m * z)) := hterm_summ m hm3
  -- Factor r^m * theta (r^m * z) = emb (ζ^6) * (1 + δ_m) with δ_m ∈ M_sub
  have htheta_m_fac : ∃ δm ∈ M_sub, r ^ m * theta (r ^ m * z) = emb (ζ ^ 6) * (1 + δm) := by
    have hsumm_shift : Summable (fun n : ℤ => r ^ m * term (r ^ m * z) n) :=
      hsumm_m.mul_left (r ^ m)
    let tailm : ℤ → E := fun n => if n = -1 then 0 else r ^ m * term (r ^ m * z) n
    have hsumm_tailm : Summable tailm :=
      hsumm_shift.congr_cofinite (Filter.eventually_cofinite.mpr
        ((Set.finite_singleton (-1 : ℤ)).subset fun n hn => by
          by_contra hne
          rw [Set.mem_singleton_iff] at hne
          exact hn (by simp [tailm, hne])))
    have hsplit : r ^ m * theta (r ^ m * z) = emb (ζ ^ 6) + ∑' n : ℤ, tailm n := by
      dsimp only [theta]
      rw [← hsumm_m.tsum_mul_left, hsumm_shift.tsum_eq_add_tsum_ite (-1 : ℤ)]
      have htm1 : r ^ m * term (r ^ m * z) (-1) = emb (ζ ^ 6) := by
        rw [hterm_eq, ← mul_assoc, ← zpow_natCast r m, ← zpow_add₀ hr_ne]
        have h0 : (m : ℤ) + (7 * (-1) * (-1 + 1) + (m : ℤ) * (2 * (-1) + 1)) = 0 := by ring
        rw [h0, zpow_zero, one_mul, show (2 : ℤ) * (-1) + 1 = -1 by ring, hz_inv]
      rw [htm1]
    have htailm_M : (∑' n : ℤ, tailm n) ∈ M_sub := by
      refine tsum_mem_closed_addSubgroup hM_closed hsumm_tailm fun n => ?_
      dsimp only [tailm]
      by_cases hn : n = -1
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        have hge : 1 ≤ 7 * n * (n + 1) + (m : ℤ) * (2 * n + 2) := by
          have hm1Z : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm1
          have hm3Z : (m : ℤ) ≤ 3 := by exact_mod_cast hm3
          rcases (show n ≤ -2 ∨ n = 0 ∨ 1 ≤ n by omega) with hle | rfl | hge1 <;> nlinarith
        exact hshift_M m n hge
    refine ⟨z * ∑' n : ℤ, tailm n, hM_mul_A (hA_emb ζ) htailm_M, ?_⟩
    rw [hsplit, mul_add, mul_one, ← mul_assoc]
    dsimp only [z]
    rw [← map_mul, show ζ ^ 6 * ζ = ζ ^ 7 by ring, hζ.pow_eq_one, map_one, one_mul]
  rcases htheta_m_fac with ⟨δm, hδm, htm_eq⟩
  have htheta_m_ne : theta (r ^ m * z) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at htm_eq
    have hne1 : emb (ζ ^ 6) ≠ 0 := norm_ne_zero_iff.mp (by
      rw [norm_embHom, PadicInt.isUnit_iff.mp (hζ_u.pow 6)]; norm_num)
    exact mul_ne_zero hne1 (hinv_one_add hδm).1 htm_eq.symm
  -- Factor ratio j r = r^m * emb (ζ^2 + 1) * (1 + ε) with ε ∈ M_sub
  rcases htheta_z_fac with ⟨δ₀, hδ₀, htz_eq⟩
  obtain ⟨h1δm_ne, δm', hδm'_M, hinv_δm⟩ := hinv_one_add hδm
  have hrm_ne : r ^ m ≠ 0 := pow_ne_zero m hr_ne
  have htm' : theta (r ^ m * z) = (r ^ m)⁻¹ * (emb (ζ ^ 6) * (1 + δm)) := by
    rw [← htm_eq, inv_mul_cancel_left₀ hrm_ne]
  have hratio_eq : ratio j r = r ^ m * (emb (ζ ^ 2 + 1) * (1 + (δ₀ + δm' + δ₀ * δm'))) := by
    dsimp only [ratio]
    rw [htz_eq, htm', div_eq_mul_inv, mul_inv, inv_inv, mul_inv, hinv_δm]
    have hζ6_inv : (emb (ζ ^ 6))⁻¹ = emb ζ := by
      apply inv_eq_of_mul_eq_one_right
      rw [← map_mul, show ζ ^ 6 * ζ = ζ ^ 7 by ring, hζ.pow_eq_one, map_one]
    rw [hζ6_inv]
    have hu0 : emb (ζ + ζ ^ 6) * emb ζ = emb (ζ ^ 2 + 1) := by
      rw [← map_mul]
      congr 1
      calc (ζ + ζ ^ 6) * ζ = ζ ^ 2 + ζ ^ 7 := by ring
        _ = ζ ^ 2 + 1 := by rw [hζ.pow_eq_one]
    calc emb (ζ + ζ ^ 6) * (1 + δ₀) * (r ^ m * (emb ζ * (1 + δm')))
        = r ^ m * ((emb (ζ + ζ ^ 6) * emb ζ) * ((1 + δ₀) * (1 + δm'))) := by ring
      _ = r ^ m * (emb (ζ ^ 2 + 1) * (1 + (δ₀ + δm' + δ₀ * δm'))) := by rw [hu0]; ring
  let ε : E := δ₀ + δm' + δ₀ * δm'
  have hε_M : ε ∈ M_sub :=
    M_sub.add_mem (M_sub.add_mem hδ₀ hδm'_M) (hM_mul_A (hM_le_A hδ₀) hδm'_M)
  have hratio_M : ratio j r ∈ M_sub := by
    rw [hratio_eq, mul_comm]
    exact hM_mul_A (hA_mul (hA_emb (ζ ^ 2 + 1)) (A_sub.add_mem hA_one (hM_le_A hε_M)))
      (hM_rpow m hm1)
  obtain ⟨hsumm_log, η, hη_M, htau_eq⟩ := hlog_tau (ratio j r) hratio_M
  let U : E := emb (ζ ^ 2 + 1) * (1 + ε) * (1 + η)
  have hU_A : U ∈ A_sub :=
    hA_mul (hA_mul (hA_emb (ζ ^ 2 + 1)) (A_sub.add_mem hA_one (hM_le_A hε_M)))
      (A_sub.add_mem hA_one (hM_le_A hη_M))
  obtain ⟨h1ε_ne, ε', hε'_M, hinv_ε⟩ := hinv_one_add hε_M
  obtain ⟨h1η_ne, η', hη'_M, hinv_η⟩ := hinv_one_add hη_M
  rcases isUnit_z_sq_add_one hp8 hζ with ⟨u0, hu0⟩
  let V : E := emb (↑u0⁻¹ : PadicInt p₀) * (1 + ε') * (1 + η')
  have hV_A : V ∈ A_sub :=
    hA_mul (hA_mul (hA_emb _) (A_sub.add_mem hA_one (hM_le_A hε'_M)))
      (A_sub.add_mem hA_one (hM_le_A hη'_M))
  have hUV : U * V = 1 := by
    dsimp only [U, V]
    have h1 : emb (ζ ^ 2 + 1) * emb (↑u0⁻¹ : PadicInt p₀) = 1 := by
      rw [← map_mul, ← hu0, show (u0 : PadicInt p₀) * (↑u0⁻¹ : PadicInt p₀) = 1 by simp, map_one]
    have h2 : (1 + ε) * (1 + ε') = 1 := by rw [← hinv_ε, mul_inv_cancel₀ h1ε_ne]
    have h3 : (1 + η) * (1 + η') = 1 := by rw [← hinv_η, mul_inv_cancel₀ h1η_ne]
    calc emb (ζ ^ 2 + 1) * (1 + ε) * (1 + η) * (emb (↑u0⁻¹ : PadicInt p₀) * (1 + ε') * (1 + η'))
        = (emb (ζ ^ 2 + 1) * emb (↑u0⁻¹ : PadicInt p₀)) * ((1 + ε) * (1 + ε')) * ((1 + η) * (1 + η')) := by ring
      _ = 1 := by rw [h1, h2, h3]; ring
  rcases hU_A with ⟨c, hc⟩
  rcases hV_A with ⟨d, hd⟩
  refine ⟨hsumm_m, htheta_m_ne, hsumm_log, c, d, ?_, ?_⟩
  · change tau (ratio j r) = r ^ m * linAHom c
    rw [hc, htau_eq, hratio_eq]
    dsimp only [U, ε]
    ring
  · change linAHom c * linAHom d = 1
    rw [hc, hd]
    exact hUV

/-! ### 5. Order-seven Fourier automorphism over Z_p₀ and exact tensor index -/

lemma sum_prim_root_pow {p₀ : ℕ} [Fact p₀.Prime] {ζ : PadicInt p₀} (hζ : IsPrimitiveRoot ζ 7) (a b : Fin 7) :
    ∑ i : Fin 7, ζ ^ (i.val * a.val) * (ζ ^ 6) ^ (i.val * b.val) =
      if a = b then (7 : PadicInt p₀) else 0 := by
  let w : PadicInt p₀ := ζ ^ a.val * (ζ ^ 6) ^ b.val
  have hterm : ∀ i : Fin 7, ζ ^ (i.val * a.val) * (ζ ^ 6) ^ (i.val * b.val) = w ^ i.val := fun i => by
    dsimp only [w]
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 1 <;> congr 1 <;> ring
  simp_rw [hterm]
  have hw7 : w ^ 7 = 1 := by
    dsimp only [w]
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      show a.val * 7 = 7 * a.val by ring, show 6 * (b.val * 7) = 7 * (6 * b.val) by ring,
      pow_mul, pow_mul, hζ.pow_eq_one, one_pow, one_pow, one_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    have hw1 : w = 1 := by
      dsimp only [w]
      rw [← mul_pow, show ζ * ζ ^ 6 = ζ ^ 7 by ring, hζ.pow_eq_one, one_pow]
    simp [hw1]
  · simp only [hab, ↓reduceIte]
    have hw_ne1 : w ≠ 1 := by
      intro h1
      have heq : ζ ^ a.val = ζ ^ b.val := by
        calc ζ ^ a.val = ζ ^ a.val * (ζ ^ 7) ^ b.val := by rw [hζ.pow_eq_one, one_pow, mul_one]
          _ = w * ζ ^ b.val := by
              dsimp only [w]
              rw [mul_assoc, ← mul_pow, show ζ ^ 6 * ζ = ζ ^ 7 by ring]
          _ = ζ ^ b.val := by rw [h1, one_mul]
      have hval : a.val = b.val :=
        hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt)) heq
      exact hab (Fin.ext hval)
    have hgeom : (w - 1) * (∑ i : Fin 7, w ^ i.val) = 0 := by
      rw [Fin.sum_univ_seven]
      calc (w - 1) * (w ^ 0 + w ^ 1 + w ^ 2 + w ^ 3 + w ^ 4 + w ^ 5 + w ^ 6)
          = w ^ 7 - 1 := by ring
        _ = 0 := by rw [hw7, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw_ne1)

noncomputable def fourier1D {p₀ : ℕ} [Fact p₀.Prime] (hp8 : 8 ≤ p₀) {ζ : PadicInt p₀} (hζ : IsPrimitiveRoot ζ 7) :
    (Fin 7 → PadicInt p₀) ≃+ (Fin 7 → PadicInt p₀) := by
  let inv7 : PadicInt p₀ := ((isUnit_seven_padicInt hp8).unit⁻¹ : (PadicInt p₀)ˣ)
  have hinv7 : inv7 * (7 : PadicInt p₀) = 1 := by
    simp [inv7]
  refine
    { toFun := fun g i => ∑ u : Fin 7, ζ ^ (i.val * u.val) * g u
      invFun := fun h u => inv7 * ∑ i : Fin 7, (ζ ^ 6) ^ (i.val * u.val) * h i
      map_add' := fun g₁ g₂ => by
        funext i; dsimp only [Pi.add_apply]; simp_rw [mul_add, Finset.sum_add_distrib]
      left_inv := fun g => by
        funext u
        dsimp only
        have hswap :
            ∑ i : Fin 7, (ζ ^ 6) ^ (i.val * u.val) * ∑ v : Fin 7, ζ ^ (i.val * v.val) * g v =
              ∑ v : Fin 7, (∑ i : Fin 7, ζ ^ (i.val * v.val) * (ζ ^ 6) ^ (i.val * u.val)) * g v := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hswap]
        simp_rw [sum_prim_root_pow hζ]
        rw [Finset.sum_eq_single u]
        · simp only [↓reduceIte, ← mul_assoc, hinv7, one_mul]
        · intro v _ hv; simp [hv]
        · intro h; exact absurd (Finset.mem_univ u) h
      right_inv := fun h => by
        funext i
        dsimp only
        have hswap :
            ∑ u : Fin 7, ζ ^ (i.val * u.val) * (inv7 * ∑ j : Fin 7, (ζ ^ 6) ^ (j.val * u.val) * h j) =
              inv7 * ∑ j : Fin 7, (∑ u : Fin 7, ζ ^ (u.val * i.val) * (ζ ^ 6) ^ (u.val * j.val)) * h j := by
          simp_rw [← mul_assoc, mul_comm _ inv7, mul_assoc, ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => by
            rw [mul_comm i.val u.val, mul_comm j.val u.val]; ring
        rw [hswap]
        simp_rw [sum_prim_root_pow hζ]
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, ← mul_assoc, hinv7, one_mul]
        · intro j _ hj; simp [hj.symm]
        · intro h; exact absurd (Finset.mem_univ i) h }

noncomputable def fourier2D {p₀ : ℕ} [Fact p₀.Prime] (hp8 : 8 ≤ p₀) {ζ : PadicInt p₀} (hζ : IsPrimitiveRoot ζ 7) :
    ((Fin 7 × Fin 7) × Fin 7 → PadicInt p₀) ≃+ ((Fin 7 × Fin 7) × Fin 7 → PadicInt p₀) := by
  let F := fourier1D hp8 hζ
  let F1 : ((Fin 7 × Fin 7) × Fin 7 → PadicInt p₀) ≃+ ((Fin 7 × Fin 7) × Fin 7 → PadicInt p₀) :=
    { toFun := fun g p => F (fun u₁ => g ((u₁, p.1.2), p.2)) p.1.1
      invFun := fun h p => F.symm (fun i₁ => h ((i₁, p.1.2), p.2)) p.1.1
      map_add' := fun g₁ g₂ => by
        funext ⟨⟨i₁, i₂⟩, m⟩
        exact congrFun (F.map_add (fun u₁ => g₁ ((u₁, i₂), m)) (fun u₁ => g₂ ((u₁, i₂), m))) i₁
      left_inv := fun g => by
        funext ⟨⟨u₁, u₂⟩, m⟩
        exact congrFun (F.symm_apply_apply (fun v₁ => g ((v₁, u₂), m))) u₁
      right_inv := fun h => by
        funext ⟨⟨i₁, i₂⟩, m⟩
        exact congrFun (F.apply_symm_apply (fun j₁ => h ((j₁, i₂), m))) i₁ }
  let F2 : ((Fin 7 × Fin 7) × Fin 7 → PadicInt p₀) ≃+ ((Fin 7 × Fin 7) × Fin 7 → PadicInt p₀) :=
    { toFun := fun g p => F (fun u₂ => g ((p.1.1, u₂), p.2)) p.1.2
      invFun := fun h p => F.symm (fun i₂ => h ((p.1.1, i₂), p.2)) p.1.2
      map_add' := fun g₁ g₂ => by
        funext ⟨⟨i₁, i₂⟩, m⟩
        exact congrFun (F.map_add (fun u₂ => g₁ ((i₁, u₂), m)) (fun u₂ => g₂ ((i₁, u₂), m))) i₂
      left_inv := fun g => by
        funext ⟨⟨u₁, u₂⟩, m⟩
        exact congrFun (F.symm_apply_apply (fun v₂ => g ((u₁, v₂), m))) u₂
      right_inv := fun h => by
        funext ⟨⟨i₁, i₂⟩, m⟩
        exact congrFun (F.apply_symm_apply (fun j₂ => h ((i₁, j₂), m))) i₂ }
  exact F1.trans F2

lemma fourier2D_apply {p₀ : ℕ} [Fact p₀.Prime] (hp8 : 8 ≤ p₀) {ζ : PadicInt p₀} (hζ : IsPrimitiveRoot ζ 7)
    (g : (Fin 7 × Fin 7) × Fin 7 → PadicInt p₀) (i₁ i₂ m : Fin 7) :
    fourier2D hp8 hζ g ((i₁, i₂), m) =
      ∑ u₁ : Fin 7, ∑ u₂ : Fin 7, ζ ^ (i₁.val * u₁.val + i₂.val * u₂.val) * g ((u₁, u₂), m) := by
  change ∑ u₂ : Fin 7, ζ ^ (i₂.val * u₂.val) * ∑ u₁ : Fin 7, ζ ^ (i₁.val * u₁.val) * g ((u₁, u₂), m) = _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
  rw [pow_add]
  ring

lemma relIndex_map_equiv {G : Type*} [AddCommGroup G] (μ : G ≃+ G) (H W : AddSubgroup G) :
    H.relIndex W = (H.map μ.toAddMonoidHom).relIndex (W.map μ.toAddMonoidHom) := by
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, AddSubgroup.index, AddSubgroup.index]
  let eW : W ≃+ W.map μ.toAddMonoidHom :=
    { toFun := fun x => ⟨μ x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨μ.symm y.1, by
        rcases y.2 with ⟨x, hx, hxy⟩
        simpa [← hxy] using hx⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp
      map_add' := fun x y => by ext; exact map_add μ x.1 y.1 }
  have hsub : (H.addSubgroupOf W).map eW.toAddMonoidHom =
      (H.map μ.toAddMonoidHom).addSubgroupOf (W.map μ.toAddMonoidHom) := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨⟨x, hxW⟩, hxH, heq⟩
      have hxy : μ x = y := congrArg Subtype.val heq
      subst hxy
      exact ⟨x, hxH, rfl⟩
    · rintro ⟨x, hxH, rfl⟩
      have hxW : x ∈ W := by
        rcases hy with ⟨x', hx'W, hxx'⟩
        have : x' = x := μ.injective hxx'
        rwa [← this]
      exact ⟨⟨x, hxW⟩, hxH, rfl⟩
  let qEquiv : (W ⧸ H.addSubgroupOf W) ≃+ ((W.map μ.toAddMonoidHom) ⧸
      (H.map μ.toAddMonoidHom).addSubgroupOf (W.map μ.toAddMonoidHom)) :=
    QuotientAddGroup.congr (H.addSubgroupOf W)
      ((H.map μ.toAddMonoidHom).addSubgroupOf (W.map μ.toAddMonoidHom)) eW hsub
  exact Nat.card_congr qEquiv.toEquiv

lemma toZModPow_surj {p₀ : ℕ} [Fact p₀.Prime] (k : ℕ) :
    Function.Surjective (PadicInt.toZModPow (p := p₀) k) := by
  intro x
  have : NeZero (p₀ ^ k) := ⟨pow_ne_zero k (Fact.out : p₀.Prime).ne_zero⟩
  refine ⟨(x.val : PadicInt p₀), ?_⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

def idxBijection : (Fin 7 × Fin 7 × Fin 7) ≃ ((Fin 7 × Fin 7) × Fin 7) where
  toFun u := ((u.2.1, u.2.2), u.1 + u.2.1 + u.2.2)
  invFun p := (p.2 - p.1.1 - p.1.2, p.1.1, p.1.2)
  left_inv u := by
    rcases u with ⟨u₀, u₁, u₂⟩
    simp only [Prod.mk.injEq, and_true]
    abel
  right_inv p := by
    rcases p with ⟨⟨u₁, u₂⟩, m⟩
    simp only [Prod.mk.injEq, true_and]
    abel

lemma idxBijection_snd_val (u : Fin 7 × Fin 7 × Fin 7) :
    (idxBijection u).2.val = Nat.mod (u.1.val + u.2.1.val + u.2.2.val) 7 :=
  Nat.mod_add_mod (u.1.val + u.2.1.val) 7 u.2.2.val

lemma sum_fin7_val : ∑ u : Fin 7, u.val = 21 := by
  rw [Fin.sum_univ_seven]
  norm_num

lemma sum_tensor_exponents (s : Fin 3 → ℕ) :
    ∑ u : Fin 7 × Fin 7 × Fin 7,
      ((u.1.val + u.2.1.val + u.2.2.val) / 7 + s 0 * u.1.val + s 1 * u.2.1.val + s 2 * u.2.2.val) =
    294 + 1029 * ∑ j : Fin 3, s j := by
  have hs1 : ∑ u : Fin 7 × Fin 7 × Fin 7, u.1.val = 1029 := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
    rw [← Finset.mul_sum, sum_fin7_val]
    norm_num
  have hs2 : ∑ u : Fin 7 × Fin 7 × Fin 7, u.2.1.val = 1029 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, ← Finset.mul_sum, sum_fin7_val]
    norm_num
  have hs3 : ∑ u : Fin 7 × Fin 7 × Fin 7, u.2.2.val = 1029 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, sum_fin7_val, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hmod_sum : ∑ u : Fin 7 × Fin 7 × Fin 7, Nat.mod (u.1.val + u.2.1.val + u.2.2.val) 7 = 1029 := by
    have hrew : ∑ u : Fin 7 × Fin 7 × Fin 7, Nat.mod (u.1.val + u.2.1.val + u.2.2.val) 7 =
        ∑ u : Fin 7 × Fin 7 × Fin 7, (idxBijection u).2.val :=
      Finset.sum_congr rfl fun u _ => (idxBijection_snd_val u).symm
    rw [hrew, Equiv.sum_comp idxBijection (fun p : (Fin 7 × Fin 7) × Fin 7 => p.2.val),
      Fintype.sum_prod_type]
    simp only [sum_fin7_val, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, smul_eq_mul]
  have hdiv_sum : ∑ u : Fin 7 × Fin 7 × Fin 7, (u.1.val + u.2.1.val + u.2.2.val) / 7 = 294 := by
    have htot :
        7 * (∑ u : Fin 7 × Fin 7 × Fin 7, (u.1.val + u.2.1.val + u.2.2.val) / 7) +
          ∑ u : Fin 7 × Fin 7 × Fin 7, Nat.mod (u.1.val + u.2.1.val + u.2.2.val) 7 =
        ∑ u : Fin 7 × Fin 7 × Fin 7, (u.1.val + u.2.1.val + u.2.2.val) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => Nat.div_add_mod _ 7
    have hrhs : ∑ u : Fin 7 × Fin 7 × Fin 7, (u.1.val + u.2.1.val + u.2.2.val) = 3087 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs1, hs2, hs3]
    rw [hmod_sum, hrhs] at htot
    generalize (∑ u : Fin 7 × Fin 7 × Fin 7, (u.1.val + u.2.1.val + u.2.2.val) / 7) = qsum at htot ⊢
    omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hdiv_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    hs1, hs2, hs3, Fin.sum_univ_three]
  ring

/-! ### 6. Modular assembly: Galois transport, lattice equality, and exact index -/

lemma slot_transport
    {p₀ : ℕ} [Fact p₀.Prime] (hp8 : 8 ≤ p₀) {E : Type} [NontriviallyNormedField E] [NormedAlgebra (Padic p₀) E]
    [CompleteSpace E] [IsUltrametricDist E] [CharZero E]
    (hfin : Module.finrank (Padic p₀) E = 7)
    {π : E} (hπ7 : π ^ 7 = (p₀ : E))
    {ζ α : PadicInt p₀} (hζ : IsPrimitiveRoot ζ 7) (hα : ‖(α : Padic p₀)‖ = 1)
    (t : ℕ) :
    let z := embHom p₀ E ζ
    let r : E := (p₀ : E) ^ t * embHom p₀ E α * π
    let q : E := r ^ 14
    let term := fun (x : E) (n : ℤ) => q ^ (n * (n + 1) / 2) * x ^ (2 * n + 1)
    let theta := fun (x : E) => ∑' n : ℤ, term x n
    let logTerm := fun (x : E) (n : ℕ) => (-1 : E) ^ n * ((p₀ : E) * x) ^ (n + 1) / ((n + 1 : ℕ) : E)
    let tau := fun (x : E) => (∑' n : ℕ, logTerm x n) / (p₀ : E)
    let ratio := fun (j : Fin 3) (y : E) => theta z / theta (y ^ (j.val + 1) * z)
    let rot := fun (i : Fin 7) => r * z ^ i.val
    0 < ‖r‖ ∧
    Summable (term z) ∧ theta z ≠ 0 ∧
    ∃ cSlot dSlot : Fin 3 → Fin 7 → PadicInt p₀,
      ∀ (j : Fin 3) (k : Fin 7),
        Summable (term ((rot k) ^ (j.val + 1) * z)) ∧
        theta ((rot k) ^ (j.val + 1) * z) ≠ 0 ∧
        Summable (logTerm (ratio j (rot k))) ∧
        tau (ratio j (rot k)) =
          (rot k) ^ (j.val + 1) * (∑ u : Fin 7, embHom p₀ E (cSlot j u) * (rot k) ^ u.val) ∧
        (∑ u : Fin 7, embHom p₀ E (cSlot j u) * (rot k) ^ u.val) *
          (∑ u : Fin 7, embHom p₀ E (dSlot j u) * (rot k) ^ u.val) = 1 := by
  classical
  dsimp only
  let z : E := embHom p₀ E ζ
  let r : E := (p₀ : E) ^ t * embHom p₀ E α * π
  let q : E := r ^ 14
  let term : E → ℤ → E := fun x n => q ^ (n * (n + 1) / 2) * x ^ (2 * n + 1)
  let theta : E → E := fun x => ∑' n : ℤ, term x n
  let logTerm : E → ℕ → E := fun x n => (-1 : E) ^ n * ((p₀ : E) * x) ^ (n + 1) / ((n + 1 : ℕ) : E)
  let tau : E → E := fun x => (∑' n : ℕ, logTerm x n) / (p₀ : E)
  let ratio : Fin 3 → E → E := fun j y => theta z / theta (y ^ (j.val + 1) * z)
  let rot : Fin 7 → E := fun i => r * z ^ i.val
  obtain ⟨hr_pos, _, hsumm_z, htheta_z_ne, hslot0⟩ :=
    theta_and_tau_at_r hp8 hπ7 hζ hα t
  have hz7 : z ^ 7 = 1 := by
    dsimp only [z]; rw [← map_pow, hζ.pow_eq_one, map_one]
  let σ : Fin 7 → (E →+* E) := fun k => galoisAut hfin hπ7 hζ k
  have hσ_r : ∀ k : Fin 7, σ k r = rot k := fun k => by
    dsimp only [σ, r, rot, z]
    rw [map_mul, map_mul, map_pow, map_natCast, galoisAut_emb, galoisAut_pi]
    ring
  have hσ_q : ∀ k : Fin 7, σ k q = q := fun k => by
    dsimp only [q]
    rw [map_pow, hσ_r k]
    dsimp only [rot]
    rw [mul_pow, ← pow_mul, show k.val * 14 = 7 * (2 * k.val) by ring, pow_mul, hz7, one_pow, mul_one]
  have hσ_z : ∀ k : Fin 7, σ k z = z := fun k => galoisAut_emb hfin hπ7 hζ k ζ
  have hσ_term : ∀ (k : Fin 7) (x : E) (n : ℤ), σ k (term x n) = term (σ k x) n := fun k x n => by
    dsimp only [term]
    rw [map_mul, map_zpow₀, map_zpow₀, hσ_q k]
  have hσ_theta : ∀ (k : Fin 7) (x : E), Summable (term x) → σ k (theta x) = theta (σ k x) := by
    intro k x hx
    dsimp only [theta]
    rw [galoisAut_tsum hfin hπ7 hζ k hx]
    exact tsum_congr fun n => hσ_term k x n
  have hσ_logTerm : ∀ (k : Fin 7) (x : E) (n : ℕ), σ k (logTerm x n) = logTerm (σ k x) n := fun k x n => by
    dsimp only [logTerm]
    rw [map_div₀, map_mul, map_pow, map_neg, map_one, map_pow, map_mul, map_natCast, map_natCast]
  choose hsumm_r0 hne_r0 hlog_r0 cSlot dSlot htau_r0 hcd_r0 using hslot0
  refine ⟨hr_pos, hsumm_z, htheta_z_ne, cSlot, dSlot, ?_⟩
  intro j k
  have harg : σ k (r ^ (j.val + 1) * z) = (rot k) ^ (j.val + 1) * z := by
    rw [map_mul, map_pow, hσ_r k, hσ_z k]
  have hsumm_k : Summable (term ((rot k) ^ (j.val + 1) * z)) :=
    (galoisAut_summable hfin hπ7 hζ k (hsumm_r0 j)).congr fun n => by rw [hσ_term, harg]
  have htheta_k_eq : σ k (theta (r ^ (j.val + 1) * z)) = theta ((rot k) ^ (j.val + 1) * z) := by
    rw [hσ_theta k _ (hsumm_r0 j), harg]
  have hne_k : theta ((rot k) ^ (j.val + 1) * z) ≠ 0 := by
    rw [← htheta_k_eq]
    apply norm_ne_zero_iff.mp
    rw [galoisAut_norm]
    exact norm_ne_zero_iff.mpr (hne_r0 j)
  have hratio_k : σ k (ratio j r) = ratio j (rot k) := by
    dsimp only [ratio]
    rw [map_div₀, hσ_theta k z hsumm_z, hσ_z k, htheta_k_eq]
  have hlog_k : Summable (logTerm (ratio j (rot k))) :=
    (galoisAut_summable hfin hπ7 hζ k (hlog_r0 j)).congr fun n => by rw [hσ_logTerm, hratio_k]
  have htau_k : σ k (tau (ratio j r)) = tau (ratio j (rot k)) := by
    dsimp only [tau]
    rw [map_div₀, map_natCast, galoisAut_tsum hfin hπ7 hζ k (hlog_r0 j)]
    congr 1
    exact tsum_congr fun n => by rw [hσ_logTerm, hratio_k]
  have hmap_poly : ∀ (f : Fin 7 → PadicInt p₀),
      σ k (∑ u : Fin 7, embHom p₀ E (f u) * r ^ u.val) =
        ∑ u : Fin 7, embHom p₀ E (f u) * (rot k) ^ u.val := fun f => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, map_pow, galoisAut_emb, hσ_r k]
  have htau_fac : tau (ratio j (rot k)) =
      (rot k) ^ (j.val + 1) * (∑ u : Fin 7, embHom p₀ E (cSlot j u) * (rot k) ^ u.val) := by
    have h0 : tau (ratio j r) = r ^ (j.val + 1) * (∑ u : Fin 7, embHom p₀ E (cSlot j u) * r ^ u.val) :=
      htau_r0 j
    rw [← htau_k, h0, map_mul, map_pow, hσ_r k, hmap_poly]
  have hcd_k : (∑ u : Fin 7, embHom p₀ E (cSlot j u) * (rot k) ^ u.val) *
      (∑ u : Fin 7, embHom p₀ E (dSlot j u) * (rot k) ^ u.val) = 1 := by
    have h0 : (∑ u : Fin 7, embHom p₀ E (cSlot j u) * r ^ u.val) *
        (∑ u : Fin 7, embHom p₀ E (dSlot j u) * r ^ u.val) = 1 := hcd_r0 j
    rw [← hmap_poly, ← hmap_poly, ← map_mul, h0, map_one]
  exact ⟨hsumm_k, hne_k, hlog_k, htau_fac, hcd_k⟩

lemma packetLattice_eq_orderLattice
    {p₀ : ℕ} [Fact p₀.Prime] {E : Type} [NontriviallyNormedField E] [NormedAlgebra (Padic p₀) E]
    {π : E} (hπ7 : π ^ 7 = (p₀ : E))
    {ζ α : PadicInt p₀} (hζ : IsPrimitiveRoot ζ 7)
    (t : ℕ) (s : Fin 3 → ℕ) (hs : ∀ j, s j ≤ t)
    (valSlot : Fin 3 → Fin 7 → E)
    (cSlot dSlot : Fin 3 → Fin 7 → PadicInt p₀)
    (hval : ∀ (j : Fin 3) (k : Fin 7),
      valSlot j k = (((p₀ : E) ^ t * embHom p₀ E α * π) * (embHom p₀ E ζ) ^ k.val) ^ (j.val + 1) *
        (∑ u : Fin 7, embHom p₀ E (cSlot j u) * (((p₀ : E) ^ t * embHom p₀ E α * π) * (embHom p₀ E ζ) ^ k.val) ^ u.val))
    (hcd : ∀ (j : Fin 3) (k : Fin 7),
      (∑ u : Fin 7, embHom p₀ E (cSlot j u) * (((p₀ : E) ^ t * embHom p₀ E α * π) * (embHom p₀ E ζ) ^ k.val) ^ u.val) *
        (∑ u : Fin 7, embHom p₀ E (dSlot j u) * (((p₀ : E) ^ t * embHom p₀ E α * π) * (embHom p₀ E ζ) ^ k.val) ^ u.val) = 1) :
    let z := embHom p₀ E ζ
    let r : E := (p₀ : E) ^ t * embHom p₀ E α * π
    let rot := fun (i : Fin 7) => r * z ^ i.val
    let Ω := Fin 7 × Fin 7
    let packet := fun (k : Fin 7) (i : Ω) =>
      valSlot 0 k * valSlot 1 (k + i.1) * valSlot 2 (k + i.2)
    let scale := fun (i : Ω) => r * (rot i.1) ^ 2 * (rot i.2) ^ 3
    let coeff := fun (a : Fin 3 → Fin 7 → PadicInt p₀) (i : Ω) =>
      (∑ u : Fin 7, embHom p₀ E (a 0 u) * ((p₀ : E) ^ (s 0) * π) ^ u.val) *
      (∑ u : Fin 7, embHom p₀ E (a 1 u) * ((p₀ : E) ^ (s 1) * π * z ^ i.1.val) ^ u.val) *
      (∑ u : Fin 7, embHom p₀ E (a 2 u) * ((p₀ : E) ^ (s 2) * π * z ^ i.2.val) ^ u.val)
    let orderLattice :=
      (AddSubgroup.closure {x : Ω → E | ∃ a, x = fun i => coeff a i * scale i}).topologicalClosure
    let packetLattice :=
      (AddSubgroup.closure {x : Ω → E | ∃ a k, x = fun i => coeff a i * packet k i}).topologicalClosure
    packetLattice = orderLattice ∧ scale ∈ packetLattice := by
  dsimp only
  let z : E := embHom p₀ E ζ
  let r : E := (p₀ : E) ^ t * embHom p₀ E α * π
  let rot : Fin 7 → E := fun i => r * z ^ i.val
  let Ω := Fin 7 × Fin 7
  let packet : Fin 7 → Ω → E := fun k i =>
    valSlot 0 k * valSlot 1 (k + i.1) * valSlot 2 (k + i.2)
  let scale : Ω → E := fun i => r * (rot i.1) ^ 2 * (rot i.2) ^ 3
  let coeff : (Fin 3 → Fin 7 → PadicInt p₀) → Ω → E := fun a i =>
    (∑ u : Fin 7, embHom p₀ E (a 0 u) * ((p₀ : E) ^ (s 0) * π) ^ u.val) *
    (∑ u : Fin 7, embHom p₀ E (a 1 u) * ((p₀ : E) ^ (s 1) * π * z ^ i.1.val) ^ u.val) *
    (∑ u : Fin 7, embHom p₀ E (a 2 u) * ((p₀ : E) ^ (s 2) * π * z ^ i.2.val) ^ u.val)
  let orderLattice : AddSubgroup (Ω → E) :=
    (AddSubgroup.closure {x : Ω → E | ∃ a, x = fun i => coeff a i * scale i}).topologicalClosure
  let packetLattice : AddSubgroup (Ω → E) :=
    (AddSubgroup.closure {x : Ω → E | ∃ a k, x = fun i => coeff a i * packet k i}).topologicalClosure
  have hp₀e : embHom p₀ E (p₀ : PadicInt p₀) = (p₀ : E) := map_natCast (embHom p₀ E) p₀
  have hz7 : z ^ 7 = 1 := by
    dsimp only [z]; rw [← map_pow, hζ.pow_eq_one, map_one]
  have hz_fin_add : ∀ a b : Fin 7, z ^ (a + b).val = z ^ a.val * z ^ b.val := by
    intro a b
    change z ^ (Nat.mod (a.val + b.val) 7) = z ^ a.val * z ^ b.val
    have hdiv : 7 * ((a.val + b.val) / 7) + Nat.mod (a.val + b.val) 7 = a.val + b.val :=
      Nat.div_add_mod (a.val + b.val) 7
    conv_rhs => rw [← pow_add, ← hdiv, pow_add, pow_mul, hz7, one_pow, one_mul]
  have hrot_scale : ∀ (j : Fin 3) (k i : Fin 7),
      rot (k + i) = embHom p₀ E ((p₀ : PadicInt p₀) ^ (t - s j) * α * ζ ^ k.val) *
        ((p₀ : E) ^ (s j) * π * z ^ i.val) := by
    intro j k i
    dsimp only [rot, r]
    rw [hz_fin_add k i, map_mul, map_mul, map_pow, map_pow, hp₀e]
    have hpow : (p₀ : E) ^ (t - s j) * (p₀ : E) ^ (s j) = (p₀ : E) ^ t := by
      rw [← pow_add, Nat.sub_add_cancel (hs j)]
    calc (p₀ : E) ^ t * embHom p₀ E α * π * (z ^ k.val * z ^ i.val)
        = ((p₀ : E) ^ (t - s j) * (p₀ : E) ^ (s j)) * embHom p₀ E α * π * (z ^ k.val * z ^ i.val) := by rw [hpow]
      _ = (p₀ : E) ^ (t - s j) * embHom p₀ E α * z ^ k.val * ((p₀ : E) ^ (s j) * π * z ^ i.val) := by ring
  have hcoeff_mul : ∀ a b : Fin 3 → Fin 7 → PadicInt p₀,
      ∃ c : Fin 3 → Fin 7 → PadicInt p₀, ∀ i : Ω, coeff a i * coeff b i = coeff c i := by
    intro a b
    let sW : Fin 3 → PadicInt p₀ := fun j => (p₀ : PadicInt p₀) ^ (7 * s j + 1)
    refine ⟨fun j => polyMul (sW j) (a j) (b j), fun i => ?_⟩
    have hw0 : ((p₀ : E) ^ (s 0) * π) ^ 7 = embHom p₀ E (sW 0) := by
      dsimp only [sW]
      rw [mul_pow, ← pow_mul, hπ7, map_pow, hp₀e, show s 0 * 7 = 7 * s 0 by ring, pow_succ]
    have hw1 : ((p₀ : E) ^ (s 1) * π * z ^ i.1.val) ^ 7 = embHom p₀ E (sW 1) := by
      dsimp only [sW]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hπ7, mul_comm i.1.val 7, pow_mul z 7 i.1.val, hz7, one_pow,
        mul_one, map_pow, hp₀e, show s 1 * 7 = 7 * s 1 by ring, pow_succ]
    have hw2 : ((p₀ : E) ^ (s 2) * π * z ^ i.2.val) ^ 7 = embHom p₀ E (sW 2) := by
      dsimp only [sW]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hπ7, mul_comm i.2.val 7, pow_mul z 7 i.2.val, hz7, one_pow,
        mul_one, map_pow, hp₀e, show s 2 * 7 = 7 * s 2 by ring, pow_succ]
    dsimp only [coeff]
    calc ((∑ u : Fin 7, embHom p₀ E (a 0 u) * ((p₀ : E) ^ (s 0) * π) ^ u.val) *
          (∑ u : Fin 7, embHom p₀ E (a 1 u) * ((p₀ : E) ^ (s 1) * π * z ^ i.1.val) ^ u.val) *
          (∑ u : Fin 7, embHom p₀ E (a 2 u) * ((p₀ : E) ^ (s 2) * π * z ^ i.2.val) ^ u.val)) *
         ((∑ u : Fin 7, embHom p₀ E (b 0 u) * ((p₀ : E) ^ (s 0) * π) ^ u.val) *
          (∑ u : Fin 7, embHom p₀ E (b 1 u) * ((p₀ : E) ^ (s 1) * π * z ^ i.1.val) ^ u.val) *
          (∑ u : Fin 7, embHom p₀ E (b 2 u) * ((p₀ : E) ^ (s 2) * π * z ^ i.2.val) ^ u.val))
        = ((∑ u : Fin 7, embHom p₀ E (a 0 u) * ((p₀ : E) ^ (s 0) * π) ^ u.val) *
           (∑ u : Fin 7, embHom p₀ E (b 0 u) * ((p₀ : E) ^ (s 0) * π) ^ u.val)) *
          ((∑ u : Fin 7, embHom p₀ E (a 1 u) * ((p₀ : E) ^ (s 1) * π * z ^ i.1.val) ^ u.val) *
           (∑ u : Fin 7, embHom p₀ E (b 1 u) * ((p₀ : E) ^ (s 1) * π * z ^ i.1.val) ^ u.val)) *
          ((∑ u : Fin 7, embHom p₀ E (a 2 u) * ((p₀ : E) ^ (s 2) * π * z ^ i.2.val) ^ u.val) *
           (∑ u : Fin 7, embHom p₀ E (b 2 u) * ((p₀ : E) ^ (s 2) * π * z ^ i.2.val) ^ u.val)) := by ring
      _ = _ := by rw [eval_polyMul hw0, eval_polyMul hw1, eval_polyMul hw2]
  have hpacket_as_scale : ∀ k : Fin 7, ∃ ak : Fin 3 → Fin 7 → PadicInt p₀,
      ∀ i : Ω, packet k i = coeff ak i * scale i := by
    intro k
    let sc : Fin 3 → PadicInt p₀ := fun j => (p₀ : PadicInt p₀) ^ (t - s j) * α * ζ ^ k.val
    let ak : Fin 3 → Fin 7 → PadicInt p₀ := fun j u =>
      if j = 0 then ζ ^ (6 * k.val) * cSlot 0 u * (sc 0) ^ u.val
      else cSlot j u * (sc j) ^ u.val
    refine ⟨ak, fun i => ?_⟩
    dsimp only [packet]
    rw [hval 0 k, hval 1 (k + i.1), hval 2 (k + i.2)]
    change (rot k) ^ (0 + 1) * (∑ u : Fin 7, embHom p₀ E (cSlot 0 u) * (rot k) ^ u.val) *
         ((rot (k + i.1)) ^ (1 + 1) * (∑ u : Fin 7, embHom p₀ E (cSlot 1 u) * (rot (k + i.1)) ^ u.val)) *
         ((rot (k + i.2)) ^ (2 + 1) * (∑ u : Fin 7, embHom p₀ E (cSlot 2 u) * (rot (k + i.2)) ^ u.val)) = _
    have hlead :
        (rot k) ^ (0 + 1) * (rot (k + i.1)) ^ (1 + 1) * (rot (k + i.2)) ^ (2 + 1) =
          embHom p₀ E (ζ ^ (6 * k.val)) * scale i := by
      dsimp only [scale, rot]
      rw [hz_fin_add k i.1, hz_fin_add k i.2, map_pow]
      change (r * z ^ k.val) ^ 1 * (r * (z ^ k.val * z ^ i.1.val)) ^ 2 *
          (r * (z ^ k.val * z ^ i.2.val)) ^ 3 =
        z ^ (6 * k.val) * (r * (r * z ^ i.1.val) ^ 2 * (r * z ^ i.2.val) ^ 3)
      have hp6 : z ^ (6 * k.val) = z ^ k.val * (z ^ k.val) ^ 2 * (z ^ k.val) ^ 3 := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1; ring
      rw [hp6]; ring
    have hfac0 :
        embHom p₀ E (ζ ^ (6 * k.val)) * (∑ u : Fin 7, embHom p₀ E (cSlot 0 u) * (rot k) ^ u.val) =
          ∑ u : Fin 7, embHom p₀ E (ak 0 u) * ((p₀ : E) ^ (s 0) * π) ^ u.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hr0 : rot k = embHom p₀ E (sc 0) * ((p₀ : E) ^ (s 0) * π) := by
        simpa [sc] using hrot_scale 0 k 0
      rw [hr0, mul_pow]
      dsimp only [ak]
      simp only [↓reduceIte, map_mul, map_pow]
      ring
    have hfac1 :
        ∑ u : Fin 7, embHom p₀ E (cSlot 1 u) * (rot (k + i.1)) ^ u.val =
          ∑ u : Fin 7, embHom p₀ E (ak 1 u) * ((p₀ : E) ^ (s 1) * π * z ^ i.1.val) ^ u.val := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hrot_scale 1 k i.1, mul_pow]
      dsimp only [ak, sc]
      simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, map_mul, map_pow]
      ring
    have hfac2 :
        ∑ u : Fin 7, embHom p₀ E (cSlot 2 u) * (rot (k + i.2)) ^ u.val =
          ∑ u : Fin 7, embHom p₀ E (ak 2 u) * ((p₀ : E) ^ (s 2) * π * z ^ i.2.val) ^ u.val := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [hrot_scale 2 k i.2, mul_pow]
      dsimp only [ak, sc]
      simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, map_mul, map_pow]
      ring
    dsimp only [coeff]
    calc (rot k) ^ (0 + 1) * (∑ u : Fin 7, embHom p₀ E (cSlot 0 u) * (rot k) ^ u.val) *
         ((rot (k + i.1)) ^ (1 + 1) * (∑ u : Fin 7, embHom p₀ E (cSlot 1 u) * (rot (k + i.1)) ^ u.val)) *
         ((rot (k + i.2)) ^ (2 + 1) * (∑ u : Fin 7, embHom p₀ E (cSlot 2 u) * (rot (k + i.2)) ^ u.val))
        = ((rot k) ^ (0 + 1) * (rot (k + i.1)) ^ (1 + 1) * (rot (k + i.2)) ^ (2 + 1)) *
          (∑ u : Fin 7, embHom p₀ E (cSlot 0 u) * (rot k) ^ u.val) *
          (∑ u : Fin 7, embHom p₀ E (cSlot 1 u) * (rot (k + i.1)) ^ u.val) *
          (∑ u : Fin 7, embHom p₀ E (cSlot 2 u) * (rot (k + i.2)) ^ u.val) := by ring
      _ = (embHom p₀ E (ζ ^ (6 * k.val)) * (∑ u : Fin 7, embHom p₀ E (cSlot 0 u) * (rot k) ^ u.val)) *
          (∑ u : Fin 7, embHom p₀ E (cSlot 1 u) * (rot (k + i.1)) ^ u.val) *
          (∑ u : Fin 7, embHom p₀ E (cSlot 2 u) * (rot (k + i.2)) ^ u.val) * scale i := by rw [hlead]; ring
      _ = _ := by rw [hfac0, hfac1, hfac2]
  have hscale_as_packet0 : ∃ b₀ : Fin 3 → Fin 7 → PadicInt p₀,
      ∀ i : Ω, scale i = coeff b₀ i * packet 0 i := by
    let sc0 : Fin 3 → PadicInt p₀ := fun j => (p₀ : PadicInt p₀) ^ (t - s j) * α * ζ ^ (0 : Fin 7).val
    let b₀ : Fin 3 → Fin 7 → PadicInt p₀ := fun j u => dSlot j u * (sc0 j) ^ u.val
    refine ⟨b₀, fun i => ?_⟩
    dsimp only [packet, coeff]
    rw [zero_add, zero_add, hval 0 0, hval 1 i.1, hval 2 i.2]
    have hfac0 :
        ∑ u : Fin 7, embHom p₀ E (b₀ 0 u) * ((p₀ : E) ^ (s 0) * π) ^ u.val =
          ∑ u : Fin 7, embHom p₀ E (dSlot 0 u) * (rot 0) ^ u.val := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hr0 : rot 0 = embHom p₀ E (sc0 0) * ((p₀ : E) ^ (s 0) * π) := by
        simpa [sc0] using hrot_scale 0 0 0
      rw [hr0, mul_pow]
      dsimp only [b₀]
      rw [map_mul, map_pow]; ring
    have hfac1 :
        ∑ u : Fin 7, embHom p₀ E (b₀ 1 u) * ((p₀ : E) ^ (s 1) * π * z ^ i.1.val) ^ u.val =
          ∑ u : Fin 7, embHom p₀ E (dSlot 1 u) * (rot i.1) ^ u.val := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hr1 : rot i.1 = embHom p₀ E (sc0 1) * ((p₀ : E) ^ (s 1) * π * z ^ i.1.val) := by
        simpa [sc0] using hrot_scale 1 0 i.1
      rw [hr1, mul_pow]
      dsimp only [b₀]
      rw [map_mul, map_pow]; ring
    have hfac2 :
        ∑ u : Fin 7, embHom p₀ E (b₀ 2 u) * ((p₀ : E) ^ (s 2) * π * z ^ i.2.val) ^ u.val =
          ∑ u : Fin 7, embHom p₀ E (dSlot 2 u) * (rot i.2) ^ u.val := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have hr2 : rot i.2 = embHom p₀ E (sc0 2) * ((p₀ : E) ^ (s 2) * π * z ^ i.2.val) := by
        simpa [sc0] using hrot_scale 2 0 i.2
      rw [hr2, mul_pow]
      dsimp only [b₀]
      rw [map_mul, map_pow]; ring
    rw [hfac0, hfac1, hfac2]
    have hcd0 : (∑ u : Fin 7, embHom p₀ E (cSlot 0 u) * (rot 0) ^ u.val) *
        (∑ u : Fin 7, embHom p₀ E (dSlot 0 u) * (rot 0) ^ u.val) = 1 := hcd 0 0
    have hcd1 : (∑ u : Fin 7, embHom p₀ E (cSlot 1 u) * (rot i.1) ^ u.val) *
        (∑ u : Fin 7, embHom p₀ E (dSlot 1 u) * (rot i.1) ^ u.val) = 1 := hcd 1 i.1
    have hcd2 : (∑ u : Fin 7, embHom p₀ E (cSlot 2 u) * (rot i.2) ^ u.val) *
        (∑ u : Fin 7, embHom p₀ E (dSlot 2 u) * (rot i.2) ^ u.val) = 1 := hcd 2 i.2
    have hrot0 : rot 0 = r := by simp [rot]
    have hlead0 : (rot 0) ^ (0 + 1) * (rot i.1) ^ (1 + 1) * (rot i.2) ^ (2 + 1) = scale i := by
      dsimp only [scale]; rw [hrot0]; ring
    symm
    change (∑ u : Fin 7, embHom p₀ E (dSlot 0 u) * (rot 0) ^ u.val) *
         (∑ u : Fin 7, embHom p₀ E (dSlot 1 u) * (rot i.1) ^ u.val) *
         (∑ u : Fin 7, embHom p₀ E (dSlot 2 u) * (rot i.2) ^ u.val) *
         ((rot 0) ^ (0 + 1) * (∑ u : Fin 7, embHom p₀ E (cSlot 0 u) * (rot 0) ^ u.val) *
          ((rot i.1) ^ (1 + 1) * (∑ u : Fin 7, embHom p₀ E (cSlot 1 u) * (rot i.1) ^ u.val)) *
          ((rot i.2) ^ (2 + 1) * (∑ u : Fin 7, embHom p₀ E (cSlot 2 u) * (rot i.2) ^ u.val))) = scale i
    calc (∑ u : Fin 7, embHom p₀ E (dSlot 0 u) * (rot 0) ^ u.val) *
         (∑ u : Fin 7, embHom p₀ E (dSlot 1 u) * (rot i.1) ^ u.val) *
         (∑ u : Fin 7, embHom p₀ E (dSlot 2 u) * (rot i.2) ^ u.val) *
         ((rot 0) ^ (0 + 1) * (∑ u : Fin 7, embHom p₀ E (cSlot 0 u) * (rot 0) ^ u.val) *
          ((rot i.1) ^ (1 + 1) * (∑ u : Fin 7, embHom p₀ E (cSlot 1 u) * (rot i.1) ^ u.val)) *
          ((rot i.2) ^ (2 + 1) * (∑ u : Fin 7, embHom p₀ E (cSlot 2 u) * (rot i.2) ^ u.val)))
        = ((∑ u : Fin 7, embHom p₀ E (cSlot 0 u) * (rot 0) ^ u.val) *
           (∑ u : Fin 7, embHom p₀ E (dSlot 0 u) * (rot 0) ^ u.val)) *
          ((∑ u : Fin 7, embHom p₀ E (cSlot 1 u) * (rot i.1) ^ u.val) *
           (∑ u : Fin 7, embHom p₀ E (dSlot 1 u) * (rot i.1) ^ u.val)) *
          ((∑ u : Fin 7, embHom p₀ E (cSlot 2 u) * (rot i.2) ^ u.val) *
           (∑ u : Fin 7, embHom p₀ E (dSlot 2 u) * (rot i.2) ^ u.val)) *
          ((rot 0) ^ (0 + 1) * (rot i.1) ^ (1 + 1) * (rot i.2) ^ (2 + 1)) := by ring
      _ = scale i := by rw [hcd0, hcd1, hcd2, hlead0]; ring
  constructor
  · apply le_antisymm
    · refine AddSubgroup.topologicalClosure_mono ?_
      rw [AddSubgroup.closure_le]
      rintro _ ⟨a, k, rfl⟩
      obtain ⟨ak, hak⟩ := hpacket_as_scale k
      obtain ⟨c, hc⟩ := hcoeff_mul a ak
      apply AddSubgroup.subset_closure
      refine ⟨c, ?_⟩
      ext i
      change coeff a i * packet k i = coeff c i * scale i
      rw [hak i, ← mul_assoc, hc i]
    · refine AddSubgroup.topologicalClosure_mono ?_
      rw [AddSubgroup.closure_le]
      rintro _ ⟨a, rfl⟩
      obtain ⟨b₀, hb₀⟩ := hscale_as_packet0
      obtain ⟨c, hc⟩ := hcoeff_mul a b₀
      apply AddSubgroup.subset_closure
      refine ⟨c, 0, ?_⟩
      ext i
      change coeff a i * scale i = coeff c i * packet 0 i
      rw [hb₀ i, ← mul_assoc, hc i]
  · obtain ⟨b₀, hb₀⟩ := hscale_as_packet0
    exact AddSubgroup.le_topologicalClosure _ (AddSubgroup.subset_closure ⟨b₀, 0, funext hb₀⟩)

lemma orderLattice_le_J_and_relIndex
    {p₀ : ℕ} [Fact p₀.Prime] (hp8 : 8 ≤ p₀) {E : Type} [NontriviallyNormedField E] [NormedAlgebra (Padic p₀) E]
    [IsUltrametricDist E]
    (hfin : Module.finrank (Padic p₀) E = 7)
    {π : E} (hπ7 : π ^ 7 = (p₀ : E))
    {ζ α : PadicInt p₀} (hζ : IsPrimitiveRoot ζ 7) (t : ℕ)
    (hr6 : 0 < ‖(p₀ : E) ^ t * embHom p₀ E α * π‖ ^ (6 : ℕ))
    (s : Fin 3 → ℕ) :
    let z := embHom p₀ E ζ
    let r : E := (p₀ : E) ^ t * embHom p₀ E α * π
    let rot := fun (i : Fin 7) => r * z ^ i.val
    let Ω := Fin 7 × Fin 7
    let scale := fun (i : Ω) => r * (rot i.1) ^ 2 * (rot i.2) ^ 3
    let W := (IsUltrametricDist.closedBall_openAddSubgroup E hr6).toAddSubgroup
    let J := AddSubgroup.pi (Set.univ : Set Ω) (fun _ => W)
    let coeff := fun (a : Fin 3 → Fin 7 → PadicInt p₀) (i : Ω) =>
      (∑ u : Fin 7, embHom p₀ E (a 0 u) * ((p₀ : E) ^ (s 0) * π) ^ u.val) *
      (∑ u : Fin 7, embHom p₀ E (a 1 u) * ((p₀ : E) ^ (s 1) * π * z ^ i.1.val) ^ u.val) *
      (∑ u : Fin 7, embHom p₀ E (a 2 u) * ((p₀ : E) ^ (s 2) * π * z ^ i.2.val) ^ u.val)
    let orderLattice :=
      (AddSubgroup.closure {x : Ω → E | ∃ a, x = fun i => coeff a i * scale i}).topologicalClosure
    orderLattice ≤ J ∧ orderLattice.relIndex J = p₀ ^ (294 + 1029 * ∑ j : Fin 3, s j) := by
  classical
  dsimp only
  let z : E := embHom p₀ E ζ
  let r : E := (p₀ : E) ^ t * embHom p₀ E α * π
  let rot : Fin 7 → E := fun i => r * z ^ i.val
  let Ω := Fin 7 × Fin 7
  let scale : Ω → E := fun i => r * (rot i.1) ^ 2 * (rot i.2) ^ 3
  let W : AddSubgroup E := (IsUltrametricDist.closedBall_openAddSubgroup E hr6).toAddSubgroup
  let J : AddSubgroup (Ω → E) := AddSubgroup.pi (Set.univ : Set Ω) (fun _ => W)
  let coeff : (Fin 3 → Fin 7 → PadicInt p₀) → Ω → E := fun a i =>
    (∑ u : Fin 7, embHom p₀ E (a 0 u) * ((p₀ : E) ^ (s 0) * π) ^ u.val) *
    (∑ u : Fin 7, embHom p₀ E (a 1 u) * ((p₀ : E) ^ (s 1) * π * z ^ i.1.val) ^ u.val) *
    (∑ u : Fin 7, embHom p₀ E (a 2 u) * ((p₀ : E) ^ (s 2) * π * z ^ i.2.val) ^ u.val)
  let orderLattice : AddSubgroup (Ω → E) :=
    (AddSubgroup.closure {x : Ω → E | ∃ a, x = fun i => coeff a i * scale i}).topologicalClosure
  have hp₀e : embHom p₀ E (p₀ : PadicInt p₀) = (p₀ : E) := map_natCast (embHom p₀ E) p₀
  have hζ_u : IsUnit ζ := isUnit_of_pow7_eq_one hζ.pow_eq_one
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]; rw [norm_embHom, PadicInt.isUnit_iff.mp hζ_u]
  -- Explicit 343-rank Z_p₀-linear parametrization of orderLattice
  let L_s : (Fin 7 × Fin 7 × Fin 7 → PadicInt p₀) →+ (Ω → E) :=
    { toFun := fun c i => scale i * ∑ u : Fin 7 × Fin 7 × Fin 7,
        embHom p₀ E (c u) * ((p₀ : E) ^ (s 0) * π) ^ u.1.val *
          ((p₀ : E) ^ (s 1) * π * z ^ i.1.val) ^ u.2.1.val *
          ((p₀ : E) ^ (s 2) * π * z ^ i.2.val) ^ u.2.2.val
      map_zero' := by ext i; simp
      map_add' := fun c₁ c₂ => by
        ext i
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add] }
  have hL_cont : Continuous L_s := by
    refine continuous_pi fun i => continuous_const.mul ?_
    refine continuous_finset_sum_aux Finset.univ (fun (u : Fin 7 × Fin 7 × Fin 7) (c : Fin 7 × Fin 7 × Fin 7 → PadicInt p₀) =>
      embHom p₀ E (c u) * ((p₀ : E) ^ (s 0) * π) ^ u.1.val *
        ((p₀ : E) ^ (s 1) * π * z ^ i.1.val) ^ u.2.1.val *
        ((p₀ : E) ^ (s 2) * π * z ^ i.2.val) ^ u.2.2.val) fun u _ => ?_
    exact ((((continuous_embHom.comp (continuous_apply u)).mul continuous_const).mul
      continuous_const).mul continuous_const)
  have hL_closed : IsClosed (L_s.range : Set (Ω → E)) := (isCompact_range hL_cont).isClosed
  have hord_eq_L : orderLattice = L_s.range := by
    apply le_antisymm
    · refine hL_closed.closure_subset_iff.mpr ?_
      change AddSubgroup.closure {x : Ω → E | ∃ a, x = fun i => coeff a i * scale i} ≤ L_s.range
      rw [AddSubgroup.closure_le]
      rintro _ ⟨a, rfl⟩
      refine ⟨fun u => a 0 u.1 * a 1 u.2.1 * a 2 u.2.2, ?_⟩
      ext i
      change scale i * ∑ u : Fin 7 × Fin 7 × Fin 7,
          embHom p₀ E (a 0 u.1 * a 1 u.2.1 * a 2 u.2.2) * ((p₀ : E) ^ (s 0) * π) ^ u.1.val *
            ((p₀ : E) ^ (s 1) * π * z ^ i.1.val) ^ u.2.1.val *
            ((p₀ : E) ^ (s 2) * π * z ^ i.2.val) ^ u.2.2.val =
        coeff a i * scale i
      dsimp only [coeff]
      rw [mul_comm (scale i)]
      congr 1
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u₀ _ => ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ _ => ?_
      rw [map_mul, map_mul]
      ring
    · rintro _ ⟨c, rfl⟩
      let basisA : (Fin 7 × Fin 7 × Fin 7) → Fin 3 → Fin 7 → PadicInt p₀ := fun u j v =>
        if j = 0 then (if v = u.1 then c u else 0)
        else if j = 1 then (if v = u.2.1 then 1 else 0)
        else (if v = u.2.2 then 1 else 0)
      have hdecomp : L_s c = ∑ u : Fin 7 × Fin 7 × Fin 7,
          (fun i : Ω => coeff (basisA u) i * scale i) := by
        ext i
        change scale i * ∑ u : Fin 7 × Fin 7 × Fin 7,
            embHom p₀ E (c u) * ((p₀ : E) ^ (s 0) * π) ^ u.1.val *
              ((p₀ : E) ^ (s 1) * π * z ^ i.1.val) ^ u.2.1.val *
              ((p₀ : E) ^ (s 2) * π * z ^ i.2.val) ^ u.2.2.val =
          (∑ u : Fin 7 × Fin 7 × Fin 7, (fun i : Ω => coeff (basisA u) i * scale i)) i
        rw [Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [coeff, basisA]
        have h0 : ∑ v : Fin 7, embHom p₀ E (if v = u.1 then c u else 0) * ((p₀ : E) ^ (s 0) * π) ^ v.val =
            embHom p₀ E (c u) * ((p₀ : E) ^ (s 0) * π) ^ u.1.val := by
          rw [Finset.sum_eq_single u.1]
          · simp
          · intro v _ hv; simp [hv]
          · intro h; exact absurd (Finset.mem_univ u.1) h
        have h1 : ∑ v : Fin 7, embHom p₀ E (if v = u.2.1 then 1 else 0) * ((p₀ : E) ^ (s 1) * π * z ^ i.1.val) ^ v.val =
            ((p₀ : E) ^ (s 1) * π * z ^ i.1.val) ^ u.2.1.val := by
          rw [Finset.sum_eq_single u.2.1]
          · simp
          · intro v _ hv; simp [hv]
          · intro h; exact absurd (Finset.mem_univ u.2.1) h
        have h2 : ∑ v : Fin 7, embHom p₀ E (if v = u.2.2 then 1 else 0) * ((p₀ : E) ^ (s 2) * π * z ^ i.2.val) ^ v.val =
            ((p₀ : E) ^ (s 2) * π * z ^ i.2.val) ^ u.2.2.val := by
          rw [Finset.sum_eq_single u.2.2]
          · simp
          · intro v _ hv; simp [hv]
          · intro h; exact absurd (Finset.mem_univ u.2.2) h
        simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 1 by decide]
        rw [h0, h1, h2]
        ring
      rw [hdecomp]
      exact orderLattice.sum_mem fun u _ =>
        AddSubgroup.le_topologicalClosure _ (AddSubgroup.subset_closure ⟨basisA u, rfl⟩)
  -- Rescale Ω → E by (scale i)⁻¹
  have hrot_norm : ∀ k : Fin 7, ‖rot k‖ = ‖r‖ := fun k => by
    dsimp only [rot]
    rw [norm_mul, norm_pow, hz_norm, one_pow, mul_one]
  have hscale_norm : ∀ i : Ω, ‖scale i‖ = ‖r‖ ^ (6 : ℕ) := fun i => by
    dsimp only [scale]
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hrot_norm, hrot_norm]
    ring
  have hscale_ne : ∀ i : Ω, scale i ≠ 0 := fun i =>
    norm_ne_zero_iff.mp (by rw [hscale_norm]; exact hr6.ne')
  let μ : (Ω → E) ≃+ (Ω → E) :=
    { toFun := fun x i => (scale i)⁻¹ * x i
      invFun := fun x i => scale i * x i
      left_inv := fun x => by ext i; dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (hscale_ne i), one_mul]
      right_inv := fun x => by ext i; dsimp only; rw [← mul_assoc, inv_mul_cancel₀ (hscale_ne i), one_mul]
      map_add' := fun x y => by ext i; exact mul_add _ _ _ }
  let O_E : AddSubgroup E := closedBallSub (1 : ℝ) zero_lt_one (K := E)
  let J_unit : AddSubgroup (Ω → E) := AddSubgroup.pi (Set.univ : Set Ω) (fun _ => O_E)
  have hJ_map : J.map μ.toAddMonoidHom = J_unit := by
    ext y
    simp only [AddSubgroup.mem_map, J_unit, AddSubgroup.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨x, hx, rfl⟩ i
      have hxi : ‖x i‖ ≤ ‖r‖ ^ (6 : ℕ) := (mem_closedBallSub hr6).mp (hx i (Set.mem_univ i))
      rw [mem_closedBallSub]
      change ‖(scale i)⁻¹ * x i‖ ≤ 1
      rw [norm_mul, norm_inv, hscale_norm i, inv_mul_le_iff₀ hr6, mul_one]
      exact hxi
    · intro hy
      refine ⟨fun i => scale i * y i, ?_, ?_⟩
      · intro i _
        change scale i * y i ∈ closedBallSub (‖r‖ ^ (6 : ℕ)) hr6
        rw [mem_closedBallSub, norm_mul, hscale_norm i]
        have hyi : ‖y i‖ ≤ 1 := (mem_closedBallSub zero_lt_one).mp (hy i)
        calc ‖r‖ ^ (6 : ℕ) * ‖y i‖ ≤ ‖r‖ ^ (6 : ℕ) * 1 := mul_le_mul_of_nonneg_left hyi hr6.le
          _ = ‖r‖ ^ (6 : ℕ) := mul_one _
      · ext i
        change (scale i)⁻¹ * (scale i * y i) = y i
        rw [← mul_assoc, inv_mul_cancel₀ (hscale_ne i), one_mul]
  let d : Fin 7 × Fin 7 × Fin 7 → ℕ := fun u =>
    (u.1.val + u.2.1.val + u.2.2.val) / 7 + s 0 * u.1.val + s 1 * u.2.1.val + s 2 * u.2.2.val
  let eOE : (Fin 7 → PadicInt p₀) ≃+ O_E := piCoordAddEquiv hfin hπ7
  let coordΩ : (Ω × Fin 7 → PadicInt p₀) ≃+ J_unit :=
    { toFun := fun f => ⟨fun i => (eOE (fun m => f (i, m))).1,
        fun i _ => (eOE (fun m => f (i, m))).2⟩
      invFun := fun y p => eOE.symm ⟨y.1 p.1, y.2 p.1 (Set.mem_univ p.1)⟩ p.2
      left_inv := fun f => by
        funext ⟨i, m⟩
        change eOE.symm (eOE (fun m' => f (i, m'))) m = f (i, m)
        rw [eOE.symm_apply_apply]
      right_inv := fun y => by
        ext i
        change (eOE (fun m => eOE.symm ⟨y.1 i, y.2 i (Set.mem_univ i)⟩ m)).1 = y.1 i
        have h := eOE.apply_symm_apply ⟨y.1 i, y.2 i (Set.mem_univ i)⟩
        exact congrArg Subtype.val h
      map_add' := fun f₁ f₂ => by
        ext i
        change (eOE (fun m => f₁ (i, m) + f₂ (i, m))).1 =
          (eOE (fun m => f₁ (i, m))).1 + (eOE (fun m => f₂ (i, m))).1
        have h := eOE.map_add (fun m => f₁ (i, m)) (fun m => f₂ (i, m))
        exact congrArg Subtype.val h }
  let reidx : (Fin 7 × Fin 7 × Fin 7 → PadicInt p₀) ≃+ (Ω × Fin 7 → PadicInt p₀) :=
    { toFun := fun c p => c (idxBijection.symm p)
      invFun := fun g u => g (idxBijection u)
      left_inv := fun c => by funext u; simp
      right_inv := fun g => by funext p; simp
      map_add' := fun c₁ c₂ => by funext p; rfl }
  let Φ : (Fin 7 × Fin 7 × Fin 7 → PadicInt p₀) ≃+ J_unit :=
    (reidx.trans (fourier2D hp8 hζ)).trans coordΩ
  have hμL_eq_Φ : ∀ c : Fin 7 × Fin 7 × Fin 7 → PadicInt p₀,
      μ (L_s c) = (Φ (fun u => (p₀ : PadicInt p₀) ^ d u * c u)).1 := by
    intro c
    ext i
    have hΦ_i : (Φ (fun u => (p₀ : PadicInt p₀) ^ d u * c u)).1 i =
        ∑ m : Fin 7, embHom p₀ E (∑ u₁ : Fin 7, ∑ u₂ : Fin 7,
          ζ ^ (i.1.val * u₁.val + i.2.val * u₂.val) *
            ((p₀ : PadicInt p₀) ^ d (idxBijection.symm ((u₁, u₂), m)) *
              c (idxBijection.symm ((u₁, u₂), m)))) * π ^ m.val := by
      change ∑ m : Fin 7, embHom p₀ E (fourier2D hp8 hζ (reidx (fun u => (p₀ : PadicInt p₀) ^ d u * c u)) (i, m)) * π ^ m.val = _
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [show i = (i.1, i.2) from rfl, fourier2D_apply]
      rfl
    rw [hΦ_i]
    change (scale i)⁻¹ * (scale i * ∑ u : Fin 7 × Fin 7 × Fin 7,
      embHom p₀ E (c u) * ((p₀ : E) ^ (s 0) * π) ^ u.1.val *
        ((p₀ : E) ^ (s 1) * π * z ^ i.1.val) ^ u.2.1.val *
        ((p₀ : E) ^ (s 2) * π * z ^ i.2.val) ^ u.2.2.val) = _
    rw [← mul_assoc, inv_mul_cancel₀ (hscale_ne i), one_mul]
    have hrhs_rew :
        ∑ m : Fin 7, embHom p₀ E (∑ u₁ : Fin 7, ∑ u₂ : Fin 7,
          ζ ^ (i.1.val * u₁.val + i.2.val * u₂.val) *
            ((p₀ : PadicInt p₀) ^ d (idxBijection.symm ((u₁, u₂), m)) *
              c (idxBijection.symm ((u₁, u₂), m)))) * π ^ m.val =
        ∑ p' : Ω × Fin 7,
          embHom p₀ E (ζ ^ (i.1.val * p'.1.1.val + i.2.val * p'.1.2.val) *
            ((p₀ : PadicInt p₀) ^ d (idxBijection.symm p') *
              c (idxBijection.symm p'))) * π ^ p'.2.val := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [map_sum, Finset.sum_mul]
    rw [hrhs_rew, ← Equiv.sum_comp idxBijection]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Equiv.symm_apply_apply]
    have hrem := idxBijection_snd_val u
    have hdiv : 7 * ((u.1.val + u.2.1.val + u.2.2.val) / 7) +
        Nat.mod (u.1.val + u.2.1.val + u.2.2.val) 7 = u.1.val + u.2.1.val + u.2.2.val :=
      Nat.div_add_mod (u.1.val + u.2.1.val + u.2.2.val) 7
    have hπ_sum : π ^ (u.1.val + u.2.1.val + u.2.2.val) =
        (p₀ : E) ^ ((u.1.val + u.2.1.val + u.2.2.val) / 7) * π ^ (idxBijection u).2.val := by
      rw [hrem]
      conv_lhs => rw [← hdiv, pow_add, pow_mul, hπ7]
    have hemb_term :
        embHom p₀ E (ζ ^ (i.1.val * (idxBijection u).1.1.val + i.2.val * (idxBijection u).1.2.val) *
          ((p₀ : PadicInt p₀) ^ d u * c u)) =
        z ^ (i.1.val * u.2.1.val + i.2.val * u.2.2.val) *
          (p₀ : E) ^ d u * embHom p₀ E (c u) := by
      change embHom p₀ E (ζ ^ (i.1.val * u.2.1.val + i.2.val * u.2.2.val) *
        ((p₀ : PadicInt p₀) ^ d u * c u)) = _
      rw [map_mul, map_mul, map_pow, map_pow, hp₀e]
      dsimp only [z]
      ring
    rw [hemb_term]
    dsimp only [d]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    calc embHom p₀ E (c u) * ((p₀ : E) ^ (s 0 * u.1.val) * π ^ u.1.val) *
          ((p₀ : E) ^ (s 1 * u.2.1.val) * π ^ u.2.1.val * z ^ (i.1.val * u.2.1.val)) *
          ((p₀ : E) ^ (s 2 * u.2.2.val) * π ^ u.2.2.val * z ^ (i.2.val * u.2.2.val))
        = embHom p₀ E (c u) * (z ^ (i.1.val * u.2.1.val) * z ^ (i.2.val * u.2.2.val)) *
          ((p₀ : E) ^ (s 0 * u.1.val) * (p₀ : E) ^ (s 1 * u.2.1.val) * (p₀ : E) ^ (s 2 * u.2.2.val)) *
          (π ^ u.1.val * π ^ u.2.1.val * π ^ u.2.2.val) := by ring
      _ = embHom p₀ E (c u) * z ^ (i.1.val * u.2.1.val + i.2.val * u.2.2.val) *
          (p₀ : E) ^ (s 0 * u.1.val + s 1 * u.2.1.val + s 2 * u.2.2.val) *
          π ^ (u.1.val + u.2.1.val + u.2.2.val) := by
            rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
      _ = z ^ (i.1.val * u.2.1.val + i.2.val * u.2.2.val) *
          (p₀ : E) ^ ((u.1.val + u.2.1.val + u.2.2.val) / 7 + s 0 * u.1.val + s 1 * u.2.1.val + s 2 * u.2.2.val) *
          embHom p₀ E (c u) * π ^ (idxBijection u).2.val := by
            rw [hπ_sum, pow_add, pow_add, pow_add]
            ring
  have hord_le_J : orderLattice ≤ J := by
    rw [hord_eq_L]
    rintro _ ⟨c, rfl⟩
    have h1 : μ (L_s c) ∈ J.map μ.toAddMonoidHom := by
      rw [hJ_map, hμL_eq_Φ c]
      exact (Φ (fun u => (p₀ : PadicInt p₀) ^ d u * c u)).2
    rcases h1 with ⟨x', hx', hxx'⟩
    rwa [← μ.injective hxx']
  let ψ : (Fin 7 × Fin 7 × Fin 7 → PadicInt p₀) →+
      ((u : Fin 7 × Fin 7 × Fin 7) → ZMod (p₀ ^ d u)) :=
    { toFun := fun c u => PadicInt.toZModPow (d u) (c u)
      map_zero' := by ext u; simp
      map_add' := fun c₁ c₂ => by ext u; simp }
  have hψ_surj : Function.Surjective ψ := fun y => by
    choose c hc using fun u => toZModPow_surj (d u) (y u)
    exact ⟨c, funext hc⟩
  have hker_map : ψ.ker.map Φ.toAddMonoidHom =
      (orderLattice.map μ.toAddMonoidHom).addSubgroupOf J_unit := by
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨a, ha, heq⟩
      have ha_div : ∀ u, ∃ c₀ : PadicInt p₀, a u = (p₀ : PadicInt p₀) ^ d u * c₀ := by
        intro u
        have hmem : a u ∈ RingHom.ker (PadicInt.toZModPow (p := p₀) (d u)) := by
          have h0 : ψ a = 0 := ha
          exact congrFun h0 u
        rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem
        exact hmem
      choose c hc using ha_div
      have hy_eq : y = μ (L_s c) := by
        have h1 : (Φ a).1 = y := congrArg Subtype.val heq
        rw [← h1, hμL_eq_Φ c]
        congr 2
        funext u
        exact hc u
      change y ∈ orderLattice.map μ.toAddMonoidHom
      rw [hord_eq_L, hy_eq]
      exact ⟨L_s c, ⟨c, rfl⟩, rfl⟩
    · intro hyB
      change y ∈ orderLattice.map μ.toAddMonoidHom at hyB
      rw [hord_eq_L] at hyB
      rcases hyB with ⟨_, ⟨c, rfl⟩, rfl⟩
      refine ⟨fun u => (p₀ : PadicInt p₀) ^ d u * c u, ?_, ?_⟩
      · change ψ (fun u => (p₀ : PadicInt p₀) ^ d u * c u) = 0
        funext u
        change PadicInt.toZModPow (p := p₀) (d u) ((p₀ : PadicInt p₀) ^ d u * c u) = 0
        have hmem : (p₀ : PadicInt p₀) ^ d u * c u ∈ RingHom.ker (PadicInt.toZModPow (p := p₀) (d u)) := by
          rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
          exact ⟨c u, rfl⟩
        exact hmem
      · ext i
        exact congrFun (hμL_eq_Φ c).symm i
  have hrel : orderLattice.relIndex J = p₀ ^ (294 + 1029 * ∑ j : Fin 3, s j) := by
    rw [relIndex_map_equiv μ orderLattice J, hJ_map, AddSubgroup.relIndex, AddSubgroup.index]
    let q1 : ((Fin 7 × Fin 7 × Fin 7 → PadicInt p₀) ⧸ ψ.ker) ≃+
        (J_unit ⧸ (orderLattice.map μ.toAddMonoidHom).addSubgroupOf J_unit) :=
      QuotientAddGroup.congr ψ.ker ((orderLattice.map μ.toAddMonoidHom).addSubgroupOf J_unit) Φ hker_map
    let q2 : ((Fin 7 × Fin 7 × Fin 7 → PadicInt p₀) ⧸ ψ.ker) ≃+
        ((u : Fin 7 × Fin 7 × Fin 7) → ZMod (p₀ ^ d u)) :=
      QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj
    have hcard : Nat.card (J_unit ⧸ (orderLattice.map μ.toAddMonoidHom).addSubgroupOf J_unit) =
        Nat.card ((u : Fin 7 × Fin 7 × Fin 7) → ZMod (p₀ ^ d u)) :=
      Nat.card_congr (q1.symm.trans q2).toEquiv
    rw [hcard, Nat.card_pi]
    have hne : ∀ u : Fin 7 × Fin 7 × Fin 7, NeZero (p₀ ^ d u) := fun u =>
      ⟨pow_ne_zero (d u) (Fact.out : p₀.Prime).ne_zero⟩
    simp only [Nat.card_zmod]
    rw [Finset.prod_pow_eq_pow_sum, sum_tensor_exponents s]
  exact ⟨hord_le_J, hrel⟩

end Conjectures.JoshiAbc.RedATameSevenTensorIndex_aux

theorem Conjectures.JoshiAbc.RedATameSevenTensorIndex : (by
  classical
  exact ∀ p₀ : ℕ, ∀ hp : p₀.Prime, p₀ % 7 = 1 → by
    letI : Fact p₀.Prime := ⟨hp⟩
    exact
      ∀ (E : Type) (_ : NontriviallyNormedField E) (_ : NormedAlgebra (Padic p₀) E)
        (_ : CompleteSpace E) (_ : IsUltrametricDist E) (_ : CharZero E),
        Module.finrank (Padic p₀) E = 7 →
        ∀ π : E, π^7 = (p₀ : E) →
        ∀ (ζ α : PadicInt p₀), IsPrimitiveRoot ζ 7 → ‖(α : Padic p₀)‖ = 1 →
        ∀ t : ℕ,
          let emb := fun (a : PadicInt p₀) => algebraMap (Padic p₀) E (a : Padic p₀)
          let z := emb ζ
          let p : E := p₀
          let r := p^t * emb α * π
          let q := r^14
          let term := fun (x : E) (n : ℤ) => q^(n*(n+1)/2) * x^(2*n+1)
          let theta := fun (x : E) => ∑' n : ℤ, term x n
          let logTerm := fun (x : E) (n : ℕ) => (-1 : E)^n * (p*x)^(n+1) / (↑(n+1) : E)
          let tau := fun (x : E) => (∑' n : ℕ, logTerm x n) / p
          let ratio := fun (j : Fin 3) (y : E) => theta z / theta (y^(j.val+1)*z)
          let rot := fun (i : Fin 7) => r*z^i.val
          let Ω := Fin 7 × Fin 7
          let packet := fun (k : Fin 7) (i : Ω) =>
            tau (ratio 0 (rot k)) * tau (ratio 1 (rot (k+i.1))) * tau (ratio 2 (rot (k+i.2)))
          let scale := fun (i : Ω) => r * (rot i.1)^2 * (rot i.2)^3
          ∃ hr : 0 < ‖r‖ ^ (6 : ℕ),
            let W := (IsUltrametricDist.closedBall_openAddSubgroup E hr).toAddSubgroup
            let J := AddSubgroup.pi (Set.univ : Set Ω) (fun _ => W)
            let coeff := fun (s : Fin 3 → ℕ) (a : Fin 3 → Fin 7 → PadicInt p₀) (i : Ω) =>
              (∑ u : Fin 7, emb (a 0 u) * (p^(s 0)*π)^u.val) *
              (∑ u : Fin 7, emb (a 1 u) * (p^(s 1)*π*z^i.1.val)^u.val) *
              (∑ u : Fin 7, emb (a 2 u) * (p^(s 2)*π*z^i.2.val)^u.val)
            let orderLattice := fun (s : Fin 3 → ℕ) =>
              (AddSubgroup.closure {x : Ω → E | ∃ a, x = fun i => coeff s a i * scale i}).topologicalClosure
            let packetLattice := fun (s : Fin 3 → ℕ) =>
              (AddSubgroup.closure {x : Ω → E | ∃ a k, x = fun i => coeff s a i * packet k i}).topologicalClosure
            Summable (term z) ∧ theta z ≠ 0 ∧
            (∀ (j : Fin 3) (k : Fin 7), Summable (term ((rot k)^(j.val+1)*z)) ∧
              theta ((rot k)^(j.val+1)*z) ≠ 0 ∧ Summable (logTerm (ratio j (rot k)))) ∧
            ∀ s : Fin 3 → ℕ, (∀ j, s j ≤ t) →
              let B := packetLattice s
              B = orderLattice s ∧ B ≤ J ∧
              scale ∈ B ∧
              B.relIndex J = p₀^(294 + 1029 * ∑ j : Fin 3, s j)) := by
  classical
  intro p₀ hp hp7
  haveI : Fact p₀.Prime := ⟨hp⟩
  have hp8 : 8 ≤ p₀ := Conjectures.JoshiAbc.RedATameSevenTensorIndex_aux.eight_le_of_prime_mod7 hp hp7
  intro E _ _ _ _ _ hfin π hπ7 ζ α hζ hα t
  obtain ⟨hr_pos, hsumm_z, htheta_z_ne, cSlot, dSlot, hslot⟩ :=
    Conjectures.JoshiAbc.RedATameSevenTensorIndex_aux.slot_transport hp8 hfin hπ7 hζ hα t
  have hr6 : 0 < ‖(p₀ : E) ^ t * algebraMap (Padic p₀) E (α : Padic p₀) * π‖ ^ (6 : ℕ) :=
    pow_pos hr_pos 6
  refine ⟨hr6, hsumm_z, htheta_z_ne, fun j k => ⟨(hslot j k).1, (hslot j k).2.1, (hslot j k).2.2.1⟩, ?_⟩
  intro s hs
  obtain ⟨hBeq, hscale_mem⟩ :=
    Conjectures.JoshiAbc.RedATameSevenTensorIndex_aux.packetLattice_eq_orderLattice
      hπ7 hζ t s hs _ cSlot dSlot (fun j k => (hslot j k).2.2.2.1) (fun j k => (hslot j k).2.2.2.2)
  obtain ⟨hord_le, hord_idx⟩ :=
    Conjectures.JoshiAbc.RedATameSevenTensorIndex_aux.orderLattice_le_J_and_relIndex
      hp8 hfin hπ7 hζ t hr6 s
  refine ⟨hBeq, ?_, hscale_mem, ?_⟩
  · exact Eq.mp (congrArg (· ≤ _) hBeq.symm) hord_le
  · exact Eq.trans (congrArg (fun X : AddSubgroup _ => X.relIndex _) hBeq) hord_idx
