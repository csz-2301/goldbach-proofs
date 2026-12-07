import Mathlib

namespace BlueFfCubicExceptionalSlopeProof

open Polynomial Finset

section DegreeTwoThree

lemma irreducible_iff_forall_eval_ne_zero {F : Type*} [Field F] {p : F[X]}
    (hdeg : p.natDegree = 2 ∨ p.natDegree = 3) :
    Irreducible p ↔ ∀ x : F, p.eval x ≠ 0 := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hdeg
  have hnu : ¬ IsUnit p := by
    intro hu
    have h0 : p.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  constructor
  · intro hirr x hx
    have hdvd : X - C x ∣ p := Polynomial.dvd_iff_isRoot.mpr hx
    rcases hdvd with ⟨q, hq⟩
    have h1 := hirr.isUnit_or_isUnit hq
    rcases h1 with hu | hqu
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      simp at h0
    · have hq0 : q ≠ 0 := by
        rintro rfl
        simp at hq
        exact hp0 hq
      have hqdeg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hqu
      have hd := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hq0,
        Polynomial.natDegree_X_sub_C, hqdeg] at hd
      omega
  · intro hno
    rw [irreducible_iff]
    refine ⟨hnu, ?_⟩
    intro a b hab
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at hab
      exact hp0 hab
    have hb0 : b ≠ 0 := by
      rintro rfl
      simp at hab
      exact hp0 hab
    have hsum : a.natDegree + b.natDegree = p.natDegree := by
      rw [hab, Polynomial.natDegree_mul ha0 hb0]
    by_contra hneither
    push Not at hneither
    have ha_pos : 1 ≤ a.natDegree := by
      by_contra h
      have h0 : a.natDegree = 0 := by omega
      exact hneither.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree ha0, h0]; rfl))
    have hb_pos : 1 ≤ b.natDegree := by
      by_contra h
      have h0 : b.natDegree = 0 := by omega
      exact hneither.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hb0, h0]; rfl))
    have hone : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
    have has_root_of_deg_one : ∀ f : F[X], f.natDegree = 1 → ∃ x : F, f.eval x = 0 := by
      intro f hf
      have hf1 : f.coeff 1 ≠ 0 := by
        rw [← hf]
        exact Polynomial.leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf)
      have heq : f = C (f.coeff 1) * X + C (f.coeff 0) :=
        Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
      refine ⟨-f.coeff 0 / f.coeff 1, ?_⟩
      conv_lhs => rw [heq]
      simp [mul_div_cancel₀ _ hf1]
    rcases hone with ha1 | hb1
    · rcases has_root_of_deg_one a ha1 with ⟨x, hx⟩
      exact hno x (by rw [hab, Polynomial.eval_mul, hx, zero_mul])
    · rcases has_root_of_deg_one b hb1 with ⟨x, hx⟩
      exact hno x (by rw [hab, Polynomial.eval_mul, hx, mul_zero])

end DegreeTwoThree

section Reduction

lemma g_natDegree {F : Type*} [Field F] (b : F) :
    ((Polynomial.X : F[X]) ^ 2 - C (1 / 3 : F) * X + C b).natDegree = 2 := by
  compute_degree!

lemma h_natDegree {F : Type*} [Field F] (b : F) :
    ((Polynomial.X : F[X]) ^ 3 + 1 -
      ((Polynomial.X : F[X]) ^ 2 - C (1 / 3 : F) * X + C b)).natDegree = 3 := by
  compute_degree!

lemma irreducible_g_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (b : F) :
    Irreducible ((Polynomial.X : F[X]) ^ 2 - C (1 / 3 : F) * X + C b) ↔
      ∀ y : F, y ^ 2 ≠ -(109 : F) / 27 - 4 * (b - 28 / 27) := by
  rw [irreducible_iff_forall_eval_ne_zero (Or.inl (g_natDegree b))]
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have h27 : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 * (3 * 3) := by norm_num
    rw [this]
    exact mul_ne_zero h3 (mul_ne_zero h3 h3)
  constructor
  · intro hg y hy
    apply hg ((y + 1 / 3) / 2)
    have hval : 4 * (((Polynomial.X : F[X]) ^ 2 - C (1 / 3 : F) * X + C b).eval ((y + 1 / 3) / 2)) =
        y ^ 2 - (-(109 : F) / 27 - 4 * (b - 28 / 27)) := by
      simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
      field_simp [h2, h3, h27]
      ring
    have h0 : 4 * (((Polynomial.X : F[X]) ^ 2 - C (1 / 3 : F) * X + C b).eval ((y + 1 / 3) / 2)) = 0 := by
      rw [hval, hy, sub_self]
    exact (mul_eq_zero.mp h0).resolve_left h4
  · intro hy x hx
    apply hy (2 * x - 1 / 3)
    have hval : (2 * x - 1 / 3) ^ 2 - (-(109 : F) / 27 - 4 * (b - 28 / 27)) =
        4 * (((Polynomial.X : F[X]) ^ 2 - C (1 / 3 : F) * X + C b).eval x) := by
      simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C]
      field_simp [h2, h3, h27]
      ring
    rw [hx, mul_zero] at hval
    exact sub_eq_zero.mp hval

lemma irreducible_h_iff {F : Type*} [Field F] (h3 : (3 : F) ≠ 0) (b : F) :
    Irreducible ((Polynomial.X : F[X]) ^ 3 + 1 -
      ((Polynomial.X : F[X]) ^ 2 - C (1 / 3 : F) * X + C b)) ↔
      ∀ y : F, y ^ 3 ≠ b - 28 / 27 := by
  rw [irreducible_iff_forall_eval_ne_zero (Or.inr (h_natDegree b))]
  have h27 : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 * (3 * 3) := by norm_num
    rw [this]
    exact mul_ne_zero h3 (mul_ne_zero h3 h3)
  constructor
  · intro hh y hy
    apply hh (y + 1 / 3)
    have hval : ((Polynomial.X : F[X]) ^ 3 + 1 -
        ((Polynomial.X : F[X]) ^ 2 - C (1 / 3 : F) * X + C b)).eval (y + 1 / 3) =
        y ^ 3 - (b - 28 / 27) := by
      simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, eval_one]
      field_simp [h3, h27]
      ring
    rw [hval, hy, sub_self]
  · intro hy x hx
    apply hy (x - 1 / 3)
    have hval : (x - 1 / 3) ^ 3 - (b - 28 / 27) =
        ((Polynomial.X : F[X]) ^ 3 + 1 -
          ((Polynomial.X : F[X]) ^ 2 - C (1 / 3 : F) * X + C b)).eval x := by
      simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, eval_one]
      field_simp [h3, h27]
      ring
    rw [hx] at hval
    exact sub_eq_zero.mp hval

lemma count_eq_u {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    [DecidablePred fun b : F =>
      let g := (Polynomial.X : F[X]) ^ 2 - C (1 / 3 : F) * X + C b
      Irreducible g ∧ Irreducible ((Polynomial.X : F[X]) ^ 3 + 1 - g)]
    [DecidablePred fun u : F =>
      (∀ y : F, y ^ 2 ≠ -(109 : F) / 27 - 4 * u) ∧ (∀ y : F, y ^ 3 ≠ u)] :
    (Finset.univ.filter (fun b : F =>
      let g := (Polynomial.X : F[X]) ^ 2 - C (1 / 3 : F) * X + C b
      Irreducible g ∧ Irreducible ((Polynomial.X : F[X]) ^ 3 + 1 - g))).card =
    (Finset.univ.filter (fun u : F =>
      (∀ y : F, y ^ 2 ≠ -(109 : F) / 27 - 4 * u) ∧ (∀ y : F, y ^ 3 ≠ u))).card := by
  refine Finset.card_bij (fun b _ => b - 28 / 27) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact ⟨(irreducible_g_iff h2 h3 b).mp hb.1, (irreducible_h_iff h3 b).mp hb.2⟩
  · intro b₁ _ b₂ _ h
    exact sub_left_inj.mp h
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨u + 28 / 27, ?_, by ring⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsub : u + 28 / 27 - 28 / 27 = u := by ring
    exact ⟨(irreducible_g_iff h2 h3 _).mpr (by rw [hsub]; exact hu.1),
           (irreducible_h_iff h3 _).mpr (by rw [hsub]; exact hu.2)⟩

end Reduction

section CyclicAndOrder

lemma two_dvd_card_sub_one {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0) :
    2 ∣ Fintype.card F - 1 := by
  classical
  have hcard : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  rw [← hcard]
  have hne : (-1 : Fˣ) ≠ 1 := by
    intro h
    have hval : (-1 : F) = 1 := congrArg Units.val h
    apply h2
    have : (2 : F) = 1 - (-1) := by ring
    rw [this, hval, sub_self]
  have hord : orderOf (-1 : Fˣ) = 2 := by
    apply orderOf_eq_prime
    · ext
      simp
    · exact hne
  rw [← hord]
  exact orderOf_dvd_card

lemma exists_dlog {F : Type*} [Field F] [Fintype F] :
    ∃ (g : Fˣ) (dlog : Fˣ → ℕ),
      orderOf g = Fintype.card F - 1 ∧
      (∀ u : Fˣ, g ^ dlog u = u) ∧
      (∀ u : Fˣ, dlog u < Fintype.card F - 1) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hcard : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [← hcard, orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  have hpos : 0 < orderOf g := by
    rw [hord, ← hcard]
    exact Fintype.card_pos
  have hinv : g⁻¹ = g ^ (orderOf g - 1) := by
    have h1 : g⁻¹ * g = 1 := inv_mul_cancel g
    have h2 : g ^ (orderOf g - 1) * g = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    exact mul_right_cancel (by rw [h1, h2])
  have hex : ∀ u : Fˣ, ∃ k : ℕ, k < Fintype.card F - 1 ∧ g ^ k = u := by
    intro u
    obtain ⟨z, hz⟩ := hg u
    dsimp only at hz
    have hnat : ∃ n : ℕ, g ^ n = u := by
      cases z with
      | ofNat n => exact ⟨n, by simpa using hz⟩
      | negSucc n =>
        refine ⟨(orderOf g - 1) * (n + 1), ?_⟩
        rw [pow_mul, ← hinv, inv_pow]
        simpa [zpow_negSucc] using hz
    obtain ⟨n, hn⟩ := hnat
    refine ⟨n % orderOf g, ?_, ?_⟩
    · rw [← hord]
      exact Nat.mod_lt n hpos
    · have hpow : g ^ n = g ^ (n % orderOf g) := by
        conv_lhs => rw [← Nat.div_add_mod n (orderOf g)]
        rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
      rw [← hpow, hn]
  refine ⟨g, fun u => (hex u).choose, hord, fun u => (hex u).choose_spec.2,
    fun u => (hex u).choose_spec.1⟩

lemma clause1_zero {F : Type*} [Field F] [Fintype F]
    (hq3 : Fintype.card F % 3 = 2)
    [DecidablePred fun u : F =>
      (∀ y : F, y ^ 2 ≠ -(109 : F) / 27 - 4 * u) ∧ (∀ y : F, y ^ 3 ≠ u)] :
    (Finset.univ.filter (fun u : F =>
      (∀ y : F, y ^ 2 ≠ -(109 : F) / 27 - 4 * u) ∧ (∀ y : F, y ^ 3 ≠ u))).card = 0 := by
  classical
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ hu
  by_cases hu0 : u = 0
  · exact hu.2 0 (by simp [hu0])
  · let x : Fˣ := Units.mk0 u hu0
    let k : ℕ := Fintype.card F / 3
    have hcard : Fintype.card Fˣ = 3 * k + 1 := by
      rw [Fintype.card_units]
      omega
    have hpow : x ^ (3 * k + 1) = 1 := by
      rw [← hcard]
      exact pow_card_eq_one
    have hcube : ((x ^ (2 * k + 1) : Fˣ) : F) ^ 3 = u := by
      have : (x ^ (2 * k + 1)) ^ 3 = x := by
        rw [← pow_mul]
        have heq : (2 * k + 1) * 3 = (3 * k + 1) * 2 + 1 := by omega
        rw [heq, pow_succ, pow_mul, hpow, one_pow, one_mul]
      simpa [x] using congrArg Units.val this
    exact hu.2 _ hcube

lemma card_range_not_dvd2_not_dvd3 (m : ℕ) :
    ((Finset.range (6 * m)).filter (fun k => ¬ 2 ∣ k ∧ ¬ 3 ∣ k)).card = 2 * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : 6 * (m + 1) = (((((6 * m + 1) + 1) + 1) + 1) + 1) + 1 := by omega
    rw [hsplit]
    have hstep : ∀ n : ℕ, ((Finset.range (n + 1)).filter (fun k => ¬ 2 ∣ k ∧ ¬ 3 ∣ k)).card =
        ((Finset.range n).filter (fun k => ¬ 2 ∣ k ∧ ¬ 3 ∣ k)).card +
        if ¬ 2 ∣ n ∧ ¬ 3 ∣ n then 1 else 0 := by
      intro n
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · omega
    rw [hstep, hstep, hstep, hstep, hstep, hstep]
    have h0 : (if ¬ 2 ∣ 6 * m ∧ ¬ 3 ∣ 6 * m then 1 else 0) = 0 := by split_ifs <;> omega
    have h1 : (if ¬ 2 ∣ (6 * m + 1) ∧ ¬ 3 ∣ (6 * m + 1) then 1 else 0) = 1 := by split_ifs <;> omega
    have h2 : (if ¬ 2 ∣ (6 * m + 1 + 1) ∧ ¬ 3 ∣ (6 * m + 1 + 1) then 1 else 0) = 0 := by split_ifs <;> omega
    have h3 : (if ¬ 2 ∣ (6 * m + 1 + 1 + 1) ∧ ¬ 3 ∣ (6 * m + 1 + 1 + 1) then 1 else 0) = 0 := by split_ifs <;> omega
    have h4 : (if ¬ 2 ∣ (6 * m + 1 + 1 + 1 + 1) ∧ ¬ 3 ∣ (6 * m + 1 + 1 + 1 + 1) then 1 else 0) = 0 := by split_ifs <;> omega
    have h5 : (if ¬ 2 ∣ (6 * m + 1 + 1 + 1 + 1 + 1) ∧ ¬ 3 ∣ (6 * m + 1 + 1 + 1 + 1 + 1) then 1 else 0) = 1 := by split_ifs <;> omega
    rw [h0, h1, h2, h3, h4, h5, ih]
    omega

lemma three_mul_card_not_sq_not_cube {F : Type*} [Field F] [Fintype F]
    (h6 : 6 ∣ Fintype.card F - 1)
    [DecidablePred fun u : F => (∀ y : F, y ^ 2 ≠ u) ∧ (∀ y : F, y ^ 3 ≠ u)] :
    3 * (Finset.univ.filter (fun u : F => (∀ y : F, y ^ 2 ≠ u) ∧ (∀ y : F, y ^ 3 ≠ u))).card =
      Fintype.card F - 1 := by
  classical
  obtain ⟨g, dlog, hord, hgdlog, hdlog_lt⟩ := exists_dlog (F := F)
  obtain ⟨m, hm⟩ := h6
  have h2dvd : 2 ∣ orderOf g := by rw [hord, hm]; exact ⟨3 * m, by ring⟩
  have h3dvd : 3 ∣ orderOf g := by rw [hord, hm]; exact ⟨2 * m, by ring⟩
  have hsq_iff : ∀ k : ℕ, (∃ y : F, y ^ 2 = ((g ^ k : Fˣ) : F)) ↔ 2 ∣ k := by
    intro k
    constructor
    · rintro ⟨y, hy⟩
      have hy0 : y ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by norm_num)] at hy
        exact (g ^ k).ne_zero hy.symm
      let u : Fˣ := Units.mk0 y hy0
      have hpow : g ^ (2 * dlog u) = g ^ k := by
        apply Units.ext
        rw [pow_mul', hgdlog]
        simpa [u] using hy
      have hmod : 2 * dlog u ≡ k [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hpow
      have hmod2 : 2 * dlog u ≡ k [MOD 2] := hmod.of_dvd h2dvd
      exact (Nat.dvd_iff_mod_eq_zero).mpr (by
        have := hmod2.symm
        change k % 2 = (2 * dlog u) % 2 at this
        omega)
    · rintro ⟨j, rfl⟩
      refine ⟨((g ^ j : Fˣ) : F), ?_⟩
      have : (g ^ j) ^ 2 = g ^ (2 * j) := by rw [← pow_mul, mul_comm]
      simpa using congrArg Units.val this
  have hcube_iff : ∀ k : ℕ, (∃ y : F, y ^ 3 = ((g ^ k : Fˣ) : F)) ↔ 3 ∣ k := by
    intro k
    constructor
    · rintro ⟨y, hy⟩
      have hy0 : y ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by norm_num)] at hy
        exact (g ^ k).ne_zero hy.symm
      let u : Fˣ := Units.mk0 y hy0
      have hpow : g ^ (3 * dlog u) = g ^ k := by
        apply Units.ext
        rw [pow_mul', hgdlog]
        simpa [u] using hy
      have hmod : 3 * dlog u ≡ k [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hpow
      have hmod3 : 3 * dlog u ≡ k [MOD 3] := hmod.of_dvd h3dvd
      exact (Nat.dvd_iff_mod_eq_zero).mpr (by
        have := hmod3.symm
        change k % 3 = (3 * dlog u) % 3 at this
        omega)
    · rintro ⟨j, rfl⟩
      refine ⟨((g ^ j : Fˣ) : F), ?_⟩
      have : (g ^ j) ^ 3 = g ^ (3 * j) := by rw [← pow_mul, mul_comm]
      simpa using congrArg Units.val this
  have hcard_eq : (Finset.univ.filter (fun u : F =>
      (∀ y : F, y ^ 2 ≠ u) ∧ (∀ y : F, y ^ 3 ≠ u))).card =
      ((Finset.range (Fintype.card F - 1)).filter (fun k => ¬ 2 ∣ k ∧ ¬ 3 ∣ k)).card := by
    symm
    refine Finset.card_bij (fun k _ => ((g ^ k : Fˣ) : F)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨?_, ?_⟩
      · intro y hy
        exact hk.2.1 ((hsq_iff k).mp ⟨y, hy⟩)
      · intro y hy
        exact hk.2.2 ((hcube_iff k).mp ⟨y, hy⟩)
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
      have hpow : g ^ k₁ = g ^ k₂ := Units.ext heq
      have hmod : k₁ ≡ k₂ [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hpow
      rw [hord] at hmod
      exact Nat.ModEq.eq_of_lt_of_lt hmod hk₁.1 hk₂.1
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hu0 : u ≠ 0 := by
        intro h0
        exact hu.1 0 (by simp [h0])
      let x : Fˣ := Units.mk0 u hu0
      refine ⟨dlog x, ?_, by simpa [x] using congrArg Units.val (hgdlog x)⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hdlog_lt x, ?_, ?_⟩
      · intro hd2
        obtain ⟨y, hy⟩ := (hsq_iff (dlog x)).mpr hd2
        rw [hgdlog x] at hy
        exact hu.1 y hy
      · intro hd3
        obtain ⟨y, hy⟩ := (hcube_iff (dlog x)).mpr hd3
        rw [hgdlog x] at hy
        exact hu.2 y hy
  rw [hcard_eq, hm, card_range_not_dvd2_not_dvd3]
  ring

lemma char_109_six_dvd {F : Type*} [Field F] [Fintype F] (h109 : (109 : F) = 0) :
    6 ∣ Fintype.card F - 1 := by
  have hp : Nat.Prime 109 := by decide
  have hdvd : ringChar F ∣ 109 := ringChar.dvd h109
  have hrc : ringChar F = 109 := by
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h109'
    · exfalso
      have hchar : CharP F 1 := by rw [← h1]; exact ringChar.charP F
      have h10 : ((1 : ℕ) : F) = 0 := @CharP.cast_eq_zero F _ 1 hchar
      rw [Nat.cast_one] at h10
      exact one_ne_zero h10
    · exact h109'
  have : CharP F 109 := by rw [← hrc]; exact ringChar.charP F
  obtain ⟨n, _, hn⟩ := FiniteField.card F 109
  have hmod : ∀ k : ℕ, 109 ^ k % 6 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  have hqmod : Fintype.card F % 6 = 1 := by
    rw [hn]
    exact hmod n
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  omega

lemma clause3_char109 {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (h109 : (109 : F) = 0)
    [DecidablePred fun u : F =>
      (∀ y : F, y ^ 2 ≠ -(109 : F) / 27 - 4 * u) ∧ (∀ y : F, y ^ 3 ≠ u)] :
    3 * (Finset.univ.filter (fun u : F =>
      (∀ y : F, y ^ 2 ≠ -(109 : F) / 27 - 4 * u) ∧ (∀ y : F, y ^ 3 ≠ u))).card =
      Fintype.card F - 1 := by
  classical
  have h6 : 6 ∣ Fintype.card F - 1 := char_109_six_dvd h109
  have h66sq : (66 : F) ^ 2 = -4 := by
    have h40 : (66 : F) ^ 2 + 4 = 40 * (109 : F) := by norm_num
    rw [h109, mul_zero] at h40
    exact eq_neg_of_add_eq_zero_left h40
  have h66ne : (66 : F) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at h66sq
    have h40 : (4 : F) = 0 := by
      have : (4 : F) = -(-4) := by ring
      rw [this, ← h66sq, neg_zero]
    have : (2 : F) * 2 = 0 := by convert h40 using 1; norm_num
    exact h2 ((mul_eq_zero.mp this).elim id id)
  have hfilt : (Finset.univ.filter (fun u : F =>
      (∀ y : F, y ^ 2 ≠ -(109 : F) / 27 - 4 * u) ∧ (∀ y : F, y ^ 3 ≠ u))) =
      (Finset.univ.filter (fun u : F =>
        (∀ y : F, y ^ 2 ≠ u) ∧ (∀ y : F, y ^ 3 ≠ u))) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h109, neg_zero, zero_div, zero_sub]
    constructor
    · rintro ⟨hsq, hcb⟩
      refine ⟨?_, hcb⟩
      intro y hy
      apply hsq (66 * y)
      rw [mul_pow, h66sq, hy]
      ring
    · rintro ⟨hsq, hcb⟩
      refine ⟨?_, hcb⟩
      intro y hy
      apply hsq (y / 66)
      have h4ne : (4 : F) ≠ 0 := by
        have : (4 : F) = 2 * 2 := by norm_num
        rw [this]
        exact mul_ne_zero h2 h2
      rw [div_pow, h66sq, hy]
      field_simp [h66ne, h4ne]
  rw [hfilt]
  exact three_mul_card_not_sq_not_cube h6

end CyclicAndOrder

section JacobiSums

noncomputable def omega3 : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2

lemma omega3_sq : omega3 ^ 2 = (-1 - Complex.I * Real.sqrt 3) / 2 := by
  unfold omega3
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  ring_nf
  rw [Complex.I_sq, h3]
  ring

lemma omega3_cube : omega3 ^ 3 = 1 := by
  have : omega3 ^ 3 = omega3 ^ 2 * omega3 := by ring
  rw [this, omega3_sq]
  unfold omega3
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  ring_nf
  rw [Complex.I_sq, h3]
  ring

lemma one_add_omega3_add_sq : 1 + omega3 + omega3 ^ 2 = 0 := by
  rw [omega3_sq]
  unfold omega3
  ring

lemma omega3_ne_one : omega3 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp [omega3] at him

lemma omega3_sq_ne_one : omega3 ^ 2 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  rw [omega3_sq] at him
  simp at him

lemma neg_omega3_ne_one : -omega3 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp [omega3] at him

lemma neg_omega3_sq_ne_one : -(omega3 ^ 2) ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  rw [omega3_sq] at him
  simp at him

lemma conj_omega3 : starRingEnd ℂ omega3 = omega3 ^ 2 := by
  rw [omega3_sq]
  unfold omega3
  simp [map_div₀, map_add, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma norm_omega3 : ‖omega3‖ = 1 := by
  have hsq : Complex.normSq omega3 = 1 := by
    rw [Complex.normSq_apply]
    simp [omega3]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hnorm2 : ‖omega3‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, hsq]
  nlinarith [norm_nonneg omega3]

lemma omega3_pow_eq_of_mod3 {a b : ℕ} (h : a ≡ b [MOD 3]) : omega3 ^ a = omega3 ^ b := by
  have hmod : ∀ n : ℕ, omega3 ^ n = omega3 ^ (n % 3) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n 3]
    rw [pow_add, pow_mul, omega3_cube, one_pow, one_mul]
  rw [hmod a, hmod b, h]

lemma neg_one_pow_eq_of_mod2 {a b : ℕ} (h : a ≡ b [MOD 2]) : (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  have hmod : ∀ n : ℕ, (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n % 2) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n 2]
    rw [pow_add, pow_mul]
    norm_num
  rw [hmod a, hmod b, h]

lemma sum_eq_zero_of_mul_char {F : Type*} [Field F] [Fintype F]
    (ψ : F → ℂ) (hmul : ∀ x y : F, ψ (x * y) = ψ x * ψ y)
    (hnt : ∃ a : F, a ≠ 0 ∧ ψ a ≠ 1) :
    ∑ x : F, ψ x = 0 := by
  obtain ⟨a, ha0, ha1⟩ := hnt
  have hsum : ψ a * ∑ x : F, ψ x = ∑ x : F, ψ x := by
    rw [Finset.mul_sum]
    simp_rw [← hmul]
    refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha0) _ _ (fun _ => rfl)
  have h0 : (ψ a - 1) * ∑ x : F, ψ x = 0 := by
    rw [sub_mul, one_mul, hsum, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ha1)

lemma jacobi_norm_sq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ψ η : F → ℂ)
    (hψ0 : ψ 0 = 0) (hη0 : η 0 = 0)
    (hψ1 : ψ 1 = 1) (hη1 : η 1 = 1)
    (hψmul : ∀ x y : F, ψ (x * y) = ψ x * ψ y)
    (hηmul : ∀ x y : F, η (x * y) = η x * η y)
    (hψconj : ∀ x : F, x ≠ 0 → starRingEnd ℂ (ψ x) = ψ x⁻¹)
    (hηconj : ∀ x : F, x ≠ 0 → starRingEnd ℂ (η x) = η x⁻¹)
    (hψnt : ∃ a : F, a ≠ 0 ∧ ψ a ≠ 1)
    (hηnt : ∃ a : F, a ≠ 0 ∧ η a ≠ 1)
    (hprodnt : ∃ a : F, a ≠ 0 ∧ ψ a * η a ≠ 1) :
    ‖∑ x : F, ψ x * η (1 - x)‖ ^ 2 = (Fintype.card F : ℝ) := by
  let S : Finset F := (Finset.univ.erase 0).erase 1
  have hmemS : ∀ x : F, x ∈ S ↔ x ≠ 0 ∧ x ≠ 1 := by
    intro x
    simp [S, and_comm]
  have hScard : (S.card : ℂ) = (Fintype.card F : ℂ) - 2 := by
    have h01 : (1 : F) ∈ Finset.univ.erase (0 : F) := by simp
    have hc1 : (Finset.univ.erase (0 : F)).card = Fintype.card F - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    have hc2 : S.card = Fintype.card F - 2 := by
      rw [Finset.card_erase_of_mem h01, hc1]
      omega
    have hge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    rw [hc2, Nat.cast_sub hge2]
    norm_num
  have hJ_eq : (∑ x : F, ψ x * η (1 - x)) = ∑ x ∈ S, ψ x * η (1 - x) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro x _ hx
    rw [hmemS] at hx
    by_cases hx0 : x = 0
    · simp [hx0, hψ0]
    · have hx1 : x = 1 := by tauto
      simp [hx1, hη0]
  have hsum_S : ∀ φ : F → ℂ, φ 0 = 0 → φ 1 = 1 → (∑ x : F, φ x = 0) →
      ∑ x ∈ S, φ x = -1 := by
    intro φ h0 h1 htot
    have h01 : (1 : F) ∈ Finset.univ.erase (0 : F) := by simp
    have h1' : ∑ x ∈ S, φ x + φ 1 = ∑ x ∈ Finset.univ.erase (0 : F), φ x :=
      Finset.sum_erase_add _ φ h01
    have h2' : ∑ x ∈ Finset.univ.erase (0 : F), φ x + φ 0 = ∑ x : F, φ x :=
      Finset.sum_erase_add Finset.univ φ (Finset.mem_univ 0)
    rw [h1] at h1'
    rw [h0, add_zero, htot] at h2'
    linear_combination h1' + h2'
  have hSψ : ∑ x ∈ S, ψ x = -1 :=
    hsum_S ψ hψ0 hψ1 (sum_eq_zero_of_mul_char ψ hψmul hψnt)
  have hSη : ∑ x ∈ S, η x = -1 :=
    hsum_S η hη0 hη1 (sum_eq_zero_of_mul_char η hηmul hηnt)
  have hSprod : ∑ x ∈ S, ψ x * η x = -1 :=
    hsum_S (fun x => ψ x * η x) (by simp [hψ0]) (by simp [hψ1, hη1])
      (sum_eq_zero_of_mul_char (fun x => ψ x * η x)
        (fun x y => by rw [hψmul, hηmul]; ring) hprodnt)
  -- Compute J * conj J
  let J : ℂ := ∑ x ∈ S, ψ x * η (1 - x)
  have hJmul : J * starRingEnd ℂ J =
      ∑ p ∈ S ×ˢ S, ψ (p.1 * p.2⁻¹) * η ((1 - p.1) * (1 - p.2)⁻¹) := by
    dsimp [J]
    rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl ?_
    rintro ⟨x, y⟩ hxy
    rw [Finset.mem_product, hmemS, hmemS] at hxy
    have hy0 : y ≠ 0 := hxy.2.1
    have h1y0 : 1 - y ≠ 0 := sub_ne_zero.mpr hxy.2.2.symm
    rw [map_mul, hψconj y hy0, hηconj (1 - y) h1y0, hψmul, hηmul]
    ring
  -- Split S ×ˢ S into diagonal (p.1 = p.2) and off-diagonal (p.1 ≠ p.2)
  let D : Finset (F × F) := (S ×ˢ S).filter (fun p => p.1 = p.2)
  let O : Finset (F × F) := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  have hsplit : ∑ p ∈ S ×ˢ S, ψ (p.1 * p.2⁻¹) * η ((1 - p.1) * (1 - p.2)⁻¹) =
      (∑ p ∈ D, ψ (p.1 * p.2⁻¹) * η ((1 - p.1) * (1 - p.2)⁻¹)) +
      (∑ p ∈ O, ψ (p.1 * p.2⁻¹) * η ((1 - p.1) * (1 - p.2)⁻¹)) := by
    exact (Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun p => p.1 = p.2) _).symm
  have hdiag : ∑ p ∈ D, ψ (p.1 * p.2⁻¹) * η ((1 - p.1) * (1 - p.2)⁻¹) = (S.card : ℂ) := by
    have h1 : ∀ p ∈ D, ψ (p.1 * p.2⁻¹) * η ((1 - p.1) * (1 - p.2)⁻¹) = 1 := by
      rintro ⟨x, y⟩ hp
      simp only [D, Finset.mem_filter, Finset.mem_product, hmemS] at hp
      rcases hp with ⟨⟨⟨hx0, hx1⟩, _⟩, rfl⟩
      rw [mul_inv_cancel₀ hx0, mul_inv_cancel₀ (sub_ne_zero.mpr hx1.symm), hψ1, hη1, mul_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [D, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ h
      simp only [D, Finset.mem_filter] at hp₁ hp₂
      ext
      · exact h
      · dsimp at h; rw [← hp₁.2, ← hp₂.2, h]
    · intro x hx
      refine ⟨(x, x), ?_, rfl⟩
      simp [D, hx]
  have hoff : ∑ p ∈ O, ψ (p.1 * p.2⁻¹) * η ((1 - p.1) * (1 - p.2)⁻¹) =
      ∑ q ∈ O, ψ q.1 * η q.2 := by
    refine Finset.sum_nbij (fun p => (p.1 * p.2⁻¹, (1 - p.1) * (1 - p.2)⁻¹)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      simp only [O, Finset.mem_filter, Finset.mem_product, hmemS] at hp ⊢
      rcases hp with ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hxy⟩
      have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm
      have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
      refine ⟨⟨⟨mul_ne_zero hx0 (inv_ne_zero hy0), ?_⟩,
               ⟨mul_ne_zero h1x (inv_ne_zero h1y), ?_⟩⟩, ?_⟩
      · intro h
        have hxy' : x = y := by
          have := congrArg (· * y) h
          simpa [hy0] using this
        exact hxy hxy'
      · intro h
        have : 1 - x = 1 - y := by
          have := congrArg (· * (1 - y)) h
          simpa [h1y] using this
        exact hxy (by linear_combination -this)
      · intro h
        have hcross : x * (1 - y) = (1 - x) * y := by
          have := congrArg (fun z => z * y * (1 - y)) h
          field_simp [hy0, h1y] at this
          linear_combination this
        exact hxy (by linear_combination hcross)
    · rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ h
      simp only [Finset.mem_coe, O, Finset.mem_filter, Finset.mem_product, hmemS] at hp₁ hp₂
      rcases hp₁ with ⟨⟨⟨hx₁0, hx₁1⟩, ⟨hy₁0, hy₁1⟩⟩, hxy₁⟩
      rcases hp₂ with ⟨⟨⟨hx₂0, hx₂1⟩, ⟨hy₂0, hy₂1⟩⟩, hxy₂⟩
      have h1y₁ : 1 - y₁ ≠ 0 := sub_ne_zero.mpr hy₁1.symm
      have h1y₂ : 1 - y₂ ≠ 0 := sub_ne_zero.mpr hy₂1.symm
      have ht : x₁ * y₁⁻¹ = x₂ * y₂⁻¹ := congrArg Prod.fst h
      have hs : (1 - x₁) * (1 - y₁)⁻¹ = (1 - x₂) * (1 - y₂)⁻¹ := congrArg Prod.snd h
      have hdiff1 : (1 - x₁) * (1 - y₁)⁻¹ - x₁ * y₁⁻¹ = (y₁ - x₁) * y₁⁻¹ * (1 - y₁)⁻¹ := by
        field_simp [hy₁0, h1y₁]; ring
      have hdiff2 : (1 - x₂) * (1 - y₂)⁻¹ - x₂ * y₂⁻¹ = (y₂ - x₂) * y₂⁻¹ * (1 - y₂)⁻¹ := by
        field_simp [hy₂0, h1y₂]; ring
      have hs1 : (1 - x₁) * (1 - y₁)⁻¹ - 1 = (y₁ - x₁) * (1 - y₁)⁻¹ := by
        field_simp [h1y₁]; ring
      have hs2 : (1 - x₂) * (1 - y₂)⁻¹ - 1 = (y₂ - x₂) * (1 - y₂)⁻¹ := by
        field_simp [h1y₂]; ring
      have hy_eq : y₁ = y₂ := by
        have hnum : (y₁ - x₁) * (1 - y₁)⁻¹ = (y₂ - x₂) * (1 - y₂)⁻¹ := by
          rw [← hs1, ← hs2, hs]
        have hden : (y₁ - x₁) * y₁⁻¹ * (1 - y₁)⁻¹ = (y₂ - x₂) * y₂⁻¹ * (1 - y₂)⁻¹ := by
          rw [← hdiff1, ← hdiff2, hs, ht]
        have hne1 : (y₁ - x₁) * (1 - y₁)⁻¹ ≠ 0 :=
          mul_ne_zero (sub_ne_zero.mpr hxy₁.symm) (inv_ne_zero h1y₁)
        have hinv : y₁⁻¹ = y₂⁻¹ := by
          have : ((y₁ - x₁) * (1 - y₁)⁻¹) * y₁⁻¹ = ((y₂ - x₂) * (1 - y₂)⁻¹) * y₂⁻¹ := by
            linear_combination hden
          rw [hnum] at this
          have hne2 : (y₂ - x₂) * (1 - y₂)⁻¹ ≠ 0 :=
            mul_ne_zero (sub_ne_zero.mpr hxy₂.symm) (inv_ne_zero h1y₂)
          exact mul_left_cancel₀ hne2 this
        exact inv_injective hinv
      have hx_eq : x₁ = x₂ := by
        rw [hy_eq] at ht
        exact mul_right_cancel₀ (inv_ne_zero hy₂0) ht
      exact Prod.ext hx_eq hy_eq
    · rintro ⟨t, s⟩ hts
      simp only [Finset.mem_coe, O, Finset.mem_filter, Finset.mem_product, hmemS] at hts
      rcases hts with ⟨⟨⟨ht0, ht1⟩, ⟨hs0, hs1⟩⟩, hts_ne⟩
      have hst : s - t ≠ 0 := sub_ne_zero.mpr hts_ne.symm
      have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
      let y : F := (s - 1) * (s - t)⁻¹
      let x : F := t * y
      have hy0 : y ≠ 0 := mul_ne_zero hs1' (inv_ne_zero hst)
      have h1y : 1 - y = (1 - t) * (s - t)⁻¹ := by dsimp [y]; field_simp [hst]; ring
      have h1y0 : 1 - y ≠ 0 := by rw [h1y]; exact mul_ne_zero h1t (inv_ne_zero hst)
      have hy1 : y ≠ 1 := fun h => h1y0 (by rw [h, sub_self])
      have hx0 : x ≠ 0 := mul_ne_zero ht0 hy0
      have h1x : 1 - x = s * (1 - t) * (s - t)⁻¹ := by dsimp [x, y]; field_simp [hst]; ring
      have h1x0 : 1 - x ≠ 0 := by rw [h1x]; exact mul_ne_zero (mul_ne_zero hs0 h1t) (inv_ne_zero hst)
      have hx1 : x ≠ 1 := fun h => h1x0 (by rw [h, sub_self])
      have hxy : x ≠ y := by
        intro h
        have : t * y = 1 * y := by simpa [x] using h
        exact ht1 (mul_right_cancel₀ hy0 this)
      refine ⟨(x, y), ?_, ?_⟩
      · simp only [Finset.mem_coe, O, Finset.mem_filter, Finset.mem_product, hmemS]
        exact ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hxy⟩
      · apply Prod.ext
        · dsimp [x]; field_simp [hy0]
        · dsimp; rw [h1x, h1y]; field_simp [hst, h1t]
    · intro p _
      rfl
  have hoff_val : ∑ q ∈ O, ψ q.1 * η q.2 = 2 := by
    have hsplit2 : (∑ q ∈ D, ψ q.1 * η q.2) + (∑ q ∈ O, ψ q.1 * η q.2) =
        ∑ q ∈ S ×ˢ S, ψ q.1 * η q.2 :=
      Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun p => p.1 = p.2) (fun q => ψ q.1 * η q.2)
    have htot2 : ∑ q ∈ S ×ˢ S, ψ q.1 * η q.2 = 1 := by
      rw [Finset.sum_product, ← Finset.sum_mul_sum, hSψ, hSη]
      norm_num
    have hdiag2 : ∑ q ∈ D, ψ q.1 * η q.2 = -1 := by
      have : ∑ q ∈ D, ψ q.1 * η q.2 = ∑ x ∈ S, ψ x * η x := by
        refine Finset.sum_nbij (fun q => q.1) ?_ ?_ ?_ ?_
        · intro q hq
          simp only [D, Finset.mem_filter, Finset.mem_product] at hq
          exact hq.1.1
        · rintro ⟨x₁, y₁⟩ hq₁ ⟨x₂, y₂⟩ hq₂ h
          simp only [Finset.mem_coe, D, Finset.mem_filter] at hq₁ hq₂
          ext
          · exact h
          · dsimp at h; rw [← hq₁.2, ← hq₂.2, h]
        · intro x hx
          exact ⟨(x, x), by simp [D, Finset.mem_coe.mp hx], rfl⟩
        · rintro ⟨x, y⟩ hq
          simp only [D, Finset.mem_filter] at hq
          dsimp
          rw [hq.2]
      rw [this, hSprod]
    linear_combination hsplit2 + htot2 - hdiag2
  have hJJ : J * starRingEnd ℂ J = (Fintype.card F : ℂ) := by
    rw [hJmul, hsplit, hdiag, hoff, hoff_val, hScard]
    ring
  rw [hJ_eq]
  change ‖J‖ ^ 2 = (Fintype.card F : ℝ)
  have hns : (Complex.normSq J : ℂ) = (Fintype.card F : ℂ) := by
    rw [← Complex.mul_conj, hJJ]
  have hnsR : Complex.normSq J = (Fintype.card F : ℝ) := by
    exact_mod_cast hns
  rw [← Complex.normSq_eq_norm_sq, hnsR]

lemma clause2_mod3_eq1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hq3 : Fintype.card F % 3 = 1)
    [DecidablePred fun u : F =>
      (∀ y : F, y ^ 2 ≠ -(109 : F) / 27 - 4 * u) ∧ (∀ y : F, y ^ 3 ≠ u)] :
    |((Finset.univ.filter (fun u : F =>
      (∀ y : F, y ^ 2 ≠ -(109 : F) / 27 - 4 * u) ∧ (∀ y : F, y ^ 3 ≠ u))).card : ℝ) -
      (Fintype.card F : ℝ) / 3| ≤ 3 * Real.sqrt (Fintype.card F) := by
  set q := Fintype.card F
  set R := (Finset.univ.filter (fun u : F =>
    (∀ y : F, y ^ 2 ≠ -(109 : F) / 27 - 4 * u) ∧ (∀ y : F, y ^ 3 ≠ u))).card
  have hqpos : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := F)
  have hsqrt1 : 1 ≤ Real.sqrt (q : ℝ) := by
    simpa using Real.sqrt_le_sqrt hqpos
  by_cases h109 : (109 : F) = 0
  · have h3R : 3 * R = q - 1 := clause3_char109 h2 h109
    have hR : (R : ℝ) - (q : ℝ) / 3 = -1 / 3 := by
      have hq1 : 1 ≤ q := Fintype.card_pos
      have hnat : 3 * R + 1 = q := by omega
      have hreal : (3 : ℝ) * (R : ℝ) + 1 = (q : ℝ) := by exact_mod_cast hnat
      linarith
    rw [hR]
    have : |(-1 / 3 : ℝ)| = 1 / 3 := by norm_num
    rw [this]
    linarith
  -- Now (109 : F) ≠ 0
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have h27 : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 * (3 * 3) := by norm_num
    rw [this]
    exact mul_ne_zero h3 (mul_ne_zero h3 h3)
  let c : F := -(109 : F) / 27
  have hc0 : c ≠ 0 := div_ne_zero (neg_ne_zero.mpr h109) h27
  let a : F := c / 4
  have ha0 : a ≠ 0 := div_ne_zero hc0 h4
  -- Reindex u = a * x so c - 4*u = c * (1 - x)
  have hR_x : R = (Finset.univ.filter (fun x : F =>
      (∀ y : F, y ^ 2 ≠ c * (1 - x)) ∧ (∀ y : F, y ^ 3 ≠ a * x))).card := by
    refine Finset.card_bij (fun u _ => u / a) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have h1 : c * (1 - u / a) = -(109 : F) / 27 - 4 * u := by
        dsimp [a, c]; field_simp [h4, h27, hc0, ha0]; ring
      have h2' : a * (u / a) = u := mul_div_cancel₀ u ha0
      rw [h1, h2']
      exact hu
    · intro u₁ _ u₂ _ h
      exact div_left_inj₀ ha0 |>.mp h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨a * x, ?_, mul_div_cancel_left₀ x ha0⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : -(109 : F) / 27 - 4 * (a * x) = c * (1 - x) := by
        dsimp [a, c]; field_simp [h4, h27]; ring
      rw [h1]
      exact hx
  -- Build characters η (order 2) and χ (order 3) from a generator of Fˣ
  obtain ⟨g, dlog, hord, hgdlog, hdlog_lt⟩ := exists_dlog (F := F)
  have h2dvd : 2 ∣ orderOf g := by rw [hord]; exact two_dvd_card_sub_one h2
  have h3dvd : 3 ∣ orderOf g := by rw [hord]; omega
  let η : F → ℂ := fun x => if hx : x = 0 then 0 else (-1 : ℂ) ^ dlog (Units.mk0 x hx)
  let χ : F → ℂ := fun x => if hx : x = 0 then 0 else omega3 ^ dlog (Units.mk0 x hx)
  have hη0 : η 0 = 0 := by simp [η]
  have hχ0 : χ 0 = 0 := by simp [χ]
  have hdlog_mul : ∀ u v : Fˣ, dlog (u * v) ≡ dlog u + dlog v [MOD orderOf g] := by
    intro u v
    apply pow_eq_pow_iff_modEq.mp
    rw [pow_add, hgdlog, hgdlog, hgdlog]
  have hdlog_one : dlog 1 ≡ 0 [MOD orderOf g] := by
    apply pow_eq_pow_iff_modEq.mp
    rw [hgdlog, pow_zero]
  have hdlog_g : dlog g ≡ 1 [MOD orderOf g] := by
    apply pow_eq_pow_iff_modEq.mp
    rw [hgdlog, pow_one]
  have hη1 : η 1 = 1 := by
    simp only [η, one_ne_zero, ↓reduceDIte]
    have : Units.mk0 (1 : F) one_ne_zero = 1 := Units.ext rfl
    rw [this, neg_one_pow_eq_of_mod2 (hdlog_one.of_dvd h2dvd), pow_zero]
  have hχ1 : χ 1 = 1 := by
    simp only [χ, one_ne_zero, ↓reduceDIte]
    have : Units.mk0 (1 : F) one_ne_zero = 1 := Units.ext rfl
    rw [this, omega3_pow_eq_of_mod3 (hdlog_one.of_dvd h3dvd), pow_zero]
  have hηmul : ∀ x y : F, η (x * y) = η x * η y := by
    intro x y
    by_cases hx : x = 0
    · simp [hx, hη0]
    by_cases hy : y = 0
    · simp [hy, hη0]
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    simp only [η, hx, hy, hxy, ↓reduceDIte]
    have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := Units.ext rfl
    rw [hu, neg_one_pow_eq_of_mod2 ((hdlog_mul _ _).of_dvd h2dvd), pow_add]
  have hχmul : ∀ x y : F, χ (x * y) = χ x * χ y := by
    intro x y
    by_cases hx : x = 0
    · simp [hx, hχ0]
    by_cases hy : y = 0
    · simp [hy, hχ0]
    have hxy : x * y ≠ 0 := mul_ne_zero hx hy
    simp only [χ, hx, hy, hxy, ↓reduceDIte]
    have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := Units.ext rfl
    rw [hu, omega3_pow_eq_of_mod3 ((hdlog_mul _ _).of_dvd h3dvd), pow_add]
  have hηconj : ∀ x : F, x ≠ 0 → starRingEnd ℂ (η x) = η x⁻¹ := by
    intro x hx
    have hmul1 : η x * η x⁻¹ = 1 := by rw [← hηmul, mul_inv_cancel₀ hx, hη1]
    have hself : η x * η x = 1 := by
      simp only [η, hx, ↓reduceDIte]
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hreal : starRingEnd ℂ (η x) = η x := by
      simp only [η, hx, ↓reduceDIte, map_pow, map_neg, map_one]
    rw [hreal]
    have : η x * η x = η x * η x⁻¹ := by rw [hself, hmul1]
    have hne : η x ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hself
      exact zero_ne_one hself
    exact mul_left_cancel₀ hne this
  have hχconj : ∀ x : F, x ≠ 0 → starRingEnd ℂ (χ x) = χ x⁻¹ := by
    intro x hx
    have hmul1 : χ x * χ x⁻¹ = 1 := by rw [← hχmul, mul_inv_cancel₀ hx, hχ1]
    have hconj_eq : starRingEnd ℂ (χ x) = (χ x) ^ 2 := by
      simp only [χ, hx, ↓reduceDIte, map_pow, conj_omega3, ← pow_mul, mul_comm 2]
    have hcube1 : χ x * (χ x) ^ 2 = 1 := by
      simp only [χ, hx, ↓reduceDIte]
      rw [← pow_succ', ← pow_mul, mul_comm, pow_mul, omega3_cube, one_pow]
    rw [hconj_eq]
    have hne : χ x ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hcube1
      exact zero_ne_one hcube1
    exact mul_left_cancel₀ hne (by rw [hcube1, hmul1])
  have hηg : η (g : F) = -1 := by
    simp only [η, g.ne_zero, ↓reduceDIte]
    have : Units.mk0 (g : F) g.ne_zero = g := Units.ext rfl
    rw [this, neg_one_pow_eq_of_mod2 (hdlog_g.of_dvd h2dvd), pow_one]
  have hχg : χ (g : F) = omega3 := by
    simp only [χ, g.ne_zero, ↓reduceDIte]
    have : Units.mk0 (g : F) g.ne_zero = g := Units.ext rfl
    rw [this, omega3_pow_eq_of_mod3 (hdlog_g.of_dvd h3dvd), pow_one]
  have hηnorm : ∀ x : F, x ≠ 0 → ‖η x‖ = 1 := by
    intro x hx
    simp only [η, hx, ↓reduceDIte, norm_pow, norm_neg, norm_one, one_pow]
  have hχnorm : ∀ x : F, x ≠ 0 → ‖χ x‖ = 1 := by
    intro x hx
    simp only [χ, hx, ↓reduceDIte, norm_pow, norm_omega3, one_pow]
  -- Indicator formulas for non-zero inputs
  have hη_ind : ∀ w : F, w ≠ 0 →
      (1 - η w : ℂ) = if (∀ y : F, y ^ 2 ≠ w) then 2 else 0 := by
    intro w hw
    have hiff : (∃ y : F, y ^ 2 = w) ↔ 2 ∣ dlog (Units.mk0 w hw) := by
      constructor
      · rintro ⟨y, hy⟩
        have hy0 : y ≠ 0 := by
          intro h0; rw [h0, zero_pow (by norm_num)] at hy; exact hw hy.symm
        let u := Units.mk0 y hy0
        have hpow : g ^ (2 * dlog u) = g ^ dlog (Units.mk0 w hw) := by
          apply Units.ext
          rw [pow_mul', hgdlog, hgdlog]
          simpa [u] using hy
        have hmod : 2 * dlog u ≡ dlog (Units.mk0 w hw) [MOD 2] :=
          (pow_eq_pow_iff_modEq.mp hpow).of_dvd h2dvd
        exact Nat.dvd_iff_mod_eq_zero.mpr (by
          have := hmod.symm
          change dlog (Units.mk0 w hw) % 2 = (2 * dlog u) % 2 at this
          omega)
      · rintro ⟨j, hj⟩
        refine ⟨((g ^ j : Fˣ) : F), ?_⟩
        have : (g ^ j) ^ 2 = Units.mk0 w hw := by
          rw [← pow_mul, mul_comm, ← hj, hgdlog]
        simpa using congrArg Units.val this
    split_ifs with hnsq
    · have hndvd : ¬ 2 ∣ dlog (Units.mk0 w hw) := fun hd => by
        obtain ⟨y, hy⟩ := hiff.mpr hd
        exact hnsq y hy
      have hmod1 : dlog (Units.mk0 w hw) ≡ 1 [MOD 2] := by
        change dlog (Units.mk0 w hw) % 2 = 1 % 2
        omega
      simp only [η, hw, ↓reduceDIte]
      rw [neg_one_pow_eq_of_mod2 hmod1]
      norm_num
    · push Not at hnsq
      have hdvd : 2 ∣ dlog (Units.mk0 w hw) := hiff.mp hnsq
      have hmod0 : dlog (Units.mk0 w hw) ≡ 0 [MOD 2] := by
        change dlog (Units.mk0 w hw) % 2 = 0 % 2
        omega
      simp only [η, hw, ↓reduceDIte]
      rw [neg_one_pow_eq_of_mod2 hmod0]
      norm_num
  have hχ_ind : ∀ w : F, w ≠ 0 →
      (2 - χ w - (χ w) ^ 2 : ℂ) = if (∀ y : F, y ^ 3 ≠ w) then 3 else 0 := by
    intro w hw
    have hiff : (∃ y : F, y ^ 3 = w) ↔ 3 ∣ dlog (Units.mk0 w hw) := by
      constructor
      · rintro ⟨y, hy⟩
        have hy0 : y ≠ 0 := by
          intro h0; rw [h0, zero_pow (by norm_num)] at hy; exact hw hy.symm
        let u := Units.mk0 y hy0
        have hpow : g ^ (3 * dlog u) = g ^ dlog (Units.mk0 w hw) := by
          apply Units.ext
          rw [pow_mul', hgdlog, hgdlog]
          simpa [u] using hy
        have hmod : 3 * dlog u ≡ dlog (Units.mk0 w hw) [MOD 3] :=
          (pow_eq_pow_iff_modEq.mp hpow).of_dvd h3dvd
        exact Nat.dvd_iff_mod_eq_zero.mpr (by
          have := hmod.symm
          change dlog (Units.mk0 w hw) % 3 = (3 * dlog u) % 3 at this
          omega)
      · rintro ⟨j, hj⟩
        refine ⟨((g ^ j : Fˣ) : F), ?_⟩
        have : (g ^ j) ^ 3 = Units.mk0 w hw := by
          rw [← pow_mul, mul_comm, ← hj, hgdlog]
        simpa using congrArg Units.val this
    split_ifs with hncube
    · have hndvd : ¬ 3 ∣ dlog (Units.mk0 w hw) := fun hd => by
        obtain ⟨y, hy⟩ := hiff.mpr hd
        exact hncube y hy
      have hcases : dlog (Units.mk0 w hw) % 3 = 1 ∨ dlog (Units.mk0 w hw) % 3 = 2 := by omega
      simp only [χ, hw, ↓reduceDIte]
      rcases hcases with hm1 | hm2
      · rw [omega3_pow_eq_of_mod3 (show dlog (Units.mk0 w hw) ≡ 1 [MOD 3] from hm1), pow_one]
        linear_combination -one_add_omega3_add_sq
      · rw [omega3_pow_eq_of_mod3 (show dlog (Units.mk0 w hw) ≡ 2 [MOD 3] from hm2)]
        have h4w : (omega3 ^ 2) ^ 2 = omega3 := by
          calc (omega3 ^ 2) ^ 2 = omega3 ^ 3 * omega3 := by ring
          _ = omega3 := by rw [omega3_cube, one_mul]
        rw [h4w]
        linear_combination -one_add_omega3_add_sq
    · push Not at hncube
      have hdvd : 3 ∣ dlog (Units.mk0 w hw) := hiff.mp hncube
      have hmod0 : dlog (Units.mk0 w hw) ≡ 0 [MOD 3] := by
        change dlog (Units.mk0 w hw) % 3 = 0 % 3
        omega
      simp only [χ, hw, ↓reduceDIte]
      rw [omega3_pow_eq_of_mod3 hmod0]
      norm_num
  -- Main sum T(x) = (1 - η (c * (1 - x))) * (2 - χ (a * x) - (χ (a * x))^2)
  let T : F → ℂ := fun x => (1 - η (c * (1 - x))) * (2 - χ (a * x) - (χ (a * x)) ^ 2)
  have hT_sum_eq : ∑ x : F, T x = 6 * (R : ℂ) + T 0 + T 1 := by
    let S : Finset F := (Finset.univ.erase 0).erase 1
    have h01 : (1 : F) ∈ Finset.univ.erase (0 : F) := by simp
    have hsplit : ∑ x : F, T x = (∑ x ∈ S, T x) + T 1 + T 0 := by
      have h1 := Finset.sum_erase_add (Finset.univ.erase (0 : F)) T h01
      have h2' := Finset.sum_erase_add Finset.univ T (Finset.mem_univ (0 : F))
      linear_combination -h1 - h2'
    have hS_eq : ∑ x ∈ S, T x = 6 * (R : ℂ) := by
      have hT_on_S : ∀ x ∈ S, T x =
          if ((∀ y : F, y ^ 2 ≠ c * (1 - x)) ∧ (∀ y : F, y ^ 3 ≠ a * x)) then (6 : ℂ) else 0 := by
        intro x hx
        simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hx
        have hax : a * x ≠ 0 := mul_ne_zero ha0 hx.2
        have hc1x : c * (1 - x) ≠ 0 := mul_ne_zero hc0 (sub_ne_zero.mpr (Ne.symm hx.1))
        dsimp [T]
        rw [hη_ind _ hc1x, hχ_ind _ hax]
        by_cases h1 : ∀ y : F, y ^ 2 ≠ c * (1 - x) <;>
          by_cases h2' : ∀ y : F, y ^ 3 ≠ a * x <;>
          simp [h1, h2']
        norm_num
      rw [Finset.sum_congr rfl hT_on_S, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      rw [hR_x]
      congr 1
      apply congrArg Finset.card
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · exact fun h => h.2
      · intro hx
        refine ⟨⟨?_, ?_⟩, hx⟩
        · intro h1
          exact hx.1 0 (by simp [h1])
        · intro h0
          exact hx.2 0 (by simp [h0])
    rw [hsplit, hS_eq]
    ring
  -- Expand ∑ x, T x into 2*q + η c * χ a * J₁ + η c * (χ a)^2 * J₂
  let J₁ : ℂ := ∑ x : F, χ x * η (1 - x)
  let J₂ : ℂ := ∑ x : F, (χ x) ^ 2 * η (1 - x)
  have hT_expand : ∑ x : F, T x =
      2 * (q : ℂ) + η c * χ a * J₁ + η c * (χ a) ^ 2 * J₂ := by
    have hterm : ∀ x : F, T x =
        2 - χ a * χ x - (χ a) ^ 2 * (χ x) ^ 2 - 2 * η c * η (1 - x) +
        η c * χ a * (χ x * η (1 - x)) + η c * (χ a) ^ 2 * ((χ x) ^ 2 * η (1 - x)) := by
      intro x
      dsimp [T]
      rw [hηmul c (1 - x), hχmul a x]
      ring
    simp_rw [hterm]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum_const : ∑ _x : F, (2 : ℂ) = 2 * (q : ℂ) := by
      simp [q, mul_comm]
    have hsum_χ : ∑ x : F, χ x = 0 :=
      sum_eq_zero_of_mul_char χ hχmul ⟨g, g.ne_zero, by rw [hχg]; exact omega3_ne_one⟩
    have hsum_χ2 : ∑ x : F, (χ x) ^ 2 = 0 :=
      sum_eq_zero_of_mul_char (fun x => (χ x) ^ 2)
        (fun x y => by rw [hχmul, mul_pow])
        ⟨g, g.ne_zero, by rw [hχg]; exact omega3_sq_ne_one⟩
    have hsum_η1 : ∑ x : F, η (1 - x) = 0 := by
      have hbij : ∑ x : F, η (1 - x) = ∑ y : F, η y :=
        Fintype.sum_equiv (Equiv.subLeft (1 : F)) _ _ (fun _ => rfl)
      rw [hbij]
      exact sum_eq_zero_of_mul_char η hηmul ⟨g, g.ne_zero, by rw [hηg]; norm_num⟩
    rw [hsum_const, hsum_χ, hsum_χ2, hsum_η1]
    dsimp [J₁, J₂]
    ring
  -- Bounds on J₁ and J₂ via jacobi_norm_sq
  have hJ₁_norm : ‖J₁‖ = Real.sqrt (q : ℝ) := by
    have hsq : ‖J₁‖ ^ 2 = (q : ℝ) :=
      jacobi_norm_sq χ η hχ0 hη0 hχ1 hη1 hχmul hηmul hχconj hηconj
        ⟨g, g.ne_zero, by rw [hχg]; exact omega3_ne_one⟩
        ⟨g, g.ne_zero, by rw [hηg]; norm_num⟩
        ⟨g, g.ne_zero, by rw [hχg, hηg]; simpa using neg_omega3_ne_one⟩
    rw [← hsq, Real.sqrt_sq (norm_nonneg J₁)]
  have hJ₂_norm : ‖J₂‖ = Real.sqrt (q : ℝ) := by
    have hsq : ‖J₂‖ ^ 2 = (q : ℝ) :=
      jacobi_norm_sq (fun x => (χ x) ^ 2) η
        (by simp [hχ0]) hη0 (by simp [hχ1]) hη1
        (fun x y => by rw [hχmul, mul_pow]) hηmul
        (fun x hx => by rw [map_pow, hχconj x hx]) hηconj
        ⟨g, g.ne_zero, by rw [hχg]; exact omega3_sq_ne_one⟩
        ⟨g, g.ne_zero, by rw [hηg]; norm_num⟩
        ⟨g, g.ne_zero, by rw [hχg, hηg]; simpa using neg_omega3_sq_ne_one⟩
    rw [← hsq, Real.sqrt_sq (norm_nonneg J₂)]
  -- Bounds on T 0 and T 1
  have hT0_norm : ‖T 0‖ ≤ 4 := by
    dsimp [T]
    simp only [mul_zero, sub_zero, mul_one, hχ0, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sub_zero]
    calc ‖(1 - η c) * (2 : ℂ)‖ = ‖1 - η c‖ * ‖(2 : ℂ)‖ := norm_mul _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖η c‖) * 2 := by
        have h2c : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2c]
        gcongr
        exact norm_sub_le 1 (η c)
      _ = 4 := by rw [norm_one, hηnorm c hc0]; norm_num
  have hT1_norm : ‖T 1‖ ≤ 4 := by
    dsimp [T]
    simp only [sub_self, mul_zero, mul_one, hη0, sub_zero, one_mul]
    calc ‖(2 : ℂ) - χ a - (χ a) ^ 2‖
        ≤ ‖(2 : ℂ) - χ a‖ + ‖(χ a) ^ 2‖ := norm_sub_le _ _
      _ ≤ (‖(2 : ℂ)‖ + ‖χ a‖) + ‖χ a‖ ^ 2 := by
        rw [norm_pow]
        gcongr
        exact norm_sub_le _ _
      _ = 4 := by
        have h2c : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2c, hχnorm a ha0]
        norm_num
  -- Combine into the final inequality
  have hdiff_eq : (6 : ℂ) * ((R : ℝ) - (q : ℝ) / 3 : ℝ) =
      η c * χ a * J₁ + η c * (χ a) ^ 2 * J₂ - T 0 - T 1 := by
    have h6eq : 6 * (R : ℂ) - 2 * (q : ℂ) =
        η c * χ a * J₁ + η c * (χ a) ^ 2 * J₂ - T 0 - T 1 := by
      linear_combination hT_expand - hT_sum_eq
    push_cast
    linear_combination h6eq
  have hnorm_bound : 6 * |(R : ℝ) - (q : ℝ) / 3| ≤ 2 * Real.sqrt (q : ℝ) + 8 := by
    have hL : ‖(6 : ℂ) * ((R : ℝ) - (q : ℝ) / 3 : ℝ)‖ = 6 * |(R : ℝ) - (q : ℝ) / 3| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    rw [← hL, hdiff_eq]
    calc ‖η c * χ a * J₁ + η c * (χ a) ^ 2 * J₂ - T 0 - T 1‖
        ≤ ‖η c * χ a * J₁ + η c * (χ a) ^ 2 * J₂ - T 0‖ + ‖T 1‖ := norm_sub_le _ _
      _ ≤ (‖η c * χ a * J₁ + η c * (χ a) ^ 2 * J₂‖ + ‖T 0‖) + ‖T 1‖ := by
        gcongr
        exact norm_sub_le _ _
      _ ≤ (‖η c * χ a * J₁‖ + ‖η c * (χ a) ^ 2 * J₂‖) + ‖T 0‖ + ‖T 1‖ := by
        gcongr
        exact norm_add_le _ _
      _ = Real.sqrt (q : ℝ) + Real.sqrt (q : ℝ) + ‖T 0‖ + ‖T 1‖ := by
        rw [norm_mul, norm_mul, hηnorm c hc0, hχnorm a ha0, hJ₁_norm]
        rw [norm_mul, norm_mul, norm_pow, hηnorm c hc0, hχnorm a ha0, hJ₂_norm]
        ring
      _ ≤ 2 * Real.sqrt (q : ℝ) + 8 := by linarith
  linarith

end JacobiSums

end BlueFfCubicExceptionalSlopeProof

theorem Conjectures.Goldbach.BlueFfCubicExceptionalSlope :
    (by
  classical
  exact
    ∀ (F : Type) [Field F] [Fintype F], (2:F) ≠ 0 → (3:F) ≠ 0 →
    let q := Fintype.card F
    let R := (Finset.univ.filter (fun b : F => let g := (Polynomial.X : Polynomial F)^2-Polynomial.C (1/3:F)*Polynomial.X+Polynomial.C b; Irreducible g ∧ Irreducible ((Polynomial.X : Polynomial F)^3+1-g))).card
    (q % 3 = 2 → R = 0) ∧ (q % 3 = 1 → |(R:ℝ)-(q:ℝ)/3| ≤ 3*Real.sqrt q) ∧ ((109:F)=0 → 3*R=q-1)) := by
  classical
  intro F _ _ h2 h3
  dsimp only
  have hR := BlueFfCubicExceptionalSlopeProof.count_eq_u h2 h3
  refine ⟨?_, ?_, ?_⟩
  · intro hq3
    rw [hR]
    exact BlueFfCubicExceptionalSlopeProof.clause1_zero hq3
  · intro hq3
    rw [hR]
    exact BlueFfCubicExceptionalSlopeProof.clause2_mod3_eq1 h2 h3 hq3
  · intro h109
    rw [hR]
    exact BlueFfCubicExceptionalSlopeProof.clause3_char109 h2 h109
