import Mathlib

namespace HayesPolyGoldbach

private lemma isPrimitive_of_isUnit_coeff {f : Polynomial ℤ} {k : ℕ}
    (hu : IsUnit (f.coeff k)) : f.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
  exact isUnit_of_dvd_unit (hr k) hu

private lemma isPrimitive_of_coprime_coeffs {f : Polynomial ℤ} {i j : ℕ}
    (hcop : IsCoprime (f.coeff i) (f.coeff j)) : f.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
  obtain ⟨u, v, huv⟩ := hcop
  have h1 : r ∣ 1 := by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right (hr i) u) (dvd_mul_of_dvd_right (hr j) v)
  exact isUnit_of_dvd_one h1

private lemma irreducible_eisenstein_int {f : Polynomial ℤ} {p : ℕ} (hp : p.Prime)
    (hdeg : 1 ≤ f.natDegree)
    (hlead : ¬ (p : ℤ) ∣ f.leadingCoeff)
    (hmid : ∀ k < f.natDegree, (p : ℤ) ∣ f.coeff k)
    (hconst : ¬ (p : ℤ) ^ 2 ∣ f.coeff 0)
    (hprim : f.IsPrimitive) : Irreducible f := by
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hP : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  apply Polynomial.irreducible_of_eisenstein_criterion hP
  · rwa [Ideal.mem_span_singleton]
  · intro k hk
    rw [Ideal.mem_span_singleton]
    have hk' : k < f.natDegree := by
      rw [Polynomial.degree_eq_natDegree hf0] at hk
      exact_mod_cast hk
    exact hmid k hk'
  · rw [Polynomial.degree_eq_natDegree hf0]
    exact_mod_cast (show 0 < f.natDegree by omega)
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact hconst
  · exact hprim

private lemma exists_eisenstein_split (a₀ bn : ℤ) (hbn : bn ≠ 0)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpM : bn.natAbs < p) (hpq : p < q) :
    ∃ b₀ c₀ : ℤ, b₀ + c₀ = a₀ ∧
      (p : ℤ) ∣ b₀ ∧ ¬ (p : ℤ) ^ 2 ∣ b₀ ∧
      (q : ℤ) ∣ c₀ ∧ ¬ (q : ℤ) ^ 2 ∣ c₀ ∧
      IsCoprime b₀ bn := by
  let M : ℤ := bn
  have hp_not_dvd_M : ¬ (p : ℤ) ∣ M := by
    intro hd
    have hdnat : p ∣ bn.natAbs := Int.natCast_dvd.mp hd
    have hpos : 0 < bn.natAbs := Int.natAbs_pos.mpr hbn
    have hle : p ≤ bn.natAbs := Nat.le_of_dvd hpos hdnat
    omega
  have hq_not_dvd_M : ¬ (q : ℤ) ∣ M := by
    intro hd
    have hdnat : q ∣ bn.natAbs := Int.natCast_dvd.mp hd
    have hpos : 0 < bn.natAbs := Int.natAbs_pos.mpr hbn
    have hle : q ≤ bn.natAbs := Nat.le_of_dvd hpos hdnat
    omega
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hq_int : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hcop_p_M : IsCoprime (p : ℤ) M :=
    (hp_int.irreducible.coprime_iff_not_dvd).mpr hp_not_dvd_M
  have hcop_q_M : IsCoprime (q : ℤ) M :=
    (hq_int.irreducible.coprime_iff_not_dvd).mpr hq_not_dvd_M
  have hcop_p_q : IsCoprime (p : ℤ) (q : ℤ) := by
    apply (hp_int.irreducible.coprime_iff_not_dvd).mpr
    intro hd
    have hdnat : p ∣ q := Int.natCast_dvd_natCast.mp hd
    rcases hq.eq_one_or_self_of_dvd p hdnat with h1 | h2
    · exact hp.ne_one h1
    · omega
  have hcop_p_q2 : IsCoprime (p : ℤ) ((q : ℤ) ^ 2) := hcop_p_q.pow_right
  have hcop_pM_q2 : IsCoprime ((p : ℤ) * M) ((q : ℤ) ^ 2) :=
    (hcop_p_q.mul_left hcop_q_M.symm).pow_right
  obtain ⟨r, s, hrs⟩ := hcop_p_M
  -- r * p + s * M = 1
  let x₁ : ℤ := r * (1 - s * M) + s * M
  have hx1_mod_p : (p : ℤ) ∣ x₁ - 1 := by
    refine ⟨r * (r - 1), ?_⟩
    dsimp only [x₁]
    linear_combination -(r - 1) * hrs
  have hx1_mod_M : M ∣ (p : ℤ) * x₁ - 1 := by
    refine ⟨s ^ 2 * M - 2 * s + (p : ℤ) * s, ?_⟩
    dsimp only [x₁]
    linear_combination (1 - s * M) * hrs
  obtain ⟨up, vp, huvp⟩ := hcop_p_q2
  -- up * p + vp * q^2 = 1
  let x₂ : ℤ := up * (a₀ - (q : ℤ))
  have hx2_mod_q2 : (q : ℤ) ^ 2 ∣ (p : ℤ) * x₂ - (a₀ - (q : ℤ)) := by
    refine ⟨-vp * (a₀ - (q : ℤ)), ?_⟩
    dsimp only [x₂]
    linear_combination (a₀ - (q : ℤ)) * huvp
  obtain ⟨U, V, hUV⟩ := hcop_pM_q2
  -- U * (p * M) + V * q^2 = 1
  let x : ℤ := x₁ * (V * (q : ℤ) ^ 2) + x₂ * (U * ((p : ℤ) * M))
  have hx_sub_x1 : (p : ℤ) * M ∣ x - x₁ := by
    refine ⟨(x₂ - x₁) * U, ?_⟩
    dsimp only [x]
    linear_combination x₁ * hUV
  have hx_sub_x2 : (q : ℤ) ^ 2 ∣ x - x₂ := by
    refine ⟨(x₁ - x₂) * V, ?_⟩
    dsimp only [x]
    linear_combination x₂ * hUV
  let b₀ : ℤ := (p : ℤ) * x
  let c₀ : ℤ := a₀ - b₀
  refine ⟨b₀, c₀, by dsimp only [c₀]; ring, ⟨x, rfl⟩, ?_, ?_, ?_, ?_⟩
  · -- ¬ p^2 ∣ b₀
    intro hd
    have hpx : (p : ℤ) ∣ x := by
      rcases hd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
      apply mul_left_cancel₀ hp0
      dsimp only [b₀] at ht
      linarith
    have h1 : (p : ℤ) ∣ x - 1 := by
      have hp_sub : (p : ℤ) ∣ x - x₁ := dvd_trans (dvd_mul_right (p : ℤ) M) hx_sub_x1
      have hadd := dvd_add hp_sub hx1_mod_p
      simpa using hadd
    have hp1 : (p : ℤ) ∣ 1 := by
      have hsub := dvd_sub hpx h1
      simpa using hsub
    have hle : p ≤ 1 := Nat.le_of_dvd one_pos (Int.natCast_dvd_natCast.mp hp1)
    have hp2 : 2 ≤ p := hp.two_le
    omega
  · -- q ∣ c₀
    have hq2_c : (q : ℤ) ^ 2 ∣ c₀ - (q : ℤ) := by
      have h1 : (q : ℤ) ^ 2 ∣ (p : ℤ) * (x - x₂) := dvd_mul_of_dvd_right hx_sub_x2 (p : ℤ)
      have h2 := dvd_add h1 hx2_mod_q2
      have h3 : -((p : ℤ) * (x - x₂) + ((p : ℤ) * x₂ - (a₀ - (q : ℤ)))) = c₀ - (q : ℤ) := by
        dsimp only [c₀, b₀]; ring
      rw [← h3]
      exact h2.neg_right
    have hq_c : (q : ℤ) ∣ c₀ - (q : ℤ) := dvd_trans ⟨(q : ℤ), by ring⟩ hq2_c
    have hadd := dvd_add hq_c (dvd_refl (q : ℤ))
    simpa using hadd
  · -- ¬ q^2 ∣ c₀
    intro hd
    have hq2_c : (q : ℤ) ^ 2 ∣ c₀ - (q : ℤ) := by
      have h1 : (q : ℤ) ^ 2 ∣ (p : ℤ) * (x - x₂) := dvd_mul_of_dvd_right hx_sub_x2 (p : ℤ)
      have h2 := dvd_add h1 hx2_mod_q2
      have h3 : -((p : ℤ) * (x - x₂) + ((p : ℤ) * x₂ - (a₀ - (q : ℤ)))) = c₀ - (q : ℤ) := by
        dsimp only [c₀, b₀]; ring
      rw [← h3]
      exact h2.neg_right
    have hq2_q : (q : ℤ) ^ 2 ∣ (q : ℤ) := by
      have hsub := dvd_sub hd hq2_c
      simpa using hsub
    have hq2_q_nat : q ^ 2 ∣ q := by
      have : ((q ^ 2 : ℕ) : ℤ) ∣ (q : ℤ) := by simpa using hq2_q
      exact Int.natCast_dvd_natCast.mp this
    have hle : q ^ 2 ≤ q := Nat.le_of_dvd hq.pos hq2_q_nat
    have hq2 : 2 ≤ q := hq.two_le
    nlinarith
  · -- IsCoprime b₀ bn
    have hM_b0 : M ∣ b₀ - 1 := by
      have hM_sub : M ∣ (p : ℤ) * (x - x₁) :=
        dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left M (p : ℤ)) hx_sub_x1) (p : ℤ)
      have hadd := dvd_add hM_sub hx1_mod_M
      have heq : (p : ℤ) * (x - x₁) + ((p : ℤ) * x₁ - 1) = b₀ - 1 := by
        dsimp only [b₀]; ring
      rwa [heq] at hadd
    obtain ⟨t, ht⟩ := hM_b0
    refine ⟨1, -t, ?_⟩
    dsimp only [M] at ht
    linarith

end HayesPolyGoldbach

theorem Conjectures.Goldbach.PolyIntTwoIrreducibles : (by
    classical
    exact ∀ f : Polynomial ℤ, 1 ≤ f.degree →
      ∃ g h : Polynomial ℤ, Irreducible g ∧ Irreducible h ∧
        g.degree = f.degree ∧ h.degree = f.degree ∧ f = g + h) := by
  intro f hdeg
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.degree_zero] at hdeg
    exact absurd hdeg (by decide)
  let n : ℕ := f.natDegree
  have hn : 1 ≤ n := by
    rw [Polynomial.degree_eq_natDegree hf0] at hdeg
    exact_mod_cast hdeg
  let an : ℤ := f.leadingCoeff
  have han : an ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  let bn : ℤ := if an = 1 then 2 else an - 1
  let cn : ℤ := if an = 1 then -1 else 1
  have hbn_cn : bn + cn = an := by
    dsimp only [bn, cn]
    split_ifs with h1 <;> omega
  have hbn_ne : bn ≠ 0 := by
    dsimp only [bn]
    split_ifs with h1 <;> omega
  have hcn_unit : IsUnit cn := by
    dsimp only [cn]
    split_ifs
    · exact IsUnit.neg isUnit_one
    · exact isUnit_one
  have hcn_ne : cn ≠ 0 := hcn_unit.ne_zero
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (bn.natAbs + 1)
  have hpM : bn.natAbs < p := by omega
  obtain ⟨q, hq_ge, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have hpq : p < q := by omega
  have hcop_pq : IsCoprime (p : ℤ) (q : ℤ) := by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    apply (hp_int.irreducible.coprime_iff_not_dvd).mpr
    intro hd
    have hdnat : p ∣ q := Int.natCast_dvd_natCast.mp hd
    rcases hq.eq_one_or_self_of_dvd p hdnat with h1 | h2
    · exact hp.ne_one h1
    · omega
  obtain ⟨u, v, huv⟩ := hcop_pq
  obtain ⟨b₀, c₀, hb0c0, hpb0, hp2b0, hqc0, hq2c0, hcop_b0_bn⟩ :=
    HayesPolyGoldbach.exists_eisenstein_split (f.coeff 0) bn hbn_ne hp hq hpM hpq
  let b : ℕ → ℤ := fun k =>
    if k = 0 then b₀
    else if k = n then bn
    else if k < n then (p : ℤ) * u * f.coeff k
    else 0
  let c : ℕ → ℤ := fun k =>
    if k = 0 then c₀
    else if k = n then cn
    else if k < n then (q : ℤ) * v * f.coeff k
    else 0
  let g : Polynomial ℤ := ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (b k)
  let h : Polynomial ℤ := ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (c k)
  have hg_coeff : ∀ k : ℕ, g.coeff k = b k := by
    intro k
    dsimp only [g]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    by_cases hkn : k ≤ n
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [Polynomial.coeff_monomial, hj]
      · intro hk'; exact absurd (Finset.mem_range.mpr (by omega)) hk'
    · rw [Finset.sum_eq_zero]
      · dsimp only [b]
        have h1 : k ≠ 0 := by omega
        have h2 : k ≠ n := by omega
        have h3 : ¬ k < n := by omega
        simp [h1, h2, h3]
      · intro j hj
        have hjlt : j < n + 1 := Finset.mem_range.mp hj
        have hne : j ≠ k := by omega
        simp [Polynomial.coeff_monomial, hne]
  have hh_coeff : ∀ k : ℕ, h.coeff k = c k := by
    intro k
    dsimp only [h]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    by_cases hkn : k ≤ n
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [Polynomial.coeff_monomial, hj]
      · intro hk'; exact absurd (Finset.mem_range.mpr (by omega)) hk'
    · rw [Finset.sum_eq_zero]
      · dsimp only [c]
        have h1 : k ≠ 0 := by omega
        have h2 : k ≠ n := by omega
        have h3 : ¬ k < n := by omega
        simp [h1, h2, h3]
      · intro j hj
        have hjlt : j < n + 1 := Finset.mem_range.mp hj
        have hne : j ≠ k := by omega
        simp [Polynomial.coeff_monomial, hne]
  have hg_natDeg : g.natDegree = n := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hg_coeff]
      dsimp only [b]
      have h1 : k ≠ 0 := by omega
      have h2 : k ≠ n := by omega
      have h3 : ¬ k < n := by omega
      simp [h1, h2, h3]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hg_coeff]
      dsimp only [b]
      have hne0 : n ≠ 0 := by omega
      simp [hne0, hbn_ne]
  have hh_natDeg : h.natDegree = n := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [hh_coeff]
      dsimp only [c]
      have h1 : k ≠ 0 := by omega
      have h2 : k ≠ n := by omega
      have h3 : ¬ k < n := by omega
      simp [h1, h2, h3]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hh_coeff]
      dsimp only [c]
      have hne0 : n ≠ 0 := by omega
      simp [hne0, hcn_ne]
  have hg0 : g ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hg_natDeg; omega
  have hh0 : h ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hh_natDeg; omega
  have hg_lead : g.leadingCoeff = bn := by
    rw [Polynomial.leadingCoeff, hg_natDeg, hg_coeff]
    dsimp only [b]
    have hne0 : n ≠ 0 := by omega
    simp [hne0]
  have hh_lead : h.leadingCoeff = cn := by
    rw [Polynomial.leadingCoeff, hh_natDeg, hh_coeff]
    dsimp only [c]
    have hne0 : n ≠ 0 := by omega
    simp [hne0]
  have hg_irr : Irreducible g := by
    apply HayesPolyGoldbach.irreducible_eisenstein_int hp (by omega)
    · rw [hg_lead]
      intro hd
      have hdnat : p ∣ bn.natAbs := Int.natCast_dvd.mp hd
      have hle : p ≤ bn.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hbn_ne) hdnat
      omega
    · intro k hk
      rw [hg_natDeg] at hk
      rw [hg_coeff]
      dsimp only [b]
      by_cases hk0 : k = 0
      · simp [hk0, hpb0]
      · have hkn : k ≠ n := by omega
        simp only [hk0, ite_false, hkn, hk, ite_true]
        exact ⟨u * f.coeff k, by ring⟩
    · rw [hg_coeff]
      dsimp only [b]
      simpa using hp2b0
    · apply HayesPolyGoldbach.isPrimitive_of_coprime_coeffs (i := 0) (j := n)
      rw [hg_coeff 0, hg_coeff n]
      dsimp only [b]
      have hne0 : n ≠ 0 := by omega
      simpa [hne0] using hcop_b0_bn
  have hh_irr : Irreducible h := by
    apply HayesPolyGoldbach.irreducible_eisenstein_int hq (by omega)
    · rw [hh_lead]
      intro hd
      have hq_unit : IsUnit (q : ℤ) := isUnit_of_dvd_unit hd hcn_unit
      have hq1 : (q : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hq_unit
      simp only [Int.natAbs_natCast] at hq1
      exact hq.ne_one hq1
    · intro k hk
      rw [hh_natDeg] at hk
      rw [hh_coeff]
      dsimp only [c]
      by_cases hk0 : k = 0
      · simp [hk0, hqc0]
      · have hkn : k ≠ n := by omega
        simp only [hk0, ite_false, hkn, hk, ite_true]
        exact ⟨v * f.coeff k, by ring⟩
    · rw [hh_coeff]
      dsimp only [c]
      simpa using hq2c0
    · apply HayesPolyGoldbach.isPrimitive_of_isUnit_coeff (k := n)
      rw [hh_coeff n]
      dsimp only [c]
      have hne0 : n ≠ 0 := by omega
      simpa [hne0] using hcn_unit
  refine ⟨g, h, hg_irr, hh_irr, ?_, ?_, ?_⟩
  · rw [Polynomial.degree_eq_natDegree hg0, Polynomial.degree_eq_natDegree hf0, hg_natDeg]
  · rw [Polynomial.degree_eq_natDegree hh0, Polynomial.degree_eq_natDegree hf0, hh_natDeg]
  · ext k
    rw [Polynomial.coeff_add, hg_coeff, hh_coeff]
    dsimp only [b, c]
    by_cases hk0 : k = 0
    · simp [hk0, hb0c0]
    · by_cases hkn : k = n
      · have hn0 : n ≠ 0 := by omega
        simp only [hkn, hn0, ite_false, ite_true]
        rw [hbn_cn]
        rfl
      · by_cases hklt : k < n
        · simp only [hk0, ite_false, hkn, hklt, ite_true]
          linear_combination -f.coeff k * huv
        · simp only [hk0, ite_false, hkn, hklt, add_zero]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
