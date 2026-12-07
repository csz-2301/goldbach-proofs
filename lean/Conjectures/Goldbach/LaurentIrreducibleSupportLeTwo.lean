import Mathlib

private lemma laurent_isUnit_support_card_le_one {K : Type} [Field K]
    {u : LaurentPolynomial K} (hu : IsUnit u) : u.coeff.support.card ≤ 1 := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  by_contra hlt
  have h2 : 2 ≤ u.coeff.support.card := by omega
  have hu_ne : u.coeff.support.Nonempty := Finset.card_pos.mp (by omega)
  have hv_ne : v.coeff.support.Nonempty := by
    by_contra hve
    rw [Finset.not_nonempty_iff_eq_empty] at hve
    have hv0 : v = 0 := by
      ext n
      change v.coeff n = 0
      rw [← not_ne_iff]
      intro hn
      have : n ∈ v.coeff.support := Finsupp.mem_support_iff.mpr hn
      rw [hve] at this
      simp at this
    rw [hv0, mul_zero] at hv
    exact zero_ne_one hv
  let umin : ℤ := u.coeff.support.min' hu_ne
  let umax : ℤ := u.coeff.support.max' hu_ne
  let vmin : ℤ := v.coeff.support.min' hv_ne
  let vmax : ℤ := v.coeff.support.max' hv_ne
  have humin_mem : umin ∈ u.coeff.support := Finset.min'_mem _ hu_ne
  have humax_mem : umax ∈ u.coeff.support := Finset.max'_mem _ hu_ne
  have hvmin_mem : vmin ∈ v.coeff.support := Finset.min'_mem _ hv_ne
  have hvmax_mem : vmax ∈ v.coeff.support := Finset.max'_mem _ hv_ne
  have hu_lt : umin < umax := by
    have hle : umin ≤ umax := Finset.min'_le _ _ humax_mem
    rcases eq_or_lt_of_le hle with heq | hlt'
    · have hsub : u.coeff.support ⊆ {umin} := by
        intro x hx
        have h1 : umin ≤ x := Finset.min'_le _ _ hx
        have h2' : x ≤ umax := Finset.le_max' _ _ hx
        rw [Finset.mem_singleton]
        omega
      have hc : u.coeff.support.card ≤ ({umin} : Finset ℤ).card := Finset.card_le_card hsub
      simp at hc
      omega
    · exact hlt'
  have hv_le : vmin ≤ vmax := Finset.min'_le _ _ hvmax_mem
  have hmin_coeff : (u * v).coeff (umin + vmin) = u.coeff umin * v.coeff vmin := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    rw [Finset.sum_eq_single umin]
    · rw [Finsupp.sum, Finset.sum_eq_single vmin]
      · simp
      · intro y hy hy_ne
        have hy_ge : vmin ≤ y := Finset.min'_le _ _ hy
        have hne : umin + y ≠ umin + vmin := by omega
        simp [hne]
      · intro hv_not
        exact absurd hvmin_mem hv_not
    · intro x hx hx_ne
      have hx_ge : umin ≤ x := Finset.min'_le _ _ hx
      have hx_gt : umin < x := lt_of_le_of_ne hx_ge hx_ne.symm
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hy_ge : vmin ≤ y := Finset.min'_le _ _ hy
      have hne : x + y ≠ umin + vmin := by omega
      simp [hne]
    · intro hu_not
      exact absurd humin_mem hu_not
  have hmax_coeff : (u * v).coeff (umax + vmax) = u.coeff umax * v.coeff vmax := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    rw [Finset.sum_eq_single umax]
    · rw [Finsupp.sum, Finset.sum_eq_single vmax]
      · simp
      · intro y hy hy_ne
        have hy_le : y ≤ vmax := Finset.le_max' _ _ hy
        have hne : umax + y ≠ umax + vmax := by omega
        simp [hne]
      · intro hv_not
        exact absurd hvmax_mem hv_not
    · intro x hx hx_ne
      have hx_le : x ≤ umax := Finset.le_max' _ _ hx
      have hx_lt : x < umax := lt_of_le_of_ne hx_le hx_ne
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hy_le : y ≤ vmax := Finset.le_max' _ _ hy
      have hne : x + y ≠ umax + vmax := by omega
      simp [hne]
    · intro hu_not
      exact absurd humax_mem hu_not
  have hmin_supp : umin + vmin ∈ (u * v).coeff.support := by
    rw [Finsupp.mem_support_iff, hmin_coeff]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp humin_mem)
      (Finsupp.mem_support_iff.mp hvmin_mem)
  have hmax_supp : umax + vmax ∈ (u * v).coeff.support := by
    rw [Finsupp.mem_support_iff, hmax_coeff]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp humax_mem)
      (Finsupp.mem_support_iff.mp hvmax_mem)
  have hsub : {umin + vmin, umax + vmax} ⊆ (1 : LaurentPolynomial K).coeff.support := by
    rw [← hv]
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hmin_supp
    · exact hmax_supp
  have h1sub : (1 : LaurentPolynomial K).coeff.support ⊆ {0} := by
    have h1eq : (1 : LaurentPolynomial K) = LaurentPolynomial.C (1 : K) * LaurentPolynomial.T 0 := by
      simp
    rw [h1eq]
    exact LaurentPolynomial.support_C_mul_T 1 0
  have hcard1 : (1 : LaurentPolynomial K).coeff.support.card ≤ 1 := by
    exact (Finset.card_le_card h1sub).trans (by simp)
  have hcard2 : 2 ≤ (1 : LaurentPolynomial K).coeff.support.card := by
    have hne : umin + vmin ≠ umax + vmax := by omega
    calc
      2 = ({umin + vmin, umax + vmax} : Finset ℤ).card := (Finset.card_pair hne).symm
      _ ≤ (1 : LaurentPolynomial K).coeff.support.card := Finset.card_le_card hsub
  omega

theorem Conjectures.Goldbach.LaurentIrreducibleSupportLeTwo : (by
    classical
    exact ∀ (K : Type) [Field K] [IsAlgClosed K] (g : LaurentPolynomial K),
      Irreducible g → (g.coeff).support.card ≤ 2) := by
  intro K _ _ g hg
  by_contra hcard
  have h3 : 3 ≤ g.coeff.support.card := by omega
  have hg_ne : g.coeff.support.Nonempty := Finset.card_pos.mp (by omega)
  let w : ℤ := g.coeff.support.min' hg_ne
  let m : ℤ := g.coeff.support.max' hg_ne
  have hw_mem : w ∈ g.coeff.support := Finset.min'_mem _ hg_ne
  have hm_mem : m ∈ g.coeff.support := Finset.max'_mem _ hg_ne
  have hwm : w + 2 ≤ m := by
    by_contra hm_lt
    have hsub : g.coeff.support ⊆ {w, w + 1} := by
      intro i hi
      have hwi : w ≤ i := Finset.min'_le _ _ hi
      have him : i ≤ m := Finset.le_max' _ _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hle : g.coeff.support.card ≤ ({w, w + 1} : Finset ℤ).card := Finset.card_le_card hsub
    have hle2 : ({w, w + 1} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    omega
  let p : Polynomial K := ∑ i ∈ g.coeff.support,
    Polynomial.C (g.coeff i) * Polynomial.X ^ (i - w).toNat
  have hgp : Polynomial.toLaurent p * LaurentPolynomial.T w = g := by
    dsimp [p]
    rw [map_sum, Finset.sum_mul]
    have hsum_single : ∑ i ∈ g.coeff.support,
        Polynomial.toLaurent (Polynomial.C (g.coeff i) * Polynomial.X ^ (i - w).toNat) *
          LaurentPolynomial.T w =
        ∑ i ∈ g.coeff.support, (AddMonoidAlgebra.single i (g.coeff i) : LaurentPolynomial K) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hwi : w ≤ i := Finset.min'_le _ _ hi
      rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.toLaurent_C_mul_T,
        mul_assoc, ← LaurentPolynomial.T_add]
      have hadd : ((i - w).toNat : ℤ) + w = i := by omega
      rw [hadd]
      exact (LaurentPolynomial.single_eq_C_mul_T (g.coeff i) i).symm
    rw [hsum_single]
    ext n
    change (∑ i ∈ g.coeff.support, (AddMonoidAlgebra.single i (g.coeff i) : LaurentPolynomial K)).coeff n = g.coeff n
    have h_sum_coeff : ∀ (s : Finset ℤ) (F : ℤ → LaurentPolynomial K),
        (∑ i ∈ s, F i).coeff n = ∑ i ∈ s, (F i).coeff n := by
      intro s F
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp
    rw [h_sum_coeff]
    have hsum_ite : ∑ i ∈ g.coeff.support,
        (AddMonoidAlgebra.single i (g.coeff i) : LaurentPolynomial K).coeff n =
        ∑ i ∈ g.coeff.support, if i = n then g.coeff i else 0 :=
      Finset.sum_congr rfl fun i _ => Finsupp.single_apply
    rw [hsum_ite]
    simp only [Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · exact (Finsupp.notMem_support_iff.mp hn).symm
  have hp_coeff : ∀ k : ℕ, p.coeff k =
      ∑ i ∈ g.coeff.support, if (i - w).toNat = k then g.coeff i else 0 := by
    intro k
    dsimp [p]
    rw [← Polynomial.lcoeff_apply (R := K) k, map_sum]
    refine Finset.sum_congr rfl fun i _hi => ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    simp [eq_comm]
  have hp0 : p.coeff 0 ≠ 0 := by
    rw [hp_coeff 0, Finset.sum_eq_single w]
    · simp only [sub_self, Int.toNat_zero, ↓reduceIte]
      exact Finsupp.mem_support_iff.mp hw_mem
    · intro i hi hi_ne
      have hwi : w ≤ i := Finset.min'_le _ _ hi
      have hto : (i - w).toNat ≠ 0 := by omega
      simp [hto]
    · intro hw_not
      exact absurd hw_mem hw_not
  have hp_ne : p ≠ 0 := fun hz => hp0 (by simp [hz])
  have hp_top : p.coeff (m - w).toNat ≠ 0 := by
    rw [hp_coeff (m - w).toNat, Finset.sum_eq_single m]
    · simp only [↓reduceIte]
      exact Finsupp.mem_support_iff.mp hm_mem
    · intro i hi hi_ne
      have hwi : w ≤ i := Finset.min'_le _ _ hi
      have hwm' : w ≤ m := Finset.min'_le _ _ hm_mem
      have hto : (i - w).toNat ≠ (m - w).toNat := by omega
      simp [hto]
    · intro hm_not
      exact absurd hm_mem hm_not
  have hp_deg2 : 2 ≤ p.natDegree := by
    have hle := Polynomial.le_natDegree_of_ne_zero hp_top
    omega
  have hp_deg_ne0 : p.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hp_ne]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hp_deg_ne0
  obtain ⟨q, hq_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hr_ne0 : r ≠ 0 := by
    intro hr0
    have hpz0 : p.coeff 0 = 0 := by
      rw [hq_eq, hr0, Polynomial.C_0, sub_zero, Polynomial.mul_coeff_zero]
      simp
    exact hp0 hpz0
  have hq_ne0 : q ≠ 0 := by
    intro hq0
    rw [hq0, mul_zero] at hq_eq
    exact hp_ne hq_eq
  have hq_deg : 1 ≤ q.natDegree := by
    have hdeg := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq_ne0
    rw [← hq_eq, Polynomial.natDegree_X_sub_C] at hdeg
    omega
  have hq0 : q.coeff 0 ≠ 0 := by
    have hmul0 : p.coeff 0 = (Polynomial.X - Polynomial.C r).coeff 0 * q.coeff 0 := by
      rw [hq_eq, Polynomial.mul_coeff_zero]
    intro hqz
    rw [hqz, mul_zero] at hmul0
    exact hp0 hmul0
  have hg_fac : g = (Polynomial.toLaurent (Polynomial.X - Polynomial.C r) * LaurentPolynomial.T w) *
      Polynomial.toLaurent q := by
    rw [← hgp, hq_eq, map_mul]
    ring
  rcases hg.isUnit_or_isUnit hg_fac with hu1 | hu2
  · have hu_xr : IsUnit (Polynomial.toLaurent (Polynomial.X - Polynomial.C r)) := by
      have hT : IsUnit (LaurentPolynomial.T (-w) : LaurentPolynomial K) :=
        LaurentPolynomial.isUnit_T (-w)
      have hu' := hu1.mul hT
      have heq : (Polynomial.toLaurent (Polynomial.X - Polynomial.C r) * LaurentPolynomial.T w) *
          LaurentPolynomial.T (-w) = Polynomial.toLaurent (Polynomial.X - Polynomial.C r) := by
        rw [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
      rwa [heq] at hu'
    have hcard_le := laurent_isUnit_support_card_le_one hu_xr
    rw [LaurentPolynomial.support_coeff_toLaurent, Finset.card_map] at hcard_le
    have h0_mem : 0 ∈ (Polynomial.X - Polynomial.C r).support := by
      rw [Polynomial.mem_support_iff]
      simp [hr_ne0]
    have h1_mem : 1 ∈ (Polynomial.X - Polynomial.C r).support := by
      rw [Polynomial.mem_support_iff]
      simp
    have hsub : {0, 1} ⊆ (Polynomial.X - Polynomial.C r).support := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h12 : ({0, 1} : Finset ℕ).card = 2 := by decide
    have h2_le : ({0, 1} : Finset ℕ).card ≤ (Polynomial.X - Polynomial.C r).support.card :=
      Finset.card_le_card hsub
    omega
  · have hcard_le := laurent_isUnit_support_card_le_one hu2
    rw [LaurentPolynomial.support_coeff_toLaurent, Finset.card_map] at hcard_le
    have h0_mem : 0 ∈ q.support := Polynomial.mem_support_iff.mpr hq0
    have htop_mem : q.natDegree ∈ q.support :=
      Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq_ne0)
    have hsub : {0, q.natDegree} ⊆ q.support := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h0_ne : (0 : ℕ) ≠ q.natDegree := by omega
    have h2_le : 2 ≤ q.support.card := by
      calc
        2 = ({0, q.natDegree} : Finset ℕ).card := (Finset.card_pair h0_ne).symm
        _ ≤ q.support.card := Finset.card_le_card hsub
    omega
