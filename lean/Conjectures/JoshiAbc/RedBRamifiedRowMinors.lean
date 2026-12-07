import Mathlib
import Conjectures.JoshiAbc.RedTeamUniformJointThetaMinors

open scoped BigOperators

noncomputable section

namespace Conjectures.JoshiAbc.RedBRamifiedRowMinors_aux

open Conjectures.JoshiAbc.RedTeamJointThetaMinors_aux
  Conjectures.JoshiAbc.RedTeamUniformJointThetaMinors_aux

private lemma norm_natCast_eq_one_of_coprime (p n : ℕ) [Fact p.Prime] (h : Nat.Coprime p n) :
    ‖((n : ℕ) : PadicComplex p)‖ = 1 := by
  have hext : ‖((n : ℕ) : PadicComplex p)‖ = ‖((n : ℕ) : Padic p)‖ := by
    rw [← map_natCast (algebraMap (Padic p) (PadicComplex p)) n]
    exact PadicComplex.norm_extends' p (n : Padic p)
  rw [hext]
  exact Padic.norm_natCast_eq_one_iff.mpr h

private lemma norm_sub_natCast_eq_one (p a b : ℕ) [Fact p.Prime]
    (hab : a ≠ b) (ha : a < p) (hb : b < p) :
    ‖((a : PadicComplex p) - (b : PadicComplex p))‖ = 1 := by
  have hp : p.Prime := Fact.out
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [norm_sub_rev]
    have hsub : ((b : PadicComplex p) - (a : PadicComplex p)) = (((b - a : ℕ) : PadicComplex p)) := by
      rw [Nat.cast_sub hlt.le]
    rw [hsub]
    have hcop : Nat.Coprime p (b - a) := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    exact norm_natCast_eq_one_of_coprime p (b - a) hcop
  · have hsub : ((a : PadicComplex p) - (b : PadicComplex p)) = (((a - b : ℕ) : PadicComplex p)) := by
      rw [Nat.cast_sub hgt.le]
    rw [hsub]
    have hcop : Nat.Coprime p (a - b) := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    exact norm_natCast_eq_one_of_coprime p (a - b) hcop

private lemma inj_sum_strict_gt {k : ℕ} (g : Fin k → ℕ) (hg : Function.Injective g)
    (hge : ∃ j₀ : Fin k, k ≤ g j₀) :
    k * (k - 1) / 2 + 1 ≤ ∑ j : Fin k, g j := by
  obtain ⟨j₀, hj₀⟩ := hge
  set S : Finset ℕ := Finset.univ.image g
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ x ∈ S, x = ∑ j : Fin k, g j :=
    Finset.sum_image (fun a _ b _ h => hg h)
  have hmem : g j₀ ∈ S := Finset.mem_image_of_mem g (Finset.mem_univ j₀)
  have hnot_sub : ¬ S ⊆ Finset.range k := by
    intro hsub
    have := Finset.mem_range.mp (hsub hmem)
    omega
  have hne : S ≠ Finset.range k := fun h => hnot_sub h.subset
  have hnot_sub2 : ¬ Finset.range k ⊆ S := by
    intro hsub
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
    exact hne heq.symm
  obtain ⟨r, hr_mem, hr_nmem⟩ := Finset.not_subset.mp hnot_sub2
  have hr_lt : r < k := Finset.mem_range.mp hr_mem
  set S' : Finset ℕ := insert r (S.erase (g j₀))
  have hS'_card : S'.card = k := by
    rw [Finset.card_insert_of_notMem, Finset.card_erase_of_mem hmem, hcard]
    · omega
    · intro h; exact hr_nmem (Finset.mem_of_mem_erase h)
  have hS'_ge : k * (k - 1) / 2 ≤ ∑ x ∈ S', x := by
    have h := Finset.sum_range_le_sum (s := S'.image (fun x : ℕ => (x : ℤ))) (c := 0)
      (by intro x hx; simp at hx; obtain ⟨y, _, rfl⟩ := hx; positivity)
    rw [Finset.card_image_of_injective _ (fun a b h => by exact_mod_cast h),
      Finset.sum_image (fun a _ b _ h => by exact_mod_cast h), hS'_card] at h
    simp only [zero_add] at h
    have h2 := Finset.sum_range_id_mul_two k
    have hZ : ((∑ n ∈ Finset.range k, n : ℕ) : ℤ) ≤ ((∑ x ∈ S', x : ℕ) : ℤ) := by
      push_cast; exact h
    omega
  have hS'_sum : ∑ x ∈ S', x + g j₀ = ∑ x ∈ S, x + r := by
    rw [Finset.sum_insert (fun h => hr_nmem (Finset.mem_of_mem_erase h))]
    have hadd := Finset.add_sum_erase S (fun x => x) hmem
    omega
  omega

private lemma norm_det_inj_strict {K : Type*} [NormedField K] [IsUltrametricDist K] {k : ℕ}
    (e : Fin k → K) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (he : ∀ i, ‖e i‖ ≤ ρ)
    (g : Fin k → ℕ) (hg : Function.Injective g) (hge : ∃ j₀ : Fin k, k ≤ g j₀) :
    ‖(Matrix.of fun (j : Fin k) (i : Fin k) => e i ^ g j).det‖ ≤ ρ ^ (k * (k - 1) / 2 + 1) := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun σ _ => ?_
  have h1 : ‖∏ i, (Matrix.of fun (j : Fin k) (i : Fin k) => e i ^ g j) (σ i) i‖ ≤
      ρ ^ (∑ i, g (σ i)) := by
    rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
    simp only [Matrix.of_apply, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (he i) _
  have h2 : ∑ i, g (σ i) = ∑ j, g j := Equiv.sum_comp σ g
  rw [h2] at h1
  have h3 : ρ ^ (∑ j, g j) ≤ ρ ^ (k * (k - 1) / 2 + 1) :=
    pow_le_pow_of_le_one hρ0.le hρ1.le (inj_sum_strict_gt g hg hge)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact h1.trans h3
  · rw [h, Units.neg_smul, one_smul, norm_neg]; exact h1.trans h3

private lemma falling_poly_eval {K : Type*} [CommRing K] (d t : ℕ) :
    (∏ r ∈ Finset.range t, (Polynomial.X - Polynomial.C (r : K))).eval (d : K) =
      ((d.descFactorial t : ℕ) : K) := by
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
    rcases le_or_gt t d with hle | hgt
    · rw [Nat.cast_mul, Nat.cast_sub hle, mul_comm]
    · have h0 : d.descFactorial t = 0 ∨ d - t = 0 := Or.inr (by omega)
      have hzero : d.descFactorial (t + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [Nat.descFactorial_succ] at hzero
      have hsub0 : d - t = 0 := by omega
      rw [hsub0, zero_mul, Nat.cast_zero]
      by_cases hdt : d < t
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hdt, Nat.cast_zero, zero_mul]
      · have hdeq : d = t := by omega
        subst hdeq
        simp

private lemma det_choose_mul_fact {K : Type*} [Field K] {k : ℕ} (d : Fin k → ℕ) :
    (Matrix.of fun (j t : Fin k) => ((d j).choose t.val : K)).det *
      (∏ t : Fin k, (t.val.factorial : K)) =
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((d j : K) - (d i : K)) := by
  let B : Matrix (Fin k) (Fin k) K := Matrix.of fun j t => ((d j).choose t.val : K)
  let D : Matrix (Fin k) (Fin k) K := Matrix.of fun j t => ((d j).descFactorial t.val : K)
  have hBD : D = Matrix.of fun j t => (t.val.factorial : K) * B j t := by
    ext j t
    simp only [D, B, Matrix.of_apply]
    rw [← Nat.cast_mul]
    exact congrArg (Nat.cast : ℕ → K) (Nat.descFactorial_eq_factorial_mul_choose (d j) t.val)
  have hdetD : D.det = (∏ t : Fin k, (t.val.factorial : K)) * B.det := by
    rw [hBD, Matrix.det_mul_row]
  let P : ℕ → Polynomial K := fun t => ∏ r ∈ Finset.range t, (Polynomial.X - Polynomial.C (r : K))
  have hP_monic : ∀ t, (P t).Monic := fun t =>
    Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C (r : K)
  have hP_deg : ∀ t, (P t).natDegree = t := fun t => by
    dsimp only [P]
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.prod_range_succ, Polynomial.natDegree_mul (hP_monic t).ne_zero (Polynomial.monic_X_sub_C _).ne_zero, ih, Polynomial.natDegree_X_sub_C]
  let U : Matrix (Fin k) (Fin k) K := Matrix.of fun s t => (P t.val).coeff s.val
  have hV_mul_U : D = Matrix.vandermonde (fun j => (d j : K)) * U := by
    ext j t
    simp only [D, Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply, U]
    rw [← falling_poly_eval (d j) t.val]
    have hlt : (P t.val).natDegree < k := by rw [hP_deg]; exact t.isLt
    rw [Polynomial.eval_eq_sum_range' hlt, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hU_tri : U.BlockTriangular id := by
    intro s t hst
    simp only [U, Matrix.of_apply]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [hP_deg]; exact hst
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    refine Finset.prod_eq_one fun t _ => ?_
    simp only [U, Matrix.of_apply]
    have h1 := (hP_monic t.val).leadingCoeff
    rw [Polynomial.leadingCoeff, hP_deg] at h1
    exact h1
  rw [mul_comm, ← hdetD, hV_mul_U, Matrix.det_mul, hU_det, mul_one, Matrix.det_vandermonde]

private lemma norm_det_choose_eq_one (p : ℕ) [Fact p.Prime] {k : ℕ} (d : Fin k → ℕ)
    (hk : k ≤ p) (hd_inj : Function.Injective d) (hd_lt : ∀ j, d j < p) :
    ‖(Matrix.of fun (j t : Fin k) => ((d j).choose t.val : PadicComplex p)).det‖ = 1 := by
  have hp : p.Prime := Fact.out
  have hEq := congrArg norm (det_choose_mul_fact (K := PadicComplex p) d)
  rw [norm_mul, norm_prod, norm_prod] at hEq
  have hfact1 : ∏ t : Fin k, ‖(t.val.factorial : PadicComplex p)‖ = 1 := by
    refine Finset.prod_eq_one fun t _ => ?_
    have hndvd : ¬ p ∣ t.val.factorial := by
      rw [hp.dvd_factorial]; omega
    exact norm_natCast_eq_one_of_coprime p t.val.factorial (hp.coprime_iff_not_dvd.mpr hndvd)
  have hvand1 : ∏ i : Fin k, ‖∏ j ∈ Finset.Ioi i, ((d j : PadicComplex p) - (d i : PadicComplex p))‖ = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    rw [norm_prod]
    refine Finset.prod_eq_one fun j hj => ?_
    have hij : d j ≠ d i := fun h => (ne_of_gt (Finset.mem_Ioi.mp hj)) (hd_inj h)
    exact norm_sub_natCast_eq_one p (d j) (d i) hij (hd_lt j) (hd_lt i)
  rw [hfact1, mul_one, hvand1] at hEq
  exact hEq

private lemma norm_det_ramified_leading (p : ℕ) [Fact p.Prime] {k : ℕ}
    (w : Fin k → PadicComplex p) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hdiff : ∀ i i', i ≠ i' → ‖w i - w i'‖ = ρ) (hnear : ∀ i, ‖w i - 1‖ ≤ ρ)
    (d : Fin k → ℕ) (hk : k ≤ p) (hd_inj : Function.Injective d) (hd_lt : ∀ j, d j < p) :
    ‖(Matrix.of fun (j i : Fin k) => w i ^ d j).det‖ = ρ ^ (k * (k - 1) / 2) := by
  classical
  let K := PadicComplex p
  let e : Fin k → K := fun i => w i - 1
  have he_near : ∀ i, ‖e i‖ ≤ ρ := hnear
  have he_diff : ∀ i i', i ≠ i' → ‖e i - e i'‖ = ρ := by
    intro i i' hii'
    have : e i - e i' = w i - w i' := by simp only [e]; ring
    rw [this]; exact hdiff i i' hii'
  set N := max k (∑ j, d j + 1)
  have hdN : ∀ j, d j < N := fun j => by
    have := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hkN : k ≤ N := le_max_left _ _
  have hM : (Matrix.of fun (j i : Fin k) => w i ^ d j) =
      Matrix.of fun j i => ∑ t : Fin N, ((d j).choose t.val : K) * e i ^ t.val := by
    ext j i
    simp only [Matrix.of_apply, e]
    exact gE1_pow_expand (w i) (hdN j)
  rw [hM, gE1_det_expand]
  let S_low : Finset (Fin k → Fin N) :=
    Finset.univ.filter fun g => Function.Injective g ∧ ∀ j, (g j).val < k
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun g : Fin k → Fin N => Function.Injective g ∧ ∀ j, (g j).val < k)]
  -- 1. Evaluate the low sum via bijection with Equiv.Perm (Fin k)
  let emb : Equiv.Perm (Fin k) → (Fin k → Fin N) := fun π j => ⟨(π j).val, lt_of_lt_of_le (π j).isLt hkN⟩
  have hS_low_eq :
      ∑ g ∈ S_low, (∏ j, ((d j).choose (g j).val : K)) * (Matrix.of fun j i => e i ^ (g j).val).det =
      (Matrix.of fun (j t : Fin k) => ((d j).choose t.val : K)).det * (Matrix.vandermonde e).transpose.det := by
    have hbij : ∑ g ∈ S_low, (∏ j, ((d j).choose (g j).val : K)) * (Matrix.of fun j i => e i ^ (g j).val).det =
        ∑ π : Equiv.Perm (Fin k),
          (∏ j, ((d j).choose (π j).val : K)) * (Matrix.of fun j i => e i ^ (π j).val).det := by
      refine (Finset.sum_bij (fun π _ => emb π) ?_ ?_ ?_ ?_).symm
      · intro π _
        simp only [S_low, Finset.mem_filter, Finset.mem_univ, true_and, emb]
        exact ⟨fun a b h => π.injective (Fin.ext (Fin.mk.inj h)), fun j => (π j).isLt⟩
      · intro π₁ _ π₂ _ h
        ext j
        have := congrArg Fin.val (congrFun h j)
        exact this
      · intro g hg
        simp only [S_low, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        let f : Fin k → Fin k := fun j => ⟨(g j).val, hg.2 j⟩
        have hf_inj : Function.Injective f := fun a b h => hg.1 (Fin.ext (Fin.mk.inj h))
        let π : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        refine ⟨π, Finset.mem_univ _, ?_⟩
        ext j
        simp [emb, π, f]
      · intro π _
        rfl
    rw [hbij]
    have hperm_det : ∀ π : Equiv.Perm (Fin k),
        (Matrix.of fun (j i : Fin k) => e i ^ (π j).val).det =
          (Equiv.Perm.sign π : ℤ) • (Matrix.vandermonde e).transpose.det := by
      intro π
      have hsub : (Matrix.of fun (j i : Fin k) => e i ^ (π j).val) =
          (Matrix.vandermonde e).transpose.submatrix π id := by
        ext j i; simp [Matrix.vandermonde]
      rw [hsub, Matrix.det_permute, zsmul_eq_mul]
    simp_rw [hperm_det, zsmul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
    congr 1
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply, zsmul_eq_mul, mul_comm]
  have hlow_norm : ‖∑ g ∈ S_low, (∏ j, ((d j).choose (g j).val : K)) *
      (Matrix.of fun j i => e i ^ (g j).val).det‖ = ρ ^ (k * (k - 1) / 2) := by
    rw [hS_low_eq, norm_mul, norm_det_choose_eq_one p d hk hd_inj hd_lt, one_mul,
      Matrix.det_transpose, Matrix.det_vandermonde, norm_prod]
    simp_rw [norm_prod]
    have hin : ∀ i : Fin k, ∏ j ∈ Finset.Ioi i, ‖e j - e i‖ = ρ ^ (Finset.Ioi i).card := by
      intro i
      rw [Finset.prod_congr rfl (g := fun _ => ρ), Finset.prod_const]
      intro j hj
      exact he_diff j i (ne_of_gt (Finset.mem_Ioi.mp hj))
    simp_rw [hin]
    rw [Finset.prod_pow_eq_pow_sum, gE2_sum_card_Ioi]
  -- 2. Bound the high sum strictly below ρ^(k*(k-1)/2)
  have hhigh_le : ‖∑ g ∈ Finset.univ.filter (fun g : Fin k → Fin N => ¬ (Function.Injective g ∧ ∀ j, (g j).val < k)),
      (∏ j, ((d j).choose (g j).val : K)) * (Matrix.of fun j i => e i ^ (g j).val).det‖ ≤
      ρ ^ (k * (k - 1) / 2 + 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun g hg => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    by_cases hginj : Function.Injective (fun j => (g j).val)
    · have hge : ∃ j₀ : Fin k, k ≤ (g j₀).val := by
        by_contra hlt
        push Not at hlt
        exact hg ⟨fun a b h => hginj (congrArg Fin.val h), hlt⟩
      rw [norm_mul]
      have hc : ‖∏ j, ((d j).choose (g j).val : K)‖ ≤ 1 := by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
          fun j _ => IsUltrametricDist.norm_natCast_le_one K _
      have hd := norm_det_inj_strict e hρ0 hρ1 he_near (fun j => (g j).val) hginj hge
      calc _ ≤ 1 * ρ ^ (k * (k - 1) / 2 + 1) := mul_le_mul hc hd (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    · have hz : (Matrix.of fun (j i : Fin k) => e i ^ (g j).val).det = 0 := by
        simp only [Function.Injective, not_forall] at hginj
        obtain ⟨a, b, hab, hne⟩ := hginj
        exact Matrix.det_zero_of_row_eq hne (by ext i; simp [hab])
      rw [hz, mul_zero, norm_zero]; positivity
  have hlt : ‖∑ g ∈ Finset.univ.filter (fun g : Fin k → Fin N => ¬ (Function.Injective g ∧ ∀ j, (g j).val < k)),
      (∏ j, ((d j).choose (g j).val : K)) * (Matrix.of fun j i => e i ^ (g j).val).det‖ <
      ‖∑ g ∈ S_low, (∏ j, ((d j).choose (g j).val : K)) * (Matrix.of fun j i => e i ^ (g j).val).det‖ := by
    rw [hlow_norm]
    calc _ ≤ ρ ^ (k * (k - 1) / 2 + 1) := hhigh_le
      _ = ρ ^ (k * (k - 1) / 2) * ρ := pow_succ _ _
      _ < ρ ^ (k * (k - 1) / 2) * 1 := mul_lt_mul_of_pos_left hρ1 (pow_pos hρ0 _)
      _ = ρ ^ (k * (k - 1) / 2) := mul_one _
  rw [ultra_add_eq_left hlt, hlow_norm]

private lemma norm_det_perturbed_arb {K : Type*} [NormedField K] [IsUltrametricDist K] {k L : ℕ}
    [NeZero L] (w : Fin k → K) {ρ ε : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hnear : ∀ i, ‖w i - 1‖ ≤ ρ)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (f0 : Fin k → Fin L)
    (hlead0 : ‖(Matrix.of fun (j i : Fin k) => w i ^ (f0 j).val).det‖ = ρ ^ (k * (k - 1) / 2))
    (C : Fin k → Fin L → K) (hC : ∀ j d, ‖C j d‖ ≤ ε) :
    ‖(Matrix.of fun (j i : Fin k) => w i ^ (f0 j).val + evalL (C j) (w i)).det‖ =
      ρ ^ (k * (k - 1) / 2) := by
  classical
  set N := k * (k - 1) / 2
  let c : Fin k → Fin L → K := fun j d => (if d = f0 j then 1 else 0) + C j d
  have hentry : (Matrix.of fun (j i : Fin k) => w i ^ (f0 j).val + evalL (C j) (w i))
      = Matrix.of fun j i => ∑ d : Fin L, c j d * w i ^ d.val := by
    ext j i
    simp only [Matrix.of_apply, c, add_mul, Finset.sum_add_distrib, evalL, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hentry, gE2_det_multilinear, ← Finset.add_sum_erase _ _ (Finset.mem_univ f0)]
  have hc_le : ∀ j d, ‖c j d‖ ≤ 1 := by
    intro j d
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((hC j d).trans hε1.le))
    split_ifs <;> simp
  have hc0 : ∀ j, ‖c j (f0 j)‖ = 1 := by
    intro j
    simp only [c, ite_true]
    rw [ultra_add_eq_left (by simpa using (hC j (f0 j)).trans_lt hε1), norm_one]
  have hlead : ‖(∏ j, c j (f0 j)) * (Matrix.of fun j i => w i ^ (f0 j).val).det‖ = ρ ^ N := by
    rw [norm_mul, norm_prod]
    simp_rw [hc0]
    rw [Finset.prod_const_one, one_mul]
    exact hlead0
  have hρN : 0 < ρ ^ N := pow_pos hρ0 N
  have hrest : ‖∑ f ∈ Finset.univ.erase f0,
      (∏ j, c j (f j)) * (Matrix.of fun j i => w i ^ (f j).val).det‖ ≤ ε * ρ ^ N := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
    intro f hf
    have hne : f ≠ f0 := Finset.ne_of_mem_erase hf
    obtain ⟨j0, hj0⟩ : ∃ j0, f j0 ≠ f0 j0 := Function.ne_iff.mp hne
    rw [norm_mul, norm_prod]
    have hdet := norm_det_pow_le w hρ0.le hρ1 hnear (fun j => (f j).val)
    have hprod : ∏ j, ‖c j (f j)‖ ≤ ε := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0)]
      have h1 : ‖c j0 (f j0)‖ ≤ ε := by
        simp only [c, hj0, ite_false, zero_add]
        exact hC _ _
      have h2 : ∏ j ∈ Finset.univ.erase j0, ‖c j (f j)‖ ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => hc_le j (f j))
      calc ‖c j0 (f j0)‖ * ∏ j ∈ Finset.univ.erase j0, ‖c j (f j)‖ ≤ ε * 1 :=
            mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hε0
        _ = ε := mul_one ε
    exact mul_le_mul hprod hdet (norm_nonneg _) hε0
  have hlt : ‖∑ f ∈ Finset.univ.erase f0,
      (∏ j, c j (f j)) * (Matrix.of fun j i => w i ^ (f j).val).det‖ <
      ‖(∏ j, c j (f0 j)) * (Matrix.of fun j i => w i ^ (f0 j).val).det‖ := by
    rw [hlead]
    calc _ ≤ ε * ρ ^ N := hrest
      _ < 1 * ρ ^ N := mul_lt_mul_of_pos_right hε1 hρN
      _ = ρ ^ N := one_mul _
  rw [ultra_add_eq_left hlt, hlead]

end Conjectures.JoshiAbc.RedBRamifiedRowMinors_aux

open Conjectures.JoshiAbc.RedTeamJointThetaMinors_aux
  Conjectures.JoshiAbc.RedTeamUniformJointThetaMinors_aux
  Conjectures.JoshiAbc.RedBRamifiedRowMinors_aux in
theorem Conjectures.JoshiAbc.RedBRamifiedRowMinors :
(
by
  classical
  exact
    ∀ p ℓ : ℕ, ∀ hp : p.Prime, ℓ.Prime → 7 ≤ ℓ → by
      letI : Fact p.Prime := ⟨hp⟩
      exact
        ∀ q : Padic p, 0 < ‖q‖ → ‖q‖ < 1 →
          let K := PadicComplex p
          let Q := algebraMap (Padic p) K q
          let m := (ℓ-1)/2
          let term := fun (x : K) (n : ℤ) => Q^(n*(n+1)/2) * x^(2*n+1)
          let theta := fun (x : K) => ∑' n : ℤ, term x n
          (∃ r z : K, r^(2*ℓ) = Q ∧ IsPrimitiveRoot z ℓ) ∧
          ∀ r z : K, r^(2*ℓ) = Q → IsPrimitiveRoot z ℓ →
            Summable (term z) ∧ theta z ≠ 0 ∧
            (∀ (j : Fin m) (i : Fin ℓ),
              let x := (r*z^i.val)^(j.val+1)*z
              Summable (term x) ∧ theta x ≠ 0 ∧ ‖theta z / theta x‖ = ‖r‖^(j.val+1)) ∧
            ‖1-z‖^(ℓ-1) = (if p=ℓ then (ℓ : ℝ)⁻¹ else 1) ∧
            ∀ k : ℕ, 0<k → ∀ a : Fin k → Fin m, Function.Injective a →
              ∀ σ : Fin k → Fin ℓ, Function.Injective σ →
              (p=ℓ ∨ ∀ j : Fin k, (a j).val=j.val) →
              let M : Matrix (Fin k) (Fin k) K := fun j i =>
                theta z / theta ((r*z^(σ i).val)^((a j).val+1)*z)
              ‖M.det‖ = ‖r‖^(∑ j : Fin k, ((a j).val+1)) *
                ‖1-z‖^(k*(k-1)/2)
) := by
  classical
  intro p ℓ hp hℓ h7
  have hpF : Fact p.Prime := ⟨hp⟩
  have hℓ0 : NeZero ℓ := ⟨hℓ.ne_zero⟩
  intro q hq0 hq1
  dsimp only
  have hQn : ‖algebraMap (Padic p) (PadicComplex p) q‖ = ‖q‖ := PadicComplex.norm_extends' p q
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap (Padic p) (PadicComplex p) q)
      (by omega : 0 < 2 * ℓ)
    obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicComplex p) ℓ
    exact ⟨r, z, hr, hz⟩
  intro r z hr hz
  set Q := algebraMap (Padic p) (PadicComplex p) q with hQ
  have hr_norm : ‖r‖ ^ (2 * ℓ) = ‖q‖ := by rw [← norm_pow, hr, hQn]
  have hr0 : 0 < ‖r‖ := by
    by_contra! h
    have he := le_antisymm h (norm_nonneg r)
    rw [he, zero_pow (by omega : 2 * ℓ ≠ 0)] at hr_norm
    linarith
  have hr1 : ‖r‖ < 1 := by
    by_contra! h
    have hh : 1 ≤ ‖r‖ ^ (2 * ℓ) := one_le_pow₀ h
    linarith
  have hr2 : ‖r‖ ^ 2 < 1 := by nlinarith
  obtain ⟨hz1, hρ1, hρ0, hρL⟩ := prim_root_norms hℓ hz
  obtain ⟨hsz, hthz⟩ := theta_zeta_props hℓ (by omega) (by rw [hQn]; exact hq0)
    (by rw [hQn]; exact hq1) hz
  have hthz0 : AbcTheta.theta Q z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hthz; norm_num at hthz
  have hs1 : ‖AbcTheta.theta Q z * z‖ = 1 := by rw [norm_mul, hthz, hz1, one_mul]
  have hcol : ∀ j : Fin ((ℓ - 1) / 2), ∃ C' : Fin ℓ → PadicComplex p,
      (∀ d, ‖C' d‖ ≤ ‖r‖ ^ 2) ∧
      ∀ w : PadicComplex p, w ^ ℓ = 1 →
        Summable (AbcTheta.term Q ((r * w) ^ (j.val + 1) * z)) ∧
        AbcTheta.theta Q ((r * w) ^ (j.val + 1) * z) ≠ 0 ∧
        AbcTheta.theta Q z / AbcTheta.theta Q ((r * w) ^ (j.val + 1) * z) =
          (AbcTheta.theta Q z * z) * r ^ (j.val + 1) * (w ^ (j.val + 1) + evalL C' w) :=
    fun j => col_poly_repr_gen hr hr0 hr1 hz1 (j.val + 1) (by omega)
      (by have := j.isLt; omega)
  choose C hC hrep using hcol
  have hzpow : ∀ a : ℕ, (z ^ a) ^ ℓ = 1 := fun a => by
    rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  have hzpow1 : ∀ a : ℕ, ‖z ^ a‖ = 1 := fun a => by rw [norm_pow, hz1, one_pow]
  have hbracket : ∀ (j : Fin ((ℓ - 1) / 2)) (a : ℕ),
      ‖(z ^ a) ^ (j.val + 1) + evalL (C j) (z ^ a)‖ = 1 := by
    intro j a
    have hE : ‖evalL (C j) (z ^ a)‖ ≤ ‖r‖ ^ 2 :=
      norm_evalL_le (by positivity) (hC j) (hzpow1 a)
    have hlead : ‖(z ^ a) ^ (j.val + 1)‖ = 1 := by rw [norm_pow, hzpow1 a, one_pow]
    rw [ultra_add_eq_left (by rw [hlead]; exact hE.trans_lt hr2), hlead]
  refine ⟨hsz, hthz0, ?_, ?_, ?_⟩
  · intro j i
    obtain ⟨hs, hne, heq⟩ := hrep j (z ^ i.val) (hzpow i.val)
    refine ⟨hs, hne, ?_⟩
    change ‖AbcTheta.theta Q z / AbcTheta.theta Q ((r * z ^ i.val) ^ (j.val + 1) * z)‖ = _
    rw [heq, norm_mul, norm_mul, hs1, norm_pow, hbracket j i.val, one_mul, mul_one]
  · rw [hρL, norm_natCast_padicComplex p ℓ hℓ]
  · intro k hk a ha σ hσ hp_or_id
    have hk_le_m : k ≤ (ℓ - 1) / 2 := by
      have := Fintype.card_le_of_injective a ha
      simpa using this
    let w : Fin k → PadicComplex p := fun i => z ^ (σ i).val
    let f0 : Fin k → Fin ℓ := fun j => ⟨(a j).val + 1, by have := (a j).isLt; omega⟩
    let E : Matrix (Fin k) (Fin k) (PadicComplex p) :=
      Matrix.of fun j i => w i ^ (f0 j).val + evalL (C (a j)) (w i)
    have hM : (Matrix.of fun (j i : Fin k) =>
        AbcTheta.theta Q z / AbcTheta.theta Q ((r * z ^ (σ i).val) ^ ((a j).val + 1) * z)) =
        Matrix.of fun j i => ((AbcTheta.theta Q z * z) * r ^ ((a j).val + 1)) * E j i := by
      ext j i
      simp only [Matrix.of_apply, E, w, f0]
      rw [(hrep (a j) (z ^ (σ i).val) (hzpow _)).2.2]
    change ‖(Matrix.of fun (j i : Fin k) =>
        AbcTheta.theta Q z / AbcTheta.theta Q ((r * z ^ (σ i).val) ^ ((a j).val + 1) * z)).det‖ = _
    rw [hM, Matrix.det_mul_column, norm_mul]
    have hprod : ‖∏ j : Fin k, (AbcTheta.theta Q z * z) * r ^ ((a j).val + 1)‖ =
        ‖r‖ ^ (∑ j : Fin k, ((a j).val + 1)) := by
      rw [norm_prod]
      simp only [norm_mul, hthz, hz1, one_mul, norm_pow]
      rw [Finset.prod_pow_eq_pow_sum]
    have hdiff : ∀ i i' : Fin k, i ≠ i' → ‖w i - w i'‖ = ‖1 - z‖ := fun i i' hii' =>
      root_pow_sub_norm hℓ hz (σ i).isLt (σ i').isLt (fun h => hii' (hσ (Fin.ext h)))
    have hnear : ∀ i : Fin k, ‖w i - 1‖ ≤ ‖1 - z‖ := fun i =>
      root_pow_sub_one_norm_le hℓ hz _
    have hlead0 : ‖(Matrix.of fun (j i : Fin k) => w i ^ (f0 j).val).det‖ =
        ‖1 - z‖ ^ (k * (k - 1) / 2) := by
      rcases hp_or_id with hpℓ | hid
      · have hρ_lt1 : ‖1 - z‖ < 1 := by
          have hpow : ‖1 - z‖ ^ (ℓ - 1) = (ℓ : ℝ)⁻¹ := by
            rw [hρL, norm_natCast_padicComplex p ℓ hℓ, if_pos hpℓ]
          by_contra! hge
          have h1 : 1 ≤ ‖1 - z‖ ^ (ℓ - 1) := one_le_pow₀ hge
          have hℓgt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 1 < ℓ by omega)
          have hinv : (ℓ : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hℓgt1
          linarith
        refine norm_det_ramified_leading p w hρ0 hρ_lt1 hdiff hnear (fun j => (f0 j).val)
          (by omega) (fun j₁ j₂ h => ha (Fin.ext (by simp only [f0] at h; omega)))
          (fun j => by simp only [f0]; have := (a j).isLt; omega)
      · have hmat : (Matrix.of fun (j i : Fin k) => w i ^ (f0 j).val) =
            (Matrix.of fun (j i : Fin k) => w i ^ (j.val + 1)) := by
          ext j i; simp only [Matrix.of_apply, f0, hid j]
        rw [hmat]
        exact norm_det_vandermonde_succ w (fun i => hzpow1 _) hdiff
    have hdetE : ‖E.det‖ = ‖1 - z‖ ^ (k * (k - 1) / 2) :=
      norm_det_perturbed_arb w hρ0 hρ1 hnear (by positivity) hr2 f0 hlead0
        (fun j => C (a j)) (fun j d => hC (a j) d)
    rw [hprod, hdetE]
