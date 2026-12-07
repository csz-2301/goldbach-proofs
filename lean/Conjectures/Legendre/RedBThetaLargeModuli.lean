import Mathlib

/- The two-logarithm determinant argument below is adapted from BakerLean,
by tox5tox5, revision 451917de8d10cd1ea6d034adcee42e08774e49dd.
The Hadamard argument credits the Tau Ceti contributors. Both developments
are licensed under the Apache License, Version 2.0. The grid-size estimates,
application to prime powers, and square-window argument are adapted here. -/


section


open Finset Equiv

namespace Matrix

variable {R : Type*} [CommRing R]

section general
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
 
theorem det_mul_eq_sum_fun (A : Matrix m n R) (B : Matrix n m R) :
    det (A * B) = ∑ f : m → n, det (A.submatrix id f) * ∏ i, B (f i) i := by
  have hprod : ∀ σ : Perm m, ∏ i, (A * B) (σ i) i =
      ∑ f : m → n, (∏ i, A (σ i) (f i)) * ∏ i, B (f i) i := fun σ => by
    change ∏ i, (∑ j, A (σ i) j * B j i) = _
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib
  rw [det_apply]
  simp_rw [hprod, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [det_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, id, smul_mul_assoc]

omit [Fintype n] [DecidableEq n] in
 
theorem det_submatrix_id_eq_zero_of_not_injective (A : Matrix m n R) {f : m → n}
    (hf : ¬ Function.Injective f) : det (A.submatrix id f) = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
    simp only [Function.Injective, not_forall] at hf
    obtain ⟨i, j, h, h'⟩ := hf
    exact ⟨i, j, h, h'⟩
  exact det_zero_of_column_eq hne fun k => by simp [hij]

end general

variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n] {k : ℕ}

 
abbrev subsetEmb (s : {s : Finset n // s.card = k}) : Fin k ↪o n := s.1.orderEmbOfFin s.2

 
noncomputable def injOfSigma :
    (Σ _ : {s : Finset n // s.card = k}, Perm (Fin k)) → {f : Fin k → n // Function.Injective f} :=
  fun p => ⟨subsetEmb p.1 ∘ p.2, (subsetEmb p.1).injective.comp p.2.injective⟩

omit [Fintype n] in
theorem injOfSigma_bijective : Function.Bijective (injOfSigma (n := n) (k := k)) := by
  constructor
  · rintro ⟨s, σ⟩ ⟨t, τ⟩ h
    have hf : subsetEmb s ∘ σ = subsetEmb t ∘ τ := congrArg Subtype.val h
    have hst : s = t := by
      apply Subtype.ext
      have h1 : Set.range (subsetEmb s ∘ σ) = Set.range (subsetEmb t ∘ τ) := by rw [hf]
      rw [Set.range_comp, Set.range_comp, σ.range_eq_univ, τ.range_eq_univ, Set.image_univ,
        Set.image_univ, range_orderEmbOfFin, range_orderEmbOfFin] at h1
      exact_mod_cast h1
    subst hst
    have : σ = τ := by
      ext i
      have := congrFun hf i
      simp only [Function.comp] at this
      exact congrArg Fin.val ((subsetEmb s).injective this)
    subst this
    rfl
  · rintro ⟨f, hf⟩
    set s : Finset n := univ.image f
    have hs : s.card = k := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
    have hmem : ∀ i, f i ∈ s := fun i => Finset.mem_image_of_mem f (Finset.mem_univ i)
    let g : Fin k → Fin k := fun i => (s.orderIsoOfFin hs).symm ⟨f i, hmem i⟩
    have hg : Function.Injective g := by
      intro i j hij
      have := congrArg (fun x => ((s.orderIsoOfFin hs x : s) : n)) hij
      simp only [g, OrderIso.apply_symm_apply] at this
      exact hf this
    let σ : Perm (Fin k) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
    refine ⟨⟨⟨s, hs⟩, σ⟩, Subtype.ext ?_⟩
    funext i
    change (s.orderEmbOfFin hs) (g i) = f i
    rw [← coe_orderIsoOfFin_apply]
    simp [g]

 
theorem det_mul_eq_sum_subsets (A : Matrix (Fin k) n R) (B : Matrix n (Fin k) R) :
    det (A * B) = ∑ s : {s : Finset n // s.card = k},
      det (A.submatrix id (subsetEmb s)) * det (B.submatrix (subsetEmb s) id) := by
  classical
  rw [det_mul_eq_sum_fun]
  
  rw [← Finset.sum_filter_of_ne (p := Function.Injective) (fun f _ hf => by
    by_contra h; exact hf (by rw [det_submatrix_id_eq_zero_of_not_injective A h, zero_mul]))]
  rw [Finset.sum_subtype (p := Function.Injective) _ (fun f => by simp)]
  
  rw [← (Fintype.sum_bijective _ injOfSigma_bijective _ _ (fun _ => rfl) :
      ∑ p, (fun f : {f : Fin k → n // Function.Injective f} =>
        det (A.submatrix id f.1) * ∏ i, B (f.1 i) i) (injOfSigma p) = _)]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [injOfSigma]
  have hA : ∀ σ : Perm (Fin k), det (A.submatrix id (subsetEmb s ∘ σ)) =
      Perm.sign σ * det (A.submatrix id (subsetEmb s)) := fun σ => by
    rw [← det_permute' σ]; rfl
  simp_rw [hA]
  rw [det_apply (B.submatrix _ id), Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [submatrix_apply, id, Function.comp, Units.smul_def, zsmul_eq_mul]
  ring

end Matrix

end

section


open Module

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι]

namespace OrthonormalBasis

theorem norm_det_eq' (b c : OrthonormalBasis ι 𝕜 E) (v : ι → E) :
    ‖b.toBasis.det v‖ = ‖c.toBasis.det v‖ := by
  rw [b.toBasis.det.eq_smul_basis_det c.toBasis, smul_apply, smul_eq_mul,
    norm_mul, c.coe_toBasis, b.det_to_matrix_orthonormalBasis c, one_mul]

private theorem norm_det_le_prod_norm_fin' {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 E)
    (v : Fin n → E) : ‖b.toBasis.det v‖ ≤ ∏ i, ‖v i‖ := by
  have : FiniteDimensional 𝕜 E := Module.Finite.of_basis b.toBasis
  have h : finrank 𝕜 E = Fintype.card (Fin n) := finrank_eq_card_basis b.toBasis
  set e := InnerProductSpace.gramSchmidtOrthonormalBasis h v
  rw [b.norm_det_eq' e, InnerProductSpace.gramSchmidtOrthonormalBasis_det, norm_prod]
  gcongr with i
  simpa [e.norm_eq_one i] using norm_inner_le_norm (𝕜 := 𝕜) (e i) (v i)

 
theorem norm_det_le_prod_norm' (b : OrthonormalBasis ι 𝕜 E) (v : ι → E) :
    ‖b.toBasis.det v‖ ≤ ∏ i, ‖v i‖ := by
  set σ := Fintype.equivFin ι
  have := norm_det_le_prod_norm_fin' (b.reindex σ) (v ∘ σ.symm)
  rw [reindex_toBasis, Module.Basis.det_reindex] at this
  simpa [Function.comp_assoc, Equiv.prod_comp σ.symm fun i ↦ ‖v i‖] using this

end OrthonormalBasis

namespace Matrix

 
theorem norm_det_le_prod_norm_rows (A : Matrix ι ι 𝕜) :
    ‖A.det‖ ≤ ∏ i, ‖(WithLp.toLp 2 (A i) : EuclideanSpace 𝕜 ι)‖ := by
  have h := (EuclideanSpace.basisFun ι 𝕜).norm_det_le_prod_norm'
    (fun i => (WithLp.toLp 2 (A i) : EuclideanSpace 𝕜 ι))
  convert h using 2
  rw [Module.Basis.det_apply, ← det_transpose]
  congr 1

 
theorem norm_det_le_of_entries (A : Matrix ι ι 𝕜) {M : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ M) :
    ‖A.det‖ ≤ (Real.sqrt (Fintype.card ι) * M) ^ Fintype.card ι := by
  refine (norm_det_le_prod_norm_rows A).trans ?_
  calc ∏ i, ‖(WithLp.toLp 2 (A i) : EuclideanSpace 𝕜 ι)‖
      ≤ ∏ _i : ι, Real.sqrt (Fintype.card ι) * M := by
        gcongr with i
        have hM : 0 ≤ M := (norm_nonneg _).trans (hA i i)
        rw [EuclideanSpace.norm_eq, show Real.sqrt (Fintype.card ι) * M =
          Real.sqrt (Fintype.card ι * M ^ 2) by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM]]
        apply Real.sqrt_le_sqrt
        calc ∑ j, ‖(WithLp.toLp 2 (A i) : EuclideanSpace 𝕜 ι) j‖ ^ 2 ≤ ∑ _j : ι, M ^ 2 := by
              gcongr with j; exact hA i j
          _ = Fintype.card ι * M ^ 2 := by simp
    _ = (Real.sqrt (Fintype.card ι) * M) ^ Fintype.card ι := by simp

end Matrix

namespace Matrix


theorem norm_det_le_of_le_mul (A : Matrix ι ι 𝕜) (a : ι → ι → ℝ) (c : ι → ℝ)
    (hc : ∀ j, 0 < c j) (hA : ∀ i j, ‖A i j‖ ≤ a i j * c j) :
    ‖A.det‖ ≤ (∏ i, Real.sqrt (∑ j, a i j ^ 2)) * ∏ j, c j := by
  set B : Matrix ι ι 𝕜 := A * diagonal fun j ↦ ((c j : ℝ) : 𝕜)⁻¹ with hB
  have hdet : A.det = B.det * ∏ j, ((c j : ℝ) : 𝕜) := by
    have hne : ∀ j, ((c j : ℝ) : 𝕜) ≠ 0 := fun j ↦ RCLike.ofReal_ne_zero.mpr (hc j).ne'
    rw [hB, det_mul, det_diagonal, mul_assoc, ← Finset.prod_mul_distrib]
    simp only [inv_mul_cancel₀ (hne _), Finset.prod_const_one, mul_one]
  have hBe : ∀ i j, ‖B i j‖ ≤ a i j := fun i j ↦ by
    rw [hB, mul_diagonal, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (hc j),
      ← div_eq_mul_inv, div_le_iff₀ (hc j)]
    exact hA i j
  rw [hdet, norm_mul, norm_prod]
  simp only [RCLike.norm_ofReal, abs_of_pos (hc _)]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ ↦ (hc j).le)
  refine (norm_det_le_prod_norm_rows B).trans ?_
  gcongr with i
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  gcongr with j
  exact hBe i j

end Matrix

end

section


open Finset Matrix Polynomial

namespace Laurent

variable {F : Type*} [Field F] [DecidableEq F]

 
theorem exists_det_pow_ne_zero (E : Finset F) {L : ℕ} (hE : L ≤ E.card) :
    ∀ (n : ℕ) (K : Fin n → ℕ), StrictMono K → (∀ i, K i < L) →
      ∃ a : Fin n → F, (∀ j, a j ∈ E) ∧ det (of fun i j => a j ^ K i) ≠ 0 := by
  intro n
  induction n with
  | zero => intro K _ _; exact ⟨Fin.elim0, fun j => j.elim0, by simp⟩
  | succ n ih =>
    intro K hK hKL
    obtain ⟨a', ha'E, ha'⟩ := ih (fun i => K i.castSucc) (hK.comp Fin.strictMono_castSucc)
      (fun i => hKL _)
    
    set c : Fin (n + 1) → F := fun i => (-1) ^ (i + Fin.last n : ℕ) *
      det (of fun (r : Fin n) (s : Fin n) => a' s ^ K (i.succAbove r))
    set p : F[X] := ∑ i, C (c i) * X ^ K i
    have hdet : ∀ z : F, det (of fun i j => (Fin.snoc a' z : Fin (n + 1) → F) j ^ K i) =
        p.eval z := by
      intro z
      rw [det_succ_column _ (Fin.last n)]
      simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, c]
      refine sum_congr rfl fun i _ => ?_
      simp only [of_apply, Fin.snoc_last, Fin.succAbove_last]
      have : (of fun i j => (Fin.snoc a' z : Fin (n + 1) → F) j ^ K i).submatrix i.succAbove
          Fin.castSucc = of fun r s => a' s ^ K (i.succAbove r) := by
        ext r s; simp
      rw [this]; ring_nf
    have hcoeff : p.coeff (K (Fin.last n)) = c (Fin.last n) := by
      simp only [p, finsetSum_coeff, coeff_C_mul_X_pow]
      rw [sum_eq_single (Fin.last n)]
      · simp
      · intro i _ hi; rw [ite_eq_right (fun h => hi (hK.injective h.symm))]
      · simp
    have hc : c (Fin.last n) ≠ 0 := by
      simp only [c, Fin.succAbove_last]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) ha'
    have hp : p ≠ 0 := fun h => hc (by rw [← hcoeff, h, coeff_zero])
    have hdeg : p.natDegree < L := by
      refine lt_of_le_of_lt ?_ (hKL (Fin.last n))
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      exact (natDegree_C_mul_X_pow_le _ _).trans (hK.monotone (Fin.le_last i))
    
    obtain ⟨z, hzE, hz⟩ : ∃ z ∈ E, p.eval z ≠ 0 := by
      by_contra! h
      have hsub : E ⊆ p.roots.toFinset := fun z hz => by
        simpa [Multiset.mem_toFinset, mem_roots hp] using h z hz
      have := (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' p))
      omega
    refine ⟨Fin.snoc a' z, fun j => ?_, by rw [hdet]; exact hz⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using hzE
    · simpa using ha'E j

omit [DecidableEq F] in
lemma coeff_mul_of_natDegree_le' {p q : F[X]} {m n : ℕ} (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ n) : (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [coeff_mul, sum_eq_single (m, n)]
  · rintro ⟨i, j⟩ hij hne
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    rcases lt_trichotomy i m with h | h | h
    · rw [coeff_eq_zero_of_natDegree_lt (show q.natDegree < j by omega), mul_zero]
    · exact absurd (Prod.ext h (by simp at hij ⊢; omega)) hne
    · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega), zero_mul]
  · intro h; simp at h

omit [DecidableEq F] in
 
lemma coeff_prod_sum_of_natDegree_le {ι : Type*} (s : Finset ι) (g : ι → F[X]) (d : ι → ℕ)
    (hg : ∀ i ∈ s, (g i).natDegree ≤ d i) :
    (∏ i ∈ s, g i).natDegree ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, g i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (g i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hg i (mem_insert_of_mem hi)
    have ha := hg a (mem_insert_self a s)
    rw [prod_insert has, sum_insert has, prod_insert has]
    exact ⟨natDegree_mul_le.trans (add_le_add ha h1), by rw [coeff_mul_of_natDegree_le' ha h1, h2]⟩

omit [DecidableEq F] in
 
lemma det_natDegree_coeff {n : ℕ} (e : Matrix (Fin n) (Fin n) F[X]) (m : Fin n → ℕ)
    (he : ∀ i j, (e i j).natDegree ≤ m i) :
    (det e).natDegree ≤ ∑ i, m i ∧
      (det e).coeff (∑ i, m i) = det (of fun i j => (e i j).coeff (m i)) := by
  have hσ : ∀ σ : Equiv.Perm (Fin n), ∑ i, m (σ i) = ∑ i, m i := fun σ =>
    Equiv.sum_comp σ m
  have hterm := fun σ : Equiv.Perm (Fin n) =>
    coeff_prod_sum_of_natDegree_le univ (fun i => e (σ i) i) (fun i => m (σ i))
      fun i _ => he _ _
  rw [det_apply, det_apply]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine natDegree_mul_le.trans ?_
    rw [← hσ σ]
    have : ((Equiv.Perm.sign σ : ℤ) : F[X]).natDegree = 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [this, zero_add]; exact (hterm σ).1
  · rw [finsetSum_coeff]
    refine sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, ← hσ σ]
    have : ((Equiv.Perm.sign σ : ℤ) : F[X]) = C ((Equiv.Perm.sign σ : ℤ) : F) := by simp
    rw [this, coeff_C_mul, (hterm σ).2]
    simp


theorem zero_lemma (K L R₁ R₂ S₁ S₂ : ℕ) (β α₁ α₂ : F) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (h1 : L ≤ ((range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card)
    (h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => (p.1 : F) + p.2 * β).card)
    (q : ℕ → F[X]) (hqK : ∀ ℓ, (q ℓ).natDegree ≤ K - 1) (hqL : ∀ ℓ, L ≤ ℓ → q ℓ = 0)
    (hq : ∃ ℓ, q ℓ ≠ 0) :
    ∃ r < R₁ + R₂ - 1, ∃ s < S₁ + S₂ - 1,
      ∑ ℓ ∈ range L, (q ℓ).eval ((r : F) + s * β) * (α₁ ^ r * α₂ ^ s) ^ ℓ ≠ 0 := by
  by_contra! hzero
  
  set T : Finset ℕ := (range L).filter fun ℓ => q ℓ ≠ 0
  set n := T.card
  set Kf : Fin n → ℕ := fun i => T.orderEmbOfFin rfl i
  have hKmono : StrictMono Kf := (T.orderEmbOfFin rfl).strictMono
  have hKmem : ∀ i, Kf i ∈ T := fun i => T.orderEmbOfFin_mem rfl i
  have hKL : ∀ i, Kf i < L := fun i => by have := hKmem i; simp [T] at this; exact this.1
  have hKq : ∀ i, q (Kf i) ≠ 0 := fun i => by have := hKmem i; simp [T] at this; exact this.2
  have hnL : n ≤ L := by
    simpa using card_le_card (filter_subset (fun ℓ => q ℓ ≠ 0) (range L))
  
  have hP : ∀ x y : F, ∑ ℓ ∈ range L, (q ℓ).eval x * y ^ ℓ = ∑ i, (q (Kf i)).eval x * y ^ Kf i := by
    intro x y
    rw [← sum_filter_of_ne (p := fun ℓ => q ℓ ≠ 0) (fun ℓ _ h hq0 => h (by simp [hq0]))]
    change ∑ ℓ ∈ T, _ = _
    rw [← T.map_orderEmbOfFin_univ rfl, sum_map]
    rfl
  
  set E := (range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2
  obtain ⟨a, haE, hB⟩ := exists_det_pow_ne_zero E h1 n Kf hKmono hKL
  choose pr hpr hpra using fun j => mem_image.mp (haE j)
  set x : Fin n → F := fun j => ((pr j).1 : F) + (pr j).2 * β
  
  set e : Matrix (Fin n) (Fin n) F[X] :=
    of fun i j => C (a j ^ Kf i) * taylor (x j) (q (Kf i))
  set m : Fin n → ℕ := fun i => (q (Kf i)).natDegree
  have he : ∀ i j, (e i j).natDegree ≤ m i := fun i j => by
    simp only [e, of_apply, m]
    exact natDegree_C_mul_le _ _ |>.trans (natDegree_taylor _ _).le
  obtain ⟨hdeg, hcoeff⟩ := det_natDegree_coeff e m he
  have hlead : det (of fun i j => (e i j).coeff (m i)) =
      (∏ i, (q (Kf i)).leadingCoeff) * det (of fun i j => a j ^ Kf i) := by
    have : (of fun i j => (e i j).coeff (m i)) =
        of fun i j => (q (Kf i)).leadingCoeff * a j ^ Kf i := by
      ext i j
      simp only [e, of_apply, m, coeff_C_mul, coeff_taylor_natDegree, leadingCoeff]
      ring_nf
    rw [this]
    have h := det_mul_column (fun i => (q (Kf i)).leadingCoeff) (of fun i j => a j ^ Kf i)
    simp only [of_apply] at h
    exact h
  have hΔ0 : det e ≠ 0 := by
    intro h
    rw [h, coeff_zero, hlead] at hcoeff
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => leadingCoeff_ne_zero.mpr (hKq i)) hB
      hcoeff.symm
  
  have hroot : ∀ r₀ < R₂, ∀ s₀ < S₂, (det e).eval ((r₀ : F) + s₀ * β) = 0 := by
    intro r₀ hr₀ s₀ hs₀
    rw [← coe_evalRingHom, RingHom.map_det]
    rw [← exists_vecMul_eq_zero_iff]
    refine ⟨fun i => (α₁ ^ r₀ * α₂ ^ s₀) ^ Kf i, ?_, ?_⟩
    · intro h
      rcases Nat.eq_zero_or_pos n with hn | hn
      · exact absurd hq (by
          push Not; intro ℓ
          by_contra hℓ
          by_cases hℓL : ℓ < L
          · have : ℓ ∈ T := by simp [T, hℓL, hℓ]
            have : 0 < n := card_pos.mpr ⟨ℓ, this⟩
            omega
          · exact hℓ (hqL ℓ (not_lt.mp hℓL)))
      · have := congrFun h ⟨0, hn⟩
        simp only [Pi.zero_apply] at this
        exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hα₁) (pow_ne_zero _ hα₂)) this
    · funext j
      simp only [vecMul, dotProduct, RingHom.mapMatrix_apply, map_apply, e, of_apply,
        coe_evalRingHom, eval_mul, eval_C, taylor_eval, Pi.zero_apply]
      have hj := hzero ((pr j).1 + r₀) (by
          have := (mem_product.mp (hpr j)).1; simp at this; omega)
        ((pr j).2 + s₀) (by have := (mem_product.mp (hpr j)).2; simp at this; omega)
      rw [hP] at hj
      rw [← hj]
      refine sum_congr rfl fun i _ => ?_
      rw [← hpra j]
      simp only [x]
      push_cast
      ring
  
  set Z := (range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => (p.1 : F) + p.2 * β
  have hsub : Z ⊆ (det e).roots.toFinset := by
    intro z hz
    obtain ⟨⟨r₀, s₀⟩, hrs, rfl⟩ := mem_image.mp hz
    simp only [mem_product, mem_range] at hrs
    simp [Multiset.mem_toFinset, mem_roots hΔ0, IsRoot, hroot r₀ hrs.1 s₀ hrs.2]
  have hcard := (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  have hsum : ∑ i, m i ≤ (K - 1) * L := by
    calc ∑ i, m i ≤ ∑ _i : Fin n, (K - 1) := sum_le_sum fun i _ => hqK _
      _ = n * (K - 1) := by simp
      _ ≤ (K - 1) * L := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hnL
  omega


noncomputable def binomPoly (b : F) (k : ℕ) : F[X] :=
  (descPochhammer F k).comp (C b * X) * C ((k.factorial : F)⁻¹)

omit [DecidableEq F] in
lemma natDegree_binomPoly_le (b : F) (k : ℕ) : (binomPoly b k).natDegree ≤ k := by
  unfold binomPoly
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, add_zero]
  refine natDegree_comp_le.trans ?_
  have : (C b * X).natDegree ≤ 1 := (natDegree_C_mul_le b X).trans natDegree_X_le
  calc (descPochhammer F k).natDegree * (C b * X).natDegree ≤ k * 1 := by
        gcongr; exact (descPochhammer_natDegree F k).le
    _ = k := mul_one k

omit [DecidableEq F] in
lemma coeff_binomPoly [CharZero F] {b : F} (hb : b ≠ 0) (k : ℕ) :
    (binomPoly b k).coeff k = b ^ k * (k.factorial : F)⁻¹ := by
  unfold binomPoly
  rw [coeff_mul_C]
  congr 1
  have h1 : (C b * X).natDegree = 1 := natDegree_C_mul_X b hb
  have hdeg : ((descPochhammer F k).comp (C b * X)).natDegree = k := by
    rw [natDegree_comp, h1, descPochhammer_natDegree, mul_one]
  rw [show ((descPochhammer F k).comp (C b * X)).coeff k =
      ((descPochhammer F k).comp (C b * X)).leadingCoeff by rw [leadingCoeff, hdeg],
    leadingCoeff_comp (by rw [h1]; norm_num), (monic_descPochhammer F k).leadingCoeff, one_mul,
    descPochhammer_natDegree, leadingCoeff_C_mul_X]

omit [DecidableEq F] in
lemma eval_binomPoly [CharZero F] {b : F} (n k : ℕ) (x : F) (hx : b * x = n) :
    (binomPoly b k).eval x = (n.choose k : F) := by
  unfold binomPoly
  rw [eval_mul, eval_comp, eval_C, eval_mul, eval_C, eval_X, hx,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have : (k.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ this, one_mul]


theorem rows_independent [CharZero F] (K L R₁ R₂ S₁ S₂ b₁ b₂ : ℕ) (hb₂ : 0 < b₂)
    (α₁ α₂ : F) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (h1 : L ≤ ((range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card)
    (h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : F)).card)
    (c : ℕ → ℕ → F)
    (hc : ∀ r < R₁ + R₂ - 1, ∀ s < S₁ + S₂ - 1, ∑ ℓ ∈ range L, ∑ k ∈ range K,
      c k ℓ * ((r * b₂ + s * b₁).choose k : F) * (α₁ ^ r * α₂ ^ s) ^ ℓ = 0) :
    ∀ k < K, ∀ ℓ < L, c k ℓ = 0 := by
  by_contra! hne
  obtain ⟨k₀, hk₀, ℓ₀, hℓ₀, hc₀⟩ := hne
  have hb : (b₂ : F) ≠ 0 := by exact_mod_cast hb₂.ne'
  set β : F := b₁ / b₂
  set q : ℕ → F[X] := fun ℓ =>
    if ℓ < L then ∑ k ∈ range K, C (c k ℓ) * binomPoly (b₂ : F) k else 0
  have hqK : ∀ ℓ, (q ℓ).natDegree ≤ K - 1 := by
    intro ℓ
    simp only [q]
    split_ifs
    · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      refine natDegree_C_mul_le _ _ |>.trans ((natDegree_binomPoly_le _ k).trans ?_)
      simp at hk; omega
    · simp
  have hqL : ∀ ℓ, L ≤ ℓ → q ℓ = 0 := fun ℓ h => by simp [q, not_lt.mpr h]
  have hq : ∃ ℓ, q ℓ ≠ 0 := by
    refine ⟨ℓ₀, fun h0 => ?_⟩
    set A := (range K).filter fun k => c k ℓ₀ ≠ 0
    have hA : A.Nonempty := ⟨k₀, by simp [A, hk₀, hc₀]⟩
    set km := A.max' hA
    have hkm : km ∈ A := A.max'_mem hA
    simp only [A, mem_filter, mem_range] at hkm
    have hcoeff := congrArg (fun p => p.coeff km) h0
    simp only [q, ite_eq_left hℓ₀, finsetSum_coeff, coeff_C_mul, coeff_zero] at hcoeff
    rw [sum_eq_single km] at hcoeff
    · rw [coeff_binomPoly hb] at hcoeff
      exact mul_ne_zero hkm.2 (mul_ne_zero (pow_ne_zero _ hb)
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))) hcoeff
    · intro k hk hkne
      rcases lt_or_gt_of_ne hkne with h | h
      · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_binomPoly_le _ k).trans_lt h), mul_zero]
      · have : c k ℓ₀ = 0 := by
          by_contra hck
          have : k ≤ km := A.le_max' k (by simp [A]; exact ⟨by simpa using hk, hck⟩)
          omega
        rw [this, zero_mul]
    · intro h; simp at h; omega
  
  have h2' : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => (p.1 : F) + p.2 * β).card := by
    have : ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => (p.1 : F) + p.2 * β) =
        (((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : F)).image
          fun x : F => x / (b₂ : F)) := by
      rw [image_image]
      refine image_congr fun p _ => ?_
      simp only [Function.comp, β]
      push_cast
      field_simp
    rw [this, card_image_of_injective _ (fun x y h => (div_left_inj₀ hb).mp h)]
    exact h2
  obtain ⟨r, hr, s, hs, hP⟩ := zero_lemma K L R₁ R₂ S₁ S₂ β α₁ α₂ hα₁ hα₂ h1 h2' q hqK hqL hq
  apply hP
  rw [← hc r hr s hs]
  refine sum_congr rfl fun ℓ hℓ => ?_
  simp only [q, ite_eq_left (mem_range.mp hℓ), eval_finsetSum, eval_mul, eval_C, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [eval_binomPoly (r * b₂ + s * b₁) k _ (by simp only [β]; push_cast; field_simp)]

end Laurent

end

section


namespace Matrix

variable {F : Type*} [Field F] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

theorem exists_det_submatrix_ne_zero (A : Matrix m n F) (hA : LinearIndependent F A.row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' F A.col
  have : Fintype κ := Fintype.ofInjective a ha
  have hcard : Fintype.card κ = Fintype.card m := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan,
      ← rank_eq_finrank_span_cols, hA.rank_matrix]
  let e : m ≃ κ := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hB : LinearIndependent F (A.submatrix id (a ∘ e)).col := hli.comp e e.injective
  rw [linearIndependent_col_iff_isUnit, isUnit_iff_isUnit_det] at hB
  exact hB.ne_zero

end Matrix

namespace Laurent

open Finset

variable {F : Type*} [Field F] [DecidableEq F]


def laurentMatrix (K L R S b₁ b₂ : ℕ) (α₁ α₂ : F) : Matrix (Fin K × Fin L) (Fin R × Fin S) F :=
  fun i j ↦ ((j.1.val * b₂ + j.2.val * b₁).choose i.1.val : F) * (α₁ ^ j.1.val * α₂ ^ j.2.val) ^ i.2.val

 
theorem laurentMatrix_rows_independent [CharZero F] (K L R₁ R₂ S₁ S₂ b₁ b₂ : ℕ) (hb₂ : 0 < b₂)
    (α₁ α₂ : F) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (h1 : L ≤ ((range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card)
    (h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : F)).card) :
    LinearIndependent F (laurentMatrix K L (R₁ + R₂ - 1) (S₁ + S₂ - 1) b₁ b₂ α₁ α₂).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set c : ℕ → ℕ → F := fun k ℓ ↦ if h : k < K ∧ ℓ < L then g (⟨k, h.1⟩, ⟨ℓ, h.2⟩) else 0 with hcdef
  have key := rows_independent K L R₁ R₂ S₁ S₂ b₁ b₂ hb₂ α₁ α₂ hα₁ hα₂ h1 h2 c (fun r hr s hs ↦ by
    have := congrFun hg (⟨r, hr⟩, ⟨s, hs⟩)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, laurentMatrix,
      Pi.zero_apply, Fintype.sum_prod_type] at this
    rw [Finset.sum_comm] at this
    rw [← this, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ c k ℓ * _ * _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [hcdef, k.isLt, ℓ.isLt, mul_assoc])
  rintro ⟨k, ℓ⟩
  simpa [hcdef, k.isLt, ℓ.isLt] using key k k.isLt ℓ ℓ.isLt


theorem exists_laurent_minor_ne_zero [CharZero F] (K L R₁ R₂ S₁ S₂ b₁ b₂ : ℕ) (hb₂ : 0 < b₂)
    (α₁ α₂ : F) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (h1 : L ≤ ((range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card)
    (h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : F)).card) :
    ∃ f : Fin K × Fin L → Fin (R₁ + R₂ - 1) × Fin (S₁ + S₂ - 1), Function.Injective f ∧
      ((laurentMatrix K L (R₁ + R₂ - 1) (S₁ + S₂ - 1) b₁ b₂ α₁ α₂).submatrix id f).det ≠ 0 :=
  Matrix.exists_det_submatrix_ne_zero _
    (laurentMatrix_rows_independent K L R₁ R₂ S₁ S₂ b₁ b₂ hb₂ α₁ α₂ hα₁ hα₂ h1 h2)

end Laurent

end

section


open NumberField Height Finset

namespace Laurent

variable {K : Type*} [Field K] [NumberField K]

 
lemma hasFiniteMulSupport_max_finitePlace (x : K) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v x) 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteMulSupport]
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun v hv ↦ ?_
  simp only [Function.mem_mulSupport] at hv ⊢
  intro h
  exact hv (by rw [h, max_self])

omit [Field K] [NumberField K] in
 
noncomputable def gauge {F : Type*} [FunLike F K ℝ] (v : F) (γ₁ γ₂ : K) (a b : ℕ) : ℝ :=
  max (v γ₁) 1 ^ a * max (v γ₂) 1 ^ b

omit [Field K] [NumberField K] in
lemma one_le_gauge {F : Type*} [FunLike F K ℝ] (v : F) (γ₁ γ₂ : K) (a b : ℕ) :
    1 ≤ gauge v γ₁ γ₂ a b :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (le_max_right _ _))
    (one_le_pow₀ (le_max_right _ _))

 
lemma prod_gauge_eq (γ₁ γ₂ : K) (a b : ℕ) :
    (∏ w : InfinitePlace K, gauge w γ₁ γ₂ a b ^ w.mult) * ∏ᶠ v : FinitePlace K, gauge v γ₁ γ₂ a b =
      mulHeight₁ γ₁ ^ a * mulHeight₁ γ₂ ^ b := by
  have h1 := hasFiniteMulSupport_max_finitePlace γ₁
  have h2 := hasFiniteMulSupport_max_finitePlace γ₂
  simp only [gauge, NumberField.mulHeight₁_eq, mul_pow, Finset.prod_mul_distrib,
    finprod_pow h1, finprod_pow h2, ← pow_mul]
  have h1' : Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v γ₁) 1 ^ a := h1.pow a
  have h2' : Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v γ₂) 1 ^ b := h2.pow b
  rw [finprod_mul_distrib h1' h2']
  simp only [pow_mul', Finset.prod_pow]
  ring

 
theorem one_le_of_place_bounds {β : K} (hβ : β ≠ 0) (w₀ : InfinitePlace K) {C : ℝ} (hC : 0 ≤ C)
    (γ₁ γ₂ : K) (a b : ℕ)
    (hfin : ∀ v : FinitePlace K, v β ≤ gauge v γ₁ γ₂ a b)
    (harch : ∀ w : InfinitePlace K, w ≠ w₀ → w β ≤ C * gauge w γ₁ γ₂ a b) :
    1 ≤ w₀ β ^ w₀.mult * C ^ (Module.finrank ℚ K - w₀.mult) *
      (mulHeight₁ γ₁ ^ a * mulHeight₁ γ₂ ^ b) := by
  classical
  have hpf := prod_abs_eq_one hβ
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀)] at hpf
  have hD : ∑ w ∈ univ.erase w₀, w.mult = Module.finrank ℚ K - w₀.mult := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ w₀),
      Nat.add_sub_cancel_left]
  
  have hF : ∏ᶠ v : FinitePlace K, v β ≤ ∏ᶠ v : FinitePlace K, gauge v γ₁ γ₂ a b :=
    finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hβ) (fun v ↦ by positivity)
      ((hasFiniteMulSupport_max_finitePlace γ₁).pow a |>.mul
        ((hasFiniteMulSupport_max_finitePlace γ₂).pow b)) hfin
  
  have hA : ∏ w ∈ univ.erase w₀, w β ^ w.mult ≤
      C ^ (Module.finrank ℚ K - w₀.mult) * ∏ w ∈ univ.erase w₀, gauge w γ₁ γ₂ a b ^ w.mult := by
    rw [← hD, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    gcongr with w hw
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (harch w (Finset.ne_of_mem_erase hw)) _
  have hG : ∏ w ∈ univ.erase w₀, gauge w γ₁ γ₂ a b ^ w.mult ≤
      ∏ w : InfinitePlace K, gauge w γ₁ γ₂ a b ^ w.mult := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀)]
    exact le_mul_of_one_le_left
      (Finset.prod_nonneg fun w _ ↦ pow_nonneg (zero_le_one.trans (one_le_gauge ..)) _)
      (one_le_pow₀ (one_le_gauge ..))
  have hFnn : 0 ≤ ∏ᶠ v : FinitePlace K, v β := finprod_nonneg fun v ↦ by positivity
  calc (1 : ℝ) = w₀ β ^ w₀.mult * ((∏ w ∈ univ.erase w₀, w β ^ w.mult) *
        ∏ᶠ v : FinitePlace K, v β) := by rw [← hpf]; ring
    _ ≤ w₀ β ^ w₀.mult * ((C ^ (Module.finrank ℚ K - w₀.mult) *
        ∏ w : InfinitePlace K, gauge w γ₁ γ₂ a b ^ w.mult) *
        ∏ᶠ v : FinitePlace K, gauge v γ₁ γ₂ a b) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul (hA.trans (by gcongr)) hF hFnn ?_) (by positivity)
      exact mul_nonneg (by positivity)
        (Finset.prod_nonneg fun w _ ↦ pow_nonneg (zero_le_one.trans (one_le_gauge ..)) _)
    _ = _ := by rw [← prod_gauge_eq γ₁ γ₂ a b]; ring

end Laurent

namespace Laurent

variable {K : Type*} [Field K] [NumberField K]

 
theorem abv_det_le_of_isNonarchimedean {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : AbsoluteValue F ℝ) (hv : IsNonarchimedean v) (A : Matrix ι ι F) (c : ι → ℝ)
    (hA : ∀ i j, v (A i j) ≤ c j) : v A.det ≤ ∏ j, c j := by
  have hc : ∀ j, 0 ≤ c j := fun j ↦ (v.nonneg _).trans (hA j j)
  rw [Matrix.det_apply']
  refine (hv.apply_sum_univ_le).trans (ciSup_le fun σ ↦ ?_)
  rw [map_mul, map_prod]
  calc v (((Equiv.Perm.sign σ : ℤ) : F)) * ∏ i, v (A (σ i) i) ≤ 1 * ∏ j, c j := by
        refine mul_le_mul (hv.apply_intCast_le_one (by simp) v.map_one v.map_neg) ?_ (Finset.prod_nonneg fun i _ ↦ v.nonneg _)
          zero_le_one
        exact Finset.prod_le_prod₀ (fun i _ ↦ v.nonneg _) fun i _ ↦ hA (σ i) i
    _ = ∏ j, c j := one_mul _

omit [Field K] [NumberField K] in
lemma pow_le_max_pow {F : Type*} [FunLike F K ℝ] (v : F) (hv : ∀ x, 0 ≤ v x) (x : K) {e E : ℕ}
    (h : e ≤ E) : v x ^ e ≤ max (v x) 1 ^ E :=
  (pow_le_pow_left₀ (hv x) (le_max_left _ _) e).trans (pow_le_pow_right₀ (le_max_right _ _) h)

omit [Field K] [NumberField K] in
lemma prod_gauge {F : Type*} [FunLike F K ℝ] {ι : Type*} [Fintype ι] (v : F) (γ₁ γ₂ : K)
    (E₁ E₂ : ι → ℕ) : ∏ j, gauge v γ₁ γ₂ (E₁ j) (E₂ j) = gauge v γ₁ γ₂ (∑ j, E₁ j) (∑ j, E₂ j) := by
  simp [gauge, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]


theorem one_le_det_liouville {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι K)
    (z : ι → ι → ℤ) (γ₁ γ₂ : K) (e₁ e₂ : ι → ι → ℕ) (E₁ E₂ : ι → ℕ)
    (hA : ∀ i j, A i j = (z i j : K) * γ₁ ^ e₁ i j * γ₂ ^ e₂ i j)
    (he₁ : ∀ i j, e₁ i j ≤ E₁ j) (he₂ : ∀ i j, e₂ i j ≤ E₂ j) (hdet : A.det ≠ 0)
    (w₀ : InfinitePlace K) :
    1 ≤ w₀ A.det ^ w₀.mult *
      (∏ i, Real.sqrt (∑ j, ((z i j : ℝ)) ^ 2)) ^ (Module.finrank ℚ K - w₀.mult) *
      (mulHeight₁ γ₁ ^ (∑ j, E₁ j) * mulHeight₁ γ₂ ^ (∑ j, E₂ j)) := by
  refine one_le_of_place_bounds hdet w₀ (Finset.prod_nonneg fun i _ ↦ Real.sqrt_nonneg _) γ₁ γ₂ _ _
    (fun v ↦ ?_) (fun w _ ↦ ?_)
  · rw [← prod_gauge]
    have hv : IsNonarchimedean v.val := fun x y ↦ FinitePlace.add_le v x y
    refine abv_det_le_of_isNonarchimedean v.val hv A _ fun i j ↦ ?_
    rw [hA, map_mul, map_mul, map_pow, map_pow]
    calc v.val (z i j) * v.val γ₁ ^ e₁ i j * v.val γ₂ ^ e₂ i j
        ≤ 1 * max (v γ₁) 1 ^ E₁ j * max (v γ₂) 1 ^ E₂ j := by
          gcongr
          · exact hv.apply_intCast_le_one (by simp) v.val.map_one v.val.map_neg
          · exact pow_le_max_pow v (fun x ↦ (v.val.nonneg x)) γ₁ (he₁ i j)
          · exact pow_le_max_pow v (fun x ↦ (v.val.nonneg x)) γ₂ (he₂ i j)
      _ = gauge v γ₁ γ₂ (E₁ j) (E₂ j) := by simp [gauge]
  · rw [← prod_gauge, ← InfinitePlace.norm_embedding_eq, RingHom.map_det]
    refine (Matrix.norm_det_le_of_le_mul (𝕜 := ℂ) _ (fun i j ↦ |(z i j : ℝ)|)
      (fun j ↦ gauge w γ₁ γ₂ (E₁ j) (E₂ j))
      (fun j ↦ zero_lt_one.trans_le (one_le_gauge w γ₁ γ₂ _ _)) fun i j ↦ ?_).trans_eq ?_
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, hA, map_mul, map_pow, map_intCast,
        norm_mul, norm_pow, Complex.norm_intCast, InfinitePlace.norm_embedding_eq, gauge, mul_assoc]
      gcongr
      · exact pow_le_max_pow w (fun x ↦ w.val.nonneg x) γ₁ (he₁ i j)
      · exact pow_le_max_pow w (fun x ↦ w.val.nonneg x) γ₂ (he₂ i j)
    simp [sq_abs]

end Laurent

end

section


open NumberField Height

namespace Laurent

variable {𝕂 : Type*} [Field 𝕂] [NumberField 𝕂]

theorem one_le_laurent_minor {K L R S : ℕ} (b₁ b₂ : ℕ) (α₁ α₂ : 𝕂)
    (f : Fin K × Fin L → Fin R × Fin S)
    (hΔ : ((laurentMatrix K L R S b₁ b₂ α₁ α₂).submatrix id f).det ≠ 0) (w₀ : InfinitePlace 𝕂) :
    1 ≤ w₀ ((laurentMatrix K L R S b₁ b₂ α₁ α₂).submatrix id f).det ^ w₀.mult *
      (∏ i : Fin K × Fin L, Real.sqrt (∑ j, (((f j).1.val * b₂ + (f j).2.val * b₁).choose i.1.val : ℝ) ^ 2)) ^
        (Module.finrank ℚ 𝕂 - w₀.mult) *
      (mulHeight₁ α₁ ^ (∑ j : Fin K × Fin L, (L - 1) * (f j).1.val) *
        mulHeight₁ α₂ ^ (∑ j : Fin K × Fin L, (L - 1) * (f j).2.val)) := by
  have := one_le_det_liouville ((laurentMatrix K L R S b₁ b₂ α₁ α₂).submatrix id f)
    (fun i j ↦ (((f j).1.val * b₂ + (f j).2.val * b₁).choose i.1.val : ℤ)) α₁ α₂
    (fun i j ↦ i.2.val * (f j).1.val) (fun i j ↦ i.2.val * (f j).2.val)
    (fun j ↦ (L - 1) * (f j).1.val) (fun j ↦ (L - 1) * (f j).2.val)
    (fun i j ↦ by
      simp only [Matrix.submatrix_apply, id, laurentMatrix, mul_pow, ← pow_mul]
      push_cast; ring_nf)
    (fun i j ↦ Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt i.2.isLt))
    (fun i j ↦ Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt i.2.isLt)) hΔ w₀
  simpa using this


lemma sqrt_sum_choose_sq_le {ι : Type*} [Fintype ι] (n : ι → ℕ) (k : ℕ) {X : ℝ}
    (hX : 0 ≤ X) (hn : ∀ j, (n j : ℝ) ≤ X) :
    Real.sqrt (∑ j, ((n j).choose k : ℝ) ^ 2) ≤
      Real.sqrt (Fintype.card ι) * (X ^ k / k.factorial) := by
  have hc : ∀ j, ((n j).choose k : ℝ) ≤ X ^ k / k.factorial := fun j ↦
    (Nat.choose_le_pow_div k (n j)).trans (by gcongr; exact hn j)
  have h0 : 0 ≤ X ^ k / k.factorial := by positivity
  rw [show Real.sqrt (Fintype.card ι) * (X ^ k / k.factorial) =
      Real.sqrt (Fintype.card ι * (X ^ k / k.factorial) ^ 2) by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq h0]]
  apply Real.sqrt_le_sqrt
  calc ∑ j, ((n j).choose k : ℝ) ^ 2 ≤ ∑ _j : ι, (X ^ k / k.factorial) ^ 2 := by
        gcongr with j; exact hc j
    _ = _ := by simp


theorem one_le_laurent_minor' {K L R S : ℕ} (b₁ b₂ : ℕ) (α₁ α₂ : 𝕂)
    (f : Fin K × Fin L → Fin R × Fin S)
    (hΔ : ((laurentMatrix K L R S b₁ b₂ α₁ α₂).submatrix id f).det ≠ 0) (w₀ : InfinitePlace 𝕂)
    {X : ℝ} (hX : 0 ≤ X) (hx : ∀ j, (((f j).1.val * b₂ + (f j).2.val * b₁ : ℕ) : ℝ) ≤ X) :
    1 ≤ w₀ ((laurentMatrix K L R S b₁ b₂ α₁ α₂).submatrix id f).det ^ w₀.mult *
      (∏ i : Fin K × Fin L, Real.sqrt (K * L) * (X ^ i.1.val / i.1.val.factorial)) ^
        (Module.finrank ℚ 𝕂 - w₀.mult) *
      (mulHeight₁ α₁ ^ (∑ j : Fin K × Fin L, (L - 1) * (f j).1.val) *
        mulHeight₁ α₂ ^ (∑ j : Fin K × Fin L, (L - 1) * (f j).2.val)) := by
  refine (one_le_laurent_minor b₁ b₂ α₁ α₂ f hΔ w₀).trans ?_
  gcongr with i
  · have := sqrt_sum_choose_sq_le (fun j : Fin K × Fin L ↦ (f j).1.val * b₂ + (f j).2.val * b₁)
      i.1.val hX hx
    simpa [Fintype.card_prod, Fintype.card_fin] using this

end Laurent

end

section


open Finset Matrix Filter Topology Metric

namespace Laurent


lemma card_mul_pred_le_two_mul_sum (s : Finset ℕ) : s.card * (s.card - 1) ≤ 2 * ∑ x ∈ s, x := by
  refine Finset.induction_on_max s (by simp) ?_
  intro a s ha ih
  have has : a ∉ s := fun h => lt_irrefl a (ha a h)
  have hcard : s.card ≤ a := by
    have : s ⊆ range a := fun x hx => mem_range.mpr (ha x hx)
    simpa using card_le_card this
  rw [card_insert_of_notMem has, sum_insert has]
  rcases Nat.eq_zero_or_pos s.card with h | h
  · simp [h]
  · have : (s.card + 1) * (s.card + 1 - 1) = s.card * (s.card - 1) + 2 * s.card := by
      cases hc : s.card with
      | zero => omega
      | succ c => simp; ring
    omega

lemma two_mul_sum_ge_of_injective {ν N : ℕ} {f : Fin ν → Fin N} (hf : Function.Injective f) :
    ν * (ν - 1) ≤ 2 * ∑ i, (f i : ℕ) := by
  have hinj : Function.Injective (fun i => (f i : ℕ)) := fun i j h => hf (Fin.ext h)
  have := card_mul_pred_le_two_mul_sum (univ.image fun i => (f i : ℕ))
  rwa [card_image_of_injective _ hinj, card_univ, Fintype.card_fin,
    sum_image (fun i _ j _ h => hinj h)] at this


lemma order_prod_add_sub {ι : Type*} [DecidableEq ι] (s : Finset ι) (P E : ι → ℂ → ℂ)
    (hP : ∀ i, AnalyticAt ℂ (P i) 0) (hE : ∀ i, AnalyticAt ℂ (E i) 0) {N : ℕ}
    (hN : ∀ i, (N : ℕ∞) ≤ analyticOrderAt (E i) 0) :
    (N : ℕ∞) ≤ analyticOrderAt (fun z => ∏ i ∈ s, (P i z + E i z) - ∏ i ∈ s, P i z) 0 := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, sub_self]; rw [analyticOrderAt_eq_top.mpr (Eventually.of_forall fun _ => rfl)]; exact le_top
  | insert a s has ih =>
    have hfun : (fun z => ∏ i ∈ insert a s, (P i z + E i z) - ∏ i ∈ insert a s, P i z) =
        (fun z => (P a z + E a z) * (∏ i ∈ s, (P i z + E i z) - ∏ i ∈ s, P i z)) +
          (fun z => E a z * ∏ i ∈ s, P i z) := by
      funext z; simp only [prod_insert has, Pi.add_apply]; ring
    rw [hfun]
    have hA1 : AnalyticAt ℂ (fun z => P a z + E a z) 0 := (hP a).add (hE a)
    have hA2 : AnalyticAt ℂ (fun z => ∏ i ∈ s, (P i z + E i z) - ∏ i ∈ s, P i z) 0 :=
      (Finset.analyticAt_fun_prod _ fun i _ => (hP i).add (hE i)).sub
        (Finset.analyticAt_fun_prod _ fun i _ => hP i)
    have hA3 : AnalyticAt ℂ (fun z => ∏ i ∈ s, P i z) 0 :=
      Finset.analyticAt_fun_prod _ fun i _ => hP i
    refine le_trans ?_ le_analyticOrderAt_add
    refine le_min ?_ ?_
    · rw [show (fun z => (P a z + E a z) * (∏ i ∈ s, (P i z + E i z) - ∏ i ∈ s, P i z)) =
        (fun z => P a z + E a z) * (fun z => ∏ i ∈ s, (P i z + E i z) - ∏ i ∈ s, P i z) from rfl,
        analyticOrderAt_mul hA1 hA2]
      exact le_add_left ih
    · rw [show (fun z => E a z * ∏ i ∈ s, P i z) = E a * (fun z => ∏ i ∈ s, P i z) from rfl,
        analyticOrderAt_mul (hE a) hA3]
      exact le_add_right (hN a)

lemma order_sum_ge {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ) (_hF : ∀ i, AnalyticAt ℂ (F i) 0)
    {N : ℕ∞} (hN : ∀ i ∈ s, N ≤ analyticOrderAt (F i) 0) :
    N ≤ analyticOrderAt (fun z => ∑ i ∈ s, F i z) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; rw [analyticOrderAt_eq_top.mpr (Eventually.of_forall fun _ => rfl)]; exact le_top
  | insert a s has ih =>
    have : (fun z => ∑ i ∈ insert a s, F i z) = F a + fun z => ∑ i ∈ s, F i z := by
      funext z; simp [sum_insert has]
    rw [this]
    exact le_trans (le_min (hN a (mem_insert_self a s))
      (ih fun i hi => hN i (mem_insert_of_mem hi))) le_analyticOrderAt_add

lemma order_le_const_mul (a : ℂ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    analyticOrderAt g 0 ≤ analyticOrderAt (fun z => a * g z) 0 :=
  calc analyticOrderAt g 0 ≤ analyticOrderAt (fun _ => a) 0 + analyticOrderAt g 0 := le_add_self
    _ = analyticOrderAt ((fun _ => a) * g) 0 := (analyticOrderAt_mul analyticAt_const hg).symm
    _ = _ := rfl


variable {ν : ℕ}

 
lemma order_det_poly (N : ℕ) (c : Fin ν → Fin N → ℂ) (ζ : Fin ν → ℂ) :
    ((ν * (ν - 1) / 2 : ℕ) : ℕ∞) ≤ analyticOrderAt
      (fun z : ℂ => det (of fun i j => ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ))) 0 := by
  set C := ν * (ν - 1) / 2
  
  have hfac : ∀ z : ℂ, (of fun i j => ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ)) =
      (of fun i (k : Fin N) => c i k * z ^ (k : ℕ)) * (of fun (k : Fin N) j => ζ j ^ (k : ℕ)) := by
    intro z; ext i j
    change (∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ)) =
      ∑ k : Fin N, (c i k * z ^ (k : ℕ)) * ζ j ^ (k : ℕ)
    simp only [mul_pow, mul_assoc]
  have hexp : ∀ z : ℂ, det (of fun i j => ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ)) =
      ∑ f : Fin ν → Fin N, if Function.Injective f then
        z ^ C * (z ^ (∑ i, (f i : ℕ) - C) *
          (det (of fun i i' => c i (f i')) * ∏ i, ζ i ^ (f i : ℕ))) else 0 := by
    intro z
    rw [hfac, det_mul_eq_sum_fun]
    refine sum_congr rfl fun f _ => ?_
    split_ifs with hf
    · have hsub : (of fun i (k : Fin N) => c i k * z ^ (k : ℕ)).submatrix id f =
          of fun i i' => z ^ (f i' : ℕ) * c i (f i') := by
        ext i i'; simp [mul_comm]
      have hrow := det_mul_row (fun i' => z ^ (f i' : ℕ)) (of fun i i' => c i (f i'))
      simp only [of_apply] at hrow
      rw [hsub, hrow, prod_pow_eq_pow_sum]
      have hC : C ≤ ∑ i, (f i : ℕ) := by
        have := two_mul_sum_ge_of_injective hf; omega
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hC]
      simp only [of_apply]
      ring
    · rw [det_submatrix_id_eq_zero_of_not_injective _ hf, zero_mul]
  rw [show (fun z : ℂ => det (of fun i j => ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ))) = _ from
    funext hexp]
  refine order_sum_ge _ _ (fun f => by split_ifs <;> fun_prop) fun f _ => ?_
  split_ifs with hf
  · rw [natCast_le_analyticOrderAt (by fun_prop)]
    exact ⟨fun z => z ^ (∑ i, (f i : ℕ) - C) *
      (det (of fun i i' => c i (f i')) * ∏ i, ζ i ^ (f i : ℕ)), by fun_prop,
      Eventually.of_forall fun z => by rw [sub_zero, smul_eq_mul]⟩
  · rw [analyticOrderAt_eq_top.mpr (Eventually.of_forall fun _ => rfl)]; exact le_top

 
theorem analyticOrderAt_det_ge (φ : Fin ν → ℂ → ℂ) (hφ : ∀ i, Differentiable ℂ (φ i))
    (ζ : Fin ν → ℂ) :
    ((ν * (ν - 1) / 2 : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z : ℂ => det (of fun i j => φ i (z * ζ j))) 0 := by
  set N := ν * (ν - 1) / 2
  have hφa : ∀ i w, AnalyticAt ℂ (φ i) w := fun i w => (hφ i).analyticAt w
  choose F hF hFeq using fun i => (hφa i 0).exists_eq_sum_add_pow_mul N
  set c : Fin ν → Fin N → ℂ := fun i k => iteratedDeriv k (φ i) 0 / (k : ℕ).factorial
  set P : Fin ν → Fin ν → ℂ → ℂ := fun i j z => ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ)
  set E : Fin ν → Fin ν → ℂ → ℂ := fun i j z => (z * ζ j) ^ N * F i (z * ζ j)
  have hsplit : ∀ i j z, φ i (z * ζ j) = P i j z + E i j z := by
    intro i j z
    rw [hFeq i (z * ζ j)]
    simp only [P, E, c, smul_eq_mul]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun k => (z * ζ j) ^ k / (k.factorial : ℂ) *
      iteratedDeriv k (φ i) 0) N]
    exact sum_congr rfl fun k _ => by ring
  have hPa : ∀ i j, AnalyticAt ℂ (P i j) 0 := fun i j =>
    Finset.analyticAt_fun_sum _ fun k _ => by fun_prop
  have hFa : ∀ i j, AnalyticAt ℂ (fun z => F i (z * ζ j)) 0 := fun i j => by
    exact AnalyticAt.comp_of_eq (hF i) (by fun_prop) (by simp)
  have hEa : ∀ i j, AnalyticAt ℂ (E i j) 0 := fun i j => by
    simp only [E]; exact (by fun_prop : AnalyticAt ℂ (fun z => (z * ζ j) ^ N) 0).mul (hFa i j)
  have hEo : ∀ i j, (N : ℕ∞) ≤ analyticOrderAt (E i j) 0 := fun i j => by
    rw [natCast_le_analyticOrderAt (hEa i j)]
    refine ⟨fun z => ζ j ^ N * F i (z * ζ j), analyticAt_const.mul (hFa i j),
      Eventually.of_forall fun z => ?_⟩
    simp only [E, sub_zero, smul_eq_mul, mul_pow]; ring
  
  have hΔ : (fun z : ℂ => det (of fun i j => φ i (z * ζ j))) =
      (fun z => det (of fun i j => P i j z)) +
      (fun z => ∑ σ : Equiv.Perm (Fin ν), (Equiv.Perm.sign σ : ℂ) *
        (∏ i, (P (σ i) i z + E (σ i) i z) - ∏ i, P (σ i) i z)) := by
    funext z
    simp only [Pi.add_apply, det_apply, of_apply, hsplit, Units.smul_def, zsmul_eq_mul]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun σ _ => by ring
  rw [hΔ]
  refine le_trans (le_min ?_ ?_) le_analyticOrderAt_add
  · exact order_det_poly N c ζ
  · refine order_sum_ge _ _ (fun σ => ?_) fun σ _ => ?_
    · exact analyticAt_const.mul
        ((Finset.analyticAt_fun_prod _ fun i _ => (hPa _ _).add (hEa _ _)).sub
          (Finset.analyticAt_fun_prod _ fun i _ => hPa _ _))
    · have h := order_prod_add_sub univ (fun i => P (σ i) i) (fun i => E (σ i) i)
        (fun i => hPa _ _) (fun i => hEa _ _) (fun i => hEo _ _)
      exact h.trans (order_le_const_mul _
        ((Finset.analyticAt_fun_prod _ fun i _ => (hPa _ _).add (hEa _ _)).sub
          (Finset.analyticAt_fun_prod _ fun i _ => hPa _ _)))


theorem norm_le_of_le_analyticOrderAt {Δ : ℂ → ℂ} (hΔ : Differentiable ℂ Δ) {C : ℕ}
    (hC : (C : ℕ∞) ≤ analyticOrderAt Δ 0) {ρ B : ℝ} (hρ : 0 < ρ)
    (hB : ∀ z : ℂ, ‖z‖ = ρ → ‖Δ z‖ ≤ B) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ‖Δ z‖ ≤ (‖z‖ / ρ) ^ C * B := by
  obtain ⟨g, hg, hev⟩ := (natCast_le_analyticOrderAt (hΔ.analyticAt 0)).mp hC
  classical
  set G : ℂ → ℂ := fun w => if w = 0 then g 0 else Δ w / w ^ C
  have hGg : G =ᶠ[𝓝 0] g := by
    filter_upwards [hev] with w hw
    by_cases h0 : w = 0
    · simp [G, h0]
    · simp only [G, ite_eq_right h0, hw, sub_zero, smul_eq_mul]
      field_simp
  have hG : Differentiable ℂ G := by
    intro w
    by_cases h0 : w = 0
    · subst h0; exact (hg.differentiableAt).congr_of_eventuallyEq hGg
    · have : G =ᶠ[𝓝 w] fun v => Δ v / v ^ C := by
        filter_upwards [isOpen_ne.mem_nhds h0] with v hv
        simp [G, hv]
      exact ((hΔ w).div (differentiableAt_pow C) (pow_ne_zero _ h0)).congr_of_eventuallyEq this
  have hΔG : ∀ w, Δ w = w ^ C * G w := by
    intro w
    by_cases h0 : w = 0
    · subst h0
      have := hev.self_of_nhds
      simpa [G] using this
    · simp only [G, ite_eq_right h0]; field_simp
  have hGb : ‖G z‖ ≤ B / ρ ^ C := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hG.diffContOnCl
      (fun w hw => ?_) (by rw [closure_ball 0 hρ.ne']; simpa using hz)
    rw [frontier_ball 0 hρ.ne', mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
    have := hB w hw
    rw [hΔG w, norm_mul, norm_pow, hw] at this
    rw [le_div_iff₀ (pow_pos hρ C)]
    linarith [mul_comm (ρ ^ C) ‖G w‖]
  rw [hΔG z, norm_mul, norm_pow, div_pow]
  have hz0 : 0 ≤ ‖z‖ ^ C := by positivity
  calc ‖z‖ ^ C * ‖G z‖ ≤ ‖z‖ ^ C * (B / ρ ^ C) := mul_le_mul_of_nonneg_left hGb hz0
    _ = ‖z‖ ^ C / ρ ^ C * B := by ring

 
theorem norm_det_le_factorial_mul_prod (A : Matrix (Fin ν) (Fin ν) ℂ) (M : Fin ν → ℝ)
    (hA : ∀ i j, ‖A i j‖ ≤ M i) : ‖det A‖ ≤ ν.factorial * ∏ i, M i := by
  have hM : ∀ i, 0 ≤ M i := fun i => (norm_nonneg _).trans (hA i i)
  rw [det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin ν), ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ ∏ i, M i := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod]
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul, ← Equiv.prod_comp σ M]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hA (σ i) i
  refine (sum_le_sum fun σ _ => hterm σ).trans ?_
  simp [Fintype.card_perm]


theorem norm_det_le (φ : Fin ν → ℂ → ℂ) (hφ : ∀ i, Differentiable ℂ (φ i)) (ζ : Fin ν → ℂ)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hζ : ∀ j, ‖ζ j‖ ≤ r) (M : Fin ν → ℝ)
    (hM : ∀ i (w : ℂ), ‖w‖ ≤ R → ‖φ i w‖ ≤ M i) :
    ‖det (of fun i j => φ i (ζ j))‖ ≤ ν.factorial * (∏ i, M i) * (r / R) ^ (ν * (ν - 1) / 2) := by
  have hR : 0 < R := hr.trans_le hrR
  have hρ : 0 < R / r := div_pos hR hr
  have hΔ : Differentiable ℂ (fun z : ℂ => det (of fun i j => φ i (z * ζ j))) := by
    intro z
    have hfun : (fun z : ℂ => det (of fun i j => φ i (z * ζ j))) = fun z =>
        ∑ σ : Equiv.Perm (Fin ν), Equiv.Perm.sign σ • ∏ i, φ (σ i) (z * ζ i) :=
      funext fun z => by rw [det_apply]; rfl
    rw [hfun]
    refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.const_smul ?_ _
    exact DifferentiableAt.fun_finsetProd fun i _ =>
      (hφ (σ i)).differentiableAt.comp z (by fun_prop)
  have hbound : ∀ z : ℂ, ‖z‖ = R / r →
      ‖det (of fun i j => φ i (z * ζ j))‖ ≤ ν.factorial * ∏ i, M i := by
    intro z hz
    refine norm_det_le_factorial_mul_prod _ M fun i j => hM i _ ?_
    rw [norm_mul, hz]
    calc R / r * ‖ζ j‖ ≤ R / r * r := mul_le_mul_of_nonneg_left (hζ j) hρ.le
      _ = R := div_mul_cancel₀ R hr.ne'
  have h1 : ‖(1 : ℂ)‖ ≤ R / r := by
    rw [norm_one, le_div_iff₀ hr, one_mul]; exact hrR
  have := norm_le_of_le_analyticOrderAt hΔ (analyticOrderAt_det_ge φ hφ ζ) hρ hbound h1
  simp only [one_mul, norm_one] at this
  calc _ ≤ _ := this
    _ = _ := by rw [one_div_div]; ring

end Laurent

end

section


open Finset Matrix Filter Topology Metric

namespace Laurent

variable {ν : ℕ}

 
lemma order_det_poly_const (N : ℕ) (c : Fin ν → Fin N → ℂ) (ζ : Fin ν → ℂ) (T : Finset (Fin ν))
    (B : Fin ν → Fin ν → ℂ) :
    ((Tᶜ.card * (Tᶜ.card - 1) / 2 : ℕ) : ℕ∞) ≤ analyticOrderAt
      (fun z : ℂ => det (of fun i j =>
        if j ∈ T then B i j else ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ))) 0 := by
  classical
  set C := Tᶜ.card * (Tᶜ.card - 1) / 2
  let g : Fin N ⊕ Fin ν → ℕ := Sum.elim (fun k => (k : ℕ)) (fun _ => 0)
  let U : ℂ → Matrix (Fin ν) (Fin N ⊕ Fin ν) ℂ := fun z =>
    of fun i κ => Sum.elim (fun k => c i k * z ^ (k : ℕ)) (fun j' => B i j') κ
  let W : Matrix (Fin N ⊕ Fin ν) (Fin ν) ℂ := of fun κ j =>
    Sum.elim (fun k : Fin N => if j ∈ T then (0 : ℂ) else ζ j ^ (k : ℕ))
      (fun j' => if j' = j ∧ j ∈ T then 1 else 0) κ
  have hfac : ∀ z : ℂ, (of fun i j =>
      if j ∈ T then B i j else ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ)) = U z * W := by
    intro z; ext i j
    change (if j ∈ T then B i j else ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ)) =
      ∑ κ : Fin N ⊕ Fin ν, U z i κ * W κ j
    simp only [Fintype.sum_sum_type, U, W, of_apply, Sum.elim_inl, Sum.elim_inr]
    by_cases hj : j ∈ T
    · simp [hj]
    · simp only [hj, ite_false, and_false, mul_zero, sum_const_zero, add_zero]
      exact sum_congr rfl fun k _ => by rw [mul_pow]; ring
  have hU : ∀ z (f : Fin ν → Fin N ⊕ Fin ν),
      (U z).submatrix id f = of fun i j => z ^ g (f j) * (U 1).submatrix id f i j := by
    intro z f; ext i j
    simp only [submatrix_apply, id, of_apply, U, g]
    cases f j <;> simp [mul_comm]
  have hkey : ∀ f : Fin ν → Fin N ⊕ Fin ν,
      det ((U 1).submatrix id f) * ∏ j, W (f j) j ≠ 0 → C ≤ ∑ j, g (f j) := by
    intro f hf
    have hinj : Function.Injective f := by
      by_contra h
      exact hf (by rw [det_submatrix_id_eq_zero_of_not_injective _ h, zero_mul])
    have hW : ∀ j, W (f j) j ≠ 0 := fun j h =>
      hf (by rw [prod_eq_zero (f := fun j => W (f j) j) (mem_univ j) h, mul_zero])
    have hl : ∀ j ∉ T, ∃ k, f j = Sum.inl k := by
      intro j hj
      rcases hfj : f j with k | j'
      · exact ⟨k, rfl⟩
      · exfalso; have := hW j; rw [hfj] at this; simp [W, hj] at this
    have hginj : Set.InjOn (fun j => g (f j)) (Tᶜ : Finset (Fin ν)) := by
      intro j₁ h₁ j₂ h₂ h
      obtain ⟨k₁, hk₁⟩ := hl j₁ (by simpa using h₁)
      obtain ⟨k₂, hk₂⟩ := hl j₂ (by simpa using h₂)
      simp only [hk₁, hk₂, g, Sum.elim_inl] at h
      exact hinj (by rw [hk₁, hk₂, Fin.ext h])
    have := card_mul_pred_le_two_mul_sum (Tᶜ.image fun j => g (f j))
    rw [card_image_of_injOn hginj, sum_image hginj] at this
    have hle : ∑ j ∈ Tᶜ, g (f j) ≤ ∑ j, g (f j) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    omega
  have hexp : ∀ z : ℂ, det (of fun i j =>
      if j ∈ T then B i j else ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ)) =
      ∑ f : Fin ν → Fin N ⊕ Fin ν, z ^ (∑ j, g (f j)) *
        (det ((U 1).submatrix id f) * ∏ j, W (f j) j) := by
    intro z
    rw [hfac, det_mul_eq_sum_fun]
    refine sum_congr rfl fun f _ => ?_
    rw [hU, det_mul_row, prod_pow_eq_pow_sum, mul_assoc]
  rw [show (fun z : ℂ => det (of fun i j =>
      if j ∈ T then B i j else ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ))) = _ from funext hexp]
  refine order_sum_ge _ _ (fun f => by fun_prop) fun f _ => ?_
  by_cases hf : det ((U 1).submatrix id f) * ∏ j, W (f j) j = 0
  · simp only [hf, mul_zero]
    rw [analyticOrderAt_eq_top.mpr (Eventually.of_forall fun _ => rfl)]; exact le_top
  · have hC := hkey f hf
    rw [natCast_le_analyticOrderAt (by fun_prop)]
    exact ⟨fun z => z ^ (∑ j, g (f j) - C) * (det ((U 1).submatrix id f) * ∏ j, W (f j) j),
      by fun_prop, Eventually.of_forall fun z => by
        simp only [sub_zero, smul_eq_mul]
        conv_rhs => rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hC]⟩

 
theorem analyticOrderAt_det_const_ge (φ : Fin ν → ℂ → ℂ) (hφ : ∀ i, Differentiable ℂ (φ i))
    (ζ : Fin ν → ℂ) (T : Finset (Fin ν)) (B : Fin ν → Fin ν → ℂ) :
    ((Tᶜ.card * (Tᶜ.card - 1) / 2 : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z : ℂ => det (of fun i j => if j ∈ T then B i j else φ i (z * ζ j))) 0 := by
  classical
  set N := Tᶜ.card * (Tᶜ.card - 1) / 2
  have hφa : ∀ i w, AnalyticAt ℂ (φ i) w := fun i w => (hφ i).analyticAt w
  choose F hF hFeq using fun i => (hφa i 0).exists_eq_sum_add_pow_mul N
  set c : Fin ν → Fin N → ℂ := fun i k => iteratedDeriv k (φ i) 0 / (k : ℕ).factorial
  set P : Fin ν → Fin ν → ℂ → ℂ := fun i j z =>
    if j ∈ T then B i j else ∑ k : Fin N, c i k * (z * ζ j) ^ (k : ℕ)
  set E : Fin ν → Fin ν → ℂ → ℂ := fun i j z =>
    if j ∈ T then 0 else (z * ζ j) ^ N * F i (z * ζ j)
  have hsplit : ∀ i j z, (if j ∈ T then B i j else φ i (z * ζ j)) = P i j z + E i j z := by
    intro i j z
    by_cases hj : j ∈ T
    · simp [P, E, hj]
    simp only [P, E, hj, ite_false]
    rw [hFeq i (z * ζ j)]
    simp only [c, smul_eq_mul]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun k => (z * ζ j) ^ k / (k.factorial : ℂ) *
      iteratedDeriv k (φ i) 0) N]
    exact sum_congr rfl fun k _ => by ring
  have hPa : ∀ i j, AnalyticAt ℂ (P i j) 0 := fun i j => by
    simp only [P]
    split_ifs
    · exact analyticAt_const
    · exact Finset.analyticAt_fun_sum _ fun k _ => by fun_prop
  have hFa : ∀ i j, AnalyticAt ℂ (fun z => F i (z * ζ j)) 0 := fun i j => by
    exact AnalyticAt.comp_of_eq (hF i) (by fun_prop) (by simp)
  have hEa : ∀ i j, AnalyticAt ℂ (E i j) 0 := fun i j => by
    simp only [E]
    split_ifs
    · exact analyticAt_const
    · exact (by fun_prop : AnalyticAt ℂ (fun z => (z * ζ j) ^ N) 0).mul (hFa i j)
  have hEo : ∀ i j, (N : ℕ∞) ≤ analyticOrderAt (E i j) 0 := fun i j => by
    by_cases hj : j ∈ T
    · have : E i j = fun _ => 0 := funext fun z => by simp [E, hj]
      rw [this, analyticOrderAt_eq_top.mpr (Eventually.of_forall fun _ => rfl)]; exact le_top
    rw [natCast_le_analyticOrderAt (hEa i j)]
    refine ⟨fun z => ζ j ^ N * F i (z * ζ j), analyticAt_const.mul (hFa i j),
      Eventually.of_forall fun z => ?_⟩
    simp only [E, hj, ite_false, sub_zero, smul_eq_mul, mul_pow]; ring
  have hΔ : (fun z : ℂ => det (of fun i j => if j ∈ T then B i j else φ i (z * ζ j))) =
      (fun z => det (of fun i j => P i j z)) +
      (fun z => ∑ σ : Equiv.Perm (Fin ν), (Equiv.Perm.sign σ : ℂ) *
        (∏ i, (P (σ i) i z + E (σ i) i z) - ∏ i, P (σ i) i z)) := by
    funext z
    simp only [Pi.add_apply, det_apply, of_apply, hsplit, Units.smul_def, zsmul_eq_mul]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun σ _ => by ring
  rw [hΔ]
  refine le_trans (le_min ?_ ?_) le_analyticOrderAt_add
  · exact order_det_poly_const N c ζ T B
  · refine order_sum_ge _ _ (fun σ => ?_) fun σ _ => ?_
    · exact analyticAt_const.mul
        ((Finset.analyticAt_fun_prod _ fun i _ => (hPa _ _).add (hEa _ _)).sub
          (Finset.analyticAt_fun_prod _ fun i _ => hPa _ _))
    · have h := order_prod_add_sub univ (fun i => P (σ i) i) (fun i => E (σ i) i)
        (fun i => hPa _ _) (fun i => hEa _ _) (fun i => hEo _ _)
      exact h.trans (order_le_const_mul _
        ((Finset.analyticAt_fun_prod _ fun i _ => (hPa _ _).add (hEa _ _)).sub
          (Finset.analyticAt_fun_prod _ fun i _ => hPa _ _)))

 
theorem norm_det_le_factorial_mul_prod_mul (A : Matrix (Fin ν) (Fin ν) ℂ) (M w : Fin ν → ℝ)
    (hA : ∀ i j, ‖A i j‖ ≤ M i * w j) :
    ‖det A‖ ≤ ν.factorial * ((∏ i, M i) * ∏ j, w j) := by
  rw [det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin ν),
      ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ (∏ i, M i) * ∏ j, w j := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod]
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul, ← Equiv.prod_comp σ M, ← prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hA (σ i) i
  refine (sum_le_sum fun σ _ => hterm σ).trans ?_
  simp [Fintype.card_perm]


theorem norm_det_const_le (φ : Fin ν → ℂ → ℂ) (hφ : ∀ i, Differentiable ℂ (φ i)) (ζ : Fin ν → ℂ)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hζ : ∀ j, ‖ζ j‖ ≤ r) (M : Fin ν → ℝ)
    (hM : ∀ i (w : ℂ), ‖w‖ ≤ R → ‖φ i w‖ ≤ M i) (T : Finset (Fin ν)) (B : Fin ν → Fin ν → ℂ)
    (c : Fin ν → ℝ) (hB : ∀ i, ∀ j ∈ T, ‖B i j‖ ≤ M i * c j) :
    ‖det (of fun i j => if j ∈ T then B i j else φ i (ζ j))‖ ≤
      ν.factorial * ((∏ i, M i) * ∏ j ∈ T, c j) * (r / R) ^ (Tᶜ.card * (Tᶜ.card - 1) / 2) := by
  classical
  have hR : 0 < R := hr.trans_le hrR
  have hρ : 0 < R / r := div_pos hR hr
  have hΔ : Differentiable ℂ
      (fun z : ℂ => det (of fun i j => if j ∈ T then B i j else φ i (z * ζ j))) := by
    intro z
    have hfun : (fun z : ℂ => det (of fun i j => if j ∈ T then B i j else φ i (z * ζ j))) =
        fun z => ∑ σ : Equiv.Perm (Fin ν), Equiv.Perm.sign σ •
          ∏ i, (if i ∈ T then B (σ i) i else φ (σ i) (z * ζ i)) :=
      funext fun z => by rw [det_apply]; rfl
    rw [hfun]
    refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.const_smul ?_ _
    refine DifferentiableAt.fun_finsetProd fun i _ => ?_
    split_ifs
    · exact differentiableAt_const _
    · exact (hφ (σ i)).differentiableAt.comp z (by fun_prop)
  set w : Fin ν → ℝ := fun j => if j ∈ T then c j else 1
  have hM0 : ∀ i, 0 ≤ M i := fun i => (norm_nonneg _).trans (hM i 0 (by simpa using hR.le))
  have hbound : ∀ z : ℂ, ‖z‖ = R / r →
      ‖det (of fun i j => if j ∈ T then B i j else φ i (z * ζ j))‖ ≤
        ν.factorial * ((∏ i, M i) * ∏ j ∈ T, c j) := by
    intro z hz
    have hprod : ∏ j, w j = ∏ j ∈ T, c j := by
      simp only [w]; rw [prod_ite, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]
    rw [← hprod]
    refine norm_det_le_factorial_mul_prod_mul _ M w fun i j => ?_
    simp only [of_apply, w]
    split_ifs with hj
    · exact hB i j hj
    · rw [mul_one]
      refine hM i _ ?_
      rw [norm_mul, hz]
      calc R / r * ‖ζ j‖ ≤ R / r * r := mul_le_mul_of_nonneg_left (hζ j) hρ.le
        _ = R := div_mul_cancel₀ R hr.ne'
  have h1 : ‖(1 : ℂ)‖ ≤ R / r := by
    rw [norm_one, le_div_iff₀ hr, one_mul]; exact hrR
  have := norm_le_of_le_analyticOrderAt hΔ (analyticOrderAt_det_const_ge φ hφ ζ T B) hρ hbound h1
  simp only [one_mul, norm_one] at this
  calc _ ≤ _ := this
    _ = _ := by rw [one_div_div]; ring

 
lemma det_add_eq_sum_cols (A B : Matrix (Fin ν) (Fin ν) ℂ) :
    det (A + B) = ∑ T : Finset (Fin ν), det (of fun i j => if j ∈ T then B i j else A i j) := by
  classical
  simp only [det_apply, Matrix.add_apply, of_apply]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [← smul_sum]
  congr 1
  rw [show (∏ j, ((A (σ j) j + B (σ j) j : ℂ))) = ∏ j, (B (σ j) j + A (σ j) j) from
    prod_congr rfl fun j _ => add_comm _ _, prod_add, ← powerset_univ]
  refine sum_congr rfl fun T _ => ?_
  rw [prod_ite, filter_mem_eq_inter, univ_inter]
  congr 1
  refine prod_congr ?_ fun _ _ => rfl
  ext j; simp

 
lemma choose_two_le (n m : ℕ) : (n + m) * (n + m - 1) / 2 ≤ m * (n + m) + n * (n - 1) / 2 := by
  have h : (n + m) * (n + m - 1) ≤ 2 * (m * (n + m)) + n * (n - 1) := by
    rcases n with _ | k
    · rcases m with _ | m
      · simp
      · simp only [zero_add, Nat.add_sub_cancel]; nlinarith
    · simp only [Nat.add_sub_cancel]
      rw [show k + 1 + m - 1 = k + m by omega]
      nlinarith
  calc (n + m) * (n + m - 1) / 2 ≤ (2 * (m * (n + m)) + n * (n - 1)) / 2 := Nat.div_le_div_right h
    _ = m * (n + m) + n * (n - 1) / 2 := by rw [Nat.mul_add_div (by norm_num)]


theorem norm_det_mul_exp_le_refined (φ : Fin ν → ℂ → ℂ) (hφ : ∀ i, Differentiable ℂ (φ i))
    (ζ : Fin ν → ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hζ : ∀ j, ‖ζ j‖ ≤ r) (M : Fin ν → ℝ)
    (hM : ∀ i (w : ℂ), ‖w‖ ≤ R → ‖φ i w‖ ≤ M i) (E : Matrix (Fin ν) (Fin ν) ℂ) {δ : ℝ}
    (hE : ∀ i j, ‖E i j‖ ≤ δ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ : 2 * δ ≤ (r / R) ^ ν) :
    ‖det (of fun i j => φ i (ζ j) * Complex.exp (E i j))‖ ≤
      2 ^ ν * (ν.factorial * (∏ i, M i) * (r / R) ^ (ν * (ν - 1) / 2)) := by
  classical
  have hR : 0 < R := hr.trans_le hrR
  have hq0 : 0 ≤ r / R := (div_pos hr hR).le
  have hq1 : r / R ≤ 1 := (div_le_one hR).mpr hrR
  have hM0 : ∀ i, 0 ≤ M i := fun i => (norm_nonneg _).trans (hM i 0 (by simpa using hR.le))
  set A : Matrix (Fin ν) (Fin ν) ℂ := of fun i j => φ i (ζ j)
  set B : Matrix (Fin ν) (Fin ν) ℂ := of fun i j => φ i (ζ j) * (Complex.exp (E i j) - 1)
  have hsum : (of fun i j => φ i (ζ j) * Complex.exp (E i j)) = A + B := by
    ext i j; simp [A, B]; ring
  rw [hsum, det_add_eq_sum_cols]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ T : Finset (Fin ν),
      ‖det (of fun i j => if j ∈ T then B i j else A i j)‖ ≤
        ν.factorial * (∏ i, M i) * (r / R) ^ (ν * (ν - 1) / 2) := by
    intro T
    have hB : ∀ i, ∀ j ∈ T, ‖B i j‖ ≤ M i * (2 * δ) := fun i j _ => by
      simp only [B, of_apply, norm_mul]
      refine mul_le_mul (hM i _ ((hζ j).trans hrR)) ?_ (norm_nonneg _) (hM0 i)
      exact (Complex.norm_exp_sub_one_le ((hE i j).trans hδ1)).trans (by linarith [hE i j])
    have h := norm_det_const_le φ hφ ζ hr hrR hζ M hM T B (fun _ => 2 * δ) hB
    simp only [prod_const] at h
    refine h.trans ?_
    rw [mul_assoc, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hM0 i)
    have hcard : Tᶜ.card + T.card = ν := by rw [add_comm, card_add_card_compl, Fintype.card_fin]
    calc (2 * δ) ^ T.card * (r / R) ^ (Tᶜ.card * (Tᶜ.card - 1) / 2)
        ≤ ((r / R) ^ ν) ^ T.card * (r / R) ^ (Tᶜ.card * (Tᶜ.card - 1) / 2) := by
          gcongr
      _ = (r / R) ^ (T.card * ν + Tᶜ.card * (Tᶜ.card - 1) / 2) := by rw [← pow_mul, ← pow_add, mul_comm]
      _ ≤ (r / R) ^ (ν * (ν - 1) / 2) := by
          refine pow_le_pow_of_le_one hq0 hq1 ?_
          have := choose_two_le Tᶜ.card T.card
          rw [hcard] at this
          exact this
  refine (sum_le_sum fun T _ => hterm T).trans ?_
  simp [Finset.card_univ]

end Laurent

end

section


open Finset Matrix Complex

namespace Laurent

variable {ν : ℕ}

 
theorem norm_det_mul_exp_sub_le (A E : Matrix (Fin ν) (Fin ν) ℂ) (M : Fin ν → ℝ) {δ : ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ M i) (hE : ∀ i j, ‖E i j‖ ≤ δ) (hνδ : ν * δ ≤ 1) :
    ‖det (of fun i j => A i j * exp (E i j)) - det A‖ ≤
      ν.factorial * (∏ i, M i) * (2 * (ν * δ)) := by
  have hM : ∀ i, 0 ≤ M i := fun i => (norm_nonneg _).trans (hA i i)
  rw [det_apply, det_apply, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin ν),
      ‖Equiv.Perm.sign σ • ∏ i, (of fun i j => A i j * exp (E i j)) (σ i) i -
        Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ (∏ i, M i) * (2 * (ν * δ)) := by
    intro σ
    rw [← smul_sub, Units.smul_def, zsmul_eq_mul, norm_mul]
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul]
    simp only [of_apply, prod_mul_distrib, ← Complex.exp_sum]
    rw [← mul_sub_one, norm_mul, norm_prod, ← Equiv.prod_comp σ M]
    have hsum : ‖∑ i, E (σ i) i‖ ≤ ν * δ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖E (σ i) i‖ ≤ ∑ _i : Fin ν, δ := sum_le_sum fun i _ => hE _ _
        _ = ν * δ := by simp
    exact mul_le_mul (prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hA _ _)
      ((norm_exp_sub_one_le (hsum.trans hνδ)).trans (by linarith)) (norm_nonneg _)
      (prod_nonneg fun i _ => hM _)
  refine (sum_le_sum fun σ _ => hterm σ).trans ?_
  simp [Fintype.card_perm, mul_assoc]

 
noncomputable def phi (lam₁ : ℂ) (b₂ : ℕ) (k ℓ : ℕ) (w : ℂ) : ℂ :=
  w ^ k * exp (ℓ * lam₁ * w / b₂)

lemma differentiable_phi (lam₁ : ℂ) (b₂ k ℓ : ℕ) : Differentiable ℂ (phi lam₁ b₂ k ℓ) := by
  unfold phi; fun_prop

lemma norm_phi_le (lam₁ : ℂ) {b₂ : ℕ} (hb₂ : 0 < b₂) (k ℓ : ℕ) {w : ℂ} {ρ : ℝ} (hw : ‖w‖ ≤ ρ) :
    ‖phi lam₁ b₂ k ℓ w‖ ≤ ρ ^ k * Real.exp (ℓ * ‖lam₁‖ * ρ / b₂) := by
  unfold phi
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hw
  rw [norm_mul, norm_pow]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw k) ?_ (norm_nonneg _) (pow_nonneg hρ k)
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  gcongr

 
lemma entry_eq {lam₁ lam₂ : ℂ} {b₁ b₂ : ℕ} (hb₂ : 0 < b₂) (k ℓ r s : ℕ) :
    ((r * b₂ + s * b₁ : ℕ) : ℂ) ^ k * exp (ℓ * (r * lam₁ + s * lam₂)) =
      phi lam₁ b₂ k ℓ ((r * b₂ + s * b₁ : ℕ) : ℂ) *
        exp (ℓ * s * (b₂ * lam₂ - b₁ * lam₁) / b₂) := by
  unfold phi
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  have : (b₂ : ℂ) ≠ 0 := by exact_mod_cast hb₂.ne'
  push_cast
  field_simp
  ring


theorem norm_interpolationDet_le (lam₁ lam₂ : ℂ) {b₁ b₂ : ℕ} (hb₂ : 0 < b₂)
    (k ℓ r s : Fin ν → ℕ) {X ρ : ℝ} (hX : 0 < X) (hXρ : X ≤ ρ)
    (hx : ∀ j, ((r j * b₂ + s j * b₁ : ℕ) : ℝ) ≤ X) {Lm Sm : ℕ}
    (hℓ : ∀ i, ℓ i ≤ Lm) (hs : ∀ j, s j ≤ Sm)
    (hsmall : ν * (Lm * Sm * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂) ≤ 1) :
    ‖det (of fun i j => ((r j * b₂ + s j * b₁ : ℕ) : ℂ) ^ (k i) *
        exp (ℓ i * (r j * lam₁ + s j * lam₂)))‖ ≤
      ν.factorial * (∏ i, ρ ^ k i * Real.exp (ℓ i * ‖lam₁‖ * ρ / b₂)) *
        ((X / ρ) ^ (ν * (ν - 1) / 2) +
          2 * (ν * (Lm * Sm * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂))) := by
  set Λ := b₂ * lam₂ - b₁ * lam₁
  set δ := Lm * Sm * ‖Λ‖ / b₂
  set M : Fin ν → ℝ := fun i => ρ ^ k i * Real.exp (ℓ i * ‖lam₁‖ * ρ / b₂)
  set A : Matrix (Fin ν) (Fin ν) ℂ := of fun i j => phi lam₁ b₂ (k i) (ℓ i)
    ((r j * b₂ + s j * b₁ : ℕ) : ℂ)
  set E : Matrix (Fin ν) (Fin ν) ℂ := of fun i j => ℓ i * s j * Λ / b₂
  have hρ : 0 < ρ := hX.trans_le hXρ
  have hxn : ∀ j, ‖((r j * b₂ + s j * b₁ : ℕ) : ℂ)‖ ≤ X := fun j => by
    rw [Complex.norm_natCast]; exact hx j
  have hA : ∀ i j, ‖A i j‖ ≤ M i := fun i j =>
    norm_phi_le lam₁ hb₂ _ _ ((hxn j).trans hXρ)
  have hE : ∀ i j, ‖E i j‖ ≤ δ := fun i j => by
    simp only [E, of_apply, norm_div, norm_mul, Complex.norm_natCast, δ]
    have hb : (0 : ℝ) < b₂ := by exact_mod_cast hb₂
    gcongr
    · exact_mod_cast hℓ i
    · exact_mod_cast hs j
  have hsplit : (of fun i j => ((r j * b₂ + s j * b₁ : ℕ) : ℂ) ^ (k i) *
      exp (ℓ i * (r j * lam₁ + s j * lam₂))) = of fun i j => A i j * exp (E i j) := by
    ext i j
    simp only [of_apply, A, E, Λ]
    rw [entry_eq hb₂]
  rw [hsplit]
  have h0 : ‖det A‖ ≤ ν.factorial * (∏ i, M i) * (X / ρ) ^ (ν * (ν - 1) / 2) :=
    norm_det_le (fun i => phi lam₁ b₂ (k i) (ℓ i)) (fun i => differentiable_phi _ _ _ _) _
      hX hXρ hxn M (fun i w hw => norm_phi_le lam₁ hb₂ _ _ hw)
  have h1 := norm_det_mul_exp_sub_le A E M hA hE hsmall
  calc ‖det (of fun i j => A i j * exp (E i j))‖
      ≤ ‖det (of fun i j => A i j * exp (E i j)) - det A‖ + ‖det A‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by linarith


theorem norm_interpolationDet_le_of (lam₁ lam₂ : ℂ) {b₁ b₂ : ℕ} (hb₂ : 0 < b₂)
    (p : Fin ν → ℂ → ℂ) (hp : ∀ i, Differentiable ℂ (p i)) (B : Fin ν → ℝ)
    {ρ : ℝ} (hpB : ∀ i (w : ℂ), ‖w‖ ≤ ρ → ‖p i w‖ ≤ B i)
    (ℓ r s : Fin ν → ℕ) {X : ℝ} (hX : 0 < X) (hXρ : X ≤ ρ)
    (hx : ∀ j, ((r j * b₂ + s j * b₁ : ℕ) : ℝ) ≤ X) {Lm Sm : ℕ}
    (hℓ : ∀ i, ℓ i ≤ Lm) (hs : ∀ j, s j ≤ Sm)
    (hsmall : ν * (Lm * Sm * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂) ≤ 1) :
    ‖det (of fun i j => p i ((r j * b₂ + s j * b₁ : ℕ) : ℂ) *
        exp (ℓ i * (r j * lam₁ + s j * lam₂)))‖ ≤
      ν.factorial * (∏ i, B i * Real.exp (ℓ i * ‖lam₁‖ * ρ / b₂)) *
        ((X / ρ) ^ (ν * (ν - 1) / 2) +
          2 * (ν * (Lm * Sm * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂))) := by
  set Λ := b₂ * lam₂ - b₁ * lam₁
  set δ := Lm * Sm * ‖Λ‖ / b₂
  set M : Fin ν → ℝ := fun i => B i * Real.exp (ℓ i * ‖lam₁‖ * ρ / b₂)
  set ψ : Fin ν → ℂ → ℂ := fun i w => p i w * exp (ℓ i * lam₁ * w / b₂)
  set A : Matrix (Fin ν) (Fin ν) ℂ := of fun i j => ψ i ((r j * b₂ + s j * b₁ : ℕ) : ℂ)
  set E : Matrix (Fin ν) (Fin ν) ℂ := of fun i j => ℓ i * s j * Λ / b₂
  have hρ : 0 < ρ := hX.trans_le hXρ
  have hb : (0 : ℝ) < b₂ := by exact_mod_cast hb₂
  have hxn : ∀ j, ‖((r j * b₂ + s j * b₁ : ℕ) : ℂ)‖ ≤ X := fun j => by
    rw [Complex.norm_natCast]; exact hx j
  have hψ : ∀ i (w : ℂ), ‖w‖ ≤ ρ → ‖ψ i w‖ ≤ M i := fun i w hw => by
    simp only [ψ, M, norm_mul]
    refine mul_le_mul (hpB i w hw) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hpB i w hw))
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    gcongr
  have hA : ∀ i j, ‖A i j‖ ≤ M i := fun i j => hψ i _ ((hxn j).trans hXρ)
  have hE : ∀ i j, ‖E i j‖ ≤ δ := fun i j => by
    simp only [E, of_apply, norm_div, norm_mul, Complex.norm_natCast, δ]
    gcongr
    · exact_mod_cast hℓ i
    · exact_mod_cast hs j
  have hsplit : (of fun i j => p i ((r j * b₂ + s j * b₁ : ℕ) : ℂ) *
      exp (ℓ i * (r j * lam₁ + s j * lam₂))) = of fun i j => A i j * exp (E i j) := by
    ext i j
    simp only [of_apply, A, E, Λ, ψ]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    have : (b₂ : ℂ) ≠ 0 := by exact_mod_cast hb₂.ne'
    push_cast
    field_simp
    ring
  rw [hsplit]
  have h0 : ‖det A‖ ≤ ν.factorial * (∏ i, M i) * (X / ρ) ^ (ν * (ν - 1) / 2) :=
    norm_det_le ψ (fun i => by simp only [ψ]; have := hp i; fun_prop) _ hX hXρ hxn M hψ
  have h1 := norm_det_mul_exp_sub_le A E M hA hE hsmall
  calc ‖det (of fun i j => A i j * exp (E i j))‖
      ≤ ‖det (of fun i j => A i j * exp (E i j)) - det A‖ + ‖det A‖ := norm_le_norm_sub_add _ _
    _ ≤ _ := by linarith

 
noncomputable def binomFn (k : ℕ) (w : ℂ) : ℂ :=
  (descPochhammer ℂ k).eval w / k.factorial

lemma differentiable_binomFn (k : ℕ) : Differentiable ℂ (binomFn k) := by
  unfold binomFn
  exact (Polynomial.differentiable _).div_const _

lemma binomFn_natCast (n k : ℕ) : binomFn k (n : ℂ) = (n.choose k : ℂ) := by
  unfold binomFn
  rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  field_simp

lemma norm_binomFn_le (k : ℕ) {w : ℂ} {ρ : ℝ} (hw : ‖w‖ ≤ ρ) :
    ‖binomFn k w‖ ≤ (ρ + k) ^ k / k.factorial := by
  unfold binomFn
  rw [norm_div, Complex.norm_natCast, descPochhammer_eval_eq_prod_range]
  gcongr
  rw [norm_prod]
  calc ∏ i ∈ range k, ‖w - i‖ ≤ ∏ _i ∈ range k, (ρ + k) := by
        refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => ?_
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_natCast]
        have : (i : ℝ) ≤ k := by exact_mod_cast (mem_range.mp hi).le
        linarith
    _ = (ρ + k) ^ k := by simp


theorem norm_binomialInterpolationDet_le (lam₁ lam₂ : ℂ) {b₁ b₂ : ℕ} (hb₂ : 0 < b₂)
    (k ℓ r s : Fin ν → ℕ) {X ρ : ℝ} (hX : 0 < X) (hXρ : X ≤ ρ)
    (hx : ∀ j, ((r j * b₂ + s j * b₁ : ℕ) : ℝ) ≤ X) {Lm Sm : ℕ}
    (hℓ : ∀ i, ℓ i ≤ Lm) (hs : ∀ j, s j ≤ Sm)
    (hsmall : ν * (Lm * Sm * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂) ≤ 1) :
    ‖det (of fun i j => (((r j * b₂ + s j * b₁).choose (k i) : ℕ) : ℂ) *
        exp (ℓ i * (r j * lam₁ + s j * lam₂)))‖ ≤
      ν.factorial * (∏ i, (ρ + k i) ^ k i / (k i).factorial *
          Real.exp (ℓ i * ‖lam₁‖ * ρ / b₂)) *
        ((X / ρ) ^ (ν * (ν - 1) / 2) +
          2 * (ν * (Lm * Sm * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂))) := by
  have := norm_interpolationDet_le_of lam₁ lam₂ hb₂ (fun i => binomFn (k i))
    (fun i => differentiable_binomFn _) (fun i => (ρ + k i) ^ k i / (k i).factorial)
    (fun i w hw => norm_binomFn_le _ hw) ℓ r s hX hXρ hx hℓ hs hsmall
  simpa only [binomFn_natCast] using this

end Laurent

end

section


open NumberField Height Finset Matrix Complex

namespace Laurent

variable {𝕂 : Type*} [Field 𝕂] [NumberField 𝕂]

omit [NumberField 𝕂] in
 
lemma place_minor_eq {K L R S : ℕ} (b₁ b₂ : ℕ) (α₁ α₂ : 𝕂) (f : Fin K × Fin L → Fin R × Fin S)
    (w₀ : InfinitePlace 𝕂) {lam₁ lam₂ : ℂ} (hl₁ : exp lam₁ = w₀.embedding α₁)
    (hl₂ : exp lam₂ = w₀.embedding α₂) :
    w₀ ((laurentMatrix K L R S b₁ b₂ α₁ α₂).submatrix id f).det =
      ‖det (of fun i j : Fin (K * L) =>
        ((((f (finProdFinEquiv.symm j)).1.val * b₂ + (f (finProdFinEquiv.symm j)).2.val * b₁).choose
          (finProdFinEquiv.symm i).1.val : ℕ) : ℂ) *
        exp ((finProdFinEquiv.symm i).2.val *
          ((f (finProdFinEquiv.symm j)).1.val * lam₁ + (f (finProdFinEquiv.symm j)).2.val * lam₂)))‖ := by
  rw [← InfinitePlace.norm_embedding_eq, RingHom.map_det,
    ← det_reindex_self finProdFinEquiv]
  congr 2
  ext i j
  simp only [reindex_apply, submatrix_apply, RingHom.mapMatrix_apply, map_apply, id, of_apply,
    laurentMatrix, map_mul, map_pow, map_natCast]
  rw [← hl₁, ← hl₂, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
    ← Complex.exp_nat_mul]


theorem main_inequality [DecidableEq 𝕂] (K L R₁ R₂ S₁ S₂ b₁ b₂ : ℕ) (hb₂ : 0 < b₂) (α₁ α₂ : 𝕂)
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (h1 : L ≤ ((range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card)
    (h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : 𝕂)).card)
    (w₀ : InfinitePlace 𝕂) (lam₁ lam₂ : ℂ) (hl₁ : exp lam₁ = w₀.embedding α₁)
    (hl₂ : exp lam₂ = w₀.embedding α₂) {X ρ : ℝ} (hX : 0 < X) (hXρ : X ≤ ρ)
    (hXmax : (((R₁ + R₂ - 2) * b₂ + (S₁ + S₂ - 2) * b₁ : ℕ) : ℝ) ≤ X)
    (hsmall : ((K * L : ℕ) : ℝ) *
      ((L - 1 : ℕ) * (S₁ + S₂ - 2 : ℕ) * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂) ≤ 1) :
    1 ≤ ((K * L).factorial *
          (∏ i : Fin K × Fin L, (ρ + i.1.val) ^ i.1.val / i.1.val.factorial *
            Real.exp (i.2.val * ‖lam₁‖ * ρ / b₂)) *
          ((X / ρ) ^ ((K * L) * (K * L - 1) / 2) + 2 * (((K * L : ℕ) : ℝ) *
            ((L - 1 : ℕ) * (S₁ + S₂ - 2 : ℕ) * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂)))) ^ w₀.mult *
      (∏ i : Fin K × Fin L, Real.sqrt (K * L) * (X ^ i.1.val / i.1.val.factorial)) ^
        (Module.finrank ℚ 𝕂 - w₀.mult) *
      (mulHeight₁ α₁ ^ ((L - 1) * (R₁ + R₂ - 2) * (K * L)) *
        mulHeight₁ α₂ ^ ((L - 1) * (S₁ + S₂ - 2) * (K * L))) := by
  obtain ⟨f, -, hΔ⟩ := exists_laurent_minor_ne_zero K L R₁ R₂ S₁ S₂ b₁ b₂ hb₂ α₁ α₂ hα₁ hα₂ h1 h2
  have hr : ∀ j, (f j).1.val ≤ R₁ + R₂ - 2 := fun j ↦ by have := (f j).1.isLt; omega
  have hs : ∀ j, (f j).2.val ≤ S₁ + S₂ - 2 := fun j ↦ by have := (f j).2.isLt; omega
  have hx : ∀ j, (((f j).1.val * b₂ + (f j).2.val * b₁ : ℕ) : ℝ) ≤ X := fun j ↦ by
    refine le_trans ?_ hXmax
    gcongr
    · exact hr j
    · exact hs j
  have hlow := one_le_laurent_minor' b₁ b₂ α₁ α₂ f hΔ w₀ hX.le hx
  set e := (finProdFinEquiv : Fin K × Fin L ≃ Fin (K * L))
  have hup := norm_binomialInterpolationDet_le lam₁ lam₂ hb₂
    (fun i ↦ (e.symm i).1.val) (fun i ↦ (e.symm i).2.val)
    (fun j ↦ (f (e.symm j)).1.val) (fun j ↦ (f (e.symm j)).2.val) hX hXρ (fun j ↦ hx _)
    (Lm := L - 1) (Sm := S₁ + S₂ - 2) (fun i ↦ Nat.le_sub_one_of_lt (e.symm i).2.isLt)
    (fun j ↦ hs _) hsmall
  rw [← place_minor_eq b₁ b₂ α₁ α₂ f w₀ hl₁ hl₂] at hup
  rw [Equiv.prod_comp e.symm (fun i : Fin K × Fin L ↦ (ρ + i.1.val) ^ i.1.val /
    i.1.val.factorial * Real.exp (i.2.val * ‖lam₁‖ * ρ / b₂))] at hup
  refine hlow.trans ?_
  have hH₁ : mulHeight₁ α₁ ^ (∑ j : Fin K × Fin L, (L - 1) * (f j).1.val) ≤
      mulHeight₁ α₁ ^ ((L - 1) * (R₁ + R₂ - 2) * (K * L)) := by
    refine pow_le_pow_right₀ (one_le_mulHeight₁ _) ?_
    calc ∑ j : Fin K × Fin L, (L - 1) * (f j).1.val
        ≤ ∑ _j : Fin K × Fin L, (L - 1) * (R₁ + R₂ - 2) := sum_le_sum fun j _ ↦ by gcongr; exact hr j
      _ = _ := by simp [mul_comm]
  have hH₂ : mulHeight₁ α₂ ^ (∑ j : Fin K × Fin L, (L - 1) * (f j).2.val) ≤
      mulHeight₁ α₂ ^ ((L - 1) * (S₁ + S₂ - 2) * (K * L)) := by
    refine pow_le_pow_right₀ (one_le_mulHeight₁ _) ?_
    calc ∑ j : Fin K × Fin L, (L - 1) * (f j).2.val
        ≤ ∑ _j : Fin K × Fin L, (L - 1) * (S₁ + S₂ - 2) := sum_le_sum fun j _ ↦ by gcongr; exact hs j
      _ = _ := by simp [mul_comm]
  have hA : 0 ≤ (∏ i : Fin K × Fin L, Real.sqrt (K * L) * (X ^ i.1.val / i.1.val.factorial)) ^
      (Module.finrank ℚ 𝕂 - w₀.mult) :=
    pow_nonneg (Finset.prod_nonneg fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (pow_nonneg hX.le _) (Nat.cast_nonneg _))) _
  have hΔ0 : 0 ≤ w₀ ((laurentMatrix K L (R₁ + R₂ - 1) (S₁ + S₂ - 1) b₁ b₂ α₁ α₂).submatrix id f).det :=
    w₀.val.nonneg _
  exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΔ0 hup _) hA)
    (mul_le_mul hH₁ hH₂ (pow_nonneg (mulHeight₁_nonneg _) _) (pow_nonneg (mulHeight₁_nonneg _) _))
    (mul_nonneg (pow_nonneg (mulHeight₁_nonneg _) _) (pow_nonneg (mulHeight₁_nonneg _) _))
    (mul_nonneg (pow_nonneg (hΔ0.trans hup) _) hA)


theorem linearForm_lower_bound [DecidableEq 𝕂] (K L R₁ R₂ S₁ S₂ b₁ b₂ : ℕ) (hb₂ : 0 < b₂) (α₁ α₂ : 𝕂)
    (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (h1 : L ≤ ((range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card)
    (h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : 𝕂)).card)
    (w₀ : InfinitePlace 𝕂) (lam₁ lam₂ : ℂ) (hl₁ : exp lam₁ = w₀.embedding α₁)
    (hl₂ : exp lam₂ = w₀.embedding α₂) {X ρ : ℝ} (hX : 0 < X) (hXρ : X ≤ ρ)
    (hXmax : (((R₁ + R₂ - 2) * b₂ + (S₁ + S₂ - 2) * b₁ : ℕ) : ℝ) ≤ X)
    (hparam : (2 * ((K * L).factorial *
          (∏ i : Fin K × Fin L, (ρ + i.1.val) ^ i.1.val / i.1.val.factorial *
            Real.exp (i.2.val * ‖lam₁‖ * ρ / b₂))) *
          (X / ρ) ^ ((K * L) * (K * L - 1) / 2)) ^ w₀.mult *
      (∏ i : Fin K × Fin L, Real.sqrt (K * L) * (X ^ i.1.val / i.1.val.factorial)) ^
        (Module.finrank ℚ 𝕂 - w₀.mult) *
      (mulHeight₁ α₁ ^ ((L - 1) * (R₁ + R₂ - 2) * (K * L)) *
        mulHeight₁ α₂ ^ ((L - 1) * (S₁ + S₂ - 2) * (K * L))) < 1) :
    min ((X / ρ) ^ ((K * L) * (K * L - 1) / 2) / 2) 1 <
      ((K * L : ℕ) : ℝ) * ((L - 1 : ℕ) * (S₁ + S₂ - 2 : ℕ) * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂) := by
  set a := (X / ρ) ^ ((K * L) * (K * L - 1) / 2)
  set t := ((K * L : ℕ) : ℝ) * ((L - 1 : ℕ) * (S₁ + S₂ - 2 : ℕ) * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂)
  by_contra hcon
  push Not at hcon
  have ht1 : t ≤ 1 := hcon.trans (min_le_right _ _)
  have hta : 2 * t ≤ a := by have := hcon.trans (min_le_left _ _); linarith
  have hmain := main_inequality K L R₁ R₂ S₁ S₂ b₁ b₂ hb₂ α₁ α₂ hα₁ hα₂ h1 h2 w₀ lam₁ lam₂ hl₁ hl₂
    hX hXρ hXmax ht1
  set C₀ := (K * L).factorial * (∏ i : Fin K × Fin L, (ρ + i.1.val) ^ i.1.val /
    i.1.val.factorial * Real.exp (i.2.val * ‖lam₁‖ * ρ / b₂))
  set V := (∏ i : Fin K × Fin L, Real.sqrt (K * L) * (X ^ i.1.val / i.1.val.factorial)) ^
        (Module.finrank ℚ 𝕂 - w₀.mult) *
      (mulHeight₁ α₁ ^ ((L - 1) * (R₁ + R₂ - 2) * (K * L)) *
        mulHeight₁ α₂ ^ ((L - 1) * (S₁ + S₂ - 2) * (K * L)))
  have hV : 0 ≤ V := by
    refine mul_nonneg (pow_nonneg (Finset.prod_nonneg fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (pow_nonneg hX.le _) (Nat.cast_nonneg _))) _) ?_
    exact mul_nonneg (pow_nonneg (mulHeight₁_nonneg _) _) (pow_nonneg (mulHeight₁_nonneg _) _)
  have hρ : 0 < ρ := hX.trans_le hXρ
  have hC₀ : 0 ≤ C₀ := mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ ↦
    mul_nonneg (div_nonneg (pow_nonneg (by positivity) _) (Nat.cast_nonneg _)) (Real.exp_pos _).le)
  have ha : 0 ≤ a := pow_nonneg (div_nonneg hX.le hρ.le) _
  have ht0 : 0 ≤ t := by positivity
  have hU0 : 0 ≤ C₀ * (a + 2 * t) := mul_nonneg hC₀ (by linarith)
  have hle : C₀ * (a + 2 * t) ≤ 2 * C₀ * a := by nlinarith
  rw [mul_assoc] at hmain hparam
  have := calc (1 : ℝ) ≤ (C₀ * (a + 2 * t)) ^ w₀.mult * V := hmain
    _ ≤ (2 * C₀ * a) ^ w₀.mult * V := by gcongr
  linarith

end Laurent

end

section


open NumberField Height Finset Matrix Complex

namespace Laurent

variable {ν : ℕ}


theorem norm_interpolationDet_le_refined (lam₁ lam₂ : ℂ) {b₁ b₂ : ℕ} (hb₂ : 0 < b₂)
    (p : Fin ν → ℂ → ℂ) (hp : ∀ i, Differentiable ℂ (p i)) (B : Fin ν → ℝ)
    {ρ : ℝ} (hpB : ∀ i (w : ℂ), ‖w‖ ≤ ρ → ‖p i w‖ ≤ B i)
    (ℓ r s : Fin ν → ℕ) {X : ℝ} (hX : 0 < X) (hXρ : X ≤ ρ)
    (hx : ∀ j, ((r j * b₂ + s j * b₁ : ℕ) : ℝ) ≤ X) {Lm Sm : ℕ}
    (hℓ : ∀ i, ℓ i ≤ Lm) (hs : ∀ j, s j ≤ Sm)
    (hδ1 : (Lm * Sm * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂ : ℝ) ≤ 1)
    (hδ : 2 * (Lm * Sm * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂ : ℝ) ≤ (X / ρ) ^ ν) :
    ‖det (of fun i j => p i ((r j * b₂ + s j * b₁ : ℕ) : ℂ) *
        exp (ℓ i * (r j * lam₁ + s j * lam₂)))‖ ≤
      2 ^ ν * (ν.factorial * (∏ i, B i * Real.exp (ℓ i * ‖lam₁‖ * ρ / b₂)) *
        (X / ρ) ^ (ν * (ν - 1) / 2)) := by
  set Λ := b₂ * lam₂ - b₁ * lam₁
  set M : Fin ν → ℝ := fun i => B i * Real.exp (ℓ i * ‖lam₁‖ * ρ / b₂)
  set ψ : Fin ν → ℂ → ℂ := fun i w => p i w * exp (ℓ i * lam₁ * w / b₂)
  set E : Matrix (Fin ν) (Fin ν) ℂ := of fun i j => ℓ i * s j * Λ / b₂
  have hb : (0 : ℝ) < b₂ := by exact_mod_cast hb₂
  have hxn : ∀ j, ‖((r j * b₂ + s j * b₁ : ℕ) : ℂ)‖ ≤ X := fun j => by
    rw [Complex.norm_natCast]; exact hx j
  have hψ : ∀ i (w : ℂ), ‖w‖ ≤ ρ → ‖ψ i w‖ ≤ M i := fun i w hw => by
    simp only [ψ, M, norm_mul]
    refine mul_le_mul (hpB i w hw) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hpB i w hw))
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    gcongr
  have hE : ∀ i j, ‖E i j‖ ≤ Lm * Sm * ‖Λ‖ / b₂ := fun i j => by
    simp only [E, of_apply, norm_div, norm_mul, Complex.norm_natCast]
    gcongr
    · exact_mod_cast hℓ i
    · exact_mod_cast hs j
  have hsplit : (of fun i j => p i ((r j * b₂ + s j * b₁ : ℕ) : ℂ) *
      exp (ℓ i * (r j * lam₁ + s j * lam₂))) =
      of fun i j => ψ i ((r j * b₂ + s j * b₁ : ℕ) : ℂ) * exp (E i j) := by
    ext i j
    simp only [of_apply, E, Λ, ψ]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    have : (b₂ : ℂ) ≠ 0 := by exact_mod_cast hb₂.ne'
    push_cast
    field_simp
    ring
  rw [hsplit]
  exact norm_det_mul_exp_le_refined ψ (fun i => by simp only [ψ]; have := hp i; fun_prop) _ hX hXρ
    hxn M hψ E hE (by positivity) hδ1 hδ

variable {𝕂 : Type*} [Field 𝕂] [NumberField 𝕂]


theorem linearForm_lower_bound_refined [DecidableEq 𝕂] (K L R₁ R₂ S₁ S₂ b₁ b₂ : ℕ) (hb₂ : 0 < b₂)
    (α₁ α₂ : 𝕂) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (h1 : L ≤ ((range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card)
    (h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : 𝕂)).card)
    (w₀ : InfinitePlace 𝕂) (lam₁ lam₂ : ℂ) (hl₁ : exp lam₁ = w₀.embedding α₁)
    (hl₂ : exp lam₂ = w₀.embedding α₂) {X ρ : ℝ} (hX : 0 < X) (hXρ : X ≤ ρ)
    (hXmax : (((R₁ + R₂ - 2) * b₂ + (S₁ + S₂ - 2) * b₁ : ℕ) : ℝ) ≤ X)
    (hparam : (2 ^ (K * L) * ((K * L).factorial *
          (∏ i : Fin K × Fin L, (ρ + i.1.val) ^ i.1.val / i.1.val.factorial *
            Real.exp (i.2.val * ‖lam₁‖ * ρ / b₂)) *
          (X / ρ) ^ ((K * L) * (K * L - 1) / 2))) ^ w₀.mult *
      (∏ i : Fin K × Fin L, Real.sqrt (K * L) * (X ^ i.1.val / i.1.val.factorial)) ^
        (Module.finrank ℚ 𝕂 - w₀.mult) *
      (mulHeight₁ α₁ ^ ((L - 1) * (R₁ + R₂ - 2) * (K * L)) *
        mulHeight₁ α₂ ^ ((L - 1) * (S₁ + S₂ - 2) * (K * L))) < 1) :
    min ((X / ρ) ^ (K * L) / 2) 1 <
      ((L - 1 : ℕ) * (S₁ + S₂ - 2 : ℕ) * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂ : ℝ) := by
  by_contra hcon
  push Not at hcon
  have hδ1 := hcon.trans (min_le_right _ _)
  have hδ : 2 * ((L - 1 : ℕ) * (S₁ + S₂ - 2 : ℕ) * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂ : ℝ) ≤
      (X / ρ) ^ (K * L) := by have := hcon.trans (min_le_left _ _); linarith
  obtain ⟨f, -, hΔ⟩ := exists_laurent_minor_ne_zero K L R₁ R₂ S₁ S₂ b₁ b₂ hb₂ α₁ α₂ hα₁ hα₂ h1 h2
  have hr : ∀ j, (f j).1.val ≤ R₁ + R₂ - 2 := fun j ↦ by have := (f j).1.isLt; omega
  have hs : ∀ j, (f j).2.val ≤ S₁ + S₂ - 2 := fun j ↦ by have := (f j).2.isLt; omega
  have hx : ∀ j, (((f j).1.val * b₂ + (f j).2.val * b₁ : ℕ) : ℝ) ≤ X := fun j ↦ by
    refine le_trans ?_ hXmax
    gcongr
    · exact hr j
    · exact hs j
  have hlow := one_le_laurent_minor' b₁ b₂ α₁ α₂ f hΔ w₀ hX.le hx
  set e := (finProdFinEquiv : Fin K × Fin L ≃ Fin (K * L))
  have hup := norm_interpolationDet_le_refined lam₁ lam₂ hb₂
    (fun i ↦ binomFn (e.symm i).1.val) (fun i ↦ differentiable_binomFn _)
    (fun i ↦ (ρ + (e.symm i).1.val) ^ (e.symm i).1.val / (e.symm i).1.val.factorial)
    (fun i w hw ↦ norm_binomFn_le _ hw) (fun i ↦ (e.symm i).2.val)
    (fun j ↦ (f (e.symm j)).1.val) (fun j ↦ (f (e.symm j)).2.val) hX hXρ (fun j ↦ hx _)
    (Lm := L - 1) (Sm := S₁ + S₂ - 2) (fun i ↦ Nat.le_sub_one_of_lt (e.symm i).2.isLt)
    (fun j ↦ hs _) hδ1 hδ
  simp only [binomFn_natCast] at hup
  rw [← place_minor_eq b₁ b₂ α₁ α₂ f w₀ hl₁ hl₂] at hup
  rw [Equiv.prod_comp e.symm (fun i : Fin K × Fin L ↦ (ρ + i.1.val) ^ i.1.val /
    i.1.val.factorial * Real.exp (i.2.val * ‖lam₁‖ * ρ / b₂))] at hup
  have hH₁ : mulHeight₁ α₁ ^ (∑ j : Fin K × Fin L, (L - 1) * (f j).1.val) ≤
      mulHeight₁ α₁ ^ ((L - 1) * (R₁ + R₂ - 2) * (K * L)) := by
    refine pow_le_pow_right₀ (one_le_mulHeight₁ _) ?_
    calc ∑ j : Fin K × Fin L, (L - 1) * (f j).1.val
        ≤ ∑ _j : Fin K × Fin L, (L - 1) * (R₁ + R₂ - 2) := sum_le_sum fun j _ ↦ by gcongr; exact hr j
      _ = _ := by simp [mul_comm]
  have hH₂ : mulHeight₁ α₂ ^ (∑ j : Fin K × Fin L, (L - 1) * (f j).2.val) ≤
      mulHeight₁ α₂ ^ ((L - 1) * (S₁ + S₂ - 2) * (K * L)) := by
    refine pow_le_pow_right₀ (one_le_mulHeight₁ _) ?_
    calc ∑ j : Fin K × Fin L, (L - 1) * (f j).2.val
        ≤ ∑ _j : Fin K × Fin L, (L - 1) * (S₁ + S₂ - 2) := sum_le_sum fun j _ ↦ by gcongr; exact hs j
      _ = _ := by simp [mul_comm]
  have hA : 0 ≤ (∏ i : Fin K × Fin L, Real.sqrt (K * L) * (X ^ i.1.val / i.1.val.factorial)) ^
      (Module.finrank ℚ 𝕂 - w₀.mult) :=
    pow_nonneg (Finset.prod_nonneg fun i _ ↦ mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (pow_nonneg hX.le _) (Nat.cast_nonneg _))) _
  have hΔ0 : 0 ≤ w₀ ((laurentMatrix K L (R₁ + R₂ - 1) (S₁ + S₂ - 1) b₁ b₂ α₁ α₂).submatrix id f).det :=
    w₀.val.nonneg _
  have := hlow.trans (mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΔ0 hup _) hA)
    (mul_le_mul hH₁ hH₂ (pow_nonneg (mulHeight₁_nonneg _) _) (pow_nonneg (mulHeight₁_nonneg _) _))
    (mul_nonneg (pow_nonneg (mulHeight₁_nonneg _) _) (pow_nonneg (mulHeight₁_nonneg _) _))
    (mul_nonneg (pow_nonneg (hΔ0.trans hup) _) hA))
  linarith

end Laurent

end

section


open Finset Real

namespace Laurent

lemma sum_fin_val_cast (n : ℕ) : ∑ k : Fin n, (k.val : ℝ) = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ)) n]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := Finset.sum_range_id_mul_two n
  have h' : ((∑ i ∈ range n, i : ℕ) : ℝ) * 2 = n * (n - 1) := by
    rw [← Nat.cast_two, ← Nat.cast_mul, h, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
  push_cast at h'
  linarith

lemma pow_eq_exp_mul_log {x : ℝ} (hx : 0 < x) (n : ℕ) : x ^ n = Real.exp (n * Real.log x) := by
  rw [Real.exp_nat_mul, Real.exp_log hx]


lemma prod_binom_exp_le (K L : ℕ) {ρ t b : ℝ} (hρ : 0 < ρ) :
    ∏ i : Fin K × Fin L, (ρ + i.1.val) ^ i.1.val / i.1.val.factorial *
        Real.exp (i.2.val * t * ρ / b) ≤
      Real.exp (L * (K * (K - 1) / 2) * Real.log (ρ + K) + K * (L * (L - 1) / 2) * (t * ρ / b)) := by
  have hρK : 0 < ρ + K := by positivity
  calc ∏ i : Fin K × Fin L, (ρ + i.1.val) ^ i.1.val / i.1.val.factorial *
        Real.exp (i.2.val * t * ρ / b)
      ≤ ∏ i : Fin K × Fin L, Real.exp (i.1.val * Real.log (ρ + K) + i.2.val * (t * ρ / b)) := by
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
        rw [Real.exp_add, ← pow_eq_exp_mul_log hρK, mul_div_assoc', ← mul_assoc]
        gcongr
        calc (ρ + i.1.val) ^ i.1.val / i.1.val.factorial ≤ (ρ + i.1.val) ^ i.1.val :=
              div_le_self (by positivity) (by exact_mod_cast i.1.val.factorial_pos)
          _ ≤ (ρ + K) ^ i.1.val := by gcongr; exact_mod_cast i.1.isLt.le
    _ = _ := by
        rw [← Real.exp_sum]
        congr 1
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, sum_fin_val_cast]
        ring

 
lemma prod_sqrt_pow_le (K L : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L) {X : ℝ} (hX : 0 < X) :
    ∏ i : Fin K × Fin L, Real.sqrt (K * L) * (X ^ i.1.val / i.1.val.factorial) ≤
      Real.exp ((K * L : ℝ) / 2 * Real.log (K * L) + L * (K * (K - 1) / 2) * Real.log X) := by
  have hν : (0 : ℝ) < K * L := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    positivity
  calc ∏ i : Fin K × Fin L, Real.sqrt (K * L) * (X ^ i.1.val / i.1.val.factorial)
      ≤ ∏ i : Fin K × Fin L, Real.exp (Real.log (K * L) / 2 + i.1.val * Real.log X) := by
        refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
        rw [Real.exp_add, ← pow_eq_exp_mul_log hX]
        gcongr
        · rw [← Real.log_sqrt hν.le, Real.exp_log (Real.sqrt_pos.mpr hν)]
        · exact div_le_self (by positivity) (by exact_mod_cast i.1.val.factorial_pos)
    _ = _ := by
        rw [← Real.exp_sum]
        congr 1
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, sum_fin_val_cast]
        ring


theorem hparam_of_log (K L D m₀ Ra Sa : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L)
    {t b X ρ H₁ H₂ : ℝ} (hX : 0 < X) (hXρ : X ≤ ρ) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂)
    (hlog : (m₀ : ℝ) * ((K * L : ℝ) * Real.log 2 + (K * L : ℝ) * Real.log (K * L) +
          L * (K * (K - 1) / 2) * Real.log (ρ + K) + K * (L * (L - 1) / 2) * (t * ρ / b) -
          (K * L : ℝ) * (K * L - 1) / 2 * Real.log (ρ / X)) +
        ((D - m₀ : ℕ) : ℝ) * ((K * L : ℝ) / 2 * Real.log (K * L) + L * (K * (K - 1) / 2) * Real.log X) +
        ((L - 1 : ℕ) : ℝ) * Ra * (K * L) * Real.log H₁ +
        ((L - 1 : ℕ) : ℝ) * Sa * (K * L) * Real.log H₂ < 0) :
    (2 ^ (K * L) * ((K * L).factorial *
          (∏ i : Fin K × Fin L, (ρ + i.1.val) ^ i.1.val / i.1.val.factorial *
            Real.exp (i.2.val * t * ρ / b)) *
          (X / ρ) ^ ((K * L) * (K * L - 1) / 2))) ^ m₀ *
      (∏ i : Fin K × Fin L, Real.sqrt (K * L) * (X ^ i.1.val / i.1.val.factorial)) ^ (D - m₀) *
      (H₁ ^ ((L - 1) * Ra * (K * L)) * H₂ ^ ((L - 1) * Sa * (K * L))) < 1 := by
  have hρ : 0 < ρ := hX.trans_le hXρ
  set ν := K * L with hνdef
  have hν1 : 1 ≤ ν := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hνpos : (0 : ℝ) < ν := by exact_mod_cast hν1
  have hνcast : (ν : ℝ) = K * L := by simp [hνdef]
  
  have hN : ((ν * (ν - 1) / 2 : ℕ) : ℝ) = ν * (ν - 1) / 2 := by
    rw [← Nat.choose_two_right, Nat.cast_choose_two]
  
  set T : ℝ := (ν : ℝ) * Real.log 2 + ν * Real.log ν +
      (L * (K * (K - 1) / 2) * Real.log (ρ + K) + K * (L * (L - 1) / 2) * (t * ρ / b)) +
      (ν * (ν - 1) / 2) * Real.log (X / ρ) with hT
  have h1 : 2 ^ ν * (ν.factorial *
      (∏ i : Fin K × Fin L, (ρ + i.1.val) ^ i.1.val / i.1.val.factorial *
        Real.exp (i.2.val * t * ρ / b)) * (X / ρ) ^ (ν * (ν - 1) / 2)) ≤ Real.exp T := by
    calc _ ≤ (2 : ℝ) ^ ν * ((ν : ℝ) ^ ν * Real.exp (L * (K * (K - 1) / 2) * Real.log (ρ + K) +
            K * (L * (L - 1) / 2) * (t * ρ / b)) * (X / ρ) ^ (ν * (ν - 1) / 2)) := by
          gcongr
          · exact_mod_cast ν.factorial_le_pow
          · exact prod_binom_exp_le K L hρ
      _ = Real.exp T := by
          rw [pow_eq_exp_mul_log two_pos, pow_eq_exp_mul_log hνpos,
            pow_eq_exp_mul_log (div_pos hX hρ), hN, hT]
          simp only [Real.exp_add]
          ring
  have h2 := prod_sqrt_pow_le K L hK hL hX
  have hH : H₁ ^ ((L - 1) * Ra * ν) * H₂ ^ ((L - 1) * Sa * ν) =
      Real.exp (((L - 1 : ℕ) : ℝ) * Ra * (K * L) * Real.log H₁ +
        ((L - 1 : ℕ) : ℝ) * Sa * (K * L) * Real.log H₂) := by
    rw [Real.exp_add, pow_eq_exp_mul_log hH₁, pow_eq_exp_mul_log hH₂]
    push_cast
    rw [hνcast]
  calc _ ≤ Real.exp T ^ m₀ * Real.exp ((K * L : ℝ) / 2 * Real.log (K * L) +
          L * (K * (K - 1) / 2) * Real.log X) ^ (D - m₀) *
        (H₁ ^ ((L - 1) * Ra * ν) * H₂ ^ ((L - 1) * Sa * ν)) := by
        gcongr
    _ < Real.exp 0 := by
        rw [hH, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        apply Real.exp_lt_exp.mpr
        have hlogXρ : Real.log (X / ρ) = - Real.log (ρ / X) := by
          rw [← Real.log_inv, inv_div]
        rw [hT, hlogXρ, hνcast]
        linarith
    _ = 1 := Real.exp_zero

open NumberField Height Complex in
 

theorem linearForm_lower_bound_log {𝕂 : Type*} [Field 𝕂] [NumberField 𝕂] [DecidableEq 𝕂]
    (K L R₁ R₂ S₁ S₂ b₁ b₂ : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hb₂ : 0 < b₂)
    (α₁ α₂ : 𝕂) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (h1 : L ≤ ((range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card)
    (h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : 𝕂)).card)
    (w₀ : InfinitePlace 𝕂) (lam₁ lam₂ : ℂ) (hl₁ : exp lam₁ = w₀.embedding α₁)
    (hl₂ : exp lam₂ = w₀.embedding α₂) {X ρ : ℝ} (hX : 0 < X) (hXρ : X ≤ ρ)
    (hXmax : (((R₁ + R₂ - 2) * b₂ + (S₁ + S₂ - 2) * b₁ : ℕ) : ℝ) ≤ X)
    (hlog : (w₀.mult : ℝ) * ((K * L : ℝ) * Real.log 2 + (K * L : ℝ) * Real.log (K * L) +
          L * (K * (K - 1) / 2) * Real.log (ρ + K) + K * (L * (L - 1) / 2) * (‖lam₁‖ * ρ / b₂) -
          (K * L : ℝ) * (K * L - 1) / 2 * Real.log (ρ / X)) +
        ((Module.finrank ℚ 𝕂 - w₀.mult : ℕ) : ℝ) *
          ((K * L : ℝ) / 2 * Real.log (K * L) + L * (K * (K - 1) / 2) * Real.log X) +
        ((L - 1 : ℕ) : ℝ) * (R₁ + R₂ - 2 : ℕ) * (K * L) * Real.log (mulHeight₁ α₁) +
        ((L - 1 : ℕ) : ℝ) * (S₁ + S₂ - 2 : ℕ) * (K * L) * Real.log (mulHeight₁ α₂) < 0) :
    min ((X / ρ) ^ (K * L) / 2) 1 <
      ((L - 1 : ℕ) * (S₁ + S₂ - 2 : ℕ) * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂ : ℝ) :=
  linearForm_lower_bound_refined K L R₁ R₂ S₁ S₂ b₁ b₂ hb₂ α₁ α₂ hα₁ hα₂ h1 h2 w₀ lam₁ lam₂ hl₁ hl₂
    hX hXρ hXmax (hparam_of_log K L _ _ _ _ hK hL hX hXρ
      (zero_lt_one.trans_le (one_le_mulHeight₁ _)) (zero_lt_one.trans_le (one_le_mulHeight₁ _)) hlog)

end Laurent

end

section


open Finset Real

namespace Laurent

 
theorem hlog_of_conditions (K L D m₀ Ra Sa : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hm₁ : 1 ≤ m₀)
    (hmD : m₀ ≤ D) {t b X h₁ h₂ : ℝ} (ht : 0 ≤ t) (hb : 0 < b) (hX1 : 1 ≤ X) (hXK : (K : ℝ) ≤ X)
    (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (hi : 3 + D * Real.log X ≤ L)
    (hii : Ra * h₁ + Sa * h₂ ≤ K / 10)
    (hiii : Real.exp 2 * t * X / b ≤ 19 * K / 25)
    (hiv : 2 + D * Real.log (K * L) < K * L / 50) :
    (m₀ : ℝ) * ((K * L : ℝ) * Real.log 2 + (K * L : ℝ) * Real.log (K * L) +
          L * (K * (K - 1) / 2) * Real.log (Real.exp 2 * X + K) +
          K * (L * (L - 1) / 2) * (t * (Real.exp 2 * X) / b) -
          (K * L : ℝ) * (K * L - 1) / 2 * Real.log (Real.exp 2 * X / X)) +
        ((D - m₀ : ℕ) : ℝ) * ((K * L : ℝ) / 2 * Real.log (K * L) + L * (K * (K - 1) / 2) * Real.log
            X) +
        ((L - 1 : ℕ) : ℝ) * Ra * (K * L) * h₁ +
        ((L - 1 : ℕ) : ℝ) * Sa * (K * L) * h₂ < 0 := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hm' : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₁
  have hD' : (m₀ : ℝ) ≤ D := by exact_mod_cast hmD
  rw [Nat.cast_sub hmD, Nat.cast_sub hL, Nat.cast_one]
  have hXpos : 0 < X := by linarith
  set ℓ := Real.log X with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hX1
  set ν : ℝ := K * L with hν
  have hν1 : 1 ≤ ν := by nlinarith
  have hlν : 0 ≤ Real.log ν := Real.log_nonneg hν1
  
  have hρX : Real.log (Real.exp 2 * X / X) = 2 := by
    rw [mul_div_assoc, div_self hXpos.ne', mul_one, Real.log_exp]
  have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hρK0 : 0 ≤ Real.log (Real.exp 2 * X + K) := Real.log_nonneg (by nlinarith)
  have hρK : Real.log (Real.exp 2 * X + K) ≤ 3 + ℓ := by
    have h3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have : Real.exp 2 * X + K ≤ Real.exp 3 * X := by
      rw [h3]
      nlinarith [mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ Real.exp 2 * X)]
    calc Real.log (Real.exp 2 * X + K) ≤ Real.log (Real.exp 3 * X) :=
          Real.log_le_log (by positivity) this
      _ = 3 + ℓ := by rw [Real.log_mul (by positivity) hXpos.ne', Real.log_exp]
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith
  have hlam : t * (Real.exp 2 * X) / b ≤ 19 * K / 25 := by
    rw [show t * (Real.exp 2 * X) / b = Real.exp 2 * t * X / b by ring]; exact hiii
  have hlam0 : 0 ≤ t * (Real.exp 2 * X) / b := by positivity
  rw [hρX]
  have hKK : (K : ℝ) * (K - 1) / 2 ≤ K * K / 2 := by
    have : (K : ℝ) * (K - 1) ≤ K * K := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hLL : (L : ℝ) * (L - 1) / 2 ≤ L * L / 2 := by
    have : (L : ℝ) * (L - 1) ≤ L * L := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hK0 : (0 : ℝ) ≤ K * (K - 1) / 2 := by
    have : (0 : ℝ) ≤ K * (K - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  
  set A := ν / 2 * Real.log ν + L * (K * (K - 1) / 2) * ℓ with hA
  set Hts := (L - 1) * Ra * ν * h₁ + (L - 1) * Sa * ν * h₂ with hHts
  have hA0 : 0 ≤ A := by
    have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ L) hK0) hℓ0
    have := mul_nonneg (by linarith : 0 ≤ ν / 2) hlν
    linarith
  have hHts0 : 0 ≤ Hts := by
    have : (0 : ℝ) ≤ L - 1 := by linarith
    positivity
  have hHtsle : Hts ≤ L * ν * (K / 10) := by
    have : Hts = (L - 1) * ν * (Ra * h₁ + Sa * h₂) := by rw [hHts]; ring
    rw [this]
    have h0 : 0 ≤ (Ra : ℝ) * h₁ + Sa * h₂ := by positivity
    have : (L - 1) * ν ≤ L * ν := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    calc (L - 1) * ν * (Ra * h₁ + Sa * h₂) ≤ L * ν * (Ra * h₁ + Sa * h₂) :=
          mul_le_mul_of_nonneg_right this h0
      _ ≤ L * ν * (K / 10) := mul_le_mul_of_nonneg_left hii (by positivity)
  
  set T := ν * Real.log 2 + ν * Real.log ν + L * (K * (K - 1) / 2) * Real.log (Real.exp 2 * X + K) +
    K * (L * (L - 1) / 2) * (t * (Real.exp 2 * X) / b) - ν * (ν - 1) / 2 * 2 with hT
  have hP3 : L * (K * (K - 1) / 2) * Real.log (Real.exp 2 * X + K) ≤ L * (K * K / 2) * (3 + ℓ) := by
    have : (L : ℝ) * (K * (K - 1) / 2) ≤ L * (K * K / 2) := mul_le_mul_of_nonneg_left hKK (by
        linarith)
    exact mul_le_mul this hρK hρK0 (by positivity)
  have hP4 : K * (L * (L - 1) / 2) * (t * (Real.exp 2 * X) / b) ≤
      K * (L * L / 2) * (19 * K / 25) := by
    have : (K : ℝ) * (L * (L - 1) / 2) ≤ K * (L * L / 2) := mul_le_mul_of_nonneg_left hLL (by
        linarith)
    exact mul_le_mul this hlam hlam0 (by positivity)
  have hA2 : L * (K * (K - 1) / 2) * ℓ ≤ L * (K * K / 2) * ℓ := by
    have : (L : ℝ) * (K * (K - 1) / 2) ≤ L * (K * K / 2) := mul_le_mul_of_nonneg_left hKK (by
        linarith)
    exact mul_le_mul_of_nonneg_right this hℓ0
  have hi' : L * (K * K / 2) * (3 + D * ℓ) ≤ ν * ν / 2 := by
    have : L * (K * K / 2) * (3 + D * ℓ) = ν * K / 2 * (3 + D * ℓ) := by rw [hν]; ring
    rw [this]
    calc ν * K / 2 * (3 + D * ℓ) ≤ ν * K / 2 * L :=
          mul_le_mul_of_nonneg_left hi (by positivity)
      _ = ν * ν / 2 := by rw [hν]; ring
  have hiv' : ν * (2 + D * Real.log ν) < ν * (ν / 50) := mul_lt_mul_of_pos_left hiv (by linarith)
  have hF : T + (D - 1) * A + Hts < 0 := by
    have hD1 : (0 : ℝ) ≤ D - 1 := by linarith
    have e1 : (D - 1) * A ≤ (D - 1) * (ν / 2 * Real.log ν + L * (K * K / 2) * ℓ) :=
      mul_le_mul_of_nonneg_left (by linarith) hD1
    have e2 : ν * Real.log 2 ≤ ν := mul_le_of_le_one_right (by linarith) hl2
    have e3 : (D - 1) * (ν / 2 * Real.log ν) ≤ (D - 1) * (ν * Real.log ν) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_nonneg (by linarith : (0:ℝ) ≤ ν) hlν]) hD1
    have e4 : L * ν * (K / 10) = ν * ν / 10 := by rw [hν]; ring
    have e5 : K * (L * L / 2) * (19 * K / 25) = 19 * (ν * ν) / 50 := by rw [hν]; ring
    have e6 : L * (K * K / 2) * (3 + ℓ) + (D - 1) * (L * (K * K / 2) * ℓ) =
        L * (K * K / 2) * (3 + D * ℓ) := by ring
    have e7 : (D - 1) * (ν / 2 * Real.log ν + L * (K * K / 2) * ℓ) =
        (D - 1) * (ν / 2 * Real.log ν) + (D - 1) * (L * (K * K / 2) * ℓ) := by ring
    have e8 : ν * (2 + D * Real.log ν) = 2 * ν + ν * Real.log ν + (D - 1) * (ν * Real.log ν) := by
        ring
    have e9 : ν * (ν - 1) / 2 * 2 = ν * ν - ν := by ring
    rw [hT]
    linarith
  have hE : (m₀ : ℝ) * T + (D - m₀) * A + Hts ≤ m₀ * (T + (D - 1) * A + Hts) := by
    have : 0 ≤ (D : ℝ) * (m₀ - 1) * A := by
      have : (0 : ℝ) ≤ m₀ - 1 := by linarith
      positivity
    have h2 : 0 ≤ ((m₀ : ℝ) - 1) * Hts := mul_nonneg (by linarith) hHts0
    have e : m₀ * (T + (D - 1) * A + Hts) - (m₀ * T + (D - m₀) * A + Hts) =
        D * (m₀ - 1) * A + (m₀ - 1) * Hts := by ring
    linarith
  have hneg : (m₀ : ℝ) * (T + (D - 1) * A + Hts) < 0 := mul_neg_of_pos_of_neg (by linarith) hF
  have : (m₀ : ℝ) * T + (D - m₀) * A + Hts < 0 := hE.trans_lt hneg
  rw [hT, hA, hHts] at this
  linarith

open NumberField Height Complex in


theorem linearForm_lower_bound_recipe {𝕂 : Type*} [Field 𝕂] [NumberField 𝕂] [DecidableEq 𝕂]
    (K L R₁ R₂ S₁ S₂ b₁ b₂ : ℕ) (hK : 1 ≤ K) (hL : 1 ≤ L) (hb₂ : 0 < b₂)
    (α₁ α₂ : 𝕂) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0)
    (h1 : L ≤ ((range R₁ ×ˢ range S₁).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card)
    (h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : 𝕂)).card)
    (w₀ : InfinitePlace 𝕂) (lam₁ lam₂ : ℂ) (hl₁ : exp lam₁ = w₀.embedding α₁)
    (hl₂ : exp lam₂ = w₀.embedding α₂) {X : ℝ} (hX1 : 1 ≤ X) (hXK : (K : ℝ) ≤ X)
    (hXmax : (((R₁ + R₂ - 2) * b₂ + (S₁ + S₂ - 2) * b₁ : ℕ) : ℝ) ≤ X)
    (hi : 3 + Module.finrank ℚ 𝕂 * Real.log X ≤ L)
    (hii : (R₁ + R₂ - 2 : ℕ) * Real.log (mulHeight₁ α₁) +
      (S₁ + S₂ - 2 : ℕ) * Real.log (mulHeight₁ α₂) ≤ K / 10)
    (hiii : Real.exp 2 * ‖lam₁‖ * X / b₂ ≤ 19 * K / 25)
    (hiv : 2 + Module.finrank ℚ 𝕂 * Real.log (K * L) < K * L / 50) :
    Real.exp (-(2 * (K * L : ℕ))) / 2 <
      ((L - 1 : ℕ) * (S₁ + S₂ - 2 : ℕ) * ‖b₂ * lam₂ - b₁ * lam₁‖ / b₂ : ℝ) := by
  have hXpos : 0 < X := by linarith
  have hm₁ : 1 ≤ w₀.mult := by exact_mod_cast (InfinitePlace.one_le_mult (w := w₀))
  have hmD : w₀.mult ≤ Module.finrank ℚ 𝕂 := by
    rw [← InfinitePlace.sum_mult_eq]
    exact Finset.single_le_sum (fun w _ => Nat.zero_le _) (Finset.mem_univ w₀)
  have hlog := hlog_of_conditions K L (Module.finrank ℚ 𝕂) w₀.mult (R₁ + R₂ - 2) (S₁ + S₂ - 2)
    hK hL hm₁ hmD (norm_nonneg lam₁) (by exact_mod_cast hb₂ : (0 : ℝ) < b₂) hX1 hXK
    (Real.log_nonneg (one_le_mulHeight₁ α₁)) (Real.log_nonneg (one_le_mulHeight₁ α₂)) hi hii hiii
        hiv
  have hρ : X ≤ Real.exp 2 * X := le_mul_of_one_le_left hXpos.le (Real.one_le_exp (by norm_num))
  have key := linearForm_lower_bound_log K L R₁ R₂ S₁ S₂ b₁ b₂ hK hL hb₂ α₁ α₂ hα₁ hα₂ h1 h2 w₀
    lam₁ lam₂ hl₁ hl₂ hXpos hρ hXmax hlog
  have hXρ : X / (Real.exp 2 * X) = Real.exp (-2) := by
    rw [div_mul_eq_div_div_swap, div_self hXpos.ne', Real.exp_neg, one_div]
  rw [hXρ, ← Real.exp_nat_mul] at key
  have hle : Real.exp ((K * L : ℕ) * -2) / 2 ≤ 1 := by
    have : Real.exp ((K * L : ℕ) * -2) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : (0 : ℝ) ≤ (K * L : ℕ) := Nat.cast_nonneg _
      linarith)
    linarith
  rw [min_eq_left hle] at key
  convert key using 3
  ring

end Laurent

end

section


open Finset

namespace Laurent

variable {𝕂 : Type*} [Field 𝕂]

lemma pow_injOn_of_not_root {α : 𝕂} (hα : α ≠ 0) (hroot : ∀ n : ℕ, 0 < n → α ^ n ≠ 1)
    {r r' : ℕ} (h : α ^ r = α ^ r') : r = r' := by
  wlog hlt : r < r' generalizing r r'
  · rcases Nat.lt_or_ge r' r with h' | h'
    · exact (this h.symm h').symm
    · omega
  exfalso
  apply hroot (r' - r) (by omega)
  have : α ^ r' = α ^ r * α ^ (r' - r) := by rw [← pow_add]; congr 1; omega
  rw [this] at h
  exact (mul_eq_left₀ (pow_ne_zero _ hα)).mp h.symm

theorem card_image_pow [DecidableEq 𝕂] (L : ℕ) (α₁ α₂ : 𝕂) (hα : α₁ ≠ 0)
    (hroot : ∀ n : ℕ, 0 < n → α₁ ^ n ≠ 1) :
    ((range L ×ˢ range 1).image fun p : ℕ × ℕ => α₁ ^ p.1 * α₂ ^ p.2).card = L := by
  rw [card_image_of_injOn, card_product, card_range, card_range, mul_one]
  intro p hp q hq hpq
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, Nat.lt_one_iff] at hp hq
  have h := hpq
  simp only [hp.2, hq.2, pow_zero, mul_one] at h
  exact Prod.ext (pow_injOn_of_not_root hα hroot h) (hp.2.trans hq.2.symm)

theorem card_image_lin [DecidableEq 𝕂] [CharZero 𝕂] (R S b₁ b₂ : ℕ) (hb₁ : 0 < b₁)
    (hcop : Nat.gcd b₁ b₂ = 1) (hR : R ≤ b₁) :
    ((range R ×ˢ range S).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : 𝕂)).card = R * S := by
  rw [card_image_of_injOn, card_product, card_range, card_range]
  intro p hp q hq hpq
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
  have h : p.1 * b₂ + p.2 * b₁ = q.1 * b₂ + q.2 * b₁ := Nat.cast_injective (R := 𝕂) hpq
  have hmod : p.1 * b₂ ≡ q.1 * b₂ [MOD b₁] := by
    have := congrArg (· % b₁) h
    simpa [Nat.ModEq, Nat.add_mul_mod_self_right] using this
  have h1 : p.1 = q.1 := by
    have := Nat.ModEq.cancel_right_of_coprime hcop hmod
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  rw [h1] at h
  have h2 : p.2 = q.2 := Nat.eq_of_mul_eq_mul_right hb₁ (by omega)
  exact Prod.ext h1 h2

end Laurent

end

section


namespace Laurent

theorem grid_fits_high_exponents {K L N : ℕ} {a₁ a₂ s b r u : ℝ}
    (hK : 2 ≤ K) (hL : 1 ≤ L)
    (hN : N = (K - 1) * L + 1)
    (hA : 1 ≤ a₁) (hB : 1 ≤ a₂) (hs : 0 < s) (hs2 : s^2 = N*a₁*a₂)
    (hKupper : (K:ℝ) ≤ 451 * L * a₁ * a₂)
    (hbig : 1000 * L * a₂ ≤ b) (hsK : 21*s ≤ K)
    (hr : r < s/a₁+1) (hu : s/a₂ ≤ u) : r ≤ b ∧ K ≤ u*b := by
  have hAr : 0 < a₁ := by linarith
  have hBr : 0 < a₂ := by linarith
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hKr : (2:ℝ) ≤ K := by exact_mod_cast hK
  have hP : 1 ≤ (L:ℝ)*a₂ := one_le_mul_of_one_le_of_one_le hLr hB
  have hN' : 2*(N:ℝ) ≥ (K:ℝ)*L := by
    rw [hN, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ K-2 by linarith) (Nat.cast_nonneg (α:=ℝ) L)]
  have bound₁ : s / a₁ ≤ 451 * L * a₂ / 21 := by
    apply (div_le_iff₀ hAr).mpr
    linarith only [hKupper, hsK]
  have rem : r ≤ b := by nlinarith only [bound₁, hr, hbig, hP]
  have ksq : (K:ℝ)^2 ≤ 902 * s^2 := calc
    _ ≤ (K:ℝ) * (451 * L * a₁ * a₂) :=
      by rw [sq]; exact mul_le_mul_of_nonneg_left hKupper (Nat.cast_nonneg _)
    _ = 451 * ((K:ℝ)*L) * (a₁*a₂) := by ring
    _ ≤ 451 * (2*(N:ℝ)) * (a₁*a₂) := by gcongr
    _ = _ := by rw [hs2]; ring
  have kscale : (K:ℝ) ≤ 100*s := by
    by_contra! bad
    have := mul_self_lt_mul_self (by positivity : 0 ≤ 100*s) bad
    nlinarith [sq_nonneg s]
  have ub : 100 * a₂ ≤ b := by
    have hh := le_mul_of_one_le_left (by linarith : 0 ≤ a₂) hLr
    nlinarith only [hbig, hh, hP, hB]
  have up : 0 ≤ u := (div_nonneg hs.le hBr.le).trans hu
  have su := (div_le_iff₀ hBr).mp hu
  have := mul_le_mul_of_nonneg_left ub up
  constructor
  · exact rem
  · linarith only [kscale, su, this]

end Laurent

end

section


namespace Laurent

theorem normalized_grid_parameters {P Q E : ℝ} {k l J K : ℕ} (hp : 1 ≤ P) (hq : 1 ≤ Q)
    (hE : E = 2 * Real.log (2255 * P * Q * (max (k:ℝ) (l:ℝ) + 1)))
    (hJ : J = ⌈3 + E⌉₊) (hK : K = ⌈450 * (J:ℝ)*P*Q⌉₊) :
    3 + E ≤ (J:ℝ) ∧ 450 * J * P * Q ≤ (K:ℝ) ∧ 0 ≤ E ∧
    (K:ℝ)*k ≤ Real.exp E ∧ (K:ℝ)*l ≤ Real.exp E ∧ (K:ℝ) ≤ 451 * J * P * Q := by
  let B := max (k:ℝ) (l:ℝ) + 1
  let V := 2255*P*Q*B
  have Bpos : 1 ≤ B := by dsimp [B]; linarith [le_max_left (k:ℝ) l, Nat.cast_nonneg (α:=ℝ) k]
  have VB : 2255 ≤ V := by
    have u := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp hq) Bpos
    dsimp [V]
    linarith only [u]
  have Vlarge : 0 < V := by linarith
  have hE' : E = 2 * Real.log V := hE
  have Epos : 0 ≤ E := by rw [hE']; positivity [Real.log_nonneg (by linarith : 1 ≤ V)]
  have eExp : Real.exp E = V^2 := by
    rw [hE', two_mul, Real.exp_add, Real.exp_log Vlarge, sq]
  have jlo : 3 + E ≤ (J:ℝ) := hJ ▸ Nat.le_ceil _
  have jhi : (J:ℝ) ≤ 5*V := by
    have ceiling : (J:ℝ) < 3+E+1 := hJ ▸ Nat.ceil_lt_add_one (by linarith)
    linarith only [ceiling, hE', Real.log_le_sub_one_of_pos Vlarge, VB]
  have base : 1 ≤ (J:ℝ)*P*Q := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) hp) hq
  have klo : 450 * J * P * Q ≤ (K:ℝ) := hK ▸ Nat.le_ceil _
  have khi : (K:ℝ) ≤ 451*J*P*Q := by
    have ce : (K:ℝ) < 450*J*P*Q+1 := hK ▸ Nat.ceil_lt_add_one (by positivity)
    linarith only [base, ce]
  have cap (u : ℕ) (hu : (u:ℝ) ≤ B) : (K:ℝ)*u ≤ Real.exp E := calc
    _ ≤ (451*J*P*Q)*B := mul_le_mul khi hu (Nat.cast_nonneg _) (by positivity)
    _ ≤ (451*(5*V)*P*Q)*B := by gcongr
    _ = V^2 := by dsimp [V]; ring
    _ = _ := eExp.symm
  refine ⟨jlo,klo,Epos,cap k ?_, cap l ?_,khi⟩
  · dsimp [B]; linarith [le_max_left (k:ℝ) l]
  · dsimp [B]; linarith [le_max_right (k:ℝ) l]

end Laurent

end

section


open Finset Real NumberField Height Complex

namespace Laurent

lemma one_le_log_of_four_le {x : ℝ} (hx : 4 ≤ x) : 1 ≤ Real.log x := by
  have h1 : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have h22 : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
  norm_num at this
  linarith

lemma exp_two_le : Real.exp 2 ≤ 15 / 2 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]
  nlinarith

lemma mul_sqrt_le {N K L a₁ a₂ c : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (ha : 0 ≤ a₁ * a₂)
    (hN : N ≤ K * L) (hKP : c ^ 2 * (L * a₁ * a₂) ≤ K) :
    c * Real.sqrt (N * a₁ * a₂) ≤ K := by
  have h1 : N * a₁ * a₂ ≤ (K / c) ^ 2 := by
    have : N * a₁ * a₂ ≤ K * (L * a₁ * a₂) := by
      have := mul_le_mul_of_nonneg_right hN ha
      linarith
    refine this.trans ?_
    rw [div_pow, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hKP hK
    calc _ = K * (c ^ 2 * (L * a₁ * a₂)) := by ring
      _ ≤ K * K := this
      _ = K ^ 2 := by ring
  have h2 : Real.sqrt (N * a₁ * a₂) ≤ K / c :=
    (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have := (le_div_iff₀ hc).mp h2
  linarith

lemma mul_norm_div_le {b₁ b₂ l₁ l₂ Λ a₁ a₂ Ra Sa X K c : ℝ} (hb₂ : 1 ≤ b₂) (hΛ : Λ < 1)
    (htri : b₁ * l₁ ≤ b₂ * l₂ + Λ) (hlam₁ : l₁ ≤ a₁) (hlam₂ : l₂ + 1 ≤ a₂)
    (hRa : 0 ≤ Ra) (hSa : 0 ≤ Sa) (hX : X = Ra * b₂ + Sa * b₁) (hc : 0 ≤ c)
    (hRS : c * (Ra * a₁ + Sa * a₂) ≤ K) : c * l₁ * X / b₂ ≤ K := by
  have hb : b₁ * l₁ ≤ b₂ * a₂ := by
    have := mul_le_mul_of_nonneg_left hlam₂ (by linarith : (0 : ℝ) ≤ b₂)
    linarith
  have h1 : l₁ * X ≤ b₂ * (Ra * a₁ + Sa * a₂) := by
    rw [hX]
    have := mul_le_mul_of_nonneg_left hlam₁ (mul_nonneg hRa (by linarith) : (0 : ℝ) ≤ Ra * b₂)
    have := mul_le_mul_of_nonneg_left hb hSa
    linarith
  rw [div_le_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left h1 hc
  have := mul_le_mul_of_nonneg_left hRS (by linarith : (0 : ℝ) ≤ b₂)
  linarith

lemma two_add_mul_log_lt {D E K L : ℝ} (hD0 : 0 ≤ D) (hK : 0 < K) (hL3 : 3 ≤ L)
    (hlogK : Real.log K ≤ E) (hL : 3 + D * E ≤ L) (hDL : D ≤ L - 3) (h50 : 50 * L ≤ K) :
    2 + D * Real.log (K * L) < K * L / 50 := by
  have hLpos : (0 : ℝ) < L := by linarith
  rw [Real.log_mul hK.ne' hLpos.ne']
  have h1 : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos hLpos
  have h2 := mul_le_mul_of_nonneg_left hlogK hD0
  have h3 := mul_le_mul_of_nonneg_left h1 hD0
  have h4 : D * (L - 1) ≤ (L - 3) * (L - 1) := mul_le_mul_of_nonneg_right hDL (by linarith)
  have h5 : 50 * L * L ≤ K * L := mul_le_mul_of_nonneg_right h50 hLpos.le
  nlinarith

lemma exp_neg_lt_of_key {x l Sa K L B n : ℝ} (hx : x = K * L) (hK64 : 64 ≤ K) (hL1 : 1 ≤ L)
    (hl : l ≤ L) (hSaK : Sa ≤ K) (hSa : 0 ≤ Sa) (hB : 1 ≤ B)
    (hn : 0 ≤ n) (key : Real.exp (-(2 * x)) / 2 < l * Sa * n / B) :
    Real.exp (-(9 / 4 * x)) < n := by
  have hx64 : 64 ≤ x := by rw [hx]; nlinarith
  have hRHS : l * Sa * n / B ≤ x * n := by
    rw [div_le_iff₀ (by linarith), hx]
    have h1 : l * Sa ≤ L * K := mul_le_mul hl hSaK hSa (by linarith)
    have := mul_le_mul_of_nonneg_right h1 hn
    have := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ K * L * n)
    linarith
  have hkey : Real.exp (-(2 * x)) < 2 * x * n := by
    have := key.trans_le hRHS
    linarith
  have hexp : Real.exp (-(9 / 4 * x)) * (2 * x) ≤ Real.exp (-(2 * x)) := by
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x / 4 by linarith)
    have h2x : 2 * x ≤ Real.exp (x / 4) := by nlinarith
    calc Real.exp (-(9 / 4 * x)) * (2 * x) ≤ Real.exp (-(9 / 4 * x)) * Real.exp (x / 4) :=
          mul_le_mul_of_nonneg_left h2x (Real.exp_pos _).le
      _ = Real.exp (-(2 * x)) := by rw [← Real.exp_add]; ring_nf
  have := hexp.trans_lt hkey
  rw [mul_comm (2 * x)] at this
  exact lt_of_mul_lt_mul_right this (by linarith)

lemma size_estimate {Ra Sa R₂ S₂ L a₁ a₂ s P K : ℝ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hs0 : 0 < s) (hRa : Ra = L + R₂ - 2) (hSa : Sa = S₂ - 1) (hRa0 : 0 ≤ Ra)
    (hSa1 : 1 ≤ Sa) (hR₂hi : R₂ < s / a₁ + 1) (hS₂hi : S₂ < s / a₂ + 2) (hP1 : L * a₁ ≤ P)
    (hP2 : 3 * a₂ ≤ P) (hKP : 450 * P ≤ K) (hsK : 21 * s ≤ K) :
    10 * (Ra * a₁ + Sa * a₂) ≤ K ∧ Ra + Sa ≤ K ∧ R₂ ≤ K := by
  have h1 : Ra * a₁ ≤ L * a₁ + s := by
    rw [hRa]
    have : (R₂ : ℝ) * a₁ ≤ (s / a₁ + 1) * a₁ := mul_le_mul_of_nonneg_right hR₂hi.le (by linarith)
    have h' : (s / a₁ + 1) * a₁ = s + a₁ := by
      rw [add_mul, div_mul_cancel₀ s (by linarith : a₁ ≠ 0), one_mul]
    linarith
  have h2 : Sa * a₂ ≤ s + a₂ := by
    rw [hSa]
    have : ((S₂ : ℝ) - 1) * a₂ ≤ (s / a₂ + 1) * a₂ :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h' : (s / a₂ + 1) * a₂ = s + a₂ := by
      rw [add_mul, div_mul_cancel₀ s (by linarith : a₂ ≠ 0), one_mul]
    linarith
  have hRS : 10 * (Ra * a₁ + Sa * a₂) ≤ K := by linarith
  have hRaSa : Ra + Sa ≤ K := by
    have : Ra ≤ Ra * a₁ := le_mul_of_one_le_right hRa0 ha₁
    have : Sa ≤ Sa * a₂ := le_mul_of_one_le_right (by linarith) ha₂
    linarith
  refine ⟨hRS, hRaSa, ?_⟩
  have : s / a₁ ≤ s := div_le_self hs0.le ha₁
  linarith

lemma x_bounds {X Ra Sa b₁ b₂ K E D L : ℝ} (hX : X = Ra * b₂ + Sa * b₁) (hRa0 : 0 ≤ Ra)
    (hSa1 : 1 ≤ Sa) (hXK : K ≤ X) (hKpos : 0 < K) (hK1 : 1 ≤ K) (hE₁ : K * b₁ ≤ Real.exp E)
    (hE₂ : K * b₂ ≤ Real.exp E) (hRaSa : Ra + Sa ≤ K) (hD0 : 0 ≤ D)
    (hL : 3 + D * E ≤ L) :
    K ≤ X ∧ 1 ≤ X ∧ 3 + D * Real.log X ≤ L := by
  have hXE : X ≤ Real.exp E := by
    have h1 : K * X ≤ K * Real.exp E := by
      rw [hX]
      have := mul_le_mul_of_nonneg_left hE₂ hRa0
      have := mul_le_mul_of_nonneg_left hE₁ (by linarith : (0 : ℝ) ≤ Sa)
      have := mul_le_mul_of_nonneg_right hRaSa (Real.exp_pos E).le
      linarith
    exact le_of_mul_le_mul_left h1 hKpos
  refine ⟨hXK, by linarith, ?_⟩
  have : Real.log X ≤ E := (Real.log_le_iff_le_exp (by linarith)).mpr hXE
  have := mul_le_mul_of_nonneg_left this hD0
  linarith

theorem linearForm_lower_bound_square_window {𝕂 : Type*} [Field 𝕂] [NumberField 𝕂]
    (K L b₁ b₂ : ℕ) (hb₂ : 0 < b₂) (hcop : Nat.gcd b₁ b₂ = 1)
    (α₁ α₂ : 𝕂) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hroot : ∀ n : ℕ, 0 < n → α₁ ^ n ≠ 1)
    (w₀ : InfinitePlace 𝕂) (lam₁ lam₂ : ℂ) (hl₁ : exp lam₁ = w₀.embedding α₁)
    (hl₂ : exp lam₂ = w₀.embedding α₂) {a₁ a₂ E : ℝ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (hH₁ : Real.log (mulHeight₁ α₁) ≤ a₁) (hH₂ : Real.log (mulHeight₁ α₂) ≤ a₂)
    (hlam₁ : ‖lam₁‖ ≤ a₁) (hlam₂ : ‖lam₂‖ + 1 ≤ a₂)
    (hL : 3 + Module.finrank ℚ 𝕂 * E ≤ L) (hK : 450 * L * a₁ * a₂ ≤ K)
    (hE0 : 0 ≤ E) (hE₁ : (K : ℝ) * b₁ ≤ Real.exp E) (hE₂ : (K : ℝ) * b₂ ≤ Real.exp E)
    (hKupper : (K:ℝ) ≤ 451 * L * a₁ * a₂) (hbig : 1000 * L * a₂ ≤ b₁) :
    Real.exp (-(9 / 4 * (K * L : ℕ))) < ‖b₂ * lam₂ - b₁ * lam₁‖ := by
  classical
  set D := Module.finrank ℚ 𝕂 with hD
  clear_value D
  
  have he2 : Real.exp 2 ≤ 15 / 2 := exp_two_le
  have he20 : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
  set e2 := Real.exp 2 with he2def
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hDE : 0 ≤ (D : ℝ) * E := mul_nonneg hD0 hE0
  have hL3 : (3 : ℝ) ≤ L := by linarith
  have hL1 : 1 ≤ L := by exact_mod_cast (show (1 : ℝ) ≤ L by linarith)
  set P := (L : ℝ) * a₁ * a₂ with hPdef
  have hLa₁ : (3 : ℝ) ≤ L * a₁ := le_trans hL3 (le_mul_of_one_le_right (by linarith) ha₁)
  have hP1 : (L : ℝ) * a₁ ≤ P := le_mul_of_one_le_right (by linarith) ha₂
  have hP2 : 3 * a₂ ≤ P := by
    change (3 : ℝ) * a₂ ≤ L * a₁ * a₂
    exact mul_le_mul_of_nonneg_right hLa₁ (by linarith)
  have hLP : (L : ℝ) ≤ P := (le_mul_of_one_le_right (by linarith) ha₁).trans hP1
  have hKP : 450 * P ≤ K := by rw [hPdef]; linarith
  have hK1 : 1 ≤ K := by exact_mod_cast (show (1 : ℝ) ≤ K by linarith)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hK1r : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hb₁ : 0 < b₁ := by
    have : (1:ℝ) ≤ L*a₂ := one_le_mul_of_one_le_of_one_le (by linarith) ha₂
    exact_mod_cast (show (0:ℝ) < b₁ by linarith)
  have hb₂r : (1 : ℝ) ≤ b₂ := by exact_mod_cast hb₂
  have hlogK : Real.log K ≤ E := by
    rw [Real.log_le_iff_le_exp hKpos]
    refine le_trans ?_ hE₁
    nlinarith
  have hE1 : 1 ≤ E := by
    linarith [one_le_log_of_four_le (show (4 : ℝ) ≤ K by linarith)]
  have hDL : (D : ℝ) ≤ L - 3 := by nlinarith
  
  by_cases hΛ1 : 1 ≤ ‖(b₂ : ℂ) * lam₂ - b₁ * lam₁‖
  · refine lt_of_lt_of_le ?_ hΛ1
    rw [Real.exp_lt_one_iff]
    have : (0 : ℝ) < ((K * L : ℕ) : ℝ) := by
      have : 0 < K * L := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    linarith
  push Not at hΛ1
  
  set N : ℕ := (K - 1) * L + 1 with hN
  have hNKL : N ≤ K * L := by
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    simp only [hN, Nat.add_sub_cancel, add_mul, one_mul]
    omega
  have hNpos : (0 : ℝ) < N := by positivity
  have hNKLr : (N : ℝ) ≤ K * L := by exact_mod_cast hNKL
  set s := Real.sqrt (N * a₁ * a₂) with hsdef
  have hNa : (0 : ℝ) < N * a₁ * a₂ := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.mpr hNa
  have hs2 : s ^ 2 = N * a₁ * a₂ := Real.sq_sqrt hNa.le
  have hsK : 21 * s ≤ K :=
    mul_sqrt_le (by norm_num) hKpos.le (by positivity) hNKLr (by rw [← hPdef]; linarith)
  set R₂ := ⌈s / a₁⌉₊ with hR₂def
  set S₂ := ⌈s / a₂⌉₊ + 1 with hS₂def
  have hR₂lo : s / a₁ ≤ R₂ := Nat.le_ceil _
  have hsa₁ : 0 < s / a₁ := div_pos hs0 (by linarith)
  have hsa₂ : 0 < s / a₂ := div_pos hs0 (by linarith)
  have hR₂hi : (R₂ : ℝ) < s / a₁ + 1 := Nat.ceil_lt_add_one hsa₁.le
  have hS₂lo : s / a₂ + 1 ≤ S₂ := by
    simp only [hS₂def, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (s / a₂)]
  have hS₂hi : (S₂ : ℝ) < s / a₂ + 2 := by
    simp only [hS₂def, Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (R := ℝ) hsa₂.le]
  have hR₂1 : 1 ≤ R₂ := Nat.one_le_iff_ne_zero.mpr (by
    intro h
    rw [h, Nat.cast_zero] at hR₂lo
    linarith)
  have hS₂2 : 2 ≤ S₂ := by
    have : 1 ≤ ⌈s / a₂⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h
      have h' := Nat.le_ceil (s / a₂)
      rw [h, Nat.cast_zero] at h'
      linarith)
    omega
  have hRa : (((L + R₂ - 2 : ℕ)) : ℝ) = L + R₂ - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hSa : (((1 + S₂ - 2 : ℕ)) : ℝ) = S₂ - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  set Ra : ℝ := (((L + R₂ - 2 : ℕ)) : ℝ) with hRadef
  set Sa : ℝ := (((1 + S₂ - 2 : ℕ)) : ℝ) with hSadef
  have hRa0 : 0 ≤ Ra := Nat.cast_nonneg _
  have hSa1 : 1 ≤ Sa := by rw [hSa]; have : (2 : ℝ) ≤ S₂ := by exact_mod_cast hS₂2
                           linarith
  clear_value Ra Sa R₂ S₂ s N P e2
  clear hR₂def hS₂def hsdef
  obtain ⟨hRS, hRaSa, hR₂K⟩ := size_estimate ha₁ ha₂ hs0 hRa hSa hRa0 hSa1 hR₂hi
    hS₂hi hP1 hP2 hKP hsK
  have hSaLo : s/a₂ ≤ Sa := by linarith
  obtain ⟨hR₂bound, hGrid⟩ := grid_fits_high_exponents
    (show 2 ≤ K by exact_mod_cast (show (2:ℝ) ≤ K by linarith)) hL1 hN ha₁ ha₂ hs0 hs2
    hKupper hbig hsK hR₂hi hSaLo
  have hR₂b : R₂ ≤ b₁ := by exact_mod_cast hR₂bound
  
  set X : ℝ := (((L + R₂ - 2) * b₂ + (1 + S₂ - 2) * b₁ : ℕ) : ℝ) with hXdef
  have hX : X = Ra * b₂ + Sa * b₁ := by rw [hXdef, hRadef, hSadef]; push_cast; ring
  have hWide : (K:ℝ) ≤ X := by
    rw [hX]
    exact hGrid.trans (le_add_of_nonneg_left (mul_nonneg hRa0 (Nat.cast_nonneg _)))
  obtain ⟨hXK, hX1, hi⟩ := x_bounds hX hRa0 hSa1 hWide hKpos hK1r hE₁ hE₂ hRaSa hD0 hL
  have hQ0 : 0 ≤ Ra * a₁ + Sa * a₂ := by
    have := mul_nonneg hRa0 (by linarith : (0 : ℝ) ≤ a₁)
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ Sa) (by linarith : (0 : ℝ) ≤ a₂)
    linarith
  have hii : (((L + R₂ - 2 : ℕ)) : ℝ) * Real.log (mulHeight₁ α₁) +
      (((1 + S₂ - 2 : ℕ)) : ℝ) * Real.log (mulHeight₁ α₂) ≤ K / 10 := by
    have := mul_le_mul_of_nonneg_left hH₁ hRa0
    have := mul_le_mul_of_nonneg_left hH₂ (by linarith : (0 : ℝ) ≤ Sa)
    rw [← hRadef, ← hSadef]
    linarith
  have hiii : e2 * ‖lam₁‖ * X / b₂ ≤ 19 * K / 25 := by
    have htri : (b₁ : ℝ) * ‖lam₁‖ ≤ b₂ * ‖lam₂‖ + ‖(b₂ : ℂ) * lam₂ - b₁ * lam₁‖ := by
      have := norm_sub_le ((b₂ : ℂ) * lam₂) ((b₂ : ℂ) * lam₂ - b₁ * lam₁)
      rwa [sub_sub_cancel, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at this
    have hcQ := mul_le_mul_of_nonneg_right he2 hQ0
    exact mul_norm_div_le hb₂r hΛ1 htri hlam₁ hlam₂ hRa0 (by linarith) hX he20 (by linarith)
  have hiv : 2 + D * Real.log (K * L) < K * L / 50 :=
    two_add_mul_log_lt hD0 hKpos hL3 hlogK hL hDL (by linarith)
  have h1 := (card_image_pow L α₁ α₂ hα₁ hroot).ge
  have h2 : (K - 1) * L <
      ((range R₂ ×ˢ range S₂).image fun p : ℕ × ℕ => ((p.1 * b₂ + p.2 * b₁ : ℕ) : 𝕂)).card := by
    rw [card_image_lin R₂ S₂ b₁ b₂ hb₁ hcop hR₂b]
    have : (N : ℝ) ≤ R₂ * S₂ := by
      have hprod : s / a₁ * (s / a₂) = N := by
        rw [div_mul_div_comm, ← sq, hs2]
        field_simp
      rw [← hprod]
      exact mul_le_mul hR₂lo (by linarith) hsa₂.le (by linarith)
    have : N ≤ R₂ * S₂ := by exact_mod_cast this
    omega
  rw [hD] at hi hiv
  rw [he2def] at hiii
  have key := linearForm_lower_bound_recipe K L L R₂ 1 S₂ b₁ b₂ hK1 hL1 hb₂ α₁ α₂ hα₁ hα₂ h1 h2
    w₀ lam₁ lam₂ hl₁ hl₂ hX1 hXK le_rfl hi hii hiii hiv
  rw [← hSadef] at key
  
  have hL' : (((L - 1 : ℕ)) : ℝ) ≤ L := by rw [Nat.cast_sub hL1]; simp
  exact exp_neg_lt_of_key (by push_cast; ring) (by linarith) (by linarith) hL' (by linarith)
    (by linarith) hb₂r (norm_nonneg _) key


end Laurent

end

section

open NumberField Height Complex

namespace Laurent

set_option maxHeartbeats 1200000 in
 
theorem rational_window_bound {p q k l J K : ℕ} {P Q : ℝ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hl : 0 < l) (cop : k.Coprime l)
    (hP : Real.log p + 1 ≤ P) (hQ : Real.log q + 1 ≤ Q)
    (hJ : J = ⌈3 + 2 * Real.log (2255 * P * Q * (max (k:ℝ) (l:ℝ) + 1))⌉₊)
    (hK : K = ⌈450 * (J:ℝ)*P*Q⌉₊) (big : 1000 * J * Q ≤ k) :
    Real.exp (-(9/4 * ((K*J:ℕ):ℝ))) < |(k:ℝ)*Real.log p-(l:ℝ)*Real.log q| := by
  have p₀ : 0 < (p:ℝ) := by exact_mod_cast (by omega : 0 < p)
  have q₀ : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have lp := Real.log_natCast_nonneg p
  have lq := Real.log_natCast_nonneg q
  have Pbig : 1 ≤ P := by linarith
  have Qbig : 1 ≤ Q := by linarith
  let E := 2 * Real.log (2255 * P * Q * (max (k:ℝ) (l:ℝ) + 1))
  obtain ⟨JL,Klo,Epos,Ek,El,Ku⟩ := normalized_grid_parameters (E:=E) Pbig Qbig rfl hJ hK
  have root : ∀ n : ℕ, 0<n → (p:ℚ)^n ≠ 1 :=
    fun n hn => (one_lt_pow₀ (by exact_mod_cast (show 1 < p by omega)) hn.ne').ne'
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace ℚ))
  have ep : Complex.exp (Real.log (p:ℝ):ℂ) = w.embedding (p:ℚ) := by
    rw [map_natCast, ← Complex.ofReal_exp, Real.exp_log p₀, Complex.ofReal_natCast]
  have eq' : Complex.exp (Real.log (q:ℝ):ℂ) = w.embedding (q:ℚ) := by
    rw [map_natCast, ← Complex.ofReal_exp, Real.exp_log q₀, Complex.ofReal_natCast]
  have : NeZero p := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  have hHP : Real.log (mulHeight₁ (p:ℚ)) ≤ P := by rw [Rat.mulHeight₁_natCast]; linarith
  have hHQ : Real.log (mulHeight₁ (q:ℚ)) ≤ Q := by rw [Rat.mulHeight₁_natCast]; linarith
  have nl : ‖(Real.log (p:ℝ):ℂ)‖ ≤ P := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg lp]; linarith
  have nr : ‖(Real.log (q:ℝ):ℂ)‖ + 1 ≤ Q := by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg lq]
  have pp : (p:ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have qq : (q:ℚ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have jj : 3 + (Module.finrank ℚ ℚ : ℝ) * E ≤ J := by rw [Module.finrank_self, Nat.cast_one, one_mul]; exact JL
  have key := linearForm_lower_bound_square_window (𝕂:=ℚ) (a₁:=P) (a₂:=Q) (E:=E) K J k l hl cop (p:ℚ) (q:ℚ) pp
    qq root w (Real.log (p:ℝ):ℂ) (Real.log (q:ℝ):ℂ) ep eq' Pbig Qbig hHP hHQ nl nr
    jj Klo Epos Ek El Ku big
  have normEq : ‖(l:ℂ) * (Real.log (q:ℝ):ℂ) - (k:ℂ) * (Real.log (p:ℝ):ℂ)‖ =
      |(k:ℝ)*Real.log p-(l:ℝ)*Real.log q| := calc
    _ = ‖(((l:ℝ)*Real.log q - (k:ℝ)*Real.log p : ℝ):ℂ)‖ := by push_cast; rfl
    _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  exact key.trans_eq normEq

end Laurent

end

section

namespace LegendreTheta

def Target : Prop := by
  classical
  exact
    let beta (q d m : ℕ) : ℝ :=
      if m % q = 1 then
        ArithmeticFunction.vonMangoldt m *
          (if d ∣ m then 1 else if ∃ j ∈ Finset.range d, j ^ 2 % d = m % d then 0 else 2)
      else 0
    let H (x : ℝ) (m : ℕ) : ℝ := max 0 ((m : ℝ)⁻¹ - x⁻¹)
    let R (q d : ℕ) (x : ℝ) : ℝ :=
      (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, beta q d m * H x m) - Real.log x / (Nat.totient q : ℝ)
    let delta (G : ℝ → ℝ) (n : ℕ) : ℝ :=
      (n : ℝ) * G ((n : ℝ) ^ 2) - (2 * (n : ℝ) + 1) * G ((n : ℝ) * (n + 1 : ℕ)) +
        ((n : ℝ) + 1) * G (((n : ℝ) + 1) ^ 2)
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N,
      (∀ m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n), ¬ m.Prime) →
      (((Finset.Icc n (2 * n)).filter (fun r =>
        r.Prime ∧ ∃ d : ℕ, d.Prime ∧ d % (18480 * r) = (18480 * r) / 2 - 1 ∧
          -delta (R (18480 * r) d) n < Real.log (1 + 1 / (n : ℝ)) / (Nat.totient (18480 * r) : ℝ))).card : ℝ)
        ≤ C * Real.sqrt (Real.log n)

end LegendreTheta

end

section

namespace LegendreThetaTriangle

noncomputable def H (x : ℝ) (m : ℕ) : ℝ :=
  max 0 ((m : ℝ)⁻¹ - x⁻¹)

noncomputable def weightedSum (β : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, β m * H x m

noncomputable def remainder (β : ℕ → ℝ) (v : ℝ) (x : ℝ) : ℝ :=
  weightedSum β x - Real.log x / v

noncomputable def delta (G : ℝ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * G ((n : ℝ) ^ 2) -
    (2 * (n : ℝ) + 1) * G ((n : ℝ) * (n + 1 : ℕ)) +
    ((n : ℝ) + 1) * G (((n : ℝ) + 1) ^ 2)

private theorem weightedSum_in_window {β : ℕ → ℝ} {n k : ℕ}
    (lower : n ^ 2 ≤ k) (upper : k ≤ (n + 1) ^ 2)
    (empty : ∀ m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n), β m = 0) :
    weightedSum β k =
      (∑ m ∈ Finset.Icc 1 (n ^ 2), β m * (m : ℝ)⁻¹) -
      (∑ m ∈ Finset.Icc 1 (n ^ 2), β m) * (k : ℝ)⁻¹ := by
  rw [weightedSum, Nat.floor_natCast]
  have restrict : (∑ m ∈ Finset.Icc 1 (n ^ 2), β m * H k m) =
      ∑ m ∈ Finset.Icc 1 k, β m * H k m := by
    apply Finset.sum_subset
    · exact Finset.Icc_subset_Icc_right lower
    · intro m hm outside
      obtain ⟨mpos, mk⟩ := Finset.mem_Icc.mp hm
      have mlo : n ^ 2 < m := by
        by_contra! h
        exact outside (Finset.mem_Icc.mpr ⟨mpos, h⟩)
      by_cases top : m = (n + 1) ^ 2
      · have km : k = m := by omega
        simp [km, H]
      · have h : m ≤ n ^ 2 + 2 * n := by
          have := mk.trans upper
          have : (n+1)^2 = n^2+2*n+1 := by ring
          omega
        rw [empty _ (Finset.mem_Ioc.mpr ⟨mlo,h⟩), zero_mul]
  rw [← restrict, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨mpos, mlo⟩ := Finset.mem_Icc.mp hm
  have h₁ : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h₂ : (m : ℝ) ≤ k := by exact_mod_cast mlo.trans lower
  have pos : (k : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ := inv_anti₀ h₁ h₂
  rw [H, max_eq_right (sub_nonneg.mpr pos), mul_sub]

 
theorem delta_remainder_eq_of_window_zero {β : ℕ → ℝ} {n : ℕ} (v : ℝ) (hn : 1 ≤ n)
    (empty : ∀ m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n), β m = 0) :
    delta (remainder β v) n = - (Real.log (1 + 1 / (n : ℝ)) / v) := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have succpos : 0 < (n : ℝ) + 1 := by positivity
  have ab : n ^ 2 ≤ n * (n + 1) := by nlinarith
  have bc : n * (n + 1) ≤ (n + 1) ^ 2 := by nlinarith
  have lo := weightedSum_in_window (le_refl (n^2)) (ab.trans bc) empty
  have mid := weightedSum_in_window ab bc empty
  have hi := weightedSum_in_window (ab.trans bc) (le_refl ((n+1)^2)) empty
  push_cast at lo mid hi
  have logRatio : Real.log (1 + 1 / (n : ℝ)) =
      Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
    rw [← Real.log_div succpos.ne' pos.ne']
    congr 1
    field_simp
  rw [delta]
  simp only [remainder, Nat.cast_add, Nat.cast_one, lo, mid, hi, Real.log_pow,
    Real.log_mul pos.ne' succpos.ne', logRatio, Nat.cast_ofNat]
  let A := ∑ m ∈ Finset.Icc 1 (n ^ 2), β m * (m : ℝ)⁻¹
  let B := ∑ m ∈ Finset.Icc 1 (n ^ 2), β m
  change n * (A - B * ((n : ℝ)^2)⁻¹ - 2 * Real.log n / v) -
    (2 * n + 1) * (A - B * ((n : ℝ)*(n+1))⁻¹ - (Real.log n + Real.log (n+1)) / v) +
    (n + 1) * (A - B * (((n : ℝ)+1)^2)⁻¹ - 2 * Real.log (n+1) / v) =
    - ((Real.log (n+1) - Real.log n) / v)
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  field_simp [pos.ne', succpos.ne']
  ring

end LegendreThetaTriangle

end

section

open Finset

namespace LegendreTheta

 
theorem large_modulus_unique {n m r s : ℕ} (hn : 2 ≤ n)
    (hm : m ∈ Ioc (n^2) (n^2+2*n)) (hr : r.Prime) (hs : s.Prime)
    (hnr : n ≤ r) (hns : n ≤ s)
    (hrd : 18480*r ∣ m-1) (hsd : 18480*s ∣ m-1) : r = s := by
  by_contra hne
  have hd : 18480 ∣ m-1 := (dvd_mul_right 18480 r).trans hrd
  have hr' : r ∣ (m-1)/18480 := (Nat.dvd_div_iff_mul_dvd hd).mpr (by simpa [Nat.mul_comm] using hrd)
  have hs' : s ∣ (m-1)/18480 := (Nat.dvd_div_iff_mul_dvd hd).mpr (by simpa [Nat.mul_comm] using hsd)
  have hrs := ((Nat.coprime_primes hr hs).mpr hne).mul_dvd_of_dvd_of_dvd hr' hs'
  have hrow := mem_Ioc.mp hm
  have hn2 : 2 ≤ n^2 := by nlinarith [Nat.le_mul_self n]
  have hmpos : 0 < m-1 := by omega
  have hpos : 0 < (m-1)/18480 := Nat.div_pos (Nat.le_of_dvd hmpos hd) (by decide)
  have hle := (Nat.mul_le_mul hnr hns).trans (Nat.le_of_dvd hpos hrs)
  have hu : (m-1)/18480 < n*n := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 18480)).mpr
    have : m-1 ≤ n^2+2*n := (Nat.sub_le _ _).trans hrow.2
    nlinarith [Nat.le_mul_self n]
  omega


theorem exceptional_card_le_witnesses {n : ℕ} (hn : 2 ≤ n) (E W : Finset ℕ)
    (hE : ∀ r ∈ E, r.Prime ∧ n ≤ r)
    (hW : W ⊆ Ioc (n^2) (n^2+2*n))
    (witness : ∀ r ∈ E, ∃ m ∈ W, 18480*r ∣ m-1) : E.card ≤ W.card := by
  classical
  choose f hf hdiv using witness
  apply Finset.card_le_card_of_injective (f := fun r : E => (⟨f r r.property, hf r r.property⟩ : W))
  intro r s h
  have he := congrArg Subtype.val h
  change f r r.property = f s s.property at he
  apply Subtype.ext
  exact large_modulus_unique hn (hW (hf s s.property)) (hE _ r.property).1
    (hE _ s.property).1 (hE _ r.property).2 (hE _ s.property).2
    (he ▸ hdiv _ r.property) (hdiv _ s.property)

end LegendreTheta

end

section

open Finset

namespace LegendreTheta

noncomputable def powers (n : ℕ) : Finset ℕ := by
  classical
  exact (Ioc (n^2) (n^2+2*n)).filter fun m => IsPrimePow m ∧ ¬ m.Prime

noncomputable def residueWeight (q d m : ℕ) : ℝ := by
  classical
  exact if m % q = 1 then
    ArithmeticFunction.vonMangoldt m *
      (if d ∣ m then 1 else if ∃ j ∈ range d, j ^ 2 % d = m % d then 0 else 2)
  else 0

theorem of_power_bound
    (mass : ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      ((powers n).card : ℝ) ≤ C * Real.sqrt (Real.log n)) : Target := by
  classical
  obtain ⟨C,hC,N,hN⟩ := mass
  refine ⟨C,hC,max N 3,le_max_right _ _,?_⟩
  intro n hn empty
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  apply le_trans _ (hN n ((le_max_left _ _).trans hn))
  apply Nat.cast_le.mpr
  apply exceptional_card_le_witnesses (n := n) (by omega)
  · intro r hr
    exact ⟨(mem_filter.mp hr).2.1, (mem_Icc.mp (mem_filter.mp hr).1).1⟩
  · exact filter_subset _ _
  · intro r hr
    rcases (mem_filter.mp hr).2.2 with ⟨d, _, _, hloss⟩
    have hr0 := (mem_filter.mp hr).2.1.pos
    let q := 18480*r
    change -LegendreThetaTriangle.delta
      (LegendreThetaTriangle.remainder (residueWeight q d) (Nat.totient q)) n <
      Real.log (1+1/(n:ℝ)) / (Nat.totient q : ℝ) at hloss
    obtain ⟨m,hm,hweight⟩ : ∃ m ∈ Ioc (n^2) (n^2+2*n), residueWeight q d m ≠ 0 := by
      by_contra! hempty
      rw [LegendreThetaTriangle.delta_remainder_eq_of_window_zero _ (by omega) hempty,
        neg_neg] at hloss
      exact (lt_irrefl _ hloss)
    by_cases hmod : m % q = 1
    · have hv : ArithmeticFunction.vonMangoldt m ≠ 0 := by
        intro hz
        simp [residueWeight, hmod, hz] at hweight
      refine ⟨m, mem_filter.mpr ⟨hm, ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hv,
        empty m hm⟩, ?_⟩
      apply Nat.ModEq.dvd' (a := 1) (b := m)
      change 1 % q = m % q
      rw [hmod, Nat.mod_eq_of_lt (show 1 < q by dsimp [q]; omega)]
    · simp [residueWeight,hmod] at hweight

end LegendreTheta

end

section

open Finset
namespace LegendreTheta

 
theorem next_power_ge_square {n a b e : ℕ} (he : 2 ≤ e) (ha : n^2 < a^e)
    (hab : a < b) : (n+1)^2 ≤ b^e := by
  obtain ⟨k,rfl⟩ : ∃ k, e = k+2 := ⟨e-2, by omega⟩
  have ha0 : 0 < a := by
    by_contra! h
    obtain rfl : a = 0 := by omega
    simp at ha
  let r := a^k
  have hr : 1 ≤ r := Nat.pow_pos ha0
  have ha' : n^2 < r*a^2 := by simpa [r,pow_add] using ha
  have hs : n < r*a := by
    apply (Nat.pow_lt_pow_iff_left (n:=2) (by decide)).mp
    rw [Nat.mul_pow]
    exact ha'.trans_le (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 2 ≠ 0) r))
  calc
    (n+1)^2 ≤ r*(a+1)^2 := by nlinarith
    _ ≤ b^k * b^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hab.le k)
      (Nat.pow_le_pow_left hab 2)
    _ = b^(k+2) := (pow_add ..).symm

 
theorem fixed_exponent_unique {n e a b : ℕ} (he : 2 ≤ e)
    (ha : a^e ∈ Ioo (n^2) ((n+1)^2)) (hb : b^e ∈ Ioo (n^2) ((n+1)^2)) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact False.elim ((not_lt_of_ge (next_power_ge_square he (mem_Ioo.mp ha).1 h)) (mem_Ioo.mp hb).2)
  · exact h
  · exact False.elim ((not_lt_of_ge (next_power_ge_square he (mem_Ioo.mp hb).1 h)) (mem_Ioo.mp ha).2)


theorem window_prime_power_count {n T : ℕ} (W : Finset ℕ)
    (hW : W ⊆ Ioo (n^2) ((n+1)^2))
    (hpow : ∀ m ∈ W, ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ p^e = m)
    (hhigh : ∀ m ∈ W, ∀ l ∈ W,
      (∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ T < e ∧ p^e = m) →
      (∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ T < e ∧ p^e = l) → m = l) :
    W.card ≤ T.primeCounting + 1 := by
  classical
  let low (q : ℕ) := W.filter (fun m => ∃ b : ℕ, b^q = m)
  let high := W.filter (fun m => ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ T < e ∧ p^e = m)
  have low_count {q : ℕ} (hq : q ∈ T.primesLE) : (low q).card ≤ 1 := by
    apply card_le_one.mpr
    intro m hm l hl
    obtain ⟨hm, b, rfl⟩ := mem_filter.mp hm
    obtain ⟨hl, c, rfl⟩ := mem_filter.mp hl
    rw [fixed_exponent_unique (Nat.mem_primesLE.mp hq).2.two_le (hW hm) (hW hl)]
  have high_count : high.card ≤ 1 := by
    apply card_le_one.mpr
    intro m hm l hl
    exact hhigh m (mem_filter.mp hm).1 l (mem_filter.mp hl).1
      (mem_filter.mp hm).2 (mem_filter.mp hl).2
  have cover : W ⊆ (T.primesLE.biUnion low) ∪ high := by
    intro m hm
    obtain ⟨p,e,hp,he,eq⟩ := hpow m hm
    by_cases bound : e ≤ T
    · apply mem_union_left
      apply mem_biUnion.mpr
      refine ⟨e.minFac, Nat.mem_primesLE.mpr ⟨(Nat.minFac_le (by omega)).trans bound,
        Nat.minFac_prime (by omega)⟩, mem_filter.mpr ⟨hm,?_⟩⟩
      obtain ⟨d, hd⟩ := Nat.minFac_dvd e
      exact ⟨p^d, by rw [←pow_mul, Nat.mul_comm d, ←hd, eq]⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,p,e,hp,he,by omega,eq⟩)
  have low_total : (T.primesLE.biUnion low).card ≤ T.primeCounting := calc
    _ ≤ ∑ q ∈ T.primesLE, (low q).card := card_biUnion_le
    _ ≤ ∑ _q ∈ T.primesLE, 1 := sum_le_sum (fun _ h => low_count h)
    _ = _ := by simp [Nat.primesLE_card_eq_primeCounting]
  exact (card_le_card cover).trans (card_union_le _ _ |>.trans (Nat.add_le_add low_total high_count))

theorem window_prime_power_count_le_threshold {n T : ℕ} (W : Finset ℕ)
    (hW : W ⊆ Ioo (n^2) ((n+1)^2))
    (hpow : ∀ m ∈ W, ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ p^e = m)
    (hhigh : ∀ m ∈ W, ∀ l ∈ W,
      (∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ T < e ∧ p^e = m) →
      (∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ T < e ∧ p^e = l) → m = l) :
    W.card ≤ T + 1 := by
  have hT : T.primesLE ⊆ Ioc 0 T := fun q h =>
    mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp h).2.pos, (Nat.mem_primesLE.mp h).1⟩
  have h := card_le_card hT
  rw [Nat.primesLE_card_eq_primeCounting] at h
  simpa using (window_prime_power_count W hW hpow hhigh).trans (Nat.add_le_add_right h 1)

end LegendreTheta

end

section

namespace LegendreThetaBaker

open Filter

theorem prime_counting_at_threshold (A : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ L : ℝ in atTop,
      ((⌈A * Real.sqrt L * Real.log L⌉₊).primeCounting : ℝ) + 1 ≤
      (8 * (A + 1) + 1) * Real.sqrt L := by
  obtain ⟨B, hB⟩ := eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Real.tendsto_sqrt_atTop.eventually_ge_atTop B] with L hL hlog hLbig
  let t : ℕ := ⌈A * Real.sqrt L * Real.log L⌉₊
  have hs : 1 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by simpa using hL)
  have hprod : 1 ≤ Real.sqrt L * Real.log L := one_le_mul_of_one_le_of_one_le hs hlog
  have htlow : Real.sqrt L ≤ (t : ℝ) := by
    calc
      _ = 1 * Real.sqrt L * 1 := by ring
      _ ≤ A * Real.sqrt L * Real.log L := by gcongr
      _ ≤ _ := Nat.le_ceil _
  have htupper : (t : ℝ) ≤ (A + 1) * Real.sqrt L * Real.log L := by
    have hceil := Nat.ceil_lt_add_one (a := A * Real.sqrt L * Real.log L)
      (by positivity)
    change (t : ℝ) < _ at hceil
    linarith only [hceil, hprod]
  have hden : Real.log L / 2 ≤ Real.log t := by
    rw [← Real.log_sqrt (by linarith : 0 ≤ L)]
    exact Real.log_le_log (by linarith) htlow
  have hdenpos : 0 < Real.log t := by linarith
  have hratio : (t : ℝ) / Real.log t ≤ (2 * (A + 1)) * Real.sqrt L := by
    apply (div_le_iff₀ hdenpos).2
    calc
      _ ≤ (A + 1) * Real.sqrt L * Real.log L := htupper
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hden (show 0 ≤ 2 * (A + 1) * Real.sqrt L by positivity)
        linarith only [h]
  have hprime := hB (t : ℝ) (hLbig.trans htlow)
  simp only [Nat.floor_natCast] at hprime
  have hfour : Real.log 4 + 1 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (4 : ℝ))]
  have πbound : (t.primeCounting : ℝ) ≤ 4 * (2 * (A + 1) * Real.sqrt L) := by
    calc
      _ ≤ (Real.log 4 + 1) * (t : ℝ) / Real.log t := hprime
      _ = (Real.log 4 + 1) * ((t : ℝ) / Real.log t) := by ring
      _ ≤ _ := mul_le_mul hfour hratio (div_nonneg (Nat.cast_nonneg _) hdenpos.le) (by norm_num)
  change (t.primeCounting : ℝ) + 1 ≤ _
  linarith only [πbound, hs]

end LegendreThetaBaker

end

section

open Finset Filter

namespace LegendreTheta

private theorem same_base_compact {n p k l : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (h₁ : p^k ∈ Ioc (n^2) (n^2+2*n)) (h₂ : p^l ∈ Ioc (n^2) (n^2+2*n)) :
    p^k = p^l := by
  have impossible {u v : ℕ} (hu : n^2 < p^u) (hv : p^v ≤ n^2+2*n) (hlt : u<v) : False := by
    have H := Nat.pow_le_pow_right hp.pos (show u+1 ≤ v by omega)
    rw [pow_succ] at H
    have hh := Nat.mul_le_mul_left (p^u) hp.two_le
    nlinarith [show n*2 ≤ n*n from Nat.mul_le_mul_left n hn]
  rcases lt_trichotomy k l with h|h|h
  · exact (impossible (mem_Ioc.mp h₁).1 (mem_Ioc.mp h₂).2 h).elim
  · rw [h]
  · exact (impossible (mem_Ioc.mp h₂).1 (mem_Ioc.mp h₁).2 h).elim

theorem power_count_of_compact_spacing {A : ℝ} (hA : 1 ≤ A)
    (uniqueness : ∀ᶠ n : ℕ in atTop, ∀ p q k l : ℕ, p.Prime → q.Prime →
      n^2 < p^k → p^k ≤ n^2+2*n → n^2 < q^l → q^l ≤ n^2+2*n →
      A*Real.sqrt (Real.log n)*Real.log (Real.log n) < (k:ℝ) →
      A*Real.sqrt (Real.log n)*Real.log (Real.log n) < (l:ℝ) → p=q) :
    ∃ N : ℕ, ∀ n ≥ N, ((powers n).card : ℝ) ≤ (8*(A+1)+1)*Real.sqrt (Real.log n) := by
  classical
  have lim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have count := lim.eventually (LegendreThetaBaker.prime_counting_at_threshold A hA)
  apply eventually_atTop.1
  filter_upwards [uniqueness,count,eventually_ge_atTop (16 : ℕ)] with n hn small hn16
  let L := Real.log n
  let T := ⌈A*Real.sqrt L*Real.log L⌉₊
  have hW {m : ℕ} (hm : m ∈ powers n) := (mem_filter.mp hm).1
  have hcount : (powers n).card ≤ T.primeCounting+1 := by
    apply window_prime_power_count (n := n)
    · intro m hm
      rcases mem_Ioc.mp (hW hm) with ⟨lo,hi⟩
      exact mem_Ioo.mpr ⟨lo,by nlinarith⟩
    · intro m hm
      rcases (mem_filter.mp hm).2 with ⟨hpow,hprime⟩
      obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff m).mp hpow
      refine ⟨p,k,hp,?_,he⟩
      by_contra! small
      have : k=1 := by omega
      simp [this] at he
      exact hprime (he ▸ hp)
    · intro m hm b hb hmhigh hbhigh
      obtain ⟨p,k,hp,_,hk,rfl⟩ := hmhigh
      obtain ⟨q,l,hq,_,hl,rfl⟩ := hbhigh
      have hk' : A*Real.sqrt L*Real.log L < (k:ℝ) :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast hk)
      have hl' : A*Real.sqrt L*Real.log L < (l:ℝ) :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast hl)
      have eq := hn p q k l hp hq (mem_Ioc.mp (hW hm)).1 (mem_Ioc.mp (hW hm)).2
        (mem_Ioc.mp (hW hb)).1 (mem_Ioc.mp (hW hb)).2 hk' hl'
      subst q
      exact same_base_compact (by omega) hp (hW hm) (hW hb)
  have realCount : ((powers n).card:ℝ) ≤ (T.primeCounting:ℝ)+1 := by exact_mod_cast hcount
  exact realCount.trans small

end LegendreTheta

end

section

namespace LegendreTheta

theorem coprime_or_equal_in_window {n p q k l : ℕ} (hk : 0 < k)
    (ha : p ^ k ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2))
    (hb : q ^ l ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2)) :
    k.Coprime l ∨ p ^ k = q ^ l := by
  by_cases hc : k.Coprime l
  · exact Or.inl hc
  apply Or.inr
  have hne : k.gcd l ≠ 1 := fun h => hc (Nat.coprime_iff_gcd_eq_one.mpr h)
  have hpos := Nat.gcd_pos_of_pos_left l hk
  have hd : 2 ≤ k.gcd l := by omega
  obtain ⟨a, hka⟩ := Nat.gcd_dvd_left k l
  obtain ⟨b, hlb⟩ := Nat.gcd_dvd_right k l
  have hp : p ^ k = (p ^ a) ^ (k.gcd l) := by rw [← pow_mul, Nat.mul_comm a, ← hka]
  have hq : q ^ l = (q ^ b) ^ (k.gcd l) := by rw [← pow_mul, Nat.mul_comm b, ← hlb]
  have hab := fixed_exponent_unique hd (hp ▸ ha) (hq ▸ hb)
  rw [hp, hq, hab]

end LegendreTheta

end

section

namespace LegendreThetaBaker

open Filter


theorem eventual_laurent_parameters (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ T : ℝ in atTop, ∀ k l : ℕ, ∀ P Q : ℝ,
      1 ≤ P → 1 ≤ Q → (k:ℝ)*P ≤ 12*T → (l:ℝ)*Q ≤ 12*T →
      A*Real.sqrt T*Real.log T ≤ (k:ℝ) → A*Real.sqrt T*Real.log T ≤ (l:ℝ) →
      let J := ⌈3+2*Real.log (2255*P*Q*(max (k:ℝ) (l:ℝ)+1))⌉₊
      let K := ⌈450*(J:ℝ)*P*Q⌉₊
      1000*(J:ℝ)*Q ≤ k ∧ (K:ℝ)*J ≤ ε*T := by
  let A := max 1000 (Real.sqrt (20000000/ε))
  have bigA : 1000 ≤ A := le_max_left _ _
  have Ap : 0 < A := by linarith
  have sqA : 1000000 ≤ A^2 := by
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1000) bigA 2]
  have sqε : 20000000 ≤ ε*A^2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right 1000 (Real.sqrt (20000000/ε))) 2
    rw [Real.sq_sqrt (by positivity)] at h
    change 20000000/ε ≤ A^2 at h
    linarith only [(div_le_iff₀ hε).mp h]
  refine ⟨A, by linarith, ?_⟩
  have sublinear := Real.isLittleO_log_id_atTop.bound (show 0 < ε/24 by positivity)
  filter_upwards [eventually_ge_atTop (5000000 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, sublinear] with T hT hlog little
  have T0 : 0 < T := by linarith
  have log0 : 0 < Real.log T := by linarith
  have sqrt1 : 1 ≤ Real.sqrt T := Real.le_sqrt_of_sq_le (by linarith)
  have linlog : 12*Real.log T ≤ ε*T/2 := by
    have h : ‖Real.log T‖ ≤ (ε/24)*‖T‖ := little
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos log0, abs_of_pos T0] at h
    linarith
  intro k l P Q P1 Q1 kP lQ hk hl
  let J := ⌈3+2*Real.log (2255*P*Q*(max (k:ℝ) (l:ℝ)+1))⌉₊
  let K := ⌈450*(J:ℝ)*P*Q⌉₊
  change 1000*(J:ℝ)*Q ≤ k ∧ (K:ℝ)*J ≤ ε*T
  have cut1 : 1 ≤ A*Real.sqrt T*Real.log T := by
    calc
      _ ≤ (1:ℝ)*1*1 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul (by linarith : 1≤A) sqrt1 (by norm_num) Ap.le)
        hlog (by norm_num) (by positivity)
  have k1 := cut1.trans hk
  have l1 := cut1.trans hl
  have k0 : (0:ℝ) < k := by linarith
  have l0 : (0:ℝ) < l := by linarith
  have P0 : 0 < P := by linarith
  have Q0 : 0 < Q := by linarith
  have LP : P ≤ 12*T := by nlinarith only [mul_le_mul_of_nonneg_right k1 P0.le, kP]
  have LQ : Q ≤ 12*T := by nlinarith only [mul_le_mul_of_nonneg_right l1 Q0.le, lQ]
  have Lk : (k:ℝ) ≤ 12*T := by nlinarith only [mul_le_mul_of_nonneg_left P1 k0.le,kP]
  have Ll : (l:ℝ) ≤ 12*T := by nlinarith only [mul_le_mul_of_nonneg_left Q1 l0.le,lQ]
  have M0 : 0 < max (k:ℝ) (l:ℝ) := lt_max_of_lt_left k0
  have M : max (k:ℝ) (l:ℝ)+1 ≤ 13*T := by linarith [max_le Lk Ll]
  let X := 2255*P*Q*(max (k:ℝ) (l:ℝ)+1)
  have X1 : 1 ≤ X := by
    dsimp [X]
    nlinarith only [mul_le_mul (mul_le_mul P1 Q1 (by norm_num) P0.le)
      (show 1 ≤ max (k:ℝ) (l:ℝ)+1 by linarith) (by norm_num) (by positivity)]
  have X4 : X ≤ T^4 := by
    have h := mul_le_mul (mul_le_mul LP LQ Q0.le (by positivity)) M (by positivity) (by positivity)
    have S : 2255*12*12*13 ≤ T := by linarith only [hT]
    dsimp [X]
    nlinarith only [h,mul_le_mul_of_nonneg_right S (pow_nonneg T0.le 3)]
  have logX : Real.log X ≤ 4*Real.log T := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by linarith : 0<X) X4
  have Jbar : (J:ℝ) ≤ 12*Real.log T := by
    have ce := Nat.ceil_lt_add_one (show 0≤3+2*Real.log X by linarith [Real.log_nonneg X1])
    change (J:ℝ) < _ at ce
    linarith
  have kl : A^2*(Real.log T)^2*T ≤ (k:ℝ)*l := by
    calc
      _ = A^2*(Real.log T)^2*(Real.sqrt T)^2 := by rw [Real.sq_sqrt T0.le]
      _ = (A*Real.sqrt T*Real.log T)*(A*Real.sqrt T*Real.log T) := by ring
      _ ≤ _ := mul_le_mul hk hl (by positivity) k0.le
  constructor
  · apply le_of_mul_le_mul_right (a:=(l:ℝ)) _ l0
    have h₁ := mul_le_mul_of_nonneg_left lQ (show 0≤1000*(J:ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_right Jbar (show 0≤T by positivity)
    have h₃ := mul_le_mul_of_nonneg_right sqA (show 0≤(Real.log T)^2*T by positivity)
    have h₄ := mul_le_mul_of_nonneg_right hlog (show 0≤Real.log T*T by positivity)
    nlinarith only [h₁,h₂,h₃,h₄,kl]
  · have ceilK := Nat.ceil_lt_add_one (show 0 ≤ 450*(J:ℝ)*P*Q by positivity)
    change (K:ℝ) < _ at ceilK
    have head : 450*(J:ℝ)^2*P*Q ≤ ε*T/2 := by
      apply le_of_mul_le_mul_right (a:=(k:ℝ)*l) _ (by positivity)
      have pqkl := mul_le_mul kP lQ (by positivity) (by positivity)
      have b := mul_le_mul_of_nonneg_left pqkl (show 0 ≤ 450*(J:ℝ)^2 by positivity)
      have j := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg J) Jbar 2)
        (show 0 ≤ T^2 by positivity)
      have s := mul_le_mul_of_nonneg_right sqε (show 0≤(Real.log T)^2*T^2 by positivity)
      have f := mul_le_mul_of_nonneg_left kl (show 0≤ ε*T by positivity)
      nlinarith only [b,j,s,f]
    have Jtail := Jbar.trans linlog
    nlinarith only [mul_le_mul_of_nonneg_right ceilK.le (Nat.cast_nonneg J),head,Jtail]

end LegendreThetaBaker

end

section

open Filter Finset

namespace LegendreTheta

private theorem window_log_interval {n p k : ℕ} (hn : 16≤n) (hp : p.Prime)
    (low : n^2<p^k) (high : p^k≤n^2+2*n) :
    2*Real.log n ≤ (k:ℝ)*Real.log p ∧
      (k:ℝ)*Real.log p ≤ 2*Real.log n + 2/(n:ℝ) ∧
      (k:ℝ)*Real.log p ≤ 3*Real.log n := by
  have nr : (16:ℝ)≤n := by exact_mod_cast hn
  have np : (0:ℝ)<n := by linarith
  have kpos : 0<(p:ℝ)^k := pow_pos (by exact_mod_cast hp.pos) _
  have ll : (n:ℝ)^2 ≤ (p:ℝ)^k := by exact_mod_cast low.le
  have hh : (p:ℝ)^k ≤ (n:ℝ)^2+2*n := by exact_mod_cast high
  have left := Real.log_le_log (pow_pos np 2) ll
  have right := Real.log_le_log kpos hh
  have ft : (n:ℝ)^2+2*n=(n:ℝ)^2*(1+2/(n:ℝ)) := by field_simp
  rw [ft,Real.log_mul (pow_ne_zero _ np.ne') (by positivity),Real.log_pow] at right
  rw [Real.log_pow,Real.log_pow] at left
  rw [Real.log_pow] at right
  have small := Real.log_le_sub_one_of_pos (show 0<1+2/(n:ℝ) by positivity)
  have el : Real.log (2:ℝ) ≤ Real.log n := Real.log_le_log (by norm_num) (by linarith)
  have two : 2/(n:ℝ) ≤ 1/2 := (div_le_iff₀ np).mpr (by linarith)
  norm_num at left right
  exact ⟨left,by linarith,by linarith [Real.log_two_gt_d9]⟩


theorem target_of_rational_window_bound
    (bound : ∀ {p q k l J K : ℕ} {P Q : ℝ}, 2≤p → 2≤q → 0<l →
      k.Coprime l → Real.log p+1≤P → Real.log q+1≤Q →
      J=⌈3+2*Real.log (2255*P*Q*(max (k:ℝ) (l:ℝ)+1))⌉₊ →
      K=⌈450*(J:ℝ)*P*Q⌉₊ → 1000*(J:ℝ)*Q≤k →
      Real.exp (-(9/4*((K*J:ℕ):ℝ))) < |(k:ℝ)*Real.log p-(l:ℝ)*Real.log q|) :
    Target := by
  obtain ⟨A,hA,param⟩ := LegendreThetaBaker.eventual_laurent_parameters (1/8) (by norm_num)
  have lim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply of_power_bound
  refine ⟨8*(A+1)+1, by linarith, power_count_of_compact_spacing hA ?_⟩
  filter_upwards [lim.eventually param, lim.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    eventually_ge_atTop (16:ℕ)] with n spec log1 hn
  intro p q k l hp hq a b c d high₁ high₂
  let T := Real.log n
  have T0 : 0 < T := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  change 1 ≤ Real.log T at log1
  have cut0 : 0 ≤ A*Real.sqrt T*Real.log T := mul_nonneg
    (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (by linarith)
  have kp : 0<k := by exact_mod_cast (cut0.trans_lt high₁)
  have lp : 0<l := by exact_mod_cast (cut0.trans_lt high₂)
  have pow_iff : p^k=q^l → p=q := by
    intro he
    have dv : p∣q^l := he ▸ dvd_pow_self _ (Nat.ne_of_gt kp)
    exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow dv)
  obtain cop|he := coprime_or_equal_in_window (p:=p) (q:=q) kp
    (mem_Ioo.mpr ⟨a, by nlinarith⟩) (mem_Ioo.mpr ⟨c, by nlinarith⟩)
  · have l₁ := window_log_interval hn hp a b
    have l₂ := window_log_interval hn hq c d
    have height {v e : ℕ} (hv : v.Prime) (H : (e:ℝ)*Real.log v ≤ 3*T) :
        1 ≤ Real.log v+1 ∧ (e:ℝ)*(Real.log v+1) ≤ 12*T := by
      have hlogv := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hv.two_le : (2:ℝ)≤v)
      have hv₁ : 1/2 ≤ Real.log v := by linarith [Real.log_two_gt_d9]
      exact ⟨by linarith, by nlinarith only [H,T0,
        mul_le_mul_of_nonneg_left hv₁ (Nat.cast_nonneg e)]⟩
    let P := Real.log p+1
    let Q := Real.log q+1
    let J := ⌈3+2*Real.log (2255*P*Q*(max (k:ℝ) (l:ℝ)+1))⌉₊
    let K := ⌈450*(J:ℝ)*P*Q⌉₊
    have HP := height hp l₁.2.2
    have HQ := height hq l₂.2.2
    have hj := spec k l P Q HP.1 HQ.1 HP.2 HQ.2 high₁.le high₂.le
    change 1000*(J:ℝ)*Q≤k ∧ (K:ℝ)*J≤1/8*T at hj
    have gap := bound (J:=J) (K:=K) hp.two_le hq.two_le lp cop (le_refl _) (le_refl _) rfl rfl hj.1
    have low := Real.log_lt_log (Real.exp_pos _) gap
    rw [Real.log_exp,Nat.cast_mul] at low
    have ub : |(k:ℝ)*Real.log p-(l:ℝ)*Real.log q| ≤ 2/(n:ℝ) :=
      abs_le.mpr ⟨by linarith [l₁.1,l₂.2.1], by linarith [l₂.1,l₁.2.1]⟩
    have upper := Real.log_le_log ((Real.exp_pos _).trans gap) ub
    have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    rw [Real.log_div (by norm_num) np.ne'] at upper
    have lt₄ := Real.log_lt_log (by norm_num : 0<(2:ℝ)^2)
       (by exact_mod_cast (show 2^2<n by omega) : (2:ℝ)^2<n)
    rw [Real.log_pow] at lt₄
    norm_num at lt₄
    dsimp [T] at hj
    exfalso
    linarith [hj.2]
  · exact pow_iff he

end LegendreTheta

end

section

namespace LegendreTheta

theorem target_of_explicit_determinant : Target := by
  apply target_of_rational_window_bound
  intro p q k l J K P Q hp hq hl cop hP hQ hJ hK big
  exact Laurent.rational_window_bound hp hq hl cop hP hQ hJ hK (by first | exact big | simpa using big)

end LegendreTheta

end

theorem Conjectures.Legendre.RedBThetaLargeModuli :
by
  classical
  exact
    let beta (q d m : ℕ) : ℝ :=
      if m % q = 1 then
        ArithmeticFunction.vonMangoldt m *
          (if d ∣ m then 1 else if ∃ j ∈ Finset.range d, j ^ 2 % d = m % d then 0 else 2)
      else 0
    let H (x : ℝ) (m : ℕ) : ℝ := max 0 ((m : ℝ)⁻¹ - x⁻¹)
    let R (q d : ℕ) (x : ℝ) : ℝ :=
      (∑ m ∈ Finset.Icc 1 ⌊x⌋₊, beta q d m * H x m) - Real.log x / (Nat.totient q : ℝ)
    let delta (G : ℝ → ℝ) (n : ℕ) : ℝ :=
      (n : ℝ) * G ((n : ℝ) ^ 2) - (2 * (n : ℝ) + 1) * G ((n : ℝ) * (n + 1 : ℕ)) +
        ((n : ℝ) + 1) * G (((n : ℝ) + 1) ^ 2)
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N,
      (∀ m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n), ¬ m.Prime) →
      (((Finset.Icc n (2 * n)).filter (fun r =>
        r.Prime ∧ ∃ d : ℕ, d.Prime ∧ d % (18480 * r) = (18480 * r) / 2 - 1 ∧
          -delta (R (18480 * r) d) n < Real.log (1 + 1 / (n : ℝ)) / (Nat.totient (18480 * r) : ℝ))).card : ℝ)
        ≤ C * Real.sqrt (Real.log n) :=
  LegendreTheta.target_of_explicit_determinant
