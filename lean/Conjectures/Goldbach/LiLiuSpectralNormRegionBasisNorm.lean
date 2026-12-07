import Mathlib

theorem Conjectures.Goldbach.LiLiuSpectralNormRegionBasisNorm : (by
    classical
    exact ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (b : HilbertBasis ℕ ℂ E) (μ : ℕ → ℝ) (T : E →L[ℂ] E),
      IsSelfAdjoint T →
      (∀ j : ℕ, T (b j) = (μ j : ℂ) • b j) →
      Summable (fun j : ℕ => (μ j) ^ 2) →
      ‖T‖ = (⨆ j : ℕ, |μ j|) ∧ ‖T‖ ≤ Real.sqrt (∑' j : ℕ, (μ j) ^ 2)) := by
  intro E _ _ _ b μ T hT hTeig hμsum
  have hle_norm : ∀ j : ℕ, |μ j| ≤ ‖T‖ := by
    intro j
    have hbj : ‖b j‖ = 1 := b.orthonormal.1 j
    have h1 : ‖T (b j)‖ ≤ ‖T‖ * ‖b j‖ := T.le_opNorm (b j)
    rw [hTeig j, norm_smul, Complex.norm_real, Real.norm_eq_abs, hbj, mul_one, mul_one] at h1
    exact h1
  have hbdd : BddAbove (Set.range (fun j : ℕ => |μ j|)) :=
    ⟨‖T‖, by rintro _ ⟨j, rfl⟩; exact hle_norm j⟩
  set M : ℝ := ⨆ j : ℕ, |μ j|
  have hM_le : M ≤ ‖T‖ := ciSup_le hle_norm
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (μ 0)) (le_ciSup hbdd 0)
  have habs_le_M : ∀ j : ℕ, |μ j| ≤ M := fun j => le_ciSup hbdd j
  have hsymm : LinearMap.IsSymmetric (T : E →ₗ[ℂ] E) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  have hnorm_le_M : ‖T‖ ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound T hM_nonneg fun x => ?_
    have hcoord : ∀ j : ℕ, ‖b.repr (T x) j‖ ^ 2 = |μ j| ^ 2 * ‖b.repr x j‖ ^ 2 := by
      intro j
      rw [b.repr_apply_apply, b.repr_apply_apply]
      have hinner : inner ℂ (b j) (T x) = (μ j : ℂ) * inner ℂ (b j) x := by
        have h1 : inner ℂ (b j) (T x) = inner ℂ (T (b j)) x := (hsymm (b j) x).symm
        rw [h1, hTeig j, inner_smul_left]
        simp
      rw [hinner, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hparseval : ∀ v : E, HasSum (fun j : ℕ => ‖b.repr v j‖ ^ 2) (‖v‖ ^ 2) := by
      intro v
      have h1 : HasSum (fun j : ℕ => inner ℂ v (b j) * inner ℂ (b j) v) (inner ℂ v v) :=
        b.hasSum_inner_mul_inner v v
      have h2 := Complex.reCLM.hasSum h1
      have h3 : HasSum (fun j : ℕ => Complex.re (inner ℂ v (b j) * inner ℂ (b j) v)) (‖v‖ ^ 2) := by
        simpa [Complex.reCLM_apply, inner_self_eq_norm_sq, ← Complex.ofReal_pow] using h2
      refine h3.congr_fun fun j => ?_
      rw [b.repr_apply_apply, ← inner_conj_symm v (b j)]
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hsum_Tx : HasSum (fun j : ℕ => ‖b.repr (T x) j‖ ^ 2) (‖T x‖ ^ 2) := hparseval (T x)
    have hsum_x : HasSum (fun j : ℕ => ‖b.repr x j‖ ^ 2) (‖x‖ ^ 2) := hparseval x
    have hsq_le : ‖T x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      rw [← hsum_Tx.tsum_eq, mul_pow, ← hsum_x.tsum_eq, ← tsum_mul_left]
      refine hsum_Tx.summable.tsum_le_tsum (fun j => ?_) (hsum_x.summable.mul_left (M ^ 2))
      rw [hcoord j]
      have h1 : |μ j| ^ 2 ≤ M ^ 2 := by
        nlinarith [abs_nonneg (μ j), habs_le_M j]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    nlinarith [norm_nonneg (T x), mul_nonneg hM_nonneg (norm_nonneg x)]
  have hnorm_eq : ‖T‖ = M := le_antisymm hnorm_le_M hM_le
  refine ⟨hnorm_eq, ?_⟩
  rw [hnorm_eq]
  refine ciSup_le fun j => ?_
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  exact hμsum.le_tsum j (fun i _ => sq_nonneg (μ i))
