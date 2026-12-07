import Mathlib

theorem Conjectures.Goldbach.Red2PolyInterpolationAndMarkovBarrier : (by
  classical
  exact
    (∀ (K : ℕ) (x : Fin (K + 1) → ℝ), Function.Injective x →
      ∃ c : Fin (K + 1) → ℝ, ∀ P : Polynomial ℝ, P.natDegree ≤ K →
        (Polynomial.derivative P).eval 0 = ∑ j : Fin (K + 1), c j * P.eval (x j)) ∧
    (∀ (K : ℕ) (E : ℝ), 0 ≤ E →
      ∃ Q : Polynomial ℝ,
        Q.natDegree ≤ K ∧
        Q.eval 0 = 0 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, |Q.eval t| ≤ E) ∧
        |(Polynomial.derivative Q).eval 0| = (K : ℝ) ^ 2 * E)) := by
  constructor
  · -- (a) The functional `P ↦ P'(0)` on polynomials of degree `≤ K` is a linear
    -- combination of the `K + 1` evaluations at distinct points (Lagrange duality).
    intro K x hx
    refine ⟨fun j => (Lagrange.basis Finset.univ x j).derivative.eval 0, ?_⟩
    intro P hP
    have hinj : Set.InjOn x (Finset.univ : Finset (Fin (K + 1))) := by
      intro a _ b _ hab
      exact hx hab
    have hdeg : P.degree < ((Finset.univ : Finset (Fin (K + 1))).card : WithBot ℕ) := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hP)
    have hkey : (Polynomial.derivative P).eval 0
        = ∑ j : Fin (K + 1),
            P.eval (x j) * (Polynomial.derivative (Lagrange.basis Finset.univ x j)).eval 0 := by
      conv_lhs => rw [Lagrange.eq_interpolate (s := Finset.univ) (v := x) hinj hdeg]
      rw [Lagrange.interpolate_apply, Polynomial.derivative_sum]
      simp only [Polynomial.derivative_C_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C]
    simpa [mul_comm] using hkey
  · -- (b) The sharp constant `K ^ 2` is attained by a rescaled Chebyshev polynomial.
    intro K E hE
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      refine ⟨0, ?_, ?_, ?_, ?_⟩ <;> simp [hE]
    · have hTbnd : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
          |(Polynomial.Chebyshev.T ℝ (K : ℤ)).eval y| ≤ 1 := by
        intro y hy
        obtain ⟨h1, h2⟩ := hy
        have hcast : (((Polynomial.Chebyshev.T ℝ (K : ℤ)).eval y : ℝ) : ℂ)
            = (Polynomial.Chebyshev.T ℂ (K : ℤ)).eval (y : ℂ) := by
          rw [← Polynomial.Chebyshev.map_T (Complex.ofRealAm : ℝ →+* ℂ) (K : ℤ)]
          rw [Polynomial.eval_map]
          exact (Polynomial.eval₂_at_apply (Complex.ofRealAm : ℝ →+* ℂ) y
            (p := Polynomial.Chebyshev.T ℝ (K : ℤ))).symm
        have hyc : (y : ℂ) = Complex.cos (((Real.arccos y : ℝ)) : ℂ) := by
          rw [← Complex.ofReal_cos, Real.cos_arccos h1 h2]
        have harg : (K : ℤ) * (((Real.arccos y : ℝ)) : ℂ)
            = (((K : ℤ) * Real.arccos y : ℝ) : ℂ) := by push_cast; ring
        have hcos : (Polynomial.Chebyshev.T ℂ (K : ℤ)).eval (y : ℂ)
            = Complex.cos ((((K : ℤ) * Real.arccos y) : ℝ) : ℂ) := by
          rw [hyc, Polynomial.Chebyshev.T_complex_cos, harg]
        have hnorm : ‖(((Polynomial.Chebyshev.T ℝ (K : ℤ)).eval y : ℝ) : ℂ)‖ ≤ 1 := by
          rw [hcast, hcos, ← Complex.ofReal_cos]
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact Real.abs_cos_le_one _
        calc |(Polynomial.Chebyshev.T ℝ (K : ℤ)).eval y|
            = ‖(((Polynomial.Chebyshev.T ℝ (K : ℤ)).eval y : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ 1 := hnorm
      set Tp : Polynomial ℝ :=
        (Polynomial.Chebyshev.T ℝ (K : ℤ)).comp (Polynomial.C (1:ℝ) - Polynomial.C (2:ℝ) * Polynomial.X)
        with hTp
      have hTpdeg : Tp.natDegree ≤ K := by
        rw [hTp]
        calc ((Polynomial.Chebyshev.T ℝ (K : ℤ)).comp
              (Polynomial.C (1:ℝ) - Polynomial.C (2:ℝ) * Polynomial.X)).natDegree
            ≤ (Polynomial.Chebyshev.T ℝ (K : ℤ)).natDegree *
              (Polynomial.C (1:ℝ) - Polynomial.C (2:ℝ) * Polynomial.X).natDegree :=
              Polynomial.natDegree_comp_le
          _ ≤ K * 1 := by
              rw [Polynomial.Chebyshev.natDegree_T]
              have hinner : (Polynomial.C (1:ℝ) - Polynomial.C (2:ℝ) * Polynomial.X).natDegree ≤ 1 := by
                refine le_trans (Polynomial.natDegree_sub_le
                  (p := Polynomial.C (1:ℝ)) (q := Polynomial.C (2:ℝ) * Polynomial.X)) ?_
                refine max_le ?_ ?_
                · simp
                · calc (Polynomial.C (2:ℝ) * Polynomial.X).natDegree
                      ≤ Polynomial.X.natDegree := Polynomial.natDegree_C_mul_le _ _
                    _ = 1 := Polynomial.natDegree_X
              simp only [Int.natAbs_natCast]
              exact Nat.mul_le_mul_left K hinner
          _ = K := by ring
      have hTp0 : Tp.eval 0 = 1 := by
        rw [hTp, Polynomial.eval_comp]
        have : (Polynomial.C (1 : ℝ) - Polynomial.C (2:ℝ) * Polynomial.X).eval 0 = 1 := by simp
        rw [this, Polynomial.Chebyshev.T_eval_one]
      have hTpbnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |Tp.eval t| ≤ 1 := by
        intro t ht
        obtain ⟨ht0, ht1⟩ := ht
        rw [hTp, Polynomial.eval_comp]
        have hy : (Polynomial.C (1 : ℝ) - Polynomial.C (2:ℝ) * Polynomial.X).eval t = 1 - 2 * t := by
          simp
        rw [hy]
        exact hTbnd _ ⟨by linarith, by linarith⟩
      have hderTp : (Polynomial.derivative Tp).eval 0 = -(2 * (K : ℝ) ^ 2) := by
        rw [hTp, Polynomial.derivative_comp]
        have hy : (Polynomial.C (1 : ℝ) - Polynomial.C (2:ℝ) * Polynomial.X).eval 0 = 1 := by simp
        have hdq : (Polynomial.derivative (Polynomial.C (1 : ℝ) - Polynomial.C (2:ℝ) * Polynomial.X)).eval 0
            = -2 := by
          simp
        rw [Polynomial.eval_mul, hdq, Polynomial.eval_comp, hy,
          Polynomial.Chebyshev.derivative_T_eval_one]
        push_cast
        ring
      refine ⟨Polynomial.C (E / 2) * (1 - Tp), ?_, ?_, ?_, ?_⟩
      · calc (Polynomial.C (E / 2) * (1 - Tp)).natDegree
            ≤ (1 - Tp).natDegree := Polynomial.natDegree_C_mul_le _ _
          _ ≤ max (1 : Polynomial ℝ).natDegree Tp.natDegree := Polynomial.natDegree_sub_le _ _
          _ ≤ K := by
              rw [Polynomial.natDegree_one]
              exact max_le_iff.mpr ⟨Nat.zero_le _, hTpdeg⟩
      · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one, hTp0]
        ring
      · intro t ht
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one]
        have h1 : |Tp.eval t| ≤ 1 := hTpbnd t ht
        have hE2 : 0 ≤ E / 2 := by linarith
        calc |E / 2 * (1 - Tp.eval t)| = E / 2 * |1 - Tp.eval t| := by
              rw [abs_mul, abs_of_nonneg hE2]
          _ ≤ E / 2 * 2 := by
              gcongr
              calc |1 - Tp.eval t| ≤ |(1 : ℝ)| + |Tp.eval t| := abs_sub _ _
                _ ≤ 1 + 1 := by rw [abs_one]; linarith
                _ = 2 := by norm_num
          _ = E := by ring
      · have hderQ : (Polynomial.derivative (Polynomial.C (E / 2) * (1 - Tp))).eval 0
            = E / 2 * (2 * (K : ℝ) ^ 2) := by
          rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
            zero_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_neg, hderTp]
          ring
        rw [hderQ, abs_of_nonneg (by positivity : (0 : ℝ) ≤ E / 2 * (2 * (K : ℝ) ^ 2))]
        ring
