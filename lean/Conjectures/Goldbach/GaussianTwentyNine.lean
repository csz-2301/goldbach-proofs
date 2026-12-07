import Mathlib

namespace GaussianTwentyNineProof

private lemma norm_eq_one_of_isUnit {u : GaussianInt} (hu : IsUnit u) : u.norm = 1 := by
  rcases hu with ⟨⟨u, v, huv, _⟩, rfl⟩
  have h1 : u.norm * v.norm = 1 := by
    have := congrArg Zsqrtd.norm huv
    simpa [Zsqrtd.norm_mul] using this
  have hu0 : 0 ≤ u.norm := Zsqrtd.norm_nonneg (by norm_num) u
  exact Int.eq_one_of_mul_eq_one_right hu0 h1

private lemma not_prime_of_factor {w a b : GaussianInt} (h : w = a * b)
    (ha : a.norm ≠ 1) (hb : b.norm ≠ 1) : ¬ Prime w := by
  intro hw
  rcases hw.irreducible.isUnit_or_isUnit h with hua | hub
  · exact ha (norm_eq_one_of_isUnit hua)
  · exact hb (norm_eq_one_of_isUnit hub)

private lemma prime_even_cases {z : GaussianInt} (hz : Prime z) (he : Even (z.re + z.im)) :
    z = ⟨1, 1⟩ ∨ z = ⟨-1, -1⟩ ∨ z = ⟨-1, 1⟩ ∨ z = ⟨1, -1⟩ := by
  obtain ⟨k, hk⟩ := he
  let a : ℤ := k
  let b : ℤ := z.im - k
  have hfac : z = ⟨1, 1⟩ * ⟨a, b⟩ := by
    ext
    · simp; dsimp only [a, b]; omega
    · simp; dsimp only [a, b]; omega
  rcases hz.irreducible.isUnit_or_isUnit hfac with h1 | h2
  · have hn := norm_eq_one_of_isUnit h1
    have : (⟨1, 1⟩ : GaussianInt).norm = 2 := by decide
    omega
  · have hn := norm_eq_one_of_isUnit h2
    have hsq : a ^ 2 + b ^ 2 = 1 := by
      simp only [Zsqrtd.norm_def] at hn
      nlinarith
    have ha_le : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hb_le : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hcases : (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
      have ha_c : a = -1 ∨ a = 0 ∨ a = 1 := by omega
      have hb_c : b = -1 ∨ b = 0 ∨ b = 1 := by omega
      rcases ha_c with ha | ha | ha <;> rcases hb_c with hb | hb | hb <;>
        (rw [ha, hb] at hsq ⊢; omega)
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; rw [hfac, ha, hb]; decide
    · right; left; rw [hfac, ha, hb]; decide
    · right; right; left; rw [hfac, ha, hb]; decide
    · right; right; right; rw [hfac, ha, hb]; decide

private lemma aux {z w : GaussianInt} (hz : Prime z) (hw : Prime w)
    (he : Even (z.re + z.im)) (hsum : z + w = (29 : GaussianInt)) : False := by
  have hw_eq : w = (29 : GaussianInt) - z := eq_sub_of_add_eq' hsum
  rcases prime_even_cases hz he with rfl | rfl | rfl | rfl
  · have : w = ⟨28, -1⟩ := by rw [hw_eq]; decide
    exact not_prime_of_factor (a := ⟨2, 1⟩) (b := ⟨11, -6⟩)
      (by rw [this]; decide) (by decide) (by decide) hw
  · have : w = ⟨30, 1⟩ := by rw [hw_eq]; decide
    exact not_prime_of_factor (a := ⟨4, -1⟩) (b := ⟨7, 2⟩)
      (by rw [this]; decide) (by decide) (by decide) hw
  · have : w = ⟨30, -1⟩ := by rw [hw_eq]; decide
    exact not_prime_of_factor (a := ⟨4, 1⟩) (b := ⟨7, -2⟩)
      (by rw [this]; decide) (by decide) (by decide) hw
  · have : w = ⟨28, 1⟩ := by rw [hw_eq]; decide
    exact not_prime_of_factor (a := ⟨2, -1⟩) (b := ⟨11, 6⟩)
      (by rw [this]; decide) (by decide) (by decide) hw

end GaussianTwentyNineProof

theorem Conjectures.Goldbach.GaussianTwentyNine : (by
    classical
    exact ¬ ∃ z w : GaussianInt, Prime z ∧ Prime w ∧ z + w = (29 : GaussianInt)) := by
  rintro ⟨z, w, hz, hw, hsum⟩
  have hre : z.re + w.re = 29 := by
    have := congrArg Zsqrtd.re hsum
    simpa using this
  have him : z.im + w.im = 0 := by
    have := congrArg Zsqrtd.im hsum
    simpa using this
  have hpar : Even (z.re + z.im) ∨ Even (w.re + w.im) := by
    rcases Int.even_or_odd (z.re + z.im) with h1 | h1
    · exact Or.inl h1
    · right
      obtain ⟨k, hk⟩ := h1
      refine ⟨14 - k, ?_⟩
      omega
  rcases hpar with he | he
  · exact GaussianTwentyNineProof.aux hz hw he hsum
  · exact GaussianTwentyNineProof.aux hw hz he (by rwa [add_comm])
