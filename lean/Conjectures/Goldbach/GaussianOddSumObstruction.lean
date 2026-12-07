import Mathlib

theorem Conjectures.Goldbach.GaussianOddSumObstruction : (by
    classical
    exact ∀ z w : GaussianInt, Prime z → Prime w → Odd ((z + w).re + (z + w).im) →
      (Associated z (⟨1, 1⟩ : GaussianInt) ∧ ¬ Associated w (⟨1, 1⟩ : GaussianInt)) ∨
      (¬ Associated z (⟨1, 1⟩ : GaussianInt) ∧ Associated w (⟨1, 1⟩ : GaussianInt))) := by
  classical
  have hnotunit : ¬ IsUnit (⟨1, 1⟩ : GaussianInt) := by
    intro hu
    rcases hu with ⟨u, hu⟩
    have hmul : (⟨1, 1⟩ : GaussianInt) * u.inv = 1 := by
      rw [← hu]
      exact u.val_inv
    have hnorm := congrArg Zsqrtd.norm hmul
    rw [Zsqrtd.norm_mul] at hnorm
    have h1 : Zsqrtd.norm (⟨1, 1⟩ : GaussianInt) = 2 := by
      simp [Zsqrtd.norm_def]
    have h2 : Zsqrtd.norm (1 : GaussianInt) = 1 := by
      simp [Zsqrtd.norm_def]
    rw [h1, h2] at hnorm
    omega
  have heven_dvd : ∀ a : GaussianInt, Even (a.re + a.im) ↔ (⟨1, 1⟩ : GaussianInt) ∣ a := by
    intro a
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨⟨k, a.im - k⟩, ?_⟩
      apply Zsqrtd.ext
      · simp [Zsqrtd.re_mul]; omega
      · simp [Zsqrtd.im_mul]
    · rintro ⟨q, hq⟩
      refine ⟨q.re, ?_⟩
      have hre := congrArg Zsqrtd.re hq
      have him := congrArg Zsqrtd.im hq
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] at hre him
      omega
  have hassoc_iff : ∀ a : GaussianInt, Prime a →
      (Associated a (⟨1, 1⟩ : GaussianInt) ↔ Even (a.re + a.im)) := by
    intro a ha
    rw [heven_dvd]
    constructor
    · intro h
      exact h.symm.dvd
    · rintro ⟨q, hq⟩
      rcases ha.irreducible.isUnit_or_isUnit hq with h1 | hq_unit
      · exact absurd h1 hnotunit
      · rcases hq_unit with ⟨u, rfl⟩
        exact Associated.symm ⟨u, hq.symm⟩
  intro z w hz hw hodd
  have hsum : (z + w).re + (z + w).im = (z.re + z.im) + (w.re + w.im) := by
    simp [Zsqrtd.re_add, Zsqrtd.im_add]
    omega
  rw [hsum] at hodd
  rw [hassoc_iff z hz, hassoc_iff w hw]
  rcases Int.even_or_odd (z.re + z.im) with hzE | hzO
  · left
    refine ⟨hzE, ?_⟩
    intro hwE
    rcases hzE with ⟨a, ha⟩
    rcases hwE with ⟨b, hb⟩
    rcases hodd with ⟨c, hc⟩
    omega
  · right
    refine ⟨?_, ?_⟩
    · intro hzE
      rcases hzE with ⟨a, ha⟩
      rcases hzO with ⟨b, hb⟩
      omega
    · rcases Int.even_or_odd (w.re + w.im) with hwE | hwO
      · exact hwE
      · rcases hzO with ⟨a, ha⟩
        rcases hwO with ⟨b, hb⟩
        rcases hodd with ⟨c, hc⟩
        omega
