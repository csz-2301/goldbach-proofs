import Mathlib

theorem Conjectures.Goldbach.AnchorThreeAffineStep : (by
    classical
    exact ∀ (H : Type) [AddCommGroup H] (g : ℕ → H),
      (∀ a b c d : ℕ, Prime a → Prime b → Prime c → Prime d →
        Odd a → Odd b → Odd c → Odd d → a + b = c + d → g a + g b = g c + g d) →
      ∀ q r p : ℕ, Prime q → Prime r → Prime p → Odd q → Odd r → Odd p →
        3 < q → 3 < r → q + r = p + 3 →
        g q = g 3 + (((q : ℤ) - 3) / 2) • (g 5 - g 3) →
        g r = g 3 + (((r : ℤ) - 3) / 2) • (g 5 - g 3) →
        g p = g 3 + (((p : ℤ) - 3) / 2) • (g 5 - g 3)) := by
  classical
  intro H _ g hg q r p hq hr hp hoq hor hop hq3 hr3 hsum hqaff hraff
  have hdiv : ∀ m : ℕ, Odd m → (2 : ℤ) ∣ ((m : ℤ) - 3) := by
    intro m hm
    obtain ⟨k, hk⟩ := hm
    exact ⟨(k : ℤ) - 1, by rw [hk]; push_cast; ring⟩
  have h3 : ∀ m : ℕ, Odd m → (2 : ℤ) * (((m : ℤ) - 3) / 2) = (m : ℤ) - 3 := fun m hm =>
    Int.mul_ediv_cancel' (hdiv m hm)
  have hcast : (q : ℤ) + (r : ℤ) = (p : ℤ) + 3 := by exact_mod_cast hsum
  have hAB : ((q : ℤ) - 3) / 2 + ((r : ℤ) - 3) / 2 = ((p : ℤ) - 3) / 2 := by
    have h2 : (2 : ℤ) * (((q : ℤ) - 3) / 2 + ((r : ℤ) - 3) / 2) =
        (2 : ℤ) * (((p : ℤ) - 3) / 2) := by
      rw [mul_add, h3 q hoq, h3 r hor, h3 p hop]
      linarith
    exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2
  have hstep : g q + g r = g 3 + g p :=
    hg q r 3 p hq hr (by decide) hp hoq hor (by decide) hop (by omega)
  calc g p = (g q + g r) - g 3 := by rw [hstep]; abel
    _ = (g 3 + (((q : ℤ) - 3) / 2) • (g 5 - g 3) +
          (g 3 + (((r : ℤ) - 3) / 2) • (g 5 - g 3))) - g 3 := by rw [hqaff, hraff]
    _ = g 3 + (((p : ℤ) - 3) / 2) • (g 5 - g 3) := by
        rw [← hAB, add_zsmul]
        abel

