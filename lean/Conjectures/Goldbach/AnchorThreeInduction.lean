import Mathlib

theorem Conjectures.Goldbach.AnchorThreeInduction : (by
    classical
    exact ∀ (H : Type) [AddCommGroup H] (g : ℕ → H),
      (∀ a b c d : ℕ, Prime a → Prime b → Prime c → Prime d →
        Odd a → Odd b → Odd c → Odd d → a + b = c + d → g a + g b = g c + g d) →
      (∀ p : ℕ, Prime p → Odd p → 7 ≤ p →
        ∃ q r : ℕ, Prime q ∧ Prime r ∧ 3 < q ∧ 3 < r ∧ q + r = p + 3 ∧ q < p ∧ r < p) →
      ∀ p : ℕ, Prime p → Odd p → g p = g 3 + (((p : ℤ) - 3) / 2) • (g 5 - g 3)) := by
  intro H _ g hadd hsplit p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp hop
    by_cases h7 : 7 ≤ p
    · obtain ⟨q, r, hq, hr, hq3, hr3, hsum, hqp, hrp⟩ := hsplit p hp hop h7
      have hqo := (Nat.prime_iff.mpr hq).odd_of_ne_two (by omega)
      have hro := (Nat.prime_iff.mpr hr).odd_of_ne_two (by omega)
      have hrel := hadd q r p 3 hq hr hp (Nat.prime_iff.mp Nat.prime_three) hqo hro hop (by decide) hsum
      have hcoeff : ((q : ℤ) - 3) / 2 + ((r : ℤ) - 3) / 2 = ((p : ℤ) - 3) / 2 := by
        obtain ⟨i, hi⟩ := hqo
        obtain ⟨j, hj⟩ := hro
        omega
      calc
        g p = (g p + g 3) - g 3 := by abel
        _ = _ := by
          rw [← hrel, ih q hqp hq hqo, ih r hrp hr hro, ← hcoeff, add_zsmul]
          abel
    · have htwo := (Nat.prime_iff.mpr hp).two_le
      obtain ⟨k, hk⟩ := hop
      have hbase : p = 3 ∨ p = 5 := by omega
      rcases hbase with rfl | rfl <;> norm_num
