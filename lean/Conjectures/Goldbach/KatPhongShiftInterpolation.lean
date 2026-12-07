import Mathlib
import Conjectures.Goldbach.OddPrimeInterpolation

theorem Conjectures.Goldbach.KatPhongShiftInterpolation : (by
    classical
    exact ∀ (H : Type) [AddCommGroup H] (a b : ℕ) (f g : ℕ → H),
      0 < a → 0 < b →
      (∀ p q : ℕ, Prime p → Prime q → Odd p → Odd q → f (p + q + a + b) = g (p + a) + g (q + b)) →
      ∀ p : ℕ, Prime p → Odd p →
        g (p + a) = (((p : ℤ) - 3) / 2) • g (5 + a) - (((p : ℤ) - 5) / 2) • g (3 + a)) := by
  intro H _ a b f g _ha _hb h p hp op
  have shift (q : ℕ) (hq : Prime q) (oq : Odd q) :
      g (q + a) - g (q + b) = g (3 + a) - g (3 + b) := by
    have h3 : Prime (3 : ℕ) := Nat.prime_iff.mp (by decide)
    have o3 : Odd 3 := by decide
    rw [sub_eq_sub_iff_add_eq_add, ← h q 3 hq h3 oq o3, ← h 3 q h3 hq o3 oq,
      Nat.add_comm q 3]
  have pair (u v : ℕ) (hu : Prime u) (hv : Prime v) (ou : Odd u) (ov : Odd v) :
      g (u + a) + g (v + a) = f (u + v + a + b) + (g (3 + a) - g (3 + b)) := by
    rw [h u v hu hv ou ov, ← shift v hv ov]
    abel
  have rel : ∀ u v w z : ℕ, Prime u → Prime v → Prime w → Prime z →
      Odd u → Odd v → Odd w → Odd z → u + v = w + z →
      g (u + a) + g (v + a) = g (w + a) + g (z + a) := by
    intro u v w z hu hv hw hz ou ov ow oz he
    rw [pair u v hu hv ou ov, pair w z hw hz ow oz, he]
  have hi := Conjectures.Goldbach.OddPrimeInterpolation H (fun n => g (n + a)) rel p hp op
  change g (p + a) = g (3 + a) + (((p : ℤ) - 3) / 2) • (g (5 + a) - g (3 + a)) at hi
  rw [hi, show ((p : ℤ) - 5) / 2 = ((p : ℤ) - 3) / 2 - 1 by omega,
    sub_smul, one_smul, smul_sub]
  abel
