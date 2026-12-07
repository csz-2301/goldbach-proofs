import Mathlib

theorem Conjectures.Goldbach.PairSumResidueCount : (by
    classical
    exact ∀ p q p' q' : ℕ, Prime p → Prime q → Prime p' → Prime q' →
      3 < p → 3 < q → 3 < p' → 3 < q' → p + q = p' + q' →
      (if p % 3 = 1 then 1 else 0) + (if q % 3 = 1 then 1 else 0) =
      (if p' % 3 = 1 then 1 else 0) + (if q' % 3 = 1 then 1 else 0)) := by
  intro p q p' q' hp hq hp' hq' hp3 hq3 hp3' hq3' hsum
  have nonzero {r : ℕ} (hr : Prime r) (h : 3 < r) : r % 3 ≠ 0 := by
    intro hzero
    have hd := (Nat.prime_iff.mpr hr).eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hzero)
    omega
  have hp0 := nonzero hp hp3
  have hq0 := nonzero hq hq3
  have hp0' := nonzero hp' hp3'
  have hq0' := nonzero hq' hq3'
  split_ifs <;> omega
