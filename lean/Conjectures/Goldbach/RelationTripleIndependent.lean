import Mathlib

theorem Conjectures.Goldbach.RelationTripleIndependent : (by
    classical
    exact ∃ inv : ℕ → ℤ × ℤ × ℤ,
      (∀ p : ℕ, inv p = ((p : ℤ), 1, if p % 3 = 1 then 1 else 0)) ∧
      (∀ p q p' q' : ℕ, Prime p → Prime q → Prime p' → Prime q' →
        3 < p → 3 < q → 3 < p' → 3 < q' → p + q = p' + q' →
        inv p + inv q = inv p' + inv q') ∧
      (∀ x y z : ℤ, x • inv 5 + y • inv 7 + z • (inv 11 - inv 5) = 0 → x = 0 ∧ y = 0 ∧ z = 0)) := by
  refine ⟨fun p => ((p : ℤ), 1, if p % 3 = 1 then 1 else 0), fun _ => rfl, ?_, ?_⟩
  · intro p q p' q' hp hq hp' hq' hp3 hq3 hp3' hq3' hsum
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · change (p : ℤ) + q = p' + q'
      exact_mod_cast hsum
    · change (if p % 3 = 1 then (1 : ℤ) else 0) + (if q % 3 = 1 then 1 else 0) =
          (if p' % 3 = 1 then 1 else 0) + (if q' % 3 = 1 then 1 else 0)
      have nonzero {r : ℕ} (hr : Prime r) (h : 3 < r) : r % 3 ≠ 0 := by
        intro hz
        have hd := (Nat.prime_iff.mpr hr).eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hz)
        omega
      have hp0 := nonzero hp hp3
      have hq0 := nonzero hq hq3
      have hp0' := nonzero hp' hp3'
      have hq0' := nonzero hq' hq3'
      split_ifs <;> omega
  · intro x y z h
    have h₁ := congrArg (fun v : ℤ × ℤ × ℤ => v.1) h
    have h₂ := congrArg (fun v : ℤ × ℤ × ℤ => v.2.1) h
    have h₃ := congrArg (fun v : ℤ × ℤ × ℤ => v.2.2) h
    norm_num at h₁ h₂ h₃
    omega
