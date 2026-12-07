import Mathlib

theorem Conjectures.Goldbach.LocalizationDensity : (by
    classical
    exact ∀ (S : Set ℤ), 1 ∈ S → -1 ∈ S → 0 ∉ S →
      (∀ u ∈ S, ∀ v ∈ S, u * v ∈ S) →
      (∃ s ∈ S, 1 < s) →
      (∃ n : ℕ, 2 ≤ n ∧ (n : ℤ) ∉ S) →
      Dense { w : ℝ | ∃ (m : ℕ) (s' s : ℕ → ℤ) (p : ℕ → ℕ),
          (∀ i < m, s' i ∈ S ∧ s i ∈ S ∧ Prime (p i) ∧ (p i : ℤ) ∉ S) ∧
          w = ∑ i ∈ Finset.range m, ((s' i : ℝ) * (p i : ℝ)) / (s i : ℝ) }) := by
  classical
  intro S h1 hneg _ hmul ⟨s, hs, hs1⟩ ⟨n, hn, hnS⟩
  obtain ⟨p, hp, hpS⟩ : ∃ p : ℕ, Nat.Prime p ∧ (p : ℤ) ∉ S := by
    by_contra! hall
    have all_mem (m : ℕ) : m ≠ 0 → (m : ℤ) ∈ S := by
      induction m using Nat.recOnMul with
      | zero => simp
      | one => simpa using h1
      | prime p hp => exact fun _ => hall p hp
      | mul a b ha hb =>
        intro hab
        push_cast
        exact hmul _ (ha (left_ne_zero_of_mul hab)) _ (hb (right_ne_zero_of_mul hab))
    exact hnS (all_mem n (by omega))
  have hpow (k : ℕ) : s ^ k ∈ S := by
    induction k with
    | zero => simpa using h1
    | succ k ih => simpa [pow_succ] using hmul _ ih _ hs
  apply dense_of_exists_between
  intro a b hab
  have hsR : 1 < (s : ℝ) := by exact_mod_cast hs1
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((p : ℝ) / (b - a)) hsR
  let t : ℝ := p / (s : ℝ) ^ k
  have hden : 0 < (s : ℝ) ^ k := pow_pos (by linarith) _
  have ht : 0 < t := div_pos hpR hden
  have hsmall : t < b - a := by
    apply (div_lt_iff₀ hden).2
    simpa [mul_comm] using (div_lt_iff₀ (sub_pos.mpr hab)).1 hk
  let j : ℤ := ⌊a / t⌋ + 1
  refine ⟨(j : ℝ) * t, ?_, ?_⟩
  · change ∃ (m : ℕ) (u v : ℕ → ℤ) (q : ℕ → ℕ), _
    cases j with
    | ofNat m =>
      refine ⟨m, fun _ => 1, fun _ => s ^ k, fun _ => p,
        fun _ _ => ⟨h1, hpow k, Nat.prime_iff.mp hp, hpS⟩, ?_⟩
      simp [t]
    | negSucc m =>
      refine ⟨m + 1, fun _ => -1, fun _ => s ^ k, fun _ => p,
        fun _ _ => ⟨hneg, hpow k, Nat.prime_iff.mp hp, hpS⟩, ?_⟩
      simp [t, Int.negSucc_eq]
      ring
  · have hl := Int.lt_floor_add_one (a / t)
    have hu := Int.floor_le (a / t)
    have hj : (j : ℝ) = (⌊a / t⌋ : ℝ) + 1 := by simp [j]
    constructor
    · exact (div_lt_iff₀ ht).mp (by rwa [hj])
    · have hh := (le_div_iff₀ ht).mp hu
      rw [hj, add_mul, one_mul]
      linarith
