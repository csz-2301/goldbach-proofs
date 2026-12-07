import Mathlib

theorem Conjectures.Goldbach.BlueChenBandSquareCount : (by
  classical
  exact
    ∀ N z₀ z₁ : ℕ, 2 ≤ z₀ → z₀ ≤ z₁ →
    (((Finset.range N).filter (fun p => p.Prime ∧ ∃ q : ℕ, q.Prime ∧ z₀ ≤ q ∧ q < z₁ ∧ q^2 ∣ N-p)).card:ℝ) ≤ (N:ℝ)/(z₀-1)) := by
  classical
  intro N z₀ z₁ hz₀ hz₁
  let S := (Finset.range N).filter (fun p =>
    p.Prime ∧ ∃ q : ℕ, q.Prime ∧ z₀ ≤ q ∧ q < z₁ ∧ q^2 ∣ N-p)
  let I := Finset.Ico z₀ z₁
  let M (q : ℕ) := (Finset.Icc 1 (N / q^2)).image (fun k => N - q^2 * k)
  change (S.card : ℝ) ≤ (N : ℝ) / ((z₀ : ℝ) - 1)
  have hcover : S ⊆ I.biUnion M := by
    intro p hp
    obtain ⟨hpRange, _, q, _, hq₀, hq₁, hdiv⟩ := Finset.mem_filter.mp hp
    have hpN := Finset.mem_range.mp hpRange
    obtain ⟨k, hk⟩ := hdiv
    have hq : 0 < q := by omega
    have hk₀ : 1 ≤ k := by
      by_contra h
      have hzero : k = 0 := by omega
      rw [hzero, mul_zero] at hk
      omega
    have hkN : k ≤ N / q^2 := (Nat.le_div_iff_mul_le (pow_pos hq 2)).mpr (by
      rw [mul_comm k]
      omega)
    exact Finset.mem_biUnion.mpr
      ⟨q, Finset.mem_Ico.mpr ⟨hq₀, hq₁⟩,
        Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk₀, hkN⟩, by omega⟩⟩
  have hM (q : ℕ) (hq : q ∈ I) : ((M q).card : ℝ) ≤ (N : ℝ) / (q : ℝ)^2 := by
    have hqPos : 0 < (q : ℝ) := by
      exact_mod_cast (show 0 < q from lt_of_lt_of_le (by omega)
        (Finset.mem_Ico.mp hq).1)
    have hcard : (M q).card ≤ N / q^2 := by
      calc
        (M q).card ≤ (Finset.Icc 1 (N / q^2)).card := Finset.card_image_le
        _ = N / q^2 := by simp [Nat.card_Icc]
    calc
      ((M q).card : ℝ) ≤ ((N / q^2 : ℕ) : ℝ) := by exact_mod_cast hcard
      _ ≤ (N : ℝ) / (q : ℝ)^2 := (le_div_iff₀ (pow_pos hqPos 2)).mpr (by
        exact_mod_cast Nat.div_mul_le_self N (q^2))
  have htel (v : ℕ) (hv : z₀ ≤ v) :
      (∑ q ∈ Finset.Ico z₀ v, (N : ℝ) / (q : ℝ)^2) ≤
        (N : ℝ) / ((z₀ : ℝ) - 1) - (N : ℝ) / ((v : ℝ) - 1) := by
    induction v, hv using Nat.le_induction with
    | base => simp
    | succ v hv ih =>
      have hv₂ : (2 : ℝ) ≤ v := by exact_mod_cast hz₀.trans hv
      have hv0 : 0 < (v : ℝ) := by linarith
      have hv1 : 0 < (v : ℝ) - 1 := by linarith
      have hterm : (N : ℝ) / (v : ℝ)^2 ≤
          (N : ℝ) / ((v : ℝ) - 1) - (N : ℝ) / (v : ℝ) := by
        calc
          (N : ℝ) / (v : ℝ)^2 ≤ (N : ℝ) / ((v : ℝ) * ((v : ℝ) - 1)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg N) (mul_pos hv0 hv1) (by nlinarith)
          _ = _ := by
            field_simp [hv0.ne', hv1.ne']
            ring
      have hs : ((v + 1 : ℕ) : ℝ) - 1 = (v : ℝ) := by push_cast; ring
      rw [Finset.sum_Ico_succ_top hv, hs]
      linarith only [ih, hterm]
  have hz₁R : (2 : ℝ) ≤ z₁ := by exact_mod_cast hz₀.trans hz₁
  calc
    (S.card : ℝ) ≤ ((I.biUnion M).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ q ∈ I, ((M q).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := I) (t := M))
    _ ≤ ∑ q ∈ I, (N : ℝ) / (q : ℝ)^2 := Finset.sum_le_sum hM
    _ ≤ (N : ℝ) / ((z₀ : ℝ) - 1) - (N : ℝ) / ((z₁ : ℝ) - 1) := htel z₁ hz₁
    _ ≤ _ := sub_le_self _ (div_nonneg (Nat.cast_nonneg N) (by linarith))
