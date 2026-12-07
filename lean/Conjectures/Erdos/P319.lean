import Conjectures.Erdos.P319.Assembly

/-
Adapted from H0W4RD-dev/erdos319-density-one (commit 3c1e1c6, Apache-2.0 license),
which also adapts analytic background from plby/lean-proofs (commit 8822f7d).
Ported to v4.36.0 for Conjectures.Erdos.P319.
-/

theorem Conjectures.Erdos.P319 : ((
letI := Classical.propDecidable;
let c (N : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∃ δ : ℕ → ℤˣ, (∑ n ∈ A, ((δ n).val : ℚ) / (n : ℚ)) = 0 ∧
        ∀ A' ⊂ A, A'.Nonempty → (∑ n ∈ A', ((δ n).val : ℚ) / (n : ℚ)) ≠ 0) ∧ A.card = m };
∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in Filter.atTop, (1 - 1 / Real.exp 1 + ε) * (N : ℝ) ≤ (c N : ℝ)
)) := by
  classical
  refine ⟨(1 / 10 : ℝ), by norm_num, ?_⟩
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hinv : (1 / 3 : ℝ) < 1 / Real.exp 1 := by
    exact one_div_lt_one_div_of_lt (Real.exp_pos 1) hexp
  have hconst : (1 - 1 / Real.exp 1 + (1 / 10 : ℝ)) ≤ 1 - (1 / 10 : ℝ) := by
    linarith
  filter_upwards [Erdos319Formal.erdos_problem_319_witnesses (1 / 10 : ℝ) (by norm_num)] with N hN
  obtain ⟨A, hA, δ, hsign, hsum, hproper, hcard⟩ := hN
  let σ : ℕ → ℤˣ := fun n => if δ n = 1 then 1 else -1
  have hσ : ∀ n, ((σ n).val : ℚ) = (δ n : ℚ) := by
    intro n
    rcases hsign n with h | h <;> simp [σ, h]
  have hMem : A.card ∈ { m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∃ δ : ℕ → ℤˣ, (∑ n ∈ A, ((δ n).val : ℚ) / (n : ℚ)) = 0 ∧
        ∀ A' ⊂ A, A'.Nonempty → (∑ n ∈ A', ((δ n).val : ℚ) / (n : ℚ)) ≠ 0) ∧ A.card = m } := by
    refine ⟨A, hA, ⟨σ, ?_, ?_⟩, rfl⟩
    · simpa [hσ] using hsum
    · intro A' hA' hne
      have hsub : A' ⊆ A := (Finset.ssubset_iff_subset_ne.mp hA').1
      have hneq : A' ≠ A := (Finset.ssubset_iff_subset_ne.mp hA').2
      simpa [hσ] using hproper A' hsub hne.ne_empty hneq
  have hBdd : BddAbove { m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∃ δ : ℕ → ℤˣ, (∑ n ∈ A, ((δ n).val : ℚ) / (n : ℚ)) = 0 ∧
        ∀ A' ⊂ A, A'.Nonempty → (∑ n ∈ A', ((δ n).val : ℚ) / (n : ℚ)) ≠ 0) ∧ A.card = m } := by
    refine ⟨N, ?_⟩
    rintro m ⟨B, hB, -, rfl⟩
    calc
      B.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hB
      _ = N := by simp
  have hle : A.card ≤ sSup { m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∃ δ : ℕ → ℤˣ, (∑ n ∈ A, ((δ n).val : ℚ) / (n : ℚ)) = 0 ∧
        ∀ A' ⊂ A, A'.Nonempty → (∑ n ∈ A', ((δ n).val : ℚ) / (n : ℚ)) ≠ 0) ∧ A.card = m } :=
    le_csSup hBdd hMem
  have hleR : (A.card : ℝ) ≤ (sSup { m : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∃ δ : ℕ → ℤˣ, (∑ n ∈ A, ((δ n).val : ℚ) / (n : ℚ)) = 0 ∧
        ∀ A' ⊂ A, A'.Nonempty → (∑ n ∈ A', ((δ n).val : ℚ) / (n : ℚ)) ≠ 0) ∧ A.card = m } : ℕ) := by
    exact_mod_cast hle
  calc
    (1 - 1 / Real.exp 1 + (1 / 10 : ℝ)) * (N : ℝ)
        ≤ (1 - (1 / 10 : ℝ)) * (N : ℝ) := mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg N)
    _ ≤ (A.card : ℝ) := hcard
    _ ≤ _ := hleR
