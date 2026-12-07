import Mathlib

theorem Conjectures.Goldbach.RedRoughFifthWindowRemainder : (by
  classical
  exact
    ∀ N : ℕ, 4 ≤ N → Even N →
    let C := (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
    ∀ S : Finset ℕ, S ⊆ Finset.range N → ∀ w : ℕ → ℝ, (∀ p ∈ S, |w p| ≤ 1) →
    let E := (((Finset.range N).filter Nat.Prime).card:ℝ)/Real.log (Real.log ((N:ℝ)+16))
    E < |∑ p ∈ S, w p| → E-(C.card:ℝ) < |∑ p ∈ S \ C, w p|) := by
  classical
  intro N _ _ C S _ w hw E h
  have hsplit :
      ∑ p ∈ S, w p = (∑ p ∈ S \ C, w p) + ∑ p ∈ S ∩ C, w p := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S C), Finset.sdiff_union_inter]
  have hcut : |∑ p ∈ S ∩ C, w p| ≤ (C.card : ℝ) := by
    calc
      |∑ p ∈ S ∩ C, w p| ≤ ∑ p ∈ S ∩ C, |w p| :=
        Finset.abs_sum_le_sum_abs w _
      _ ≤ ∑ _p ∈ S ∩ C, (1 : ℝ) :=
        Finset.sum_le_sum fun p hp => hw p (Finset.mem_inter.mp hp).1
      _ = ((S ∩ C).card : ℝ) := by simp
      _ ≤ (C.card : ℝ) := by
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have htotal : |∑ p ∈ S, w p| ≤ |∑ p ∈ S \ C, w p| + |∑ p ∈ S ∩ C, w p| := by
    rw [hsplit]
    exact abs_add_le _ _
  linarith only [h, htotal, hcut]
