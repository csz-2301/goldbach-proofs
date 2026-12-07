import Mathlib
import Main
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Cuts.Task7361982d188b4f4dfc4ae7ae
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Cuts.Task784adf3ee775545957178eba.M19Stage2Base

noncomputable section

namespace T784G4.Stage2
section SpecBridge
open Finset T784G4.Const T784G4.Spec T784.DeMoivreJensen
open scoped BigOperators Polynomial
theorem pb_jensen_real_lower (l : List ℝ) (hl : ∀ t ∈ l, 0 ≤ t ∧ t ≤ 1) (S : ℤ) (V : ℝ) :
    max 0 (V - ((S : ℝ) + l.sum)) ≤
      ∑ r ∈ Finset.range (l.length + 1), max 0 (V - ((S : ℝ) + r)) * pbPMF l r := by
  have hsum : ∑ r ∈ Finset.range (l.length + 1), pbPMF l r = 1 := pbPMF_sum l
  have hmean : ∑ r ∈ Finset.range (l.length + 1), (r : ℝ) * pbPMF l r = l.sum := pbPMF_mean l
  apply max_le
  · refine Finset.sum_nonneg fun r _ => ?_
    exact mul_nonneg (le_max_left _ _) (pbPMF_nonneg l hl r)
  · have hlin : V - ((S : ℝ) + l.sum) =
        ∑ r ∈ Finset.range (l.length + 1), (V - ((S : ℝ) + r)) * pbPMF l r := by
      have hexp : ∑ r ∈ Finset.range (l.length + 1), (V - ((S : ℝ) + r)) * pbPMF l r =
          (V - (S : ℝ)) * (∑ r ∈ Finset.range (l.length + 1), pbPMF l r) -
          (∑ r ∈ Finset.range (l.length + 1), (r : ℝ) * pbPMF l r) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      rw [hexp, hsum, hmean]
      ring
    rw [hlin]
    refine Finset.sum_le_sum fun r _ => ?_
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pbPMF_nonneg l hl r)

theorem scaled_ramp_odd_lower (s : ℝ) (hs : 0 < s) (U Lr δ : ℝ)
    (hL : 0 ≤ Lr) (hU : Lr + 2 * δ ≤ U) (hδ : 0 ≤ δ)
    (l : List ℝ) (hk : 1 ≤ l.length) (hl : ∀ t ∈ l, 0 ≤ t ∧ t ≤ 1)
    (S : ℤ) (u : ℝ) (hu : |u - s * ((S : ℝ) + l.sum)| ≤ δ)
    (m : ℤ) (α : ℝ) (hα : 0 ≤ α ∧ α ≤ 1) (hV1 : (m : ℝ) + α = (U - δ) / s) :
    let R := fun V v => max 0 (V - v) - max 0 (V - Lr - v)
    (∑ r ∈ Finset.range (l.length + 1), (s * ((S : ℝ) + r) - δ) * R (U - δ) (s * ((S : ℝ) + r)) * pbPMF l r) -
      s * U * (((((l.length + 1) / 2 : ℕ) * (((l.length + 1) + 1) / 2 : ℕ) : ℕ) : ℝ) / ((l.length + 1 : ℕ) : ℝ)) *
        ((1 - α) * (if 0 ≤ m - S ∧ m - S ≤ l.length then pbPMF l (m - S).toNat else 0) +
         α * (if 0 ≤ m + 1 - S ∧ m + 1 - S ≤ l.length then pbPMF l (m + 1 - S).toNat else 0)) ≤
      u * R U u := by
  intro R
  set X := s * ((S : ℝ) + l.sum)
  have hX_le_u : X - δ ≤ u := by linarith [(abs_le.mp hu).1]
  have hu_le_X : u ≤ X + δ := by linarith [(abs_le.mp hu).2]
  have hR_mono : ∀ a b : ℝ, a ≤ b → R U b ≤ R U a := by
    intro a b hab
    dsimp [R]
    rcases le_total (U - b) 0 with h1 | h1
    · rw [max_eq_left h1, max_eq_left (by linarith)]
      have : max 0 (U - Lr - a) ≤ max 0 (U - a) := max_le_max_left 0 (by linarith)
      linarith
    · rcases le_total (U - Lr - a) 0 with h2 | h2
      · rw [max_eq_left h2, max_eq_right (by linarith : 0 ≤ U - a)]
        have : 0 ≤ max 0 (U - Lr - b) := le_max_left _ _
        rw [max_eq_right h1]
        linarith
      · rw [max_eq_right h2, max_eq_right (by linarith : 0 ≤ U - a)]
        have : U - Lr - b ≤ max 0 (U - Lr - b) := le_max_right _ _
        rw [max_eq_right h1]
        linarith
  have hR_nonneg : ∀ V v : ℝ, 0 ≤ R V v := by
    intro V v
    dsimp [R]
    have : max 0 (V - Lr - v) ≤ max 0 (V - v) := max_le_max_left 0 (by linarith)
    linarith
  have hR_shift : R (U - δ) X = R U (X + δ) := by
    dsimp [R]; congr 1 <;> congr 1 <;> ring
  have hstep1 : (X - δ) * R (U - δ) X ≤ u * R U u := by
    have hR1 : R (U - δ) X ≤ R U u := hR_shift ▸ hR_mono u (X + δ) hu_le_X
    have h0 : 0 ≤ R (U - δ) X := hR_nonneg (U - δ) X
    have h1 : (X - δ) * R (U - δ) X ≤ u * R (U - δ) X := mul_le_mul_of_nonneg_right hX_le_u h0
    by_cases hu0 : 0 ≤ u
    · exact h1.trans (mul_le_mul_of_nonneg_left hR1 hu0)
    · have hXneg : X - δ < 0 := by linarith
      have hRu : R U u = Lr := by
        dsimp [R]
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      have hRX : R (U - δ) X = Lr := by
        dsimp [R]
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      rw [hRu, hRX]
      exact mul_le_mul_of_nonneg_right hX_le_u hL
  have hdecomp : ∀ v : ℝ, (v - δ) * R (U - δ) v =
      (U - 2 * δ) * max 0 (U - δ - v) - (U - Lr - 2 * δ) * max 0 (U - δ - Lr - v) -
        Q_ramp (U - δ) Lr v := by
    intro v
    have hw := weighted_ramp_decomp (U - δ) Lr v
    dsimp [R]
    linarith
  have hscale_max : ∀ (V z : ℝ), max 0 (V - s * z) = s * max 0 (V / s - z) := by
    intro V z
    rw [mul_max_of_nonneg _ _ hs.le, mul_zero, mul_sub, mul_div_cancel₀ _ hs.ne']
  have hscale_Q : ∀ (V z : ℝ), Q_ramp V Lr (s * z) = s ^ 2 * Q_ramp (V / s) (Lr / s) z := by
    intro V z
    dsimp [Q_ramp]
    have h1 : max 0 (V - s * z) = s * max 0 (V / s - z) := hscale_max V z
    have h2 : max 0 (V - Lr - s * z) = s * max 0 (V / s - Lr / s - z) := by
      rw [mul_max_of_nonneg _ _ hs.le, mul_zero]
      congr 1
      field_simp [hs.ne']
    rw [h1, h2]
    ring
  have hV1_up := pb_jensen_real_upper l hk hl S m α hα
  rw [hV1] at hV1_up
  have hV0_lo := pb_jensen_real_lower l hl S ((U - δ - Lr) / s)
  have hQ_lo := (Q_ramp_jensen_bounds ((U - δ) / s) (Lr / s) (div_nonneg hL hs.le) l hl S).1
  have hE_eq :
      ∑ r ∈ Finset.range (l.length + 1), (s * ((S : ℝ) + r) - δ) * R (U - δ) (s * ((S : ℝ) + r)) * pbPMF l r -
        (X - δ) * R (U - δ) X =
      (U - 2 * δ) * s * (∑ r ∈ Finset.range (l.length + 1), max 0 ((U - δ) / s - ((S : ℝ) + r)) * pbPMF l r -
        max 0 ((U - δ) / s - ((S : ℝ) + l.sum))) -
      (U - Lr - 2 * δ) * s * (∑ r ∈ Finset.range (l.length + 1), max 0 ((U - δ - Lr) / s - ((S : ℝ) + r)) * pbPMF l r -
        max 0 ((U - δ - Lr) / s - ((S : ℝ) + l.sum))) -
      s ^ 2 * (∑ r ∈ Finset.range (l.length + 1), Q_ramp ((U - δ) / s) (Lr / s) ((S : ℝ) + r) * pbPMF l r -
        Q_ramp ((U - δ) / s) (Lr / s) ((S : ℝ) + l.sum)) := by
    have hsum_split :
        ∑ r ∈ Finset.range (l.length + 1), (s * ((S : ℝ) + r) - δ) * R (U - δ) (s * ((S : ℝ) + r)) * pbPMF l r =
        (U - 2 * δ) * s * (∑ r ∈ Finset.range (l.length + 1), max 0 ((U - δ) / s - ((S : ℝ) + r)) * pbPMF l r) -
        (U - Lr - 2 * δ) * s * (∑ r ∈ Finset.range (l.length + 1), max 0 ((U - δ - Lr) / s - ((S : ℝ) + r)) * pbPMF l r) -
        s ^ 2 * (∑ r ∈ Finset.range (l.length + 1), Q_ramp ((U - δ) / s) (Lr / s) ((S : ℝ) + r) * pbPMF l r) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hdecomp, hscale_max, hscale_max, hscale_Q]
      ring
    have hX_split : (X - δ) * R (U - δ) X =
        (U - 2 * δ) * s * max 0 ((U - δ) / s - ((S : ℝ) + l.sum)) -
        (U - Lr - 2 * δ) * s * max 0 ((U - δ - Lr) / s - ((S : ℝ) + l.sum)) -
        s ^ 2 * Q_ramp ((U - δ) / s) (Lr / s) ((S : ℝ) + l.sum) := by
      dsimp [X]
      rw [hdecomp, hscale_max, hscale_max, hscale_Q]
      ring
    rw [hsum_split, hX_split]
    ring
  have h1_nn : 0 ≤ (U - 2 * δ) * s := mul_nonneg (by linarith) hs.le
  have h2_nn : 0 ≤ (U - Lr - 2 * δ) * s := mul_nonneg (by linarith) hs.le
  have h3_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have hU_ge : (U - 2 * δ) * s ≤ s * U := by nlinarith only [hs, hδ]
  have hdelta1_nn : 0 ≤ ∑ r ∈ Finset.range (l.length + 1), max 0 ((U - δ) / s - ((S : ℝ) + r)) * pbPMF l r -
      max 0 ((U - δ) / s - ((S : ℝ) + l.sum)) := sub_nonneg.mpr (pb_jensen_real_lower l hl S ((U - δ) / s))
  have hterm1 : (U - 2 * δ) * s * (∑ r ∈ Finset.range (l.length + 1), max 0 ((U - δ) / s - ((S : ℝ) + r)) * pbPMF l r -
        max 0 ((U - δ) / s - ((S : ℝ) + l.sum))) ≤
      s * U * (((((l.length + 1) / 2 : ℕ) * (((l.length + 1) + 1) / 2 : ℕ) : ℕ) : ℝ) / ((l.length + 1 : ℕ) : ℝ)) *
        ((1 - α) * (if 0 ≤ m - S ∧ m - S ≤ l.length then pbPMF l (m - S).toNat else 0) +
         α * (if 0 ≤ m + 1 - S ∧ m + 1 - S ≤ l.length then pbPMF l (m + 1 - S).toNat else 0)) := by
    calc
      _ ≤ s * U * (∑ r ∈ Finset.range (l.length + 1), max 0 ((U - δ) / s - ((S : ℝ) + r)) * pbPMF l r -
            max 0 ((U - δ) / s - ((S : ℝ) + l.sum))) := mul_le_mul_of_nonneg_right hU_ge hdelta1_nn
      _ ≤ s * U * ((((((l.length + 1) / 2 : ℕ) * (((l.length + 1) + 1) / 2 : ℕ) : ℕ) : ℝ) / ((l.length + 1 : ℕ) : ℝ)) *
            ((1 - α) * (if 0 ≤ m - S ∧ m - S ≤ l.length then pbPMF l (m - S).toNat else 0) +
             α * (if 0 ≤ m + 1 - S ∧ m + 1 - S ≤ l.length then pbPMF l (m + 1 - S).toNat else 0))) :=
          mul_le_mul_of_nonneg_left hV1_up (mul_nonneg hs.le (by linarith))
      _ = _ := by ring
  have hterm2 : 0 ≤ (U - Lr - 2 * δ) * s *
      (∑ r ∈ Finset.range (l.length + 1), max 0 ((U - δ - Lr) / s - ((S : ℝ) + r)) * pbPMF l r -
        max 0 ((U - δ - Lr) / s - ((S : ℝ) + l.sum))) :=
    mul_nonneg h2_nn (sub_nonneg.mpr hV0_lo)
  have hterm3 : 0 ≤ s ^ 2 *
      (∑ r ∈ Finset.range (l.length + 1), Q_ramp ((U - δ) / s) (Lr / s) ((S : ℝ) + r) * pbPMF l r -
        Q_ramp ((U - δ) / s) (Lr / s) ((S : ℝ) + l.sum)) :=
    mul_nonneg h3_nn hQ_lo
  linarith

theorem scaled_ramp_even_upper (s : ℝ) (hs : 0 < s) (U Lr δ : ℝ)
    (hL : 0 ≤ Lr) (hU : Lr ≤ U) (hδ : 0 ≤ δ) (h2δ : 2 * δ ≤ Lr)
    (l : List ℝ) (hk : 1 ≤ l.length) (hl : ∀ t ∈ l, 0 ≤ t ∧ t ≤ 1)
    (S : ℤ) (u : ℝ) (hu : |u - s * ((S : ℝ) + l.sum)| ≤ δ) (hu0 : 0 ≤ u)
    (m : ℤ) (α : ℝ) (hα : 0 ≤ α ∧ α ≤ 1) (hV0 : (m : ℝ) + α = (U + δ - Lr) / s) :
    let R := fun V v => max 0 (V - v) - max 0 (V - Lr - v)
    u * R U u ≤
      (∑ r ∈ Finset.range (l.length + 1), (s * ((S : ℝ) + r) + δ) * R (U + δ) (s * ((S : ℝ) + r)) * pbPMF l r) +
      s * U * (((((l.length + 1) / 2 : ℕ) * (((l.length + 1) + 1) / 2 : ℕ) : ℕ) : ℝ) / ((l.length + 1 : ℕ) : ℝ)) *
        ((1 - α) * (if 0 ≤ m - S ∧ m - S ≤ l.length then pbPMF l (m - S).toNat else 0) +
         α * (if 0 ≤ m + 1 - S ∧ m + 1 - S ≤ l.length then pbPMF l (m + 1 - S).toNat else 0)) +
      s ^ 2 * (if (U + δ) / s ≤ (S : ℝ) ∨ (S : ℝ) + l.length ≤ (U + δ - Lr) / s then 0 else (l.length : ℝ) / 4) := by
  intro R
  set X := s * ((S : ℝ) + l.sum)
  have hX_le_u : X - δ ≤ u := by linarith [(abs_le.mp hu).1]
  have hu_le_X : u ≤ X + δ := by linarith [(abs_le.mp hu).2]
  have hR_mono : ∀ a b : ℝ, a ≤ b → R U b ≤ R U a := by
    intro a b hab
    dsimp [R]
    rcases le_total (U - b) 0 with h1 | h1
    · rw [max_eq_left h1, max_eq_left (by linarith)]
      have : max 0 (U - Lr - a) ≤ max 0 (U - a) := max_le_max_left 0 (by linarith)
      linarith
    · rcases le_total (U - Lr - a) 0 with h2 | h2
      · rw [max_eq_left h2, max_eq_right (by linarith : 0 ≤ U - a)]
        have : 0 ≤ max 0 (U - Lr - b) := le_max_left _ _
        rw [max_eq_right h1]
        linarith
      · rw [max_eq_right h2, max_eq_right (by linarith : 0 ≤ U - a)]
        have : U - Lr - b ≤ max 0 (U - Lr - b) := le_max_right _ _
        rw [max_eq_right h1]
        linarith
  have hR_nonneg : ∀ V v : ℝ, 0 ≤ R V v := by
    intro V v
    dsimp [R]
    have : max 0 (V - Lr - v) ≤ max 0 (V - v) := max_le_max_left 0 (by linarith)
    linarith
  have hR_shift : R (U + δ) X = R U (X - δ) := by
    dsimp [R]; congr 1 <;> congr 1 <;> ring
  have hstep1 : u * R U u ≤ (X + δ) * R (U + δ) X := by
    have hR1 : R U u ≤ R (U + δ) X := hR_shift ▸ hR_mono (X - δ) u hX_le_u
    calc
      u * R U u ≤ u * R (U + δ) X := mul_le_mul_of_nonneg_left hR1 hu0
      _ ≤ (X + δ) * R (U + δ) X := mul_le_mul_of_nonneg_right hu_le_X (hR_nonneg (U + δ) X)
  have hdecomp : ∀ v : ℝ, (v + δ) * R (U + δ) v =
      (U + 2 * δ) * max 0 (U + δ - v) - (U - Lr + 2 * δ) * max 0 (U + δ - Lr - v) -
        Q_ramp (U + δ) Lr v := by
    intro v
    have hw := weighted_ramp_decomp (U + δ) Lr v
    dsimp [R]
    linarith
  have hscale_max : ∀ (V z : ℝ), max 0 (V - s * z) = s * max 0 (V / s - z) := by
    intro V z
    rw [mul_max_of_nonneg _ _ hs.le, mul_zero, mul_sub, mul_div_cancel₀ _ hs.ne']
  have hscale_Q : ∀ (V z : ℝ), Q_ramp V Lr (s * z) = s ^ 2 * Q_ramp (V / s) (Lr / s) z := by
    intro V z
    dsimp [Q_ramp]
    have h1 : max 0 (V - s * z) = s * max 0 (V / s - z) := hscale_max V z
    have h2 : max 0 (V - Lr - s * z) = s * max 0 (V / s - Lr / s - z) := by
      rw [mul_max_of_nonneg _ _ hs.le, mul_zero]
      congr 1
      field_simp [hs.ne']
    rw [h1, h2]
    ring
  have hV1_lo := pb_jensen_real_lower l hl S ((U + δ) / s)
  have hV0_up := pb_jensen_real_upper l hk hl S m α hα
  rw [hV0] at hV0_up
  have hV0_lo := pb_jensen_real_lower l hl S ((U + δ - Lr) / s)
  have hQ_up : ∑ r ∈ Finset.range (l.length + 1), Q_ramp ((U + δ) / s) (Lr / s) ((S : ℝ) + r) * pbPMF l r -
      Q_ramp ((U + δ) / s) (Lr / s) ((S : ℝ) + l.sum) ≤
      if (U + δ) / s ≤ (S : ℝ) ∨ (S : ℝ) + l.length ≤ (U + δ - Lr) / s then 0 else (l.length : ℝ) / 4 := by
    split_ifs with hdisj
    · have hdisj' : (U + δ) / s ≤ (S : ℝ) ∨ (S : ℝ) + l.length ≤ (U + δ) / s - Lr / s := by
        rw [← sub_div]; exact hdisj
      rw [Q_ramp_jensen_eq_zero_of_disjoint ((U + δ) / s) (Lr / s) (div_nonneg hL hs.le) l hl S hdisj']
    · exact (Q_ramp_jensen_bounds ((U + δ) / s) (Lr / s) (div_nonneg hL hs.le) l hl S).2
  have hE_eq :
      (X + δ) * R (U + δ) X -
        ∑ r ∈ Finset.range (l.length + 1), (s * ((S : ℝ) + r) + δ) * R (U + δ) (s * ((S : ℝ) + r)) * pbPMF l r =
      -(U + 2 * δ) * s * (∑ r ∈ Finset.range (l.length + 1), max 0 ((U + δ) / s - ((S : ℝ) + r)) * pbPMF l r -
        max 0 ((U + δ) / s - ((S : ℝ) + l.sum))) +
      (U - Lr + 2 * δ) * s * (∑ r ∈ Finset.range (l.length + 1), max 0 ((U + δ - Lr) / s - ((S : ℝ) + r)) * pbPMF l r -
        max 0 ((U + δ - Lr) / s - ((S : ℝ) + l.sum))) +
      s ^ 2 * (∑ r ∈ Finset.range (l.length + 1), Q_ramp ((U + δ) / s) (Lr / s) ((S : ℝ) + r) * pbPMF l r -
        Q_ramp ((U + δ) / s) (Lr / s) ((S : ℝ) + l.sum)) := by
    have hsum_split :
        ∑ r ∈ Finset.range (l.length + 1), (s * ((S : ℝ) + r) + δ) * R (U + δ) (s * ((S : ℝ) + r)) * pbPMF l r =
        (U + 2 * δ) * s * (∑ r ∈ Finset.range (l.length + 1), max 0 ((U + δ) / s - ((S : ℝ) + r)) * pbPMF l r) -
        (U - Lr + 2 * δ) * s * (∑ r ∈ Finset.range (l.length + 1), max 0 ((U + δ - Lr) / s - ((S : ℝ) + r)) * pbPMF l r) -
        s ^ 2 * (∑ r ∈ Finset.range (l.length + 1), Q_ramp ((U + δ) / s) (Lr / s) ((S : ℝ) + r) * pbPMF l r) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hdecomp, hscale_max, hscale_max, hscale_Q]
      ring
    have hX_split : (X + δ) * R (U + δ) X =
        (U + 2 * δ) * s * max 0 ((U + δ) / s - ((S : ℝ) + l.sum)) -
        (U - Lr + 2 * δ) * s * max 0 ((U + δ - Lr) / s - ((S : ℝ) + l.sum)) -
        s ^ 2 * Q_ramp ((U + δ) / s) (Lr / s) ((S : ℝ) + l.sum) := by
      dsimp [X]
      rw [hdecomp, hscale_max, hscale_max, hscale_Q]
      ring
    rw [hsum_split, hX_split]
    ring
  have hterm1 : 0 ≤ (U + 2 * δ) * s *
      (∑ r ∈ Finset.range (l.length + 1), max 0 ((U + δ) / s - ((S : ℝ) + r)) * pbPMF l r -
        max 0 ((U + δ) / s - ((S : ℝ) + l.sum))) :=
    mul_nonneg (mul_nonneg (by linarith) hs.le) (sub_nonneg.mpr hV1_lo)
  have hU_ge : (U - Lr + 2 * δ) * s ≤ s * U := by nlinarith only [hs, h2δ]
  have hterm2 : (U - Lr + 2 * δ) * s *
      (∑ r ∈ Finset.range (l.length + 1), max 0 ((U + δ - Lr) / s - ((S : ℝ) + r)) * pbPMF l r -
        max 0 ((U + δ - Lr) / s - ((S : ℝ) + l.sum))) ≤
      s * U * (((((l.length + 1) / 2 : ℕ) * (((l.length + 1) + 1) / 2 : ℕ) : ℕ) : ℝ) / ((l.length + 1 : ℕ) : ℝ)) *
        ((1 - α) * (if 0 ≤ m - S ∧ m - S ≤ l.length then pbPMF l (m - S).toNat else 0) +
         α * (if 0 ≤ m + 1 - S ∧ m + 1 - S ≤ l.length then pbPMF l (m + 1 - S).toNat else 0)) := by
    calc
      _ ≤ s * U * (∑ r ∈ Finset.range (l.length + 1), max 0 ((U + δ - Lr) / s - ((S : ℝ) + r)) * pbPMF l r -
            max 0 ((U + δ - Lr) / s - ((S : ℝ) + l.sum))) :=
          mul_le_mul_of_nonneg_right hU_ge (sub_nonneg.mpr hV0_lo)
      _ ≤ s * U * ((((((l.length + 1) / 2 : ℕ) * (((l.length + 1) + 1) / 2 : ℕ) : ℕ) : ℝ) / ((l.length + 1 : ℕ) : ℝ)) *
            ((1 - α) * (if 0 ≤ m - S ∧ m - S ≤ l.length then pbPMF l (m - S).toNat else 0) +
             α * (if 0 ≤ m + 1 - S ∧ m + 1 - S ≤ l.length then pbPMF l (m + 1 - S).toNat else 0))) :=
          mul_le_mul_of_nonneg_left hV0_up (mul_nonneg hs.le (by linarith))
      _ = _ := by ring
  have hterm3 : s ^ 2 *
      (∑ r ∈ Finset.range (l.length + 1), Q_ramp ((U + δ) / s) (Lr / s) ((S : ℝ) + r) * pbPMF l r -
        Q_ramp ((U + δ) / s) (Lr / s) ((S : ℝ) + l.sum)) ≤
      s ^ 2 * (if (U + δ) / s ≤ (S : ℝ) ∨ (S : ℝ) + l.length ≤ (U + δ - Lr) / s then 0 else (l.length : ℝ) / 4) :=
    mul_le_mul_of_nonneg_left hQ_up (sq_nonneg s)
  linarith

end SpecBridge
end T784G4.Stage2
namespace T784G4.Stage2
section SwarFusion
open Finset
open T784G4.Stage2.FusionBridge
theorem swarCheckBiased60_sound (n : ℕ) (odd even : ℕ → ℕ)
    (bias59 guard95 maskHi36 maskHi2 odd96 even96 : ℕ)
    (hbias : bias59 = rep 96 n (1 <<< 59))
    (hguard : guard95 = rep 96 n (1 <<< 95))
    (hhi36 : maskHi36 = rep 96 n (((1 <<< 36) - 1) <<< 60))
    (hodd : odd96 = word (2 ^ 96) n odd)
    (heven : even96 = word (2 ^ 96) n even)
    (hodd_lt : ∀ i < n, odd i < 2 ^ 94)
    (heven_lt : ∀ i < n, even i < 2 ^ 94)
    (hok : swarCheckBiased60 bias59 guard95 maskHi36 maskHi2 odd96 even96 = true) :
    ∀ i < n, even i ≤ 2 ^ 59 + odd i ∧ 2 ^ 59 + odd i - even i < 2 ^ 60 := by
  unfold swarCheckBiased60 at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  have hnb : (((bias59 + odd96) + guard95) - even96) &&& guard95 = guard95 :=
    Nat.eq_of_beq_eq_true hok.1.2
  have hhz : (fuseBiased60 bias59 odd96 even96) &&& maskHi36 = 0 :=
    Nat.eq_of_beq_eq_true hok.2
  have h96 : (0 : ℕ) < 96 := by omega
  have hno_borrow : ∀ i < n, even i ≤ 2 ^ 59 + odd i := by
    intro i hi

    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_contra hbad
      have hgt : 2 ^ 59 + odd i < even i := by omega
      have hlow : ∀ j < i, even j ≤ 2 ^ 59 + odd j := fun j hj => ih j hj (lt_trans hj hi)
      let A : ℕ → ℕ := fun j => 2 ^ 95 + 2 ^ 59 + odd j
      have hA_eq : (bias59 + odd96) + guard95 = word (2 ^ 96) n A := by
        rw [hbias, hodd, hguard, rep_eq 96 n _ h96, rep_eq 96 n _ h96, Nat.one_shiftLeft,
          Nat.one_shiftLeft, word_add, word_add]
        apply word_congr; intro j _; dsimp [A]; ring
      have hA_lt : ∀ j < n, A j < 2 ^ 96 := by
        intro j hj
        have := hodd_lt j hj
        dsimp [A]
        omega
      have hsplitA : word (2 ^ 96) n A =
          word (2 ^ 96) i A + (2 ^ 96) ^ i * word (2 ^ 96) (n - i) (fun r => A (i + r)) := by
        have := word_split (2 ^ 96) i (n - i) A
        rw [show i + (n - i) = n by omega] at this
        exact this
      have hsplitE : word (2 ^ 96) n even =
          word (2 ^ 96) i even + (2 ^ 96) ^ i * word (2 ^ 96) (n - i) (fun r => even (i + r)) := by
        have := word_split (2 ^ 96) i (n - i) even
        rw [show i + (n - i) = n by omega] at this
        exact this
      have hle_lo : word (2 ^ 96) i even ≤ word (2 ^ 96) i A := by
        unfold word
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j < i := Finset.mem_range.mp hj
        have := hlow j hj'
        exact Nat.mul_le_mul_right _ (by dsimp [A]; omega)
      have hdiff_lo_lt : word (2 ^ 96) i A - word (2 ^ 96) i even < (2 ^ 96) ^ i := by
        have hlt := word_bound (2 ^ 96) i A (Nat.two_pow_pos 96) (fun j hj => hA_lt j (lt_trans hj hi))
        omega
      have hrem_pos : 1 ≤ n - i := by omega
      have hdiff_i_lt : A i - even i < 2 ^ 95 := by
        have := hodd_lt i hi
        have := heven_lt i hi
        dsimp [A] at hgt ⊢
        omega
      have hbit95_guard : guard95.testBit (96 * i + 95) = true := by
        rw [hguard, rep_bit 96 n (1 <<< 95) i 95 h96 (by norm_num) hi (by norm_num)]
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow_self]
      have hbit95_diff : (((bias59 + odd96) + guard95) - even96).testBit (96 * i + 95) = true := by
        have htb := congrArg (fun z : ℕ => z.testBit (96 * i + 95)) hnb
        rw [Nat.testBit_and, hbit95_guard, Bool.and_true] at htb
        exact htb
      have hdiv_eq : (((bias59 + odd96) + guard95) - even96) / 2 ^ (96 * i) % 2 ^ 96 =
          (word (2 ^ 96) (n - i) (fun r => A (i + r)) - word (2 ^ 96) (n - i) (fun r => even (i + r))) % 2 ^ 96 := by
        rw [hA_eq, heven, hsplitA, hsplitE]
        set L1 := word (2 ^ 96) i A
        set L2 := word (2 ^ 96) i even
        set H1 := word (2 ^ 96) (n - i) (fun r => A (i + r))
        set H2 := word (2 ^ 96) (n - i) (fun r => even (i + r))
        set P := (2 ^ 96) ^ i
        have hP : P = 2 ^ (96 * i) := by change (2 ^ 96) ^ i = 2 ^ (96 * i); rw [← pow_mul]
        have hPpos : 0 < P := by rw [hP]; exact Nat.two_pow_pos _
        by_cases hH : H2 ≤ H1
        · have hsub : (L1 + P * H1) - (L2 + P * H2) = (L1 - L2) + P * (H1 - H2) := by
            have : P * H2 ≤ P * H1 := Nat.mul_le_mul_left P hH
            have : P * (H1 - H2) = P * H1 - P * H2 := Nat.mul_sub_left_distrib P H1 H2
            omega
          rw [hsub, ← hP, Nat.add_mul_div_left _ _ hPpos, Nat.div_eq_of_lt hdiff_lo_lt, zero_add]
        · exfalso

          have hsub0 : (L1 + P * H1) - (L2 + P * H2) = 0 := by
            have h1 : P * (H1 + 1) ≤ P * H2 := Nat.mul_le_mul_left P (by omega)
            rw [Nat.mul_add, Nat.mul_one] at h1
            omega
          rw [hA_eq, heven, hsplitA, hsplitE, hsub0, Nat.zero_testBit] at hbit95_diff
          exact Bool.false_ne_true hbit95_diff
      have hmod_le : (word (2 ^ 96) (n - i) (fun r => A (i + r)) - word (2 ^ 96) (n - i) (fun r => even (i + r))) % 2 ^ 96 < 2 ^ 95 := by
        have hsp1 := word_split (2 ^ 96) 1 (n - i - 1) (fun r => A (i + r))
        have hsp2 := word_split (2 ^ 96) 1 (n - i - 1) (fun r => even (i + r))
        rw [show 1 + (n - i - 1) = n - i by omega] at hsp1 hsp2
        have hsp1' : word (2 ^ 96) (n - i) (fun r => A (i + r)) =
            A i + 2 ^ 96 * word (2 ^ 96) (n - i - 1) (fun x => A (i + (1 + x))) := by
          rw [hsp1]; simp only [word, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one, Nat.add_zero]
        have hsp2' : word (2 ^ 96) (n - i) (fun r => even (i + r)) =
            even i + 2 ^ 96 * word (2 ^ 96) (n - i - 1) (fun x => even (i + (1 + x))) := by
          rw [hsp2]; simp only [word, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one, Nat.add_zero]
        rw [hsp1', hsp2']
        set H1' := word (2 ^ 96) (n - i - 1) (fun x => A (i + (1 + x)))
        set H2' := word (2 ^ 96) (n - i - 1) (fun x => even (i + (1 + x)))
        have hAe : even i ≤ A i := by
          have := heven_lt i hi; dsimp [A]; omega
        by_cases hH' : H2' ≤ H1'
        · have hsub : (A i + 2 ^ 96 * H1') - (even i + 2 ^ 96 * H2') = (A i - even i) + 2 ^ 96 * (H1' - H2') := by
            have : 2 ^ 96 * (H1' - H2') = 2 ^ 96 * H1' - 2 ^ 96 * H2' := Nat.mul_sub_left_distrib _ _ _
            have : 2 ^ 96 * H2' ≤ 2 ^ 96 * H1' := Nat.mul_le_mul_left _ hH'
            omega
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hdiff_i_lt.trans (by norm_num))]
          exact hdiff_i_lt
        · have hsub0 : (A i + 2 ^ 96 * H1') - (even i + 2 ^ 96 * H2') = 0 := by
            have hAil := hA_lt i hi
            have h1 : 2 ^ 96 * (H1' + 1) ≤ 2 ^ 96 * H2' := Nat.mul_le_mul_left (2 ^ 96) (by omega)
            rw [Nat.mul_add, Nat.mul_one] at h1
            omega
          rw [hsub0, Nat.zero_mod]
          exact Nat.two_pow_pos 95
      have hlane_lt : ((((bias59 + odd96) + guard95) - even96) / 2 ^ (96 * i)) % 2 ^ 96 < 2 ^ 95 := by
        rw [hdiv_eq]; exact hmod_le
      have hbit95_false : (((bias59 + odd96) + guard95) - even96).testBit (96 * i + 95) = false := by
        rw [add_comm (96 * i) 95, ← Nat.testBit_div_two_pow]
        have h1 : (((((bias59 + odd96) + guard95) - even96) / 2 ^ (96 * i)) % 2 ^ 96).testBit 95 =
            ((((bias59 + odd96) + guard95) - even96) / 2 ^ (96 * i)).testBit 95 := by
          rw [Nat.testBit_mod_two_pow, decide_eq_true (by norm_num), Bool.true_and]
        rw [← h1]
        exact Nat.testBit_lt_two_pow hlane_lt
      rw [hbit95_false] at hbit95_diff
      exact Bool.false_ne_true hbit95_diff
  have hfuse_word : fuseBiased60 bias59 odd96 even96 = word (2 ^ 96) n (fun i => 2 ^ 59 + odd i - even i) := by
    unfold fuseBiased60
    change (bias59 + odd96) - even96 = _
    rw [hbias, hodd, heven, rep_eq 96 n _ h96, Nat.one_shiftLeft, word_add,
      word_sub (2 ^ 96) n _ _ hno_borrow]
  have hlt96 : ∀ i < n, 2 ^ 59 + odd i - even i < 2 ^ 96 := by
    intro i hi
    have := hodd_lt i hi
    omega
  intro i hi
  refine ⟨hno_borrow i hi, ?_⟩
  by_contra hge60
  have hge : 2 ^ 60 ≤ 2 ^ 59 + odd i - even i := by omega
  have hne0 : (2 ^ 59 + odd i - even i) / 2 ^ 60 ≠ 0 := by
    have := (Nat.div_pos_iff (a := 2 ^ 59 + odd i - even i) (b := 2 ^ 60)).mpr ⟨Nat.two_pow_pos 60, hge⟩
    omega
  have hlt36 : (2 ^ 59 + odd i - even i) / 2 ^ 60 < 2 ^ 36 := by
    have := hlt96 i hi
    rw [show 2 ^ 96 = 2 ^ 60 * 2 ^ 36 by norm_num] at this
    exact Nat.div_lt_of_lt_mul this
  have hex : ∃ k < 36, ((2 ^ 59 + odd i - even i) / 2 ^ 60).testBit k = true := by
    by_contra hall
    push Not at hall
    apply hne0
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit]
    by_cases hk : k < 36
    · exact Bool.eq_false_iff.mpr (hall k hk)
    · exact Nat.testBit_lt_two_pow (hlt36.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  rcases hex with ⟨k, hk36, hktrue⟩
  have hbit_val : (2 ^ 59 + odd i - even i).testBit (60 + k) = true := by
    rw [add_comm 60 k, ← Nat.testBit_div_two_pow]; exact hktrue
  have hbit_fuse : (fuseBiased60 bias59 odd96 even96).testBit (96 * i + (60 + k)) = true := by
    rw [hfuse_word, bit_word hlt96 hi (by omega), hbit_val]
  have hbit_mask : maskHi36.testBit (96 * i + (60 + k)) = true := by
    rw [hhi36, rep_bit 96 n (((1 <<< 36) - 1) <<< 60) i (60 + k) h96 (by norm_num) hi (by omega)]
    rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and,
      show 60 + k - 60 = k by omega, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true hk36]
  have htb := congrArg (fun z : ℕ => z.testBit (96 * i + (60 + k))) hhz
  rw [Nat.testBit_and, hbit_fuse, hbit_mask, Nat.zero_testBit] at htb
  exact Bool.noConfusion htb

end SwarFusion
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundA
open Finset T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
theorem getLaneW_eq_lane (w idx X : ℕ) : getLaneW w idx X = lane w idx X := by
  unfold getLaneW lane
  change (X >>> (w * idx)) &&& ((1 <<< w) - 1) = (X >>> (w * idx)) % 2 ^ w
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

theorem swarCheckBiased60_self_sound (bias59 guard95 maskHi36 maskHi2 odd96 even96 : ℕ)
    (hbias : bias59 = rep 96 65536 (1 <<< 59))
    (hguard : guard95 = rep 96 65536 (1 <<< 95))
    (hhi36 : maskHi36 = rep 96 65536 (((1 <<< 36) - 1) <<< 60))
    (hhi2 : maskHi2 = rep 96 65536 (3 <<< 94))
    (hok : swarCheckBiased60 bias59 guard95 maskHi36 maskHi2 odd96 even96 = true) :
    (∀ u < 65536, lane 96 u even96 ≤ 2 ^ 59 + lane 96 u odd96 ∧
      2 ^ 59 + lane 96 u odd96 - lane 96 u even96 < 2 ^ 60) ∧
    compact96to60 16 (masks96to60 16) (fuseBiased60 bias59 odd96 even96) =
      word (2 ^ 60) 65536 (fun u => 2 ^ 59 + lane 96 u odd96 - lane 96 u even96) := by
  have hfit : ∀ X : ℕ, Nat.beq (Nat.shiftRight X 6291456) 0 = true →
      Nat.beq (Nat.land X maskHi2) 0 = true →
      X = word (2 ^ 96) 65536 (fun u => lane 96 u X) ∧ ∀ u < 65536, lane 96 u X < 2 ^ 94 := by
    intro X hsh hmk
    have hdiv0 : X / 2 ^ 6291456 = 0 := by
      have h0 : Nat.shiftRight X 6291456 = 0 := Nat.eq_of_beq_eq_true hsh
      rw [show ∀ a b : ℕ, Nat.shiftRight a b = a >>> b from fun _ _ => rfl, Nat.shiftRight_eq_div_pow] at h0
      exact h0
    have hXlt : X < 2 ^ (96 * 65536) := by
      have h6 : (96 * 65536 : ℕ) = 6291456 := by decide
      rw [h6]
      exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 6291456)).mp hdiv0
    have hXword : X = word (2 ^ 96) 65536 (fun u => lane 96 u X) := by
      apply Nat.eq_of_testBit_eq
      intro p
      by_cases hq : p / 96 < 65536
      · have hr : p % 96 < 96 := Nat.mod_lt p (by norm_num)
        have hp : 96 * (p / 96) + p % 96 = p := Nat.div_add_mod p 96
        rw [← hp, bit_word (fun u _ => lane_lt_pow 96 u X) hq hr]
        unfold lane
        rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and,
          Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow, add_comm]
      · have hpge : 96 * 65536 ≤ p := by omega
        have h1 : X < 2 ^ p := hXlt.trans_le (Nat.pow_le_pow_right (by norm_num) hpge)
        have h2 : word (2 ^ 96) 65536 (fun u => lane 96 u X) < 2 ^ p :=
          (word_lt 96 65536 _ (fun u _ => lane_lt_pow 96 u X)).trans_le (Nat.pow_le_pow_right (by norm_num) hpge)
        rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
    refine ⟨hXword, fun u hu => ?_⟩
    have hand0 : X &&& maskHi2 = 0 := Nat.eq_of_beq_eq_true hmk
    have hlt96 := lane_lt_pow 96 u X
    have hbit : ∀ j, j = 94 ∨ j = 95 → (lane 96 u X).testBit j = false := by
      intro j hj
      have htb := congrArg (fun z : ℕ => z.testBit (96 * u + j)) hand0
      rw [Nat.testBit_and, Nat.zero_testBit] at htb
      have hm : maskHi2.testBit (96 * u + j) = true := by
        rw [hhi2, rep_bit 96 65536 (3 <<< 94) u j (by norm_num) (by norm_num) hu (by omega)]
        rcases hj with rfl | rfl <;> decide
      rw [hm, Bool.and_true] at htb
      have hx : X.testBit (96 * u + j) = (lane 96 u X).testBit j := by
        conv_lhs => rw [hXword]
        exact bit_word (fun v _ => lane_lt_pow 96 v X) hu (by omega)
      rw [← hx]; exact htb
    have hq0 : lane 96 u X / 2 ^ 94 = 0 := by
      have hq4 : lane 96 u X / 2 ^ 94 < 4 := by
        rw [show 2 ^ 96 = 2 ^ 94 * 4 by norm_num] at hlt96
        exact Nat.div_lt_of_lt_mul hlt96
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.zero_testBit]
      by_cases hk0 : k = 0
      · subst hk0; rw [Nat.testBit_div_two_pow, zero_add]; exact hbit 94 (Or.inl rfl)
      · by_cases hk1 : k = 1
        · subst hk1; rw [Nat.testBit_div_two_pow]; exact hbit 95 (Or.inr rfl)
        · exact Nat.testBit_lt_two_pow (hq4.trans_le (show 4 ≤ 2 ^ k from by
            have : 2 ≤ k := by omega
            exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) this)))
    by_contra hge
    have : 1 ≤ lane 96 u X / 2 ^ 94 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos 94)).mpr (by omega)
    omega
  have hok' := hok
  unfold swarCheckBiased60 at hok'
  dsimp only at hok'
  simp only [Bool.and_eq_true] at hok'
  have ⟨hodd_w, hodd_lt⟩ := hfit odd96 hok'.1.1.1.1 hok'.1.1.1.2
  have ⟨heven_w, heven_lt⟩ := hfit even96 hok'.1.1.2.1 hok'.1.1.2.2
  have hbd := swarCheckBiased60_sound 65536 (fun u => lane 96 u odd96) (fun u => lane 96 u even96)
    bias59 guard95 maskHi36 maskHi2 odd96 even96 hbias hguard hhi36 hodd_w heven_w hodd_lt heven_lt hok
  refine ⟨hbd, ?_⟩
  have h16 : (2 ^ 16 : ℕ) = 65536 := by norm_num
  have hfuse : fuseBiased60 bias59 odd96 even96 =
      word (2 ^ 96) 65536 (fun u => 2 ^ 59 + lane 96 u odd96 - lane 96 u even96) :=
    (fuseBiased60_sound 65536 (fun u => lane 96 u odd96) (fun u => lane 96 u even96)
      bias59 odd96 even96 hbias hodd_w heven_w
      (fun u hu => (hodd_lt u hu).trans (by norm_num)) hbd).1
  rw [hfuse]
  have hc := compact96to60_sound 16 (fun u => 2 ^ 59 + lane 96 u odd96 - lane 96 u even96)
    (fun u hu => (hbd u (by rw [← h16]; exact hu)).2)
  rw [h16] at hc
  exact hc

end FusionSoundA
end T784G4.Stage2
namespace T784G4.Stage2
section BandSoundB
open Finset T784G4.Spec T784G4.Stage2.MulCert
open T784G4.Const hiding word
open scoped BigOperators Polynomial
theorem nat_beq_false' {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr fun heq => h (Nat.eq_of_beq_eq_true heq)

theorem packBlk16_sound (wSrc wDst pShift : ℕ) (isCeil : Bool)
    (hwD : 0 < wDst) (hwSD : wDst ≤ wSrc) (hp : pShift < wSrc)
    (g : ℕ → ℕ) (hg : ∀ j < 65536, g j < 2 ^ wSrc) :
    (packBlk16 wSrc wDst pShift isCeil (T784G4.Stage2.MulCert.mkMasks wSrc wDst 16 0)
      (if Nat.beq pShift 0 then 0 else rep wSrc 65536 ((1 <<< pShift) - 1))
      (rep wSrc 65536 ((1 <<< (wSrc - pShift)) - 1))
      (rep wSrc 65536 (((1 <<< (wSrc - wDst)) - 1) <<< wDst))
      (rep wSrc 65536 (1 <<< (wSrc - 1)))
      (word (2 ^ wSrc) 65536 g)).1 = true →
    (packBlk16 wSrc wDst pShift isCeil (T784G4.Stage2.MulCert.mkMasks wSrc wDst 16 0)
      (if Nat.beq pShift 0 then 0 else rep wSrc 65536 ((1 <<< pShift) - 1))
      (rep wSrc 65536 ((1 <<< (wSrc - pShift)) - 1))
      (rep wSrc 65536 (((1 <<< (wSrc - wDst)) - 1) <<< wDst))
      (rep wSrc 65536 (1 <<< (wSrc - 1)))
      (word (2 ^ wSrc) 65536 g)).2 = word (2 ^ wDst) 65536 (fun j =>
      if pShift = 0 then g j else if isCeil then (g j + (2 ^ pShift - 1)) / 2 ^ pShift else g j / 2 ^ pShift) ∧
    ∀ j < 65536,
      (if pShift = 0 then g j else if isCeil then (g j + (2 ^ pShift - 1)) / 2 ^ pShift else g j / 2 ^ pShift) < 2 ^ wDst := by
  intro hbok
  set addM := if Nat.beq pShift 0 then 0 else rep wSrc 65536 ((1 <<< pShift) - 1)
  set maskLo := rep wSrc 65536 ((1 <<< (wSrc - pShift)) - 1)
  set maskHi := rep wSrc 65536 (((1 <<< (wSrc - wDst)) - 1) <<< wDst)
  set topM := rep wSrc 65536 (1 <<< (wSrc - 1))
  set blk := packBlk16 wSrc wDst pShift isCeil (T784G4.Stage2.MulCert.mkMasks wSrc wDst 16 0)
    addM maskLo maskHi topM (word (2 ^ wSrc) 65536 g)
  have hbok' : (if isCeil && !Nat.beq pShift 0 then Nat.beq (Nat.land (word (2 ^ wSrc) 65536 g) topM) 0 else true) = true ∧
      Nat.beq (Nat.land (if Nat.beq pShift 0 then word (2 ^ wSrc) 65536 g
        else if isCeil then Nat.land (Nat.shiftRight (Nat.add (word (2 ^ wSrc) 65536 g) addM) pShift) maskLo
        else Nat.land (Nat.shiftRight (word (2 ^ wSrc) 65536 g) pShift) maskLo) maskHi) 0 = true := by
    dsimp [blk, packBlk16] at hbok; simpa [Bool.and_eq_true] using hbok
  have hg_add : isCeil = true → pShift > 0 → ∀ j < 65536, g j + (2 ^ pShift - 1) < 2 ^ wSrc := by
    intro hc hp0 j hj
    have hne : Nat.beq pShift 0 = false := nat_beq_false' (by omega)
    have htop0 : word (2 ^ wSrc) 65536 g &&& topM = 0 := by
      have h1 := hbok'.1; rw [hc, hne] at h1; simp only [Bool.not_false, Bool.and_self, ↓reduceIte] at h1
      exact Nat.eq_of_beq_eq_true h1
    have hbit_top : (g j).testBit (wSrc - 1) = false := by
      have htb := congrArg (fun z : ℕ => z.testBit (wSrc * j + (wSrc - 1))) htop0
      rw [Nat.testBit_and, bit_word hg hj (by omega),
        rep_bit wSrc 65536 (1 <<< (wSrc - 1)) j (wSrc - 1) (by omega)
          (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)) hj (by omega),
        Nat.one_shiftLeft, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at htb
      exact htb
    have hglt : g j < 2 ^ (wSrc - 1) := by
      by_contra hge
      have h1 : g j / 2 ^ (wSrc - 1) = 1 := by
        have hgt := hg j hj
        have h2w : 2 ^ wSrc = 2 ^ (wSrc - 1) * 2 := by
          conv_lhs => rw [show wSrc = (wSrc - 1) + 1 by omega]
          exact pow_succ 2 (wSrc - 1)
        rw [h2w] at hgt
        exact Nat.div_eq_of_lt_le (by omega) (by omega)
      have h2 : (g j).testBit (wSrc - 1) = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, h1]; decide
      rw [hbit_top] at h2; exact Bool.noConfusion h2
    have h2p : 2 ^ pShift ≤ 2 ^ (wSrc - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2s : 2 ^ wSrc = 2 ^ (wSrc - 1) + 2 ^ (wSrc - 1) := by
      conv_lhs => rw [show wSrc = (wSrc - 1) + 1 by omega]
      rw [pow_succ]; ring
    omega
  set q : ℕ → ℕ := fun j =>
    if pShift = 0 then g j else if isCeil then (g j + (2 ^ pShift - 1)) / 2 ^ pShift else g j / 2 ^ pShift
  have hq_ltSrc : ∀ j < 65536, q j < 2 ^ wSrc := by
    intro j hj; dsimp [q]
    split_ifs with hp0 hc
    · exact hg j hj
    · exact (Nat.div_le_self _ _).trans_lt (hg_add hc (by omega) j hj)
    · exact (Nat.div_le_self _ _).trans_lt (hg j hj)
  have hsh_word : (if Nat.beq pShift 0 then word (2 ^ wSrc) 65536 g
      else if isCeil then Nat.land (Nat.shiftRight (Nat.add (word (2 ^ wSrc) 65536 g) addM) pShift) maskLo
      else Nat.land (Nat.shiftRight (word (2 ^ wSrc) 65536 g) pShift) maskLo) =
      word (2 ^ wSrc) 65536 q := by
    by_cases hp0 : pShift = 0
    · subst hp0; simp [q]
    · have hne : Nat.beq pShift 0 = false := nat_beq_false' hp0
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hq_sub : ∀ j < 65536, q j < 2 ^ (wSrc - pShift) := by
        intro j hj; dsimp [q]; rw [ite_eq_right hp0]
        split_ifs with hc
        · have h1 := hg_add hc (by omega) j hj
          rw [show wSrc = (wSrc - pShift) + pShift by omega, pow_add, mul_comm] at h1
          exact Nat.div_lt_of_lt_mul h1
        · have h1 := hg j hj
          rw [show wSrc = (wSrc - pShift) + pShift by omega, pow_add, mul_comm] at h1
          exact Nat.div_lt_of_lt_mul h1
      apply Nat.eq_of_testBit_eq; intro p
      have hwpos : 0 < wSrc := by omega
      by_cases hq_i : p / wSrc < 65536
      · have hr : p % wSrc < wSrc := Nat.mod_lt p hwpos
        have hp_eq : wSrc * (p / wSrc) + p % wSrc = p := Nat.div_add_mod p wSrc
        rw [← hp_eq, bit_word hq_ltSrc hq_i hr]
        cases isCeil with
        | true =>
          simp only [↓reduceIte]
          change (((word (2 ^ wSrc) 65536 g + addM) >>> pShift) &&& maskLo).testBit _ = _
          have hadd_w : word (2 ^ wSrc) 65536 g + addM =
              word (2 ^ wSrc) 65536 (fun j => g j + (2 ^ pShift - 1)) := by
            dsimp [addM]; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [rep_eq wSrc 65536 _ hwpos, Nat.one_shiftLeft, word_add]
          rw [hadd_w, Nat.testBit_and, Nat.testBit_shiftRight,
            rep_bit wSrc 65536 ((1 <<< (wSrc - pShift)) - 1) (p / wSrc) (p % wSrc) hwpos
              (by rw [Nat.one_shiftLeft]; have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show wSrc - pShift ≤ wSrc by omega); have := Nat.two_pow_pos (wSrc - pShift); omega)
              hq_i hr,
            Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
          by_cases hrl : p % wSrc < wSrc - pShift
          · rw [decide_eq_true hrl, Bool.and_true]
            rw [show pShift + (wSrc * (p / wSrc) + p % wSrc) = wSrc * (p / wSrc) + (p % wSrc + pShift) by omega,
              bit_word (fun j hj => hg_add rfl (by omega) j hj) hq_i (by omega)]
            dsimp [q]; rw [ite_eq_right hp0, Nat.testBit_div_two_pow, add_comm]
          · rw [decide_eq_false hrl, Bool.and_false]
            symm; exact Nat.testBit_lt_two_pow ((hq_sub (p / wSrc) hq_i).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          change (((word (2 ^ wSrc) 65536 g) >>> pShift) &&& maskLo).testBit _ = _
          rw [Nat.testBit_and, Nat.testBit_shiftRight,
            rep_bit wSrc 65536 ((1 <<< (wSrc - pShift)) - 1) (p / wSrc) (p % wSrc) hwpos
              (by rw [Nat.one_shiftLeft]; have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show wSrc - pShift ≤ wSrc by omega); have := Nat.two_pow_pos (wSrc - pShift); omega)
              hq_i hr,
            Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
          by_cases hrl : p % wSrc < wSrc - pShift
          · rw [decide_eq_true hrl, Bool.and_true]
            rw [show pShift + (wSrc * (p / wSrc) + p % wSrc) = wSrc * (p / wSrc) + (p % wSrc + pShift) by omega,
              bit_word hg hq_i (by omega)]
            dsimp [q]; rw [ite_eq_right hp0, Nat.testBit_div_two_pow, add_comm]
          · rw [decide_eq_false hrl, Bool.and_false]
            symm; exact Nat.testBit_lt_two_pow ((hq_sub (p / wSrc) hq_i).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      · have hpge : wSrc * 65536 ≤ p := by
          have : wSrc * 65536 ≤ wSrc * (p / wSrc) := Nat.mul_le_mul_left wSrc (by omega)
          have : wSrc * (p / wSrc) ≤ p := Nat.mul_div_le p wSrc; omega
        have hm_lt : maskLo < 2 ^ p := by
          dsimp [maskLo]; rw [rep_eq wSrc 65536 _ hwpos]
          refine (word_lt wSrc 65536 _ fun _ _ => ?_).trans_le (Nat.pow_le_pow_right (by norm_num) hpge)
          rw [Nat.one_shiftLeft]
          have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show wSrc - pShift ≤ wSrc by omega)
          have := Nat.two_pow_pos (wSrc - pShift); omega
        have hq_lt : word (2 ^ wSrc) 65536 q < 2 ^ p :=
          (word_lt wSrc 65536 q hq_ltSrc).trans_le (Nat.pow_le_pow_right (by norm_num) hpge)
        cases isCeil
        · simp only [Bool.false_eq_true, ↓reduceIte]
          change ((word (2 ^ wSrc) 65536 g >>> pShift) &&& maskLo).testBit p = (word (2 ^ wSrc) 65536 q).testBit p
          rw [Nat.testBit_and, Nat.testBit_lt_two_pow hm_lt, Nat.testBit_lt_two_pow hq_lt, Bool.and_false]
        · simp only [↓reduceIte]
          change (((word (2 ^ wSrc) 65536 g + addM) >>> pShift) &&& maskLo).testBit p = (word (2 ^ wSrc) 65536 q).testBit p
          rw [Nat.testBit_and, Nat.testBit_lt_two_pow hm_lt, Nat.testBit_lt_two_pow hq_lt, Bool.and_false]
  have hq_ltDst : ∀ j < 65536, q j < 2 ^ wDst := by
    intro j hj
    have hhi0 : word (2 ^ wSrc) 65536 q &&& maskHi = 0 := by
      have h2 := hbok'.2; rw [hsh_word] at h2; exact Nat.eq_of_beq_eq_true h2
    by_contra hge
    have hne0 : q j / 2 ^ wDst ≠ 0 := by
      have := (Nat.div_pos_iff (a := q j) (b := 2 ^ wDst)).mpr ⟨Nat.two_pow_pos wDst, by omega⟩; omega
    have hdiv_lt : q j / 2 ^ wDst < 2 ^ (wSrc - wDst) := by
      have h1 := hq_ltSrc j hj
      rw [show wSrc = wDst + (wSrc - wDst) by omega, pow_add] at h1
      exact Nat.div_lt_of_lt_mul h1
    have hex : ∃ b < wSrc - wDst, (q j / 2 ^ wDst).testBit b = true := by
      by_contra hall; push Not at hall; apply hne0; apply Nat.eq_of_testBit_eq; intro b
      rw [Nat.zero_testBit]
      by_cases hb : b < wSrc - wDst
      · exact Bool.eq_false_iff.mpr (hall b hb)
      · exact Nat.testBit_lt_two_pow (hdiv_lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rcases hex with ⟨b, hb, hbt⟩
    have hbit_q : (word (2 ^ wSrc) 65536 q).testBit (wSrc * j + (wDst + b)) = true := by
      rw [bit_word hq_ltSrc hj (by omega), add_comm wDst b, ← Nat.testBit_div_two_pow]; exact hbt
    have hbit_m : maskHi.testBit (wSrc * j + (wDst + b)) = true := by
      rw [rep_bit wSrc 65536 (((1 <<< (wSrc - wDst)) - 1) <<< wDst) j (wDst + b) (by omega)
        (by rw [Nat.shiftLeft_eq, Nat.one_shiftLeft]
            have h1 : (2 ^ (wSrc - wDst) - 1) * 2 ^ wDst < 2 ^ (wSrc - wDst) * 2 ^ wDst :=
              Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) (by norm_num)) (Nat.two_pow_pos _)
            rwa [← pow_add, show wSrc - wDst + wDst = wSrc by omega] at h1) hj (by omega)]
      rw [Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and,
        show wDst + b - wDst = b by omega, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true hb]
    have htb := congrArg (fun z : ℕ => z.testBit (wSrc * j + (wDst + b))) hhi0
    rw [Nat.testBit_and, hbit_q, hbit_m, Nat.zero_testBit] at htb
    exact Bool.noConfusion htb
  refine ⟨?_, hq_ltDst⟩
  dsimp [blk, packBlk16]
  change T784G4.Stage2.MulCert.compactM wSrc wDst 16 (T784G4.Stage2.MulCert.mkMasks wSrc wDst 16 0)
    (if Nat.beq pShift 0 then word (2 ^ wSrc) 65536 g
      else if isCeil then Nat.land (Nat.shiftRight (Nat.add (word (2 ^ wSrc) 65536 g) addM) pShift) maskLo
      else Nat.land (Nat.shiftRight (word (2 ^ wSrc) 65536 g) pShift) maskLo) = _
  rw [hsh_word]
  have h16 : (2 ^ 16 : ℕ) = 65536 := by norm_num
  have hc := T784G4.Stage2.MulCert.compactM_word wSrc wDst 16 hwD hwSD q (by rw [h16]; exact hq_ltDst)
  rw [h16] at hc
  exact hc

end BandSoundB
end T784G4.Stage2
namespace T784G4.Stage2
section BaseRampSound
open Finset T784G4.Spec T784G4.Stage2.MulCert T784.DeMoivreJensen
open T784G4.Const hiding word
open scoped BigOperators Polynomial
theorem baseRamp48_go_eq (k s w : ℕ) (isEven : Bool) (win : ℕ) :
    baseRamp48.go s w isEven win (Nat.mul 2049 k) (Nat.sub jMin 48) 49 0 =
      ∑ u ∈ range 49,
        let pos := jMin - 48 + u
        if Nat.beq (Nat.land pos (Nat.sub s 1)) 0 then
          let c := if Nat.beq s 1 then u else if Nat.beq s 2 then Nat.shiftRight u 1 else Nat.shiftRight u 2
          let fv := getLaneW w c win
          let rem := jMin - pos
          let rw :=
            if isEven then if Nat.ble 6 rem then 393216 else (rem <<< 16) + 2049 * k
            else if Nat.ble 7 rem then 393216 else if Nat.beq rem 0 then 0 else (rem <<< 16) - 2049 * k
          let xScaled := if isEven then (pos <<< 16) + 2049 * k else (pos <<< 16) - 2049 * k
          (xScaled * rw) * fv
        else 0 := by
  set term : ℕ → ℕ := fun u =>
    let pos := jMin - 48 + u
    if Nat.beq (Nat.land pos (Nat.sub s 1)) 0 then
      let c := if Nat.beq s 1 then u else if Nat.beq s 2 then Nat.shiftRight u 1 else Nat.shiftRight u 2
      let fv := getLaneW w c win
      let rem := jMin - pos
      let rw :=
        if isEven then if Nat.ble 6 rem then 393216 else (rem <<< 16) + 2049 * k
        else if Nat.ble 7 rem then 393216 else if Nat.beq rem 0 then 0 else (rem <<< 16) - 2049 * k
      let xScaled := if isEven then (pos <<< 16) + 2049 * k else (pos <<< 16) - 2049 * k
      (xScaled * rw) * fv
    else 0
  have hgo : ∀ (i acc : ℕ), i ≤ 49 →
      baseRamp48.go s w isEven win (Nat.mul 2049 k) (Nat.sub jMin 48) i acc =
        acc + ∑ t ∈ range i, term (48 - (i - 1 - t)) := by
    intro i
    induction i with
    | zero => intro acc _; simp [baseRamp48.go]
    | succ m ih =>
      intro acc hm
      unfold baseRamp48.go
      have hstep : baseRamp48.go s w isEven win (Nat.mul 2049 k) (Nat.sub jMin 48) m
          (Nat.add acc (term (48 - m))) =
          (acc + term (48 - m)) + ∑ t ∈ range m, term (48 - (m - 1 - t)) :=
        ih (Nat.add acc (term (48 - m))) (by omega)
      change baseRamp48.go s w isEven win (Nat.mul 2049 k) (Nat.sub jMin 48) m
          (Nat.add acc (term (48 - m))) = _
      rw [hstep, Finset.sum_range_succ']
      have h1 : ∀ t, m + 1 - 1 - (t + 1) = m - 1 - t := fun t => by omega
      have h0 : m + 1 - 1 - 0 = m := by omega
      simp only [h1, h0]
      ring
  rw [hgo 49 0 (le_refl _), zero_add]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : u < 49 := Finset.mem_range.mp hu
  have : 48 - (49 - 1 - u) = u := by omega
  rw [this]

theorem ramp_odd_jMin_eq (k pos : ℕ) (hk8 : k ≤ 8) (hpos : pos ≤ jMin) :
    let rem := jMin - pos
    let rw := if Nat.ble 7 rem then 393216 else if Nat.beq rem 0 then 0 else (rem <<< 16) - 2049 * k
    ramp ((jMin : ℝ) - deltaK k) (L : ℝ) (pos : ℝ) = (rw : ℝ) / (6 * 65536) := by
  intro rem rw
  have hδ0 : 0 ≤ deltaK k := by unfold deltaK eps1; positivity
  have hδ1 : deltaK k < 1 := by
    unfold deltaK eps1
    have hkR : (k : ℝ) ≤ 8 := by exact_mod_cast hk8
    linarith
  have hδeq : deltaK k = ((2049 * k : ℕ) : ℝ) / 65536 := by
    unfold deltaK eps1; push_cast; ring
  unfold ramp L
  dsimp only [rw, rem]
  rw [show ((6 : ℕ) : ℝ) = (6 : ℝ) by norm_num]
  by_cases h7 : 7 ≤ jMin - pos
  · have hble : Nat.ble 7 (jMin - pos) = true := by simpa [Nat.ble_eq] using h7
    rw [hble]; simp only [↓reduceIte]
    have hge : (6 : ℝ) ≤ (jMin : ℝ) - deltaK k - (pos : ℝ) := by
      have : (7 : ℝ) ≤ (jMin : ℝ) - (pos : ℝ) := by
        have : ((7 : ℕ) : ℝ) ≤ ((jMin - pos : ℕ) : ℝ) := by exact_mod_cast h7
        rw [Nat.cast_sub hpos] at this; norm_num at this; linarith
      linarith
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; norm_num
  · have hble : Nat.ble 7 (jMin - pos) = false :=
      Bool.eq_false_iff.mpr (by simpa [Nat.ble_eq] using h7)
    rw [hble]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : jMin - pos = 0
    · have hbeq : Nat.beq (jMin - pos) 0 = true := by rw [h0]; rfl
      rw [hbeq]; simp only [↓reduceIte]
      have heq : (pos : ℝ) = (jMin : ℝ) := by exact_mod_cast (show pos = jMin by omega)
      rw [heq, max_eq_left (by linarith), max_eq_left (by linarith)]; norm_num
    · have hne : Nat.beq (jMin - pos) 0 = false := Bool.eq_false_iff.mpr fun h => h0 (Nat.eq_of_beq_eq_true h)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h16 : (jMin - pos) <<< 16 = (jMin - pos) * 65536 := by rw [Nat.shiftLeft_eq]
      have hsub : 2049 * k ≤ (jMin - pos) * 65536 := by omega
      have hmid1 : (0 : ℝ) ≤ (jMin : ℝ) - deltaK k - (pos : ℝ) := by
        have : (1 : ℝ) ≤ (jMin : ℝ) - (pos : ℝ) := by
          have : ((1 : ℕ) : ℝ) ≤ ((jMin - pos : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ jMin - pos)
          rw [Nat.cast_sub hpos] at this; norm_num at this; linarith
        linarith
      have hmid2 : (jMin : ℝ) - deltaK k - 6 - (pos : ℝ) ≤ 0 := by
        have : (jMin : ℝ) - (pos : ℝ) ≤ 6 := by
          have : ((jMin - pos : ℕ) : ℝ) ≤ ((6 : ℕ) : ℝ) := by exact_mod_cast (by omega : jMin - pos ≤ 6)
          rw [Nat.cast_sub hpos] at this; norm_num at this; linarith
        linarith
      rw [max_eq_right hmid1, max_eq_left hmid2, sub_zero, h16, Nat.cast_sub hsub, Nat.cast_mul,
        Nat.cast_sub hpos, hδeq]
      push_cast; ring

theorem ramp_even_jMin_eq (k pos : ℕ) (hk8 : k ≤ 8) (hpos : pos ≤ jMin) :
    let rem := jMin - pos
    let rw := if Nat.ble 6 rem then 393216 else (rem <<< 16) + 2049 * k
    ramp ((jMin : ℝ) + deltaK k) (L : ℝ) (pos : ℝ) = (rw : ℝ) / (6 * 65536) := by
  intro rem rw
  have hδ0 : 0 ≤ deltaK k := by unfold deltaK eps1; positivity
  have hδ1 : deltaK k < 1 := by
    unfold deltaK eps1
    have hkR : (k : ℝ) ≤ 8 := by exact_mod_cast hk8
    linarith
  have hδeq : deltaK k = ((2049 * k : ℕ) : ℝ) / 65536 := by unfold deltaK eps1; push_cast; ring
  unfold ramp L; dsimp only [rw, rem]
  rw [show ((6 : ℕ) : ℝ) = (6 : ℝ) by norm_num]
  by_cases h6 : 6 ≤ jMin - pos
  · have hble : Nat.ble 6 (jMin - pos) = true := by simpa [Nat.ble_eq] using h6
    rw [hble]; simp only [↓reduceIte]
    have hge : (6 : ℝ) ≤ (jMin : ℝ) + deltaK k - (pos : ℝ) := by
      have : ((6 : ℕ) : ℝ) ≤ ((jMin - pos : ℕ) : ℝ) := by exact_mod_cast h6
      rw [Nat.cast_sub hpos] at this; norm_num at this; linarith
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]; norm_num
  · have hble : Nat.ble 6 (jMin - pos) = false :=
      Bool.eq_false_iff.mpr (by simpa [Nat.ble_eq] using h6)
    rw [hble]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h16 : (jMin - pos) <<< 16 = (jMin - pos) * 65536 := by rw [Nat.shiftLeft_eq]
    have hmid1 : (0 : ℝ) ≤ (jMin : ℝ) + deltaK k - (pos : ℝ) := by
      have : (pos : ℝ) ≤ (jMin : ℝ) := by exact_mod_cast hpos
      linarith
    have hmid2 : (jMin : ℝ) + deltaK k - 6 - (pos : ℝ) ≤ 0 := by
      have : ((jMin - pos : ℕ) : ℝ) ≤ ((5 : ℕ) : ℝ) := by exact_mod_cast (by omega : jMin - pos ≤ 5)
      rw [Nat.cast_sub hpos] at this; norm_num at this; linarith
    rw [max_eq_right hmid1, max_eq_left hmid2, sub_zero, h16, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub hpos, hδeq]
    push_cast; ring

theorem baseRamp48_odd_le (sm : SplitMap) (k s w pSh winOff win : ℕ)
    (hs : s = 1 ∨ s = 2 ∨ s = 4) (hsK : sK k = s) (hk8 : k ≤ 8) (hpSh : pSh ≤ shK k)
    (halign : k * off + s * winOff = jMin - 48)
    (hwin_le : ∀ c ≤ 48 / s, lane w c win * 2 ^ pSh ≤ fK sm k (winOff + c))
    (hnK_hi : winOff + 48 / s < nK k) :
    (baseRamp48 k (cK k) s w pSh (shK k) false win : ℝ) ≤
      (cK k : ℝ) * ∑ j ∈ range (nK k),
        if jMin - 48 ≤ k * off + s * j ∧ k * off + s * j ≤ jMin then
          (((k * off + s * j : ℕ) : ℝ) - deltaK k) *
            ramp ((jMin : ℝ) - deltaK k) (L : ℝ) ((k * off + s * j : ℕ) : ℝ) * wK sm k j
        else 0 := by
  have hs_pos : 0 < s := by rcases hs with rfl | rfl | rfl <;> omega
  have hbase_div : (jMin - 48) % s = 0 := by
    have : (jMin - 48) % 4 = 0 := by decide
    rcases hs with rfl | rfl | rfl <;> omega
  unfold baseRamp48
  simp only [Bool.false_eq_true, ↓reduceIte]
  set S := baseRamp48.go s w false win (Nat.mul 2049 k) (Nat.sub jMin 48) 49 0
  set shEff := shK k - pSh + 32
  set den := 6 * (1 <<< shEff)
  have hden_pos : (0 : ℝ) < (den : ℝ) := by
    dsimp [den]; rw [Nat.one_shiftLeft]; positivity
  have hfloor : (((cK k * S / den : ℕ) : ℝ)) ≤ ((cK k : ℝ) * (S : ℝ)) / (den : ℝ) := by
    rw [le_div_iff₀ hden_pos]
    have := Nat.div_mul_le_self (cK k * S) den
    exact_mod_cast this
  change (((cK k * S / den : ℕ) : ℝ)) ≤ _
  refine hfloor.trans ?_
  dsimp only [S]
  rw [baseRamp48_go_eq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hden_eq : (den : ℝ) = (6 * 65536 * 65536 : ℝ) * ((2 ^ (shK k - pSh) : ℕ) : ℝ) := by
    dsimp [den, shEff]; rw [Nat.one_shiftLeft, pow_add]; push_cast; norm_num; ring
  rw [hden_eq, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)

  rw [Nat.cast_sum, Finset.sum_div]
  have h48 : 48 ≤ jMin := by decide
  have hterm : ∀ u ∈ range 49,
      ((if Nat.beq (Nat.land (jMin - 48 + u) (Nat.sub s 1)) 0 then
          (((((jMin - 48 + u) <<< 16) - 2049 * k) *
            (if Nat.ble 7 (jMin - (jMin - 48 + u)) then 393216
             else if Nat.beq (jMin - (jMin - 48 + u)) 0 then 0
             else ((jMin - (jMin - 48 + u)) <<< 16) - 2049 * k)) *
            getLaneW w (if Nat.beq s 1 then u else if Nat.beq s 2 then Nat.shiftRight u 1 else Nat.shiftRight u 2) win)
        else 0 : ℕ) : ℝ) / ((6 * 65536 * 65536 : ℝ) * ((2 ^ (shK k - pSh) : ℕ) : ℝ)) ≤
      if u % s = 0 then
        (((k * off + s * (winOff + u / s) : ℕ) : ℝ) - deltaK k) *
          ramp ((jMin : ℝ) - deltaK k) (L : ℝ) ((k * off + s * (winOff + u / s) : ℕ) : ℝ) *
          wK sm k (winOff + u / s)
      else 0 := by
    intro u hu
    have hu49 : u < 49 := Finset.mem_range.mp hu
    have hdiv_iff : Nat.beq (Nat.land (jMin - 48 + u) (Nat.sub s 1)) 0 = true ↔ u % s = 0 := by
      rw [Nat.beq_eq]
      rcases hs with rfl | rfl | rfl
      · change ((jMin - 48 + u) &&& 0 = 0) ↔ u % 1 = 0; simp [Nat.mod_one]
      · change ((jMin - 48 + u) &&& 1 = 0) ↔ u % 2 = 0
        rw [show (1 : ℕ) = 2 ^ 1 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; omega
      · change ((jMin - 48 + u) &&& 3 = 0) ↔ u % 4 = 0
        rw [show (3 : ℕ) = 2 ^ 2 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; omega
    by_cases hdiv : u % s = 0
    · rw [ite_eq_left (hdiv_iff.mpr hdiv), ite_eq_left hdiv]
      have hc_eq : (if Nat.beq s 1 then u else if Nat.beq s 2 then Nat.shiftRight u 1 else Nat.shiftRight u 2) = u / s := by
        rcases hs with rfl | rfl | rfl
        · simp
        · simp only [show Nat.beq 2 1 = false from rfl, show Nat.beq 2 2 = true from rfl, Bool.false_eq_true, ↓reduceIte]
          change u >>> 1 = u / 2; rw [Nat.shiftRight_eq_div_pow]
        · simp only [show Nat.beq 4 1 = false from rfl, show Nat.beq 4 2 = false from rfl, Bool.false_eq_true, ↓reduceIte]
          change u >>> 2 = u / 4; rw [Nat.shiftRight_eq_div_pow]
      have hpos_eq : k * off + s * (winOff + u / s) = jMin - 48 + u := by
        rw [mul_add, ← add_assoc, halign, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)]
      rw [hc_eq, hpos_eq, getLaneW_eq_lane]
      have hrm := ramp_odd_jMin_eq k (jMin - 48 + u) hk8 (by omega)
      dsimp only at hrm
      rw [hrm]
      have hx_sub : 2049 * k ≤ (jMin - 48 + u) * 65536 := by have : 1000 ≤ jMin - 48 := (by decide); omega
      have hx_eq : ((((jMin - 48 + u) <<< 16) - 2049 * k : ℕ) : ℝ) =
          65536 * (((jMin - 48 + u : ℕ) : ℝ) - deltaK k) := by
        rw [Nat.shiftLeft_eq, show (2 ^ 16 : ℕ) = 65536 by norm_num, Nat.cast_sub hx_sub, Nat.cast_mul]
        unfold deltaK eps1; push_cast; ring
      have hfw : ((lane w (u / s) win : ℕ) : ℝ) / ((2 ^ (shK k - pSh) : ℕ) : ℝ) ≤ wK sm k (winOff + u / s) := by
        unfold wK
        have hle := hwin_le (u / s) (Nat.div_le_div_right (by omega))
        have hsh : shK k = pSh + (shK k - pSh) := by omega
        conv_rhs => rw [hsh, pow_add]
        rw [Nat.cast_mul, ← div_div, div_le_div_iff_of_pos_right (by positivity),
          le_div_iff₀ (by positivity)]
        exact_mod_cast hle
      rw [Nat.cast_mul, Nat.cast_mul, hx_eq]
      have hxnn : 0 ≤ (((jMin - 48 + u : ℕ) : ℝ) - deltaK k) := by
        have : 1000 ≤ jMin - 48 := by decide
        have : deltaK k ≤ 1 := by
          unfold deltaK eps1
          have hkR : (k : ℝ) ≤ 8 := by exact_mod_cast hk8
          linarith
        have : (1000 : ℝ) ≤ ((jMin - 48 + u : ℕ) : ℝ) := by exact_mod_cast (by omega : 1000 ≤ jMin - 48 + u)
        linarith
      have hprod_eq : ∀ r : ℝ,
          65536 * (((jMin - 48 + u : ℕ) : ℝ) - deltaK k) * r * (lane w (u / s) win : ℝ) /
          ((6 * 65536 * 65536 : ℝ) * ((2 ^ (shK k - pSh) : ℕ) : ℝ)) =
          (((jMin - 48 + u : ℕ) : ℝ) - deltaK k) * (r / (6 * 65536)) *
          ((lane w (u / s) win : ℝ) / ((2 ^ (shK k - pSh) : ℕ) : ℝ)) := fun r => by ring
      have hfl : T784G4.Stage2.FusionBridge.lane w (u / s) win = lane w (u / s) win := rfl
      rw [hfl, hprod_eq]
      exact mul_le_mul_of_nonneg_left hfw (mul_nonneg hxnn (div_nonneg (Nat.cast_nonneg _) (by positivity)))
    · have hbf : Nat.beq (Nat.land (jMin - 48 + u) (Nat.sub s 1)) 0 = false :=
        Bool.eq_false_iff.mpr fun h => hdiv (hdiv_iff.mp h)
      rw [hbf]; simp [hdiv]
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)

  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun u _ => winOff + u / s) ?_ ?_ ?_ ?_
  · intro u hu
    have hu1 := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
    have hu2 := (Finset.mem_filter.mp hu).2
    have hdiv_le : u / s ≤ 48 / s := Nat.div_le_div_right (by omega)
    have hpos_eq : k * off + s * (winOff + u / s) = jMin - 48 + u := by
      rw [mul_add, ← add_assoc, halign, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hu2)]
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
  · intro u1 hu1 u2 hu2 heq
    have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hu1).2)
    have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hu2).2)
    have hq : u1 / s = u2 / s := by omega
    rw [← h1, ← h2, hq]
  · intro j hj
    have hj2 := (Finset.mem_filter.mp hj).2
    have hjge : winOff ≤ j := by
      by_contra hlt
      have : s * j < s * winOff := Nat.mul_lt_mul_of_pos_left (by omega) hs_pos
      omega
    have hsj : s * (j - winOff) = k * off + s * j - (jMin - 48) := by
      rw [Nat.mul_sub_left_distrib]; omega
    refine ⟨s * (j - winOff), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.mul_mod_right s _⟩, ?_⟩
    rw [Nat.mul_div_right _ hs_pos]; omega
  · intro u _; rfl

end BaseRampSound
end T784G4.Stage2
namespace T784G4.Stage2
section BaseRampSoundB
open Finset T784G4.Spec T784G4.Stage2.MulCert T784.DeMoivreJensen
open T784G4.Const hiding word
open scoped BigOperators
theorem baseRamp48_even_ge (sm : SplitMap) (k s w pSh winOff win : ℕ)
    (hs : s = 1 ∨ s = 2 ∨ s = 4) (hsK : sK k = s) (hk8 : k ≤ 8) (hpSh : pSh ≤ shK k)
    (halign : k * off + s * winOff = jMin - 48)
    (hwin_ge : ∀ c ≤ 48 / s, fK sm k (winOff + c) ≤ lane w c win * 2 ^ pSh)
    (hnK_hi : winOff + 48 / s < nK k) :
    (cK k : ℝ) * ∑ j ∈ range (nK k),
        (if jMin - 48 ≤ k * off + s * j ∧ k * off + s * j ≤ jMin then
          (((k * off + s * j : ℕ) : ℝ) + deltaK k) *
            ramp ((jMin : ℝ) + deltaK k) (L : ℝ) ((k * off + s * j : ℕ) : ℝ) * wK sm k j
        else 0) ≤
      (baseRamp48 k (cK k) s w pSh (shK k) true win : ℝ) := by
  have hs_pos : 0 < s := by rcases hs with rfl | rfl | rfl <;> omega
  have hbase_div : (jMin - 48) % s = 0 := by
    have : (jMin - 48) % 4 = 0 := by decide
    rcases hs with rfl | rfl | rfl <;> omega
  unfold baseRamp48
  simp only [↓reduceIte]
  set S := baseRamp48.go s w true win (Nat.mul 2049 k) (Nat.sub jMin 48) 49 0
  set shEff := shK k - pSh + 32
  set den := 6 * (1 <<< shEff)
  have hden_pos : (0 : ℝ) < (den : ℝ) := by dsimp [den]; rw [Nat.one_shiftLeft]; positivity
  have hceil : ((cK k : ℝ) * (S : ℝ)) / (den : ℝ) ≤ (((cK k * S + (den - 1)) / den : ℕ) : ℝ) := by
    rw [div_le_iff₀ hden_pos]
    have hpos : 0 < den := by dsimp [den]; rw [Nat.one_shiftLeft]; positivity
    have hmod : (cK k * S + (den - 1)) / den * den + (cK k * S + (den - 1)) % den = cK k * S + (den - 1) := by
      simpa [mul_comm] using Nat.div_add_mod (cK k * S + (den - 1)) den
    have hlt := Nat.mod_lt (cK k * S + (den - 1)) hpos
    exact_mod_cast (by omega : cK k * S ≤ (cK k * S + (den - 1)) / den * den)
  change _ ≤ (((cK k * S + (den - 1)) / den : ℕ) : ℝ)
  refine le_trans ?_ hceil
  dsimp only [S]
  rw [baseRamp48_go_eq]
  simp only [↓reduceIte]
  have hden_eq : (den : ℝ) = (6 * 65536 * 65536 : ℝ) * ((2 ^ (shK k - pSh) : ℕ) : ℝ) := by
    dsimp [den, shEff]; rw [Nat.one_shiftLeft, pow_add]; push_cast; norm_num; ring
  rw [hden_eq, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h48 : 48 ≤ jMin := by decide
  have hbij : ∑ j ∈ range (nK k),
        (if jMin - 48 ≤ k * off + s * j ∧ k * off + s * j ≤ jMin then
          (((k * off + s * j : ℕ) : ℝ) + deltaK k) *
            ramp ((jMin : ℝ) + deltaK k) (L : ℝ) ((k * off + s * j : ℕ) : ℝ) * wK sm k j
        else 0) =
      ∑ u ∈ range 49,
        if u % s = 0 then
          (((k * off + s * (winOff + u / s) : ℕ) : ℝ) + deltaK k) *
            ramp ((jMin : ℝ) + deltaK k) (L : ℝ) ((k * off + s * (winOff + u / s) : ℕ) : ℝ) *
            wK sm k (winOff + u / s)
        else 0 := by
    symm; rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun u _ => winOff + u / s) ?_ ?_ ?_ ?_
    · intro u hu
      have hu1 := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      have hu2 := (Finset.mem_filter.mp hu).2
      have hdiv_le : u / s ≤ 48 / s := Nat.div_le_div_right (by omega)
      have hpos_eq : k * off + s * (winOff + u / s) = jMin - 48 + u := by
        rw [mul_add, ← add_assoc, halign, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hu2)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
    · intro u1 hu1 u2 hu2 heq
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hu1).2)
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hu2).2)
      have hq : u1 / s = u2 / s := by omega
      rw [← h1, ← h2, hq]
    · intro j hj
      have hj2 := (Finset.mem_filter.mp hj).2
      have hjge : winOff ≤ j := by
        by_contra hlt
        have : s * j < s * winOff := Nat.mul_lt_mul_of_pos_left (by omega) hs_pos
        omega
      have hsj : s * (j - winOff) = k * off + s * j - (jMin - 48) := by
        rw [Nat.mul_sub_left_distrib]; omega
      refine ⟨s * (j - winOff), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.mul_mod_right s _⟩, ?_⟩
      rw [Nat.mul_div_right _ hs_pos]; omega
    · intro u _; rfl
  rw [hbij, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun u hu => ?_
  have hu49 : u < 49 := Finset.mem_range.mp hu
  have hdiv_iff : Nat.beq (Nat.land (jMin - 48 + u) (Nat.sub s 1)) 0 = true ↔ u % s = 0 := by
    rw [Nat.beq_eq]
    rcases hs with rfl | rfl | rfl
    · change ((jMin - 48 + u) &&& 0 = 0) ↔ u % 1 = 0; simp [Nat.mod_one]
    · change ((jMin - 48 + u) &&& 1 = 0) ↔ u % 2 = 0
      rw [show (1 : ℕ) = 2 ^ 1 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; omega
    · change ((jMin - 48 + u) &&& 3 = 0) ↔ u % 4 = 0
      rw [show (3 : ℕ) = 2 ^ 2 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; omega
  by_cases hdiv : u % s = 0
  · rw [ite_eq_left (hdiv_iff.mpr hdiv), ite_eq_left hdiv]
    have hc_eq : (if Nat.beq s 1 then u else if Nat.beq s 2 then Nat.shiftRight u 1 else Nat.shiftRight u 2) = u / s := by
      rcases hs with rfl | rfl | rfl
      · simp
      · simp only [show Nat.beq 2 1 = false from rfl, show Nat.beq 2 2 = true from rfl, Bool.false_eq_true, ↓reduceIte]
        change u >>> 1 = u / 2; rw [Nat.shiftRight_eq_div_pow]
      · simp only [show Nat.beq 4 1 = false from rfl, show Nat.beq 4 2 = false from rfl, Bool.false_eq_true, ↓reduceIte]
        change u >>> 2 = u / 4; rw [Nat.shiftRight_eq_div_pow]
    have hpos_eq : k * off + s * (winOff + u / s) = jMin - 48 + u := by
      rw [mul_add, ← add_assoc, halign, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)]
    rw [hc_eq, hpos_eq, getLaneW_eq_lane]
    have hrm := ramp_even_jMin_eq k (jMin - 48 + u) hk8 (by omega)
    dsimp only at hrm; rw [hrm]
    have hx_eq : ((((jMin - 48 + u) <<< 16) + 2049 * k : ℕ) : ℝ) =
        65536 * (((jMin - 48 + u : ℕ) : ℝ) + deltaK k) := by
      rw [Nat.shiftLeft_eq, show (2 ^ 16 : ℕ) = 65536 by norm_num, Nat.cast_add, Nat.cast_mul]
      unfold deltaK eps1; push_cast; ring
    have hfw : wK sm k (winOff + u / s) ≤ ((lane w (u / s) win : ℕ) : ℝ) / ((2 ^ (shK k - pSh) : ℕ) : ℝ) := by
      unfold wK
      have hle := hwin_ge (u / s) (Nat.div_le_div_right (by omega))
      have hsh : shK k = pSh + (shK k - pSh) := by omega
      conv_lhs => rw [hsh, pow_add]
      rw [Nat.cast_mul, ← div_div, div_le_div_iff_of_pos_right (by positivity),
        div_le_iff₀ (by positivity)]
      exact_mod_cast hle
    rw [Nat.cast_mul, Nat.cast_mul, hx_eq]
    have hxnn : 0 ≤ (((jMin - 48 + u : ℕ) : ℝ) + deltaK k) := by unfold deltaK eps1; positivity
    have hprod_eq : ∀ r : ℝ,
        65536 * (((jMin - 48 + u : ℕ) : ℝ) + deltaK k) * r * (lane w (u / s) win : ℝ) /
        ((6 * 65536 * 65536 : ℝ) * ((2 ^ (shK k - pSh) : ℕ) : ℝ)) =
        (((jMin - 48 + u : ℕ) : ℝ) + deltaK k) * (r / (6 * 65536)) *
        ((lane w (u / s) win : ℝ) / ((2 ^ (shK k - pSh) : ℕ) : ℝ)) := fun r => by ring
    have hfl : T784G4.Stage2.FusionBridge.lane w (u / s) win = lane w (u / s) win := rfl
    rw [hfl, hprod_eq]
    exact mul_le_mul_of_nonneg_left hfw (mul_nonneg hxnn (div_nonneg (Nat.cast_nonneg _) (by positivity)))
  · have hbf : Nat.beq (Nat.land (jMin - 48 + u) (Nat.sub s 1)) 0 = false :=
      Bool.eq_false_iff.mpr fun h => hdiv (hdiv_iff.mp h)
    rw [hbf]; simp [hdiv]

end BaseRampSoundB
end T784G4.Stage2
namespace T784G4.Stage2
section FusionSoundB
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem readFineAt_lt (s w idxBase pos win : ℕ) :
    readFineAt s w idxBase pos win < 2 ^ w := by
  unfold readFineAt
  split_ifs <;> first
    | exact Nat.two_pow_pos w
    | (dsimp only; rw [getLaneW_eq_lane]; exact Nat.mod_lt _ (Nat.two_pow_pos w))

end FusionSoundB
end T784G4.Stage2
namespace T784G4.Stage2
section PenDomA
open Finset T784G4.Spec T784G4.Stage2.FusionBridge
open T784G4.Const hiding word
open scoped BigOperators
theorem readFineAt_of_div (s w idxBase pos win : ℕ)
    (hs : s = 1 ∨ s = 2 ∨ s = 4) (hdiv : pos % s = 0) (hge : idxBase ≤ pos) :
    readFineAt s w idxBase pos win = lane w ((pos - idxBase) / s) win := by
  unfold readFineAt
  have hland : Nat.land pos (Nat.sub s 1) = 0 := by
    rcases hs with rfl | rfl | rfl
    · change pos &&& 0 = 0; simp
    · change pos &&& 1 = 0; rw [show (1 : ℕ) = 2 ^ 1 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; omega
    · change pos &&& 3 = 0; rw [show (3 : ℕ) = 2 ^ 2 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; omega
  have hblt : Nat.blt pos idxBase = false := by
    rw [Bool.eq_false_iff]; intro h; rw [Nat.blt_eq] at h; exact Nat.not_lt_of_ge hge h
  rw [hland, show Nat.beq 0 0 = true from rfl, hblt]
  simp only [↓reduceIte, Bool.false_eq_true]
  rcases hs with rfl | rfl | rfl
  · simp [getLaneW_eq_lane]
  · simp only [show Nat.beq 2 1 = false from rfl, show Nat.beq 2 2 = true from rfl, Bool.false_eq_true, ↓reduceIte]
    change getLaneW w ((pos - idxBase) >>> 1) win = _
    rw [Nat.shiftRight_eq_div_pow, getLaneW_eq_lane]
  · simp only [show Nat.beq 4 1 = false from rfl, show Nat.beq 4 2 = false from rfl, Bool.false_eq_true, ↓reduceIte]
    change getLaneW w ((pos - idxBase) >>> 2) win = _
    rw [Nat.shiftRight_eq_div_pow, getLaneW_eq_lane]

end PenDomA
end T784G4.Stage2
namespace T784G4.Stage2
open Finset T784G4.Const T784G4.Spec
section BandFastA
open T784G4.Const
open T784G4.Stage2.MulCert
open T784G4.Stage2.HatCoarsen
def certAdd2Clean3 (cm : S2CertMask) (A B : ℕ) : Bool × ℕ :=
  let ok2 := Nat.beq (Nat.land B cm.topM) 0
  let B2 := Nat.shiftLeft B 1
  let r := certAddClean3 cm A B2
  (ok2 && r.1, r.2)

def certAdd2Mask3 (cm : S2CertMask) (A B : ℕ) : Bool × ℕ :=
  certAdd2Clean3 cm (Nat.land A cm.maskM) (Nat.land B cm.maskM)

def certAdd2MaskR3 (cm : S2CertMask) (A B : ℕ) : Bool × ℕ :=
  certAdd2Clean3 cm A (Nat.land B cm.maskM)

def certAdd2D4 (cm : S2CertMask) (A dA B dB : ℕ) : Bool × ℕ × ℕ :=
  let r := certAdd2Clean3 cm A B
  (r.1, r.2, Nat.add dA (Nat.shiftLeft dB 1))

end BandFastA
end T784G4.Stage2

end
