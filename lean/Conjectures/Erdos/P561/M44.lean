import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M14
import Conjectures.Erdos.P561.M15
import Conjectures.Erdos.P561.M43
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod280
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma div2_le' {a b : ℕ} (h : 2 * a ≤ 2 * b) : a ≤ b := by omega
private lemma div4_le' {a b : ℕ} (h : 4 * a ≤ 4 * b) : a ≤ b := by omega
private lemma u1_caseB_subcase_B3c
    {D w_star r ax s' t U_card nu tau1 eH2 S_card cD_A : ℕ}
    {F : Finset (List ℕ × List ℕ)} {b_x : List ℕ} {C_T : Finset ℕ} {Us' : ℕ → ℕ}
    (hD : 4 ≤ D) (hrU : 1 ≤ r + U_card) (hs' : 1 ≤ s') (hbt_ge2 : 2 ≤ t)
    (hax_pos : 1 ≤ ax) (hax_le : ax ≤ w_star)
    (hUs3 : Us' 3 = U_card) (hUsD : Us' D = 0)
    (hCT_sub : C_T ⊆ Finset.Icc 3 D) (h3_in_CT : 3 ∈ C_T)
    (hCT_gt : ∀ h ∈ C_T, w_star + r < ax + countGe b_x h - 1)
    (hWh_out : ∀ h ∈ Finset.Icc 3 D \ C_T, layerW F h ≤ (w_star + r) + Us' h)
    (hWh_in : ∀ h ∈ C_T, layerW F h ≤ ax + countGe b_x h - 1)
    (hcbx_le2 : ∀ h, 2 ≤ h → countGe b_x h ≤ (w_star + r + s' - ax) + 1)
    (hW1 : layerW F 1 ≤ (w_star + r + s') + t - 1)
    (hW2_tau : layerW F 2 ≤ (w_star + r) + U_card + tau1)
    (hs'_le_Utau : s' ≤ U_card + tau1)
    (htau_le_nu : tau1 ≤ nu)
    (hH2_nt : nu + tau1 ≤ eH2)
    (hstar_exp : 2 * (w_star - ax) + 3 * s' + 2 * r + 2 * t + (∑ h ∈ Finset.Icc 3 D, countGe b_x h) ≤
      w_star + 1 + U_card + nu)
    (hS_bound : 5 * S_card ≤ 4 * w_star + 3)
    (hS_mid : ¬ S_card ≤ ax - 1)
    (hcD_pos : 1 ≤ countGe b_x D)
    (hWD_bx : layerW F D ≤ ax + countGe b_x D - 1)
    (hcD_le_rA : countGe b_x D ≤ r + cD_A)
    (hA_part : 2 * cD_A ≤ 4 * w_star + 3 - 5 * (ax - 1)) :
    layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) ≤
      D * (w_star + r) + 2 * U_card + (∑ h ∈ Finset.Icc 3 D, Us' h) + eH2 := by
  set Δ := w_star + r
  have hΔ_def : Δ = w_star + r := rfl
  set g := w_star - ax
  have hax_g : ax + g = w_star := Nat.add_sub_of_le hax_le
  have hax1 : (ax - 1) + 1 = ax := Nat.sub_add_cancel hax_pos
  have ht1 : (t - 1) + 1 = t := Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 2) hbt_ge2)
  have hsum_3D_split : ∑ h ∈ Finset.Icc 3 D, layerW F h =
      (∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D := by
    have hsp : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by ext x; simp; omega
    rw [hsp, Finset.sum_insert (by simp; omega), add_comm]
  have hsum_Us_split : ∑ h ∈ Finset.Icc 3 D, Us' h = ∑ h ∈ Finset.Icc 3 (D - 1), Us' h := by
    have hsp : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by ext x; simp; omega
    rw [hsp, Finset.sum_insert (by simp; omega), hUsD, zero_add]
  have hD_mul3 : D * Δ = 3 * Δ + (D - 3) * Δ := by
    have hD3 : 3 + (D - 3) = D := by omega
    calc D * Δ = (3 + (D - 3)) * Δ := by rw [hD3]
      _ = 3 * Δ + (D - 3) * Δ := Nat.add_mul ..
  have hD_mul2 : D * Δ = 2 * Δ + (D - 2) * Δ := by
    have hD2 : 2 + (D - 2) = D := by omega
    calc D * Δ = (2 + (D - 2)) * Δ := by rw [hD2]
      _ = 2 * Δ + (D - 2) * Δ := Nat.add_mul ..
  set C_T' := C_T.erase D
  have h3_in_CT' : 3 ∈ C_T' := Finset.mem_erase.mpr ⟨by omega, h3_in_CT⟩
  have hCT'_sub : C_T' ⊆ Finset.Icc 3 (D - 1) := fun h hh => by
    have h1 := hCT_sub (Finset.mem_of_mem_erase hh)
    have hne := Finset.ne_of_mem_erase hh
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, by have := (Finset.mem_Icc.mp h1).2; omega⟩
  have hCT'_le : C_T'.card ≤ D - 3 := by
    have := Finset.card_le_card hCT'_sub; rw [Nat.card_Icc] at this; omega
  have hmul_sub' : ((D - 3) - C_T'.card) * Δ + C_T'.card * Δ = (D - 3) * Δ := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hCT'_le]
  have hUs_split' : (∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h) + ∑ h ∈ C_T', Us' h =
      ∑ h ∈ Finset.Icc 3 (D - 1), Us' h := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hCT'_sub]
  have hUs_CT'_ge : U_card ≤ ∑ h ∈ C_T', Us' h := by
    rw [← hUs3]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) h3_in_CT'
  have hsum_3Dm1_part : ∑ h ∈ Finset.Icc 3 (D - 1), layerW F h ≤
      ((D - 3) - C_T'.card) * Δ + (∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h) + ∑ h ∈ C_T', layerW F h := by
    have hunion : (Finset.Icc 3 (D - 1) \ C_T') ∪ C_T' = Finset.Icc 3 (D - 1) := Finset.sdiff_union_of_subset hCT'_sub
    conv_lhs => rw [← hunion, Finset.sum_union Finset.sdiff_disjoint]
    have h1 : ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', layerW F h ≤
        ((D - 3) - C_T'.card) * Δ + ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h := by
      have hle : ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', layerW F h ≤
          ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', (Δ + Us' h) :=
        Finset.sum_le_sum (fun h hh => by
          have hI : h ∈ Finset.Icc 3 D := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).1,
            le_trans (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2 (by omega)⟩
          have hnotC : h ∉ C_T := fun hC => (Finset.mem_sdiff.mp hh).2 (Finset.mem_erase.mpr ⟨by
            have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2; omega, hC⟩)
          exact hWh_out h (Finset.mem_sdiff.mpr ⟨hI, hnotC⟩))
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hCT'_sub, Nat.card_Icc] at hle
      have hc : D - 1 + 1 - 3 = D - 3 := by omega
      rwa [hc] at hle
    exact Nat.add_le_add_right h1 _
  have hw_le_5g : w_star ≤ 5 * g + 3 := by linarith only [hS_bound, hax_g, hS_mid, hax1]
  have h2cD_le : 2 * countGe b_x D + w_star ≤ 2 * r + 5 * g + 8 := by
    have h5m_lt : 5 * (ax - 1) ≤ 4 * w_star + 3 := by linarith only [hS_bound, hS_mid]
    have h1 : 4 * w_star + 3 - 5 * (ax - 1) + 5 * (ax - 1) = 4 * w_star + 3 := Nat.sub_add_cancel h5m_lt
    linarith only [hcD_le_rA, hA_part, h1, hax_g, hax1]
  have h2WD : 2 * layerW F D + w_star ≤ 2 * Δ + 3 * g + 6 := by
    have hWD1 : layerW F D + 1 ≤ ax + countGe b_x D := by
      have hpos : 1 ≤ ax + countGe b_x D := Nat.le_add_right_of_le hax_pos
      have := Nat.sub_add_cancel hpos
      linarith only [hWD_bx, this]
    linarith only [hWD1, h2cD_le, hax_g, hΔ_def]
  have hW1_le : layerW F 1 ≤ Δ + s' + (t - 1) := by
    have h1 : 1 ≤ (w_star + r + s') + t := by linarith only [hbt_ge2]
    have h2 := Nat.sub_add_cancel h1
    linarith only [hW1, h2, ht1, hΔ_def]
  by_cases hk3 : 3 ≤ C_T.card
  · have hCT_le : C_T.card ≤ D - 2 := by
      have := Finset.card_le_card hCT_sub; rw [Nat.card_Icc] at this; omega
    have hmul_sub2 : ((D - 2) - C_T.card) * Δ + C_T.card * Δ = (D - 2) * Δ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hCT_le]
    have hUs_split2 : (∑ h ∈ Finset.Icc 3 D \ C_T, Us' h) + ∑ h ∈ C_T, Us' h =
        ∑ h ∈ Finset.Icc 3 D, Us' h := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hCT_sub]
    have hsum_3D_part : ∑ h ∈ Finset.Icc 3 D, layerW F h ≤
        ((D - 2) - C_T.card) * Δ + (∑ h ∈ Finset.Icc 3 D \ C_T, Us' h) + ∑ h ∈ C_T, layerW F h := by
      have hunion : (Finset.Icc 3 D \ C_T) ∪ C_T = Finset.Icc 3 D := Finset.sdiff_union_of_subset hCT_sub
      conv_lhs => rw [← hunion, Finset.sum_union Finset.sdiff_disjoint]
      have h1 : ∑ h ∈ Finset.Icc 3 D \ C_T, layerW F h ≤
          ((D - 2) - C_T.card) * Δ + ∑ h ∈ Finset.Icc 3 D \ C_T, Us' h := by
        have hle : ∑ h ∈ Finset.Icc 3 D \ C_T, layerW F h ≤
            ∑ h ∈ Finset.Icc 3 D \ C_T, (Δ + Us' h) :=
          Finset.sum_le_sum (fun h hh => hWh_out h hh)
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
            Finset.inter_eq_left.mpr hCT_sub, Nat.card_Icc] at hle
        have hc : D + 1 - 3 = D - 2 := by omega
        rwa [hc] at hle
      exact Nat.add_le_add_right h1 _
    have hstar_all : (∑ h ∈ C_T, layerW F h) + C_T.card * (g + r + 1) + 2 * g + 3 * s' + 2 * r + 2 * t ≤
        C_T.card * Δ + w_star + 1 + U_card + nu := by
      have hsub_sum : ∑ h ∈ C_T, countGe b_x h ≤ ∑ h ∈ Finset.Icc 3 D, countGe b_x h :=
        Finset.sum_le_sum_of_subset hCT_sub
      have hpt : ∀ h ∈ C_T, layerW F h + (g + r + 1) ≤ Δ + countGe b_x h := fun h hh => by
        have h1 := hWh_in h hh
        have hpos : 1 ≤ ax + countGe b_x h := Nat.le_add_right_of_le hax_pos
        have h2 := Nat.sub_add_cancel hpos
        linarith only [h1, h2, hax_g, hΔ_def]
      have hs := Finset.sum_le_sum hpt
      have hsL : ∑ h ∈ C_T, (layerW F h + (g + r + 1)) = (∑ h ∈ C_T, layerW F h) + C_T.card * (g + r + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have hsR : ∑ h ∈ C_T, (Δ + countGe b_x h) = C_T.card * Δ + ∑ h ∈ C_T, countGe b_x h := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      rw [hsL, hsR] at hs
      linarith only [hs, hsub_sum, hstar_exp]
    have h3gr : 3 * (g + r + 1) ≤ C_T.card * (g + r + 1) := Nat.mul_le_mul_right _ hk3
    have hUs_CT_nn : 0 ≤ ∑ h ∈ C_T, Us' h := Nat.zero_le _
    rw [hD_mul2, ← hmul_sub2, ← hUs_split2]
    linarith only [hW1_le, hW2_tau, hsum_3D_part, hstar_all, h3gr, hw_le_5g, hH2_nt, ht1, hs', hbt_ge2, hUs_CT_nn]
  ·
    have hW1_2 : 2 * layerW F 1 ≤ 2 * Δ + 2 * s' + 2 * (t - 1) := by linarith only [hW1_le]
    have hW2_2 : 2 * layerW F 2 ≤ 2 * Δ + 2 * U_card + 2 * tau1 := by linarith only [hW2_tau]
    have hs'_le_Unu : s' ≤ U_card + nu := le_trans hs'_le_Utau (Nat.add_le_add_left htau_le_nu _)
    have h2e : 2 * nu + 2 * tau1 ≤ 2 * eH2 := by linarith only [hH2_nt]
    have hCT'_s' : ∑ h ∈ C_T', layerW F h ≤ C_T'.card * Δ + C_T'.card * s' := by
      calc ∑ h ∈ C_T', layerW F h
          ≤ ∑ _h ∈ C_T', (Δ + s') := Finset.sum_le_sum (fun h hh => by
            have h1 := hWh_in h (Finset.mem_of_mem_erase hh)
            have h2 := hcbx_le2 h (le_trans (by decide : 2 ≤ 3) (Finset.mem_Icc.mp (hCT_sub (Finset.mem_of_mem_erase hh))).1)
            have hpos1 : 1 ≤ ax + countGe b_x h := Nat.le_add_right_of_le hax_pos
            have hsub1 := Nat.sub_add_cancel hpos1
            have hsub2 : ax ≤ Δ + s' := by linarith only [hax_le, hΔ_def]
            have hsub3 := Nat.sub_add_cancel hsub2
            linarith only [h1, h2, hsub1, hsub3])
        _ = C_T'.card * (Δ + s') := by rw [Finset.sum_const, smul_eq_mul]
        _ = C_T'.card * Δ + C_T'.card * s' := Nat.mul_add ..
    rw [hsum_3D_split, hsum_Us_split, hD_mul3, ← hmul_sub', ← hUs_split']
    by_cases hD_in : D ∈ C_T
    · have hCT'1 : C_T'.card = 1 := by
        have h1 : C_T'.card + 1 = C_T.card := by
          have := Finset.card_erase_add_one hD_in; simpa [C_T'] using this
        have h2 : 1 ≤ C_T'.card := Finset.card_pos.mpr ⟨3, h3_in_CT'⟩
        omega
      have hcb3 : g + r + 2 ≤ countGe b_x 3 := by
        have h1 := hCT_gt 3 h3_in_CT
        have hpos : 1 ≤ ax + countGe b_x 3 := Nat.le_add_right_of_le hax_pos
        have h2 := Nat.sub_add_cancel hpos
        linarith only [h1, h2, hax_g, hΔ_def]
      have hcbD : g + r + 2 ≤ countGe b_x D := by
        have h1 := hCT_gt D hD_in
        have hpos : 1 ≤ ax + countGe b_x D := Nat.le_add_right_of_le hax_pos
        have h2 := Nat.sub_add_cancel hpos
        linarith only [h1, h2, hax_g, hΔ_def]
      have hsum_3D_ge : countGe b_x 3 + countGe b_x D ≤ ∑ h ∈ Finset.Icc 3 D, countGe b_x h := by
        have hsub2 : ({3, D} : Finset ℕ) ⊆ Finset.Icc 3 D := fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | h2
          · exact hCT_sub h3_in_CT
          · rw [Finset.mem_singleton.mp h2]; exact hCT_sub hD_in
        have h1 := Finset.sum_le_sum_of_subset (f := fun h => countGe b_x h) hsub2
        rwa [Finset.sum_pair (by omega : (3 : ℕ) ≠ D)] at h1
      have h4g_star : 4 * g + 3 * s' + 4 * r + 2 * t + 3 ≤ w_star + U_card + nu := by
        linarith only [hstar_exp, hcb3, hcbD, hsum_3D_ge]
      have h1s' : C_T'.card * s' = s' := by rw [hCT'1, one_mul]
      have h2goal : 2 * (layerW F 1 + layerW F 2 + ((∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D)) ≤
          2 * (3 * Δ + (((D - 3) - C_T'.card) * Δ + C_T'.card * Δ) + 2 * U_card +
            ((∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h) + ∑ h ∈ C_T', Us' h) + eH2) := by
        linarith only [hW1_2, hW2_2, hsum_3Dm1_part, hCT'_s', h1s', hUs_CT'_ge,
          h2WD, h4g_star, h2e, hs'_le_Unu, ht1, hrU]
      exact div2_le' h2goal
    · have hD_not_CT' : D ∉ C_T' := Finset.notMem_erase D C_T
      have hsum_plus_D : (∑ h ∈ C_T', countGe b_x h) + countGe b_x D ≤ ∑ h ∈ Finset.Icc 3 D, countGe b_x h := by
        have hsub : insert D C_T' ⊆ Finset.Icc 3 D := Finset.insert_subset
          (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) (Finset.Subset.trans (Finset.erase_subset D C_T) hCT_sub)
        have h1 := Finset.sum_le_sum_of_subset (f := fun h => countGe b_x h) hsub
        rw [Finset.sum_insert hD_not_CT', add_comm] at h1; exact h1
      by_cases hCT'1 : C_T'.card = 1
      · have hcb3 : g + r + 2 ≤ countGe b_x 3 := by
          have h1 := hCT_gt 3 h3_in_CT
          have hpos : 1 ≤ ax + countGe b_x 3 := Nat.le_add_right_of_le hax_pos
          have h2 := Nat.sub_add_cancel hpos
          linarith only [h1, h2, hax_g, hΔ_def]
        have hsum_3 : countGe b_x 3 ≤ ∑ h ∈ C_T', countGe b_x h :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) h3_in_CT'
        have h3g_star : 3 * g + 3 * s' + 3 * r + 2 * t + 2 ≤ w_star + U_card + nu := by
          linarith only [hstar_exp, hcb3, hsum_3, hsum_plus_D, hcD_pos]
        have h1s' : C_T'.card * s' = s' := by rw [hCT'1, one_mul]
        have h2goal : 2 * (layerW F 1 + layerW F 2 + ((∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D)) ≤
            2 * (3 * Δ + (((D - 3) - C_T'.card) * Δ + C_T'.card * Δ) + 2 * U_card +
              ((∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h) + ∑ h ∈ C_T', Us' h) + eH2) := by
          linarith only [hW1_2, hW2_2, hsum_3Dm1_part, hCT'_s', h1s', hUs_CT'_ge,
            h2WD, h3g_star, h2e, hs'_le_Unu, ht1, hrU]
        exact div2_le' h2goal
      · have hCT'2 : C_T'.card = 2 := by
          have h1 : C_T'.card ≤ C_T.card := Finset.card_le_card (Finset.erase_subset D C_T)
          have h2 : 1 ≤ C_T'.card := Finset.card_pos.mpr ⟨3, h3_in_CT'⟩
          omega
        have hstar_CT'2 : (∑ h ∈ C_T', layerW F h) + 4 * g + 4 * r + 3 + 3 * s' + 2 * t ≤
            C_T'.card * Δ + w_star + 1 + U_card + nu := by
          have hpt : ∀ h ∈ C_T', layerW F h + (g + r + 1) ≤ Δ + countGe b_x h := fun h hh => by
            have h1 := hWh_in h (Finset.mem_of_mem_erase hh)
            have hpos : 1 ≤ ax + countGe b_x h := Nat.le_add_right_of_le hax_pos
            have h2 := Nat.sub_add_cancel hpos
            linarith only [h1, h2, hax_g, hΔ_def]
          have hs := Finset.sum_le_sum hpt
          have hsL : ∑ h ∈ C_T', (layerW F h + (g + r + 1)) = (∑ h ∈ C_T', layerW F h) + C_T'.card * (g + r + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
          have hsR : ∑ h ∈ C_T', (Δ + countGe b_x h) = C_T'.card * Δ + ∑ h ∈ C_T', countGe b_x h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
          have h2gr : C_T'.card * (g + r + 1) = 2 * g + 2 * r + 2 := by rw [hCT'2]; ring
          rw [hsL, hsR, h2gr] at hs
          linarith only [hs, hsum_plus_D, hstar_exp, hcD_pos]
        have h2s' : C_T'.card * s' = 2 * s' := by rw [hCT'2]
        have h2goal : 2 * (layerW F 1 + layerW F 2 + ((∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D)) ≤
            2 * (3 * Δ + (((D - 3) - C_T'.card) * Δ + C_T'.card * Δ) + 2 * U_card +
              ((∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h) + ∑ h ∈ C_T', Us' h) + eH2) := by
          linarith only [hW1_2, hW2_2, hsum_3Dm1_part, hCT'_s', h2s', hstar_CT'2, hUs_CT'_ge,
            h2WD, h2e, hs'_le_Unu, ht1, hrU]
        exact div2_le' h2goal
private lemma u1_caseB_nonempty_arith
    {D w_star r ax s' t U_card nu tau1 eH2 S_card cD_A : ℕ}
    {F : Finset (List ℕ × List ℕ)} {a_top b_x : List ℕ} {C_T : Finset ℕ} {Us' : ℕ → ℕ}
    (hD : 4 ≤ D) (hrU : 1 ≤ r + U_card) (hs' : 1 ≤ s') (hbt_ge2 : 2 ≤ t)
    (hax_pos : 1 ≤ ax) (hax_le : ax ≤ w_star)
    (hUs3 : Us' 3 = U_card) (hUsD : Us' D = 0)
    (hCT_sub : C_T ⊆ Finset.Icc 3 D) (h3_in_CT : 3 ∈ C_T)
    (hCT_gt : ∀ h ∈ C_T, w_star + r < ax + countGe b_x h - 1)
    (hWh_out : ∀ h ∈ Finset.Icc 3 D \ C_T, layerW F h ≤ (w_star + r) + Us' h)
    (hWh_in : ∀ h ∈ C_T, layerW F h ≤ ax + countGe b_x h - 1)
    (he_ub : ∀ h ∈ Finset.Icc 3 D, countGe b_x h ≤ r + Us' h + 2 * (w_star - ax + 1))
    (hcbx_le2 : ∀ h, 2 ≤ h → countGe b_x h ≤ (w_star + r + s' - ax) + 1)
    (hW1 : layerW F 1 ≤ (w_star + r + s') + t - 1)
    (hW2_tau : layerW F 2 ≤ (w_star + r) + U_card + tau1)
    (hWD_char : layerW F D ≤ max (max t (countGe a_top 3))
      (if countGe b_x D = 0 then 0 else ax + countGe b_x D - 1))
    (hs'_le_Utau : s' ≤ U_card + tau1)
    (htau_le_nu : tau1 ≤ nu)
    (hH2_nt : nu + tau1 ≤ eH2)
    (hc3_a : 2 * (w_star + r + s') + 2 * countGe a_top 3 ≤ (2 * w_star + 1) + 4 * r + 4 * U_card + eH2)
    (hc3_le_s : countGe a_top 3 ≤ w_star + r + s')
    (hstar_exp : 2 * (w_star - ax) + 3 * s' + 2 * r + 2 * t + (∑ h ∈ Finset.Icc 3 D, countGe b_x h) ≤
      w_star + 1 + U_card + nu)
    (hS_bound : 5 * S_card ≤ 4 * w_star + 3)
    (hcD_S_full : S_card + r ≤ ax - 1 → countGe b_x D = 0)
    (hcD_S_mid : S_card ≤ ax - 1 → ax - 1 < S_card + r → countGe b_x D ≤ r - (ax - 1 - S_card))
    (hcD_le_rA : countGe b_x D ≤ r + cD_A)
    (hA_part : 2 * cD_A ≤ 4 * w_star + 3 - 5 * (ax - 1)) :
    layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) ≤
      D * (w_star + r) + 2 * U_card + (∑ h ∈ Finset.Icc 3 D, Us' h) + eH2 := by
  set Δ := w_star + r
  have hΔ_def : Δ = w_star + r := rfl
  set g := w_star - ax
  have hax_g : ax + g = w_star := Nat.add_sub_of_le hax_le
  have hsum_3D_split : ∑ h ∈ Finset.Icc 3 D, layerW F h =
      (∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D := by
    have hsp : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by ext x; simp; omega
    rw [hsp, Finset.sum_insert (by simp; omega), add_comm]
  have hsum_Us_split : ∑ h ∈ Finset.Icc 3 D, Us' h = ∑ h ∈ Finset.Icc 3 (D - 1), Us' h := by
    have hsp : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by ext x; simp; omega
    rw [hsp, Finset.sum_insert (by simp; omega), hUsD, zero_add]
  have hD_mul3 : D * Δ = 3 * Δ + (D - 3) * Δ := by
    have hD3 : 3 + (D - 3) = D := by omega
    calc D * Δ = (3 + (D - 3)) * Δ := by rw [hD3]
      _ = 3 * Δ + (D - 3) * Δ := Nat.add_mul ..
  set C_T' := C_T.erase D
  have h3_in_CT' : 3 ∈ C_T' := Finset.mem_erase.mpr ⟨by omega, h3_in_CT⟩
  have hCT'_sub : C_T' ⊆ Finset.Icc 3 (D - 1) := fun h hh => by
    have h1 := hCT_sub (Finset.mem_of_mem_erase hh)
    have hne := Finset.ne_of_mem_erase hh
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, by have := (Finset.mem_Icc.mp h1).2; omega⟩
  have hCT'_le : C_T'.card ≤ D - 3 := by
    have := Finset.card_le_card hCT'_sub; rw [Nat.card_Icc] at this; omega
  have hmul_sub' : ((D - 3) - C_T'.card) * Δ + C_T'.card * Δ = (D - 3) * Δ := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hCT'_le]
  have hUs_split' : (∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h) + ∑ h ∈ C_T', Us' h =
      ∑ h ∈ Finset.Icc 3 (D - 1), Us' h := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hCT'_sub]
  have hUs_CT'_ge : U_card ≤ ∑ h ∈ C_T', Us' h := by
    rw [← hUs3]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) h3_in_CT'
  have hsum_3Dm1_part : ∑ h ∈ Finset.Icc 3 (D - 1), layerW F h ≤
      ((D - 3) - C_T'.card) * Δ + (∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h) + ∑ h ∈ C_T', layerW F h := by
    have hunion : (Finset.Icc 3 (D - 1) \ C_T') ∪ C_T' = Finset.Icc 3 (D - 1) := Finset.sdiff_union_of_subset hCT'_sub
    conv_lhs => rw [← hunion, Finset.sum_union Finset.sdiff_disjoint]
    have h1 : ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', layerW F h ≤
        ((D - 3) - C_T'.card) * Δ + ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', Us' h := by
      have hle : ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', layerW F h ≤
          ∑ h ∈ Finset.Icc 3 (D - 1) \ C_T', (Δ + Us' h) :=
        Finset.sum_le_sum (fun h hh => by
          have hI : h ∈ Finset.Icc 3 D := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).1,
            le_trans (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2 (by omega)⟩
          have hnotC : h ∉ C_T := fun hC => (Finset.mem_sdiff.mp hh).2 (Finset.mem_erase.mpr ⟨by
            have := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2; omega, hC⟩)
          exact hWh_out h (Finset.mem_sdiff.mpr ⟨hI, hnotC⟩))
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hCT'_sub, Nat.card_Icc] at hle
      have hc : D - 1 + 1 - 3 = D - 3 := by omega
      rwa [hc] at hle
    exact Nat.add_le_add_right h1 _
  have hhe_CT' : ∑ h ∈ C_T', layerW F h ≤ C_T'.card * Δ + (∑ h ∈ C_T', Us' h) + C_T'.card * (g + 1) := by
    have hpt : ∀ h ∈ C_T', layerW F h ≤ Δ + Us' h + (g + 1) := fun h hh => by
      have h1 := hWh_in h (Finset.mem_of_mem_erase hh)
      have h2 := he_ub h (hCT_sub (Finset.mem_of_mem_erase hh))
      omega
    have hs := Finset.sum_le_sum hpt
    have hsR : ∑ h ∈ C_T', (Δ + Us' h + (g + 1)) = C_T'.card * Δ + (∑ h ∈ C_T', Us' h) + C_T'.card * (g + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          smul_eq_mul, smul_eq_mul]
    rwa [hsR] at hs
  have hstar_CT' : (∑ h ∈ C_T', layerW F h) + C_T'.card * (g + r + 1) + 2 * g + 3 * s' + 2 * r + 2 * t ≤
      C_T'.card * Δ + w_star + 1 + U_card + nu := by
    have hsub_sum : ∑ h ∈ C_T', countGe b_x h ≤ ∑ h ∈ Finset.Icc 3 D, countGe b_x h :=
      Finset.sum_le_sum_of_subset (Finset.Subset.trans (Finset.erase_subset D C_T) hCT_sub)
    have hpt : ∀ h ∈ C_T', layerW F h + (g + r + 1) ≤ Δ + countGe b_x h := fun h hh => by
      have h1 := hWh_in h (Finset.mem_of_mem_erase hh); omega
    have hs := Finset.sum_le_sum hpt
    have hsL : ∑ h ∈ C_T', (layerW F h + (g + r + 1)) = (∑ h ∈ C_T', layerW F h) + C_T'.card * (g + r + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsR : ∑ h ∈ C_T', (Δ + countGe b_x h) = C_T'.card * Δ + ∑ h ∈ C_T', countGe b_x h := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    rw [hsL, hsR] at hs
    linarith only [hs, hsub_sum, hstar_exp]
  have hsum_3Dm1_2x : 2 * (∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + (∑ h ∈ C_T', Us' h) +
      2 * g + 3 * s' + 2 * r + 2 * t ≤
      2 * ((D - 3) * Δ) + 2 * (∑ h ∈ Finset.Icc 3 (D - 1), Us' h) + w_star + 1 + U_card + nu := by
    have hmul_gr : C_T'.card * (g + 1) ≤ C_T'.card * (g + r + 1) := Nat.mul_le_mul_left _ (by omega)
    linarith only [hsum_3Dm1_part, hmul_sub', hUs_split', hhe_CT', hstar_CT', hmul_gr]
  have hWD_cases : layerW F D ≤ t ∨ layerW F D ≤ countGe a_top 3 ∨
      (1 ≤ countGe b_x D ∧ layerW F D ≤ ax + countGe b_x D - 1) := by
    rcases le_max_iff.mp hWD_char with h1 | h2
    · rcases le_max_iff.mp h1 with h1a | h1b
      · exact Or.inl h1a
      · exact Or.inr (Or.inl h1b)
    · by_cases hcD0 : countGe b_x D = 0
      · rw [if_pos hcD0] at h2; left; omega
      · rw [if_neg hcD0] at h2; exact Or.inr (Or.inr ⟨by omega, h2⟩)
  have ht1 : (t - 1) + 1 = t := by omega
  rcases hWD_cases with hWD_t | hWD_cD1 | ⟨hcD_pos, hWD_bx⟩
  ·
    have hcb3_lb : g + r + 2 ≤ countGe b_x 3 := by have := hCT_gt 3 h3_in_CT; omega
    have hcb3_sum : countGe b_x 3 ≤ ∑ h ∈ Finset.Icc 3 D, countGe b_x h :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hCT_sub h3_in_CT)
    have h2t_ub : 2 * t + 1 ≤ w_star + U_card + nu := by
      linarith only [hstar_exp, hcb3_lb, hcb3_sum]
    rw [hsum_3D_split, hsum_Us_split, hD_mul3]
    have h2goal : 2 * (layerW F 1 + layerW F 2 + ((∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D)) ≤
        2 * (3 * Δ + (D - 3) * Δ + 2 * U_card + (∑ h ∈ Finset.Icc 3 (D - 1), Us' h) + eH2) := by
      have h1 : 2 * layerW F 1 ≤ 2 * Δ + 2 * s' + 2 * (t - 1) := by omega
      have h2 : 2 * layerW F 2 ≤ 2 * Δ + 2 * U_card + 2 * tau1 := by omega
      have h4 : 2 * layerW F D ≤ 2 * t := by omega
      have h2w : 2 * w_star ≤ 2 * Δ := by omega
      linarith only [h1, h2, hsum_3Dm1_2x, h4, h2t_ub, hH2_nt, h2w, ht1, hUs_CT'_ge]
    exact div2_le' h2goal
  ·
    have h2WD_e : 2 * layerW F D + 2 * s' ≤ 2 * r + 1 + 4 * U_card + eH2 := by
      linarith only [hWD_cD1, hc3_a, hΔ_def]
    have h2WD_s : 2 * layerW F D ≤ 2 * Δ + 2 * s' := by linarith only [hWD_cD1, hc3_le_s]
    have h4WD : 4 * layerW F D ≤ 2 * Δ + 2 * r + 1 + 4 * U_card + eH2 := by
      linarith only [h2WD_e, h2WD_s]
    rw [hsum_3D_split, hsum_Us_split, hD_mul3]
    have h4goal : 4 * (layerW F 1 + layerW F 2 + ((∑ h ∈ Finset.Icc 3 (D - 1), layerW F h) + layerW F D)) ≤
        4 * (3 * Δ + (D - 3) * Δ + 2 * U_card + (∑ h ∈ Finset.Icc 3 (D - 1), Us' h) + eH2) := by
      have h1 : 4 * layerW F 1 ≤ 4 * Δ + 4 * s' + 4 * (t - 1) := by omega
      have h2 : 4 * layerW F 2 ≤ 4 * Δ + 4 * U_card + 4 * tau1 := by omega
      have h4e : 4 * tau1 + 2 * nu + eH2 ≤ 4 * eH2 := by linarith only [htau_le_nu, hH2_nt]
      linarith only [h1, h2, hsum_3Dm1_2x, h4WD, hUs_CT'_ge, h4e, ht1, hΔ_def]
    exact div4_le' h4goal
  ·
    by_cases hS_full : S_card + r ≤ ax - 1
    · exact absurd (hcD_S_full hS_full) (by omega)
    · by_cases hS_mid : S_card ≤ ax - 1
      ·
        have hcD_ub := hcD_S_mid hS_mid (by omega)
        set d := w_star - S_card
        have hd_pos : 1 ≤ d := by omega
        have hd_le_rg : d ≤ r + g := by omega
        have hw_le_5d : w_star ≤ 5 * d + 3 := by omega
        have hWD_drop : layerW F D + d ≤ Δ := by omega
        have hD_not_CT : D ∉ C_T := fun hDC => by
          have h1 := hCT_gt D hDC; omega
        have hCT_eq' : C_T' = C_T := Finset.erase_eq_of_notMem hD_not_CT
        have hUs_CT_ge : U_card ≤ ∑ h ∈ C_T, Us' h := by rwa [← hCT_eq']
        have hsum_3Dm1_CT : ∑ h ∈ Finset.Icc 3 (D - 1), layerW F h ≤
            ((D - 3) - C_T.card) * Δ + (∑ h ∈ Finset.Icc 3 (D - 1) \ C_T, Us' h) + ∑ h ∈ C_T, layerW F h := by
          rwa [hCT_eq'] at hsum_3Dm1_part
        have hmul_sub_CT : ((D - 3) - C_T.card) * Δ + C_T.card * Δ = (D - 3) * Δ := by
          rwa [hCT_eq'] at hmul_sub'
        have hUs_split_CT : (∑ h ∈ Finset.Icc 3 (D - 1) \ C_T, Us' h) + ∑ h ∈ C_T, Us' h =
            ∑ h ∈ Finset.Icc 3 (D - 1), Us' h := by
          rwa [hCT_eq'] at hUs_split'
        have hstar_CT : (∑ h ∈ C_T, layerW F h) + C_T.card * (g + r + 1) + 2 * g + 3 * s' + 2 * r + 2 * t ≤
            C_T.card * Δ + w_star + 1 + U_card + nu := by
          rwa [hCT_eq'] at hstar_CT'
        have hW1_le : layerW F 1 ≤ Δ + s' + (t - 1) := by omega
        rw [hsum_3D_split, hsum_Us_split, hD_mul3, ← hmul_sub_CT, ← hUs_split_CT]
        by_cases hk2 : 2 ≤ C_T.card
        · have h2rg : 2 * (g + r + 1) ≤ C_T.card * (g + r + 1) := Nat.mul_le_mul_right _ hk2
          linarith only [hW1_le, hW2_tau, hsum_3Dm1_CT, hstar_CT, hWD_drop,
            h2rg, hd_le_rg, hw_le_5d, hH2_nt, ht1, hs', hbt_ge2, hUs_CT_ge]
        · have hk1 : C_T.card = 1 := by
            have hpos : 1 ≤ C_T.card := Finset.card_pos.mpr ⟨3, h3_in_CT⟩
            omega
          by_cases h2st : 2 * s' + t ≤ d + 1
          · have hCT_s' : ∑ h ∈ C_T, layerW F h ≤ C_T.card * Δ + s' := by
              have hCT_eq3 : C_T = {3} := Finset.card_eq_one.mp hk1 |> fun ⟨x, hx⟩ => by
                have : 3 = x := Finset.mem_singleton.mp (hx ▸ h3_in_CT); rw [hx, ← this]
              rw [hCT_eq3, Finset.sum_singleton, Finset.card_singleton, one_mul]
              have h1 := hWh_in 3 h3_in_CT; have h2 := hcbx_le2 3 (by decide); omega
            linarith only [hW1_le, hW2_tau, hsum_3Dm1_CT, hCT_s', hWD_drop,
              h2st, hH2_nt, ht1, hUs_CT_ge]
          · have h1rg : 1 * (g + r + 1) = C_T.card * (g + r + 1) := by rw [hk1]
            linarith only [hW1_le, hW2_tau, hsum_3Dm1_CT, hstar_CT, hWD_drop,
              h1rg, hd_le_rg, hw_le_5d, h2st, hH2_nt, ht1, hUs_CT_ge]
      ·
        exact u1_caseB_subcase_B3c hD hrU hs' hbt_ge2 hax_pos hax_le hUs3 hUsD hCT_sub h3_in_CT
          hCT_gt hWh_out hWh_in hcbx_le2 hW1 hW2_tau hs'_le_Utau htau_le_nu hH2_nt
          hstar_exp hS_bound hS_mid hcD_pos hWD_bx hcD_le_rA hA_part
private lemma countGe_D_le_sdiff_X_add_A {N D : ℕ} (hD : 4 ≤ D)
    {G R : SimpleGraph (Fin N)} {K_star X X' A_RK : Finset (Fin N)}
    (hK : OddDegDComp G D K_star)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    (hR_le : R ≤ G)
    (hR_X' : ∀ x y, G.Adj x y → (x ∈ X' ∨ y ∈ X') → R.Adj x y)
    (hR_K : ∀ v ∈ K_star, v ∉ A_RK → ∃ w, R.Adj v w)
    {b : List ℕ} (c : (starForestL b).Copy (G \ R)) :
    countGe b D ≤ (X \ X').card + A_RK.card := by
  let J_D := (Finset.univ : Finset (Fin b.length)).filter (fun j => D ≤ b[j])
  let starV : Fin b.length → Finset (Fin N) := fun j =>
    (Finset.univ : Finset (Fin (b[j] + 1))).image (fun l => c ⟨j, l⟩)
  let J_X := J_D.filter (fun j => (starV j ∩ (X \ X')).Nonempty)
  let J_A := J_D \ J_X
  have hJX_le : J_X.card ≤ (X \ X').card := by
    have hdisj : ∀ i ∈ J_X, ∀ j ∈ J_X, i ≠ j → Disjoint (starV i ∩ (X \ X')) (starV j ∩ (X \ X')) :=
      fun i _ j _ hij => Finset.disjoint_left.mpr (fun w hw1 hw2 => by
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hw1).1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hw2).1 with ⟨_, _, hEq⟩
        exact hij (congrArg Sigma.fst (c.injective hEq)).symm)
    calc J_X.card = ∑ _j ∈ J_X, 1 := by simp
      _ ≤ ∑ j ∈ J_X, (starV j ∩ (X \ X')).card := Finset.sum_le_sum (fun j hj =>
          Finset.card_pos.mpr (Finset.mem_filter.mp hj).2)
      _ = (J_X.biUnion (fun j => starV j ∩ (X \ X'))).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (X \ X').card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hJA_le : J_A.card ≤ A_RK.card := by
    have hsub : J_A.image (fun j => c ⟨j, 0⟩) ⊆ A_RK := fun v hv => by
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      have hjD : D ≤ b[j] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hj).1).2
      have hnot_XX' : ∀ k : Fin (b[j] + 1), c ⟨j, k⟩ ∉ X \ X' := fun k hk =>
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1,
          ⟨c ⟨j, k⟩, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hk⟩⟩⟩)
      have hdeg_B : D ≤ (G \ R).degree (c ⟨j, 0⟩) := by
        have hsubN : (Finset.univ : Finset (Fin b[j])).image (fun l => c ⟨j, l.succ⟩) ⊆
            (G \ R).neighborFinset (c ⟨j, 0⟩) := fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          exact (mem_neighborFinset ..).mpr (c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) j l))
        have hinj : Function.Injective (fun l : Fin b[j] => c ⟨j, l.succ⟩) := fun l₁ l₂ h =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        have hc := Finset.card_le_card hsubN
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
            (G \ R).card_neighborFinset_eq_degree] at hc
        exact le_trans hjD hc
      have hnotX : ∀ k : Fin (b[j] + 1), c ⟨j, k⟩ ∉ X := fun k hk => by
        have hnotX' : c ⟨j, k⟩ ∉ X' := fun hk' => by
          refine Fin.cases ?_ (fun l => ?_) k hk'
          · intro h0'
            let l0 : Fin b[j] := ⟨0, by omega⟩
            have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) j l0)
            exact hadj.2 (hR_X' _ _ hadj.1 (Or.inl h0'))
          · intro hl'
            have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) j l)
            exact hadj.2 (hR_X' _ _ hadj.1 (Or.inr hl'))
        exact hnot_XX' k (Finset.mem_sdiff.mpr ⟨hk, hnotX'⟩)
      have hc0K : c ⟨j, 0⟩ ∈ K_star := by
        by_contra hnotK
        have hsubH : (Finset.univ : Finset (Fin b[j])).image (fun l => c ⟨j, l.succ⟩) ⊆
            (deleteVertsEdges (delIntEdges G K_star) X).neighborFinset (c ⟨j, 0⟩) := fun w hw => by
          rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) j l)
          exact (mem_neighborFinset ..).mpr ⟨(delIntEdges_adj ..).mpr ⟨hadj.1, fun h => hnotK h.1⟩,
            hnotX 0, hnotX l.succ⟩
        have hinj : Function.Injective (fun l : Fin b[j] => c ⟨j, l.succ⟩) := fun l₁ l₂ h =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        have hc := Finset.card_le_card hsubH
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
            (deleteVertsEdges (delIntEdges G K_star) X).card_neighborFinset_eq_degree] at hc
        have hle := hHdeg (c ⟨j, 0⟩); omega
      by_contra hnotA
      obtain ⟨w0, hw0⟩ := hR_K (c ⟨j, 0⟩) hc0K hnotA
      have hRpos : 1 ≤ R.degree (c ⟨j, 0⟩) := by
        rw [← R.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w0, (mem_neighborFinset ..).mpr hw0⟩
      have hdisj : Disjoint (R.neighborFinset (c ⟨j, 0⟩)) ((G \ R).neighborFinset (c ⟨j, 0⟩)) :=
        Finset.disjoint_left.mpr (fun w hw1 hw2 => ((mem_neighborFinset ..).mp hw2).2 ((mem_neighborFinset ..).mp hw1))
      have hsubG : R.neighborFinset (c ⟨j, 0⟩) ∪ (G \ R).neighborFinset (c ⟨j, 0⟩) ⊆ G.neighborFinset (c ⟨j, 0⟩) := fun w hw => by
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact (mem_neighborFinset ..).mpr (hR_le ((mem_neighborFinset ..).mp h1))
        · exact (mem_neighborFinset ..).mpr ((mem_neighborFinset ..).mp h2).1
      have hc := Finset.card_le_card hsubG
      rw [Finset.card_union_of_disjoint hdisj, R.card_neighborFinset_eq_degree,
          (G \ R).card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hK.hdeg_G _ hc0K] at hc
      omega
    have hinj : Function.Injective (fun j : Fin b.length => c ⟨j, 0⟩) := fun j₁ j₂ h =>
      congrArg Sigma.fst (c.injective h)
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj] at hc
  have hpart : J_A.card + J_X.card = J_D.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ J_D)
  have hcnt : countGe b D = J_D.card := countGe_eq_card_fin b D
  omega
theorem gap3_leaf2_u1_caseB_nonempty {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF_val : IsValidFam F)
    (hArr_F : ArrowsFam G F)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {a_top b_top a_x b_x : List ℕ}
    (hmem_top : (a_top, b_top) ∈ F) (hmem_x : (a_x, b_x) ∈ F)
    (ha_top_D : a_top[0]'(isValidSeq_length_pos (hF_val _ hmem_top).1) = D)
    (hb_top_2 : b_top[0]'(isValidSeq_length_pos (hF_val _ hmem_top).2) = 2)
    (hb_x_leD : ∀ i : Fin b_x.length, b_x[i] ≤ D)
    (hbt_ge2 : 2 ≤ b_top.length)
    (hax_le : a_x.length ≤ K_star.card / 2)
    (hbx_len : a_x.length + b_x.length = a_top.length + b_top.length)
    (hcbx2 : countGe b_x 2 = (a_top.length - a_x.length) + 1)
    (hW1 : layerW F 1 ≤ a_top.length + b_top.length - 1)
    (hW2_tau : layerW F 2 ≤ K_star.card / 2 + X.card + (Us 3).card +
      tauK (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) 1)
    {C_T : Finset ℕ} (hCT_sub : C_T ⊆ Finset.Icc 3 D) (h3_in_CT : 3 ∈ C_T)
    (hCT_gt : ∀ h ∈ C_T, K_star.card / 2 + X.card < a_x.length + countGe b_x h - 1)
    (hWh_out : ∀ h ∈ Finset.Icc 3 D \ C_T,
      layerW F h ≤ K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0))
    (hWh_in : ∀ h ∈ C_T, layerW F h ≤ a_x.length + countGe b_x h - 1)
    (hWD_char : layerW F D ≤ max (max b_top.length (countGe a_top 3))
      (if countGe b_x D = 0 then 0 else a_x.length + countGe b_x D - 1))
    (hcaseB : X.card + (Us 3).card +
      matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) <
      a_x.length - 1)
    (hXU_ne : ¬ (X = ∅ ∧ Us 3 = ∅)) :
    layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) ≤
      D * (K_star.card / 2 + X.card) + 2 * (Us 3).card +
        (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) +
        (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)).edgeSet.ncard := by
  set w_star := K_star.card / 2
  set r := X.card
  set U := Us 3
  set H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
  have hK_card : K_star.card = 2 * w_star + 1 := by have := oddDegDComp_card_eq hK; omega
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
    have h1 := hUs_deg 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) v
    rw [if_pos (by omega : 3 ≤ D - 1)] at h1; exact h1
  have hrU_pos : 1 ≤ r + U.card := by
    by_contra h0
    exact hXU_ne ⟨Finset.card_eq_zero.mp (by omega), Finset.card_eq_zero.mp (by omega)⟩
  have hs_gt : w_star + r < a_top.length := by
    have h1 := hCT_gt 3 h3_in_CT
    have h2 := ns_countGe_antitone b_x (show 2 ≤ 3 by decide)
    omega
  set s' := a_top.length - (w_star + r)
  have hs'_pos : 1 ≤ s' := Nat.sub_pos_of_lt hs_gt
  have hs_eq : a_top.length = w_star + r + s' := by omega
  obtain ⟨hstar_bx, he_ub⟩ := u1_caseB_bx_star_and_he_ub hD hK hUs_deg
    (hF_val _ hmem_x).1 (hF_val _ hmem_x).2 hb_x_leD (hArr_F _ hmem_x) hax_le hcaseB
  change 2 * b_x.length + countGe b_x 2 + (∑ h ∈ Finset.Icc 3 D, countGe b_x h) +
      (a_x.length - 1 - (r + U.card + matchingNum H_2)) ≤ 2 * w_star + 1 at hstar_bx
  change ∀ h ∈ Finset.Icc 3 D,
      countGe b_x h ≤ r + (if h ≤ D - 1 then (Us h).card else 0) + 2 * (w_star - a_x.length + 1) at he_ub
  have ha_split := a_top_deg2_matching_split_bounds hD hH2_deg2 (hF_val _ hmem_top).1 (hF_val _ hmem_top).2
    ha_top_D (le_of_eq hb_top_2.symm) (hArr_F _ hmem_top)
  have ha_c3 := a_top_deg2_c3_edges_bound hH2_deg2 (hF_val _ hmem_top).1 (hF_val _ hmem_top).2
    (le_of_eq hb_top_2.symm) (hArr_F _ hmem_top)
  have hs'_le_Utau : s' ≤ U.card + tauK H_2 1 := by
    have h1 := ha_split.1; rw [if_neg hXU_ne] at h1
    change 2 * a_top.length + 0 ≤ K_star.card + 2 * r + 2 * U.card + 2 * tauK H_2 1 at h1
    omega
  have htau_le_nu : tauK H_2 1 ≤ matchingNum H_2 := deg_le_two_tauK1_le_matchingNum hH2_deg2
  have hH2_nt : matchingNum H_2 + tauK H_2 1 ≤ H_2.edgeSet.ncard := matchingNum_add_tauK_one_le_edges H_2
  obtain ⟨S, hS_sub, hS_card, hS_dom⟩ := oddDegDComp_domination_two_fifths hD hK
  have hcD_of_SX' : ∀ (X' : Finset (Fin N)), S.card + X'.card ≤ a_x.length - 1 →
      countGe b_x D ≤ (X \ X').card := fun X' hSX'_le => by
    let R_SX : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star ∧ (x ∈ S ∨ y ∈ S)) ∨ x ∈ X' ∨ y ∈ X')
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
          rcases h2 with ⟨hK1, hK2, hS⟩ | hx | hy
          · exact Or.inl ⟨hK2, hK1, hS.symm⟩
          · exact Or.inr (Or.inr hx)
          · exact Or.inr (Or.inl hy)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    have hR_le : R_SX ≤ G := fun _ _ h => h.1
    have hR_nu : matchingNum R_SX < a_x.length := by
      obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum R_SX
      have hsub : M.edgeFinset ⊆ (S ∪ X').biUnion (fun v => (M.neighborFinset v).image (fun w => s(v, w))) := by
        intro e he; induction e using Sym2.ind with | _ x y =>
        have hMxy := mem_edgeFinset.mp he
        have hor : x ∈ S ∪ X' ∨ y ∈ S ∪ X' := by
          rcases (hMle hMxy).2 with ⟨_, _, hx | hy⟩ | hx | hy
          · exact Or.inl (Finset.mem_union_left _ hx)
          · exact Or.inr (Finset.mem_union_left _ hy)
          · exact Or.inl (Finset.mem_union_right _ hx)
          · exact Or.inr (Finset.mem_union_right _ hy)
        rcases hor with hx | hy
        · exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨y, (mem_neighborFinset ..).mpr hMxy, rfl⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr ⟨x, (mem_neighborFinset ..).mpr hMxy.symm, Sym2.eq_swap⟩⟩
      have hcov : ((S ∪ X').biUnion (fun v => (M.neighborFinset v).image (fun w => s(v, w)))).card ≤ (S ∪ X').card :=
        Finset.card_biUnion_le.trans (by
          calc ∑ v ∈ S ∪ X', ((M.neighborFinset v).image (fun w => s(v, w))).card
              ≤ ∑ v ∈ S ∪ X', (M.neighborFinset v).card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
            _ ≤ ∑ _v ∈ S ∪ X', 1 := Finset.sum_le_sum (fun v _ => by rw [M.card_neighborFinset_eq_degree]; exact hMdeg v)
            _ = (S ∪ X').card := by simp)
      have hc := le_trans (Finset.card_le_card hsub) (le_trans hcov (Finset.card_union_le S X'))
      have hMe : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    have hcB_ex : starForestL b_x ⊑ G \ R_SX := by
      rcases hArr_F _ hmem_x R_SX hR_le with hred | hblue
      · exact absurd hred (not_copy_starForest_of_matchingNum_lt (hF_val _ hmem_x).1 hR_nu)
      · exact hblue
    obtain ⟨cB⟩ := hcB_ex
    have hR_K : ∀ v ∈ K_star, v ∉ (∅ : Finset (Fin N)) → ∃ w, R_SX.Adj v w := fun v hv _ => by
      rcases hS_dom v hv with hvS | ⟨s, hsS, hsv⟩
      · have hK_ge2 : 2 ≤ K_star.card := by omega
        obtain ⟨u, hu, w, hw, huw⟩ := hK.hconn {v} (K_star.erase v)
          (by rw [Finset.singleton_union, Finset.insert_erase hv])
          (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase v K_star))
          (Finset.singleton_nonempty v)
          (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv]; omega))
        have huv : u = v := Finset.mem_singleton.mp hu
        subst huv
        exact ⟨w, huw, Or.inl ⟨hv, Finset.mem_of_mem_erase hw, Or.inl hvS⟩⟩
      · exact ⟨s, hsv.symm, Or.inl ⟨hv, hS_sub hsS, Or.inr hsS⟩⟩
    have hbd := countGe_D_le_sdiff_X_add_A (A_RK := ∅) hD hK hHdeg hR_le
      (fun _ _ hGxy hor => ⟨hGxy, Or.inr hor⟩) hR_K cB
    simpa only [Finset.card_empty, add_zero] using hbd
  obtain ⟨R_K, hRK_le, hRK_nu, _, hRK_part⟩ := oddDegDComp_partial_cover_bound hD hK (a_x.length - 1)
  have hRK_le_G : R_K ≤ G := fun _ _ h => (hRK_le h).2.2
  have hcB_RK : starForestL b_x ⊑ G \ R_K := by
    rcases hArr_F _ hmem_x R_K hRK_le_G with hred | hblue
    · exact absurd hred (not_copy_starForest_of_matchingNum_lt (hF_val _ hmem_x).1
        (lt_of_le_of_lt hRK_nu (Nat.sub_lt (isValidSeq_length_pos (hF_val _ hmem_x).1) Nat.one_pos)))
    · exact hblue
  obtain ⟨cB_RK⟩ := hcB_RK
  set A_RK := K_star.filter (fun v => R_K.degree v = 0)
  have hcD_le_rA : countGe b_x D ≤ r + A_RK.card := by
    have hbd := countGe_D_le_sdiff_X_add_A (X' := ∅) (A_RK := A_RK) hD hK hHdeg hRK_le_G
      (fun _ _ _ hor => by simp at hor)
      (fun v hv hnotA => by
        have hne : R_K.degree v ≠ 0 := fun h0 => hnotA (Finset.mem_filter.mpr ⟨hv, h0⟩)
        have hpos : 0 < (R_K.neighborFinset v).card := by
          rw [R_K.card_neighborFinset_eq_degree]; exact Nat.pos_of_ne_zero hne
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact ⟨w, (mem_neighborFinset ..).mp hw⟩) cB_RK
    simpa only [Finset.sdiff_empty] using hbd
  let Us' : ℕ → ℕ := fun h => if h ≤ D - 1 then (Us h).card else 0
  have hsum_Us'_eq : ∑ h ∈ Finset.Icc 3 D, Us' h = ∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card := by
    have hsp : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by ext x; simp; omega
    rw [hsp, Finset.sum_insert (by simp; omega)]
    have hD0 : Us' D = 0 := if_neg (by omega)
    rw [hD0, zero_add]
    exact Finset.sum_congr rfl (fun h hh => if_pos (Finset.mem_Icc.mp hh).2)
  rw [← hsum_Us'_eq]
  have hax_pos : 1 ≤ a_x.length := isValidSeq_length_pos (hF_val _ hmem_x).1
  have hax_g : a_x.length + (w_star - a_x.length) = w_star := Nat.add_sub_of_le hax_le
  have hbx_eq : b_x.length = (w_star - a_x.length) + s' + r + b_top.length := by linarith only [hbx_len, hax_g, hs_eq]
  have hcbx2_eq : countGe b_x 2 = (w_star - a_x.length) + s' + r + 1 := by
    have hsub : a_top.length - a_x.length = (w_star - a_x.length) + s' + r :=
      Nat.sub_eq_of_eq_add (by linarith only [hs_eq, hax_g])
    rw [hcbx2, hsub]
  have hdel_eq : (a_x.length - 1 - (r + U.card + matchingNum H_2)) + r + U.card + matchingNum H_2 +
      (w_star - a_x.length) + 1 = w_star := by
    have h1 : (a_x.length - 1 - (r + U.card + matchingNum H_2)) + (r + U.card + matchingNum H_2) = a_x.length - 1 :=
      Nat.sub_add_cancel (le_of_lt hcaseB)
    have h2 : (a_x.length - 1) + 1 = a_x.length := Nat.sub_add_cancel hax_pos
    linarith only [h1, h2, hax_g]
  have h2K1 : 2 * K_star.card + 1 = 4 * w_star + 3 := by linarith only [hK_card]
  exact u1_caseB_nonempty_arith (a_top := a_top) (b_x := b_x) (Us' := Us') (S_card := S.card)
    hD hrU_pos hs'_pos hbt_ge2 hax_pos hax_le
    (if_pos (by omega : 3 ≤ D - 1)) (if_neg (by omega : ¬ D ≤ D - 1))
    hCT_sub h3_in_CT hCT_gt hWh_out hWh_in he_ub
    (fun h hh => by have := ns_countGe_antitone b_x hh; rw [hcbx2, hs_eq] at this; exact this)
    (by rwa [← hs_eq]) hW2_tau hWD_char hs'_le_Utau htau_le_nu hH2_nt
    (by rw [← hs_eq, ← hK_card]; exact ha_c3)
    (by rw [← hs_eq]; exact List.length_filter_le ..)
    (by linarith only [hstar_bx, hbx_eq, hcbx2_eq, hdel_eq])
    (by linarith only [hS_card, h2K1])
    (fun hle => by
      have h0 := hcD_of_SX' X hle
      rw [Finset.sdiff_self, Finset.card_empty] at h0; exact Nat.eq_zero_of_le_zero h0)
    (fun hle hlt => by
      have hsub_le : a_x.length - 1 - S.card ≤ X.card := by omega
      obtain ⟨X', hX'_sub, hX'_card⟩ := Finset.exists_subset_card_eq hsub_le
      have hbd := hcD_of_SX' X' (by omega)
      have hcard_sdiff : (X \ X').card = r - (a_x.length - 1 - S.card) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hX'_sub, hX'_card]
      rwa [hcard_sdiff] at hbd)
    hcD_le_rA
    (by rw [← h2K1]; exact hRK_part)
theorem gap3_leaf2_u1_caseB_of_pos {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)}
    {F : Finset (List ℕ × List ℕ)} (hF_val : IsValidFam F) (hell : ellFam F 2 = D + 1)
    (hArr_F : ArrowsFam G F)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    (hUs_e : 2 * (Us 3).card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW F (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    {a_top b_top a_x b_x : List ℕ}
    (hmem_top : (a_top, b_top) ∈ F) (hmem_x : (a_x, b_x) ∈ F)
    (ha_top_D : a_top[0]'(isValidSeq_length_pos (hF_val _ hmem_top).1) = D)
    (hb_top_2 : b_top[0]'(isValidSeq_length_pos (hF_val _ hmem_top).2) = 2)
    (hb_x_leD : ∀ i : Fin b_x.length, b_x[i] ≤ D)
    (hbt_ge2 : 2 ≤ b_top.length)
    (hax_le : a_x.length ≤ K_star.card / 2)
    (hbx_len : a_x.length + b_x.length = a_top.length + b_top.length)
    (hcbx2 : countGe b_x 2 = (a_top.length - a_x.length) + 1)
    (hW1 : layerW F 1 ≤ a_top.length + b_top.length - 1)
    (hW2_tau : layerW F 2 ≤ K_star.card / 2 + X.card + (Us 3).card +
      tauK (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) 1)
    {C_T : Finset ℕ} (hCT_sub : C_T ⊆ Finset.Icc 3 D) (h3_in_CT : 3 ∈ C_T)
    (hCT_gt : ∀ h ∈ C_T, K_star.card / 2 + X.card < a_x.length + countGe b_x h - 1)
    (hWh_out : ∀ h ∈ Finset.Icc 3 D \ C_T,
      layerW F h ≤ K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0))
    (hWh_in : ∀ h ∈ C_T, layerW F h ≤ a_x.length + countGe b_x h - 1)
    (hWD_char : layerW F D ≤ max (max b_top.length (countGe a_top 3))
      (if countGe b_x D = 0 then 0 else a_x.length + countGe b_x D - 1))
    (hcaseB : X.card + (Us 3).card +
      matchingNum (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) <
      a_x.length - 1) (hX_pos : 0 < X.card) :
    targetLFam F ≤ G.edgeSet.ncard := by
  have hLF_eq : targetLFam F = layerW F 1 + layerW F 2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell]
    have hsp1 : Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) := by ext x; simp; omega
    have hsp2 : Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) := by ext x; simp; omega
    rw [hsp1, Finset.sum_insert (by simp), hsp2, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    omega
  have hX_ne := Finset.card_pos.mp hX_pos
  have hmain := gap3_leaf2_u1_caseB_nonempty hD hF_val hArr_F hK hHdeg hUs_deg
    hmem_top hmem_x ha_top_D hb_top_2 hb_x_leD hbt_ge2 hax_le hbx_len hcbx2
    hW1 hW2_tau hCT_sub h3_in_CT hCT_gt hWh_out hWh_in hWD_char hcaseB
    (fun h => hX_ne.ne_empty h.1)
  linarith only [hLF_eq, hmain, hUs_e, hG_lb, hWtop]
end Erdos561
end Mod280
section Mod281
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma sub2_lovasz_nu_peel_phase_exact {N h : ℕ} (hh : 3 ≤ h) (G : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, G.degree v ≤ h) :
    ∃ W : Finset (Fin N),
      (∀ v ∈ W, h ≤ G.degree v) ∧
      HasABColoring (deleteVertsEdges G W) 1 (h - 1) ∧
      matchingNum (deleteVertsEdges G W) = matchingNum G ∧
      h * W.card + (deleteVertsEdges G W).edgeSet.ncard ≤ G.edgeSet.ncard := by
  suffices hmain : ∀ m : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = m →
      (∀ v : Fin N, G.degree v ≤ h) →
      ∃ W : Finset (Fin N),
        (∀ v ∈ W, h ≤ G.degree v) ∧
        HasABColoring (deleteVertsEdges G W) 1 (h - 1) ∧
        matchingNum (deleteVertsEdges G W) = matchingNum G ∧
        h * W.card + (deleteVertsEdges G W).edgeSet.ncard ≤ G.edgeSet.ncard from
    hmain G.edgeSet.ncard G rfl hdeg
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro G hm hGdeg
    by_cases hcol : HasABColoring G 1 (h - 1)
    · refine ⟨∅, fun _ h0 => by simp at h0, ?_, ?_, ?_⟩
      · rw [deleteVertsEdges_empty]; exact hcol
      · rw [deleteVertsEdges_empty]
      · simp [deleteVertsEdges_empty]
    · have hGdeg' : ∀ v : Fin N, G.degree v ≤ 1 + (h - 1) := fun v => by have := hGdeg v; omega
      obtain ⟨v, hv_deg, hv_nu⟩ :=
        exists_maxDeg_nu_eq_of_not_hasABColoring (α := 1) (β := h - 1) le_rfl (by omega) hGdeg' hcol
      set G' := deleteVertexEdges G v
      have hG'_e : G'.edgeSet.ncard + h = G.edgeSet.ncard := by
        have h1' := edgeSet_ncard_eq_degree_add_deleteVertexEdges G v
        change G.edgeSet.ncard = G.degree v + G'.edgeSet.ncard at h1'
        omega
      have hG'_deg : ∀ w : Fin N, G'.degree w ≤ h := fun w =>
        le_trans (degree_le_of_le (fun _ _ hxy => hxy.1)) (hGdeg w)
      obtain ⟨W', hW'_deg, hW'_col, hW'_nu, hW'_e⟩ := ih G'.edgeSet.ncard (by omega) G' rfl hG'_deg
      have hv_not : v ∉ W' := fun hvW => by
        have hge := hW'_deg v hvW
        have h0 : G'.degree v = 0 := by
          rw [← G'.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro x hx; exact ((mem_neighborFinset ..).mp hx).2.1 rfl
        omega
      have hEq : deleteVertsEdges G (insert v W') = deleteVertsEdges G' W' := by
        ext x y; simp only [deleteVertsEdges, G', deleteVertexEdges, Finset.mem_insert, not_or]; tauto
      refine ⟨insert v W', ?_, hEq ▸ hW'_col, by rw [hEq, hW'_nu, hv_nu], ?_⟩
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · omega
        · exact le_trans (hW'_deg w hw') (degree_le_of_le (fun _ _ hxy => hxy.1))
      · rw [Finset.card_insert_of_notMem hv_not, hEq]; nlinarith
theorem greedy_peel_downwards_lovasz_exact {N : ℕ} (H : SimpleGraph (Fin N)) {h_min d_hi : ℕ}
    (h1 : 3 ≤ h_min) (hle : h_min ≤ d_hi + 1)
    (hHdeg : ∀ v : Fin N, H.degree v ≤ d_hi) :
    ∃ Us : ℕ → Finset (Fin N),
      Us (d_hi + 1) = ∅ ∧
      (∀ h ∈ Finset.Icc h_min d_hi, ∀ u ∈ Us h, h ≤ H.degree u) ∧
      (∀ h ∈ Finset.Icc h_min d_hi, Us (h + 1) ⊆ Us h) ∧
      (∀ h ∈ Finset.Icc h_min (d_hi + 1), ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1) ∧
      (∀ h ∈ Finset.Icc h_min (d_hi + 1),
        (h - 1) * (Us h).card + (∑ j ∈ Finset.Icc h d_hi, (Us j).card) +
          (deleteVertsEdges H (Us h)).edgeSet.ncard ≤ H.edgeSet.ncard) ∧
      (∀ u ∈ Finset.Icc h_min d_hi,
        matchingNum (deleteVertsEdges H (Us (u + 1))) +
          tauAB (deleteVertsEdges H (Us (u + 1))) 1 (u - 1) ≤
          (Us u \ Us (u + 1)).card + matchingNum (deleteVertsEdges H (Us u))) := by
  suffices ∀ k : ℕ, ∀ h_min : ℕ, 3 ≤ h_min → h_min + k = d_hi + 1 →
      ∃ Us : ℕ → Finset (Fin N),
        Us (d_hi + 1) = ∅ ∧
        (∀ h ∈ Finset.Icc h_min d_hi, ∀ u ∈ Us h, h ≤ H.degree u) ∧
        (∀ h ∈ Finset.Icc h_min d_hi, Us (h + 1) ⊆ Us h) ∧
        (∀ h ∈ Finset.Icc h_min (d_hi + 1), ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1) ∧
        (∀ h ∈ Finset.Icc h_min (d_hi + 1),
          (h - 1) * (Us h).card + (∑ j ∈ Finset.Icc h d_hi, (Us j).card) +
            (deleteVertsEdges H (Us h)).edgeSet.ncard ≤ H.edgeSet.ncard) ∧
        (∀ u ∈ Finset.Icc h_min d_hi,
          matchingNum (deleteVertsEdges H (Us (u + 1))) +
            tauAB (deleteVertsEdges H (Us (u + 1))) 1 (u - 1) ≤
            (Us u \ Us (u + 1)).card + matchingNum (deleteVertsEdges H (Us u))) by
    exact this (d_hi + 1 - h_min) h_min h1 (by omega)
  intro k
  induction k with
  | zero =>
    intro h_min _ heq
    have hhm : h_min = d_hi + 1 := by omega
    subst hhm
    refine ⟨fun _ => ∅, rfl, fun h hh => by have := Finset.mem_Icc.mp hh; omega,
      fun _ _ => Finset.Subset.rfl, fun h hh v => ?_, fun h hh => ?_,
      fun u hu => by have := Finset.mem_Icc.mp hu; omega⟩
    · have hh_eq : h = d_hi + 1 := by have := Finset.mem_Icc.mp hh; omega
      subst hh_eq; rw [deleteVertsEdges_empty]; have := hHdeg v; omega
    · have hh_eq : h = d_hi + 1 := by have := Finset.mem_Icc.mp hh; omega
      subst hh_eq; simp [deleteVertsEdges_empty]
  | succ k ih =>
    intro h_min h1 heq
    obtain ⟨Us', hUtop, hUdeg_lb', hUmono, hUdeg, hUe, hUnu⟩ := ih (h_min + 1) (by omega) (by omega)
    set H_cur := deleteVertsEdges H (Us' (h_min + 1))
    have hHcur_deg : ∀ v : Fin N, H_cur.degree v ≤ h_min := fun v => by
      have h' : H_cur.degree v ≤ (h_min + 1) - 1 :=
        hUdeg (h_min + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) v
      omega
    obtain ⟨W_p, hWp_deg, hWp_col, hWp_nu, hWp_e⟩ := sub2_lovasz_nu_peel_phase_exact h1 H_cur hHcur_deg
    set H_mid := deleteVertsEdges H_cur W_p
    obtain ⟨U_rem, _, hrem_deg_lb, hrem_e, hrem_end⟩ :=
      greedy_peel_deg_ge_exact H_mid (d_min := h_min) (by omega) (N + 1)
    have hrem_deg : ∀ v : Fin N, (deleteVertsEdges H_mid U_rem).degree v ≤ h_min - 1 := by
      rcases hrem_end with hcard | hdeg
      · exfalso; have : U_rem.card ≤ N := le_trans (Finset.card_le_univ U_rem) (by simp); omega
      · exact hdeg
    have hdisj_Wp_rem : Disjoint W_p U_rem := Finset.disjoint_left.mpr (fun v hv1 hv2 => by
      have hge := hrem_deg_lb v hv2
      have h0 : H_mid.degree v = 0 := by
        rw [← H_mid.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; exact ((mem_neighborFinset ..).mp hx).2.1 hv1
      omega)
    set U_step := W_p ∪ U_rem
    have hdisj_step : Disjoint U_step (Us' (h_min + 1)) := Finset.disjoint_left.mpr (fun v hv1 hv2 => by
      have hge : h_min ≤ H_cur.degree v := by
        rcases Finset.mem_union.mp hv1 with h1' | h2'
        · exact hWp_deg v h1'
        · exact le_trans (hrem_deg_lb v h2') (degree_le_of_le (deleteVertsEdges_le H_cur W_p))
      have h0 : H_cur.degree v = 0 := by
        rw [← H_cur.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx; exact ((mem_neighborFinset ..).mp hx).2.1 hv2
      omega)
    have hdel_union : ∀ (G : SimpleGraph (Fin N)) (A B : Finset (Fin N)),
        deleteVertsEdges (deleteVertsEdges G A) B = deleteVertsEdges G (A ∪ B) := fun G A B => by
      ext x y; simp only [deleteVertsEdges, Finset.mem_union, not_or]; tauto
    have hdel_mid : deleteVertsEdges H_cur U_step = deleteVertsEdges H_mid U_rem := by
      rw [show U_step = W_p ∪ U_rem from rfl, ← hdel_union]
    have hstep_e : h_min * U_step.card + (deleteVertsEdges H_cur U_step).edgeSet.ncard ≤
        H_cur.edgeSet.ncard := by
      rw [Finset.card_union_of_disjoint hdisj_Wp_rem, hdel_mid]; nlinarith
    let Us : ℕ → Finset (Fin N) := fun h => if h = h_min then U_step ∪ Us' (h_min + 1) else Us' h
    have hdel_eq : deleteVertsEdges H (U_step ∪ Us' (h_min + 1)) = deleteVertsEdges H_cur U_step := by
      rw [Finset.union_comm, ← hdel_union]
    refine ⟨Us, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [Us]; rw [if_neg (by omega)]; exact hUtop
    · intro h hh u hu
      have hhI := Finset.mem_Icc.mp hh
      by_cases hheq : h = h_min
      · subst hheq; dsimp only [Us] at hu; rw [if_pos rfl] at hu
        rcases Finset.mem_union.mp hu with h1' | h2'
        · rcases Finset.mem_union.mp h1' with h1a | h1b
          · exact le_trans (hWp_deg u h1a) (degree_le_of_le (deleteVertsEdges_le H _))
          · exact le_trans (hrem_deg_lb u h1b)
              (le_trans (degree_le_of_le (deleteVertsEdges_le H_cur W_p))
                (degree_le_of_le (deleteVertsEdges_le H _)))
        · by_cases htop : h + 1 ≤ d_hi
          · have := hUdeg_lb' (h + 1) (Finset.mem_Icc.mpr ⟨le_rfl, htop⟩) u h2'; omega
          · have heq' : h + 1 = d_hi + 1 := by omega
            rw [heq', hUtop] at h2'; simp at h2'
      · dsimp only [Us] at hu; rw [if_neg hheq] at hu
        exact hUdeg_lb' h (Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩) u hu
    · intro h hh
      have hhI := Finset.mem_Icc.mp hh
      by_cases hheq : h = h_min
      · subst hheq; dsimp only [Us]; rw [if_pos rfl, if_neg (by omega)]; exact Finset.subset_union_right
      · dsimp only [Us]; rw [if_neg hheq, if_neg (by omega)]
        exact hUmono h (Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩)
    · intro h hh v
      have hhI := Finset.mem_Icc.mp hh
      by_cases hheq : h = h_min
      · subst hheq
        have hEqG : deleteVertsEdges H (Us h) = deleteVertsEdges H_mid U_rem := by
          simp only [Us, ↓reduceIte]; rw [hdel_eq, hdel_mid]
        exact hEqG ▸ hrem_deg v
      · have hEqG : deleteVertsEdges H (Us h) = deleteVertsEdges H (Us' h) := by
          simp only [Us, hheq, ↓reduceIte]
        exact hEqG ▸ hUdeg h (Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩) v
    · intro h hh
      have hhI := Finset.mem_Icc.mp hh
      by_cases hheq : h = h_min
      · subst hheq
        have hsum_split : ∑ j ∈ Finset.Icc h d_hi, (Us j).card =
            (Us h).card + ∑ j ∈ Finset.Icc (h + 1) d_hi, (Us' j).card := by
          have hIcc : Finset.Icc h d_hi = insert h (Finset.Icc (h + 1) d_hi) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp)]
          congr 1
          refine Finset.sum_congr rfl (fun j hj => ?_)
          have := (Finset.mem_Icc.mp hj).1
          simp only [Us, if_neg (show j ≠ h by omega)]
        have hUe_prev := hUe (h + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
        have hUs_card : (Us h).card = U_step.card + (Us' (h + 1)).card := by
          simp only [Us, ↓reduceIte]; exact Finset.card_union_of_disjoint hdisj_step
        have hUs_del : deleteVertsEdges H (Us h) = deleteVertsEdges H_cur U_step := by
          simp only [Us, ↓reduceIte]; exact hdel_eq
        rw [hsum_split, hUs_card, hUs_del]
        have hprev' : h * (Us' (h + 1)).card + ∑ j ∈ Finset.Icc (h + 1) d_hi, (Us' j).card +
            H_cur.edgeSet.ncard ≤ H.edgeSet.ncard := by simpa [H_cur] using hUe_prev
        have hmul1 : (h - 1) * (U_step.card + (Us' (h + 1)).card) + (U_step.card + (Us' (h + 1)).card) =
            h * U_step.card + h * (Us' (h + 1)).card := by
          have : h - 1 + 1 = h := by omega
          calc (h - 1) * (U_step.card + (Us' (h + 1)).card) + (U_step.card + (Us' (h + 1)).card)
              = (h - 1 + 1) * (U_step.card + (Us' (h + 1)).card) := by ring
            _ = h * (U_step.card + (Us' (h + 1)).card) := by rw [this]
            _ = h * U_step.card + h * (Us' (h + 1)).card := by ring
        omega
      · have hUs_del : deleteVertsEdges H (Us h) = deleteVertsEdges H (Us' h) := by
          simp only [Us, hheq, ↓reduceIte]
        have hUs_card : (Us h).card = (Us' h).card := by simp only [Us, hheq, ↓reduceIte]
        have hsum_eq : ∑ j ∈ Finset.Icc h d_hi, (Us j).card = ∑ j ∈ Finset.Icc h d_hi, (Us' j).card :=
          Finset.sum_congr rfl (fun j hj => by
            have := (Finset.mem_Icc.mp hj).1; simp only [Us, if_neg (show j ≠ h_min by omega)])
        rw [hUs_del, hUs_card, hsum_eq]
        exact hUe h (Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩)
    · intro u hu
      have huI := Finset.mem_Icc.mp hu
      by_cases hueq : u = h_min
      · subst hueq
        have h1' : Us (u + 1) = Us' (u + 1) := by simp only [Us, if_neg (show u + 1 ≠ u by omega)]
        have h2' : Us u = U_step ∪ Us' (u + 1) := by simp only [Us, ↓reduceIte]
        rw [h1', h2', hdel_eq, hdel_mid, Finset.union_sdiff_cancel_right hdisj_step,
          Finset.card_union_of_disjoint hdisj_Wp_rem]
        have htau_le : tauAB H_cur 1 (u - 1) ≤ W_p.card := tauAB_le_of_coloring hWp_col
        have hnu_mid : matchingNum H_mid ≤ U_rem.card + matchingNum (deleteVertsEdges H_mid U_rem) :=
          matchingNum_le_card_add_deleteVertsEdges H_mid U_rem
        have hstep_fin : matchingNum H_cur + tauAB H_cur 1 (u - 1) ≤
            W_p.card + U_rem.card + matchingNum (deleteVertsEdges H_mid U_rem) := by omega
        simpa [H_cur] using hstep_fin
      · have h1' : Us (u + 1) = Us' (u + 1) := by simp only [Us, if_neg (show u + 1 ≠ h_min by omega)]
        have h2' : Us u = Us' u := by simp only [Us, if_neg hueq]
        rw [h1', h2']
        exact hUnu u (Finset.mem_Icc.mpr ⟨by omega, huI.2⟩)
theorem sub2_W2p_le_Ut1 {N : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hb0 : 2 ≤ b[0]'(isValidSeq_length_pos hb))
    (hc2_ge : K_star.card / 2 + 1 ≤ countGe a 2)
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    a.length ≤ K_star.card / 2 + X.card + U.card + tauAB H_2 1 0 ∧
    countGe a 2 + b.length - 1 ≤ K_star.card / 2 + X.card + U.card + tauAB H_2 1 0 := by
  intro H_2
  obtain ⟨W10, ⟨R10, hR10le, hR10deg, hB10deg⟩, hW10card⟩ := exists_min_tauAB H_2 1 0
  have hH2W_deg1 : ∀ v : Fin N, (deleteVertsEdges H_2 W10).degree v ≤ 1 := fun v => by
    have h0 : (deleteVertsEdges H_2 W10 \ R10).degree v = 0 := by have := hB10deg v; omega
    have heq : (deleteVertsEdges H_2 W10).neighborFinset v = R10.neighborFinset v := by
      ext w; simp only [mem_neighborFinset]
      refine ⟨fun h => ?_, fun h => hR10le h⟩
      by_contra hnot
      have hpos : 0 < (deleteVertsEdges H_2 W10 \ R10).degree v := by
        rw [← (deleteVertsEdges H_2 W10 \ R10).card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset ..).mpr ⟨h, hnot⟩⟩
      omega
    rw [← (deleteVertsEdges H_2 W10).card_neighborFinset_eq_degree, heq, R10.card_neighborFinset_eq_degree]
    exact hR10deg v
  let S := X ∪ U ∪ W10
  have hS_le : S.card ≤ X.card + U.card + tauAB H_2 1 0 := by
    calc S.card ≤ (X ∪ U).card + W10.card := Finset.card_union_le _ _
      _ ≤ X.card + U.card + tauAB H_2 1 0 := by rw [hW10card]; exact Nat.add_le_add_right (Finset.card_union_le _ _) _
  constructor
  ·
    obtain ⟨cA⟩ := sub2_arrows_sdiff_matching hH2W_deg1 (isValidSeq_length_pos hb) hb0 hArr
    have hcov : ∀ x y, (G \ deleteVertsEdges H_2 W10).Adj x y →
        (true = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S ∨ y ∈ S ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := by
      intro x y ⟨hGxy, hnot⟩
      by_cases hK : x ∈ K_star ∧ y ∈ K_star
      · exact Or.inl ⟨rfl, hK⟩
      · by_cases hx : x ∈ S
        · exact Or.inr (Or.inl hx)
        · by_cases hy : y ∈ S
          · exact Or.inr (Or.inr (Or.inl hy))
          · exfalso
            simp only [S, Finset.mem_union, not_or] at hx hy
            exact hnot ⟨⟨⟨⟨hGxy, fun h => hK ⟨h.1, h.2.1⟩⟩, hx.1.1, hy.1.1⟩, hx.1.2, hy.1.2⟩, hx.2, hy.2⟩
    have hle := starForest_len_le_cover_matching true hcov ha cA
    have hbot0 : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
      apply Nat.eq_zero_of_le_zero
      obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
      have hMe : M = ⊥ := le_bot_iff.mp hMle; subst hMe; simp at hMc; omega
    simp only [↓reduceIte, hbot0, add_zero] at hle
    omega
  ·
    set w := K_star.card / 2
    set q := countGe a 2 - 1 - w
    obtain ⟨S_R, hSR_sub, hSR_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right q S.card)
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧
          ((x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S_R ∨ y ∈ S_R ∨ (deleteVertsEdges H_2 W10).Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨p1, p2⟩ => Or.inl ⟨p2, p1⟩)
          (fun h => h.elim (fun h3 => Or.inr (Or.inr (Or.inl h3)))
            (fun h => h.elim (fun h3 => Or.inr (Or.inl h3)) (fun h3 => Or.inr (Or.inr (Or.inr h3.symm)))))⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
    · exfalso
      let starV : Fin a.length → Finset (Fin N) := fun i =>
        (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => cA ⟨i, l⟩)
      have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
        Finset.disjoint_left.mpr (fun z hz1 hz2 => by
          rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hz2 with ⟨_, _, hEq⟩
          exact hij (congrArg Sigma.fst (cA.injective hEq)).symm)
      let I_2 := (Finset.univ : Finset (Fin a.length)).filter (fun i => 2 ≤ a[i])
      let I_S := I_2.filter (fun i => ¬ Disjoint (starV i) S_R)
      let I_K := I_2 \ I_S
      have hIS_le : I_S.card ≤ S_R.card := by
        have hex : ∀ i ∈ I_S, ∃ v ∈ S_R, v ∈ starV i := fun i hi => by
          obtain ⟨v, hv1, hv2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
          exact ⟨v, hv2, hv1⟩
        choose f hfS hfV using hex
        refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ I_S then f i h else cA ⟨i, 0⟩)
          (fun i hi => by have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']; exact Finset.mem_coe.mpr (hfS i hi')) ?_
        intro i₁ hi₁ i₂ hi₂ hEq
        have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
        dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
        by_contra hne
        exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfV i₁ hi₁') (hEq ▸ hfV i₂ hi₂')
      have hIK_ge2 : ∀ i ∈ I_K, 2 ≤ (starV i ∩ K_star).card := fun i hi => by
        have hi2 : 2 ≤ a[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
        have hdisjS : Disjoint (starV i) S_R := by
          by_contra hnd; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hnd⟩)
        have hnotSR : ∀ k : Fin (a[i] + 1), cA ⟨i, k⟩ ∉ S_R := fun k =>
          Finset.disjoint_left.mp hdisjS (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
        have hH2W_edge : ∀ l : Fin a[i], ¬ (cA ⟨i, 0⟩ ∈ K_star ∧ cA ⟨i, l.succ⟩ ∈ K_star) →
            (deleteVertsEdges H_2 W10).Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := fun l hnotK => by
          have hadj := (cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)).2
          rcases hadj with hK | h1 | h2 | h3
          · exact absurd hK hnotK
          · exact absurd h1 (hnotSR 0)
          · exact absurd h2 (hnotSR l.succ)
          · exact h3
        have hcK : cA ⟨i, 0⟩ ∈ K_star := by
          by_contra hnoK
          have hdeg : a[i] ≤ (deleteVertsEdges H_2 W10).degree (cA ⟨i, 0⟩) := by
            rw [← (deleteVertsEdges H_2 W10).card_neighborFinset_eq_degree]
            refine le_trans (by simp : a[i] ≤ (Finset.univ : Finset (Fin a[i])).card) ?_
            refine Finset.card_le_card_of_injOn (fun l => cA ⟨i, l.succ⟩)
              (fun l _ => Finset.mem_coe.mpr ((mem_neighborFinset ..).mpr (hH2W_edge l (fun h => hnoK h.1)))) ?_
            intro l₁ _ l₂ _ hEq; exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective hEq)).2)
          have := hH2W_deg1 (cA ⟨i, 0⟩); omega
        have hout_le1 : ((Finset.univ : Finset (Fin a[i])).filter (fun l => cA ⟨i, l.succ⟩ ∉ K_star)).card ≤ 1 := by
          refine le_trans ?_ (hH2W_deg1 (cA ⟨i, 0⟩))
          rw [← (deleteVertsEdges H_2 W10).card_neighborFinset_eq_degree]
          refine Finset.card_le_card_of_injOn (fun l => cA ⟨i, l.succ⟩)
            (fun l hl => Finset.mem_coe.mpr ((mem_neighborFinset ..).mpr
              (hH2W_edge l (fun h => (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2 h.2)))) ?_
          intro l₁ _ l₂ _ hEq; exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective hEq)).2)
        have hsplit : ((Finset.univ : Finset (Fin a[i])).filter (fun l => cA ⟨i, l.succ⟩ ∈ K_star)).card +
            ((Finset.univ : Finset (Fin a[i])).filter (fun l => cA ⟨i, l.succ⟩ ∉ K_star)).card = a[i] := by
          rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
        obtain ⟨l0, hl0⟩ := Finset.card_pos.mp
          (by omega : 0 < ((Finset.univ : Finset (Fin a[i])).filter (fun l => cA ⟨i, l.succ⟩ ∈ K_star)).card)
        have hl0K : cA ⟨i, l0.succ⟩ ∈ K_star := (Finset.mem_filter.mp hl0).2
        have hne : cA ⟨i, 0⟩ ≠ cA ⟨i, l0.succ⟩ := fun h =>
          Fin.succ_ne_zero l0 (eq_of_heq (Sigma.ext_iff.mp (cA.injective h.symm)).2)
        have hsub : ({cA ⟨i, 0⟩, cA ⟨i, l0.succ⟩} : Finset (Fin N)) ⊆ starV i ∩ K_star := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | h2
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hcK⟩
          · rw [Finset.mem_singleton.mp h2]
            exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, hl0K⟩
        have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at hc
      have h2IK : 2 * I_K.card ≤ K_star.card := by
        calc 2 * I_K.card = ∑ _ ∈ I_K, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ I_K, (starV i ∩ K_star).card := Finset.sum_le_sum hIK_ge2
          _ = (I_K.biUnion (fun i => starV i ∩ K_star)).card :=
              (Finset.card_biUnion (fun i _ j _ hij =>
                Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))).symm
          _ ≤ K_star.card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
      have hpart : I_K.card + I_S.card = countGe a 2 := by
        have hsub : I_S ⊆ I_2 := Finset.filter_subset _ _
        have hI2 : I_2.card = countGe a 2 := (countGe_eq_card_fin a 2).symm
        have hsd : I_K.card = I_2.card - I_S.card := Finset.card_sdiff_of_subset hsub
        have := Finset.card_le_card hsub; omega
      have : S_R.card ≤ q := by rw [hSR_card]; exact Nat.min_le_left ..
      omega
    · have hBcov : ∀ x y, (G \ R).Adj x y →
          (false = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S \ S_R ∨ y ∈ S \ S_R ∨
          (⊥ : SimpleGraph (Fin N)).Adj x y := by
        intro x y ⟨hGxy, hnotR⟩
        have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun h => hnotR ⟨hGxy, Or.inl h⟩
        have hxNotSR : x ∉ S_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inl h)⟩
        have hyNotSR : y ∉ S_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl h))⟩
        by_cases hx : x ∈ S
        · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxNotSR⟩))
        · by_cases hy : y ∈ S
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hy, hyNotSR⟩)))
          · exfalso
            simp only [S, Finset.mem_union, not_or] at hx hy
            exact hnotR ⟨hGxy, Or.inr (Or.inr (Or.inr
              ⟨⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩, hx.1.1, hy.1.1⟩, hx.1.2, hy.1.2⟩, hx.2, hy.2⟩))⟩
      have hle := starForest_len_le_cover_matching false hBcov hb cB
      have hbot0 : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
        apply Nat.eq_zero_of_le_zero
        obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
        have hMe : M = ⊥ := le_bot_iff.mp hMle; subst hMe; simp at hMc; omega
      simp only [Bool.false_eq_true, ↓reduceIte, hbot0, add_zero] at hle
      have hsd : (S \ S_R).card = S.card - min q S.card := by
        rw [Finset.card_sdiff_of_subset hSR_sub, hSR_card]
      have hb_pos := isValidSeq_length_pos hb
      omega
theorem sub2_W1_le_Unu2 {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)}
    (hH2_deg2 : ∀ v : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).degree v ≤ 2)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (haD : a[0]'(isValidSeq_length_pos ha) = D)
    (hs_gt : K_star.card / 2 + X.card + 1 ≤ a.length)
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    a.length + b.length - 1 ≤ K_star.card / 2 + X.card + U.card + matchingNum H_2 := by
  intro H_2
  set w := K_star.card / 2
  set r := X.card
  set s_ex := a.length - (w + r + 1)
  have ha_len_eq : a.length = w + r + 1 + s_ex := by omega
  have hstar0_drop : ∀ (R_H : SimpleGraph (Fin N)), R_H ≤ H_2 →
      (starForestL a).IsContained (inducedOn G K_star ⊔ R_H) →
      a.length + 1 ≤ w + matchingNum R_H := by
    intro R_H hRH_le ⟨cA⟩
    let i0 : Fin a.length := ⟨0, isValidSeq_length_pos ha⟩
    let starV : Fin a.length → Finset (Fin N) := fun i =>
      (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => cA ⟨i, l⟩)
    have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := fun i j hij =>
      Finset.disjoint_left.mpr (fun z hz1 hz2 => by
        rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨_, _, hEq⟩
        exact hij (congrArg Sigma.fst (cA.injective hEq)).symm)
    have hRH_deg2 : ∀ v : Fin N, R_H.degree v ≤ 2 := fun v => le_trans (degree_le_of_le hRH_le) (hH2_deg2 v)
    have hc0K : cA ⟨i0, 0⟩ ∈ K_star := by
      by_contra hnoK
      have hdeg : a[i0] ≤ R_H.degree (cA ⟨i0, 0⟩) := by
        rw [← R_H.card_neighborFinset_eq_degree]
        refine le_trans (by simp : a[i0] ≤ (Finset.univ : Finset (Fin a[i0])).card) ?_
        refine Finset.card_le_card_of_injOn (fun l => cA ⟨i0, l.succ⟩) (fun l _ => ?_) ?_
        · have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i0 l)
          exact Finset.mem_coe.mpr ((mem_neighborFinset ..).mpr (hadj.elim (fun h => absurd h.1 hnoK) id))
        · intro l₁ _ l₂ _ hEq; exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective hEq)).2)
      have ha0D : a[i0] = D := haD
      have := hRH_deg2 (cA ⟨i0, 0⟩); omega
    let L_out0 := (Finset.univ : Finset (Fin a[i0])).filter (fun l => cA ⟨i0, l.succ⟩ ∉ K_star)
    let L_in0 := (Finset.univ : Finset (Fin a[i0])).filter (fun l => cA ⟨i0, l.succ⟩ ∈ K_star)
    have hL0_sum : L_in0.card + L_out0.card = D := by
      have ha0D : a[i0] = D := haD
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin, ha0D]
    have hLout0_le2 : L_out0.card ≤ 2 := by
      refine le_trans ?_ (hRH_deg2 (cA ⟨i0, 0⟩))
      rw [← R_H.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_injOn (fun l => cA ⟨i0, l.succ⟩) (fun l hl => ?_) ?_
      · have hlK : cA ⟨i0, l.succ⟩ ∉ K_star := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2
        have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i0 l)
        exact Finset.mem_coe.mpr ((mem_neighborFinset ..).mpr (hadj.elim (fun h => absurd h.2.1 hlK) id))
      · intro l₁ _ l₂ _ hEq; exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective hEq)).2)
    have hk0_ge : 1 + L_in0.card ≤ (starV i0 ∩ K_star).card := by
      let S_in := L_in0.image (fun l => cA ⟨i0, l.succ⟩)
      have hsub : insert (cA ⟨i0, 0⟩) S_in ⊆ starV i0 ∩ K_star := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
        · rcases Finset.mem_image.mp hz' with ⟨l, hl, rfl⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, (Finset.mem_filter.mp hl).2⟩
      have hnot : cA ⟨i0, 0⟩ ∉ S_in := fun hm => by
        rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
        exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (cA.injective hEq)).2)
      have hcs : S_in.card = L_in0.card := Finset.card_image_of_injective _ (fun l₁ l₂ hEq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cA.injective hEq)).2))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, hcs] at hle; omega
    let Others := Finset.univ.erase i0
    let I_RH := Others.filter (fun i => ∃ l : Fin a[i], R_H.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩))
    let I_in := Others \ I_RH
    have hIin_ge2 : ∀ i ∈ I_in, 2 ≤ (starV i ∩ K_star).card := fun i hi => by
      have hnoRH : ∀ l : Fin a[i], ¬ R_H.Adj (cA ⟨i, 0⟩) (cA ⟨i, l.succ⟩) := fun l hl =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, l, hl⟩)
      let l0 : Fin a[i] := ⟨0, isValidSeq_pos ha i⟩
      have hadj := cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)
      have hK := hadj.elim id (fun h => absurd h (hnoRH l0))
      have hne : cA ⟨i, 0⟩ ≠ cA ⟨i, l0.succ⟩ := fun h =>
        Fin.succ_ne_zero l0 (eq_of_heq (Sigma.ext_iff.mp (cA.injective h.symm)).2)
      have hsub : ({cA ⟨i, 0⟩, cA ⟨i, l0.succ⟩} : Finset (Fin N)) ⊆ starV i ∩ K_star := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | h2
        · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hK.1⟩
        · rw [Finset.mem_singleton.mp h2]
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, hK.2.1⟩
      have hc := Finset.card_le_card hsub; rwa [Finset.card_pair hne] at hc
    have hK_sum : (starV i0 ∩ K_star).card + 2 * I_in.card ≤ K_star.card := by
      have hi0_not : i0 ∉ I_in := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
      have hsum : (starV i0 ∩ K_star).card + ∑ i ∈ I_in, (starV i ∩ K_star).card =
          ∑ i ∈ insert i0 I_in, (starV i ∩ K_star).card :=
        (Finset.sum_insert (f := fun i => (starV i ∩ K_star).card) hi0_not).symm
      have h2le : 2 * I_in.card ≤ ∑ i ∈ I_in, (starV i ∩ K_star).card := by
        calc 2 * I_in.card = ∑ _ ∈ I_in, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := Finset.sum_le_sum hIin_ge2
      have hbi : ∑ i ∈ insert i0 I_in, (starV i ∩ K_star).card ≤ K_star.card := by
        rw [← Finset.card_biUnion (fun i _ j _ hij =>
          Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
      omega
    have hpart_oth : I_in.card + I_RH.card + 1 = a.length := by
      have hsub : I_RH ⊆ Others := Finset.filter_subset _ _
      have hO : Others.card = a.length - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
      have hsd : I_in.card = Others.card - I_RH.card := Finset.card_sdiff_of_subset hsub
      have := Finset.card_le_card hsub; have := isValidSeq_length_pos ha; omega
    by_cases hL0 : L_out0.card = 0
    ·
      have hIRH_le : I_RH.card ≤ matchingNum R_H :=
        starForest_hit_le_matchingNum cA (fun i hi => (Finset.mem_filter.mp hi).2)
      omega
    ·
      obtain ⟨l0, hl0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hL0)
      have hl0K : cA ⟨i0, l0.succ⟩ ∉ K_star := (Finset.mem_filter.mp hl0).2
      have h0RH : R_H.Adj (cA ⟨i0, 0⟩) (cA ⟨i0, l0.succ⟩) :=
        (cA.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i0 l0)).elim
          (fun h => absurd h.2.1 hl0K) id
      have hIRH_plus : (insert i0 I_RH).card ≤ matchingNum R_H :=
        starForest_hit_le_matchingNum cA (fun i hi => by
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact ⟨l0, h0RH⟩
          · exact (Finset.mem_filter.mp hi').2)
      have hi0_not : i0 ∉ I_RH := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      rw [Finset.card_insert_of_notMem hi0_not] at hIRH_plus
      omega
  by_cases hcaseA : r + s_ex + 1 ≤ matchingNum H_2
  · obtain ⟨R_H, hRH_le, hRH_nu, hRH_rem⟩ := deg_le_two_nu_drop_exact_minus_one hH2_deg2 hcaseA
    let R := inducedOn G K_star ⊔ R_H
    have hRle : R ≤ G := sup_le (fun _ _ h => h.2.2) (fun _ _ h => (hRH_le h).1.1.1)
    rcases hArr R hRle with hred | ⟨⟨cB⟩⟩
    · exfalso; have := hstar0_drop R_H hRH_le hred; omega
    · have hBcov : ∀ x y, (G \ R).Adj x y →
          (false = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ X ∪ U ∨ y ∈ X ∪ U ∨ (H_2 \ R_H).Adj x y := by
        intro x y ⟨hGxy, hnotR⟩
        have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun ⟨hx, hy⟩ => hnotR (Or.inl ⟨hx, hy, hGxy⟩)
        have hnotRH : ¬ R_H.Adj x y := fun h => hnotR (Or.inr h)
        by_cases hx : x ∈ X ∪ U
        · exact Or.inr (Or.inl hx)
        · by_cases hy : y ∈ X ∪ U
          · exact Or.inr (Or.inr (Or.inl hy))
          · simp only [Finset.mem_union, not_or] at hx hy
            exact Or.inr (Or.inr (Or.inr ⟨⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩, hx.1, hy.1⟩, hx.2, hy.2⟩, hnotRH⟩))
      have hb_le := starForest_len_le_cover_matching false hBcov hb cB
      simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hb_le
      have hXU := Finset.card_union_le X U
      change matchingNum (H_2 \ R_H) + (r + s_ex + 1) ≤ matchingNum H_2 + 1 at hRH_rem
      omega
  · push Not at hcaseA
    set q_S := r + s_ex - matchingNum H_2
    by_cases hqS0 : q_S = 0
    · let R := inducedOn G K_star ⊔ H_2
      have hRle : R ≤ G := sup_le (fun _ _ h => h.2.2) (fun _ _ h => h.1.1.1)
      rcases hArr R hRle with hred | ⟨⟨cB⟩⟩
      · exfalso; have := hstar0_drop H_2 le_rfl hred; omega
      · have hBcov : ∀ x y, (G \ R).Adj x y →
            (false = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ X ∪ U ∨ y ∈ X ∪ U ∨
            (⊥ : SimpleGraph (Fin N)).Adj x y := by
          intro x y ⟨hGxy, hnotR⟩
          have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun ⟨hx, hy⟩ => hnotR (Or.inl ⟨hx, hy, hGxy⟩)
          by_cases hx : x ∈ X ∪ U
          · exact Or.inr (Or.inl hx)
          · by_cases hy : y ∈ X ∪ U
            · exact Or.inr (Or.inr (Or.inl hy))
            · exfalso; simp only [Finset.mem_union, not_or] at hx hy
              exact hnotR (Or.inr ⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩, hx.1, hy.1⟩, hx.2, hy.2⟩)
        have hb_le := starForest_len_le_cover_matching false hBcov hb cB
        have hbot0 : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
          apply Nat.eq_zero_of_le_zero
          obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
          have hMe : M = ⊥ := le_bot_iff.mp hMle; subst hMe; simp at hMc; omega
        simp only [Bool.false_eq_true, ↓reduceIte, hbot0, zero_add] at hb_le
        have hXU := Finset.card_union_le X U
        omega
    · let S := X ∪ U
      obtain ⟨S_R, hSR_sub, hSR_card⟩ := Finset.exists_subset_card_eq (Nat.min_le_right q_S S.card)
      let R : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S_R ∨ y ∈ S_R ∨ H_2.Adj x y)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨p1, p2⟩ => Or.inl ⟨p2, p1⟩)
            (fun h => h.elim (fun h3 => Or.inr (Or.inr (Or.inl h3)))
              (fun h => h.elim (fun h3 => Or.inr (Or.inl h3)) (fun h3 => Or.inr (Or.inr (Or.inr h3.symm)))))⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      rcases hArr R (fun _ _ h => h.1) with ⟨⟨cA⟩⟩ | ⟨⟨cB⟩⟩
      · exfalso
        have hle := starForest_len_le_cover_matching (G₀ := R) true
          (fun _ _ h => h.2.elim (fun h1 => Or.inl ⟨rfl, h1⟩)
            (fun h1 => h1.elim (fun h2 => Or.inr (Or.inl h2))
              (fun h2 => h2.elim (fun h3 => Or.inr (Or.inr (Or.inl h3)))
                (fun h3 => Or.inr (Or.inr (Or.inr h3)))))) ha cA
        simp only [↓reduceIte] at hle
        have : S_R.card ≤ q_S := by rw [hSR_card]; exact Nat.min_le_left ..
        omega
      · have hBcov : ∀ x y, (G \ R).Adj x y →
            (false = true ∧ x ∈ K_star ∧ y ∈ K_star) ∨ x ∈ S \ S_R ∨ y ∈ S \ S_R ∨
            (⊥ : SimpleGraph (Fin N)).Adj x y := by
          intro x y ⟨hGxy, hnotR⟩
          have hnotK : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun h => hnotR ⟨hGxy, Or.inl h⟩
          have hxNotSR : x ∉ S_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inl h)⟩
          have hyNotSR : y ∉ S_R := fun h => hnotR ⟨hGxy, Or.inr (Or.inr (Or.inl h))⟩
          by_cases hx : x ∈ S
          · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hx, hxNotSR⟩))
          · by_cases hy : y ∈ S
            · exact Or.inr (Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hy, hyNotSR⟩)))
            · exfalso; simp only [S, Finset.mem_union, not_or] at hx hy
              exact hnotR ⟨hGxy, Or.inr (Or.inr (Or.inr
                ⟨⟨⟨hGxy, fun h => hnotK ⟨h.1, h.2.1⟩⟩, hx.1, hy.1⟩, hx.2, hy.2⟩))⟩
        have hb_le := starForest_len_le_cover_matching false hBcov hb cB
        have hbot0 : matchingNum (⊥ : SimpleGraph (Fin N)) = 0 := by
          apply Nat.eq_zero_of_le_zero
          obtain ⟨M, hMle, _, hMc⟩ := hasMatchingOfSize_matchingNum (⊥ : SimpleGraph (Fin N))
          have hMe : M = ⊥ := le_bot_iff.mp hMle; subst hMe; simp at hMc; omega
        simp only [Bool.false_eq_true, ↓reduceIte, hbot0, add_zero] at hb_le
        have hsd : (S \ S_R).card = S.card - min q_S S.card := by
          rw [Finset.card_sdiff_of_subset hSR_sub, hSR_card]
        have hXU : S.card ≤ X.card + U.card := Finset.card_union_le X U
        have hb_pos := isValidSeq_length_pos hb
        omega
structure Sub2Ctx where
  N : ℕ
  D : ℕ
  G : SimpleGraph (Fin N)
  hdeg : ∀ v : Fin N, G.degree v ≤ D
  n : List ℕ
  m : List ℕ
  hn : IsValidSeq n
  hm : IsValidSeq m
  d : ℕ
  S : Finset ℕ
  hS : ∀ x ∈ S, x ≤ d
  hG : ArrowsFam G (shiftFam n m d S 0)
  hell : ellFam (shiftFam n m d S 0) 2 = D + 1
  a_top : List ℕ
  b_top : List ℕ
  x₀ : ℕ
  hx₀S : x₀ ∈ S
  hmem : (a_top, b_top) ∈ shiftFam n m d S 0
  ha_eq : a_top = n.drop x₀
  hb_eq : b_top = m.drop (d - x₀)
  ha_val : IsValidSeq a_top
  hb_val : IsValidSeq b_top
  haD : a_top[0]'(isValidSeq_length_pos ha_val) = D
  hb2 : b_top[0]'(isValidSeq_length_pos hb_val) = 2
  hcaD1 : countGe a_top D = 1
  hcb2 : countGe b_top 2 = 1
  hbt_ge2 : 2 ≤ b_top.length
  K_star : Finset (Fin N)
  X : Finset (Fin N)
  hK : OddDegDComp G D K_star
  hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1
  hWtop_lb : 1 ≤ layerW (shiftFam n m d S 0) (D + 1)
  hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1
  hW2_eq : layerW (shiftFam n m d S 0) 2 = max (countGe a_top 2 + b_top.length - 1) a_top.length
  hTne : ¬ ∀ h ∈ Finset.Icc 1 D, layerW (shiftFam n m d S 0) h ≤
    (K_star.card / 2 + X.card) +
    layerW (shiftFam n m (d + (K_star.card / 2 + X.card))
      (finsetAdd S (achievableSet [K_star] X)) 0) h
  h1T : layerW (shiftFam n m d S 0) 1 ≤ (K_star.card / 2 + X.card) +
    layerW (shiftFam n m (d + (K_star.card / 2 + X.card))
      (finsetAdd S (achievableSet [K_star] X)) 0) 1
  hbig_c2 : K_star.card / 2 + X.card + 1 ≤ countGe a_top 2
namespace Sub2Ctx
abbrev w (ctx : Sub2Ctx) : ℕ := ctx.K_star.card / 2
abbrev r (ctx : Sub2Ctx) : ℕ := ctx.X.card
abbrev Δ (ctx : Sub2Ctx) : ℕ := ctx.w + ctx.r
abbrev H (ctx : Sub2Ctx) : SimpleGraph (Fin ctx.N) := deleteVertsEdges (delIntEdges ctx.G ctx.K_star) ctx.X
abbrev c2_ex_nat (ctx : Sub2Ctx) : ℕ := countGe ctx.a_top 2 - (ctx.Δ + 1)
abbrev t_m2_nat (ctx : Sub2Ctx) : ℕ := ctx.b_top.length - 2
end Sub2Ctx
end Erdos561
end Mod281
section Mod282
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma deg_le_two_e_le_nu_add_two_tau1 {N : ℕ} {H : SimpleGraph (Fin N)}
    (hdeg : ∀ v : Fin N, H.degree v ≤ 2) :
    H.edgeSet.ncard ≤ matchingNum H + 2 * tauK H 1 := by
  obtain ⟨W, hWcol, card⟩ := exists_min_tauAB H 1 0
  have hHW_deg : ∀ v : Fin N, (deleteVertsEdges H W).degree v ≤ 1 :=
    (hasABColoring_zero_iff _ 1).mp hWcol
  have hHW_nu : (deleteVertsEdges H W).edgeSet.ncard ≤ matchingNum H :=
    le_matchingNum_of_hasMatchingOfSize ⟨deleteVertsEdges H W, deleteVertsEdges_le H W,
      fun v => by convert hHW_deg v, rfl⟩
  have lost := edge_count_le_deg_mul_card_add_delete H hdeg W
  change W.card = tauK H 1 at card
  omega
lemma Hout_edges_add_bdry {N : ℕ} {G : SimpleGraph (Fin N)} {K_star X U : Finset (Fin N)} :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    (deleteVertsEdges H_2 K_star).edgeSet.ncard + bdryEdgeCount H_2 K_star = H_2.edgeSet.ncard := by
  intro H_2
  have hsub : (deleteVertsEdges H_2 K_star).edgeFinset ⊆ H_2.edgeFinset := fun e he => by
    induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (mem_edgeFinset.mp he).1
  have hsdiff : H_2.edgeFinset \ (deleteVertsEdges H_2 K_star).edgeFinset =
      H_2.edgeFinset.filter (fun e => ∃ v ∈ K_star, v ∈ e) := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_sdiff, Finset.mem_filter, mem_edgeFinset]
    constructor
    · rintro ⟨hH, hnot⟩
      by_cases ha : a ∈ K_star
      · exact ⟨hH, a, ha, Sym2.mem_mk_left a b⟩
      · have hb : b ∈ K_star := by by_contra hb; exact hnot ⟨hH, ha, hb⟩
        exact ⟨hH, b, hb, Sym2.mem_mk_right a b⟩
    · rintro ⟨hH, v, hv, hve⟩
      refine ⟨hH, fun hdel => ?_⟩
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact hdel.2.1 hv
      · exact hdel.2.2 hv
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff] at hc
  have h1 : H_2.edgeFinset.card = H_2.edgeSet.ncard := by rw [← H_2.coe_edgeFinset, Set.ncard_coe_finset]
  have h2 : (deleteVertsEdges H_2 K_star).edgeFinset.card = (deleteVertsEdges H_2 K_star).edgeSet.ncard := by
    rw [← (deleteVertsEdges H_2 K_star).coe_edgeFinset, Set.ncard_coe_finset]
  unfold bdryEdgeCount; omega
lemma bdryEdgeCount_le_bdryDef_H2 {N D : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)} (hK : OddDegDComp G D K_star) :
    bdryEdgeCount (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U) K_star ≤
      bdryDef G D K_star := by
  have hbd := oddDegDComp_bdryEdgeCount_eq hK
  rw [← hbd]
  unfold bdryEdgeCount
  refine Finset.card_le_card (fun e he => ?_)
  rcases Finset.mem_filter.mp he with ⟨heH, hex⟩
  revert heH hex; induction e using Sym2.ind with | _ a b =>
  intro heH hex
  exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (mem_edgeFinset.mp heH).1.1, hex⟩
lemma wstar_add_matchingNum_Hout_le {N : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)}
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2) :
    K_star.card / 2 +
      matchingNum (deleteVertsEdges (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U) K_star) ≤
      matchingNum G := by
  set H_out := deleteVertsEdges (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U) K_star
  have hdisj : ∀ x y z, (inducedOn G K_star).Adj x y → ¬ H_out.Adj x z := fun x y z h1 h2 => h2.2.1 h1.1
  have hle : inducedOn G K_star ⊔ H_out ≤ G :=
    sup_le (fun _ _ h => h.2.2) (fun _ _ h => h.1.1.1.1)
  have hadd := matchingNum_disj_add (inducedOn G K_star) H_out hdisj
  have hmono := matchingNum_mono hle
  omega
lemma matchingNum_H2_le_Hout_add_bdry {N : ℕ} {G : SimpleGraph (Fin N)}
    {K_star X U : Finset (Fin N)} :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    matchingNum H_2 ≤ matchingNum (deleteVertsEdges H_2 K_star) + bdryEdgeCount H_2 K_star := by
  intro H_2
  obtain ⟨M, hMle, hMdeg, hMc⟩ := hasMatchingOfSize_matchingNum H_2
  let M_out := deleteVertsEdges M K_star
  have hMout_le : M_out ≤ deleteVertsEdges H_2 K_star := fun _ _ ⟨h1, h2, h3⟩ => ⟨hMle h1, h2, h3⟩
  have hMout_nu : M_out.edgeSet.ncard ≤ matchingNum (deleteVertsEdges H_2 K_star) :=
    le_matchingNum_of_hasMatchingOfSize ⟨M_out, hMout_le,
      fun w => by convert le_trans (degree_le_of_le (v := w) (deleteVertsEdges_le M K_star)) (hMdeg w), rfl⟩
  have hsub : M_out.edgeFinset ⊆ M.edgeFinset := fun e he => by
    induction e using Sym2.ind with | _ a b => exact mem_edgeFinset.mpr (mem_edgeFinset.mp he).1
  have hdiff : M.edgeFinset \ M_out.edgeFinset ⊆
      H_2.edgeFinset.filter (fun e => ∃ v ∈ K_star, v ∈ e) := by
    intro e he
    rcases Finset.mem_sdiff.mp he with ⟨heM, heMo⟩
    revert heM heMo; induction e using Sym2.ind with | _ a b =>
    intro heM heMo
    have hab : M.Adj a b := mem_edgeFinset.mp heM
    have hH : H_2.Adj a b := hMle hab
    refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hH, ?_⟩
    by_cases ha : a ∈ K_star
    · exact ⟨a, ha, Sym2.mem_mk_left a b⟩
    · have hb : b ∈ K_star := by by_contra hb; exact heMo (mem_edgeFinset.mpr ⟨hab, ha, hb⟩)
      exact ⟨b, hb, Sym2.mem_mk_right a b⟩
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  have hd := Finset.card_le_card hdiff
  have h1 : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
  have h2 : M_out.edgeFinset.card = M_out.edgeSet.ncard := by rw [← M_out.coe_edgeFinset, Set.ncard_coe_finset]
  unfold bdryEdgeCount at *; omega
lemma tauK_mono_subgraph {N : ℕ} {H₁ H₂ : SimpleGraph (Fin N)} (hle : H₁ ≤ H₂) (k : ℕ) :
    tauK H₁ k ≤ tauK H₂ k := tauAB_mono hle k 0
private lemma blue_bx_Hout_per_star_inK_hitU {N D : ℕ}
    {G R : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {b : List ℕ} (c : (starForestL b).Copy (G \ R))
    (i : Fin b.length)
    (hdisjX : Disjoint ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)) X)
    (hc0K : c ⟨i, 0⟩ ∈ K_star) :
    let starV := (Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)
    let Us' : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h else ∅
    (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) ≤
      (starV ∩ K_star).card := by
  intro starV Us'
  set H := deleteVertsEdges (delIntEdges G K_star) X
  have hnotX : ∀ k : Fin (b[i] + 1), c ⟨i, k⟩ ∉ X := fun k =>
    Finset.disjoint_left.mp hdisjX (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hstar_adj : ∀ l : Fin b[i], (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := fun l =>
    c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
  let S_ex := (Finset.Icc 3 D).filter (fun h => h ≤ b[i] ∧ Disjoint starV (Us' h))
  have hsum_eq : (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) = S_ex.card := by
    rw [← Finset.sum_filter]; simp [S_ex]
  rw [hsum_eq]
  by_cases hSne : S_ex.Nonempty
  · obtain ⟨h₀, hh₀_mem, hh₀_min⟩ : ∃ h₀ ∈ S_ex, ∀ h ∈ S_ex, h₀ ≤ h :=
      ⟨S_ex.min' hSne, Finset.min'_mem S_ex hSne, fun h hh => Finset.min'_le S_ex h hh⟩
    have hh₀_f := Finset.mem_filter.mp hh₀_mem
    have hh₀_icc : h₀ ∈ Finset.Icc 3 D := hh₀_f.1
    have hh₀_disj : Disjoint starV (Us' h₀) := hh₀_f.2.2
    have hSex_le : S_ex.card ≤ b[i] - h₀ + 1 := by
      have hsub : S_ex ⊆ Finset.Icc h₀ b[i] := fun h hh =>
        Finset.mem_Icc.mpr ⟨hh₀_min h hh, (Finset.mem_filter.mp hh).2.1⟩
      have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
    let L_out := (Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)
    have hLout_le : L_out.card ≤ h₀ - 1 := by
      have hsub : L_out.image (fun l : Fin b[i] => c ⟨i, l.succ⟩) ⊆
          (deleteVertsEdges H (Us' h₀)).neighborFinset (c ⟨i, 0⟩) := by
        intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
        have hadj := hstar_adj l
        have h0U : c ⟨i, 0⟩ ∉ Us' h₀ :=
          Finset.disjoint_left.mp hh₀_disj (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
        have hlU : c ⟨i, l.succ⟩ ∉ Us' h₀ :=
          Finset.disjoint_left.mp hh₀_disj (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩)
        exact (mem_neighborFinset ..).mpr
          ⟨⟨⟨hadj.1, fun hint => (Finset.mem_filter.mp hl).2 hint.2.1⟩, hnotX 0, hnotX l.succ⟩, h0U, hlU⟩
      have hinj : Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj,
          (deleteVertsEdges H (Us' h₀)).card_neighborFinset_eq_degree] at hc
      have hdeg := hUs_deg h₀ hh₀_icc (c ⟨i, 0⟩); exact le_trans hc hdeg
    let L_in := (Finset.univ : Finset (Fin b[i])) \ L_out
    have hLin_sub : insert (c ⟨i, 0⟩) (L_in.image (fun l : Fin b[i] => c ⟨i, l.succ⟩)) ⊆ starV ∩ K_star := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | h2
      · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
      · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩
        have hlK : c ⟨i, l.succ⟩ ∈ K_star := by
          by_contra hno; exact (Finset.mem_sdiff.mp hl).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno⟩)
        exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, hlK⟩
    have hnot0 : c ⟨i, 0⟩ ∉ L_in.image (fun l : Fin b[i] => c ⟨i, l.succ⟩) := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
      exact Fin.succ_ne_zero l (eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2)
    have hK_ge : b[i] - (h₀ - 1) + 1 ≤ (starV ∩ K_star).card := by
      have hinj : Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
        Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
      have hc := Finset.card_le_card hLin_sub
      rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hinj] at hc
      have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L_out)
      change L_in.card + L_out.card = (Finset.univ : Finset (Fin b[i])).card at hpart
      simp only [Finset.card_univ, Fintype.card_fin] at hpart; omega
    have hh₀_ge3 : 3 ≤ h₀ := (Finset.mem_Icc.mp hh₀_icc).1
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne; rw [hSne, Finset.card_empty]; omega
private lemma blue_bx_Hout_per_star_inK_disjU {N D : ℕ}
    {G R : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    {b : List ℕ} (hb : IsValidSeq b) (c : (starForestL b).Copy (G \ R))
    (i : Fin b.length)
    (hdisjX : Disjoint ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)) X)
    (hdisjU : Disjoint ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)) (Us 3))
    (hc0K : c ⟨i, 0⟩ ∈ K_star) :
    let H_2' := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3) \ R
    let starV := (Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)
    let Us' : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h else ∅
    let E_bdry := ((Finset.univ : Finset (Fin b[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
      (fun e => e ∈ H_2'.edgeSet ∧ ∃ v ∈ K_star, v ∈ e)
    2 + (if 3 ≤ b[i] ∧ Disjoint starV (Us 3) then 1 else 0) +
      (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) ≤
    (starV ∩ K_star).card + E_bdry.card := by
  intro H_2' starV Us' E_bdry
  have hpos_bi : 1 ≤ b[i] := isValidSeq_pos hb i
  have hSV_card : starV.card = b[i] + 1 := by
    have hinj : Function.Injective (fun l : Fin (b[i] + 1) => c ⟨i, l⟩) := fun l₁ l₂ h =>
      eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2
    dsimp only [starV]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hstar_adj : ∀ l : Fin b[i], (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := fun l =>
    c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
  have hnotX : ∀ k : Fin (b[i] + 1), c ⟨i, k⟩ ∉ X := fun k =>
    Finset.disjoint_left.mp hdisjX (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hnotU : ∀ k : Fin (b[i] + 1), c ⟨i, k⟩ ∉ Us 3 := fun k =>
    Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  let L_out := (Finset.univ : Finset (Fin b[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)
  have hL_inj : Set.InjOn (fun l : Fin b[i] => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩)) (L_out : Set (Fin b[i])) := by
    intro l₁ _ l₂ _ hEq
    rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h2)).2)
    · exact absurd (eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2).symm (Fin.succ_ne_zero l₂)
  have hL_maps : ∀ l ∈ L_out, s(c ⟨i, 0⟩, c ⟨i, l.succ⟩) ∈ E_bdry := fun l hl => by
    have hlnK : c ⟨i, l.succ⟩ ∉ K_star := (Finset.mem_filter.mp hl).2
    have hadj := hstar_adj l
    have hH2' : H_2'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
      ⟨⟨⟨⟨hadj.1, fun hint => hlnK hint.2.1⟩, hnotX 0, hnotX l.succ⟩, hnotU 0, hnotU l.succ⟩, hadj.2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩,
      hH2', c ⟨i, 0⟩, hc0K, Sym2.mem_mk_left ..⟩
  have hL_le_bdry : L_out.card ≤ E_bdry.card :=
    Finset.card_le_card_of_injOn _ (fun l hl => Finset.mem_coe.mpr (hL_maps l (Finset.mem_coe.mp hl))) hL_inj
  have hV_sdiff : (starV \ K_star).card ≤ L_out.card := by
    have hsub : starV \ K_star ⊆ L_out.image (fun l => c ⟨i, l.succ⟩) := by
      intro w hw; rcases Finset.mem_sdiff.mp hw with ⟨hwV, hwnK⟩
      rcases Finset.mem_image.mp hwV with ⟨k, _, rfl⟩
      revert hwnK; refine Fin.cases (fun hwnK => absurd hc0K hwnK) (fun l hwnK => ?_) k
      exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwnK⟩, rfl⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  have hsplit := Finset.card_sdiff_add_card_inter starV K_star
  have htot_v : b[i] + 1 ≤ (starV ∩ K_star).card + E_bdry.card := by omega
  by_cases hbi3 : 3 ≤ b[i]
  · have hsum_le : (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) ≤ b[i] - 2 := by
      calc (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0)
          ≤ ∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] then 1 else 0 :=
            Finset.sum_le_sum (fun h _ => by split_ifs <;> omega)
        _ = ((Finset.Icc 3 D).filter (fun h => h ≤ b[i])).card := by rw [← Finset.sum_filter]; simp
        _ ≤ (Finset.Icc 3 b[i]).card := Finset.card_le_card (fun h hh =>
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1, (Finset.mem_filter.mp hh).2⟩)
        _ = b[i] - 2 := by rw [Nat.card_Icc]; omega
    rw [if_pos ⟨hbi3, hdisjU⟩]; omega
  · have hz1 : (if 3 ≤ b[i] ∧ Disjoint starV (Us 3) then (1 : ℕ) else 0) = 0 := if_neg (fun h => hbi3 h.1)
    have hz2 : (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) = 0 :=
      Finset.sum_eq_zero (fun h hh => if_neg (fun h' => by have := (Finset.mem_Icc.mp hh).1; omega))
    rw [hz1, hz2]; omega
private lemma blue_bx_Hout_per_star {N D : ℕ} (hD : 4 ≤ D)
    {G R : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {b : List ℕ} (hb : IsValidSeq b)
    (c : (starForestL b).Copy (G \ R))
    (i : Fin b.length)
    (hdisjX : Disjoint ((Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)) X) :
    let H_2' := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3) \ R
    let H_out' := deleteVertsEdges H_2' K_star
    let starV := (Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)
    let Us' : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h else ∅
    let E_bdry := ((Finset.univ : Finset (Fin b[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
      (fun e => e ∈ H_2'.edgeSet ∧ ∃ v ∈ K_star, v ∈ e)
    (if Disjoint starV (Us 3) then 2 else 0) +
      (if 3 ≤ b[i] ∧ Disjoint starV (Us 3) then 1 else 0) +
      (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) ≤
    (starV ∩ K_star).card + E_bdry.card +
      (if Disjoint starV (Us 3) ∧ ∃ l : Fin b[i], H_out'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) then 2 else 0) := by
  intro H_2' H_out' starV Us' E_bdry
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set U := Us 3
  have hUs'3 : Us' 3 = U := if_pos (by omega)
  have hstar_adj : ∀ l : Fin b[i], (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := fun l =>
    c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
  have hnotX : ∀ k : Fin (b[i] + 1), c ⟨i, k⟩ ∉ X := fun k =>
    Finset.disjoint_left.mp hdisjX (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have hpos_bi : 1 ≤ b[i] := isValidSeq_pos hb i
  have hUs'_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N, (deleteVertsEdges H (Us' h)).degree w ≤ h - 1 :=
    fun h hh w => hUs_deg h hh w
  have hnotK_hits : c ⟨i, 0⟩ ∉ K_star → ∀ h ∈ Finset.Icc 3 D, h ≤ b[i] → ¬ Disjoint starV (Us' h) := by
    intro hc0 h hh hbi hdisjU
    have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => c ⟨i, l.succ⟩) ⊆
        (deleteVertsEdges H (Us' h)).neighborFinset (c ⟨i, 0⟩) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
      have hadj := hstar_adj l
      have h0U : c ⟨i, 0⟩ ∉ Us' h :=
        Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
      have hlU : c ⟨i, l.succ⟩ ∉ Us' h :=
        Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩)
      exact (mem_neighborFinset ..).mpr ⟨⟨⟨hadj.1, fun hint => hc0 hint.1⟩, hnotX 0, hnotX l.succ⟩, h0U, hlU⟩
    have hinj : Function.Injective (fun l : Fin b[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
      Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        (deleteVertsEdges H (Us' h)).card_neighborFinset_eq_degree] at hc
    have := hUs'_deg h hh (c ⟨i, 0⟩); omega
  by_cases hc0K : c ⟨i, 0⟩ ∈ K_star
  · by_cases hdisjU : Disjoint starV U
    · rw [if_pos hdisjU]
      have hle : 2 + (if 3 ≤ b[i] ∧ Disjoint starV U then 1 else 0) +
          (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) ≤
          (starV ∩ K_star).card + E_bdry.card :=
        blue_bx_Hout_per_star_inK_disjU hb c i hdisjX hdisjU hc0K
      exact le_trans hle (Nat.le_add_right ..)
    · rw [if_neg hdisjU, if_neg (fun h => hdisjU h.2), zero_add, zero_add]
      have hle : (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) ≤
          (starV ∩ K_star).card :=
        blue_bx_Hout_per_star_inK_hitU hUs_deg c i hdisjX hc0K
      exact le_trans hle (le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  · have hz1 : (if 3 ≤ b[i] ∧ Disjoint starV U then (1 : ℕ) else 0) = 0 :=
      if_neg (fun ⟨h3, hdu⟩ => hnotK_hits hc0K 3 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h3 (hUs'3 ▸ hdu))
    have hz2 : (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint starV (Us' h) then 1 else 0) = 0 :=
      Finset.sum_eq_zero (fun h hh => if_neg (fun ⟨hbi, hdu⟩ => hnotK_hits hc0K h hh hbi hdu))
    rw [hz1, hz2, add_zero, add_zero]
    by_cases hdisjU : Disjoint starV U
    · rw [if_pos hdisjU]
      by_cases hexOut : ∃ l : Fin b[i], H_out'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)
      · rw [if_pos ⟨hdisjU, hexOut⟩]; exact Nat.le_add_left ..
      · rw [if_neg (fun h => hexOut h.2), add_zero]
        have hnotU : ∀ k : Fin (b[i] + 1), c ⟨i, k⟩ ∉ U := fun k =>
          Finset.disjoint_left.mp hdisjU (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
        let l0 : Fin b[i] := ⟨0, hpos_bi⟩
        have hadj := hstar_adj l0
        have hH2' : H_2'.Adj (c ⟨i, 0⟩) (c ⟨i, l0.succ⟩) :=
          ⟨⟨⟨⟨hadj.1, fun hint => hc0K hint.1⟩, hnotX 0, hnotX l0.succ⟩, hnotU 0, hnotU l0.succ⟩, hadj.2⟩
        have hl0K : c ⟨i, l0.succ⟩ ∈ K_star := by
          by_contra hlnK; exact hexOut ⟨l0, ⟨hH2', hc0K, hlnK⟩⟩
        have h1 : 1 ≤ (starV ∩ K_star).card := Finset.card_pos.mpr
          ⟨c ⟨i, l0.succ⟩, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, hl0K⟩⟩
        have h2 : 1 ≤ E_bdry.card := Finset.card_pos.mpr ⟨s(c ⟨i, 0⟩, c ⟨i, l0.succ⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨l0, Finset.mem_univ _, rfl⟩,
            hH2', c ⟨i, l0.succ⟩, hl0K, Sym2.mem_mk_right ..⟩⟩
        omega
    · rw [if_neg hdisjU]; exact Nat.zero_le _
theorem blue_bx_Hout_bound {N D : ℕ} (hD : 4 ≤ D)
    {G R : SimpleGraph (Fin N)} {K_star X : Finset (Fin N)}
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X)
        (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    {b : List ℕ} (hb : IsValidSeq b)
    (c : (starForestL b).Copy (G \ R)) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    2 * (b.length - X.card - (Us 3).card) +
      (countGe b 3 - X.card - (Us 3).card) +
      (∑ h ∈ Finset.Icc 3 D, (countGe b h - X.card - (if h ≤ D - 1 then (Us h).card else 0))) ≤
      K_star.card + bdryEdgeCount (H_2 \ R) K_star +
        2 * matchingNum (deleteVertsEdges (H_2 \ R) K_star) := by
  intro H_2
  set U := Us 3
  set H_2' := H_2 \ R
  set H_out' := deleteVertsEdges H_2' K_star
  let Us' : ℕ → Finset (Fin N) := fun h => if h ≤ D - 1 then Us h else ∅
  let starV : Fin b.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (b[i] + 1))).image (fun l => c ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin b.length, i ≠ j → Disjoint (starV i) (starV j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro w hwi hwj
    rcases Finset.mem_image.mp hwi with ⟨li, _, rfl⟩
    rcases Finset.mem_image.mp hwj with ⟨lj, _, hEq⟩
    exact hij (Sigma.ext_iff.mp (c.injective hEq.symm)).1
  let I_X := (Finset.univ : Finset (Fin b.length)).filter (fun i => ¬ Disjoint (starV i) X)
  let I_notX := (Finset.univ : Finset (Fin b.length)) \ I_X
  have hIX_le : I_X.card ≤ X.card := by
    have hex : ∀ i ∈ I_X, ∃ w ∈ X, w ∈ starV i := fun i hi => by
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
      exact ⟨w, hw2, hw1⟩
    choose f hfX hfS using hex
    refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ I_X then f i h else c ⟨i, 0⟩)
      (fun i hi => by
        have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']
        exact Finset.mem_coe.mpr (hfX i hi')) ?_
    intro i₁ hi₁ i₂ hi₂ hEq
    have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
    dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
    by_contra hne
    exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfS i₁ hi₁') (hEq ▸ hfS i₂ hi₂')
  have hInotX_ge : b.length - X.card ≤ I_notX.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I_X)
    change I_notX.card + I_X.card = (Finset.univ : Finset (Fin b.length)).card at h1
    simp only [Finset.card_univ, Fintype.card_fin] at h1; omega
  let I_U := I_notX.filter (fun i => ¬ Disjoint (starV i) U)
  have hIU_le : I_U.card ≤ U.card := by
    have hex : ∀ i ∈ I_U, ∃ w ∈ U, w ∈ starV i := fun i hi => by
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
      exact ⟨w, hw2, hw1⟩
    choose f hfU hfS using hex
    refine Finset.card_le_card_of_injOn (fun i => if h : i ∈ I_U then f i h else c ⟨i, 0⟩)
      (fun i hi => by
        have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']
        exact Finset.mem_coe.mpr (hfU i hi')) ?_
    intro i₁ hi₁ i₂ hi₂ hEq
    have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
    dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
    by_contra hne
    exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfS i₁ hi₁') (hEq ▸ hfS i₂ hi₂')
  let E_bdry : Fin b.length → Finset (Sym2 (Fin N)) := fun i =>
    ((Finset.univ : Finset (Fin b[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))).filter
      (fun e => e ∈ H_2'.edgeSet ∧ ∃ v ∈ K_star, v ∈ e)
  let I_out : Finset (Fin b.length) := I_notX.filter
    (fun i => i ∉ I_U ∧ ∃ l : Fin b[i], H_out'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩))
  have hper : ∀ i ∈ I_notX,
      (if i ∉ I_U then 2 else 0) + (if 3 ≤ b[i] ∧ Disjoint (starV i) U then 1 else 0) +
        (∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint (starV i) (Us' h) then 1 else 0) ≤
      (starV i ∩ K_star).card + (E_bdry i).card + (if i ∈ I_out then 2 else 0) := by
    intro i hi
    have hdisjX : Disjoint (starV i) X := by
      by_contra hnd; exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)
    have hpt := blue_bx_Hout_per_star hD hUs_deg hb c i hdisjX
    have hiffU : i ∉ I_U ↔ Disjoint (starV i) U := by
      simp only [I_U, Finset.mem_filter, not_and, not_not]; exact ⟨fun h => h hi, fun h _ => h⟩
    have hiffO : i ∈ I_out ↔ Disjoint (starV i) U ∧ ∃ l : Fin b[i], H_out'.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) := by
      simp only [I_out, Finset.mem_filter, hiffU]; exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
    simpa only [hiffU, hiffO] using hpt
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hS_notU : ∑ i ∈ I_notX, (if i ∉ I_U then (2 : ℕ) else 0) = 2 * (I_notX \ I_U).card := by
    rw [← Finset.sum_filter, show I_notX.filter (fun i => i ∉ I_U) = I_notX \ I_U by
      ext i; simp only [Finset.mem_filter, Finset.mem_sdiff], Finset.sum_const, smul_eq_mul, mul_comm]
  have hnotU_ge : b.length - X.card - U.card ≤ (I_notX \ I_U).card := by
    have h1 := Finset.le_card_sdiff I_U I_notX; omega
  have hS_K : ∑ i ∈ I_notX, (starV i ∩ K_star).card ≤ K_star.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hS_bdry : ∑ i ∈ I_notX, (E_bdry i).card ≤ bdryEdgeCount H_2' K_star := by
    have hdisjE : (I_notX : Set (Fin b.length)).PairwiseDisjoint E_bdry := by
      intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro e hei hej
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hei).1 with ⟨li, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hej).1 with ⟨lj, _, hEq⟩
      have hm1 : c ⟨i, 0⟩ ∈ starV i := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      have hm2 : c ⟨i, 0⟩ ∈ starV j := by
        rcases Sym2.eq_iff.mp hEq.symm with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        · rw [h1]; exact Finset.mem_image.mpr ⟨lj.succ, Finset.mem_univ _, rfl⟩
      exact Finset.disjoint_left.mp (hSV_disj i j hij) hm1 hm2
    rw [← Finset.card_biUnion hdisjE]
    unfold bdryEdgeCount
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ e he => by
      have h2 := (Finset.mem_filter.mp he).2
      exact Finset.mem_filter.mpr ⟨by convert H_2'.mem_edgeFinset.mpr h2.1, h2.2⟩)
  have hS_out : ∑ i ∈ I_notX, (if i ∈ I_out then 2 else 0) = 2 * I_out.card := by
    rw [← Finset.sum_filter, show I_notX.filter (fun i => i ∈ I_out) = I_out by
      ext i; simp only [Finset.mem_filter, I_out]; tauto, Finset.sum_const, smul_eq_mul, mul_comm]
  have hIout_le : I_out.card ≤ matchingNum H_out' := by
    choose l_out hl_out using fun (i : Fin b.length) (hi : i ∈ I_out) => (Finset.mem_filter.mp hi).2.2
    let M : SimpleGraph (Fin N) := SimpleGraph.fromEdgeSet
      ((I_out.attach.image (fun p => s(c ⟨p.1, 0⟩, c ⟨p.1, (l_out p.1 p.2).succ⟩)) : Finset (Sym2 (Fin N))) : Set (Sym2 (Fin N)))
    have hMle : M ≤ H_out' := by
      intro x y ⟨hmem, _⟩
      rcases Finset.mem_image.mp hmem with ⟨⟨i, hi⟩, _, hEq⟩
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hl_out i hi
      · exact (hl_out i hi).symm
    have hMdeg : ∀ v, M.degree v ≤ 1 := fun v => by
      rw [← M.card_neighborFinset_eq_degree]
      refine Finset.card_le_one.mpr (fun w₁ hw₁ w₂ hw₂ => ?_)
      have h1 := (mem_neighborFinset ..).mp hw₁; have h2 := (mem_neighborFinset ..).mp hw₂
      rcases Finset.mem_image.mp h1.1 with ⟨⟨i₁, hi₁⟩, _, hEq₁⟩
      rcases Finset.mem_image.mp h2.1 with ⟨⟨i₂, hi₂⟩, _, hEq₂⟩
      have hvi₁ : v ∈ starV i₁ := by
        rcases Sym2.eq_iff.mp hEq₁ with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨(l_out i₁ hi₁).succ, Finset.mem_univ _, rfl⟩
      have hvi₂ : v ∈ starV i₂ := by
        rcases Sym2.eq_iff.mp hEq₂ with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨(l_out i₂ hi₂).succ, Finset.mem_univ _, rfl⟩
      have hi12 : i₁ = i₂ := by
        by_contra hne; exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) hvi₁ hvi₂
      subst hi12
      have hEq12 := hEq₁.symm.trans hEq₂
      rcases Sym2.eq_iff.mp hEq12 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (H_out'.ne_of_adj (hMle h2))
    have hinj : Set.InjOn (fun p : { i // i ∈ I_out } => s(c ⟨p.1, 0⟩, c ⟨p.1, (l_out p.1 p.2).succ⟩))
        (I_out.attach : Set { i // i ∈ I_out }) := by
      intro p₁ _ p₂ _ hEq
      have hm1 : c ⟨p₁.1, 0⟩ ∈ starV p₁.1 := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
      have hm2 : c ⟨p₁.1, 0⟩ ∈ starV p₂.1 := by
        rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        · rw [h1]; exact Finset.mem_image.mpr ⟨(l_out p₂.1 p₂.2).succ, Finset.mem_univ _, rfl⟩
      have h12 : p₁.1 = p₂.1 := by
        by_contra hne; exact Finset.disjoint_left.mp (hSV_disj p₁.1 p₂.1 hne) hm1 hm2
      exact Subtype.ext h12
    have hMcard : I_out.card ≤ M.edgeSet.ncard := by
      have hsub : I_out.attach.image (fun p => s(c ⟨p.1, 0⟩, c ⟨p.1, (l_out p.1 p.2).succ⟩)) ⊆ M.edgeFinset := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨⟨i, hi⟩, _, rfl⟩
        exact mem_edgeFinset.mpr ⟨Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩,
          H_out'.ne_of_adj (hl_out i hi)⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_attach] at hc
      have hMeq : M.edgeFinset.card = M.edgeSet.ncard := by rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
      omega
    have hle := le_matchingNum_of_hasMatchingOfSize ⟨M, hMle, fun w => by convert hMdeg w, rfl⟩
    omega
  have hge_layer : ∀ h : ℕ, ∀ W : Finset (Fin N),
      countGe b h - X.card - W.card ≤
        ∑ i ∈ I_notX, if h ≤ b[i] ∧ Disjoint (starV i) W then 1 else 0 := by
    intro h W
    let I_h := (Finset.univ : Finset (Fin b.length)).filter (fun i => h ≤ b[i])
    let I_W := (Finset.univ : Finset (Fin b.length)).filter (fun i => ¬ Disjoint (starV i) W)
    have hIh_card : I_h.card = countGe b h := (countGe_eq_card_fin b h).symm
    have hIW_le : I_W.card ≤ W.card := by
      have hex : ∀ i ∈ I_W, ∃ w ∈ W, w ∈ starV i := fun i hi => by
        obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hi).2
        exact ⟨w, hw2, hw1⟩
      choose f hfW hfS using hex
      refine Finset.card_le_card_of_injOn (fun i => if hi : i ∈ I_W then f i hi else c ⟨i, 0⟩)
        (fun i hi => by
          have hi' := Finset.mem_coe.mp hi; dsimp only; rw [dif_pos hi']
          exact Finset.mem_coe.mpr (hfW i hi')) ?_
      intro i₁ hi₁ i₂ hi₂ hEq
      have hi₁' := Finset.mem_coe.mp hi₁; have hi₂' := Finset.mem_coe.mp hi₂
      dsimp only at hEq; rw [dif_pos hi₁', dif_pos hi₂'] at hEq
      by_contra hne
      exact Finset.disjoint_left.mp (hSV_disj i₁ i₂ hne) (hfS i₁ hi₁') (hEq ▸ hfS i₂ hi₂')
    have hsub : I_h \ (I_X ∪ I_W) ⊆ I_notX.filter (fun i => h ≤ b[i] ∧ Disjoint (starV i) W) := by
      intro i hi; rcases Finset.mem_sdiff.mp hi with ⟨hih, hnot⟩
      rw [Finset.mem_union, not_or] at hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot.1⟩,
        (Finset.mem_filter.mp hih).2, ?_⟩
      by_contra hnd; exact hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)
    have hc := Finset.card_le_card hsub
    have hsum_eq : (∑ i ∈ I_notX, if h ≤ b[i] ∧ Disjoint (starV i) W then 1 else 0) =
        (I_notX.filter (fun i => h ≤ b[i] ∧ Disjoint (starV i) W)).card := by
      rw [← Finset.sum_filter]; simp
    have hsdiff := Finset.le_card_sdiff (I_X ∪ I_W) I_h
    have hun := Finset.card_union_le I_X I_W
    rw [hsum_eq]; omega
  have hS_3 := hge_layer 3 U
  have hS_icc : ∑ h ∈ Finset.Icc 3 D, (countGe b h - X.card - (Us' h).card) ≤
      ∑ i ∈ I_notX, ∑ h ∈ Finset.Icc 3 D, if h ≤ b[i] ∧ Disjoint (starV i) (Us' h) then 1 else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun h _ => hge_layer h (Us' h))
  have hS_icc' : ∑ h ∈ Finset.Icc 3 D, (countGe b h - X.card - (if h ≤ D - 1 then (Us h).card else 0)) =
      ∑ h ∈ Finset.Icc 3 D, (countGe b h - X.card - (Us' h).card) :=
    Finset.sum_congr rfl (fun h _ => by simp only [Us']; split_ifs <;> simp)
  rw [hS_notU, hS_out] at hsum
  omega
private lemma countGe_sum_le_of_residual_degree {N D k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ 2)
    {R H_R : SimpleGraph (Fin N)} {K_star : Finset (Fin N)}
    (hRsub : ∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
    (hdeg : ∀ v : Fin N, H_R.degree v ≤ k)
    {a : List ℕ} (c : (starForestL a).Copy R) :
    (3 - k) * countGe a (k + 1) + ∑ h ∈ Finset.Icc 3 D, countGe a h ≤ K_star.card := by
  let starV : Fin a.length → Finset (Fin N) := fun i =>
    (Finset.univ : Finset (Fin (a[i] + 1))).image (fun l => c ⟨i, l⟩)
  have hSV_disj : ∀ i j : Fin a.length, i ≠ j → Disjoint (starV i) (starV j) := by
    intro i j hij; rw [Finset.disjoint_left]; intro w hwi hwj
    rcases Finset.mem_image.mp hwi with ⟨li, _, rfl⟩
    rcases Finset.mem_image.mp hwj with ⟨lj, _, hEq⟩
    exact hij (Sigma.ext_iff.mp (c.injective hEq.symm)).1
  have hper : ∀ i : Fin a.length,
      (if k + 1 ≤ a[i] then 3 - k else 0) + (∑ h ∈ Finset.Icc 3 D, if h ≤ a[i] then 1 else 0) ≤
        (starV i ∩ K_star).card := by
    intro i
    by_cases h3 : k + 1 ≤ a[i]
    · have hc0K : c ⟨i, 0⟩ ∈ K_star := by
        by_contra hnot
        have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => c ⟨i, l.succ⟩) ⊆ H_R.neighborFinset (c ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, _, rfl⟩
          have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
          exact (mem_neighborFinset ..).mpr ((hRsub _ _ hadj).resolve_left (fun h => hnot h.1))
        have hinj : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
            H_R.card_neighborFinset_eq_degree] at hc
        have := hdeg (c ⟨i, 0⟩); omega
      let L_out := (Finset.univ : Finset (Fin a[i])).filter (fun l => c ⟨i, l.succ⟩ ∉ K_star)
      have hLout_le : L_out.card ≤ k := by
        have hsub : L_out.image (fun l => c ⟨i, l.succ⟩) ⊆ H_R.neighborFinset (c ⟨i, 0⟩) := by
          intro w hw; rcases Finset.mem_image.mp hw with ⟨l, hl, rfl⟩
          have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)
          exact (mem_neighborFinset ..).mpr ((hRsub _ _ hadj).resolve_left (fun h => (Finset.mem_filter.mp hl).2 h.2))
        have hinj : Function.Injective (fun l : Fin a[i] => c ⟨i, l.succ⟩) := fun l₁ l₂ h =>
          Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj, H_R.card_neighborFinset_eq_degree] at hc
        exact le_trans hc (hdeg (c ⟨i, 0⟩))
      have hSV_card : (starV i).card = a[i] + 1 := by
        have hinj : Function.Injective (fun l : Fin (a[i] + 1) => c ⟨i, l⟩) := fun l₁ l₂ h =>
          eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2
        dsimp only [starV]
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hsdiff : (starV i \ K_star).card ≤ L_out.card := by
        have hsub : starV i \ K_star ⊆ L_out.image (fun l => c ⟨i, l.succ⟩) := by
          intro w hw; rcases Finset.mem_sdiff.mp hw with ⟨hwV, hwnK⟩
          rcases Finset.mem_image.mp hwV with ⟨k, _, rfl⟩
          revert hwnK; refine Fin.cases (fun hwnK => absurd hc0K hwnK) (fun l hwnK => ?_) k
          exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwnK⟩, rfl⟩
        exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
      have hpart := Finset.card_sdiff_add_card_inter (starV i) K_star
      have hsum_le : (∑ h ∈ Finset.Icc 3 D, if h ≤ a[i] then 1 else 0) ≤ a[i] - 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have hsub : (Finset.Icc 3 D).filter (fun h => h ≤ a[i]) ⊆ Finset.Icc 3 a[i] := fun h hh =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1, (Finset.mem_filter.mp hh).2⟩
        have hc := Finset.card_le_card hsub; rw [Nat.card_Icc] at hc; omega
      rw [if_pos h3]; omega
    · have hz : (∑ h ∈ Finset.Icc 3 D, if h ≤ a[i] then 1 else 0) = 0 :=
        Finset.sum_eq_zero (fun h hh => if_neg (fun h' => by have := (Finset.mem_Icc.mp hh).1; omega))
      rw [if_neg h3, hz]; omega
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hper i)
  rw [Finset.sum_add_distrib] at hsum
  have h1 : (∑ i : Fin a.length, if k + 1 ≤ a[i] then 3 - k else 0) =
      (3 - k) * countGe a (k + 1) := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    exact (countGe_eq_card_fin a (k + 1)).symm
  have h2 : (∑ i : Fin a.length, ∑ h ∈ Finset.Icc 3 D, if h ≤ a[i] then 1 else 0) =
      ∑ h ∈ Finset.Icc 3 D, countGe a h := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun h _ => by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; exact (countGe_eq_card_fin a h).symm)
  have hK : ∑ i : Fin a.length, (starV i ∩ K_star).card ≤ K_star.card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij =>
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (hSV_disj i j hij))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  omega
lemma a_top_deg2_c3_add_sum_le {N D : ℕ}
    {R H_R : SimpleGraph (Fin N)} {K_star : Finset (Fin N)}
    (hRsub : ∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
    (hdeg : ∀ v : Fin N, H_R.degree v ≤ 2)
    {a : List ℕ} (c : (starForestL a).Copy R) :
    countGe a 3 + ∑ h ∈ Finset.Icc 3 D, countGe a h ≤ K_star.card := by
  simpa only [Nat.reduceSub, Nat.reduceAdd, one_mul] using
    countGe_sum_le_of_residual_degree (k := 2) (D := D) (by decide) le_rfl hRsub hdeg c
lemma a_top_deg1_two_c2_add_sum_le {N D : ℕ}
    {R H_R : SimpleGraph (Fin N)} {K_star : Finset (Fin N)}
    (hRsub : ∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
    (hdeg : ∀ v : Fin N, H_R.degree v ≤ 1)
    {a : List ℕ} (c : (starForestL a).Copy R) :
    2 * countGe a 2 + ∑ h ∈ Finset.Icc 3 D, countGe a h ≤ K_star.card := by
  simpa only [Nat.reduceSub, Nat.reduceAdd] using
    countGe_sum_le_of_residual_degree (k := 1) (D := D) le_rfl (by decide) hRsub hdeg c
theorem leaf2_c2_inT_a_top_dichotomy {N D : ℕ}
    {G : SimpleGraph (Fin N)} {K_star X U : Finset (Fin N)}
    (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hUdeg : ∀ v : Fin N, (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U).degree v ≤ 2)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hnu_ab : matchingNum G ≤ a.length + b.length - 2)
    (hs_gt : K_star.card / 2 + X.card < a.length)
    (hr_lt : X.card < b.length)
    (hU_le : U.card ≤ b.length - X.card - 1) :
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) U
    let w_star := K_star.card / 2
    let t' := b.length - X.card
    (excessSum a + a.length + 2 * (t' - 1) ≤ 2 * w_star + 2 * U.card + H_2.edgeSet.ncard ∧
      excessSum a + 2 * a.length + 4 * (t' - 1) ≤ 2 * w_star + 1 + 4 * U.card + 2 * H_2.edgeSet.ncard ∧
      2 * (t' - 1) ≤ 2 * U.card + H_2.edgeSet.ncard ∧
      matchingNum H_2 + (t' - 1) ≤ U.card + H_2.edgeSet.ncard ∧
      countGe a 3 + ∑ h ∈ Finset.Icc 3 D, countGe a h ≤ 2 * w_star + 1) ∨
    (excessSum a + a.length + (t' - 1) ≤ w_star + X.card + 2 * U.card + H_2.edgeSet.ncard ∧
      tauK H_2 1 + (t' - 1) ≤ U.card + H_2.edgeSet.ncard ∧
      2 * countGe a 2 + ∑ h ∈ Finset.Icc 3 D, countGe a h ≤ 2 * w_star + 1) := by
  intro H_2 w_star t'
  set H := deleteVertsEdges (delIntEdges G K_star) X
  have hKcard : K_star.card = 2 * w_star + 1 := by
    have hodd := hK.hodd; rcases hodd with ⟨k, hk⟩; omega
  have hred_of : ∀ (W_B : Finset (Fin N)), W_B.card ≤ t' - 1 →
      ∃ (R : SimpleGraph (Fin N)),
        (∀ x y, R.Adj x y → (x ∈ K_star ∧ y ∈ K_star) ∨ (deleteVertsEdges H W_B).Adj x y) ∧
        Nonempty ((starForestL a).Copy R) := by
    intro W_B hWc
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧ ((x ∈ K_star ∧ y ∈ K_star) ∨ (deleteVertsEdges H W_B).Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨hx, hy⟩ => Or.inl ⟨hy, hx⟩) (fun h => Or.inr h.symm)⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr R (fun _ _ h => h.1) with hred | hblue
    · exact ⟨R, fun _ _ h => h.2, hred⟩
    · obtain ⟨cB⟩ := hblue; exfalso
      have hB_cov : ∀ x y, (G \ R).Adj x y →
          (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
          x ∈ X ∨ y ∈ X ∨ x ∈ W_B ∨ y ∈ W_B ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := by
        intro x y ⟨hGxy, hnotR⟩
        by_contra hno; push Not at hno
        rcases hno with ⟨_, hxX, hyX, hxW, hyW, _⟩
        by_cases hKxy : x ∈ K_star ∧ y ∈ K_star
        · exact hnotR ⟨hGxy, Or.inl hKxy⟩
        · exact hnotR ⟨hGxy, Or.inr ⟨⟨⟨hGxy, fun h => hKxy ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩, hxW, hyW⟩⟩
      have hle := blue_starForest_le_starCover hb hB_cov cB
      simp only [Finset.sum_empty, SimpleGraph.edgeSet_bot, Set.ncard_empty] at hle
      omega
  have hdel_union : ∀ (G0 : SimpleGraph (Fin N)) (S1 S2 : Finset (Fin N)),
      deleteVertsEdges G0 (S1 ∪ S2) = deleteVertsEdges (deleteVertsEdges G0 S1) S2 := by
    intro G0 S1 S2; ext x y
    simp only [deleteVertsEdges, Finset.mem_union, not_or]; tauto
  obtain ⟨U_2, hU2_le, _, hU2_e, hU2_end⟩ := greedy_peel_deg_ge H_2 (d_min := 2) (by omega) ((t' - 1) - U.card)
  set H_mid := deleteVertsEdges H_2 U_2
  have hU2_tot : (U ∪ U_2).card ≤ t' - 1 := le_trans (Finset.card_union_le ..) (by omega)
  have hHmid_eq : deleteVertsEdges H (U ∪ U_2) = H_mid := hdel_union H U U_2
  rcases hU2_end with hfull | hdeg1
  · left
    obtain ⟨R, hRsub, ⟨c⟩⟩ := hred_of (U ∪ U_2) hU2_tot
    have h1 := (red_Kstar_HR_edge_bounds (Ks₁ := ∅) (K_star := K_star)
      (H_R := deleteVertsEdges H (U ∪ U_2))
      (fun _ _ h => by rcases hRsub _ _ h with hK' | hH'; exact Or.inr (Or.inl hK'); exact Or.inr (Or.inr hH')) ha c).1
    simp only [Finset.sum_empty, List.drop_zero, hHmid_eq] at h1
    have h1ex := (red_Kstar_HR_extra_bounds (Ks₁ := ∅) (K_star := K_star)
      (H_R := deleteVertsEdges H (U ∪ U_2))
      (fun _ _ h => by rcases hRsub _ _ h with hK' | hH'; exact Or.inr (Or.inl hK'); exact Or.inr (Or.inr hH')) ha c).1
    simp only [Finset.sum_empty, List.drop_zero, hHmid_eq] at h1ex
    have hnu_split : matchingNum H_2 ≤ U_2.card + H_mid.edgeSet.ncard :=
      matchingNum_le_card_add_residual_edges H_2 U_2
    have hc3 := a_top_deg2_c3_add_sum_le (D := D) (R := R) (H_R := H_mid)
      (fun x y h => by rw [← hHmid_eq]; exact hRsub x y h)
      (fun v => le_trans (degree_le_of_le (deleteVertsEdges_le H_2 U_2)) (hUdeg v)) c
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · right
    set k₁ := (t' - 1) - U.card - U_2.card
    have hHmid_le_G : H_mid ≤ G := fun _ _ h => h.1.1.1.1
    have htau_le : tauK H_2 1 ≤ U_2.card :=
      Nat.sInf_le ⟨U_2, rfl, (hasABColoring_zero_iff _ 1).mpr hdeg1⟩
    by_cases hk₁_gt : H_mid.edgeSet.ncard < k₁
    · exfalso
      let R_K : SimpleGraph (Fin N) := inducedOn G K_star
      rcases hArr R_K (fun _ _ h => h.2.2) with hred | hblue
      · obtain ⟨c⟩ := hred
        have h1 := (red_Kstar_HR_extra_bounds (Ks₁ := ∅) (K_star := K_star)
          (H_R := (⊥ : SimpleGraph (Fin N)))
          (fun _ _ (h : R_K.Adj _ _) => Or.inr (Or.inl ⟨h.1, h.2.1⟩)) ha c).1
        simp only [Finset.sum_empty, List.drop_zero, SimpleGraph.edgeSet_bot, Set.ncard_empty, mul_zero, add_zero] at h1
        omega
      · obtain ⟨cB⟩ := hblue
        have hB_cov : ∀ x y, (G \ R_K).Adj x y →
            (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
            x ∈ X ∨ y ∈ X ∨ x ∈ U ∪ U_2 ∨ y ∈ U ∪ U_2 ∨ H_mid.Adj x y := by
          intro x y ⟨hGxy, hnotRK⟩
          by_contra hno; push Not at hno
          rcases hno with ⟨_, hxX, hyX, hxU, hyU, hnotM⟩
          have hKxy : ¬ (x ∈ K_star ∧ y ∈ K_star) := fun ⟨hx, hy⟩ => hnotRK ⟨hx, hy, hGxy⟩
          exact hnotM ⟨⟨⟨⟨hGxy, fun h => hKxy ⟨h.1, h.2.1⟩⟩, hxX, hyX⟩,
            fun h => hxU (Finset.mem_union_left _ h), fun h => hyU (Finset.mem_union_left _ h)⟩,
            fun h => hxU (Finset.mem_union_right _ h), fun h => hyU (Finset.mem_union_right _ h)⟩
        have hle := blue_starForest_le_starCover hb hB_cov cB
        simp only [Finset.sum_empty] at hle
        have hcU := Finset.card_union_le U U_2
        omega
    · push Not at hk₁_gt
      obtain ⟨U₁, hU₁_card, hHR_sum, hsmart⟩ := smart_u1_matching_bound_allKs hHmid_le_G hdeg1
        (Ks := [K_star]) (List.nodup_singleton K_star) (List.pairwise_singleton ..)
        (fun K hK => by rw [List.mem_singleton.mp hK]; exact hnuK) hk₁_gt
      set H_R := deleteVertsEdges H_mid U₁
      have hVall : ([K_star] : List (Finset (Fin N))).toFinset.biUnion id = K_star := by simp
      rw [hVall] at hsmart
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsmart
      have hHR_eq : deleteVertsEdges H (U ∪ U_2 ∪ U₁) = H_R := by rw [hdel_union, hdel_union]
      have hUc : (U ∪ U_2 ∪ U₁).card ≤ t' - 1 :=
        le_trans (Finset.card_union_le ..) (le_trans (Nat.add_le_add_right (Finset.card_union_le ..) _) (by omega))
      obtain ⟨R, hRsub, ⟨c⟩⟩ := hred_of (U ∪ U_2 ∪ U₁) hUc
      have hHR_deg1 : ∀ v, H_R.degree v ≤ 1 := fun v =>
        le_trans (degree_le_of_le (deleteVertsEdges_le H_mid U₁)) (hdeg1 v)
      have h2 := (red_Kstar_HR_edge_bounds (Ks₁ := ∅) (K_star := K_star)
        (H_R := deleteVertsEdges H (U ∪ U_2 ∪ U₁))
        (fun _ _ h => by rcases hRsub _ _ h with hK' | hH'; exact Or.inr (Or.inl hK'); exact Or.inr (Or.inr hH')) ha c).2
        (fun v => by rw [hHR_eq]; exact hHR_deg1 v)
      simp only [Finset.sum_empty, List.drop_zero, hHR_eq] at h2
      have hbdry_le : bdryEdgeCount H_R K_star ≤ H_R.edgeSet.ncard := by
        unfold bdryEdgeCount
        rw [← H_R.coe_edgeFinset, Set.ncard_coe_finset]
        exact Finset.card_le_card (Finset.filter_subset ..)
      have h2' : excessSum a + 2 * a.length + bdryEdgeCount H_R K_star ≤ 2 * w_star + 1 + 2 * H_R.edgeSet.ncard := by
        omega
      have hc2 := a_top_deg1_two_c2_add_sum_le (D := D) (R := R) (H_R := H_R)
        (fun x y h => by rw [← hHR_eq]; exact hRsub x y h) hHR_deg1 c
      have hmain_eq : excessSum a + a.length + (t' - 1) ≤ w_star + X.card + 2 * U.card + H_2.edgeSet.ncard := by
        rcases hsmart with hmatch | hbdry_eq
        · have hmatch' : w_star + k₁ + H_R.edgeSet.ncard ≤ a.length + (b.length - 1) - 1 + bdryEdgeCount H_R K_star := by
            have : a.length + b.length - 2 = a.length + (b.length - 1) - 1 := by omega
            have hsub : w_star + k₁ + H_R.edgeSet.ncard - bdryEdgeCount H_R K_star ≤ matchingNum G := hmatch
            omega
          omega
        · omega
      exact ⟨hmain_eq, by omega, by omega⟩
end Erdos561
end Mod282
