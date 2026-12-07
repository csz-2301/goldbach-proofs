import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M14
import Conjectures.Erdos.P561.M15
import Conjectures.Erdos.P561.M23
import Conjectures.Erdos.P561.M41
import Conjectures.Erdos.P561.M45
import Conjectures.Erdos.P561.M46
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod292
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem sub3b_setup
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d x₀ x_star : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hx₀S : x₀ ∈ S) (hx_S : x_star ∈ S)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcaD1 : countGe a_top D = 1) (hcb2 : countGe b_top 2 = 1)
    {K_star X : Finset (Fin N)}
    (hArr_F' : ArrowsFam (deleteVertsEdges (delIntEdges G K_star) X)
      (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0))
    {Us : ℕ → Finset (Fin N)}
    (hUs_deg_3D : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    (hc2_le_Δ : countGe a_top 2 ≤ K_star.card / 2 + X.card)
    (hax_le : (n.drop x_star).length ≤ K_star.card / 2)
    (hx_max' : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      (n.drop y).length ≤ K_star.card / 2 → y ≤ x_star)
    (hcbx2 : countGe (m.drop (d - x_star)) 2 = (a_top.length - (n.drop x_star).length) + 1)
    (hChitT : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW (shiftFam n m d S 0) h ∧
      (K_star.card / 2 + X.card) +
        layerW (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0) h <
        layerW (shiftFam n m d S 0) h)
    (hnot_out : ¬ ∀ h ∈ Finset.Icc 3 D \
      (Finset.Icc 3 D).filter (fun h =>
        K_star.card / 2 + X.card < (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1 ∧
        layerW (shiftFam n m d S 0) h ≤ (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1),
      layerW (shiftFam n m d S 0) h ≤ K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0)) :
    let F := shiftFam n m d S 0
    let w := K_star.card / 2; let r := X.card; let Δ := w + r
    let H_2 := deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)
    let Us' : ℕ → ℕ := fun h => if h ≤ D - 1 then (Us h).card else 0
    let C_T := (Finset.Icc 3 D).filter (fun h =>
      Δ + Us' h < layerW F h ∧ layerW F h ≤ (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1)
    let T_A := (Finset.Icc 3 D \ C_T).filter (fun h => Δ + Us' h < layerW F h)
    (a_top.length ≤ Δ + (Us 3).card + tauK H_2 1) ∧
    (Δ < a_top.length) ∧
    (T_A.Nonempty ∧ T_A ⊆ Finset.Icc 3 (D - 1)) ∧
    (∀ h ∈ T_A, layerW F h ≤ countGe a_top h + b_top.length - 1) ∧
    (∀ h ∈ T_A, 1 + r + (Us h).card < countGe a_top h) ∧
    (r < countGe a_top 3 ∧ r < b_top.length ∧ b_top.length ≤ w ∧ w + r + 2 ≤ countGe a_top 3 + b_top.length) ∧
    (1 ≤ ∑ h ∈ T_A, (layerW F h - Δ - Us' h) ∧
      1 ≤ ∑ h ∈ T_A, (countGe a_top h - 1 - r - (Us h).card) ∧
      (∑ h ∈ T_A, (layerW F h - Δ - Us' h)) + w ≤ b_top.length + ∑ h ∈ T_A, (countGe a_top h - 1 - r - (Us h).card)) := by
  intro F w r Δ H_2 Us' C_T T_A
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  have hF'_val : IsValidFam F' := isValidFam_shiftFam hn hm (d + Δ) (finsetAdd S (achievableSet [K_star] X)) 0
  have hW2_F' : layerW F' 2 ≤ (Us 3).card + tauK H_2 1 := by
    have h1 := layerW_two_le_tauK1 hF'_val hArr_F'
    have h2 := tauK_one_le_add_deleteVertsEdges H (Us 3)
    change layerW F' 2 ≤ tauK H 1 at h1; change tauK H 1 ≤ (Us 3).card + tauK H_2 1 at h2
    linarith only [h1, h2]
  have ha_len_le : a_top.length ≤ Δ + (Us 3).card + tauK H_2 1 := by
    by_cases hle : a_top.length ≤ Δ; · linarith only [hle]
    push Not at hle
    have hc1 : countGe a_top 1 = a_top.length := ns_countGe_one_eq_length ha_val
    have hdrop := sub3_layerW_drop_of_achievable hn hm hS hmem (h := 2) (u := 1) (v := 2)
      (by decide) le_rfl (by decide) (by decide) (sub3_delta_mem_achievable K_star X)
      (by rw [hc1]; exact hle) (by rw [hcb2, Nat.sub_self]; exact Nat.zero_lt_one)
    rw [hc1, hcb2] at hdrop; change a_top.length + 1 - 1 ≤ Δ + layerW F' 2 at hdrop
    clear * - hdrop hW2_F'; omega
  have hWh_cases := sub3_Wh_cases (D := D) hn hm hS hx₀S hx_S hmem hmem_x ha_eq hb_eq hb2 hcb2 hax_le hx_max'
  have hsp_pos : Δ < a_top.length := by
    rcases hChitT with ⟨h₀, hh₀I, hh₀C, hh₀T⟩
    change max (countGe a_top h₀ + b_top.length - 1) (countGe a_top (h₀ - 1)) < layerW F h₀ at hh₀C
    change Δ + layerW F' h₀ < layerW F h₀ at hh₀T
    rcases hWh_cases h₀ hh₀I with h1 | h2 | h3
    · change layerW F h₀ ≤ countGe a_top 2 at h1; clear * - h1 hh₀T hc2_le_Δ; omega
    · change layerW F h₀ ≤ countGe a_top h₀ + b_top.length - 1 at h2; clear * - h2 hh₀C; omega
    · change layerW F h₀ ≤ (n.drop x_star).length + countGe (m.drop (d - x_star)) h₀ - 1 at h3
      have hcb_le := ns_countGe_antitone (m.drop (d - x_star)) (show 2 ≤ h₀ by have := (Finset.mem_Icc.mp hh₀I).1; clear * - this; omega)
      clear * - h3 hh₀T hcb_le hcbx2 hax_le; omega
  have hF'_le_Us : ∀ h ∈ Finset.Icc 3 D, layerW F' h ≤ Us' h := fun h hh => by
    have hdic := layerW_F'_dichotomy (W_h := if h ≤ D - 1 then Us h else ∅) hn hm hS hArr_F'
      hx₀S hb_val ha_eq hb_eq hb2 hcb2 (Finset.mem_Icc.mp hh).1 (hUs_deg_3D h hh)
    rcases hdic with h1 | h2
    · have hEq : (if h ≤ D - 1 then Us h else ∅).card = Us' h := by dsimp only [Us']; split_ifs <;> simp
      change layerW F' h ≤ _ at h1; linarith only [h1, hEq]
    · have hca_le := ns_countGe_antitone a_top (show 2 ≤ h - 1 by have := (Finset.mem_Icc.mp hh).1; clear * - this; omega)
      change Δ + layerW F' h ≤ max (countGe a_top (h - 1)) (countGe a_top 2 - 1) at h2
      clear * - h2 hca_le hc2_le_Δ; omega
  have hTA_ne : T_A.Nonempty := by
    push Not at hnot_out
    rcases hnot_out with ⟨h₁, hh₁_sd, hgt⟩
    rcases Finset.mem_sdiff.mp hh₁_sd with ⟨hh₁I, hh₁_not⟩
    refine ⟨h₁, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hh₁I, fun hC => hh₁_not ?_⟩, hgt⟩⟩
    rcases (Finset.mem_filter.mp hC).2 with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨hh₁I, by clear * - h1 h2; omega, h2⟩
  have hTA_ub : ∀ h ∈ T_A, layerW F h ≤ countGe a_top h + b_top.length - 1 := fun h hh => by
    rcases Finset.mem_filter.mp hh with ⟨hsd, hgt⟩
    rcases Finset.mem_sdiff.mp hsd with ⟨hhI, hnotCT⟩
    have hnot_ax : (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1 < layerW F h := by
      by_contra hle; push Not at hle; exact hnotCT (Finset.mem_filter.mpr ⟨hhI, hgt, hle⟩)
    rcases hWh_cases h hhI with h1 | h2 | h3
    · change layerW F h ≤ countGe a_top 2 at h1; clear * - h1 hgt hc2_le_Δ; omega
    · exact h2
    · change layerW F h ≤ (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1 at h3; linarith only [h3, hnot_ax]
  have hTA_trap : ∀ h ∈ T_A,
      r < countGe a_top h ∧ countGe a_top h ≤ w ∧ r < b_top.length ∧ b_top.length ≤ w := fun h hh => by
    have hhI : h ∈ Finset.Icc 3 D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh).1).1
    have hgt : Δ + Us' h < layerW F h := (Finset.mem_filter.mp hh).2
    have hub := hTA_ub h hh
    have hF'h := hF'_le_Us h hhI
    have hca_pos : 1 ≤ countGe a_top h := le_trans (le_of_eq hcaD1.symm) (ns_countGe_antitone a_top (Finset.mem_Icc.mp hhI).2)
    have hbt_pos : 1 ≤ b_top.length := isValidSeq_length_pos hb_val
    have htr := single_K_trapped_bounds (K_star := K_star) (X := X) hca_pos hbt_pos
      (by clear * - hgt hub; omega) (fun y hyA hya hyb => by
        have hc1b : countGe b_top 1 = b_top.length := ns_countGe_one_eq_length hb_val
        have hdrop := sub3_layerW_drop_of_achievable hn hm hS hmem (h := h) (u := h) (v := 1)
          (by have := (Finset.mem_Icc.mp hhI).1; clear * - this; omega)
          (by have := (Finset.mem_Icc.mp hhI).1; clear * - this; omega) le_rfl
          (by have := (Finset.mem_Icc.mp hhI).1; clear * - this; omega) hyA hya (by rw [hc1b]; exact hyb)
        rw [hc1b] at hdrop; change countGe a_top h + b_top.length - 1 ≤ Δ + layerW F' h at hdrop
        clear * - hdrop hgt hub hF'h; omega)
    exact ⟨htr.1, htr.2.1, htr.2.2.1, htr.2.2.2⟩
  have hTA_sub_D1 : T_A ⊆ Finset.Icc 3 (D - 1) := fun h hh => by
    have hhI : h ∈ Finset.Icc 3 D := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh).1).1
    have hneD : h ≠ D := fun hEq => by
      have hhD : D ∈ T_A := hEq ▸ hh
      have hgt : Δ + Us' D < layerW F D := (Finset.mem_filter.mp hhD).2
      have hub := hTA_ub D hhD; rw [hcaD1] at hub
      have htw := (hTA_trap D hhD).2.2.2
      clear * - hgt hub htw; omega
    rcases Finset.mem_Icc.mp hhI with ⟨h3, hleD⟩
    exact Finset.mem_Icc.mpr ⟨h3, (Nat.le_sub_iff_add_le ((by decide : 1 ≤ 4).trans hD)).2
      (Nat.succ_le_of_lt (lt_of_le_of_ne hleD hneD))⟩
  have hTA_gt : ∀ h ∈ T_A, 1 + r + (Us h).card < countGe a_top h := fun h hh => by
    have hgt : Δ + Us' h < layerW F h := (Finset.mem_filter.mp hh).2
    have hD1 : h ≤ D - 1 := (Finset.mem_Icc.mp (hTA_sub_D1 hh)).2
    have hu : Us' h = (Us h).card := if_pos hD1
    have hub := hTA_ub h hh; have htw := (hTA_trap h hh).2.2.2
    clear * - hgt hu hub htw; omega
  have ⟨h0, hh0⟩ := hTA_ne
  have htrap0 := hTA_trap h0 hh0
  have hc3_ge0 : countGe a_top h0 ≤ countGe a_top 3 := ns_countGe_antitone a_top (Finset.mem_Icc.mp (hTA_sub_D1 hh0)).1
  have hgt0 : Δ + Us' h0 < layerW F h0 := (Finset.mem_filter.mp hh0).2
  have hub0 := hTA_ub h0 hh0
  have htr_c3t : r < countGe a_top 3 ∧ r < b_top.length ∧ b_top.length ≤ w ∧ w + r + 2 ≤ countGe a_top 3 + b_top.length :=
    ⟨by clear * - htrap0 hc3_ge0; omega, htrap0.2.2.1, htrap0.2.2.2, by clear * - hgt0 hub0 hc3_ge0; omega⟩
  have hEA_pos : 1 ≤ ∑ h ∈ T_A, (layerW F h - Δ - Us' h) := by
    have h1 := Finset.single_le_sum (f := fun h => layerW F h - Δ - Us' h) (fun _ _ => Nat.zero_le _) hh0
    exact le_trans (by clear * - hgt0; omega) h1
  have hET_pos : 1 ≤ ∑ h ∈ T_A, (countGe a_top h - 1 - r - (Us h).card) := by
    have h1 := Finset.single_le_sum (f := fun h => countGe a_top h - 1 - r - (Us h).card) (fun _ _ => Nat.zero_le _) hh0
    have h2 := hTA_gt h0 hh0
    exact le_trans (by clear * - h2; omega) h1
  have hEA_ET : (∑ h ∈ T_A, (layerW F h - Δ - Us' h)) + w ≤ b_top.length + ∑ h ∈ T_A, (countGe a_top h - 1 - r - (Us h).card) := by
    have hpt : ∀ h ∈ T_A, (layerW F h - Δ - Us' h) + (w - b_top.length) ≤ countGe a_top h - 1 - r - (Us h).card := fun h hh => by
      have hD1 : h ≤ D - 1 := (Finset.mem_Icc.mp (hTA_sub_D1 hh)).2
      have hu : Us' h = (Us h).card := if_pos hD1
      have hgt : Δ + Us' h < layerW F h := (Finset.mem_filter.mp hh).2
      have hub := hTA_ub h hh; have htw := htr_c3t.2.2.1
      clear * - hu hgt hub htw; omega
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum
    have hmul : w - b_top.length ≤ T_A.card * (w - b_top.length) :=
      Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr hTA_ne)
    have htw := htr_c3t.2.2.1
    clear * - hsum hmul htw; omega
  exact ⟨ha_len_le, hsp_pos, ⟨hTA_ne, hTA_sub_D1⟩, hTA_ub, hTA_gt, htr_c3t, ⟨hEA_pos, hET_pos, hEA_ET⟩⟩
end Erdos561
end Mod292
section Mod293
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma sub3b_norm_reg
    {w r sp t g ax1 U nu_out b2 EC cb3 eb3 : ℕ} {C_T : Finset ℕ}
    (hax1 : ax1 + g + 1 = w)
    (hreg4 :
      (w - g - 1 ≥ r + U ∧ w - g - 1 ≤ r + U + nu_out ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r ≤ 3 + b2 + 2 * nu_out) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 5 + 2 * U + b2 + 2 * nu_out)) ∨
      (w - g - 1 > r + U + nu_out ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 3 * r + 3 * g + 2 * EC + U ≤ w + nu_out + b2) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * r + g + 2 * cb3 + 2 * EC ≤ w + U + nu_out + b2 + 2)) ∨
      (w - g - 1 ≥ r ∧ w - g - 1 < r + U ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 3 + 2 * U + b2 + 2 * nu_out ∧
          2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 5 + 2 * g + r + 4 * U + b2 + 2 * nu_out)) ∨
      (w - g - 1 < r ∧
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + (w - g - 1) ≤ 3 + 2 * U + b2 + 2 * nu_out))) :
    (3 ∈ C_T →
      (r + U + g + 1 ≤ w ∧ w ≤ g + 1 + r + U + nu_out ∧ 2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r ≤ 3 + b2 + 2 * nu_out) ∨
      (r + U + nu_out + g + 2 ≤ w ∧ 2 * sp + 2 * t + 3 * r + 3 * g + 2 * EC + U ≤ w + nu_out + b2) ∨
      (r + g + 1 ≤ w ∧ w ≤ g + r + U ∧ 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out) ∨
      (w ≤ g + r ∧ 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 3 + 2 * U + b2 + 2 * nu_out)) ∧
    (3 ∉ C_T →
      (r + U + g + 1 ≤ w ∧ w ≤ g + 1 + r + U + nu_out ∧ 2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 5 + 2 * U + b2 + 2 * nu_out) ∨
      (r + U + nu_out + g + 2 ≤ w ∧ 2 * sp + 2 * t + 2 * r + g + 2 * cb3 + 2 * EC ≤ w + U + nu_out + b2 + 2) ∨
      (r + g + 1 ≤ w ∧ w ≤ g + r + U ∧ 2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 3 + 2 * U + b2 + 2 * nu_out ∧
        2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 5 + 2 * g + r + 4 * U + b2 + 2 * nu_out) ∨
      (w ≤ g + r ∧ 2 * sp + 2 * t + 2 * eb3 + 2 * EC + ax1 ≤ 3 + 2 * U + b2 + 2 * nu_out)) := by
  have heq : w - g - 1 = ax1 := by clear * - hax1; omega
  rw [heq] at hreg4
  refine ⟨fun h3C => ?_, fun h3C => ?_⟩
  · rcases hreg4 with ⟨h1, h2, h3, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, h2, _⟩
    · exact Or.inl ⟨by clear * - h1 hax1; omega, by clear * - h2 hax1; omega, h3 h3C⟩
    · exact Or.inr (Or.inl ⟨by clear * - h1 hax1; omega, h2 h3C⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by clear * - h1 hax1; omega, by clear * - h2 hax1; omega, h3 h3C⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by clear * - h1 hax1; omega, h2 h3C⟩))
  · rcases hreg4 with ⟨h1, h2, _, h4⟩ | ⟨h1, _, h3⟩ | ⟨h1, h2, _, h4⟩ | ⟨h1, _, h3⟩
    · exact Or.inl ⟨by clear * - h1 hax1; omega, by clear * - h2 hax1; omega, h4 h3C⟩
    · exact Or.inr (Or.inl ⟨by clear * - h1 hax1; omega, h3 h3C⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by clear * - h1 hax1; omega, by clear * - h2 hax1; omega, (h4 h3C).1, (h4 h3C).2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by clear * - h1 hax1; omega, h3 h3C⟩))
theorem gap3_leaf2_sub3b
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d x₀ x_star : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hx₀S : x₀ ∈ S) (hx_S : x_star ∈ S)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hmem_x : (n.drop x_star, m.drop (d - x_star)) ∈ shiftFam n m d S 0)
    (ha_eq : a_top = n.drop x₀) (hb_eq : b_top = m.drop (d - x₀))
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcaD1 : countGe a_top D = 1) (hcb2 : countGe b_top 2 = 1) (hbt_ge2 : 2 ≤ b_top.length)
    (hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2)
    (hW1_eq : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (hW2_max : layerW (shiftFam n m d S 0) 2 ≤ max (countGe a_top 2 + b_top.length - 1) a_top.length)
    {K_star X : Finset (Fin N)} (hK : OddDegDComp G D K_star)
    (hnuK : matchingNum (inducedOn G K_star) = K_star.card / 2)
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdges G K_star) X).degree v ≤ D - 1)
    (hG_lb : D * (K_star.card / 2 + X.card) + (D - bdryDef G D K_star) / 2 +
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard ≤ G.edgeSet.ncard)
    (hWtop : layerW (shiftFam n m d S 0) (D + 1) ≤ (D - bdryDef G D K_star) / 2)
    (hW1' : layerW (shiftFam n m d S 0) (D + 1) ≤ 1)
    (hArr_F' : ArrowsFam (deleteVertsEdges (delIntEdges G K_star) X)
      (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0))
    {Us : ℕ → Finset (Fin N)}
    (hUs_mono : ∀ h ∈ Finset.Icc 3 (D - 1), Us (h + 1) ⊆ Us h)
    (hUs_deg_3D : ∀ h ∈ Finset.Icc 3 D, ∀ w : Fin N,
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (if h ≤ D - 1 then Us h else ∅)).degree w ≤ h - 1)
    (hUs_e : 2 * (Us 3).card + (∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card) +
      (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)).edgeSet.ncard ≤
      (deleteVertsEdges (delIntEdges G K_star) X).edgeSet.ncard)
    (hc2_le_Δ : countGe a_top 2 ≤ K_star.card / 2 + X.card)
    (hax_le : (n.drop x_star).length ≤ K_star.card / 2)
    (hx_max' : ∀ y ∈ S, x₀ < y → (n.drop y, m.drop (d - y)) ∈ shiftFam n m d S 0 →
      (n.drop y).length ≤ K_star.card / 2 → y ≤ x_star)
    (hbx_len : (n.drop x_star).length + (m.drop (d - x_star)).length = a_top.length + b_top.length)
    (hcbx2 : countGe (m.drop (d - x_star)) 2 = (a_top.length - (n.drop x_star).length) + 1)
    (hbx_leD : ∀ i : Fin (m.drop (d - x_star)).length, (m.drop (d - x_star))[i] ≤ D)
    (hChitT : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1)) < layerW (shiftFam n m d S 0) h ∧
      (K_star.card / 2 + X.card) +
        layerW (shiftFam n m (d + (K_star.card / 2 + X.card)) (finsetAdd S (achievableSet [K_star] X)) 0) h <
        layerW (shiftFam n m d S 0) h)
    (hW2_tau : layerW (shiftFam n m d S 0) 2 ≤ K_star.card / 2 + X.card + (Us 3).card +
      tauK (deleteVertsEdges (deleteVertsEdges (delIntEdges G K_star) X) (Us 3)) 1)
    (hnot_out : ¬ ∀ h ∈ Finset.Icc 3 D \
      (Finset.Icc 3 D).filter (fun h =>
        K_star.card / 2 + X.card < (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1 ∧
        layerW (shiftFam n m d S 0) h ≤ (n.drop x_star).length + countGe (m.drop (d - x_star)) h - 1),
      layerW (shiftFam n m d S 0) h ≤ K_star.card / 2 + X.card + (if h ≤ D - 1 then (Us h).card else 0)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w := K_star.card / 2; set r := X.card; set Δ := w + r
  set H := deleteVertsEdges (delIntEdges G K_star) X
  set H_2 := deleteVertsEdges H (Us 3); set H_out := deleteVertsEdges H_2 K_star
  set a_x := n.drop x_star; set b_x := m.drop (d - x_star)
  have hΔ : Δ = w + r := rfl
  have hF_val : IsValidFam F := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  have hax_val : IsValidSeq a_x := (hF_val _ hmem_x).1
  have hbx_val : IsValidSeq b_x := (hF_val _ hmem_x).2
  have hH2_deg2 : ∀ v : Fin N, H_2.degree v ≤ 2 := fun v => by
    have h := hUs_deg_3D 3 (Finset.mem_Icc.mpr ⟨le_rfl, by linarith only [hD]⟩) v
    rwa [if_pos (Nat.le_sub_of_add_le hD)] at h
  have hUs_deg_D1 : ∀ h ∈ Finset.Icc 3 (D - 1), ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1 := fun h hh v => by
    have h1 := hUs_deg_3D h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; clear * - this; omega⟩) v
    rwa [if_pos (Finset.mem_Icc.mp hh).2] at h1
  obtain ⟨ha_len_le, hsp_pos, ⟨hTA_ne, hTA_sub_D1⟩, hTA_ub, hTA_gt, htr_c3t, ⟨hEA_pos, hET_pos, hEA_ET⟩⟩ :=
    sub3b_setup hD hn hm hS hx₀S hx_S hmem hmem_x ha_eq hb_eq hb2 hcaD1 hcb2 hArr_F'
      hUs_deg_3D hc2_le_Δ hax_le hx_max' hcbx2 hChitT hnot_out
  let Us' : ℕ → ℕ := fun h => if h ≤ D - 1 then (Us h).card else 0
  let C_T := (Finset.Icc 3 D).filter (fun h => Δ + Us' h < layerW F h ∧ layerW F h ≤ a_x.length + countGe b_x h - 1)
  let T_A := (Finset.Icc 3 D \ C_T).filter (fun h => Δ + Us' h < layerW F h)
  change a_top.length ≤ Δ + (Us 3).card + tauK H_2 1 at ha_len_le
  change Δ < a_top.length at hsp_pos
  change T_A.Nonempty at hTA_ne; change T_A ⊆ Finset.Icc 3 (D - 1) at hTA_sub_D1
  change ∀ h ∈ T_A, layerW F h ≤ countGe a_top h + b_top.length - 1 at hTA_ub
  change ∀ h ∈ T_A, 1 + r + (Us h).card < countGe a_top h at hTA_gt
  change r < countGe a_top 3 ∧ r < b_top.length ∧ b_top.length ≤ w ∧ w + r + 2 ≤ countGe a_top 3 + b_top.length at htr_c3t
  have hCT_sub : C_T ⊆ Finset.Icc 3 D := Finset.filter_subset ..
  have hTA_sub : T_A ⊆ Finset.Icc 3 D := Subset.trans (Finset.filter_subset ..) Finset.sdiff_subset
  have hCT_TA_disj : Disjoint C_T T_A :=
    Finset.disjoint_left.mpr (fun h hh1 hh2 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh2).1).2 hh1)
  have hCT_gt : ∀ h ∈ C_T, w + r + (if h ≤ D - 1 then (Us h).card else 0) < a_x.length + countGe b_x h - 1 := fun h hh => by
    rcases (Finset.mem_filter.mp hh).2 with ⟨h1, h2⟩; exact lt_of_lt_of_le h1 h2
  set sp := a_top.length - Δ; set t := b_top.length; set c2 := countGe a_top 2; set c3 := countGe a_top 3
  set g := w - a_x.length; set ax1 := a_x.length - 1; set U_c := (Us 3).card
  set e := H_2.edgeSet.ncard; set nu := matchingNum H_2; set tau1 := tauK H_2 1
  set nu_out := matchingNum H_out; set tau1_out := tauK H_out 1
  set b2 := bdryEdgeCount H_2 K_star; set bdef := bdryDef G D K_star; set Dm2 := D - 2
  set slack := (D - bdef) / 2 - layerW F (D + 1); set W2 := layerW F 2; set W3 := layerW F 3
  set cb3 := countGe b_x 3; set eb3 := cb3 - r - U_c
  set EC := ∑ h ∈ C_T, (a_x.length + countGe b_x h - 1 - Δ - Us' h)
  set EA := ∑ h ∈ T_A, (layerW F h - Δ - Us' h)
  set ET := ∑ h ∈ T_A, (countGe a_top h - 1 - r - (Us h).card)
  set UA := ∑ h ∈ T_A, Us' h
  set Sca := ∑ h ∈ Finset.Icc 3 D, countGe a_top h
  change 1 ≤ EA at hEA_pos; change 1 ≤ ET at hET_pos; change EA + w ≤ t + ET at hEA_ET
  change W2 ≤ w + r + U_c + tau1 at hW2_tau
  change layerW F 1 = a_top.length + b_top.length - 1 at hW1_eq
  change layerW F (D + 1) ≤ (D - bdryDef G D K_star) / 2 at hWtop
  change layerW F (D + 1) ≤ 1 at hW1'
  have hax_pos : 1 ≤ a_x.length := isValidSeq_length_pos hax_val
  have hsp_add : sp + w + r = a_top.length := by
    have : sp + Δ = a_top.length := Nat.sub_add_cancel (le_of_lt hsp_pos); linarith only [this, hΔ]
  have hax1_eq : ax1 + g + 1 = w := by
    have h1 : g + a_x.length = w := Nat.sub_add_cancel hax_le
    have h2 : ax1 + 1 = a_x.length := Nat.sub_add_cancel hax_pos
    linarith only [h1, h2]
  have hg1 : g + 1 ≤ w := by linarith only [hax1_eq]
  have hD2 : 2 ≤ Dm2 := Nat.le_sub_of_add_le hD
  have hsp1 : 1 ≤ sp := Nat.sub_pos_of_lt hsp_pos
  have hsp_U : sp ≤ U_c + tau1 := Nat.sub_le_iff_le_add'.mpr (by linarith only [ha_len_le, hΔ])
  have hc3_c2 : c3 ≤ c2 := ns_countGe_antitone a_top (by decide)
  have hca_ge1 : ∀ h ∈ Finset.Icc 3 D, 1 ≤ countGe a_top h := fun h hh =>
    le_trans (le_of_eq hcaD1.symm) (ns_countGe_antitone a_top (Finset.mem_Icc.mp hh).2)
  have hW2_disj : W2 + 1 ≤ c2 + t ∨ W2 ≤ w + r + sp := by
    change W2 ≤ max (c2 + t - 1) a_top.length at hW2_max
    rcases le_max_iff.mp hW2_max with h1 | h2
    · left; have hsub := Nat.sub_add_cancel (show 1 ≤ c2 + t by clear * - htr_c3t hc3_c2; omega); linarith only [h1, hsub]
    · right; linarith only [h2, hsp_add]
  have hcb3_ub : cb3 ≤ sp + r + g + 1 := by
    have h1 : cb3 ≤ countGe b_x 2 := ns_countGe_antitone b_x (by decide)
    change countGe b_x 2 = (a_top.length - a_x.length) + 1 at hcbx2
    have h3 : g + a_x.length = w := Nat.sub_add_cancel hax_le
    have h5 : (a_top.length - a_x.length) + a_x.length = a_top.length := Nat.sub_add_cancel (by linarith only [hsp_add, h3])
    linarith only [h1, hcbx2, hsp_add, h3, h5]
  have heb3_1 : cb3 ≤ r + U_c + eb3 := by clear * -; omega
  have heb3_2 : eb3 ≤ cb3 := by clear * -; omega
  have heb3_ub : eb3 ≤ 2 * g + 2 := by
    have h1 := leaf2_bx_eh_ub hK hUs_deg_3D hax_val (hG _ hmem_x) hax_le 3
      (Finset.mem_Icc.mpr ⟨le_rfl, by linarith only [hD]⟩)
    rw [if_pos (Nat.le_sub_of_add_le hD)] at h1; change eb3 ≤ 2 * (g + 1) at h1; linarith only [h1]
  obtain ⟨⟨htau_nu, hnt, he_ub⟩, ⟨hnu_out_le, hnu_bd, he_lo_out, he_ub_out⟩,
    ⟨hb2_bdef, hbdef_Dm2, hslack, hnuG⟩⟩ :=
    sub3b_graph_bounds_base hD hK hnuK hH2_deg2 hbt_ge2 hnu_ab hsp_pos hW1' hWtop
  change tau1 ≤ nu at htau_nu; change nu + tau1 ≤ e at hnt; change e ≤ nu + 2 * tau1 at he_ub
  change nu_out ≤ nu at hnu_out_le; change nu ≤ nu_out + b2 at hnu_bd
  change nu_out + b2 ≤ e at he_lo_out; change e ≤ b2 + nu_out + 2 * tau1 at he_ub_out
  change b2 ≤ bdef at hb2_bdef; change bdef ≤ Dm2 at hbdef_Dm2
  change Dm2 ≤ 2 * slack + bdef at hslack; change nu_out + 2 ≤ r + sp + t at hnuG
  obtain ⟨htau1o_le, htau1o_nu, he_lo_o2, he_ub_o2⟩ := sub3b_Hout_tau1_bounds hH2_deg2
  change tau1_out ≤ tau1 at htau1o_le; change tau1_out ≤ nu_out at htau1o_nu
  change nu_out + tau1_out + b2 ≤ e at he_lo_o2; change e ≤ b2 + nu_out + 2 * tau1_out at he_ub_o2
  obtain ⟨hET1, hET2, hET3⟩ := sub3b_ET_RV1_RH_bounds hD hK hUs_deg_D1 ha_val hb_val hb2
    (hG _ hmem) hsp_pos hTA_sub_D1 hET_pos
  change 2 * sp + 2 * t + ET + 2 * tau1 ≤ 2 * U_c + 2 * e + 1 at hET1
  change 2 * sp + 2 * t + ET ≤ 2 * U_c + 2 * nu + 3 at hET2
  change 2 * sp + ET + 1 ≤ 2 * U_c + 2 * tau1 at hET3
  have hTA_bounds := sub3_TA_sum_bounds hD htr_c3t.2.2.1 hTA_sub hca_ge1
    (fun h hh => (Finset.mem_filter.mp hh).2) hTA_ub
  have h3D_bounds := sub3_sum_3D_bounds (Δ := Δ) hD hCT_sub hTA_sub hCT_TA_disj
    (fun h hh => (Finset.mem_filter.mp hh).2.2)
    (fun h hh hC hA => by by_contra hgt; push Not at hgt; exact hA (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hh, hC⟩, hgt⟩))
  have hLF_eq : targetLFam F = layerW F 1 + W2 + (∑ h ∈ Finset.Icc 3 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by clear * - hD; ext x; simp; omega, Finset.sum_insert (by simp),
        show Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) by clear * - hD; ext x; simp; omega,
        Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
  have hsum_Us_eq : ∑ h ∈ Finset.Icc 3 D, Us' h = ∑ h ∈ Finset.Icc 3 (D - 1), (Us h).card := by
    have hsp : Finset.Icc 3 D = insert D (Finset.Icc 3 (D - 1)) := by clear * - hD; ext x; simp; omega
    have hDnm : D ∉ Finset.Icc 3 (D - 1) := by
      simp only [Finset.mem_Icc, not_and, not_le]; intro _; exact Nat.sub_lt (by linarith only [hD]) Nat.zero_lt_one
    have hUsD : Us' D = 0 := if_neg (by intro hle; exact Nat.not_lt.mpr hle (Nat.sub_lt (by linarith only [hD]) Nat.zero_lt_one))
    rw [hsp, Finset.sum_insert hDnm, hUsD, zero_add]
    exact Finset.sum_congr rfl (fun h hh => if_pos (Finset.mem_Icc.mp hh).2)
  have hUs3_eq : Us' 3 = U_c := if_pos (Nat.le_sub_of_add_le hD)
  have hD_mul : D * Δ = 2 * Δ + Dm2 * Δ := by
    calc D * Δ = (2 + Dm2) * Δ := by rw [Nat.add_sub_of_le (by linarith only [hD])]
      _ = 2 * Δ + Dm2 * Δ := Nat.add_mul ..
  have hD_mul3 : D * Δ = 3 * Δ + (D - 3) * Δ := by
    calc D * Δ = (3 + (D - 3)) * Δ := by rw [Nat.add_sub_of_le (by linarith only [hD])]
      _ = 3 * Δ + (D - 3) * Δ := Nat.add_mul ..
  have hG_lb' : D * Δ + (D - bdef) / 2 + (2 * U_c + (∑ h ∈ Finset.Icc 3 D, Us' h) + e) ≤ G.edgeSet.ncard := by
    rw [hsum_Us_eq]; linarith only [hG_lb, hUs_e]
  have hW1_add : layerW F 1 + 1 = w + r + sp + t := by
    have h2 : (a_top.length + t - 1) + 1 = a_top.length + t := Nat.sub_add_cancel (by linarith only [hbt_ge2])
    linarith only [hW1_eq, h2, hsp_add]
  have hslack_add : layerW F (D + 1) + slack = (D - bdef) / 2 := Nat.add_sub_of_le hWtop
  have hclose_std : sp + t + W2 + EC + EA ≤ w + r + 2 * U_c + e + slack + 1 → targetLFam F ≤ G.edgeSet.ncard := fun hcore => by
    have h4 := h3D_bounds.1; change _ ≤ Dm2 * Δ + _ + EC + EA at h4
    linarith only [hLF_eq, hG_lb', hD_mul, hW1_add, hslack_add, h4, hcore, hΔ]
  have hclose_W3 : 3 ∉ C_T → 3 ∉ T_A →
      sp + t + W2 + W3 + EC + EA ≤ 2 * w + 2 * r + 3 * U_c + e + slack + 1 →
      targetLFam F ≤ G.edgeSet.ncard := fun h3nC h3nA hcore => by
    have h4 := h3D_bounds.2 h3nC h3nA; rw [hUs3_eq] at h4; change _ + U_c ≤ (D - 3) * Δ + _ + _ + EC + EA at h4
    linarith only [hLF_eq, hG_lb', hD_mul3, hW1_add, hslack_add, h4, hcore, hΔ]
  have hTA_p := hTA_bounds.2 hTA_ne
  have h3inTA_p : 3 ∈ T_A → EA + UA + Dm2 + w + r ≤ t + Sca ∧ U_c ≤ UA ∧ w + r + U_c + 2 ≤ c3 + t := fun h3A => by
    have := hTA_p.2.1 h3A; rwa [hUs3_eq] at this
  have h3outTA_p : 3 ∉ T_A → EA + UA + Dm2 + c3 + w + r ≤ t + Sca + 1 := hTA_p.2.2
  have h3out_le : 3 ∉ C_T → 3 ∉ T_A → W3 ≤ w + r + U_c ∧ 3 ≤ Dm2 := fun h3C h3A => by
    refine ⟨?_, ?_⟩
    · by_contra hgt; push Not at hgt
      exact h3A (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by linarith only [hD]⟩, h3C⟩,
        by change Δ + Us' 3 < W3; rwa [hUs3_eq]⟩)
    · have ⟨h0, hh0⟩ := hTA_ne
      have hne3 : h0 ≠ 3 := fun heq => h3A (heq ▸ hh0)
      rcases Finset.mem_Icc.mp (hTA_sub_D1 hh0) with ⟨h3, hD1⟩; clear * - hne3 h3 hD1 hD; omega
  have hWh_cases := sub3_Wh_cases (D := D) hn hm hS hx₀S hx_S hmem hmem_x ha_eq hb_eq hb2 hcb2 hax_le hx_max'
  have hW3_max : W3 ≤ c2 ∨ W3 + 1 ≤ c3 + t ∨ W3 + g + 1 ≤ w + cb3 := by
    rcases hWh_cases 3 (Finset.mem_Icc.mpr ⟨le_rfl, by linarith only [hD]⟩) with h1 | h2 | h3
    · exact Or.inl h1
    · right; left; have h2' : c3 + t - 1 + 1 = c3 + t := Nat.sub_add_cancel (by clear * - htr_c3t; omega); linarith only [h2, h2']
    · right; right; change W3 ≤ a_x.length + cb3 - 1 at h3
      have h1 : g + a_x.length = w := Nat.sub_add_cancel hax_le
      have h2' : a_x.length + cb3 - 1 + 1 = a_x.length + cb3 := Nat.sub_add_cancel (by linarith only [hax_pos])
      linarith only [h3, h1, h2']
  by_cases hCT_e : C_T = ∅
  · have hEC0 : EC = 0 := by simp [EC, hCT_e]
    have h3C : 3 ∉ C_T := by rw [hCT_e]; exact Finset.notMem_empty 3
    by_cases hU_small : U_c + r + 1 ≤ t
    · have hU_le_t' : (Us 3).card ≤ b_top.length - X.card - 1 := by clear * - hU_small; omega
      obtain ⟨_, _, _, hatop⟩ := sub3_graph_bounds hD ha_val hb_val haD hbt_ge2 (hG _ hmem) hnu_ab
        hK hnuK hH2_deg2 hWtop hW1' hsp_pos htr_c3t.2.1 hU_le_t'
      obtain ⟨hma1, hma2⟩ := sub3b_master_a_smallU hD hK hUs_mono hUs_deg_3D ha_val hb_val (hG _ hmem) hsp_pos hU_small
      have hce := sub3b_arith_CT_empty_smallU (UA := UA) (W3 := W3) hD2 hsp1 hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
        htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj htau_nu hnt he_ub hnu_out_le hnu_bd
        he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG
        hEA_pos hEA_ET hET1 hET2 hET3 hU_small hma1 hma2 hatop
      by_cases h3A : 3 ∈ T_A
      · have h3p := h3inTA_p h3A; exact hclose_std (by have := hce.1 h3p.1 h3p.2.1 h3p.2.2; linarith only [this, hEC0])
      · exact hclose_W3 h3C h3A (by have := hce.2 (h3outTA_p h3A) (h3out_le h3C h3A).1; linarith only [this, hEC0])
    · have hlargeU : t ≤ r + U_c := by clear * - hU_small; omega
      obtain ⟨hLU1, hLU2, hLU3, hLU4⟩ := sub3b_largeU_bounds hD hK hHdeg hUs_deg_3D ha_val hb_val haD
        (hG _ hmem) hsp_pos htr_c3t.2.1 hlargeU hTA_sub_D1 hTA_ne hTA_gt
      have hce := sub3b_arith_CT_empty_largeU (W3 := W3) hD2 hsp1 hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
        htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj htau_nu hnt he_ub hnu_out_le hnu_bd
        he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG
        hEA_pos hEA_ET hET1 hET2 hET3 hlargeU hLU1 hLU2 hLU3 hLU4
      by_cases h3A : 3 ∈ T_A
      · exact hclose_std (by have := hce.1 (h3inTA_p h3A).2.2; linarith only [this, hEC0])
      · exact hclose_W3 h3C h3A (by have := hce.2 (h3out_le h3C h3A).1; linarith only [this, hEC0])
  have hCT_ne : C_T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCT_e
  have hEC_pos : 1 ≤ EC := by
    have ⟨h0, hh0⟩ := hCT_ne
    have h1 := Finset.single_le_sum (f := fun h => a_x.length + countGe b_x h - 1 - Δ - Us' h) (fun _ _ => Nat.zero_le _) hh0
    have hgt := hCT_gt h0 hh0; change Δ + Us' h0 < a_x.length + countGe b_x h0 - 1 at hgt
    exact le_trans (by clear * - hgt; omega) h1
  have hcb3_in : 3 ∈ C_T → g + r + U_c + 2 ≤ cb3 := fun h3C => by
    have hgt := hCT_gt 3 h3C; rw [if_pos (Nat.le_sub_of_add_le hD)] at hgt; clear * - hgt hax1_eq; omega
  have hcb3_out : g + r + 2 ≤ cb3 := by
    have ⟨h0, hh0⟩ := hCT_ne
    have hgt := hCT_gt h0 hh0
    have hle := ns_countGe_antitone b_x (Finset.mem_Icc.mp (hCT_sub hh0)).1
    clear * - hgt hle hax1_eq; omega
  by_cases hcase1A : ax1 ≤ r + U_c + nu
  · have h1A : w ≤ g + 1 + r + U_c + nu := by clear * - hcase1A hax1_eq; omega
    obtain ⟨hHC, hHC_nu, hreg4⟩ := leaf2_case1A_Hout_bounds hD hK hUs_deg_3D hax_val hbx_val
      hbx_leD (hG _ hmem_x) hax_le hbx_len hsp_pos hcase1A hCT_sub hCT_ne hCT_gt
    change sp + t + tau1 + EC + (if 3 ∈ C_T then g + 1 else 0) ≤ U_c + e + 1 at hHC
    change sp + t + EC + (if 3 ∈ C_T then g + 1 else 0) ≤ U_c + nu + 2 at hHC_nu
    obtain ⟨hmb1, hmb2, hmb3⟩ := sub3b_master_b_case1A hD hK hUs_deg_3D hax_val hbx_val (hG _ hmem_x)
      hsp_pos hax_le hbx_len hCT_sub hCT_ne hCT_gt hcase1A
    have hregN := sub3b_norm_reg hax1_eq hreg4
    have hmb1' : r + U_c + g + 1 ≤ w →
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r + 2 * tau1 ≤ 2 * e + 1 ∧
          2 * sp + 2 * t + 2 * EC + 2 * g + 2 * r ≤ 2 * nu + 3) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * cb3 + 2 * EC + r + 2 * tau1 ≤ 2 * U_c + 2 * e + 3 ∧
          2 * sp + 2 * t + 2 * cb3 + 2 * EC + r ≤ 2 * U_c + 2 * nu + 5) := fun h => hmb1 (by clear * - h hax1_eq; omega)
    have hmb2' : r + g + 1 ≤ w → w ≤ g + r + U_c →
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 2 * U_c + 2 * nu + 3) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + r ≤ 2 * U_c + 2 * nu + 3 ∧
          2 * sp + 2 * t + 2 * cb3 + 2 * w + 2 * EC ≤ 2 * g + r + 4 * U_c + 2 * nu + 5) := fun h1 h2 =>
      hmb2 (by clear * - h1 hax1_eq; omega) (by clear * - h2 hax1_eq; omega)
    have hmb3' : w ≤ g + r →
        (3 ∈ C_T → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 2 * U_c + 2 * nu + 3) ∧
        (3 ∉ C_T → 2 * sp + 2 * t + 2 * eb3 + 2 * EC + ax1 ≤ 2 * U_c + 2 * nu + 3) := fun h =>
      hmb3 (by clear * - h hax1_eq; omega)
    have hmb23_in : 3 ∈ C_T → w ≤ g + r + U_c → 2 * sp + 2 * t + 2 * EC + 2 * w ≤ 2 * U_c + 2 * nu + 3 := fun h3C h => by
      by_cases hr : r + g + 1 ≤ w; exact (hmb2' hr h).1 h3C; exact (hmb3' (by clear * - hr; omega)).1 h3C
    by_cases hU_small : U_c + r + 1 ≤ t
    · have hU_le_t' : (Us 3).card ≤ b_top.length - X.card - 1 := by clear * - hU_small; omega
      obtain ⟨_, _, _, hatop⟩ := sub3_graph_bounds hD ha_val hb_val haD hbt_ge2 (hG _ hmem) hnu_ab
        hK hnuK hH2_deg2 hWtop hW1' hsp_pos htr_c3t.2.1 hU_le_t'
      obtain ⟨hma1, hma2⟩ := sub3b_master_a_smallU hD hK hUs_mono hUs_deg_3D ha_val hb_val (hG _ hmem) hsp_pos hU_small
      by_cases h3C : 3 ∈ C_T
      · rw [if_pos h3C] at hHC hHC_nu
        exact hclose_std (sub3b_arith_case1A_smallU_3inCT hD2 hsp1 hEC_pos hg1 hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
          htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj htau_nu hnt he_ub hnu_out_le hnu_bd
          he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG h1A
          (hcb3_in h3C) hcb3_ub (by linarith only [hHC]) (by linarith only [hHC_nu]) hEA_pos hEA_ET
          (h3outTA_p (Finset.disjoint_left.mp hCT_TA_disj h3C)) hET1 hET2 hET3 hU_small hma1 hma2 hatop
          (fun h => (hmb1' h).1 h3C) (hmb23_in h3C) (hregN.1 h3C))
      · rw [if_neg h3C, add_zero] at hHC hHC_nu
        by_cases h3A : 3 ∈ T_A
        · have h3p := h3inTA_p h3A
          exact hclose_std (sub3b_arith_case1A_smallU_3inTA hD2 hsp1 hEC_pos hax1_eq hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
            htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj htau_nu hnt he_ub hnu_out_le hnu_bd
            he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG h1A
            hcb3_out hcb3_ub heb3_1 heb3_2 heb3_ub hHC hHC_nu hEA_pos hEA_ET h3p.1 h3p.2.1 h3p.2.2
            hET1 hET2 hET3 hU_small hma1 hma2 hatop (fun h => (hmb1' h).2 h3C)
            (fun h1 h2 => (hmb2' h1 h2).2 h3C) (fun h => (hmb3' h).2 h3C) (hregN.2 h3C))
        · have h3o := h3out_le h3C h3A
          exact hclose_W3 h3C h3A (sub3b_arith_case1A_smallU_3out h3o.2 hsp1 hEC_pos hax1_eq hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
            htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj h3o.1 hW3_max htau_nu hnt he_ub hnu_out_le hnu_bd
            he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG h1A
            hcb3_out hcb3_ub heb3_1 heb3_2 heb3_ub hHC hHC_nu hEA_pos hEA_ET (h3outTA_p h3A)
            hET1 hET2 hET3 hU_small hma1 hma2 hatop (fun h => (hmb1' h).2 h3C)
            (fun h1 h2 => (hmb2' h1 h2).2 h3C) (fun h => (hmb3' h).2 h3C) (hregN.2 h3C))
    · have hlargeU : t ≤ r + U_c := by clear * - hU_small; omega
      obtain ⟨hLU1, hLU2, hLU3, hLU4⟩ := sub3b_largeU_bounds hD hK hHdeg hUs_deg_3D ha_val hb_val haD
        (hG _ hmem) hsp_pos htr_c3t.2.1 hlargeU hTA_sub_D1 hTA_ne hTA_gt
      by_cases h3C : 3 ∈ C_T
      · rw [if_pos h3C] at hHC hHC_nu
        exact hclose_std (sub3b_arith_case1A_largeU_3inCT hD2 hsp1 hEC_pos hg1 hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
          htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj htau_nu hnt he_ub hnu_out_le hnu_bd
          he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG h1A
          (hcb3_in h3C) hcb3_ub (by linarith only [hHC]) (by linarith only [hHC_nu]) hEA_pos hEA_ET
          hET1 hET2 hET3 hlargeU hLU1 hLU2 hLU3 hLU4 (fun h => (hmb1' h).1 h3C) (hmb23_in h3C) (hregN.1 h3C))
      · rw [if_neg h3C, add_zero] at hHC hHC_nu
        by_cases h3A : 3 ∈ T_A
        · exact hclose_std (sub3b_arith_case1A_largeU_3inTA hD2 hsp1 hEC_pos hax1_eq hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
            htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj htau_nu hnt he_ub hnu_out_le hnu_bd
            he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG h1A
            hcb3_out hcb3_ub heb3_1 heb3_2 heb3_ub hHC hHC_nu hEA_pos hEA_ET (h3inTA_p h3A).2.2
            hET1 hET2 hET3 hlargeU hLU1 hLU2 hLU3 hLU4 (fun h => (hmb1' h).2 h3C)
            (fun h1 h2 => (hmb2' h1 h2).2 h3C) (fun h => (hmb3' h).2 h3C) (hregN.2 h3C))
        · have h3o := h3out_le h3C h3A
          exact hclose_W3 h3C h3A (sub3b_arith_case1A_largeU_3out h3o.2 hsp1 hEC_pos hax1_eq hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
            htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj h3o.1 hW3_max htau_nu hnt he_ub hnu_out_le hnu_bd
            he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG h1A
            hcb3_out hcb3_ub heb3_1 heb3_2 heb3_ub hHC hHC_nu hEA_pos hEA_ET
            hET1 hET2 hET3 hlargeU hLU1 hLU2 hLU3 hLU4 (fun h => (hmb1' h).2 h3C)
            (fun h1 h2 => (hmb2' h1 h2).2 h3C) (fun h => (hmb3' h).2 h3C) (hregN.2 h3C))
  · push Not at hcase1A
    have hcaseB' : r + g + U_c + nu + 2 ≤ w := by clear * - hcase1A hax1_eq; omega
    have hB := leaf2_caseB_star_exp_bound hD hK hUs_deg_3D hax_val hbx_val hbx_leD (hG _ hmem_x)
      hax_le hbx_len hcbx2 hsp_pos hcase1A hCT_sub hCT_ne hCT_gt
    change (3 ∈ C_T → 2 * g + 3 * sp + 3 * r + 2 * t + 2 * EC ≤ w + 1 + nu) ∧
           (3 ∉ C_T → 2 * g + 3 * sp + 3 * r + 2 * t + cb3 + 2 * EC ≤ w + 1 + U_c + nu) at hB
    by_cases hU_small : U_c + r + 1 ≤ t
    · have hU_le_t' : (Us 3).card ≤ b_top.length - X.card - 1 := by clear * - hU_small; omega
      obtain ⟨_, _, _, hatop⟩ := sub3_graph_bounds hD ha_val hb_val haD hbt_ge2 (hG _ hmem) hnu_ab
        hK hnuK hH2_deg2 hWtop hW1' hsp_pos htr_c3t.2.1 hU_le_t'
      obtain ⟨hma1, hma2⟩ := sub3b_master_a_smallU hD hK hUs_mono hUs_deg_3D ha_val hb_val (hG _ hmem) hsp_pos hU_small
      have hcb := sub3b_arith_caseB_smallU (UA := UA) (W3 := W3) hD2 hsp1 hEC_pos hg1 hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
        htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj htau_nu hnt he_ub hnu_out_le hnu_bd
        he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG hcaseB'
        hcb3_ub hEA_pos hEA_ET hET1 hET2 hET3 hU_small hma1 hma2 hatop
      by_cases h3C : 3 ∈ C_T
      · exact hclose_std (hcb.1 (hcb3_in h3C) (hB.1 h3C) (h3outTA_p (Finset.disjoint_left.mp hCT_TA_disj h3C)))
      · by_cases h3A : 3 ∈ T_A
        · have h3p := h3inTA_p h3A; exact hclose_std (hcb.2.1 hcb3_out (hB.2 h3C) h3p.1 h3p.2.1 h3p.2.2)
        · have h3o := h3out_le h3C h3A; exact hclose_W3 h3C h3A (hcb.2.2 h3o.2 hcb3_out (hB.2 h3C) (h3outTA_p h3A) h3o.1 hW3_max)
    · have hlargeU : t ≤ r + U_c := by clear * - hU_small; omega
      obtain ⟨hLU1, hLU2, hLU3, hLU4⟩ := sub3b_largeU_bounds hD hK hHdeg hUs_deg_3D ha_val hb_val haD
        (hG _ hmem) hsp_pos htr_c3t.2.1 hlargeU hTA_sub_D1 hTA_ne hTA_gt
      have hcb := sub3b_arith_caseB_largeU (W3 := W3) hD2 hsp1 hEC_pos hg1 hsp_U htr_c3t.1 hc3_c2 hc2_le_Δ
        htr_c3t.2.1 htr_c3t.2.2.1 htr_c3t.2.2.2 hW2_tau hW2_disj htau_nu hnt he_ub hnu_out_le hnu_bd
        he_lo_out he_ub_out htau1o_le htau1o_nu he_lo_o2 he_ub_o2 hb2_bdef hbdef_Dm2 hslack hnuG hcaseB'
        hcb3_ub hEA_pos hEA_ET hET1 hET2 hET3 hlargeU hLU1 hLU2 hLU3 hLU4
      by_cases h3C : 3 ∈ C_T
      · exact hclose_std (hcb.1 (hcb3_in h3C) (hB.1 h3C))
      · by_cases h3A : 3 ∈ T_A
        · exact hclose_std (hcb.2.1 hcb3_out (hB.2 h3C) (h3inTA_p h3A).2.2)
        · have h3o := h3out_le h3C h3A; exact hclose_W3 h3C h3A (hcb.2.2 h3o.2 hcb3_out (hB.2 h3C) h3o.1 hW3_max)
end Erdos561
end Mod293
section Mod294
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma achievableSet_symm {N : ℕ} {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    {X : Finset (Fin N)} {y : ℕ}
    (hy_le : y ≤ (Ks.map (fun K => K.card / 2)).sum + X.card) :
    y ∈ achievableSet Ks X ↔
      ((Ks.map (fun K => K.card / 2)).sum + X.card) - y ∈ achievableSet Ks X := by
  set w_tot := (Ks.map (fun K => K.card / 2)).sum
  set Δ := w_tot + X.card
  have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := List.sum_toFinset _ hnd
  have hfwd : ∀ z ≤ Δ, z ∈ achievableSet Ks X → Δ - z ∈ achievableSet Ks X := by
    intro z hz hzm
    rcases mem_achievableSet_iff.mp hzm with ⟨Ks_R, hsub, r₁, hr₁, rfl⟩
    refine mem_achievableSet_iff.mpr ⟨Ks.toFinset \ Ks_R, Finset.sdiff_subset, X.card - r₁, Nat.sub_le .., ?_⟩
    have hsp : ∑ K ∈ Ks.toFinset \ Ks_R, K.card / 2 + ∑ K ∈ Ks_R, K.card / 2 = w_tot := by
      rw [Finset.sum_sdiff hsub, hsum_all]
    omega
  constructor
  · exact hfwd y hy_le
  · intro h
    have h2 := hfwd (Δ - y) (Nat.sub_le ..) h
    rwa [Nat.sub_sub_self hy_le] at h2
theorem erase_any_K_wtop_le {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hlen : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {W_top : ℕ} (hWtop : D * W_top ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {K : Finset (Fin N)} (hK : K ∈ Ks) :
    W_top ≤ ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum ∧
    1 ≤ ((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum := by
  have her_len : 1 ≤ (Ks.erase K).length := by have := List.length_erase_of_mem hK; omega
  obtain ⟨K2, hK2⟩ : ∃ K2, K2 ∈ Ks.erase K := List.exists_mem_of_length_pos (by omega)
  have hK2_in : K2 ∈ Ks := List.mem_of_mem_erase hK2
  have hw_pos : 1 ≤ ((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum := by
    have hge2 := (hcomp K2 hK2_in).hge
    have hle2 : (K2.card - 1) / 2 ≤ ((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨K2, hK2, rfl⟩)
    omega
  refine ⟨?_, hw_pos⟩
  rcases Nat.lt_or_ge W_top 2 with hWlt2 | hWge2
  · rcases Nat.eq_zero_or_pos W_top with rfl | hWpos
    · exact Nat.zero_le _
    ·
      have hb2 := (hcomp K2 hK2_in).hb_le
      have hle2 : (D - bdryDef G D K2) / 2 ≤ ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨K2, hK2, rfl⟩)
      omega
  · exact selective_drop_Kstar hD hnd hcomp hWge2 hWtop hK
theorem trapped_layer_gap_ub {N : ℕ}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hFne : (shiftFam n m d S 0).Nonempty)
    {Ks_sub : List (Finset (Fin N))} (hnd_sub : Ks_sub.Nodup)
    (hodd_sub : ∀ K ∈ Ks_sub, Odd K.card) {X : Finset (Fin N)}
    {h : ℕ} (hh : 1 ≤ h)
    (htrap : ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks_sub X)) 0) h <
      layerW (shiftFam n m d S 0) h) :
    ∃ K_star ∈ Ks_sub,
      X.card + 2 ≤ K_star.card / 2 ∧
      layerW (shiftFam n m d S 0) h + X.card + 1 ≤
        ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) + K_star.card / 2 := by
  set F := shiftFam n m d S 0
  set w_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum
  set Δ_sub := w_sub + X.card
  set F_sub := shiftFam n m (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) 0
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have hw_eq : (Ks_sub.map (fun K => K.card / 2)).sum = w_sub := by
    congr 1; refine List.map_congr_left (fun K hK => by rcases hodd_sub K hK with ⟨w, hw⟩; omega)
  obtain ⟨p, hpF, hp_eq⟩ := Finset.exists_mem_eq_sup F hFne (fun q => layerW ({q} : Finset (List ℕ × List ℕ)) h)
  rcases p with ⟨a, b⟩
  have hW_eq : layerW F h = layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h := by
    rw [layerW_eq_sup_singleton hF_val h hh, hp_eq]
  have hW_pos : 1 ≤ layerW ({(a, b)} : Finset (List ℕ × List ℕ)) h := by omega
  obtain ⟨u, v, _, _, huv, hAu, hBv, hW_uv⟩ :=
    layerW_singleton_achieved (hF_val _ hpF).1 (hF_val _ hpF).2 hh hW_pos
  have hW_val : layerW F h = countGe a u + countGe b v - 1 := by rw [hW_eq, hW_uv]
  have hno_y : ∀ y ∈ achievableSet Ks_sub X, y < countGe a u → Δ_sub - y < countGe b v → False := by
    intro y hy hya hyb
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hpF hnd_sub hodd_sub hy hh (le_of_eq huv.symm) hya hyb
    change countGe a u + countGe b v - 1 ≤ Δ_sub + layerW F_sub h at hdrop
    omega
  have hΔ_mem : Δ_sub ∈ achievableSet Ks_sub X := mem_achievableSet_iff.mpr
    ⟨Ks_sub.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd_sub, hw_eq]⟩
  have hca_le : countGe a u ≤ Δ_sub := by
    by_contra hgt; push Not at hgt
    exact hno_y Δ_sub hΔ_mem hgt (by dsimp only at hBv; omega)
  have hnot_ach : countGe a u - 1 ∉ achievableSet Ks_sub X := fun hach =>
    hno_y (countGe a u - 1) hach (by dsimp only at hAu; omega) (by omega)
  obtain ⟨K_star, hK_mem, Ks₁, hKs₁_sub, hw_ge, hW1_lt, hW1K_gt⟩ :=
    exists_gap_partition_of_not_achievable Ks_sub hnd_sub X (t_val := countGe a u - 1) (by omega) hnot_ach
  set Ks₂ := (Ks_sub.toFinset.erase K_star) \ Ks₁
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set w_star := K_star.card / 2
  have hsum_all : ∑ K ∈ Ks_sub.toFinset, K.card / 2 = w_sub := by rw [List.sum_toFinset _ hnd_sub, hw_eq]
  have herase : w_star + ∑ K ∈ Ks_sub.toFinset.erase K_star, K.card / 2 = w_sub := by
    rw [← hsum_all]; exact Finset.add_sum_erase Ks_sub.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
  have hpart : W₂ + W₁ = ∑ K ∈ Ks_sub.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
  have hW1r_mem : W₁ + X.card ∈ achievableSet Ks_sub X := mem_achievableSet_iff.mpr
    ⟨Ks₁, Subset.trans hKs₁_sub (Finset.erase_subset _ _), X.card, le_rfl, rfl⟩
  have hcb_le : countGe b v ≤ W₂ + w_star := by
    by_contra hgt; push Not at hgt
    exact hno_y (W₁ + X.card) hW1r_mem (by omega) (by omega)
  exact ⟨K_star, hK_mem, hw_ge, by omega⟩
theorem exists_gap_partition_tight_upper {N : ℕ} {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    {X : Finset (Fin N)} {c_a c_b s : ℕ}
    (hca_pos : 1 ≤ c_a) (_hcb_pos : 1 ≤ c_b)
    (hsum_gt : (Ks.map (fun K => K.card / 2)).sum + X.card < c_a + c_b - 1)
    (htrap : ∀ y ∈ achievableSet Ks X, y < c_a →
      ((Ks.map (fun K => K.card / 2)).sum + X.card) - y < c_b → False)
    (hnot_trap : ∃ y₀ ∈ achievableSet Ks X, y₀ < s ∧
      ((Ks.map (fun K => K.card / 2)).sum + X.card) - y₀ < c_b) :
    ∃ K_star ∈ Ks, ∃ Ks₁ ⊆ Ks.toFinset.erase K_star,
      let w_star := K_star.card / 2
      let W₁ := ∑ K ∈ Ks₁, K.card / 2
      let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
      X.card + 2 ≤ w_star ∧
      W₁ + X.card < c_a ∧ c_a ≤ W₁ + w_star ∧ W₁ + w_star < s ∧
      W₂ + X.card < c_b ∧ c_b ≤ W₂ + w_star := by
  set w_tot := (Ks.map (fun K => K.card / 2)).sum
  set Δ := w_tot + X.card
  obtain ⟨y₀, hy₀A, hy₀s, hy₀b⟩ := hnot_trap
  have hca_le_y₀ : c_a ≤ y₀ := by
    by_contra hlt; push Not at hlt; exact htrap y₀ hy₀A hlt hy₀b
  set cands := (achievableSet Ks X).filter (fun y => c_a ≤ y)
  have hcne : cands.Nonempty := ⟨y₀, Finset.mem_filter.mpr ⟨hy₀A, hca_le_y₀⟩⟩
  obtain ⟨y_R, hyR_mem, hyR_min⟩ := Finset.exists_min_image cands id hcne
  have hyR_A : y_R ∈ achievableSet Ks X := (Finset.mem_filter.mp hyR_mem).1
  have hca_le_yR : c_a ≤ y_R := (Finset.mem_filter.mp hyR_mem).2
  have hyR_le_y₀ : y_R ≤ y₀ := hyR_min y₀ (Finset.mem_filter.mpr ⟨hy₀A, hca_le_y₀⟩)
  have hyR_lt_s : y_R < s := lt_of_le_of_lt hyR_le_y₀ hy₀s
  rcases mem_achievableSet_iff.mp hyR_A with ⟨Ks_R, hKsR_sub, r_R, hrR_le, hyR_eq⟩
  have hca1_not : c_a - 1 ∉ achievableSet Ks X := fun h => htrap (c_a - 1) h (by omega) (by omega)
  have hrR_zero : r_R = 0 := by
    by_contra hne
    have hm1 : y_R - 1 ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
      ⟨Ks_R, hKsR_sub, r_R - 1, by omega, by omega⟩
    have hlt : y_R - 1 < c_a := by
      by_contra hge; push Not at hge
      have := hyR_min (y_R - 1) (Finset.mem_filter.mpr ⟨hm1, hge⟩); dsimp only [id] at this; omega
    have heq : y_R - 1 = c_a - 1 := by omega
    exact hca1_not (heq ▸ hm1)
  subst hrR_zero
  rw [add_zero] at hyR_eq
  have hKsR_pos : (Ks_R.filter (fun K => 1 ≤ K.card / 2)).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hz : ∑ K ∈ Ks_R, K.card / 2 = 0 := Finset.sum_eq_zero (fun K hK => by
      by_contra hne
      have hm : K ∈ Ks_R.filter (fun K => 1 ≤ K.card / 2) := Finset.mem_filter.mpr ⟨hK, by omega⟩
      rw [hemp] at hm; simp at hm)
    omega
  obtain ⟨K_star, hK_flt⟩ := hKsR_pos
  have hK_R : K_star ∈ Ks_R := (Finset.mem_filter.mp hK_flt).1
  have hK_pos : 1 ≤ K_star.card / 2 := (Finset.mem_filter.mp hK_flt).2
  have hK_all : K_star ∈ Ks.toFinset := hKsR_sub hK_R
  set Ks₁ := Ks_R.erase K_star
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set w_star := K_star.card / 2
  have hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star := Finset.erase_subset_erase K_star hKsR_sub
  have hyR_split : W₁ + w_star = y_R := by
    have := Finset.add_sum_erase Ks_R (fun K => K.card / 2) hK_R
    change w_star + W₁ = ∑ K ∈ Ks_R, K.card / 2 at this; omega
  have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := List.sum_toFinset _ hnd
  have herase : w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
    rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) hK_all
  have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
  have hW1r_lt : W₁ + X.card < c_a := by
    by_contra hge; push Not at hge
    by_cases hlt_yR : W₁ + X.card < y_R
    · have hm : W₁ + X.card ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
        ⟨Ks₁, Subset.trans hKs₁_sub (Finset.erase_subset _ _), X.card, le_rfl, rfl⟩
      have := hyR_min (W₁ + X.card) (Finset.mem_filter.mpr ⟨hm, hge⟩); dsimp only [id] at this; omega
    · push Not at hlt_yR
      have hm1 : y_R - 1 ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
        ⟨Ks₁, Subset.trans hKs₁_sub (Finset.erase_subset _ _), (y_R - 1) - W₁, by omega, by omega⟩
      have hlt : y_R - 1 < c_a := by
        by_contra hge'; push Not at hge'
        have := hyR_min (y_R - 1) (Finset.mem_filter.mpr ⟨hm1, hge'⟩); dsimp only [id] at this; omega
      have heq : y_R - 1 = c_a - 1 := by omega
      exact hca1_not (heq ▸ hm1)
  have hW1r_mem : W₁ + X.card ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨Ks₁, Subset.trans hKs₁_sub (Finset.erase_subset _ _), X.card, le_rfl, rfl⟩
  have hcb_le : c_b ≤ W₂ + w_star := by
    by_contra hgt; push Not at hgt
    exact htrap (W₁ + X.card) hW1r_mem hW1r_lt (by omega)
  have hw_ge2 : X.card + 2 ≤ w_star := by
    by_contra hlt; push Not at hlt
    have hEq : W₁ + X.card + 1 = y_R := by omega
    omega
  exact ⟨K_star, List.mem_toFinset.mp hK_all, Ks₁, hKs₁_sub, hw_ge2, hW1r_lt, by omega, by omega,
    by change W₂ + X.card < c_b; omega, hcb_le⟩
theorem multi_K_layer_separation {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hFne : (shiftFam n m d S 0).Nonempty)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {X : Finset (Fin N)}
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h') :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    ∃ h_rem ∈ Finset.Icc 1 D,
      layerW F h_rem + X.card + 1 ≤ Δ ∧
      (∀ h ∈ Finset.Icc 1 D,
        Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) h < layerW F h →
        h < h_rem) := by
  intro F Δ
  have hKne : Ks.toFinset.Nonempty := by
    cases Ks with
    | nil => simp at hK2
    | cons K _ => exact ⟨K, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
  obtain ⟨K_max, hKmax_f, hKmax_ge⟩ := Finset.exists_max_image Ks.toFinset (fun K => K.card / 2) hKne
  have hKmax : K_max ∈ Ks := List.mem_toFinset.mp hKmax_f
  have her_wt := (erase_any_K_wtop_le hD hnd hK2 hcomp hWtop_2e hKmax).1
  obtain ⟨h_rem, hhrem_I, hhrem_trap⟩ := hEr K_max hKmax her_wt
  have hnd_er : (Ks.erase K_max).Nodup := hnd.erase K_max
  have hodd_er : ∀ K ∈ Ks.erase K_max, Odd K.card := fun K hK => (hcomp K (List.mem_of_mem_erase hK)).hodd
  obtain ⟨K₂, hK₂_er, _, hWrem_le⟩ :=
    trapped_layer_gap_ub hn hm hS hFne hnd_er hodd_er (Finset.mem_Icc.mp hhrem_I).1 hhrem_trap
  have hK₂_in : K₂ ∈ Ks := List.mem_of_mem_erase hK₂_er
  have hK₂_le : K₂.card / 2 ≤ K_max.card / 2 := hKmax_ge K₂ (List.mem_toFinset.mpr hK₂_in)
  have hsum_er : (Ks.map (fun K => (K.card - 1) / 2)).sum =
      (K_max.card - 1) / 2 + ((Ks.erase K_max).map (fun K => (K.card - 1) / 2)).sum := by
    have hperm : Ks.Perm (K_max :: Ks.erase K_max) := List.perm_cons_erase hKmax
    simpa [List.map_cons, List.sum_cons] using (hperm.map (fun K => (K.card - 1) / 2)).sum_eq
  have hodd_max := oddDegDComp_card_eq (hcomp K_max hKmax)
  have hWrem_bd : layerW F h_rem + X.card + 1 ≤ Δ := by
    change layerW F h_rem + X.card + 1 ≤ _ at hWrem_le
    dsimp only [Δ]; omega
  refine ⟨h_rem, hhrem_I, hWrem_bd, fun h _ htrap => ?_⟩
  by_contra hge; push Not at hge
  have hanti := layerW_antitone_h F hge
  omega
theorem multi_K_sum_drop_IH_close {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks Ks_sub : List (Finset (Fin N))} (hnd_sub : Ks_sub.Nodup) (hdisj_sub : Ks_sub.Pairwise Disjoint)
    (hsub_mem : ∀ K ∈ Ks_sub, K ∈ Ks) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {X : Finset (Fin N)}
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hΔ_pos : 1 ≤ (Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hsum_drop : targetLFam (shiftFam n m d S 0) ≤
      D * ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      (Ks_sub.map (fun K => (D - bdryDef G D K) / 2)).sum +
      targetLFam (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks_sub X)) 0)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  exact selective_drop_IH_close_of_target hn hm hS hG hIH hnd_sub hdisj_sub hsub_mem
    hcomp he_X hsum_drop (targetLFam_shiftFam_extract_lt hD hn hm hS hell hnd_sub
      (fun K hk => hcomp K (hsub_mem K hk)) hΔ_pos)
private lemma exists_top_p_erase_sublist {N : ℕ} (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    (p : ℕ) (hp : p ≤ Ks.length) :
    ∃ Ks_sub : List (Finset (Fin N)),
      Ks_sub.Sublist Ks ∧ Ks_sub.length = Ks.length - p ∧
      ∀ K ∈ Ks, K ∉ Ks_sub → ∀ K' ∈ Ks_sub, K'.card / 2 ≤ K.card / 2 := by
  induction p with
  | zero =>
    exact ⟨Ks, List.Sublist.refl _, by simp, fun _ _ hnot => absurd ‹_› hnot⟩
  | succ p' ih =>
    obtain ⟨Ks_prev, hsub_p, hlen_p, hge_p⟩ := ih (by omega)
    have hne : Ks_prev.toFinset.Nonempty := by
      cases h : Ks_prev with
      | nil => rw [h] at hlen_p; simp at hlen_p; omega
      | cons K _ => exact ⟨K, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
    obtain ⟨K_max, hKm_f, hKm_ge⟩ := Finset.exists_max_image Ks_prev.toFinset (fun K => K.card / 2) hne
    have hKm : K_max ∈ Ks_prev := List.mem_toFinset.mp hKm_f
    refine ⟨Ks_prev.erase K_max, List.erase_sublist.trans hsub_p, ?_, ?_⟩
    · rw [List.length_erase_of_mem hKm, hlen_p]; omega
    · intro K hK hnot K' hK'
      have hK'_prev : K' ∈ Ks_prev := List.mem_of_mem_erase hK'
      by_cases hKp : K ∈ Ks_prev
      · have hnd_p : Ks_prev.Nodup := hnd.sublist hsub_p
        have hEq : K = K_max := by
          by_contra hne'
          exact hnot ((hnd_p.mem_erase_iff).mpr ⟨hne', hKp⟩)
        rw [hEq]
        exact hKm_ge K' (List.mem_toFinset.mpr hK'_prev)
      · exact hge_p K hK hKp K' hK'_prev
theorem d3_multi_K_W3_add_W4_le {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = 4)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G 3 K)
    (hWtop_2e : 3 * layerW (shiftFam n m d S 0) 4 ≤
      2 * (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : 3 * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_not_trapped : layerW (shiftFam n m d S 0) 1 ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 1)
    (hTne : ∃ h ∈ Finset.Icc 1 3,
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h <
        layerW (shiftFam n m d S 0) h)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) 4 ≤
        ((Ks.erase K).map (fun K' => (3 - bdryDef G 3 K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 3,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h') :
    let F := shiftFam n m d S 0
    let Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
    targetLFam F ≤ G.edgeSet.ncard ∨
      (Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) 2 < layerW F 2 ∧
       layerW F 3 + layerW F 4 + X.card ≤ Δ + 1) := by
  intro F Δ
  have hFne : F.Nonempty := ⟨(a_top, b_top), hmem⟩
  obtain ⟨h_rem, hhrem_I, hWrem_bd, hlt_rem⟩ :=
    multi_K_layer_separation (D := 3) le_rfl hn hm hS hFne hnd hK2 hcomp hWtop_2e hEr
  obtain ⟨h_t, hht_I, hht_trap⟩ := hTne
  have hht_lt : h_t < h_rem := hlt_rem h_t hht_I hht_trap
  have hht_ne1 : h_t ≠ 1 := by intro h1; subst h1; omega
  have hht_eq2 : h_t = 2 := by
    rcases Finset.mem_Icc.mp hht_I with ⟨h1, _⟩
    rcases Finset.mem_Icc.mp hhrem_I with ⟨_, h3⟩; omega
  have hhrem_eq3 : h_rem = 3 := by
    rcases Finset.mem_Icc.mp hhrem_I with ⟨_, h3⟩; omega
  subst hht_eq2; subst hhrem_eq3
  have hW3_bd : layerW F 3 + X.card + 1 ≤ Δ := hWrem_bd
  by_cases hW4_le2 : layerW F 4 ≤ 2
  · exact Or.inr ⟨hht_trap, by omega⟩
  · push Not at hW4_le2
    have hec_each : ∀ K ∈ Ks, (3 - bdryDef G 3 K) / 2 = 1 := fun K hK => by
      have := (hcomp K hK).hb_le; have := (hcomp K hK).hb_par; omega
    have hec_len : (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum = Ks.length := by
      rw [show Ks.map (fun K => (3 - bdryDef G 3 K) / 2) = Ks.map (fun _ => 1) from
            List.map_congr_left hec_each]
      simp
    have hK_w2 : ∀ K ∈ Ks, 2 ≤ K.card / 2 := fun K hK => by
      have := (hcomp K hK).hge_odd ⟨1, rfl⟩; have := oddDegDComp_card_eq (hcomp K hK); omega
    set W4 := layerW F 4
    set p := Ks.length - W4
    have h2p : W4 ≤ 2 * p := by omega
    have hp_le : p ≤ Ks.length := Nat.sub_le ..
    obtain ⟨Ks_sub, hsub_L, hlen_sub, htop_ge⟩ := exists_top_p_erase_sublist Ks hnd p hp_le
    have hnd_sub : Ks_sub.Nodup := hnd.sublist hsub_L
    have hdisj_sub : Ks_sub.Pairwise Disjoint := hdisj.sublist hsub_L
    have hmem_sub : ∀ K ∈ Ks_sub, K ∈ Ks := fun K hK => hsub_L.subset hK
    have hec_sub : (Ks_sub.map (fun K => (3 - bdryDef G 3 K) / 2)).sum = W4 := by
      rw [show Ks_sub.map (fun K => (3 - bdryDef G 3 K) / 2) = Ks_sub.map (fun _ => 1) from
            List.map_congr_left (fun K hK => hec_each K (hmem_sub K hK))]
      simp [hlen_sub]; omega
    have hΔsub_pos : 1 ≤ (Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card := by
      obtain ⟨K0, hK0⟩ : ∃ K0, K0 ∈ Ks_sub := List.exists_mem_of_length_pos (by omega)
      have h1 := (hcomp K0 (hmem_sub K0 hK0)).hge
      have hle : (K0.card - 1) / 2 ≤ (Ks_sub.map (fun K => (K.card - 1) / 2)).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨K0, hK0, rfl⟩)
      omega
    by_cases hT0 : ∀ h ∈ Finset.Icc 1 3,
        layerW F h ≤ ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet Ks_sub X)) 0) h
    · left
      exact selective_drop_IH_close le_rfl hn hm hS hG hell hIH hnd_sub hdisj_sub hmem_sub hcomp he_X
        (by dsimp only [F, W4] at hec_sub ⊢; rw [hec_sub]) hT0 (targetLFam_shiftFam_extract_lt le_rfl hn hm hS hell hnd_sub
          (fun K hK => hcomp K (hmem_sub K hK)) hΔsub_pos)
    · right; refine ⟨hht_trap, ?_⟩
      push Not at hT0
      obtain ⟨h_f, hhf_I, hhf_trap⟩ := hT0
      obtain ⟨K_f, hKf_sub, _, hWf_le⟩ :=
        trapped_layer_gap_ub hn hm hS hFne hnd_sub
          (fun K hK => (hcomp K (hmem_sub K hK)).hodd) (Finset.mem_Icc.mp hhf_I).1 hhf_trap
      have hsub_tf : Ks_sub.toFinset ⊆ Ks.toFinset := fun K hK =>
        List.mem_toFinset.mpr (hmem_sub K (List.mem_toFinset.mp hK))
      set E_er := Ks.toFinset \ Ks_sub.toFinset
      have hEer_card : E_er.card = p := by
        have h1 : E_er.card + Ks_sub.toFinset.card = Ks.toFinset.card := Finset.card_sdiff_add_card_eq_card hsub_tf
        rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hnd_sub, hlen_sub] at h1
        omega
      have hEer_ne : E_er.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨K_1, hK1_er⟩ := hEer_ne
      have hK1_in : K_1 ∈ Ks := List.mem_toFinset.mp (Finset.mem_sdiff.mp hK1_er).1
      have hK1_not : K_1 ∉ Ks_sub := fun h => (Finset.mem_sdiff.mp hK1_er).2 (List.mem_toFinset.mpr h)
      have hK1_ge : K_f.card / 2 ≤ K_1.card / 2 := htop_ge K_1 hK1_in hK1_not K_f hKf_sub
      have hEer_sum_ge : K_f.card / 2 + 2 * (p - 1) ≤ ∑ K ∈ E_er, K.card / 2 := by
        have hsp := Finset.add_sum_erase E_er (fun K => K.card / 2) hK1_er
        have hrest : 2 * (p - 1) ≤ ∑ K ∈ E_er.erase K_1, K.card / 2 := by
          calc 2 * (p - 1) = ∑ _K ∈ E_er.erase K_1, 2 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem hK1_er, hEer_card, smul_eq_mul, mul_comm]
            _ ≤ ∑ K ∈ E_er.erase K_1, K.card / 2 := Finset.sum_le_sum (fun K hK =>
                hK_w2 K (List.mem_toFinset.mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hK)).1))
        omega
      have hw_all_eq : ∑ K ∈ Ks.toFinset, K.card / 2 = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
        rw [List.sum_toFinset _ hnd]
        congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
      have hw_sub_eq : ∑ K ∈ Ks_sub.toFinset, K.card / 2 = (Ks_sub.map (fun K => (K.card - 1) / 2)).sum := by
        rw [List.sum_toFinset _ hnd_sub]
        congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hmem_sub K hK)); omega)
      have hw_split : ∑ K ∈ E_er, K.card / 2 + ∑ K ∈ Ks_sub.toFinset, K.card / 2 =
          ∑ K ∈ Ks.toFinset, K.card / 2 := Finset.sum_sdiff hsub_tf
      have hWf_bd : layerW F h_f + W4 + X.card ≤ Δ + 1 := by
        change layerW F h_f + X.card + 1 ≤ _ at hWf_le
        dsimp only [Δ, W4] at hWf_le ⊢; omega
      have hhf_eq3 : h_f = 3 := by
        have hlt2 : layerW F h_f < layerW F 2 := by
          change Δ + _ < layerW F 2 at hht_trap
          dsimp only [Δ, W4] at hWf_bd hht_trap hW4_le2 ⊢; omega
        by_contra hne
        have hle2 : h_f ≤ 2 := by rcases Finset.mem_Icc.mp hhf_I with ⟨_, h3⟩; omega
        have hanti := layerW_antitone_h F hle2
        omega
      subst hhf_eq3; exact hWf_bd
private lemma d3_multi_K_side_close {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hnu : matchingNum G ≤ a.length + b.length - 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G 3 K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    {K_star : Finset (Fin N)} (hK_mem : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁_sub : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hs'_gt : K_star.card / 2 < a.length - ∑ K ∈ Ks₁, K.card / 2)
    (ht'_pos : 1 ≤ b.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card))
    (ht'_le : b.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤ K_star.card / 2) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let s' := a.length - W₁
    let t' := b.length - (W₂ + X.card)
    let w_star := K_star.card / 2
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    s' + countGe (a.drop W₁) 2 + 2 * t' ≤
      X.card + 2 * w_star + (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum + H.edgeSet.ncard + 1 := by
  intro W₁ W₂ s' t' w_star H
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set a' := a.drop W₁
  set e_const := (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum
  have hK_card : K_star.card = 2 * w_star + 1 := by
    have := oddDegDComp_card_eq (hcomp K_star hK_mem); omega
  have ha'_len : a'.length = s' := List.length_drop
  have hca'2_le_ex : countGe a' 2 ≤ excessSum a' := by
    rw [countGe_eq_card_fin]; unfold excessSum
    rw [Finset.card_filter]
    refine Finset.sum_le_sum (fun i _ => ?_); split_ifs <;> omega
  have hec_len : e_const = Ks.length := by
    dsimp only [e_const]
    rw [show Ks.map (fun K => (3 - bdryDef G 3 K) / 2) = Ks.map (fun _ => 1) from
          List.map_congr_left (fun K hK => by have := (hcomp K hK).hb_le; have := (hcomp K hK).hb_par; omega)]
    simp
  have hred_of : ∀ (U : Finset (Fin N)), U.card ≤ t' - 1 →
      ∃ (R : SimpleGraph (Fin N)),
        (∀ x y, R.Adj x y → (∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨
          (deleteVertsEdges H U).Adj x y) ∧
        Nonempty ((starForestL a).Copy R) := by
    intro U hUc
    let H_R := deleteVertsEdges H U
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧
          ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
          (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨hy, hx⟩)) (fun hH => Or.inr (Or.inr hH.symm)))⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr R (fun _ _ h => h.1) with hred | hblue
    · exact ⟨R, fun _ _ h => h.2, hred⟩
    · obtain ⟨cB⟩ := hblue; exfalso
      have hB_cov : ∀ x y, (G \ R).Adj x y →
          (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U ∨ y ∈ U ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := by
        intro x y ⟨hGxy, hnotR⟩
        by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
        · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
          by_cases hEq : K = K_star
          · exact absurd ⟨hGxy, Or.inr (Or.inl ⟨hEq ▸ hxK, hEq ▸ hyK⟩)⟩ hnotR
          · by_cases h1 : K ∈ Ks₁
            · exact absurd ⟨hGxy, Or.inl ⟨K, h1, hxK, hyK⟩⟩ hnotR
            · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩, hxK, hyK⟩
        · have hGrem : (delIntEdgesList G Ks).Adj x y := by
            have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, ¬ (x ∈ K ∧ y ∈ K)) →
                ∀ G₀ : SimpleGraph (Fin N), G₀.Adj x y → (delIntEdgesList G₀ L).Adj x y := by
              intro L; induction L with
              | nil => intro _ _ h; exact h
              | cons K L' ih =>
                intro hnot G₀ h; refine ih (fun C hC => hnot C (List.mem_cons_of_mem _ hC)) (delIntEdges G₀ K) ?_
                rw [delIntEdges_adj]; exact ⟨h, hnot K (List.mem_cons_self ..)⟩
            exact haux Ks (fun K hKm hxy => hexK ⟨K, hKm, hxy⟩) G hGxy
          by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
          by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
          by_cases hxU : x ∈ U; · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
          by_cases hyU : y ∈ U; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
          exact absurd ⟨hGxy, Or.inr (Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩)⟩ hnotR
      have hle := blue_starForest_le_starCover (Ks₂ := Ks₂) (X := X) (U₂ := U) (H₂ := ⊥) hb hB_cov cB
      simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hle
      dsimp only [Ks₂, W₂, t'] at hle hUc ht'_pos; omega
  have hK_pos_len : 1 ≤ Ks.length := List.length_pos_of_mem hK_mem
  obtain ⟨U_B, hUB_le, _, hUB_e, hUB_end⟩ := greedy_peel_deg_ge H (d_min := 2) (by omega) (t' - 1)
  rcases hUB_end with hUB_eq | hUB_deg1
  ·
    obtain ⟨R, hRsub, ⟨cA⟩⟩ := hred_of U_B (by omega)
    have h1 := (red_Kstar_HR_edge_bounds (R := R) (H_R := deleteVertsEdges H U_B) (Ks₁ := Ks₁)
      (K_star := K_star) hRsub ha cA).1
    change excessSum a' + a'.length ≤ 2 * w_star + (deleteVertsEdges H U_B).edgeSet.ncard at h1
    omega
  ·
    set H₂ := deleteVertsEdges H U_B
    set k₂ := U_B.card
    set k₁ := (t' - 1) - k₂
    have hH₂_deg : ∀ v, H₂.degree v ≤ 1 := fun v => by have := hUB_deg1 v; omega
    by_cases htau_lt : k₂ + H₂.edgeSet.ncard < t'
    ·
      have hiso := vertex_isolation_bound_with_U (Ks := Ks) (K_star := K_star) (Ks₁ := Ks₁)
        (X := X) (U₂ := U_B) ha hb hArr hK_mem hKs₁_sub
        (by dsimp only [H₂, H, k₂, Ks₂, W₂, t'] at htau_lt ⊢; omega)
        (by dsimp only [H₂, H, k₂, Ks₂, W₂, t'] at htau_lt ht'_le ⊢; omega)
      change excessSum a' + 2 * a'.length + t' ≤ K_star.card + 1 + (k₂ + H₂.edgeSet.ncard) at hiso
      omega
    ·
      have hH₂_le_Grem : H₂ ≤ delIntEdgesList G Ks := le_trans (deleteVertsEdges_le _ _) (deleteVertsEdges_le _ _)
      have hH₂_le_G : H₂ ≤ G := by
        refine le_trans hH₂_le_Grem (fun x y hxy => ?_)
        have haux : ∀ L : List (Finset (Fin N)), ∀ G₀ : SimpleGraph (Fin N),
            (delIntEdgesList G₀ L).Adj x y → G₀.Adj x y := by
          intro L; induction L with
          | nil => intro _ h; exact h
          | cons K L' ih => intro G₀ h; exact ((delIntEdges_adj G₀ K x y).mp (ih (delIntEdges G₀ K) h)).1
        exact haux Ks G hxy
      have hnuK' : ∀ K ∈ Ks, matchingNum (inducedOn G K) = K.card / 2 := fun K hK => by
        rw [hnuK K hK]; have := oddDegDComp_card_eq (hcomp K hK); omega
      obtain ⟨U₁, hU₁_card, hHR_add, hmatch_all⟩ :=
        smart_u1_matching_bound_allKs hH₂_le_G hH₂_deg hnd hdisj hnuK' (k₁ := k₁) (by omega)
      set H_R := deleteVertsEdges H₂ U₁
      have hHR_deg : ∀ v, H_R.degree v ≤ 1 := fun v => le_trans (degree_le_of_le (deleteVertsEdges_le _ _)) (hH₂_deg v)
      have hHR_le_Grem : H_R ≤ delIntEdgesList G Ks := le_trans (deleteVertsEdges_le _ _) hH₂_le_Grem
      have hdel_un : deleteVertsEdges H (U_B ∪ U₁) = H_R := by
        ext x y; simp only [H_R, H₂, deleteVertsEdges, Finset.mem_union, not_or]; tauto
      have hUc : (U_B ∪ U₁).card ≤ t' - 1 := le_trans (Finset.card_union_le ..) (by omega)
      obtain ⟨R, hRsub, ⟨cA⟩⟩ := hred_of (U_B ∪ U₁) hUc
      rw [hdel_un] at hRsub
      have hRed2_raw := (red_Kstar_HR_edge_bounds (R := R) (H_R := H_R) (Ks₁ := Ks₁) (K_star := K_star)
        hRsub ha cA).2 hHR_deg
      have hbdryK_le : bdryEdgeCount H_R K_star ≤ H_R.edgeSet.ncard := by
        unfold bdryEdgeCount; rw [← H_R.coe_edgeFinset, Set.ncard_coe_finset]
        exact Finset.card_le_card (Finset.filter_subset ..)
      have hRed2 : excessSum a' + 2 * a'.length + bdryEdgeCount H_R K_star ≤
          K_star.card + 2 * H_R.edgeSet.ncard := by
        change excessSum a' + 2 * a'.length ≤ K_star.card + 2 * H_R.edgeSet.ncard - bdryEdgeCount H_R K_star at hRed2_raw
        omega
      have hbdry_split : bdryEdgeCount H_R (Ks.toFinset.biUnion id) ≤
          bdryEdgeCount H_R K_star + bdryEdgeCount H_R ((Ks.toFinset.erase K_star).biUnion id) := by
        unfold bdryEdgeCount
        have hsub : H_R.edgeFinset.filter (fun e => ∃ v ∈ Ks.toFinset.biUnion id, v ∈ e) ⊆
            H_R.edgeFinset.filter (fun e => ∃ v ∈ K_star, v ∈ e) ∪
            H_R.edgeFinset.filter (fun e => ∃ v ∈ (Ks.toFinset.erase K_star).biUnion id, v ∈ e) := by
          intro e he; rcases Finset.mem_filter.mp he with ⟨heH, v, hvA, hve⟩
          rcases Finset.mem_biUnion.mp hvA with ⟨K, hK, hvK⟩
          by_cases hEq : K = K_star
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, v, hEq ▸ hvK, hve⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨heH, v, Finset.mem_biUnion.mpr ⟨K, Finset.mem_erase.mpr ⟨hEq, hK⟩, hvK⟩, hve⟩)
        exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have hbdry_rest : bdryEdgeCount H_R ((Ks.toFinset.erase K_star).biUnion id) ≤ e_const - 1 := by
        have h1 := bdryEdgeCount_le_sum_bdryDef hHR_le_Grem hcomp (Finset.erase_subset K_star Ks.toFinset)
        have h2 : ∑ K ∈ Ks.toFinset.erase K_star, bdryDef G 3 K ≤ (Ks.toFinset.erase K_star).card := by
          calc ∑ K ∈ Ks.toFinset.erase K_star, bdryDef G 3 K
              ≤ ∑ _K ∈ Ks.toFinset.erase K_star, 1 := Finset.sum_le_sum (fun K hK =>
                  (hcomp K (List.mem_toFinset.mp (Finset.mem_of_mem_erase hK))).hb_le)
            _ = (Ks.toFinset.erase K_star).card := by simp
        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr hK_mem), List.toFinset_card_of_nodup hnd] at h2
        omega
      have hwtot_eq : (Ks.map (fun K => K.card / 2)).sum = W₁ + W₂ + w_star := by
        have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = (Ks.map (fun K => K.card / 2)).sum := List.sum_toFinset _ hnd
        have herase : w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = ∑ K ∈ Ks.toFinset, K.card / 2 :=
          Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
        have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
        omega
      have hW1_lt : W₁ < a.length := by omega
      have hW2r_lt : W₂ + X.card < b.length := by
        change 1 ≤ b.length - (W₂ + X.card) at ht'_pos; omega
      have heH_HR : 2 * k₂ + k₁ + H_R.edgeSet.ncard ≤ H.edgeSet.ncard := by
        change 2 * k₂ + H₂.edgeSet.ncard ≤ H.edgeSet.ncard at hUB_e
        change H_R.edgeSet.ncard + k₁ = H₂.edgeSet.ncard at hHR_add
        omega
      have ht'_eq : k₂ + k₁ + 1 = t' := by
        change k₂ ≤ t' - 1 at hUB_le; omega
      have hec_pos : 1 ≤ e_const := by omega
      have hRed2' : countGe a' 2 + 2 * s' + bdryEdgeCount H_R K_star ≤
          2 * w_star + 1 + 2 * H_R.edgeSet.ncard := by
        rw [ha'_len, hK_card] at hRed2; omega
      have hs'_gt' : w_star + 1 ≤ s' := hs'_gt
      have ht'_le' : t' ≤ w_star := ht'_le
      have hec_sub : (e_const - 1) + 1 = e_const := Nat.sub_add_cancel hec_pos
      rcases hmatch_all with hmatch | hall_bdry
      · change (Ks.map (fun K => K.card / 2)).sum + k₁ + H_R.edgeSet.ncard -
          bdryEdgeCount H_R (Ks.toFinset.biUnion id) ≤ matchingNum G at hmatch
        have hmatch' : w_star + k₁ + H_R.edgeSet.ncard + 2 ≤
            s' + X.card + t' + bdryEdgeCount H_R K_star + (e_const - 1) := by
          have h1 : W₁ + s' = a.length := Nat.add_sub_of_le (le_of_lt hW1_lt)
          have h2 : W₂ + X.card + t' = b.length := Nat.add_sub_of_le (le_of_lt hW2r_lt)
          omega
        change s' + countGe a' 2 + 2 * t' ≤ X.card + 2 * w_star + e_const + H.edgeSet.ncard + 1
        linarith only [hRed2', hmatch', heH_HR, ht'_eq, ht'_le', hec_sub]
      · change bdryEdgeCount H_R (Ks.toFinset.biUnion id) = H_R.edgeSet.ncard at hall_bdry
        have hall' : H_R.edgeSet.ncard ≤ bdryEdgeCount H_R K_star + (e_const - 1) := by omega
        change s' + countGe a' 2 + 2 * t' ≤ X.card + 2 * w_star + e_const + H.edgeSet.ncard + 1
        linarith only [hRed2', hall', heH_HR, ht'_eq, hs'_gt', ht'_le', hec_sub]
theorem gap3_leaf3_d3_multi_K_caseII {N : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = 4)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = 3)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G 3 K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (he_del : G.edgeSet.ncard = 3 * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : 3 * layerW (shiftFam n m d S 0) 4 ≤
      2 * (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : 3 * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (hTne : ∃ h ∈ Finset.Icc 1 3,
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h <
        layerW (shiftFam n m d S 0) h)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) 4 ≤
        ((Ks.erase K).map (fun K' => (3 - bdryDef G 3 K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 3,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h') :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (3 - bdryDef G 3 K) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
  obtain ⟨hW1_eq, hW2_eq, _, _⟩ := shiftFam_layerW_upper_k0 (D := 3) le_rfl hn hm hS hmem haD hb2
  change layerW F 1 = a_top.length + b_top.length - 1 at hW1_eq
  change layerW F 2 = max (countGe a_top 2 + b_top.length - 1) (a_top.length + countGe b_top 2 - 1) at hW2_eq
  have h1_not_trapped : layerW F 1 ≤ Δ + layerW F' 1 := by
    obtain ⟨y, hyA, hya, hyb⟩ := h1_hit
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
      hyA (h := 1) (u := 1) (v := 1) le_rfl (by omega)
      (by rw [ns_countGe_one_eq_length ha_v]; exact hya)
      (by rw [ns_countGe_one_eq_length hb_v]; exact hyb)
    rw [ns_countGe_one_eq_length ha_v, ns_countGe_one_eq_length hb_v] at hdrop
    change a_top.length + b_top.length - 1 ≤ Δ + layerW F' 1 at hdrop
    omega
  rcases d3_multi_K_W3_add_W4_le hn hm hS hG hell hIH a_top b_top hmem Ks hnd hdisj hK2 hcomp
      hWtop_2e X he_X h1_not_trapped hTne hEr with hdone | ⟨h2_trap, hW34⟩
  · exact hdone
  · have hLF_eq : targetLFam F = layerW F 1 + layerW F 2 + layerW F 3 + layerW F 4 := by
      rw [targetLFam_eq_sum_layerW_D hF_val hell,
          show Finset.Icc 1 (3 + 1) = insert 1 (insert 2 (insert 3 {4})) by decide,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]; ring
    have hlen_F : lenFam F = a_top.length + b_top.length - 1 := by
      apply le_antisymm
      · refine Finset.sup_le (fun p hp => ?_)
        obtain ⟨_, x, hxS, c, hc, hxa, hxb⟩ := mem_shiftFam_iff.mp hp
        have hcz : c = 0 := by omega
        subst hcz
        rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at hxa
        rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hxb
        obtain ⟨_, x0, hx0S, c0, hc0, hx0a, hx0b⟩ := mem_shiftFam_iff.mp hmem
        have hc0z : c0 = 0 := by omega
        subst hc0z; dsimp only at hx0a hx0b
        rw [dropSeqIter_zero (fun z hz => hn.2.1 z (List.mem_of_mem_drop hz))] at hx0a
        rw [Nat.sub_zero, dropSeqIter_zero (fun z hz => hm.2.1 z (List.mem_of_mem_drop hz))] at hx0b
        have h1 := isValidSeq_length_pos (hF_val p hp).1; have h2 := isValidSeq_length_pos (hF_val p hp).2
        have hxle := hS x hxS; have hx0le := hS x0 hx0S
        have hpa : p.1.length = n.length - x := by rw [hxa, List.length_drop]
        have hpb : p.2.length = m.length - (d - x) := by rw [hxb, List.length_drop]
        have ha0l : a_top.length = n.length - x0 := by rw [hx0a, List.length_drop]
        have hb0l : b_top.length = m.length - (d - x0) := by rw [hx0b, List.length_drop]
        omega
      · exact Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hmem
    have hnu_ab : matchingNum G ≤ a_top.length + b_top.length - 2 := by
      have := isValidSeq_length_pos ha_v; have := isValidSeq_length_pos hb_v; omega
    have hca2_pos : 1 ≤ countGe a_top 2 :=
      Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) 2).mp (by omega))
    have hcb2_pos : 1 ≤ countGe b_top 2 :=
      Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
    have h2_trap' : Δ + layerW F' 2 < layerW F 2 := h2_trap
    have hW34' : layerW F 3 + layerW F 4 + X.card ≤ Δ + 1 := hW34
    by_cases hbrA : a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1
    ·
      have hW2_val : layerW F 2 = countGe a_top 2 + b_top.length - 1 := by rw [hW2_eq]; exact max_eq_left hbrA
      have htrapA : ∀ y ∈ achievableSet Ks X, y < countGe a_top 2 →
          ((Ks.map (fun K => K.card / 2)).sum + X.card) - y < b_top.length → False := by
        intro y hy hya hyb
        have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
          hy (h := 2) (u := 2) (v := 1) (by omega) (by omega) hya
          (by rw [ns_countGe_one_eq_length hb_v]; omega)
        rw [ns_countGe_one_eq_length hb_v] at hdrop
        change countGe a_top 2 + b_top.length - 1 ≤ Δ + layerW F' 2 at hdrop; omega
      obtain ⟨K_star, hK_mem, Ks₁, hKs₁_sub, _, hW1r_lt, _, hs_gt, hW2r_lt, ht_le⟩ :=
        exists_gap_partition_tight_upper hnd hca2_pos (isValidSeq_length_pos hb_v)
          (by omega) htrapA (by
            obtain ⟨y, hy, hya, hyb⟩ := h1_hit; exact ⟨y, hy, hya, by omega⟩)
      set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
      set W₁ := ∑ K ∈ Ks₁, K.card / 2
      set W₂ := ∑ K ∈ Ks₂, K.card / 2
      set w_star := K_star.card / 2
      have hΔ_split : Δ = W₁ + W₂ + X.card + w_star := by
        have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
        have herase : w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
          rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
        have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
        omega
      have hside := d3_multi_K_side_close ha_v hb_v (hG _ hmem) hnu_ab hnd hdisj hcomp hnuK
        hK_mem hKs₁_sub (X := X) (by change w_star < a_top.length - W₁; omega)
        (by change 1 ≤ b_top.length - (W₂ + X.card); omega)
        (by change b_top.length - (W₂ + X.card) ≤ w_star; omega)
      have hca2_dr := countGe_le_add_drop ha_v.2.2 W₁ 2
      change (a_top.length - W₁) + countGe (a_top.drop W₁) 2 + 2 * (b_top.length - (W₂ + X.card)) ≤
        X.card + 2 * w_star + e_const + H.edgeSet.ncard + 1 at hside
      omega
    ·
      push Not at hbrA
      have hW2_val : layerW F 2 = a_top.length + countGe b_top 2 - 1 := by rw [hW2_eq]; exact max_eq_right (le_of_lt hbrA)
      have htrapB : ∀ z ∈ achievableSet Ks X, z < countGe b_top 2 →
          ((Ks.map (fun K => K.card / 2)).sum + X.card) - z < a_top.length → False := by
        intro z hz hzb hza
        have hz_le : z ≤ (Ks.map (fun K => K.card / 2)).sum + X.card := achievableSet_le_delta hnd hz
        have hyA : ((Ks.map (fun K => K.card / 2)).sum + X.card) - z ∈ achievableSet Ks X :=
          (achievableSet_symm hnd hz_le).mp hz
        have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
          hyA (h := 2) (u := 1) (v := 2) (by omega) (by omega)
          (by rw [ns_countGe_one_eq_length ha_v]; exact hza) (by omega)
        rw [ns_countGe_one_eq_length ha_v] at hdrop
        change a_top.length + countGe b_top 2 - 1 ≤ Δ + layerW F' 2 at hdrop; omega
      have h1_hit_sym : ∃ z ∈ achievableSet Ks X, z < b_top.length ∧
          ((Ks.map (fun K => K.card / 2)).sum + X.card) - z < a_top.length := by
        obtain ⟨y, hyA, hya, hyb⟩ := h1_hit
        have hy_le := achievableSet_le_delta hnd hyA
        exact ⟨((Ks.map (fun K => K.card / 2)).sum + X.card) - y,
          (achievableSet_symm hnd hy_le).mp hyA, by omega, by omega⟩
      obtain ⟨K_star, hK_mem, Ks₂, hKs₂_sub, _, hW2r_lt, _, ht_gt, hW1r_lt, hs_le⟩ :=
        exists_gap_partition_tight_upper hnd hcb2_pos (isValidSeq_length_pos ha_v)
          (by omega) htrapB h1_hit_sym
      set Ks₁ := (Ks.toFinset.erase K_star) \ Ks₂
      set W₂ := ∑ K ∈ Ks₂, K.card / 2
      set W₁ := ∑ K ∈ Ks₁, K.card / 2
      set w_star := K_star.card / 2
      have hΔ_split : Δ = W₁ + W₂ + X.card + w_star := by
        have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
        have herase : w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
          rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
        have hpart : W₁ + W₂ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₂_sub
        omega
      have hArr_sym : Arrows G (starForestL b_top) (starForestL a_top) := by
        intro R hRG
        have hcompl : G \ R ≤ G := fun _ _ h => h.1
        rcases hG _ hmem (G \ R) hcompl with h1 | h2
        · right; exact h1
        · left
          have heq : G \ (G \ R) = R := by
            ext x y; simp only [SimpleGraph.sdiff_adj]
            exact ⟨fun ⟨_, hnot⟩ => by by_contra hR; exact hnot ⟨‹_›, hR⟩,
              fun hR => ⟨hRG hR, fun h => h.2 hR⟩⟩
          rwa [heq] at h2
      have hside := d3_multi_K_side_close hb_v ha_v hArr_sym (by omega) hnd hdisj hcomp hnuK
        hK_mem hKs₂_sub (X := X) (by change w_star < b_top.length - W₂; omega)
        (by change 1 ≤ a_top.length - (W₁ + X.card); omega)
        (by change a_top.length - (W₁ + X.card) ≤ w_star; omega)
      have hcb2_dr := countGe_le_add_drop hb_v.2.2 W₂ 2
      change (b_top.length - W₂) + countGe (b_top.drop W₂) 2 + 2 * (a_top.length - (W₁ + X.card)) ≤
        X.card + 2 * w_star + e_const + H.edgeSet.ncard + 1 at hside
      omega
set_option maxHeartbeats 400000 in
theorem gap3_leaf3_d4_multi_K_2inT_noChit_brA {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (h2_trap : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 2 <
      layerW (shiftFam n m d S 0) 2)
    (hbrA : a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1)
    (hno_Chit : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤
        max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hArr_ab := hG (a_top, b_top) hmem
  have ha_le_D : ∀ i : Fin a_top.length, a_top[i] ≤ D := fun i => by
    have h1 : a_top[i] ≤ a_top[0]'(isValidSeq_length_pos ha_v) :=
      isValidSeq_antitone ha_v (show (⟨0, isValidSeq_length_pos ha_v⟩ : Fin a_top.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    omega
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
  obtain ⟨hW1_eq, hW2_eq, _, hWtop_ge⟩ := shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2
  change layerW F 1 = a_top.length + b_top.length - 1 at hW1_eq
  change layerW F 2 = max (countGe a_top 2 + b_top.length - 1) (a_top.length + countGe b_top 2 - 1) at hW2_eq
  change countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) at hWtop_ge
  have hW2_val : layerW F 2 = countGe a_top 2 + b_top.length - 1 := by rw [hW2_eq]; exact max_eq_left hbrA
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hca2_pos : 1 ≤ countGe a_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) 2).mp (by omega))
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
  have h2W_ec : 2 * layerW F (D + 1) ≤ e_const := by
    have : 4 * layerW F (D + 1) ≤ D * layerW F (D + 1) := Nat.mul_le_mul_right _ hD; omega
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have htrapA : ∀ y ∈ achievableSet Ks X, y < countGe a_top 2 →
      ((Ks.map (fun K => K.card / 2)).sum + X.card) - y < b_top.length → False := by
    intro y hy hya hyb
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
      hy (h := 2) (u := 2) (v := 1) (by omega) (by omega) hya
      (by rw [ns_countGe_one_eq_length hb_v]; omega)
    rw [ns_countGe_one_eq_length hb_v] at hdrop
    change countGe a_top 2 + b_top.length - 1 ≤ Δ + layerW F' 2 at hdrop; omega
  obtain ⟨K_star, hK_mem, Ks₁, hKs₁_sub, _, hW1r_lt, hca2_le, hs_gt, hW2r_lt, ht_le⟩ :=
    exists_gap_partition_tight_upper hnd hca2_pos (isValidSeq_length_pos hb_v)
      (by dsimp only [Δ, w_tot] at h2_trap; omega) htrapA (by
        obtain ⟨y, hy, hya, hyb⟩ := h1_hit; exact ⟨y, hy, hya, by omega⟩)
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set w_star := K_star.card / 2
  set Δ' := W₁ + W₂ + X.card
  set s := a_top.length
  set t := b_top.length
  set s' := s - W₁
  set t' := t - (W₂ + X.card)
  set a' := a_top.drop W₁
  set b' := b_top.drop (W₂ + X.card)
  have hK_card : K_star.card = 2 * w_star + 1 := by
    have := oddDegDComp_card_eq (hcomp K_star hK_mem); omega
  have hΔ_split : Δ = Δ' + w_star := by
    have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd, hw_eq]
    have herase : w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
    have hpart : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
    omega
  have hG_lb : D * Δ' + D * w_star + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have h1 : D * Δ = D * w_tot + D * X.card := Nat.mul_add ..
    have h2 : D * Δ = D * Δ' + D * w_star := by rw [hΔ_split, Nat.mul_add]
    dsimp only [Δ, w_tot, e_const, H] at he_del he_X h1 h2 ⊢; omega
  have hW1_lt_s : W₁ < s := by dsimp only [W₁, w_star, s] at hs_gt ⊢; omega
  have hW2r_lt_t : W₂ + X.card < t := hW2r_lt
  have hs'_gt : w_star < s' := by dsimp only [W₁, w_star, s, s'] at hs_gt ⊢; omega
  have ht'_pos : 1 ≤ t' := by dsimp only [W₂, t, t'] at hW2r_lt_t ⊢; omega
  have ht'_le : t' ≤ w_star := by dsimp only [W₂, w_star, t, t'] at ht_le ⊢; omega
  have ha'_len : a'.length = s' := List.length_drop
  have hb'_len : b'.length = t' := List.length_drop
  have hca'2_le : countGe a' 2 ≤ w_star := by
    rw [ns_countGe_drop_antitone ha_v.2.2 W₁ 2]
    dsimp only [W₁, w_star] at hca2_le ⊢; omega
  have hca'2_le_s' : countGe a' 2 ≤ s' := by rw [← ha'_len]; exact List.length_filter_le ..
  have hcb'2_eq : countGe b' 2 = countGe b_top 2 - (W₂ + X.card) := ns_countGe_drop_antitone hb_v.2.2 (W₂ + X.card) 2
  have hcb'2_le_t' : countGe b' 2 ≤ t' := by rw [← hb'_len]; exact List.length_filter_le ..
  have hcb'2_le_Wtop : countGe b' 2 ≤ layerW F (D + 1) := by omega
  set B := (Finset.Icc 3 D).filter (fun h => countGe a_top h + t - 1 < countGe a_top (h - 1) + countGe b_top 2 - 1)
  have hB_sub2 : B ⊆ Finset.Icc 2 D := fun h hB =>
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hB).1).1; omega,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hB).1).2⟩
  have h2_notB : 2 ∉ B := fun h2 => by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1; omega
  have hB_card_le : B.card ≤ D - 2 := by
    have hle : B.card ≤ (Finset.Icc 3 D).card := Finset.card_le_card (Finset.filter_subset ..)
    rw [Nat.card_Icc] at hle; omega
  have hWh_A : ∀ h ∈ (Finset.Icc 2 D) \ (B ∪ ∅), layerW F h ≤ countGe a_top h + t - 1 := by
    intro h hh; rw [Finset.union_empty] at hh
    rcases Finset.mem_sdiff.mp hh with ⟨hI, hnotB⟩
    by_cases h2 : h = 2
    · subst h2; exact le_of_eq hW2_val
    · have hI3 : h ∈ Finset.Icc 3 D := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega,
        (Finset.mem_Icc.mp hI).2⟩
      have hnot : ¬ countGe a_top h + t - 1 < countGe a_top (h - 1) + countGe b_top 2 - 1 :=
        fun hlt => hnotB (Finset.mem_filter.mpr ⟨hI3, hlt⟩)
      have hnc := hno_Chit h hI3
      exact le_trans hnc (max_le le_rfl (not_lt.mp hnot))
  have hWh_B : ∀ h ∈ B, layerW F h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1 := fun h hB => by
    have hI3 := (Finset.mem_filter.mp hB).1
    have hlt := (Finset.mem_filter.mp hB).2
    exact le_trans (hno_Chit h hI3) (max_le (le_of_lt hlt) le_rfl)
  by_cases hB0 : B = ∅
  ·
    have hWh_allA : ∀ h ∈ Finset.Icc 2 D, layerW F h ≤ countGe a_top h + t - 1 := fun h hh =>
      hWh_A h (by rw [hB0, Finset.union_empty, Finset.sdiff_empty]; exact hh)
    by_cases hΔ'_lt : Δ' < t
    · let Ks' := Ks.erase K_star
      have hnd' : Ks'.Nodup := hnd.erase K_star
      have hdisj' : Ks'.Pairwise Disjoint := hdisj.sublist List.erase_sublist
      have hsub' : ∀ K ∈ Ks', K ∈ Ks := fun K hK => List.mem_of_mem_erase hK
      obtain ⟨hec', hΔ'_pos⟩ := erase_any_K_wtop_le (by omega) hnd hK2 hcomp hWtop_2e hK_mem
      have hw'_eq : (Ks'.map (fun K => (K.card - 1) / 2)).sum = W₁ + W₂ := by
        have h1 : (Ks'.map (fun K => (K.card - 1) / 2)).sum = (Ks'.map (fun K => K.card / 2)).sum := by
          congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hsub' K hK)); omega)
        have htf : Ks'.toFinset = Ks.toFinset.erase K_star := by ext K; simp [Ks', hnd.mem_erase_iff]
        rw [h1, ← List.sum_toFinset _ hnd', htf]
        have hsd := Finset.sum_sdiff hKs₁_sub (f := fun K : Finset (Fin N) => K.card / 2)
        change W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 at hsd; omega
      refine selective_drop_IH_close (by omega) hn hm hS hG hell hIH hnd' hdisj' hsub' hcomp he_X hec' ?_
        (targetLFam_shiftFam_extract_lt (by omega) hn hm hS hell hnd'
          (fun K hK => hcomp K (hsub' K hK)) (by dsimp only [Ks']; omega))
      intro h hh
      have hy0 : 0 ∈ achievableSet Ks' X := mem_achievableSet_iff.mpr ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩
      have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd' (fun K hK => (hcomp K (hsub' K hK)).hodd)
        hy0 (h := h) (u := h) (v := 1) (Finset.mem_Icc.mp hh).1 (by omega)
        (by have := (getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) h).mp (by have := (Finset.mem_Icc.mp hh).2; omega); omega)
        (by rw [ns_countGe_one_eq_length hb_v]; change Δ' < t at hΔ'_lt; omega)
      rw [ns_countGe_one_eq_length hb_v] at hdrop
      by_cases h1 : h = 1
      · subst h1; rw [ns_countGe_one_eq_length ha_v] at hdrop; dsimp only [F, s, t] at hW1_eq ⊢; omega
      · have hA_h := hWh_allA h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
        dsimp only [F, s, t] at hA_h ⊢; omega
    · have hW1_ge_t' : t' ≤ W₁ := by omega
      have hglob := (sum_layerW_k0_global (by omega) ha_v hb_v ha_le_D hW1_eq
        (Finset.empty_subset _) (Finset.empty_subset _) (Finset.disjoint_empty_right _)
        (by intro h hh; rw [Finset.union_empty, Finset.sdiff_empty] at hh; exact hWh_allA h hh)
        (by simp) (by simp)).1 rfl
      simp only [Finset.card_empty, zero_mul, add_zero, Nat.sub_zero] at hglob
      change ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ (excessSum a_top + s) + D * (t - 1) at hglob
      have hpull := pull_top_out_of_drop ha_v (by omega) ha_le_D W₁
      have huf := uncond_forest_bound ha_v hb_v hArr_ab hK_mem (hcomp K_star hK_mem).hodd hKs₁_sub (X := X)
        (by omega) ht'_pos ht'_le
      change excessSum a' + a'.length + t' ≤ 2 * w_star + 1 + H.edgeSet.ncard at huf
      have hmul_D : D * Δ' = D * W₁ + D * (W₂ + X.card) := by
        have : Δ' = W₁ + (W₂ + X.card) := by omega
        rw [this, Nat.mul_add]
      have hmul_W1 : D * W₁ = W₁ + (D - 1) * W₁ := by
        have : D = 1 + (D - 1) := by omega
        conv_lhs => rw [this, Nat.add_mul, one_mul]
      have hmul_t : D * (t - 1) = D * (W₂ + X.card) + D * (t' - 1) := by
        have : t - 1 = (W₂ + X.card) + (t' - 1) := by omega
        rw [this, Nat.mul_add]
      have hmul_t' : D * (t' - 1) + D = D * t' := by
        calc D * (t' - 1) + D = D * ((t' - 1) + 1) := by rw [Nat.mul_add, mul_one]
          _ = D * t' := by rw [Nat.sub_add_cancel ht'_pos]
      have hmul_t'2 : D * t' = t' + t' + (D - 2) * t' := by
        have : D = 1 + 1 + (D - 2) := by omega
        conv_lhs => rw [this, Nat.add_mul, Nat.add_mul, one_mul]
      have hcaD_le : countGe a_top D ≤ layerW F (D + 1) := by omega
      have hrest : (D - 2) * t' ≤ (D - 2) * w_star := Nat.mul_le_mul_left _ ht'_le
      have hwD : 2 * w_star + (D - 2) * w_star = D * w_star := by
        have : 2 + (D - 2) = D := by omega
        calc 2 * w_star + (D - 2) * w_star = (2 + (D - 2)) * w_star := by ring
          _ = D * w_star := by rw [this]
      linarith only [hLF_sum, hglob, hpull, huf, hmul_D, hmul_W1, hmul_t, hmul_t', hmul_t'2,
        hW1_ge_t', hcaD_le, h2W_ec, hrest, hwD, hG_lb, hD]
  ·
    have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB0
    have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr hBne
    have hdrop_B1 := (sum_layerW_k0_drop (by omega) ha_v hb_v ha_le_D hW1_lt_s hW2r_lt_t hW1_eq
      hB_sub2 (Finset.empty_subset _) (Finset.disjoint_empty_right _) hWh_A hWh_B (by simp)).2 hBne
    simp only [Finset.card_empty, zero_mul, add_zero, Nat.sub_zero, h2_notB, ↓reduceIte] at hdrop_B1
    change ∑ h ∈ Finset.Icc 1 D, layerW F h + countGe a' D ≤
      D * Δ' + (excessSum a' + a'.length) + countGe a' 2 +
      (D - B.card) * (b'.length - 1) + B.card * (countGe b' 2 - 1) at hdrop_B1
    rw [ha'_len, hb'_len] at hdrop_B1
    have hred_of : ∀ (U : Finset (Fin N)), U.card ≤ t' - 1 →
        ∃ (R : SimpleGraph (Fin N)),
          (∀ x y, R.Adj x y → (∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨
            (deleteVertsEdges H U).Adj x y) ∧
          Nonempty ((starForestL a_top).Copy R) := by
      intro U hUc
      let H_R := deleteVertsEdges H U
      let R : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧
            ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
            (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨hy, hx⟩)) (fun hH => Or.inr (Or.inr hH.symm)))⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      rcases hArr_ab R (fun _ _ h => h.1) with hred | hblue
      · exact ⟨R, fun _ _ h => h.2, hred⟩
      · obtain ⟨cB⟩ := hblue; exfalso
        have hB_cov : ∀ x y, (G \ R).Adj x y →
            (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U ∨ y ∈ U ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := by
          intro x y ⟨hGxy, hnotR⟩
          by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
          · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
            by_cases hEq : K = K_star
            · exact absurd ⟨hGxy, Or.inr (Or.inl ⟨hEq ▸ hxK, hEq ▸ hyK⟩)⟩ hnotR
            · by_cases h1 : K ∈ Ks₁
              · exact absurd ⟨hGxy, Or.inl ⟨K, h1, hxK, hyK⟩⟩ hnotR
              · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩, hxK, hyK⟩
          · have hGrem : (delIntEdgesList G Ks).Adj x y := by
              have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, ¬ (x ∈ K ∧ y ∈ K)) →
                  ∀ G₀ : SimpleGraph (Fin N), G₀.Adj x y → (delIntEdgesList G₀ L).Adj x y := by
                intro L; induction L with
                | nil => intro _ _ h; exact h
                | cons K L' ih =>
                  intro hnot G₀ h; refine ih (fun C hC => hnot C (List.mem_cons_of_mem _ hC)) (delIntEdges G₀ K) ?_
                  rw [delIntEdges_adj]; exact ⟨h, hnot K (List.mem_cons_self ..)⟩
              exact haux Ks (fun K hKm hxy => hexK ⟨K, hKm, hxy⟩) G hGxy
            by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
            by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
            by_cases hxU : x ∈ U; · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
            by_cases hyU : y ∈ U; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
            exact absurd ⟨hGxy, Or.inr (Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩)⟩ hnotR
        have hle := blue_starForest_le_starCover (Ks₂ := Ks₂) (X := X) (U₂ := U) (H₂ := ⊥) hb_v hB_cov cB
        simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hle
        dsimp only [Ks₂, W₂, t, t'] at hle hUc ht'_pos; omega
    obtain ⟨U_B, hUB_le, _, hUB_e, hUB_end⟩ := greedy_peel_deg_ge H (d_min := 2) (by omega) (t' - 1)
    rcases hUB_end with hUB_eq | hUB_deg1
    ·
      obtain ⟨R, hRsub, ⟨cA⟩⟩ := hred_of U_B (by omega)
      have h1 := (red_Kstar_HR_edge_bounds (R := R) (H_R := deleteVertsEdges H U_B) (Ks₁ := Ks₁)
        (K_star := K_star) hRsub ha_v cA).1
      change excessSum a' + a'.length ≤ 2 * w_star + (deleteVertsEdges H U_B).edgeSet.ncard at h1
      rw [ha'_len] at h1
      have heH_use : 2 * (t' - 1) + (deleteVertsEdges H U_B).edgeSet.ncard ≤ H.edgeSet.ncard := by
        rw [← hUB_eq]; exact hUB_e
      have hsplit_t : (D - B.card) * (t' - 1) = 2 * (t' - 1) + (D - B.card - 2) * (t' - 1) := by
        have : D - B.card = 2 + (D - B.card - 2) := by omega
        conv_lhs => rw [this, Nat.add_mul]
      have hsplit_b : B.card * (countGe b' 2 - 1) = (countGe b' 2 - 1) + (B.card - 1) * (countGe b' 2 - 1) := by
        have : B.card = 1 + (B.card - 1) := by omega
        conv_lhs => rw [this, Nat.add_mul, one_mul]
      have hrem_t : (D - B.card - 2) * (t' - 1) ≤ (D - B.card - 2) * w_star := Nat.mul_le_mul_left _ (by omega)
      have hrem_b : (B.card - 1) * (countGe b' 2 - 1) ≤ (B.card - 1) * w_star := Nat.mul_le_mul_left _ (by omega)
      have hwD : 2 * w_star + w_star + (D - B.card - 2) * w_star + (B.card - 1) * w_star = D * w_star := by
        have : 2 + 1 + (D - B.card - 2) + (B.card - 1) = D := by omega
        calc 2 * w_star + w_star + (D - B.card - 2) * w_star + (B.card - 1) * w_star
            = (2 + 1 + (D - B.card - 2) + (B.card - 1)) * w_star := by ring
          _ = D * w_star := by rw [this]
      have hcb_m1_W : countGe b' 2 - 1 ≤ layerW F (D + 1) := by omega
      linarith only [hLF_sum, hdrop_B1, h1, heH_use, hsplit_t, hsplit_b, hrem_t, hrem_b, hwD,
        hca'2_le, hcb_m1_W, h2W_ec, hG_lb]
    ·
      set H₂ := deleteVertsEdges H U_B
      set k₂ := U_B.card
      set k₁ := (t' - 1) - k₂
      have hH₂_deg : ∀ v, H₂.degree v ≤ 1 := fun v => by have := hUB_deg1 v; omega
      have hD_B_ge1 : 1 ≤ D - B.card - 1 := by omega
      have hsplit_t1 : (D - B.card) * (t' - 1) = (t' - 1) + (D - B.card - 1) * (t' - 1) := by
        have : D - B.card = 1 + (D - B.card - 1) := by omega
        conv_lhs => rw [this, Nat.add_mul, one_mul]
      have hsplit_b1 : B.card * (countGe b' 2 - 1) = (countGe b' 2 - 1) + (B.card - 1) * (countGe b' 2 - 1) := by
        have : B.card = 1 + (B.card - 1) := by omega
        conv_lhs => rw [this, Nat.add_mul, one_mul]
      have hrem_t1 : (D - B.card - 1) * (t' - 1) + (D - B.card - 1) ≤ (D - B.card - 1) * w_star := by
        calc (D - B.card - 1) * (t' - 1) + (D - B.card - 1) = (D - B.card - 1) * ((t' - 1) + 1) := by rw [Nat.mul_add, mul_one]
          _ = (D - B.card - 1) * t' := by rw [Nat.sub_add_cancel ht'_pos]
          _ ≤ (D - B.card - 1) * w_star := Nat.mul_le_mul_left _ ht'_le
      have hrem_b1 : (B.card - 1) * (countGe b' 2 - 1) ≤ (B.card - 1) * w_star := Nat.mul_le_mul_left _ (by omega)
      have hwD2 : 2 * w_star + (D - B.card - 1) * w_star + (B.card - 1) * w_star = D * w_star := by
        have : 2 + (D - B.card - 1) + (B.card - 1) = D := by omega
        calc 2 * w_star + (D - B.card - 1) * w_star + (B.card - 1) * w_star
            = (2 + (D - B.card - 1) + (B.card - 1)) * w_star := by ring
          _ = D * w_star := by rw [this]
      by_cases htau_lt : k₂ + H₂.edgeSet.ncard < t'
      ·
        have hiso := vertex_isolation_bound_with_U (Ks := Ks) (K_star := K_star) (Ks₁ := Ks₁)
          (X := X) (U₂ := U_B) ha_v hb_v hArr_ab hK_mem hKs₁_sub
          (by dsimp only [H₂, H, k₂, Ks₂, W₂, t, t'] at htau_lt ⊢; omega)
          (by dsimp only [H₂, H, k₂, Ks₂, W₂, t, t'] at htau_lt ht'_le ⊢; omega)
        change excessSum a' + 2 * a'.length + t' ≤ K_star.card + 1 + (k₂ + H₂.edgeSet.ncard) at hiso
        rw [ha'_len, hK_card] at hiso
        have htau_eH : k₂ + H₂.edgeSet.ncard ≤ H.edgeSet.ncard := by
          change 2 * k₂ + H₂.edgeSet.ncard ≤ H.edgeSet.ncard at hUB_e; omega
        have ht'_sub : (t' - 1) + 1 = t' := Nat.sub_add_cancel ht'_pos
        have hcb_m1_W : countGe b' 2 - 1 ≤ layerW F (D + 1) := by omega
        linarith only [hLF_sum, hdrop_B1, hiso, hca'2_le_s', htau_eH, ht'_sub,
          hsplit_t1, hsplit_b1, hrem_t1, hrem_b1, hwD2, hcb_m1_W, h2W_ec, hG_lb, hD_B_ge1]
      ·
        by_cases hk2_lt : k₂ < countGe b' 2
        · have hiso := vertex_isolation_bound_with_U_deg2 (Ks := Ks) (K_star := K_star) (Ks₁ := Ks₁)
            (X := X) (U₂ := U_B) ha_v hb_v hArr_ab hK_mem hKs₁_sub hH₂_deg
            (by dsimp only [k₂, Ks₂, W₂, b'] at hk2_lt ⊢; exact hk2_lt)
            (by dsimp only [k₂, Ks₂, W₂, b'] at hk2_lt hcb'2_le_t' ht'_le ⊢; omega)
          change excessSum a' + 2 * a'.length + countGe b' 2 ≤ K_star.card + 1 + k₂ at hiso
          rw [ha'_len, hK_card] at hiso
          have hk2_eH : (t' - 1) + k₂ ≤ H.edgeSet.ncard := by
            change 2 * k₂ + H₂.edgeSet.ncard ≤ H.edgeSet.ncard at hUB_e; omega
          have hcb_sub : (countGe b' 2 - 1) + 1 = countGe b' 2 := Nat.sub_add_cancel (by omega)
          have hW_ec : layerW F (D + 1) ≤ e_const := by omega
          linarith only [hLF_sum, hdrop_B1, hiso, hca'2_le_s', hk2_eH, hcb_sub,
            hsplit_t1, hsplit_b1, hrem_t1, hrem_b1, hwD2, hW_ec, hG_lb, hD_B_ge1]
        · push Not at hk2_lt
          obtain ⟨U₁, hU₁_eq, hU₁_e, _⟩ :=
            smart_u1_matching_bound_allKs (G := H₂) (Ks := []) le_rfl hH₂_deg
              (by simp) (by simp) (by simp) (k₁ := k₁) (by omega)
          set H_R := deleteVertsEdges H₂ U₁
          have hHR_deg : ∀ v, H_R.degree v ≤ 1 := fun v => le_trans (degree_le_of_le (deleteVertsEdges_le _ _)) (hH₂_deg v)
          have hdel_un : deleteVertsEdges H (U_B ∪ U₁) = H_R := by
            ext x y; simp only [H_R, H₂, deleteVertsEdges, Finset.mem_union, not_or]; tauto
          have hUc : (U_B ∪ U₁).card ≤ t' - 1 := le_trans (Finset.card_union_le ..) (by omega)
          obtain ⟨R, hRsub, ⟨cA⟩⟩ := hred_of (U_B ∪ U₁) hUc
          rw [hdel_un] at hRsub
          have hRed_cg2 := (red_Kstar_HR_extra_bounds (R := R) (H_R := H_R) (Ks₁ := Ks₁) (K_star := K_star)
            hRsub ha_v cA).2 hHR_deg
          change countGe a' 2 + excessSum a' + a'.length ≤ K_star.card + H_R.edgeSet.ncard at hRed_cg2
          rw [ha'_len, hK_card] at hRed_cg2
          have heH_HR : (t' - 1) + k₂ + H_R.edgeSet.ncard ≤ H.edgeSet.ncard := by
            change 2 * k₂ + H₂.edgeSet.ncard ≤ H.edgeSet.ncard at hUB_e
            change H_R.edgeSet.ncard + k₁ = H₂.edgeSet.ncard at hU₁_e
            omega
          have hW_ec : layerW F (D + 1) ≤ e_const := by omega
          have hcb_le_k2 : countGe b' 2 - 1 ≤ k₂ := by omega
          linarith only [hLF_sum, hdrop_B1, hRed_cg2, heH_HR, hcb_le_k2,
            hsplit_t1, hsplit_b1, hrem_t1, hrem_b1, hwD2, hW_ec, hG_lb, hD_B_ge1]
theorem gap3_leaf3_multi_K_dispatch
    {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hnuK : ∀ K ∈ Ks, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hTne : ∃ h ∈ Finset.Icc 1 D,
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h <
        layerW (shiftFam n m d S 0) h)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S 0) h')
    (hres_caseI : (∀ y ∈ achievableSet Ks X, y < a_top.length →
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length → False) →
      targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard)
    (hres_d4 : 4 ≤ D →
      (∃ y ∈ achievableSet Ks X, y < a_top.length ∧
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length) →
      layerW (shiftFam n m d S 0) D + X.card + 1 ≤ (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card →
      ((∃ h ∈ Finset.Icc 3 D,
          max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
          layerW (shiftFam n m d S 0) h) ∨
        layerW (shiftFam n m d S 0) 2 ≤ ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
            (finsetAdd S (achievableSet Ks X)) 0) 2 ∨
        (2 ≤ countGe b_top 2 ∧ countGe a_top 2 + b_top.length - 1 < a_top.length + countGe b_top 2 - 1)) →
      targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  by_cases hno_hit : ∀ y ∈ achievableSet Ks X, y < a_top.length →
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length → False
  · exact hres_caseI hno_hit
  · push Not at hno_hit
    obtain ⟨y0, hy0A, hy0a, hy0b, _⟩ := hno_hit
    have h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length :=
      ⟨y0, hy0A, hy0a, hy0b⟩
    by_cases hD3 : D = 3
    · subst hD3
      exact gap3_leaf3_d3_multi_K_caseII hn hm hS hG hell hnu hIH a_top b_top hmem haD hb2
        Ks hnd hdisj hK2 hcomp hnuK he_del hWtop_2e X he_X h1_hit hTne hEr
    · have hD4 : 4 ≤ D := by omega
      have hFne : (shiftFam n m d S 0).Nonempty := ⟨(a_top, b_top), hmem⟩
      obtain ⟨h_rem, hhrem_I, hWrem_bd, _⟩ :=
        multi_K_layer_separation hD hn hm hS hFne hnd hK2 hcomp hWtop_2e hEr
      have hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
          (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card := by
        have hanti := layerW_antitone_h (shiftFam n m d S 0) (Finset.mem_Icc.mp hhrem_I).2
        omega
      by_cases hChit : ∃ h ∈ Finset.Icc 3 D,
          max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
          layerW (shiftFam n m d S 0) h
      · exact hres_d4 hD4 h1_hit hWD_bd (Or.inl hChit)
      · push Not at hChit
        by_cases h2T : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
            layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
              (finsetAdd S (achievableSet Ks X)) 0) 2 <
            layerW (shiftFam n m d S 0) 2
        · by_cases hbrA : a_top.length + countGe b_top 2 - 1 ≤ countGe a_top 2 + b_top.length - 1
          · exact gap3_leaf3_d4_multi_K_2inT_noChit_brA hD4 hn hm hS hG hell hIH a_top b_top hmem haD hb2
              Ks hnd hdisj hK2 hcomp he_del hWtop_2e X he_X h1_hit h2T hbrA hChit
          · push Not at hbrA
            have hcb2_ge2 : 2 ≤ countGe b_top 2 := by
              by_contra hlt; push Not at hlt
              have hb_v : IsValidSeq b_top := (isValidFam_shiftFam hn hm d S 0 _ hmem).2
              have hcb2_pos : 1 ≤ countGe b_top 2 :=
                Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
              have hcb2_1 : countGe b_top 2 = 1 := by omega
              have hF_val := isValidFam_shiftFam hn hm d S 0
              have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
              obtain ⟨_, hW2_eq, _, _⟩ := shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2
              have hW2_s : layerW (shiftFam n m d S 0) 2 = a_top.length := by
                change layerW (shiftFam n m d S 0) 2 = max _ _ at hW2_eq
                rw [hW2_eq, max_eq_right (le_of_lt hbrA), hcb2_1]; omega
              have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
                congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
              set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
              have hΔ_mem : Δ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
                ⟨Ks.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd, hw_eq]⟩
              have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
                hΔ_mem (h := 2) (u := 1) (v := 2) (by omega) (by omega)
                (by rw [ns_countGe_one_eq_length ha_v]; dsimp only [Δ] at h2T ⊢; omega)
                (by dsimp only [Δ]; omega)
              rw [ns_countGe_one_eq_length ha_v, hcb2_1] at hdrop
              change a_top.length + 1 - 1 ≤ Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) 2 at hdrop
              omega
            exact hres_d4 hD4 h1_hit hWD_bd (Or.inr (Or.inr ⟨hcb2_ge2, hbrA⟩))
        · push Not at h2T
          exact hres_d4 hD4 h1_hit hWD_bd (Or.inr (Or.inl h2T))
end Erdos561
end Mod294
section Mod295
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma arrows_symm_ab {N : ℕ} {G : SimpleGraph (Fin N)} {a b : List ℕ}
    (hArr : Arrows G (starForestL a) (starForestL b)) :
    Arrows G (starForestL b) (starForestL a) := by
  intro R hRG
  have hcompl : G \ R ≤ G := fun _ _ h => h.1
  rcases hArr (G \ R) hcompl with h1 | h2
  · right; exact h1
  · left
    have heq : G \ (G \ R) = R := by
      ext x y; simp only [SimpleGraph.sdiff_adj]
      exact ⟨fun ⟨_, hnot⟩ => by by_contra hR; exact hnot ⟨‹_›, hR⟩,
        fun hR => ⟨hRG hR, fun h => h.2 hR⟩⟩
    rwa [heq] at h2
lemma exists_sublist_sum_in_gap {N : ℕ} :
    ∀ (L : List (Finset (Fin N))), L.Nodup →
    ∀ {M target : ℕ}, (∀ C ∈ L, C.card / 2 ≤ M) →
    target < (L.map (fun C => C.card / 2)).sum →
    ∃ S ⊆ L.toFinset, target < ∑ C ∈ S, C.card / 2 ∧ ∑ C ∈ S, C.card / 2 ≤ target + M := by
  intro L
  induction L with
  | nil => intro _ _ _ _ hlt; simp at hlt
  | cons K rest ih =>
    intro hnd M target hM hlt
    rw [List.nodup_cons] at hnd
    have hK_le : K.card / 2 ≤ M := hM K (List.mem_cons_self ..)
    have hrest_le : ∀ C ∈ rest, C.card / 2 ≤ M := fun C hC => hM C (List.mem_cons_of_mem _ hC)
    by_cases hgt : target < K.card / 2
    · refine ⟨{K}, Finset.singleton_subset_iff.mpr (by simp), ?_, ?_⟩
      · simpa using hgt
      · simp; omega
    · push Not at hgt
      simp only [List.map_cons, List.sum_cons] at hlt
      have hlt' : target - K.card / 2 < (rest.map (fun C => C.card / 2)).sum := by omega
      obtain ⟨S, hS_sub, hS_gt, hS_le⟩ := ih hnd.2 hrest_le hlt'
      have hK_notS : K ∉ S := fun h => hnd.1 (List.mem_toFinset.mp (hS_sub h))
      refine ⟨insert K S, ?_, ?_, ?_⟩
      · intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hCS
        · simp
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (hS_sub hCS)))
      · rw [Finset.sum_insert hK_notS]; omega
      · rw [Finset.sum_insert hK_notS]; omega
theorem subset_max_gap_drop {N : ℕ} {Ks_sub : List (Finset (Fin N))} (hnd : Ks_sub.Nodup)
    {X : Finset (Fin N)} {w_rem u_a u_b : ℕ}
    (hw_max : ∀ C ∈ Ks_sub, C.card / 2 ≤ w_rem)
    (hua : 1 ≤ u_a) (hub : 1 ≤ u_b)
    (hgap : ((Ks_sub.map (fun C => C.card / 2)).sum + X.card) + w_rem + 2 ≤ u_a + u_b) :
    ∃ y ∈ achievableSet Ks_sub X,
      y < u_a ∧ ((Ks_sub.map (fun C => C.card / 2)).sum + X.card) - y < u_b := by
  set w_sub := (Ks_sub.map (fun C => C.card / 2)).sum
  set Δ_sub := w_sub + X.card
  by_cases h0 : Δ_sub < u_b
  · refine ⟨0, mem_achievableSet_iff.mpr ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩,
      by omega, by omega⟩
  · by_cases htop : Δ_sub < u_a
    · refine ⟨Δ_sub, mem_achievableSet_iff.mpr ⟨Ks_sub.toFinset, Finset.Subset.rfl, X.card, le_rfl,
        by rw [List.sum_toFinset _ hnd]⟩, htop, by omega⟩
    · push Not at h0 htop
      set L := Δ_sub - u_b
      by_cases hL_lt : L < w_sub
      · obtain ⟨S, hS_sub, hS_gt, hS_le⟩ := exists_sublist_sum_in_gap Ks_sub hnd hw_max hL_lt
        refine ⟨∑ C ∈ S, C.card / 2,
          mem_achievableSet_iff.mpr ⟨S, hS_sub, 0, Nat.zero_le _, by simp⟩, ?_, ?_⟩
        · omega
        · omega
      · push Not at hL_lt
        set r₁ := L + 1 - w_sub
        have hr₁_le : r₁ ≤ X.card := by omega
        refine ⟨w_sub + r₁,
          mem_achievableSet_iff.mpr ⟨Ks_sub.toFinset, Finset.Subset.rfl, r₁, hr₁_le,
            by rw [List.sum_toFinset _ hnd]⟩, ?_, ?_⟩
        · omega
        · omega
lemma exists_max_mem {α : Type*} :
    ∀ (L : List α), L ≠ [] → ∀ (f : α → ℕ), ∃ x ∈ L, ∀ y ∈ L, f y ≤ f x := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    intro _ f
    cases rest with
    | nil => exact ⟨a, List.mem_cons_self .., fun y hy => by simp at hy; subst hy; exact le_rfl⟩
    | cons b rest' =>
      obtain ⟨m, hm_mem, hm_max⟩ := ih (List.cons_ne_nil b rest') f
      by_cases hle : f m ≤ f a
      · exact ⟨a, List.mem_cons_self .., fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact le_rfl
          · exact le_trans (hm_max y hy') hle⟩
      · push Not at hle
        exact ⟨m, List.mem_cons_of_mem _ hm_mem, fun y hy => by
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact le_of_lt hle
          · exact hm_max y hy'⟩
theorem exists_top_p_erase {N : ℕ} :
    ∀ (p : ℕ) (Ks : List (Finset (Fin N))), Ks.Nodup → Ks.Pairwise Disjoint → p < Ks.length →
    ∃ (Ks_sub Ks_drop : List (Finset (Fin N))),
      Ks_sub.Nodup ∧ Ks_sub.Pairwise Disjoint ∧
      Ks_sub.length = Ks.length - p ∧ Ks_drop.length = p ∧
      (∀ K ∈ Ks_sub, K ∈ Ks) ∧ (∀ K ∈ Ks_drop, K ∈ Ks) ∧
      (∀ K ∈ Ks_drop, ∀ C ∈ Ks_sub, C.card / 2 ≤ K.card / 2) ∧
      (∀ (f : Finset (Fin N) → ℕ), (Ks.map f).sum = (Ks_sub.map f).sum + (Ks_drop.map f).sum) ∧
      (∀ K ∈ Ks, K ∈ Ks_sub ∨ K ∈ Ks_drop) := by
  intro p
  induction p with
  | zero =>
    intro Ks hnd hdisj _
    exact ⟨Ks, [], hnd, hdisj, by simp, rfl, fun _ h => h, by simp, by simp, fun _ => by simp,
      fun _ h => Or.inl h⟩
  | succ p ih =>
    intro Ks hnd hdisj hplt
    have hne : Ks ≠ [] := by intro h; subst h; simp at hplt
    obtain ⟨K_max, hK_mem, hK_max⟩ := exists_max_mem Ks hne (fun K => K.card / 2)
    set Ks1 := Ks.erase K_max
    have hnd1 : Ks1.Nodup := hnd.erase K_max
    have hdisj1 : Ks1.Pairwise Disjoint := hdisj.sublist List.erase_sublist
    have hlen1 : Ks1.length = Ks.length - 1 := List.length_erase_of_mem hK_mem
    have hp1 : p < Ks1.length := by omega
    obtain ⟨Ks_sub, Ks_drop, hnd_s, hdisj_s, hlen_s, hlen_d, hsub1, hdrop1, hge1, hsum1, hcov1⟩ :=
      ih Ks1 hnd1 hdisj1 hp1
    refine ⟨Ks_sub, K_max :: Ks_drop, hnd_s, hdisj_s, by omega, by simp [hlen_d],
      fun K hK => List.mem_of_mem_erase (hsub1 K hK),
      fun K hK => by
        rcases List.mem_cons.mp hK with rfl | hK'
        · exact hK_mem
        · exact List.mem_of_mem_erase (hdrop1 K hK'),
      fun K hK C hC => by
        rcases List.mem_cons.mp hK with rfl | hK'
        · exact hK_max C (List.mem_of_mem_erase (hsub1 C hC))
        · exact hge1 K hK' C hC,
      fun f => by
        have hperm := List.perm_cons_erase hK_mem
        have h1 : (Ks.map f).sum = f K_max + (Ks1.map f).sum := by
          have := (hperm.map f).sum_eq
          simp only [List.map_cons, List.sum_cons] at this
          exact this
        have h2 := hsum1 f
        simp only [List.map_cons, List.sum_cons]; omega,
      fun K hK => by
        by_cases hEq : K = K_max
        · exact Or.inr (hEq ▸ List.mem_cons_self ..)
        · have hK1 : K ∈ Ks1 := (hnd.mem_erase_iff).mpr ⟨hEq, hK⟩
          rcases hcov1 K hK1 with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem _ h2)⟩
lemma telescoping_antitone_sub_le {f : ℕ → ℕ} (hanti : ∀ {a b}, a ≤ b → f b ≤ f a)
    {D : ℕ} {B : Finset ℕ} (hB_sub : B ⊆ Finset.Icc 3 D) (hBne : B.Nonempty) :
    ∑ h ∈ B, (f (h - 1) - f h) ≤ f (B.min' hBne - 1) - f D := by
  set h0 := B.min' hBne
  have hh0_mem : h0 ∈ B := Finset.min'_mem B hBne
  have hh0_I : h0 ∈ Finset.Icc 3 D := hB_sub hh0_mem
  have hB_sub2 : B ⊆ Finset.Icc h0 D := fun h hh =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le B h hh, (Finset.mem_Icc.mp (hB_sub hh)).2⟩
  have hle_full : ∑ h ∈ B, (f (h - 1) - f h) ≤ ∑ h ∈ Finset.Icc h0 D, (f (h - 1) - f h) :=
    Finset.sum_le_sum_of_subset hB_sub2
  have htel : ∀ k, 1 ≤ h0 → ∑ h ∈ Finset.Icc h0 (h0 + k), (f (h - 1) - f h) = f (h0 - 1) - f (h0 + k) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hh0_1
      have hsplit : Finset.Icc h0 (h0 + (k + 1)) = insert (h0 + (k + 1)) (Finset.Icc h0 (h0 + k)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), ih hh0_1]
      have h1 : f (h0 + (k + 1)) ≤ f (h0 + k) := hanti (by omega)
      have h2 : f (h0 + k) ≤ f (h0 - 1) := hanti (by omega)
      have hsub : h0 + (k + 1) - 1 = h0 + k := by omega
      rw [hsub]; omega
  have hD_eq : h0 + (D - h0) = D := by have := (Finset.mem_Icc.mp hh0_I).2; omega
  have htelD := htel (D - h0) (by have := (Finset.mem_Icc.mp hh0_I).1; omega)
  rw [hD_eq] at htelD
  omega
lemma sum_layerW_Icc_le_targetLFam_l3 {F : Finset (List ℕ × List ℕ)} (hF : IsValidFam F) (D : ℕ) :
    ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ targetLFam F :=
  sum_layerW_Icc_le_targetLFam hF D
lemma two_mul_econst_le_D_mul_len {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ)
    (L : List (Finset (Fin N))) :
    2 * (L.map (fun K => (D - bdryDef G D K) / 2)).sum ≤ D * L.length := by
  induction L with
  | nil => simp
  | cons K rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
    have h1 : 2 * ((D - bdryDef G D K) / 2) ≤ D := by omega
    linarith
theorem max_gap_layerW_drop {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {Ks_sub : List (Finset (Fin N))} (hnd_s : Ks_sub.Nodup)
    (hcomp_s : ∀ K ∈ Ks_sub, OddDegDComp G D K)
    {X : Finset (Fin N)} {w_rem : ℕ} (hw_max : ∀ C ∈ Ks_sub, C.card / 2 ≤ w_rem)
    {h : ℕ} (hh : 1 ≤ h)
    (hgt : ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) + w_rem <
      layerW (shiftFam n m d S 0) h) :
    layerW (shiftFam n m d S 0) h ≤
      ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks_sub X)) 0) h := by
  set w_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum
  set Δ_sub := w_sub + X.card
  have hw_eq : (Ks_sub.map (fun K => K.card / 2)).sum = w_sub := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp_s K hK); omega)
  obtain ⟨x, _, u, v, hmem, hu1, hv1, huv, hcu, hcv, hWh_le⟩ :=
    layerW_achieved_pair_k0 (d := d) (S := S) hn hm hh (by omega)
  obtain ⟨y, hyA, hya, hyb⟩ :=
    subset_max_gap_drop (X := X) hnd_s hw_max hcu hcv (by rw [hw_eq]; omega)
  have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd_s
    (fun K hK => (hcomp_s K hK).hodd) hyA (h := h) (u := u) (v := v) hh (by omega) hya
    (by change w_sub + X.card - y < countGe (m.drop (d - x)) v; rw [← hw_eq]; exact hyb)
  exact le_trans hWh_le hd
theorem max_gap_layerW_drop_noChit {N D : ℕ} (_hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {a_top b_top : List ℕ} (_hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (_haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ _hmem).1) = D)
    (_hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ _hmem).2) = 2)
    (_hno_Chit : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤
        max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1))
    {Ks_sub : List (Finset (Fin N))} (hnd_s : Ks_sub.Nodup)
    (hcomp_s : ∀ K ∈ Ks_sub, OddDegDComp G D K)
    {X : Finset (Fin N)} {w_rem : ℕ} (hw_max : ∀ C ∈ Ks_sub, C.card / 2 ≤ w_rem)
    {h : ℕ} (hh : h ∈ Finset.Icc 1 D)
    (hgt : ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) + w_rem <
      layerW (shiftFam n m d S 0) h) :
    layerW (shiftFam n m d S 0) h ≤
      ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks_sub.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks_sub X)) 0) h :=
  max_gap_layerW_drop hn hm hS hnd_s hcomp_s hw_max (Finset.mem_Icc.mp hh).1 hgt
end Erdos561
end Mod295
section Mod296
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma excessSum_eq_countGe_two_of_le_two {b : List ℕ} (hb : IsValidSeq b)
    (hb_le2 : ∀ i : Fin b.length, b[i] ≤ 2) :
    excessSum b = countGe b 2 := by
  have h1 : ∀ i : Fin b.length, b[i] - 1 = if 2 ≤ b[i] then 1 else 0 := fun i => by
    have hpos := isValidSeq_pos hb i
    have hle := hb_le2 i
    split_ifs <;> omega
  unfold excessSum
  simp_rw [h1]
  rw [Finset.sum_boole, Nat.cast_id]
  unfold countGe
  clear h1 hb hb_le2
  induction b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    have hsplit : ((Finset.univ : Finset (Fin (x :: xs).length)).filter (fun i => 2 ≤ (x :: xs)[i])).card =
        (if 2 ≤ x then 1 else 0) +
        ((Finset.univ : Finset (Fin xs.length)).filter (fun i => 2 ≤ xs[i])).card := by
      have hcard := Fin.sum_univ_succ (f := fun i : Fin (xs.length + 1) => if 2 ≤ (x :: xs)[i] then 1 else 0)
      simp only [Finset.sum_boole, Nat.cast_id] at hcard
      exact hcard
    rw [hsplit, ih]
    by_cases hx : 2 ≤ x <;> simp [hx, add_comm]
theorem symm_peeled_forest_bound {N D : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hb_le2 : ∀ i : Fin b.length, b[i] ≤ 2)
    (hArr_ab : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_star : Finset (Fin N)} (hK_mem : K_star ∈ Ks)
    {Ks₂ : Finset (Finset (Fin N))} (hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hs'_pos : 1 ≤ a.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card))
    (hs'_le : a.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card) ≤ K_star.card / 2)
    (hcb2'_gt : X.card < countGe b 2 - ∑ K ∈ Ks₂, K.card / 2)
    (_hcb2'_le : countGe b 2 - ∑ K ∈ Ks₂, K.card / 2 ≤ K_star.card / 2)
    (ht'_gt : K_star.card / 2 < b.length - ∑ K ∈ Ks₂, K.card / 2) :
    (b.length - ∑ K ∈ Ks₂, K.card / 2) + (countGe b 2 - ∑ K ∈ Ks₂, K.card / 2) +
      (a.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card)) +
      min ((a.length - ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card)) - 1)
          ((countGe b 2 - ∑ K ∈ Ks₂, K.card / 2) - 1) ≤
      2 * (K_star.card / 2) + 1 + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard := by
  set Ks₁ := (Ks.toFinset.erase K_star) \ Ks₂
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set w_star := K_star.card / 2
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  set s' := a.length - (W₁ + X.card)
  set t' := b.length - W₂
  set cb2' := countGe b 2 - W₂
  set b' := b.drop W₂
  have hK_card : K_star.card = 2 * w_star + 1 := by have := oddDegDComp_card_eq (hcomp K_star hK_mem); omega
  have hArr_sym : Arrows G (starForestL b) (starForestL a) := arrows_symm_ab hArr_ab
  have hb'_len : b'.length = t' := List.length_drop ..
  have hb'_v : IsValidSeq b' := isValidSeq_drop hb W₂ (by omega)
  have hb'_le2 : ∀ i : Fin b'.length, b'[i] ≤ 2 := fun i => by
    have hlt : W₂ + i.val < b.length := by rw [hb'_len] at i; omega
    have hEq : b'[i] = b[W₂ + i.val]'hlt := List.getElem_drop ..
    rw [hEq]; exact hb_le2 ⟨W₂ + i.val, hlt⟩
  have hb'_cb2 : countGe b' 2 = cb2' := ns_countGe_drop_antitone hb.2.2 W₂ 2
  have hb'_ex : excessSum b' = cb2' := by rw [excessSum_eq_countGe_two_of_le_two hb'_v hb'_le2, hb'_cb2]
  by_cases hs'1 : s' = 1
  · have huf := uncond_forest_bound hb ha hArr_sym hK_mem (hcomp K_star hK_mem).hodd hKs₂_sub (X := X)
      (by dsimp only [W₂, w_star, t'] at ht'_gt ⊢; omega) hs'_pos hs'_le
    change excessSum b' + b'.length + s' ≤ 2 * w_star + 1 + H.edgeSet.ncard at huf
    rw [hb'_ex, hb'_len] at huf; omega
  · have hs'2 : 2 ≤ s' := by omega
    have hred_of : ∀ (U : Finset (Fin N)), U.card ≤ s' - 1 →
        ∃ (R : SimpleGraph (Fin N)),
          (∀ x y, R.Adj x y → (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨
            (deleteVertsEdges H U).Adj x y) ∧
          Nonempty ((starForestL b).Copy R) := by
      intro U hUc
      let H_R := deleteVertsEdges H U
      let R : SimpleGraph (Fin N) :=
        { Adj := fun x y => G.Adj x y ∧
            ((∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
            (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨hy, hx⟩)) (fun hH => Or.inr (Or.inr hH.symm)))⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
      rcases hArr_sym R (fun _ _ h => h.1) with hred | hblue
      · exact ⟨R, fun _ _ h => h.2, hred⟩
      · obtain ⟨cA⟩ := hblue; exfalso
        have hB_cov : ∀ x y, (G \ R).Adj x y →
            (∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ x ∈ U ∨ y ∈ U ∨ (⊥ : SimpleGraph (Fin N)).Adj x y := by
          intro x y ⟨hGxy, hnotR⟩
          by_cases hexK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
          · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
            by_cases hEq : K = K_star
            · exact absurd ⟨hGxy, Or.inr (Or.inl ⟨hEq ▸ hxK, hEq ▸ hyK⟩)⟩ hnotR
            · by_cases h2 : K ∈ Ks₂
              · exact absurd ⟨hGxy, Or.inl ⟨K, h2, hxK, hyK⟩⟩ hnotR
              · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h2⟩, hxK, hyK⟩
          · have hGrem : (delIntEdgesList G Ks).Adj x y := by
              have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, ¬ (x ∈ K ∧ y ∈ K)) →
                  ∀ G₀ : SimpleGraph (Fin N), G₀.Adj x y → (delIntEdgesList G₀ L).Adj x y := by
                intro L; induction L with
                | nil => intro _ _ h; exact h
                | cons K L' ih =>
                  intro hnot G₀ h; refine ih (fun C hC => hnot C (List.mem_cons_of_mem _ hC)) (delIntEdges G₀ K) ?_
                  rw [delIntEdges_adj]; exact ⟨h, hnot K (List.mem_cons_self ..)⟩
              exact haux Ks (fun K hKm hxy => hexK ⟨K, hKm, hxy⟩) G hGxy
            by_cases hxX : x ∈ X; · exact Or.inr (Or.inl hxX)
            by_cases hyX : y ∈ X; · exact Or.inr (Or.inr (Or.inl hyX))
            by_cases hxU : x ∈ U; · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
            by_cases hyU : y ∈ U; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
            exact absurd ⟨hGxy, Or.inr (Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩)⟩ hnotR
        have hle := blue_starForest_le_starCover (Ks₂ := Ks₁) (X := X) (U₂ := U) (H₂ := ⊥) ha hB_cov cA
        simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hle
        dsimp only [Ks₁, W₁, s'] at hle hUc hs'_pos; omega
    obtain ⟨U_A, hUA_le, _, hUA_e, hUA_end⟩ := greedy_peel_deg_ge H (d_min := 2) (by omega) (s' - 1)
    rcases hUA_end with hUA_eq | hUA_deg1
    · obtain ⟨R, hRsub, ⟨cB⟩⟩ := hred_of U_A (by omega)
      have h1 := (red_Kstar_HR_edge_bounds (R := R) (H_R := deleteVertsEdges H U_A) (Ks₁ := Ks₂)
        (K_star := K_star) hRsub hb cB).1
      change excessSum b' + b'.length ≤ 2 * w_star + (deleteVertsEdges H U_A).edgeSet.ncard at h1
      rw [hb'_ex, hb'_len] at h1
      omega
    · set H₂ := deleteVertsEdges H U_A
      set k₂ := U_A.card
      set k₁ := (s' - 1) - k₂
      have hH₂_deg : ∀ v, H₂.degree v ≤ 1 := fun v => by have := hUA_deg1 v; omega
      by_cases htau_lt : k₂ + H₂.edgeSet.ncard < s'
      · have hiso := vertex_isolation_bound_with_U (Ks := Ks) (K_star := K_star) (Ks₁ := Ks₂)
          (X := X) (U₂ := U_A) hb ha hArr_sym hK_mem hKs₂_sub
          (by dsimp only [H₂, H, k₂, Ks₁, W₁, s'] at htau_lt ⊢; omega)
          (by dsimp only [H₂, H, k₂, Ks₁, W₁, s'] at htau_lt hs'_le ⊢; omega)
        change excessSum b' + 2 * b'.length + s' ≤ K_star.card + 1 + (k₂ + H₂.edgeSet.ncard) at hiso
        rw [hb'_ex, hb'_len, hK_card] at hiso
        omega
      · push Not at htau_lt
        obtain ⟨U₁, hU₁_eq, hU₁_e, _⟩ :=
          smart_u1_matching_bound_allKs (G := H₂) (Ks := []) le_rfl hH₂_deg
            (by simp) (by simp) (by simp) (k₁ := k₁) (by omega)
        set H_R := deleteVertsEdges H₂ U₁
        have hHR_deg : ∀ v, H_R.degree v ≤ 1 := fun v => le_trans (degree_le_of_le (deleteVertsEdges_le _ _)) (hH₂_deg v)
        have hdel_un : deleteVertsEdges H (U_A ∪ U₁) = H_R := by
          ext x y; simp only [H_R, H₂, deleteVertsEdges, Finset.mem_union, not_or]; tauto
        have hUc : (U_A ∪ U₁).card ≤ s' - 1 := le_trans (Finset.card_union_le ..) (by omega)
        obtain ⟨R, hRsub, ⟨cB⟩⟩ := hred_of (U_A ∪ U₁) hUc
        rw [hdel_un] at hRsub
        have hRed_cg2 := (red_Kstar_HR_extra_bounds (R := R) (H_R := H_R) (Ks₁ := Ks₂) (K_star := K_star)
          hRsub hb cB).2 hHR_deg
        change countGe b' 2 + excessSum b' + b'.length ≤ K_star.card + H_R.edgeSet.ncard at hRed_cg2
        rw [hb'_cb2, hb'_ex, hb'_len, hK_card] at hRed_cg2
        have heH_HR : (s' - 1) + H_R.edgeSet.ncard ≤ H.edgeSet.ncard := by
          change 2 * k₂ + H₂.edgeSet.ncard ≤ H.edgeSet.ncard at hUA_e
          change H_R.edgeSet.ncard + k₁ = H₂.edgeSet.ncard at hU₁_e
          omega
        omega
lemma brB_small_WD1_arith {D W cb2p wstar sp extra ec : ℕ}
    (hD : 4 ≤ D) (hW2 : 2 ≤ W) (hW4 : W ≤ 4) (hcb1 : 1 ≤ cb2p) (hcbW : cb2p ≤ W)
    (hsp1 : 1 ≤ sp) (hsp_le : sp ≤ wstar) (hcb_le : cb2p ≤ wstar)
    (hextra : extra = min (sp - 1) (cb2p - 1))
    (hec : D * W ≤ 2 * ec) :
    (D - 3) * (cb2p - 2) + max (W - cb2p) (2 * cb2p - 3 - (wstar - sp)) + W ≤
      (D - 2) * (wstar - sp) + 1 + extra + ec := by
  have hws_add : cb2p - 1 ≤ (wstar - sp) + extra := by omega
  by_cases hcb2 : cb2p ≤ 2
  · have hcb20 : cb2p - 2 = 0 := by omega
    rw [hcb20, mul_zero, zero_add]
    have h2ec : 2 * W ≤ ec := by
      have : 4 * W ≤ D * W := Nat.mul_le_mul_right W hD; omega
    omega
  · push Not at hcb2
    interval_cases W
    · omega
    · have hcb3eq : cb2p = 3 := by omega
      subst hcb3eq
      have hmax : max (3 - 3) (2 * 3 - 3 - (wstar - sp)) ≤ 3 := by omega
      omega
    ·
      have h34 : cb2p = 3 ∨ cb2p = 4 := by omega
      rcases h34 with rfl | rfl
      · have hmax : max (4 - 3) (2 * 3 - 3 - (wstar - sp)) ≤ 3 := by omega
        omega
      · have h3 : 3 ≤ (D - 2) * (wstar - sp) + extra := by
          have hge2 : 2 * (wstar - sp) ≤ (D - 2) * (wstar - sp) := Nat.mul_le_mul_right _ (by omega)
          omega
        have hge2 : (D - 3) * 2 = 2 * D - 6 := by omega
        omega
lemma brB_large_WD1_arith {D W cb2p wstar sp extra ec ec_sub p k_low : ℕ}
    (hD : 4 ≤ D) (hW5 : 5 ≤ W) (hcb1 : 1 ≤ cb2p) (hcbW : cb2p ≤ W)
    (hsp1 : 1 ≤ sp) (hsp_le : sp ≤ wstar) (hcb_le : cb2p ≤ wstar)
    (hextra : extra = min (sp - 1) (cb2p - 1))
    (hec : D * W ≤ 2 * ec)
    (hp_def : p = if W = 5 then (if 6 ≤ D then 3 else 2) else W / 2)
    (hec_sub_lb : D * (W - p) ≤ 2 * ec_sub)
    (hk1 : 1 ≤ k_low) (hk_le : k_low ≤ D - 2) :
    (D - 2 - k_low) * (cb2p - 2) + W ≤
      (D - 1 - k_low) * (wstar - sp) + 1 + extra + (k_low - 1) * cb2p +
      (p - 2) * (ec_sub - W + 1) + ec := by
  by_cases hW5eq : W = 5
  · subst hW5eq
    by_cases hD6 : 6 ≤ D
    · have hp3 : p = 3 := by simp [hp_def, hD6]
      subst hp3
      have h1 : (D - 2 - k_low) * (cb2p - 2) ≤ (D - 3) * 3 :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    · have hp2 : p = 2 := by simp [hp_def, hD6]
      subst hp2
      have hD45 : D = 4 ∨ D = 5 := by omega
      rcases hD45 with rfl | rfl
      ·
        have h1 : (4 - 2 - k_low) * (cb2p - 2) ≤ 3 := by
          have : 4 - 2 - k_low ≤ 1 := by omega
          have : cb2p - 2 ≤ 3 := by omega
          nlinarith
        omega
      · have hec13 : 13 ≤ ec := by omega
        by_cases hk2 : 2 ≤ k_low
        · have : 5 - 2 - k_low ≤ 1 := by omega
          have : cb2p - 2 ≤ 3 := by omega
          nlinarith
        · have hk1eq : k_low = 1 := by omega
          subst hk1eq
          have h4 : cb2p - 1 ≤ (wstar - sp) + extra := by omega
          omega
  · have hW6 : 6 ≤ W := by omega
    have hp_eq : p = W / 2 := by simp [hp_def, hW5eq]
    have hp3 : 3 ≤ p := by omega
    have hWp : p ≤ W - p := by omega
    have hmid_le : (D - 2 - k_low) * (cb2p - 2) ≤ (D - 3) * (W - 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hecs_geW : W ≤ ec_sub := by
      have : 4 * (W - p) ≤ D * (W - p) := Nat.mul_le_mul_right _ hD
      omega
    have hsub_mul : (p - 2) * (D * (W - p) - 2 * W + 2) ≤ 2 * ((p - 2) * (ec_sub - W + 1)) := by
      have h1 : D * (W - p) - 2 * W + 2 ≤ 2 * (ec_sub - W + 1) := by omega
      calc (p - 2) * (D * (W - p) - 2 * W + 2)
          ≤ (p - 2) * (2 * (ec_sub - W + 1)) := Nat.mul_le_mul_left _ h1
        _ = 2 * ((p - 2) * (ec_sub - W + 1)) := by ring
    have hcore : 2 * ((D - 3) * (W - 2) + W) ≤ 2 + (p - 2) * (D * (W - p) - 2 * W + 2) + D * W := by
      have hDW_ge : 2 * W ≤ D * (W - p) := by
        have h1 : 4 * (W - p) ≤ D * (W - p) := Nat.mul_le_mul_right _ hD
        omega
      by_cases hW8 : 8 ≤ W
      · have hp4 : 4 ≤ p := by omega
        have h2prod : W ≤ (p - 2) * (W - p) := by
          have : 2 * (W - p) ≤ (p - 2) * (W - p) := Nat.mul_le_mul_right _ (by omega)
          omega
        have h2prodZ : (W : ℤ) ≤ ((p : ℤ) - 2) * ((W : ℤ) - (p : ℤ)) := by
          zify [show 2 ≤ p by omega, show p ≤ W by omega] at h2prod; exact h2prod
        zify [show 3 ≤ D by omega, show 2 ≤ W by omega, show p ≤ W by omega,
              show 2 ≤ p by omega, hDW_ge]
        nlinarith [show (4 : ℤ) ≤ D by omega, show (8 : ℤ) ≤ W by omega,
          show (4 : ℤ) ≤ p by omega, show (p : ℤ) ≤ W - p by omega, h2prodZ]
      · have hW67 : W = 6 ∨ W = 7 := by omega
        rcases hW67 with rfl | rfl
        · have hp3' : p = 3 := by omega
          subst hp3'
          zify [show 3 ≤ D by omega, hDW_ge]; nlinarith
        · have hp3' : p = 3 := by omega
          subst hp3'
          zify [show 3 ≤ D by omega, hDW_ge]; nlinarith
    omega
lemma brB_mid_ub_nat {Wh ca_h ca_hm1 ca2 s t cb2 W1 W2 r wstar Δ sp cb2p : ℕ}
    (hnc : Wh ≤ max (ca_h + t - 1) (ca_hm1 + cb2 - 1))
    (hcah : ca_h ≤ ca2) (hcahm1 : ca_hm1 ≤ ca2) (hca2_le_s : ca2 ≤ s) (hcb2_le_t : cb2 ≤ t)
    (hbrB : ca2 + t - 1 < s + cb2 - 1)
    (hΔ : Δ = W1 + W2 + r + wstar) (hsp : sp = s - (W1 + r)) (hcb2p : cb2p = cb2 - W2)
    (hs_gt : W1 + r < s) (hs_le : s ≤ W1 + wstar) (hcb_gt : W2 + r < cb2) :
    Wh + (wstar - sp) ≤ Δ + (cb2p - 2) := by
  omega
lemma brB_WD_ub_nat {WD WD1 caD caDm1 ca2 s t cb2 W1 W2 r wstar Δ Δ' sp tp cb2p : ℕ}
    (hnc : WD ≤ max (caD + t - 1) (caDm1 + cb2 - 1))
    (hcaDm1 : caDm1 ≤ ca2) (hbrB : ca2 + t - 1 < s + cb2 - 1)
    (hWtop : caD + cb2 - 1 ≤ WD1) (hcaD1 : 1 ≤ caD) (hcb2 : 2 ≤ cb2)
    (ht_le : t ≤ Δ') (hΔ' : Δ' = W1 + W2 + r) (hΔ : Δ = W1 + W2 + r + wstar)
    (hsp : sp = s - (W1 + r)) (_htp : tp = t - W2) (hcb2p : cb2p = cb2 - W2)
    (hs_gt : W1 + r < s) (hs_le : s ≤ W1 + wstar) (hcb_gt : W2 + r < cb2) (ht_gt : W2 + wstar < t) :
    WD + wstar ≤ Δ + max (WD1 - cb2p) (2 * cb2p - 3 - (wstar - sp)) := by
  omega
end Erdos561
end Mod296
section Mod297
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem brB_step1_t_gt_delta_prime {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hcb2_ge2 : 2 ≤ countGe b_top 2)
    (hW2_val : layerW (shiftFam n m d S 0) 2 = a_top.length + countGe b_top 2 - 1)
    (hno_Chit : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤
        max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (X : Finset (Fin N))
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (K_star : Finset (Fin N)) (hK_mem : K_star ∈ Ks)
    (Ks₂ : Finset (Finset (Fin N))) (hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star)
    (hW2r_lt : (∑ K ∈ Ks₂, K.card / 2) + X.card < countGe b_top 2)
    (hW1r_lt : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) + X.card < a_top.length)
    (hΔ'_lt_t : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, K.card / 2) +
      (∑ K ∈ Ks₂, K.card / 2) + X.card < b_top.length) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set Ks₁ := (Ks.toFinset.erase K_star) \ Ks₂
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set s := a_top.length
  set t := b_top.length
  set Δ' := W₁ + W₂ + X.card
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  obtain ⟨hW1_eq, _, _, hWtop_ge⟩ := shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2
  change layerW F 1 = s + t - 1 at hW1_eq
  change countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) at hWtop_ge
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  set Ks' := Ks.erase K_star
  have hnd' : Ks'.Nodup := hnd.erase K_star
  have hdisj' : Ks'.Pairwise Disjoint := hdisj.sublist List.erase_sublist
  have hsub' : ∀ K ∈ Ks', K ∈ Ks := fun K hK => List.mem_of_mem_erase hK
  obtain ⟨hec'_W, hΔ'_pos⟩ := erase_any_K_wtop_le (by omega) hnd hK2 hcomp hWtop_2e hK_mem
  have hw'_eq : (Ks'.map (fun K => (K.card - 1) / 2)).sum = W₁ + W₂ := by
    have h1 : (Ks'.map (fun K => (K.card - 1) / 2)).sum = (Ks'.map (fun K => K.card / 2)).sum := by
      congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hsub' K hK)); omega)
    have htf : Ks'.toFinset = Ks.toFinset.erase K_star := by ext K; simp [Ks', hnd.mem_erase_iff]
    rw [h1, ← List.sum_toFinset _ hnd', htf]
    have hsd := Finset.sum_sdiff hKs₂_sub (f := fun K : Finset (Fin N) => K.card / 2)
    change W₁ + W₂ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 at hsd; omega
  set e_sub' := (Ks'.map (fun K => (D - bdryDef G D K) / 2)).sum
  have hec'_2W : 2 * layerW F (D + 1) - 2 ≤ e_sub' := by
    have hperm := List.perm_cons_erase hK_mem
    have hsum_e : e_const = (D - bdryDef G D K_star) / 2 + e_sub' := by
      have := (hperm.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
      simp only [List.map_cons, List.sum_cons] at this; exact this
    have h4 : 4 * (layerW F (D + 1) - 1) ≤ D * (layerW F (D + 1) - 1) := Nat.mul_le_mul_right _ hD
    have hDmul : D * layerW F (D + 1) = D * (layerW F (D + 1) - 1) + D := by
      have : layerW F (D + 1) = (layerW F (D + 1) - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.mul_add, mul_one]
    omega
  set F_sub := shiftFam n m (d + Δ') (finsetAdd S (achievableSet Ks' X)) 0
  have hy0 : 0 ∈ achievableSet Ks' X := mem_achievableSet_iff.mpr ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩
  have hKs₁_sub' : Ks₁ ⊆ Ks'.toFinset := fun K hK => by
    have h1 := (Finset.mem_sdiff.mp hK).1
    simpa [Ks', hnd.mem_erase_iff] using Finset.mem_erase.mp h1
  have hyB : W₁ + X.card ∈ achievableSet Ks' X := mem_achievableSet_iff.mpr ⟨Ks₁, hKs₁_sub', X.card, le_rfl, rfl⟩
  have hdrop0 : ∀ h ∈ Finset.Icc 1 D, countGe a_top h + t - 1 ≤ Δ' + layerW F_sub h := fun h hh => by
    have hhI := Finset.mem_Icc.mp hh
    have hcah_pos : 1 ≤ countGe a_top h := by
      have := ns_countGe_antitone a_top hhI.2; omega
    have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd' (fun K hK => (hcomp K (hsub' K hK)).hodd)
      hy0 (h := h) (u := h) (v := 1) hhI.1 (by omega) (by omega)
      (by
        rw [ns_countGe_one_eq_length hb_v, Nat.sub_zero, hw'_eq]
        exact hΔ'_lt_t)
    rw [ns_countGe_one_eq_length hb_v] at hd
    change countGe a_top h + t - 1 ≤ ((Ks'.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks'.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks' X)) 0) h at hd
    rw [hw'_eq] at hd; exact hd
  have hdropB : ∀ h ∈ Finset.Icc 2 D, W₁ + X.card < countGe a_top (h - 1) →
      countGe a_top (h - 1) + countGe b_top 2 - 1 ≤ Δ' + layerW F_sub h := fun h hh hgt => by
    have hhI := Finset.mem_Icc.mp hh
    have hd := layerW_drop_of_achievable_k0 hn hm hS hmem hnd' (fun K hK => (hcomp K (hsub' K hK)).hodd)
      hyB (h := h) (u := h - 1) (v := 2) (by omega) (by omega) hgt
      (by
        have h1 : (Ks'.map (fun K => K.card / 2)).sum = W₁ + W₂ := by
          have := List.map_congr_left (l := Ks') (f := fun K => K.card / 2) (g := fun K => (K.card - 1) / 2)
            (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hsub' K hK)); omega)
          rw [this, hw'_eq]
        dsimp only [W₂] at hW2r_lt; omega)
    change countGe a_top (h - 1) + countGe b_top 2 - 1 ≤ ((Ks'.map (fun K => (K.card - 1) / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks'.map (fun K => (K.card - 1) / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks' X)) 0) h at hd
    rw [hw'_eq] at hd; exact hd
  set B_bad := (Finset.Icc 3 D).filter (fun h =>
    countGe a_top (h - 1) ≤ W₁ + X.card ∧ countGe a_top h + t - 1 < countGe a_top (h - 1) + countGe b_top 2 - 1)
  have hgood : ∀ h ∈ (Finset.Icc 1 D) \ B_bad, layerW F h ≤ Δ' + layerW F_sub h := by
    intro h hh
    rcases Finset.mem_sdiff.mp hh with ⟨hI, hnotB⟩
    have hhI := Finset.mem_Icc.mp hI
    by_cases h1 : h = 1
    · subst h1; have hd := hdrop0 1 hI; rw [ns_countGe_one_eq_length ha_v] at hd; omega
    · by_cases h2 : h = 2
      · subst h2
        have hd := hdropB 2 (by simp; omega) (by rw [ns_countGe_one_eq_length ha_v]; exact hW1r_lt)
        rw [ns_countGe_one_eq_length ha_v] at hd; omega
      · have hI3 : h ∈ Finset.Icc 3 D := Finset.mem_Icc.mpr ⟨by omega, hhI.2⟩
        have hnc := hno_Chit h hI3
        by_cases hA : countGe a_top (h - 1) + countGe b_top 2 - 1 ≤ countGe a_top h + t - 1
        · exact le_trans (le_trans hnc (max_le le_rfl hA)) (hdrop0 h hI)
        · push Not at hA
          have hgt : W₁ + X.card < countGe a_top (h - 1) := by
            by_contra hle; push Not at hle
            exact hnotB (Finset.mem_filter.mpr ⟨hI3, hle, hA⟩)
          exact le_trans (le_trans hnc (max_le (le_of_lt hA) le_rfl)) (hdropB h (by simp; omega) hgt)
  have hsum_Fsub_le : ∑ h ∈ Finset.Icc 1 D, layerW F_sub h ≤ targetLFam F_sub :=
    sum_layerW_Icc_le_targetLFam_l3 (isValidFam_shiftFam hn hm (d + Δ') (finsetAdd S (achievableSet Ks' X)) 0) D
  have hB_sub1 : B_bad ⊆ Finset.Icc 1 D := fun h hh =>
    Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1; omega,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).2⟩
  have hsum_bound : targetLFam F ≤ D * Δ' + e_sub' + targetLFam F_sub := by
    have hcardD : (Finset.Icc 1 D).card = D := by rw [Nat.card_Icc]; omega
    have hsplitF := Finset.sum_sdiff (f := fun h => layerW F h) hB_sub1
    have hsplitR := Finset.sum_sdiff (f := fun h => Δ' + layerW F_sub h) hB_sub1
    have hR_tot : ∑ h ∈ Finset.Icc 1 D, (Δ' + layerW F_sub h) = D * Δ' + ∑ h ∈ Finset.Icc 1 D, layerW F_sub h := by
      rw [Finset.sum_add_distrib, Finset.sum_const, hcardD, smul_eq_mul]
    have hgood_sum := Finset.sum_le_sum hgood
    by_cases hB0 : B_bad = ∅
    · rw [hB0, Finset.sum_empty, Finset.sdiff_empty, add_zero] at hsplitF hsplitR
      rw [hB0, Finset.sdiff_empty] at hgood_sum
      linarith only [hLF_sum, hsplitF, hsplitR, hR_tot, hgood_sum, hsum_Fsub_le, hec'_W]
    · have hBne : B_bad.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB0
      have hbad_pt : ∀ h ∈ B_bad,
          layerW F h + (t - countGe b_top 2) ≤ (Δ' + layerW F_sub h) + (countGe a_top (h - 1) - countGe a_top h) := by
        intro h hh
        have hI3 := (Finset.mem_filter.mp hh).1
        have hlt := (Finset.mem_filter.mp hh).2.2
        have hnc := hno_Chit h hI3
        have hd0 := hdrop0 h (hB_sub1 hh)
        have hanti : countGe a_top h ≤ countGe a_top (h - 1) := ns_countGe_antitone a_top (by omega)
        have hcb_le_t : countGe b_top 2 ≤ t := List.length_filter_le ..
        omega
      have hbad_sum : (∑ h ∈ B_bad, layerW F h) + B_bad.card * (t - countGe b_top 2) ≤
          (∑ h ∈ B_bad, (Δ' + layerW F_sub h)) + ∑ h ∈ B_bad, (countGe a_top (h - 1) - countGe a_top h) := by
        have h := Finset.sum_le_sum hbad_pt
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib] at h
        exact h
      have htel : ∑ h ∈ B_bad, (countGe a_top (h - 1) - countGe a_top h) ≤
          countGe a_top (B_bad.min' hBne - 1) - countGe a_top D :=
        telescoping_antitone_sub_le (f := fun h => countGe a_top h)
          (fun hle => ns_countGe_antitone a_top hle) (Finset.filter_subset ..) hBne
      have hh0_le : countGe a_top (B_bad.min' hBne - 1) ≤ W₁ + X.card :=
        (Finset.mem_filter.mp (Finset.min'_mem B_bad hBne)).2.1
      have hBcard1 : 1 ≤ B_bad.card := Finset.card_pos.mpr hBne
      have h1mul : t - countGe b_top 2 ≤ B_bad.card * (t - countGe b_top 2) := by
        calc t - countGe b_top 2 = 1 * (t - countGe b_top 2) := (one_mul _).symm
          _ ≤ B_bad.card * (t - countGe b_top 2) := Nat.mul_le_mul_right _ hBcard1
      have hcb_le_t : countGe b_top 2 ≤ t := List.length_filter_le ..
      have htel_bd : countGe a_top (B_bad.min' hBne - 1) - countGe a_top D + layerW F (D + 1) ≤
          (t - countGe b_top 2) + e_sub' := by
        have h2 : W₁ + X.card + 1 ≤ t := by dsimp only [Δ', W₁, W₂, Ks₁, t] at hΔ'_lt_t ⊢; omega
        omega
      linarith only [hLF_sum, hsplitF, hsplitR, hR_tot, hgood_sum, hbad_sum, htel, h1mul,
        htel_bd, hsum_Fsub_le]
  refine multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell hIH hnd' hdisj' hsub' hcomp he_X
    (by dsimp only [Ks']; omega) ?_
  change targetLFam F ≤ D * ((Ks'.map (fun K => (K.card - 1) / 2)).sum + X.card) + e_sub' +
    targetLFam (shiftFam n m (d + ((Ks'.map (fun K => (K.card - 1) / 2)).sum + X.card))
      (finsetAdd S (achievableSet Ks' X)) 0)
  rw [hw'_eq]; exact hsum_bound
end Erdos561
end Mod297
