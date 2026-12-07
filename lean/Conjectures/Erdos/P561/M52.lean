import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Fib.Basic
import Conjectures.Erdos.P561.M14
import Conjectures.Erdos.P561.M15
import Conjectures.Erdos.P561.M24
import Conjectures.Erdos.P561.M41
import Conjectures.Erdos.P561.M47
import Conjectures.Erdos.P561.M48
import Conjectures.Erdos.P561.M51
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod321
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma br2B_case2_params {D W p ec ec_sub : ℕ}
    (hD : 4 ≤ D) (hW2 : 2 ≤ W) (hcase : ec < (D - 3) * (W - 1) + W)
    (hec : D * W ≤ 2 * ec)
    (hp : p = if W ≤ 5 then 2 else W / 2)
    (hec_sub : D * (W - p) ≤ 2 * ec_sub) :
    5 ≤ D ∧ 3 ≤ W ∧ 2 ≤ p ∧ p < W ∧ W ≤ ec_sub := by
  have hD5 : 5 ≤ D := by
    by_contra hlt; have hD4 : D = 4 := by omega
    subst hD4; omega
  have hW3 : 3 ≤ W := by
    by_contra hlt; have hW2eq : W = 2 := by omega
    subst hW2eq; omega
  have hnot53 : ¬ (D = 5 ∧ W = 3) := by
    rintro ⟨rfl, rfl⟩; omega
  have hp_ge2 : 2 ≤ p := by rw [hp]; split_ifs <;> omega
  have hp_ltW : p < W := by rw [hp]; split_ifs <;> omega
  have hW_le_ecs : W ≤ ec_sub := by
    by_cases hW5 : W ≤ 5
    · have hp2 : p = 2 := by simp [hp, hW5]
      subst hp2
      interval_cases W
      · have hD6 : 6 ≤ D := by omega
        omega
      · omega
      · omega
    · have hp_eq : p = W / 2 := by simp [hp, hW5]
      have h2Wp : W ≤ 2 * (W - p) := by omega
      have h5 : 5 * (W - p) ≤ D * (W - p) := Nat.mul_le_mul_right _ hD5
      omega
  exact ⟨hD5, hW3, hp_ge2, hp_ltW, hW_le_ecs⟩
private lemma br2B_large_arith {D W p ec ec_sub k_low M_card : ℕ}
    (hD : 4 ≤ D) (hW2 : 2 ≤ W) (hcase : ec < (D - 3) * (W - 1) + W)
    (hec : D * W ≤ 2 * ec)
    (hp : p = if W ≤ 5 then 2 else W / 2)
    (hec_sub : D * (W - p) ≤ 2 * ec_sub)
    (hk1 : 1 ≤ k_low) (hM_le : M_card + k_low ≤ D - 2) :
    M_card * (W - 1) + W ≤ (p - 1) * (ec_sub - W + 1) + ec := by
  obtain ⟨hD5, hW3, hp_ge2, hp_ltW, hW_le_ecs⟩ :=
    br2B_case2_params hD hW2 hcase hec hp hec_sub
  have hM_le3 : M_card ≤ D - 3 := by omega
  have hM_mul : M_card * (W - 1) ≤ (D - 3) * (W - 1) := Nat.mul_le_mul_right _ hM_le3
  suffices hgoal : (D - 3) * (W - 1) + W ≤ (p - 1) * (ec_sub - W + 1) + ec by
    linarith only [hM_mul, hgoal]
  by_cases hW5 : W ≤ 5
  · have hp2 : p = 2 := by simp [hp, hW5]
    subst hp2
    interval_cases W
    · have hD6 : 6 ≤ D := by
        by_contra hlt; have hD5eq : D = 5 := by omega
        subst hD5eq; omega
      omega
    · omega
    · omega
  ·
    have hp_eq : p = W / 2 := by simp [hp, hW5]
    have hp3 : 3 ≤ p := by omega
    have h2Wp : W ≤ 2 * (W - p) := by omega
    have hsub_lb : (D - 4) * (W - p) + 2 ≤ D * (W - p) - 2 * W + 2 := by
      have hD4 : D * (W - p) = (D - 4) * (W - p) + 4 * (W - p) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
    have hsub_2 : D * (W - p) - 2 * W + 2 ≤ 2 * (ec_sub - W + 1) := by omega
    have hstep1 : 2 * ((D - 4) * (W - p) + 2) ≤ (p - 1) * (2 * (ec_sub - W + 1)) :=
      le_trans (Nat.mul_le_mul_left 2 (le_trans hsub_lb hsub_2))
        (Nat.mul_le_mul_right _ (by omega : 2 ≤ p - 1))
    have hstep2 : (D - 4) * W + 4 ≤ 2 * ((D - 4) * (W - p) + 2) := by
      have h1 : (D - 4) * W ≤ (D - 4) * (2 * (W - p)) := Nat.mul_le_mul_left _ h2Wp
      linarith only [h1]
    have h2lhs : 2 * ((D - 3) * (W - 1) + W) + 2 * D =
        D * W + (D - 4) * W + 6 := by
      zify [show 4 ≤ D by omega, show 3 ≤ D by omega, show 1 ≤ W by omega]; ring
    have h2rhs : 2 * ((p - 1) * (ec_sub - W + 1) + ec) =
        (p - 1) * (2 * (ec_sub - W + 1)) + 2 * ec := by ring
    have h6le : 6 ≤ 4 + 2 * D := by omega
    linarith only [hstep1, hstep2, hec, h2lhs, h2rhs, h6le]
private lemma br2B_case2b_combine
    {LF S1D Wv D_v Δ_v SF' M_c k_l p_v w_rem ec_sub_v ec_v : ℕ}
    (hLF : LF = S1D + Wv)
    (hsum : S1D + k_l * ((p_v - 1) * w_rem) ≤ D_v * Δ_v + SF' + M_c * (Wv - 1))
    (hkw : ec_sub_v - Wv + 1 ≤ k_l * w_rem)
    (harith : M_c * (Wv - 1) + Wv ≤ (p_v - 1) * (ec_sub_v - Wv + 1) + ec_v) :
    LF ≤ D_v * Δ_v + ec_v + SF' := by
  have hmul : (p_v - 1) * (ec_sub_v - Wv + 1) ≤ (p_v - 1) * (k_l * w_rem) :=
    Nat.mul_le_mul_left _ hkw
  have hcomm : k_l * ((p_v - 1) * w_rem) = (p_v - 1) * (k_l * w_rem) := by ring
  linarith only [hLF, hsum, hmul, hcomm, harith]
theorem gap3_leaf3_d4_multi_K_small_whmin {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (_hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {X : Finset (Fin N)}
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    {h_min : ℕ} (hmin_ge3 : 3 ≤ h_min) (hmin_le : h_min ≤ D - 1)
    (hmin_lt : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h_min <
        layerW (shiftFam n m d S 0) h_min)
    (hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S 0) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h)
    (hWhmin_ΔW : layerW (shiftFam n m d S 0) h_min ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + (layerW (shiftFam n m d S 0) (D + 1) - 1)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set W := layerW F (D + 1)
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + W := by
    have h1 := targetLFam_eq_sum_layerW (isValidFam_shiftFam hn hm d S 0)
    rw [hell, Finset.sum_Icc_succ_top (by omega)] at h1; exact h1
  have hW_ge2 : 2 ≤ W := by omega
  have hWh_hi_ub : ∀ h ∈ Finset.Icc h_min (D - 1), layerW F h ≤ Δ + (W - 1) := fun h hh =>
    le_trans (layerW_antitone_h F (Finset.mem_Icc.mp hh).1) hWhmin_ΔW
  have hΔ_pos : 1 ≤ w_tot + X.card := by
    cases hK : Ks with
    | nil => simp [hK] at hK2
    | cons K0 rest =>
      omega
  have hsum_F'_le : ∑ h ∈ Finset.Icc 1 D, layerW F' h ≤ targetLFam F' :=
    sum_layerW_Icc_le_targetLFam_l3 (isValidFam_shiftFam hn hm (d + Δ) (finsetAdd S (achievableSet Ks X)) 0) D
  have hcardD : (Finset.Icc 1 D).card = D := by rw [Nat.card_Icc]; omega
  by_cases hcase1 : (D - 3) * (W - 1) + W ≤ e_const
  · refine multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell hIH hnd hdisj
      (fun _ h => h) hcomp he_X hΔ_pos ?_
    change targetLFam F ≤ D * Δ + e_const + targetLFam F'
    set B := Finset.Icc h_min (D - 1)
    have hB_sub : B ⊆ Finset.Icc 1 D := fun h hh =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩
    have hB_card : B.card ≤ D - 3 := by rw [Nat.card_Icc]; omega
    have hsplitF := Finset.sum_sdiff (f := fun h => layerW F h) hB_sub
    have hsplitR := Finset.sum_sdiff (f := fun h => Δ + layerW F' h) hB_sub
    have hR_tot : ∑ h ∈ Finset.Icc 1 D, (Δ + layerW F' h) = D * Δ + ∑ h ∈ Finset.Icc 1 D, layerW F' h := by
      rw [Finset.sum_add_distrib, Finset.sum_const, hcardD, smul_eq_mul]
    have hout : ∑ h ∈ Finset.Icc 1 D \ B, layerW F h ≤ ∑ h ∈ Finset.Icc 1 D \ B, (Δ + layerW F' h) := by
      refine Finset.sum_le_sum (fun h hh => ?_)
      rcases Finset.mem_sdiff.mp hh with ⟨hI, hnotB⟩
      have hI' := Finset.mem_Icc.mp hI
      by_cases hD_eq : h = D
      · subst hD_eq; omega
      · exact hlo_drop h (Finset.mem_Icc.mpr ⟨hI'.1, by
          by_contra hge; exact hnotB (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩)
    have hin : ∑ h ∈ B, layerW F h ≤ (∑ h ∈ B, (Δ + layerW F' h)) + (D - 3) * (W - 1) := by
      have h1 : ∑ h ∈ B, layerW F h ≤ ∑ h ∈ B, (Δ + layerW F' h + (W - 1)) :=
        Finset.sum_le_sum (fun h hh => by have := hWh_hi_ub h hh; omega)
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
      exact le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hB_card) _)
    linarith only [hLF_sum, hsplitF, hsplitR, hR_tot, hout, hin, hcase1, hsum_F'_le]
  ·
    push Not at hcase1
    set p := if W ≤ 5 then 2 else W / 2
    have hW_le_len : W ≤ Ks.length := by
      have h1 := two_mul_econst_le_D_mul_len G D Ks
      have h2 : D * W ≤ D * Ks.length := le_trans hWtop_2e h1
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    have hp_ge2 : 2 ≤ p := by dsimp only [p]; split_ifs <;> omega
    have hp_ltW : p < W := by
      have hW3 : 3 ≤ W := by
        by_contra hlt; have hW2eq : W = 2 := by omega
        rw [hW2eq] at hcase1 hWtop_2e; omega
      dsimp only [p]; split_ifs <;> omega
    have hp_lt : p < Ks.length := lt_of_lt_of_le hp_ltW hW_le_len
    obtain ⟨Ks_sub, Ks_drop, hnd_s, hdisj_s, hlen_s, hlen_d, hsub_m, hdrop_m, hge_w, hsum_f, _⟩ :=
      exists_top_p_erase p Ks hnd hdisj hp_lt
    have hne_s : Ks_sub ≠ [] := by intro h; rw [h] at hlen_s; simp at hlen_s; omega
    obtain ⟨K_rem, hKrem_mem, hKrem_max⟩ := exists_max_mem Ks_sub hne_s (fun K : Finset (Fin N) => K.card / 2)
    set w_rem := K_rem.card / 2
    set w_sub := (Ks_sub.map (fun K => (K.card - 1) / 2)).sum
    set w_drop := (Ks_drop.map (fun K => (K.card - 1) / 2)).sum
    set ec_sub := (Ks_sub.map (fun K => (D - bdryDef G D K) / 2)).sum
    set ec_drop := (Ks_drop.map (fun K => (D - bdryDef G D K) / 2)).sum
    set Δ_sub := w_sub + X.card
    have hw_drop_eq : (Ks_drop.map (fun K => K.card / 2)).sum = w_drop := by
      congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K (hdrop_m K hK)); omega)
    have hΔ_eq_sum : Δ = Δ_sub + w_drop := by
      have h1 := hsum_f (fun K => (K.card - 1) / 2)
      change w_tot = w_sub + w_drop at h1; dsimp only [Δ, Δ_sub]; omega
    have hec_eq_sum : e_const = ec_sub + ec_drop := hsum_f (fun K => (D - bdryDef G D K) / 2)
    have hec_drop_ub : 2 * ec_drop ≤ D * p := by
      have h1 := two_mul_econst_le_D_mul_len G D Ks_drop
      rwa [hlen_d] at h1
    have hec_sub_lb : D * (W - p) ≤ 2 * ec_sub := by
      have h1 : D * W = D * (W - p) + D * p := by rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hp_ltW)]
      linarith only [hWtop_2e, hec_eq_sum, hec_drop_ub, h1]
    obtain ⟨_, _, _, _, hec_sub_geW⟩ :=
      br2B_case2_params hD hW_ge2 hcase1 hWtop_2e rfl hec_sub_lb
    have hw_drop_lb : p * w_rem ≤ w_drop := by
      rw [← hw_drop_eq]
      have h1 : (Ks_drop.map (fun _ => w_rem)).sum ≤ (Ks_drop.map (fun K => K.card / 2)).sum :=
        List.sum_le_sum (fun K hK => hge_w K hK K_rem hKrem_mem)
      simp only [List.map_const', List.sum_replicate, smul_eq_mul, hlen_d] at h1; exact h1
    set F_sub := shiftFam n m (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) 0
    set L_low := (Finset.Icc 1 D).filter (fun h => layerW F h ≤ Δ_sub + w_rem)
    have hhi_drop : ∀ h ∈ (Finset.Icc 1 D) \ L_low, layerW F h ≤ Δ_sub + layerW F_sub h := by
      intro h hh
      rcases Finset.mem_sdiff.mp hh with ⟨hI, hnotL⟩
      have hgt : Δ_sub + w_rem < layerW F h := by
        by_contra hle; push Not at hle; exact hnotL (Finset.mem_filter.mpr ⟨hI, hle⟩)
      exact max_gap_layerW_drop hn hm hS hnd_s
        (fun K hK => hcomp K (hsub_m K hK)) hKrem_max (Finset.mem_Icc.mp hI).1 hgt
    by_cases hIH_ok : (∑ h ∈ L_low, (layerW F h - Δ_sub)) + W ≤ ec_sub
    ·
      have hsum_Fsub_le : ∑ h ∈ Finset.Icc 1 D, layerW F_sub h ≤ targetLFam F_sub :=
        sum_layerW_Icc_le_targetLFam_l3 (isValidFam_shiftFam hn hm (d + Δ_sub) (finsetAdd S (achievableSet Ks_sub X)) 0) D
      have hL_sub : L_low ⊆ Finset.Icc 1 D := Finset.filter_subset ..
      have hsplitF := Finset.sum_sdiff (f := fun h => layerW F h) hL_sub
      have hsplitR := Finset.sum_sdiff (f := fun h => Δ_sub + layerW F_sub h) hL_sub
      have hR_tot : ∑ h ∈ Finset.Icc 1 D, (Δ_sub + layerW F_sub h) = D * Δ_sub + ∑ h ∈ Finset.Icc 1 D, layerW F_sub h := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hcardD, smul_eq_mul]
      have hhi_sum := Finset.sum_le_sum hhi_drop
      have hlo_sum : ∑ h ∈ L_low, layerW F h ≤ (∑ h ∈ L_low, Δ_sub) + ∑ h ∈ L_low, (layerW F h - Δ_sub) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum (fun _ _ => by omega)
      have hlo_R : ∑ h ∈ L_low, Δ_sub ≤ ∑ h ∈ L_low, (Δ_sub + layerW F_sub h) :=
        Finset.sum_le_sum (fun _ _ => Nat.le_add_right ..)
      have hΔsub_pos : 1 ≤ w_sub + X.card := by
        have hge3 := (hcomp K_rem (hsub_m K_rem hKrem_mem)).hge
        have hle : (K_rem.card - 1) / 2 ≤ w_sub :=
          List.le_sum_of_mem (xs := Ks_sub.map (fun K => (K.card - 1) / 2))
            (List.mem_map.mpr ⟨K_rem, hKrem_mem, rfl⟩)
        omega
      refine multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell hIH hnd_s hdisj_s hsub_m hcomp he_X
        hΔsub_pos ?_
      change targetLFam F ≤ D * Δ_sub + ec_sub + targetLFam F_sub
      linarith only [hLF_sum, hsplitF, hsplitR, hR_tot, hhi_sum, hlo_sum, hlo_R, hIH_ok, hsum_Fsub_le]
    ·
      push Not at hIH_ok
      set k_low := L_low.card
      have hp_split : w_rem + (p - 1) * w_rem ≤ w_drop := by
        have h1 : 1 + (p - 1) = p := Nat.add_sub_of_le (le_trans (by decide : 1 ≤ 2) hp_ge2)
        have h2 : w_rem + (p - 1) * w_rem = p * w_rem := by
          calc w_rem + (p - 1) * w_rem = (1 + (p - 1)) * w_rem := by ring
            _ = p * w_rem := by rw [h1]
        rw [h2]; exact hw_drop_lb
      have hΔsub_le : Δ_sub + w_rem ≤ Δ := by
        rw [hΔ_eq_sum]; exact Nat.add_le_add_left (le_trans (Nat.le_add_right w_rem _) hp_split) Δ_sub
      have hL_sub_hi : L_low ⊆ Finset.Icc (h_min + 1) D := by
        intro h hh
        have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
        have hle := (Finset.mem_filter.mp hh).2
        refine Finset.mem_Icc.mpr ⟨?_, hI.2⟩
        by_contra hle_m; push Not at hle_m
        have hge : layerW F h_min ≤ layerW F h := layerW_antitone_h F (by omega)
        linarith only [hmin_lt, hge, hle, hΔsub_le]
      have hlo_wrem : ∑ h ∈ L_low, (layerW F h - Δ_sub) ≤ k_low * w_rem := by
        calc ∑ h ∈ L_low, (layerW F h - Δ_sub)
            ≤ ∑ _h ∈ L_low, w_rem := Finset.sum_le_sum (fun h hh => by have := (Finset.mem_filter.mp hh).2; omega)
          _ = k_low * w_rem := by rw [Finset.sum_const, smul_eq_mul]
      have hk_wrem : ec_sub - W + 1 ≤ k_low * w_rem := by
        have h1 : ec_sub - W + 1 ≤ ∑ h ∈ L_low, (layerW F h - Δ_sub) := by
          have := Nat.sub_add_cancel hec_sub_geW; omega
        exact le_trans h1 hlo_wrem
      have hk1 : 1 ≤ k_low := by
        by_contra h0; push Not at h0
        have hk0 : k_low = 0 := Nat.eq_zero_of_le_zero (Nat.lt_one_iff.mp h0 |> le_of_eq)
        rw [hk0, zero_mul] at hk_wrem; exact Nat.not_succ_le_zero _ hk_wrem
      set M_mid := (Finset.Icc h_min (D - 1)) \ L_low
      have hM_disj : Disjoint M_mid L_low := Finset.sdiff_disjoint
      have hML_sub : M_mid ∪ L_low ⊆ Finset.Icc h_min D := by
        intro h hh
        rcases Finset.mem_union.mp hh with hM | hL
        · have hI := Finset.mem_Icc.mp (Finset.sdiff_subset hM)
          exact Finset.mem_Icc.mpr ⟨hI.1, le_trans hI.2 (Nat.sub_le D 1)⟩
        · have hI := Finset.mem_Icc.mp (hL_sub_hi hL)
          exact Finset.mem_Icc.mpr ⟨le_trans (Nat.le_succ h_min) hI.1, hI.2⟩
      have hML_card : M_mid.card + k_low ≤ D - 2 := by
        have h1 := Finset.card_le_card hML_sub
        rw [Finset.card_union_of_disjoint hM_disj, Nat.card_Icc] at h1
        have h2 : D + 1 - h_min ≤ D - 2 := by omega
        exact le_trans h1 h2
      refine multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell hIH hnd hdisj
        (fun _ h => h) hcomp he_X hΔ_pos ?_
      change targetLFam F ≤ D * Δ + e_const + targetLFam F'
      have hML_in1D : M_mid ∪ L_low ⊆ Finset.Icc 1 D := fun h hh => by
        have hI := Finset.mem_Icc.mp (hML_sub hh)
        exact Finset.mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 3) (le_trans hmin_ge3 hI.1), hI.2⟩
      have hsplitF := Finset.sum_sdiff (f := fun h => layerW F h) hML_in1D
      have hsplitR := Finset.sum_sdiff (f := fun h => Δ + layerW F' h) hML_in1D
      have hR_tot : ∑ h ∈ Finset.Icc 1 D, (Δ + layerW F' h) = D * Δ + ∑ h ∈ Finset.Icc 1 D, layerW F' h := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hcardD, smul_eq_mul]
      have hout : ∑ h ∈ Finset.Icc 1 D \ (M_mid ∪ L_low), layerW F h ≤
          ∑ h ∈ Finset.Icc 1 D \ (M_mid ∪ L_low), (Δ + layerW F' h) := by
        refine Finset.sum_le_sum (fun h hh => ?_)
        rcases Finset.mem_sdiff.mp hh with ⟨hI, hnotML⟩
        have hI' := Finset.mem_Icc.mp hI
        by_cases hD_eq : h = D
        · subst hD_eq; omega
        · refine hlo_drop h (Finset.mem_Icc.mpr ⟨hI'.1, ?_⟩)
          by_contra hge
          have hmemB : h ∈ Finset.Icc h_min (D - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          by_cases hL : h ∈ L_low
          · exact hnotML (Finset.mem_union_right _ hL)
          · exact hnotML (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hmemB, hL⟩))
      have hM_sum : ∑ h ∈ M_mid, layerW F h ≤ (∑ h ∈ M_mid, (Δ + layerW F' h)) + M_mid.card * (W - 1) := by
        have h1 : ∑ h ∈ M_mid, layerW F h ≤ ∑ h ∈ M_mid, (Δ + layerW F' h + (W - 1)) :=
          Finset.sum_le_sum (fun h hh => by
            have := hWh_hi_ub h (Finset.sdiff_subset hh)
            exact le_trans this (Nat.add_le_add_right (Nat.le_add_right Δ _) _))
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1; exact h1
      have hL_sum : (∑ h ∈ L_low, layerW F h) + k_low * ((p - 1) * w_rem) ≤ ∑ h ∈ L_low, (Δ + layerW F' h) := by
        have h1 : ∑ h ∈ L_low, (layerW F h + (p - 1) * w_rem) ≤ ∑ h ∈ L_low, (Δ + layerW F' h) :=
          Finset.sum_le_sum (fun h hh => by
            have hle := (Finset.mem_filter.mp hh).2
            calc layerW F h + (p - 1) * w_rem
                ≤ (Δ_sub + w_rem) + (p - 1) * w_rem := Nat.add_le_add_right hle _
              _ = Δ_sub + (w_rem + (p - 1) * w_rem) := Nat.add_assoc ..
              _ ≤ Δ_sub + w_drop := Nat.add_le_add_left hp_split Δ_sub
              _ = Δ := hΔ_eq_sum.symm
              _ ≤ Δ + layerW F' h := Nat.le_add_right ..)
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1; exact h1
      have hsum_all : (∑ h ∈ Finset.Icc 1 D, layerW F h) + k_low * ((p - 1) * w_rem) ≤
          D * Δ + (∑ h ∈ Finset.Icc 1 D, layerW F' h) + M_mid.card * (W - 1) := by
        have hU_F := Finset.sum_union hM_disj (f := fun h => layerW F h)
        have hU_R := Finset.sum_union hM_disj (f := fun h => Δ + layerW F' h)
        linarith only [hsplitF, hsplitR, hR_tot, hU_F, hU_R, hout, hM_sum, hL_sum]
      have harith := br2B_large_arith hD hW_ge2 hcase1 hWtop_2e rfl hec_sub_lb hk1 hML_card
      exact le_trans
        (br2B_case2b_combine hLF_sum hsum_all hk_wrem harith)
        (Nat.add_le_add_left hsum_F'_le _)
theorem gap3_leaf3_d4_multi_K_no2T_noChit_small_whmin {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (_hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {X : Finset (Fin N)}
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (_hno_Chit : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤
        max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1))
    {h_min : ℕ} (hmin_ge3 : 3 ≤ h_min) (hmin_le : h_min ≤ D - 1)
    (hmin_lt : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h_min <
        layerW (shiftFam n m d S 0) h_min)
    (hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S 0) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h)
    (hWhmin_ΔW : layerW (shiftFam n m d S 0) h_min ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) + (layerW (shiftFam n m d S 0) (D + 1) - 1)) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard :=
  gap3_leaf3_d4_multi_K_small_whmin hD hn hm hS hG hell hIH hmem haD _hb2
    hnd hdisj hK2 hcomp hWtop_2e he_X hWD_bd hmin_ge3 hmin_le hmin_lt hlo_drop hWhmin_ΔW
theorem gap3_leaf3_d4_multi_K_no2T_noChit_br2B {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {X : Finset (Fin N)}
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hWD_bd : layerW (shiftFam n m d S 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hno_Chit : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S 0) h ≤
        max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1))
    {h_min : ℕ} (hmin_ge3 : 3 ≤ h_min) (hmin_le : h_min ≤ D - 1)
    (hmin_lt : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h_min <
        layerW (shiftFam n m d S 0) h_min)
    (hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S 0) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S (achievableSet Ks X)) 0) h)
    (hbr2B : countGe a_top h_min + b_top.length - 1 <
      countGe a_top (h_min - 1) + countGe b_top 2 - 1) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  set W := layerW F (D + 1)
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
  have hWtop_ge : countGe a_top D + countGe b_top 2 - 1 ≤ W :=
    (shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2).2.2.2
  have hcb2_le_W : countGe b_top 2 ≤ W :=
    le_trans (Nat.le_sub_of_add_le (by linarith only [hcaD_pos])) hWtop_ge
  have hWhmin_ub : layerW F h_min ≤ countGe a_top (h_min - 1) + countGe b_top 2 - 1 := by
    have h1 := hno_Chit h_min (Finset.mem_Icc.mpr ⟨hmin_ge3, by omega⟩)
    rwa [max_eq_right (le_of_lt hbr2B)] at h1
  have hca_le_Δ : countGe a_top (h_min - 1) ≤ Δ := by
    by_contra hgt; push Not at hgt
    have hΔA : Δ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
      ⟨Ks.toFinset, Finset.Subset.rfl, X.card, le_rfl, by rw [List.sum_toFinset _ hnd, hw_eq]⟩
    have hdrop := layerW_drop_of_achievable_k0 hn hm hS hmem hnd
      (fun K hK => (hcomp K hK).hodd) hΔA (h := h_min) (u := h_min - 1) (v := 2)
      (by omega) (by omega) hgt (by change Δ - Δ < countGe b_top 2; omega)
    change countGe a_top (h_min - 1) + countGe b_top 2 - 1 ≤ Δ + layerW F' h_min at hdrop
    omega
  exact gap3_leaf3_d4_multi_K_no2T_noChit_small_whmin hD hn hm hS hG hell hIH hmem haD hb2
    hnd hdisj hK2 hcomp hWtop_2e he_X hWD_bd hno_Chit hmin_ge3 hmin_le hmin_lt hlo_drop
    (show layerW F h_min ≤ Δ + (W - 1) by omega)
end Erdos561
end Mod321
section Mod322
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma br2A_step3_close_nat {LF Slo Smid WD W Δ e_const S H_e G_e h_min D A_pos : ℕ}
    (hmin3 : 3 ≤ h_min) (hmin_le : h_min ≤ D - 1)
    (hLF : LF = Slo + Smid + WD + W)
    (hlo : Slo + S ≤ (h_min - 1) * Δ + H_e)
    (hmid : Smid ≤ (D - h_min) * Δ + A_pos)
    (hclose : A_pos + WD + W ≤ Δ + e_const + S)
    (hGe : D * Δ + e_const + H_e ≤ G_e) :
    LF ≤ G_e := by
  have hDsplit : (h_min - 1) * Δ + (D - h_min) * Δ + Δ = D * Δ := by
    rw [← Nat.add_mul, ← Nat.add_one_mul, show h_min - 1 + (D - h_min) + 1 = D by omega]
  linarith only [hLF, hlo, hmid, hclose, hGe, hDsplit]
private lemma br2A_kr_b1_combine {A_P A_B Kr_P Kr_B S_P S_B j_P b W1 W2 w_star δ r W : ℕ}
    (hb1 : 1 ≤ b) (hr_le : r ≤ W1 + w_star)
    (hP : A_P + j_P * (W1 + δ + 1) ≤ Kr_P + S_P)
    (hB : A_B + b * (W1 + W2 + w_star + 1) ≤ Kr_B + S_B + (W1 + w_star - r) + b * W) :
    (A_P + A_B) + j_P * (W1 + δ + 1) + (b - 1) * (W1 + w_star + W2 + 1) + (W2 + r + 1) ≤
      (Kr_P + Kr_B) + (S_P + S_B) + b * W := by
  have h1 : (b - 1) * (W1 + w_star + W2 + 1) + (W2 + r + 1) + (W1 + w_star - r) =
      b * (W1 + W2 + w_star + 1) := by
    have hsplit : b * (W1 + W2 + w_star + 1) =
        (b - 1) * (W1 + W2 + w_star + 1) + (W1 + W2 + w_star + 1) := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hb1]
    have hcomm : W1 + w_star + W2 + 1 = W1 + W2 + w_star + 1 := by omega
    rw [hsplit, hcomm]; omega
  linarith only [hP, hB, h1]
theorem gap3_leaf3_d4_multi_K_no2T_noChit_br2A {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S_set : Finset ℕ}
    (hS : ∀ x ∈ S_set, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S_set 0))
    (hell : ellFam (shiftFam n m d S_set 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S_set 0)))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S_set 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S_set 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S_set 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S_set 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {X : Finset (Fin N)}
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (hWD_bd : layerW (shiftFam n m d S_set 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S_set 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S_set (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S_set 0) h')
    (hno_Chit : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S_set 0) h ≤
        max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1))
    {h_min : ℕ} (hmin_ge3 : 3 ≤ h_min) (hmin_le : h_min ≤ D - 1)
    (hmin_lt : ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S_set (achievableSet Ks X)) 0) h_min <
        layerW (shiftFam n m d S_set 0) h_min)
    (hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1),
      layerW (shiftFam n m d S_set 0) h ≤
        ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S_set (achievableSet Ks X)) 0) h)
    (hbr2A : countGe a_top (h_min - 1) + countGe b_top 2 - 1 ≤
      countGe a_top h_min + b_top.length - 1) :
    targetLFam (shiftFam n m d S_set 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S_set 0
  set w_tot := (Ks.map (fun K => (K.card - 1) / 2)).sum
  set e_const := (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S_set (achievableSet Ks X)) 0
  set W := layerW F (D + 1)
  have hF_val := isValidFam_shiftFam hn hm d S_set 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega)
  have hcg_anti : ∀ {l : List ℕ} {x y : ℕ}, x ≤ y → countGe l y ≤ countGe l x := fun hle => by
    rw [countGe_eq_card_fin, countGe_eq_card_fin]
    exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_trans hle (Finset.mem_filter.mp hi).2⟩)
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (by omega))
  have hcb2_pos : 1 ≤ countGe b_top 2 :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 (isValidSeq_length_pos hb_v) 2).mp (by omega))
  have hWtop_ge : countGe a_top D + countGe b_top 2 - 1 ≤ W :=
    (shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2).2.2.2
  have hcb2_le_W : countGe b_top 2 ≤ W := le_trans (Nat.le_sub_of_add_le (by linarith only [hcaD_pos])) hWtop_ge
  have hW_pos : 1 ≤ W := le_trans hcb2_pos hcb2_le_W
  have hWhmin_ub : layerW F h_min ≤ countGe a_top h_min + b_top.length - 1 := by
    have h1 := hno_Chit h_min (Finset.mem_Icc.mpr ⟨hmin_ge3, by omega⟩)
    rwa [max_eq_left hbr2A] at h1
  have hcb1 : countGe b_top 1 = b_top.length := by
    rw [countGe_eq_card_fin]
    have hEq : (Finset.univ : Finset (Fin b_top.length)).filter (fun i => 1 ≤ b_top[i]) = Finset.univ :=
      Finset.filter_true_of_mem (fun i _ => isValidSeq_pos hb_v i)
    rw [hEq, Finset.card_univ, Fintype.card_fin]
  have htrap_hmin : ∀ y ∈ achievableSet Ks X, y < countGe a_top h_min →
      ((Ks.map (fun K => K.card / 2)).sum + X.card) - y < b_top.length → False := by
    intro y hyA hya hyb
    have h1 := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
      hyA (h := h_min) (u := h_min) (v := 1) (by omega) (by omega) hya (by rw [hcb1]; omega)
    rw [hcb1] at h1
    change countGe a_top h_min + b_top.length - 1 ≤ Δ + layerW F' h_min at h1; omega
  obtain ⟨K_star, hK_mem, Ks₁, hKs₁_sub, hw_r2, hW1_lt, hca_le, _, hW2_lt, hb_le⟩ :=
    exists_gap_partition_tight_upper hnd (le_trans hcaD_pos (hcg_anti (by omega)))
      (isValidSeq_length_pos hb_v) (by rw [hw_eq]; omega) htrap_hmin
      (by rcases h1_hit with ⟨y, hy, h1, h2⟩; exact ⟨y, hy, h1, by rw [hw_eq]; exact h2⟩)
  by_cases hsmall : layerW F h_min ≤ Δ + (W - 1)
  · exact gap3_leaf3_d4_multi_K_no2T_noChit_small_whmin hD hn hm hS hG hell hIH hmem haD hb2
      hnd hdisj hK2 hcomp hWtop_2e he_X hWD_bd hno_Chit hmin_ge3 hmin_le hmin_lt hlo_drop hsmall
  push Not at hsmall
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  set w_star := K_star.card / 2
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  have hwtot_eq : W₁ + W₂ + w_star = w_tot := by
    have h1 : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
    have h2 : w_star + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = ∑ K ∈ Ks.toFinset, K.card / 2 :=
      Finset.add_sum_erase Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
    rw [List.sum_toFinset _ hnd, hw_eq] at h2; omega
  have hw_er_eq : ((Ks.erase K_star).map (fun K' => (K'.card - 1) / 2)).sum = W₁ + W₂ := by
    have hperm : Ks.Perm (K_star :: Ks.erase K_star) := List.perm_cons_erase hK_mem
    have hsum := (hperm.map (fun K => (K.card - 1) / 2)).sum_eq
    rw [List.map_cons, List.sum_cons] at hsum
    have hodd := oddDegDComp_card_eq (hcomp K_star hK_mem)
    change w_tot = (K_star.card - 1) / 2 + _ at hsum; omega
  obtain ⟨hb_ub, hWD_ub⟩ := hEr_Kstar_bounds hD hmin_ge3 hmin_le hn hm hS hmem haD hb2
    hnd hK2 hcomp hWtop_2e hno_Chit hbr2A hsmall hEr hK_mem hKs₁_sub hW1_lt hW2_lt
  rw [hw_er_eq] at hb_ub hWD_ub
  change b_top.length ≤ W₁ + W₂ + X.card + W - 1 at hb_ub
  change layerW F D ≤ W₁ + W₂ + X.card + W - 1 at hWD_ub
  have hΔ_eq : Δ = W₁ + W₂ + w_star + X.card := by dsimp only [Δ]; omega
  have hw_lb : W + X.card + 1 ≤ w_star := by omega
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + W := by
    have h1 := targetLFam_eq_sum_layerW (isValidFam_shiftFam hn hm d S_set 0)
    rw [hell, Finset.sum_Icc_succ_top (by omega)] at h1; exact h1
  have hΔ_pos : 1 ≤ w_tot + X.card := by omega
  by_cases hM1 : h_min = D - 1
  · refine multi_K_sum_drop_IH_close (by omega) hn hm hS hG hell hIH hnd hdisj
      (fun _ h => h) hcomp he_X hΔ_pos ?_
    change targetLFam F ≤ D * Δ + e_const + targetLFam F'
    have hsplit1D : Finset.Icc 1 D = Finset.Icc 1 (h_min - 1) ∪ {h_min, D} := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
    have hdisj1 : Disjoint (Finset.Icc 1 (h_min - 1)) {h_min, D} := Finset.disjoint_left.mpr (fun h h1 h2 => by
      have := (Finset.mem_Icc.mp h1).2; simp only [Finset.mem_insert, Finset.mem_singleton] at h2; omega)
    have hsum_F := Finset.sum_union hdisj1 (f := fun h => layerW F h)
    rw [← hsplit1D, Finset.sum_pair (by omega : h_min ≠ D)] at hsum_F
    have hlo_s : ∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h ≤
        (h_min - 1) * Δ + ∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F' h := by
      have h1 : ∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h ≤
          ∑ h ∈ Finset.Icc 1 (h_min - 1), (Δ + layerW F' h) := Finset.sum_le_sum hlo_drop
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
          show h_min - 1 + 1 - 1 = h_min - 1 by omega, smul_eq_mul] at h1; exact h1
    have hF'_le : ∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F' h ≤ targetLFam F' :=
      le_trans (Finset.sum_le_sum_of_subset (fun h hh =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
        (sum_layerW_Icc_le_targetLFam_l3 (isValidFam_shiftFam hn hm (d + Δ) _ 0) D)
    have hM1_cl := br2A_M1_close hD hWtop_2e (Δ := Δ) (w_star := w_star) (r := X.card)
      (Whmin := layerW F h_min) (WD := layerW F D) (by omega) (by omega)
    have hDmul : (h_min - 1) * Δ + 2 * Δ = D * Δ := by
      rw [← Nat.add_mul, show h_min - 1 + 2 = D by omega]
    linarith only [hLF_sum, hsum_F, hlo_s, hF'_le, hM1_cl, hDmul]
  have hD5 : 5 ≤ D := by omega
  have hmin_le2 : h_min + 2 ≤ D := by omega
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  obtain ⟨Us, _, _, _, hUdeg, hUe⟩ := greedy_peel_downwards H (h_min := h_min) (d_hi := D - 1)
    (by omega) (by omega) hHdeg
  have hUdegD : ∀ h ∈ Finset.Icc h_min D, ∀ v : Fin N, (deleteVertsEdges H (Us h)).degree v ≤ h - 1 := by
    intro h hh; exact hUdeg h (by have := Finset.mem_Icc.mp hh; exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩)
  have hlo_peel := peel_low_layers_bound hD hmin_ge3 hmin_le hn hm hS hG hell hIH hnd hdisj hcomp
    hΔ_pos hlo_drop hUe
  set S_peel := ∑ h ∈ Finset.Icc h_min (D - 1), (Us h).card
  set I_pos := (Finset.Icc h_min (D - 1)).filter (fun h => Δ < layerW F h)
  set A_pos := ∑ h ∈ I_pos, (layerW F h - Δ)
  have hsplit_1D : ∑ h ∈ Finset.Icc 1 D, layerW F h =
      (∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h) + (∑ h ∈ Finset.Icc h_min (D - 1), layerW F h) + layerW F D := by
    have hU : Finset.Icc 1 (D - 1) = Finset.Icc 1 (h_min - 1) ∪ Finset.Icc h_min (D - 1) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hd : Disjoint (Finset.Icc 1 (h_min - 1)) (Finset.Icc h_min (D - 1)) :=
      Finset.disjoint_left.mpr (fun h h1 h2 => by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)
    have h1 : ∑ h ∈ Finset.Icc 1 (D - 1), layerW F h =
        (∑ h ∈ Finset.Icc 1 (h_min - 1), layerW F h) + ∑ h ∈ Finset.Icc h_min (D - 1), layerW F h := by
      rw [hU, Finset.sum_union hd]
    have h2 : Finset.Icc 1 D = insert D (Finset.Icc 1 (D - 1)) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h2, Finset.sum_insert (by simp; omega), h1]; ring
  have hmid_ub : ∑ h ∈ Finset.Icc h_min (D - 1), layerW F h ≤ (D - h_min) * Δ + A_pos := by
    have h1 : ∑ h ∈ Finset.Icc h_min (D - 1), layerW F h ≤
        ∑ h ∈ Finset.Icc h_min (D - 1), (Δ + (layerW F h - Δ)) :=
      Finset.sum_le_sum (fun _ _ => by omega)
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        show D - 1 + 1 - h_min = D - h_min by omega, smul_eq_mul] at h1
    have h2 : ∑ h ∈ Finset.Icc h_min (D - 1), (layerW F h - Δ) = A_pos := by
      dsimp only [A_pos, I_pos]
      rw [Finset.sum_subset (Finset.filter_subset ..)]
      intro h hh hnot
      have : layerW F h ≤ Δ := by by_contra hgt; push Not at hgt; exact hnot (Finset.mem_filter.mpr ⟨hh, hgt⟩)
      omega
    rwa [h2] at h1
  have hGe_lb : D * Δ + e_const + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have hDmul : D * Δ = D * w_tot + D * X.card := Nat.mul_add ..
    linarith only [he_del, he_X, hDmul]
  by_cases hclose3 : A_pos + layerW F D + W ≤ Δ + e_const + S_peel
  · exact br2A_step3_close_nat hmin_ge3 hmin_le (by linarith only [hLF_sum, hsplit_1D])
      hlo_peel hmid_ub hclose3 hGe_lb
  push Not at hclose3
  exfalso
  have hA_lb : w_star + e_const + S_peel + 2 ≤ A_pos + 2 * W := by omega
  set Ks₂_list := Ks.filter (fun K => decide (K ∈ Ks₂))
  have hnd2 : Ks₂_list.Nodup := hnd.filter _
  have hdisj2 : Ks₂_list.Pairwise Disjoint := hdisj.filter _
  have hKs2_toF : Ks₂_list.toFinset = Ks₂ := by
    ext K; simp only [Ks₂_list, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (Finset.erase_subset K_star Ks.toFinset (Finset.sdiff_subset h)), h⟩⟩
  have hW2_list : (Ks₂_list.map (fun K => K.card / 2)).sum = W₂ := by
    rw [← List.sum_toFinset _ hnd2, hKs2_toF]
  obtain ⟨c⟩ := exists_copy_a_in_del_Ks2 hb_v (hG _ hmem) hnd2 hdisj2 (by omega)
  have ha_leD : ∀ i : Fin a_top.length, a_top[i] ≤ D := fun i => by
    by_cases hi0 : i.val = 0
    · have : i = ⟨0, isValidSeq_length_pos ha_v⟩ := Fin.ext hi0
      rw [this]; exact le_of_eq haD
    · have hpw := (List.pairwise_iff_getElem.mp ha_v.2.2) 0 i.val (isValidSeq_length_pos ha_v) i.isLt (by omega)
      exact le_trans hpw (le_of_eq haD)
  have hdisj_all : ∀ K1 ∈ Ks.toFinset, ∀ K2 ∈ Ks.toFinset, K1 ≠ K2 → Disjoint K1 K2 := by
    have hL : ∀ K1 ∈ Ks, ∀ K2 ∈ Ks, K1 ≠ K2 → Disjoint K1 K2 := by
      clear * - hdisj
      induction hdisj with
      | nil => simp
      | cons h _ ih =>
        intro K1 h1 K2 h2 hne; simp only [List.mem_cons] at h1 h2
        rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
        · exact absurd rfl hne
        · exact h K2 h2
        · exact (h K1 h1).symm
        · exact ih K1 h1 K2 h2 hne
    exact fun K1 h1 K2 h2 hne => hL K1 (List.mem_toFinset.mp h1) K2 (List.mem_toFinset.mp h2) hne
  have hR_cov_s : ∀ x y, (delIntEdgesList G Ks₂_list).Adj x y →
      (∃ K ∈ ({K_star} : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
      (∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ H.Adj x y := by
    intro x y hadj
    rw [delIntEdgesList_adj_iff_l3] at hadj
    by_cases hx : x ∈ X
    · exact Or.inr (Or.inr (Or.inl hx))
    · by_cases hy : y ∈ X
      · exact Or.inr (Or.inr (Or.inr (Or.inl hy)))
      · by_cases hK : ∃ K ∈ Ks, x ∈ K ∧ y ∈ K
        · rcases hK with ⟨K, hKmem, hxK, hyK⟩
          by_cases hEq : K = K_star
          · exact Or.inl ⟨K_star, Finset.mem_singleton_self _, hEq ▸ hxK, hEq ▸ hyK⟩
          · by_cases h1 : K ∈ Ks₁
            · exact Or.inr (Or.inl ⟨K, h1, hxK, hyK⟩)
            · exfalso
              have h2 : K ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKmem⟩, h1⟩
              exact hadj.2 K (List.mem_toFinset.mp (hKs2_toF ▸ h2)) ⟨hxK, hyK⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            ⟨(delIntEdgesList_adj_iff_l3 G Ks x y).mpr ⟨hadj.1, fun K hK' hxy => hK ⟨K, hK', hxy⟩⟩, hx, hy⟩)))
  have hR_cov_r : ∀ x y, (delIntEdgesList G Ks₂_list).Adj x y →
      (∃ K ∈ insert K_star Ks₁, x ∈ K ∧ y ∈ K) ∨
      (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨ x ∈ X ∨ y ∈ X ∨ H.Adj x y := fun x y hadj => by
    rcases hR_cov_s x y hadj with ⟨K, hK, h1, h2⟩ | ⟨K, hK, h1, h2⟩ | hx | hy | hH
    · exact Or.inl ⟨K, by rw [Finset.mem_singleton.mp hK]; exact Finset.mem_insert_self .., h1, h2⟩
    · exact Or.inl ⟨K, Finset.mem_insert_of_mem hK, h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl hx))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hy)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hH)))
  have hKs1_in : ∀ K ∈ Ks₁, K ∈ Ks.toFinset := fun K hK => Finset.erase_subset K_star Ks.toFinset (hKs₁_sub hK)
  have hKstar_not1 : K_star ∉ Ks₁ := fun h => (Finset.mem_erase.mp (hKs₁_sub h)).1 rfl
  obtain ⟨k_s, hks_bud, hks_lb⟩ := multi_K_forced_absorb_bound hD hmin_ge3 hmin_le (delIntEdgesList_le G Ks₂_list)
    hdeg (K_in := {K_star}) (K_out := Ks₁)
    (fun K1 h1 K2 h2 hne => absurd (by rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]) hne)
    (fun K1 h1 K2 h2 hne => hdisj_all K1 (hKs1_in K1 h1) K2 (hKs1_in K2 h2) hne)
    hUdegD hR_cov_s ha_v ha_leD c
  obtain ⟨k_r, hkr_bud, hkr_lb⟩ := multi_K_forced_absorb_bound hD hmin_ge3 hmin_le (delIntEdgesList_le G Ks₂_list)
    hdeg (K_in := insert K_star Ks₁) (K_out := ∅)
    (fun K1 h1 K2 h2 hne => hdisj_all K1 (by rcases Finset.mem_insert.mp h1 with rfl | h1'; exact List.mem_toFinset.mpr hK_mem; exact hKs1_in K1 h1')
      K2 (by rcases Finset.mem_insert.mp h2 with rfl | h2'; exact List.mem_toFinset.mpr hK_mem; exact hKs1_in K2 h2') hne)
    (fun _ h => by simp at h)
    hUdegD hR_cov_r ha_v ha_leD c
  set B_pos := I_pos.filter (fun h => countGe a_top h + b_top.length - 1 < countGe a_top (h - 1) + countGe b_top 2 - 1)
  set P_pos := I_pos \ B_pos
  have hB_sub_I : B_pos ⊆ I_pos := Finset.filter_subset ..
  have hP_sub_I : P_pos ⊆ I_pos := Finset.sdiff_subset
  have hI_sub : I_pos ⊆ Finset.Icc h_min (D - 1) := Finset.filter_subset ..
  have hPB_disj : Disjoint P_pos B_pos := Finset.sdiff_disjoint
  have hPB_union : P_pos ∪ B_pos = I_pos := Finset.sdiff_union_of_subset hB_sub_I
  have hcard_PB : P_pos.card + B_pos.card = I_pos.card := by
    rw [← Finset.card_union_of_disjoint hPB_disj, hPB_union]
  have hhmin_P : h_min ∈ P_pos := Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hmin_le⟩, by omega⟩,
      fun hB => by have := (Finset.mem_filter.mp hB).2; omega⟩
  have hj1 : 1 ≤ P_pos.card := Finset.card_pos.mpr ⟨h_min, hhmin_P⟩
  have hmp_le : I_pos.card + h_min ≤ D := by
    have h1 := Finset.card_le_card hI_sub; rw [Nat.card_Icc] at h1; omega
  set δ := W₂ + w_star - b_top.length
  have hδ_eq : b_top.length + δ = W₂ + w_star := Nat.add_sub_of_le hb_le
  have hA_split : A_pos = (∑ h ∈ P_pos, (layerW F h - Δ)) + ∑ h ∈ B_pos, (layerW F h - Δ) := by
    dsimp only [A_pos]; rw [← hPB_union, Finset.sum_union hPB_disj]
  have hP_pt : ∀ h ∈ P_pos, (layerW F h - Δ) + (X.card + δ + 1) ≤ w_star ∧
      (layerW F h - Δ) + (W₁ + X.card + δ + 1) ≤ countGe a_top h := fun h hh => by
    have hI := hP_sub_I hh
    have hIcc := Finset.mem_Icc.mp (hI_sub hI)
    have hgtΔ : Δ < layerW F h := (Finset.mem_filter.mp hI).2
    have hnotB : ¬ (countGe a_top h + b_top.length - 1 < countGe a_top (h - 1) + countGe b_top 2 - 1) :=
      fun hlt => (Finset.mem_sdiff.mp hh).2 (Finset.mem_filter.mpr ⟨hI, hlt⟩)
    have hup := hno_Chit h (Finset.mem_Icc.mpr ⟨le_trans hmin_ge3 hIcc.1, le_trans hIcc.2 (Nat.sub_le D 1)⟩)
    rw [max_eq_left (not_lt.mp hnotB)] at hup
    have hca_h : countGe a_top h ≤ countGe a_top h_min := hcg_anti hIcc.1
    have h1 : (layerW F h - Δ) + (W₁ + X.card + δ + 1) ≤ countGe a_top h := by
      have hsub : (layerW F h - Δ) + Δ = layerW F h := Nat.sub_add_cancel (le_of_lt hgtΔ)
      have hb1 : 1 ≤ countGe a_top h + b_top.length := by
        have := isValidSeq_length_pos hb_v; linarith only [this]
      have hsub2 : countGe a_top h + b_top.length - 1 + 1 = countGe a_top h + b_top.length :=
        Nat.sub_add_cancel hb1
      linarith only [hsub, hsub2, hup, hΔ_eq, hδ_eq]
    exact ⟨by linarith only [h1, hca_h, hca_le], h1⟩
  have hB_pt : ∀ h ∈ B_pos, h_min < h ∧ (layerW F h - Δ) + (W₂ + X.card + 1) ≤ W ∧
      (layerW F h - Δ) + (W₁ + W₂ + w_star + 1) ≤ (countGe a_top (h - 1) - X.card) + W := fun h hh => by
    have hI := hB_sub_I hh
    have hIcc := Finset.mem_Icc.mp (hI_sub hI)
    have hlt := (Finset.mem_filter.mp hh).2
    have hgtΔ : Δ < layerW F h := (Finset.mem_filter.mp hI).2
    have hne : h ≠ h_min := fun hEq => by subst hEq; exact not_lt.mpr hbr2A hlt
    have hgt_m : h_min < h := lt_of_le_of_ne hIcc.1 hne.symm
    have hup := hno_Chit h (Finset.mem_Icc.mpr ⟨le_trans hmin_ge3 hIcc.1, le_trans hIcc.2 (Nat.sub_le D 1)⟩)
    rw [max_eq_right (le_of_lt hlt)] at hup
    have hca_h1 : countGe a_top (h - 1) ≤ countGe a_top h_min := hcg_anti (Nat.le_sub_one_of_lt hgt_m)
    have hsub : (layerW F h - Δ) + Δ = layerW F h := Nat.sub_add_cancel (le_of_lt hgtΔ)
    have hsub2 : countGe a_top (h - 1) + countGe b_top 2 - 1 + 1 = countGe a_top (h - 1) + countGe b_top 2 :=
      Nat.sub_add_cancel (by linarith only [hcb2_pos])
    have hr_le_c : X.card ≤ countGe a_top (h - 1) := by
      linarith only [hgtΔ, hup, hsub2, hcb2_le_W, hΔ_eq, hw_lb]
    have hsub3 : (countGe a_top (h - 1) - X.card) + X.card = countGe a_top (h - 1) :=
      Nat.sub_add_cancel hr_le_c
    refine ⟨hgt_m,
      by linarith only [hsub, hsub2, hup, hcb2_le_W, hΔ_eq, hca_h1, hca_le],
      by linarith only [hsub, hsub2, hsub3, hup, hcb2_le_W, hΔ_eq]⟩
  have hb_W : 1 ≤ B_pos.card → W₂ + X.card + 2 ≤ W := fun hpos => by
    obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
    have hgtΔ : Δ < layerW F h := (Finset.mem_filter.mp (hB_sub_I hh)).2
    have hpt := (hB_pt h hh).2.1
    have h1 : 1 ≤ layerW F h - Δ := Nat.sub_pos_of_lt hgtΔ
    linarith only [hpt, h1]
  have hA_ub : A_pos + P_pos.card * (X.card + δ + 1) + B_pos.card * (W₂ + X.card + 1) ≤
      P_pos.card * w_star + B_pos.card * W := by
    have hPsum : (∑ h ∈ P_pos, (layerW F h - Δ)) + P_pos.card * (X.card + δ + 1) ≤ P_pos.card * w_star := by
      have h1 := Finset.sum_le_sum (fun h hh => (hP_pt h hh).1)
      rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h1
    have hBsum : (∑ h ∈ B_pos, (layerW F h - Δ)) + B_pos.card * (W₂ + X.card + 1) ≤ B_pos.card * W := by
      have h1 := Finset.sum_le_sum (fun h hh => (hB_pt h hh).2.1)
      rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h1
    linarith only [hA_split, hPsum, hBsum]
  have hS_sub : ∀ T ⊆ Finset.Icc h_min (D - 1), ∑ h ∈ T, (Us h).card ≤ S_peel := fun T hT =>
    Finset.sum_le_sum_of_subset hT
  have hKs_lb : A_pos + P_pos.card * (δ + 1) + B_pos.card * (W₂ + X.card + 1) ≤
      (∑ h ∈ P_pos, k_s h) + S_peel + B_pos.card * W := by
    have hPsum : (∑ h ∈ P_pos, (layerW F h - Δ)) + P_pos.card * (δ + 1) ≤
        (∑ h ∈ P_pos, k_s h) + ∑ h ∈ P_pos, (Us h).card := by
      have h1 : ∑ h ∈ P_pos, ((layerW F h - Δ) + (δ + 1)) ≤ ∑ h ∈ P_pos, (k_s h + (Us h).card) :=
        Finset.sum_le_sum (fun h hh => by
          have h2 := (hP_pt h hh).2
          have hIcc := Finset.mem_Icc.mp (hI_sub (hP_sub_I hh))
          have h3 := hks_lb h (Finset.mem_Icc.mpr ⟨hIcc.1, le_trans hIcc.2 (Nat.sub_le D 1)⟩)
          change countGe a_top h ≤ k_s h + W₁ + X.card + (Us h).card at h3
          linarith only [h2, h3])
      have h1L : ∑ h ∈ P_pos, ((layerW F h - Δ) + (δ + 1)) =
          (∑ h ∈ P_pos, (layerW F h - Δ)) + P_pos.card * (δ + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have h1R : ∑ h ∈ P_pos, (k_s h + (Us h).card) =
          (∑ h ∈ P_pos, k_s h) + ∑ h ∈ P_pos, (Us h).card := Finset.sum_add_distrib
      linarith only [h1, h1L, h1R]
    have hBsum : (∑ h ∈ B_pos, (layerW F h - Δ)) + B_pos.card * (W₂ + X.card + 1) ≤ B_pos.card * W := by
      have h1 := Finset.sum_le_sum (fun h hh => (hB_pt h hh).2.1)
      rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at h1
    have hSP := hS_sub P_pos (Subset.trans hP_sub_I hI_sub)
    linarith only [hA_split, hPsum, hBsum, hSP]
  have hKs_ub : (P_pos.card + h_min) * (∑ h ∈ P_pos, k_s h) ≤ P_pos.card * (2 * w_star + D - 1) := by
    have h1 := hks_bud P_pos (Subset.trans hP_sub_I hI_sub)
    rw [Finset.sum_singleton] at h1
    exact le_trans h1 (Nat.mul_le_mul_left _ (oddDegDComp_budget_le (le_trans (by decide : 2 ≤ 4) hD) (hcomp K_star hK_mem)))
  have hKr_ub : (I_pos.card + h_min) * (∑ h ∈ I_pos, k_r h) ≤ I_pos.card * (2 * w_star + 4 * W₁ + D - 1) := by
    have h1 := hkr_bud I_pos hI_sub
    have h2 := oddDegDComp_red_budget_le (le_trans (by decide : 2 ≤ 4) hD) hKstar_not1 (hcomp K_star hK_mem)
      (fun K hK => hcomp K (List.mem_toFinset.mp (hKs1_in K hK)))
    exact le_trans h1 (Nat.mul_le_mul_left _ h2)
  have hKr_P : (∑ h ∈ P_pos, (layerW F h - Δ)) + P_pos.card * (W₁ + δ + 1) ≤
      (∑ h ∈ P_pos, k_r h) + ∑ h ∈ P_pos, (Us h).card := by
    have h1 : ∑ h ∈ P_pos, ((layerW F h - Δ) + (W₁ + δ + 1)) ≤ ∑ h ∈ P_pos, (k_r h + (Us h).card) :=
      Finset.sum_le_sum (fun h hh => by
        have h2 := (hP_pt h hh).2
        have hIcc := Finset.mem_Icc.mp (hI_sub (hP_sub_I hh))
        have h3 := hkr_lb h (Finset.mem_Icc.mpr ⟨hIcc.1, le_trans hIcc.2 (Nat.sub_le D 1)⟩)
        simp only [Finset.sum_empty, add_zero] at h3
        linarith only [h2, h3])
    have h1L : ∑ h ∈ P_pos, ((layerW F h - Δ) + (W₁ + δ + 1)) =
        (∑ h ∈ P_pos, (layerW F h - Δ)) + P_pos.card * (W₁ + δ + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have h1R : ∑ h ∈ P_pos, (k_r h + (Us h).card) =
        (∑ h ∈ P_pos, k_r h) + ∑ h ∈ P_pos, (Us h).card := Finset.sum_add_distrib
    linarith only [h1, h1L, h1R]
  have hKr_lb_b0 : B_pos.card = 0 → A_pos + I_pos.card * (W₁ + δ + 1) ≤ (∑ h ∈ I_pos, k_r h) + S_peel := fun hb0 => by
    have hB0 : B_pos = ∅ := Finset.card_eq_zero.mp hb0
    have hPI : P_pos = I_pos := by rw [← hPB_union, hB0, Finset.union_empty]
    rw [← hPI]; dsimp only [A_pos]; rw [← hPI]
    exact le_trans hKr_P (Nat.add_le_add_left (hS_sub P_pos (Subset.trans hP_sub_I hI_sub)) _)
  have hKr_lb_b1 : 1 ≤ B_pos.card →
      A_pos + P_pos.card * (W₁ + δ + 1) + (B_pos.card - 1) * (W₁ + w_star + W₂ + 1) + (W₂ + X.card + 1) ≤
        (∑ h ∈ I_pos, k_r h) + S_peel + B_pos.card * W := fun hb1 => by
    have hBne : B_pos.Nonempty := Finset.card_pos.mp hb1
    set g : ℕ → ℕ := fun h => countGe a_top h - X.card
    have hg_anti : ∀ {x y}, x ≤ y → g y ≤ g x := fun hle => Nat.sub_le_sub_right (hcg_anti hle) _
    have hB_in3D : B_pos ⊆ Finset.Icc 3 D := fun h hh => by
      have hIcc := Finset.mem_Icc.mp (hI_sub (hB_sub_I hh))
      exact Finset.mem_Icc.mpr ⟨le_trans hmin_ge3 hIcc.1, le_trans hIcc.2 (Nat.sub_le D 1)⟩
    have htel := telescoping_antitone_sub_le hg_anti hB_in3D hBne
    have hmin_ge : h_min ≤ B_pos.min' hBne - 1 :=
      Nat.le_sub_one_of_lt (hB_pt (B_pos.min' hBne) (Finset.min'_mem B_pos hBne)).1
    have htel_ub : ∑ h ∈ B_pos, (g (h - 1) - g h) ≤ W₁ + w_star - X.card := by
      have h1 : g (B_pos.min' hBne - 1) ≤ g h_min := hg_anti hmin_ge
      have h2 : g h_min ≤ W₁ + w_star - X.card := Nat.sub_le_sub_right hca_le _
      exact le_trans htel (le_trans (Nat.sub_le _ _) (le_trans h1 h2))
    have hKr_B : (∑ h ∈ B_pos, (layerW F h - Δ)) + B_pos.card * (W₁ + W₂ + w_star + 1) ≤
        (∑ h ∈ B_pos, k_r h) + (∑ h ∈ B_pos, (Us h).card) + (W₁ + w_star - X.card) + B_pos.card * W := by
      have h1 : ∑ h ∈ B_pos, ((layerW F h - Δ) + (W₁ + W₂ + w_star + 1)) ≤
          ∑ h ∈ B_pos, (k_r h + (Us h).card + (g (h - 1) - g h) + W) :=
        Finset.sum_le_sum (fun h hh => by
          have hpt := (hB_pt h hh).2.2
          have hIcc := Finset.mem_Icc.mp (hI_sub (hB_sub_I hh))
          have h3 := hkr_lb h (Finset.mem_Icc.mpr ⟨hIcc.1, le_trans hIcc.2 (Nat.sub_le D 1)⟩)
          simp only [Finset.sum_empty, add_zero] at h3
          have hanti_h : g h ≤ g (h - 1) := hg_anti (Nat.sub_le h 1)
          have hsub_g : g h + (g (h - 1) - g h) = g (h - 1) := Nat.add_sub_of_le hanti_h
          have hgh_le : g h ≤ k_r h + (Us h).card := by
            dsimp only [g]; exact Nat.sub_le_iff_le_add.mpr (by linarith only [h3])
          linarith only [hpt, hsub_g, hgh_le])
      have h1L : ∑ h ∈ B_pos, ((layerW F h - Δ) + (W₁ + W₂ + w_star + 1)) =
          (∑ h ∈ B_pos, (layerW F h - Δ)) + B_pos.card * (W₁ + W₂ + w_star + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      have h1R : ∑ h ∈ B_pos, (k_r h + (Us h).card + (g (h - 1) - g h) + W) =
          (∑ h ∈ B_pos, k_r h) + (∑ h ∈ B_pos, (Us h).card) + (∑ h ∈ B_pos, (g (h - 1) - g h)) + B_pos.card * W := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      linarith only [h1, h1L, h1R, htel_ub]
    have hKr_sum : ∑ h ∈ I_pos, k_r h = (∑ h ∈ P_pos, k_r h) + ∑ h ∈ B_pos, k_r h := by
      rw [← hPB_union, Finset.sum_union hPB_disj]
    have hS_PB : (∑ h ∈ P_pos, (Us h).card) + (∑ h ∈ B_pos, (Us h).card) ≤ S_peel := by
      rw [← Finset.sum_union hPB_disj, hPB_union]; exact hS_sub I_pos hI_sub
    have hcomb := br2A_kr_b1_combine hb1 (by linarith only [hw_lb]) hKr_P hKr_B
    linarith only [hcomb, hA_split, hKr_sum, hS_PB]
  have ht_ub : w_star + 1 ≤ δ + W₁ + X.card + W := by
    have h1 : W₁ + W₂ + X.card + W - 1 + 1 = W₁ + W₂ + X.card + W :=
      Nat.sub_add_cancel (by linarith only [hW_pos])
    linarith only [hb_ub, hδ_eq, h1]
  exact br2A_step4_contra hD5 hmin_ge3 (by linarith only [hj1, hcard_PB]) hmp_le hcard_PB hj1 hW_pos
    hWtop_2e hw_lb ht_ub hb_W hA_lb hA_ub hKs_lb hKs_ub hKr_lb_b0 hKr_lb_b1 hKr_ub
end Erdos561
end Mod322
section Mod323
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem gap3_leaf3_d4_multi_K_no2T_noChit {N D : ℕ} (hD : 4 ≤ D)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S_set : Finset ℕ}
    (hS : ∀ x ∈ S_set, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S_set 0))
    (hell : ellFam (shiftFam n m d S_set 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S_set 0)))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S_set 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S_set 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S_set 0 _ hmem).2) = 2)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hK2 : 2 ≤ Ks.length) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (he_del : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWtop_2e : D * layerW (shiftFam n m d S_set 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    {X : Finset (Fin N)}
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (he_X : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (h1_hit : ∃ y ∈ achievableSet Ks X, y < a_top.length ∧
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) - y < b_top.length)
    (hWD_bd : layerW (shiftFam n m d S_set 0) D + X.card + 1 ≤
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)
    (hT_ne : ∃ h ∈ Finset.Icc 1 D,
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S_set (achievableSet Ks X)) 0) h <
        layerW (shiftFam n m d S_set 0) h)
    (hEr : ∀ K ∈ Ks, layerW (shiftFam n m d S_set 0) (D + 1) ≤
        ((Ks.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum →
      ∃ h' ∈ Finset.Icc 1 D,
        (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card) +
          layerW (shiftFam n m (d + (((Ks.erase K).map (fun K' => (K'.card - 1) / 2)).sum + X.card))
            (finsetAdd S_set (achievableSet (Ks.erase K) X)) 0) h' <
          layerW (shiftFam n m d S_set 0) h')
    (hno_Chit : ∀ h ∈ Finset.Icc 3 D,
      layerW (shiftFam n m d S_set 0) h ≤
        max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1))
    (h2_not_T : layerW (shiftFam n m d S_set 0) 2 ≤
      ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) +
        layerW (shiftFam n m (d + ((Ks.map (fun K => (K.card - 1) / 2)).sum + X.card))
          (finsetAdd S_set (achievableSet Ks X)) 0) 2) :
    targetLFam (shiftFam n m d S_set 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S_set 0
  set Δ := (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S_set (achievableSet Ks X)) 0
  set T_set := (Finset.Icc 1 D).filter (fun h => Δ + layerW F' h < layerW F h)
  have hTne : T_set.Nonempty := by
    rcases hT_ne with ⟨h, hhI, hhlt⟩
    exact ⟨h, Finset.mem_filter.mpr ⟨hhI, hhlt⟩⟩
  set h_min := T_set.min' hTne
  have hhmin_mem : h_min ∈ T_set := Finset.min'_mem T_set hTne
  have hhmin_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hhmin_mem).1
  have hhmin_lt : Δ + layerW F' h_min < layerW F h_min := (Finset.mem_filter.mp hhmin_mem).2
  have hF_val := isValidFam_shiftFam hn hm d S_set 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have h1_not_T : layerW F 1 ≤ Δ + layerW F' 1 := by
    rcases h1_hit with ⟨y, hyA, hya, hyb⟩
    have hca1 : countGe a_top 1 = a_top.length := by
      rw [countGe_eq_card_fin]
      rw [Finset.filter_true_of_mem (fun i _ => isValidSeq_pos ha_v i), Finset.card_univ, Fintype.card_fin]
    have hcb1 : countGe b_top 1 = b_top.length := by
      rw [countGe_eq_card_fin]
      rw [Finset.filter_true_of_mem (fun i _ => isValidSeq_pos hb_v i), Finset.card_univ, Fintype.card_fin]
    have h1 := layerW_drop_of_achievable_k0 hn hm hS hmem hnd (fun K hK => (hcomp K hK).hodd)
      hyA (h := 1) (u := 1) (v := 1) le_rfl (by omega) (by rwa [hca1]) (by rw [hcb1]; exact hyb)
    rw [hca1, hcb1] at h1
    change a_top.length + b_top.length - 1 ≤ Δ + layerW F' 1 at h1
    have hup1 : layerW F 1 = a_top.length + b_top.length - 1 :=
      (shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2).1
    omega
  have hmin_ge3 : 3 ≤ h_min := by
    by_contra hlt; push Not at hlt
    have : h_min = 1 ∨ h_min = 2 := by omega
    rcases this with h1 | h2
    · rw [h1] at hhmin_lt; omega
    · rw [h2] at hhmin_lt; omega
  have hmin_le : h_min ≤ D - 1 := by
    by_contra hgt; push Not at hgt
    have hD_eq : h_min = D := by omega
    rw [hD_eq] at hhmin_lt; omega
  have hlo_drop : ∀ h ∈ Finset.Icc 1 (h_min - 1), layerW F h ≤ Δ + layerW F' h := fun h hh => by
    by_contra hgt; push Not at hgt
    have hI := Finset.mem_Icc.mp hh
    have hm : h ∈ T_set := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hI.1, by omega⟩, hgt⟩
    have := Finset.min'_le T_set h hm
    omega
  by_cases hbr2B : countGe a_top h_min + b_top.length - 1 < countGe a_top (h_min - 1) + countGe b_top 2 - 1
  · exact gap3_leaf3_d4_multi_K_no2T_noChit_br2B hD hn hm hS hG hell hIH hmem haD hb2
      hnd hdisj hK2 hcomp hWtop_2e he_X hWD_bd hno_Chit hmin_ge3 hmin_le hhmin_lt hlo_drop hbr2B
  · exact gap3_leaf3_d4_multi_K_no2T_noChit_br2A hD hdeg hn hm hS hG hell hIH hmem haD hb2
      hnd hdisj hK2 hcomp he_del hWtop_2e hHdeg he_X h1_hit hWD_bd hEr hno_Chit
      hmin_ge3 hmin_le hhmin_lt hlo_drop (by omega)
end Erdos561
end Mod323
section Mod324
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma delIntEdgesList_edges_oddDegD {N D : ℕ} (G : SimpleGraph (Fin N))
    (Ks : List (Finset (Fin N))) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) :
    G.edgeSet.ncard =
      D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum +
      (delIntEdgesList G Ks).edgeSet.ncard := by
  have hsum : (Ks.map (fun K => (inducedOn G K).edgeSet.ncard)).sum =
      D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum := by
    clear hdisj
    induction Ks with
    | nil => simp
    | cons K L ih =>
      simp only [List.map_cons, List.sum_cons]
      have hK := oddDegDComp_edges (hcomp K (List.mem_cons_self ..))
      have hih := ih (fun C hC => hcomp C (List.mem_cons_of_mem _ hC))
      have hmul : D * ((K.card - 1) / 2 + (L.map (fun C => (C.card - 1) / 2)).sum) =
          D * ((K.card - 1) / 2) + D * (L.map (fun C => (C.card - 1) / 2)).sum := Nat.mul_add ..
      omega
  have hdel := delIntEdgesList_edges_sum G Ks hdisj
  omega
lemma dropped_comp_hits_X_min {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {Ks Ks_sub : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hsub : Ks_sub.Sublist Ks) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_drop : Finset (Fin N)} (hKd_in : K_drop ∈ Ks) (hKd_not : K_drop ∉ Ks_sub)
    {X_min : Finset (Fin N)}
    (hHdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks_sub) X_min).degree v ≤ D - 1) :
    (X_min ∩ K_drop).Nonempty := by
  have hKd := hcomp K_drop hKd_in
  have hKd_disj : ∀ K ∈ Ks_sub, Disjoint K_drop K := fun K hK => by
    have hK_in : K ∈ Ks := hsub.subset hK
    have hne : K_drop ≠ K := fun heq => hKd_not (heq ▸ hK)
    exact hdisj.forall hKd_in hK_in hne
  have hint_ex : ∃ v₀ ∈ K_drop, degIn G K_drop v₀ = D := by
    by_contra hall; push Not at hall
    have hper : ∀ v ∈ K_drop, 1 ≤ D - degIn G K_drop v := fun v hv => by
      have hle : degIn G K_drop v ≤ G.degree v := by
        unfold degIn
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_le_card (fun u hu => (G.mem_neighborFinset v u).mpr (Finset.mem_filter.mp hu).2)
      have hdegD := hKd.hdeg_G v hv
      have hne := hall v hv
      omega
    have hsum : K_drop.card ≤ bdryDef G D K_drop := by
      unfold bdryDef
      calc K_drop.card = ∑ _ ∈ K_drop, 1 := by simp
        _ ≤ ∑ v ∈ K_drop, (D - degIn G K_drop v) := Finset.sum_le_sum hper
    have hge := hKd.hge
    have hble := hKd.hb_le
    omega
  obtain ⟨v₀, hv₀K, hv₀_int⟩ := hint_ex
  by_cases hv₀X : v₀ ∈ X_min
  · exact ⟨v₀, Finset.mem_inter.mpr ⟨hv₀X, hv₀K⟩⟩
  ·
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub_H : K_drop.filter (G.Adj v₀) ⊆
        (deleteVertsEdges (delIntEdgesList G Ks_sub) X_min).neighborFinset v₀ := by
      intro u hu
      have huK : u ∈ K_drop := (Finset.mem_filter.mp hu).1
      have hadj : G.Adj v₀ u := (Finset.mem_filter.mp hu).2
      have huX : u ∉ X_min := fun hm => by
        have hmem : u ∈ X_min ∩ K_drop := Finset.mem_inter.mpr ⟨hm, huK⟩
        rw [hemp] at hmem; exact Finset.notMem_empty u hmem
      have hdel : (delIntEdgesList G Ks_sub).Adj v₀ u := by
        rw [delIntEdgesList_adj_iff]
        refine ⟨hadj, fun K hK ⟨h1, _⟩ => Finset.disjoint_left.mp (hKd_disj K hK) hv₀K h1⟩
      exact (mem_neighborFinset ..).mpr ⟨hdel, hv₀X, huX⟩
    have hc := Finset.card_le_card hsub_H
    rw [(deleteVertsEdges (delIntEdgesList G Ks_sub) X_min).card_neighborFinset_eq_degree] at hc
    change degIn G K_drop v₀ ≤ _ at hc
    have hdeg_ub := hHdeg v₀
    omega
private lemma exists_sublist_of_subset_toFinset {α : Type*} [DecidableEq α]
    {Ks : List α} (hnd : Ks.Nodup) {S_sub : Finset α} (hsub : S_sub ⊆ Ks.toFinset) :
    ∃ Ks' : List α, Ks'.Sublist Ks ∧ Ks'.toFinset = S_sub ∧ Ks'.length = S_sub.card := by
  refine ⟨Ks.filter (· ∈ S_sub), List.filter_sublist, ?_, ?_⟩
  · ext x; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hx => ⟨List.mem_toFinset.mp (hsub hx), hx⟩⟩
  · have hnd' : (Ks.filter (· ∈ S_sub)).Nodup := hnd.sublist List.filter_sublist
    rw [← List.toFinset_card_of_nodup hnd']
    congr 1; ext x; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hx => ⟨List.mem_toFinset.mp (hsub hx), hx⟩⟩
theorem chit_reduce_to_Ks_min
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint) (hK2 : 2 ≤ Ks.length)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hW1 : 1 ≤ layerW (shiftFam n m d S 0) (D + 1))
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hcont : ∀ (Ks_min : List (Finset (Fin N))) (X_min : Finset (Fin N)),
      Ks_min.Sublist Ks → Ks_min.Nodup → Ks_min.Pairwise Disjoint →
      Ks_min ≠ [] → Ks_min.length < Ks.length →
      layerW (shiftFam n m d S 0) (D + 1) ≤ (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum →
      (∀ K ∈ Ks_min, ((Ks_min.erase K).map (fun K' => (D - bdryDef G D K') / 2)).sum ≤
        layerW (shiftFam n m d S 0) (D + 1) - 1) →
      Ks.length - Ks_min.length ≤ X_min.card →
      (∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks_min) X_min).degree v ≤ D - 1) →
      (∀ v ∈ X_min, D ≤ (delIntEdgesList G Ks_min).degree v) →
      D * X_min.card + (deleteVertsEdges (delIntEdgesList G Ks_min) X_min).edgeSet.ncard ≤
        (delIntEdgesList G Ks_min).edgeSet.ncard →
      G.edgeSet.ncard = D * (Ks_min.map (fun K => (K.card - 1) / 2)).sum +
        (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum +
        (delIntEdgesList G Ks_min).edgeSet.ncard →
      ¬ ((∀ K ∈ Ks_min, K.card / 2 ≤ X_min.card + 1) ∨
        (∃ K₁ ∈ Ks_min, 2 * (K₁.card / 2) ≤ (Ks_min.map (fun K => K.card / 2)).sum + X_min.card + 1 ∧
          ∀ K ∈ Ks_min, K ≠ K₁ → K.card / 2 ≤ X_min.card + 1)) →
      (∃ h ∈ Finset.Icc 1 D,
        ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card) +
          layerW (shiftFam n m (d + ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card))
            (finsetAdd S (achievableSet Ks_min X_min)) 0) h <
          layerW (shiftFam n m d S 0) h) →
      targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set W := layerW F (D + 1)
  let ef : Finset (Fin N) → ℕ := fun K => (D - bdryDef G D K) / 2
  let wf : Finset (Fin N) → ℕ := fun K => (K.card - 1) / 2
  let score : Finset (Finset (Fin N)) → ℕ := fun A =>
    (∑ K ∈ A, wf K) * (Ks.length + 1) + A.card
  let Cands := Ks.toFinset.powerset.filter (fun A => W ≤ ∑ K ∈ A, ef K)
  have hKne_init : Ks ≠ [] := by intro h; rw [h] at hK2; simp at hK2
  let K_drop0 := Ks.head hKne_init
  have hKd0_in : K_drop0 ∈ Ks := List.head_mem hKne_init
  have hKd0_wtop : W ≤ ((Ks.erase K_drop0).map ef).sum := by
    by_cases hW2 : 2 ≤ W
    · exact (erase_any_K_wtop_le (by omega) hnd hK2 hcomp hWtop_2e hKd0_in).1
    · have hlen_er : 1 ≤ (Ks.erase K_drop0).length := by
        rw [List.length_erase_of_mem hKd0_in]; omega
      have hne_er : Ks.erase K_drop0 ≠ [] := by intro h; rw [h] at hlen_er; simp at hlen_er
      let K1 := (Ks.erase K_drop0).head hne_er
      have hK1_er : K1 ∈ Ks.erase K_drop0 := List.head_mem hne_er
      have hK1_in : K1 ∈ Ks := List.mem_of_mem_erase hK1_er
      have hK1_ef : 1 ≤ ef K1 := by
        have hb := (hcomp K1 hK1_in).hb_le; dsimp only [ef]; omega
      have hle_sum : ef K1 ≤ ((Ks.erase K_drop0).map ef).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) (ef K1) (List.mem_map_of_mem hK1_er)
      dsimp only [W] at hW1 hW2 ⊢; omega
  have hnd_er0 : (Ks.erase K_drop0).Nodup := hnd.erase K_drop0
  have her0_mem : (Ks.erase K_drop0).toFinset ∈ Cands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun K hK =>
      List.mem_toFinset.mpr (List.mem_of_mem_erase (List.mem_toFinset.mp hK))), ?_⟩
    rw [List.sum_toFinset _ hnd_er0]
    exact hKd0_wtop
  obtain ⟨A_min, hAmin_mem, hAmin_le⟩ := Finset.exists_min_image Cands score ⟨_, her0_mem⟩
  have hAmin_sub : A_min ⊆ Ks.toFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hAmin_mem).1
  have hAmin_W : W ≤ ∑ K ∈ A_min, ef K := (Finset.mem_filter.mp hAmin_mem).2
  obtain ⟨Ks_min, hsub_min, htf_min, hlen_min⟩ := exists_sublist_of_subset_toFinset hnd hAmin_sub
  have hnd_min : Ks_min.Nodup := hnd.sublist hsub_min
  have hdisj_min : Ks_min.Pairwise Disjoint := hdisj.sublist hsub_min
  have hcomp_min : ∀ K ∈ Ks_min, OddDegDComp G D K := fun K hK => hcomp K (hsub_min.subset hK)
  have hW_le_min : W ≤ (Ks_min.map ef).sum := by
    rw [← List.sum_toFinset _ hnd_min, htf_min]; exact hAmin_W
  have hKne_min : Ks_min ≠ [] := by
    intro hemp; rw [hemp] at hW_le_min; simp at hW_le_min; omega
  have hlen_lt : Ks_min.length < Ks.length := by
    by_contra hge; push Not at hge
    have hcard_eq : A_min.card = Ks.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd, ← hlen_min]
      exact le_antisymm (hsub_min.length_le) hge
    have hA_eq : A_min = Ks.toFinset := Finset.eq_of_subset_of_card_le hAmin_sub (by omega)
    have hsc_le := hAmin_le (Ks.erase K_drop0).toFinset her0_mem
    rw [hA_eq] at hsc_le
    have hKd_pos : 1 ≤ wf K_drop0 := by have := (hcomp K_drop0 hKd0_in).hge; dsimp only [wf]; omega
    have her_eq : (Ks.erase K_drop0).toFinset = Ks.toFinset.erase K_drop0 := by
      ext K; simp only [List.mem_toFinset, Finset.mem_erase, hnd.mem_erase_iff]
    have hsum_er : wf K_drop0 + ∑ K ∈ (Ks.erase K_drop0).toFinset, wf K = ∑ K ∈ Ks.toFinset, wf K := by
      rw [her_eq]; exact Finset.add_sum_erase Ks.toFinset wf (List.mem_toFinset.mpr hKd0_in)
    have hcard_er : (Ks.erase K_drop0).toFinset.card < Ks.toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd_er0, List.toFinset_card_of_nodup hnd,
          List.length_erase_of_mem hKd0_in]
      omega
    dsimp only [score] at hsc_le
    have hmul_lt : (∑ K ∈ (Ks.erase K_drop0).toFinset, wf K) * (Ks.length + 1) +
        (Ks.erase K_drop0).toFinset.card <
        (∑ K ∈ Ks.toFinset, wf K) * (Ks.length + 1) + Ks.toFinset.card := by
      have : (∑ K ∈ Ks.toFinset, wf K) = (∑ K ∈ (Ks.erase K_drop0).toFinset, wf K) + wf K_drop0 := by omega
      rw [this, Nat.add_mul]
      have h1 : 1 * (Ks.length + 1) ≤ wf K_drop0 * (Ks.length + 1) := Nat.mul_le_mul_right _ hKd_pos
      omega
    omega
  have hmin_erase : ∀ K ∈ Ks_min, ((Ks_min.erase K).map ef).sum ≤ W - 1 := by
    intro K hK
    by_contra hgt; push Not at hgt
    have hKer_nd : (Ks_min.erase K).Nodup := hnd_min.erase K
    have hKer_tf : (Ks_min.erase K).toFinset = A_min.erase K := by
      ext C; simp only [List.mem_toFinset, Finset.mem_erase, hnd_min.mem_erase_iff, ← htf_min, List.mem_toFinset]
    have hKer_cand : A_min.erase K ∈ Cands := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Subset.trans (Finset.erase_subset _ _) hAmin_sub), ?_⟩
      rw [← hKer_tf, List.sum_toFinset _ hKer_nd]
      change W ≤ ((Ks_min.erase K).map ef).sum; omega
    have hsc := hAmin_le (A_min.erase K) hKer_cand
    have hKA : K ∈ A_min := htf_min ▸ List.mem_toFinset.mpr hK
    have hsum_wf : wf K + ∑ C ∈ A_min.erase K, wf C = ∑ C ∈ A_min, wf C :=
      Finset.add_sum_erase A_min wf hKA
    have hcard_er : (A_min.erase K).card + 1 = A_min.card := Finset.card_erase_add_one hKA
    dsimp only [score] at hsc
    have hle_mul : (∑ C ∈ A_min.erase K, wf C) * (Ks.length + 1) ≤
        (∑ C ∈ A_min, wf C) * (Ks.length + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨X_min, hHdeg_min, hXdeg_min, he_X_min⟩ :=
    greedy_deg_extract (delIntEdgesList G Ks_min) D (by omega)
  have he_del_min := delIntEdgesList_edges_oddDegD G Ks_min hdisj_min hcomp_min
  have hX_card_ge : Ks.length - Ks_min.length ≤ X_min.card := by
    let Drop := Ks.toFinset \ A_min
    have hDrop_card : Drop.card = Ks.length - Ks_min.length := by
      have hs := Finset.card_sdiff_add_card_eq_card hAmin_sub
      rw [List.toFinset_card_of_nodup hnd, ← hlen_min] at hs
      dsimp only [Drop]; omega
    have hper : ∀ K ∈ Drop, 1 ≤ (X_min ∩ K).card := fun K hK => by
      have hKin : K ∈ Ks := List.mem_toFinset.mp (Finset.mem_sdiff.mp hK).1
      have hKnot : K ∉ Ks_min := fun hm => (Finset.mem_sdiff.mp hK).2 (htf_min ▸ List.mem_toFinset.mpr hm)
      exact Finset.card_pos.mpr (dropped_comp_hits_X_min (by omega) hdisj hsub_min hcomp hKin hKnot hHdeg_min)
    have hpw : (Drop : Set (Finset (Fin N))).PairwiseDisjoint (fun K => X_min ∩ K) := by
      intro K₁ h1 K₂ h2 hne
      have hd : Disjoint K₁ K₂ := hdisj.forall
        (List.mem_toFinset.mp (Finset.mem_sdiff.mp h1).1)
        (List.mem_toFinset.mp (Finset.mem_sdiff.mp h2).1) hne
      exact hd.mono Finset.inter_subset_right Finset.inter_subset_right
    calc Ks.length - Ks_min.length
        = ∑ _ ∈ Drop, 1 := by simp [hDrop_card]
      _ ≤ ∑ K ∈ Drop, (X_min ∩ K).card := Finset.sum_le_sum hper
      _ = (Drop.biUnion (fun K => X_min ∩ K)).card := (Finset.card_biUnion hpw).symm
      _ ≤ X_min.card := Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_left))
  by_cases hshift_min : (∀ K ∈ Ks_min, K.card / 2 ≤ X_min.card + 1) ∨
      (∃ K₁ ∈ Ks_min, 2 * (K₁.card / 2) ≤ (Ks_min.map (fun K => K.card / 2)).sum + X_min.card + 1 ∧
        ∀ K ∈ Ks_min, K ≠ K₁ → K.card / 2 ≤ X_min.card + 1)
  · exact shiftFam_vd_shift_close_of_wtop_le (by omega) hn hm hS hG hell hIH
      Ks_min hnd_min hdisj_min hKne_min hcomp_min he_del_min hW_le_min X_min he_X_min hshift_min
  · by_cases hT0_min : ∀ h ∈ Finset.Icc 1 D,
        layerW F h ≤ ((Ks_min.map wf).sum + X_min.card) +
          layerW (shiftFam n m (d + ((Ks_min.map wf).sum + X_min.card))
            (finsetAdd S (achievableSet Ks_min X_min)) 0) h
    · exact gap3_case0_close (by omega) hn hm hS hG hell hIH Ks_min hnd_min hdisj_min hKne_min
        hcomp_min X_min he_X_min hW_le_min hT0_min
    · push Not at hT0_min
      exact hcont Ks_min X_min hsub_min hnd_min hdisj_min hKne_min hlen_lt hW_le_min
        hmin_erase hX_card_ge hHdeg_min hXdeg_min he_X_min he_del_min hshift_min hT0_min
end Erdos561
end Mod324
section Mod325
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma minK_W_add_cb2_le {N D W r W₂ cb2 : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {Ks Ks_min : List (Finset (Fin N))} (hnd : Ks.Nodup) (hsub : Ks_min.Sublist Ks)
    (hWtop_2e : D * W ≤ 2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hW_le_min : W ≤ (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hr_ge : Ks.length - Ks_min.length ≤ r)
    (hcb2_W : W₂ + r + cb2 ≤ W) :
    let e_min := (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum
    D * W ≤ 2 * e_min + D * r ∧
    (1 ≤ cb2 → W + cb2 ≤ e_min + r) ∧
    W + (cb2 - 1) ≤ e_min + r := by
  intro e_min
  let ef : Finset (Fin N) → ℕ := fun K => (D - bdryDef G D K) / 2
  have hnd_min : Ks_min.Nodup := hnd.sublist hsub
  have hsub_tf : Ks_min.toFinset ⊆ Ks.toFinset := fun K hK =>
    List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hK))
  let Drop := Ks.toFinset \ Ks_min.toFinset
  have hDrop_card : Drop.card = Ks.length - Ks_min.length := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsub_tf
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup hnd_min] at h1
    dsimp only [Drop]; omega
  have hsum_split : (∑ K ∈ Drop, ef K) + e_min = (Ks.map ef).sum := by
    have h1 := Finset.sum_sdiff hsub_tf (f := ef)
    rw [List.sum_toFinset _ hnd, List.sum_toFinset _ hnd_min] at h1
    exact h1
  have hDrop_2e : 2 * ∑ K ∈ Drop, ef K ≤ D * Drop.card := by
    calc 2 * ∑ K ∈ Drop, ef K
        = ∑ K ∈ Drop, 2 * ef K := Finset.mul_sum ..
      _ ≤ ∑ _K ∈ Drop, D := Finset.sum_le_sum (fun K _ => by dsimp only [ef]; omega)
      _ = D * Drop.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hDr_le : D * Drop.card ≤ D * r := Nat.mul_le_mul_left D (by omega)
  have hDW : D * W ≤ 2 * e_min + D * r := by
    dsimp only [ef, e_min] at hsum_split hDrop_2e ⊢; omega
  refine ⟨hDW, ?_, ?_⟩
  · intro hcb1
    have hr_le_W : r ≤ W := by omega
    have h4 : 4 * (W - r) ≤ D * (W - r) := Nat.mul_le_mul_right _ hD
    have hDsub : D * (W - r) = D * W - D * r := Nat.mul_sub_left_distrib D W r
    have h2sub : 2 * (W - r) ≤ e_min := by omega
    omega
  · by_cases hcb1 : 1 ≤ cb2
    · have hr_le_W : r ≤ W := by omega
      have h4 : 4 * (W - r) ≤ D * (W - r) := Nat.mul_le_mul_right _ hD
      have hDsub : D * (W - r) = D * W - D * r := Nat.mul_sub_left_distrib D W r
      have h2sub : 2 * (W - r) ≤ e_min := by omega
      omega
    · have : cb2 - 1 = 0 := by omega
      omega
private lemma minK_case1_lowdeg_C_global_arith {D k m W₁ W₂ r w_star s t s' t' cb2 cb2_top Wtop e_min eH eHR k2 Ks1c bKs2 bVR Sa : ℕ}
    (hD : 4 ≤ D) (hk_le : k ≤ 1) (hm : 1 ≤ m) (hkm : k + m ≤ D - 2)
    (hs_eq : s = W₁ + s') (ht_eq : t = W₂ + r + t')
    (hs' : s' ≤ w_star) (ht' : t' ≤ w_star) (ht'_pos : 1 ≤ t')
    (hW_le_min : Wtop ≤ e_min)
    (hDW : D * Wtop ≤ 2 * e_min + D * r)
    (hD4_emin : D = 4 → e_min ≤ W₁ + W₂ + 2)
    (hcb2_top : cb2_top ≤ W₂ + r + cb2)
    (hcb2_W : cb2_top ≤ Wtop)
    (hW_cb2_pos : 1 ≤ cb2 → Wtop + cb2 ≤ e_min + r)
    (hC_st : t + 2 ≤ s)
    (hKs1_W1 : 2 * Ks1c ≤ W₁)
    (hbKs2_2W2 : bKs2 ≤ 2 * W₂) (hbKs2_small : D ≤ 5 → bKs2 ≤ W₂)
    (hSa : Sa + s + bVR ≤ 2 * W₁ + 2 * w_star + Ks1c + 1 + 2 * eHR)
    (heH : (t' - 1) + k2 + eHR ≤ eH)
    (hmatch : eHR ≤ bVR + k2 + r + bKs2) :
    Sa + (k + m) * s + (D - k - m) * t + k * cb2_top + Wtop - D ≤
      D * (W₁ + W₂ + r + w_star) + e_min + eH := by
  apply Nat.sub_le_iff_le_add.mpr
  have h1 : (k + m) * s = s + (k + m - 1) * s := by
    have heq : k + m = 1 + (k + m - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have h2 : (k + m - 1) * s ≤ (k + m - 1) * W₁ + (k + m - 1) * w_star := by
    calc (k + m - 1) * s = (k + m - 1) * (W₁ + s') := by rw [hs_eq]
      _ = (k + m - 1) * W₁ + (k + m - 1) * s' := Nat.mul_add ..
      _ ≤ (k + m - 1) * W₁ + (k + m - 1) * w_star := Nat.add_le_add_left (Nat.mul_le_mul_left _ hs') _
  have h3 : (D - k - m) * t = (D - k - m) * (W₂ + r) + (D - k - m) * t' := by
    rw [ht_eq, Nat.mul_add]
  have h4 : (D - k - m) * t' = t' + (D - k - m - 1) * t' := by
    have heq : D - k - m = 1 + (D - k - m - 1) := by omega
    conv_lhs => rw [heq, Nat.add_mul, one_mul]
  have hD_exp : D * (W₁ + W₂ + r + w_star) = D * W₁ + D * W₂ + D * r + D * w_star := by ring
  have hW1_split : 2 * W₁ + (k + m - 1) * W₁ + (D - k - m - 1) * W₁ = D * W₁ := by
    have heq : 2 + (k + m - 1) + (D - k - m - 1) = D := by omega
    calc 2 * W₁ + (k + m - 1) * W₁ + (D - k - m - 1) * W₁
        = (2 + (k + m - 1) + (D - k - m - 1)) * W₁ := by ring
      _ = D * W₁ := by rw [heq]
  have hW2r_split : (D - k - m) * (W₂ + r) + (k + m) * W₂ + (k + m) * r = D * W₂ + D * r := by
    have heq : (D - k - m) + (k + m) = D := by omega
    calc (D - k - m) * (W₂ + r) + (k + m) * W₂ + (k + m) * r
        = ((D - k - m) + (k + m)) * W₂ + ((D - k - m) + (k + m)) * r := by ring
      _ = D * W₂ + D * r := by rw [heq]
  have hw_split : 2 * w_star + (k + m - 1) * w_star + (D - k - m - 1) * w_star = D * w_star := by
    have heq : 2 + (k + m - 1) + (D - k - m - 1) = D := by omega
    calc 2 * w_star + (k + m - 1) * w_star + (D - k - m - 1) * w_star
        = (2 + (k + m - 1) + (D - k - m - 1)) * w_star := by ring
      _ = D * w_star := by rw [heq]
  have heH' : t' + k2 + eHR ≤ eH + 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk_le with rfl | rfl
  · simp only [zero_add, Nat.sub_zero, zero_mul, add_zero] at h1 h2 h3 h4 hW1_split hW2r_split hw_split ⊢
    have hr_le : r ≤ m * r := Nat.le_mul_of_pos_left r hm
    by_cases htrans : m = 1 ∧ 6 ≤ D ∧ W₁ < W₂
    · rcases htrans with ⟨rfl, hD6, hW12⟩
      have ht'_sh : t' + W₂ + 2 ≤ w_star + W₁ := by omega
      have ht'_mul : (D - 1 - 1) * t' + W₂ + 2 ≤ (D - 1 - 1) * w_star + W₁ := by
        have hsp : (D - 1 - 1) * t' = t' + (D - 3) * t' := by
          have heq : D - 1 - 1 = 1 + (D - 3) := by omega
          conv_lhs => rw [heq, Nat.add_mul, one_mul]
        have hrest : (D - 3) * t' ≤ (D - 3) * w_star := Nat.mul_le_mul_left _ ht'
        have hwsp : w_star + (D - 3) * w_star = (D - 1 - 1) * w_star := by
          have heq : 1 + (D - 3) = D - 1 - 1 := by omega
          calc w_star + (D - 3) * w_star = (1 + (D - 3)) * w_star := by ring
            _ = (D - 1 - 1) * w_star := by rw [heq]
        omega
      have hW1_d : 2 * W₁ ≤ (D - 1 - 1) * W₁ := Nat.mul_le_mul_right W₁ (by omega)
      linarith only [h1, h2, h3, h4, hD_exp, hW1_split, hW2r_split, hw_split, heH',
        hSa, hmatch, hW_le_min, hKs1_W1, hbKs2_2W2, hr_le, ht'_mul, hW1_d, hD6]
    · have ht'_mul : (D - m - 1) * t' ≤ (D - m - 1) * w_star := Nat.mul_le_mul_left _ ht'
      have hW1_d : Ks1c + bKs2 ≤ (D - m - 1) * W₁ + m * W₂ := by
        by_cases hm2 : 2 ≤ m
        · have hW2_m : 2 * W₂ ≤ m * W₂ := Nat.mul_le_mul_right W₂ hm2
          have hW1_1 : W₁ ≤ (D - m - 1) * W₁ := Nat.le_mul_of_pos_left W₁ (by omega)
          omega
        · have hm1 : m = 1 := by omega
          subst hm1
          by_cases hD5 : D ≤ 5
          · have hb1 := hbKs2_small hD5
            have hW1_1 : W₁ ≤ (D - 1 - 1) * W₁ := Nat.le_mul_of_pos_left W₁ (by omega)
            omega
          · have hW2_le_W1 : W₂ ≤ W₁ := by omega
            have hW1_2 : 2 * W₁ ≤ (D - 1 - 1) * W₁ := Nat.mul_le_mul_right W₁ (by omega)
            omega
      linarith only [h1, h2, h3, h4, hD_exp, hW1_split, hW2r_split, hw_split, heH',
        hSa, hmatch, hW_le_min, hr_le, ht'_mul, hW1_d, hD]
  · simp only [one_mul] at h1 h2 h3 h4 hW1_split hW2r_split hw_split ⊢
    have hW_cb : cb2 + Wtop ≤ e_min + r := by
      by_cases hcb1 : 1 ≤ cb2
      · have := hW_cb2_pos hcb1; omega
      ·
        omega
    by_cases hm2 : 2 ≤ m
    · have ht'_mul : (D - 1 - m - 1) * t' ≤ (D - 1 - m - 1) * w_star := Nat.mul_le_mul_left _ ht'
      have hW2_m : 3 * W₂ ≤ (1 + m) * W₂ := Nat.mul_le_mul_right W₂ (by omega)
      have hW1_1 : W₁ ≤ (D - 1 - m - 1) * W₁ := Nat.le_mul_of_pos_left W₁ (by omega)
      have hr_3 : 3 * r ≤ (1 + m) * r := Nat.mul_le_mul_right r (by omega)
      linarith only [h1, h2, h3, h4, hD_exp, hW1_split, hW2r_split, hw_split, heH',
        hSa, hmatch, hcb2_top, hW_cb, hKs1_W1, hbKs2_2W2, ht'_mul, hW2_m, hW1_1, hr_3, hD]
    · have hm1 : m = 1 := by omega
      subst hm1
      by_cases hD5 : 5 ≤ D
      · have hW2r_trans : W₂ + r + t' + 2 ≤ W₁ + w_star := by omega
        have ht'_mul : (D - 1 - 1 - 1) * t' + W₂ + r + 2 ≤ (D - 1 - 1 - 1) * w_star + W₁ := by
          have hsp : (D - 1 - 1 - 1) * t' = t' + (D - 4) * t' := by
            have heq : D - 1 - 1 - 1 = 1 + (D - 4) := by omega
            conv_lhs => rw [heq, Nat.add_mul, one_mul]
          have hrest : (D - 4) * t' ≤ (D - 4) * w_star := Nat.mul_le_mul_left _ ht'
          have hwsp : w_star + (D - 4) * w_star = (D - 1 - 1 - 1) * w_star := by
            have heq : 1 + (D - 4) = D - 1 - 1 - 1 := by omega
            calc w_star + (D - 4) * w_star = (1 + (D - 4)) * w_star := by ring
              _ = (D - 1 - 1 - 1) * w_star := by rw [heq]
          omega
        have hW1_2 : 2 * W₁ ≤ (D - 1 - 1 - 1) * W₁ := Nat.mul_le_mul_right W₁ (by omega)
        linarith only [h1, h2, h3, h4, hD_exp, hW1_split, hW2r_split, hw_split, heH',
          hSa, hmatch, hcb2_top, hW_cb, hKs1_W1, hbKs2_2W2, ht'_mul, hW1_2, hD5]
      · have hD4 : D = 4 := by omega
        subst hD4
        have hemin4 := hD4_emin rfl
        have hb4 := hbKs2_small (by omega)
        have hkey : Ks1c + 2 * Wtop ≤ W₁ + W₂ + r + e_min + 1 := by omega
        simp only [Nat.reduceSub, one_mul] at h1 h2 h3 h4 hW1_split hW2r_split hw_split ⊢
        linarith only [h1, h2, h3, h4, hD_exp, hW1_split, hW2r_split, hw_split, heH',
          hSa, hmatch, hcb2_W, hkey, hb4, ht']
private lemma minK_case1_full_BC_close {D W₁ W₂ r w_star s t s' t' cb2 Wtop e_min eH eG : ℕ}
    {F : Finset (List ℕ × List ℕ)} {a_top b_top : List ℕ} (ha_v : IsValidSeq a_top) (hb_v : IsValidSeq b_top)
    (hD : 4 ≤ D) (hs_eq : s = a_top.length) (ht_eq : t = b_top.length)
    (hs'_eq : s' = s - W₁) (ht'_eq : t' = t - (W₂ + r))
    (hW1_lt : W₁ < s) (hW2r_lt : W₂ + r < t)
    (hs'_le : s' ≤ w_star) (hcb2_eq : cb2 = countGe (b_top.drop (W₂ + r)) 2)
    (hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + Wtop)
    (hW1_eq : layerW F 1 = s + t - 1)
    {B C : Finset ℕ} (hB_sub : B ⊆ Finset.Icc 2 D) (hC_sub : C ⊆ Finset.Icc 3 D)
    (hBC_disj : Disjoint B C) (hB1 : B.card = 1) (hCm : C.card = D - 2)
    (hWh_B : ∀ h ∈ B, layerW F h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1)
    (hWh_C : ∀ h ∈ C, layerW F h ≤ s - 1)
    (hW_le_min : Wtop ≤ e_min) (hW_cb2_pos : 1 ≤ cb2 → Wtop + cb2 ≤ e_min + r)
    (heH_ge : t' - 1 ≤ eH)
    (hG_lb : D * (W₁ + W₂ + r) + D * w_star + e_min + eH ≤ eG) :
    targetLFam F ≤ eG := by
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hCeq : C = Finset.Icc 3 D := Finset.eq_of_subset_of_card_le hC_sub (by rw [Nat.card_Icc]; omega)
  have h2B : 2 ∈ B := by
    obtain ⟨b0, hb0⟩ := hBne
    have hnotC : b0 ∉ C := Finset.disjoint_left.mp hBC_disj hb0
    have hb0_I := Finset.mem_Icc.mp (hB_sub hb0)
    have heq : b0 = 2 := by
      by_contra hne; exact hnotC (by rw [hCeq]; exact Finset.mem_Icc.mpr ⟨by omega, hb0_I.2⟩)
    exact heq ▸ hb0
  have hsp : Finset.Icc 1 D = insert 1 (insert 2 (Finset.Icc 3 D)) := by ext x; simp; omega
  have hsum_full : ∑ h ∈ Finset.Icc 1 D, layerW F h + D ≤ D * s + t + countGe b_top 2 := by
    rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hW2_b := hWh_B 2 h2B
    simp only [Nat.reduceSub] at hW2_b; rw [ns_countGe_one_eq_length ha_v, ← hs_eq] at hW2_b
    have hsumC : ∑ h ∈ Finset.Icc 3 D, layerW F h ≤ (D - 2) * (s - 1) := by
      calc ∑ h ∈ Finset.Icc 3 D, layerW F h ≤ ∑ _h ∈ Finset.Icc 3 D, (s - 1) :=
            Finset.sum_le_sum (fun h hh => hWh_C h (hCeq ▸ hh))
        _ = (D - 2) * (s - 1) := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
    have hmul_s : D * s = s + s + (D - 2) * s := by
      have heq : D = 1 + 1 + (D - 2) := by omega
      conv_lhs => rw [heq, Nat.add_mul, Nat.add_mul, one_mul]
    have hsub_s : (D - 2) * (s - 1) + (D - 2) = (D - 2) * s := by
      calc (D - 2) * (s - 1) + (D - 2) = (D - 2) * ((s - 1) + 1) := by rw [Nat.mul_add, mul_one]
        _ = (D - 2) * s := by rw [Nat.sub_add_cancel (by omega)]
    have hW1_sub : layerW F 1 + 1 = s + t := by omega
    have hW2_sub : layerW F 2 + 1 ≤ s + countGe b_top 2 := by omega
    have hD2 : (D - 2) + 2 = D := by omega
    linarith only [hW1_sub, hW2_sub, hsumC, hmul_s, hsub_s, hD2]
  have hcb2_dr := countGe_le_add_drop hb_v.2.2 (W₂ + r) 2
  have hmul_D : D * s ≤ D * W₁ + D * w_star := by
    calc D * s = D * (W₁ + s') := by congr 1; omega
      _ = D * W₁ + D * s' := Nat.mul_add ..
      _ ≤ D * W₁ + D * w_star := Nat.add_le_add_left (Nat.mul_le_mul_left D hs'_le) _
  have hmul_W2r : 2 * W₂ + 3 * r ≤ D * (W₂ + r) := by
    have h1 : 4 * (W₂ + r) ≤ D * (W₂ + r) := Nat.mul_le_mul_right _ hD
    omega
  have hDΔ : D * (W₁ + W₂ + r) = D * W₁ + D * (W₂ + r) := by
    have heq : W₁ + W₂ + r = W₁ + (W₂ + r) := by omega
    rw [heq, Nat.mul_add]
  have hsub_t' : (t' - 1) + 1 = t' := Nat.sub_add_cancel (by omega)
  have ht_sp : t = W₂ + r + t' := by omega
  have hW_cb : Wtop + cb2 ≤ e_min + r := by
    by_cases hcb1 : 1 ≤ cb2
    · exact hW_cb2_pos hcb1
    ·
      omega
  omega
set_option maxHeartbeats 800000 in
theorem gap3_leaf3_minK_case1_close
    {N D : ℕ} (hD : 4 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hG : ArrowsFam G (shiftFam n m d S 0)) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hnu : matchingNum G ≤ lenFam (shiftFam n m d S 0) - 1)
    (a_top b_top : List ℕ) (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (haD : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = D)
    (hb2 : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = 2)
    (hChit : ∃ h ∈ Finset.Icc 3 D,
      max (countGe a_top h + b_top.length - 1) (countGe a_top (h - 1) + countGe b_top 2 - 1) <
      layerW (shiftFam n m d S 0) h)
    (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    (hWtop_2e : D * layerW (shiftFam n m d S 0) (D + 1) ≤
      2 * (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (Ks_min : List (Finset (Fin N))) (X_min : Finset (Fin N))
    (hsub_min : Ks_min.Sublist Ks) (hnd_min : Ks_min.Nodup) (hdisj_min : Ks_min.Pairwise Disjoint)
    (hcomp_min : ∀ K ∈ Ks_min, OddDegDComp G D K)
    (hnuK_min : ∀ K ∈ Ks_min, matchingNum (inducedOn G K) = (K.card - 1) / 2)
    (hW_le_min : layerW (shiftFam n m d S 0) (D + 1) ≤
      (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum)
    (hr_ge : Ks.length - Ks_min.length ≤ X_min.card)
    (he_del_min : G.edgeSet.ncard = D * (Ks_min.map (fun K => (K.card - 1) / 2)).sum +
      (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks_min).edgeSet.ncard)
    (he_X_min : D * X_min.card + (deleteVertsEdges (delIntEdgesList G Ks_min) X_min).edgeSet.ncard ≤
      (delIntEdgesList G Ks_min).edgeSet.ncard)
    (h1_in_T : ∀ y ∈ achievableSet Ks_min X_min, y < a_top.length →
      ((Ks_min.map (fun K => (K.card - 1) / 2)).sum + X_min.card) - y < b_top.length → False) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  set F := shiftFam n m d S 0
  set w_tot := (Ks_min.map (fun K => (K.card - 1) / 2)).sum
  set e_min := (Ks_min.map (fun K => (D - bdryDef G D K) / 2)).sum
  set Δ := w_tot + X_min.card
  set H := deleteVertsEdges (delIntEdgesList G Ks_min) X_min
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_v : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_v : IsValidSeq b_top := (hF_val _ hmem).2
  have hArr_ab := hG (a_top, b_top) hmem
  have hLF_sum : targetLFam F = (∑ h ∈ Finset.Icc 1 D, layerW F h) + layerW F (D + 1) := by
    rw [targetLFam_eq_sum_layerW_D hF_val hell,
        show Finset.Icc 1 (D + 1) = insert (D + 1) (Finset.Icc 1 D) by ext x; simp; omega,
        Finset.sum_insert (by simp), add_comm]
  have hG_lb0 : D * Δ + e_min + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have : D * Δ = D * w_tot + D * X_min.card := Nat.mul_add ..; omega
  by_cases htriv : layerW F 1 ≤ Δ
  · have hsum_le : ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ D * Δ := by
      calc ∑ h ∈ Finset.Icc 1 D, layerW F h ≤ ∑ _h ∈ Finset.Icc 1 D, Δ :=
            Finset.sum_le_sum (fun h hh => le_trans (layerW_antitone_h F (Finset.mem_Icc.mp hh).1) htriv)
        _ = D * Δ := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]; simp
    omega
  obtain ⟨hW1_eq, hW2_eq, hWh_ge3, hWtop_ge⟩ := shiftFam_layerW_upper_k0 (by omega) hn hm hS hmem haD hb2
  change layerW F 1 = a_top.length + b_top.length - 1 at hW1_eq
  change countGe a_top D + countGe b_top 2 - 1 ≤ layerW F (D + 1) at hWtop_ge
  have hw_eq : (Ks_min.map (fun K => K.card / 2)).sum = w_tot := by
    congr 1; refine List.map_congr_left (fun K hK => by have := oddDegDComp_card_eq (hcomp_min K hK); omega)
  have hDelta_ach : Δ ∈ achievableSet Ks_min X_min := mem_achievableSet_iff.mpr
    ⟨Ks_min.toFinset, Finset.Subset.rfl, X_min.card, le_rfl, by rw [List.sum_toFinset _ hnd_min, hw_eq]⟩
  have hs_le_Delta : a_top.length ≤ Δ := by
    by_contra hlt; push Not at hlt
    exact h1_in_T Δ hDelta_ach hlt (by have := isValidSeq_length_pos hb_v; omega)
  have hnot_ach : a_top.length - 1 ∉ achievableSet Ks_min X_min := fun hach =>
    h1_in_T (a_top.length - 1) hach (by have := isValidSeq_length_pos ha_v; omega) (by omega)
  obtain ⟨K_star, hK_mem, Ks₁, hKs₁_sub, hW1_lt, hW1K_ge⟩ :=
    exists_gap_partition_of_not_achievable Ks_min hnd_min X_min (t_val := a_top.length - 1)
      (by have := isValidSeq_length_pos ha_v; omega) hnot_ach
  set Ks₂ := (Ks_min.toFinset.erase K_star) \ Ks₁
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ Ks₂, K.card / 2
  set w_star := K_star.card / 2
  set Δ' := W₁ + W₂ + X_min.card
  set s := a_top.length
  set t := b_top.length
  set s' := s - W₁
  set t' := t - (W₂ + X_min.card)
  set a' := a_top.drop W₁
  set b' := b_top.drop (W₂ + X_min.card)
  set cb2 := countGe b' 2
  have hDelta_split : Δ = Δ' + w_star := by
    have hsum_all : ∑ K ∈ Ks_min.toFinset, K.card / 2 = w_tot := by rw [List.sum_toFinset _ hnd_min, hw_eq]
    have herase : w_star + ∑ K ∈ Ks_min.toFinset.erase K_star, K.card / 2 = w_tot := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks_min.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr hK_mem)
    have hpart : W₂ + W₁ = ∑ K ∈ Ks_min.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁_sub
    omega
  have hG_lb : D * Δ' + D * w_star + e_min + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
    have : D * Δ = D * Δ' + D * w_star := by rw [hDelta_split, Nat.mul_add]
    omega
  have hW1_lt_s : W₁ < s := by omega
  have hW1_ach : W₁ ∈ achievableSet Ks_min X_min := mem_achievableSet_iff.mpr
    ⟨Ks₁, Subset.trans hKs₁_sub (Finset.erase_subset _ _), 0, Nat.zero_le _, by simp [W₁]⟩
  have ht_le_rem : t ≤ Δ - W₁ := by
    by_contra hlt; push Not at hlt; exact h1_in_T W₁ hW1_ach hW1_lt_s hlt
  have hs'_pos : 1 ≤ s' := by omega
  have hs'_le : s' ≤ w_star := by omega
  have hW2r_lt_t : W₂ + X_min.card < t := by omega
  have ht'_pos : 1 ≤ t' := by omega
  have ht'_le : t' ≤ w_star := by omega
  have ha'_len : a'.length = s' := List.length_drop
  have hb'_len : b'.length = t' := List.length_drop
  have hK_card : K_star.card = 2 * w_star + 1 := by rcases (hcomp_min K_star hK_mem).hodd with ⟨w, hw⟩; omega
  have ha_le_D : ∀ i : Fin a_top.length, a_top[i] ≤ D := fun i => by
    have h1 : a_top[i] ≤ a_top[0]'(isValidSeq_length_pos ha_v) :=
      isValidSeq_antitone ha_v (show (⟨0, isValidSeq_length_pos ha_v⟩ : Fin a_top.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    omega
  have hcaD_pos : 1 ≤ countGe a_top D :=
    Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe ha_v.2.2 (isValidSeq_length_pos ha_v) D).mp (le_of_eq haD.symm))
  have hcb2_eq_sub : cb2 = countGe b_top 2 - (W₂ + X_min.card) := ns_countGe_drop_antitone hb_v.2.2 (W₂ + X_min.card) 2
  have hcb2_le_t' : cb2 ≤ t' := by rw [← hb'_len]; exact List.length_filter_le ..
  have hcb2_W_sum : W₂ + X_min.card + cb2 ≤ layerW F (D + 1) ∨ cb2 = 0 := by
    by_cases h0 : cb2 = 0
    · exact Or.inr h0
    · exact Or.inl (by omega)
  have hW_cb2_pos : 1 ≤ cb2 → layerW F (D + 1) + cb2 ≤ e_min + X_min.card := fun h1 => by
    rcases hcb2_W_sum with hle | h0
    · exact (minK_W_add_cb2_le hD hnd hsub_min hWtop_2e hW_le_min hr_ge hle).2.1 h1
    · omega
  have hW_cb2 : layerW F (D + 1) + (cb2 - 1) ≤ e_min + X_min.card := by
    by_cases h1 : 1 ≤ cb2
    · have := hW_cb2_pos h1; omega
    · have : cb2 - 1 = 0 := by omega
      omega
  let isB : ℕ → Prop := fun h =>
    countGe a_top h + t - 1 < countGe a_top (h - 1) + countGe b_top 2 - 1 ∧
    (h = 2 ∨ s - 1 ≤ countGe a_top (h - 1) + countGe b_top 2 - 1)
  let isC : ℕ → Prop := fun h =>
    countGe a_top h + t - 1 < s - 1 ∧ countGe a_top (h - 1) + countGe b_top 2 - 1 < s - 1
  set B := (Finset.Icc 2 D).filter isB
  set C := (Finset.Icc 3 D).filter isC
  have hB_sub : B ⊆ Finset.Icc 2 D := Finset.filter_subset ..
  have hC_sub : C ⊆ Finset.Icc 3 D := Finset.filter_subset ..
  have hBC_disj : Disjoint B C := Finset.disjoint_left.mpr (fun h hB hC => by
    have hb := (Finset.mem_filter.mp hB).2; have hc := (Finset.mem_filter.mp hC).2
    have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hC).1).1
    rcases hb.2 with rfl | hle <;> omega)
  have hCne : C.Nonempty := by
    rcases hChit with ⟨h, hhI, hhlt⟩
    have hle := hWh_ge3 h hhI; change layerW F h ≤ _ at hle
    exact ⟨h, Finset.mem_filter.mpr ⟨hhI, by omega, by omega⟩⟩
  have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr hCne
  have hC_le : C.card ≤ D - 2 := by have := Finset.card_le_card hC_sub; rw [Nat.card_Icc] at this; omega
  have hBC_le : B.card + C.card ≤ D - 1 := by
    have h1 := Finset.card_le_card (Finset.union_subset hB_sub (fun h hh => by
      have := Finset.mem_Icc.mp (hC_sub hh); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩))
    rw [Finset.card_union_of_disjoint hBC_disj, Nat.card_Icc] at h1; omega
  have hWh_A : ∀ h ∈ (Finset.Icc 2 D) \ (B ∪ C), layerW F h ≤ countGe a_top h + t - 1 := by
    intro h hh; rcases Finset.mem_sdiff.mp hh with ⟨hI, hnotBC⟩
    have hnotB : ¬ isB h := fun hB => hnotBC (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI, hB⟩))
    by_cases h2 : h = 2
    · subst h2; change layerW F 2 = _ at hW2_eq; rw [hW2_eq]
      simp only [isB, Nat.reduceSub, true_or, and_true, not_lt, ns_countGe_one_eq_length ha_v] at hnotB
      exact max_le le_rfl hnotB
    · have hI3 : h ∈ Finset.Icc 3 D := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega, (Finset.mem_Icc.mp hI).2⟩
      have hnotC : ¬ isC h := fun hC => hnotBC (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI3, hC⟩))
      have hle := hWh_ge3 h hI3; change layerW F h ≤ _ at hle
      dsimp only [isB, isC] at hnotB hnotC
      have h1 : countGe a_top (h - 1) + countGe b_top 2 - 1 ≤ countGe a_top h + t - 1 := by
        by_contra hlt; push Not at hlt
        exact hnotC ⟨by omega, by by_contra hge; exact hnotB ⟨hlt, Or.inr (by omega)⟩⟩
      have h2' : s - 1 ≤ countGe a_top h + t - 1 := by
        by_contra hlt; push Not at hlt; exact hnotC ⟨hlt, by omega⟩
      exact le_trans hle (max_le (max_le le_rfl h1) h2')
  have hWh_B : ∀ h ∈ B, layerW F h ≤ countGe a_top (h - 1) + countGe b_top 2 - 1 := by
    intro h hB; rcases Finset.mem_filter.mp hB with ⟨hI, h1, h2⟩
    by_cases heq2 : h = 2
    · subst heq2; change layerW F 2 = _ at hW2_eq; rw [hW2_eq]
      simp only [Nat.reduceSub, ns_countGe_one_eq_length ha_v] at h1 ⊢
      exact max_le (le_of_lt h1) le_rfl
    · have hI3 : h ∈ Finset.Icc 3 D := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega, (Finset.mem_Icc.mp hI).2⟩
      have hle := hWh_ge3 h hI3; change layerW F h ≤ _ at hle
      exact le_trans hle (max_le (max_le (le_of_lt h1) le_rfl) (h2.elim (fun h => absurd h heq2) id))
  have hWh_C : ∀ h ∈ C, layerW F h ≤ s - 1 := fun h hC => by
    rcases Finset.mem_filter.mp hC with ⟨hI3, h1, h2⟩
    have hle := hWh_ge3 h hI3; change layerW F h ≤ _ at hle
    exact le_trans hle (max_le (max_le (le_of_lt h1) (le_of_lt h2)) le_rfl)
  obtain ⟨hdrop_C0, hdrop_B1⟩ := sum_layerW_k0_drop_Csave (W₁ := W₁) (W₂ := W₂) (r := X_min.card)
    (by omega) ha_v hb_v ha_le_D hW1_lt_s hW2r_lt_t hW1_eq hB_sub hC_sub hBC_disj hWh_A hWh_B hWh_C
  have hif_le : (if 2 ∈ B then s' else countGe a' 2) ≤ s' := by
    have hca'2 : countGe a' 2 ≤ s' := by rw [← ha'_len]; exact List.length_filter_le ..
    split_ifs <;> omega
  have hr_le_Csave : X_min.card ≤ C.card * (W₂ + X_min.card) :=
    le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ hC_pos)
  have hcopy_of_U : ∀ (U_all : Finset (Fin N)), U_all.card = t' - 1 →
      starForestL a_top ⊑
        { Adj := fun x y => G.Adj x y ∧
            ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ (deleteVertsEdges H U_all).Adj x y)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
            (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨hy, hx⟩)) (fun hH => Or.inr (Or.inr hH.symm)))⟩⟩
          loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ } := fun U_all hUcard => by
    let R : SimpleGraph (Fin N) :=
      { Adj := fun x y => G.Adj x y ∧
          ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ (deleteVertsEdges H U_all).Adj x y)
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
          (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨hy, hx⟩)) (fun hH => Or.inr (Or.inr hH.symm)))⟩⟩
        loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
    rcases hArr_ab R (fun _ _ h => h.1) with hred | hblue
    · exact hred
    · exfalso; obtain ⟨cB⟩ := hblue
      have hB_cov : ∀ x y, (G \ R).Adj x y →
          (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X_min ∨ y ∈ X_min ∨ x ∈ U_all ∨ y ∈ U_all ∨
          (⊥ : SimpleGraph (Fin N)).Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
        by_cases hexK : ∃ K ∈ Ks_min, x ∈ K ∧ y ∈ K
        · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
          by_cases hEq : K = K_star
          · exact absurd ⟨hGxy, Or.inr (Or.inl ⟨hEq ▸ hxK, hEq ▸ hyK⟩)⟩ hnotR
          · by_cases h1 : K ∈ Ks₁
            · exact absurd ⟨hGxy, Or.inl ⟨K, h1, hxK, hyK⟩⟩ hnotR
            · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩, hxK, hyK⟩
        · have hGrem : (delIntEdgesList G Ks_min).Adj x y :=
            (delIntEdgesList_adj_iff G Ks_min x y).mpr ⟨hGxy, fun K hKm hxy => hexK ⟨K, hKm, hxy⟩⟩
          by_cases hxX : x ∈ X_min; · exact Or.inr (Or.inl hxX)
          by_cases hyX : y ∈ X_min; · exact Or.inr (Or.inr (Or.inl hyX))
          by_cases hxU : x ∈ U_all; · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
          by_cases hyU : y ∈ U_all; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
          exact absurd ⟨hGxy, Or.inr (Or.inr ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩)⟩ hnotR
      have hle := blue_starForest_le_starCover (Ks₂ := Ks₂) (X := X_min) (U₂ := U_all) (H₂ := ⊥) hb_v hB_cov cB
      simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hle; omega
  obtain ⟨U_B, hUB_le, _, hUB_e, hUB_end⟩ := greedy_peel_deg_ge H (d_min := 2) (by omega) (t' - 1)
  have hhighdeg : U_B.card = t' - 1 → targetLFam F ≤ G.edgeSet.ncard := fun hUB_eq => by
    set H_R := deleteVertsEdges H U_B
    have heH_HR : 2 * (t' - 1) + H_R.edgeSet.ncard ≤ H.edgeSet.ncard := by omega
    obtain ⟨cA⟩ := hcopy_of_U U_B hUB_eq
    have hRed_Sa' : excessSum a' + s' ≤ 2 * w_star + H_R.edgeSet.ncard := by
      have h1 := (red_Kstar_HR_edge_bounds
        (R := { Adj := fun x y => G.Adj x y ∧
                  ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
                symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
                  (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨hy, hx⟩)) (fun hH => Or.inr (Or.inr hH.symm)))⟩⟩
                loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ })
        (H_R := H_R) (Ks₁ := Ks₁) (K_star := K_star) (fun _ _ h => h.2) ha_v cA).1
      change excessSum a' + a'.length ≤ 2 * w_star + H_R.edgeSet.ncard at h1; rw [ha'_len] at h1; exact h1
    by_cases hB0 : B = ∅
    · have hsum := hdrop_C0 hB0
      change ∑ h ∈ Finset.Icc 1 D, layerW F h + C.card * (W₂ + X_min.card) ≤
        D * Δ' + (excessSum a' + a'.length) + C.card * (a'.length - 1) + (D - C.card) * (b'.length - 1) at hsum
      rw [ha'_len, hb'_len] at hsum
      have hd_sp : (D - C.card) * (t' - 1) = 2 * (t' - 1) + (D - C.card - 2) * (t' - 1) := by
        have heq : D - C.card = 2 + (D - C.card - 2) := by omega
        conv_lhs => rw [heq, Nat.add_mul]
      have h1 : C.card * (s' - 1) ≤ C.card * w_star := Nat.mul_le_mul_left _ (by omega)
      have h2 : (D - C.card - 2) * (t' - 1) ≤ (D - C.card - 2) * w_star := Nat.mul_le_mul_left _ (by omega)
      have hwD : 2 * w_star + C.card * w_star + (D - C.card - 2) * w_star = D * w_star := by
        have heq : 2 + C.card + (D - C.card - 2) = D := by omega
        calc _ = (2 + C.card + (D - C.card - 2)) * w_star := by ring
          _ = D * w_star := by rw [heq]
      have h0 : 0 ≤ C.card * (W₂ + X_min.card) := Nat.zero_le _
      linarith only [hLF_sum, hsum, h0, hd_sp, h1, h2, hwD, hRed_Sa', heH_HR, hW_le_min, hG_lb]
    · have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB0
      by_cases hfull : B.card = 1 ∧ C.card = D - 2
      · exact minK_case1_full_BC_close ha_v hb_v hD rfl rfl rfl rfl hW1_lt_s hW2r_lt_t hs'_le rfl
          hLF_sum hW1_eq hB_sub hC_sub hBC_disj hfull.1 hfull.2 hWh_B hWh_C hW_le_min hW_cb2_pos (by omega) hG_lb
      · have hsum := hdrop_B1 hBne
        change ∑ h ∈ Finset.Icc 1 D, layerW F h + C.card * (W₂ + X_min.card) + countGe a' D ≤
          D * Δ' + (excessSum a' + a'.length) + (if 2 ∈ B then a'.length else countGe a' 2) +
          C.card * (a'.length - 1) + (D - B.card - C.card) * (b'.length - 1) +
          B.card * (cb2 - 1) at hsum
        rw [ha'_len, hb'_len] at hsum
        have har := gap3_highdeg_nonempty_rows (Sa' := excessSum a' + s') (Finset.card_pos.mpr hBne)
          hBC_le hfull hs'_le ht'_le ht'_pos hcb2_le_t' hW_cb2 hRed_Sa' heH_HR
        linarith only [hLF_sum, hsum, hif_le, hr_le_Csave, har, hG_lb]
  rcases hUB_end with hUB_eq | hUB_deg1
  · exact hhighdeg hUB_eq
  · set H₂ := deleteVertsEdges H U_B
    have hH₂_deg : ∀ v : Fin N, H₂.degree v ≤ 1 := fun v => by have := hUB_deg1 v; omega
    by_cases htau_lt : U_B.card + H₂.edgeSet.ncard < t'
    ·
      set τ_H := U_B.card + H₂.edgeSet.ncard
      have htau_le_eH : τ_H ≤ H.edgeSet.ncard := by omega
      have hiso : excessSum a' + 2 * s' + t' ≤ 2 * w_star + 2 + τ_H := by
        have h1 := vertex_isolation_bound_with_U ha_v hb_v hArr_ab hK_mem hKs₁_sub (X := X_min) (U₂ := U_B)
          (by dsimp only [H₂, H, t', W₂, Ks₂, t] at htau_lt ⊢; exact htau_lt)
          (by
            have hle_w : t' - 1 - τ_H ≤ K_star.card := by omega
            exact hle_w)
        change excessSum a' + 2 * a'.length + t' ≤ K_star.card + 1 + τ_H at h1
        rw [ha'_len, hK_card] at h1; exact h1
      by_cases hB0 : B = ∅
      · have hsum := hdrop_C0 hB0
        change ∑ h ∈ Finset.Icc 1 D, layerW F h + C.card * (W₂ + X_min.card) ≤
          D * Δ' + (excessSum a' + a'.length) + C.card * (a'.length - 1) + (D - C.card) * (b'.length - 1) at hsum
        rw [ha'_len, hb'_len] at hsum
        have hm1 : C.card * (s' - 1) = (s' - 1) + (C.card - 1) * (s' - 1) := by
          have heq : C.card = 1 + (C.card - 1) := by omega
          conv_lhs => rw [heq, Nat.add_mul, one_mul]
        have hd1 : (D - C.card) * (t' - 1) = (t' - 1) + (D - C.card - 1) * (t' - 1) := by
          have heq : D - C.card = 1 + (D - C.card - 1) := by omega
          conv_lhs => rw [heq, Nat.add_mul, one_mul]
        have h1 : (C.card - 1) * (s' - 1) + (C.card - 1) ≤ (C.card - 1) * w_star := by
          calc _ = (C.card - 1) * ((s' - 1) + 1) := by rw [Nat.mul_add, mul_one]
            _ = (C.card - 1) * s' := by rw [Nat.sub_add_cancel hs'_pos]
            _ ≤ (C.card - 1) * w_star := Nat.mul_le_mul_left _ hs'_le
        have h2 : (D - C.card - 1) * (t' - 1) + (D - C.card - 1) ≤ (D - C.card - 1) * w_star := by
          calc _ = (D - C.card - 1) * ((t' - 1) + 1) := by rw [Nat.mul_add, mul_one]
            _ = (D - C.card - 1) * t' := by rw [Nat.sub_add_cancel ht'_pos]
            _ ≤ (D - C.card - 1) * w_star := Nat.mul_le_mul_left _ ht'_le
        have hwD : 2 * w_star + (C.card - 1) * w_star + (D - C.card - 1) * w_star = D * w_star := by
          have heq : 2 + (C.card - 1) + (D - C.card - 1) = D := by omega
          calc _ = (2 + (C.card - 1) + (D - C.card - 1)) * w_star := by ring
            _ = D * w_star := by rw [heq]
        have hs_sub : (s' - 1) + 1 = s' := Nat.sub_add_cancel hs'_pos
        have ht_sub : (t' - 1) + 1 = t' := Nat.sub_add_cancel ht'_pos
        have h0 : 0 ≤ C.card * (W₂ + X_min.card) := Nat.zero_le _
        linarith only [hLF_sum, hsum, h0, hm1, hd1, h1, h2, hwD, hs_sub, ht_sub, hiso, hW_le_min, htau_le_eH, hG_lb]
      · have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB0
        have hsum := hdrop_B1 hBne
        change ∑ h ∈ Finset.Icc 1 D, layerW F h + C.card * (W₂ + X_min.card) + countGe a' D ≤
          D * Δ' + (excessSum a' + a'.length) + (if 2 ∈ B then a'.length else countGe a' 2) +
          C.card * (a'.length - 1) + (D - B.card - C.card) * (b'.length - 1) +
          B.card * (cb2 - 1) at hsum
        rw [ha'_len, hb'_len] at hsum
        have har := gap3_small_tau_nonempty_rows (Sa' := excessSum a' + s') hD (Finset.card_pos.mpr hBne)
          hBC_le hs'_le hs'_pos ht'_le ht'_pos hcb2_le_t' hW_cb2_pos (by omega) htau_le_eH (by omega)
        linarith only [hLF_sum, hsum, hif_le, hr_le_Csave, har, hG_lb]
    · by_cases hUB_eq : U_B.card = t' - 1
      · exact hhighdeg hUB_eq
      ·
        set k₂ := U_B.card
        have hk₂_lt : k₂ < t' - 1 := by omega
        have heH_k2t' : k₂ + t' ≤ H.edgeSet.ncard := by omega
        by_cases hk₂_lt_cb2 : B.Nonempty ∧ k₂ < cb2
        · rcases hk₂_lt_cb2 with ⟨hBne, hlt_cb⟩
          have hiso2 : excessSum a' + 2 * s' + cb2 ≤ 2 * w_star + 2 + k₂ := by
            have h1 := vertex_isolation_bound_with_U_deg2 ha_v hb_v hArr_ab hK_mem hKs₁_sub (X := X_min) (U₂ := U_B)
              hH₂_deg (by dsimp only [k₂, cb2, b', W₂, Ks₂] at hlt_cb ⊢; exact hlt_cb)
              (by dsimp only [k₂, cb2, b', W₂, Ks₂] at hcb2_le_t' ⊢; omega)
            change excessSum a' + 2 * a'.length + cb2 ≤ K_star.card + 1 + k₂ at h1
            rw [ha'_len, hK_card] at h1; exact h1
          have hsum := hdrop_B1 hBne
          change ∑ h ∈ Finset.Icc 1 D, layerW F h + C.card * (W₂ + X_min.card) + countGe a' D ≤
            D * Δ' + (excessSum a' + a'.length) + (if 2 ∈ B then a'.length else countGe a' 2) +
            C.card * (a'.length - 1) + (D - B.card - C.card) * (b'.length - 1) +
            B.card * (cb2 - 1) at hsum
          rw [ha'_len, hb'_len] at hsum
          have har := gap3_lowdeg_small_matching_rows (Sa' := excessSum a' + s') (by omega : 3 ≤ D) (Finset.card_pos.mpr hBne)
            hBC_le hs'_le ht'_le ht'_pos hcb2_le_t' (by omega) hW_le_min (by omega) heH_k2t'
          have h0 : 0 ≤ C.card * (W₂ + X_min.card) := Nat.zero_le _
          have h0' : 0 ≤ countGe a' D := Nat.zero_le _
          linarith only [hLF_sum, hsum, h0, h0', hif_le, har, hG_lb]
        ·
          have hH₂_le_G : H₂ ≤ G := fun x y hxy =>
            ((delIntEdgesList_adj_iff G Ks_min x y).mp hxy.1.1).1
          have hnuK_div : ∀ K ∈ Ks_min, matchingNum (inducedOn G K) = K.card / 2 := fun K hK => by
            have h1 := hnuK_min K hK; have h2 := oddDegDComp_card_eq (hcomp_min K hK); omega
          obtain ⟨U₁, hU₁_card, hHR_ec, hmatch_all⟩ :=
            smart_u1_matching_bound_allKs hH₂_le_G hH₂_deg hnd_min hdisj_min hnuK_div
              (k₁ := t' - 1 - k₂) (by omega)
          set H_R := deleteVertsEdges H₂ U₁
          set U_all := U_B ∪ U₁
          have hU_all_le : U_all.card ≤ t' - 1 := by
            have h1 := Finset.card_union_le U_B U₁
            change (U_B ∪ U₁).card ≤ t' - 1
            dsimp only [k₂] at hU₁_card hk₂_lt; omega
          have hHR_adj_Uall : ∀ x y, (deleteVertsEdges H U_all).Adj x y → H_R.Adj x y := fun x y ⟨hHxy, hx, hy⟩ =>
            ⟨⟨hHxy, fun h => hx (Finset.mem_union_left _ h), fun h => hy (Finset.mem_union_left _ h)⟩,
              fun h => hx (Finset.mem_union_right _ h), fun h => hy (Finset.mem_union_right _ h)⟩
          have heH_HR : (t' - 1) + k₂ + H_R.edgeSet.ncard ≤ H.edgeSet.ncard := by omega
          let R : SimpleGraph (Fin N) :=
            { Adj := fun x y => G.Adj x y ∧
                ((∃ K ∈ Ks₁, x ∈ K ∧ y ∈ K) ∨ (x ∈ K_star ∧ y ∈ K_star) ∨ H_R.Adj x y)
              symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun ⟨K, hKm, hx, hy⟩ => Or.inl ⟨K, hKm, hy, hx⟩)
                (fun h => h.elim (fun ⟨hx, hy⟩ => Or.inr (Or.inl ⟨hy, hx⟩)) (fun hH => Or.inr (Or.inr hH.symm)))⟩⟩
              loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
          have hcA_ex : starForestL a_top ⊑ R := by
            rcases hArr_ab R (fun _ _ h => h.1) with hred | hblue
            · exact hred
            · exfalso; obtain ⟨cB⟩ := hblue
              have hB_cov : ∀ x y, (G \ R).Adj x y →
                  (∃ K ∈ Ks₂, x ∈ K ∧ y ∈ K) ∨ x ∈ X_min ∨ y ∈ X_min ∨ x ∈ U_all ∨ y ∈ U_all ∨
                  (⊥ : SimpleGraph (Fin N)).Adj x y := fun x y ⟨hGxy, hnotR⟩ => by
                by_cases hexK : ∃ K ∈ Ks_min, x ∈ K ∧ y ∈ K
                · obtain ⟨K, hKm, hxK, hyK⟩ := hexK
                  by_cases hEq : K = K_star
                  · exact absurd ⟨hGxy, Or.inr (Or.inl ⟨hEq ▸ hxK, hEq ▸ hyK⟩)⟩ hnotR
                  · by_cases h1 : K ∈ Ks₁
                    · exact absurd ⟨hGxy, Or.inl ⟨K, h1, hxK, hyK⟩⟩ hnotR
                    · exact Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩, hxK, hyK⟩
                · have hGrem : (delIntEdgesList G Ks_min).Adj x y :=
                    (delIntEdgesList_adj_iff G Ks_min x y).mpr ⟨hGxy, fun K hKm hxy => hexK ⟨K, hKm, hxy⟩⟩
                  by_cases hxX : x ∈ X_min; · exact Or.inr (Or.inl hxX)
                  by_cases hyX : y ∈ X_min; · exact Or.inr (Or.inr (Or.inl hyX))
                  by_cases hxU : x ∈ U_all; · exact Or.inr (Or.inr (Or.inr (Or.inl hxU)))
                  by_cases hyU : y ∈ U_all; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hyU))))
                  exact absurd ⟨hGxy, Or.inr (Or.inr (hHR_adj_Uall x y ⟨⟨hGrem, hxX, hyX⟩, hxU, hyU⟩))⟩ hnotR
              have hle := blue_starForest_le_starCover (Ks₂ := Ks₂) (X := X_min) (U₂ := U_all) (H₂ := ⊥) hb_v hB_cov cB
              simp only [SimpleGraph.edgeSet_bot, Set.ncard_empty, add_zero] at hle; omega
          obtain ⟨cA⟩ := hcA_ex
          by_cases hB2 : 2 ≤ B.card
          · have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
            have hcb_k2 : cb2 ≤ k₂ := by by_contra hgt; exact hk₂_lt_cb2 ⟨hBne, by omega⟩
            have hRed_Sa' : excessSum a' + s' ≤ 2 * w_star + H_R.edgeSet.ncard := by
              have h1 := (red_Kstar_HR_edge_bounds (R := R) (H_R := H_R) (Ks₁ := Ks₁) (K_star := K_star) (fun _ _ h => h.2) ha_v cA).1
              change excessSum a' + a'.length ≤ 2 * w_star + H_R.edgeSet.ncard at h1; rw [ha'_len] at h1; exact h1
            have hsum := hdrop_B1 hBne
            change ∑ h ∈ Finset.Icc 1 D, layerW F h + C.card * (W₂ + X_min.card) + countGe a' D ≤
              D * Δ' + (excessSum a' + a'.length) + (if 2 ∈ B then a'.length else countGe a' 2) +
              C.card * (a'.length - 1) + (D - B.card - C.card) * (b'.length - 1) +
              B.card * (cb2 - 1) at hsum
            rw [ha'_len, hb'_len] at hsum
            have har := gap3_lowdeg_two_rows (Sa' := excessSum a' + s') hB2 hBC_le
              hs'_le ht'_le ht'_pos hcb2_le_t' hcb_k2 hW_cb2 hRed_Sa' heH_HR
            linarith only [hLF_sum, hsum, hif_le, hr_le_Csave, har, hG_lb]
          · by_cases hfull : B.card = 1 ∧ C.card = D - 2
            · exact minK_case1_full_BC_close ha_v hb_v hD rfl rfl rfl rfl hW1_lt_s hW2r_lt_t hs'_le rfl
                hLF_sum hW1_eq hB_sub hC_sub hBC_disj hfull.1 hfull.2 hWh_B hWh_C hW_le_min hW_cb2_pos
                (by omega) hG_lb
            ·
              have hB_le1 : B.card ≤ 1 := by omega
              have hkm : B.card + C.card ≤ D - 2 := by omega
              have hglob_sum : ∑ h ∈ Finset.Icc 1 D, layerW F h + D ≤
                  (excessSum a_top + s) + (B.card + C.card) * s + (D - B.card - C.card) * t +
                  B.card * countGe b_top 2 := by
                have hgl := sum_layerW_k0_global (by omega) ha_v hb_v ha_le_D hW1_eq hB_sub hC_sub
                  hBC_disj hWh_A hWh_B hWh_C
                have hs1 : 1 ≤ s := isValidSeq_length_pos ha_v
                have ht1 : 1 ≤ t := isValidSeq_length_pos hb_v
                have hcb2_pos : 1 ≤ countGe b_top 2 :=
                  Nat.succ_le_of_lt ((getElem_ge_iff_lt_countGe hb_v.2.2 ht1 2).mp (le_of_eq hb2.symm))
                have hC_s : C.card * (s - 1) + C.card = C.card * s := by
                  calc C.card * (s - 1) + C.card = C.card * ((s - 1) + 1) := by rw [Nat.mul_add, mul_one]
                    _ = C.card * s := by rw [Nat.sub_add_cancel hs1]
                by_cases hB0 : B = ∅
                · have h1 := hgl.1 hB0
                  change ∑ h ∈ Finset.Icc 1 D, layerW F h ≤
                    (excessSum a_top + s) + C.card * (s - 1) + (D - C.card) * (t - 1) at h1
                  have hBc0 : B.card = 0 := by rw [hB0]; simp
                  rw [hBc0, zero_add, Nat.sub_zero, zero_mul, add_zero]
                  have hD_t : (D - C.card) * (t - 1) + (D - C.card) = (D - C.card) * t := by
                    calc _ = (D - C.card) * ((t - 1) + 1) := by rw [Nat.mul_add, mul_one]
                      _ = (D - C.card) * t := by rw [Nat.sub_add_cancel ht1]
                  clear *- h1 hC_s hD_t hC_le hD; omega
                · have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB0
                  have hBc1 : B.card = 1 := by
                    have := Finset.card_pos.mpr hBne; omega
                  have h2 := hgl.2 hBne
                  change ∑ h ∈ Finset.Icc 1 D, layerW F h + countGe a_top D ≤
                    (excessSum a_top + s + if 2 ∈ B then s else countGe a_top 2) +
                    C.card * (s - 1) + (D - B.card - C.card) * (t - 1) +
                    B.card * (countGe b_top 2 - 1) at h2
                  have hca2 : countGe a_top 2 ≤ s := List.length_filter_le ..
                  have hif_a : (if 2 ∈ B then s else countGe a_top 2) ≤ s := by split_ifs <;> omega
                  have hD_t : (D - 1 - C.card) * (t - 1) + (D - 1 - C.card) = (D - 1 - C.card) * t := by
                    calc _ = (D - 1 - C.card) * ((t - 1) + 1) := by rw [Nat.mul_add, mul_one]
                      _ = (D - 1 - C.card) * t := by rw [Nat.sub_add_cancel ht1]
                  have h1C : (1 + C.card) * s = s + C.card * s := by rw [Nat.add_mul, one_mul]
                  rw [hBc1, one_mul] at h2 ⊢
                  clear *- h2 hif_a hC_s hD_t h1C hcb2_pos hkm hBc1 hD; omega
              have hC_st : t + 2 ≤ s := by
                obtain ⟨hC0, hC0m⟩ := hCne
                have h1 : countGe a_top hC0 + t - 1 < s - 1 := (Finset.mem_filter.mp hC0m).2.1
                have h2 : 1 ≤ countGe a_top hC0 := by
                  have hI := Finset.mem_Icc.mp (hC_sub hC0m)
                  exact le_trans hcaD_pos (countGe_antitone_nat a_top hI.2)
                clear *- h1 h2; omega
              set V_R := (Ks₁.biUnion id) ∪ K_star
              set V_2 := Ks₂.biUnion id
              set V_all := Ks_min.toFinset.biUnion id
              have hHR_deg : ∀ v : Fin N, H_R.degree v ≤ 1 := fun v =>
                le_trans (deleteVertsEdges_degree_le H₂ U₁ v) (hH₂_deg v)
              have hHR_le_Grem : H_R ≤ delIntEdgesList G Ks_min := fun _ _ h => h.1.1.1
              have hR_cov_VR : ∀ x y, R.Adj x y → (∃ K ∈ (∅ : Finset (Finset (Fin N))), x ∈ K ∧ y ∈ K) ∨
                  (x ∈ V_R ∧ y ∈ V_R) ∨ H_R.Adj x y := fun x y hxy => by
                rcases hxy.2 with ⟨K, hK, hxK, hyK⟩ | ⟨hxK, hyK⟩ | hHR
                · exact Or.inr (Or.inl ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, hK, hxK⟩),
                    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, hK, hyK⟩)⟩)
                · exact Or.inr (Or.inl ⟨Finset.mem_union_right _ hxK, Finset.mem_union_right _ hyK⟩)
                · exact Or.inr (Or.inr hHR)
              have hglob_Sa := (red_Kstar_HR_edge_bounds (R := R) (H_R := H_R) (Ks₁ := ∅) (K_star := V_R)
                hR_cov_VR ha_v cA).2 hHR_deg
              simp only [Finset.sum_empty, List.drop_zero] at hglob_Sa
              have hVR_card : V_R.card ≤ 2 * W₁ + Ks₁.card + 2 * w_star + 1 := by
                have h1 : V_R.card ≤ (Ks₁.biUnion id).card + K_star.card := Finset.card_union_le ..
                have h2 : (Ks₁.biUnion id).card ≤ ∑ K ∈ Ks₁, K.card := Finset.card_biUnion_le
                have h3 : ∑ K ∈ Ks₁, K.card = 2 * W₁ + Ks₁.card := by
                  calc ∑ K ∈ Ks₁, K.card
                      = ∑ K ∈ Ks₁, (2 * (K.card / 2) + 1) := Finset.sum_congr rfl fun K hK => by
                          have := oddDegDComp_card_eq (hcomp_min K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁_sub hK)))); omega
                    _ = 2 * W₁ + Ks₁.card := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [W₁]
                omega
              have hSa_bd : (excessSum a_top + s) + s + bdryEdgeCount H_R V_R ≤
                  2 * W₁ + 2 * w_star + Ks₁.card + 1 + 2 * H_R.edgeSet.ncard := by omega
              have hbdry_split : bdryEdgeCount H_R V_all ≤ bdryEdgeCount H_R V_R + bdryEdgeCount H_R V_2 := by
                unfold bdryEdgeCount
                have hsub : H_R.edgeFinset.filter (fun e => ∃ v ∈ V_all, v ∈ e) ⊆
                    H_R.edgeFinset.filter (fun e => ∃ v ∈ V_R, v ∈ e) ∪
                    H_R.edgeFinset.filter (fun e => ∃ v ∈ V_2, v ∈ e) := by
                  intro e he; rcases Finset.mem_filter.mp he with ⟨heH, v, hvA, hve⟩
                  rcases Finset.mem_biUnion.mp hvA with ⟨K, hK, hvK⟩
                  by_cases hEq : K = K_star
                  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, v, Finset.mem_union_right _ (hEq ▸ hvK), hve⟩)
                  · by_cases h1 : K ∈ Ks₁
                    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heH, v, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, h1, hvK⟩), hve⟩)
                    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heH, v, Finset.mem_biUnion.mpr ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, hK⟩, h1⟩, hvK⟩, hve⟩)
                exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
              have hlen_F : lenFam F = s + t - 1 := by
                apply le_antisymm
                · refine Finset.sup_le fun p hp => ?_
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
                  have ha0l : s = n.length - x0 := by dsimp only [s]; rw [hx0a, List.length_drop]
                  have hb0l : t = m.length - (d - x0) := by dsimp only [t]; rw [hx0b, List.length_drop]
                  clear *- h1 h2 hxle hx0le hpa hpb ha0l hb0l; omega
                · exact Finset.le_sup (f := fun q : List ℕ × List ℕ => q.1.length + q.2.length - 1) hmem
              have hmatch_HR : H_R.edgeSet.ncard ≤ bdryEdgeCount H_R V_R + k₂ + X_min.card + bdryEdgeCount H_R V_2 := by
                rcases hmatch_all with hle_nu | hall_bdry
                · change (Ks_min.map (fun K => K.card / 2)).sum + (t' - 1 - k₂) + H_R.edgeSet.ncard -
                    bdryEdgeCount H_R V_all ≤ matchingNum G at hle_nu
                  have hwt_eq : (Ks_min.map (fun K => K.card / 2)).sum = W₁ + W₂ + w_star := by
                    clear *- hw_eq hDelta_split; dsimp only [Δ, Δ'] at hDelta_split; omega
                  clear *- hle_nu hwt_eq hbdry_split hlen_F hnu hs'_le ht'_le hk₂_lt hW1_lt_s hW2r_lt_t
                  dsimp only [s', t'] at hs'_le ht'_le hk₂_lt hle_nu; omega
                · change bdryEdgeCount H_R V_all = H_R.edgeSet.ncard at hall_bdry
                  clear *- hall_bdry hbdry_split; omega
              have hbKs2_sum : bdryEdgeCount H_R V_2 ≤ ∑ K ∈ Ks₂, bdryDef G D K :=
                bdryEdgeCount_le_sum_bdryDef hHR_le_Grem hcomp_min (Subset.trans Finset.sdiff_subset (Finset.erase_subset _ _))
              have hK_w_ge : ∀ K ∈ Ks_min, D ≤ 2 * (K.card / 2) := fun K hK => by
                have := (hcomp_min K hK).hge; rcases (hcomp_min K hK).hodd with ⟨w, hw⟩; omega
              have hKs1_W1 : 2 * Ks₁.card ≤ W₁ := by
                calc 2 * Ks₁.card = ∑ _K ∈ Ks₁, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
                  _ ≤ ∑ K ∈ Ks₁, K.card / 2 := Finset.sum_le_sum fun K hK => by
                      have := hK_w_ge K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁_sub hK))); omega
              have hbKs2_2W2 : bdryEdgeCount H_R V_2 ≤ 2 * W₂ :=
                le_trans hbKs2_sum (by
                  calc ∑ K ∈ Ks₂, bdryDef G D K ≤ ∑ K ∈ Ks₂, 2 * (K.card / 2) := Finset.sum_le_sum fun K hK => by
                        have hKm := List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)
                        have := (hcomp_min K hKm).hb_le; have := hK_w_ge K hKm; omega
                    _ = 2 * W₂ := (Finset.mul_sum ..).symm)
              have hbKs2_small : D ≤ 5 → bdryEdgeCount H_R V_2 ≤ W₂ := fun hD5 =>
                le_trans hbKs2_sum (Finset.sum_le_sum fun K hK => by
                  have hKm := List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)
                  have := (hcomp_min K hKm).hb_le; have := hK_w_ge K hKm; omega)
              have hcb2_top : countGe b_top 2 ≤ W₂ + X_min.card + cb2 :=
                countGe_le_add_drop hb_v.2.2 (W₂ + X_min.card) 2
              have hDW_min : D * layerW F (D + 1) ≤ 2 * e_min + D * X_min.card := by
                by_cases hrW : X_min.card ≤ layerW F (D + 1)
                · exact (minK_W_add_cb2_le hD hnd hsub_min hWtop_2e hW_le_min hr_ge (W₂ := 0) (cb2 := 0) (by omega)).1
                · exact le_trans (Nat.mul_le_mul_left D (by omega)) (Nat.le_add_left ..)
              have hD4_emin : D = 4 → e_min ≤ W₁ + W₂ + 2 := fun hD4 => by
                have hsum_all : ∑ K ∈ Ks_min.toFinset, (D - bdryDef G D K) / 2 = e_min := List.sum_toFinset _ hnd_min
                have herase : (D - bdryDef G D K_star) / 2 +
                    ∑ K ∈ Ks_min.toFinset.erase K_star, (D - bdryDef G D K) / 2 = e_min := by
                  rw [← hsum_all]
                  exact Finset.add_sum_erase Ks_min.toFinset (fun K => (D - bdryDef G D K) / 2)
                    (List.mem_toFinset.mpr hK_mem)
                have hpart : (∑ K ∈ Ks₂, (D - bdryDef G D K) / 2) + (∑ K ∈ Ks₁, (D - bdryDef G D K) / 2) =
                    ∑ K ∈ Ks_min.toFinset.erase K_star, (D - bdryDef G D K) / 2 := Finset.sum_sdiff hKs₁_sub
                have h1 : ∑ K ∈ Ks₁, (D - bdryDef G D K) / 2 ≤ W₁ := Finset.sum_le_sum fun K hK => by
                  have hKw := hK_w_ge K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁_sub hK)))
                  clear *- hKw; omega
                have h2 : ∑ K ∈ Ks₂, (D - bdryDef G D K) / 2 ≤ W₂ := Finset.sum_le_sum fun K hK => by
                  have hKw := hK_w_ge K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1))
                  clear *- hKw; omega
                clear *- herase hpart h1 h2 hD4; omega
              have hcb2_W_top : countGe b_top 2 ≤ layerW F (D + 1) := by clear *- hWtop_ge hcaD_pos; omega
              have har := minK_case1_lowdeg_C_global_arith (Sa := excessSum a_top + s)
                (cb2 := cb2) (cb2_top := countGe b_top 2) hD hB_le1 hC_pos hkm
                (by clear *- hW1_lt_s; dsimp only [s']; omega)
                (by clear *- hW2r_lt_t; dsimp only [t']; omega)
                hs'_le ht'_le ht'_pos hW_le_min hDW_min hD4_emin hcb2_top hcb2_W_top
                hW_cb2_pos hC_st hKs1_W1 hbKs2_2W2 hbKs2_small hSa_bd heH_HR hmatch_HR
              have hD_mul : D * (W₁ + W₂ + X_min.card + w_star) = D * Δ' + D * w_star := by
                dsimp only [Δ']; ring
              have hglob' : ∑ h ∈ Finset.Icc 1 D, layerW F h + layerW F (D + 1) ≤
                  (excessSum a_top + s) + (B.card + C.card) * s + (D - B.card - C.card) * t +
                  B.card * countGe b_top 2 + layerW F (D + 1) - D := by
                clear *- hglob_sum; omega
              clear *- hLF_sum hglob' har hD_mul hG_lb; omega
end Erdos561
end Mod325
section Mod326
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
private lemma cover_subset_sums {ι : Type*} [DecidableEq ι] (f : ι → ℕ) (r : ℕ)
    (T : Finset ι)
    (hnext : ∀ i ∈ T, f i ≤ r + (∑ j ∈ T.filter (fun j => f j < f i), f j) + 1)
    (t : ℕ) (ht : t ≤ (∑ j ∈ T, f j) + r) :
    ∃ U ⊆ T, (∑ j ∈ U, f j) ≤ t ∧ t ≤ (∑ j ∈ U, f j) + r := by
  classical
  induction T using Finset.strongInduction generalizing t with
  | H T ih =>
    by_cases hT : T.Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image T f hT
      have hsmall (j : ι) (hj : j ∈ T) :
          (T.erase i).filter (fun x => f x < f j) = T.filter (fun x => f x < f j) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hx⟩, hlt⟩; exact ⟨hx, hlt⟩
        · rintro ⟨hx, hlt⟩
          exact ⟨⟨fun heq => (not_lt_of_ge (hmax j hj)) (heq ▸ hlt), hx⟩, hlt⟩
      have hnext' (j) (hj : j ∈ T.erase i) := (hsmall j (Finset.mem_of_mem_erase hj)).symm ▸
        hnext j (Finset.mem_of_mem_erase hj)
      have hsplit := Finset.add_sum_erase T f hi
      have hcover := ih (T.erase i) (Finset.erase_ssubset hi) hnext'
      by_cases hfit : f i ≤ t
      · obtain ⟨U, hU, hlo, hhi⟩ := hcover (t - f i) (by omega)
        have hiU : i ∉ U := fun h => Finset.notMem_erase i T (hU h)
        exact ⟨insert i U, Finset.insert_subset hi (hU.trans (Finset.erase_subset i T)),
          by rw [Finset.sum_insert hiU]; omega, by rw [Finset.sum_insert hiU]; omega⟩
      · have hsum := Finset.sum_le_sum_of_subset (f := f)
              (Finset.filter_subset (fun x => f x < f i) (T.erase i))
        rw [hsmall i hi] at hsum
        have hbound := hnext i hi
        obtain ⟨U, hU, hlo, hhi⟩ := hcover t (by omega)
        exact ⟨U, hU.trans (Finset.erase_subset i T), hlo, hhi⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst T
      exact ⟨∅, Finset.Subset.rfl, by simp only [Finset.sum_empty, Nat.zero_le], ht⟩
def SourceRuns (n m : List ℕ) (d : ℕ) (S : Finset ℕ) (p : ℕ) : Prop :=
  ∀ x ∈ S, x < n.length → d-x < m.length →
    ∃ l u, x ∈ Icc l u ∧ Icc l u ⊆ S ∧
      (m.length ≤ d-l+1 ∨ n.length ≤ u+1 ∨ p ≤ u-l)
private lemma split_of_sorted_weights {N : ℕ} (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup)
    (X : Finset (Fin N)) (g : ℕ)
    (hnext : ∀ K ∈ Ks, K.card / 2 ≤ X.card + g +
      (∑ J ∈ Ks.toFinset.filter (fun J => J.card / 2 < K.card / 2), J.card / 2) + 1)
    {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hwidth : (Ks.map (fun K => K.card / 2)).sum + X.card + g + 2 ≤ A + B) :
    ∃ y ∈ achievableSet Ks X, y < A ∧ (Ks.map (fun K => K.card / 2)).sum + X.card - y < B := by
  classical
  let w := fun K : Finset (Fin N) => K.card / 2
  let total := (Ks.map w).sum
  have hsum : ∑ J ∈ Ks.toFinset, w J = total := List.sum_toFinset _ hnd
  let t := min (A - 1) (total + X.card + g)
  obtain ⟨U, hU, hlo, hhi⟩ := cover_subset_sums w (X.card + g) Ks.toFinset
    (fun K hK => hnext K (List.mem_toFinset.mp hK)) t (by rw [hsum]; dsimp only [t]; omega)
  let b := ∑ J ∈ U, w J
  change b ≤ t at hlo
  change t ≤ b + (X.card + g) at hhi
  change total + X.card + g + 2 ≤ A + B at hwidth
  refine ⟨b + min (t - b) X.card, mem_achievableSet_iff.mpr
    ⟨U, hU, _, min_le_right _ _, rfl⟩, ?_, ?_⟩
  · dsimp only [t] at hlo ⊢; omega
  · change total + X.card - (b + min (t - b) X.card) < B
    dsimp only [t] at hlo hhi ⊢; omega
theorem component_weight_of_trapped_layer {N : ℕ} {n m : List ℕ}
    (hn : IsValidSeq n) (hm : IsValidSeq m) {d k h g : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (Ks : List (Finset (Fin N))) (hnd : Ks.Nodup) (X : Finset (Fin N))
    (hh : 1 ≤ h)
    (hwidth : (Ks.map (fun K => K.card / 2)).sum + X.card + g <
      layerW (shiftFam n m d S k) h)
    (htrap : (Ks.map (fun K => K.card / 2)).sum + X.card +
      layerW (shiftFam n m (d + ((Ks.map (fun K => K.card / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) k) h < layerW (shiftFam n m d S k) h) :
    ∃ K ∈ Ks, X.card + g + (∑ J ∈ Ks.toFinset.filter (fun J => J.card / 2 < K.card / 2),
      J.card / 2) + 1 < K.card / 2 := by
  classical
  by_contra! hnext
  let Δ := (Ks.map (fun K => K.card / 2)).sum + X.card
  change Δ + g < _ at hwidth
  change Δ + layerW (shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) k) h < _ at htrap
  obtain ⟨x, hx, u, v, hu, hv, huv, hxA, hxB, heq⟩ :=
    layerW_shiftFam_achieved_UV hn hm hS hh (by omega : 1 ≤ layerW (shiftFam n m d S k) h)
  have hxd := hS x hx
  obtain ⟨y, hy, hyA, hyB⟩ := split_of_sorted_weights Ks hnd X g hnext
    (A := countGe n u - x) (B := countGe m v - (d - x)) (by omega) (by omega) (by change Δ + g + 2 ≤ _; omega)
  have hyΔ : y ≤ Δ := achievableSet_le_delta hnd hy
  change Δ - y < _ at hyB
  have hS' (z) (hz : z ∈ finsetAdd S (achievableSet Ks X)) : z ≤ d + Δ := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_finsetAdd_iff.mp hz
    exact Nat.add_le_add (hS a ha) (achievableSet_le_delta hnd hb)
  have hpost := layerW_shiftFam_ge_of_UV hn hm hS' (mem_finsetAdd_iff.mpr ⟨x, hx, y, hy, rfl⟩)
    hh hu hv huv (by omega) (by omega)
  omega
abbrev prefixMass {N : ℕ} (L : List (Finset (Fin N))) :=
  (L.map (fun K => K.card / 2)).sum
noncomputable abbrev prefixCredit {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (L : List (Finset (Fin N))) :=
  (L.map (fun K => (D - bdryDef G D K) / 2)).sum
theorem exists_layer_in_prefix_band {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks L : List (Finset (Fin N))} (hnd : L.Nodup) (hdisj : L.Pairwise Disjoint)
    (hsub : ∀ K ∈ L, K ∈ Ks) (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hL : L ≠ []) {M : ℕ} (hM : ∀ K ∈ L, K.card / 2 ≤ M)
    (hbudget : layerW (shiftFam n m d S 0) (D+1) ≤ prefixCredit G D L)
    (hfail : ¬ targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard) :
    ∃ h ∈ Icc 1 D, prefixMass L + X.card < layerW (shiftFam n m d S 0) h ∧
      layerW (shiftFam n m d S 0) h < prefixMass L + X.card + M := by
  have hcompL (K) (hK : K ∈ L) := hcomp K (hsub K hK)
  have hw : L.map (fun K => (K.card - 1) / 2) = L.map (fun K => K.card / 2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcompL K hK); omega
  obtain ⟨K, hK⟩ := List.exists_mem_of_ne_nil L hL
  have hKl := List.le_sum_of_mem (List.mem_map_of_mem (f := fun K : Finset (Fin N) => K.card/2) hK)
  have hKge := (hcompL K hK).hge
  have hMpos := hM K hK
  have hlt := targetLFam_shiftFam_extract_lt hD hn hm hS hell hnd hcompL (X := X) (by rw [hw]; omega)
  by_contra! hnone
  apply hfail
  apply selective_drop_IH_close hD hn hm hS hG hell hIH hnd hdisj hsub hcomp heX hbudget _ hlt
  intro h hh
  rw [hw]
  by_contra! htrap
  have hΔlt : prefixMass L + X.card < layerW (shiftFam n m d S 0) h :=
    lt_of_le_of_lt (Nat.le_add_right _ _) htrap
  have hhi := hnone h hh hΔlt
  obtain ⟨J, hJ, hbig⟩ := component_weight_of_trapped_layer hn hm hS L hnd X (mem_Icc.mp hh).1
    (g := M - 1) (by change prefixMass L + X.card + (M - 1) < _; omega) htrap
  have := hM J hJ
  omega
theorem gap3_close_of_two_erased_prefixes {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    {A B : Finset (Fin N)} (hA : A ∈ Ks) (hAmax : ∀ K ∈ Ks, K.card / 2 ≤ A.card / 2)
    (hB : B ∈ Ks.erase A) (hBmax : ∀ K ∈ Ks.erase A, K.card / 2 ≤ B.card / 2)
    (hW : 1 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hbudget : layerW (shiftFam n m d S 0) (D+1) ≤ prefixCredit G D ((Ks.erase A).erase B))
    (hJ : ∀ h ∈ Icc 1 D, layerW (shiftFam n m d S 0) h < prefixMass Ks + X.card → h = D) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let L := Ks.erase A
  let R := L.erase B
  have hpA := List.perm_cons_erase hA
  have hpB := List.perm_cons_erase hB
  have hsumA : prefixMass Ks = A.card / 2 + prefixMass L :=
    (hpA.map (fun K => K.card / 2)).sum_eq
  have hsumB : prefixMass L = B.card / 2 + prefixMass R :=
    (hpB.map (fun K => K.card / 2)).sum_eq
  have hcredit : prefixCredit G D L = (D - bdryDef G D B) / 2 + prefixCredit G D R :=
    (hpB.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
  change layerW _ (D+1) ≤ prefixCredit G D R at hbudget
  have hR : R ≠ [] := by intro he; simp only [he, prefixCredit, List.map_nil, List.sum_nil] at hbudget; omega
  have hL : L ≠ [] := List.ne_nil_of_mem hB
  have hLd : L.Pairwise Disjoint := hdisj.sublist (List.erase_sublist ..)
  have hRd : R.Pairwise Disjoint := hLd.sublist (List.erase_sublist ..)
  have hBL : B.card / 2 ≤ A.card / 2 := hAmax B (List.mem_of_mem_erase hB)
  by_contra hfail
  obtain ⟨i, hi, hlo, hhi⟩ := exists_layer_in_prefix_band hD hn hm hS hG hell hIH
    (L := L) (hnd.erase A) hLd (fun _ hK => List.mem_of_mem_erase hK) hcomp heX
    hL hBmax (by omega) hfail
  obtain ⟨j, hj, jlo, jhi⟩ := exists_layer_in_prefix_band hD hn hm hS hG hell hIH
    (L := R) ((hnd.erase A).erase B) hRd (fun _ hK => List.mem_of_mem_erase (List.mem_of_mem_erase hK))
    hcomp heX hR (fun K hK => hBmax K (List.mem_of_mem_erase hK)) hbudget hfail
  have hiD := hJ i hi (by omega)
  have hjD := hJ j hj (by omega)
  rw [hiD] at hlo
  rw [hjD] at jhi
  omega
lemma length_le_prefix_credit {N D : ℕ} (hD : 2 ≤ D) {G : SimpleGraph (Fin N)}
    (L : List (Finset (Fin N))) (hcomp : ∀ K ∈ L, OddDegDComp G D K) :
    L.length ≤ prefixCredit G D L := by
  induction L with
  | nil => exact le_rfl
  | cons K L ih =>
    have hK := (hcomp K (List.mem_cons_self ..)).hb_le
    have htail := ih (fun J hJ => hcomp J (List.mem_cons_of_mem K hJ))
    change L.length + 1 ≤ (D - bdryDef G D K) / 2 + prefixCredit G D L
    omega
theorem gap3_single_low_layer_close {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW : 1 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hE : D * layerW (shiftFam n m d S 0) (D+1) ≤ 2 * prefixCredit G D Ks)
    (hsize : 3 ≤ layerW (shiftFam n m d S 0) (D+1) ∨ 4 ≤ Ks.length)
    (hJ : (Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h <
        (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card) = {D}) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let W := layerW (shiftFam n m d S 0) (D+1)
  change D * W ≤ 2 * prefixCredit G D Ks at hE
  change 3 ≤ W ∨ 4 ≤ Ks.length at hsize
  have hlen : W ≤ Ks.length := Nat.le_of_mul_le_mul_left (hE.trans
    (two_mul_econst_le_D_mul_len G D Ks)) (by omega : 0 < D)
  have hlen3 : 3 ≤ Ks.length := by omega
  obtain ⟨A, hA, hAmax⟩ := exists_max_mem Ks (by intro he; subst Ks; simp only [List.length_nil] at hlen3; omega)
    (fun K => K.card / 2)
  let L := Ks.erase A
  have hpA := List.perm_cons_erase hA
  have hlenA : Ks.length = L.length + 1 := hpA.length_eq
  obtain ⟨B, hB, hBmax⟩ := exists_max_mem L (by intro he; rw [he] at hlenA; simp only [List.length_nil] at hlenA; omega)
    (fun K => K.card / 2)
  let R := L.erase B
  have hpB := List.perm_cons_erase hB
  have hlenB : L.length = R.length + 1 := hpB.length_eq
  have hbudget : W ≤ prefixCredit G D R := by
    by_cases h3 : 3 ≤ W
    · have heA : prefixCredit G D Ks = (D - bdryDef G D A) / 2 + prefixCredit G D L :=
        (hpA.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
      have heB : prefixCredit G D L = (D - bdryDef G D B) / 2 + prefixCredit G D R :=
        (hpB.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
      have hmul : D * (W - 2) + 2 * D = D * W := by
        rw [mul_comm 2 D, ← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hfive := Nat.mul_le_mul_right (W - 2) hD
      omega
    · have heR := length_le_prefix_credit (by omega : 2 ≤ D) R
          (fun K hK => hcomp K (List.mem_of_mem_erase (List.mem_of_mem_erase hK)))
      omega
  have hw : Ks.map (fun K => (K.card - 1) / 2) = Ks.map (fun K => K.card / 2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K hK); omega
  rw [hw] at hJ
  apply gap3_close_of_two_erased_prefixes (by omega) hn hm hS hG hell hIH hnd hdisj hcomp heX
    hA hAmax hB hBmax hW hbudget
  intro h hh hl
  exact Finset.mem_singleton.mp (hJ ▸ Finset.mem_filter.mpr ⟨hh, hl⟩)
theorem gap3_count_low_layers_sublist {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW : 1 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hfail : ¬ targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard)
    {P : List (Finset (Fin N))} (hP : P.Sublist Ks) (t : ℕ)
    (hcost : layerW (shiftFam n m d S 0) (D+1) + t ≤ P.length ∨
      2 * layerW (shiftFam n m d S 0) (D+1) + D * t ≤ 2 * prefixCredit G D P) :
    t ≤ ((Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h <
      (P.map (fun K => (K.card - 1) / 2)).sum + X.card)).card := by
  let W := layerW (shiftFam n m d S 0) (D+1)
  let low (s : ℕ) := (Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h < s)
  have step (k) (L : List (Finset (Fin N))) (hsub : L.Sublist Ks)
      (hc : W + k ≤ L.length ∨ 2 * W + D * k ≤ 2 * prefixCredit G D L) :
      k ≤ (low (prefixMass L + X.card)).card := by
    induction k generalizing L with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hL : L ≠ [] := by
        intro he
        simp only [he, List.length_nil, prefixCredit, List.map_nil, List.sum_nil, Nat.mul_zero,
          Nat.mul_succ] at hc
        change 1 ≤ W at hW
        omega
      obtain ⟨A, hA, hmax⟩ := exists_max_mem L hL (fun K => K.card / 2)
      let R := L.erase A
      have hperm := List.perm_cons_erase hA
      have hrlen : L.length = R.length + 1 := hperm.length_eq
      have hmass : prefixMass L = A.card / 2 + prefixMass R :=
        (hperm.map (fun K => K.card / 2)).sum_eq
      have hcredit : prefixCredit G D L = (D - bdryDef G D A) / 2 + prefixCredit G D R :=
        (hperm.map (fun K => (D - bdryDef G D K) / 2)).sum_eq
      have hRsub : R.Sublist Ks := (List.erase_sublist ..).trans hsub
      have hcR : W + k ≤ R.length ∨ 2 * W + D * k ≤ 2 * prefixCredit G D R := by
        rcases hc with hl | he
        · exact Or.inl (by omega)
        · rw [Nat.mul_succ] at he
          exact Or.inr (by omega)
      have hrec := ih R hRsub hcR
      have hRbudget : W ≤ prefixCredit G D R := by
        rcases hcR with hl | he
        · have := length_le_prefix_credit (by omega : 2 ≤ D) R (fun C hC => hcomp C (hRsub.subset hC))
          omega
        · omega
      have hR : R ≠ [] := by
        intro he
        simp only [he, prefixCredit, List.map_nil, List.sum_nil] at hRbudget
        change 1 ≤ W at hW
        omega
      obtain ⟨i, hi, hlow, hhigh⟩ := exists_layer_in_prefix_band (by omega) hn hm hS hG hell hIH
        (hnd.sublist hRsub) (hdisj.sublist hRsub) (fun _ h => hRsub.subset h) hcomp heX hR
        (fun C hC => hmax C (List.mem_of_mem_erase hC)) hRbudget hfail
      have hout : i ∉ low (prefixMass R + X.card) :=
        fun h => (Nat.not_lt_of_ge hlow.le) (Finset.mem_filter.mp h).2
      have hinc : insert i (low (prefixMass R + X.card)) ⊆ low (prefixMass L + X.card) := by
        intro j hj
        rcases Finset.mem_insert.mp hj with heq | hprev
        · subst j
          exact Finset.mem_filter.mpr ⟨hi, by omega⟩
        · obtain ⟨hjD, hjlt⟩ := Finset.mem_filter.mp hprev
          exact Finset.mem_filter.mpr ⟨hjD, by omega⟩
      have hnum := Finset.card_le_card hinc
      rw [Finset.card_insert_of_notMem hout] at hnum
      omega
  have hw : P.map (fun K => (K.card - 1) / 2) = P.map (fun K => K.card / 2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K (hP.subset hK)); omega
  rw [hw]
  exact step t P hP hcost
theorem gap3_count_low_layers {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW : 1 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hfail : ¬ targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard)
    (t : ℕ)
    (hcost : layerW (shiftFam n m d S 0) (D+1) + t ≤ Ks.length ∨
      2 * layerW (shiftFam n m d S 0) (D+1) + D * t ≤ 2 * prefixCredit G D Ks) :
    t ≤ ((Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h <
      (Ks.map (fun K => (K.card - 1) / 2)).sum + X.card)).card :=
  gap3_count_low_layers_sublist (by omega) hn hm hS hG hell hIH hnd hdisj hcomp heX hW hfail
    (List.Sublist.refl _) t hcost
theorem gap3_last_width_lt_erased {N D : ℕ} (hD : 5 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (hW : 1 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hfail : ¬ targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard)
    {A : Finset (Fin N)} (hA : A ∈ Ks)
    (hlen : layerW (shiftFam n m d S 0) (D+1) + 2 ≤ Ks.length) :
    layerW (shiftFam n m d S 0) D <
      ((Ks.erase A).map (fun K => (K.card - 1) / 2)).sum + X.card := by
  let L := Ks.erase A
  have hLlen : Ks.length = L.length + 1 := (List.perm_cons_erase hA).length_eq
  have hL : L ≠ [] := by intro h; rw [h] at hLlen; simp only [List.length_nil] at hLlen; omega
  obtain ⟨B,hB,hmax⟩ := exists_max_mem L hL (fun K => K.card / 2)
  let R := L.erase B
  have hperm := List.perm_cons_erase hB
  have hRlen : L.length = R.length + 1 := hperm.length_eq
  have hmass : prefixMass L = B.card / 2 + prefixMass R := (hperm.map (fun K => K.card / 2)).sum_eq
  have hR : R ≠ [] := by intro h; rw [h] at hRlen; simp only [List.length_nil] at hRlen; omega
  have hLsub : L.Sublist Ks := List.erase_sublist ..
  have hRsub : R.Sublist Ks := (List.erase_sublist ..).trans hLsub
  have hpay := length_le_prefix_credit (by omega : 2 ≤ D) R (fun C hC => hcomp C (hRsub.subset hC))
  obtain ⟨i, hi, _, hhi⟩ := exists_layer_in_prefix_band (by omega) hn hm hS hG hell hIH
    (hnd.sublist hRsub) (hdisj.sublist hRsub) (fun _ h => hRsub.subset h) hcomp heX hR
    (fun C hC => hmax C (List.mem_of_mem_erase hC))
    (show layerW (shiftFam n m d S 0) (D+1) ≤ prefixCredit G D R by omega) hfail
  have hwidth := layerW_antitone_h (shiftFam n m d S 0) (mem_Icc.mp hi).2
  have hw : L.map (fun K => (K.card - 1) / 2) = L.map (fun K => K.card / 2) :=
    List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hcomp K (hLsub.subset hK)); omega
  change layerW _ D < (L.map _).sum + X.card
  rw [hw]
  change layerW _ D < prefixMass L + X.card
  omega
def ExtractionTrapBudget {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (n m : List ℕ)
    (d : ℕ) (S : Finset ℕ) (Ks : List (Finset (Fin N))) (X : Finset (Fin N)) : Prop :=
  let F := shiftFam n m d S 0
  let W := layerW F (D+1)
  let Δ := (Ks.map (fun K => (K.card-1)/2)).sum+X.card
  let post := layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet Ks X)) 0)
  let T := (Icc 1 D).filter (fun h => Δ+post h < layerW F h)
  let s := min T.card (D/2)
  W+s+1 ≤ Ks.length ∨ 2*W+D*(s+1) ≤ 2*prefixCredit G D Ks
def extractionPays {N : ℕ} (G : SimpleGraph (Fin N)) (D : ℕ) (n m : List ℕ) (d : ℕ)
    (S : Finset ℕ) (X : Finset (Fin N)) (P : List (Finset (Fin N))) : Prop :=
  let Δ := prefixMass P+X.card
  targetLFam (shiftFam n m d S 0) ≤ D*Δ+prefixCredit G D P+
    targetLFam (shiftFam n m (d+Δ) (finsetAdd S (achievableSet P X)) 0)
private theorem prefix_traps_outnumber_low {N D : ℕ} {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {P : List (Finset (Fin N))} (hnd : P.Nodup) {X : Finset (Fin N)}
    (pay : layerW (shiftFam n m d S 0) (D+1) ≤ prefixCredit G D P)
    (fail : ¬ extractionPays G D n m d S X P)
    {w lo : ℕ} (hmax : ∀ K ∈ P, K.card/2 ≤ w) (hlo : lo+w ≤ prefixMass P+X.card) :
    let F := shiftFam n m d S 0
    let Δ := prefixMass P+X.card
    let post := layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet P X)) 0)
    let T := (Icc 1 D).filter (fun h => Δ+post h < layerW F h)
    ((Icc 1 D).filter (fun h => layerW F h < lo)).card < T.card ∧
      ∀ h ∈ T, layerW F h < Δ+w := by
  classical
  let F := shiftFam n m d S 0
  let Δ := prefixMass P+X.card
  let J := (Icc 1 D).filter (fun h => layerW F h < lo)
  let post := layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet P X)) 0)
  let T := (Icc 1 D).filter (fun h => Δ+post h < layerW F h)
  change lo+w ≤ Δ at hlo
  change J.card < T.card ∧ ∀ h ∈ T, layerW F h < Δ+w
  have narrow (h : ℕ) (ht : h ∈ T) : layerW F h < Δ+w := by
    obtain ⟨hh,trap⟩ := mem_filter.mp ht
    by_contra! wide
    have hwide : Δ+(w-1) < layerW F h := by omega
    obtain ⟨C,hC,hbad⟩ := component_weight_of_trapped_layer hn hm hS P hnd X
      (mem_Icc.mp hh).1 hwide trap
    have := hmax C hC
    omega
  refine ⟨?_, narrow⟩
  by_contra! hle
  apply fail
  have row (h : ℕ) (hh : h ∈ Icc 1 D) :
      layerW F h + (if h ∈ J then w else 0) ≤
        (Δ+post h) + (if h ∈ T then w else 0) := by
    by_cases lowrow : h ∈ J
    · have hl := (mem_filter.mp lowrow).2
      simp only [if_pos lowrow]
      omega
    simp only [if_neg lowrow, add_zero]
    by_cases hr : h ∈ T
    · have hl := narrow h hr
      simp only [if_pos hr]
      omega
    · have hn : layerW F h ≤ Δ+post h := by
        by_contra! ht
        exact hr (mem_filter.mpr ⟨hh,ht⟩)
      simpa only [if_neg hr,add_zero] using hn
  have tally (U : Finset ℕ) (hu : U ⊆ Icc 1 D) :
      (∑ h ∈ Icc 1 D, if h ∈ U then w else 0) = U.card*w := by
    rw [←sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hu, sum_const, smul_eq_mul]
  have total := Finset.sum_le_sum row
  rw [sum_add_distrib, sum_add_distrib, tally _ (filter_subset ..), tally _ (filter_subset ..)] at total
  change (∑ h ∈ Icc 1 D, layerW F h) + J.card*w ≤
    (∑ h ∈ Icc 1 D, (Δ+post h)) + T.card*w at total
  have matched := Nat.mul_le_mul_right w hle
  have drop : (∑ h ∈ Icc 1 D, layerW F h) ≤ ∑ h ∈ Icc 1 D, (Δ+post h) := by omega
  rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul] at drop
  have pre := targetLFam_eq_sum_layerW_D (isValidFam_shiftFam hn hm d S 0) hell
  rw [sum_Icc_succ_top (by omega)] at pre
  change targetLFam F = (∑ h ∈ Icc 1 D,layerW F h)+layerW F (D+1) at pre
  have saved := sum_layerW_Icc_le_targetLFam_l3
    (isValidFam_shiftFam hn hm (d+Δ) (finsetAdd S (achievableSet P X)) 0) D
  change (∑ h ∈ Icc 1 D,post h) ≤ _ at saved
  change layerW F (D+1) ≤ prefixCredit G D P at pay
  change targetLFam F ≤ D*Δ+prefixCredit G D P+
    targetLFam (shiftFam n m (d+Δ) (finsetAdd S (achievableSet P X)) 0)
  omega
theorem extraction_close_of_trap_budget {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (hIH : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hd : Ks.Pairwise Disjoint)
    (hc : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (heK : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card-1)/2)).sum +
      prefixCredit G D Ks + (delIntEdgesList G Ks).edgeSet.ncard)
    (hWpos : 1 ≤ layerW (shiftFam n m d S 0) (D+1))
    (hpay : layerW (shiftFam n m d S 0) (D+1) ≤ prefixCredit G D Ks)
    (hbudget : ExtractionTrapBudget G D n m d S Ks X) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  let F := shiftFam n m d S 0
  let W := layerW F (D+1)
  let Δ := (Ks.map (fun K => (K.card-1)/2)).sum+X.card
  let post := layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet Ks X)) 0)
  let T := (Icc 1 D).filter (fun h => Δ+post h < layerW F h)
  let s := min T.card (D/2)
  change W+s+1 ≤ Ks.length ∨ 2*W+D*(s+1) ≤ 2*prefixCredit G D Ks at hbudget
  change 1 ≤ W at hWpos
  change W ≤ _ at hpay
  change targetLFam F ≤ _
  by_contra fail
  have hne : Ks ≠ [] := by intro he; simp [prefixCredit,he] at hpay; omega
  obtain ⟨A,hA,hmax⟩ := exists_max_mem Ks hne (fun K => K.card/2)
  let w := A.card/2
  let L := Ks.erase A
  have hl : Ks.length = L.length+1 := (List.perm_cons_erase hA).length_eq
  have he : prefixCredit G D Ks = (D-bdryDef G D A)/2 + prefixCredit G D L :=
    ((List.perm_cons_erase hA).map (fun K => (D-bdryDef G D K)/2)).sum_eq
  have hcost : W+s ≤ L.length ∨ 2*W+D*s ≤ 2*prefixCredit G D L := by
    rcases hbudget with hb | hb
    · exact Or.inl (by omega)
    · rw [Nat.mul_succ] at hb
      exact Or.inr (by omega)
  let base := (L.map (fun K => (K.card-1)/2)).sum+X.card
  let J := (Icc 1 D).filter (fun h => layerW F h < base)
  have hJ : s ≤ J.card := gap3_count_low_layers_sublist hD hn hm hS hG hell hIH hnd hd hc heX
    hWpos fail (List.erase_sublist ..) s hcost
  have hmass := ((List.perm_cons_erase hA).map (fun K => (K.card-1)/2)).sum_eq
  have hodd := oddDegDComp_card_eq (hc A hA)
  have hwA : (A.card-1)/2 = w := by dsimp only [w]; omega
  have hΔ : Δ = base+w := by
    simp only [List.map_cons, List.sum_cons, hwA] at hmass
    dsimp only [Δ, base,L]; omega
  have hdis : Disjoint T J := Finset.disjoint_left.mpr fun h ht hj => by
    have ht' := (mem_filter.mp ht).2
    have hj' := (mem_filter.mp hj).2
    omega
  have hsub : L.Sublist Ks := List.erase_sublist ..
  have hEL : W ≤ prefixCredit G D L := by
    rcases hcost with h | h
    · have hlen := length_le_prefix_credit (by omega : 2 ≤ D) L (fun K hK => hc K (hsub.subset hK))
      omega
    · omega
  have hLne : L ≠ [] := by intro h; simp [h, prefixCredit] at hEL; omega
  obtain ⟨i,hi,hlo,hhi⟩ := exists_layer_in_prefix_band hD hn hm hS hG hell hIH
    (hnd.sublist hsub) (hd.sublist hsub) (fun K hK => hsub.subset hK) hc heX hLne
    (fun K hK => hmax K (hsub.subset hK)) hEL fail
  have hmL : prefixMass L + X.card = base := by
    dsimp only [prefixMass, base]
    congr 2
    exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (hc K (hsub.subset hK)); omega
  rw [hmL] at hlo hhi
  change layerW F i < base + w at hhi
  change base < layerW F i at hlo
  have hio : i ∉ T ∪ J := by
    intro h
    rcases mem_union.mp h with ht | hj
    · have := (mem_filter.mp ht).2; omega
    · have := (mem_filter.mp hj).2; omega
  have hnTJ : T.card + J.card + 1 ≤ D := by
    have hTJ : T ∪ J ⊆ Icc 1 D := Finset.union_subset (filter_subset ..) (filter_subset ..)
    have h := card_le_card (Finset.insert_subset hi hTJ)
    simpa [card_insert_of_notMem hio,card_union_of_disjoint hdis,Nat.card_Icc] using h
  have hmatch : T.card ≤ J.card := by
    dsimp only [s] at hJ
    omega
  have hmassEq : prefixMass Ks+X.card = Δ := by
    dsimp [prefixMass,Δ]
    congr 2
    exact List.map_congr_left fun K hk => by have := oddDegDComp_card_eq (hc K hk); omega
  have unpaid : ¬ extractionPays G D n m d S X Ks := by
    intro pays
    apply fail
    have positive : 1 ≤ Δ := by dsimp only [w] at hwA hΔ; omega
    have ltF := targetLFam_shiftFam_extract_lt hD hn hm hS hell hnd hc positive
    let F' := shiftFam n m (d+Δ) (finsetAdd S (achievableSet Ks X)) 0
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    have arr : ArrowsFam H F' := by
      have := arrowsFam_shiftFam_of_oddDegD_extract hn hm hS hG Ks hnd hd X
      change ArrowsFam H (shiftFam n m (d+(prefixMass Ks+X.card)) _ 0) at this
      rwa [hmassEq] at this
    have bounded (z) (hz : z ∈ finsetAdd S (achievableSet Ks X)) : z ≤ d+Δ := by
      obtain ⟨i,hi,j,hj,rfl⟩ := mem_finsetAdd_iff.mp hz
      have bj : j ≤ prefixMass Ks+X.card := achievableSet_le_delta hnd hj
      rw [hmassEq] at bj
      exact Nat.add_le_add (hS i hi) bj
    have edge : targetLFam F' ≤ H.edgeSet.ncard := hIH le_rfl hn hm bounded arr ltF
    have sumEdge : D*Δ + prefixCredit G D Ks + H.edgeSet.ncard ≤ G.edgeSet.ncard := by
      dsimp only [Δ,H]; rw [Nat.mul_add,heK]; omega
    unfold extractionPays at pays
    rw [hmassEq] at pays
    change targetLFam F ≤ D*Δ+prefixCredit G D Ks+targetLFam F' at pays
    omega
  have hb := (prefix_traps_outnumber_low hn hm hS hell hnd hpay unpaid hmax
    (lo := base) (by rw [hmassEq]; omega)).1
  rw [hmassEq] at hb
  exact (Nat.not_lt_of_ge hmatch) hb
theorem exists_paying_sublist_of_fibonacci_budget {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup)
    (hc : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (pos : 1 ≤ layerW (shiftFam n m d S 0) (D+1)) (t : ℕ) (depth : D+1 < Nat.fib (t+3))
    (budget : layerW (shiftFam n m d S 0) (D+1)+t ≤ Ks.length ∨
      layerW (shiftFam n m d S 0) (D+1)+t*(D/2) ≤ prefixCredit G D Ks) :
    ∃ P, P.Sublist Ks ∧ P ≠ [] ∧ extractionPays G D n m d S X P := by
  classical
  by_contra fail
  let W := layerW (shiftFam n m d S 0) (D+1)
  let count (s : ℕ) := ((Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h < s)).card
  change 1 ≤ W at pos
  have step (j : ℕ) (P : List (Finset (Fin N))) (hP : P.Sublist Ks)
      (hb : W+j ≤ P.length ∨ W+j*(D/2) ≤ prefixCredit G D P)
      (z : ℕ) (hz : ∀ K ∈ P, prefixMass P+X.card+K.card/2 ≤ z) :
      Nat.fib (j+2) ≤ count (prefixMass P+X.card)+1 ∧ Nat.fib (j+3) ≤ count z+1 := by
    induction j using Nat.strong_induction_on generalizing P z with
    | ind j rec =>
      have pay : W ≤ prefixCredit G D P := by
        have := length_le_prefix_credit (by omega : 2 ≤ D) P (fun K hK => hc K (hP.subset hK))
        omega
      have hne : P ≠ [] := by intro h; simp [prefixCredit,h] at pay; omega
      obtain ⟨A,hA,hmax⟩ := exists_max_mem P hne (fun K => K.card/2)
      let R := P.erase A
      have perm := List.perm_cons_erase hA
      have mass : prefixMass P = A.card/2 + prefixMass R := (perm.map (fun K => K.card/2)).sum_eq
      let Δ := prefixMass P+X.card
      let post := layerW (shiftFam n m (d+Δ) (finsetAdd S (achievableSet P X)) 0)
      let low (s : ℕ) := (Icc 1 D).filter (fun h => layerW (shiftFam n m d S 0) h < s)
      let T := (Icc 1 D).filter (fun h => Δ+post h < layerW (shiftFam n m d S 0) h)
      obtain ⟨more,narrow⟩ := prefix_traps_outnumber_low hn hm hS hell (hnd.sublist hP) pay
        (fun pays => fail ⟨P,hP,hne,pays⟩) hmax (lo := prefixMass R+X.card) (by omega)
      change count (prefixMass R+X.card) < T.card at more
      have dis : Disjoint (low Δ) T := Finset.disjoint_left.mpr fun h hl ht => by
        have := (mem_filter.mp hl).2; have := (mem_filter.mp ht).2; omega
      have sub : low Δ ∪ T ⊆ low z := by
        intro h hh
        have upper := hz A hA
        change Δ+A.card/2 ≤ z at upper
        rcases mem_union.mp hh with hl | ht
        · obtain ⟨hh,hl⟩ := mem_filter.mp hl
          exact mem_filter.mpr ⟨hh,by omega⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp ht).1,(narrow h ht).trans_le upper⟩
      have growth := card_le_card sub
      rw [card_union_of_disjoint dis] at growth
      change count (prefixMass P+X.card)+T.card ≤ count z at growth
      cases j with
      | zero =>
        exact ⟨by simp, by change 2 ≤ count z+1; omega⟩
      | succ j =>
        have len : P.length = R.length+1 := perm.length_eq
        have credit : prefixCredit G D P = (D-bdryDef G D A)/2 + prefixCredit G D R :=
          (perm.map (fun K => (D-bdryDef G D K)/2)).sum_eq
        have cost : (D-bdryDef G D A)/2 ≤ D/2 := by omega
        have hbR : W+j ≤ R.length ∨ W+j*(D/2) ≤ prefixCredit G D R := by
          rw [Nat.succ_mul] at hb
          omega
        obtain ⟨a,b⟩ := rec j (by omega) R ((List.erase_sublist ..).trans hP) hbR (prefixMass P+X.card)
          (fun K hK => by have := hmax K (List.mem_of_mem_erase hK); omega)
        refine ⟨b, ?_⟩
        have fib := Nat.fib_add_two (n := j+2)
        change Nat.fib (j+2+2) = Nat.fib (j+2) + Nat.fib (j+3) at fib
        change Nat.fib (j+2+2) ≤ count z+1
        omega
  obtain ⟨_,bound⟩ := step t Ks (List.Sublist.refl _) budget (2*prefixMass Ks+X.card)
    (fun K hK => by
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun K : Finset (Fin N) => K.card/2) hK)
      change K.card/2 ≤ prefixMass Ks at this
      omega)
  have cap (z : ℕ) : count z ≤ D := by
    have h := card_le_card (filter_subset (fun h => layerW (shiftFam n m d S 0) h < z) (Icc 1 D))
    simpa [count,Nat.card_Icc] using h
  have := cap (2*prefixMass Ks+X.card)
  omega
theorem extraction_close_of_fibonacci_budget {N D : ℕ} (hD : 3 ≤ D) {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    (hell : ellFam (shiftFam n m d S 0) 2 = D + 1)
    (ih : IH_shift_k0 (targetLFam (shiftFam n m d S 0)))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hd : Ks.Pairwise Disjoint)
    (hc : ∀ K ∈ Ks, OddDegDComp G D K) {X : Finset (Fin N)}
    (heX : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
      (delIntEdgesList G Ks).edgeSet.ncard)
    (pos : 1 ≤ layerW (shiftFam n m d S 0) (D+1)) (t : ℕ) (depth : D+1 < Nat.fib (t+3))
    (budget : layerW (shiftFam n m d S 0) (D+1)+t ≤ Ks.length ∨
      layerW (shiftFam n m d S 0) (D+1)+t*(D/2) ≤ prefixCredit G D Ks) :
    targetLFam (shiftFam n m d S 0) ≤ G.edgeSet.ncard := by
  obtain ⟨P,sub,ne,paid⟩ := exists_paying_sublist_of_fibonacci_budget hD hn hm hS hell hnd hc
    (X := X) pos t depth budget
  have comp (K) (hK : K ∈ P) := hc K (sub.subset hK)
  have mass : (P.map (fun K => (K.card-1)/2)).sum = prefixMass P := by
    congr 1
    exact List.map_congr_left fun K hK => by have := oddDegDComp_card_eq (comp K hK); omega
  have hK := List.head_mem ne
  have big := (comp _ hK).hge
  have w := List.le_sum_of_mem (List.mem_map_of_mem (f := fun K : Finset (Fin N) => K.card/2) hK)
  apply selective_drop_IH_close_of_target hn hm hS hG ih (hnd.sublist sub) (hd.sublist sub)
    (fun _ hk => sub.subset hk) hc heX
  · rwa [mass]
  · exact targetLFam_shiftFam_extract_lt hD hn hm hS hell (hnd.sublist sub) comp (by
      rw [mass]; change 1 ≤ (P.map (fun K => K.card/2)).sum+X.card; omega)
end Erdos561
end Mod326
