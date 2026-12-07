import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M09
import Conjectures.Erdos.P561.M10
import Conjectures.Erdos.P561.M15
import Conjectures.Erdos.P561.M24
import Conjectures.Erdos.P561.M25
import Conjectures.Erdos.P561.M26
import Conjectures.Erdos.P561.M28
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod145
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma fitBdry_U_bound_b'_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hs_pos : 1 ≤ (a.drop w.W₁).length)
    (hfitA : excessSum (a.drop w.W₁) + 2 * (a.drop w.W₁).length ≤ w.K_star.card)
    {h : ℕ} (hh2 : 2 ≤ h) :
    countGe (b.drop (w.W₂ + ctx.X.card)) h ≤
      (2 * (w.w_star + 1 - (a.drop w.W₁).length) - excessSum (a.drop w.W₁)) +
      tauAB ctx.H 0 (h - 1) := by
  have hKcard := w.hK_card
  have ha_val : IsValidSeq a := (ctx.hF_val (a, b) hmem).1
  have hb_val : IsValidSeq b := (ctx.hF_val (a, b) hmem).2
  have hArr : Arrows ctx.G (starForestL a) (starForestL b) := ctx.hG (a, b) hmem
  have hiso := iso_tau_bound ha_val hb_val hArr w.hK w.hKs₁ (X := ctx.X) hh2 hs_pos hfitA
  change countGe (b.drop (w.W₂ + ctx.X.card)) h ≤
    (w.K_star.card + 1 - (excessSum (a.drop w.W₁) + 2 * (a.drop w.W₁).length)) +
    tauAB ctx.H 0 (h - 1) at hiso
  omega
lemma fitBdry_k0_bothFit_Ma_WD_small_cap_X {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a₁ b₁ : List ℕ} (hmem₁ : (a₁, b₁) ∈ ctx.F)
    (ha₁_gt : w.W₁ < a₁.length) (ha₁_le : a₁.length ≤ w.W₁ + ctx.X.card) :
    a₁.length + countGe b₁ ctx.D - 1 ≤
      w.W₁ + (w.K_star.card + w.b_star) / (ctx.D + 1) +
        (∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)) +
        ctx.X.card := by
  have hD5 := ctx.hD5
  have hNpos : 0 < ctx.N := by
    have := w.hK_card; have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
    omega
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  set cap_s := (w.K_star.card + w.b_star) / (ctx.D + 1)
  set capK2 := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)
  set r_X := a₁.length - 1 - w.W₁
  obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq (s := ctx.X) (n := r_X) (by omega)
  let R := componentCoverEdges ctx.G w.Ks₁ X_R
  have hs1_pos : 1 ≤ (a₁.drop w.W₁).length := by rw [List.length_drop]; omega
  obtain ⟨cB⟩ := fitBdry_red_vc_gives_blue_ab w hmem₁ hs1_pos (R := R) (fun _ _ h => h.1)
    (by rw [List.length_drop, hXR_card]; omega) (fun _ _ ⟨_, h⟩ => h)
  let BigB := Finset.univ.filter (fun i : Fin b₁.length => ctx.D ≤ b₁[i])
  let J_X := BigB.filter (fun i => ∃ j : Fin (b₁[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ X_R)
  let J_K := fun K : Finset (Fin ctx.N) => BigB.filter (fun i => cB ⟨i, 0⟩ ∈ K)
  have hJX : J_X.card ≤ ctx.X.card - r_X := by
    have h1 := card_stars_hitting_set_le_fb hNpos cB J_X (ctx.X \ X_R) (fun _ hi => (Finset.mem_filter.mp hi).2)
    rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card] at h1; exact h1
  have hJK_cap : ∀ K ∈ ctx.Ks, (J_K K).card ≤ (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) := fun K hK =>
    (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [mul_comm]
      exact card_D_stars_centered_in_K_le_mb sdiff_le cB hK (J_K K)
        (fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
        (fun i hi => (Finset.mem_filter.mp hi).2))
  have hBig_sub : BigB ⊆ J_X ∪ (J_K w.K_star ∪ Ks₂.biUnion J_K) := by
    intro i hi
    by_cases hhitX : ∃ j : Fin (b₁[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ X_R
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hhitX⟩)
    · refine Finset.mem_union_right _ ?_
      obtain ⟨K, hKm, h0K, _⟩ := blue_D_star_center_mem (Ks_R := w.Ks₁) (U_R := X_R) (R := R)
        (fun K hK _ _ hG hu hv => ⟨hG, Or.inl ⟨K, hK, hu, hv⟩⟩)
        (fun _ _ hG hU => ⟨hG, Or.inr hU⟩) cB i (Finset.mem_filter.mp hi).2 hhitX
      rcases Finset.mem_sdiff.mp hKm with ⟨hK_all, hnotK1⟩
      by_cases hKs : K = w.K_star
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hKs ▸ h0K⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKs, hK_all⟩, hnotK1⟩,
           Finset.mem_filter.mpr ⟨hi, h0K⟩⟩)
  have hKs2_le : (Ks₂.biUnion J_K).card ≤ capK2 :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K hK =>
      hJK_cap K (List.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK).1).2)))
  have hKs_le : (J_K w.K_star).card ≤ cap_s := hJK_cap w.K_star w.hK
  have hBigB : countGe b₁ ctx.D = BigB.card := countGe_eq_card_filter_fin_mb b₁ ctx.D
  have h1 := Finset.card_le_card hBig_sub
  have h2 := Finset.card_union_le J_X (J_K w.K_star ∪ Ks₂.biUnion J_K)
  have h3 := Finset.card_union_le (J_K w.K_star) (Ks₂.biUnion J_K)
  have ha1_eq : a₁.length - 1 = w.W₁ + r_X := by omega
  omega
set_option maxHeartbeats 800000 in
theorem fitBdry_k0_bothFit_Ma_yD_zero_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (hX_s : ctx.X.card + 1 ≤ (a.drop w.W₁).length)
    (hfitA : excessSum (a.drop w.W₁) + 2 * (a.drop w.W₁).length ≤ w.K_star.card)
    (hMa : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - (a.drop w.W₁).length) ≤
        ctx.Δ + countGe (b.drop (w.W₂ + ctx.X.card)) h)
    (hMa_D : layerW ctx.F ctx.D +
      (w.W₂ + ctx.X.card + (w.w_star + 1 - (a.drop w.W₁).length)) ≤ ctx.Δ + countGe b ctx.D)
    (hyD0 : countGe (b.drop (w.W₂ + ctx.X.card)) ctx.D = 0)
    (hybD1 : 1 ≤ countGe b ctx.D) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hKb := ctx.hK_bounds w.hK
  have hDb_par := (ctx.hcomp w.K_star w.hK).hb_par
  have hb_val : IsValidSeq b := (ctx.hF_val (a, b) hmem).2
  set a' := a.drop w.W₁
  set b' := b.drop (w.W₂ + ctx.X.card)
  set s := a'.length
  set c := w.w_star + 1 - s
  set m := ctx.D / 2
  have hs_pos : 1 ≤ s := by omega
  have hs_le : s ≤ w.w_star := by omega
  have hybD_le : countGe b ctx.D ≤ w.W₂ + ctx.X.card := by
    have h1 : countGe b' ctx.D = countGe b ctx.D - (w.W₂ + ctx.X.card) :=
      ns_countGe_drop_antitone hb_val.2.2 (w.W₂ + ctx.X.card) ctx.D
    omega
  set dD := w.W₂ + ctx.X.card - countGe b ctx.D
  have hWD_dD : layerW ctx.F ctx.D + c + dD ≤ ctx.Δ := by omega
  obtain ⟨Z, z, hH₀_deg, _, _, _, hpeel_eq, htau_all, hhit_le_z⟩ :=
    peel_deg_gt_1_layers_z2 (by omega) ctx.H ctx.hdegH
  have htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1) ≤ z h := fun h hh =>
    htau_all h hh 0 (h - 1) (by omega) (Or.inl rfl)
  have hW1_top := fitBdry_W1_le_add_Z_eH0 ctx Z
  by_cases hhi0 : countGe b' (m + 1) = 0
  · have hlo_sum : ∑ h ∈ Finset.Icc 2 m, layerW ctx.F h ≤
        (m - 1) * ctx.Δ + (m - 1) * c + ∑ h ∈ Finset.Icc 2 m, z h := by
      have hper : ∀ h ∈ Finset.Icc 2 m, layerW ctx.F h ≤ ctx.Δ + c + z h := fun h hh => by
        have hh_Icc : h ∈ Finset.Icc 2 (ctx.D - 1) :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩
        have h1' := hMa h hh_Icc
        have h2 := fitBdry_U_bound_b'_ab w hmem hs_pos hfitA (Finset.mem_Icc.mp hh).1
        have h3 := htau h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
        change countGe b' h ≤ (2 * c - excessSum a') + tauAB ctx.H 0 (h - 1) at h2
        omega
      have hs := Finset.sum_le_sum hper
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
      have hcard : m + 1 - 2 = m - 1 := by omega
      rw [hcard] at hs; exact hs
    have hhi_sum : ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), layerW ctx.F h + (ctx.D - 1 - m) * c ≤
        (ctx.D - 1 - m) * ctx.Δ := by
      have hper : ∀ h ∈ Finset.Icc (m + 1) (ctx.D - 1), layerW ctx.F h + c ≤ ctx.Δ := fun h hh => by
        have h1 := hMa h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
        have h0 : countGe b' h = 0 := by have := countGe_antitone_val b' (Finset.mem_Icc.mp hh).1; omega
        omega
      have hs := Finset.sum_le_sum hper
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
      have hcard : ctx.D - 1 + 1 - (m + 1) = ctx.D - 1 - m := by omega
      rw [hcard] at hs; exact hs
    have hmc : (m - 1) * c ≤ (ctx.D - 1 - m) * c := Nat.mul_le_mul_right c (by omega)
    have hsum_z_le : ∑ h ∈ Finset.Icc 2 m, z h ≤ ∑ h ∈ Finset.Icc 2 ctx.D, z h :=
      Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
    have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
        layerW ctx.F 1 + (∑ h ∈ Finset.Icc 2 m, layerW ctx.F h) +
        (∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), layerW ctx.F h) + layerW ctx.F ctx.D := by
      have hu1 : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hu2 : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hu3 : Finset.Icc 2 (ctx.D - 1) = Finset.Icc 2 m ∪ Finset.Icc (m + 1) (ctx.D - 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hd3 : Disjoint (Finset.Icc 2 m) (Finset.Icc (m + 1) (ctx.D - 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hu1, Finset.sum_insert (by simp), hu2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
          hu3, Finset.sum_union hd3]; omega
    have hDmul : ctx.Δ + (m - 1) * ctx.Δ + (ctx.D - 1 - m) * ctx.Δ + ctx.Δ = ctx.D * ctx.Δ := by
      calc ctx.Δ + (m - 1) * ctx.Δ + (ctx.D - 1 - m) * ctx.Δ + ctx.Δ
          = (1 + (m - 1) + (ctx.D - 1 - m) + 1) * ctx.Δ := by ring
        _ = ctx.D * ctx.Δ := by congr 1; omega
    have hneed := ctx.hneed
    have he_tot := ctx.he_tot
    change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
    change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
    omega
  · set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
    set W2 := w.W₂
    set nK2 := Ks₂.card
    set B2 := ∑ K ∈ Ks₂, bdryDef ctx.G ctx.D K
    set capK2 := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)
    have hKs₂_mem : ∀ K ∈ Ks₂, K ∈ ctx.Ks := fun K hK =>
      List.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK).1).2
    obtain ⟨_, hdeg4_s, hdef_s, _⟩ := fitBdry_K_deg_props ctx w.hK
    obtain ⟨U_star, hUstar_sub, hUstar_dom, hUstar_card⟩ :=
      exists_dom_set_deg5 ctx.G w.K_star w.b_star hdeg4_s hdef_s
    have hU_K2_ex : ∀ K ∈ Ks₂, ∃ U ⊆ K, (∀ x ∈ K, x ∈ U ∨ ∃ v ∈ U, ctx.G.Adj v x) ∧
        1000000 * U.card ≤ 417649 * K.card + 50421 * bdryDef ctx.G ctx.D K := fun K hK => by
      obtain ⟨_, hdeg4, hdef, _⟩ := fitBdry_K_deg_props ctx (hKs₂_mem K hK)
      exact exists_dom_set_deg5 ctx.G K (bdryDef ctx.G ctx.D K) hdeg4 hdef
    choose U_K2 hUK2_sub hUK2_dom hUK2_card using hU_K2_ex
    set UK2 := ∑ K ∈ Ks₂.attach, (U_K2 K.1 K.2).card
    have hsum_Kcard : ∑ K ∈ Ks₂, K.card = 2 * W2 + nK2 := by
      have hper : ∀ K ∈ Ks₂, K.card = 2 * (K.card / 2) + 1 := fun K hK => by
        rcases (ctx.hcomp K (hKs₂_mem K hK)).hodd with ⟨_, hm⟩; omega
      calc ∑ K ∈ Ks₂, K.card = ∑ K ∈ Ks₂, (2 * (K.card / 2) + 1) := Finset.sum_congr rfl hper
        _ = 2 * (∑ K ∈ Ks₂, K.card / 2) + Ks₂.card := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
    have hDnK2 : ctx.D * nK2 ≤ 2 * W2 := by
      calc ctx.D * nK2 = ∑ _ ∈ Ks₂, ctx.D := by simp [nK2, mul_comm]
        _ ≤ ∑ K ∈ Ks₂, 2 * (K.card / 2) := Finset.sum_le_sum (fun K hK => by
            have hb := ctx.hK_bounds (hKs₂_mem K hK); omega)
        _ = 2 * W2 := (Finset.mul_sum ..).symm
    have hB2 : B2 ≤ ((ctx.D - 1) / 3) * nK2 := by
      calc B2 = ∑ K ∈ Ks₂, bdryDef ctx.G ctx.D K := rfl
        _ ≤ ∑ _ ∈ Ks₂, ((ctx.D - 1) / 3) := Finset.sum_le_sum (fun K hK => by
            have hb := (ctx.hK_bounds (hKs₂_mem K hK)).1; omega)
        _ = ((ctx.D - 1) / 3) * nK2 := by simp [nK2, mul_comm]
    have hB2_6 : ctx.D = 6 → B2 = 0 := fun hD6 => by
      dsimp only [B2]; rw [Finset.sum_eq_zero]; intro K hK
      have hb := (ctx.hK_bounds (hKs₂_mem K hK)).1
      have hp := (ctx.hcomp K (hKs₂_mem K hK)).hb_par; omega
    have hnB : nK2 + B2 ≤ W2 := by
      calc nK2 + B2 = ∑ K ∈ Ks₂, (1 + bdryDef ctx.G ctx.D K) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ K ∈ Ks₂, K.card / 2 := Finset.sum_le_sum (fun K hK => by
              have hb := ctx.hK_bounds (hKs₂_mem K hK); omega)
    have hBonus : 1 + nK2 ≤ ctx.Bonus := by
      have hsub : insert w.K_star Ks₂ ⊆ ctx.Ks.toFinset := by
        intro K hK; rcases Finset.mem_insert.mp hK with rfl | hK2
        · exact List.mem_toFinset.mpr w.hK
        · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK2).1).2
      have hnot : w.K_star ∉ Ks₂ := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, List.toFinset_card_of_nodup ctx.hnd] at hc
      have := ctx.hBonus_ge; omega
    have hcapK2_le : capK2 ≤ W2 := Finset.sum_le_sum (fun K hK => by
      have hb := ctx.hK_bounds (hKs₂_mem K hK)
      rcases (ctx.hcomp K (hKs₂_mem K hK)).hodd with ⟨_, hm⟩
      exact Nat.div_le_of_le_mul (by
        have : 6 * (K.card / 2) ≤ (ctx.D + 1) * (K.card / 2) := Nat.mul_le_mul_right _ (by omega); omega))
    have hcapK2_D : (ctx.D + 1) * capK2 ≤ 2 * W2 + nK2 + B2 := by
      calc (ctx.D + 1) * capK2
          = ∑ K ∈ Ks₂, (ctx.D + 1) * ((K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)) := Finset.mul_sum ..
        _ ≤ ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) :=
            Finset.sum_le_sum (fun K _ => Nat.mul_div_le ..)
        _ = (∑ K ∈ Ks₂, K.card) + B2 := Finset.sum_add_distrib
        _ = 2 * W2 + nK2 + B2 := by rw [hsum_Kcard]
    have hUK2_all : 1000000 * UK2 ≤ 417649 * (2 * W2 + nK2) + 50421 * B2 := by
      calc 1000000 * UK2
          = ∑ K ∈ Ks₂.attach, 1000000 * (U_K2 K.1 K.2).card := Finset.mul_sum ..
        _ ≤ ∑ K ∈ Ks₂.attach, (417649 * K.1.card + 50421 * bdryDef ctx.G ctx.D K.1) :=
            Finset.sum_le_sum (fun K _ => hUK2_card K.1 K.2)
        _ = ∑ K ∈ Ks₂, (417649 * K.card + 50421 * bdryDef ctx.G ctx.D K) :=
            Finset.sum_attach Ks₂ (fun K => 417649 * K.card + 50421 * bdryDef ctx.G ctx.D K)
        _ = 417649 * (∑ K ∈ Ks₂, K.card) + 50421 * B2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 417649 * (2 * W2 + nK2) + 50421 * B2 := by rw [hsum_Kcard]
    have hUK2_5 : ctx.D = 5 → 61 * UK2 ≤ 10 * (4 * W2 + nK2 + 2 * (W2 - capK2)) := fun hD5eq => by
      have hper : ∀ K : {x // x ∈ Ks₂},
          61 * (U_K2 K.1 K.2).card ≤ 10 * (4 * (K.1.card / 2) + 1 +
            2 * (K.1.card / 2 - (K.1.card + bdryDef ctx.G ctx.D K.1) / 6)) := fun K => by
        have hb := ctx.hK_bounds (hKs₂_mem K.1 K.2)
        rcases (ctx.hcomp K.1 (hKs₂_mem K.1 K.2)).hodd with ⟨_, hm⟩
        have hcardK : K.1.card = 2 * (K.1.card / 2) + 1 := by omega
        have h1 := hUK2_card K.1 K.2; rw [hcardK] at h1
        have hres := fitBdry_K2_per_comp_D5 (by omega) (by omega) h1
        rwa [← hcardK] at hres
      have hsum1 := Finset.sum_le_sum (fun K (_ : K ∈ Ks₂.attach) => hper K)
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum1
      have hrhs : ∑ K ∈ Ks₂.attach, (4 * (K.1.card / 2) + 1 +
          2 * (K.1.card / 2 - (K.1.card + bdryDef ctx.G ctx.D K.1) / 6)) =
          4 * W2 + nK2 + 2 * (W2 - capK2) := by
        rw [Finset.sum_attach Ks₂ (fun K => 4 * (K.card / 2) + 1 +
          2 * (K.card / 2 - (K.card + bdryDef ctx.G ctx.D K) / 6))]
        have hle_sub : ∀ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / 6 ≤ K.card / 2 := fun K hK => by
          have hb := ctx.hK_bounds (hKs₂_mem K hK)
          rcases (ctx.hcomp K (hKs₂_mem K hK)).hodd with ⟨_, hm⟩; omega
        have hsub_sum : ∑ K ∈ Ks₂, (K.card / 2 - (K.card + bdryDef ctx.G ctx.D K) / 6) = W2 - capK2 := by
          have hadd : (∑ K ∈ Ks₂, (K.card / 2 - (K.card + bdryDef ctx.G ctx.D K) / 6)) +
              ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / 6 = W2 := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun K hK => Nat.sub_add_cancel (hle_sub K hK))
          have hcap5 : ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / 6 = capK2 := by
            dsimp only [capK2]; rw [hD5eq]
          omega
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_const, smul_eq_mul, mul_one, hsub_sum]
        rfl
      rw [hrhs] at hsum1; exact hsum1
    have hdom_fail : s ≤ U_star.card + UK2 + ctx.X.card := by
      by_contra hlt; push Not at hlt
      let U_all : Finset (Fin ctx.N) := U_star ∪ (Ks₂.attach.biUnion (fun K => U_K2 K.1 K.2)) ∪ ctx.X
      have hUall_card : U_all.card ≤ s - 1 :=
        le_trans (le_trans (Finset.card_union_le ..) (Nat.add_le_add_right
          (le_trans (Finset.card_union_le ..) (Nat.add_le_add_left Finset.card_biUnion_le _)) _))
          (by clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega)
      let R := componentCoverEdges ctx.G w.Ks₁ U_all
      obtain ⟨cB⟩ := fitBdry_red_vc_gives_blue_ab w hmem hs_pos (R := R) (fun _ _ h => h.1) hUall_card
        (fun _ _ ⟨_, h⟩ => h)
      have hBig : 0 < (Finset.univ.filter (fun i : Fin b.length => ctx.D ≤ b[i])).card := by
        rw [← countGe_eq_card_filter_fin_mb b ctx.D]; clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hBig
      have hDi : ctx.D ≤ b[i] := (Finset.mem_filter.mp hi).2
      have hnoX : ¬ ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ U_all := fun ⟨j, hj⟩ =>
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hj).1)
      obtain ⟨K, hKm, _, hnotdom⟩ := blue_D_star_center_mem (Ks_R := w.Ks₁) (U_R := U_all) (R := R)
        (fun K hK _ _ hG hu hv => ⟨hG, Or.inl ⟨K, hK, hu, hv⟩⟩)
        (fun _ _ hG hU => ⟨hG, Or.inr hU⟩) cB i hDi hnoX
      rcases Finset.mem_sdiff.mp hKm with ⟨hK_all, hnotK1⟩
      by_cases hKe : K = w.K_star
      · subst hKe; apply hnotdom; intro x hx
        rcases hUstar_dom x hx with h1 | ⟨v, hv, hadj⟩
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h1))
        · exact Or.inr ⟨v, Finset.mem_union_left _ (Finset.mem_union_left _ hv), hadj⟩
      · have hK2 : K ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, hK_all⟩, hnotK1⟩
        apply hnotdom; intro x hx
        rcases hUK2_dom K hK2 x hx with h1 | ⟨v, hv, hadj⟩
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨⟨K, hK2⟩, Finset.mem_attach .., h1⟩)))
        · exact Or.inr ⟨v, Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨⟨K, hK2⟩, Finset.mem_attach .., hv⟩)), hadj⟩
    have hdD_cap : s ≤ U_star.card ∨
        W2 + ctx.X.card ≤ dD + (ctx.X.card - min ctx.X.card (s - 1 - U_star.card)) + capK2 := by
      by_cases hUge : s ≤ U_star.card
      · exact Or.inl hUge
      · right; push Not at hUge
        have hNpos : 0 < ctx.N := by
          have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
          clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega
        set rX := min ctx.X.card (s - 1 - U_star.card)
        obtain ⟨X_R, hXR_sub, hXR_card⟩ := Finset.exists_subset_card_eq (s := ctx.X) (n := rX) (min_le_left ..)
        let U_R := U_star ∪ X_R
        have hUR_card : U_R.card ≤ s - 1 := le_trans (Finset.card_union_le ..)
          (by clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega)
        let R := componentCoverEdges ctx.G w.Ks₁ U_R
        obtain ⟨cB⟩ := fitBdry_red_vc_gives_blue_ab w hmem hs_pos (R := R) (fun _ _ h => h.1) hUR_card
          (fun _ _ ⟨_, h⟩ => h)
        let BigB := Finset.univ.filter (fun i : Fin b.length => ctx.D ≤ b[i])
        let J_X := BigB.filter (fun i => ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ X_R)
        let J_K2 := fun K : Finset (Fin ctx.N) => BigB.filter (fun i => cB ⟨i, 0⟩ ∈ K)
        have hJX : J_X.card ≤ ctx.X.card - rX := by
          have h1 := card_stars_hitting_set_le_fb hNpos cB J_X (ctx.X \ X_R) (fun i hi => (Finset.mem_filter.mp hi).2)
          rw [Finset.card_sdiff_of_subset hXR_sub, hXR_card] at h1; exact h1
        have hJK2 : ∀ K ∈ Ks₂, (J_K2 K).card ≤ (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) := fun K hK =>
          (Nat.le_div_iff_mul_le (by clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega)).mpr (by
            rw [mul_comm]
            exact card_D_stars_centered_in_K_le_mb sdiff_le cB (hKs₂_mem K hK) (J_K2 K)
              (fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
              (fun i hi => (Finset.mem_filter.mp hi).2))
        have hBig_sub : BigB ⊆ J_X ∪ Ks₂.biUnion J_K2 := by
          intro i hi
          by_cases hhitX : ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ X_R
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hhitX⟩)
          · refine Finset.mem_union_right _ ?_
            have hnoX : ¬ ∃ j : Fin (b[i] + 1), cB ⟨i, j⟩ ∈ ctx.X \ U_R := fun ⟨j, hj⟩ =>
              hhitX ⟨j, Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hj).1,
                fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_union_right _ h)⟩⟩
            obtain ⟨K, hKm, h0K, hnotdom⟩ := blue_D_star_center_mem (Ks_R := w.Ks₁) (U_R := U_R) (R := R)
              (fun K hK _ _ hG hu hv => ⟨hG, Or.inl ⟨K, hK, hu, hv⟩⟩)
              (fun _ _ hG hU => ⟨hG, Or.inr hU⟩) cB i (Finset.mem_filter.mp hi).2 hnoX
            rcases Finset.mem_sdiff.mp hKm with ⟨hK_all, hnotK1⟩
            have hKe : K ≠ w.K_star := fun heq => by
              subst heq; apply hnotdom; intro x hx
              rcases hUstar_dom x hx with h1 | ⟨v, hv, hadj⟩
              · exact Or.inl (Finset.mem_union_left _ h1)
              · exact Or.inr ⟨v, Finset.mem_union_left _ hv, hadj⟩
            exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, hK_all⟩, hnotK1⟩,
              Finset.mem_filter.mpr ⟨hi, h0K⟩⟩
        have hBig_card : countGe b ctx.D ≤ (ctx.X.card - rX) + capK2 := by
          rw [countGe_eq_card_filter_fin_mb]
          calc BigB.card ≤ (J_X ∪ Ks₂.biUnion J_K2).card := Finset.card_le_card hBig_sub
            _ ≤ J_X.card + (Ks₂.biUnion J_K2).card := Finset.card_union_le ..
            _ ≤ J_X.card + ∑ K ∈ Ks₂, (J_K2 K).card := Nat.add_le_add_left Finset.card_biUnion_le _
            _ ≤ (ctx.X.card - rX) + capK2 := Nat.add_le_add hJX (Finset.sum_le_sum hJK2)
        dsimp only [dD, rX]; clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega
    obtain ⟨Y_in, Y_H, hsplit, hYHz, hY_anti, hpack3⟩ :=
      fitBdry_deg2_pack_b_uncond_ab w hmem hX_s hs_le Z z hH₀_deg hhit_le_z
    change 3 * Y_in 2 + ∑ h ∈ Finset.Icc 3 ctx.D, Y_in h ≤
      (∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K)) + (w.w_star + 1 + c + ctx.X.card + w.b_star) at hpack3
    let S_pos := (Finset.Icc (m + 1) (ctx.D - 1)).filter (fun h => 1 ≤ countGe b' h)
    have hSpos_ne : S_pos.Nonempty := ⟨m + 1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩⟩
    set M := S_pos.max' hSpos_ne
    have hM_mem : M ∈ S_pos := Finset.max'_mem S_pos hSpos_ne
    have hM_lo : m + 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1).1
    have hM_hi : M ≤ ctx.D - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1).2
    have hb'M_pos : 1 ≤ countGe b' M := (Finset.mem_filter.mp hM_mem).2
    have hb'_zero_gt : ∀ h ∈ Finset.Icc (M + 1) (ctx.D - 1), countGe b' h = 0 := fun h hh => by
      by_contra hne
      have hle := Finset.le_max' S_pos h (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩, by omega⟩)
      have := (Finset.mem_Icc.mp hh).1; omega
    have hMa_b_2M : ∀ h ∈ Finset.Icc 2 M, layerW ctx.F h + (W2 + ctx.X.card + c) ≤ ctx.Δ + countGe b h := fun h hh => by
      have hh_Icc : h ∈ Finset.Icc 2 (ctx.D - 1) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, le_trans (Finset.mem_Icc.mp hh).2 hM_hi⟩
      have h1 := hMa h hh_Icc
      have hpos_h : 1 ≤ countGe b' h := le_trans hb'M_pos (countGe_antitone_val b' (Finset.mem_Icc.mp hh).2)
      have hdrop : countGe b' h = countGe b h - (W2 + ctx.X.card) :=
        ns_countGe_drop_antitone hb_val.2.2 (W2 + ctx.X.card) h
      clear hUstar_card hUK2_all hUK2_5 hUK2_card; omega
    obtain ⟨B_hi, hBhi, hmax_M⟩ := fitBdry_maxcut_b'_M_sum_ab w hmem hs_pos hs_le hM_lo hM_hi z htau
    change ∑ h ∈ Finset.Icc (m + 1) M, countGe b' h ≤
      (M - m) * c + B_hi + ∑ h ∈ Finset.Icc (m + 1) M, z h at hmax_M
    have hUstar_w : 1000000 * U_star.card ≤ 417649 * (2 * w.w_star + 1) + 50421 * w.b_star := by
      rw [← hKcard]; exact hUstar_card
    by_cases hM_eq : M = ctx.D - 1
    · have hMa_b_all : ∀ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h + (W2 + ctx.X.card + c) ≤ ctx.Δ + countGe b h := fun h hh => by
        by_cases hD : h = ctx.D
        · subst hD; exact hMa_D
        · exact hMa_b_2M h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1,
            by have := (Finset.mem_Icc.mp hh).2; omega⟩)
      rw [hM_eq] at hmax_M
      set S_lo_in := ∑ h ∈ Finset.Icc 2 m, Y_in h
      set S_hi_in := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), Y_in h
      set S_lo_H := ∑ h ∈ Finset.Icc 2 m, Y_H h
      set S_hi_H := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), Y_H h
      set Z_lo := (∑ h ∈ Finset.Icc 2 m, z h) + z ctx.D
      set Z_hi := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), z h
      set SumY := ∑ h ∈ Finset.Icc 2 ctx.D, countGe b h
      have hsplit_2D : ∀ f : ℕ → ℕ, ∑ h ∈ Finset.Icc 2 ctx.D, f h =
          (∑ h ∈ Finset.Icc 2 m, f h) + (∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), f h) + f ctx.D := by
        intro f
        have hu1 : Finset.Icc 2 ctx.D = Finset.Icc 2 m ∪ Finset.Icc (m + 1) ctx.D := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd1 : Disjoint (Finset.Icc 2 m) (Finset.Icc (m + 1) ctx.D) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        have hu2 : Finset.Icc (m + 1) ctx.D = insert ctx.D (Finset.Icc (m + 1) (ctx.D - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hu1, Finset.sum_union hd1, hu2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
      have hZ_sum : Z_lo + Z_hi = ∑ h ∈ Finset.Icc 2 ctx.D, z h := by rw [hsplit_2D z]; dsimp only [Z_lo, Z_hi]; omega
      have hSumY_eq : SumY = (S_lo_in + S_hi_in + Y_in ctx.D) + (S_lo_H + S_hi_H + Y_H ctx.D) := by
        have h1 : SumY = (∑ h ∈ Finset.Icc 2 ctx.D, Y_in h) + ∑ h ∈ Finset.Icc 2 ctx.D, Y_H h := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hsplit
        rw [h1, hsplit_2D Y_in, hsplit_2D Y_H]
      have hpack_w : (m + 1) * S_lo_in + (m - 1) * (S_hi_in + Y_in ctx.D) ≤
          (m - 1) * (2 * W2 + nK2 + B2 + w.w_star + 1 + c + ctx.X.card + w.b_star) := by
        have hanti := antitone_pack_weight_le hD5 Y_in hY_anti
        have hm1D : ∑ h ∈ Finset.Icc (m + 1) ctx.D, Y_in h = S_hi_in + Y_in ctx.D := by
          have hu : Finset.Icc (m + 1) ctx.D = insert ctx.D (Finset.Icc (m + 1) (ctx.D - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
        rw [hm1D] at hanti
        have hK2_sum : ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) = 2 * W2 + nK2 + B2 := by
          rw [Finset.sum_add_distrib, hsum_Kcard]
        rw [hK2_sum] at hpack3
        exact le_trans hanti (Nat.mul_le_mul_left _ (by clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega))
      have hShi_b : S_hi_in + S_hi_H ≤ (ctx.D - 1 - m) * (W2 + ctx.X.card) +
          ((ctx.D - 1 - m) * c + B_hi + Z_hi) := by
        have h1 : S_hi_in + S_hi_H = ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe b h := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun h hh => (hsplit h (Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩)).symm)
        have h2 : ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe b h ≤
            (ctx.D - 1 - m) * (W2 + ctx.X.card) + ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe b' h := by
          have hper : ∀ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe b h ≤ (W2 + ctx.X.card) + countGe b' h := fun h _ => by
            have := ns_countGe_drop_antitone hb_val.2.2 (W2 + ctx.X.card) h
            change countGe b' h = countGe b h - (W2 + ctx.X.card) at this
            clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega
          have hs := Finset.sum_le_sum hper
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : ctx.D - 1 + 1 - (m + 1) = ctx.D - 1 - m := by omega
          rw [hcard] at hs; exact hs
        rw [h1]; exact le_trans h2 (Nat.add_le_add_left hmax_M _)
      have hSlo_H_le : S_lo_H ≤ ∑ h ∈ Finset.Icc 2 m, z h :=
        Finset.sum_le_sum (fun h hh => hYHz h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      have hShi_H_le : S_hi_H ≤ Z_hi :=
        Finset.sum_le_sum (fun h hh => hYHz h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      have hYHD_le : Y_H ctx.D ≤ z ctx.D := hYHz ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hyD_split : Y_in ctx.D + Y_H ctx.D = W2 + ctx.X.card - dD := by
        have := (hsplit ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm
        dsimp only [dD]; clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega
      have hSumY_bound : (m + 1) * SumY ≤
          (m - 1) * (2 * W2 + nK2 + B2 + w.w_star + 1 + c + ctx.X.card + w.b_star) +
          2 * (ctx.D - m) * (W2 + ctx.X.card) +
          2 * ((ctx.D - 1 - m) * c + B_hi) - 2 * dD +
          (m + 1) * (Z_lo + Z_hi) := by
        have hstep1 : (m + 1) * (S_lo_in + S_hi_in + Y_in ctx.D) =
            ((m + 1) * S_lo_in + (m - 1) * (S_hi_in + Y_in ctx.D)) + 2 * S_hi_in + 2 * Y_in ctx.D := by
          zify [show 1 ≤ m by omega]; ring
        have hstep2 : 2 * S_hi_in + (m + 1) * S_hi_H ≤
            2 * ((ctx.D - 1 - m) * (W2 + ctx.X.card)) + 2 * ((ctx.D - 1 - m) * c + B_hi) + (m + 1) * Z_hi := by
          have hA : 2 * S_hi_in + (m + 1) * S_hi_H = 2 * (S_hi_in + S_hi_H) + (m - 1) * S_hi_H := by
            zify [show 1 ≤ m by omega]; ring
          have hB := Nat.mul_le_mul_left 2 hShi_b
          have hC : (m - 1) * S_hi_H ≤ (m - 1) * Z_hi := Nat.mul_le_mul_left _ hShi_H_le
          have hD : 2 * Z_hi + (m - 1) * Z_hi = (m + 1) * Z_hi := by zify [show 1 ≤ m by omega]; ring
          linarith
        have hstep3 : 2 * Y_in ctx.D + (m + 1) * Y_H ctx.D ≤
            2 * (W2 + ctx.X.card) - 2 * dD + (m + 1) * z ctx.D := by
          have hA : 2 * Y_in ctx.D + (m + 1) * Y_H ctx.D = 2 * (Y_in ctx.D + Y_H ctx.D) + (m - 1) * Y_H ctx.D := by
            zify [show 1 ≤ m by omega]; ring
          have hB : (m - 1) * Y_H ctx.D ≤ (m + 1) * z ctx.D :=
            le_trans (Nat.mul_le_mul_left _ hYHD_le) (Nat.mul_le_mul_right _ (by omega))
          clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega
        have hstep4 : (m + 1) * S_lo_H ≤ (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) :=
          Nat.mul_le_mul_left _ hSlo_H_le
        have hDm : 2 * ((ctx.D - 1 - m) * (W2 + ctx.X.card)) + 2 * (W2 + ctx.X.card) =
            2 * (ctx.D - m) * (W2 + ctx.X.card) := by
          zify [show m ≤ ctx.D - 1 by omega, show 1 ≤ ctx.D by omega, show m ≤ ctx.D by omega]; ring
        have hZlo : (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) + (m + 1) * z ctx.D + (m + 1) * Z_hi =
            (m + 1) * (Z_lo + Z_hi) := by dsimp only [Z_lo]; ring
        have hdist : (m + 1) * SumY = (m + 1) * (S_lo_in + S_hi_in + Y_in ctx.D) +
            (m + 1) * S_lo_H + (m + 1) * S_hi_H + (m + 1) * Y_H ctx.D := by rw [hSumY_eq]; ring
        clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega
      have harith := fitBdry_k0_bothFit_yD_zero_arith hD5 (by omega) hKb.1 hDb_par (by omega)
        hs_pos hs_le hDnK2 hB2 hB2_6 hnB hBonus hUstar_w hUK2_5 (fun _ => hUK2_all)
        hcapK2_le hcapK2_D hdom_fail
        (by clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega : dD ≤ W2 + ctx.X.card)
        hdD_cap hSumY_bound hBhi
      clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card hSumY_bound hpack_w hShi_b
      have hsum_2D : ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h + (ctx.D - 1) * (W2 + ctx.X.card + c) ≤
          (ctx.D - 1) * ctx.Δ + SumY := by
        have h1 := Finset.sum_le_sum hMa_b_all
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at h1
        have hcard : ctx.D + 1 - 2 = ctx.D - 1 := by omega
        rw [hcard, ← Nat.mul_add, ← Nat.mul_add] at h1; exact h1
      have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
          layerW ctx.F 1 + ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h := by
        have hu : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hu, Finset.sum_insert (by simp)]
      have hDmul : ctx.Δ + (ctx.D - 1) * ctx.Δ = ctx.D * ctx.Δ := by
        calc ctx.Δ + (ctx.D - 1) * ctx.Δ = (1 + (ctx.D - 1)) * ctx.Δ := by ring
          _ = ctx.D * ctx.Δ := by rw [Nat.add_sub_of_le (by omega)]
      have hneed := ctx.hneed
      have he_tot := ctx.he_tot
      change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
      change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
      dsimp only [CaseIICtx.Bonus] at hBonus harith
      dsimp only [TrappedWitness.b_star, c] at harith hsum_2D
      omega
    · have hM_le_D2 : M ≤ ctx.D - 2 := by clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega
      have hdisj := fitBdry_k0_bothFit_yD_zero_M_or_U_arith hD5 (by omega) hKb.1 hDb_par (by omega)
        hs_pos hs_le hM_lo hM_le_D2 hDnK2 hB2 hB2_6 hnB hBonus hUstar_w hUK2_all
        hcapK2_le hcapK2_D hdom_fail
        (by clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card; omega : dD ≤ W2 + ctx.X.card)
        hdD_cap hBhi
      clear hUstar_card hUstar_w hUK2_all hUK2_5 hUK2_card
      have hhi_zero_W : ∑ h ∈ Finset.Icc (M + 1) (ctx.D - 1), layerW ctx.F h + (ctx.D - 1 - M) * c ≤
          (ctx.D - 1 - M) * ctx.Δ := by
        have hper : ∀ h ∈ Finset.Icc (M + 1) (ctx.D - 1), layerW ctx.F h + c ≤ ctx.Δ := fun h hh => by
          have h1 := hMa h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
          rw [hb'_zero_gt h hh] at h1; omega
        have hs := Finset.sum_le_sum hper
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
        have hcard : ctx.D - 1 + 1 - (M + 1) = ctx.D - 1 - M := by omega
        rw [hcard] at hs; exact hs
      have hsplit_2D_M : ∀ f : ℕ → ℕ, ∑ h ∈ Finset.Icc 2 ctx.D, f h =
          (∑ h ∈ Finset.Icc 2 M, f h) + (∑ h ∈ Finset.Icc (M + 1) (ctx.D - 1), f h) + f ctx.D := by
        intro f
        have hu1 : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hu2 : Finset.Icc 2 (ctx.D - 1) = Finset.Icc 2 M ∪ Finset.Icc (M + 1) (ctx.D - 1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd2 : Disjoint (Finset.Icc 2 M) (Finset.Icc (M + 1) (ctx.D - 1)) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hu1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hu2, Finset.sum_union hd2]; omega
      have hsplit_2M : ∀ f : ℕ → ℕ, ∑ h ∈ Finset.Icc 2 M, f h =
          (∑ h ∈ Finset.Icc 2 m, f h) + ∑ h ∈ Finset.Icc (m + 1) M, f h := by
        intro f
        have hu : Finset.Icc 2 M = Finset.Icc 2 m ∪ Finset.Icc (m + 1) M := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hd : Disjoint (Finset.Icc 2 m) (Finset.Icc (m + 1) M) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hu, Finset.sum_union hd]
      rcases hdisj with h_oku | h_okb
      · have hlo_b' : ∑ h ∈ Finset.Icc 2 m, countGe b' h ≤
            2 * (m - 1) * c + ∑ h ∈ Finset.Icc 2 m, z h := by
          have hper : ∀ h ∈ Finset.Icc 2 m, countGe b' h ≤ 2 * c + z h := fun h hh => by
            have h1 := fitBdry_U_bound_b'_ab w hmem hs_pos hfitA (Finset.mem_Icc.mp hh).1
            have h2 := htau h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
            change countGe b' h ≤ (2 * c - excessSum a') + tauAB ctx.H 0 (h - 1) at h1; omega
          have hs := Finset.sum_le_sum hper
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : m + 1 - 2 = m - 1 := by omega
          rw [hcard] at hs; linarith
        have hmid_U : ∑ h ∈ Finset.Icc (m + 1) M, countGe b' h ≤
            2 * (M - m) * c + ∑ h ∈ Finset.Icc (m + 1) M, z h := by
          have hper : ∀ h ∈ Finset.Icc (m + 1) M, countGe b' h ≤ 2 * c + z h := fun h hh => by
            have hh2 : 2 ≤ h := by have := (Finset.mem_Icc.mp hh).1; omega
            have h1 := fitBdry_U_bound_b'_ab w hmem hs_pos hfitA hh2
            have h2 := htau h (Finset.mem_Icc.mpr ⟨hh2, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
            change countGe b' h ≤ (2 * c - excessSum a') + tauAB ctx.H 0 (h - 1) at h1; omega
          have hs := Finset.sum_le_sum hper
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : M + 1 - (m + 1) = M - m := by omega
          rw [hcard] at hs; linarith
        have hmid_min : ∑ h ∈ Finset.Icc (m + 1) M, countGe b' h ≤
            min (2 * (M - m) * c) ((M - m) * c + B_hi) + ∑ h ∈ Finset.Icc (m + 1) M, z h := by
          by_cases hle : 2 * (M - m) * c ≤ (M - m) * c + B_hi
          · rw [Nat.min_eq_left hle]; exact hmid_U
          · rw [Nat.min_eq_right (by omega)]; exact hmax_M
        have hsum_2M_W : ∑ h ∈ Finset.Icc 2 M, layerW ctx.F h + (M - 1) * c ≤
            (M - 1) * ctx.Δ + ∑ h ∈ Finset.Icc 2 M, countGe b' h := by
          have hs := Finset.sum_le_sum (fun h hh => hMa h (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hh).1, le_trans (Finset.mem_Icc.mp hh).2 hM_hi⟩))
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : M + 1 - 2 = M - 1 := by omega
          rw [hcard] at hs; exact hs
        have h2M_b' := hsplit_2M (countGe b')
        have h2M_z : (∑ h ∈ Finset.Icc 2 m, z h) + ∑ h ∈ Finset.Icc (m + 1) M, z h ≤
            ∑ h ∈ Finset.Icc 2 ctx.D, z h := by
          rw [← hsplit_2M z]
          exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
        have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
            layerW ctx.F 1 + ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h := by
          have hu : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hu, Finset.sum_insert (by simp)]
        have h2D_W := hsplit_2D_M (layerW ctx.F)
        have hDmul : ctx.Δ + (M - 1) * ctx.Δ + (ctx.D - 1 - M) * ctx.Δ + ctx.Δ = ctx.D * ctx.Δ := by
          calc ctx.Δ + (M - 1) * ctx.Δ + (ctx.D - 1 - M) * ctx.Δ + ctx.Δ
              = (1 + (M - 1) + (ctx.D - 1 - M) + 1) * ctx.Δ := by ring
            _ = ctx.D * ctx.Δ := by congr 1; omega
        have hc_add : (M - 1) * c + (ctx.D - 1 - M) * c + c = (ctx.D - 1) * c := by
          calc (M - 1) * c + (ctx.D - 1 - M) * c + c = ((M - 1) + (ctx.D - 1 - M) + 1) * c := by ring
            _ = (ctx.D - 1) * c := by congr 1; omega
        have hneed := ctx.hneed
        have he_tot := ctx.he_tot
        change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
        change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
        dsimp only [CaseIICtx.Bonus] at hBonus
        change 2 * (m - 1) * c + min (2 * (M - m) * c) ((M - m) * c + B_hi) ≤
          (ctx.D - 1) * c + dD + ctx.Bonus at h_oku
        dsimp only [CaseIICtx.Bonus] at h_oku
        omega
      · set S_lo_in := ∑ h ∈ Finset.Icc 2 m, Y_in h
        set S_mid_in := ∑ h ∈ Finset.Icc (m + 1) M, Y_in h
        set S_lo_H := ∑ h ∈ Finset.Icc 2 m, Y_H h
        set S_mid_H := ∑ h ∈ Finset.Icc (m + 1) M, Y_H h
        set Z_lo := (∑ h ∈ Finset.Icc 2 m, z h) + z ctx.D
        set Z_mid := ∑ h ∈ Finset.Icc (m + 1) M, z h
        set SumY_M := (∑ h ∈ Finset.Icc 2 M, countGe b h) + countGe b ctx.D
        have hSumYM_eq : SumY_M = (S_lo_in + S_mid_in + Y_in ctx.D) + (S_lo_H + S_mid_H + Y_H ctx.D) := by
          have h1 : ∑ h ∈ Finset.Icc 2 M, countGe b h =
              (∑ h ∈ Finset.Icc 2 M, Y_in h) + ∑ h ∈ Finset.Icc 2 M, Y_H h := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun h hh => hsplit h (Finset.mem_Icc.mpr
              ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
          have h2 := hsplit ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          rw [hsplit_2M Y_in, hsplit_2M Y_H] at h1
          dsimp only [SumY_M]; omega
        have hpack_w : (m + 1) * S_lo_in + (m - 1) * (S_mid_in + Y_in ctx.D) ≤
            (m - 1) * (2 * W2 + nK2 + B2 + w.w_star + 1 + c + ctx.X.card + w.b_star) := by
          have hanti := antitone_pack_weight_le hD5 Y_in hY_anti
          have hsub_mid : S_mid_in + Y_in ctx.D ≤ ∑ h ∈ Finset.Icc (m + 1) ctx.D, Y_in h := by
            have hu : Finset.Icc (m + 1) ctx.D = insert ctx.D (Finset.Icc (m + 1) (ctx.D - 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            have hle1 : S_mid_in ≤ ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), Y_in h :=
              Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hM_hi)
            omega
          have hK2_sum : ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) = 2 * W2 + nK2 + B2 := by
            rw [Finset.sum_add_distrib, hsum_Kcard]
          rw [hK2_sum] at hpack3
          exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsub_mid) _)
            (le_trans hanti (Nat.mul_le_mul_left _ (by omega)))
        have hSmid_b : S_mid_in + S_mid_H ≤ (M - m) * (W2 + ctx.X.card) + ((M - m) * c + B_hi + Z_mid) := by
          have h1 : S_mid_in + S_mid_H = ∑ h ∈ Finset.Icc (m + 1) M, countGe b h := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun h hh => (hsplit h (Finset.mem_Icc.mpr
              ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩)).symm)
          have h2 : ∑ h ∈ Finset.Icc (m + 1) M, countGe b h ≤
              (M - m) * (W2 + ctx.X.card) + ∑ h ∈ Finset.Icc (m + 1) M, countGe b' h := by
            have hper : ∀ h ∈ Finset.Icc (m + 1) M, countGe b h ≤ (W2 + ctx.X.card) + countGe b' h := fun h _ => by
              have := ns_countGe_drop_antitone hb_val.2.2 (W2 + ctx.X.card) h
              change countGe b' h = countGe b h - (W2 + ctx.X.card) at this; omega
            have hs := Finset.sum_le_sum hper
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
            have hcard : M + 1 - (m + 1) = M - m := by omega
            rw [hcard] at hs; exact hs
          rw [h1]; exact le_trans h2 (Nat.add_le_add_left hmax_M _)
        have hSlo_H_le : S_lo_H ≤ ∑ h ∈ Finset.Icc 2 m, z h :=
          Finset.sum_le_sum (fun h hh => hYHz h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
        have hSmid_H_le : S_mid_H ≤ Z_mid :=
          Finset.sum_le_sum (fun h hh => hYHz h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
        have hYHD_le : Y_H ctx.D ≤ z ctx.D := hYHz ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        have hyD_split : Y_in ctx.D + Y_H ctx.D = W2 + ctx.X.card - dD := by
          have := (hsplit ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm; dsimp only [dD]; omega
        have hSumYM_bound : (m + 1) * SumY_M + 2 * dD ≤
            (m - 1) * (2 * W2 + nK2 + B2 + w.w_star + 1 + c + ctx.X.card + w.b_star) +
            2 * (M - m + 1) * (W2 + ctx.X.card) +
            2 * ((M - m) * c + B_hi) +
            (m + 1) * (Z_lo + Z_mid) := by
          have hstep1 : (m + 1) * (S_lo_in + S_mid_in + Y_in ctx.D) =
              ((m + 1) * S_lo_in + (m - 1) * (S_mid_in + Y_in ctx.D)) + 2 * S_mid_in + 2 * Y_in ctx.D := by
            zify [show 1 ≤ m by omega]; ring
          have hstep2 : 2 * S_mid_in + (m + 1) * S_mid_H ≤
              2 * ((M - m) * (W2 + ctx.X.card)) + 2 * ((M - m) * c + B_hi) + (m + 1) * Z_mid := by
            have hA : 2 * S_mid_in + (m + 1) * S_mid_H = 2 * (S_mid_in + S_mid_H) + (m - 1) * S_mid_H := by
              zify [show 1 ≤ m by omega]; ring
            have hB := Nat.mul_le_mul_left 2 hSmid_b
            have hC : (m - 1) * S_mid_H ≤ (m - 1) * Z_mid := Nat.mul_le_mul_left _ hSmid_H_le
            have hD : 2 * Z_mid + (m - 1) * Z_mid = (m + 1) * Z_mid := by zify [show 1 ≤ m by omega]; ring
            linarith
          have hstep3 : 2 * Y_in ctx.D + (m + 1) * Y_H ctx.D + 2 * dD ≤
              2 * (W2 + ctx.X.card) + (m + 1) * z ctx.D := by
            have hA : 2 * Y_in ctx.D + (m + 1) * Y_H ctx.D = 2 * (Y_in ctx.D + Y_H ctx.D) + (m - 1) * Y_H ctx.D := by
              zify [show 1 ≤ m by omega]; ring
            have hB : (m - 1) * Y_H ctx.D ≤ (m + 1) * z ctx.D :=
              le_trans (Nat.mul_le_mul_left _ hYHD_le) (Nat.mul_le_mul_right _ (by omega))
            omega
          have hstep4 : (m + 1) * S_lo_H ≤ (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) :=
            Nat.mul_le_mul_left _ hSlo_H_le
          have hMm : 2 * ((M - m) * (W2 + ctx.X.card)) + 2 * (W2 + ctx.X.card) =
              2 * (M - m + 1) * (W2 + ctx.X.card) := by
            zify [show m ≤ M by omega]; ring
          have hZlo : (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) + (m + 1) * z ctx.D + (m + 1) * Z_mid =
              (m + 1) * (Z_lo + Z_mid) := by dsimp only [Z_lo]; ring
          have hdist : (m + 1) * SumY_M = (m + 1) * (S_lo_in + S_mid_in + Y_in ctx.D) +
              (m + 1) * S_lo_H + (m + 1) * S_mid_H + (m + 1) * Y_H ctx.D := by rw [hSumYM_eq]; ring
          omega
        have hSumYM_div : SumY_M ≤ M * (W2 + ctx.X.card) + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid := by
          change (m - 1) * (2 * W2 + nK2 + B2 + w.w_star + 1 + c + ctx.X.card + w.b_star) +
              2 * (M - m + 1) * (W2 + ctx.X.card) + 2 * ((M - m) * c + B_hi) ≤
              (m + 1) * (M * (W2 + ctx.X.card) + (ctx.D - 1) * c + ctx.Bonus) + 2 * dD + m at h_okb
          have hmul : (m + 1) * SumY_M ≤
              (m + 1) * (M * (W2 + ctx.X.card) + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid) + m := by
            have hr : (m + 1) * (M * (W2 + ctx.X.card) + (ctx.D - 1) * c + ctx.Bonus) + (m + 1) * (Z_lo + Z_mid) =
                (m + 1) * (M * (W2 + ctx.X.card) + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid) := by ring
            linarith
          have hdiv : SumY_M ≤
              ((m + 1) * (M * (W2 + ctx.X.card) + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid) + m) / (m + 1) :=
            (Nat.le_div_iff_mul_le (by omega : 0 < m + 1)).mpr (by rw [mul_comm]; exact hmul)
          rw [Nat.mul_add_div (by omega : 0 < m + 1), Nat.div_eq_of_lt (by omega : m < m + 1), add_zero] at hdiv
          exact hdiv
        have hZ_le : Z_lo + Z_mid ≤ ∑ h ∈ Finset.Icc 2 ctx.D, z h := by
          rw [hsplit_2D_M z, hsplit_2M z]; dsimp only [Z_lo, Z_mid]; omega
        have hsum_2M_W : ∑ h ∈ Finset.Icc 2 M, layerW ctx.F h + (M - 1) * (W2 + ctx.X.card + c) ≤
            (M - 1) * ctx.Δ + ∑ h ∈ Finset.Icc 2 M, countGe b h := by
          have hs := Finset.sum_le_sum hMa_b_2M
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : M + 1 - 2 = M - 1 := by omega
          rw [hcard] at hs; linarith
        have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
            layerW ctx.F 1 + ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h := by
          have hu : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hu, Finset.sum_insert (by simp)]
        have h2D_W := hsplit_2D_M (layerW ctx.F)
        have hDmul : ctx.Δ + (M - 1) * ctx.Δ + (ctx.D - 1 - M) * ctx.Δ + ctx.Δ = ctx.D * ctx.Δ := by
          calc ctx.Δ + (M - 1) * ctx.Δ + (ctx.D - 1 - M) * ctx.Δ + ctx.Δ
              = (1 + (M - 1) + (ctx.D - 1 - M) + 1) * ctx.Δ := by ring
            _ = ctx.D * ctx.Δ := by congr 1; omega
        have hWc_add : (M - 1) * (W2 + ctx.X.card + c) + (ctx.D - 1 - M) * c + (W2 + ctx.X.card + c) =
            M * (W2 + ctx.X.card) + (ctx.D - 1) * c := by
          have h1 : (M - 1) * (W2 + ctx.X.card + c) + (W2 + ctx.X.card + c) = M * (W2 + ctx.X.card) + M * c := by
            calc (M - 1) * (W2 + ctx.X.card + c) + (W2 + ctx.X.card + c)
                = ((M - 1) + 1) * (W2 + ctx.X.card + c) := by ring
              _ = M * (W2 + ctx.X.card + c) := by rw [Nat.sub_add_cancel (by omega)]
              _ = M * (W2 + ctx.X.card) + M * c := by ring
          have h2 : M * c + (ctx.D - 1 - M) * c = (ctx.D - 1) * c := by
            calc M * c + (ctx.D - 1 - M) * c = (M + (ctx.D - 1 - M)) * c := by ring
              _ = (ctx.D - 1) * c := by rw [Nat.add_sub_of_le (by omega)]
          omega
        have hneed := ctx.hneed
        have he_tot := ctx.he_tot
        change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
        change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
        dsimp only [SumY_M, CaseIICtx.Bonus] at hSumYM_div hBonus
        omega
set_option maxHeartbeats 1200000 in
theorem fitBdry_k0_bothFit_Ma_rem_close_pub (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (hWD1 : 1 ≤ layerW ctx.F ctx.D) (hWD_le : layerW ctx.F ctx.D ≤ ctx.Δ)
    (hMa : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' h)
    (hnot_yD_pos : ¬ (1 ≤ countGe w.b' ctx.D ∧
      layerW ctx.F ctx.D + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' ctx.D)) :
    ctx.Goal := by
  have hk0 : ctx.k = 0 := htop.hk0
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hsumΔ := w.hsumΔ
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  have ht_pos : 1 ≤ w.b'.length := isValidSeq_length_pos w.hb'
  have hs_le : w.a'.length ≤ w.w_star := by omega
  have ht_le : w.b'.length ≤ w.w_star := by omega
  by_cases hWD_out : layerW ctx.F ctx.D + w.w_star ≤ ctx.Δ
  · exact fitBdry_k0_bothFit_lp_close w hk0 hfitA hfitB (Or.inl hWD_out)
  · obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha₀_eq, hb₀_eq⟩ := mem_shiftFam_iff.mp w.hmem
    dsimp only at ha₀_eq hb₀_eq
    have hc₀0 : c₀ = 0 := by omega
    subst hc₀0
    have ha_eq : w.a = ctx.n.drop x₀ := by
      rw [ha₀_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
    have hb_eq : w.b = ctx.m.drop (ctx.d - x₀) := by
      rw [hb₀_eq, hk0, Nat.sub_zero]
      exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))
    obtain ⟨x₁, hx₁S, U, V, hU1, hV1, hUV, hAn, hBm, hEq⟩ :=
      layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS (by omega : 1 ≤ ctx.D) hWD1
    have hx₀d := ctx.hS x₀ hx₀S
    have hx₁d := ctx.hS x₁ hx₁S
    have hcancel := fitBdry_k0_shift_cancel hx₀d hx₁d hAn hBm
    have ha'U : countGe w.a' U = countGe ctx.n U - x₀ - w.W₁ := by
      dsimp only [TrappedWitness.a']
      rw [ha_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2 (x₀ + w.W₁) U]; omega
    have hb'V : countGe w.b' V = countGe ctx.m V - (ctx.d - x₀) - (w.W₂ + ctx.X.card) := by
      dsimp only [TrappedWitness.b']
      rw [hb_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₀ + (w.W₂ + ctx.X.card)) V]
      omega
    change layerW ctx.F ctx.D = countGe ctx.n U + countGe ctx.m V - ctx.d - 1 at hEq
    by_cases hUV_mid : 2 ≤ U ∧ 2 ≤ V
    ·
      have hWD_UV : layerW ctx.F ctx.D + w.w_star + 1 ≤
          ctx.Δ + countGe w.a' U + countGe w.b' V := by
        dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'V hsumΔ hWD_out hKcard ⊢
        omega
      let J_low := (Finset.Icc 1 (ctx.D - 1)).filter (fun h =>
        ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ 1 ≤ v0 ∧ u0 + v0 = h + 1 ∧
          1 ≤ countGe w.a' u0 + countGe w.b' v0 ∧
          layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0)
      let J := insert ctx.D J_low
      have hJ_sub : J ⊆ Finset.Icc 1 ctx.D := fun h hh => by
        rcases Finset.mem_insert.mp hh with rfl | hlow
        · exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
        · have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hlow).1
          exact Finset.mem_Icc.mpr ⟨hm.1, by omega⟩
      have hJ_spec : ∀ h ∈ J, ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ 1 ≤ v0 ∧ u0 + v0 = h + 1 ∧
          1 ≤ countGe w.a' u0 + countGe w.b' v0 ∧
          layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' u0 + countGe w.b' v0 ∧
          (h = ctx.D → 2 ≤ u0 ∧ 2 ≤ v0) := fun h hh => by
        by_cases hD : h = ctx.D
        · subst hD; exact ⟨U, V, hU1, hV1, by omega, by omega, hWD_UV, fun _ => hUV_mid⟩
        · obtain ⟨u0, v0, h1, h2, h3, h4, h5⟩ := (Finset.mem_filter.mp ((Finset.mem_insert.mp hh).resolve_left hD)).2
          exact ⟨u0, v0, h1, h2, h3, h4, h5, fun heq => absurd heq hD⟩
      have hcore := fitBdry_k0_bothFit_on_subset w hfitA hfitB J hJ_sub hJ_spec
      have hout : ∀ h ∈ Finset.Icc 1 ctx.D \ J, layerW ctx.F h + w.w_star ≤ ctx.Δ := fun h hh => by
        rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotJ⟩
        have hneD : h ≠ ctx.D := fun heq => hnotJ (heq ▸ Finset.mem_insert_self ..)
        have hh_low : h ∈ Finset.Icc 1 (ctx.D - 1) :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hhI).1, by have := (Finset.mem_Icc.mp hhI).2; omega⟩
        have hnot_low : h ∉ J_low := fun hm => hnotJ (Finset.mem_insert_of_mem hm)
        by_cases hpos : 1 ≤ layerW ctx.F h
        · obtain ⟨u0, v0, hu1, hv1, huv, hle⟩ := fitBdry_k0_UV_le w hk0 (Finset.mem_Icc.mp hh_low).1 hpos
          by_cases hsum0 : countGe w.a' u0 + countGe w.b' v0 = 0
          · omega
          · exact False.elim (hnot_low (Finset.mem_filter.mpr ⟨hh_low, u0, v0, hu1, hv1, huv, by omega, by omega⟩))
        · omega
      have hsum_out : (∑ h ∈ Finset.Icc 1 ctx.D \ J, layerW ctx.F h) +
          (Finset.Icc 1 ctx.D \ J).card * w.w_star ≤
          (Finset.Icc 1 ctx.D \ J).card * ctx.Δ := by
        have h1 := Finset.sum_le_sum hout
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1; exact h1
      have hsplit := Finset.sum_sdiff (f := fun h => layerW ctx.F h) hJ_sub
      have hcard := Finset.card_sdiff_add_card_eq_card hJ_sub
      rw [Nat.card_Icc] at hcard
      have hcard' : (Finset.Icc 1 ctx.D \ J).card + J.card = ctx.D := by omega
      have hΔ_eq : (Finset.Icc 1 ctx.D \ J).card * ctx.Δ + J.card * ctx.Δ = ctx.D * ctx.Δ := by
        rw [← Nat.add_mul, hcard']
      have hw_eq : (Finset.Icc 1 ctx.D \ J).card * w.w_star + J.card * w.w_star = ctx.D * w.w_star := by
        rw [← Nat.add_mul, hcard']
      have htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤ ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by
        by_cases hle2 : J.card ≤ 2
        · rw [if_pos hle2] at hcore
          have : 4 * w.w_star ≤ ctx.D * w.w_star := Nat.mul_le_mul_right _ (by omega)
          omega
        · rw [if_neg hle2] at hcore; omega
      have hneed := ctx.hneed
      have he_tot := ctx.he_tot
      change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
      change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
      omega
    · by_cases hV_eq1 : V = 1
      ·
        have hU_eqD : U = ctx.D := by omega
        subst hV_eq1; subst hU_eqD
        rw [ns_countGe_one_eq_length w.hb'] at hb'V
        by_cases hMb : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
            layerW ctx.F h + (w.w_star + 1 - w.b'.length) ≤ ctx.Δ + countGe w.a' h
        · exact fitBdry_k0_bothFit_Mb_top_source ctx htop w hfitA hfitB hWD_le hx₁S hU1 hV1
            hUV hAn hBm hEq (by omega) hMb
        · refine fitBdry_k0_bothFit_lp_close w hk0 hfitA hfitB
            (Or.inr (Or.inr (Or.inr ⟨hMb, ctx.D, 1, by omega, le_rfl, by omega, ?_⟩)))
          rw [ns_countGe_one_eq_length w.hb']
          dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'V hsumΔ hWD_out hKcard ⊢
          omega
      ·
        have hU_eq1 : U = 1 := by omega
        have hV_eqD : V = ctx.D := by omega
        subst hU_eq1; subst hV_eqD
        rw [ns_countGe_one_eq_length w.ha'] at ha'U
        by_cases hyD_pos : 1 ≤ countGe w.b' ctx.D
        · exfalso
          apply hnot_yD_pos
          refine ⟨hyD_pos, ?_⟩
          dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'V hsumΔ hKcard hs_le ⊢
          omega
        · have hyD0 : countGe w.b' ctx.D = 0 := by omega
          set a₁ := ctx.n.drop x₁
          set b₁ := ctx.m.drop (ctx.d - x₁)
          have ha₁_ne : a₁ ≠ [] := by
            intro hnil; have hlen : a₁.length = 0 := by rw [hnil]; simp
            have hcg : countGe ctx.n 1 ≤ ctx.n.length := by rw [ns_countGe_one_eq_length ctx.hn]
            rw [List.length_drop] at hlen; omega
          have hb₁_ne : b₁ ≠ [] := by
            intro hnil; have hlen : b₁.length = 0 := by rw [hnil]; simp
            have hcg : countGe ctx.m ctx.D ≤ ctx.m.length := by
              rw [← ns_countGe_one_eq_length ctx.hm]; exact countGe_antitone_val ctx.m (by omega)
            rw [List.length_drop] at hlen; omega
          have hmem₁ : (a₁, b₁) ∈ ctx.F := by
            rw [CaseIICtx.F, mem_shiftFam_iff]
            refine ⟨⟨ha₁_ne, hb₁_ne⟩, x₁, hx₁S, 0, Nat.zero_le _, ?_, ?_⟩
            · exact (dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))).symm
            · rw [hk0, Nat.sub_zero]
              exact (dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))).symm
          have ha₁_val : IsValidSeq a₁ := (ctx.hF_val (a₁, b₁) hmem₁).1
          have hb₁_val : IsValidSeq b₁ := (ctx.hF_val (a₁, b₁) hmem₁).2
          have ha₁_len : a₁.length = countGe ctx.n 1 - x₁ := by
            rw [List.length_drop, ns_countGe_one_eq_length ctx.hn]
          have hb₁_cgD : countGe b₁ ctx.D = countGe ctx.m ctx.D - (ctx.d - x₁) :=
            ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₁) ctx.D
          have hWD_ab1 : layerW ctx.F ctx.D = a₁.length + countGe b₁ ctx.D - 1 := by omega
          by_cases ha₁_small : a₁.length ≤ w.W₁
          · have hcap := fitBdry_k0_bothFit_WD_small_cap w hmem₁ ha₁_val hb₁_val ha₁_small
            exact fitBdry_k0_bothFit_Ma_WD_small w hfitA hMa hyD0 (by omega)
          · by_cases ha₁_smallX : a₁.length ≤ w.W₁ + ctx.X.card
            · have hcap := fitBdry_k0_bothFit_Ma_WD_small_cap_X w hmem₁ (by omega) ha₁_smallX
              exact fitBdry_k0_bothFit_Ma_WD_small w hfitA hMa hyD0 (by omega)
            · have hwa_len : w.a.length = countGe ctx.n 1 - x₀ := by
                rw [ha_eq, List.length_drop, ns_countGe_one_eq_length ctx.hn]
              have hwb_cgD : countGe w.b ctx.D = countGe ctx.m ctx.D - (ctx.d - x₀) := by
                rw [hb_eq]; exact ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₀) ctx.D
              have hwa'_len : w.a'.length = w.a.length - w.W₁ := List.length_drop ..
              have hwb'_len : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
              by_cases hybD1 : 1 ≤ countGe w.b ctx.D
              · by_cases hwa_smallX : w.a.length ≤ w.W₁ + ctx.X.card
                · have hWD_w : layerW ctx.F ctx.D = w.a.length + countGe w.b ctx.D - 1 := by omega
                  have hcap := fitBdry_k0_bothFit_Ma_WD_small_cap_X w w.hmem (by omega) hwa_smallX
                  exact fitBdry_k0_bothFit_Ma_WD_small w hfitA hMa hyD0 (by omega)
                · have hX_s_w : ctx.X.card + 1 ≤ w.a'.length := by omega
                  have hMa_D_w : layerW ctx.F ctx.D +
                      (w.W₂ + ctx.X.card + (w.w_star + 1 - w.a'.length)) ≤ ctx.Δ + countGe w.b ctx.D := by
                    dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ hwa'_len hKcard hs_le ⊢
                    omega
                  exact fitBdry_k0_bothFit_Ma_yD_zero_ab w w.hmem hX_s_w hfitA hMa hMa_D_w hyD0 hybD1
              ·
                have hx₀_lt_x₁ : x₀ < x₁ := by omega
                set δ := x₁ - x₀
                set a₁' := a₁.drop w.W₁
                set b₁' := b₁.drop (w.W₂ + ctx.X.card)
                have hwa_pos : 1 ≤ w.a.length := isValidSeq_length_pos w.ha
                have hwb_pos : 1 ≤ w.b.length := isValidSeq_length_pos w.hb
                have hwb_len : w.b.length = ctx.m.length - (ctx.d - x₀) := by rw [hb_eq, List.length_drop]
                have hb₁_len : b₁.length = ctx.m.length - (ctx.d - x₁) := List.length_drop ..
                have ha₁'_len : a₁'.length = a₁.length - w.W₁ := List.length_drop ..
                have hb₁'_len : b₁'.length = b₁.length - (w.W₂ + ctx.X.card) := List.length_drop ..
                have hX_s1 : ctx.X.card + 1 ≤ a₁'.length := by omega
                have ha₁'_pos : 1 ≤ a₁'.length := by omega
                have hb₁'_pos : 1 ≤ b₁'.length := by omega
                have ha₁'_val : IsValidSeq a₁' := isValidSeq_drop ha₁_val w.W₁ (by omega)
                have hb₁'_val : IsValidSeq b₁' := isValidSeq_drop hb₁_val (w.W₂ + ctx.X.card) (by omega)
                have hst_w : w.w_star + 2 ≤ w.a'.length + w.b'.length := w.add_two_le_lengths
                have hst₁ : w.w_star + 2 ≤ a₁'.length + b₁'.length := by
                  have hn1 := ns_countGe_one_eq_length ctx.hn
                  have hm1 := ns_countGe_one_eq_length ctx.hm
                  omega
                have ha₁'_drop : a₁' = w.a'.drop δ := by
                  dsimp only [TrappedWitness.a', a₁', a₁]
                  rw [ha_eq, List.drop_drop, List.drop_drop, List.drop_drop]
                  have hidx : x₁ + w.W₁ = x₀ + (w.W₁ + δ) := by omega
                  rw [hidx]
                have hwb'_drop : w.b' = b₁'.drop δ := by
                  dsimp only [TrappedWitness.b', b₁', b₁]
                  rw [hb_eq, List.drop_drop, List.drop_drop, List.drop_drop]
                  have hidx : ctx.d - x₀ + (w.W₂ + ctx.X.card) = ctx.d - x₁ + (w.W₂ + ctx.X.card + δ) := by omega
                  rw [hidx]
                have hex_b' : excessSum w.b' ≤ excessSum b₁' := by
                  have hle_w : ∀ y ∈ w.b', y ≤ ctx.D := fun y hy =>
                    (caseII_seq_le_D ctx w.hmem).2 y (List.mem_of_mem_drop hy)
                  have hle_1 : ∀ y ∈ b₁', y ≤ ctx.D := fun y hy =>
                    (caseII_seq_le_D ctx hmem₁).2 y (List.mem_of_mem_drop hy)
                  rw [excessSum_eq_sum_countGe_Icc w.hb' (by omega) hle_w,
                      excessSum_eq_sum_countGe_Icc hb₁'_val (by omega) hle_1]
                  refine Finset.sum_le_sum (fun h _ => ?_)
                  rw [hwb'_drop, ns_countGe_drop_antitone hb₁'_val.2.2 δ h]; omega
                have hfitA₁ : excessSum a₁' + 2 * a₁'.length ≤ w.K_star.card := by
                  have hle_w : ∀ x ∈ w.a', x ≤ ctx.D := fun x hx =>
                    (caseII_seq_le_D ctx w.hmem).1 x (List.mem_of_mem_drop hx)
                  have hle_1 : ∀ x ∈ a₁', x ≤ ctx.D := fun x hx =>
                    (caseII_seq_le_D ctx hmem₁).1 x (List.mem_of_mem_drop hx)
                  have hex_le : excessSum a₁' ≤ excessSum w.a' := by
                    rw [excessSum_eq_sum_countGe_Icc ha₁'_val (by omega) hle_1,
                        excessSum_eq_sum_countGe_Icc w.ha' (by omega) hle_w]
                    refine Finset.sum_le_sum (fun h _ => ?_)
                    rw [ha₁'_drop, ns_countGe_drop_antitone w.ha'.2.2 δ h]; omega
                  have hlen_le : a₁'.length ≤ w.a'.length := by rw [ha₁'_drop, List.length_drop]; omega
                  omega
                by_cases hfitB₁ : excessSum b₁' + 2 * b₁'.length ≤ w.K_star.card
                · have hb₁'_cgD : countGe b₁' ctx.D = countGe b₁ ctx.D - (w.W₂ + ctx.X.card) :=
                    ns_countGe_drop_antitone hb₁_val.2.2 (w.W₂ + ctx.X.card) ctx.D
                  have ha₁'_cg1 : countGe a₁' 1 = a₁'.length := ns_countGe_one_eq_length ha₁'_val
                  have hU1D : layerW ctx.F ctx.D + w.w_star + 1 ≤
                      ctx.Δ + countGe a₁' 1 + countGe b₁' ctx.D := by
                    rw [ha₁'_cg1]
                    dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ hb₁'_cgD ha₁'_len ⊢
                    omega
                  by_cases hMa₁ : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
                      layerW ctx.F h + (w.w_star + 1 - a₁'.length) ≤ ctx.Δ + countGe b₁' h
                  · by_cases hyD1_pos : 1 ≤ countGe b₁' ctx.D
                    · have hMa₁_full : ∀ h ∈ Finset.Icc 2 ctx.D,
                          layerW ctx.F h + (w.w_star + 1 - a₁'.length) ≤ ctx.Δ + countGe b₁' h := fun h hh => by
                        by_cases hD : h = ctx.D
                        · subst hD
                          have : a₁'.length ≤ w.w_star := by omega
                          omega
                        · exact hMa₁ h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1,
                            by have := (Finset.mem_Icc.mp hh).2; omega⟩)
                      exact fitBdry_k0_bothFit_Ma_yD_pos_ab w hmem₁ ha₁'_pos hb₁'_pos hfitA₁ hfitB₁ hMa₁_full hyD1_pos
                    · have hMa_D₁ : layerW ctx.F ctx.D +
                          (w.W₂ + ctx.X.card + (w.w_star + 1 - a₁'.length)) ≤ ctx.Δ + countGe b₁ ctx.D := by
                        have : a₁'.length ≤ w.w_star := by omega
                        dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ ha₁'_len ⊢
                        omega
                      exact fitBdry_k0_bothFit_Ma_yD_zero_ab w hmem₁ hX_s1 hfitA₁ hMa₁ hMa_D₁
                        (by change countGe b₁' ctx.D = 0; omega) (by omega)
                  · exact fitBdry_k0_bothFit_lp_close_ab w hk0 hmem₁ ha₁'_pos hb₁'_pos hfitA₁ hfitB₁ hst₁
                      (uD := 1) (vD := ctx.D) le_rfl (by omega) (by omega) hU1D
                      (Or.inl ⟨by omega, hMa₁⟩)
                · have hArr₁ := ctx.hG (a₁, b₁) hmem₁
                  have hpeel := peelDrop_M1_blue_tight (D := ctx.D) ha₁_val hb₁_val hArr₁ w.hK w.hKs₁
                    (X := ctx.X) (by dsimp only [TrappedWitness.W₁] at ha₁_small; omega)
                    (by change w.K_star.card < 2 * b₁'.length + excessSum b₁'; omega)
                  dsimp only at hpeel
                  change 2 * b₁'.length + excessSum b₁' + 2 * (a₁'.length - 1) +
                    (∑ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1)) ≤
                    w.K_star.card + 2 * ctx.H.edgeSet.ncard at hpeel
                  have hlen_sum_eq : a₁'.length + b₁'.length = w.a'.length + w.b'.length := by
                    have hn1 := ns_countGe_one_eq_length ctx.hn
                    have hm1 := ns_countGe_one_eq_length ctx.hm
                    omega
                  have hW1_w := fitBdry_k0_W1_le w hk0
                  have hmid_2W : 2 * (∑ h ∈ Finset.Icc 2 (ctx.D - 1), layerW ctx.F h) ≤
                      2 * (ctx.D - 2) * ctx.Δ + (∑ h ∈ Finset.Icc 2 (ctx.D - 1), countGe w.b' h) +
                      ∑ h ∈ Finset.Icc 2 (ctx.D - 1), tauAB ctx.H 0 (h - 1) := by
                    have hper : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
                        2 * layerW ctx.F h ≤ 2 * ctx.Δ + countGe w.b' h + tauAB ctx.H 0 (h - 1) := fun h hh => by
                      have h1 := hMa h hh
                      have h2 := fitBdry_U_bound w hfitA (Finset.mem_Icc.mp hh).1
                      omega
                    have hs := Finset.sum_le_sum hper
                    rw [← Finset.mul_sum] at hs
                    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
                    have hcard : ctx.D - 1 + 1 - 2 = ctx.D - 2 := by omega
                    rw [hcard] at hs; linarith
                  have hcg_sum_eq : ∑ h ∈ Finset.Icc 2 (ctx.D - 1), countGe w.b' h = excessSum w.b' := by
                    have hle_w : ∀ y ∈ w.b', y ≤ ctx.D := fun y hy =>
                      (caseII_seq_le_D ctx w.hmem).2 y (List.mem_of_mem_drop hy)
                    rw [excessSum_eq_sum_countGe_Icc w.hb' (by omega) hle_w]
                    have hu : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
                      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hyD0, zero_add]
                  have htau_le : ∑ h ∈ Finset.Icc 2 (ctx.D - 1), tauAB ctx.H 0 (h - 1) ≤
                      ∑ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1) :=
                    Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
                  have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
                      layerW ctx.F 1 + (∑ h ∈ Finset.Icc 2 (ctx.D - 1), layerW ctx.F h) + layerW ctx.F ctx.D := by
                    have hu1 : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
                      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    have hu2 : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
                      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hu1, Finset.sum_insert (by simp), hu2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
                  have hDmul : 2 * ctx.Δ + 2 * (ctx.D - 2) * ctx.Δ + 2 * ctx.Δ = 2 * (ctx.D * ctx.Δ) := by
                    calc 2 * ctx.Δ + 2 * (ctx.D - 2) * ctx.Δ + 2 * ctx.Δ
                        = 2 * ((2 + (ctx.D - 2)) * ctx.Δ) := by ring
                      _ = 2 * (ctx.D * ctx.Δ) := by rw [Nat.add_sub_of_le (by omega)]
                  have htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤
                      ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by omega
                  have hneed := ctx.hneed
                  have he_tot := ctx.he_tot
                  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
                  change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
                  omega
theorem fitBdry_k0_bothFit_below_top_Dsub1 {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (hWD_le : layerW ctx.F ctx.D ≤ ctx.Δ)
    (hnot_Ma : ¬ ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' h)
    (hnot_Mb : ¬ ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - w.b'.length) ≤ ctx.Δ + countGe w.a' h) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  set s := w.a'.length
  set t := w.b'.length
  set Sa := w.a'.sum
  set Sb := w.b'.sum
  have hs_pos : 1 ≤ s := isValidSeq_length_pos w.ha'
  have ht_pos : 1 ≤ t := isValidSeq_length_pos w.hb'
  have hSa_eq : Sa + s = excessSum w.a' + 2 * s := by have := list_sum_eq_len_add_excessSum w.ha'; omega
  have hSb_eq : Sb + t = excessSum w.b' + 2 * t := by have := list_sum_eq_len_add_excessSum w.hb'; omega
  have hs_le : s ≤ w.w_star := by omega
  have ht_le : t ≤ w.w_star := by omega
  have hSa_e : Sa + s + t ≤ 2 * w.w_star + 2 + ctx.H.edgeSet.ncard := by
    have := fitBdry_bothFit_edge_bound_left w hfitA; rw [hKcard] at this; omega
  have hSb_e : Sb + s + t ≤ 2 * w.w_star + 2 + ctx.H.edgeSet.ncard := by
    have := fitBdry_bothFit_edge_bound_right w hfitB; rw [hKcard] at this; omega
  have hst : w.w_star + 2 ≤ s + t := w.add_two_le_lengths
  push Not at hnot_Ma hnot_Mb
  obtain ⟨hA_bad, hhA_Icc, hhA_gt⟩ := hnot_Ma
  obtain ⟨hB_bad, hhB_Icc, hhB_gt⟩ := hnot_Mb
  let J := (Finset.Icc 1 (ctx.D - 1)).filter (fun h => ctx.Δ < layerW ctx.F h + w.w_star)
  have hJ_sub1 : J ⊆ Finset.Icc 1 (ctx.D - 1) := Finset.filter_subset ..
  have sources : ∀ h ∈ J, ∃ U V : ℕ, 1 ≤ U ∧ 1 ≤ V ∧ U + V = h + 1 ∧
      layerW ctx.F h + w.w_star + 1 ≤ ctx.Δ + countGe w.a' U + countGe w.b' V := by
    intro h hh
    obtain ⟨mem, active⟩ := Finset.mem_filter.mp hh
    obtain ⟨U, V, hu, hv, eq, _, width⟩ := fitBdry_k0_active_source w hk0 w.hmem (Finset.mem_Icc.mp mem).1 active
    exact ⟨U, V, hu, hv, eq, width⟩
  choose! u v huv_J using sources
  have chosen := fitBdry_sum_chosen_rows (by omega : 4 ≤ ctx.D - 1) hJ_sub1 huv_J
    (missA := by
      obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hhA_Icc
      refine ⟨hA_bad, Finset.mem_Icc.mpr ⟨by omega, hi⟩, fun hh one => ?_⟩
      have pair := (huv_J hA_bad hh).2.2.1
      have width := (huv_J hA_bad hh).2.2.2
      rw [one, show v hA_bad = hA_bad by omega, ns_countGe_one_eq_length w.ha'] at width
      dsimp only [s] at *; omega)
    (missB := by
      obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hhB_Icc
      refine ⟨hB_bad, Finset.mem_Icc.mpr ⟨by omega, hi⟩, fun hh one => ?_⟩
      have pair := (huv_J hB_bad hh).2.2.1
      have width := (huv_J hB_bad hh).2.2.2
      rw [one, show u hB_bad = hB_bad by omega, ns_countGe_one_eq_length w.hb'] at width
      dsimp only [t] at *; omega)
    hs_le ht_le hst (by omega) (by omega) hSa_e hSb_e
  have hout : ∀ h ∈ Finset.Icc 1 (ctx.D - 1) \ J, layerW ctx.F h + w.w_star ≤ ctx.Δ := fun h hh => by
    obtain ⟨mem, outside⟩ := Finset.mem_sdiff.mp hh
    exact Nat.le_of_not_gt fun active => outside (Finset.mem_filter.mpr ⟨mem, active⟩)
  have hbelow_le := fitBdry_sum_with_outside (by omega) hJ_sub1 chosen hout
  have hsplit_D : Finset.Icc 1 ctx.D = insert ctx.D (Finset.Icc 1 (ctx.D - 1)) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hD_Δ : ctx.Δ + (ctx.D - 1) * ctx.Δ = ctx.D * ctx.Δ := by
    calc ctx.Δ + (ctx.D - 1) * ctx.Δ = (1 + (ctx.D - 1)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [Nat.add_sub_of_le (by omega)]
  have htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤ ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by
    rw [hsplit_D, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
  have hneed := ctx.hneed
  have he_tot := ctx.he_tot
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
  omega
theorem caseII_close_of_fitting_lists (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card) :
    ctx.Goal := by
  have hk0 : ctx.k = 0 := htop.hk0
  have hD5 := ctx.hD5
  by_cases hD_ne_mid : layerW ctx.F ctx.D = 0 ∨ ctx.Δ < layerW ctx.F ctx.D
  · have hsum := fitBdry_k0_bothFit_sum_le_of_D_ne_mid w hk0 hfitA hfitB hD_ne_mid
    have hneed := ctx.hneed
    have he_tot := ctx.he_tot
    change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
    change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
    omega
  · push Not at hD_ne_mid
    have hWD1 : 1 ≤ layerW ctx.F ctx.D := by omega
    have hWD_le : layerW ctx.F ctx.D ≤ ctx.Δ := hD_ne_mid.2
    by_cases hMa : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
        layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' h
    · by_cases hyD_pos_case : 1 ≤ countGe w.b' ctx.D ∧
          layerW ctx.F ctx.D + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' ctx.D
      · have hMa_full : ∀ h ∈ Finset.Icc 2 ctx.D,
            layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' h := fun h hh => by
          by_cases hD : h = ctx.D
          · subst hD; exact hyD_pos_case.2
          · exact hMa h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
        exact fitBdry_k0_bothFit_Ma_yD_pos w hfitA hfitB hMa_full hyD_pos_case.1
      · exact fitBdry_k0_bothFit_Ma_rem_close_pub ctx htop w hfitA hfitB hWD1 hWD_le hMa hyD_pos_case
    · by_cases hMb : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
          layerW ctx.F h + (w.w_star + 1 - w.b'.length) ≤ ctx.Δ + countGe w.a' h
      · exact fitBdry_k0_bothFit_Mb_close_pub ctx htop w hfitA hfitB hWD1 hWD_le hMa hMb
      · exact fitBdry_k0_bothFit_below_top_Dsub1 w hk0 hfitA hfitB hWD_le hMa hMb
end Erdos561
end Mod145
section Mod146
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
def IsNoTrigBounded {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) : Prop :=
  2 ≤ w.u ∧ 2 ≤ w.v ∧
  w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / (w.u + 1) ∧
  w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / (w.v + 1)
theorem trig_close_skip_M1_surp (ctx : CaseIICtx) {M : ℕ}
    (hM1 : 1 ≤ M) (hMD : M + 1 ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (surpHi : ℕ → ℕ)
    (hhi_surp : ∀ h ∈ Finset.Icc (M + 2) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F (M + 1) ≤ ctx.Δ +
      (∑ h ∈ Finset.Icc (M + 2) ctx.D, surpHi h) + ctx.Bonus) : ctx.Goal := by
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hhi_surp h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hhi_surp h hh).choose_spec.choose else 0
  refine trig_close_skip_one ctx hM1 le_rfl hMD hlow αf βf surpHi
    (fun h hh => by simp at hh)
    (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hhi_surp h hh).choose_spec.choose_spec) ?_
  have hemp : Finset.Icc (M + 1) (M + 1 - 1) = ∅ := by ext x; simp
  rw [hemp, Finset.sum_empty, add_zero]; exact hpay
theorem trig_close_double_tau_M2_zero_clean (ctx : CaseIICtx) {α₂ β₂ : ℕ}
    (hsum2 : α₂ + β₂ = 3)
    (hlow : ∀ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo5 : ∀ h ∈ Finset.Icc 5 ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F 3 + layerW ctx.F 4 ≤ 2 * ctx.Δ + 2 * tauAB ctx.H α₂ β₂ + ctx.Bonus) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 5 ctx.D then (hzo5 h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 5 ctx.D then (hzo5 h hh).choose_spec.choose else 0
  have hpeel := degree_peel_sum_double_tau_M2_zero (by omega : 4 ≤ ctx.D) hsum2
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
    (fun h hh => by
      simp only [αf, βf, dif_pos hh]
      have hs := (hzo5 h hh).choose_spec.choose_spec
      exact ⟨hs.1, hs.2.1⟩)
  change (∑ h ∈ Finset.Icc 1 2, layerW ctx.F' h) + 2 * tauAB ctx.H α₂ β₂ +
    (∑ h ∈ Finset.Icc 5 ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard at hpeel
  have hlow_sum : ∑ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤ 2 * ctx.Δ + ∑ h ∈ Finset.Icc 1 2, layerW ctx.F' h := by
    calc ∑ h ∈ Finset.Icc 1 2, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 2, (ctx.Δ + layerW ctx.F' h) := Finset.sum_le_sum hlow
      _ = 2 * ctx.Δ + ∑ h ∈ Finset.Icc 1 2, layerW ctx.F' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
  have h5_sum : ∑ h ∈ Finset.Icc 5 ctx.D, layerW ctx.F h ≤
      (ctx.D - 4) * ctx.Δ + ∑ h ∈ Finset.Icc 5 ctx.D, tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc 5 ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 5 ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo5 h hh).choose_spec.choose_spec.2.2)
      _ = (ctx.D - 4) * ctx.Δ + ∑ h ∈ Finset.Icc 5 ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - 5 = ctx.D - 4 := by omega
          rw [this]
  have hsplit : Finset.Icc 1 ctx.D = Finset.Icc 1 2 ∪ insert 3 (insert 4 (Finset.Icc 5 ctx.D)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
  have hd : Disjoint (Finset.Icc 1 2) (insert 3 (insert 4 (Finset.Icc 5 ctx.D))) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc, Finset.mem_insert] at h1 h2; omega
  have hWsum : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      (∑ h ∈ Finset.Icc 1 2, layerW ctx.F h) + layerW ctx.F 3 + layerW ctx.F 4 +
        ∑ h ∈ Finset.Icc 5 ctx.D, layerW ctx.F h := by
    rw [hsplit, Finset.sum_union hd, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
  have hΔsum : 2 * ctx.Δ + 2 * ctx.Δ + (ctx.D - 4) * ctx.Δ = ctx.D * ctx.Δ := by
    have : 2 + 2 + (ctx.D - 4) = ctx.D := by omega
    calc 2 * ctx.Δ + 2 * ctx.Δ + (ctx.D - 4) * ctx.Δ = (2 + 2 + (ctx.D - 4)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega
theorem trig_close_double_tau_M2_skip_clean (ctx : CaseIICtx) {s₃ α₂ β₂ : ℕ}
    (hs5 : 5 ≤ s₃) (hsD : s₃ ≤ ctx.D) (hsum2 : α₂ + β₂ = 3)
    (hlow : ∀ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo_mid : ∀ h ∈ Finset.Icc 5 (s₃ - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi_surp : ∀ h ∈ Finset.Icc (s₃ + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F 3 + layerW ctx.F 4 + layerW ctx.F s₃ ≤
      3 * ctx.Δ + 2 * tauAB ctx.H α₂ β₂ + (∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc 5 (s₃ - 1) then (hzo_mid h h1).choose
    else if h2 : h ∈ Finset.Icc (s₃ + 1) ctx.D then (hhi_surp h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc 5 (s₃ - 1) then (hzo_mid h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s₃ + 1) ctx.D then (hhi_surp h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_double_tau_M2_skip hs5 hsD hsum2
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
    (fun h hh => by simp only [αf, βf, dif_pos hh]; have hs := (hzo_mid h hh).choose_spec.choose_spec; exact ⟨hs.1, hs.2.1⟩)
    (fun h hh => by
      have hni : h ∉ Finset.Icc 5 (s₃ - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi_surp h hh).choose_spec.choose_spec.1)
  change (∑ h ∈ Finset.Icc 1 2, layerW ctx.F' h) + 2 * tauAB ctx.H α₂ β₂ +
    (∑ h ∈ Finset.Icc 5 (s₃ - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard at hpeel
  have hlow_sum : ∑ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤ 2 * ctx.Δ + ∑ h ∈ Finset.Icc 1 2, layerW ctx.F' h := by
    calc ∑ h ∈ Finset.Icc 1 2, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 2, (ctx.Δ + layerW ctx.F' h) := Finset.sum_le_sum hlow
      _ = 2 * ctx.Δ + ∑ h ∈ Finset.Icc 1 2, layerW ctx.F' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
  have hmid_sum : ∑ h ∈ Finset.Icc 5 (s₃ - 1), layerW ctx.F h ≤
      (s₃ - 5) * ctx.Δ + ∑ h ∈ Finset.Icc 5 (s₃ - 1), tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc 5 (s₃ - 1), layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 5 (s₃ - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo_mid h hh).choose_spec.choose_spec.2.2)
      _ = (s₃ - 5) * ctx.Δ + ∑ h ∈ Finset.Icc 5 (s₃ - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s₃ - 1 + 1 - 5 = s₃ - 5 := by omega
          rw [this]
  have hhi_sum : (∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, layerW ctx.F h) + (∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, surpHi h) ≤
      (ctx.D - s₃) * ctx.Δ + ∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, (layerW ctx.F h + surpHi h)
        ≤ ∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by
            have hni : h ∉ Finset.Icc 5 (s₃ - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
            simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi_surp h hh).choose_spec.choose_spec.2)
      _ = (ctx.D - s₃) * ctx.Δ + ∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (s₃ + 1) = ctx.D - s₃ := by omega
          rw [this]
  have hsplit : Finset.Icc 1 ctx.D = Finset.Icc 1 2 ∪ insert 3 (insert 4 (insert s₃ (Finset.Icc 5 (s₃ - 1) ∪ Finset.Icc (s₃ + 1) ctx.D))) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
  have hd1 : Disjoint (Finset.Icc 1 2) (insert 3 (insert 4 (insert s₃ (Finset.Icc 5 (s₃ - 1) ∪ Finset.Icc (s₃ + 1) ctx.D)))) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union] at h1 h2; omega
  have hd2 : Disjoint (Finset.Icc 5 (s₃ - 1)) (Finset.Icc (s₃ + 1) ctx.D) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
  have hWsum : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      (∑ h ∈ Finset.Icc 1 2, layerW ctx.F h) + layerW ctx.F 3 + layerW ctx.F 4 + layerW ctx.F s₃ +
        (∑ h ∈ Finset.Icc 5 (s₃ - 1), layerW ctx.F h) + ∑ h ∈ Finset.Icc (s₃ + 1) ctx.D, layerW ctx.F h := by
    rw [hsplit, Finset.sum_union hd1, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_union hd2]; ring
  have hΔsum : 2 * ctx.Δ + 3 * ctx.Δ + (s₃ - 5) * ctx.Δ + (ctx.D - s₃) * ctx.Δ = ctx.D * ctx.Δ := by
    have : 2 + 3 + (s₃ - 5) + (ctx.D - s₃) = ctx.D := by omega
    calc 2 * ctx.Δ + 3 * ctx.Δ + (s₃ - 5) * ctx.Δ + (ctx.D - s₃) * ctx.Δ =
        (2 + 3 + (s₃ - 5) + (ctx.D - s₃)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega
lemma witness_smart_bRB {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h)
    (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v) :
    ∃ bR bB : ℕ, bR + bB ≤ w.b_star ∧
      (∀ t, t ≤ 2 * w.w_star + 1 → t < w.y_v → (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) < w.x_u →
        layerW ctx.F h + (w.w_star - (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) ∧
      (∀ t, t ≤ 2 * w.w_star + 1 → t < w.x_u → (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) < w.y_v →
        layerW ctx.F h + (w.w_star - (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) ∧
      (∀ t v', w.u ≤ v' → t ≤ 2 * w.w_star + 1 → t < w.y_v →
        2 * w.w_star + 1 - t + (bR - t) + (v' - w.u) * (w.x_u - countGe w.a' v') < (v' + 1) * w.x_u →
        layerW ctx.F h +
            (w.w_star - (2 * w.w_star + 1 - t + (bR - t) + (v' - w.u) * (w.x_u - countGe w.a' v')) / (v' + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) ∧
      (∀ t v', w.v ≤ v' → t ≤ 2 * w.w_star + 1 → t < w.x_u →
        2 * w.w_star + 1 - t + (bB - t) + (v' - w.v) * (w.y_v - countGe w.b' v') < (v' + 1) * w.y_v →
        layerW ctx.F h +
            (w.w_star - (2 * w.w_star + 1 - t + (bB - t) + (v' - w.v) * (w.y_v - countGe w.b' v')) / (v' + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) := by
  obtain ⟨bR, bB, hbRB, hRed, hBlue⟩ :=
    lemma43_smart_bRB w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X) w.hbstar_deg w.hu1 w.hv1
  have hKcard := w.hK_card
  have ⟨hsub, _⟩ := w.hWh_sub_Δ
  have hbase := noTrig_layerW_le_add_tauAB ctx w.hhT w hu2 hv2
  refine ⟨bR, bB, hbRB, ?_, ?_, ?_, ?_⟩
  · intro t ht hty hlt
    have hcap_le : starPackCapGe w.a' w.u (w.K_star.card - t + (bR - t)) ≤
        (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) := by
      rw [hKcard]; exact starPackCapGe_le_div w.a' w.u _
    have hobs := hRed t hu2 (by omega) (lt_of_le_of_lt hcap_le hlt) hty
    change w.x_u + w.y_v ≤ starPackCapGe w.a' w.u (w.K_star.card - t + (bR - t)) + t + 1 +
      tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    omega
  · intro t ht htx hlt
    have hcap_le : starPackCapGe w.b' w.v (w.K_star.card - t + (bB - t)) ≤
        (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) := by
      rw [hKcard]; exact starPackCapGe_le_div w.b' w.v _
    have hobs := hBlue t hv2 (by omega) (lt_of_le_of_lt hcap_le hlt) htx
    change w.x_u + w.y_v ≤ starPackCapGe w.b' w.v (w.K_star.card - t + (bB - t)) + t + 1 +
      tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    omega
  · intro t v' huv' ht hty hlt
    have htier := starPackCapGe_two_tier w.a' huv' (w.K_star.card - t + (bR - t))
    have hcap_le : starPackCapGe w.a' w.u (w.K_star.card - t + (bR - t)) ≤
        (2 * w.w_star + 1 - t + (bR - t) + (v' - w.u) * (w.x_u - countGe w.a' v')) / (v' + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm, ← hKcard]; exact htier
    have hcap_lt : starPackCapGe w.a' w.u (w.K_star.card - t + (bR - t)) < w.x_u := by
      refine lt_of_le_of_lt hcap_le ?_
      rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [hlt]
    have hobs := hRed t hu2 (by omega) hcap_lt hty
    change w.x_u + w.y_v ≤ starPackCapGe w.a' w.u (w.K_star.card - t + (bR - t)) + t + 1 +
      tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    omega
  · intro t v' hvv' ht htx hlt
    have htier := starPackCapGe_two_tier w.b' hvv' (w.K_star.card - t + (bB - t))
    have hcap_le : starPackCapGe w.b' w.v (w.K_star.card - t + (bB - t)) ≤
        (2 * w.w_star + 1 - t + (bB - t) + (v' - w.v) * (w.y_v - countGe w.b' v')) / (v' + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm, ← hKcard]; exact htier
    have hcap_lt : starPackCapGe w.b' w.v (w.K_star.card - t + (bB - t)) < w.y_v := by
      refine lt_of_le_of_lt hcap_le ?_
      rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [hlt]
    have hobs := hBlue t hv2 (by omega) hcap_lt htx
    change w.x_u + w.y_v ≤ starPackCapGe w.b' w.v (w.K_star.card - t + (bB - t)) + t + 1 +
      tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    omega
end Erdos561
end Mod146
section Mod147
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma sum_Icc_split_M_M1 (f : ℕ → ℕ) {M D : ℕ} (hM1 : 1 ≤ M) (hMD : M + 1 ≤ D) :
    ∑ h ∈ Finset.Icc 1 D, f h =
      (∑ h ∈ Finset.Icc 1 M, f h) + f (M + 1) + ∑ h ∈ Finset.Icc (M + 2) D, f h := by
  have h1 : Finset.Icc 1 D = Finset.Icc 1 M ∪ insert (M + 1) (Finset.Icc (M + 2) D) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
  have hd : Disjoint (Finset.Icc 1 M) (insert (M + 1) (Finset.Icc (M + 2) D)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_insert] at hx1 hx2; omega
  have hnot : M + 1 ∉ Finset.Icc (M + 2) D := by simp
  rw [h1, Finset.sum_union hd, Finset.sum_insert hnot]; ring
lemma sum_Icc_split_M_M1_skip (f : ℕ → ℕ) {M s D : ℕ} (hM1 : 1 ≤ M) (hs : M + 2 ≤ s) (hsD : s ≤ D) :
    ∑ h ∈ Finset.Icc 1 D, f h =
      (∑ h ∈ Finset.Icc 1 M, f h) + f (M + 1) +
        (∑ h ∈ Finset.Icc (M + 2) (s - 1), f h) + f s + ∑ h ∈ Finset.Icc (s + 1) D, f h := by
  have h1 : Finset.Icc 1 D =
      Finset.Icc 1 M ∪ insert (M + 1) (insert s (Finset.Icc (M + 2) (s - 1) ∪ Finset.Icc (s + 1) D)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
  have hd1 : Disjoint (Finset.Icc 1 M)
      (insert (M + 1) (insert s (Finset.Icc (M + 2) (s - 1) ∪ Finset.Icc (s + 1) D))) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union] at hx1 hx2; omega
  have hd2 : Disjoint (Finset.Icc (M + 2) (s - 1)) (Finset.Icc (s + 1) D) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hnot1 : M + 1 ∉ insert s (Finset.Icc (M + 2) (s - 1) ∪ Finset.Icc (s + 1) D) := by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
  have hnot2 : s ∉ Finset.Icc (M + 2) (s - 1) ∪ Finset.Icc (s + 1) D := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [h1, Finset.sum_union hd1, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_union hd2]; ring
theorem trig_close_topTau_zero_alpha1 (ctx : CaseIICtx) {M α₀ β₀ : ℕ}
    (hM3 : 3 ≤ M) (hMD : M + 1 ≤ ctx.D) (hsum0 : α₀ + β₀ = M) (hone : α₀ = 1 ∨ β₀ = 1)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F (M + 1) + (if M = 3 then 1 else M / 2 + 1) ≤
      ctx.Δ + tauAB ctx.H α₀ β₀ + ctx.Bonus) : ctx.Goal := by
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_zero_alpha1 (D := ctx.D) hM3 hsum0 hone
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
    (fun h hh => by
      simp only [αf, βf, dif_pos hh]
      have hs := (hzo h hh).choose_spec.choose_spec; exact ⟨hs.1, hs.2.1⟩)
  change (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤
    ctx.H.edgeSet.ncard + (if M = 3 then 1 else M / 2 + 1) at hpeel
  have hlow_sum : ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 M, (ctx.Δ + layerW ctx.F' h) := Finset.sum_le_sum hlow
      _ = M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have hhi_sum : ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h ≤
      (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc (M + 2) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo h hh).choose_spec.choose_spec.2.2)
      _ = (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (M + 2) = ctx.D - (M + 1) := by omega
          rw [this]
  have hWsum := sum_Icc_split_M_M1 (fun h => layerW ctx.F h) (by omega) hMD
  have hΔsum : M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ = ctx.D * ctx.Δ := by
    have : M + 1 + (ctx.D - (M + 1)) = ctx.D := by omega
    calc M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ = (M + 1 + (ctx.D - (M + 1))) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega
theorem trig_close_topTau_zero_alpha_ge3 (ctx : CaseIICtx) {M α₀ β₀ : ℕ}
    (hM5 : 5 ≤ M) (hM7 : M ≤ 7) (hMD : M + 1 ≤ ctx.D)
    (hα2 : 2 ≤ α₀) (hβ2 : 2 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F (M + 1) + 4 ≤ ctx.Δ + tauAB ctx.H α₀ β₀ + ctx.Bonus) : ctx.Goal := by
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_zero_alpha_ge3 (D := ctx.D) hM5 hM7 hα2 hβ2 hsum0
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
    (fun h hh => by
      simp only [αf, βf, dif_pos hh]
      have hs := (hzo h hh).choose_spec.choose_spec; exact ⟨hs.1, hs.2.1⟩)
  change (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + 4 at hpeel
  have hlow_sum : ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 M, (ctx.Δ + layerW ctx.F' h) := Finset.sum_le_sum hlow
      _ = M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have hhi_sum : ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h ≤
      (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc (M + 2) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo h hh).choose_spec.choose_spec.2.2)
      _ = (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (M + 2) = ctx.D - (M + 1) := by omega
          rw [this]
  have hWsum := sum_Icc_split_M_M1 (fun h => layerW ctx.F h) (by omega) hMD
  have hΔsum : M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ = ctx.D * ctx.Δ := by
    have : M + 1 + (ctx.D - (M + 1)) = ctx.D := by omega
    calc M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ = (M + 1 + (ctx.D - (M + 1))) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega
theorem trig_close_topTau_skip_alpha1 (ctx : CaseIICtx) {M s α₀ β₀ : ℕ}
    (hM3 : 3 ≤ M) (hs : M + 2 ≤ s) (hsD : s ≤ ctx.D) (hsum0 : α₀ + β₀ = M) (hone : α₀ = 1 ∨ β₀ = 1)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F (M + 1) + layerW ctx.F s + (if M = 3 then 1 else M / 2 + 1) ≤
      2 * ctx.Δ + tauAB ctx.H α₀ β₀ + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_skip_alpha1 (D := ctx.D) hM3 hs hsum0 hone
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
    (fun h hh => by simp only [αf, βf, dif_pos hh]; have r := (hzo h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by
      have hni : h ∉ Finset.Icc (M + 2) (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.1)
  change (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤
    ctx.H.edgeSet.ncard + (if M = 3 then 1 else M / 2 + 1) at hpeel
  have hlow_sum : ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 M, (ctx.Δ + layerW ctx.F' h) := Finset.sum_le_sum hlow
      _ = M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have hmid_sum : ∑ h ∈ Finset.Icc (M + 2) (s - 1), layerW ctx.F h ≤
      (s - (M + 2)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 2) (s - 1), layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc (M + 2) (s - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo h hh).choose_spec.choose_spec.2.2)
      _ = (s - (M + 2)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s - 1 + 1 - (M + 2) = s - (M + 2) := by omega
          rw [this]
  have hhi_sum : (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) ≤
      (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (s + 1) ctx.D, (layerW ctx.F h + surpHi h)
        ≤ ∑ h ∈ Finset.Icc (s + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by
            have hni : h ∉ Finset.Icc (M + 2) (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
            simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.2)
      _ = (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (s + 1) = ctx.D - s := by omega
          rw [this]
  have hWsum := sum_Icc_split_M_M1_skip (fun h => layerW ctx.F h) (by omega) hs hsD
  have hΔsum : M * ctx.Δ + 2 * ctx.Δ + (s - (M + 2)) * ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have : M + 2 + (s - (M + 2)) + (ctx.D - s) = ctx.D := by omega
    calc M * ctx.Δ + 2 * ctx.Δ + (s - (M + 2)) * ctx.Δ + (ctx.D - s) * ctx.Δ =
        (M + 2 + (s - (M + 2)) + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega
theorem trig_close_topTau_skip_alpha_ge3 (ctx : CaseIICtx) {M s α₀ β₀ : ℕ}
    (hM5 : 5 ≤ M) (hM7 : M ≤ 7) (hs : M + 2 ≤ s) (hsD : s ≤ ctx.D)
    (hα2 : 2 ≤ α₀) (hβ2 : 2 ≤ β₀) (hsum0 : α₀ + β₀ = M)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F (M + 1) + layerW ctx.F s + 4 ≤
      2 * ctx.Δ + tauAB ctx.H α₀ β₀ + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_skip_alpha_ge3 (D := ctx.D) hM5 hM7 hs hα2 hβ2 hsum0
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
    (fun h hh => by simp only [αf, βf, dif_pos hh]; have r := (hzo h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by
      have hni : h ∉ Finset.Icc (M + 2) (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.1)
  change (∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + 4 at hpeel
  have hlow_sum : ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
    calc ∑ h ∈ Finset.Icc 1 M, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 M, (ctx.Δ + layerW ctx.F' h) := Finset.sum_le_sum hlow
      _ = M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW ctx.F' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]; simp
  have hmid_sum : ∑ h ∈ Finset.Icc (M + 2) (s - 1), layerW ctx.F h ≤
      (s - (M + 2)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 2) (s - 1), layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc (M + 2) (s - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo h hh).choose_spec.choose_spec.2.2)
      _ = (s - (M + 2)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s - 1 + 1 - (M + 2) = s - (M + 2) := by omega
          rw [this]
  have hhi_sum : (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) ≤
      (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (s + 1) ctx.D, (layerW ctx.F h + surpHi h)
        ≤ ∑ h ∈ Finset.Icc (s + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by
            have hni : h ∉ Finset.Icc (M + 2) (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
            simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.2)
      _ = (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (s + 1) = ctx.D - s := by omega
          rw [this]
  have hWsum := sum_Icc_split_M_M1_skip (fun h => layerW ctx.F h) (by omega) hs hsD
  have hΔsum : M * ctx.Δ + 2 * ctx.Δ + (s - (M + 2)) * ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have : M + 2 + (s - (M + 2)) + (ctx.D - s) = ctx.D := by omega
    calc M * ctx.Δ + 2 * ctx.Δ + (s - (M + 2)) * ctx.Δ + (ctx.D - s) * ctx.Δ =
        (M + 2 + (s - (M + 2)) + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega
theorem noTrig_close_single_M1 (ctx : CaseIICtx) (htop : CaseIITopData ctx) {M : ℕ}
    (hM2 : 2 ≤ M) (hMD : M + 1 ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (w : TrappedWitness ctx (M + 1)) (hNT : IsNoTrigBounded w)
    (hnotZO : ¬ IsZOCovered ctx (M + 1)) : ctx.Goal := by
  have hD5 := ctx.hD5
  have hbon1 := ctx.hBonus_pos
  have hbon2 : 1 ≤ w.b_star → 2 ≤ ctx.Bonus := fun hb1 =>
    le_trans (htop.hb_pos_Ks2 (le_trans hb1 (List.le_sum_of_mem (List.mem_map_of_mem w.hK)))) ctx.hBonus_ge
  have hKb := ctx.hK_bounds w.hK
  have ⟨hWh_sub, hWh_pos⟩ := w.hWh_sub_Δ
  have hsum_xy : w.w_star + 2 ≤ w.x_u + w.y_v := by omega
  have hu2_ge : 2 ≤ w.u := hNT.1
  have hv2_ge : 2 ≤ w.v := hNT.2.1
  have huv_eq : w.u + w.v = M + 2 := w.huv
  have hnotEE : ¬ (Even (w.u - 1) ∧ Even (w.v - 1)) := fun hEE =>
    hnotZO ⟨w.u - 1, w.v - 1, by omega, Or.inr (Or.inr hEE),
      noTrig_layerW_le_add_tauAB ctx w.hhT w hNT.1 hNT.2.1⟩
  by_cases hM2eq : M = 2
  · subst hM2eq
    have hu2 : w.u = 2 := by omega
    have hv2 : w.v = 2 := by omega
    have htau3 : layerW ctx.F 3 ≤ ctx.Δ + tauAB ctx.H 1 1 := by
      have h1 := noTrig_layerW_le_add_tauAB ctx w.hhT w hNT.1 hNT.2.1
      rwa [hu2, hv2] at h1
    have htau2 : ∃ α₂ β₂, α₂ + β₂ = 1 ∧ layerW ctx.F 2 ≤ ctx.Δ + tauAB ctx.H α₂ β₂ := by
      by_cases hp : 1 ≤ layerW ctx.F' 2
      · obtain ⟨α₂, β₂, hs, hle⟩ := layerW_le_tauAB_of_arrowsFam ctx.hF'_val ctx.hH_arr le_rfl hp
        exact ⟨α₂, β₂, hs, le_trans (hlow 2 (by simp)) (by omega)⟩
      · exact ⟨0, 1, rfl, le_trans (hlow 2 (by simp)) (by omega)⟩
    obtain ⟨α₂, β₂, hsum2, hW2⟩ := htau2
    let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 4 ctx.D then (hzo h hh).choose else 0
    let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 4 ctx.D then (hzo h hh).choose_spec.choose else 0
    have hpeel := degree_peel_sum_M1_plus_tau11 (D := ctx.D) (by omega) hsum2
      ctx.hn ctx.hm ctx.hS' ctx.hH_arr αf βf
      (fun h hh => by simp only [αf, βf, dif_pos hh]; have r := (hzo h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    change layerW ctx.F' 1 + tauAB ctx.H α₂ β₂ + tauAB ctx.H 1 1 +
      (∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + 1 at hpeel
    have hW1 := hlow 1 (by simp)
    have hhi_sum : ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h ≤
        (ctx.D - 3) * ctx.Δ + ∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h) := by
      calc ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h
          ≤ ∑ h ∈ Finset.Icc 4 ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
            Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo h hh).choose_spec.choose_spec.2.2)
        _ = (ctx.D - 3) * ctx.Δ + ∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
            have : ctx.D + 1 - 4 = ctx.D - 3 := by omega
            rw [this]
    have hsplit : Finset.Icc 1 ctx.D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 ctx.D))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hWsum : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
        layerW ctx.F 1 + layerW ctx.F 2 + layerW ctx.F 3 + ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h := by
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
    have hΔsum : 3 * ctx.Δ + (ctx.D - 3) * ctx.Δ = ctx.D * ctx.Δ := by
      have : 3 + (ctx.D - 3) = ctx.D := by omega
      calc 3 * ctx.Δ + (ctx.D - 3) * ctx.Δ = (3 + (ctx.D - 3)) * ctx.Δ := by ring
        _ = ctx.D * ctx.Δ := by rw [this]
    have he := ctx.he_tot
    have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
    unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega
  by_cases hM3eq : M = 3
  · subst hM3eq
    have htau := noTrig_layerW_le_add_tauAB ctx w.hhT w hNT.1 hNT.2.1
    refine trig_close_topTau_zero_alpha1 ctx (α₀ := w.u - 1) (β₀ := w.v - 1) le_rfl hMD (by omega)
      (by omega) hlow hzo ?_
    simp only [↓reduceIte]; omega
  have hM4 : 4 ≤ M := by omega
  have hM22 : M ≤ 22 := by
    have h23 := noTrig_h_le_23 (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v) (h := M + 1)
      (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
      hNT.1 hNT.2.1 w.huv hNT.2.2.1 hNT.2.2.2 hsum_xy
    omega
  by_cases hE_le_bon : layerW ctx.F (M + 1) ≤ ctx.Δ + ctx.Bonus
  · refine trig_close_skip_one ctx (by omega) le_rfl hMD hlow
      (fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose else 0)
      (fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose_spec.choose else 0)
      (fun _ => 0)
      (fun h hh => by simp at hh)
      (fun h hh => by
        simp only [dif_pos hh, add_zero]
        have r := (hzo h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.2⟩) ?_
    simp only [Finset.sum_const_zero, add_zero]; exact hE_le_bon
  have hE_gt : ctx.Bonus < w.x_u + w.y_v - 1 - w.w_star := by omega
  have htau_base := noTrig_layerW_le_add_tauAB ctx w.hhT w hNT.1 hNT.2.1
  obtain ⟨bR, bB, hbRB, hRed, hBlue, _, _⟩ := witness_smart_bRB w hNT.1 hNT.2.1
  by_cases hu2 : w.u = 2 ∨ w.v = 2
  · refine trig_close_topTau_zero_alpha1 ctx (α₀ := w.u - 1) (β₀ := w.v - 1) (by omega) hMD (by omega)
      (by rcases hu2 with h | h <;> omega) hlow hzo ?_
    rw [if_neg (by omega : M ≠ 3)]
    rcases hu2 with hu2eq | hv2eq
    · have hvM : w.v = M := by omega
      have hx3 : w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / 3 := by simpa [hu2eq] using hNT.2.2.1
      have hyM : w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / (M + 1) := by simpa [hvM] using hNT.2.2.2
      have har := noTrig_singleBad_surp_u2 (w := w.w_star) (b := w.b_star) (M := M) (x := w.x_u) (y := w.y_v)
        (bonus := ctx.Bonus) hKb.2.2.1 (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        hM4 hM22 hbon1 hbon2 hx3 hyM hE_gt hbRB
      rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · omega
      · have hs := hRed t ht1 ht2 (by rw [hu2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) = (2 * w.w_star + 1 - t + (bR - t)) / 3 := by rw [hu2eq]
        rw [hd] at hs; omega
      · have hs := hBlue t ht1 ht2 (by rw [hvM]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) = (2 * w.w_star + 1 - t + (bB - t)) / (M + 1) := by rw [hvM]
        rw [hd] at hs; omega
    · have huM : w.u = M := by omega
      have hy3 : w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / 3 := by simpa [hv2eq] using hNT.2.2.2
      have hxM : w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / (M + 1) := by simpa [huM] using hNT.2.2.1
      have har := noTrig_singleBad_surp_u2 (w := w.w_star) (b := w.b_star) (M := M) (x := w.y_v) (y := w.x_u)
        (bonus := ctx.Bonus) hKb.2.2.1 (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        hM4 hM22 hbon1 hbon2 hy3 hxM (by omega) (by omega : bB + bR ≤ w.b_star)
      rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · omega
      · have hs := hBlue t ht1 ht2 (by rw [hv2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) = (2 * w.w_star + 1 - t + (bB - t)) / 3 := by rw [hv2eq]
        rw [hd] at hs; omega
      · have hs := hRed t ht1 ht2 (by rw [huM]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) = (2 * w.w_star + 1 - t + (bR - t)) / (M + 1) := by rw [huM]
        rw [hd] at hs; omega
  · have hu3 : 3 ≤ w.u := by omega
    have hv3 : 3 ≤ w.v := by omega
    have hpairs := noTrig_ge3_ge3_pairs (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v)
      (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
      hu3 hv3 hnotEE hNT.2.2.1 hNT.2.2.2 hsum_xy
    have hM5 : 5 ≤ M := by omega
    have hM7 : M ≤ 7 := by
      rcases hpairs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    refine trig_close_topTau_zero_alpha_ge3 ctx (α₀ := w.u - 1) (β₀ := w.v - 1) hM5 hM7 hMD (by omega) (by omega) (by omega) hlow hzo ?_
    rcases hpairs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have har := noTrig_singleBad_surp_ge3 (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v)
        (x := w.x_u) (y := w.y_v) (bonus := ctx.Bonus) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        (Or.inl ⟨h1, h2⟩) hbon1 hbon2 hNT.2.2.1 hNT.2.2.2 hE_gt hbRB
      rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · omega
      · have hs := hRed t ht1 ht2 ht3; omega
      · have hs := hBlue t ht1 ht2 ht3; omega
    · have har := noTrig_singleBad_surp_ge3 (w := w.w_star) (b := w.b_star) (u := w.v) (v := w.u)
        (x := w.y_v) (y := w.x_u) (bonus := ctx.Bonus) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        (Or.inl ⟨h2, h1⟩) hbon1 hbon2 hNT.2.2.2 hNT.2.2.1 (by omega) (by omega : bB + bR ≤ w.b_star)
      rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · omega
      · have hs := hBlue t ht1 ht2 ht3; omega
      · have hs := hRed t ht1 ht2 ht3; omega
    · have har := noTrig_singleBad_surp_ge3 (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v)
        (x := w.x_u) (y := w.y_v) (bonus := ctx.Bonus) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        (Or.inr (Or.inl ⟨h1, h2⟩)) hbon1 hbon2 hNT.2.2.1 hNT.2.2.2 hE_gt hbRB
      rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · omega
      · have hs := hRed t ht1 ht2 ht3; omega
      · have hs := hBlue t ht1 ht2 ht3; omega
    · have har := noTrig_singleBad_surp_ge3 (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v)
        (x := w.x_u) (y := w.y_v) (bonus := ctx.Bonus) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        (Or.inr (Or.inr ⟨h1, h2⟩)) hbon1 hbon2 hNT.2.2.1 hNT.2.2.2 hE_gt hbRB
      rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · omega
      · have hs := hRed t ht1 ht2 ht3; omega
      · have hs := hBlue t ht1 ht2 ht3; omega
    · have har := noTrig_singleBad_surp_ge3 (w := w.w_star) (b := w.b_star) (u := w.v) (v := w.u)
        (x := w.y_v) (y := w.x_u) (bonus := ctx.Bonus) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        (Or.inr (Or.inr ⟨h2, h1⟩)) hbon1 hbon2 hNT.2.2.2 hNT.2.2.1 (by omega) (by omega : bB + bR ≤ w.b_star)
      rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · omega
      · have hs := hBlue t ht1 ht2 ht3; omega
      · have hs := hRed t ht1 ht2 ht3; omega
lemma first_not_isZOCovered {ctx : CaseIICtx} {lo hi : ℕ}
    (hlo_pos : 1 ≤ lo) (hex : ¬ ∀ h ∈ Finset.Icc lo hi, IsZOCovered ctx h) :
    ∃ s ∈ Finset.Icc lo hi, ¬ IsZOCovered ctx s ∧
      ∀ h ∈ Finset.Icc lo (s - 1), IsZOCovered ctx h := by
  push Not at hex
  have hs := Nat.find_spec hex
  refine ⟨Nat.find hex, hs.1, hs.2, ?_⟩
  intro h hh
  by_contra hn
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hh
  have hspos : 0 < Nat.find hex := lt_of_lt_of_le hlo_pos (Finset.mem_Icc.mp hs.1).1
  have hmem : h ∈ Finset.Icc lo hi := Finset.mem_Icc.mpr ⟨hlo, by have := (Finset.mem_Icc.mp hs.1).2; omega⟩
  have := Nat.find_min' hex ⟨hmem, hn⟩
  omega
lemma bounded_skip_payment_ge6 {ctx : CaseIICtx} (htop : CaseIITopData ctx) {M : ℕ}
    (hM5 : 5 ≤ M) (w : TrappedWitness ctx (M + 1)) (hNT : IsNoTrigBounded w)
    (hnotEE : ¬ (Even (w.u - 1) ∧ Even (w.v - 1))) :
    ((w.u = 2 ∨ w.v = 2) ∧ 2 * layerW ctx.F (M + 1) + (M / 2 + 1) ≤
      2 * ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1) + ctx.Bonus) ∨
    (3 ≤ w.u ∧ 3 ≤ w.v ∧ M ≤ 7 ∧ 2 * layerW ctx.F (M + 1) + 4 ≤
      2 * ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1) + ctx.Bonus) := by
  have hKb := ctx.hK_bounds w.hK
  have ⟨hWh_sub, hWh_pos⟩ := w.hWh_sub_Δ
  have hsum_xy : w.w_star + 2 ≤ w.x_u + w.y_v := by omega
  have hbon1 := ctx.hBonus_pos
  have hbon2 : 1 ≤ w.b_star → 2 ≤ ctx.Bonus := fun hb1 =>
    le_trans (htop.hb_pos_Ks2 (le_trans hb1 (List.le_sum_of_mem (List.mem_map_of_mem w.hK)))) ctx.hBonus_ge
  have hu2_ge : 2 ≤ w.u := hNT.1
  have hv2_ge : 2 ≤ w.v := hNT.2.1
  have huv_eq : w.u + w.v = M + 2 := w.huv
  have hM22 : M ≤ 22 := by
    have h23 := noTrig_h_le_23 (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v) (h := M + 1)
      (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
      hNT.1 hNT.2.1 w.huv hNT.2.2.1 hNT.2.2.2 hsum_xy
    omega
  obtain ⟨bR, bB, hbRB, hRed, hBlue, _, _⟩ := witness_smart_bRB w hNT.1 hNT.2.1
  by_cases hu2 : w.u = 2 ∨ w.v = 2
  · refine Or.inl ⟨hu2, ?_⟩
    have htau_base := noTrig_layerW_le_add_tauAB ctx w.hhT w hNT.1 hNT.2.1
    by_cases hu2eq : w.u = 2
    · have hvM : w.v = M := by omega
      have hx3 : w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / 3 := by simpa [hu2eq] using hNT.2.2.1
      have hyM : w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / (M + 1) := by simpa [hvM] using hNT.2.2.2
      have har := noTrig_ge6_skip_surp_u2 (w := w.w_star) (b := w.b_star) (M := M)
        (x := w.x_u) (y := w.y_v) (bonus := ctx.Bonus) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        hM5 hM22 hbon1 hbon2 hx3 hyM hsum_xy hbRB
      rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · omega
      · have hs := hRed t ht1 ht2 (by rw [hu2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) = (2 * w.w_star + 1 - t + (bR - t)) / 3 := by rw [hu2eq]
        rw [hd] at hs; omega
      · have hs := hBlue t ht1 ht2 (by rw [hvM]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) = (2 * w.w_star + 1 - t + (bB - t)) / (M + 1) := by rw [hvM]
        rw [hd] at hs; omega
    · have hv2eq : w.v = 2 := by rcases hu2 with h | h; exact absurd h hu2eq; exact h
      have huM : w.u = M := by omega
      have hy3 : w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / 3 := by simpa [hv2eq] using hNT.2.2.2
      have hxM : w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / (M + 1) := by simpa [huM] using hNT.2.2.1
      have har := noTrig_ge6_skip_surp_u2 (w := w.w_star) (b := w.b_star) (M := M)
        (x := w.y_v) (y := w.x_u) (bonus := ctx.Bonus) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        hM5 hM22 hbon1 hbon2 hy3 hxM (by omega) (by omega : bB + bR ≤ w.b_star)
      rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · omega
      · have hs := hBlue t ht1 ht2 (by rw [hv2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) = (2 * w.w_star + 1 - t + (bB - t)) / 3 := by rw [hv2eq]
        rw [hd] at hs; omega
      · have hs := hRed t ht1 ht2 (by rw [huM]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) = (2 * w.w_star + 1 - t + (bR - t)) / (M + 1) := by rw [huM]
        rw [hd] at hs; omega
  · have hu3 : 3 ≤ w.u := by omega
    have hv3 : 3 ≤ w.v := by omega
    have hpairs := noTrig_ge3_ge3_pairs (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v)
      (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
      hu3 hv3 hnotEE hNT.2.2.1 hNT.2.2.2 hsum_xy
    have hM7 : M ≤ 7 := by
      rcases hpairs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    refine Or.inr ⟨hu3, hv3, hM7, ?_⟩
    have htau_base := noTrig_layerW_le_add_tauAB ctx w.hhT w hNT.1 hNT.2.1
    have har := noTrig_ge6_skip_surp_ge3 (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v)
      (x := w.x_u) (y := w.y_v) (bonus := ctx.Bonus) hKb.2.2.1
      (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
      hpairs hbon1 hbon2 hNT.2.2.1 hNT.2.2.2 hsum_xy hbRB
    rcases har with htriv | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
    · omega
    · have hs := hRed t ht1 ht2 ht3; omega
    · have hs := hBlue t ht1 ht2 ht3; omega
lemma noTrig_close_ge6_at_M1_noEE (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hnoFB : ¬ HasFitBdry ctx) {M s₂ : ℕ}
    (hM5 : 5 ≤ M) (hs₂_lo : M + 2 ≤ s₂) (hs₂_D : s₂ ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo_mid : ∀ h ∈ Finset.Icc (M + 2) (s₂ - 1), IsZOCovered ctx h)
    (w : TrappedWitness ctx (M + 1)) (hNT : IsNoTrigBounded w)
    (hnotEE : ¬ (Even (w.u - 1) ∧ Even (w.v - 1))) : ctx.Goal := by
  have hhi_tau : ∀ h ∈ Finset.Icc (s₂ + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + 0 ≤ ctx.Δ + tauAB ctx.H α β := by
    intro h hh
    obtain ⟨α, β, hs, hle⟩ := trig_all_hasTauBound ctx hnoFB
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
    exact ⟨α, β, hs, by omega⟩
  have hWs₂_le : layerW ctx.F s₂ ≤ layerW ctx.F (M + 1) :=
    layerW_shiftFam_antitone ctx.hn ctx.hm ctx.hS (by omega) (by omega)
  have hu := hNT.1
  have hv := hNT.2.1
  have huv := w.huv
  rcases bounded_skip_payment_ge6 htop hM5 w hNT hnotEE with ⟨hu2, hp⟩ | ⟨hu3, hv3, hM7, hp⟩
  · refine trig_close_topTau_skip_alpha1 ctx (α₀ := w.u - 1) (β₀ := w.v - 1) (by omega) hs₂_lo hs₂_D (by omega)
      (by rcases hu2 with h | h <;> omega) hlow hzo_mid (fun _ => 0) hhi_tau ?_
    simp only [Finset.sum_const_zero, add_zero]
    rw [if_neg (by omega : M ≠ 3)]
    omega
  · refine trig_close_topTau_skip_alpha_ge3 ctx (α₀ := w.u - 1) (β₀ := w.v - 1) hM5 hM7 hs₂_lo hs₂_D (by omega) (by omega)
      (by omega) hlow hzo_mid (fun _ => 0) hhi_tau ?_
    simp only [Finset.sum_const_zero, add_zero]
    omega
end Erdos561
end Mod147
section Mod148
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma TrappedWitness.original_counts {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) :
    countGe w.a w.u = w.W₁ + w.x_u ∧ countGe w.b w.v = w.W₂ + ctx.X.card + w.y_v := by
  have red := ns_countGe_drop_antitone w.ha.2.2 w.W₁ w.u
  have blue := ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) w.v
  change w.x_u = countGe w.a w.u - w.W₁ at red
  change w.y_v = countGe w.b w.v - (w.W₂ + ctx.X.card) at blue
  have red_pos : ctx.X.card + 2 ≤ w.x_u := w.hxu_lo
  have blue_pos : 2 ≤ w.y_v := w.hyv_lo
  omega
theorem trappedWitness_transfer_to_larger_K {ctx : CaseIICtx} {h : ℕ}
    (w : TrappedWitness ctx h) {K' : Finset (Fin ctx.N)} (hK' : K' ∈ ctx.Ks)
    (hcard : w.K_star.card ≤ K'.card) :
    ∃ w' : TrappedWitness ctx h,
      w'.K_star = K' ∧ w'.a = w.a ∧ w'.b = w.b ∧ w'.u = w.u ∧ w'.v = w.v ∧
      ((w'.x_u = w.x_u + (K'.card / 2 - w.w_star) ∧ w'.y_v = w.y_v) ∨
       (w'.x_u = w.x_u ∧ w'.y_v = w.y_v + (K'.card / 2 - w.w_star))) := by
  by_cases heq : K' = w.K_star
  · subst heq
    refine ⟨w, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨?_, rfl⟩⟩
    change w.x_u = w.x_u + (w.w_star - w.w_star); omega
  have hodd_w := ctx.hodd w.K_star w.hK
  have hodd_K' := ctx.hodd K' hK'
  have hdw : w.w_star ≤ K'.card / 2 := by
    change w.K_star.card / 2 ≤ K'.card / 2; omega
  set δ := K'.card / 2 - w.w_star
  have hK'm : K' ∈ ctx.Ks.toFinset.erase w.K_star :=
    Finset.mem_erase.mpr ⟨heq, List.mem_toFinset.mpr hK'⟩
  obtain ⟨hca_eq, hcb_eq⟩ := w.original_counts
  by_cases hK'1 : K' ∈ w.Ks₁
  · set Ks₁' := insert w.K_star (w.Ks₁.erase K')
    have hKnot : w.K_star ∉ w.Ks₁.erase K' := fun hm =>
      (Finset.mem_erase.mp (w.hKs₁ (Finset.mem_erase.mp hm).2)).1 rfl
    have hKs₁'_sub : Ks₁' ⊆ ctx.Ks.toFinset.erase K' := by
      intro K hK
      rcases Finset.mem_insert.mp hK with rfl | hKe
      · exact Finset.mem_erase.mpr ⟨Ne.symm heq, List.mem_toFinset.mpr w.hK⟩
      · rcases Finset.mem_erase.mp hKe with ⟨hne, hKm⟩
        exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_erase.mp (w.hKs₁ hKm)).2⟩
    have hW₁'_eq : (∑ K ∈ Ks₁', K.card / 2) + K'.card / 2 = w.W₁ + w.w_star := by
      rw [Finset.sum_insert hKnot]
      have h1 := Finset.add_sum_erase w.Ks₁ (fun K => K.card / 2) hK'1
      dsimp only [TrappedWitness.W₁, TrappedWitness.w_star]; omega
    have hW₂_set : (ctx.Ks.toFinset.erase K') \ Ks₁' = (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁ := by
      ext K
      simp only [Ks₁', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨fun h => h3 (Or.inl h), h2⟩, fun hm => h3 (Or.inr ⟨h1, hm⟩)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨fun h => h3 (h ▸ hK'1), h2⟩, ?_⟩
        rintro (rfl | ⟨_, hm⟩)
        · exact h1 rfl
        · exact h3 hm
    have hW₂'_eq : ∑ K ∈ (ctx.Ks.toFinset.erase K') \ Ks₁', K.card / 2 = w.W₂ := by
      rw [hW₂_set]; rfl
    have hsumΔ' : (∑ K ∈ Ks₁', K.card / 2) + K'.card / 2 +
        (∑ K ∈ (ctx.Ks.toFinset.erase K') \ Ks₁', K.card / 2) + ctx.X.card = ctx.Δ := by
      rw [hW₂'_eq]; have := w.hsumΔ
      dsimp only [TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star] at hW₁'_eq ⊢; omega
    have hxu' : countGe (w.a.drop (∑ K ∈ Ks₁', K.card / 2)) w.u = w.x_u + δ := by
      rw [ns_countGe_drop_antitone w.ha.2.2, hca_eq]; omega
    have hyv' : countGe (w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase K') \ Ks₁', K.card / 2) + ctx.X.card)) w.v = w.y_v := by
      rw [hW₂'_eq]; rfl
    refine ⟨{
      hhT := w.hhT, a := w.a, b := w.b, hmem := w.hmem, u := w.u, v := w.v,
      hu1 := w.hu1, hv1 := w.hv1, huv := w.huv,
      K_star := K', hK := hK', Ks₁ := Ks₁', hKs₁ := hKs₁'_sub, hsumΔ := hsumΔ',
      hxu_lo := by rw [hxu']; have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega,
      hxu_hi := by rw [hxu']; have := w.hxu_hi; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁, TrappedWitness.w_star, δ] at hdw ⊢; omega,
      hyv_lo := by rw [hyv']; exact w.hyv_lo,
      hyv_hi := by rw [hyv']; have := w.hyv_hi; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂, TrappedWitness.w_star] at hdw ⊢; omega,
      hWh := by
        rw [hW₂'_eq, hxu']; have := w.hWh; have := w.hxu_lo; have := w.hyv_lo
        dsimp only [TrappedWitness.x_u, TrappedWitness.y_v, TrappedWitness.a', TrappedWitness.b',
          TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star, δ] at hW₁'_eq hdw ⊢; omega,
      hW'_lt := by
        rw [hxu', hyv']; have := w.hW'_lt
        dsimp only [TrappedWitness.x_u, TrappedWitness.y_v, TrappedWitness.a', TrappedWitness.b',
          TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star, δ] at hdw ⊢; omega,
      hW'_w := by have := w.hW'_w; dsimp only [TrappedWitness.w_star] at hdw; omega,
      hWh_hi := by have := w.hWh_hi; dsimp only [TrappedWitness.w_star] at hdw; omega
    }, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨by simpa [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁] using hxu',
      by simpa [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] using hyv'⟩⟩
  · have hK'2 : K' ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁ := Finset.mem_sdiff.mpr ⟨hK'm, hK'1⟩
    have hKs₁_sub' : w.Ks₁ ⊆ ctx.Ks.toFinset.erase K' := fun K hK =>
      Finset.mem_erase.mpr ⟨fun h => hK'1 (h ▸ hK), (Finset.mem_erase.mp (w.hKs₁ hK)).2⟩
    have hW₂_set : (ctx.Ks.toFinset.erase K') \ w.Ks₁ =
        insert w.K_star (((ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁).erase K') := by
      ext K
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        by_cases hKw : K = w.K_star
        · exact Or.inl hKw
        · exact Or.inr ⟨h1, ⟨hKw, h2⟩, h3⟩
      · rintro (rfl | ⟨h1, ⟨_, h2⟩, h3⟩)
        · exact ⟨⟨Ne.symm heq, List.mem_toFinset.mpr w.hK⟩, fun hm =>
            (Finset.mem_erase.mp (w.hKs₁ hm)).1 rfl⟩
        · exact ⟨⟨h1, h2⟩, h3⟩
    have hWnot : w.K_star ∉ ((ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁).erase K' := fun hm =>
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hm).2).1).1 rfl
    have hW₂'_eq : (∑ K ∈ (ctx.Ks.toFinset.erase K') \ w.Ks₁, K.card / 2) + K'.card / 2 = w.W₂ + w.w_star := by
      rw [hW₂_set, Finset.sum_insert hWnot]
      have h1 := Finset.add_sum_erase ((ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁) (fun K => K.card / 2) hK'2
      dsimp only [TrappedWitness.W₂, TrappedWitness.w_star]; omega
    have hsumΔ' : (∑ K ∈ w.Ks₁, K.card / 2) + K'.card / 2 +
        (∑ K ∈ (ctx.Ks.toFinset.erase K') \ w.Ks₁, K.card / 2) + ctx.X.card = ctx.Δ := by
      have := w.hsumΔ
      dsimp only [TrappedWitness.W₂, TrappedWitness.w_star] at hW₂'_eq ⊢; omega
    have hyv' : countGe (w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase K') \ w.Ks₁, K.card / 2) + ctx.X.card)) w.v =
        w.y_v + δ := by
      rw [ns_countGe_drop_antitone w.hb.2.2, hcb_eq]; omega
    refine ⟨{
      hhT := w.hhT, a := w.a, b := w.b, hmem := w.hmem, u := w.u, v := w.v,
      hu1 := w.hu1, hv1 := w.hv1, huv := w.huv,
      K_star := K', hK := hK', Ks₁ := w.Ks₁, hKs₁ := hKs₁_sub', hsumΔ := hsumΔ',
      hxu_lo := w.hxu_lo,
      hxu_hi := by have := w.hxu_hi; dsimp only [TrappedWitness.w_star] at hdw; omega,
      hyv_lo := by rw [hyv']; have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega,
      hyv_hi := by
        rw [hyv']; have := w.hyv_hi; have h1 := w.hxu_lo; have h2 := w.hxu_hi
        dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂, TrappedWitness.w_star, δ] at hdw ⊢; omega,
      hWh := by
        rw [hyv']; have := w.hWh
        dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂, TrappedWitness.w_star, δ] at hW₂'_eq hdw ⊢
        have := w.hxu_lo; have := w.hxu_hi; omega,
      hW'_lt := by
        rw [hyv']; have := w.hW'_lt
        dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂, TrappedWitness.w_star, δ] at hdw ⊢; omega,
      hW'_w := by have := w.hW'_w; dsimp only [TrappedWitness.w_star] at hdw; omega,
      hWh_hi := by have := w.hWh_hi; dsimp only [TrappedWitness.w_star] at hdw; omega
    }, rfl, rfl, rfl, rfl, rfl, Or.inr ⟨rfl, by simpa [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] using hyv'⟩⟩
theorem untrapped_no_dom {ctx : CaseIICtx} {h₁ x₁ c₁ : ℕ} (w₁ : TrappedWitness ctx h₁)
    (hx₁S : x₁ ∈ ctx.S) (hc₁ : c₁ ≤ ctx.k)
    (ha₁ : w₁.a = dropSeqIter (ctx.n.drop x₁) c₁)
    (hb₁ : w₁.b = dropSeqIter (ctx.m.drop (ctx.d - x₁)) (ctx.k - c₁))
    {z' U' V' : ℕ} (hz' : z' ∈ ctx.S')
    (hAn : z' < countGe ctx.n U') (hBm : ctx.d + ctx.Δ - z' < countGe ctx.m V') :
    ¬ (w₁.u + c₁ ≤ U' ∧ w₁.v + (ctx.k - c₁) ≤ V') := by
  rintro ⟨hU, hV⟩
  have hx₁d := ctx.hS x₁ hx₁S
  have hca : countGe ctx.n (w₁.u + c₁) = x₁ + w₁.W₁ + w₁.x_u := by
    have h1 : w₁.x_u = countGe ctx.n (w₁.u + c₁) - (x₁ + w₁.W₁) := by
      dsimp only [TrappedWitness.x_u, TrappedWitness.a']
      rw [ns_countGe_drop_antitone w₁.ha.2.2, ha₁, caseII_countGe_dropSeqIter _ c₁ w₁.u w₁.hu1,
        ns_countGe_drop_antitone ctx.hn.2.2]; omega
    have h2 : 2 ≤ w₁.x_u := by have := w₁.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
    omega
  have hcb : countGe ctx.m (w₁.v + (ctx.k - c₁)) = (ctx.d - x₁) + w₁.W₂ + ctx.X.card + w₁.y_v := by
    have h1 : w₁.y_v = countGe ctx.m (w₁.v + (ctx.k - c₁)) - ((ctx.d - x₁) + w₁.W₂ + ctx.X.card) := by
      dsimp only [TrappedWitness.y_v, TrappedWitness.b']
      rw [ns_countGe_drop_antitone w₁.hb.2.2, hb₁, caseII_countGe_dropSeqIter _ (ctx.k - c₁) w₁.v w₁.hv1,
        ns_countGe_drop_antitone ctx.hm.2.2]; omega
    have h2 : 2 ≤ w₁.y_v := w₁.hyv_lo
    omega
  have hU'le : countGe ctx.n U' ≤ countGe ctx.n (w₁.u + c₁) := countGe_antitone_val ctx.n hU
  have hV'le : countGe ctx.m V' ≤ countGe ctx.m (w₁.v + (ctx.k - c₁)) := countGe_antitone_val ctx.m hV
  have hh₁ := w₁.hh_bounds
  have hge := layerW_shiftFam_ge_of_UV ctx.hn ctx.hm ctx.hS' hz' (by omega : 1 ≤ h₁)
    (by have := w₁.hu1; omega) (by have := w₁.hv1; omega)
    (by have := w₁.huv; omega : (w₁.u + c₁) + (w₁.v + (ctx.k - c₁)) = h₁ + ctx.k + 1)
    (lt_of_lt_of_le hAn hU'le) (lt_of_lt_of_le hBm hV'le)
  have hΔ := w₁.hsumΔ
  have ⟨hWh, hlt⟩ := w₁.hWh_sub_Δ
  change _ ≤ layerW ctx.F' h₁ at hge
  dsimp only [TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star] at hca hcb hWh ⊢
  omega
theorem witness_multi_triggered_red {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h)
    (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v)
    (htrig : (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.u + 1) < w.x_u) :
    (layerW ctx.F h - ctx.Δ) +
      (w.w_star - (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.u + 1)) ≤
        tauAB ctx.H (w.u - 1) (w.v - 1) ∧
    (∀ K₂ ∈ ctx.Ks, K₂ ≠ w.K_star →
      (layerW ctx.F h - ctx.Δ) +
        (w.w_star + (K₂.card / 2 - gap2Q (K₂.card / 2) (bdryDef ctx.G ctx.D K₂) 2) -
          (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.u + 1)) ≤
        tauAB ctx.H (w.u - 1) (w.v - 1)) := by
  have hKcard := w.hK_card
  have ⟨hsub, _⟩ := w.hWh_sub_Δ
  have hcap_le : starPackCapGe w.a' w.u (w.K_star.card - 0 + (noTrigBCap w.b_star w.u w.v - 0)) ≤
      (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.u + 1) := by
    rw [Nat.sub_zero, Nat.sub_zero, hKcard]; exact starPackCapGe_le_div w.a' w.u _
  have hy_pos : 0 < w.y_v := by
    have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
  have hsingle : (layerW ctx.F h - ctx.Δ) +
      (w.w_star - (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.u + 1)) ≤
      tauAB ctx.H (w.u - 1) (w.v - 1) := by
    have hobs := lemma43_split_pack_obstruction_smart (t := 0) w.ha w.hb w.hArr w.hK w.hKs₁
      (X := ctx.X) w.hbstar_deg hu2 w.hv1 (Nat.zero_le _)
      (by change starPackCapGe w.a' w.u _ < w.x_u; omega) hy_pos
    dsimp only at hobs
    have hxu_le : w.x_u ≤ w.w_star := w.hxu_hi
    change w.x_u + w.y_v ≤ starPackCapGe w.a' w.u _ + 0 + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    omega
  refine ⟨hsingle, fun K₂ hK₂ hne => ?_⟩
  let Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let Q₁ := ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)
  let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)
  have gains := component_partition_gain ctx w.hK w.hKs₁ hu2 hv2
  have hQ₁_le : Q₁ ≤ w.W₁ := gains.1
  have hQ₂_le : Q₂ ≤ w.W₂ := gains.2.1
  have hG_ge : K₂.card / 2 - gap2Q (K₂.card / 2) (bdryDef ctx.G ctx.D K₂) 2 ≤ (w.W₁ - Q₁) + (w.W₂ - Q₂) :=
    gains.2.2.1 K₂ hK₂ hne
  have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
    fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
  obtain ⟨hca, hcb⟩ := w.original_counts
  have hcap_a : starPackCapGe w.a w.u (w.K_star.card - 0 + (noTrigBCap (bdryDef ctx.G ctx.D w.K_star) w.u w.v - 0)) ≤
      (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.u + 1) := by
    rw [Nat.sub_zero, Nat.sub_zero, hKcard]; exact starPackCapGe_le_div w.a w.u _
  have hobs := lemma43_multi_smart (t := 0) w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁ (X := ctx.X) hbf
    hu2 w.hv1 (Nat.zero_le _)
    (by change starPackCapGe w.a w.u _ + Q₁ < countGe w.a w.u; omega)
    (by change Q₂ + ctx.X.card + 0 < countGe w.b w.v; omega)
  dsimp only at hobs
  change countGe w.a w.u + countGe w.b w.v ≤ starPackCapGe w.a w.u _ + Q₁ + Q₂ + ctx.X.card + 0 + 1 +
    tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
  omega
theorem witness_multi_triggered_blue {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h)
    (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v)
    (htrig : (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.v + 1) < w.y_v) :
    (layerW ctx.F h - ctx.Δ) +
      (w.w_star - (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.v + 1)) ≤
        tauAB ctx.H (w.u - 1) (w.v - 1) ∧
    (∀ K₂ ∈ ctx.Ks, K₂ ≠ w.K_star →
      (layerW ctx.F h - ctx.Δ) +
        (w.w_star + (K₂.card / 2 - gap2Q (K₂.card / 2) (bdryDef ctx.G ctx.D K₂) 2) -
          (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.v + 1)) ≤
        tauAB ctx.H (w.u - 1) (w.v - 1)) := by
  have hKcard := w.hK_card
  have ⟨hsub, _⟩ := w.hWh_sub_Δ
  have hcap_le : starPackCapGe w.b' w.v (w.K_star.card - 0 + (noTrigBCap w.b_star w.u w.v - 0)) ≤
      (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.v + 1) := by
    rw [Nat.sub_zero, Nat.sub_zero, hKcard]; exact starPackCapGe_le_div w.b' w.v _
  have hx_pos : 0 < w.x_u := by
    have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hsingle : (layerW ctx.F h - ctx.Δ) +
      (w.w_star - (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.v + 1)) ≤
      tauAB ctx.H (w.u - 1) (w.v - 1) := by
    have hobs := lemma43_split_pack_obstruction_smart_symm (t := 0) w.ha w.hb w.hArr w.hK w.hKs₁
      (X := ctx.X) w.hbstar_deg w.hu1 hv2 (Nat.zero_le _)
      (by change starPackCapGe w.b' w.v _ < w.y_v; omega) hx_pos
    dsimp only at hobs
    have hyv_le : w.y_v ≤ w.w_star := by have := w.hyv_hi; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂, TrappedWitness.w_star]; omega
    change w.x_u + w.y_v ≤ starPackCapGe w.b' w.v _ + 0 + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
    omega
  refine ⟨hsingle, fun K₂ hK₂ hne => ?_⟩
  let Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let Q₁ := ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)
  let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)
  have gains := component_partition_gain ctx w.hK w.hKs₁ hu2 hv2
  have hQ₁_le : Q₁ ≤ w.W₁ := gains.1
  have hQ₂_le : Q₂ ≤ w.W₂ := gains.2.1
  have hG_ge : K₂.card / 2 - gap2Q (K₂.card / 2) (bdryDef ctx.G ctx.D K₂) 2 ≤ (w.W₁ - Q₁) + (w.W₂ - Q₂) :=
    gains.2.2.1 K₂ hK₂ hne
  have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
    fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
  obtain ⟨hca, hcb⟩ := w.original_counts
  have hcbX : countGe (w.b.drop ctx.X.card) w.v = w.W₂ + w.y_v := by
    rw [ns_countGe_drop_antitone w.hb.2.2 ctx.X.card w.v, hcb]; omega
  have hcap_b : starPackCapGe (w.b.drop ctx.X.card) w.v
      (w.K_star.card - 0 + (noTrigBCap (bdryDef ctx.G ctx.D w.K_star) w.u w.v - 0)) ≤
      (2 * w.w_star + 1 + noTrigBCap w.b_star w.u w.v) / (w.v + 1) := by
    rw [Nat.sub_zero, Nat.sub_zero, hKcard]; exact starPackCapGe_le_div (w.b.drop ctx.X.card) w.v _
  have hobs := lemma43_multi_smart_symm (t := 0) w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁ (X := ctx.X) hbf
    w.hu1 hv2 (Nat.zero_le _)
    (by change starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₂ < countGe (w.b.drop ctx.X.card) w.v; omega)
    (by change Q₁ + 0 < countGe w.a w.u; omega)
  dsimp only at hobs
  change countGe w.a w.u + countGe (w.b.drop ctx.X.card) w.v ≤
    starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₁ + Q₂ + 0 + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
  omega
end Erdos561
end Mod148
