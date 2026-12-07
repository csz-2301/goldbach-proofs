import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M09
import Conjectures.Erdos.P561.M10
import Conjectures.Erdos.P561.M15
import Conjectures.Erdos.P561.M22
import Conjectures.Erdos.P561.M24
import Conjectures.Erdos.P561.M26
import Conjectures.Erdos.P561.M29
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod149
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma witness_multi_smart_full {ctx : CaseIICtx} (htop : CaseIITopData ctx) {h : ℕ}
    (w : TrappedWitness ctx h) (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v) :
    ∃ G_R G_B : ℕ,
      (w.b_star = 0 ∨ w.b_star ≤ 6 * (G_R + G_B) + 1) ∧
      (∀ K₂ ∈ ctx.Ks, K₂ ≠ w.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G_R + G_B) ∧
      (∀ t, t ≤ 2 * w.w_star + 1 → t < w.y_v + G_B →
        (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.u + 1) < w.x_u + G_R →
        layerW ctx.F h + (w.w_star + G_R + G_B -
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.u + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) ∧
      (∀ t, t ≤ 2 * w.w_star + 1 → t < w.x_u + G_R →
        (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.v + 1) < w.y_v + G_B →
        layerW ctx.F h + (w.w_star + G_R + G_B -
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.v + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) ∧
      (∀ t v', w.u ≤ v' → 1 ≤ countGe w.a' v' → t ≤ 2 * w.w_star + 1 → t < w.y_v + G_B →
        2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) +
          (v' - w.u) * (w.x_u - countGe w.a' v') < (v' + 1) * (w.x_u + G_R) →
        layerW ctx.F h + (w.w_star + G_R + G_B -
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) +
            (v' - w.u) * (w.x_u - countGe w.a' v')) / (v' + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) ∧
      (∀ t v', w.v ≤ v' → 1 ≤ countGe w.b' v' → t ≤ 2 * w.w_star + 1 → t < w.x_u + G_R →
        2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) +
          (v' - w.v) * (w.y_v - countGe w.b' v') < (v' + 1) * (w.y_v + G_B) →
        layerW ctx.F h + (w.w_star + G_R + G_B -
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) +
            (v' - w.v) * (w.y_v - countGe w.b' v')) / (v' + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) := by
  have hKcard := w.hK_card
  have ⟨hsub, _⟩ := w.hWh_sub_Δ
  have hbase := noTrig_layerW_le_add_tauAB ctx w.hhT w hu2 hv2
  by_cases hKs2 : 2 ≤ ctx.Ks.length
  · let Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
    let Q₁ := ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)
    have gains := component_partition_gain ctx w.hK w.hKs₁ hu2 hv2
    have hQ₁_le : Q₁ ≤ w.W₁ := gains.1
    have hQ₂_le : Q₂ ≤ w.W₂ := gains.2.1
    let G_R := w.W₁ - Q₁
    let G_B := w.W₂ - Q₂
    have hK₂_gap : ∀ K₂ ∈ ctx.Ks, K₂ ≠ w.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G_R + G_B := gains.2.2.1
    have hb_G : w.b_star ≤ 6 * (G_R + G_B) + 1 := gains.2.2.2 hKs2
    have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
      fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
    obtain ⟨hca, hcb⟩ := w.original_counts
    have hcbX : countGe (w.b.drop ctx.X.card) w.v = w.W₂ + w.y_v := by
      rw [ns_countGe_drop_antitone w.hb.2.2 ctx.X.card w.v, hcb]; omega
    refine ⟨G_R, G_B, Or.inr hb_G, hK₂_gap, ?_, ?_, ?_, ?_⟩
    · intro t ht hty hlt
      have hcap_le : starPackCapGe w.a w.u (w.K_star.card - t + (noTrigBCap (bdryDef ctx.G ctx.D w.K_star) w.u w.v - t)) ≤
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.u + 1) := by
        rw [hKcard]; exact starPackCapGe_le_div w.a w.u _
      have hobs := lemma43_multi_smart (t := t) w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁ (X := ctx.X) hbf
        hu2 w.hv1 (by omega)
        (by change starPackCapGe w.a w.u _ + Q₁ < countGe w.a w.u; omega)
        (by change Q₂ + ctx.X.card + t < countGe w.b w.v; omega)
      dsimp only at hobs
      change countGe w.a w.u + countGe w.b w.v ≤ starPackCapGe w.a w.u _ + Q₁ + Q₂ + ctx.X.card + t + 1 +
        tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      omega
    · intro t ht htx hlt
      have hcap_le : starPackCapGe (w.b.drop ctx.X.card) w.v (w.K_star.card - t + (noTrigBCap (bdryDef ctx.G ctx.D w.K_star) w.u w.v - t)) ≤
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.v + 1) := by
        rw [hKcard]; exact starPackCapGe_le_div (w.b.drop ctx.X.card) w.v _
      have hobs := lemma43_multi_smart_symm (t := t) w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁ (X := ctx.X) hbf
        w.hu1 hv2 (by omega)
        (by change starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₂ < countGe (w.b.drop ctx.X.card) w.v; omega)
        (by change Q₁ + t < countGe w.a w.u; omega)
      dsimp only at hobs
      change countGe w.a w.u + countGe (w.b.drop ctx.X.card) w.v ≤
        starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₁ + Q₂ + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      omega
    · intro t v' huv' hv1 ht hty hlt
      have hca_v' : countGe w.a v' = w.W₁ + countGe w.a' v' := by
        have h1 := ns_countGe_drop_antitone w.ha.2.2 w.W₁ v'
        change countGe w.a' v' = countGe w.a v' - w.W₁ at h1; omega
      have hdiff : countGe w.a w.u - countGe w.a v' = w.x_u - countGe w.a' v' := by omega
      have htier := starPackCapGe_two_tier w.a huv' (w.K_star.card - t + (noTrigBCap (bdryDef ctx.G ctx.D w.K_star) w.u w.v - t))
      rw [hdiff] at htier
      have hcap_le : starPackCapGe w.a w.u (w.K_star.card - t + (noTrigBCap (bdryDef ctx.G ctx.D w.K_star) w.u w.v - t)) ≤
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) + (v' - w.u) * (w.x_u - countGe w.a' v')) / (v' + 1) := by
        rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm, ← hKcard]; exact htier
      have hdiv_lt : (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) +
          (v' - w.u) * (w.x_u - countGe w.a' v')) / (v' + 1) < w.x_u + G_R := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [hlt]
      have hobs := lemma43_multi_smart (t := t) w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁ (X := ctx.X) hbf
        hu2 w.hv1 (by omega)
        (by change starPackCapGe w.a w.u _ + Q₁ < countGe w.a w.u; omega)
        (by change Q₂ + ctx.X.card + t < countGe w.b w.v; omega)
      dsimp only at hobs
      change countGe w.a w.u + countGe w.b w.v ≤ starPackCapGe w.a w.u _ + Q₁ + Q₂ + ctx.X.card + t + 1 +
        tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      omega
    · intro t v' hvv' hv1 ht htx hlt
      have hcb_v' : countGe (w.b.drop ctx.X.card) v' = w.W₂ + countGe w.b' v' := by
        have h1 := ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) v'
        have h2 := ns_countGe_drop_antitone w.hb.2.2 ctx.X.card v'
        change countGe w.b' v' = countGe w.b v' - (w.W₂ + ctx.X.card) at h1; omega
      have hdiff : countGe (w.b.drop ctx.X.card) w.v - countGe (w.b.drop ctx.X.card) v' = w.y_v - countGe w.b' v' := by omega
      have htier := starPackCapGe_two_tier (w.b.drop ctx.X.card) hvv'
        (w.K_star.card - t + (noTrigBCap (bdryDef ctx.G ctx.D w.K_star) w.u w.v - t))
      rw [hdiff] at htier
      have hcap_le : starPackCapGe (w.b.drop ctx.X.card) w.v
          (w.K_star.card - t + (noTrigBCap (bdryDef ctx.G ctx.D w.K_star) w.u w.v - t)) ≤
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) + (v' - w.v) * (w.y_v - countGe w.b' v')) / (v' + 1) := by
        rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm, ← hKcard]; exact htier
      have hdiv_lt : (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) +
          (v' - w.v) * (w.y_v - countGe w.b' v')) / (v' + 1) < w.y_v + G_B := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [hlt]
      have hobs := lemma43_multi_smart_symm (t := t) w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁ (X := ctx.X) hbf
        w.hu1 hv2 (by omega)
        (by change starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₂ < countGe (w.b.drop ctx.X.card) w.v; omega)
        (by change Q₁ + t < countGe w.a w.u; omega)
      dsimp only at hobs
      change countGe w.a w.u + countGe (w.b.drop ctx.X.card) w.v ≤
        starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₁ + Q₂ + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      omega
  ·
    have hb0 : w.b_star = 0 := by
      by_contra hne
      have h1 : 1 ≤ (ctx.Ks.map (bdryDef ctx.G ctx.D)).sum :=
        le_trans (by dsimp only [TrappedWitness.b_star] at hne; omega : 1 ≤ bdryDef ctx.G ctx.D w.K_star)
          (List.le_sum_of_mem (List.mem_map_of_mem w.hK))
      exact hKs2 (htop.hb_pos_Ks2 h1)
    have hK_uniq : ∀ K₂ ∈ ctx.Ks, K₂ = w.K_star := by
      intro K₂ hK₂
      by_contra hne
      have hsub2 : ({K₂, w.K_star} : Finset (Finset (Fin ctx.N))) ⊆ ctx.Ks.toFinset := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact List.mem_toFinset.mpr hK₂
        · rw [Finset.mem_singleton.mp hx2]; exact List.mem_toFinset.mpr w.hK
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_pair hne, List.toFinset_card_of_nodup ctx.hnd] at hc; omega
    have hcap0 : noTrigBCap w.b_star w.u w.v = 0 := by
      unfold noTrigBCap; rw [hb0]; split_ifs <;> simp
    refine ⟨0, 0, Or.inl hb0, fun K₂ hK₂ hne => absurd (hK_uniq K₂ hK₂) hne, ?_, ?_, ?_, ?_⟩
    · intro t ht hty hlt
      simp only [add_zero] at hty hlt ⊢
      have hcap_le : starPackCapGe w.a' w.u (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) ≤
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.u + 1) := by
        rw [hKcard]; exact starPackCapGe_le_div w.a' w.u _
      have hobs := lemma43_split_pack_obstruction_smart (t := t) w.ha w.hb w.hArr w.hK w.hKs₁
        (X := ctx.X) w.hbstar_deg hu2 w.hv1 (by omega) (lt_of_le_of_lt hcap_le hlt) hty
      change w.x_u + w.y_v ≤ starPackCapGe w.a' w.u _ + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      omega
    · intro t ht htx hlt
      simp only [add_zero] at htx hlt ⊢
      have hcap_le : starPackCapGe w.b' w.v (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) ≤
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.v + 1) := by
        rw [hKcard]; exact starPackCapGe_le_div w.b' w.v _
      have hobs := lemma43_split_pack_obstruction_smart_symm (t := t) w.ha w.hb w.hArr w.hK w.hKs₁
        (X := ctx.X) w.hbstar_deg w.hu1 hv2 (by omega) (lt_of_le_of_lt hcap_le hlt) htx
      change w.x_u + w.y_v ≤ starPackCapGe w.b' w.v _ + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      omega
    · intro t v' huv' _ ht hty hlt
      simp only [add_zero] at hty hlt ⊢
      have htier := starPackCapGe_two_tier w.a' huv' (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t))
      have hcap_le : starPackCapGe w.a' w.u (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) ≤
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) + (v' - w.u) * (w.x_u - countGe w.a' v')) / (v' + 1) := by
        rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm, ← hKcard]; exact htier
      have hcap_lt : starPackCapGe w.a' w.u (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) < w.x_u := by
        refine lt_of_le_of_lt hcap_le ?_; rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [hlt]
      have hobs := lemma43_split_pack_obstruction_smart (t := t) w.ha w.hb w.hArr w.hK w.hKs₁
        (X := ctx.X) w.hbstar_deg hu2 w.hv1 (by omega) hcap_lt hty
      change w.x_u + w.y_v ≤ starPackCapGe w.a' w.u _ + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      omega
    · intro t v' hvv' _ ht htx hlt
      simp only [add_zero] at htx hlt ⊢
      have htier := starPackCapGe_two_tier w.b' hvv' (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t))
      have hcap_le : starPackCapGe w.b' w.v (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) ≤
          (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t) + (v' - w.v) * (w.y_v - countGe w.b' v')) / (v' + 1) := by
        rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm, ← hKcard]; exact htier
      have hcap_lt : starPackCapGe w.b' w.v (w.K_star.card - t + (noTrigBCap w.b_star w.u w.v - t)) < w.y_v := by
        refine lt_of_le_of_lt hcap_le ?_; rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [hlt]
      have hobs := lemma43_split_pack_obstruction_smart_symm (t := t) w.ha w.hb w.hArr w.hK w.hKs₁
        (X := ctx.X) w.hbstar_deg w.hu1 hv2 (by omega) hcap_lt htx
      change w.x_u + w.y_v ≤ starPackCapGe w.b' w.v _ + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      omega
lemma noTrig_ge5_surp_ge_E {ctx : CaseIICtx} (htop : CaseIITopData ctx) {h : ℕ}
    (hh5 : 5 ≤ h) (w : TrappedWitness ctx h) (hNT : IsNoTrigBounded w) :
    layerW ctx.F h + (layerW ctx.F h - ctx.Δ) ≤ ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1) := by
  have hKb := ctx.hK_bounds w.hK
  have ⟨hWh_sub, hWh_pos⟩ := w.hWh_sub_Δ
  have hsum_xy : w.w_star + 2 ≤ w.x_u + w.y_v := by omega
  have hu2 := hNT.1; have hv2 := hNT.2.1; have huv := w.huv
  obtain ⟨G_R, G_B, hG, _, hRed, hBlue, _, _⟩ := witness_multi_smart_full htop w hu2 hv2
  by_cases h33 : 3 ≤ w.u ∧ 3 ≤ w.v
  · have htrig := noTrig_trigger_surplus (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v)
      (x := w.x_u) (y := w.y_v) hKb.2.2.1
      (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega) hu2 hv2 w.hxu_hi
      (by have := w.hyv_hi; dsimp only [TrappedWitness.y_v, TrappedWitness.w_star, TrappedWitness.b', TrappedWitness.W₂]; omega)
      hsum_xy hNT.2.2.1 hNT.2.2.2
    have hsurp : w.x_u + w.y_v - 1 - w.w_star ≤
        noTrigSurplus w.w_star w.b_star w.u w.v (w.x_u + w.y_v - 1 - w.w_star) := by
      have h1 := noTrigSurplus_ge_E_of_ge3 (w := w.w_star) (b := w.b_star) (u := w.u) (v := w.v)
        (x := w.x_u) (y := w.y_v) (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        h33.1 h33.2 hNT.2.2.1 hNT.2.2.2
      unfold noTrigSurplus; rw [if_pos h33]; exact le_trans h1 (le_max_right _ _)
    rcases htrig with ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
    · have hs := hRed t ht2 (by omega) (by omega)
      exact le_trans (Nat.add_le_add_left (by rw [hWh_sub]; omega) _) hs
    · have hs := hBlue t ht2 (by omega) (by omega)
      exact le_trans (Nat.add_le_add_left (by rw [hWh_sub]; omega) _) hs
  have hG1 : w.b_star ≤ 1 ∨ w.b_star ≤ 6 * (G_R + G_B) + 1 := by rcases hG with h0 | h1; exact Or.inl (by omega); exact Or.inr h1
  by_cases hu2eq : w.u = 2
  · have hcap_eq : noTrigBCap w.b_star w.u w.v = w.b_star := by unfold noTrigBCap; rw [if_neg (by omega)]
    have hx3 : w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / 3 := by simpa [hu2eq] using hNT.2.2.1
    by_cases hv4eq : w.v = 4
    · have hy5 : w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / 5 := by simpa [hv4eq] using hNT.2.2.2
      rcases multi_smart_exists_t_ge_E_u2_v4 hKb.2.2.1 (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        hx3 hy5 hsum_xy hG1 with ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · have hs := hRed t ht1 ht2 (by rw [hcap_eq, hu2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.u + 1) =
            (2 * w.w_star + 1 - t + (w.b_star - t)) / 3 := by rw [hcap_eq, hu2eq]
        rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by rw [hWh_sub]; exact ht4) _) hs
      · have hs := hBlue t ht1 ht2 (by rw [hcap_eq, hv4eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.v + 1) =
            (2 * w.w_star + 1 - t + (w.b_star - t)) / 5 := by rw [hcap_eq, hv4eq]
        rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by rw [hWh_sub]; exact ht4) _) hs
    · rcases multi_smart_exists_t_ge_E_u2_vge5 (v := w.v) (G_R := G_R) (G_B := G_B) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega) (by omega)
        hx3 hNT.2.2.2 hsum_xy with ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · have hs := hRed t ht1 ht2 (by rw [hcap_eq, hu2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.u + 1) =
            (2 * w.w_star + 1 - t + (w.b_star - t)) / 3 := by rw [hcap_eq, hu2eq]
        rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by rw [hWh_sub]; exact ht4) _) hs
      · have hs := hBlue t ht1 ht2 (by rw [hcap_eq]; exact ht3)
        rw [hcap_eq] at hs; exact le_trans (Nat.add_le_add_left (by rw [hWh_sub]; exact ht4) _) hs
  · have hv2eq : w.v = 2 := by omega
    have hu4 : 4 ≤ w.u := by omega
    have hcap_eq : noTrigBCap w.b_star w.u w.v = w.b_star := by unfold noTrigBCap; rw [if_neg (by omega)]
    have hy3 : w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / 3 := by simpa [hv2eq] using hNT.2.2.2
    by_cases hu4eq : w.u = 4
    · have hx5 : w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / 5 := by simpa [hu4eq] using hNT.2.2.1
      rcases multi_smart_exists_t_ge_E_u2_v4 (G_R := G_B) (G_B := G_R) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega)
        hy3 hx5 (Nat.le_trans hsum_xy (le_of_eq (add_comm _ _))) (by rwa [add_comm G_B G_R]) with ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · have hs := hBlue t ht1 ht2 (by rw [hcap_eq, hv2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.v + 1) =
            (2 * w.w_star + 1 - t + (w.b_star - t)) / 3 := by rw [hcap_eq, hv2eq]
        rw [hd] at hs
        exact le_trans (Nat.add_le_add_left (by rw [hWh_sub, add_comm w.x_u w.y_v, add_right_comm w.w_star G_R G_B]; exact ht4) _) hs
      · have hs := hRed t ht1 ht2 (by rw [hcap_eq, hu4eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.u + 1) =
            (2 * w.w_star + 1 - t + (w.b_star - t)) / 5 := by rw [hcap_eq, hu4eq]
        rw [hd] at hs
        exact le_trans (Nat.add_le_add_left (by rw [hWh_sub, add_comm w.x_u w.y_v, add_right_comm w.w_star G_R G_B]; exact ht4) _) hs
    · rcases multi_smart_exists_t_ge_E_u2_vge5 (v := w.u) (G_R := G_B) (G_B := G_R) hKb.2.2.1
        (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega) (by omega)
        hy3 hNT.2.2.1 (Nat.le_trans hsum_xy (le_of_eq (add_comm _ _))) with ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · have hs := hBlue t ht1 ht2 (by rw [hcap_eq, hv2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (noTrigBCap w.b_star w.u w.v - t)) / (w.v + 1) =
            (2 * w.w_star + 1 - t + (w.b_star - t)) / 3 := by rw [hcap_eq, hv2eq]
        rw [hd] at hs
        exact le_trans (Nat.add_le_add_left (by rw [hWh_sub, add_comm w.x_u w.y_v, add_right_comm w.w_star G_R G_B]; exact ht4) _) hs
      · have hs := hRed t ht1 ht2 (by rw [hcap_eq]; exact ht3)
        rw [hcap_eq] at hs
        exact le_trans (Nat.add_le_add_left (by rw [hWh_sub, add_comm w.x_u w.y_v, add_right_comm w.w_star G_R G_B]; exact ht4) _) hs
lemma witness_cross_countGe_sum_ge {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h₁ h₂ : ℕ}
    (w₁ : TrappedWitness ctx h₁) (w₂ : TrappedWitness ctx h₂) :
    w₂.x_u + w₂.y_v + w₁.w_star ≤ countGe w₁.a' w₂.u + countGe w₁.b' w₂.v + w₂.w_star := by
  have hm1 := w₁.hmem; rw [CaseIICtx.F, mem_shiftFam_iff] at hm1
  obtain ⟨_, x₁, hx₁, c₁, hc₁, ha₁, hb₁⟩ := hm1
  have hc10 : c₁ = 0 := by omega
  rw [hc10, dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))] at ha₁
  rw [hk0, hc10, Nat.sub_zero, dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))] at hb₁
  have hm2 := w₂.hmem; rw [CaseIICtx.F, mem_shiftFam_iff] at hm2
  obtain ⟨_, x₂, hx₂, c₂, hc₂, ha₂, hb₂⟩ := hm2
  have hc20 : c₂ = 0 := by omega
  rw [hc20, dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))] at ha₂
  rw [hk0, hc20, Nat.sub_zero, dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))] at hb₂
  dsimp only at ha₁ hb₁ ha₂ hb₂
  have h1a : countGe w₁.a' w₂.u = countGe ctx.n w₂.u - (x₁ + w₁.W₁) := by
    dsimp only [TrappedWitness.a']
    rw [ha₁, List.drop_drop, add_comm x₁ w₁.W₁, ns_countGe_drop_antitone ctx.hn.2.2]
  have h1b : countGe w₁.b' w₂.v = countGe ctx.m w₂.v - ((ctx.d - x₁) + w₁.W₂ + ctx.X.card) := by
    dsimp only [TrappedWitness.b']
    rw [hb₁, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2]
    congr 1; omega
  have h2a : w₂.x_u = countGe ctx.n w₂.u - (x₂ + w₂.W₁) := by
    dsimp only [TrappedWitness.x_u, TrappedWitness.a']
    rw [ha₂, List.drop_drop, add_comm x₂ w₂.W₁, ns_countGe_drop_antitone ctx.hn.2.2]
  have h2b : w₂.y_v = countGe ctx.m w₂.v - ((ctx.d - x₂) + w₂.W₂ + ctx.X.card) := by
    dsimp only [TrappedWitness.y_v, TrappedWitness.b']
    rw [hb₂, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2]
    congr 1; omega
  have hΔ1 : w₁.W₁ + w₁.w_star + w₁.W₂ + ctx.X.card = ctx.Δ := w₁.hsumΔ
  have hΔ2 : w₂.W₁ + w₂.w_star + w₂.W₂ + ctx.X.card = ctx.Δ := w₂.hsumΔ
  have hx1_le := ctx.hS x₁ hx₁
  have hx2_le := ctx.hS x₂ hx₂
  have h2a_pos : 1 ≤ w₂.x_u := by have := w₂.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have h2b_pos : 1 ≤ w₂.y_v := by have := w₂.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
  omega
lemma witness_cross_trig_blue {ctx : CaseIICtx} (htop : CaseIITopData ctx) (hk0 : ctx.k = 0)
    {h₁ h₂ u₂ v₂ : ℕ} (w₁ : TrappedWitness ctx h₁) (w₂ : TrappedWitness ctx h₂)
    (hu2 : 2 ≤ u₂) (hv2 : 2 ≤ v₂) (huv2 : u₂ = w₂.u ∧ v₂ = w₂.v)
    (hxa : 1 ≤ countGe w₁.a' u₂) (hyb : (2 * w₁.w_star + 1 + w₁.b_star) / (v₂ + 1) < countGe w₁.b' v₂) :
    ∃ G : ℕ, (w₁.b_star = 0 ∨ w₁.b_star ≤ 6 * G + 1) ∧
      (∀ K₂ ∈ ctx.Ks, K₂ ≠ w₁.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G) ∧
      layerW ctx.F h₂ + (w₁.w_star + G - (2 * w₁.w_star + 1 + w₁.b_star) / (v₂ + 1)) ≤
        ctx.Δ + tauAB ctx.H (u₂ - 1) (v₂ - 1) := by
  have hsum := witness_cross_countGe_sum_ge hk0 w₁ w₂
  rw [← huv2.1, ← huv2.2] at hsum
  have ⟨hW2_sub, hW2_le⟩ := w₂.hWh_sub_Δ
  have hKcard := w₁.hK_card
  have hy1 : 1 ≤ countGe w₁.b' v₂ := lt_of_le_of_lt (Nat.zero_le _) hyb
  have hcap_le_b : noTrigBCap w₁.b_star u₂ v₂ ≤ w₁.b_star := by unfold noTrigBCap; split_ifs <;> omega
  have hc_le_w : (2 * w₁.w_star + 1 + w₁.b_star) / (v₂ + 1) ≤ w₁.w_star := by
    have hKb := ctx.hK_bounds w₁.hK
    have h1 : (2 * w₁.w_star + 1 + w₁.b_star) / (v₂ + 1) ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 :=
      Nat.div_le_div_left (by omega) (by omega)
    dsimp only [TrappedWitness.w_star, TrappedWitness.b_star] at h1 ⊢; omega
  by_cases hKs2 : 2 ≤ ctx.Ks.length
  · let Ks₂ := (ctx.Ks.toFinset.erase w₁.K_star) \ w₁.Ks₁
    let Q₁ := ∑ K ∈ w₁.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (u₂ + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (v₂ + 1)
    have gains := component_partition_gain ctx w₁.hK w₁.hKs₁ hu2 hv2
    have hQ₁_le : Q₁ ≤ w₁.W₁ := gains.1
    have hQ₂_le : Q₂ ≤ w₁.W₂ := gains.2.1
    let G := (w₁.W₁ - Q₁) + (w₁.W₂ - Q₂)
    have hK₂_gap : ∀ K₂ ∈ ctx.Ks, K₂ ≠ w₁.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G := gains.2.2.1
    have hb_G : w₁.b_star ≤ 6 * G + 1 := gains.2.2.2 hKs2
    have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
      fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
    have hca : countGe w₁.a u₂ = w₁.W₁ + countGe w₁.a' u₂ := by
      have h1 := ns_countGe_drop_antitone w₁.ha.2.2 w₁.W₁ u₂
      change countGe w₁.a' u₂ = countGe w₁.a u₂ - w₁.W₁ at h1; omega
    have hcbX : countGe (w₁.b.drop ctx.X.card) v₂ = w₁.W₂ + countGe w₁.b' v₂ := by
      have h1 := ns_countGe_drop_antitone w₁.hb.2.2 (w₁.W₂ + ctx.X.card) v₂
      have h2 := ns_countGe_drop_antitone w₁.hb.2.2 ctx.X.card v₂
      change countGe w₁.b' v₂ = countGe w₁.b v₂ - (w₁.W₂ + ctx.X.card) at h1; omega
    have hcap_le : starPackCapGe (w₁.b.drop ctx.X.card) v₂ (w₁.K_star.card - 0 + (noTrigBCap (bdryDef ctx.G ctx.D w₁.K_star) u₂ v₂ - 0)) ≤
        (2 * w₁.w_star + 1 + w₁.b_star) / (v₂ + 1) := by
      rw [Nat.sub_zero, Nat.sub_zero, hKcard]
      exact le_trans (starPackCapGe_le_div (w₁.b.drop ctx.X.card) v₂ _)
        (Nat.div_le_div_right (by dsimp only [TrappedWitness.b_star] at hcap_le_b ⊢; omega))
    have hobs := lemma43_multi_smart_symm (t := 0) (u := u₂) (v := v₂) w₁.ha w₁.hb w₁.hArr ctx.hdisj
      w₁.hK w₁.hKs₁ (X := ctx.X) hbf (by omega) hv2 (Nat.zero_le _)
      (by change starPackCapGe (w₁.b.drop ctx.X.card) v₂ _ + Q₂ < countGe (w₁.b.drop ctx.X.card) v₂; omega)
      (by change Q₁ + 0 < countGe w₁.a u₂; omega)
    dsimp only at hobs
    change countGe w₁.a u₂ + countGe (w₁.b.drop ctx.X.card) v₂ ≤
      starPackCapGe (w₁.b.drop ctx.X.card) v₂ _ + Q₁ + Q₂ + 0 + 1 + tauAB ctx.H (u₂ - 1) (v₂ - 1) at hobs
    refine ⟨G, Or.inr hb_G, hK₂_gap, ?_⟩
    dsimp only [G] at *; omega
  · have hb0 : w₁.b_star = 0 := by
      by_contra hne
      have h1 : 1 ≤ (ctx.Ks.map (bdryDef ctx.G ctx.D)).sum :=
        le_trans (by dsimp only [TrappedWitness.b_star] at hne; omega : 1 ≤ bdryDef ctx.G ctx.D w₁.K_star)
          (List.le_sum_of_mem (List.mem_map_of_mem w₁.hK))
      exact hKs2 (htop.hb_pos_Ks2 h1)
    have hK_uniq : ∀ K₂ ∈ ctx.Ks, K₂ = w₁.K_star := by
      intro K₂ hK₂; by_contra hne
      have hsub2 : ({K₂, w₁.K_star} : Finset (Finset (Fin ctx.N))) ⊆ ctx.Ks.toFinset := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact List.mem_toFinset.mpr hK₂
        · rw [Finset.mem_singleton.mp hx2]; exact List.mem_toFinset.mpr w₁.hK
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_pair hne, List.toFinset_card_of_nodup ctx.hnd] at hc; omega
    have hcap_le : starPackCapGe w₁.b' v₂ (w₁.K_star.card - 0 + (noTrigBCap w₁.b_star u₂ v₂ - 0)) ≤
        (2 * w₁.w_star + 1 + w₁.b_star) / (v₂ + 1) := by
      rw [Nat.sub_zero, Nat.sub_zero, hKcard]
      exact le_trans (starPackCapGe_le_div w₁.b' v₂ _)
        (Nat.div_le_div_right (by omega))
    have hobs := lemma43_split_pack_obstruction_smart_symm (t := 0) (u := u₂) (v := v₂)
      w₁.ha w₁.hb w₁.hArr w₁.hK w₁.hKs₁ (X := ctx.X) w₁.hbstar_deg (by omega) hv2 (Nat.zero_le _)
      (lt_of_le_of_lt hcap_le hyb) hxa
    change countGe w₁.a' u₂ + countGe w₁.b' v₂ ≤ starPackCapGe w₁.b' v₂ _ + 0 + 1 + tauAB ctx.H (u₂ - 1) (v₂ - 1) at hobs
    refine ⟨0, Or.inl hb0, fun K₂ hK₂ hne => absurd (hK_uniq K₂ hK₂) hne, ?_⟩
    omega
lemma witness_cross_trig_red {ctx : CaseIICtx} (htop : CaseIITopData ctx) (hk0 : ctx.k = 0)
    {h₁ h₂ u₂ v₂ : ℕ} (w₁ : TrappedWitness ctx h₁) (w₂ : TrappedWitness ctx h₂)
    (hu2 : 2 ≤ u₂) (hv2 : 2 ≤ v₂) (huv2 : u₂ = w₂.u ∧ v₂ = w₂.v)
    (hyb : 1 ≤ countGe w₁.b' v₂) (hxa : (2 * w₁.w_star + 1 + w₁.b_star) / (u₂ + 1) < countGe w₁.a' u₂) :
    ∃ G : ℕ, (w₁.b_star = 0 ∨ w₁.b_star ≤ 6 * G + 1) ∧
      (∀ K₂ ∈ ctx.Ks, K₂ ≠ w₁.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G) ∧
      layerW ctx.F h₂ + (w₁.w_star + G - (2 * w₁.w_star + 1 + w₁.b_star) / (u₂ + 1)) ≤
        ctx.Δ + tauAB ctx.H (u₂ - 1) (v₂ - 1) := by
  have hsum := witness_cross_countGe_sum_ge hk0 w₁ w₂
  rw [← huv2.1, ← huv2.2] at hsum
  have ⟨hW2_sub, hW2_le⟩ := w₂.hWh_sub_Δ
  have hKcard := w₁.hK_card
  have hx1 : 1 ≤ countGe w₁.a' u₂ := lt_of_le_of_lt (Nat.zero_le _) hxa
  have hcap_le_b : noTrigBCap w₁.b_star u₂ v₂ ≤ w₁.b_star := by unfold noTrigBCap; split_ifs <;> omega
  have hc_le_w : (2 * w₁.w_star + 1 + w₁.b_star) / (u₂ + 1) ≤ w₁.w_star := by
    have hKb := ctx.hK_bounds w₁.hK
    have h1 : (2 * w₁.w_star + 1 + w₁.b_star) / (u₂ + 1) ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 :=
      Nat.div_le_div_left (by omega) (by omega)
    dsimp only [TrappedWitness.w_star, TrappedWitness.b_star] at h1 ⊢; omega
  by_cases hKs2 : 2 ≤ ctx.Ks.length
  · let Ks₂ := (ctx.Ks.toFinset.erase w₁.K_star) \ w₁.Ks₁
    let Q₁ := ∑ K ∈ w₁.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (u₂ + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (v₂ + 1)
    have gains := component_partition_gain ctx w₁.hK w₁.hKs₁ hu2 hv2
    have hQ₁_le : Q₁ ≤ w₁.W₁ := gains.1
    have hQ₂_le : Q₂ ≤ w₁.W₂ := gains.2.1
    let G := (w₁.W₁ - Q₁) + (w₁.W₂ - Q₂)
    have hK₂_gap : ∀ K₂ ∈ ctx.Ks, K₂ ≠ w₁.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G := gains.2.2.1
    have hb_G : w₁.b_star ≤ 6 * G + 1 := gains.2.2.2 hKs2
    have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
      fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
    have hca : countGe w₁.a u₂ = w₁.W₁ + countGe w₁.a' u₂ := by
      have h1 := ns_countGe_drop_antitone w₁.ha.2.2 w₁.W₁ u₂
      change countGe w₁.a' u₂ = countGe w₁.a u₂ - w₁.W₁ at h1; omega
    have hcb : countGe w₁.b v₂ = w₁.W₂ + ctx.X.card + countGe w₁.b' v₂ := by
      have h1 := ns_countGe_drop_antitone w₁.hb.2.2 (w₁.W₂ + ctx.X.card) v₂
      change countGe w₁.b' v₂ = countGe w₁.b v₂ - (w₁.W₂ + ctx.X.card) at h1; omega
    have hcap_le : starPackCapGe w₁.a u₂ (w₁.K_star.card - 0 + (noTrigBCap (bdryDef ctx.G ctx.D w₁.K_star) u₂ v₂ - 0)) ≤
        (2 * w₁.w_star + 1 + w₁.b_star) / (u₂ + 1) := by
      rw [Nat.sub_zero, Nat.sub_zero, hKcard]
      exact le_trans (starPackCapGe_le_div w₁.a u₂ _)
        (Nat.div_le_div_right (by dsimp only [TrappedWitness.b_star] at hcap_le_b ⊢; omega))
    have hobs := lemma43_multi_smart (t := 0) (u := u₂) (v := v₂) w₁.ha w₁.hb w₁.hArr ctx.hdisj
      w₁.hK w₁.hKs₁ (X := ctx.X) hbf hu2 (by omega) (Nat.zero_le _)
      (by change starPackCapGe w₁.a u₂ _ + Q₁ < countGe w₁.a u₂; omega)
      (by change Q₂ + ctx.X.card + 0 < countGe w₁.b v₂; omega)
    dsimp only at hobs
    change countGe w₁.a u₂ + countGe w₁.b v₂ ≤
      starPackCapGe w₁.a u₂ _ + Q₁ + Q₂ + ctx.X.card + 0 + 1 + tauAB ctx.H (u₂ - 1) (v₂ - 1) at hobs
    refine ⟨G, Or.inr hb_G, hK₂_gap, ?_⟩
    dsimp only [G] at *; omega
  · have hb0 : w₁.b_star = 0 := by
      by_contra hne
      have h1 : 1 ≤ (ctx.Ks.map (bdryDef ctx.G ctx.D)).sum :=
        le_trans (by dsimp only [TrappedWitness.b_star] at hne; omega : 1 ≤ bdryDef ctx.G ctx.D w₁.K_star)
          (List.le_sum_of_mem (List.mem_map_of_mem w₁.hK))
      exact hKs2 (htop.hb_pos_Ks2 h1)
    have hK_uniq : ∀ K₂ ∈ ctx.Ks, K₂ = w₁.K_star := by
      intro K₂ hK₂; by_contra hne
      have hsub2 : ({K₂, w₁.K_star} : Finset (Finset (Fin ctx.N))) ⊆ ctx.Ks.toFinset := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact List.mem_toFinset.mpr hK₂
        · rw [Finset.mem_singleton.mp hx2]; exact List.mem_toFinset.mpr w₁.hK
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_pair hne, List.toFinset_card_of_nodup ctx.hnd] at hc; omega
    have hcap_le : starPackCapGe w₁.a' u₂ (w₁.K_star.card - 0 + (noTrigBCap w₁.b_star u₂ v₂ - 0)) ≤
        (2 * w₁.w_star + 1 + w₁.b_star) / (u₂ + 1) := by
      rw [Nat.sub_zero, Nat.sub_zero, hKcard]
      exact le_trans (starPackCapGe_le_div w₁.a' u₂ _)
        (Nat.div_le_div_right (by omega))
    have hobs := lemma43_split_pack_obstruction_smart (t := 0) (u := u₂) (v := v₂)
      w₁.ha w₁.hb w₁.hArr w₁.hK w₁.hKs₁ (X := ctx.X) w₁.hbstar_deg hu2 (by omega) (Nat.zero_le _)
      (lt_of_le_of_lt hcap_le hxa) hyb
    change countGe w₁.a' u₂ + countGe w₁.b' v₂ ≤ starPackCapGe w₁.a' u₂ _ + 0 + 1 + tauAB ctx.H (u₂ - 1) (v₂ - 1) at hobs
    refine ⟨0, Or.inl hb0, fun K₂ hK₂ hne => absurd (hK_uniq K₂ hK₂) hne, ?_⟩
    omega
theorem trig_close_M1_plus_tau11_skip (ctx : CaseIICtx) {s α₂ β₂ : ℕ}
    (hs4 : 4 ≤ s) (hsD : s ≤ ctx.D) (hsum2 : α₂ + β₂ = 1)
    (hW1 : layerW ctx.F 1 ≤ ctx.Δ + layerW ctx.F' 1)
    (hzo_mid : ∀ h ∈ Finset.Icc 4 (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi_surp : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F 2 + layerW ctx.F 3 + layerW ctx.F s + 1 ≤
      3 * ctx.Δ + tauAB ctx.H α₂ β₂ + tauAB ctx.H 1 1 +
        (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) : ctx.Goal := by
  let αf : ℕ → ℕ := fun h =>
    if hm : h ∈ Finset.Icc 4 (s - 1) then (hzo_mid h hm).choose
    else if hh : h ∈ Finset.Icc (s + 1) ctx.D then (hhi_surp h hh).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if hm : h ∈ Finset.Icc 4 (s - 1) then (hzo_mid h hm).choose_spec.choose
    else if hh : h ∈ Finset.Icc (s + 1) ctx.D then (hhi_surp h hh).choose_spec.choose else 0
  have hpeel := degree_peel_sum_M1_plus_tau11_skip (D := ctx.D) hs4 hsD hsum2
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr αf βf
    (fun h hm => by
      simp only [αf, βf, dif_pos hm]
      have r := (hzo_mid h hm).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by
      have hnot : h ∉ Finset.Icc 4 (s - 1) := by
        simp only [Finset.mem_Icc] at hh ⊢; omega
      simp only [αf, βf, dif_neg hnot, dif_pos hh]
      exact (hhi_surp h hh).choose_spec.choose_spec.1)
  change layerW ctx.F' 1 + tauAB ctx.H α₂ β₂ + tauAB ctx.H 1 1 +
    (∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + 1 at hpeel
  have hmid_sum : ∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h ≤
      (s - 4) * ctx.Δ + ∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 4 (s - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hm => by simp only [αf, βf, dif_pos hm]; exact (hzo_mid h hm).choose_spec.choose_spec.2.2)
      _ = (s - 4) * ctx.Δ + ∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s - 1 + 1 - 4 = s - 4 := by omega
          rw [this]
  have hhi_sum : (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) ≤
      (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    calc (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) +
          (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h)
        = ∑ h ∈ Finset.Icc (s + 1) ctx.D, (layerW ctx.F h + surpHi h) := (Finset.sum_add_distrib ..).symm
      _ ≤ ∑ h ∈ Finset.Icc (s + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by
            have hnot : h ∉ Finset.Icc 4 (s - 1) := by simp only [Finset.mem_Icc] at hh ⊢; omega
            simp only [αf, βf, dif_neg hnot, dif_pos hh]
            exact (hhi_surp h hh).choose_spec.choose_spec.2)
      _ = (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (s + 1) = ctx.D - s := by omega
          rw [this]
  have hWsum : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      layerW ctx.F 1 + layerW ctx.F 2 + layerW ctx.F 3 +
      (∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h) + layerW ctx.F s +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) := by
    have h1 := sum_Icc_split_skip (fun h => layerW ctx.F h) (M := 3) (s := s) (D := ctx.D) (by omega) hs4 hsD
    have h13 : Finset.Icc 1 3 = {1, 2, 3} := by ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [h13, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton] at h1
    change _ = _ + (∑ h ∈ Finset.Icc 4 (s - 1), _) + _ + _ at h1
    omega
  have hΔsum : ctx.Δ + 3 * ctx.Δ + (s - 4) * ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have : 4 + (s - 4) + (ctx.D - s) = ctx.D := by omega
    calc ctx.Δ + 3 * ctx.Δ + (s - 4) * ctx.Δ + (ctx.D - s) * ctx.Δ =
        (4 + (s - 4) + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  unfold CaseIICtx.Goal CaseIICtx.Δ CaseIICtx.E_const CaseIICtx.H at *; omega
end Erdos561
end Mod149
section Mod150
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem lemma43_multi_smart_bRB {N u v : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bf : Finset (Fin N) → ℕ}
    (hbf : ∀ K ∈ Ks, ∑ x ∈ K, (delIntEdgesList G Ks).degree x ≤ bf K)
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) :
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
    let Q₁ := ∑ K ∈ Ks₁, (K.card + bf K) / (u + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bf K) / (v + 1)
    ∃ b_R b_B : ℕ, b_R + b_B ≤ bf K_star ∧
      (∀ t : ℕ, 2 ≤ u → t ≤ K_star.card →
        starPackCapGe a u (K_star.card - t + (b_R - t)) + Q₁ < countGe a u →
        Q₂ + X.card + t < countGe b v →
        countGe a u + countGe b v ≤
          starPackCapGe a u (K_star.card - t + (b_R - t)) + Q₁ + Q₂ + X.card + t + 1 + tauAB H (u - 1) (v - 1)) ∧
      (∀ t : ℕ, 2 ≤ v → t ≤ K_star.card →
        starPackCapGe (b.drop X.card) v (K_star.card - t + (b_B - t)) + Q₂ < countGe (b.drop X.card) v →
        Q₁ + t < countGe a u →
        countGe a u + countGe (b.drop X.card) v ≤
          starPackCapGe (b.drop X.card) v (K_star.card - t + (b_B - t)) + Q₁ + Q₂ + t + 1 + tauAB H (u - 1) (v - 1)) := by
  intro H Ks₂ Q₁ Q₂
  obtain ⟨U, hUcol, hUcard⟩ := exists_min_tauAB H (u - 1) (v - 1)
  rcases hUcol with ⟨R₀, hR₀le, hR₀deg, hB₀deg⟩
  set B₀ := deleteVertsEdges H U \ R₀
  set b_R := ∑ x ∈ K_star, R₀.degree x
  set b_B := ∑ x ∈ K_star, B₀.degree x
  have hbRB : b_R + b_B ≤ bf K_star :=
    (coloring_degree_sum_le hR₀le ((deleteVertsEdges_le ..).trans (deleteVertsEdges_le ..)) K_star).trans (hbf K_star hK)
  refine ⟨b_R, b_B, hbRB, ?_, ?_⟩
  · intro t hu2 ht_le hgt_a hgt_b
    rw [← hUcard]
    exact multi_smart_of_coloring ha hArr hdisj hK hKs₁ hbf hR₀deg hB₀deg le_rfl hu2 hv1 ht_le hgt_a hgt_b
  · intro t hv2 ht_le hgt_b hgt_a
    have hXb : X.card < b.length := by
      by_contra hge; push Not at hge
      have h0 : countGe (b.drop X.card) v = 0 := by rw [List.drop_eq_nil_of_le hge]; simp [countGe]
      omega
    set G₁ := deleteVertsEdges G X
    set b₁ := b.drop X.card
    have hb₁_val : IsValidSeq b₁ := isValidSeq_drop hb X.card hXb
    have hArr1 : Arrows G₁ (starForestL b₁) (starForestL a) :=
      arrows_symm (arrows_deleteVertsEdges_right ha hb hArr X hXb)
    have hKs₂_sub : Ks₂ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
    have hKs₂_compl : (Ks.toFinset.erase K_star) \ Ks₂ = Ks₁ := Finset.sdiff_sdiff_eq_self hKs₁
    have hbf1 : ∀ K ∈ Ks, ∑ x ∈ K, (delIntEdgesList G₁ Ks).degree x ≤ bf K := fun K hKm => by
      refine le_trans (Finset.sum_le_sum (fun x _ => ?_)) (hbf K hKm)
      rw [← (delIntEdgesList G₁ Ks).card_neighborFinset_eq_degree,
          ← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun w hw => ?_)
      rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hw ⊢
      exact ⟨(deleteVertsEdges_le G X) hw.1, hw.2⟩
    have hH_eq : deleteVertsEdges (delIntEdgesList G₁ Ks) ∅ = H := by
      ext x y; simp only [H, G₁, deleteVertsEdges, delIntEdgesList_adj_iff, Finset.notMem_empty,
        not_false_eq_true, and_true]; tauto
    have hR₀_eq : deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U \ B₀ = R₀ := by
      rw [hH_eq]; ext x y; simp only [B₀, SimpleGraph.sdiff_adj]
      constructor
      · rintro ⟨h1, h2⟩; by_contra h3; exact h2 ⟨h1, h3⟩
      · intro h; exact ⟨hR₀le h, fun h2 => h2.2 h⟩
    have hB₀deg' : ∀ x, B₀.degree x ≤ v - 1 := hB₀deg
    have hR₀deg' : ∀ x, (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U \ B₀).degree x ≤ u - 1 := fun x => by
      have heq : (deleteVertsEdges (deleteVertsEdges (delIntEdgesList G₁ Ks) ∅) U \ B₀).degree x = R₀.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext y; rw [mem_neighborFinset, mem_neighborFinset, hR₀_eq]
      rw [heq]; exact hR₀deg x
    have hgt_a' : (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₂, (K.card + bf K) / (u + 1)) +
        (∅ : Finset (Fin N)).card + t < countGe a u := by
      rw [hKs₂_compl, Finset.card_empty, add_zero]; exact hgt_a
    have hgt_b' : starPackCapGe b₁ v (K_star.card - t + ((∑ x ∈ K_star, B₀.degree x) - t)) +
        (∑ K ∈ Ks₂, (K.card + bf K) / (v + 1)) < countGe b₁ v := by
      convert hgt_b using 1
    have hres := multi_smart_of_coloring hb₁_val hArr1 hdisj hK hKs₂_sub (X := ∅) (U := U)
      hbf1 (R₀ := B₀) (by convert hB₀deg') (by convert hR₀deg') le_rfl hv2 hu1 ht_le (by convert hgt_b') hgt_a'
    dsimp only at hres
    rw [hKs₂_compl, Finset.card_empty, add_zero, hUcard] at hres
    have hres' : countGe b₁ v + countGe a u ≤
        starPackCapGe b₁ v (K_star.card - t + (b_B - t)) + Q₂ + Q₁ + t + 1 + tauAB H (u - 1) (v - 1) := by
      dsimp only [b_B, Q₁, Q₂]; convert hres using 7
      congr 2; exact Finset.sum_congr rfl (fun x _ => by convert rfl)
    omega
lemma witness_multi_smart_bRB_full {ctx : CaseIICtx} (htop : CaseIITopData ctx) {h : ℕ}
    (w : TrappedWitness ctx h) (hu2 : 2 ≤ w.u) (hv2 : 2 ≤ w.v) :
    ∃ G_R G_B b_R b_B : ℕ, b_R + b_B ≤ w.b_star ∧
      (w.b_star = 0 ∨ w.b_star ≤ 6 * (G_R + G_B) + 1) ∧
      (∀ K₂ ∈ ctx.Ks, K₂ ≠ w.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G_R + G_B) ∧
      (∀ t, t ≤ 2 * w.w_star + 1 → t < w.y_v + G_B →
        (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) < w.x_u + G_R →
        layerW ctx.F h + (w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) ∧
      (∀ t, t ≤ 2 * w.w_star + 1 → t < w.x_u + G_R →
        (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) < w.y_v + G_B →
        layerW ctx.F h + (w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1)) := by
  have hKcard := w.hK_card
  have ⟨hsub, _⟩ := w.hWh_sub_Δ
  have hbase := noTrig_layerW_le_add_tauAB ctx w.hhT w hu2 hv2
  by_cases hKs2 : 2 ≤ ctx.Ks.length
  · let Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
    let Q₁ := ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (w.u + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (w.v + 1)
    have gains := component_partition_gain ctx w.hK w.hKs₁ hu2 hv2
    have hQ₁_le : Q₁ ≤ w.W₁ := gains.1
    have hQ₂_le : Q₂ ≤ w.W₂ := gains.2.1
    let G_R := w.W₁ - Q₁
    let G_B := w.W₂ - Q₂
    have hK₂_gap : ∀ K₂ ∈ ctx.Ks, K₂ ≠ w.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G_R + G_B := gains.2.2.1
    have hb_G : w.b_star ≤ 6 * (G_R + G_B) + 1 := gains.2.2.2 hKs2
    have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
      fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
    obtain ⟨hca, hcb⟩ := w.original_counts
    have hcbX : countGe (w.b.drop ctx.X.card) w.v = w.W₂ + w.y_v := by
      rw [ns_countGe_drop_antitone w.hb.2.2 ctx.X.card w.v, hcb]; omega
    obtain ⟨b_R, b_B, hbRB, hRed, hBlue⟩ :=
      lemma43_multi_smart_bRB w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁ (X := ctx.X) hbf w.hu1 w.hv1
    refine ⟨G_R, G_B, b_R, b_B, hbRB, Or.inr hb_G, hK₂_gap, ?_, ?_⟩
    · intro t ht hty hlt
      have hcap_le : starPackCapGe w.a w.u (w.K_star.card - t + (b_R - t)) ≤
          (2 * w.w_star + 1 - t + (b_R - t)) / (w.u + 1) := by
        rw [hKcard]; exact starPackCapGe_le_div w.a w.u _
      have hobs := hRed t hu2 (by omega)
        (by change starPackCapGe w.a w.u _ + Q₁ < countGe w.a w.u; dsimp only [G_R] at hlt; omega)
        (by change Q₂ + ctx.X.card + t < countGe w.b w.v; dsimp only [G_B] at hty; omega)
      change countGe w.a w.u + countGe w.b w.v ≤
        starPackCapGe w.a w.u _ + Q₁ + Q₂ + ctx.X.card + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      dsimp only [G_R, G_B] at *; omega
    · intro t ht htx hlt
      have hcap_le : starPackCapGe (w.b.drop ctx.X.card) w.v (w.K_star.card - t + (b_B - t)) ≤
          (2 * w.w_star + 1 - t + (b_B - t)) / (w.v + 1) := by
        rw [hKcard]; exact starPackCapGe_le_div (w.b.drop ctx.X.card) w.v _
      have hobs := hBlue t hv2 (by omega)
        (by change starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₂ < countGe (w.b.drop ctx.X.card) w.v; dsimp only [G_B] at hlt; omega)
        (by change Q₁ + t < countGe w.a w.u; dsimp only [G_R] at htx; omega)
      change countGe w.a w.u + countGe (w.b.drop ctx.X.card) w.v ≤
        starPackCapGe (w.b.drop ctx.X.card) w.v _ + Q₁ + Q₂ + t + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
      dsimp only [G_R, G_B] at *; omega
  · have hb0 : w.b_star = 0 := by
      by_contra hne
      have h1 : 1 ≤ (ctx.Ks.map (bdryDef ctx.G ctx.D)).sum :=
        le_trans (by dsimp only [TrappedWitness.b_star] at hne; omega : 1 ≤ bdryDef ctx.G ctx.D w.K_star)
          (List.le_sum_of_mem (List.mem_map_of_mem w.hK))
      exact hKs2 (htop.hb_pos_Ks2 h1)
    have hK_uniq : ∀ K₂ ∈ ctx.Ks, K₂ = w.K_star := by
      intro K₂ hK₂; by_contra hne
      have hsub2 : ({K₂, w.K_star} : Finset (Finset (Fin ctx.N))) ⊆ ctx.Ks.toFinset := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact List.mem_toFinset.mpr hK₂
        · rw [Finset.mem_singleton.mp hx2]; exact List.mem_toFinset.mpr w.hK
      have hc := Finset.card_le_card hsub2
      rw [Finset.card_pair hne, List.toFinset_card_of_nodup ctx.hnd] at hc; omega
    obtain ⟨b_R, b_B, hbRB, hRed, hBlue, _, _⟩ := witness_smart_bRB w hu2 hv2
    refine ⟨0, 0, b_R, b_B, hbRB, Or.inl hb0, fun K₂ hK₂ hne => absurd (hK_uniq K₂ hK₂) hne, ?_, ?_⟩
    · intro t ht hty hlt; simpa only [add_zero] using hRed t ht (by omega) (by omega)
    · intro t ht htx hlt; simpa only [add_zero] using hBlue t ht (by omega) (by omega)
end Erdos561
end Mod150
section Mod151
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma noTrig_any_layer_covered (ctx : CaseIICtx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    {h : ℕ} (hh : h ∈ Finset.Icc 2 ctx.D) :
    ∃ α β, α + β = h - 1 ∧ layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H α β := by
  by_cases hzo : IsZOCovered ctx h
  · obtain ⟨α, β, hs, _, hle⟩ := hzo; exact ⟨α, β, hs, hle⟩
  · by_cases hhT : h ∈ ctx.T
    · obtain ⟨w, hNT⟩ := hallNT h hhT hzo
      exact ⟨w.u - 1, w.v - 1, by have := w.huv; have := hNT.1; have := hNT.2.1; omega,
        noTrig_layerW_le_add_tauAB ctx hhT w hNT.1 hNT.2.1⟩
    · have w₀ := ctx.witness_of_mem_T (Finset.min'_mem ctx.T ctx.hT_ne)
      obtain ⟨u, v, hu2, hv2, huv, _, hobs⟩ := untrapped_bad_pack_obstruction ctx hh hhT hzo w₀.hK
      exact ⟨u - 1, v - 1, by omega, by rcases hobs with h1 | h1 <;> omega⟩
lemma bonus_ge2_of_bdry_pos (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {K : Finset (Fin ctx.N)} (hK : K ∈ ctx.Ks) (hb : 1 ≤ bdryDef ctx.G ctx.D K) :
    2 ≤ ctx.Bonus :=
  le_trans (htop.hb_pos_Ks2 (le_trans hb (List.le_sum_of_mem (List.mem_map_of_mem hK)))) ctx.hBonus_ge
lemma bdry_le_six_G_of_mem {ctx : CaseIICtx} {K_star K₁ : Finset (Fin ctx.N)} (hK₁ : K₁ ∈ ctx.Ks)
    {G : ℕ} (hGb : bdryDef ctx.G ctx.D K_star = 0 ∨ bdryDef ctx.G ctx.D K_star ≤ 6 * G + 1)
    (hgap : ∀ K₂ ∈ ctx.Ks, K₂ ≠ K_star →
      K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G) :
    bdryDef ctx.G ctx.D K₁ = 0 ∨ bdryDef ctx.G ctx.D K₁ ≤ 6 * G + 1 := by
  by_cases heq : K₁ = K_star
  · subst heq; exact hGb
  · right
    have hKb1 := ctx.hK_bounds hK₁
    have hwb := (w_sub_q2_of_b ctx.hD5 hKb1.1 hKb1.2.2.2 hKb1.1).2
    have hg := hgap K₁ hK₁ heq
    omega
lemma noTrig_ge5_surp_ge_G_add_1 {ctx : CaseIICtx} (htop : CaseIITopData ctx) {h : ℕ}
    (hh5 : 5 ≤ h) (w : TrappedWitness ctx h) (hNT : IsNoTrigBounded w)
    {K₁ : Finset (Fin ctx.N)} (hK₁ : K₁ ∈ ctx.Ks) :
    ∃ G : ℕ, (bdryDef ctx.G ctx.D K₁ = 0 ∨ bdryDef ctx.G ctx.D K₁ ≤ 6 * G + 1) ∧
      layerW ctx.F h + (G + 1) ≤ ctx.Δ + tauAB ctx.H (w.u - 1) (w.v - 1) := by
  have hKb := ctx.hK_bounds w.hK
  have ⟨hWh_sub, hWh_pos⟩ := w.hWh_sub_Δ
  have hsum_xy : w.w_star + 2 ≤ w.x_u + w.y_v := by omega
  have hu2 := hNT.1; have hv2 := hNT.2.1; have huv := w.huv
  have hb_lt : 3 * w.b_star < 2 * w.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  obtain ⟨G_R, G_B, bR, bB, hbRB, hG, hgap, hRed, hBlue⟩ := witness_multi_smart_bRB_full htop w hu2 hv2
  refine ⟨G_R + G_B, bdry_le_six_G_of_mem hK₁ hG hgap, ?_⟩
  by_cases h33 : 3 ≤ w.u ∧ 3 ≤ w.v
  · have hx4 : w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / 4 :=
      le_trans hNT.2.2.1 (Nat.div_le_div_left (by omega) (by omega))
    have hy4 : w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / 4 :=
      le_trans hNT.2.2.2 (Nat.div_le_div_left (by omega) (by omega))
    have hEhi : 2 * (w.w_star + 1 + (w.x_u + w.y_v - 1 - w.w_star)) ≤ 2 * w.w_star + 1 + w.b_star := by
      have h1 := Nat.mul_div_le (2 * w.w_star + 1 + w.b_star) 4; omega
    rcases smart_pair33_or_fail (w := w.w_star) (b := w.b_star) (x := w.x_u) (y := w.y_v)
      (G_R := G_R) (G_B := G_B) (tgt := (w.x_u + w.y_v - 1 - w.w_star) + (G_R + G_B))
      (by omega) (by omega) (by omega) hsum_xy with ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hfail
    · have hdiv_le : (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) ≤ (2 * w.w_star + 1 - t + (w.b_star - t)) / 4 :=
        le_trans (Nat.div_le_div_right (by omega)) (Nat.div_le_div_left (by omega) (by omega))
      have hs := hRed t ht1 ht2 (lt_of_le_of_lt hdiv_le ht3)
      have : G_R + G_B + 1 ≤ w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) - t := by omega
      exact le_trans (Nat.add_le_add_left this _) hs
    · have hdiv_le : (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) ≤ (2 * w.w_star + 1 - t + (w.b_star - t)) / 4 :=
        le_trans (Nat.div_le_div_right (by omega)) (Nat.div_le_div_left (by omega) (by omega))
      have hs := hBlue t ht1 ht2 (lt_of_le_of_lt hdiv_le ht3)
      have : G_R + G_B + 1 ≤ w.w_star + G_R + G_B - (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) - t := by omega
      exact le_trans (Nat.add_le_add_left this _) hs
    · exact absurd hfail (noTrig_ge5_ge3_surp_ge_E_add_G_false hb_lt hEhi)
  · by_cases hu2eq : w.u = 2
    · have hx3 : 3 * w.x_u ≤ 2 * w.w_star + 1 + w.b_star := by
        have h1 : w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / 3 := by simpa [hu2eq] using hNT.2.2.1
        exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
      have hy5 : 5 * w.y_v ≤ 2 * w.w_star + 1 + w.b_star := by
        have h1 : w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / 5 :=
          le_trans hNT.2.2.2 (Nat.div_le_div_left (by omega) (by omega))
        exact le_trans (Nat.mul_le_mul_left 5 h1) (Nat.mul_div_le _ 5)
      have hEhi : 15 * (w.w_star + 1 + (w.x_u + w.y_v - 1 - w.w_star)) ≤ 8 * (2 * w.w_star + 1 + w.b_star) := by omega
      rcases smart_pair24_or_fail (w := w.w_star) (b := w.b_star) (bR := bR) (bB := bB)
        (x := w.x_u) (y := w.y_v) (G_R := G_R) (G_B := G_B) (tgt := G_R + G_B + 1)
        (by omega) (by omega) (by omega) (by omega) hx3 hy5 hsum_xy with
        ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hfail
      · have hs := hRed t ht1 ht2 (by rw [hu2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) = (2 * w.w_star + 1 - t + (bR - t)) / 3 := by rw [hu2eq]
        rw [hd] at hs; exact le_trans (Nat.add_le_add_left ht4 _) hs
      · have hdiv_le : (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) ≤ (2 * w.w_star + 1 - t + (bB - t)) / 5 :=
          Nat.div_le_div_left (by omega) (by omega)
        have hs := hBlue t ht1 ht2 (lt_of_le_of_lt hdiv_le ht3)
        exact le_trans (Nat.add_le_add_left (by omega) _) hs
      · exact absurd hfail (noTrig_ge5_u2_surp_ge_G_add_1_false hb_lt hbRB (by omega) hEhi)
    · have hv2eq : w.v = 2 := by omega
      have hu4 : 4 ≤ w.u := by omega
      have hy3 : 3 * w.y_v ≤ 2 * w.w_star + 1 + w.b_star := by
        have h1 : w.y_v ≤ (2 * w.w_star + 1 + w.b_star) / 3 := by simpa [hv2eq] using hNT.2.2.2
        exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
      have hx5 : 5 * w.x_u ≤ 2 * w.w_star + 1 + w.b_star := by
        have h1 : w.x_u ≤ (2 * w.w_star + 1 + w.b_star) / 5 :=
          le_trans hNT.2.2.1 (Nat.div_le_div_left (by omega) (by omega))
        exact le_trans (Nat.mul_le_mul_left 5 h1) (Nat.mul_div_le _ 5)
      have hEhi : 15 * (w.w_star + 1 + (w.y_v + w.x_u - 1 - w.w_star)) ≤ 8 * (2 * w.w_star + 1 + w.b_star) := by omega
      rcases smart_pair24_or_fail (w := w.w_star) (b := w.b_star) (bR := bB) (bB := bR)
        (x := w.y_v) (y := w.x_u) (G_R := G_B) (G_B := G_R) (tgt := G_B + G_R + 1)
        (by omega) (by omega) (by omega) (by omega) hy3 hx5 (by omega) with
        ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hfail
      · have hs := hBlue t ht1 ht2 (by rw [hv2eq]; exact ht3)
        have hd : (2 * w.w_star + 1 - t + (bB - t)) / (w.v + 1) = (2 * w.w_star + 1 - t + (bB - t)) / 3 := by rw [hv2eq]
        rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by omega) _) hs
      · have hdiv_le : (2 * w.w_star + 1 - t + (bR - t)) / (w.u + 1) ≤ (2 * w.w_star + 1 - t + (bR - t)) / 5 :=
          Nat.div_le_div_left (by omega) (by omega)
        have hs := hRed t ht1 ht2 (lt_of_le_of_lt hdiv_le ht3)
        exact le_trans (Nat.add_le_add_left (by omega) _) hs
      · exact absurd hfail (noTrig_ge5_u2_surp_ge_G_add_1_false hb_lt (by omega) (by omega) hEhi)
lemma stage1_noTrig_ge6_E_le_halfb {c : CaseIICtx} {K_max : Finset (Fin c.N)}
    {s : ℕ} (hs6 : 6 ≤ s) (ws : TrappedWitness c s) (hK : ws.K_star = K_max) (hNT : IsNoTrigBounded ws) :
    layerW c.F s - c.Δ ≤ (bdryDef c.G c.D K_max - 1) / 2 ∧
      (bdryDef c.G c.D K_max = 0 → layerW c.F s ≤ c.Δ) := by
  set w := K_max.card / 2
  set b := bdryDef c.G c.D K_max
  have hw_eq : ws.w_star = w := by simp [TrappedWitness.w_star, hK, w]
  have hb_eq : ws.b_star = b := by simp [TrappedWitness.b_star, hK, b]
  have ⟨hW_sub, _⟩ := ws.hWh_sub_Δ
  have hu := hNT.1; have hv := hNT.2.1; have huv := ws.huv
  have hx : ws.x_u ≤ (2 * w + 1 + b) / (ws.u + 1) := by simpa only [hw_eq, hb_eq] using hNT.2.2.1
  have hy : ws.y_v ≤ (2 * w + 1 + b) / (ws.v + 1) := by simpa only [hw_eq, hb_eq] using hNT.2.2.2
  have h3q : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have h4q : 4 * ((2 * w + 1 + b) / 4) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 4
  have h5q : 5 * ((2 * w + 1 + b) / 5) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 5
  have h6q : 6 * ((2 * w + 1 + b) / 6) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 6
  have hsum : ws.x_u + ws.y_v ≤
      max ((2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 6) ((2 * w + 1 + b) / 4 + (2 * w + 1 + b) / 5) := by
    by_cases h1 : ws.u = 2
    · have := le_trans hy (Nat.div_le_div_left (by omega : 6 ≤ ws.v + 1) (by omega))
      rw [h1] at hx; exact le_trans (by omega) (le_max_left ..)
    · by_cases h2 : ws.v = 2
      · have := le_trans hx (Nat.div_le_div_left (by omega : 6 ≤ ws.u + 1) (by omega))
        rw [h2] at hy; exact le_trans (by omega) (le_max_left ..)
      · rcases (show 4 ≤ ws.u ∨ 4 ≤ ws.v by omega) with h4 | h4
        · have := le_trans hx (Nat.div_le_div_left (by omega : 5 ≤ ws.u + 1) (by omega))
          have := le_trans hy (Nat.div_le_div_left (by omega : 4 ≤ ws.v + 1) (by omega))
          exact le_trans (by omega) (le_max_right ..)
        · have := le_trans hx (Nat.div_le_div_left (by omega : 4 ≤ ws.u + 1) (by omega))
          have := le_trans hy (Nat.div_le_div_left (by omega : 5 ≤ ws.v + 1) (by omega))
          exact le_trans (by omega) (le_max_right ..)
  rcases max_choice ((2 * w + 1 + b) / 3 + (2 * w + 1 + b) / 6)
    ((2 * w + 1 + b) / 4 + (2 * w + 1 + b) / 5) with hm | hm <;> rw [hm] at hsum
  · exact ⟨by omega, fun hb0 => by omega⟩
  · exact ⟨by omega, fun hb0 => by omega⟩
lemma caseII_degrees_of_large_defect {c : CaseIICtx} (top : CaseIITopData c) {s : ℕ}
    (z : TrappedWitness c s) (needed : 2 * c.Bonus + 3 ≤ z.b_star) : c.α = 3 ∧ 23 ≤ c.D := by
  have degree : c.α = 3 := by
    by_contra neq
    have ha : 1+3 ≤ c.α := by have := c.hα3; omega
    have total := c.defect_mul_le_twice_bonus ha
    rw [one_mul] at total
    have mem : z.b_star ≤ (c.Ks.map (bdryDef c.G c.D)).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem z.hK)
    omega
  have bon := bonus_ge2_of_bdry_pos c top z.hK (by change 1 ≤ z.b_star; omega)
  have b := c.hK_bounds z.hK
  change 3*z.b_star<c.D ∧ (c.D-z.b_star)%2=0 ∧ _ at b
  exact ⟨degree, by omega⟩
lemma noTrig_unpaid_ge6 {c : CaseIICtx} (top : CaseIITopData c) {s : ℕ} (hs : 6 ≤ s)
    (z : TrappedWitness c s) (nz : IsNoTrigBounded z)
    (unpaid : c.Δ + c.Bonus < layerW c.F s) :
    c.α = 3 ∧ 23 ≤ c.D ∧ 2*c.Bonus+3 ≤ z.b_star := by
  have half := (stage1_noTrig_ge6_E_le_halfb hs z rfl nz).1
  change layerW c.F s-c.Δ ≤ (z.b_star-1)/2 at half
  have needed : 2*c.Bonus+3 ≤ z.b_star := by omega
  exact ⟨(caseII_degrees_of_large_defect top z needed).1,
    (caseII_degrees_of_large_defect top z needed).2, needed⟩
lemma bounded_skip_payment_five {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    (w₁ : TrappedWitness ctx 5) (hNT₁ : IsNoTrigBounded w₁)
    (hnotEE : ¬ (Even (w₁.u - 1) ∧ Even (w₁.v - 1))) :
    (w₁.u = 2 ∨ w₁.v = 2) ∧ 2 * layerW ctx.F 5 + 3 ≤
      2 * ctx.Δ + tauAB ctx.H (w₁.u - 1) (w₁.v - 1) + ctx.Bonus := by
  have hKb := ctx.hK_bounds w₁.hK
  have ⟨hW5_sub, hW5_pos⟩ := w₁.hWh_sub_Δ
  have hsum_xy : w₁.w_star + 2 ≤ w₁.x_u + w₁.y_v := by omega
  have hu2 := hNT₁.1; have hv2 := hNT₁.2.1; have huv := w₁.huv
  have huv_cases : (w₁.u = 2 ∧ w₁.v = 4) ∨ (w₁.u = 4 ∧ w₁.v = 2) := by
    by_cases h3 : w₁.u = 3
    · exfalso
      have hv3 : w₁.v = 3 := by omega
      exact hnotEE ⟨by rw [h3]; decide, by rw [hv3]; decide⟩
    · omega
  have hbon1 := ctx.hBonus_pos
  have hbon2 : 1 ≤ w₁.b_star → 2 ≤ ctx.Bonus := fun hb => bonus_ge2_of_bdry_pos ctx htop w₁.hK hb
  have hcap_eq : noTrigBCap w₁.b_star w₁.u w₁.v = w₁.b_star := by
    unfold noTrigBCap; rw [if_neg (by omega)]
  have hw3 : 3 ≤ w₁.w_star := hKb.2.2.1
  obtain ⟨G_R, G_B, hG, _, hRed, hBlue, _, _⟩ := witness_multi_smart_full htop w₁ hu2 hv2
  have hsurp5 : layerW ctx.F 5 + (layerW ctx.F 5 - ctx.Δ) + 3 ≤
      ctx.Δ + tauAB ctx.H (w₁.u - 1) (w₁.v - 1) + ctx.Bonus := by
    by_cases hb0 : w₁.b_star = 0
    · rcases huv_cases with ⟨hu2e, hv4e⟩ | ⟨hu4e, hv2e⟩
      · have hx : w₁.x_u ≤ (2 * w₁.w_star + 1) / 3 := by simpa [hu2e, hb0] using hNT₁.2.2.1
        have hy : w₁.y_v ≤ (2 * w₁.w_star + 1) / 5 := by simpa [hv4e, hb0] using hNT₁.2.2.2
        rcases noTrig_s1_5_b0_surp hw3 hx hy hsum_xy with ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
        · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.u + 1) =
              (2 * w₁.w_star + 1 - t) / 3 := by rw [hcap_eq, hb0, hu2e]; simp
          have hs := hRed t ht1 (by omega) (by rw [hd]; omega)
          rw [hd] at hs; omega
        · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.v + 1) =
              (2 * w₁.w_star + 1 - t) / 5 := by rw [hcap_eq, hb0, hv4e]; simp
          have hs := hBlue t ht1 (by omega) (by rw [hd]; omega)
          rw [hd] at hs; omega
      · have hy : w₁.y_v ≤ (2 * w₁.w_star + 1) / 3 := by simpa [hv2e, hb0] using hNT₁.2.2.2
        have hx : w₁.x_u ≤ (2 * w₁.w_star + 1) / 5 := by simpa [hu4e, hb0] using hNT₁.2.2.1
        rcases noTrig_s1_5_b0_surp hw3 hy hx (by omega) with ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
        · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.v + 1) =
              (2 * w₁.w_star + 1 - t) / 3 := by rw [hcap_eq, hb0, hv2e]; simp
          have hs := hBlue t ht1 (by omega) (by rw [hd]; omega)
          rw [hd] at hs; omega
        · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.u + 1) =
              (2 * w₁.w_star + 1 - t) / 5 := by rw [hcap_eq, hb0, hu4e]; simp
          have hs := hRed t ht1 (by omega) (by rw [hd]; omega)
          rw [hd] at hs; omega
    · have hb1 : 1 ≤ w₁.b_star := by omega
      have hbon := hbon2 hb1
      have hG1 : w₁.b_star ≤ 6 * (G_R + G_B) + 1 := by rcases hG with h0 | h1; exact absurd h0 hb0; exact h1
      have hb_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
      rcases huv_cases with ⟨hu2e, hv4e⟩ | ⟨hu4e, hv2e⟩
      · have hx : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hu2e] using hNT₁.2.2.1
        have hy : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 5 := by simpa [hv4e] using hNT₁.2.2.2
        rcases noTrig_s1_5_multi_surp hw3 hb_lt hb1 hx hy hsum_xy hG1 with
          ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
        · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.u + 1) =
              (2 * w₁.w_star + 1 - t + (w₁.b_star - t)) / 3 := by rw [hcap_eq, hu2e]
          have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
          rw [hd] at hs; omega
        · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.v + 1) =
              (2 * w₁.w_star + 1 - t + (w₁.b_star - t)) / 5 := by rw [hcap_eq, hv4e]
          have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
          rw [hd] at hs; omega
      · have hy : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hv2e] using hNT₁.2.2.2
        have hx : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 5 := by simpa [hu4e] using hNT₁.2.2.1
        rcases noTrig_s1_5_multi_surp (G_R := G_B) (G_B := G_R) hw3 hb_lt hb1 hy hx (by omega)
            (by rwa [add_comm G_B G_R]) with ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
        · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.v + 1) =
              (2 * w₁.w_star + 1 - t + (w₁.b_star - t)) / 3 := by rw [hcap_eq, hv2e]
          have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
          rw [hd] at hs; omega
        · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.u + 1) =
              (2 * w₁.w_star + 1 - t + (w₁.b_star - t)) / 5 := by rw [hcap_eq, hu4e]
          have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
          rw [hd] at hs; omega
  constructor
  · rcases huv_cases with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
  · omega
lemma noTrig_close_s1_5_noEE (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    (hlow : ∀ h ∈ Finset.Icc 1 4, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (w₁ : TrappedWitness ctx 5) (hNT₁ : IsNoTrigBounded w₁)
    (hnotEE : ¬ (Even (w₁.u - 1) ∧ Even (w₁.v - 1)))
    {s₂ : ℕ} (hs₂_lo : 6 ≤ s₂) (hs₂_D : s₂ ≤ ctx.D)
    (hzo_mid : ∀ h ∈ Finset.Icc 6 (s₂ - 1), IsZOCovered ctx h) : ctx.Goal := by
  have hW_anti : layerW ctx.F s₂ ≤ layerW ctx.F 5 :=
    layerW_shiftFam_antitone ctx.hn ctx.hm ctx.hS (by omega) (by omega)
  have hu := hNT₁.1
  have hv := hNT₁.2.1
  have huv := w₁.huv
  obtain ⟨hone, hpay⟩ := bounded_skip_payment_five htop w₁ hNT₁ hnotEE
  refine trig_close_topTau_skip_alpha1 ctx (M := 4) (s := s₂) (α₀ := w₁.u - 1) (β₀ := w₁.v - 1)
    (by omega) hs₂_lo hs₂_D (by omega) (by rcases hone with h | h <;> omega)
    hlow hzo_mid (fun _ => 0)
    (fun h hh => by
      obtain ⟨α, β, hs, hle⟩ := noTrig_any_layer_covered ctx hallNT
        (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
      exact ⟨α, β, hs, by simpa using hle⟩) ?_
  simp only [Finset.sum_const_zero, add_zero]
  change layerW ctx.F 5 + layerW ctx.F s₂ + (if 4 = 3 then 1 else 4 / 2 + 1) ≤ _
  norm_num; omega
lemma trig_close_skip_M1_single_surp (ctx : CaseIICtx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    {M s₂ α₂ β₂ S : ℕ} (hM1 : 1 ≤ M) (hs₂_lo : M + 2 ≤ s₂) (hs₂_D : s₂ ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hsum2 : α₂ + β₂ = s₂ - 1)
    (hsurp2 : layerW ctx.F s₂ + S ≤ ctx.Δ + tauAB ctx.H α₂ β₂)
    (hpay : layerW ctx.F (M + 1) ≤ ctx.Δ + S + ctx.Bonus) : ctx.Goal := by
  refine trig_close_skip_M1_surp ctx hM1 (by omega) hlow
    (fun h => if h = s₂ then S else 0)
    (fun h hh => by
      by_cases heq : h = s₂
      · subst heq; exact ⟨α₂, β₂, hsum2, by simp [hsurp2]⟩
      · obtain ⟨α, β, hs, hle⟩ := noTrig_any_layer_covered ctx hallNT
          (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
        exact ⟨α, β, hs, by simp [if_neg heq, hle]⟩) ?_
  have hs₂_mem : s₂ ∈ Finset.Icc (M + 2) ctx.D := Finset.mem_Icc.mpr ⟨hs₂_lo, hs₂_D⟩
  rw [Finset.sum_ite_eq' (Finset.Icc (M + 2) ctx.D) s₂ (fun _ => S), if_pos hs₂_mem]
  exact hpay
lemma witness_pair_hK {ctx : CaseIICtx} {h₁ h₂ : ℕ}
    (w₁ : TrappedWitness ctx h₁) (w₂ : TrappedWitness ctx h₂) {G₁ G₂ : ℕ}
    (hG₁ : w₁.b_star = 0 ∨ w₁.b_star ≤ 6 * G₁ + 1)
    (hgap₁ : ∀ K₂ ∈ ctx.Ks, K₂ ≠ w₁.K_star →
      K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G₁)
    (hG₂ : w₂.b_star = 0 ∨ w₂.b_star ≤ 6 * G₂ + 1)
    (hgap₂ : ∀ K₂ ∈ ctx.Ks, K₂ ≠ w₂.K_star →
      K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G₂) :
    (w₁.w_star = w₂.w_star ∧ w₁.b_star = w₂.b_star ∧
      (w₁.b_star = 0 ∨ (w₁.b_star ≤ 6 * G₁ + 1 ∧ w₁.b_star ≤ 6 * G₂ + 1))) ∨
    (3 * G₁ + w₂.b_star + 1 ≥ w₂.w_star ∧ 3 * G₂ + w₁.b_star + 1 ≥ w₁.w_star ∧
      w₁.b_star ≤ 6 * G₁ + 1 ∧ w₂.b_star ≤ 6 * G₂ + 1) := by
  by_cases heq : w₁.K_star = w₂.K_star
  · left
    have hw : w₁.w_star = w₂.w_star := by dsimp only [TrappedWitness.w_star]; rw [heq]
    have hb : w₁.b_star = w₂.b_star := by dsimp only [TrappedWitness.b_star]; rw [heq]
    refine ⟨hw, hb, ?_⟩
    rcases hG₁ with h0 | h1
    · exact Or.inl h0
    · rcases hG₂ with h0 | h2
      · exact Or.inl (by omega)
      · exact Or.inr ⟨h1, by omega⟩
  · right
    have hg12 := hgap₁ w₂.K_star w₂.hK (Ne.symm heq)
    have hg21 := hgap₂ w₁.K_star w₁.hK heq
    have hKb1 := ctx.hK_bounds w₁.hK; have hKb2 := ctx.hK_bounds w₂.hK
    have h3_1 := Nat.mul_div_le (2 * w₁.w_star + 1 + w₁.b_star) 3
    have h3_2 := Nat.mul_div_le (2 * w₂.w_star + 1 + w₂.b_star) 3
    dsimp only [TrappedWitness.w_star, TrappedWitness.b_star] at *
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rcases hG₁ with h | h <;> omega
    · rcases hG₂ with h | h <;> omega
lemma w4_smart_bRB_or_fail {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    (w₁ : TrappedWitness ctx 4) (hNT₁ : IsNoTrigBounded w₁) (tgt : ℕ) :
    ∃ G₁ bR bB : ℕ, bR + bB ≤ w₁.b_star ∧
      (w₁.b_star = 0 ∨ w₁.b_star ≤ 6 * G₁ + 1) ∧
      (∀ K₂ ∈ ctx.Ks, K₂ ≠ w₁.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G₁) ∧
      12 * (w₁.w_star + 1 + (layerW ctx.F 4 - ctx.Δ)) ≤ 7 * (2 * w₁.w_star + 1 + w₁.b_star) ∧
      (layerW ctx.F 4 + tgt ≤ ctx.Δ + tauAB ctx.H (w₁.u - 1) (w₁.v - 1) ∨
        PairFail23 w₁.w_star w₁.b_star bR bB (layerW ctx.F 4 - ctx.Δ) G₁ tgt) := by
  have hKb := ctx.hK_bounds w₁.hK
  have ⟨hW_sub, hW_pos⟩ := w₁.hWh_sub_Δ
  have hu2 := hNT₁.1; have hv2 := hNT₁.2.1; have huv := w₁.huv
  have hsum_xy : w₁.w_star + 2 ≤ w₁.x_u + w₁.y_v := by omega
  have hb_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  obtain ⟨G_R, G_B, bR, bB, hbRB, hG, hgap, hRed, hBlue⟩ := witness_multi_smart_bRB_full htop w₁ hu2 hv2
  by_cases hu2eq : w₁.u = 2
  · have hv3eq : w₁.v = 3 := by omega
    have hx3 : 3 * w₁.x_u ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hu2eq] using hNT₁.2.2.1
      exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
    have hy4 : 4 * w₁.y_v ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4 := by simpa [hv3eq] using hNT₁.2.2.2
      exact le_trans (Nat.mul_le_mul_left 4 h1) (Nat.mul_div_le _ 4)
    refine ⟨G_R + G_B, bR, bB, hbRB, hG, hgap, by omega, ?_⟩
    rcases smart_pair23_or_fail (w := w₁.w_star) (b := w₁.b_star) (bR := bR) (bB := bB)
      (x := w₁.x_u) (y := w₁.y_v) (G_R := G_R) (G_B := G_B) (tgt := tgt)
      (by omega) (by omega) (by omega) (by omega) hx3 hy4 hsum_xy with
      ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hf
    · left
      have hd : (2 * w₁.w_star + 1 - t + (bR - t)) / (w₁.u + 1) = (2 * w₁.w_star + 1 - t + (bR - t)) / 3 := by rw [hu2eq]
      have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left ht4 _) hs
    · left
      have hd : (2 * w₁.w_star + 1 - t + (bB - t)) / (w₁.v + 1) = (2 * w₁.w_star + 1 - t + (bB - t)) / 4 := by rw [hv3eq]
      have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left ht4 _) hs
    · right; rwa [hW_sub]
  · have hu3eq : w₁.u = 3 := by omega
    have hv2eq : w₁.v = 2 := by omega
    have hy3 : 3 * w₁.y_v ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hv2eq] using hNT₁.2.2.2
      exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
    have hx4 : 4 * w₁.x_u ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4 := by simpa [hu3eq] using hNT₁.2.2.1
      exact le_trans (Nat.mul_le_mul_left 4 h1) (Nat.mul_div_le _ 4)
    refine ⟨G_R + G_B, bB, bR, by omega, hG, hgap, by omega, ?_⟩
    rcases smart_pair23_or_fail (w := w₁.w_star) (b := w₁.b_star) (bR := bB) (bB := bR)
      (x := w₁.y_v) (y := w₁.x_u) (G_R := G_B) (G_B := G_R) (tgt := tgt)
      (by omega) (by omega) (by omega) (by omega) hy3 hx4 (by omega) with
      ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hf
    · left
      have hd : (2 * w₁.w_star + 1 - t + (bB - t)) / (w₁.v + 1) = (2 * w₁.w_star + 1 - t + (bB - t)) / 3 := by rw [hv2eq]
      have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by omega) _) hs
    · left
      have hd : (2 * w₁.w_star + 1 - t + (bR - t)) / (w₁.u + 1) = (2 * w₁.w_star + 1 - t + (bR - t)) / 4 := by rw [hu3eq]
      have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by omega) _) hs
    · right
      have hE : w₁.y_v + w₁.x_u - 1 - w₁.w_star = layerW ctx.F 4 - ctx.Δ := by omega
      have hGcomm : G_B + G_R = G_R + G_B := add_comm _ _
      rwa [hE, hGcomm] at hf
private lemma w4_smart_full_or_fail {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    (w₁ : TrappedWitness ctx 4) (hNT₁ : IsNoTrigBounded w₁) (tgt : ℕ) :
    ∃ G₁ : ℕ, (w₁.b_star = 0 ∨ w₁.b_star ≤ 6 * G₁ + 1) ∧
      (∀ K₂ ∈ ctx.Ks, K₂ ≠ w₁.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G₁) ∧
      12 * (w₁.w_star + 1 + (layerW ctx.F 4 - ctx.Δ)) ≤ 7 * (2 * w₁.w_star + 1 + w₁.b_star) ∧
      (layerW ctx.F 4 + tgt ≤ ctx.Δ + tauAB ctx.H (w₁.u - 1) (w₁.v - 1) ∨
        PairFail23 w₁.w_star w₁.b_star w₁.b_star w₁.b_star (layerW ctx.F 4 - ctx.Δ) G₁ tgt) := by
  have hKb := ctx.hK_bounds w₁.hK
  have ⟨hW_sub, hW_pos⟩ := w₁.hWh_sub_Δ
  have hu2 := hNT₁.1; have hv2 := hNT₁.2.1; have huv := w₁.huv
  have hsum_xy : w₁.w_star + 2 ≤ w₁.x_u + w₁.y_v := by omega
  have hb_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hcap_eq : noTrigBCap w₁.b_star w₁.u w₁.v = w₁.b_star := by
    unfold noTrigBCap; rw [if_neg (by omega)]
  obtain ⟨G_R, G_B, hG, hgap, hRed, hBlue, _, _⟩ := witness_multi_smart_full htop w₁ hu2 hv2
  by_cases hu2eq : w₁.u = 2
  · have hv3eq : w₁.v = 3 := by omega
    have hx3 : 3 * w₁.x_u ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hu2eq] using hNT₁.2.2.1
      exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
    have hy4 : 4 * w₁.y_v ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4 := by simpa [hv3eq] using hNT₁.2.2.2
      exact le_trans (Nat.mul_le_mul_left 4 h1) (Nat.mul_div_le _ 4)
    refine ⟨G_R + G_B, hG, hgap, by omega, ?_⟩
    rcases smart_pair23_or_fail (w := w₁.w_star) (b := w₁.b_star) (bR := w₁.b_star) (bB := w₁.b_star)
      (x := w₁.x_u) (y := w₁.y_v) (G_R := G_R) (G_B := G_B) (tgt := tgt)
      (by omega) (by omega) (by omega) (by omega) hx3 hy4 hsum_xy with
      ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hf
    · left
      have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.u + 1) =
          (2 * w₁.w_star + 1 - t + (w₁.b_star - t)) / 3 := by rw [hcap_eq, hu2eq]
      have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left ht4 _) hs
    · left
      have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.v + 1) =
          (2 * w₁.w_star + 1 - t + (w₁.b_star - t)) / 4 := by rw [hcap_eq, hv3eq]
      have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left ht4 _) hs
    · right; rwa [hW_sub]
  · have hu3eq : w₁.u = 3 := by omega
    have hv2eq : w₁.v = 2 := by omega
    have hy3 : 3 * w₁.y_v ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hv2eq] using hNT₁.2.2.2
      exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
    have hx4 : 4 * w₁.x_u ≤ 2 * w₁.w_star + 1 + w₁.b_star := by
      have h1 : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4 := by simpa [hu3eq] using hNT₁.2.2.1
      exact le_trans (Nat.mul_le_mul_left 4 h1) (Nat.mul_div_le _ 4)
    refine ⟨G_R + G_B, hG, hgap, by omega, ?_⟩
    rcases smart_pair23_or_fail (w := w₁.w_star) (b := w₁.b_star) (bR := w₁.b_star) (bB := w₁.b_star)
      (x := w₁.y_v) (y := w₁.x_u) (G_R := G_B) (G_B := G_R) (tgt := tgt)
      (by omega) (by omega) (by omega) (by omega) hy3 hx4 (by omega) with
      ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hf
    · left
      have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.v + 1) =
          (2 * w₁.w_star + 1 - t + (w₁.b_star - t)) / 3 := by rw [hcap_eq, hv2eq]
      have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by omega) _) hs
    · left
      have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.u + 1) =
          (2 * w₁.w_star + 1 - t + (w₁.b_star - t)) / 4 := by rw [hcap_eq, hu3eq]
      have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by omega) _) hs
    · right
      have hE : w₁.y_v + w₁.x_u - 1 - w₁.w_star = layerW ctx.F 4 - ctx.Δ := by omega
      have hGcomm : G_B + G_R = G_R + G_B := add_comm _ _
      rwa [hE, hGcomm] at hf
theorem noTrig_close_s1_4_trapped_s2 (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    (hlow : ∀ h ∈ Finset.Icc 1 3, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (w₁ : TrappedWitness ctx 4) (hNT₁ : IsNoTrigBounded w₁)
    {s₂ : ℕ} (hs₂_lo : 5 ≤ s₂) (hs₂_D : s₂ ≤ ctx.D)
    (hzo_mid : ∀ h ∈ Finset.Icc 5 (s₂ - 1), IsZOCovered ctx h)
    (w₂ : TrappedWitness ctx s₂) (hNT₂ : IsNoTrigBounded w₂) : ctx.Goal := by
  have hKb₁ := ctx.hK_bounds w₁.hK; have hKb₂ := ctx.hK_bounds w₂.hK
  have ⟨hW1_sub, hW1_pos⟩ := w₁.hWh_sub_Δ; have ⟨hW2_sub, hW2_pos⟩ := w₂.hWh_sub_Δ
  have hu1_2 := hNT₁.1; have hv1_2 := hNT₁.2.1; have huv1 := w₁.huv
  have hu2_2 := hNT₂.1; have hv2_2 := hNT₂.2.1; have huv2 := w₂.huv
  have hone1 : w₁.u - 1 = 1 ∨ w₁.v - 1 = 1 := by omega
  have hE21 : layerW ctx.F s₂ - ctx.Δ ≤ layerW ctx.F 4 - ctx.Δ := by
    have hW_anti : layerW ctx.F s₂ ≤ layerW ctx.F 4 :=
      layerW_shiftFam_antitone ctx.hn ctx.hm ctx.hS (by omega) (by omega)
    omega
  have hbon1 := ctx.hBonus_pos
  have hbon2 : 1 ≤ w₁.b_star ∨ 1 ≤ w₂.b_star → 2 ≤ ctx.Bonus := fun h => by
    rcases h with h1 | h2
    · exact bonus_ge2_of_bdry_pos ctx htop w₁.hK h1
    · exact bonus_ge2_of_bdry_pos ctx htop w₂.hK h2
  have hhi_zero : ∀ h ∈ Finset.Icc (s₂ + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + 0 ≤ ctx.Δ + tauAB ctx.H α β := fun h hh => by
    obtain ⟨α, β, hs, hle⟩ := noTrig_any_layer_covered ctx hallNT
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
    exact ⟨α, β, hs, by simpa using hle⟩
  by_cases hE1_bon : layerW ctx.F 4 ≤ ctx.Δ + ctx.Bonus
  · refine trig_close_skip_one ctx (M := 3) (s := 4) (by omega) le_rfl (by omega) hlow
      (fun h => if hh : h ∈ Finset.Icc 5 ctx.D then (noTrig_any_layer_covered ctx hallNT (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)).choose else 0)
      (fun h => if hh : h ∈ Finset.Icc 5 ctx.D then (noTrig_any_layer_covered ctx hallNT (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)).choose_spec.choose else 0)
      (fun _ => 0) (fun h hh => by simp at hh)
      (fun h hh => by
        simp only [dif_pos hh, add_zero]
        exact (noTrig_any_layer_covered ctx hallNT (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)).choose_spec.choose_spec) ?_
    simp only [Finset.sum_const_zero, add_zero]; exact hE1_bon
  by_cases hE2_lt_bon : layerW ctx.F s₂ < ctx.Δ + ctx.Bonus
  · have htau4 := noTrig_layerW_le_add_tauAB ctx w₁.hhT w₁ hu1_2 hv1_2
    refine trig_close_topTau_skip_alpha1 ctx (M := 3) (s := s₂) (α₀ := w₁.u - 1) (β₀ := w₁.v - 1)
      le_rfl hs₂_lo hs₂_D (by omega) hone1 hlow hzo_mid (fun _ => 0) hhi_zero ?_
    change layerW ctx.F 4 + layerW ctx.F s₂ + (if 3 = 3 then 1 else _) ≤ _
    simp only [↓reduceIte, Finset.sum_const_zero, add_zero]; omega
  set E₁ := layerW ctx.F 4 - ctx.Δ
  set E₂ := layerW ctx.F s₂ - ctx.Δ
  have ht1 : ctx.Bonus ≤ E₂ := by dsimp only [E₂]; omega
  have ht2 : ctx.Bonus + 1 ≤ E₁ := by dsimp only [E₁]; omega
  have hb₁_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hb₁₂_lt : 3 * w₁.b_star < 2 * w₂.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hb₂₁_lt : 3 * w₂.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hb₂_lt : 3 * w₂.b_star < 2 * w₂.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hsum_xy₂ : w₂.w_star + 2 ≤ w₂.x_u + w₂.y_v := by omega
  obtain ⟨G_R₂, G_B₂, bR₂, bB₂, hbRB₂, hG₂, hgap₂, hRed₂, hBlue₂⟩ :=
    witness_multi_smart_bRB_full htop w₂ hu2_2 hv2_2
  by_cases h33 : 3 ≤ w₂.u ∧ 3 ≤ w₂.v
  · obtain ⟨G₁, hG₁, hgap₁, hE₁_hi, hres₁⟩ := w4_smart_full_or_fail htop w₁ hNT₁ (E₂ + 1 - ctx.Bonus)
    rcases hres₁ with hok₁ | hf₁
    · refine trig_close_topTau_skip_alpha1 ctx (M := 3) (s := s₂) (α₀ := w₁.u - 1) (β₀ := w₁.v - 1)
        le_rfl hs₂_lo hs₂_D (by omega) hone1 hlow hzo_mid (fun _ => 0) hhi_zero ?_
      change layerW ctx.F 4 + layerW ctx.F s₂ + (if 3 = 3 then 1 else _) ≤ _
      simp only [↓reduceIte, Finset.sum_const_zero, add_zero]; dsimp only [E₂] at hok₁ ht1; omega
    · have hx4 : w₂.x_u ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 4 :=
        le_trans hNT₂.2.2.1 (Nat.div_le_div_left (by omega) (by omega))
      have hy4 : w₂.y_v ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 4 :=
        le_trans hNT₂.2.2.2 (Nat.div_le_div_left (by omega) (by omega))
      have hE₂_hi : 2 * (w₂.w_star + 1 + E₂) ≤ 2 * w₂.w_star + 1 + w₂.b_star := by
        have h1 := Nat.mul_div_le (2 * w₂.w_star + 1 + w₂.b_star) 4; dsimp only [E₂]; omega
      rcases smart_pair33_or_fail (w := w₂.w_star) (b := w₂.b_star) (x := w₂.x_u) (y := w₂.y_v)
        (G_R := G_R₂) (G_B := G_B₂) (tgt := E₁ - ctx.Bonus)
        (by omega) (by omega) (by omega) hsum_xy₂ with ⟨t, ht_1, ht_2, ht_3, ht_4⟩ | ⟨t, ht_1, ht_2, ht_3, ht_4⟩ | hf₂
      · have hdiv_le : (2 * w₂.w_star + 1 - t + (bR₂ - t)) / (w₂.u + 1) ≤ (2 * w₂.w_star + 1 - t + (w₂.b_star - t)) / 4 :=
          le_trans (Nat.div_le_div_right (by omega)) (Nat.div_le_div_left (by omega) (by omega))
        have hs := hRed₂ t ht_1 ht_2 (lt_of_le_of_lt hdiv_le ht_3)
        exact trig_close_skip_M1_single_surp ctx hallNT (M := 3) (s₂ := s₂)
          (α₂ := w₂.u - 1) (β₂ := w₂.v - 1) (S := E₁ - ctx.Bonus)
          (by omega) hs₂_lo hs₂_D hlow (by omega)
          (le_trans (Nat.add_le_add_left (by omega) _) hs)
          (by change layerW ctx.F 4 ≤ _; dsimp only [E₁] at ht2 ⊢; omega)
      · have hdiv_le : (2 * w₂.w_star + 1 - t + (bB₂ - t)) / (w₂.v + 1) ≤ (2 * w₂.w_star + 1 - t + (w₂.b_star - t)) / 4 :=
          le_trans (Nat.div_le_div_right (by omega)) (Nat.div_le_div_left (by omega) (by omega))
        have hs := hBlue₂ t ht_1 ht_2 (lt_of_le_of_lt hdiv_le ht_3)
        exact trig_close_skip_M1_single_surp ctx hallNT (M := 3) (s₂ := s₂)
          (α₂ := w₂.u - 1) (β₂ := w₂.v - 1) (S := E₁ - ctx.Bonus)
          (by omega) hs₂_lo hs₂_D hlow (by omega)
          (le_trans (Nat.add_le_add_left (by omega) _) hs)
          (by change layerW ctx.F 4 ≤ _; dsimp only [E₁] at ht2 ⊢; omega)
      · have hK := witness_pair_hK w₁ w₂ hG₁ hgap₁ hG₂ hgap₂
        have hf₂' : PairFail33 w₂.w_star w₂.b_star E₂ (G_R₂ + G_B₂) (E₁ - ctx.Bonus) := by
          dsimp only [E₂]; rwa [← hW2_sub] at hf₂
        exact False.elim (noTrig_pair_4_5_ge3_false hKb₁.2.2.1 hKb₂.2.2.1
          hb₁_lt hb₁₂_lt hb₂₁_lt hb₂_lt (by dsimp only [E₁]; omega) (by dsimp only [E₂]; omega) hE21
          hE₁_hi hE₂_hi hbon1 hbon2 hK ht1 ht2 hf₁ hf₂')
  · obtain ⟨G₁, bR₁, bB₁, hbRB₁, hG₁, hgap₁, hE₁_hi, hres₁⟩ := w4_smart_bRB_or_fail htop w₁ hNT₁ (E₂ + 1 - ctx.Bonus)
    rcases hres₁ with hok₁ | hf₁
    · refine trig_close_topTau_skip_alpha1 ctx (M := 3) (s := s₂) (α₀ := w₁.u - 1) (β₀ := w₁.v - 1)
        le_rfl hs₂_lo hs₂_D (by omega) hone1 hlow hzo_mid (fun _ => 0) hhi_zero ?_
      change layerW ctx.F 4 + layerW ctx.F s₂ + (if 3 = 3 then 1 else _) ≤ _
      simp only [↓reduceIte, Finset.sum_const_zero, add_zero]; dsimp only [E₂] at hok₁ ht1; omega
    · have hK := witness_pair_hK w₁ w₂ hG₁ hgap₁ hG₂ hgap₂
      by_cases hu2eq : w₂.u = 2
      · have hx3 : 3 * w₂.x_u ≤ 2 * w₂.w_star + 1 + w₂.b_star := by
          have h1 : w₂.x_u ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 3 := by simpa [hu2eq] using hNT₂.2.2.1
          exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
        have hy5 : 5 * w₂.y_v ≤ 2 * w₂.w_star + 1 + w₂.b_star := by
          have h1 : w₂.y_v ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 5 :=
            le_trans hNT₂.2.2.2 (Nat.div_le_div_left (by omega) (by omega))
          exact le_trans (Nat.mul_le_mul_left 5 h1) (Nat.mul_div_le _ 5)
        have hE₂_hi : 15 * (w₂.w_star + 1 + E₂) ≤ 8 * (2 * w₂.w_star + 1 + w₂.b_star) := by
          dsimp only [E₂]; omega
        rcases smart_pair24_or_fail (w := w₂.w_star) (b := w₂.b_star) (bR := bR₂) (bB := bB₂)
          (x := w₂.x_u) (y := w₂.y_v) (G_R := G_R₂) (G_B := G_B₂) (tgt := E₁ - ctx.Bonus)
          (by omega) (by omega) (by omega) (by omega) hx3 hy5 hsum_xy₂ with
          ⟨t, ht_1, ht_2, ht_3, ht_4⟩ | ⟨t, ht_1, ht_2, ht_3, ht_4⟩ | hf₂
        · have hd : (2 * w₂.w_star + 1 - t + (bR₂ - t)) / (w₂.u + 1) = (2 * w₂.w_star + 1 - t + (bR₂ - t)) / 3 := by rw [hu2eq]
          have hs := hRed₂ t ht_1 ht_2 (by rw [hd]; exact ht_3)
          rw [hd] at hs
          exact trig_close_skip_M1_single_surp ctx hallNT (M := 3) (s₂ := s₂)
            (α₂ := w₂.u - 1) (β₂ := w₂.v - 1) (S := E₁ - ctx.Bonus)
            (by omega) hs₂_lo hs₂_D hlow (by omega)
            (le_trans (Nat.add_le_add_left ht_4 _) hs)
            (by change layerW ctx.F 4 ≤ _; dsimp only [E₁] at ht2 ⊢; omega)
        · have hdiv_le : (2 * w₂.w_star + 1 - t + (bB₂ - t)) / (w₂.v + 1) ≤ (2 * w₂.w_star + 1 - t + (bB₂ - t)) / 5 :=
            Nat.div_le_div_left (by omega) (by omega)
          have hs := hBlue₂ t ht_1 ht_2 (lt_of_le_of_lt hdiv_le ht_3)
          exact trig_close_skip_M1_single_surp ctx hallNT (M := 3) (s₂ := s₂)
            (α₂ := w₂.u - 1) (β₂ := w₂.v - 1) (S := E₁ - ctx.Bonus)
            (by omega) hs₂_lo hs₂_D hlow (by omega)
            (le_trans (Nat.add_le_add_left (by omega) _) hs)
            (by change layerW ctx.F 4 ≤ _; dsimp only [E₁] at ht2 ⊢; omega)
        · have hf₂' : PairFail24 w₂.w_star w₂.b_star bR₂ bB₂ E₂ (G_R₂ + G_B₂) (E₁ - ctx.Bonus) := by
            dsimp only [E₂]; rwa [← hW2_sub] at hf₂
          exact False.elim (noTrig_pair_4_5_u2_false hKb₁.2.2.1 hKb₂.2.2.1
            hb₁_lt hb₁₂_lt hb₂₁_lt hb₂_lt hbRB₁ hbRB₂
            (by dsimp only [E₁]; omega) (by dsimp only [E₂]; omega) hE21
            hE₁_hi hE₂_hi hbon1 hbon2 hK ht1 ht2 hf₁ hf₂')
      · have hv2eq : w₂.v = 2 := by omega
        have hu4 : 4 ≤ w₂.u := by omega
        have hy3 : 3 * w₂.y_v ≤ 2 * w₂.w_star + 1 + w₂.b_star := by
          have h1 : w₂.y_v ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 3 := by simpa [hv2eq] using hNT₂.2.2.2
          exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
        have hx5 : 5 * w₂.x_u ≤ 2 * w₂.w_star + 1 + w₂.b_star := by
          have h1 : w₂.x_u ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 5 :=
            le_trans hNT₂.2.2.1 (Nat.div_le_div_left (by omega) (by omega))
          exact le_trans (Nat.mul_le_mul_left 5 h1) (Nat.mul_div_le _ 5)
        have hE₂_hi : 15 * (w₂.w_star + 1 + E₂) ≤ 8 * (2 * w₂.w_star + 1 + w₂.b_star) := by
          dsimp only [E₂]; omega
        rcases smart_pair24_or_fail (w := w₂.w_star) (b := w₂.b_star) (bR := bB₂) (bB := bR₂)
          (x := w₂.y_v) (y := w₂.x_u) (G_R := G_B₂) (G_B := G_R₂) (tgt := E₁ - ctx.Bonus)
          (by omega) (by omega) (by omega) (by omega) hy3 hx5 (by omega) with
          ⟨t, ht_1, ht_2, ht_3, ht_4⟩ | ⟨t, ht_1, ht_2, ht_3, ht_4⟩ | hf₂
        · have hd : (2 * w₂.w_star + 1 - t + (bB₂ - t)) / (w₂.v + 1) = (2 * w₂.w_star + 1 - t + (bB₂ - t)) / 3 := by rw [hv2eq]
          have hs := hBlue₂ t ht_1 ht_2 (by rw [hd]; exact ht_3)
          rw [hd] at hs
          exact trig_close_skip_M1_single_surp ctx hallNT (M := 3) (s₂ := s₂)
            (α₂ := w₂.u - 1) (β₂ := w₂.v - 1) (S := E₁ - ctx.Bonus)
            (by omega) hs₂_lo hs₂_D hlow (by omega)
            (le_trans (Nat.add_le_add_left (by omega) _) hs)
            (by change layerW ctx.F 4 ≤ _; dsimp only [E₁] at ht2 ⊢; omega)
        · have hdiv_le : (2 * w₂.w_star + 1 - t + (bR₂ - t)) / (w₂.u + 1) ≤ (2 * w₂.w_star + 1 - t + (bR₂ - t)) / 5 :=
            Nat.div_le_div_left (by omega) (by omega)
          have hs := hRed₂ t ht_1 ht_2 (lt_of_le_of_lt hdiv_le ht_3)
          exact trig_close_skip_M1_single_surp ctx hallNT (M := 3) (s₂ := s₂)
            (α₂ := w₂.u - 1) (β₂ := w₂.v - 1) (S := E₁ - ctx.Bonus)
            (by omega) hs₂_lo hs₂_D hlow (by omega)
            (le_trans (Nat.add_le_add_left (by omega) _) hs)
            (by change layerW ctx.F 4 ≤ _; dsimp only [E₁] at ht2 ⊢; omega)
        · have hE2_comm : w₂.y_v + w₂.x_u - 1 - w₂.w_star = E₂ := by dsimp only [E₂]; omega
          have hG2_comm : G_B₂ + G_R₂ = G_R₂ + G_B₂ := add_comm _ _
          have hf₂' : PairFail24 w₂.w_star w₂.b_star bB₂ bR₂ E₂ (G_R₂ + G_B₂) (E₁ - ctx.Bonus) := by
            rwa [hE2_comm, hG2_comm] at hf₂
          exact False.elim (noTrig_pair_4_5_u2_false hKb₁.2.2.1 hKb₂.2.2.1
            hb₁_lt hb₁₂_lt hb₂₁_lt hb₂_lt hbRB₁ (by omega)
            (by dsimp only [E₁]; omega) (by dsimp only [E₂]; omega) hE21
            hE₁_hi hE₂_hi hbon1 hbon2 hK ht1 ht2 hf₁ hf₂')
lemma untrapped_bad_not_dom_k0 {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h₁ h' : ℕ}
    (w₁ : TrappedWitness ctx h₁) (hh' : h' ∈ Finset.Icc 2 ctx.D)
    (hnotT : h' ∉ ctx.T) (hnotZO : ¬ IsZOCovered ctx h') :
    ∃ U' V' : ℕ, 2 ≤ U' ∧ 2 ≤ V' ∧ U' + V' = h' + 1 ∧ ¬ (w₁.u ≤ U' ∧ w₁.v ≤ V') := by
  have hh'2 : 2 ≤ h' := (Finset.mem_Icc.mp hh').1
  have hWh_le : layerW ctx.F h' ≤ ctx.Δ + layerW ctx.F' h' := by
    by_contra hgt; push Not at hgt
    exact hnotT (mem_trappedLayers_iff.mpr ⟨hh', hgt⟩)
  have hpos : 1 ≤ layerW ctx.F' h' := by
    by_contra h0; push Not at h0
    exact hnotZO ⟨0, h' - 1, by omega, Or.inl rfl, by omega⟩
  obtain ⟨z', hz', U', V', hU'1, hV'1, hUV', hAn, hBm, hEq⟩ :=
    layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS' (by omega) hpos
  change layerW ctx.F' h' = countGe ctx.n U' + countGe ctx.m V' - (ctx.d + ctx.Δ) - 1 at hEq
  have hz'_le := ctx.hS' z' hz'
  have hU'2 : 2 ≤ U' := by
    by_contra hlt; push Not at hlt
    have hU1 : U' = 1 := by omega
    have hVh : V' = h' := by omega
    let a0 := dropSeqIter (ctx.n.drop z') 0
    let b0 := dropSeqIter (ctx.m.drop (ctx.d + ctx.Δ - z')) 0
    have hca : countGe a0 1 = countGe ctx.n 1 - z' := by
      dsimp only [a0]; rw [caseII_countGe_dropSeqIter _ 0 1 le_rfl, Nat.add_zero, ns_countGe_drop_antitone ctx.hn.2.2]
    have hcb : countGe b0 h' = countGe ctx.m h' - (ctx.d + ctx.Δ - z') := by
      dsimp only [b0]; rw [caseII_countGe_dropSeqIter _ 0 h' (by omega), Nat.add_zero, ns_countGe_drop_antitone ctx.hm.2.2]
    have ha0_ne : a0 ≠ [] := fun hn0 => by
      have h0 : countGe a0 1 = 0 := by rw [hn0]; simp [countGe]
      rw [hU1] at hAn; omega
    have hb0_ne : b0 ≠ [] := fun hn0 => by
      have h0 : countGe b0 h' = 0 := by rw [hn0]; simp [countGe]
      rw [hVh] at hBm; omega
    have hmem : (a0, b0) ∈ ctx.F' := by
      rw [CaseIICtx.F', mem_shiftFam_iff]
      exact ⟨⟨ha0_ne, hb0_ne⟩, z', hz', 0, by omega, rfl, by simp [b0, hk0]⟩
    have htau := tauAB_ge_of_arrows (a := a0) (b := b0) (ctx.hH_arr _ hmem) (u := 1) (v := h')
      le_rfl (by omega) (by rw [hU1] at hAn; omega) (by rw [hVh] at hBm; omega)
    simp only [Nat.sub_self] at htau
    exact hnotZO ⟨0, h' - 1, by omega, Or.inl rfl, by rw [hU1, hVh] at hEq; omega⟩
  have hV'2 : 2 ≤ V' := by
    by_contra hlt; push Not at hlt
    have hV1 : V' = 1 := by omega
    have hUh : U' = h' := by omega
    let a0 := dropSeqIter (ctx.n.drop z') 0
    let b0 := dropSeqIter (ctx.m.drop (ctx.d + ctx.Δ - z')) 0
    have hca : countGe a0 h' = countGe ctx.n h' - z' := by
      dsimp only [a0]; rw [caseII_countGe_dropSeqIter _ 0 h' (by omega), Nat.add_zero, ns_countGe_drop_antitone ctx.hn.2.2]
    have hcb : countGe b0 1 = countGe ctx.m 1 - (ctx.d + ctx.Δ - z') := by
      dsimp only [b0]; rw [caseII_countGe_dropSeqIter _ 0 1 le_rfl, Nat.add_zero, ns_countGe_drop_antitone ctx.hm.2.2]
    have ha0_ne : a0 ≠ [] := fun hn0 => by
      have h0 : countGe a0 h' = 0 := by rw [hn0]; simp [countGe]
      rw [hUh] at hAn; omega
    have hb0_ne : b0 ≠ [] := fun hn0 => by
      have h0 : countGe b0 1 = 0 := by rw [hn0]; simp [countGe]
      rw [hV1] at hBm; omega
    have hmem : (a0, b0) ∈ ctx.F' := by
      rw [CaseIICtx.F', mem_shiftFam_iff]
      exact ⟨⟨ha0_ne, hb0_ne⟩, z', hz', 0, by omega, rfl, by simp [b0, hk0]⟩
    have htau := tauAB_ge_of_arrows (a := a0) (b := b0) (ctx.hH_arr _ hmem) (u := h') (v := 1)
      (by omega) le_rfl (by rw [hUh] at hAn; omega) (by rw [hV1] at hBm; omega)
    simp only [Nat.sub_self] at htau
    exact hnotZO ⟨h' - 1, 0, by omega, Or.inr (Or.inl rfl), by rw [hUh, hV1] at hEq; omega⟩
  obtain ⟨x₁, hx₁S, c₁, hc₁, ha₁, hb₁, _⟩ := trappedWitness_to_UV w₁
  have hndom := untrapped_no_dom w₁ hx₁S hc₁ ha₁ hb₁ hz' hAn hBm
  exact ⟨U', V', hU'2, hV'2, by omega, fun ⟨hu, hv⟩ => hndom ⟨by omega, by omega⟩⟩
lemma u_le2_v_le2_all_bad_trapped {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h₁ : ℕ}
    (w₁ : TrappedWitness ctx h₁) (hu2 : w₁.u ≤ 2) (hv2 : w₁.v ≤ 2)
    {h' : ℕ} (hh' : h' ∈ Finset.Icc 2 ctx.D) (hnotZO : ¬ IsZOCovered ctx h') :
    h' ∈ ctx.T := by
  by_contra hnotT
  obtain ⟨U', V', hU'2, hV'2, _, hndom⟩ := untrapped_bad_not_dom_k0 hk0 w₁ hh' hnotT hnotZO
  exact hndom ⟨le_trans hu2 hU'2, le_trans hv2 hV'2⟩
theorem noTrig_close_s1_4_untrapped_s2 (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    (hlow : ∀ h ∈ Finset.Icc 1 3, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (w₁ : TrappedWitness ctx 4) (hNT₁ : IsNoTrigBounded w₁)
    {s₂ : ℕ} (hs₂_lo : 5 ≤ s₂) (hs₂_D : s₂ ≤ ctx.D)
    (hzo_mid : ∀ h ∈ Finset.Icc 5 (s₂ - 1), IsZOCovered ctx h)
    (hs₂_notT : s₂ ∉ ctx.T) (hs₂_notZO : ¬ IsZOCovered ctx s₂)
    (hbpos_two_bad : 1 ≤ w₁.b_star → (∀ h ∈ Finset.Icc (s₂ + 1) ctx.D, IsZOCovered ctx h) → ctx.Goal) :
    ctx.Goal := by
  have hKb₁ := ctx.hK_bounds w₁.hK
  have ⟨hW1_sub, hW1_pos⟩ := w₁.hWh_sub_Δ
  have hu1_2 := hNT₁.1; have hv1_2 := hNT₁.2.1; have huv1 := w₁.huv
  have hone1 : w₁.u - 1 = 1 ∨ w₁.v - 1 = 1 := by omega
  by_cases hb0 : w₁.b_star = 0
  · obtain ⟨u₂, v₂, hu₂, hv₂, huv₂, _, hobs⟩ :=
      untrapped_bad_pack_obstruction ctx (Finset.mem_Icc.mpr ⟨by omega, hs₂_D⟩) hs₂_notT hs₂_notZO w₁.hK
    have hsurp2 : layerW ctx.F s₂ + (w₁.w_star - (2 * w₁.w_star + 1) / 3) ≤
        ctx.Δ + tauAB ctx.H (u₂ - 1) (v₂ - 1) := by
      have hw_eq : w₁.K_star.card / 2 = w₁.w_star := rfl
      have hb_eq : bdryDef ctx.G ctx.D w₁.K_star = w₁.b_star := rfl
      rw [hw_eq, hb_eq] at hobs
      have h1 : gap2Q w₁.w_star w₁.b_star u₂ ≤ (2 * w₁.w_star + 1) / 3 := by
        unfold gap2Q; rw [hb0, add_zero]; exact Nat.div_le_div_left (by omega) (by omega)
      have h2 : gap2Q w₁.w_star w₁.b_star v₂ ≤ (2 * w₁.w_star + 1) / 3 := by
        unfold gap2Q; rw [hb0, add_zero]; exact Nat.div_le_div_left (by omega) (by omega)
      rcases hobs with h | h <;> omega
    have hE4_hi : layerW ctx.F 4 - ctx.Δ ≤ (2 * w₁.w_star + 1) / 3 + (2 * w₁.w_star + 1) / 4 - 1 - w₁.w_star := by
      by_cases hu2eq : w₁.u = 2
      · have hv3eq : w₁.v = 3 := by omega
        have hx : w₁.x_u ≤ (2 * w₁.w_star + 1) / 3 := by simpa [hu2eq, hb0] using hNT₁.2.2.1
        have hy : w₁.y_v ≤ (2 * w₁.w_star + 1) / 4 := by simpa [hv3eq, hb0] using hNT₁.2.2.2
        omega
      · have hu3eq : w₁.u = 3 := by omega
        have hv2eq : w₁.v = 2 := by omega
        have hx : w₁.x_u ≤ (2 * w₁.w_star + 1) / 4 := by simpa [hu3eq, hb0] using hNT₁.2.2.1
        have hy : w₁.y_v ≤ (2 * w₁.w_star + 1) / 3 := by simpa [hv2eq, hb0] using hNT₁.2.2.2
        omega
    have har := noTrig_b0_E4_le_w_sub_q2 (w := w₁.w_star) hKb₁.2.2.1
    have hbon1 := ctx.hBonus_pos
    exact trig_close_skip_M1_single_surp ctx hallNT (M := 3) (s₂ := s₂)
      (α₂ := u₂ - 1) (β₂ := v₂ - 1) (S := w₁.w_star - (2 * w₁.w_star + 1) / 3)
      (by omega) hs₂_lo hs₂_D hlow (by omega) hsurp2
      (by change layerW ctx.F 4 ≤ _; omega)
  · have hb1 : 1 ≤ w₁.b_star := by omega
    by_cases hall_hi : ∀ h ∈ Finset.Icc (s₂ + 1) ctx.D, IsZOCovered ctx h
    · exact hbpos_two_bad hb1 hall_hi
    · push Not at hall_hi
      obtain ⟨s₃, hs₃_Icc, hs₃_notZO⟩ := hall_hi
      have hs₃_lo : s₂ + 1 ≤ s₃ := (Finset.mem_Icc.mp hs₃_Icc).1
      have hs₃_D : s₃ ≤ ctx.D := (Finset.mem_Icc.mp hs₃_Icc).2
      have hbon2 : 2 ≤ ctx.Bonus := bonus_ge2_of_bdry_pos ctx htop w₁.hK hb1
      have hKs2 : 2 ≤ ctx.Ks.length :=
        htop.hb_pos_Ks2 (le_trans hb1 (List.le_sum_of_mem (List.mem_map_of_mem w₁.hK)))
      have hs₃_surp : ∃ α₃ β₃ G₃ : ℕ, α₃ + β₃ = s₃ - 1 ∧ w₁.b_star ≤ 6 * G₃ + 1 ∧
          layerW ctx.F s₃ + (G₃ + 1) ≤ ctx.Δ + tauAB ctx.H α₃ β₃ := by
        by_cases hs₃_T : s₃ ∈ ctx.T
        · obtain ⟨w₃, hNT₃⟩ := hallNT s₃ hs₃_T hs₃_notZO
          obtain ⟨G₃, hG₃, hsurp₃⟩ := noTrig_ge5_surp_ge_G_add_1 htop (by omega) w₃ hNT₃ w₁.hK
          refine ⟨w₃.u - 1, w₃.v - 1, G₃, ?_, ?_, hsurp₃⟩
          · have := w₃.huv; have := hNT₃.1; have := hNT₃.2.1; omega
          · rcases hG₃ with h0 | hle
            · exact absurd h0 hb0
            · exact hle
        · obtain ⟨u₃, v₃, G₃, hu₃, hv₃, huv₃, _, hG₃, hobs₃⟩ :=
            untrapped_bad_multi_obstruction ctx (Finset.mem_Icc.mpr ⟨by omega, hs₃_D⟩) hs₃_T hs₃_notZO w₁.hK hKs2
          have hw_eq : w₁.K_star.card / 2 = w₁.w_star := rfl
          have hb_eq : bdryDef ctx.G ctx.D w₁.K_star = w₁.b_star := rfl
          rw [hw_eq, hb_eq] at hobs₃
          have hb_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
          have h3 := Nat.mul_div_le (2 * w₁.w_star + 1 + w₁.b_star) 3
          have hq_u : gap2Q w₁.w_star w₁.b_star u₃ + 1 ≤ w₁.w_star := by
            unfold gap2Q
            have hdiv : (2 * w₁.w_star + 1 + w₁.b_star) / (u₃ + 1) ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 :=
              Nat.div_le_div_left (by omega) (by omega)
            omega
          have hq_v : gap2Q w₁.w_star w₁.b_star v₃ + 1 ≤ w₁.w_star := by
            unfold gap2Q
            have hdiv : (2 * w₁.w_star + 1 + w₁.b_star) / (v₃ + 1) ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 :=
              Nat.div_le_div_left (by omega) (by omega)
            omega
          refine ⟨u₃ - 1, v₃ - 1, G₃, by omega, hG₃, ?_⟩
          rcases hobs₃ with h | h <;> omega
      obtain ⟨α₃, β₃, G₃, hsum₃, hG₃, hsurp₃⟩ := hs₃_surp
      set E₁ := layerW ctx.F 4 - ctx.Δ
      have hE2_le : layerW ctx.F s₂ ≤ ctx.Δ + E₁ := by
        have hW_anti : layerW ctx.F s₂ ≤ layerW ctx.F 4 :=
          layerW_shiftFam_antitone ctx.hn ctx.hm ctx.hS (by omega) (by omega)
        dsimp only [E₁]; omega
      have hhi_s3 : ∀ h ∈ Finset.Icc (s₂ + 1) ctx.D,
          ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + (if h = s₃ then G₃ + 1 else 0) ≤ ctx.Δ + tauAB ctx.H α β := by
        intro h hh
        by_cases heq : h = s₃
        · subst heq; exact ⟨α₃, β₃, hsum₃, by simp [hsurp₃]⟩
        · obtain ⟨α, β, hs, hle⟩ := noTrig_any_layer_covered ctx hallNT
            (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
          exact ⟨α, β, hs, by simp [if_neg heq, hle]⟩
      by_cases ht_triv : E₁ < G₃ + 2
      · have htau4 := noTrig_layerW_le_add_tauAB ctx w₁.hhT w₁ hu1_2 hv1_2
        refine trig_close_topTau_skip_alpha1 ctx (M := 3) (s := s₂) (α₀ := w₁.u - 1) (β₀ := w₁.v - 1)
          le_rfl hs₂_lo hs₂_D (by omega) hone1 hlow hzo_mid (fun h => if h = s₃ then G₃ + 1 else 0) hhi_s3 ?_
        rw [Finset.sum_ite_eq' (Finset.Icc (s₂ + 1) ctx.D) s₃ (fun _ => G₃ + 1), if_pos hs₃_Icc]
        change layerW ctx.F 4 + layerW ctx.F s₂ + (if 3 = 3 then 1 else _) ≤ _
        simp only [↓reduceIte]; omega
      · have ht_ge : G₃ + 2 ≤ E₁ := by omega
        obtain ⟨G₁, bR₁, bB₁, hbRB₁, hG₁, _, hE₁_hi, hres₁⟩ := w4_smart_bRB_or_fail htop w₁ hNT₁ (E₁ - (G₃ + 2))
        rcases hres₁ with hok₁ | hf₁
        · refine trig_close_topTau_skip_alpha1 ctx (M := 3) (s := s₂) (α₀ := w₁.u - 1) (β₀ := w₁.v - 1)
            le_rfl hs₂_lo hs₂_D (by omega) hone1 hlow hzo_mid (fun h => if h = s₃ then G₃ + 1 else 0) hhi_s3 ?_
          rw [Finset.sum_ite_eq' (Finset.Icc (s₂ + 1) ctx.D) s₃ (fun _ => G₃ + 1), if_pos hs₃_Icc]
          change layerW ctx.F 4 + layerW ctx.F s₂ + (if 3 = 3 then 1 else _) ≤ _
          simp only [↓reduceIte]; omega
        · have hb_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
          have hG₁_le : w₁.b_star ≤ 6 * G₁ + 1 := by rcases hG₁ with h0 | hle; exact absurd h0 hb0; exact hle
          exact False.elim (noTrig_h4_multi_bRB_add_G_false hb_lt hbRB₁ hE₁_hi hG₁_le hG₃ ht_ge hf₁)
end Erdos561
end Mod151
section Mod152
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma fitBdry_oneFit_eb1 {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b') :
    (excessSum w.a' + w.a'.length) + (excessSum w.b' + w.b'.length) ≤
      2 * w.w_star + 1 + ctx.H.edgeSet.ncard := by
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  have ht_pos : 1 ≤ w.b'.length := isValidSeq_length_pos w.hb'
  have hX_lt : ctx.X.card < w.b.length := by
    dsimp only [TrappedWitness.b'] at ht_pos; rw [List.length_drop] at ht_pos; omega
  set G_X := deleteVertsEdges ctx.G ctx.X
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  have hKs₂ : Ks₂ ⊆ ctx.Ks.toFinset.erase w.K_star := Finset.sdiff_subset
  have hKs_back : (ctx.Ks.toFinset.erase w.K_star) \ Ks₂ = w.Ks₁ :=
    Finset.sdiff_sdiff_eq_self w.hKs₁
  have hArr_sw : Arrows G_X (starForestL (w.b.drop ctx.X.card)) (starForestL w.a) :=
    arrows_symm (arrows_deleteVertsEdges_right w.ha w.hb w.hArr ctx.X hX_lt)
  have hH_sw : deleteVertsEdges (delIntEdgesList G_X ctx.Ks) ∅ = ctx.H := by
    ext x y; simp only [CaseIICtx.H, G_X, deleteVertsEdges, delIntEdgesList_adj_iff,
      Finset.notMem_empty, not_false_eq_true, and_true]; tauto
  have hb_X_val : IsValidSeq (w.b.drop ctx.X.card) := isValidSeq_drop w.hb ctx.X.card hX_lt
  have hd1 : (w.b.drop ctx.X.card).drop (∑ K ∈ Ks₂, K.card / 2) = w.b' := by
    change (w.b.drop ctx.X.card).drop w.W₂ = w.b.drop (w.W₂ + ctx.X.card)
    rw [List.drop_drop, Nat.add_comm]
  have hd2 : w.a.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ Ks₂, K.card / 2) +
      (∅ : Finset (Fin ctx.N)).card) = w.a' := by
    rw [hKs_back, Finset.card_empty, add_zero]; rfl
  have heb := eb1_or_both_fit hb_X_val w.ha hArr_sw w.hK hKs₂ (X := ∅)
    (by rw [hd2]; exact hs_pos)
  dsimp only at heb
  rw [hd1, hd2, hH_sw] at heb
  by_cases he_a : excessSum w.a' + w.a'.length - 1 ≤ ctx.H.edgeSet.ncard
  · have h2 := heb.2 he_a
    dsimp only [TrappedWitness.w_star]; omega
  · exfalso
    have hfitB := heb.1 (by omega)
    omega
lemma fitBdry_k0_witness_shift {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0) :
    ∃ x₀ ∈ ctx.S, w.a = ctx.n.drop x₀ ∧ w.b = ctx.m.drop (ctx.d - x₀) := by
  obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha₀_eq, hb₀_eq⟩ := mem_shiftFam_iff.mp w.hmem
  dsimp only at ha₀_eq hb₀_eq
  have hc₀0 : c₀ = 0 := by omega
  subst hc₀0
  refine ⟨x₀, hx₀S, ?_, ?_⟩
  · rw [ha₀_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
  · rw [hb₀_eq, hk0, Nat.sub_zero]
    exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))
lemma fitBdry_shift_mem_S_rest {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {x₀ : ℕ} (hx₀ : x₀ ∈ ctx.S) :
    x₀ + w.W₁ ∈ ctx.S_rest w.K_star := by
  unfold CaseIICtx.S_rest
  rw [mem_finsetAdd_iff]
  refine ⟨x₀, hx₀, w.W₁, ?_, rfl⟩
  rw [mem_achievableSet_iff]
  refine ⟨w.Ks₁, ?_, 0, Nat.zero_le _, by dsimp only [TrappedWitness.W₁]; omega⟩
  intro K hK1
  have hKe := Finset.mem_erase.mp (w.hKs₁ hK1)
  exact List.mem_toFinset.mpr (ctx.hnd.mem_erase_iff.mpr ⟨hKe.1, List.mem_toFinset.mp hKe.2⟩)
lemma fitBdry_shift_mem_S' {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {x₀ : ℕ} (hx₀ : x₀ ∈ ctx.S) :
    x₀ + w.W₁ ∈ ctx.S' :=
  (ctx.mem_S'_iff_S_rest w.hK _).mpr (Or.inl (fitBdry_shift_mem_S_rest w hx₀))
lemma fitBdry_exactRemQK_ge_of_b' {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {x₀ : ℕ} (hx₀ : x₀ ∈ ctx.S)
    (hb_eq : w.b = ctx.m.drop (ctx.d - x₀))
    {v j : ℕ} (_hv1 : 1 ≤ v) (hvj : v ≤ j)
    (hyj : (if j = 1 then w.w_star else min w.w_star (gap2Q w.w_star w.b_star j)) + 1 ≤
      countGe w.b' j) :
    (ctx.d + ctx.Δ_rest w.K_star - (x₀ + w.W₁)) +
      (countGe w.b' j - (if j = 1 then w.w_star else min w.w_star (gap2Q w.w_star w.b_star j))) ≤
      exactRemQKCount ctx.m w.w_star w.b_star 0 v := by
  have hx₀d := ctx.hS x₀ hx₀
  have hpos : 1 ≤ countGe w.b' j := by omega
  have hΔ_rest : ctx.Δ_rest w.K_star = w.W₁ + w.W₂ + ctx.X.card := by
    have h1 := ctx.Δ_eq_Δ_rest_add w.hK
    have h2 := w.hsumΔ
    dsimp only [TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star] at h2 ⊢
    omega
  have hb'_cg : countGe w.b' j = countGe ctx.m j - (ctx.d - x₀ + (w.W₂ + ctx.X.card)) := by
    dsimp only [TrappedWitness.b']
    rw [hb_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2]
  have hm_pos : 1 ≤ countGe ctx.m j := by omega
  have hj_head : j ≤ ctx.m.headD 0 := by
    rcases ctx.hm with ⟨hne, _, hanti⟩
    cases hm_c : ctx.m with
    | nil => exact absurd hm_c hne
    | cons m0 ms =>
      simp only [List.headD_cons]
      rw [hm_c] at hm_pos hanti
      rw [countGe_eq_card_fin] at hm_pos
      obtain ⟨idx, hidx⟩ := Finset.card_pos.mp hm_pos
      have hge := (Finset.mem_filter.mp hidx).2
      by_cases hi0 : idx.val = 0
      · change j ≤ (m0 :: ms)[idx.val] at hge
        simp only [hi0, List.getElem_cons_zero] at hge
        exact hge
      · have hle0 := List.pairwise_iff_getElem.mp hanti 0 idx.val (by simp) idx.isLt (by omega)
        exact le_trans hge hle0
  by_cases hj1 : j = 1
  · subst hj1
    have hv_eq : v = 1 := by omega
    subst hv_eq
    simp only [↓reduceIte] at hyj ⊢
    have hdrop := exactRemQKCount_ge_drop ctx.m ctx.hm w.w_star w.b_star 0 (v := 1)
    rw [ns_countGe_drop_antitone ctx.hm.2.2 w.w_star 1] at hdrop
    omega
  · simp only [hj1, ↓reduceIte] at hyj ⊢
    have hsub := exactRemQKCount_ge_sub ctx.m w.w_star w.b_star 0 hvj hj_head
    have hj_not0 : ¬ j ≤ 0 := by omega
    simp only [hj_not0, ↓reduceIte, Nat.sub_zero] at hsub
    omega
lemma fitBdry_F_blue_ge_uv {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0) {x₀ : ℕ} (hx₀ : x₀ ∈ ctx.S)
    (ha_eq : w.a = ctx.n.drop x₀) (hb_eq : w.b = ctx.m.drop (ctx.d - x₀))
    (hmt : 1 ≤ exactRemQKCount ctx.m w.w_star w.b_star 0 1)
    {h U V j : ℕ} (hh : 1 ≤ h) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hUV : U + V = h + 1) (hvj : V ≤ j)
    (hxU : 1 ≤ countGe w.a' U)
    (hyj : (if j = 1 then w.w_star else min w.w_star (gap2Q w.w_star w.b_star j)) + 1 ≤
      countGe w.b' j) :
    countGe w.a' U +
      (countGe w.b' j - (if j = 1 then w.w_star else min w.w_star (gap2Q w.w_star w.b_star j))) - 1 ≤
      layerW (ctx.F_blue w.K_star) h := by
  have hx₀d := ctx.hS x₀ hx₀
  have hΔ_rest : ctx.Δ_rest w.K_star = w.W₁ + w.W₂ + ctx.X.card := by
    have h1 := ctx.Δ_eq_Δ_rest_add w.hK; have h2 := w.hsumΔ
    dsimp only [TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star] at h2 ⊢
    omega
  have ha'_cg : countGe w.a' U = countGe ctx.n U - (x₀ + w.W₁) := by
    dsimp only [TrappedWitness.a']
    rw [ha_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2]
  have hm_rem_val : IsValidSeq (exactRemQK ctx.m w.w_star w.b_star ctx.k) := by
    rw [hk0]; exact isValidSeq_exactRemQK ctx.m w.w_star w.b_star 0 hmt
  have hcg_rem : countGe (exactRemQK ctx.m w.w_star w.b_star ctx.k) V =
      exactRemQKCount ctx.m w.w_star w.b_star 0 V := by
    rw [hk0]; exact countGe_exactRemQK ctx.m w.w_star w.b_star 0 hV1
  have hrem_lb := fitBdry_exactRemQK_ge_of_b' w hx₀ hb_eq hV1 hvj hyj
  have hz_mem := fitBdry_shift_mem_S_rest w hx₀
  have hge := layerW_shiftFam_ge_of_UV (k := ctx.k) ctx.hn hm_rem_val (ctx.hS_rest w.K_star) hz_mem
    hh hU1 hV1 (by omega) (by omega) (by rw [hcg_rem]; omega)
  change countGe ctx.n U + countGe (exactRemQK ctx.m w.w_star w.b_star ctx.k) V -
      (ctx.d + ctx.Δ_rest w.K_star) - 1 ≤ layerW (ctx.F_blue w.K_star) h at hge
  rw [hcg_rem] at hge
  omega
lemma fitBdry_bstar_lt_wstar {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) :
    w.b_star + 1 ≤ w.w_star := by
  have hD5 := ctx.hD5
  have hc := ctx.hcomp w.K_star w.hK
  have hb3 := htop.hbdry3 w.K_star w.hK
  have hb7 := htop.hbdry7 w.K_star w.hK
  have hcard := w.hK_card
  have hge := hc.hge
  dsimp only [TrappedWitness.w_star, TrappedWitness.b_star] at *
  by_cases h7 : ctx.D ≤ 7
  · have := hb7 h7; omega
  · omega
lemma fitBdry_r2_l02_yle_arith
    {D w bstar Bonus s t y2 Eb Ea x2 x3 S_x4 cap s1 s2 eH : ℕ}
    (_hD5 : 5 ≤ D) (hw : D + 1 ≤ w) (hb3 : 3 * bstar + 1 ≤ D)
    (hBonus1 : 1 ≤ Bonus)
    (_hs2 : 2 ≤ s) (_hs_le : s ≤ w) (ht_le : t ≤ w) (hy2_t : y2 ≤ t)
    (hy2_q : 3 * y2 ≤ 2 * w + 1 + bstar)
    (hcap_le : 1 ≤ x2 → x2 ≤ bstar → 3 * cap + 2 * x2 ≤ 2 * w + 3 + bstar)
    (hcap_ge : 1 ≤ x2 → x2 ≤ bstar → 2 * w + 3 + bstar ≤ 3 * cap + 2 * x2 + 2)
    (hcap_le0 : 1 ≤ x2 → bstar + 1 ≤ x2 → 3 * cap + x2 ≤ 2 * w + 2)
    (hcap_ge0 : 1 ≤ x2 → bstar + 1 ≤ x2 → 2 * w + 2 ≤ 3 * cap + x2 + 2)
    (hs1_le : 3 * s1 + 1 ≤ s)
    (hs2_le : 3 * s2 + s ≤ 2 * w + 2)
    (_hnotfit : 2 * w + 2 ≤ 2 * t + Eb) (hy2_Eb : y2 ≤ Eb)
    (hEa_le : s + Ea ≤ w) (hD_Ea : 3 * bstar ≤ Ea + 1) (hx_sum : x2 + x3 + S_x4 ≤ Ea)
    (hx2_s : x2 ≤ s) (hx3_2 : x3 ≤ x2)
    {f1 f2 f3 S_f4 S_tau4 tau0_2 tau0_3 tau11 : ℕ}
    (hf1 : f1 = 0 ∨ f1 + w + 1 ≤ s + t)
    (hf2 : f2 = 0 ∨ f2 + w + 1 ≤ s + y2)
    (hf3 : (f3 ≤ tau0_3 ∧ f3 ≤ x2) ∨ f3 = 0 ∨ f3 + w + 1 ≤ x2 + y2)
    (hf3_pos_of_hi : x3 + y2 ≤ w + 1 → 1 ≤ f3 ∧ f3 + w + 1 ≤ x2 + y2)
    (hSf4_tau : x3 + y2 ≤ w + 1 → S_f4 ≤ S_tau4 ∧ S_f4 ≤ S_x4)
    (hSf4_sum : w + 2 ≤ x3 + y2 → S_f4 + w + 1 ≤ x3 + y2 + S_x4)
    (htau0 : y2 + Ea + 2 * s ≤ 2 * w + 2 + tau0_2)
    (htau0_S : bstar + 1 ≤ s → y2 ≤ s1 + s2 + tau0_2)
    (hpeel : 2 * t + Eb + 2 * s + tau0_2 + tau0_3 + S_tau4 ≤ 2 * w + 3 + 2 * eH)
    (heb1 : s + Ea + t + Eb ≤ 2 * w + 1 + eH)
    (htau11 : 1 ≤ x2 → cap + 1 ≤ y2 → y2 ≤ cap + tau11) :
    f1 + f2 + f3 + S_f4 ≤ eH + Bonus ∨
    (x3 + y2 ≤ w + 1 ∧ f2 + f3 + 1 ≤ tau0_2 + tau11 + Bonus) := by
  by_cases hgoal : f1 + f2 + f3 + S_f4 ≤ eH + Bonus
  · exact Or.inl hgoal
  have hbw : 3 * bstar + 2 ≤ w := by omega
  have h_peel_c : 2 * t + Eb + 2 * s + tau0_2 + tau0_3 + S_tau4 + 2 * Bonus + 1 ≤
      2 * (f1 + f2 + f3 + S_f4) + 2 * w + 3 := by omega
  have h_eb1_c : s + Ea + t + Eb + Bonus + 1 ≤ f1 + f2 + f3 + S_f4 + 2 * w + 1 := by omega
  clear _hD5 hw hb3 hgoal hpeel heb1 _hs_le _hs2 _hnotfit
  by_cases hx3_hi : x3 + y2 ≤ w + 1
  · obtain ⟨hS_tau, hS_x4⟩ := hSf4_tau hx3_hi
    obtain ⟨hf3_ge1, hf3_pos⟩ := hf3_pos_of_hi hx3_hi
    clear hSf4_tau hSf4_sum hf3_pos_of_hi hf3 hf3_ge1
    have hx2_pos : 1 ≤ x2 := by omega
    have hf2' : f2 + w + 1 ≤ s + y2 := by rcases hf2 with rfl | h <;> omega
    have hf1' : f1 + w + 1 ≤ s + t := by rcases hf1 with rfl | h <;> omega
    clear hf1 hf2
    have h_peel_f23 : y2 + tau0_2 + 2 * Bonus ≤ 2 * (f2 + f3) + S_f4 := by omega
    clear hf1' h_peel_c h_eb1_c hy2_Eb hy2_t ht_le hS_tau
    have hx2_Ea : x2 + S_f4 ≤ Ea := by omega
    clear hx_sum hx3_2 hx3_hi hS_x4
    right; refine ⟨by omega, ?_⟩
    by_cases hbx2 : x2 ≤ bstar
    · have hcl := hcap_le hx2_pos hbx2; have hcg := hcap_ge hx2_pos hbx2
      clear hcap_le hcap_ge hcap_le0 hcap_ge0
      by_cases hbs : bstar + 1 ≤ s
      · have hts := htau0_S hbs; clear htau0_S
        by_cases hc : cap + 1 ≤ y2
        · have ht11 := htau11 hx2_pos hc; clear htau11; omega
        · exfalso; clear htau11; omega
      · clear htau0_S hs1_le hs2_le
        by_cases hc : cap + 1 ≤ y2
        · have ht11 := htau11 hx2_pos hc; clear htau11; omega
        · exfalso; clear htau11; omega
    · have hcl := hcap_le0 hx2_pos (by omega); have hcg := hcap_ge0 hx2_pos (by omega)
      have hts := htau0_S (by omega)
      clear hcap_le hcap_ge hcap_le0 hcap_ge0 htau0_S
      by_cases hc : cap + 1 ≤ y2
      · have ht11 := htau11 hx2_pos hc; clear htau11; omega
      · exfalso; clear htau11; omega
  · exfalso
    have h1 : f1 + w + 1 ≤ s + t := by rcases hf1 with rfl | h <;> omega
    have h2 : f2 + w + 1 ≤ s + y2 := by rcases hf2 with rfl | h <;> omega
    have h4 : S_f4 + w + 1 ≤ x3 + y2 + S_x4 := hSf4_sum (by omega)
    rcases hf3 with ⟨hf3_t, hf3_x⟩ | hf3_rest
    · have h_comb1 : tau0_2 + 2 * Bonus + 4 * w + 4 ≤
          2 * s + x2 + 2 * x3 + 2 * S_x4 + 3 * y2 := by omega
      clear hf1 hf2 hf3_t hf3_x hf3_pos_of_hi h1 h2 h4 h_peel_c h_eb1_c hSf4_tau hSf4_sum
        htau11 hcap_le hcap_ge hcap_le0 hcap_ge0 hy2_Eb hy2_t ht_le
        htau0_S hs1_le hs2_le
      omega
    · have h3 : f3 + w + 1 ≤ x2 + y2 := by rcases hf3_rest with rfl | h <;> omega
      have h_comb : tau0_2 + 2 * Bonus + 6 * w + 6 ≤
          2 * s + 2 * x2 + 2 * x3 + 2 * S_x4 + 5 * y2 := by omega
      clear hf1 hf2 hf3_rest hf3_pos_of_hi h1 h2 h3 h4 h_peel_c h_eb1_c hSf4_tau hSf4_sum
        htau11 hcap_le hcap_ge hcap_le0 hcap_ge0 hy2_Eb hy2_t ht_le
      by_cases hbs : bstar + 1 ≤ s
      · have hts := htau0_S hbs; clear htau0_S; omega
      · clear htau0_S hs1_le hs2_le; omega
lemma fitBdry_r2_l02_Ea_small_arith
    {D w bstar Bonus s t y2 Ea eH fk1 fk2 S_fk3D1 fkD : ℕ}
    (hb3 : 3 * bstar + 1 ≤ D) (_hw : D + 1 ≤ w)
    (hBonus2 : 2 ≤ Bonus)
    (_hs2 : 2 ≤ s) (hs_le : s ≤ w) (ht_le : t ≤ w)
    (hEa_small : Ea + 2 ≤ 3 * bstar)
    (hfk1 : fk1 + 1 ≤ s + t)
    (hfk2 : fk2 + 1 ≤ s + y2)
    (hS_mid : S_fk3D1 + (D - 3) ≤ Ea + (D - 3) * t)
    (hfkD : fkD + 1 ≤ t)
    (hmega2 : 2 * (t + y2) + Ea ≤ 2 * eH + 4 * (w - s) + 5) :
    fk1 + fk2 + S_fk3D1 + fkD ≤ D * w + eH + Bonus := by
  by_contra hnot
  have h1 : 2 * (D * w + eH + Bonus) + 2 ≤ 2 * (fk1 + fk2 + S_fk3D1 + fkD) := by omega
  have h_sub_mid : S_fk3D1 + (D - 3) + 3 * w ≤ Ea + D * w := by
    have ht_mul : (D - 3) * t ≤ (D - 3) * w := Nat.mul_le_mul_left _ ht_le
    have : (D - 3) * w + 3 * w = D * w := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  clear hS_mid hnot _hs2 _hw
  omega
lemma sum_antitone_subset_le_Icc_u2 {S : Finset ℕ} {r : ℕ} {g : ℕ → ℕ}
    (hS1 : ∀ h ∈ S, 1 ≤ h) (hcard : S.card ≤ r)
    (hant : ∀ i j, 1 ≤ i → i ≤ j → g j ≤ g i) :
    ∑ h ∈ S, g h ≤ ∑ j ∈ Finset.Icc 1 r, g j := by
  have hS_eq : ∑ h ∈ S, g h = ∑ i : Fin S.card, g ((S.orderEmbOfFin rfl) i) := by
    rw [← Finset.sum_coe_sort S g]
    exact (Equiv.sum_comp (S.orderIsoOfFin rfl).toEquiv (fun x => g x.1)).symm
  have hIcc_eq : ∑ j ∈ Finset.Icc 1 S.card, g j = ∑ i : Fin S.card, g (i.val + 1) := by
    refine Finset.sum_bij (fun j hj => ⟨j - 1, by
        have := (Finset.mem_Icc.mp hj).1; have := (Finset.mem_Icc.mp hj).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j1 hj1 j2 hj2 heq => by
        have h1 := (Finset.mem_Icc.mp hj1).1; have h2 := (Finset.mem_Icc.mp hj2).1
        have := congrArg Fin.val heq; dsimp only at this; omega)
      (fun i _ => ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Fin.ext (Nat.add_sub_cancel i.val 1)⟩)
      (fun j hj => by
        have h1 := (Finset.mem_Icc.mp hj).1
        exact congrArg g (by dsimp only; omega))
  have hpos_emb : ∀ (m : ℕ) (hm : m < S.card), m + 1 ≤ (S.orderEmbOfFin rfl) ⟨m, hm⟩ := fun m => by
    induction m with
    | zero => intro hm; exact hS1 _ (Finset.orderEmbOfFin_mem S rfl _)
    | succ m' ih =>
      intro hm
      have hlt : (⟨m', by omega⟩ : Fin S.card) < ⟨m' + 1, hm⟩ := Fin.mk_lt_mk.mpr (by omega)
      have h1 := (S.orderEmbOfFin rfl).strictMono hlt
      have h2 := ih (by omega)
      omega
  rw [hS_eq]
  calc ∑ i : Fin S.card, g ((S.orderEmbOfFin rfl) i)
      ≤ ∑ i : Fin S.card, g (i.val + 1) := Finset.sum_le_sum (fun i _ =>
          hant _ _ (by omega) (hpos_emb i.val i.isLt))
    _ = ∑ j ∈ Finset.Icc 1 S.card, g j := hIcc_eq.symm
    _ ≤ ∑ j ∈ Finset.Icc 1 r, g j :=
        Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hcard)
lemma abel_on_subset_u2 {D : ℕ} (hD1 : 1 ≤ D) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc 1 D)
    (u v : ℕ → ℕ)
    (huv : ∀ h ∈ J, 1 ≤ u h ∧ u h ≤ D ∧ 1 ≤ v h ∧ v h ≤ D ∧ u h + v h = h + 1)
    (x y : ℕ → ℕ)
    (hx_ant : ∀ k, 1 ≤ k → k ≤ D → x (k + 1) ≤ x k) (hx0 : x 0 = 0) (hx_gt : ∀ j, D < j → x j = 0)
    (hy_ant : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ D → y (ℓ + 1) ≤ y ℓ) (hy0 : y 0 = 0) (hy_gt : ∀ j, D < j → y j = 0) :
    let Pa : ℕ → ℕ := fun k => (J.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card
    let Pb : ℕ → ℕ := fun ℓ => (J.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card
    let Ma := (Finset.Icc 1 D).sup (fun k => Pa k - k)
    let Mb := (Finset.Icc 1 D).sup (fun ℓ => Pb ℓ - ℓ)
    let Abad := ∑ k ∈ (Finset.Icc 1 D).filter (fun k => Pa k - k < Ma), (x k - x (k + 1))
    Ma + Mb ≤ J.card - 1 ∧
    (∑ h ∈ J, (x (u h) + y (v h))) + Abad ≤
      Ma * x 1 + Mb * y 1 + (∑ k ∈ Finset.Icc 1 D, x k) + (∑ ℓ ∈ Finset.Icc 1 D, y ℓ) := by
  intro Pa Pb Ma Mb Abad
  have hMsum : Ma + Mb ≤ J.card - 1 := by
    obtain ⟨k0, hk0, hMa_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 D)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hD1⟩⟩ (fun k => Pa k - k)
    obtain ⟨ℓ0, hℓ0, hMb_eq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 D)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hD1⟩⟩ (fun ℓ => Pb ℓ - ℓ)
    change Ma = Pa k0 - k0 at hMa_eq
    change Mb = Pb ℓ0 - ℓ0 at hMb_eq
    have hpref := gap2_prefix_sum_le (D := D) (a1 := D) (b1 := D) (δ := 0) J hJ u v
      (fun h hh => Or.inr (Or.inr (by have := (huv h hh).2.2.2.2; omega)))
      (Finset.mem_Icc.mp hk0).2 (Finset.mem_Icc.mp hℓ0).2
    change Pa k0 + Pb ℓ0 ≤ J.card + (k0 + ℓ0 - 1 - 0) at hpref
    have hPaJ : Pa k0 ≤ J.card := Finset.card_filter_le ..
    have hPbJ : Pb ℓ0 ≤ J.card := Finset.card_filter_le ..
    have hk01 := (Finset.mem_Icc.mp hk0).1; have hℓ01 := (Finset.mem_Icc.mp hℓ0).1
    omega
  have hsum_a : (∑ h ∈ J, x (u h)) + Abad ≤ Ma * x 1 + ∑ k ∈ Finset.Icc 1 D, x k := by
    rw [gap2_sum_x_at_u_eq J u hx_ant hx0 hx_gt]
    change (∑ k ∈ Finset.Icc 1 D, Pa k * (x k - x (k + 1))) + Abad ≤
      Ma * x 1 + ∑ k ∈ Finset.Icc 1 D, x k
    have h1 := gap2_sum_P_le_excess_add_S Pa hx_ant (hx_gt (D + 1) (by omega))
    have h2 := gap2_sum_excess_add_bad_le (a1 := D) (M := Ma) (x := x) (P := Pa)
      (fun k hk => Finset.le_sup (f := fun j => Pa j - j) hk) hx_ant (hx_gt (D + 1) (by omega))
    change (∑ k ∈ Finset.Icc 1 D, (Pa k - k) * (x k - x (k + 1))) + Abad ≤ Ma * x 1 at h2
    omega
  have hsum_b : ∑ h ∈ J, y (v h) ≤ Mb * y 1 + ∑ ℓ ∈ Finset.Icc 1 D, y ℓ := by
    rw [gap2_sum_x_at_u_eq J v hy_ant hy0 hy_gt]
    change ∑ ℓ ∈ Finset.Icc 1 D, Pb ℓ * (y ℓ - y (ℓ + 1)) ≤
      Mb * y 1 + ∑ ℓ ∈ Finset.Icc 1 D, y ℓ
    have h1 := gap2_sum_P_le_excess_add_S Pb hy_ant (hy_gt (D + 1) (by omega))
    have h2 := gap2_sum_excess_add_bad_le (a1 := D) (M := Mb) (x := y) (P := Pb)
      (fun ℓ hℓ => Finset.le_sup (f := fun j => Pb j - j) hℓ) hy_ant (hy_gt (D + 1) (by omega))
    omega
  rw [Finset.sum_add_distrib]
  exact ⟨hMsum, by omega⟩
lemma goal_of_sum_fk_le {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hsum : ∑ h ∈ Finset.Icc 1 ctx.D, (layerW ctx.F h - (w.W₁ + w.W₂ + ctx.X.card)) ≤
      ctx.D * w.w_star + ctx.H.edgeSet.ncard + ctx.Bonus) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  set Δ' := w.W₁ + w.W₂ + ctx.X.card
  have hsumΔ : Δ' + w.w_star = ctx.Δ := by
    have h1 := w.hsumΔ
    dsimp only [Δ', TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star] at h1 ⊢
    omega
  have hper : ∀ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤ Δ' + (layerW ctx.F h - Δ') :=
    fun _ _ => by omega
  have htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤
      ctx.D * Δ' + ∑ h ∈ Finset.Icc 1 ctx.D, (layerW ctx.F h - Δ') := by
    calc ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 ctx.D, (Δ' + (layerW ctx.F h - Δ')) := Finset.sum_le_sum hper
      _ = ctx.D * Δ' + ∑ h ∈ Finset.Icc 1 ctx.D, (layerW ctx.F h - Δ') := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hD_mul : ctx.D * Δ' + ctx.D * w.w_star = ctx.D * ctx.Δ := by
    rw [← Nat.mul_add, hsumΔ]
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  show (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  omega
lemma sum_f4_telescoping_le {D w y2 : ℕ} (hD5 : 5 ≤ D) (hy2_w : y2 ≤ w)
    (f x : ℕ → ℕ) (v : ℕ → ℕ)
    (hx_ant : ∀ i j, 3 ≤ i → i ≤ j → x j ≤ x i)
    (hx3_big : w + 2 ≤ x 3 + y2)
    (hv_12 : ∀ h ∈ Finset.Icc 4 D, v h = 1 ∨ v h = 2)
    (hf_v1 : ∀ h ∈ Finset.Icc 4 D, v h = 1 → f h ≤ x h)
    (hf_v2 : ∀ h ∈ Finset.Icc 4 D, v h = 2 → f h = 0 ∨ f h + w + 1 ≤ x (h - 1) + y2) :
    (∑ h ∈ Finset.Icc 4 D, f h) + w + 1 ≤ x 3 + y2 + ∑ k ∈ Finset.Icc 4 D, x k := by
  suffices hmain : ∀ m, 3 ≤ m → m ≤ D →
      ((∀ h ∈ Finset.Icc 4 m, v h = 1) ∧ ∑ h ∈ Finset.Icc 4 m, f h ≤ ∑ k ∈ Finset.Icc 4 m, x k) ∨
      ((∃ h ∈ Finset.Icc 4 m, v h = 2) ∧
        (∑ h ∈ Finset.Icc 4 m, f h) + (w + 1 - y2) ≤ x 3 + ∑ k ∈ Finset.Icc 4 (m - 1), x k) by
    rcases hmain D (by omega) le_rfl with ⟨_, h1⟩ | ⟨_, h2⟩
    · omega
    · have hsub : ∑ k ∈ Finset.Icc 4 (D - 1), x k ≤ ∑ k ∈ Finset.Icc 4 D, x k :=
        Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
      omega
  intro m hm3
  induction m, hm3 using Nat.le_induction with
  | base =>
    intro _
    left
    have hemp : Finset.Icc 4 3 = ∅ := by decide
    rw [hemp]; simp
  | succ m hm3 ih =>
    intro hm1D
    have hmD : m ≤ D := by omega
    have hnot_in_m : m + 1 ∉ Finset.Icc 4 m := by simp
    have hsplit_f : ∑ h ∈ Finset.Icc 4 (m + 1), f h = (∑ h ∈ Finset.Icc 4 m, f h) + f (m + 1) := by
      have : Finset.Icc 4 (m + 1) = insert (m + 1) (Finset.Icc 4 m) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert hnot_in_m, add_comm]
    have hsplit_x : ∑ k ∈ Finset.Icc 4 (m + 1), x k = (∑ k ∈ Finset.Icc 4 m, x k) + x (m + 1) := by
      have : Finset.Icc 4 (m + 1) = insert (m + 1) (Finset.Icc 4 m) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert hnot_in_m, add_comm]
    have hm1_in : m + 1 ∈ Finset.Icc 4 D := Finset.mem_Icc.mpr ⟨by omega, hm1D⟩
    rcases ih hmD with ⟨hall1, hsum1⟩ | ⟨hex2, hsum2⟩
    · rcases hv_12 (m + 1) hm1_in with hv1 | hv2
      · left
        refine ⟨fun h hh => ?_, ?_⟩
        · by_cases heq : h = m + 1
          · exact heq ▸ hv1
          · have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
            exact hall1 h (Finset.mem_Icc.mpr ⟨hh1, by omega⟩)
        · have hfm1 := hf_v1 (m + 1) hm1_in hv1
          rw [hsplit_f, hsplit_x]; omega
      · right
        refine ⟨⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hv2⟩, ?_⟩
        rw [Nat.add_sub_cancel, hsplit_f]
        rcases hf_v2 (m + 1) hm1_in hv2 with hf0 | hfb
        · omega
        · by_cases hm_eq3 : m = 3
          · subst hm_eq3
            have hemp : Finset.Icc 4 3 = ∅ := by decide
            rw [hemp, Finset.sum_empty, zero_add]
            have hx3_eq : 3 + 1 - 1 = 3 := by decide
            rw [hx3_eq] at hfb
            omega
          · have hm4 : 4 ≤ m := by omega
            have hnot_m : m ∉ Finset.Icc 4 (m - 1) := by simp; omega
            have hsplit_m_f : ∑ h ∈ Finset.Icc 4 m, f h = (∑ h ∈ Finset.Icc 4 (m - 1), f h) + f m := by
              have : Finset.Icc 4 m = insert m (Finset.Icc 4 (m - 1)) := by
                ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [this, Finset.sum_insert hnot_m, add_comm]
            have hsplit_m_x : ∑ k ∈ Finset.Icc 4 m, x k = (∑ k ∈ Finset.Icc 4 (m - 1), x k) + x m := by
              have : Finset.Icc 4 m = insert m (Finset.Icc 4 (m - 1)) := by
                ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [this, Finset.sum_insert hnot_m, add_comm]
            have hpref_le : ∑ h ∈ Finset.Icc 4 (m - 1), f h ≤ ∑ k ∈ Finset.Icc 4 (m - 1), x k :=
              Finset.sum_le_sum (fun h hh => by
                have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
                have hh4m : h ∈ Finset.Icc 4 m := Finset.mem_Icc.mpr ⟨hh1, by omega⟩
                exact hf_v1 h (Finset.mem_Icc.mpr ⟨hh1, by omega⟩) (hall1 h hh4m))
            have hfm_le : f m ≤ x 3 :=
              le_trans (hf_v1 m (Finset.mem_Icc.mpr ⟨hm4, hmD⟩) (hall1 m (Finset.mem_Icc.mpr ⟨hm4, le_rfl⟩)))
                (hx_ant 3 m le_rfl (by omega))
            have hxm1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
            rw [hxm1] at hfb
            rw [hsplit_m_f, hsplit_m_x]
            omega
    · right
      rcases hex2 with ⟨h₂, hh₂, hv₂⟩
      have hh₂_1 := (Finset.mem_Icc.mp hh₂).1; have hh₂_2 := (Finset.mem_Icc.mp hh₂).2
      refine ⟨⟨h₂, Finset.mem_Icc.mpr ⟨hh₂_1, by omega⟩, hv₂⟩, ?_⟩
      have hm4 : 4 ≤ m := by omega
      have hnot_m : m ∉ Finset.Icc 4 (m - 1) := by simp; omega
      have hsplit_xm : ∑ k ∈ Finset.Icc 4 m, x k = (∑ k ∈ Finset.Icc 4 (m - 1), x k) + x m := by
        have : Finset.Icc 4 m = insert m (Finset.Icc 4 (m - 1)) := by
          ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [this, Finset.sum_insert hnot_m, add_comm]
      rw [Nat.add_sub_cancel, hsplit_f, hsplit_xm]
      rcases hv_12 (m + 1) hm1_in with hv1 | hv2
      · have hfm1 : f (m + 1) ≤ x m :=
          le_trans (hf_v1 (m + 1) hm1_in hv1) (hx_ant m (m + 1) (by omega) (by omega))
        omega
      · rcases hf_v2 (m + 1) hm1_in hv2 with hf0 | hfb
        · omega
        · rw [Nat.add_sub_cancel] at hfb; omega
end Erdos561
end Mod152
