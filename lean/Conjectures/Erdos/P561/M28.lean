import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Conjectures.Erdos.P561.M11
import Conjectures.Erdos.P561.M26
import Conjectures.Erdos.P561.M27
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod143
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma card_D_stars_centered_in_K_le_mb {ctx : CaseIICtx} {l : List ℕ}
    {R : SimpleGraph (Fin ctx.N)} (hRle : R ≤ ctx.G) (c : (starForestL l).Copy R)
    {K : Finset (Fin ctx.N)} (hK : K ∈ ctx.Ks)
    (J : Finset (Fin l.length))
    (hJ_D : ∀ i ∈ J, ctx.D ≤ l[i]) (hJ_ctr : ∀ i ∈ J, c ⟨i, 0⟩ ∈ K) :
    (ctx.D + 1) * J.card ≤ K.card + bdryDef ctx.G ctx.D K := by
  exact card_D_stars_centered_in_K_le hRle c hK J hJ_D hJ_ctr
lemma fitBdry_k0_bothFit_Mb_WD_small_cap {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a₁ b₁ : List ℕ} (hmem₁ : (a₁, b₁) ∈ ctx.F) (_ha₁ : IsValidSeq a₁) (hb₁ : IsValidSeq b₁)
    (hb₁_le : b₁.length ≤ w.W₂ + ctx.X.card) :
    b₁.length + countGe a₁ ctx.D - 1 ≤
      w.W₂ + (w.K_star.card + w.b_star) / (ctx.D + 1) +
        (∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)) +
        ctx.X.card := by
  have hD5 := ctx.hD5
  have hNpos : 0 < ctx.N := by
    have := w.hK_card; have : w.K_star.card ≤ ctx.N := by simpa using Finset.card_le_univ w.K_star
    omega
  have hb₁_pos : 1 ≤ b₁.length := isValidSeq_length_pos hb₁
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  set cap_s := (w.K_star.card + w.b_star) / (ctx.D + 1)
  set capK1 := ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)
  have hArr₁ : Arrows ctx.G (starForestL a₁) (starForestL b₁) := ctx.hG (a₁, b₁) hmem₁
  by_cases hb₁_W2 : b₁.length ≤ w.W₂
  ·
    let Cands := Ks₂.powerset.filter (fun S => ∑ K ∈ S, K.card / 2 < b₁.length)
    have hCands_ne : Cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp; omega⟩⟩
    obtain ⟨S, hSm, hSmax⟩ := Finset.exists_max_image Cands Finset.card hCands_ne
    have hS_sub : S ⊆ Ks₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp hSm).1
    have hWS_lt : ∑ K ∈ S, K.card / 2 < b₁.length := (Finset.mem_filter.mp hSm).2
    set W_S := ∑ K ∈ S, K.card / 2
    have hdiff_ne : (Ks₂ \ S).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      have heq : S = Ks₂ := Finset.Subset.antisymm hS_sub hemp
      dsimp only [W_S] at hWS_lt; rw [heq] at hWS_lt; change w.W₂ < b₁.length at hWS_lt; omega
    obtain ⟨K₀, hK₀_diff⟩ := hdiff_ne
    have hK₀_Ks₂ : K₀ ∈ Ks₂ := (Finset.mem_sdiff.mp hK₀_diff).1
    have hK₀_notS : K₀ ∉ S := (Finset.mem_sdiff.mp hK₀_diff).2
    have hK₀_mem : K₀ ∈ ctx.Ks :=
      List.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK₀_Ks₂).1).2
    have hK₀_max : b₁.length ≤ W_S + K₀.card / 2 := by
      by_contra hlt; push Not at hlt
      have hins_mem : insert K₀ S ∈ Cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hK₀_Ks₂ hS_sub),
         by rw [Finset.sum_insert hK₀_notS]; omega⟩
      have hle := hSmax (insert K₀ S) hins_mem
      rw [Finset.card_insert_of_notMem hK₀_notS] at hle; omega
    set w₀ := K₀.card / 2
    set b₀ := bdryDef ctx.G ctx.D K₀
    set cap₀ := (K₀.card + b₀) / (ctx.D + 1)
    set r₀ := b₁.length - 1 - W_S
    have hKb₀ := ctx.hK_bounds hK₀_mem
    rcases (ctx.hcomp K₀ hK₀_mem).hodd with ⟨_, hm₀⟩
    have hK₀_card : K₀.card = 2 * w₀ + 1 := by omega
    have hred_of_U₀ : ∀ U₀ : Finset (Fin ctx.N), U₀ ⊆ K₀ → U₀.card ≤ r₀ →
        countGe a₁ ctx.D ≤
          min cap₀ (K₀.filter (fun x => x ∉ U₀ ∧ ∀ v ∈ U₀, ¬ ctx.G.Adj v x)).card +
          (∑ K ∈ (Ks₂ \ S).erase K₀, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)) +
          cap_s + capK1 + ctx.X.card := fun U₀ hU₀_sub hU₀_card => by
      let B := componentCoverEdges ctx.G S U₀
      rcases hArr₁ (ctx.G \ B) sdiff_le with hR_cont | hB_cont
      · obtain ⟨cR⟩ := hR_cont
        let BigA := Finset.univ.filter (fun i : Fin a₁.length => ctx.D ≤ a₁[i])
        let J_X := BigA.filter (fun i => ∃ j : Fin (a₁[i] + 1), cR ⟨i, j⟩ ∈ ctx.X)
        let J_K := fun K : Finset (Fin ctx.N) => BigA.filter (fun i => cR ⟨i, 0⟩ ∈ K)
        have hJX : J_X.card ≤ ctx.X.card :=
          card_stars_hitting_set_le_fb hNpos cR J_X ctx.X (fun _ hi => (Finset.mem_filter.mp hi).2)
        have hJK_cap : ∀ K ∈ ctx.Ks, (J_K K).card ≤ (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) := fun K hK =>
          (Nat.le_div_iff_mul_le (by omega)).mpr (by
            rw [mul_comm]
            exact card_D_stars_centered_in_K_le_mb sdiff_le cR hK (J_K K)
              (fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
              (fun i hi => (Finset.mem_filter.mp hi).2))
        have hJK0_unc : (J_K K₀).card ≤ (K₀.filter (fun x => x ∉ U₀ ∧ ∀ v ∈ U₀, ¬ ctx.G.Adj v x)).card := by
          have hinj : Set.InjOn (fun i : Fin a₁.length => cR ⟨i, 0⟩) (J_K K₀ : Set (Fin a₁.length)) :=
            fun _ _ _ _ h => congrArg Sigma.fst (cR.injective h)
          rw [← Finset.card_image_of_injOn hinj]
          refine Finset.card_le_card (fun x hx => ?_)
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          have hDi : ctx.D ≤ a₁[i] := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          have h0K₀ : cR ⟨i, 0⟩ ∈ K₀ := (Finset.mem_filter.mp hi).2
          have hRadj : ∀ l : Fin a₁[i], (ctx.G \ B).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l =>
            cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
          have hnotU0 : cR ⟨i, 0⟩ ∉ U₀ := fun h0 => by
            let l0 : Fin a₁[i] := ⟨0, by omega⟩
            exact (hRadj l0).2 ⟨(hRadj l0).1, Or.inr (Or.inl h0)⟩
          refine Finset.mem_filter.mpr ⟨h0K₀, hnotU0, fun v hvU hadj => ?_⟩
          have hleaf_inj : Function.Injective (fun l : Fin a₁[i] => cR ⟨i, l.succ⟩) :=
            fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2)
          let L := (Finset.univ : Finset (Fin a₁[i])).image (fun l => cR ⟨i, l.succ⟩)
          have hv_notL : v ∉ L := fun hvL => by
            rcases Finset.mem_image.mp hvL with ⟨l, _, rfl⟩
            exact (hRadj l).2 ⟨(hRadj l).1, Or.inr (Or.inr hvU)⟩
          have hsub : insert v L ⊆ ctx.G.neighborFinset (cR ⟨i, 0⟩) := fun y hy => by
            rcases Finset.mem_insert.mp hy with rfl | hyL
            · exact (mem_neighborFinset ..).mpr hadj.symm
            · rcases Finset.mem_image.mp hyL with ⟨l, _, rfl⟩; exact (mem_neighborFinset ..).mpr (hRadj l).1
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hv_notL, Finset.card_image_of_injective _ hleaf_inj,
              Finset.card_univ, Fintype.card_fin, ctx.G.card_neighborFinset_eq_degree] at hc
          have := ctx.hdegG (cR ⟨i, 0⟩); omega
        have hJK0 : (J_K K₀).card ≤ min cap₀ (K₀.filter (fun x => x ∉ U₀ ∧ ∀ v ∈ U₀, ¬ ctx.G.Adj v x)).card :=
          le_min (hJK_cap K₀ hK₀_mem) hJK0_unc
        set Rest := (Ks₂ \ S).erase K₀
        have hBig_sub : BigA ⊆ J_X ∪ (J_K K₀ ∪ (Rest.biUnion J_K ∪ (J_K w.K_star ∪ w.Ks₁.biUnion J_K))) := by
          intro i hi
          by_cases hhitX : ∃ j : Fin (a₁[i] + 1), cR ⟨i, j⟩ ∈ ctx.X
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hhitX⟩)
          · refine Finset.mem_union_right _ ?_
            have hnoX : ¬ ∃ j : Fin (a₁[i] + 1), cR ⟨i, j⟩ ∈ ctx.X \ U₀ := fun ⟨j, hj⟩ =>
              hhitX ⟨j, (Finset.mem_sdiff.mp hj).1⟩
            obtain ⟨K, hKm, h0K, _⟩ := red_D_star_center_mem_mb (Ks_B := S) (U_B := U₀) (R := ctx.G \ B) sdiff_le
              (fun K hK _ _ hR ⟨hu, hv⟩ => hR.2 ⟨hR.1, Or.inl ⟨K, hK, hu, hv⟩⟩)
              (fun _ _ hR => ⟨fun hu => hR.2 ⟨hR.1, Or.inr (Or.inl hu)⟩, fun hv => hR.2 ⟨hR.1, Or.inr (Or.inr hv)⟩⟩)
              cR i (Finset.mem_filter.mp hi).2 hnoX
            rcases Finset.mem_sdiff.mp hKm with ⟨hK_all, hnotS⟩
            by_cases hKK0 : K = K₀
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hKK0 ▸ h0K⟩)
            · refine Finset.mem_union_right _ ?_
              by_cases hKs : K = w.K_star
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hKs ▸ h0K⟩))
              · by_cases hK1 : K ∈ w.Ks₁
                · exact Finset.mem_union_right _ (Finset.mem_union_right _
                    (Finset.mem_biUnion.mpr ⟨K, hK1, Finset.mem_filter.mpr ⟨hi, h0K⟩⟩))
                · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
                    ⟨K, Finset.mem_erase.mpr ⟨hKK0, Finset.mem_sdiff.mpr
                      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKs, hK_all⟩, hK1⟩, hnotS⟩⟩,
                     Finset.mem_filter.mpr ⟨hi, h0K⟩⟩)
        have hRest_le : (Rest.biUnion J_K).card ≤ ∑ K ∈ Rest, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) :=
          le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K hK =>
            hJK_cap K (List.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hK).2).1).1).2)))
        have hKs1_le : (w.Ks₁.biUnion J_K).card ≤ capK1 :=
          le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K hK =>
            hJK_cap K (List.mem_toFinset.mp (Finset.mem_erase.mp (w.hKs₁ hK)).2)))
        have hKs_le : (J_K w.K_star).card ≤ cap_s := hJK_cap w.K_star w.hK
        rw [countGe_eq_card_filter_fin_mb]
        change BigA.card ≤ _
        have h1 := Finset.card_le_card hBig_sub
        have h2 := Finset.card_union_le J_X (J_K K₀ ∪ (Rest.biUnion J_K ∪ (J_K w.K_star ∪ w.Ks₁.biUnion J_K)))
        have h3 := Finset.card_union_le (J_K K₀) (Rest.biUnion J_K ∪ (J_K w.K_star ∪ w.Ks₁.biUnion J_K))
        have h4 := Finset.card_union_le (Rest.biUnion J_K) (J_K w.K_star ∪ w.Ks₁.biUnion J_K)
        have h5 := Finset.card_union_le (J_K w.K_star) (w.Ks₁.biUnion J_K)
        omega
      · exfalso
        obtain ⟨cB⟩ := hB_cont
        have hBB : ∀ u v, (ctx.G \ (ctx.G \ B)).Adj u v → B.Adj u v := fun u v h => by
          by_contra hnot; exact h.2 ⟨h.1, hnot⟩
        let J_S := Finset.univ.filter (fun i : Fin b₁.length =>
          ∃ K ∈ S, ∃ j : Fin b₁[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)
        let J_U := Finset.univ.filter (fun i : Fin b₁.length => ∃ j : Fin (b₁[i] + 1), cB ⟨i, j⟩ ∈ U₀)
        have hJS : J_S.card ≤ W_S := card_stars_using_Ks_le_fb cB S
        have hJU : J_U.card ≤ U₀.card :=
          card_stars_hitting_set_le_fb hNpos cB J_U U₀ (fun _ hi => (Finset.mem_filter.mp hi).2)
        have hcov : (Finset.univ : Finset (Fin b₁.length)) ⊆ J_S ∪ J_U := fun i _ => by
          let l0 : Fin b₁[i] := ⟨0, isValidSeq_pos hb₁ i⟩
          have hadj0 : (ctx.G \ (ctx.G \ B)).Adj (cB ⟨i, 0⟩) (cB ⟨i, l0.succ⟩) :=
            cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
          rcases (hBB _ _ hadj0).2 with ⟨K, hK, h0, hl⟩ | h0 | hl
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hl⟩)
        have hc := le_trans (Finset.card_le_card hcov) (Finset.card_union_le ..)
        rw [Finset.card_univ, Fintype.card_fin] at hc; omega
    have hRest_cap : ∑ K ∈ (Ks₂ \ S).erase K₀, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) ≤
        ∑ K ∈ (Ks₂ \ S).erase K₀, K.card / 2 := Finset.sum_le_sum (fun K hK => by
      have hKm : K ∈ ctx.Ks := List.mem_toFinset.mp
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hK).2).1).1).2
      have hb := ctx.hK_bounds hKm
      exact Nat.div_le_of_le_mul (by
        have : 6 * (K.card / 2) ≤ (ctx.D + 1) * (K.card / 2) := Nat.mul_le_mul_right _ (by omega); omega))
    have hW2_split : W_S + w₀ + ∑ K ∈ (Ks₂ \ S).erase K₀, K.card / 2 = w.W₂ := by
      have h1 := Finset.sum_sdiff hS_sub (f := fun K : Finset (Fin ctx.N) => K.card / 2)
      have h2 : ∑ K ∈ Ks₂ \ S, K.card / 2 = w₀ + ∑ K ∈ (Ks₂ \ S).erase K₀, K.card / 2 := by
        rw [← Finset.add_sum_erase _ _ hK₀_diff]
      dsimp only [TrappedWitness.W₂, Ks₂, W_S] at *; omega
    suffices hU₀_ex : ∃ U₀ ⊆ K₀, U₀.card ≤ r₀ ∧
        r₀ + min cap₀ (K₀.filter (fun x => x ∉ U₀ ∧ ∀ v ∈ U₀, ¬ ctx.G.Adj v x)).card ≤ w₀ by
      obtain ⟨U₀, hU₀_sub, hU₀_card, hU₀_ok⟩ := hU₀_ex
      have hr := hred_of_U₀ U₀ hU₀_sub hU₀_card
      have hb1_eq : b₁.length - 1 = W_S + r₀ := by omega
      omega
    by_cases hopt1 : r₀ + cap₀ ≤ w₀
    · exact ⟨∅, Finset.empty_subset _, by simp, by
        have := Nat.min_le_left cap₀ (K₀.filter (fun x => x ∉ (∅ : Finset (Fin ctx.N)) ∧
          ∀ v ∈ (∅ : Finset (Fin ctx.N)), ¬ ctx.G.Adj v x)).card; omega⟩
    · obtain ⟨_, hdeg4₀, hdef₀, hsum_deg₀⟩ := fitBdry_K_deg_props ctx hK₀_mem
      obtain ⟨U_full, hUf_sub, hUf_dom, hUf_card⟩ := exists_dom_set_deg5 ctx.G K₀ b₀ hdeg4₀ hdef₀
      by_cases hopt2 : U_full.card ≤ r₀
      · refine ⟨U_full, hUf_sub, hopt2, ?_⟩
        have hunc0 : (K₀.filter (fun x => x ∉ U_full ∧ ∀ v ∈ U_full, ¬ ctx.G.Adj v x)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxK, hxnot, hno⟩
          rcases hUf_dom x hxK with h1 | ⟨v, hv, hadj⟩
          · exact hxnot h1
          · exact hno v hv hadj
        rw [hunc0]; omega
      · have hcap0_mul : (ctx.D + 1) * cap₀ ≤ 2 * w₀ + 1 + b₀ := by
          rw [← hK₀_card]; exact Nat.mul_div_le ..
        have h6_cap0 : 6 * cap₀ ≤ 2 * w₀ + 1 + b₀ :=
          le_trans (Nat.mul_le_mul_right _ (by omega)) hcap0_mul
        by_cases h6Y : 6 * (w₀ + 1 - r₀) ≤ K₀.card
        · obtain ⟨U_p, hUp_sub, hUp_unc, hUp_card⟩ :=
            exists_partial_dom_set_deg5 ctx.G K₀ b₀ hsum_deg₀ (by omega : 1 ≤ w₀ + 1 - r₀) h6Y
          have hUp_le : U_p.card ≤ r₀ := by
            have hb_le : 3 * b₀ < ctx.D := hKb₀.1
            have h2w : ctx.D ≤ 2 * w₀ := by omega
            by_cases hw_sm : w₀ ≤ 6
            · interval_cases w₀ <;> omega
            · omega
          exact ⟨U_p, hUp_sub, hUp_le, by omega⟩
        · have hD5eq : ctx.D = 5 := by
            have hb_lt : 3 * b₀ < ctx.D := hKb₀.1
            have hpar := (ctx.hcomp K₀ hK₀_mem).hb_par
            have hk_ge2 : 2 ≤ w₀ + 1 - r₀ := by omega
            have hk_cap : w₀ + 1 - r₀ ≤ cap₀ := by omega
            have hDk : (ctx.D + 1) * (w₀ + 1 - r₀) ≤ 2 * w₀ + 1 + b₀ :=
              le_trans (Nat.mul_le_mul_left _ hk_cap) hcap0_mul
            by_contra hne
            by_cases hD6 : ctx.D = 6
            · have hb0 : b₀ = 0 := by omega
              have h7k : 7 * (w₀ + 1 - r₀) ≤ 2 * w₀ + 1 := by rw [hD6, hb0] at hDk; omega
              omega
            · have hdiff : (ctx.D - 5) * (w₀ + 1 - r₀) + 6 * (w₀ + 1 - r₀) = (ctx.D + 1) * (w₀ + 1 - r₀) := by
                rw [← Nat.add_mul]; congr 1; omega
              have h2diff : 2 * (ctx.D - 5) ≤ (ctx.D - 5) * (w₀ + 1 - r₀) := by
                rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hk_ge2
              omega
          have hb0_1 : b₀ = 1 := by
            have := hKb₀.1; have := (ctx.hcomp K₀ hK₀_mem).hb_par; omega
          have h6Y' : 6 * (w₀ - r₀) ≤ K₀.card := by omega
          obtain ⟨U_p, hUp_sub, hUp_unc, hUp_card⟩ :=
            exists_partial_dom_set_deg5 ctx.G K₀ b₀ hsum_deg₀ (by omega : 1 ≤ w₀ - r₀) h6Y'
          have hUp_le : U_p.card ≤ r₀ := by omega
          exact ⟨U_p, hUp_sub, hUp_le, by omega⟩
  ·
    set r_X := b₁.length - 1 - w.W₂
    obtain ⟨X_B, hXB_sub, hXB_card⟩ := Finset.exists_subset_card_eq (s := ctx.X) (n := r_X) (by omega)
    let B := componentCoverEdges ctx.G Ks₂ X_B
    rcases hArr₁ (ctx.G \ B) sdiff_le with hR_cont | hB_cont
    · obtain ⟨cR⟩ := hR_cont
      let BigA := Finset.univ.filter (fun i : Fin a₁.length => ctx.D ≤ a₁[i])
      let J_X := BigA.filter (fun i => ∃ j : Fin (a₁[i] + 1), cR ⟨i, j⟩ ∈ ctx.X \ X_B)
      let J_K := fun K : Finset (Fin ctx.N) => BigA.filter (fun i => cR ⟨i, 0⟩ ∈ K)
      have hJX : J_X.card ≤ ctx.X.card - r_X := by
        have h1 := card_stars_hitting_set_le_fb hNpos cR J_X (ctx.X \ X_B) (fun _ hi => (Finset.mem_filter.mp hi).2)
        rw [Finset.card_sdiff_of_subset hXB_sub, hXB_card] at h1; exact h1
      have hJK_cap : ∀ K ∈ ctx.Ks, (J_K K).card ≤ (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) := fun K hK =>
        (Nat.le_div_iff_mul_le (by omega)).mpr (by
          rw [mul_comm]
          exact card_D_stars_centered_in_K_le_mb sdiff_le cR hK (J_K K)
            (fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
            (fun i hi => (Finset.mem_filter.mp hi).2))
      have hBig_sub : BigA ⊆ J_X ∪ (J_K w.K_star ∪ w.Ks₁.biUnion J_K) := by
        intro i hi
        by_cases hhitX : ∃ j : Fin (a₁[i] + 1), cR ⟨i, j⟩ ∈ ctx.X \ X_B
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hhitX⟩)
        · refine Finset.mem_union_right _ ?_
          obtain ⟨K, hKm, h0K, _⟩ := red_D_star_center_mem_mb (Ks_B := Ks₂) (U_B := X_B) (R := ctx.G \ B) sdiff_le
            (fun K hK _ _ hR ⟨hu, hv⟩ => hR.2 ⟨hR.1, Or.inl ⟨K, hK, hu, hv⟩⟩)
            (fun _ _ hR => ⟨fun hu => hR.2 ⟨hR.1, Or.inr (Or.inl hu)⟩, fun hv => hR.2 ⟨hR.1, Or.inr (Or.inr hv)⟩⟩)
            cR i (Finset.mem_filter.mp hi).2 hhitX
          rcases Finset.mem_sdiff.mp hKm with ⟨hK_all, hnotK2⟩
          by_cases hKs : K = w.K_star
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hKs ▸ h0K⟩)
          · have hK1 : K ∈ w.Ks₁ := by
              by_contra hnot1
              exact hnotK2 (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKs, hK_all⟩, hnot1⟩)
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K, hK1, Finset.mem_filter.mpr ⟨hi, h0K⟩⟩)
      have hKs1_le : (w.Ks₁.biUnion J_K).card ≤ capK1 :=
        le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K hK =>
          hJK_cap K (List.mem_toFinset.mp (Finset.mem_erase.mp (w.hKs₁ hK)).2)))
      have hKs_le : (J_K w.K_star).card ≤ cap_s := hJK_cap w.K_star w.hK
      have hBigA : countGe a₁ ctx.D = BigA.card := countGe_eq_card_filter_fin_mb a₁ ctx.D
      have h1 := Finset.card_le_card hBig_sub
      have h2 := Finset.card_union_le J_X (J_K w.K_star ∪ w.Ks₁.biUnion J_K)
      have h3 := Finset.card_union_le (J_K w.K_star) (w.Ks₁.biUnion J_K)
      have hb1_eq : b₁.length - 1 = w.W₂ + r_X := by omega
      omega
    · exfalso
      obtain ⟨cB⟩ := hB_cont
      have hBB : ∀ u v, (ctx.G \ (ctx.G \ B)).Adj u v → B.Adj u v := fun u v h => by
        by_contra hnot; exact h.2 ⟨h.1, hnot⟩
      let J_K2 := Finset.univ.filter (fun i : Fin b₁.length =>
        ∃ K ∈ Ks₂, ∃ j : Fin b₁[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, j.succ⟩ ∈ K)
      let J_U := Finset.univ.filter (fun i : Fin b₁.length => ∃ j : Fin (b₁[i] + 1), cB ⟨i, j⟩ ∈ X_B)
      have hJK2 : J_K2.card ≤ w.W₂ := card_stars_using_Ks_le_fb cB Ks₂
      have hJU : J_U.card ≤ X_B.card :=
        card_stars_hitting_set_le_fb hNpos cB J_U X_B (fun _ hi => (Finset.mem_filter.mp hi).2)
      have hcov : (Finset.univ : Finset (Fin b₁.length)) ⊆ J_K2 ∪ J_U := fun i _ => by
        let l0 : Fin b₁[i] := ⟨0, isValidSeq_pos hb₁ i⟩
        have hadj0 : (ctx.G \ (ctx.G \ B)).Adj (cB ⟨i, 0⟩) (cB ⟨i, l0.succ⟩) :=
          cB.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
        rcases (hBB _ _ hadj0).2 with ⟨K, hK, h0, hl⟩ | h0 | hl
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK, l0, h0, hl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hl⟩)
      have hc := le_trans (Finset.card_le_card hcov) (Finset.card_union_le ..)
      rw [Finset.card_univ, Fintype.card_fin] at hc; omega
lemma fitBdry_U_bound_a'_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (ht_pos : 1 ≤ (b.drop (w.W₂ + ctx.X.card)).length)
    (hfitB : excessSum (b.drop (w.W₂ + ctx.X.card)) + 2 * (b.drop (w.W₂ + ctx.X.card)).length ≤ w.K_star.card)
    {h : ℕ} (hh2 : 2 ≤ h) :
    countGe (a.drop w.W₁) h ≤
      (2 * (w.w_star + 1 - (b.drop (w.W₂ + ctx.X.card)).length) - excessSum (b.drop (w.W₂ + ctx.X.card))) +
      tauAB ctx.H (h - 1) 0 := by
  have hKcard := w.hK_card
  have ha_val : IsValidSeq a := (ctx.hF_val (a, b) hmem).1
  have hb_val : IsValidSeq b := (ctx.hF_val (a, b) hmem).2
  have hArr : Arrows ctx.G (starForestL a) (starForestL b) := ctx.hG (a, b) hmem
  have hiso := caseII_iso_tau_bound_symm ha_val hb_val hArr w.hK w.hKs₁ hh2 ht_pos hfitB
  change countGe (a.drop w.W₁) h ≤
    (w.K_star.card + 1 - (excessSum (b.drop (w.W₂ + ctx.X.card)) + 2 * (b.drop (w.W₂ + ctx.X.card)).length)) +
    tauAB ctx.H (h - 1) 0 at hiso
  omega
theorem fitBdry_k0_bothFit_Mb_WD_small {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (hMb : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - w.b'.length) ≤ ctx.Δ + countGe w.a' h)
    (hxD0 : countGe w.a' ctx.D = 0)
    (hWD_le : layerW ctx.F ctx.D ≤
      w.W₂ + (w.K_star.card + w.b_star) / (ctx.D + 1) +
        (∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)) +
        ctx.X.card) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hKb := ctx.hK_bounds w.hK
  have ht_pos : 1 ≤ w.b'.length := isValidSeq_length_pos w.hb'
  have ht_le : w.b'.length ≤ w.w_star := by omega
  have hcapK1_le : ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) ≤ w.W₁ :=
    Finset.sum_le_sum (fun K hK => by
      have hKm : K ∈ ctx.Ks := List.mem_toFinset.mp (Finset.mem_erase.mp (w.hKs₁ hK)).2
      have hb := ctx.hK_bounds hKm
      exact Nat.div_le_of_le_mul (by
        have : 6 * (K.card / 2) ≤ (ctx.D + 1) * (K.card / 2) := Nat.mul_le_mul_right _ (by omega); omega))
  have hWD_Δ : layerW ctx.F ctx.D + (w.w_star - (2 * w.w_star + 1 + w.b_star) / (ctx.D + 1)) ≤ ctx.Δ := by
    have hsumΔ := w.hsumΔ
    have hcap_le : (2 * w.w_star + 1 + w.b_star) / (ctx.D + 1) ≤ w.w_star :=
      Nat.div_le_of_le_mul (by
        have h1 : 6 * w.w_star ≤ (ctx.D + 1) * w.w_star := Nat.mul_le_mul_right _ (by omega)
        dsimp only [TrappedWitness.w_star, TrappedWitness.b_star] at *; omega)
    rw [hKcard] at hWD_le
    dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.b_star] at *
    omega
  obtain ⟨Z, z, hH₀_deg, _, hz2, _, hpeel_eq, htau_all, hhit_le_z⟩ :=
    peel_deg_gt_1_layers_z2 (by omega) ctx.H ctx.hdegH
  have htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H (h - 1) 0 ≤ z h := fun h hh =>
    htau_all h hh (h - 1) 0 (by omega) (Or.inr (Or.inl rfl))
  obtain ⟨S_lo_in, S_hi_in, z2_eff, Z_hi_eff, S_H_extra, B_hi,
      hsum_a', hz_sum, hpack, hmax, hBhi⟩ :=
    fitBdry_pack_a'_combined_ab w w.hmem ht_pos ht_le Z z hH₀_deg hz2 htau hhit_le_z
  change (∑ h ∈ Finset.Icc 2 ctx.D, countGe w.a' h) =
    S_lo_in + S_hi_in + countGe w.a' ctx.D + S_H_extra at hsum_a'
  change (ctx.D / 2 + 1) * S_lo_in + (ctx.D / 2 - 1) * (S_hi_in + countGe w.a' ctx.D) ≤
    (ctx.D / 2 - 1) * (w.w_star + 1 + (w.w_star + 1 - w.b'.length) + w.b_star + z2_eff) at hpack
  change S_hi_in ≤ (ctx.D - 1 - ctx.D / 2) * (w.w_star + 1 - w.b'.length) + B_hi + Z_hi_eff at hmax
  rw [hxD0, add_zero] at hsum_a' hpack
  have harith := fitBdry_k0_bothFit_WD_small_arith hD5 hKb.1 (by omega) ht_le hpack hmax hBhi
  have hsum_2Dm1 : ∑ h ∈ Finset.Icc 2 (ctx.D - 1), countGe w.a' h =
      ∑ h ∈ Finset.Icc 2 ctx.D, countGe w.a' h := by
    have hu : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hxD0, zero_add]
  have hsum_mid : ∑ h ∈ Finset.Icc 2 (ctx.D - 1), layerW ctx.F h +
      (ctx.D - 2) * (w.w_star + 1 - w.b'.length) ≤
      (ctx.D - 2) * ctx.Δ + ∑ h ∈ Finset.Icc 2 (ctx.D - 1), countGe w.a' h := by
    have h1 := Finset.sum_le_sum hMb
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at h1
    have hcard : ctx.D - 1 + 1 - 2 = ctx.D - 2 := by omega
    rw [hcard] at h1; exact h1
  have hW1 := fitBdry_W1_le_add_Z_eH0 ctx Z
  have hsplit1D : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      layerW ctx.F 1 + (∑ h ∈ Finset.Icc 2 (ctx.D - 1), layerW ctx.F h) + layerW ctx.F ctx.D := by
    have hu1 : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hu2 : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hu1, Finset.sum_insert (by simp), hu2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
  have hDmul : ctx.Δ + (ctx.D - 2) * ctx.Δ + ctx.Δ = ctx.D * ctx.Δ := by
    calc ctx.Δ + (ctx.D - 2) * ctx.Δ + ctx.Δ = (2 + (ctx.D - 2)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [Nat.add_sub_of_le (by omega)]
  have hBonus1 : 1 ≤ ctx.Bonus := le_trans ctx.hKs_pos ctx.hBonus_ge
  have hneed := ctx.hneed
  have he_tot := ctx.he_tot
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
  dsimp only [CaseIICtx.Bonus] at hBonus1
  dsimp only [TrappedWitness.b_star] at harith hWD_Δ
  omega
lemma fitBdry_deg2_pack_a_uncond_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (ht_pos : 1 ≤ (b.drop (w.W₂ + ctx.X.card)).length)
    (ht_le : (b.drop (w.W₂ + ctx.X.card)).length ≤ w.w_star)
    (Z : Finset (Fin ctx.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hhit_le_z : ∀ (l : List ℕ) (G' : SimpleGraph (Fin ctx.N)) (c : (starForestL l).Copy G')
      (J : Finset (Fin l.length)),
      (∀ i ∈ J, ∀ l0 : Fin l[i], ctx.H.Adj (c ⟨i, 0⟩) (c ⟨i, l0.succ⟩)) →
      (∀ i ∈ J, ∃ l0 : Fin (l[i] + 1), c ⟨i, l0⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ l[i])).card ≤ z h) :
    ∃ (X_in X_H : ℕ → ℕ),
      (∀ h ∈ Finset.Icc 2 ctx.D, countGe a h = X_in h + X_H h) ∧
      (∀ h ∈ Finset.Icc 2 ctx.D, X_H h ≤ z h) ∧
      (∀ h₁ h₂, 2 ≤ h₁ → h₁ ≤ h₂ → X_in h₂ ≤ X_in h₁) ∧
      3 * X_in 2 + (∑ h ∈ Finset.Icc 3 ctx.D, X_in h) ≤
        (∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K)) +
          (w.w_star + 1 + (w.w_star + 1 - (b.drop (w.W₂ + ctx.X.card)).length) + w.b_star) := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have ha_val : IsValidSeq a := (ctx.hF_val (a, b) hmem).1
  have ha_le_D : ∀ x ∈ a, x ≤ ctx.D := (caseII_seq_le_D ctx hmem).1
  set t := (b.drop (w.W₂ + ctx.X.card)).length
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  obtain ⟨U_B, hUB_sub, hUB_card⟩ :=
    Finset.exists_subset_card_eq (s := w.K_star) (n := t - 1) (by omega)
  let B : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧ (
      (∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K) ∨
      ((delIntEdgesList ctx.G ctx.Ks).Adj u v ∧ (u ∈ ctx.X ∨ v ∈ ctx.X)) ∨
      (u ∈ U_B ∨ v ∈ U_B))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | ⟨hd, hX⟩ | hU
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inl ⟨hd.symm, hX.symm⟩)
      · exact Or.inr (Or.inr hU.symm)⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  obtain ⟨cR⟩ := fitBdry_blue_vc_gives_red w hmem ht_pos (B := B) (le_of_eq hUB_card)
    (fun _ _ ⟨_, h⟩ => by
      rcases h with h1 | ⟨_, hX⟩ | hU
      · exact Or.inl h1
      · exact Or.inr (Or.inl hX)
      · exact Or.inr (Or.inr hU))
  let V_avail : Finset (Fin ctx.N) := w.Ks₁.biUnion id ∪ (w.K_star \ U_B)
  have hV_avail_card : V_avail.card ≤ (∑ K ∈ w.Ks₁, K.card) + (w.K_star.card - (t - 1)) := by
    have h1 := Finset.card_union_le (w.Ks₁.biUnion id) (w.K_star \ U_B)
    have h2 : (w.Ks₁.biUnion id).card ≤ ∑ K ∈ w.Ks₁, K.card := Finset.card_biUnion_le
    have h3 := Finset.card_sdiff_add_card_eq_card hUB_sub
    dsimp only [V_avail]; omega
  let J2 := Finset.univ.filter (fun i : Fin a.length => 2 ≤ a[i])
  let J2_in := J2.filter (fun i => cR ⟨i, 0⟩ ∈ V_avail)
  let J2_H := J2 \ J2_in
  let X_in : ℕ → ℕ := fun h => (J2_in.filter (fun i => h ≤ a[i])).card
  let X_H : ℕ → ℕ := fun h => (J2_H.filter (fun i => h ≤ a[i])).card
  have hJ2H_adj : ∀ i ∈ J2_H, ∀ l : Fin a[i], ctx.H.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := by
    intro i hi l
    have hnotV : cR ⟨i, 0⟩ ∉ V_avail := fun hV =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hV⟩)
    have hR : (ctx.G \ B).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) :=
      cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
    have h0notU : cR ⟨i, 0⟩ ∉ U_B := fun h => hR.2 ⟨hR.1, Or.inr (Or.inr (Or.inl h))⟩
    have hdel : (delIntEdgesList ctx.G ctx.Ks).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := by
      refine (delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hR.1, fun K hKm ⟨h0K, hlK⟩ => ?_⟩
      by_cases hKe : K = w.K_star
      · subst hKe
        exact hnotV (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h0K, h0notU⟩))
      · have hKer := Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
        by_cases h1 : K ∈ w.Ks₁
        · exact hnotV (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, h1, h0K⟩))
        · exact hR.2 ⟨hR.1, Or.inl ⟨K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, h0K, hlK⟩⟩
    exact ⟨hdel,
      fun h0X => hR.2 ⟨hR.1, Or.inr (Or.inl ⟨hdel, Or.inl h0X⟩)⟩,
      fun hlX => hR.2 ⟨hR.1, Or.inr (Or.inl ⟨hdel, Or.inr hlX⟩)⟩⟩
  refine ⟨X_in, X_H, ?_, ?_, ?_, ?_⟩
  · intro h hh
    have hh2 := (Finset.mem_Icc.mp hh).1
    rw [countGe_eq_card_filter_fin_mb]
    have hdisj : Disjoint (J2_in.filter (fun i => h ≤ a[i])) (J2_H.filter (fun i => h ≤ a[i])) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, J2, J2_in, J2_H]
    constructor
    · intro hle
      by_cases hV : cR ⟨i, 0⟩ ∈ V_avail
      · exact Or.inl ⟨⟨by omega, hV⟩, hle⟩
      · exact Or.inr ⟨⟨by omega, fun h' => hV h'.2⟩, hle⟩
    · rintro (⟨_, hle⟩ | ⟨_, hle⟩) <;> exact hle
  · intro h hh
    refine hhit_le_z a (ctx.G \ B) cR J2_H hJ2H_adj (fun i hi => ?_) h hh
    by_contra hnoZ; push Not at hnoZ
    have hai2 : 2 ≤ a[i] := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
    let L : Finset (Fin ctx.N) := (Finset.univ : Finset (Fin a[i])).image (fun l : Fin a[i] => cR ⟨i, l.succ⟩)
    have hL_card : 2 ≤ L.card := by
      have hinj : Function.Injective (fun l : Fin a[i] => cR ⟨i, l.succ⟩) := fun _ _ heq =>
        Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (cR.injective heq)).2)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; omega
    have hL_sub : L ⊆ (deleteVertsEdges ctx.H Z).neighborFinset (cR ⟨i, 0⟩) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
      exact (mem_neighborFinset ..).mpr ⟨hJ2H_adj i hi l, hnoZ 0, hnoZ l.succ⟩
    have hle := Finset.card_le_card hL_sub
    rw [(deleteVertsEdges ctx.H Z).card_neighborFinset_eq_degree] at hle
    have := hH₀_deg (cR ⟨i, 0⟩); omega
  · intro h₁ h₂ _ hle
    exact Finset.card_le_card (fun i hi => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hi).1, le_trans hle (Finset.mem_filter.mp hi).2⟩)
  · have hsum_J2in : 3 * X_in 2 + ∑ h ∈ Finset.Icc 3 ctx.D, X_in h = ∑ i ∈ J2_in, (a[i] + 1) := by
      have hswap : ∑ h ∈ Finset.Icc 3 ctx.D, X_in h = ∑ i ∈ J2_in, (a[i] - 2) := by
        have h1 : ∀ h ∈ Finset.Icc 3 ctx.D, X_in h = ∑ i ∈ J2_in, if h ≤ a[i] then 1 else 0 := fun _ _ => by
          dsimp only [X_in]; rw [Finset.sum_boole, Nat.cast_id]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.sum_boole, Nat.cast_id]
        have hai_le : a[i] ≤ ctx.D := ha_le_D a[i] (List.getElem_mem i.isLt)
        have hai_ge : 2 ≤ a[i] := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have heq : (Finset.Icc 3 ctx.D).filter (fun h => h ≤ a[i]) = Finset.Icc 3 a[i] := by
          ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        rw [heq, Nat.card_Icc]; omega
      have hX2 : X_in 2 = J2_in.card := by
        dsimp only [X_in]; congr 1; ext i; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        exact fun hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      rw [hX2, hswap]
      have h3 : 3 * J2_in.card = ∑ _ ∈ J2_in, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h3, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i hi => by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2; omega)
    rw [hsum_J2in]
    let V_i : Fin a.length → Finset (Fin ctx.N) := fun i =>
      ((Finset.univ : Finset (Fin (a[i] + 1))).image (fun j => cR ⟨i, j⟩)).filter (· ∈ V_avail)
    let L_out : Fin a.length → Finset (Fin ctx.N) := fun i =>
      ((Finset.univ : Finset (Fin a[i])).image (fun l => cR ⟨i, l.succ⟩)).filter (· ∉ V_avail)
    have hper_i : ∀ i ∈ J2_in, a[i] + 1 ≤ (V_i i).card + (L_out i).card := fun i hi => by
      have hc0V : cR ⟨i, 0⟩ ∈ V_avail := (Finset.mem_filter.mp hi).2
      have hinj : Function.Injective (fun j : Fin (a[i] + 1) => cR ⟨i, j⟩) :=
        fun _ _ heq => eq_of_heq (Sigma.mk.inj (cR.injective heq)).2
      let S_all := (Finset.univ : Finset (Fin (a[i] + 1))).image (fun j => cR ⟨i, j⟩)
      have hcard_all : S_all.card = a[i] + 1 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hsub : S_all ⊆ V_i i ∪ L_out i := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        by_cases hxV : cR ⟨i, j⟩ ∈ V_avail
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hxV⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hxV⟩)
          have hj0 : j.val ≠ 0 := fun h0 => by
            have hj_eq0 : j = 0 := Fin.ext h0; rw [hj_eq0] at hxV; exact hxV hc0V
          let l : Fin a[i] := ⟨j.val - 1, by omega⟩
          have hj_eq : j = l.succ := Fin.ext (by dsimp [l]; omega)
          exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by rw [hj_eq]⟩
      have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      rw [hcard_all] at hle; exact hle
    have hV_disj : (J2_in : Set (Fin a.length)).PairwiseDisjoint V_i := by
      intro i₁ _ i₂ _ hne; change Disjoint (V_i i₁) (V_i i₂); rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx1).1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hx2).1 with ⟨j₂, _, heq⟩
      exact hne (Sigma.mk.inj (cR.injective heq)).1.symm
    have hsum_V : ∑ i ∈ J2_in, (V_i i).card ≤ V_avail.card := by
      rw [← Finset.card_biUnion hV_disj]
      exact Finset.card_le_card (fun x hx => by
        rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩; exact (Finset.mem_filter.mp hxi).2)
    let K_red := insert w.K_star w.Ks₁
    have hKstar_not_Ks1 : w.K_star ∉ w.Ks₁ := fun h => (Finset.mem_erase.mp (w.hKs₁ h)).1 rfl
    have hL_le_deg : ∀ i ∈ J2_in, (L_out i).card ≤ (delIntEdgesList ctx.G ctx.Ks).degree (cR ⟨i, 0⟩) := fun i hi => by
      have hc0V : cR ⟨i, 0⟩ ∈ V_avail := (Finset.mem_filter.mp hi).2
      have h0_K : ∃ K ∈ K_red, cR ⟨i, 0⟩ ∈ K := by
        rcases Finset.mem_union.mp hc0V with h1 | h2
        · rcases Finset.mem_biUnion.mp h1 with ⟨K, hK1, h0K⟩
          exact ⟨K, Finset.mem_insert_of_mem hK1, h0K⟩
        · exact ⟨w.K_star, Finset.mem_insert_self .., (Finset.mem_sdiff.mp h2).1⟩
      rcases h0_K with ⟨K0, hK0_red, h0K0⟩
      have hK0_m : K0 ∈ ctx.Ks := by
        rcases Finset.mem_insert.mp hK0_red with rfl | hK1
        · exact w.hK
        · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK1))
      rw [← (delIntEdgesList ctx.G ctx.Ks).card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun y hy => ?_)
      rcases Finset.mem_filter.mp hy with ⟨hyim, hnotV⟩
      rcases Finset.mem_image.mp hyim with ⟨l, _, rfl⟩
      have hR : (ctx.G \ B).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) :=
        cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      refine (mem_neighborFinset ..).mpr ((delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr
        ⟨hR.1, fun K hKm ⟨h0K, hlK⟩ => ?_⟩)
      have hKe : K = K0 := by
        by_contra hne
        exact Finset.disjoint_left.mp (ctx.hdisj.forall hKm hK0_m hne) h0K h0K0
      subst hKe
      rcases Finset.mem_insert.mp hK0_red with rfl | hK1
      · have hlnotU : cR ⟨i, l.succ⟩ ∉ U_B := fun h => hR.2 ⟨hR.1, Or.inr (Or.inr (Or.inr h))⟩
        exact hnotV (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hlK, hlnotU⟩))
      · exact hnotV (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨K, hK1, hlK⟩))
    have hinj_c : Set.InjOn (fun i : Fin a.length => cR ⟨i, 0⟩) (J2_in : Set (Fin a.length)) :=
      fun _ _ _ _ h => congrArg Sigma.fst (cR.injective h)
    have hsum_L : ∑ i ∈ J2_in, (L_out i).card ≤ (∑ K ∈ w.Ks₁, bdryDef ctx.G ctx.D K) + w.b_star := by
      calc ∑ i ∈ J2_in, (L_out i).card
          ≤ ∑ i ∈ J2_in, (delIntEdgesList ctx.G ctx.Ks).degree (cR ⟨i, 0⟩) := Finset.sum_le_sum hL_le_deg
        _ = ∑ x ∈ J2_in.image (fun i => cR ⟨i, 0⟩), (delIntEdgesList ctx.G ctx.Ks).degree x :=
            (Finset.sum_image (f := fun x => (delIntEdgesList ctx.G ctx.Ks).degree x) hinj_c).symm
        _ ≤ ∑ x ∈ K_red.biUnion id, (delIntEdgesList ctx.G ctx.Ks).degree x :=
            Finset.sum_le_sum_of_subset (fun x hx => by
              rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
              rcases Finset.mem_union.mp (Finset.mem_filter.mp hi).2 with h1 | h2
              · rcases Finset.mem_biUnion.mp h1 with ⟨K, hK1, h0K⟩
                exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_insert_of_mem hK1, h0K⟩
              · exact Finset.mem_biUnion.mpr ⟨w.K_star, Finset.mem_insert_self .., (Finset.mem_sdiff.mp h2).1⟩)
        _ = ∑ K ∈ K_red, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x := by
            refine Finset.sum_biUnion (fun K₁ hK₁ K₂ hK₂ hne => ?_)
            have hm1 : K₁ ∈ ctx.Ks := by
              rcases Finset.mem_insert.mp hK₁ with rfl | h1
              · exact w.hK
              · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ h1))
            have hm2 : K₂ ∈ ctx.Ks := by
              rcases Finset.mem_insert.mp hK₂ with rfl | h2
              · exact w.hK
              · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ h2))
            exact ctx.hdisj.forall hm1 hm2 hne
        _ ≤ ∑ K ∈ K_red, bdryDef ctx.G ctx.D K := Finset.sum_le_sum (fun K hK => by
            have hKm : K ∈ ctx.Ks := by
              rcases Finset.mem_insert.mp hK with rfl | h1
              · exact w.hK
              · exact List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ h1))
            exact sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm))
        _ = (∑ K ∈ w.Ks₁, bdryDef ctx.G ctx.D K) + w.b_star := by
            rw [Finset.sum_insert hKstar_not_Ks1, add_comm]; rfl
    have hsum_add : ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) =
        (∑ K ∈ w.Ks₁, K.card) + ∑ K ∈ w.Ks₁, bdryDef ctx.G ctx.D K := Finset.sum_add_distrib
    have htot : ∑ i ∈ J2_in, (a[i] + 1) ≤ (∑ i ∈ J2_in, (V_i i).card) + ∑ i ∈ J2_in, (L_out i).card := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hper_i
    omega
set_option maxHeartbeats 800000 in
theorem fitBdry_k0_bothFit_Mb_xD_zero_ab {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {a b : List ℕ} (hmem : (a, b) ∈ ctx.F)
    (ht_pos : 1 ≤ (b.drop (w.W₂ + ctx.X.card)).length)
    (hfitB : excessSum (b.drop (w.W₂ + ctx.X.card)) + 2 * (b.drop (w.W₂ + ctx.X.card)).length ≤ w.K_star.card)
    (hMb : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - (b.drop (w.W₂ + ctx.X.card)).length) ≤
        ctx.Δ + countGe (a.drop w.W₁) h)
    (hMb_D : layerW ctx.F ctx.D + (w.W₁ + (w.w_star + 1 - (b.drop (w.W₂ + ctx.X.card)).length)) ≤
      ctx.Δ + countGe a ctx.D)
    (hxD0 : countGe (a.drop w.W₁) ctx.D = 0)
    (hxaD1 : 1 ≤ countGe a ctx.D) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hKb := ctx.hK_bounds w.hK
  have hDb_par := (ctx.hcomp w.K_star w.hK).hb_par
  have ha_val : IsValidSeq a := (ctx.hF_val (a, b) hmem).1
  set a' := a.drop w.W₁
  set b' := b.drop (w.W₂ + ctx.X.card)
  set t := b'.length
  set c := w.w_star + 1 - t
  set m := ctx.D / 2
  have ht_le : t ≤ w.w_star := by omega
  have hxaD_le : countGe a ctx.D ≤ w.W₁ := by
    have h1 : countGe a' ctx.D = countGe a ctx.D - w.W₁ := ns_countGe_drop_antitone ha_val.2.2 w.W₁ ctx.D
    omega
  set dD := w.W₁ - countGe a ctx.D
  have hWD_dD : layerW ctx.F ctx.D + c + dD ≤ ctx.Δ := by omega
  obtain ⟨Z, z, hH₀_deg, _, _, _, hpeel_eq, htau_all, hhit_le_z⟩ :=
    peel_deg_gt_1_layers_z2 (by omega) ctx.H ctx.hdegH
  have htau : ∀ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H (h - 1) 0 ≤ z h := fun h hh =>
    htau_all h hh (h - 1) 0 (by omega) (Or.inr (Or.inl rfl))
  have hW1_top := fitBdry_W1_le_add_Z_eH0 ctx Z
  by_cases hhi0 : countGe a' (m + 1) = 0
  · have hlo_sum : ∑ h ∈ Finset.Icc 2 m, layerW ctx.F h ≤
        (m - 1) * ctx.Δ + (m - 1) * c + ∑ h ∈ Finset.Icc 2 m, z h := by
      have hper : ∀ h ∈ Finset.Icc 2 m, layerW ctx.F h ≤ ctx.Δ + c + z h := fun h hh => by
        have hh_Icc : h ∈ Finset.Icc 2 (ctx.D - 1) :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩
        have h1 := hMb h hh_Icc
        have h2 := fitBdry_U_bound_a'_ab w hmem ht_pos hfitB (Finset.mem_Icc.mp hh).1
        have h3 := htau h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
        change countGe a' h ≤ (2 * c - excessSum b') + tauAB ctx.H (h - 1) 0 at h2
        omega
      have hs := Finset.sum_le_sum hper
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
      have hcard : m + 1 - 2 = m - 1 := by omega
      rw [hcard] at hs; exact hs
    have hhi_sum : ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), layerW ctx.F h + (ctx.D - 1 - m) * c ≤
        (ctx.D - 1 - m) * ctx.Δ := by
      have hper : ∀ h ∈ Finset.Icc (m + 1) (ctx.D - 1), layerW ctx.F h + c ≤ ctx.Δ := fun h hh => by
        have h1 := hMb h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
        have h0 : countGe a' h = 0 := by have := countGe_antitone_val a' (Finset.mem_Icc.mp hh).1; omega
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
  ·
    set W1 := w.W₁
    set nK1 := w.Ks₁.card
    set B1 := ∑ K ∈ w.Ks₁, bdryDef ctx.G ctx.D K
    set capK1 := ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)
    have hKs₁_mem : ∀ K ∈ w.Ks₁, K ∈ ctx.Ks := fun K hK =>
      List.mem_toFinset.mp (Finset.mem_erase.mp (w.hKs₁ hK)).2
    obtain ⟨_, hdeg4_s, hdef_s, _⟩ := fitBdry_K_deg_props ctx w.hK
    obtain ⟨U_star, hUstar_sub, hUstar_dom, hUstar_card⟩ :=
      exists_dom_set_deg5 ctx.G w.K_star w.b_star hdeg4_s hdef_s
    have hU_K1_ex : ∀ K ∈ w.Ks₁, ∃ U ⊆ K, (∀ x ∈ K, x ∈ U ∨ ∃ v ∈ U, ctx.G.Adj v x) ∧
        1000000 * U.card ≤ 417649 * K.card + 50421 * bdryDef ctx.G ctx.D K := fun K hK => by
      obtain ⟨_, hdeg4, hdef, _⟩ := fitBdry_K_deg_props ctx (hKs₁_mem K hK)
      exact exists_dom_set_deg5 ctx.G K (bdryDef ctx.G ctx.D K) hdeg4 hdef
    choose U_K1 hUK1_sub hUK1_dom hUK1_card using hU_K1_ex
    set UK1 := ∑ K ∈ w.Ks₁.attach, (U_K1 K.1 K.2).card
    have hsum_Kcard : ∑ K ∈ w.Ks₁, K.card = 2 * W1 + nK1 := by
      have hper : ∀ K ∈ w.Ks₁, K.card = 2 * (K.card / 2) + 1 := fun K hK => by
        rcases (ctx.hcomp K (hKs₁_mem K hK)).hodd with ⟨_, hm⟩; omega
      calc ∑ K ∈ w.Ks₁, K.card = ∑ K ∈ w.Ks₁, (2 * (K.card / 2) + 1) := Finset.sum_congr rfl hper
        _ = 2 * (∑ K ∈ w.Ks₁, K.card / 2) + w.Ks₁.card := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
    have hDnK1 : ctx.D * nK1 ≤ 2 * W1 := by
      calc ctx.D * nK1 = ∑ _ ∈ w.Ks₁, ctx.D := by simp [nK1, mul_comm]
        _ ≤ ∑ K ∈ w.Ks₁, 2 * (K.card / 2) := Finset.sum_le_sum (fun K hK => by
            have hb := ctx.hK_bounds (hKs₁_mem K hK); omega)
        _ = 2 * W1 := (Finset.mul_sum ..).symm
    have hB1 : B1 ≤ ((ctx.D - 1) / 3) * nK1 := by
      calc B1 = ∑ K ∈ w.Ks₁, bdryDef ctx.G ctx.D K := rfl
        _ ≤ ∑ _ ∈ w.Ks₁, ((ctx.D - 1) / 3) := Finset.sum_le_sum (fun K hK => by
            have hb := (ctx.hK_bounds (hKs₁_mem K hK)).1; omega)
        _ = ((ctx.D - 1) / 3) * nK1 := by simp [nK1, mul_comm]
    have hB1_6 : ctx.D = 6 → B1 = 0 := fun hD6 => by
      dsimp only [B1]; rw [Finset.sum_eq_zero]; intro K hK
      have hb := (ctx.hK_bounds (hKs₁_mem K hK)).1
      have hp := (ctx.hcomp K (hKs₁_mem K hK)).hb_par; omega
    have hnB : nK1 + B1 ≤ W1 := by
      calc nK1 + B1 = ∑ K ∈ w.Ks₁, (1 + bdryDef ctx.G ctx.D K) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ K ∈ w.Ks₁, K.card / 2 := Finset.sum_le_sum (fun K hK => by
              have hb := ctx.hK_bounds (hKs₁_mem K hK); omega)
    have hBonus : 1 + nK1 ≤ ctx.Bonus := by
      have hsub : insert w.K_star w.Ks₁ ⊆ ctx.Ks.toFinset := by
        intro K hK; rcases Finset.mem_insert.mp hK with rfl | hK1
        · exact List.mem_toFinset.mpr w.hK
        · exact (Finset.mem_erase.mp (w.hKs₁ hK1)).2
      have hnot : w.K_star ∉ w.Ks₁ := fun h => (Finset.mem_erase.mp (w.hKs₁ h)).1 rfl
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnot, List.toFinset_card_of_nodup ctx.hnd] at hc
      have := ctx.hBonus_ge; omega
    have hcapK1_le : capK1 ≤ W1 := Finset.sum_le_sum (fun K hK => by
      have hb := ctx.hK_bounds (hKs₁_mem K hK)
      rcases (ctx.hcomp K (hKs₁_mem K hK)).hodd with ⟨_, hm⟩
      exact Nat.div_le_of_le_mul (by
        have : 6 * (K.card / 2) ≤ (ctx.D + 1) * (K.card / 2) := Nat.mul_le_mul_right _ (by omega); omega))
    have hcapK1_D : (ctx.D + 1) * capK1 ≤ 2 * W1 + nK1 + B1 := by
      calc (ctx.D + 1) * capK1
          = ∑ K ∈ w.Ks₁, (ctx.D + 1) * ((K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1)) := Finset.mul_sum ..
        _ ≤ ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) :=
            Finset.sum_le_sum (fun K _ => Nat.mul_div_le ..)
        _ = (∑ K ∈ w.Ks₁, K.card) + B1 := Finset.sum_add_distrib
        _ = 2 * W1 + nK1 + B1 := by rw [hsum_Kcard]
    have hUK1_all : 1000000 * UK1 ≤ 417649 * (2 * W1 + nK1) + 50421 * B1 := by
      calc 1000000 * UK1
          = ∑ K ∈ w.Ks₁.attach, 1000000 * (U_K1 K.1 K.2).card := Finset.mul_sum ..
        _ ≤ ∑ K ∈ w.Ks₁.attach, (417649 * K.1.card + 50421 * bdryDef ctx.G ctx.D K.1) :=
            Finset.sum_le_sum (fun K _ => hUK1_card K.1 K.2)
        _ = ∑ K ∈ w.Ks₁, (417649 * K.card + 50421 * bdryDef ctx.G ctx.D K) :=
            Finset.sum_attach w.Ks₁ (fun K => 417649 * K.card + 50421 * bdryDef ctx.G ctx.D K)
        _ = 417649 * (∑ K ∈ w.Ks₁, K.card) + 50421 * B1 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 417649 * (2 * W1 + nK1) + 50421 * B1 := by rw [hsum_Kcard]
    have hUK1_5 : ctx.D = 5 → 61 * UK1 ≤ 10 * (4 * W1 + nK1 + 2 * (W1 - capK1)) := fun hD5eq => by
      have hper : ∀ K : {x // x ∈ w.Ks₁},
          61 * (U_K1 K.1 K.2).card ≤ 10 * (4 * (K.1.card / 2) + 1 +
            2 * (K.1.card / 2 - (K.1.card + bdryDef ctx.G ctx.D K.1) / 6)) := fun K => by
        have hb := ctx.hK_bounds (hKs₁_mem K.1 K.2)
        rcases (ctx.hcomp K.1 (hKs₁_mem K.1 K.2)).hodd with ⟨_, hm⟩
        have hcardK : K.1.card = 2 * (K.1.card / 2) + 1 := by omega
        have h1 := hUK1_card K.1 K.2; rw [hcardK] at h1
        have hres := fitBdry_K2_per_comp_D5 (by omega) (by omega) h1
        rwa [← hcardK] at hres
      have hsum1 := Finset.sum_le_sum (fun K (_ : K ∈ w.Ks₁.attach) => hper K)
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum1
      have hrhs : ∑ K ∈ w.Ks₁.attach, (4 * (K.1.card / 2) + 1 +
          2 * (K.1.card / 2 - (K.1.card + bdryDef ctx.G ctx.D K.1) / 6)) =
          4 * W1 + nK1 + 2 * (W1 - capK1) := by
        rw [Finset.sum_attach w.Ks₁ (fun K => 4 * (K.card / 2) + 1 +
          2 * (K.card / 2 - (K.card + bdryDef ctx.G ctx.D K) / 6))]
        have hle_sub : ∀ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / 6 ≤ K.card / 2 := fun K hK => by
          have hb := ctx.hK_bounds (hKs₁_mem K hK)
          rcases (ctx.hcomp K (hKs₁_mem K hK)).hodd with ⟨_, hm⟩; omega
        have hsub_sum : ∑ K ∈ w.Ks₁, (K.card / 2 - (K.card + bdryDef ctx.G ctx.D K) / 6) = W1 - capK1 := by
          have hadd : (∑ K ∈ w.Ks₁, (K.card / 2 - (K.card + bdryDef ctx.G ctx.D K) / 6)) +
              ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / 6 = W1 := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun K hK => Nat.sub_add_cancel (hle_sub K hK))
          have hcap5 : ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / 6 = capK1 := by
            dsimp only [capK1]; rw [hD5eq]
          omega
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_const, smul_eq_mul, mul_one, hsub_sum]
        rfl
      rw [hrhs] at hsum1; exact hsum1
    set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
    have hdom_fail : t ≤ U_star.card + UK1 := by
      by_contra hlt; push Not at hlt
      let U_all : Finset (Fin ctx.N) := U_star ∪ (w.Ks₁.attach.biUnion (fun K => U_K1 K.1 K.2))
      have hUall_card : U_all.card ≤ t - 1 :=
        le_trans (le_trans (Finset.card_union_le ..) (Nat.add_le_add_left Finset.card_biUnion_le _)) (by omega)
      let B : SimpleGraph (Fin ctx.N) := {
        Adj := fun u v => ctx.G.Adj u v ∧ (
          (∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K) ∨
          ((delIntEdgesList ctx.G ctx.Ks).Adj u v ∧ (u ∈ ctx.X ∨ v ∈ ctx.X)) ∨
          (u ∈ U_all ∨ v ∈ U_all))
        symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
          rcases h2 with ⟨K, hK, hu, hv⟩ | ⟨hd, hX⟩ | hU
          · exact Or.inl ⟨K, hK, hv, hu⟩
          · exact Or.inr (Or.inl ⟨hd.symm, hX.symm⟩)
          · exact Or.inr (Or.inr hU.symm)⟩⟩
        loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
      }
      obtain ⟨cR⟩ := fitBdry_blue_vc_gives_red w hmem ht_pos (B := B) hUall_card
        (fun _ _ ⟨_, h⟩ => by
          rcases h with h1 | ⟨_, hX⟩ | hU
          · exact Or.inl h1
          · exact Or.inr (Or.inl hX)
          · exact Or.inr (Or.inr hU))
      have hBig : 0 < (Finset.univ.filter (fun i : Fin a.length => ctx.D ≤ a[i])).card := by
        rw [← countGe_eq_card_filter_fin_mb a ctx.D]; omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hBig
      have hDi : ctx.D ≤ a[i] := (Finset.mem_filter.mp hi).2
      have hleaf_inj : Function.Injective (fun l : Fin a[i] => cR ⟨i, l.succ⟩) :=
        fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2)
      have hRadj : ∀ l : Fin a[i], (ctx.G \ B).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l =>
        cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
      have hnotU : ∀ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∉ U_all := fun j hj => by
        by_cases hj0 : j.val = 0
        · have h0 : j = 0 := Fin.ext hj0; rw [h0] at hj
          let l0 : Fin a[i] := ⟨0, by omega⟩
          exact (hRadj l0).2 ⟨(hRadj l0).1, Or.inr (Or.inr (Or.inl hj))⟩
        · let l : Fin a[i] := ⟨j.val - 1, by omega⟩
          have hl : j = l.succ := Fin.ext (by dsimp [l]; omega)
          rw [hl] at hj; exact (hRadj l).2 ⟨(hRadj l).1, Or.inr (Or.inr (Or.inr hj))⟩
      have hnot_dom : ¬ (∃ v ∈ U_all, ctx.G.Adj v (cR ⟨i, 0⟩)) := by
        rintro ⟨v, hvU, hvadj⟩
        let L := (Finset.univ : Finset (Fin a[i])).image (fun l => cR ⟨i, l.succ⟩)
        have hv_notL : v ∉ L := by
          intro hvL; rcases Finset.mem_image.mp hvL with ⟨l, _, rfl⟩; exact hnotU l.succ hvU
        have hsub : insert v L ⊆ ctx.G.neighborFinset (cR ⟨i, 0⟩) := by
          intro y hy; rcases Finset.mem_insert.mp hy with rfl | hyL
          · exact (mem_neighborFinset ..).mpr hvadj.symm
          · rcases Finset.mem_image.mp hyL with ⟨l, _, rfl⟩
            exact (mem_neighborFinset ..).mpr (hRadj l).1
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hv_notL, Finset.card_image_of_injective _ hleaf_inj,
            Finset.card_univ, Fintype.card_fin, ctx.G.card_neighborFinset_eq_degree] at hc
        have := ctx.hdegG (cR ⟨i, 0⟩); omega
      by_cases hexK : ∃ K ∈ insert w.K_star w.Ks₁, cR ⟨i, 0⟩ ∈ K
      · rcases hexK with ⟨K, hKm, h0K⟩
        rcases Finset.mem_insert.mp hKm with rfl | hK1
        · rcases hUstar_dom (cR ⟨i, 0⟩) h0K with h1 | ⟨v, hv, hadj⟩
          · exact hnotU 0 (Finset.mem_union_left _ h1)
          · exact hnot_dom ⟨v, Finset.mem_union_left _ hv, hadj⟩
        · rcases hUK1_dom K hK1 (cR ⟨i, 0⟩) h0K with h1 | ⟨v, hv, hadj⟩
          · exact hnotU 0 (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨⟨K, hK1⟩, Finset.mem_attach .., h1⟩))
          · exact hnot_dom ⟨v, Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨⟨K, hK1⟩, Finset.mem_attach .., hv⟩), hadj⟩
      · have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => cR ⟨i, l.succ⟩) ⊆
            ctx.H.neighborFinset (cR ⟨i, 0⟩) := by
          intro y hy; rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
          have hdel : (delIntEdgesList ctx.G ctx.Ks).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := by
            refine (delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨(hRadj l).1, fun K hKm ⟨h0K, hlK⟩ => ?_⟩
            by_cases hKe : K = w.K_star
            · subst hKe; exact hexK ⟨w.K_star, Finset.mem_insert_self .., h0K⟩
            · by_cases hK1 : K ∈ w.Ks₁
              · exact hexK ⟨K, Finset.mem_insert_of_mem hK1, h0K⟩
              · exact (hRadj l).2 ⟨(hRadj l).1, Or.inl ⟨K,
                  Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩, hK1⟩,
                  h0K, hlK⟩⟩
          exact (mem_neighborFinset ..).mpr ⟨hdel,
            fun h0X => (hRadj l).2 ⟨(hRadj l).1, Or.inr (Or.inl ⟨hdel, Or.inl h0X⟩)⟩,
            fun hlX => (hRadj l).2 ⟨(hRadj l).1, Or.inr (Or.inl ⟨hdel, Or.inr hlX⟩)⟩⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hleaf_inj, Finset.card_univ, Fintype.card_fin,
            ctx.H.card_neighborFinset_eq_degree] at hc
        have hdeg_H : ctx.H.degree (cR ⟨i, 0⟩) ≤ ctx.D - 1 := ctx.hdegH (cR ⟨i, 0⟩)
        clear hUstar_card hUK1_all hUK1_5 hUK1_card; omega
    have hdD_cap : t ≤ U_star.card ∨ W1 + 0 ≤ dD + (0 - min 0 (t - 1 - U_star.card)) + capK1 := by
      by_cases hUge : t ≤ U_star.card
      · exact Or.inl hUge
      · right; push Not at hUge
        let B : SimpleGraph (Fin ctx.N) := {
          Adj := fun u v => ctx.G.Adj u v ∧ (
            (∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K) ∨
            ((delIntEdgesList ctx.G ctx.Ks).Adj u v ∧ (u ∈ ctx.X ∨ v ∈ ctx.X)) ∨
            (u ∈ U_star ∨ v ∈ U_star))
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
            rcases h2 with ⟨K, hK, hu, hv⟩ | ⟨hd, hX⟩ | hU
            · exact Or.inl ⟨K, hK, hv, hu⟩
            · exact Or.inr (Or.inl ⟨hd.symm, hX.symm⟩)
            · exact Or.inr (Or.inr hU.symm)⟩⟩
          loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
        }
        obtain ⟨cR⟩ := fitBdry_blue_vc_gives_red w hmem ht_pos (B := B) (by omega : U_star.card ≤ t - 1)
          (fun _ _ ⟨_, h⟩ => by
            rcases h with h1 | ⟨_, hX⟩ | hU
            · exact Or.inl h1
            · exact Or.inr (Or.inl hX)
            · exact Or.inr (Or.inr hU))
        let BigA := Finset.univ.filter (fun i : Fin a.length => ctx.D ≤ a[i])
        let J_K1 := fun K : Finset (Fin ctx.N) => BigA.filter (fun i => cR ⟨i, 0⟩ ∈ K)
        have hJK1 : ∀ K ∈ w.Ks₁, (J_K1 K).card ≤ (K.card + bdryDef ctx.G ctx.D K) / (ctx.D + 1) := fun K hK =>
          (Nat.le_div_iff_mul_le (by omega)).mpr (by
            rw [mul_comm]
            exact card_D_stars_centered_in_K_le_mb sdiff_le cR (hKs₁_mem K hK) (J_K1 K)
              (fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2)
              (fun i hi => (Finset.mem_filter.mp hi).2))
        have hBig_sub : BigA ⊆ w.Ks₁.biUnion J_K1 := by
          intro i hi
          have hDi : ctx.D ≤ a[i] := (Finset.mem_filter.mp hi).2
          have hleaf_inj : Function.Injective (fun l : Fin a[i] => cR ⟨i, l.succ⟩) :=
            fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2)
          have hRadj : ∀ l : Fin a[i], (ctx.G \ B).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l =>
            cR.toHom.map_rel (by unfold starForestL; rw [starForest_adj]; exact ⟨by simp [Fin.ext_iff], rfl, Or.inl rfl⟩)
          have hnotU : ∀ j : Fin (a[i] + 1), cR ⟨i, j⟩ ∉ U_star := fun j hj => by
            by_cases hj0 : j.val = 0
            · have h0 : j = 0 := Fin.ext hj0; rw [h0] at hj
              let l0 : Fin a[i] := ⟨0, by omega⟩
              exact (hRadj l0).2 ⟨(hRadj l0).1, Or.inr (Or.inr (Or.inl hj))⟩
            · let l : Fin a[i] := ⟨j.val - 1, by omega⟩
              have hl : j = l.succ := Fin.ext (by dsimp [l]; omega)
              rw [hl] at hj; exact (hRadj l).2 ⟨(hRadj l).1, Or.inr (Or.inr (Or.inr hj))⟩
          have hnot_dom : ¬ (∃ v ∈ U_star, ctx.G.Adj v (cR ⟨i, 0⟩)) := by
            rintro ⟨v, hvU, hvadj⟩
            let L := (Finset.univ : Finset (Fin a[i])).image (fun l => cR ⟨i, l.succ⟩)
            have hv_notL : v ∉ L := by
              intro hvL; rcases Finset.mem_image.mp hvL with ⟨l, _, rfl⟩; exact hnotU l.succ hvU
            have hsub : insert v L ⊆ ctx.G.neighborFinset (cR ⟨i, 0⟩) := by
              intro y hy; rcases Finset.mem_insert.mp hy with rfl | hyL
              · exact (mem_neighborFinset ..).mpr hvadj.symm
              · rcases Finset.mem_image.mp hyL with ⟨l, _, rfl⟩
                exact (mem_neighborFinset ..).mpr (hRadj l).1
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hv_notL, Finset.card_image_of_injective _ hleaf_inj,
                Finset.card_univ, Fintype.card_fin, ctx.G.card_neighborFinset_eq_degree] at hc
            have := ctx.hdegG (cR ⟨i, 0⟩); omega
          have hexK1 : ∃ K ∈ w.Ks₁, cR ⟨i, 0⟩ ∈ K := by
            by_contra hno1
            by_cases hKs : cR ⟨i, 0⟩ ∈ w.K_star
            · rcases hUstar_dom (cR ⟨i, 0⟩) hKs with h1 | hv
              · exact hnotU 0 h1
              · exact hnot_dom hv
            · have hsub : (Finset.univ : Finset (Fin a[i])).image (fun l => cR ⟨i, l.succ⟩) ⊆
                  ctx.H.neighborFinset (cR ⟨i, 0⟩) := by
                intro y hy; rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
                have hdel : (delIntEdgesList ctx.G ctx.Ks).Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := by
                  refine (delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨(hRadj l).1, fun K hKm ⟨h0K, hlK⟩ => ?_⟩
                  by_cases hKe : K = w.K_star
                  · exact hKs (hKe ▸ h0K)
                  · by_cases hK1 : K ∈ w.Ks₁
                    · exact hno1 ⟨K, hK1, h0K⟩
                    · exact (hRadj l).2 ⟨(hRadj l).1, Or.inl ⟨K,
                        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩, hK1⟩,
                        h0K, hlK⟩⟩
                exact (mem_neighborFinset ..).mpr ⟨hdel,
                  fun h0X => (hRadj l).2 ⟨(hRadj l).1, Or.inr (Or.inl ⟨hdel, Or.inl h0X⟩)⟩,
                  fun hlX => (hRadj l).2 ⟨(hRadj l).1, Or.inr (Or.inl ⟨hdel, Or.inr hlX⟩)⟩⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective _ hleaf_inj, Finset.card_univ, Fintype.card_fin,
                  ctx.H.card_neighborFinset_eq_degree] at hc
              have hdeg_H : ctx.H.degree (cR ⟨i, 0⟩) ≤ ctx.D - 1 := ctx.hdegH (cR ⟨i, 0⟩)
              clear hUstar_card hUK1_all hUK1_5 hUK1_card; omega
          rcases hexK1 with ⟨K, hK1, h0K⟩
          exact Finset.mem_biUnion.mpr ⟨K, hK1, Finset.mem_filter.mpr ⟨hi, h0K⟩⟩
        have hBig_card : countGe a ctx.D ≤ capK1 := by
          rw [countGe_eq_card_filter_fin_mb]
          exact le_trans (Finset.card_le_card hBig_sub)
            (le_trans Finset.card_biUnion_le (Finset.sum_le_sum hJK1))
        dsimp only [dD]; clear hUstar_card hUK1_all hUK1_5 hUK1_card; omega
    obtain ⟨X_in, X_H, hsplit, hXHz, hX_anti, hpack3⟩ :=
      fitBdry_deg2_pack_a_uncond_ab w hmem ht_pos ht_le Z z hH₀_deg hhit_le_z
    change 3 * X_in 2 + ∑ h ∈ Finset.Icc 3 ctx.D, X_in h ≤
      (∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K)) + (w.w_star + 1 + c + w.b_star) at hpack3
    let S_pos := (Finset.Icc (m + 1) (ctx.D - 1)).filter (fun h => 1 ≤ countGe a' h)
    have hSpos_ne : S_pos.Nonempty := ⟨m + 1, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by omega⟩⟩
    set M := S_pos.max' hSpos_ne
    have hM_mem : M ∈ S_pos := Finset.max'_mem S_pos hSpos_ne
    have hM_lo : m + 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1).1
    have hM_hi : M ≤ ctx.D - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM_mem).1).2
    have ha'M_pos : 1 ≤ countGe a' M := (Finset.mem_filter.mp hM_mem).2
    have ha'_zero_gt : ∀ h ∈ Finset.Icc (M + 1) (ctx.D - 1), countGe a' h = 0 := fun h hh => by
      by_contra hne
      have hle := Finset.le_max' S_pos h (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩, by omega⟩)
      have := (Finset.mem_Icc.mp hh).1; omega
    have hMb_a_2M : ∀ h ∈ Finset.Icc 2 M, layerW ctx.F h + (W1 + c) ≤ ctx.Δ + countGe a h := fun h hh => by
      have hh_Icc : h ∈ Finset.Icc 2 (ctx.D - 1) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, le_trans (Finset.mem_Icc.mp hh).2 hM_hi⟩
      have h1 := hMb h hh_Icc
      have hpos_h : 1 ≤ countGe a' h := le_trans ha'M_pos (countGe_antitone_val a' (Finset.mem_Icc.mp hh).2)
      have hdrop : countGe a' h = countGe a h - W1 := ns_countGe_drop_antitone ha_val.2.2 W1 h
      omega
    obtain ⟨B_hi, hBhi, hmax_M⟩ := fitBdry_maxcut_a'_M_sum_ab w hmem ht_pos ht_le hM_lo hM_hi z htau
    change ∑ h ∈ Finset.Icc (m + 1) M, countGe a' h ≤
      (M - m) * c + B_hi + ∑ h ∈ Finset.Icc (m + 1) M, z h at hmax_M
    have hUstar_w : 1000000 * U_star.card ≤ 417649 * (2 * w.w_star + 1) + 50421 * w.b_star := by
      rw [← hKcard]; exact hUstar_card
    by_cases hM_eq : M = ctx.D - 1
    ·
      have hMb_a_all : ∀ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h + (W1 + c) ≤ ctx.Δ + countGe a h := fun h hh => by
        by_cases hD : h = ctx.D
        · subst hD; exact hMb_D
        · exact hMb_a_2M h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1,
            by have := (Finset.mem_Icc.mp hh).2; omega⟩)
      rw [hM_eq] at hmax_M
      set S_lo_in := ∑ h ∈ Finset.Icc 2 m, X_in h
      set S_hi_in := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), X_in h
      set S_lo_H := ∑ h ∈ Finset.Icc 2 m, X_H h
      set S_hi_H := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), X_H h
      set Z_lo := (∑ h ∈ Finset.Icc 2 m, z h) + z ctx.D
      set Z_hi := ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), z h
      set SumX := ∑ h ∈ Finset.Icc 2 ctx.D, countGe a h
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
      have hSumX_eq : SumX = (S_lo_in + S_hi_in + X_in ctx.D) + (S_lo_H + S_hi_H + X_H ctx.D) := by
        have h1 : SumX = (∑ h ∈ Finset.Icc 2 ctx.D, X_in h) + ∑ h ∈ Finset.Icc 2 ctx.D, X_H h := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hsplit
        rw [h1, hsplit_2D X_in, hsplit_2D X_H]
      have hpack_w : (m + 1) * S_lo_in + (m - 1) * (S_hi_in + X_in ctx.D) ≤
          (m - 1) * (2 * W1 + nK1 + B1 + w.w_star + 1 + c + 0 + w.b_star) := by
        have hanti := antitone_pack_weight_le hD5 X_in hX_anti
        have hm1D : ∑ h ∈ Finset.Icc (m + 1) ctx.D, X_in h = S_hi_in + X_in ctx.D := by
          have hu : Finset.Icc (m + 1) ctx.D = insert ctx.D (Finset.Icc (m + 1) (ctx.D - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; omega
        rw [hm1D] at hanti
        have hK1_sum : ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) = 2 * W1 + nK1 + B1 := by
          rw [Finset.sum_add_distrib, hsum_Kcard]
        rw [hK1_sum] at hpack3
        exact le_trans hanti (Nat.mul_le_mul_left _ (by omega))
      have hShi_a : S_hi_in + S_hi_H ≤ (ctx.D - 1 - m) * W1 + ((ctx.D - 1 - m) * c + B_hi + Z_hi) := by
        have h1 : S_hi_in + S_hi_H = ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe a h := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun h hh => (hsplit h (Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩)).symm)
        have h2 : ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe a h ≤
            (ctx.D - 1 - m) * W1 + ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe a' h := by
          have hper : ∀ h ∈ Finset.Icc (m + 1) (ctx.D - 1), countGe a h ≤ W1 + countGe a' h := fun h _ => by
            have := ns_countGe_drop_antitone ha_val.2.2 W1 h
            change countGe a' h = countGe a h - W1 at this; omega
          have hs := Finset.sum_le_sum hper
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : ctx.D - 1 + 1 - (m + 1) = ctx.D - 1 - m := by omega
          rw [hcard] at hs; exact hs
        rw [h1]; exact le_trans h2 (Nat.add_le_add_left hmax_M _)
      have hSlo_H_le : S_lo_H ≤ ∑ h ∈ Finset.Icc 2 m, z h :=
        Finset.sum_le_sum (fun h hh => hXHz h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      have hShi_H_le : S_hi_H ≤ Z_hi :=
        Finset.sum_le_sum (fun h hh => hXHz h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
      have hXHD_le : X_H ctx.D ≤ z ctx.D := hXHz ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hxD_split : X_in ctx.D + X_H ctx.D = W1 - dD := by
        have := (hsplit ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm; dsimp only [dD]; omega
      have hSumX_bound : (m + 1) * SumX ≤
          (m - 1) * (2 * W1 + nK1 + B1 + w.w_star + 1 + c + 0 + w.b_star) +
          2 * (ctx.D - m) * (W1 + 0) +
          2 * ((ctx.D - 1 - m) * c + B_hi) - 2 * dD +
          (m + 1) * (Z_lo + Z_hi) := by
        have hstep1 : (m + 1) * (S_lo_in + S_hi_in + X_in ctx.D) =
            ((m + 1) * S_lo_in + (m - 1) * (S_hi_in + X_in ctx.D)) + 2 * S_hi_in + 2 * X_in ctx.D := by
          zify [show 1 ≤ m by omega]; ring
        have hstep2 : 2 * S_hi_in + (m + 1) * S_hi_H ≤
            2 * ((ctx.D - 1 - m) * W1) + 2 * ((ctx.D - 1 - m) * c + B_hi) + (m + 1) * Z_hi := by
          have hA : 2 * S_hi_in + (m + 1) * S_hi_H = 2 * (S_hi_in + S_hi_H) + (m - 1) * S_hi_H := by
            zify [show 1 ≤ m by omega]; ring
          have hB := Nat.mul_le_mul_left 2 hShi_a
          have hC : (m - 1) * S_hi_H ≤ (m - 1) * Z_hi := Nat.mul_le_mul_left _ hShi_H_le
          have hD : 2 * Z_hi + (m - 1) * Z_hi = (m + 1) * Z_hi := by zify [show 1 ≤ m by omega]; ring
          linarith
        have hstep3 : 2 * X_in ctx.D + (m + 1) * X_H ctx.D ≤ 2 * W1 - 2 * dD + (m + 1) * z ctx.D := by
          have hA : 2 * X_in ctx.D + (m + 1) * X_H ctx.D = 2 * (X_in ctx.D + X_H ctx.D) + (m - 1) * X_H ctx.D := by
            zify [show 1 ≤ m by omega]; ring
          have hB : (m - 1) * X_H ctx.D ≤ (m + 1) * z ctx.D :=
            le_trans (Nat.mul_le_mul_left _ hXHD_le) (Nat.mul_le_mul_right _ (by omega))
          clear hUstar_card hUstar_w hUK1_all hUK1_5 hUK1_card; omega
        have hstep4 : (m + 1) * S_lo_H ≤ (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) :=
          Nat.mul_le_mul_left _ hSlo_H_le
        have hDm : 2 * ((ctx.D - 1 - m) * W1) + 2 * W1 = 2 * (ctx.D - m) * (W1 + 0) := by
          zify [show m ≤ ctx.D - 1 by omega, show 1 ≤ ctx.D by omega, show m ≤ ctx.D by omega]; ring
        have hZlo : (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) + (m + 1) * z ctx.D + (m + 1) * Z_hi =
            (m + 1) * (Z_lo + Z_hi) := by dsimp only [Z_lo]; ring
        have hdist : (m + 1) * SumX = (m + 1) * (S_lo_in + S_hi_in + X_in ctx.D) +
            (m + 1) * S_lo_H + (m + 1) * S_hi_H + (m + 1) * X_H ctx.D := by rw [hSumX_eq]; ring
        clear hUstar_card hUstar_w hUK1_all hUK1_5 hUK1_card; omega
      have harith := fitBdry_k0_bothFit_yD_zero_arith hD5 (by omega) hKb.1 hDb_par (by omega)
        ht_pos ht_le hDnK1 hB1 hB1_6 hnB hBonus hUstar_w hUK1_5 (fun _ => hUK1_all)
        hcapK1_le hcapK1_D (by clear hUstar_card hUstar_w hUK1_all hUK1_5 hUK1_card; omega : t ≤ U_star.card + UK1 + 0)
        (by clear hUstar_card hUstar_w hUK1_all hUK1_5 hUK1_card; omega : dD ≤ W1 + 0)
        hdD_cap hSumX_bound hBhi
      clear hUstar_card hUstar_w hUK1_all hUK1_5 hUK1_card hSumX_bound hpack_w hShi_a
      have hsum_2D : ∑ h ∈ Finset.Icc 2 ctx.D, layerW ctx.F h + (ctx.D - 1) * (W1 + c) ≤
          (ctx.D - 1) * ctx.Δ + SumX := by
        have h1 := Finset.sum_le_sum hMb_a_all
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at h1
        have hcard : ctx.D + 1 - 2 = ctx.D - 1 := by omega
        rw [hcard, ← Nat.mul_add] at h1; exact h1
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
      rw [Nat.add_zero] at harith
      dsimp only [CaseIICtx.Bonus] at hBonus harith
      dsimp only [TrappedWitness.b_star, c] at harith hsum_2D
      omega
    ·
      have hM_le_D2 : M ≤ ctx.D - 2 := by clear hUstar_card hUstar_w hUK1_all hUK1_5 hUK1_card; omega
      have hdisj := fitBdry_k0_bothFit_yD_zero_M_or_U_arith hD5 (by omega) hKb.1 hDb_par (by omega)
        ht_pos ht_le hM_lo hM_le_D2 hDnK1 hB1 hB1_6 hnB hBonus hUstar_w hUK1_all
        hcapK1_le hcapK1_D
        (by clear hUstar_card hUstar_w hUK1_all hUK1_5 hUK1_card; omega : t ≤ U_star.card + UK1 + 0)
        (by clear hUstar_card hUstar_w hUK1_all hUK1_5 hUK1_card; omega : dD ≤ W1 + 0)
        hdD_cap hBhi
      clear hUstar_card hUstar_w hUK1_all hUK1_5 hUK1_card
      have hhi_zero_W : ∑ h ∈ Finset.Icc (M + 1) (ctx.D - 1), layerW ctx.F h + (ctx.D - 1 - M) * c ≤
          (ctx.D - 1 - M) * ctx.Δ := by
        have hper : ∀ h ∈ Finset.Icc (M + 1) (ctx.D - 1), layerW ctx.F h + c ≤ ctx.Δ := fun h hh => by
          have h1 := hMb h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
          rw [ha'_zero_gt h hh] at h1; omega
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
      ·
        have hlo_a' : ∑ h ∈ Finset.Icc 2 m, countGe a' h ≤
            2 * (m - 1) * c + ∑ h ∈ Finset.Icc 2 m, z h := by
          have hper : ∀ h ∈ Finset.Icc 2 m, countGe a' h ≤ 2 * c + z h := fun h hh => by
            have h1 := fitBdry_U_bound_a'_ab w hmem ht_pos hfitB (Finset.mem_Icc.mp hh).1
            have h2 := htau h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
            change countGe a' h ≤ (2 * c - excessSum b') + tauAB ctx.H (h - 1) 0 at h1; omega
          have hs := Finset.sum_le_sum hper
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : m + 1 - 2 = m - 1 := by omega
          rw [hcard] at hs; linarith
        have hmid_U : ∑ h ∈ Finset.Icc (m + 1) M, countGe a' h ≤
            2 * (M - m) * c + ∑ h ∈ Finset.Icc (m + 1) M, z h := by
          have hper : ∀ h ∈ Finset.Icc (m + 1) M, countGe a' h ≤ 2 * c + z h := fun h hh => by
            have hh2 : 2 ≤ h := by have := (Finset.mem_Icc.mp hh).1; omega
            have h1 := fitBdry_U_bound_a'_ab w hmem ht_pos hfitB hh2
            have h2 := htau h (Finset.mem_Icc.mpr ⟨hh2, by have := (Finset.mem_Icc.mp hh).2; omega⟩)
            change countGe a' h ≤ (2 * c - excessSum b') + tauAB ctx.H (h - 1) 0 at h1; omega
          have hs := Finset.sum_le_sum hper
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : M + 1 - (m + 1) = M - m := by omega
          rw [hcard] at hs; linarith
        have hmid_min : ∑ h ∈ Finset.Icc (m + 1) M, countGe a' h ≤
            min (2 * (M - m) * c) ((M - m) * c + B_hi) + ∑ h ∈ Finset.Icc (m + 1) M, z h := by
          by_cases hle : 2 * (M - m) * c ≤ (M - m) * c + B_hi
          · rw [Nat.min_eq_left hle]; exact hmid_U
          · rw [Nat.min_eq_right (by omega)]; exact hmax_M
        have hsum_2M_W : ∑ h ∈ Finset.Icc 2 M, layerW ctx.F h + (M - 1) * c ≤
            (M - 1) * ctx.Δ + ∑ h ∈ Finset.Icc 2 M, countGe a' h := by
          have hs := Finset.sum_le_sum (fun h hh => hMb h (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hh).1, le_trans (Finset.mem_Icc.mp hh).2 hM_hi⟩))
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
          have hcard : M + 1 - 2 = M - 1 := by omega
          rw [hcard] at hs; exact hs
        have h2M_a' := hsplit_2M (countGe a')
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
      ·
        set S_lo_in := ∑ h ∈ Finset.Icc 2 m, X_in h
        set S_mid_in := ∑ h ∈ Finset.Icc (m + 1) M, X_in h
        set S_lo_H := ∑ h ∈ Finset.Icc 2 m, X_H h
        set S_mid_H := ∑ h ∈ Finset.Icc (m + 1) M, X_H h
        set Z_lo := (∑ h ∈ Finset.Icc 2 m, z h) + z ctx.D
        set Z_mid := ∑ h ∈ Finset.Icc (m + 1) M, z h
        set SumX_M := (∑ h ∈ Finset.Icc 2 M, countGe a h) + countGe a ctx.D
        have hSumXM_eq : SumX_M = (S_lo_in + S_mid_in + X_in ctx.D) + (S_lo_H + S_mid_H + X_H ctx.D) := by
          have h1 : ∑ h ∈ Finset.Icc 2 M, countGe a h =
              (∑ h ∈ Finset.Icc 2 M, X_in h) + ∑ h ∈ Finset.Icc 2 M, X_H h := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun h hh => hsplit h (Finset.mem_Icc.mpr
              ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
          have h2 := hsplit ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          rw [hsplit_2M X_in, hsplit_2M X_H] at h1
          dsimp only [SumX_M]; omega
        have hpack_w : (m + 1) * S_lo_in + (m - 1) * (S_mid_in + X_in ctx.D) ≤
            (m - 1) * (2 * W1 + nK1 + B1 + w.w_star + 1 + c + 0 + w.b_star) := by
          have hanti := antitone_pack_weight_le hD5 X_in hX_anti
          have hsub_mid : S_mid_in + X_in ctx.D ≤ ∑ h ∈ Finset.Icc (m + 1) ctx.D, X_in h := by
            have hu : Finset.Icc (m + 1) ctx.D = insert ctx.D (Finset.Icc (m + 1) (ctx.D - 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
            have hle1 : S_mid_in ≤ ∑ h ∈ Finset.Icc (m + 1) (ctx.D - 1), X_in h :=
              Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hM_hi)
            omega
          have hK1_sum : ∑ K ∈ w.Ks₁, (K.card + bdryDef ctx.G ctx.D K) = 2 * W1 + nK1 + B1 := by
            rw [Finset.sum_add_distrib, hsum_Kcard]
          rw [hK1_sum] at hpack3
          exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsub_mid) _)
            (le_trans hanti (Nat.mul_le_mul_left _ (by omega)))
        have hSmid_a : S_mid_in + S_mid_H ≤ (M - m) * W1 + ((M - m) * c + B_hi + Z_mid) := by
          have h1 : S_mid_in + S_mid_H = ∑ h ∈ Finset.Icc (m + 1) M, countGe a h := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl (fun h hh => (hsplit h (Finset.mem_Icc.mpr
              ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩)).symm)
          have h2 : ∑ h ∈ Finset.Icc (m + 1) M, countGe a h ≤
              (M - m) * W1 + ∑ h ∈ Finset.Icc (m + 1) M, countGe a' h := by
            have hper : ∀ h ∈ Finset.Icc (m + 1) M, countGe a h ≤ W1 + countGe a' h := fun h _ => by
              have := ns_countGe_drop_antitone ha_val.2.2 W1 h
              change countGe a' h = countGe a h - W1 at this; omega
            have hs := Finset.sum_le_sum hper
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
            have hcard : M + 1 - (m + 1) = M - m := by omega
            rw [hcard] at hs; exact hs
          rw [h1]; exact le_trans h2 (Nat.add_le_add_left hmax_M _)
        have hSlo_H_le : S_lo_H ≤ ∑ h ∈ Finset.Icc 2 m, z h :=
          Finset.sum_le_sum (fun h hh => hXHz h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
        have hSmid_H_le : S_mid_H ≤ Z_mid :=
          Finset.sum_le_sum (fun h hh => hXHz h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, by have := (Finset.mem_Icc.mp hh).2; omega⟩))
        have hXHD_le : X_H ctx.D ≤ z ctx.D := hXHz ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
        have hxD_split : X_in ctx.D + X_H ctx.D = W1 - dD := by
          have := (hsplit ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm; dsimp only [dD]; omega
        have hSumXM_bound : (m + 1) * SumX_M + 2 * dD ≤
            (m - 1) * (2 * W1 + nK1 + B1 + w.w_star + 1 + c + 0 + w.b_star) +
            2 * (M - m + 1) * (W1 + 0) +
            2 * ((M - m) * c + B_hi) +
            (m + 1) * (Z_lo + Z_mid) := by
          have hstep1 : (m + 1) * (S_lo_in + S_mid_in + X_in ctx.D) =
              ((m + 1) * S_lo_in + (m - 1) * (S_mid_in + X_in ctx.D)) + 2 * S_mid_in + 2 * X_in ctx.D := by
            zify [show 1 ≤ m by omega]; ring
          have hstep2 : 2 * S_mid_in + (m + 1) * S_mid_H ≤
              2 * ((M - m) * W1) + 2 * ((M - m) * c + B_hi) + (m + 1) * Z_mid := by
            have hA : 2 * S_mid_in + (m + 1) * S_mid_H = 2 * (S_mid_in + S_mid_H) + (m - 1) * S_mid_H := by
              zify [show 1 ≤ m by omega]; ring
            have hB := Nat.mul_le_mul_left 2 hSmid_a
            have hC : (m - 1) * S_mid_H ≤ (m - 1) * Z_mid := Nat.mul_le_mul_left _ hSmid_H_le
            have hD : 2 * Z_mid + (m - 1) * Z_mid = (m + 1) * Z_mid := by zify [show 1 ≤ m by omega]; ring
            linarith
          have hstep3 : 2 * X_in ctx.D + (m + 1) * X_H ctx.D + 2 * dD ≤ 2 * W1 + (m + 1) * z ctx.D := by
            have hA : 2 * X_in ctx.D + (m + 1) * X_H ctx.D = 2 * (X_in ctx.D + X_H ctx.D) + (m - 1) * X_H ctx.D := by
              zify [show 1 ≤ m by omega]; ring
            have hB : (m - 1) * X_H ctx.D ≤ (m + 1) * z ctx.D :=
              le_trans (Nat.mul_le_mul_left _ hXHD_le) (Nat.mul_le_mul_right _ (by omega))
            omega
          have hstep4 : (m + 1) * S_lo_H ≤ (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) :=
            Nat.mul_le_mul_left _ hSlo_H_le
          have hMm : 2 * ((M - m) * W1) + 2 * W1 = 2 * (M - m + 1) * (W1 + 0) := by
            zify [show m ≤ M by omega]; ring
          have hZlo : (m + 1) * (∑ h ∈ Finset.Icc 2 m, z h) + (m + 1) * z ctx.D + (m + 1) * Z_mid =
              (m + 1) * (Z_lo + Z_mid) := by dsimp only [Z_lo]; ring
          have hdist : (m + 1) * SumX_M = (m + 1) * (S_lo_in + S_mid_in + X_in ctx.D) +
              (m + 1) * S_lo_H + (m + 1) * S_mid_H + (m + 1) * X_H ctx.D := by rw [hSumXM_eq]; ring
          omega
        have hSumXM_div : SumX_M ≤ M * W1 + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid := by
          change (m - 1) * (2 * W1 + nK1 + B1 + w.w_star + 1 + c + 0 + w.b_star) +
              2 * (M - m + 1) * (W1 + 0) + 2 * ((M - m) * c + B_hi) ≤
              (m + 1) * (M * (W1 + 0) + (ctx.D - 1) * c + ctx.Bonus) + 2 * dD + m at h_okb
          have hmul : (m + 1) * SumX_M ≤
              (m + 1) * (M * W1 + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid) + m := by
            have hr : (m + 1) * (M * (W1 + 0) + (ctx.D - 1) * c + ctx.Bonus) + (m + 1) * (Z_lo + Z_mid) =
                (m + 1) * (M * W1 + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid) := by ring
            linarith
          have hdiv : SumX_M ≤ ((m + 1) * (M * W1 + (ctx.D - 1) * c + ctx.Bonus + Z_lo + Z_mid) + m) / (m + 1) :=
            (Nat.le_div_iff_mul_le (by omega : 0 < m + 1)).mpr (by rw [mul_comm]; exact hmul)
          rw [Nat.mul_add_div (by omega : 0 < m + 1), Nat.div_eq_of_lt (by omega : m < m + 1), add_zero] at hdiv
          exact hdiv
        have hZ_le : Z_lo + Z_mid ≤ ∑ h ∈ Finset.Icc 2 ctx.D, z h := by
          rw [hsplit_2D_M z, hsplit_2M z]; dsimp only [Z_lo, Z_mid]; omega
        have hsum_2M_W : ∑ h ∈ Finset.Icc 2 M, layerW ctx.F h + (M - 1) * (W1 + c) ≤
            (M - 1) * ctx.Δ + ∑ h ∈ Finset.Icc 2 M, countGe a h := by
          have hs := Finset.sum_le_sum hMb_a_2M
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
        have hWc_add : (M - 1) * (W1 + c) + (ctx.D - 1 - M) * c + (W1 + c) = M * W1 + (ctx.D - 1) * c := by
          have h1 : (M - 1) * (W1 + c) + (W1 + c) = M * W1 + M * c := by
            calc (M - 1) * (W1 + c) + (W1 + c) = ((M - 1) + 1) * (W1 + c) := by ring
              _ = M * (W1 + c) := by rw [Nat.sub_add_cancel (by omega)]
              _ = M * W1 + M * c := by ring
          have h2 : M * c + (ctx.D - 1 - M) * c = (ctx.D - 1) * c := by
            calc M * c + (ctx.D - 1 - M) * c = (M + (ctx.D - 1 - M)) * c := by ring
              _ = (ctx.D - 1) * c := by rw [Nat.add_sub_of_le (by omega)]
          omega
        have hneed := ctx.hneed
        have he_tot := ctx.he_tot
        change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
        change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
        dsimp only [SumX_M, CaseIICtx.Bonus] at hSumXM_div hBonus
        omega
lemma excessSum_eq_sum_countGe_Icc {l : List ℕ} (hl : IsValidSeq l) {D : ℕ} (hD2 : 2 ≤ D)
    (hle : ∀ x ∈ l, x ≤ D) :
    excessSum l = ∑ h ∈ Finset.Icc 2 D, countGe l h := by
  have h1 := list_sum_eq_len_add_excessSum hl
  have h2 := sum_Icc_countGe_eq_sum hl (by omega) hle
  have hu : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hu, Finset.sum_insert (by simp), ns_countGe_one_eq_length hl] at h2
  omega
theorem fitBdry_k0_bothFit_Mb_top_source (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (hWD_le : layerW ctx.F ctx.D ≤ ctx.Δ)
    {x₁ U V : ℕ} (hx₁S : x₁ ∈ ctx.S) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V)
    (hUV : U + V = ctx.D + ctx.k + 1)
    (hAn : x₁ < countGe ctx.n U) (hBm : ctx.d - x₁ < countGe ctx.m V)
    (hEq : layerW ctx.F ctx.D = countGe ctx.n U + countGe ctx.m V - ctx.d - 1)
    (hnot_Ma : 2 ≤ V → ¬ ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' h)
    (hMb : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - w.b'.length) ≤ ctx.Δ + countGe w.a' h) :
    ctx.Goal := by
  have hk0 : ctx.k = 0 := htop.hk0
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hsumΔ := w.hsumΔ
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  have ht_pos : 1 ≤ w.b'.length := isValidSeq_length_pos w.hb'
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
    by_cases hV_ge2 : 2 ≤ V
    · refine fitBdry_k0_bothFit_lp_close w hk0 hfitA hfitB
        (Or.inr (Or.inr (Or.inl ⟨hnot_Ma hV_ge2, U, V, hU1, hV_ge2, by omega, ?_⟩)))
      dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'V hsumΔ hWD_out hKcard ⊢
      omega
    · have hV_eq1 : V = 1 := by omega
      have hU_eqD : U = ctx.D := by omega
      subst hV_eq1; subst hU_eqD
      rw [ns_countGe_one_eq_length w.hb'] at hb'V
      by_cases hxD_pos : 1 ≤ countGe w.a' ctx.D
      · have hMb_full : ∀ h ∈ Finset.Icc 2 ctx.D,
            layerW ctx.F h + (w.w_star + 1 - w.b'.length) ≤ ctx.Δ + countGe w.a' h := fun h hh => by
          by_cases hD : h = ctx.D
          · subst hD
            dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'V hsumΔ hKcard ht_le ⊢
            omega
          · exact hMb h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1,
              by have := (Finset.mem_Icc.mp hh).2; omega⟩)
        exact fitBdry_k0_bothFit_Mb_xD_pos w hfitA hfitB hMb_full hxD_pos
      · have hxD0 : countGe w.a' ctx.D = 0 := by omega
        set a₁ := ctx.n.drop x₁
        set b₁ := ctx.m.drop (ctx.d - x₁)
        have ha₁_ne : a₁ ≠ [] := by
          intro hnil
          have hlen : a₁.length = 0 := by rw [hnil]; simp
          have hcg : countGe ctx.n ctx.D ≤ ctx.n.length := by
            rw [← ns_countGe_one_eq_length ctx.hn]; exact countGe_antitone_val ctx.n (by omega)
          rw [List.length_drop] at hlen; omega
        have hb₁_ne : b₁ ≠ [] := by
          intro hnil
          have hlen : b₁.length = 0 := by rw [hnil]; simp
          have hcg : countGe ctx.m 1 ≤ ctx.m.length := by rw [ns_countGe_one_eq_length ctx.hm]
          rw [List.length_drop] at hlen; omega
        have hmem₁ : (a₁, b₁) ∈ ctx.F := by
          rw [CaseIICtx.F, mem_shiftFam_iff]
          refine ⟨⟨ha₁_ne, hb₁_ne⟩, x₁, hx₁S, 0, Nat.zero_le _, ?_, ?_⟩
          · exact (dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))).symm
          · rw [hk0, Nat.sub_zero]
            exact (dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))).symm
        have ha₁_val : IsValidSeq a₁ := (ctx.hF_val (a₁, b₁) hmem₁).1
        have hb₁_val : IsValidSeq b₁ := (ctx.hF_val (a₁, b₁) hmem₁).2
        have ha₁_cgD : countGe a₁ ctx.D = countGe ctx.n ctx.D - x₁ :=
          ns_countGe_drop_antitone ctx.hn.2.2 x₁ ctx.D
        have hb₁_len : b₁.length = countGe ctx.m 1 - (ctx.d - x₁) := by
          rw [List.length_drop, ns_countGe_one_eq_length ctx.hm]
        have hWD_ab1 : layerW ctx.F ctx.D = countGe a₁ ctx.D + b₁.length - 1 := by omega
        by_cases hb₁_small : b₁.length ≤ w.W₂ + ctx.X.card
        · have hcap := fitBdry_k0_bothFit_Mb_WD_small_cap w hmem₁ ha₁_val hb₁_val hb₁_small
          exact fitBdry_k0_bothFit_Mb_WD_small w hfitB hMb hxD0 (by omega)
        · have hwa_cgD : countGe w.a ctx.D = countGe ctx.n ctx.D - x₀ := by
            rw [ha_eq]; exact ns_countGe_drop_antitone ctx.hn.2.2 x₀ ctx.D
          have hwb_len : w.b.length = countGe ctx.m 1 - (ctx.d - x₀) := by
            rw [hb_eq, List.length_drop, ns_countGe_one_eq_length ctx.hm]
          have hwb'_len : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
          by_cases hxaD1 : 1 ≤ countGe w.a ctx.D
          · have hMb_D_w : layerW ctx.F ctx.D + (w.W₁ + (w.w_star + 1 - w.b'.length)) ≤
                ctx.Δ + countGe w.a ctx.D := by
              dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ hwb'_len hKcard ht_le ⊢
              omega
            exact fitBdry_k0_bothFit_Mb_xD_zero_ab w w.hmem ht_pos hfitB hMb hMb_D_w hxD0 hxaD1
          ·
            have hx₁_lt_x₀ : x₁ < x₀ := by omega
            set δ := x₀ - x₁
            set a₁' := a₁.drop w.W₁
            set b₁' := b₁.drop (w.W₂ + ctx.X.card)
            have hwa_pos : 1 ≤ w.a.length := isValidSeq_length_pos w.ha
            have hwb_pos : 1 ≤ w.b.length := isValidSeq_length_pos w.hb
            have hwa_len : w.a.length = ctx.n.length - x₀ := by rw [ha_eq, List.length_drop]
            have ha₁_len : a₁.length = ctx.n.length - x₁ := List.length_drop ..
            have hwa'_len : w.a'.length = w.a.length - w.W₁ := List.length_drop ..
            have ha₁'_len : a₁'.length = a₁.length - w.W₁ := List.length_drop ..
            have hb₁'_len : b₁'.length = b₁.length - (w.W₂ + ctx.X.card) := List.length_drop ..
            have ha₁'_pos : 1 ≤ a₁'.length := by omega
            have hb₁'_pos : 1 ≤ b₁'.length := by omega
            have ha₁'_val : IsValidSeq a₁' := isValidSeq_drop ha₁_val w.W₁ (by omega)
            have hb₁'_val : IsValidSeq b₁' := isValidSeq_drop hb₁_val (w.W₂ + ctx.X.card) (by omega)
            have hst_w : w.w_star + 2 ≤ w.a'.length + w.b'.length := w.add_two_le_lengths
            have hst₁ : w.w_star + 2 ≤ a₁'.length + b₁'.length := by
              have hn1 := ns_countGe_one_eq_length ctx.hn
              have hm1 := ns_countGe_one_eq_length ctx.hm
              omega
            have hwa'_drop : w.a' = a₁'.drop δ := by
              dsimp only [TrappedWitness.a', a₁', a₁]
              rw [ha_eq, List.drop_drop, List.drop_drop, List.drop_drop]
              have hidx : x₀ + w.W₁ = x₁ + (w.W₁ + δ) := by omega
              rw [hidx]
            have hb₁'_drop : b₁' = w.b'.drop δ := by
              dsimp only [TrappedWitness.b', b₁', b₁]
              rw [hb_eq, List.drop_drop, List.drop_drop, List.drop_drop]
              have hidx : ctx.d - x₁ + (w.W₂ + ctx.X.card) = ctx.d - x₀ + (w.W₂ + ctx.X.card + δ) := by omega
              rw [hidx]
            have hex_a' : excessSum w.a' ≤ excessSum a₁' := by
              have hle_w : ∀ x ∈ w.a', x ≤ ctx.D := fun x hx =>
                (caseII_seq_le_D ctx w.hmem).1 x (List.mem_of_mem_drop hx)
              have hle_1 : ∀ x ∈ a₁', x ≤ ctx.D := fun x hx =>
                (caseII_seq_le_D ctx hmem₁).1 x (List.mem_of_mem_drop hx)
              rw [excessSum_eq_sum_countGe_Icc w.ha' (by omega) hle_w,
                  excessSum_eq_sum_countGe_Icc ha₁'_val (by omega) hle_1]
              refine Finset.sum_le_sum (fun h _ => ?_)
              rw [hwa'_drop, ns_countGe_drop_antitone ha₁'_val.2.2 δ h]; omega
            have hfitB₁ : excessSum b₁' + 2 * b₁'.length ≤ w.K_star.card := by
              have hle_w : ∀ x ∈ w.b', x ≤ ctx.D := fun x hx =>
                (caseII_seq_le_D ctx w.hmem).2 x (List.mem_of_mem_drop hx)
              have hle_1 : ∀ x ∈ b₁', x ≤ ctx.D := fun x hx =>
                (caseII_seq_le_D ctx hmem₁).2 x (List.mem_of_mem_drop hx)
              have hex_le : excessSum b₁' ≤ excessSum w.b' := by
                rw [excessSum_eq_sum_countGe_Icc hb₁'_val (by omega) hle_1,
                    excessSum_eq_sum_countGe_Icc w.hb' (by omega) hle_w]
                refine Finset.sum_le_sum (fun h _ => ?_)
                rw [hb₁'_drop, ns_countGe_drop_antitone w.hb'.2.2 δ h]; omega
              have hlen_le : b₁'.length ≤ w.b'.length := by rw [hb₁'_drop, List.length_drop]; omega
              omega
            by_cases hfitA₁ : excessSum a₁' + 2 * a₁'.length ≤ w.K_star.card
            ·
              have hArr₁ := ctx.hG (a₁, b₁) hmem₁
              have ha₁'_cgD : countGe a₁' ctx.D = countGe a₁ ctx.D - w.W₁ :=
                ns_countGe_drop_antitone ha₁_val.2.2 w.W₁ ctx.D
              have hb₁'_cg1 : countGe b₁' 1 = b₁'.length := ns_countGe_one_eq_length hb₁'_val
              have hUD1 : layerW ctx.F ctx.D + w.w_star + 1 ≤
                  ctx.Δ + countGe a₁' ctx.D + countGe b₁' 1 := by
                rw [hb₁'_cg1]
                dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ ha₁'_cgD hb₁'_len ⊢
                omega
              by_cases hMb₁ : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
                  layerW ctx.F h + (w.w_star + 1 - b₁'.length) ≤ ctx.Δ + countGe a₁' h
              · by_cases hxD1_pos : 1 ≤ countGe a₁' ctx.D
                · have hMb₁_full : ∀ h ∈ Finset.Icc 2 ctx.D,
                      layerW ctx.F h + (w.w_star + 1 - b₁'.length) ≤ ctx.Δ + countGe a₁' h := fun h hh => by
                    by_cases hD : h = ctx.D
                    · subst hD
                      have ht1_le : b₁'.length ≤ w.w_star := by omega
                      omega
                    · exact hMb₁ h (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1,
                        by have := (Finset.mem_Icc.mp hh).2; omega⟩)
                  exact fitBdry_k0_bothFit_Mb_xD_pos_ab w hmem₁ ha₁'_pos hb₁'_pos hfitA₁ hfitB₁ hMb₁_full hxD1_pos
                · have hMb_D₁ : layerW ctx.F ctx.D + (w.W₁ + (w.w_star + 1 - b₁'.length)) ≤
                      ctx.Δ + countGe a₁ ctx.D := by
                    have ht1_le : b₁'.length ≤ w.w_star := by omega
                    dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ hb₁'_len ⊢
                    omega
                  exact fitBdry_k0_bothFit_Mb_xD_zero_ab w hmem₁ hb₁'_pos hfitB₁ hMb₁ hMb_D₁
                    (by change countGe a₁' ctx.D = 0; omega) (by omega)
              · exact fitBdry_k0_bothFit_lp_close_ab w hk0 hmem₁ ha₁'_pos hb₁'_pos hfitA₁ hfitB₁ hst₁
                  (uD := ctx.D) (vD := 1) (by omega) le_rfl (by omega) hUD1
                  (Or.inr ⟨by omega, hMb₁⟩)
            ·
              have hArr₁ := ctx.hG (a₁, b₁) hmem₁
              have hpeel := peelDrop_M1_red_tight (D := ctx.D) ha₁_val hb₁_val hArr₁ w.hK w.hKs₁
                (X := ctx.X) (by dsimp only [TrappedWitness.W₂] at hb₁_small; omega)
                (by change w.K_star.card < 2 * a₁'.length + excessSum a₁'; omega)
              dsimp only at hpeel
              change 2 * a₁'.length + excessSum a₁' + 2 * (b₁'.length - 1) +
                (∑ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H (h - 1) 0) ≤
                w.K_star.card + 2 * ctx.H.edgeSet.ncard at hpeel
              have hlen_sum_eq : a₁'.length + b₁'.length = w.a'.length + w.b'.length := by
                have hx₀d := ctx.hS x₀ hx₀S
                have hx₁d := ctx.hS x₁ hx₁S
                have hn1 := ns_countGe_one_eq_length ctx.hn
                have hm1 := ns_countGe_one_eq_length ctx.hm
                omega
              have hW1_w := fitBdry_k0_W1_le w hk0
              have hmid_2W : 2 * (∑ h ∈ Finset.Icc 2 (ctx.D - 1), layerW ctx.F h) ≤
                  2 * (ctx.D - 2) * ctx.Δ + (∑ h ∈ Finset.Icc 2 (ctx.D - 1), countGe w.a' h) +
                  ∑ h ∈ Finset.Icc 2 (ctx.D - 1), tauAB ctx.H (h - 1) 0 := by
                have hper : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
                    2 * layerW ctx.F h ≤ 2 * ctx.Δ + countGe w.a' h + tauAB ctx.H (h - 1) 0 := fun h hh => by
                  have h1 := hMb h hh
                  have h2 := fitBdry_U_bound_a'_ab w w.hmem ht_pos hfitB (Finset.mem_Icc.mp hh).1
                  change countGe w.a' h ≤ (2 * (w.w_star + 1 - w.b'.length) - excessSum w.b') +
                    tauAB ctx.H (h - 1) 0 at h2
                  omega
                have hs := Finset.sum_le_sum hper
                rw [← Finset.mul_sum] at hs
                simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc] at hs
                have hcard : ctx.D - 1 + 1 - 2 = ctx.D - 2 := by omega
                rw [hcard] at hs; linarith
              have hcg_sum_eq : ∑ h ∈ Finset.Icc 2 (ctx.D - 1), countGe w.a' h = excessSum w.a' := by
                have hle_w : ∀ x ∈ w.a', x ≤ ctx.D := fun x hx =>
                  (caseII_seq_le_D ctx w.hmem).1 x (List.mem_of_mem_drop hx)
                rw [excessSum_eq_sum_countGe_Icc w.ha' (by omega) hle_w]
                have hu : Finset.Icc 2 ctx.D = insert ctx.D (Finset.Icc 2 (ctx.D - 1)) := by
                  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hu, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hxD0, zero_add]
              have htau_le : ∑ h ∈ Finset.Icc 2 (ctx.D - 1), tauAB ctx.H (h - 1) 0 ≤
                  ∑ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H (h - 1) 0 :=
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
              have htot2 : 2 * (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) ≤
                  2 * (ctx.D * ctx.Δ) + 1 + 2 * ctx.H.edgeSet.ncard := by omega
              have htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤
                  ctx.D * ctx.Δ + ctx.H.edgeSet.ncard := by omega
              have hneed := ctx.hneed
              have he_tot := ctx.he_tot
              change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
              change ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard at he_tot
              omega
theorem fitBdry_k0_bothFit_Mb_close_pub (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hfitB : excessSum w.b' + 2 * w.b'.length ≤ w.K_star.card)
    (hWD1 : 1 ≤ layerW ctx.F ctx.D) (hWD_le : layerW ctx.F ctx.D ≤ ctx.Δ)
    (hnot_Ma : ¬ ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - w.a'.length) ≤ ctx.Δ + countGe w.b' h)
    (hMb : ∀ h ∈ Finset.Icc 2 (ctx.D - 1),
      layerW ctx.F h + (w.w_star + 1 - w.b'.length) ≤ ctx.Δ + countGe w.a' h) :
    ctx.Goal := by
  obtain ⟨x, hx, U, V, hu, hv, huv, hn, hm, hw⟩ :=
    layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS (by have := ctx.hD5; omega : 1 ≤ ctx.D) hWD1
  exact fitBdry_k0_bothFit_Mb_top_source ctx htop w hfitA hfitB hWD_le hx hu hv huv hn hm hw
    (fun _ => hnot_Ma) hMb
end Erdos561
end Mod143
section Mod144
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma hasABColoring_11_of_bipartite_deg2 {N : ℕ} (H : SimpleGraph (Fin N))
    (hdeg : ∀ v : Fin N, H.degree v ≤ 2)
    (A : Finset (Fin N)) (hbip : ∀ x y, H.Adj x y → (x ∈ A ↔ y ∉ A)) :
    HasABColoring H 1 1 := by
  obtain ⟨o, balance⟩ := exists_balanced_orientation H
  let R : SimpleGraph (Fin N) := {
    Adj := fun v w => (v ∈ A ∧ o.dir v w = true) ∨ (w ∈ A ∧ o.dir w v = true)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun v h => by simp [o.loopless] at h⟩
  }
  have sub : R ≤ H := fun v w h => (o.covers v w).2 (h.imp And.right And.right)
  have out (F : SimpleGraph (Fin N)) [DecidableRel F.Adj] (v : Fin N) (h : ∀ w, F.Adj v w → o.dir v w = true) :
      F.degree v ≤ 1 := by
    have le : F.degree v ≤ o.outDeg v := by
      rw [← F.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h w ((mem_neighborFinset ..).mp hw)⟩
    have := balance v; have := o.outDeg_add_inDeg v; have := hdeg v; omega
  have inc (F : SimpleGraph (Fin N)) [DecidableRel F.Adj] (v : Fin N) (h : ∀ w, F.Adj v w → o.dir w v = true) :
      F.degree v ≤ 1 := by
    have le : F.degree v ≤ o.inDeg v := by
      rw [← F.card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h w ((mem_neighborFinset ..).mp hw)⟩
    have := balance v; have := o.outDeg_add_inDeg v; have := hdeg v; omega
  refine ⟨R, sub, fun v => ?_, fun v => ?_⟩
  · by_cases hv : v ∈ A
    · apply out R v
      intro w h
      have hw := (hbip v w (sub h)).mp hv
      exact (h.resolve_right fun h' => hw h'.1).2
    · exact inc R v fun w h => (h.resolve_left fun h' => hv h'.1).2
  · by_cases hv : v ∈ A
    · exact inc (H \ R) v fun w h => ((o.covers v w).mp h.1).resolve_left fun d => h.2 (Or.inl ⟨hv, d⟩)
    · apply out (H \ R) v
      intro w h
      have hw : w ∈ A := by_contra fun hn => hv ((hbip v w h.1).mpr hn)
      exact ((o.covers v w).mp h.1).resolve_right fun d => h.2 (Or.inr ⟨hw, d⟩)
lemma peel_deg2_indep_tau11 {N : ℕ} (H : SimpleGraph (Fin N))
    (hdeg2 : ∀ v : Fin N, H.degree v ≤ 2) :
    ∃ Z₂ : Finset (Fin N),
      (∀ v, (deleteVertsEdges H Z₂).degree v ≤ 1) ∧
      (∀ u ∈ Z₂, H.degree u = 2) ∧
      (∀ u ∈ Z₂, ∀ v ∈ Z₂, ¬ H.Adj u v) ∧
      (deleteVertsEdges H Z₂).edgeSet.ncard + 2 * Z₂.card = H.edgeSet.ncard ∧
      tauAB H 1 1 ≤ (deleteVertsEdges H Z₂).edgeSet.ncard := by
  suffices hmain : ∀ m : ℕ, ∀ (G : SimpleGraph (Fin N)), G.edgeSet.ncard = m →
      (∀ v, G.degree v ≤ 2) →
      ∃ Z₂ : Finset (Fin N),
        (∀ v, (deleteVertsEdges G Z₂).degree v ≤ 1) ∧
        (∀ u ∈ Z₂, G.degree u = 2) ∧
        (∀ u ∈ Z₂, ∀ v ∈ Z₂, ¬ G.Adj u v) ∧
        (deleteVertsEdges G Z₂).edgeSet.ncard + 2 * Z₂.card = G.edgeSet.ncard by
    obtain ⟨Z₂, hdeg1, hZ2_deg, hindep, heq⟩ := hmain H.edgeSet.ncard H rfl hdeg2
    refine ⟨Z₂, hdeg1, hZ2_deg, hindep, heq, ?_⟩
    set H₀ := deleteVertsEdges H Z₂
    have hex_mem : ∀ e : Sym2 (Fin N), ∃ x : Fin N, x ∈ e := fun e => by
      induction e using Sym2.ind with | _ x y => exact ⟨x, Sym2.mem_mk_left x y⟩
    let pick : Sym2 (Fin N) → Fin N := fun e => (hex_mem e).choose
    let S₀ : Finset (Fin N) := H₀.edgeFinset.image pick
    have hS₀_card : S₀.card ≤ H₀.edgeSet.ncard := by
      rw [← edgeFinset_card_eq_ncard_fbm]; exact Finset.card_image_le
    have hS₀_cov : ∀ a b, H₀.Adj a b → a ∈ S₀ ∨ b ∈ S₀ := fun a b hab => by
      have hmem : s(a, b) ∈ H₀.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
      have hp_mem : pick s(a, b) ∈ S₀ := Finset.mem_image_of_mem pick hmem
      have hp_in : pick s(a, b) ∈ s(a, b) := (hex_mem s(a, b)).choose_spec
      rcases Sym2.mem_iff.mp hp_in with h1 | h2
      · left; exact h1 ▸ hp_mem
      · right; exact h2 ▸ hp_mem
    let H' := deleteVertsEdges H S₀
    have hH'_deg : ∀ v, H'.degree v ≤ 2 := fun v =>
      le_trans (deleteVertsEdges_degree_le H S₀ v) (hdeg2 v)
    have hH'_bip : ∀ x y, H'.Adj x y → (x ∈ Z₂ ↔ y ∉ Z₂) := fun x y ⟨hH, hxS, hyS⟩ => by
      constructor
      · intro hxZ hyZ; exact hindep x hxZ y hyZ hH
      · intro hyZ; by_contra hxZ
        have h0 : H₀.Adj x y := ⟨hH, hxZ, hyZ⟩
        rcases hS₀_cov x y h0 with h1 | h2
        · exact hxS h1
        · exact hyS h2
    have hcol : HasABColoring H' 1 1 := hasABColoring_11_of_bipartite_deg2 H' hH'_deg Z₂ hH'_bip
    exact le_trans (tauAB_le_of_coloring hcol) hS₀_card
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro G hm hGdeg
    by_cases hall1 : ∀ v, G.degree v ≤ 1
    · refine ⟨∅, ?_, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
      · intro v; exact le_trans (deleteVertsEdges_degree_le G ∅ v) (hall1 v)
      · simp [deleteVertsEdges_empty]
    · push Not at hall1
      obtain ⟨v₀, hv₀_gt⟩ := hall1
      have hv₀_deg : G.degree v₀ = 2 := by have := hGdeg v₀; omega
      let G₁ := deleteVertexEdges G v₀
      have he_eq : G.edgeSet.ncard = G.degree v₀ + G₁.edgeSet.ncard :=
        edgeSet_ncard_eq_degree_add_deleteVertexEdges G v₀
      have hG₁_deg : ∀ v, G₁.degree v ≤ 2 := fun v =>
        le_trans (SimpleGraph.degree_le_of_le (deleteVertexEdges_le G v₀)) (hGdeg v)
      obtain ⟨Z', hZ'deg, hZ'_deg2, hZ'_indep, hZ'_eq⟩ :=
        ih G₁.edgeSet.ncard (by omega) G₁ rfl hG₁_deg
      have hv₀_notZ' : v₀ ∉ Z' := fun hmem => by
        have h2 := hZ'_deg2 v₀ hmem
        have h0 : G₁.degree v₀ = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
          ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
          intro h; exact h.2.1 rfl
        omega
      have hno_adj_v₀ : ∀ u ∈ Z', ¬ G.Adj v₀ u := fun u hu hadj => by
        have h2 := hZ'_deg2 u hu
        have hsub : G₁.neighborFinset u ⊆ (G.neighborFinset u).erase v₀ := by
          intro w hw
          have h1 := (SimpleGraph.mem_neighborFinset ..).mp hw
          exact Finset.mem_erase.mpr ⟨h1.2.2, (SimpleGraph.mem_neighborFinset ..).mpr h1.1⟩
        have hc := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree,
          Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset ..).mpr hadj.symm),
          SimpleGraph.card_neighborFinset_eq_degree] at hc
        have := hGdeg u; omega
      have hdel_eq : deleteVertsEdges G (insert v₀ Z') = deleteVertsEdges G₁ Z' := by
        ext a b; simp only [deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, G₁]; tauto
      refine ⟨insert v₀ Z', ?_, ?_, ?_, ?_⟩
      · intro v; rw [hdel_eq]; exact hZ'deg v
      · intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact hv₀_deg
        · have h2 := hZ'_deg2 u hu'
          have hle : G₁.degree u ≤ G.degree u := SimpleGraph.degree_le_of_le (deleteVertexEdges_le G v₀)
          have hG2 := hGdeg u; omega
      · intro u hu w hw hadj
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact G.loopless.irrefl w hadj
          · exact hno_adj_v₀ w hw' hadj
        · rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact hno_adj_v₀ u hu' hadj.symm
          · exact hZ'_indep u hu' w hw' ⟨hadj, fun h => hv₀_notZ' (h ▸ hu'), fun h => hv₀_notZ' (h ▸ hw')⟩
      · rw [hdel_eq, Finset.card_insert_of_notMem hv₀_notZ']; omega
lemma fitBdry_tau11_S11_red {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hx2 : 1 ≤ countGe w.a' 2) (hx2_le : countGe w.a' 2 ≤ w.K_star.card) :
    countGe w.a' 2 ≤ tauAB ctx.H 1 1 ∨
    3 * countGe w.b' 2 ≤
      (2 * w.w_star + 1 - (countGe w.a' 2 - 1 - tauAB ctx.H 1 1)) +
      (w.b_star - (countGe w.a' 2 - 1 - tauAB ctx.H 1 1)) := by
  by_cases hge : countGe w.a' 2 ≤ tauAB ctx.H 1 1
  · exact Or.inl hge
  right
  have hlt : tauAB ctx.H 1 1 < countGe w.a' 2 := by omega
  have hKcard := w.hK_card
  obtain ⟨S₁₁, hS11_col, hS11_card⟩ := exists_min_tauAB ctx.H 1 1
  obtain ⟨R₀, hR0_le, hR0_deg, hB0_deg⟩ := hS11_col
  set H₁ := deleteVertsEdges ctx.H S₁₁
  set B₀ := H₁ \ R₀
  set t₀ := countGe w.a' 2 - 1 - S₁₁.card
  have ht0_le : t₀ ≤ w.K_star.card := by dsimp only [t₀]; omega
  set d_ext : Fin ctx.N → ℕ := fun u => (delIntEdgesList ctx.G ctx.Ks).degree u
  have hne_pow : (w.K_star.powersetCard t₀).Nonempty := by
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq ht0_le
    exact ⟨T, Finset.mem_powersetCard.mpr ⟨hTsub, hTcard⟩⟩
  obtain ⟨T₀, hT0_mem, hT0_max⟩ := Finset.exists_max_image (w.K_star.powersetCard t₀)
    (fun T => ∑ u ∈ T, d_ext u) hne_pow
  rcases Finset.mem_powersetCard.mp hT0_mem with ⟨hT0_sub, hT0_card⟩
  have hrem_deg : ∑ u ∈ w.K_star \ T₀, d_ext u ≤ w.b_star - t₀ := by
    have hsplit : (∑ u ∈ T₀, d_ext u) + (∑ u ∈ w.K_star \ T₀, d_ext u) = ∑ u ∈ w.K_star, d_ext u := by
      rw [add_comm]; exact Finset.sum_sdiff hT0_sub
    have htot : ∑ u ∈ w.K_star, d_ext u ≤ w.b_star := w.hbstar_deg
    by_cases hall1 : ∀ u ∈ T₀, 1 ≤ d_ext u
    · have hsum_ge : t₀ ≤ ∑ u ∈ T₀, d_ext u := by
        calc t₀ = ∑ _u ∈ T₀, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hT0_card]
          _ ≤ ∑ u ∈ T₀, d_ext u := Finset.sum_le_sum hall1
      omega
    · push Not at hall1
      obtain ⟨u₀, hu₀T, hu₀0⟩ := hall1
      have hrem0 : ∀ v ∈ w.K_star \ T₀, d_ext v = 0 := fun v hv => by
        by_contra hne
        rcases Finset.mem_sdiff.mp hv with ⟨hvK, hvnotT⟩
        let T' := insert v (T₀.erase u₀)
        have hT'_sub : T' ⊆ w.K_star := Finset.insert_subset hvK
          (Finset.Subset.trans (Finset.erase_subset ..) hT0_sub)
        have hvnot_er : v ∉ T₀.erase u₀ := fun h => hvnotT (Finset.mem_of_mem_erase h)
        have hT'_card : T'.card = t₀ := by
          have hT0_pos : 1 ≤ T₀.card := Finset.card_pos.mpr ⟨u₀, hu₀T⟩
          rw [Finset.card_insert_of_notMem hvnot_er, Finset.card_erase_of_mem hu₀T, hT0_card]; omega
        have hmax := hT0_max T' (Finset.mem_powersetCard.mpr ⟨hT'_sub, hT'_card⟩)
        have hs1 : ∑ u ∈ T', d_ext u = d_ext v + ∑ u ∈ T₀.erase u₀, d_ext u :=
          Finset.sum_insert hvnot_er
        have hs2 : d_ext u₀ + ∑ u ∈ T₀.erase u₀, d_ext u = ∑ u ∈ T₀, d_ext u :=
          Finset.add_sum_erase T₀ d_ext hu₀T
        omega
      rw [Finset.sum_eq_zero hrem0]; exact Nat.zero_le _
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧
      ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ R₀.Adj u v ∨
       (ctx.H.Adj u v ∧ (u ∈ S₁₁ ∨ v ∈ S₁₁)) ∨
       (u ∈ w.K_star ∧ v ∈ w.K_star ∧ (u ∈ T₀ ∨ v ∈ T₀)))
    symm := ⟨fun _ _ ⟨hG, h⟩ => ⟨hG.symm, by
      rcases h with ⟨K, hK, hu, hv⟩ | hR | ⟨hH, hS⟩ | ⟨hu, hv, hT⟩
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inl hR.symm)
      · exact Or.inr (Or.inr (Or.inl ⟨hH.symm, hS.symm⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hv, hu, hT.symm⟩))⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoRed : ¬ Nonempty ((starForestL w.a).Copy R) := by
    rintro ⟨cR⟩
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], R.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) ∧
        ∃ K ∈ w.Ks₁, cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K)
    let J_ST := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ S₁₁ ∪ T₀)
    have hJK_le : J_K.card ≤ w.W₁ := by
      let subR : SimpleGraph (Fin ctx.N) := {
        Adj := fun u v => R.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
        loopless := ⟨fun x h => R.loopless.irrefl x h.1⟩
      }
      have hle := star_absorb_le_half_sum (R_K := subR) cR (fun _ _ h => h.2)
      refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
      simpa [J_K, subR] using hi
    have hJST_le : J_ST.card ≤ S₁₁.card + t₀ :=
      le_trans (stars_touching_le_card cR (S₁₁ ∪ T₀)) (by
        have := Finset.card_union_le S₁₁ T₀; omega)
    have hsub : Finset.univ.filter (fun i : Fin w.a.length => 2 ≤ w.a[i]) ⊆ J_K ∪ J_ST := by
      intro i hi
      by_contra hn
      have hnK : i ∉ J_K := fun h => hn (Finset.mem_union_left _ h)
      have hnST : i ∉ J_ST := fun h => hn (Finset.mem_union_right _ h)
      have hge2 : 2 ≤ w.a[i] := (Finset.mem_filter.mp hi).2
      let l0 : Fin w.a[i] := ⟨0, by omega⟩
      let l1 : Fin w.a[i] := ⟨1, by omega⟩
      have hR0_of : ∀ l : Fin w.a[i], R₀.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l => by
        have hadj := cR.toHom.map_rel
          (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | hR0 | ⟨_, hS⟩ | ⟨_, _, hT⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hadj, K, hK, h0, hl⟩) hnK
        · exact hR0
        · rcases hS with h0 | hl
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_left _ h0⟩) hnST
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_left _ hl⟩) hnST
        · rcases hT with h0 | hl
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, Finset.mem_union_right _ h0⟩) hnST
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, Finset.mem_union_right _ hl⟩) hnST
      have hsub_n : ({cR ⟨i, l0.succ⟩, cR ⟨i, l1.succ⟩} : Finset (Fin ctx.N)) ⊆
          R₀.neighborFinset (cR ⟨i, 0⟩) := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (SimpleGraph.mem_neighborFinset ..).mpr (hR0_of l0)
        · rw [Finset.mem_singleton.mp hx']; exact (SimpleGraph.mem_neighborFinset ..).mpr (hR0_of l1)
      have hne01 : cR ⟨i, l0.succ⟩ ≠ cR ⟨i, l1.succ⟩ := fun heq => by
        have h1 := eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2
        exact absurd (Fin.ext_iff.mp h1) (by simp [l0, l1])
      have hc2 := Finset.card_le_card hsub_n
      rw [Finset.card_pair hne01, SimpleGraph.card_neighborFinset_eq_degree] at hc2
      have := hR0_deg (cR ⟨i, 0⟩); omega
    have hcg_le : countGe w.a 2 ≤ w.W₁ + S₁₁.card + t₀ := by
      rw [countGe_eq_card_fin]
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le ..) (by omega))
    have hdrop : countGe w.a' 2 = countGe w.a 2 - w.W₁ := ns_countGe_drop_antitone w.ha.2.2 w.W₁ 2
    dsimp only [t₀] at hcg_le; omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoRed
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ ctx.X)
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ Ks₂, ∃ l : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K)
  set J_rem := Finset.univ \ (J_X ∪ J_K2)
  have hJX : J_X.card ≤ ctx.X.card := stars_touching_le_card cB ctx.X
  have hJK2 : J_K2.card ≤ w.W₂ := by
    let subB : SimpleGraph (Fin ctx.N) := {
      Adj := fun u v => ctx.G.Adj u v ∧ ∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
    }
    have hle := star_absorb_le_half_sum (R_K := subB) cB (fun _ _ h => h.2)
    refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
    simp only [J_K2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨K, hK, l, h0, hl⟩
    have hadj : ctx.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
      (cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)).1
    exact ⟨l, hadj, K, hK, h0, hl⟩
  set J₂ := J_rem.filter (fun i => 2 ≤ w.b[i])
  have hy2_le : countGe w.b' 2 ≤ J₂.card := by
    have hdrop : countGe w.b' 2 = countGe w.b 2 - (w.W₂ + ctx.X.card) :=
      ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) 2
    have hsub : Finset.univ.filter (fun i : Fin w.b.length => 2 ≤ w.b[i]) ⊆ J₂ ∪ (J_X ∪ J_K2) := by
      intro i hi; by_cases h : i ∈ J_X ∪ J_K2
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩,
          (Finset.mem_filter.mp hi).2⟩)
    have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
    have hcu := Finset.card_union_le J_X J_K2
    rw [← countGe_eq_card_fin] at hc; omega
  have hB_edge : ∀ i ∈ J₂, ∀ l : Fin w.b[i],
      (cB ⟨i, 0⟩ ∈ w.K_star \ T₀ ∧ cB ⟨i, l.succ⟩ ∈ w.K_star \ T₀) ∨
      B₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
    intro i hi l
    have hi_rem : i ∈ J_rem := (Finset.mem_filter.mp hi).1
    have hnX : i ∉ J_X := fun h => (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_left _ h)
    have hnK2 : i ∉ J_K2 := fun h => (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_right _ h)
    have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
    have hG : ctx.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := hadj.1
    have hnotR : ¬ R.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := hadj.2
    have h0X : cB ⟨i, 0⟩ ∉ ctx.X := fun h => hnX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩)
    have hlX : cB ⟨i, l.succ⟩ ∉ ctx.X := fun h => hnX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)
    by_cases hKint : ∃ K ∈ ctx.Ks, cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K
    · obtain ⟨K, hKm, h0K, hlK⟩ := hKint
      by_cases hKe : K = w.K_star
      · subst hKe
        left
        refine ⟨Finset.mem_sdiff.mpr ⟨h0K, fun hT => hnotR ⟨hG, Or.inr (Or.inr (Or.inr ⟨h0K, hlK, Or.inl hT⟩))⟩⟩,
                Finset.mem_sdiff.mpr ⟨hlK, fun hT => hnotR ⟨hG, Or.inr (Or.inr (Or.inr ⟨h0K, hlK, Or.inr hT⟩))⟩⟩⟩
      · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star :=
          Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
        by_cases h1 : K ∈ w.Ks₁
        · exact absurd ⟨hG, Or.inl ⟨K, h1, h0K, hlK⟩⟩ hnotR
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, l, h0K, hlK⟩) hnK2
    · right
      have hH : ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) :=
        ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hG, fun K hKm h => hKint ⟨K, hKm, h⟩⟩, h0X, hlX⟩
      have h0S : cB ⟨i, 0⟩ ∉ S₁₁ := fun h => hnotR ⟨hG, Or.inr (Or.inr (Or.inl ⟨hH, Or.inl h⟩))⟩
      have hlS : cB ⟨i, l.succ⟩ ∉ S₁₁ := fun h => hnotR ⟨hG, Or.inr (Or.inr (Or.inl ⟨hH, Or.inr h⟩))⟩
      have hnotR0 : ¬ R₀.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := fun h => hnotR ⟨hG, Or.inr (Or.inl h)⟩
      exact ⟨⟨hH, h0S, hlS⟩, hnotR0⟩
  set K_rem := w.K_star \ T₀
  let V_of : ∀ i ∈ J₂, Finset (Fin ctx.N) := fun i hi =>
    let hge2 : 2 ≤ w.b[i] := (Finset.mem_filter.mp hi).2
    {cB ⟨i, 0⟩, cB ⟨i, ⟨1, by omega⟩⟩, cB ⟨i, ⟨2, by omega⟩⟩}
  have hper_i : ∀ i (hi : i ∈ J₂),
      3 ≤ (V_of i hi ∩ K_rem).card + ∑ u ∈ V_of i hi ∩ K_rem, d_ext u := by
    intro i hi
    have hge2 : 2 ≤ w.b[i] := (Finset.mem_filter.mp hi).2
    let l0 : Fin w.b[i] := ⟨0, by omega⟩
    let l1 : Fin w.b[i] := ⟨1, by omega⟩
    let v0 := cB ⟨i, 0⟩
    let v1 := cB ⟨i, l0.succ⟩
    let v2 := cB ⟨i, l1.succ⟩
    have hV_eq : V_of i hi = {v0, v1, v2} := rfl
    have hne01 : v0 ≠ v1 := fun h => by
      have h1 := eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2; exact absurd (Fin.ext_iff.mp h1) (by simp [l0])
    have hne02 : v0 ≠ v2 := fun h => by
      have h1 := eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2; exact absurd (Fin.ext_iff.mp h1) (by simp [l1])
    have hne12 : v1 ≠ v2 := fun h => by
      have h1 := eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2; exact absurd (Fin.ext_iff.mp h1) (by simp [l0, l1])
    have he0 := hB_edge i hi l0
    have he1 := hB_edge i hi l1
    rcases he0 with ⟨h0K, h1K⟩ | hB0
    · rcases he1 with ⟨_, h2K⟩ | hB1
      · have hsub : ({v0, v1, v2} : Finset (Fin ctx.N)) ⊆ V_of i hi ∩ K_rem := by
          intro x hx; rw [hV_eq]; refine Finset.mem_inter.mpr ⟨hx, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12] at hc
        omega
      · have hsub : ({v0, v1} : Finset (Fin ctx.N)) ⊆ V_of i hi ∩ K_rem := by
          intro x hx; rw [hV_eq]; refine Finset.mem_inter.mpr ⟨?_, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne01] at hc
        have hd0 : 1 ≤ d_ext v0 := by
          have hdel : (delIntEdgesList ctx.G ctx.Ks).Adj v0 v2 := (deleteVertsEdges_le _ _) hB1.1.1
          dsimp only [d_ext]; rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v2, (SimpleGraph.mem_neighborFinset ..).mpr hdel⟩
        have hv0_in : v0 ∈ V_of i hi ∩ K_rem := hsub (Finset.mem_insert_self ..)
        have hsum_ge : d_ext v0 ≤ ∑ u ∈ V_of i hi ∩ K_rem, d_ext u :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv0_in
        omega
    · rcases he1 with ⟨h0K, h2K⟩ | hB1
      · have hsub : ({v0, v2} : Finset (Fin ctx.N)) ⊆ V_of i hi ∩ K_rem := by
          intro x hx; rw [hV_eq]; refine Finset.mem_inter.mpr ⟨?_, ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne02] at hc
        have hd0 : 1 ≤ d_ext v0 := by
          have hdel : (delIntEdgesList ctx.G ctx.Ks).Adj v0 v1 := (deleteVertsEdges_le _ _) hB0.1.1
          dsimp only [d_ext]; rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v1, (SimpleGraph.mem_neighborFinset ..).mpr hdel⟩
        have hv0_in : v0 ∈ V_of i hi ∩ K_rem := hsub (Finset.mem_insert_self ..)
        have hsum_ge : d_ext v0 ≤ ∑ u ∈ V_of i hi ∩ K_rem, d_ext u :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv0_in
        omega
      · exfalso
        have hsub : ({v1, v2} : Finset (Fin ctx.N)) ⊆ B₀.neighborFinset v0 := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact (SimpleGraph.mem_neighborFinset ..).mpr hB0
          · rw [Finset.mem_singleton.mp hx']; exact (SimpleGraph.mem_neighborFinset ..).mpr hB1
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hne12, SimpleGraph.card_neighborFinset_eq_degree] at hc
        have := hB0_deg v0; omega
  let S_i : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    if hi : i ∈ J₂ then V_of i hi ∩ K_rem else ∅
  have hdisj : Set.PairwiseDisjoint (J₂ : Set (Fin w.b.length)) S_i := by
    intro i hi j hj hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    have hi' : i ∈ J₂ := hi
    have hj' : j ∈ J₂ := hj
    have hxi1 : x ∈ V_of i hi' := (Finset.mem_inter.mp (by simpa [S_i, hi'] using hxi)).1
    have hxj1 : x ∈ V_of j hj' := (Finset.mem_inter.mp (by simpa [S_i, hj'] using hxj)).1
    simp only [V_of, Finset.mem_insert, Finset.mem_singleton] at hxi1 hxj1
    rcases hxi1 with rfl | rfl | rfl <;> rcases hxj1 with h | h | h <;>
      exact hne (Sigma.ext_iff.mp (cB.injective h)).1
  have hbi_sub : J₂.biUnion S_i ⊆ K_rem := by
    intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
    simp only [S_i, dif_pos hi, Finset.mem_inter] at hxi; exact hxi.2
  have hcard_sum : ∑ i ∈ J₂, (S_i i).card ≤ K_rem.card := by
    rw [← Finset.card_biUnion hdisj]; exact Finset.card_le_card hbi_sub
  have hdeg_sum : ∑ i ∈ J₂, ∑ u ∈ S_i i, d_ext u ≤ ∑ u ∈ K_rem, d_ext u := by
    rw [← Finset.sum_biUnion hdisj]; exact Finset.sum_le_sum_of_subset hbi_sub
  have h3J2 : 3 * J₂.card ≤ K_rem.card + ∑ u ∈ K_rem, d_ext u := by
    calc 3 * J₂.card = ∑ _i ∈ J₂, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ J₂, ((S_i i).card + ∑ u ∈ S_i i, d_ext u) :=
          Finset.sum_le_sum (fun i hi => by simp only [S_i, dif_pos hi]; exact hper_i i hi)
      _ = (∑ i ∈ J₂, (S_i i).card) + ∑ i ∈ J₂, ∑ u ∈ S_i i, d_ext u := Finset.sum_add_distrib
      _ ≤ K_rem.card + ∑ u ∈ K_rem, d_ext u := Nat.add_le_add hcard_sum hdeg_sum
  have hKrem_card : K_rem.card = 2 * w.w_star + 1 - t₀ := by
    have h1 := Finset.card_sdiff_add_card_eq_card hT0_sub
    change K_rem.card + T₀.card = w.K_star.card at h1
    rw [hT0_card, hKcard] at h1; omega
  rw [← hS11_card]
  dsimp only [t₀] at hKrem_card hrem_deg
  omega
private lemma hasABColoring_11_of_deg2_reach_deg1 {N : ℕ} (G : SimpleGraph (Fin N))
    (hdeg2 : ∀ v, G.degree v ≤ 2)
    (hreach1 : ∀ v, 1 ≤ G.degree v → ∃ u, G.Reachable v u ∧ G.degree u = 1) :
    HasABColoring G 1 1 := by
  have acyclic : G.IsAcyclic := by
    intro v p hp
    have full {x} (hx : x ∈ p.support) : p.toSubgraph.neighborSet x = G.neighborSet x := by
      apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
      rw [hp.ncard_neighborSet_toSubgraph_eq_two hx, Set.ncard_eq_toFinset_card']
      exact hdeg2 x
    have deg {x} (hx : x ∈ p.support) : G.degree x = 2 := by
      have card := hp.ncard_neighborSet_toSubgraph_eq_two hx
      rw [full hx, Set.ncard_eq_toFinset_card'] at card
      exact card
    have hv := p.start_mem_support
    obtain ⟨u, reaches, one⟩ := hreach1 v (by rw [deg hv]; decide)
    have hu : u ∈ p.support := by
      have chain := (G.reachable_iff_reflTransGen v u).mp reaches
      clear reaches one
      induction chain with
      | refl => exact hv
      | tail _ edge mem =>
        have adj : p.toSubgraph.Adj _ _ := (full mem).symm ▸ (show _ ∈ G.neighborSet _ from edge)
        exact p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert adj.symm)
    exact (by omega : G.degree u ≠ 2) (deg hu)
  let color := acyclic.coloringTwo
  apply hasABColoring_11_of_bipartite_deg2 G hdeg2 (Finset.univ.filter (fun v => color v = 0))
  intro v w edge
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have := color.valid edge
  omega
lemma deg2_two_tau11_le_Z2_add_Etri {N : ℕ} (H : SimpleGraph (Fin N))
    (hdeg2 : ∀ v : Fin N, H.degree v ≤ 2)
    (Z₂ : Finset (Fin N))
    (hH₀_deg : ∀ v : Fin N, (deleteVertsEdges H Z₂).degree v ≤ 1)
    (hindep : ∀ u ∈ Z₂, ∀ v ∈ Z₂, ¬ H.Adj u v) :
    let E_tri := (deleteVertsEdges H Z₂).edgeFinset.filter (fun e => ∃ v ∈ Z₂, ∀ u ∈ e, H.Adj v u)
    2 * tauAB H 1 1 ≤ Z₂.card + E_tri.card := by
  suffices hmain : ∀ k : ℕ, ∀ (G : SimpleGraph (Fin N)) (Z : Finset (Fin N)),
      Z.card = k → (∀ v, G.degree v ≤ 2) → (∀ v, (deleteVertsEdges G Z).degree v ≤ 1) →
      (∀ u ∈ Z, ∀ v ∈ Z, ¬ G.Adj u v) →
      2 * tauAB G 1 1 ≤ Z.card +
        ((deleteVertsEdges G Z).edgeFinset.filter (fun e => ∃ v ∈ Z, ∀ u ∈ e, G.Adj v u)).card by
    exact hmain Z₂.card H Z₂ rfl hdeg2 hH₀_deg hindep
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro G Z hZk hGdeg hG0deg hZindep
    set E_tri := (deleteVertsEdges G Z).edgeFinset.filter (fun e => ∃ v ∈ Z, ∀ u ∈ e, G.Adj v u)
    by_cases hcol : HasABColoring G 1 1
    · rw [tauAB_eq_zero_of_hasABColoring hcol]; exact Nat.zero_le _
    have hex : ∃ v, 1 ≤ G.degree v ∧ ∀ u, G.Reachable v u → G.degree u ≠ 1 := by
      by_contra hall; push Not at hall
      exact hcol (hasABColoring_11_of_deg2_reach_deg1 G hGdeg hall)
    obtain ⟨v₀, hv₀_pos, hv₀_no1⟩ := hex
    let C : Finset (Fin N) := Finset.univ.filter (fun u => G.Reachable v₀ u)
    have hC_deg2 : ∀ u ∈ C, G.degree u = 2 := fun u hu => by
      have hru : G.Reachable v₀ u := (Finset.mem_filter.mp hu).2
      have hne1 := hv₀_no1 u hru
      have hle2 := hGdeg u
      have hpos : 1 ≤ G.degree u := by
        by_cases heq : v₀ = u
        · subst heq; exact hv₀_pos
        · obtain ⟨p, _⟩ := hru.exists_isPath
          cases p with
          | nil => exact absurd rfl heq
          | @cons a b _ hab p' =>
            have hlast := SimpleGraph.Walk.adj_penultimate (SimpleGraph.Walk.not_nil_cons (h := hab) (p := p'))
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset ..).mpr hlast.symm⟩
      omega
    have hCZ_ne : (C ∩ Z).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub : G.neighborFinset v₀ ⊆ (deleteVertsEdges G Z).neighborFinset v₀ := by
        intro w hw
        have hadj : G.Adj v₀ w := (SimpleGraph.mem_neighborFinset ..).mp hw
        have hv0_notZ : v₀ ∉ Z := fun hZ => Finset.notMem_empty v₀
          (hempty ▸ Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl v₀⟩, hZ⟩)
        have hw_notZ : w ∉ Z := fun hZ => Finset.notMem_empty w
          (hempty ▸ Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.reachable⟩, hZ⟩)
        exact (SimpleGraph.mem_neighborFinset ..).mpr ⟨hadj, hv0_notZ, hw_notZ⟩
      have hc := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hc
      have h2 := hC_deg2 v₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl v₀⟩)
      have h1 := hG0deg v₀; omega
    obtain ⟨z₀, hz₀_mem⟩ := hCZ_ne
    have hz₀C : z₀ ∈ C := (Finset.mem_inter.mp hz₀_mem).1
    have hz₀Z : z₀ ∈ Z := (Finset.mem_inter.mp hz₀_mem).2
    let G' := deleteVertsEdges G C
    let Z' := Z \ C
    have hG'_le : G' ≤ G := deleteVertsEdges_le G C
    have hG'_deg : ∀ u, G'.degree u ≤ 2 := fun u => le_trans (SimpleGraph.degree_le_of_le hG'_le) (hGdeg u)
    have hG'_0deg : ∀ u, (deleteVertsEdges G' Z').degree u ≤ 1 := fun u => by
      have hle : deleteVertsEdges G' Z' ≤ deleteVertsEdges G Z := fun a b ⟨⟨hG, haC, hbC⟩, haZ', hbZ'⟩ =>
        ⟨hG, fun haZ => haZ' (Finset.mem_sdiff.mpr ⟨haZ, haC⟩),
             fun hbZ => hbZ' (Finset.mem_sdiff.mpr ⟨hbZ, hbC⟩)⟩
      exact le_trans (SimpleGraph.degree_le_of_le hle) (hG0deg u)
    have hZ'_indep : ∀ u ∈ Z', ∀ w ∈ Z', ¬ G'.Adj u w := fun u hu w hw hadj =>
      hZindep u (Finset.mem_sdiff.mp hu).1 w (Finset.mem_sdiff.mp hw).1 hadj.1
    have htau_step : tauAB G 1 1 ≤ tauAB G' 1 1 + 1 := by
      obtain ⟨U', hU'col, hU'card⟩ := exists_min_tauAB G' 1 1
      obtain ⟨R', hR'le, hR'deg, hB'deg⟩ := hU'col
      let H_C : SimpleGraph (Fin N) := {
        Adj := fun a b => G.Adj a b ∧ a ∈ C ∧ b ∈ C ∧ a ≠ z₀ ∧ b ≠ z₀
        symm := ⟨fun _ _ ⟨h1, h2, h3, h4, h5⟩ => ⟨h1.symm, h3, h2, h5, h4⟩⟩
        loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩
      }
      have hHC_le : H_C ≤ G := fun _ _ h => h.1
      have hHC_deg : ∀ x, H_C.degree x ≤ 2 := fun x => le_trans (SimpleGraph.degree_le_of_le hHC_le) (hGdeg x)
      have hHC_reach : ∀ x, 1 ≤ H_C.degree x → ∃ y, H_C.Reachable x y ∧ H_C.degree y = 1 := by
        intro x hx_pos
        have hxC : x ∈ C := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at hx_pos
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hx_pos
          exact ((SimpleGraph.mem_neighborFinset ..).mp hw).2.1
        have hx_ne : x ≠ z₀ := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at hx_pos
          obtain ⟨w, hw⟩ := Finset.card_pos.mp hx_pos
          exact ((SimpleGraph.mem_neighborFinset ..).mp hw).2.2.2.1
        have hrxz : G.Reachable x z₀ :=
          ((Finset.mem_filter.mp hxC).2).symm.trans (Finset.mem_filter.mp hz₀C).2
        obtain ⟨p, hp⟩ := hrxz.exists_isPath
        have hex_y : ∀ {a z : Fin N} (q : G.Walk a z), z = z₀ → q.IsPath → a ≠ z₀ → a ∈ C →
            ∃ y, H_C.Reachable a y ∧ G.Adj y z₀ ∧ y ∈ C ∧ y ≠ z₀ := by
          intro a z q
          induction q with
          | nil => intro hz _ h; exact absurd hz h
          | @cons a b z hab q' ihq =>
            intro hz hq ha_ne haC
            by_cases hb_z : b = z₀
            · subst hb_z; exact ⟨a, SimpleGraph.Reachable.refl a, hab, haC, ha_ne⟩
            · have hbC : b ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ((Finset.mem_filter.mp haC).2).trans hab.reachable⟩
              have hab_C : H_C.Adj a b := ⟨hab, haC, hbC, ha_ne, hb_z⟩
              obtain ⟨y, hry, hyz, hyC, hy_ne⟩ := ihq hz hq.of_cons hb_z hbC
              exact ⟨y, hab_C.reachable.trans hry, hyz, hyC, hy_ne⟩
        obtain ⟨y, hry, hyz, hyC, hy_ne⟩ := hex_y p rfl hp hx_ne hxC
        have hy_deg1 : H_C.degree y = 1 := by
          have hsub : H_C.neighborFinset y ⊆ (G.neighborFinset y).erase z₀ := by
            intro w hw; have h1 := (SimpleGraph.mem_neighborFinset ..).mp hw
            exact Finset.mem_erase.mpr ⟨h1.2.2.2.2, (SimpleGraph.mem_neighborFinset ..).mpr h1.1⟩
          have hc := Finset.card_le_card hsub
          rw [SimpleGraph.card_neighborFinset_eq_degree,
            Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset ..).mpr hyz),
            SimpleGraph.card_neighborFinset_eq_degree, hC_deg2 y hyC] at hc
          have hy_pos : 1 ≤ H_C.degree y := by
            by_cases hxy : x = y
            · subst hxy; exact hx_pos
            · obtain ⟨q, _⟩ := hry.exists_isPath
              cases q with
              | nil => exact absurd rfl hxy
              | @cons a b _ hab q' =>
                have hlast := SimpleGraph.Walk.adj_penultimate (SimpleGraph.Walk.not_nil_cons (h := hab) (p := q'))
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset ..).mpr hlast.symm⟩
          omega
        exact ⟨y, hry, hy_deg1⟩
      obtain ⟨R_C, hRC_le, hRC_deg, hBC_deg⟩ := hasABColoring_11_of_deg2_reach_deg1 H_C
        (fun x => by convert hHC_deg x) (fun x hx => by
          have hx' : 1 ≤ H_C.degree x := by convert hx
          obtain ⟨y, hr, hy1⟩ := hHC_reach x hx'
          exact ⟨y, hr, by convert hy1⟩)
      have hcomb : HasABColoring (deleteVertsEdges G (insert z₀ U')) 1 1 := by
        let G_del := deleteVertsEdges G (insert z₀ U')
        let R_tot : SimpleGraph (Fin N) := {
          Adj := fun a b => G_del.Adj a b ∧ (R'.Adj a b ∨ R_C.Adj a b)
          symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩⟩
          loopless := ⟨fun a h => G_del.loopless.irrefl a h.1⟩
        }
        refine ⟨R_tot, fun _ _ h => h.1, fun x => ?_, fun x => ?_⟩
        · by_cases hxC : x ∈ C
          · have hle : R_tot.neighborFinset x ⊆ R_C.neighborFinset x := by
              intro w hw; have h1 := (SimpleGraph.mem_neighborFinset ..).mp hw
              rcases h1.2 with hR' | hRC
              · exact absurd hxC (hR'le hR').1.2.1
              · exact (SimpleGraph.mem_neighborFinset ..).mpr hRC
            have hc := Finset.card_le_card hle
            rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hc
            exact le_trans hc (by convert hRC_deg x)
          · have hle : R_tot.neighborFinset x ⊆ R'.neighborFinset x := by
              intro w hw; have h1 := (SimpleGraph.mem_neighborFinset ..).mp hw
              rcases h1.2 with hR' | hRC
              · exact (SimpleGraph.mem_neighborFinset ..).mpr hR'
              · exact absurd (hRC_le hRC).2.1 hxC
            have hc := Finset.card_le_card hle
            rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hc
            exact le_trans hc (by convert hR'deg x)
        · by_cases hxC : x ∈ C
          · have hle : (G_del \ R_tot).neighborFinset x ⊆ (H_C \ R_C).neighborFinset x := by
              intro w hw; have h1 := (SimpleGraph.mem_neighborFinset ..).mp hw
              have hwC : w ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ((Finset.mem_filter.mp hxC).2).trans h1.1.1.reachable⟩
              have hHC_adj : H_C.Adj x w := ⟨h1.1.1, hxC, hwC,
                fun h => h1.1.2.1 (Finset.mem_insert.mpr (Or.inl h)),
                fun h => h1.1.2.2 (Finset.mem_insert.mpr (Or.inl h))⟩
              exact (SimpleGraph.mem_neighborFinset ..).mpr ⟨hHC_adj, fun hRC => h1.2 ⟨h1.1, Or.inr hRC⟩⟩
            have hc := Finset.card_le_card hle
            rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hc
            exact le_trans hc (by convert hBC_deg x)
          · have hle : (G_del \ R_tot).neighborFinset x ⊆ (deleteVertsEdges G' U' \ R').neighborFinset x := by
              intro w hw; have h1 := (SimpleGraph.mem_neighborFinset ..).mp hw
              have hwC : w ∉ C := fun h => hxC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ((Finset.mem_filter.mp h).2).trans h1.1.1.symm.reachable⟩)
              have hG'_adj : (deleteVertsEdges G' U').Adj x w :=
                ⟨⟨h1.1.1, hxC, hwC⟩,
                 fun h => h1.1.2.1 (Finset.mem_insert.mpr (Or.inr h)),
                 fun h => h1.1.2.2 (Finset.mem_insert.mpr (Or.inr h))⟩
              exact (SimpleGraph.mem_neighborFinset ..).mpr ⟨hG'_adj, fun hR' => h1.2 ⟨h1.1, Or.inl hR'⟩⟩
            have hc := Finset.card_le_card hle
            rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree] at hc
            exact le_trans hc (by convert hB'deg x)
      have hle := tauAB_le_of_coloring hcomb
      have hc := Finset.card_insert_le z₀ U'
      omega
    set E_tri' := (deleteVertsEdges G' Z').edgeFinset.filter (fun e => ∃ v ∈ Z', ∀ u ∈ e, G'.Adj v u)
    have hEtri'_sub : E_tri' ⊆ E_tri := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rcases Finset.mem_filter.mp he with ⟨he_mem, v, hvZ', hv_adj⟩
        have hab := SimpleGraph.mem_edgeFinset.mp he_mem
        refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ⟨hab.1.1,
          fun haZ => hab.2.1 (Finset.mem_sdiff.mpr ⟨haZ, hab.1.2.1⟩),
          fun hbZ => hab.2.2 (Finset.mem_sdiff.mpr ⟨hbZ, hab.1.2.2⟩)⟩,
          v, (Finset.mem_sdiff.mp hvZ').1, fun u hu => (hv_adj u hu).1⟩
    have hZ'_lt : Z'.card < k := by
      have hsub : Z' ⊆ Z.erase z₀ := fun x hx => Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hz₀C), (Finset.mem_sdiff.mp hx).1⟩
      have hc := Finset.card_le_card hsub
      have her := Finset.card_erase_lt_of_mem hz₀Z; omega
    have hih := ih Z'.card hZ'_lt G' Z' rfl hG'_deg hG'_0deg hZ'_indep
    change 2 * tauAB G' 1 1 ≤ Z'.card + E_tri'.card at hih
    have hZ_split : Z'.card + (C ∩ Z).card = Z.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := C) (s₂ := Z))
      have h2 : Z \ (C ∩ Z) = Z' := by ext x; simp [Z']
      rw [h2] at h1; exact h1
    by_cases hCZ2 : 2 ≤ (C ∩ Z).card
    · have hE_le : E_tri'.card ≤ E_tri.card := Finset.card_le_card hEtri'_sub
      omega
    ·
      have hCZ1 : (C ∩ Z).card = 1 := by
        have := Finset.card_pos.mpr ⟨z₀, hz₀_mem⟩; omega
      have hCZ_eq : C ∩ Z = {z₀} := Finset.card_eq_one.mp hCZ1 |> fun ⟨x, hx⟩ => by
        have : z₀ = x := Finset.mem_singleton.mp (hx ▸ hz₀_mem)
        subst this; exact hx
      have hz₀_deg2 : G.degree z₀ = 2 := hC_deg2 z₀ hz₀C
      obtain ⟨a, b, hne_ab, hnb_z₀⟩ := Finset.card_eq_two.mp
        (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hz₀_deg2 : (G.neighborFinset z₀).card = 2)
      have hza : G.Adj z₀ a := (SimpleGraph.mem_neighborFinset ..).mp (hnb_z₀.symm ▸ Finset.mem_insert_self ..)
      have hzb : G.Adj z₀ b := (SimpleGraph.mem_neighborFinset ..).mp
        (hnb_z₀.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have haC : a ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hz₀C).2).trans hza.reachable⟩
      have hbC : b ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hz₀C).2).trans hzb.reachable⟩
      have ha_notZ : a ∉ Z := fun hZ => hza.ne (Finset.mem_singleton.mp (hCZ_eq ▸ Finset.mem_inter.mpr ⟨haC, hZ⟩)).symm
      have hb_notZ : b ∉ Z := fun hZ => hzb.ne (Finset.mem_singleton.mp (hCZ_eq ▸ Finset.mem_inter.mpr ⟨hbC, hZ⟩)).symm
      have ha_deg2 : G.degree a = 2 := hC_deg2 a haC
      have hex_c : ∃ c, G.Adj a c ∧ c ≠ z₀ := by
        have hne : ((G.neighborFinset a).erase z₀).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset ..).mpr hza.symm),
            SimpleGraph.card_neighborFinset_eq_degree]; omega
        obtain ⟨c, hc⟩ := hne
        exact ⟨c, (SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_of_mem_erase hc), (Finset.mem_erase.mp hc).1⟩
      obtain ⟨c, hac, hc_ne_z⟩ := hex_c
      have hcC : c ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp haC).2).trans hac.reachable⟩
      have hc_notZ : c ∉ Z := fun hZ => hc_ne_z (Finset.mem_singleton.mp (hCZ_eq ▸ Finset.mem_inter.mpr ⟨hcC, hZ⟩))
      have hc_deg2 : G.degree c = 2 := hC_deg2 c hcC
      have hex_d : ∃ d, G.Adj c d ∧ d ≠ a := by
        have hne : ((G.neighborFinset c).erase a).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset ..).mpr hac.symm),
            SimpleGraph.card_neighborFinset_eq_degree]; omega
        obtain ⟨d, hd⟩ := hne
        exact ⟨d, (SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_of_mem_erase hd), (Finset.mem_erase.mp hd).1⟩
      obtain ⟨d, hcd, hd_ne_a⟩ := hex_d
      have hdC : d ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hcC).2).trans hcd.reachable⟩
      have hdZ : d ∈ Z := by
        by_contra hd_notZ
        have hsub : ({a, d} : Finset (Fin N)) ⊆ (deleteVertsEdges G Z).neighborFinset c := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact (SimpleGraph.mem_neighborFinset ..).mpr ⟨hac.symm, hc_notZ, ha_notZ⟩
          · rw [Finset.mem_singleton.mp hx']; exact (SimpleGraph.mem_neighborFinset ..).mpr ⟨hcd, hc_notZ, hd_notZ⟩
        have hc_card := Finset.card_le_card hsub
        rw [Finset.card_pair hd_ne_a.symm, SimpleGraph.card_neighborFinset_eq_degree] at hc_card
        have := hG0deg c; omega
      have hd_eq_z : d = z₀ := Finset.mem_singleton.mp (hCZ_eq ▸ Finset.mem_inter.mpr ⟨hdC, hdZ⟩)
      have hzc : G.Adj z₀ c := (hd_eq_z ▸ hcd).symm
      have hsac_in : s(a, c) ∈ E_tri := by
        refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ⟨hac, ha_notZ, hc_notZ⟩, z₀, hz₀Z, fun u hu => ?_⟩
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exact hza
        · exact hzc
      have hsac_not : s(a, c) ∉ E_tri' := fun h => by
        have h1 := SimpleGraph.mem_edgeFinset.mp (Finset.mem_filter.mp h).1
        exact h1.1.2.1 haC
      have hE_lt : E_tri'.card + 1 ≤ E_tri.card := by
        have hsub : insert s(a, c) E_tri' ⊆ E_tri := Finset.insert_subset hsac_in hEtri'_sub
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hsac_not] at hc; exact hc
      omega
private theorem peel_deg_gt_1_layers_z2_bounds {N D : ℕ} (hD3 : 3 ≤ D) (G : SimpleGraph (Fin N))
    (hGdeg : ∀ v : Fin N, G.degree v ≤ D - 1) :
    ∃ (Z Z₃ : Finset (Fin N)) (z : ℕ → ℕ) (E_tri : Finset (Sym2 (Fin N))),
      Z₃ ⊆ Z ∧
      Z₃.card = z 3 ∧
      (∀ v : Fin N, (deleteVertsEdges G Z).degree v ≤ 1) ∧
      (∀ u ∈ Z, 2 ≤ G.degree u) ∧
      z 2 = Z.card ∧
      (deleteVertsEdges G Z).edgeSet.ncard + Z.card + (∑ h ∈ Finset.Icc 2 D, z h) = G.edgeSet.ncard ∧
      tauAB G 1 1 ≤ (deleteVertsEdges G Z).edgeSet.ncard + z 3 ∧
      2 * tauAB G 1 1 ≤ Z.card + z 3 + E_tri.card ∧
      E_tri ⊆ (deleteVertsEdges G Z).edgeFinset ∧
      (∀ e ∈ E_tri, ∃ v ∈ Z \ Z₃, (∀ u ∈ e, (deleteVertsEdges G Z₃).Adj v u) ∧
        (∀ w : Fin N, (deleteVertsEdges G Z₃).Adj v w → w ∈ e)) ∧
      (∀ h ∈ Finset.Icc 2 D, ∀ α β : ℕ, α + β = h - 1 →
        (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB G α β ≤ z h) ∧
      (∀ (b : List ℕ) (Gcopy : SimpleGraph (Fin N)) (cB : (starForestL b).Copy Gcopy)
        (J : Finset (Fin b.length)),
        (∀ i ∈ J, ∀ l : Fin b[i], G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
        (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
        ∀ h ∈ Finset.Icc 2 D, (J.filter (fun i => h ≤ b[i])).card ≤ z h) := by
  induction he : G.edgeSet.ncard using Nat.strong_induction_on generalizing G with
  | ind e ih =>
    by_cases hdeg2 : ∀ v, G.degree v ≤ 2
    · obtain ⟨Z₂, hdeg1, hZ2_deg, hindep, heq, htau11⟩ := peel_deg2_indep_tau11 G hdeg2
      let z : ℕ → ℕ := fun h => if h = 2 then Z₂.card else 0
      let E_tri := (deleteVertsEdges G Z₂).edgeFinset.filter (fun e => ∃ v ∈ Z₂, ∀ u ∈ e, G.Adj v u)
      have h2tau := deg2_two_tau11_le_Z2_add_Etri G hdeg2 Z₂ hdeg1 hindep
      refine ⟨Z₂, ∅, z, E_tri, Finset.empty_subset _, by simp [z], hdeg1,
        fun u hu => by have := hZ2_deg u hu; omega, by simp [z], ?_, by simpa [z] using htau11, ?_,
        Finset.filter_subset .., ?_, ?_, ?_⟩
      · have hsum : ∑ h ∈ Finset.Icc 2 D, z h = Z₂.card := by
          have h1 : Finset.Icc 2 D = insert 2 (Finset.Icc 3 D) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp)]
          have h0 : ∑ h ∈ Finset.Icc 3 D, z h = 0 :=
            Finset.sum_eq_zero (fun h hh => by dsimp only [z]; rw [if_neg (by have := (Finset.mem_Icc.mp hh).1; omega)])
          simp [z, h0]
        rw [hsum]; omega
      · simpa [z, E_tri] using h2tau
      · intro e' he'
        rcases Finset.mem_filter.mp he' with ⟨he'_mem, v, hvZ2, hv_adj⟩
        refine ⟨v, by simpa using hvZ2, fun u hu => by simpa [deleteVertsEdges_empty] using hv_adj u hu, ?_⟩
        intro w hvw
        have hvwG : G.Adj v w := by simpa [deleteVertsEdges_empty] using hvw
        induction e' using Sym2.ind with
        | _ a b =>
          have hab : (deleteVertsEdges G Z₂).Adj a b := SimpleGraph.mem_edgeFinset.mp he'_mem
          have hne_ab : a ≠ b := hab.ne
          have hva : G.Adj v a := hv_adj a (Sym2.mem_mk_left a b)
          have hvb : G.Adj v b := hv_adj b (Sym2.mem_mk_right a b)
          by_contra hnot
          have hne_wa : w ≠ a := fun h => hnot (h ▸ Sym2.mem_mk_left a b)
          have hne_wb : w ≠ b := fun h => hnot (h ▸ Sym2.mem_mk_right a b)
          have hsub : ({w, a, b} : Finset (Fin N)) ⊆ G.neighborFinset v := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset ..).mpr ‹_›
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [hne_wa, hne_wb]), Finset.card_pair hne_ab,
            SimpleGraph.card_neighborFinset_eq_degree] at hc
          have := hdeg2 v; omega
      · intro h hh α β hsum hzo
        by_cases h2 : h = 2
        · subst h2; simp only [z, ↓reduceIte]
          exact tauAB_le_of_coloring (hasABColoring_zeroOffset (G := deleteVertsEdges G Z₂)
            (fun v => by have := hdeg1 v; omega) hzo)
        · simp only [z, if_neg h2]
          have h3 : 3 ≤ h := by have := (Finset.mem_Icc.mp hh).1; omega
          rw [tauAB_eq_zero_of_hasABColoring (hasABColoring_zeroOffset (G := G)
            (fun v => by have := hdeg2 v; omega) hzo)]
      · intro b G' cB J hJ_adj hJ_hit h hh
        by_cases h2 : h = 2
        · subst h2; simp only [z, ↓reduceIte]
          exact le_trans (Finset.card_le_card (Finset.filter_subset ..))
            (le_trans (Finset.card_le_card (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ_hit i hi⟩))
              (stars_touching_le_card cB Z₂))
        · simp only [z, if_neg h2]
          have h3 : 3 ≤ h := by have := (Finset.mem_Icc.mp hh).1; omega
          have h0 : (J.filter (fun i => h ≤ b[i])).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i hi hge
            have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩) ⊆
                G.neighborFinset (cB ⟨i, 0⟩) := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
              exact (SimpleGraph.mem_neighborFinset ..).mpr (hJ_adj i hi l)
            have hinj : Function.Injective (fun l : Fin b[i] => cB ⟨i, l.succ⟩) := fun l1 l2 heq =>
              Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
            have hc := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ hinj, Finset.card_fin,
              SimpleGraph.card_neighborFinset_eq_degree] at hc
            have := hdeg2 (cB ⟨i, 0⟩); omega
          omega
    · push Not at hdeg2
      obtain ⟨v_any, hv_any⟩ := hdeg2
      obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image Finset.univ (fun v : Fin N => G.degree v)
        ⟨v_any, Finset.mem_univ v_any⟩
      set d := G.degree v₀
      have hv₀_gt : 2 < d := lt_of_lt_of_le hv_any (hv₀_max v_any (Finset.mem_univ _))
      have hd3 : 3 ≤ d := by omega
      have hdD : d ≤ D - 1 := hGdeg v₀
      let G₁ := deleteVertexEdges G v₀
      have he_eq : G.edgeSet.ncard = d + G₁.edgeSet.ncard :=
        edgeSet_ncard_eq_degree_add_deleteVertexEdges G v₀
      have hG₁_deg : ∀ v, G₁.degree v ≤ D - 1 := fun v =>
        le_trans (SimpleGraph.degree_le_of_le (deleteVertexEdges_le G v₀)) (hGdeg v)
      obtain ⟨Z', Z₃', z', E_tri', hZ3'_sub, hZ3'_card, hZ'deg, hZ'_ge2, hz'2, he'_eq,
          htau11', h2tau', hEtri'_sub, hEtri'_spec, htau', hhit'⟩ :=
        ih G₁.edgeSet.ncard (by omega) G₁ hG₁_deg rfl
      have hv₀_notZ' : v₀ ∉ Z' := fun hmem => by
        have h2 := hZ'_ge2 v₀ hmem
        have h0 : G₁.degree v₀ = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]
          ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
          intro h; exact h.2.1 rfl
        omega
      have hv₀_notZ3' : v₀ ∉ Z₃' := fun h => hv₀_notZ' (hZ3'_sub h)
      have hdel_eq : deleteVertsEdges G (insert v₀ Z') = deleteVertsEdges G₁ Z' := by
        ext a b; simp only [deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, G₁]; tauto
      have hdel3_eq : deleteVertsEdges G (insert v₀ Z₃') = deleteVertsEdges G₁ Z₃' := by
        ext a b; simp only [deleteVertsEdges, deleteVertexEdges, Finset.mem_insert, G₁]; tauto
      let z : ℕ → ℕ := fun h => z' h + if h ≤ d then 1 else 0
      refine ⟨insert v₀ Z', insert v₀ Z₃', z, E_tri',
        Finset.insert_subset_insert v₀ hZ3'_sub,
        by simp only [z, if_pos hd3, Finset.card_insert_of_notMem hv₀_notZ3', hZ3'_card],
        fun v => by rw [hdel_eq]; exact hZ'deg v,
        fun u hu => by
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · omega
          · exact le_trans (hZ'_ge2 u hu') (SimpleGraph.degree_le_of_le (deleteVertexEdges_le G v₀)),
        by simp only [z, hz'2, if_pos (by omega : 2 ≤ d), Finset.card_insert_of_notMem hv₀_notZ'],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hsum_z : ∑ h ∈ Finset.Icc 2 D, z h = (∑ h ∈ Finset.Icc 2 D, z' h) + (d - 1) := by
          simp only [z, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one]
          have hf : (Finset.Icc 2 D).filter (· ≤ d) = Finset.Icc 2 d := by
            ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
          rw [hf, Nat.card_Icc]; omega
        rw [hdel_eq, Finset.card_insert_of_notMem hv₀_notZ', hsum_z]; omega
      · rw [hdel_eq]
        have h1 : tauAB G 1 1 ≤ tauAB G₁ 1 1 + 1 := tauAB_le_deleteVertexEdges_succ G v₀ 1 1
        simp only [z, if_pos hd3]; omega
      · have h1 : tauAB G 1 1 ≤ tauAB G₁ 1 1 + 1 := tauAB_le_deleteVertexEdges_succ G v₀ 1 1
        simp only [z, if_pos hd3, Finset.card_insert_of_notMem hv₀_notZ']; omega
      · intro e' he'; have h1 := SimpleGraph.mem_edgeFinset.mp (hEtri'_sub he')
        exact SimpleGraph.mem_edgeFinset.mpr (by rw [hdel_eq]; exact h1)
      · intro e' he'
        obtain ⟨v, hv, h1, h2⟩ := hEtri'_spec e' he'
        refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hv).1,
          fun h => by
            rcases Finset.mem_insert.mp h with rfl | h'
            · exact hv₀_notZ' (Finset.mem_sdiff.mp hv).1
            · exact (Finset.mem_sdiff.mp hv).2 h'⟩,
          fun u hu => by rw [hdel3_eq]; exact h1 u hu,
          fun w hw => by rw [hdel3_eq] at hw; exact h2 w hw⟩
      · intro h hh α β hsum hzo
        by_cases hle : h ≤ d
        · have h1 : tauAB G α β ≤ tauAB G₁ α β + 1 := tauAB_le_deleteVertexEdges_succ G v₀ α β
          have h2 := htau' h hh α β hsum hzo
          simp only [z, if_pos hle]; omega
        · simp only [z, if_neg hle, add_zero]
          rw [tauAB_eq_zero_of_hasABColoring (hasABColoring_zeroOffset (G := G)
            (fun w => by have := hv₀_max w (Finset.mem_univ w); omega) hzo)]
          exact Nat.zero_le _
      · intro b G' cB J hJ_adj hJ_hit h hh
        by_cases hle : h ≤ d
        · simp only [z, if_pos hle]
          let J₀ := J.filter (fun i => ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ = v₀)
          let J₁ := J \ J₀
          have hJ₀_le : J₀.card ≤ 1 := by
            have h1 := stars_touching_le_card cB ({v₀} : Finset (Fin N))
            rw [Finset.card_singleton] at h1
            refine le_trans (Finset.card_le_card (fun i hi => ?_)) h1
            rcases Finset.mem_filter.mp hi with ⟨_, l, hl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, Finset.mem_singleton.mpr hl⟩
          have hJ₁_adj : ∀ i ∈ J₁, ∀ l : Fin b[i], G₁.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
            intro i hi l
            rcases Finset.mem_sdiff.mp hi with ⟨hiJ, hnot0⟩
            have hne : ∀ m : Fin (b[i] + 1), cB ⟨i, m⟩ ≠ v₀ := fun m hm =>
              hnot0 (Finset.mem_filter.mpr ⟨hiJ, m, hm⟩)
            exact ⟨hJ_adj i hiJ l, hne 0, hne l.succ⟩
          have hJ₁_hit : ∀ i ∈ J₁, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z' := by
            intro i hi
            rcases Finset.mem_sdiff.mp hi with ⟨hiJ, hnot0⟩
            obtain ⟨l, hl⟩ := hJ_hit i hiJ
            rcases Finset.mem_insert.mp hl with heq | hZ'
            · exact absurd (Finset.mem_filter.mpr ⟨hiJ, l, heq⟩) hnot0
            · exact ⟨l, hZ'⟩
          have hhit1 := hhit' b G' cB J₁ hJ₁_adj hJ₁_hit h hh
          have hsub : J.filter (fun i => h ≤ b[i]) ⊆ J₁.filter (fun i => h ≤ b[i]) ∪ J₀ := by
            intro i hi; rcases Finset.mem_filter.mp hi with ⟨hiJ, hge⟩
            by_cases h0 : i ∈ J₀
            · exact Finset.mem_union_right _ h0
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hiJ, h0⟩, hge⟩)
          have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
          omega
        · simp only [z, if_neg hle, add_zero]
          have h0 : (J.filter (fun i => h ≤ b[i])).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i hi hge
            have hsub : (Finset.univ : Finset (Fin b[i])).image (fun l => cB ⟨i, l.succ⟩) ⊆
                G.neighborFinset (cB ⟨i, 0⟩) := by
              intro x hx; rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
              exact (SimpleGraph.mem_neighborFinset ..).mpr (hJ_adj i hi l)
            have hinj : Function.Injective (fun l : Fin b[i] => cB ⟨i, l.succ⟩) := fun l1 l2 heq =>
              Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
            have hc := Finset.card_le_card hsub
            rw [Finset.card_image_of_injective _ hinj, Finset.card_fin,
              SimpleGraph.card_neighborFinset_eq_degree] at hc
            have := hv₀_max (cB ⟨i, 0⟩) (Finset.mem_univ _); omega
          omega
theorem peel_deg_gt_1_layers_z2_tri {N D : ℕ} (hD3 : 3 ≤ D) (H : SimpleGraph (Fin N))
    (hH_deg : ∀ v : Fin N, H.degree v ≤ D - 1) :
    ∃ (Z Z₃ : Finset (Fin N)) (z : ℕ → ℕ) (E_tri : Finset (Sym2 (Fin N))),
      Z₃ ⊆ Z ∧
      Z₃.card = z 3 ∧
      (∀ v : Fin N, (deleteVertsEdges H Z).degree v ≤ 1) ∧
      (∀ u ∈ Z, 2 ≤ H.degree u) ∧
      z 2 = Z.card ∧
      (deleteVertsEdges H Z).edgeSet.ncard + Z.card + (∑ h ∈ Finset.Icc 2 D, z h) = H.edgeSet.ncard ∧
      2 * tauAB H 1 1 ≤ Z.card + z 3 + E_tri.card ∧
      E_tri ⊆ (deleteVertsEdges H Z).edgeFinset ∧
      (∀ e ∈ E_tri, ∃ v ∈ Z \ Z₃, (∀ u ∈ e, (deleteVertsEdges H Z₃).Adj v u) ∧
        (∀ w : Fin N, (deleteVertsEdges H Z₃).Adj v w → w ∈ e)) ∧
      (∀ h ∈ Finset.Icc 2 D, ∀ α β : ℕ, α + β = h - 1 →
        (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) → tauAB H α β ≤ z h) ∧
      (∀ (b : List ℕ) (G : SimpleGraph (Fin N)) (cB : (starForestL b).Copy G)
        (J : Finset (Fin b.length)),
        (∀ i ∈ J, ∀ l : Fin b[i], H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
        (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
        ∀ h ∈ Finset.Icc 2 D, (J.filter (fun i => h ≤ b[i])).card ≤ z h) := by
  obtain ⟨Z, Z₃, z, E, sub, card, deg, pos, two, edges, _, rest⟩ := peel_deg_gt_1_layers_z2_bounds hD3 H hH_deg
  exact ⟨Z, Z₃, z, E, sub, card, deg, pos, two, edges, rest⟩
end Erdos561
end Mod144
