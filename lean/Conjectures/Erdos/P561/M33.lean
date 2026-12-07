import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M30
import Conjectures.Erdos.P561.M31
import Conjectures.Erdos.P561.M32
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod164
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
structure Sub1Ctx where
  ctx : CaseIICtx
  htop : CaseIITopData ctx
  h₀ : ℕ
  w : TrappedWitness ctx h₀
  hu1 : w.u = 1
  hnotZO₀ : ¬ IsZOCovered ctx h₀
  hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card
  hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b'
  ht_gt : w.w_star + 1 ≤ w.b'.length
  hb4 : 4 ≤ w.b_star
  hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1
  hy_le_q : ∀ V ∈ Finset.Icc 2 ctx.D, countGe w.b' V ≤ gap2Q w.w_star w.b_star V
lemma Sub1Ctx.hB2 (S : Sub1Ctx) : 2 ≤ S.ctx.Bonus :=
  fitBdry_two_le_Bonus_of_bstar_pos S.ctx S.htop S.w (by have := S.hb4; omega)
lemma Sub1Ctx.h3b (S : Sub1Ctx) : 3 * S.w.b_star ≤ 2 * S.w.w_star - 1 := by
  have h1 := S.htop.hbdry3 S.w.K_star S.w.hK
  have h2 := (S.ctx.hcomp S.w.K_star S.w.hK).hge
  have h3 := S.w.hK_card
  dsimp only [TrappedWitness.b_star, TrappedWitness.w_star] at h1 ⊢; omega
lemma Sub1Ctx.hsEa (S : Sub1Ctx) : S.w.a'.length + excessSum S.w.a' ≤ S.w.w_star := by
  have := fitBdry_Ea_lt_c S.w S.hu1 S.hfitA S.hnotZO₀
  have := S.w.hK_card; have := S.hfitA; omega
lemma Sub1Ctx.hy_q (S : Sub1Ctx) {V : ℕ} (hV2 : 2 ≤ V) (hVD : V ≤ S.ctx.D) :
    (V + 1) * countGe S.w.b' V ≤ 2 * S.w.w_star + 1 + S.w.b_star := by
  have h1 := S.hy_le_q V (Finset.mem_Icc.mpr ⟨hV2, hVD⟩)
  have h2 := Nat.mul_div_le (2 * S.w.w_star + 1 + S.w.b_star) (V + 1)
  dsimp only [gap2Q] at h1
  exact le_trans (Nat.mul_le_mul_left (V + 1) h1) h2
lemma Sub1Ctx.sum_a'_Icc (S : Sub1Ctx) :
    ∑ k ∈ Finset.Icc 1 S.ctx.D, countGe S.w.a' k = S.w.a'.length + excessSum S.w.a' := by
  have hD5 := S.ctx.hD5
  have ha'_le : ∀ z ∈ S.w.a', z ≤ S.ctx.D := fun z hz =>
    (caseII_seq_le_D S.ctx S.w.hmem).1 z (List.mem_of_mem_drop hz)
  rw [sum_Icc_countGe_eq_sum S.w.ha' (by omega) ha'_le, list_sum_eq_len_add_excessSum S.w.ha']
lemma Sub1Ctx.hx2_le_s (S : Sub1Ctx) : countGe S.w.a' 2 ≤ S.w.a'.length := by
  rw [← countGe_one_eq_length S.w.ha']; exact countGe_antitone_nat S.w.a' (by decide)
lemma Sub1Ctx.hsx2x3 (S : Sub1Ctx) :
    S.w.a'.length + countGe S.w.a' 2 + countGe S.w.a' 3 ≤ S.w.w_star := by
  have hD5 := S.ctx.hD5
  have hSa := S.sum_a'_Icc
  have hsub : ({1, 2, 3} : Finset ℕ) ⊆ Finset.Icc 1 S.ctx.D := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hle := Finset.sum_le_sum_of_subset hsub (f := fun k => countGe S.w.a' k)
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    countGe_one_eq_length S.w.ha'] at hle
  have := S.hsEa; omega
lemma Sub1Ctx.viol_classify (S : Sub1Ctx) {h : ℕ}
    (hh : h ∈ Finset.Icc 4 S.ctx.D) (hnotZO : ¬ IsZOCovered S.ctx h)
    (hviol : ¬ (layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1))) :
    (h = 4 ∧ layerW S.ctx.F 4 + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' 2 + countGe S.w.b' 3 - 1) ∧
      layerW S.ctx.F 4 ≤ S.ctx.Δ + tauAB S.ctx.H 1 2) ∨
    (h = 5 ∧ layerW S.ctx.F 5 + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' 2 + countGe S.w.b' 4 - 1) ∧
      layerW S.ctx.F 5 ≤ S.ctx.Δ + tauAB S.ctx.H 1 3) ∨
    (layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' (h - 1) + countGe S.w.b' 2 - 1) ∧
      S.w.w_star + 2 ≤ countGe S.w.a' 3 + countGe S.w.b' 2) := by
  have hD5 := S.ctx.hD5
  have hh4 := (Finset.mem_Icc.mp hh).1
  have hhD := (Finset.mem_Icc.mp hh).2
  have hh2 : h ∈ Finset.Icc 2 S.ctx.D := Finset.mem_Icc.mpr ⟨by omega, hhD⟩
  obtain ⟨U, V, hU1, hV2, hUV, hle⟩ := fitBdry_nonZO_uv_of_noRedFB S.htop.hk0 S.w S.hnoRedFB hh2 hnotZO
  have hf_pos : S.ctx.Δ < layerW S.ctx.F h := by
    by_contra hle0; exact hnotZO ⟨0, h - 1, by omega, Or.inl rfl, by omega⟩
  have hU2 : 2 ≤ U := by
    by_contra hlt; have hUeq : U = 1 := by omega
    have hVeq : V = h := by omega
    rw [hUeq, hVeq, countGe_one_eq_length S.w.ha'] at hle; exact hviol hle
  have h3b := S.h3b
  have hy2 := S.hy_q (by decide : 2 ≤ 2) (by omega)
  have hy3 := S.hy_q (by decide : 2 ≤ 3) (by omega)
  have hy4 := S.hy_q (by decide : 2 ≤ 4) (by omega)
  have hy5 := S.hy_q (by decide : 2 ≤ 5) (by omega)
  have hsEa := S.hsEa
  have hx2_s := S.hx2_le_s
  have hsx23 := S.hsx2x3
  have hx32 : countGe S.w.a' 3 ≤ countGe S.w.a' 2 := countGe_antitone_nat S.w.a' (by decide)
  have hxU_pos : 1 ≤ countGe S.w.a' U := by
    have hyV_le : countGe S.w.b' V ≤ countGe S.w.b' 2 := countGe_antitone_nat S.w.b' hV2
    omega
  by_cases hUeq2 : U = 2
  · have hVeq : V = h - 1 := by omega
    have hV_le4 : V ≤ 4 := by
      by_contra hV5
      have hyV_le5 : countGe S.w.b' V ≤ countGe S.w.b' 5 := countGe_antitone_nat S.w.b' (by omega)
      have hx2_le : 2 * countGe S.w.a' 2 ≤ S.w.w_star := by omega
      rw [hUeq2] at hle; omega
    have htau := fitBdry_tau_uv_dominates_ge5 S.htop S.w hsEa hU2 hV2 (by omega) hxU_pos
    by_cases hh4' : h = 4
    · subst hh4'; have hV3 : V = 3 := by omega
      subst hUeq2 hV3
      change countGe S.w.a' 2 + countGe S.w.b' 3 - 1 - S.w.w_star ≤ tauAB S.ctx.H 1 2 at htau
      exact Or.inl ⟨rfl, hle, by omega⟩
    · have hh5' : h = 5 := by omega
      subst hh5'; have hV4 : V = 4 := by omega
      subst hUeq2 hV4
      change countGe S.w.a' 2 + countGe S.w.b' 4 - 1 - S.w.w_star ≤ tauAB S.ctx.H 1 3 at htau
      exact Or.inr (Or.inl ⟨rfl, hle, by omega⟩)
  · have hU3 : 3 ≤ U := by omega
    have hVeq2 : V = 2 := by
      by_contra hV3
      have hxU_le3 : countGe S.w.a' U ≤ countGe S.w.a' 3 := countGe_antitone_nat S.w.a' hU3
      have hyV_le3 : countGe S.w.b' V ≤ countGe S.w.b' 3 := countGe_antitone_nat S.w.b' (by omega)
      have h3x3 : 3 * countGe S.w.a' 3 ≤ S.w.w_star := by omega
      omega
    have hUeq : U = h - 1 := by omega
    have hxU_le3 : countGe S.w.a' (h - 1) ≤ countGe S.w.a' 3 := countGe_antitone_nat S.w.a' (by omega)
    rw [hUeq, hVeq2] at hle
    exact Or.inr (Or.inr ⟨hle, by omega⟩)
lemma Sub1Ctx.sum_M24_card_le (S : Sub1Ctx) (M : Finset ℕ) (hM_sub : M ⊆ Finset.Icc 4 S.ctx.D)
    (hM_gt : ∀ h ∈ M, S.ctx.Δ < layerW S.ctx.F h)
    (hM_le : ∀ h ∈ M, layerW S.ctx.F h + S.w.w_star ≤
      S.ctx.Δ + (countGe S.w.a' (h - 1) + countGe S.w.b' 2 - 1)) :
    (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + M.card * (S.w.w_star + 1 - countGe S.w.b' 2) +
        S.w.a'.length + countGe S.w.a' 2 ≤ S.w.w_star ∧
    (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + M.card * (S.w.w_star + 1) ≤
        M.card * (countGe S.w.a' 3 + countGe S.w.b' 2) := by
  have hD5 := S.ctx.hD5
  have h3b := S.h3b
  have hb4 := S.hb4
  have hy2 := S.hy_q (by decide : 2 ≤ 2) (by omega)
  have hy2_le : countGe S.w.b' 2 ≤ S.w.w_star + 1 := by omega
  set d := S.w.w_star + 1 - countGe S.w.b' 2
  have hper : ∀ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ) + d ≤ countGe S.w.a' (h - 1) := fun h hh => by
    have := hM_le h hh; have := hM_gt h hh; dsimp only [d]; omega
  have hsum1 : (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + M.card * d ≤ ∑ h ∈ M, countGe S.w.a' (h - 1) := by
    calc (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + M.card * d
        = ∑ h ∈ M, ((layerW S.ctx.F h - S.ctx.Δ) + d) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ h ∈ M, countGe S.w.a' (h - 1) := Finset.sum_le_sum hper
  have hsum_img : ∑ h ∈ M, countGe S.w.a' (h - 1) ≤ ∑ k ∈ Finset.Icc 3 S.ctx.D, countGe S.w.a' k := by
    have hinj : Set.InjOn (fun h : ℕ => h - 1) M := fun a ha b hb hab => by
      have ha4 := (Finset.mem_Icc.mp (hM_sub ha)).1
      have hb4' := (Finset.mem_Icc.mp (hM_sub hb)).1; dsimp only at hab; omega
    rw [← Finset.sum_image (f := fun k => countGe S.w.a' k) hinj]
    refine Finset.sum_le_sum_of_subset (fun k hk => ?_)
    rcases Finset.mem_image.mp hk with ⟨h, hh, rfl⟩
    rcases Finset.mem_Icc.mp (hM_sub hh) with ⟨h4, hD⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum_3D : S.w.a'.length + countGe S.w.a' 2 + ∑ k ∈ Finset.Icc 3 S.ctx.D, countGe S.w.a' k =
      S.w.a'.length + excessSum S.w.a' := by
    have hI : Finset.Icc 1 S.ctx.D = insert 1 (insert 2 (Finset.Icc 3 S.ctx.D)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hSa := S.sum_a'_Icc
    rw [hI, Finset.sum_insert (by simp), Finset.sum_insert (by simp), countGe_one_eq_length S.w.ha'] at hSa
    omega
  have hsEa := S.hsEa
  have hper3 : ∀ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ) + (S.w.w_star + 1) ≤
      countGe S.w.a' 3 + countGe S.w.b' 2 := fun h hh => by
    have hh4 := (Finset.mem_Icc.mp (hM_sub hh)).1
    have hle := hM_le h hh
    have hgt := hM_gt h hh
    have hant : countGe S.w.a' (h - 1) ≤ countGe S.w.a' 3 := countGe_antitone_nat S.w.a' (by omega)
    omega
  have hsum3 : (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + M.card * (S.w.w_star + 1) ≤
      M.card * (countGe S.w.a' 3 + countGe S.w.b' 2) := by
    calc (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + M.card * (S.w.w_star + 1)
        = ∑ h ∈ M, ((layerW S.ctx.F h - S.ctx.Δ) + (S.w.w_star + 1)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ _h ∈ M, (countGe S.w.a' 3 + countGe S.w.b' 2) := Finset.sum_le_sum hper3
      _ = M.card * (countGe S.w.a' 3 + countGe S.w.b' 2) := by rw [Finset.sum_const, smul_eq_mul]
  exact ⟨by dsimp only [d] at hsum1; linarith only [hsum1, hsum_img, hsum_3D, hsEa], hsum3⟩
private lemma countGe2_drop_le_excessSum_drop {l : List ℕ} (hl : IsValidSeq l) (k : ℕ) :
    countGe l 2 - k ≤ excessSum (l.drop k) := by
  by_cases hk : k < l.length
  · have hdv := isValidSeq_drop hl k hk
    have h1 : countGe (l.drop k) 2 ≤ excessSum (l.drop k) := by
      simpa using mul_countGe_le_excessSum hdv (by decide : 2 ≤ 2)
    have h2 : countGe (l.drop k) 2 = countGe l 2 - k := ns_countGe_drop_antitone hl.2.2 k 2
    omega
  · have hle : countGe l 2 ≤ l.length := by
      rw [← countGe_one_eq_length hl]; exact countGe_antitone_nat l (by decide)
    omega
lemma fitBdry_copy_bstar_ge_2s {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (Z : Finset (Fin ctx.N))
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1) :
    (Z.card + 2 ≤ w.a'.length ∧
      2 * w.a'.length + 2 * w.b'.length + countGe w.b' 2 ≤
        2 * w.w_star + 3 + w.b_star + 2 * (deleteVertsEdges ctx.H Z).edgeSet.ncard + 2 * Z.card) ∨
    (w.a'.length ≤ Z.card + 1 ∧
      3 * w.a'.length + 2 * w.b'.length + countGe w.b' 2 ≤
        2 * w.w_star + 4 + w.b_star + 2 * (deleteVertsEdges ctx.H Z).edgeSet.ncard + 3 * Z.card) := by
  set H₀ := deleteVertsEdges ctx.H Z
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  have hs_le_ZH₀ : w.a'.length - 1 ≤ Z.card + H₀.edgeSet.ncard :=
    fitBdry_notfit_implies_s_le_ZH₀ w hb_notfit Z
  have hH₀_card : H₀.edgeFinset.card = H₀.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  obtain ⟨S_R, hSR_sub, hSR_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_right (w.a'.length - 1) Z.card)
  obtain ⟨E_R, hER_sub, hER_card⟩ :=
    Finset.exists_subset_card_eq (show (w.a'.length - 1) - S_R.card ≤ H₀.edgeFinset.card by omega)
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧
      ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ (ctx.H.Adj u v ∧ (u ∈ S_R ∨ v ∈ S_R)) ∨ s(u, v) ∈ E_R)
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | ⟨hH, hS⟩ | hE
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inl ⟨hH.symm, hS.symm⟩)
      · exact Or.inr (Or.inr (by rwa [Sym2.eq_swap]))⟩⟩
    loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoRed : ¬ Nonempty ((starForestL w.a).Copy R) := by
    rintro ⟨cR⟩
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], ctx.G.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) ∧
        ∃ K ∈ w.Ks₁, cR ⟨i, 0⟩ ∈ K ∧ cR ⟨i, l.succ⟩ ∈ K)
    let J_S := Finset.univ.filter (fun i : Fin w.a.length => ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ S_R)
    let J_E := (Finset.univ \ (J_K ∪ J_S))
    have hJK_le : J_K.card ≤ w.W₁ := by
      let R_K : SimpleGraph (Fin ctx.N) := {
        Adj := fun u v => ctx.G.Adj u v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
        symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
        loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
      }
      have hle := star_absorb_le_half_sum (R_K := R_K) cR (fun _ _ h => h.2)
      exact le_trans (Finset.card_le_card (fun i hi => by
        simp only [J_K, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases hi with ⟨l, hadj, K, hK, h0, hl⟩; exact ⟨l, hadj, K, hK, h0, hl⟩)) hle
    have hJS_le : J_S.card ≤ S_R.card := stars_touching_le_card cR S_R
    have hJE_le : J_E.card ≤ E_R.card := by
      have ha_pos : ∀ i : Fin w.a.length, 0 < w.a[i] := fun i => w.ha.2.1 _ (List.getElem_mem _)
      let l0 : ∀ i : Fin w.a.length, Fin w.a[i] := fun i => ⟨0, ha_pos i⟩
      let f : Fin w.a.length → Sym2 (Fin ctx.N) := fun i =>
        s(cR ⟨i, 0⟩, cR ⟨i, (l0 i).succ⟩)
      have hf_mem : ∀ i ∈ J_E, f i ∈ E_R := fun i hi => by
        have hnotKS := (Finset.mem_sdiff.mp hi).2
        have hnotK : i ∉ J_K := fun h => hnotKS (Finset.mem_union_left _ h)
        have hnotS : i ∉ J_S := fun h => hnotKS (Finset.mem_union_right _ h)
        have hadj := cR.toHom.map_rel (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i (l0 i))
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | ⟨_, hS⟩ | hE
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0 i, hadj.1, K, hK, h0, hl⟩) hnotK
        · rcases hS with h0 | hl
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩) hnotS
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (l0 i).succ, hl⟩) hnotS
        · exact hE
      have hf_inj : Set.InjOn f J_E := fun i _ j _ hij => by
        have hm : cR ⟨i, 0⟩ ∈ f j := by rw [← hij]; exact Sym2.mem_mk_left ..
        rcases Sym2.mem_iff.mp hm with h0 | h1 <;>
          exact (congrArg Sigma.fst (cR.injective ‹_›))
      calc J_E.card = (J_E.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ E_R.card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
    have hcard_u : w.a.length ≤ J_K.card + J_S.card + J_E.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_K ∪ J_S))
      have h2 := Finset.card_union_le J_K J_S
      change J_E.card + (J_K ∪ J_S).card = (Finset.univ : Finset (Fin w.a.length)).card at h1
      rw [Finset.card_univ, Fintype.card_fin] at h1; omega
    have hlen_a' : w.a'.length = w.a.length - w.W₁ := List.length_drop
    omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoRed
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  let J_X := Finset.univ.filter (fun i : Fin w.b.length => ∃ l : Fin (w.b[i] + 1), cB ⟨i, l⟩ ∈ ctx.X)
  let J_K2 := Finset.univ.filter (fun i : Fin w.b.length =>
    ∃ K ∈ Ks₂, ∃ l : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K)
  have hJX_le : J_X.card ≤ ctx.X.card := stars_touching_le_card cB ctx.X
  have hJK2_le : J_K2.card ≤ w.W₂ := by
    let B_K2 : SimpleGraph (Fin ctx.N) := {
      Adj := fun u v => ctx.G.Adj u v ∧ ∃ K ∈ Ks₂, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨h1, K, hK, hu, hv⟩ => ⟨h1.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun x h => ctx.G.loopless.irrefl x h.1⟩
    }
    have hle := star_absorb_le_half_sum (R_K := B_K2) cB (fun _ _ h => h.2)
    refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle
    simp only [J_K2, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨K, hK, l, h0, hl⟩
    have hadj := (cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)).1
    exact ⟨l, hadj, K, hK, h0, hl⟩
  have hcb_b' : ∃ cB' : (starForestL w.b').Copy (ctx.G \ R),
      ∀ i : Fin w.b'.length, ∀ l : Fin w.b'[i],
        let u := cB' ⟨i, 0⟩; let v := cB' ⟨i, l.succ⟩
        u ∈ Z \ S_R ∨ v ∈ Z \ S_R ∨ (u ∈ w.K_star ∧ v ∈ w.K_star) ∨ s(u, v) ∈ H₀.edgeFinset \ E_R := by
    let J_rem := Finset.univ \ (J_X ∪ J_K2)
    have hJrem_ge : w.b'.length ≤ J_rem.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_X ∪ J_K2))
      have h2 := Finset.card_union_le J_X J_K2
      change J_rem.card + (J_X ∪ J_K2).card = (Finset.univ : Finset (Fin w.b.length)).card at h1
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have h3 : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop
      rw [h3]; omega
    obtain ⟨J_sub, hJsub_sub, hJsub_card⟩ := Finset.exists_subset_card_eq hJrem_ge
    let e_idx := J_sub.orderEmbOfFin hJsub_card
    have hlen_le : ∀ i : Fin w.b'.length, w.b'[i] ≤ w.b[(e_idx i)] := fun i => by
      have hidx_le : (e_idx i).val ≤ (w.W₂ + ctx.X.card) + i.val := by
        have hlen_b' : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop
        have hsub : (Finset.Ici i).image (fun j => e_idx j) ⊆ Finset.Ici (e_idx i) := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          exact Finset.mem_Ici.mpr (e_idx.monotone (Finset.mem_Ici.mp hj))
        have hc := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ e_idx.injective, Fin.card_Ici, Fin.card_Ici] at hc
        omega
      have hget : w.b'[i] = w.b[(w.W₂ + ctx.X.card) + i.val]'(by
          have : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop; omega) :=
        List.getElem_drop
      rw [hget]
      by_cases heq : (e_idx i).val = (w.W₂ + ctx.X.card) + i.val
      · exact le_of_eq (by simp [heq])
      · exact List.pairwise_iff_getElem.mp w.hb.2.2 (e_idx i).val ((w.W₂ + ctx.X.card) + i.val)
          (e_idx i).isLt (by have : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop; omega) (by omega)
    let emb : (starForestL w.b').Copy (ctx.G \ R) := {
      toHom := {
        toFun := fun p => cB ⟨e_idx p.1, ⟨p.2.val, by have := hlen_le p.1; omega⟩⟩
        map_rel' := fun {p q} hpq => by
          cases p with | mk i r => cases q with | mk j s =>
          rcases hpq with ⟨hne, h12⟩
          have hij : i = j := by rcases h12 with ⟨h, _⟩ | ⟨h, _⟩; exact h; exact h.symm
          subst hij
          have h0 : r.val = 0 ∨ s.val = 0 := by rcases h12 with ⟨_, h⟩ | ⟨_, h⟩; exact h; exact h.symm
          have hadj : (starForestL w.b).Adj ⟨e_idx i, ⟨r.val, by have := hlen_le i; omega⟩⟩
              ⟨e_idx i, ⟨s.val, by have := hlen_le i; omega⟩⟩ := by
            refine ⟨fun heq => hne ?_, Or.inl ⟨rfl, h0⟩⟩
            have hsnd := eq_of_heq (Sigma.ext_iff.mp heq).2
            exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using congrArg Fin.val hsnd)))
          exact cB.toHom.map_rel hadj
      }
      injective' := fun p q hpq => by
        cases p with | mk i r => cases q with | mk j s =>
        have h1 := cB.injective hpq
        have hfst : e_idx i = e_idx j := congrArg Sigma.fst h1
        have hij : i = j := e_idx.injective hfst
        subst hij
        have hsnd := eq_of_heq (Sigma.ext_iff.mp h1).2
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using congrArg Fin.val hsnd)))
    }
    refine ⟨emb, fun i l => ?_⟩
    set idx := e_idx i
    have hidx_rem : idx ∈ J_rem := hJsub_sub (Finset.orderEmbOfFin_mem J_sub hJsub_card i)
    have hnotX : idx ∉ J_X := fun h => (Finset.mem_sdiff.mp hidx_rem).2 (Finset.mem_union_left _ h)
    have hnotK2 : idx ∉ J_K2 := fun h => (Finset.mem_sdiff.mp hidx_rem).2 (Finset.mem_union_right _ h)
    set l' : Fin w.b[idx] := ⟨l.val, lt_of_lt_of_le l.isLt (hlen_le i)⟩
    have hadj_BR := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) idx l')
    have hG : ctx.G.Adj (cB ⟨idx, 0⟩) (cB ⟨idx, l'.succ⟩) := hadj_BR.1
    have hnotR : ¬ R.Adj (cB ⟨idx, 0⟩) (cB ⟨idx, l'.succ⟩) := hadj_BR.2
    have h0X : cB ⟨idx, 0⟩ ∉ ctx.X := fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩)
    have hlX : cB ⟨idx, l'.succ⟩ ∉ ctx.X := fun h => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l'.succ, h⟩)
    by_cases hK : ∃ K ∈ ctx.Ks, cB ⟨idx, 0⟩ ∈ K ∧ cB ⟨idx, l'.succ⟩ ∈ K
    · rcases hK with ⟨K, hKm, h0, hl⟩
      by_cases hKs : K = w.K_star
      · subst hKs; exact Or.inr (Or.inr (Or.inl ⟨h0, hl⟩))
      · by_cases hK1 : K ∈ w.Ks₁
        · exact absurd ⟨hG, Or.inl ⟨K, hK1, h0, hl⟩⟩ hnotR
        · have hK2 : K ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hKs, List.mem_toFinset.mpr hKm⟩, hK1⟩
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, hK2, l', h0, hl⟩) hnotK2
    · have hH : ctx.H.Adj (cB ⟨idx, 0⟩) (cB ⟨idx, l'.succ⟩) :=
        ⟨(delIntEdgesList_adj_iff ..).mpr ⟨hG, fun K hKm h0l => hK ⟨K, hKm, h0l.1, h0l.2⟩⟩, h0X, hlX⟩
      by_cases h0Z : cB ⟨idx, 0⟩ ∈ Z
      · have h0notSR : cB ⟨idx, 0⟩ ∉ S_R := fun h => hnotR ⟨hG, Or.inr (Or.inl ⟨hH, Or.inl h⟩)⟩
        exact Or.inl (Finset.mem_sdiff.mpr ⟨h0Z, h0notSR⟩)
      · by_cases hlZ : cB ⟨idx, l'.succ⟩ ∈ Z
        · have hlnotSR : cB ⟨idx, l'.succ⟩ ∉ S_R := fun h => hnotR ⟨hG, Or.inr (Or.inl ⟨hH, Or.inr h⟩)⟩
          exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨hlZ, hlnotSR⟩))
        · have hH0 : H₀.Adj (cB ⟨idx, 0⟩) (cB ⟨idx, l'.succ⟩) := ⟨hH, h0Z, hlZ⟩
          have hnotER : s(cB ⟨idx, 0⟩, cB ⟨idx, l'.succ⟩) ∉ E_R := fun h => hnotR ⟨hG, Or.inr (Or.inr h)⟩
          exact Or.inr (Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hH0, hnotER⟩)))
  obtain ⟨cB', hcB'_cov⟩ := hcb_b'
  let G_sub : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => (ctx.G \ R).Adj u v ∧
      (u ∈ Z \ S_R ∨ v ∈ Z \ S_R ∨ (u ∈ w.K_star ∧ v ∈ w.K_star) ∨ s(u, v) ∈ H₀.edgeFinset \ E_R)
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with hu | hv | ⟨h0, hl⟩ | hE
      · exact Or.inr (Or.inl hu)
      · exact Or.inl hv
      · exact Or.inr (Or.inr (Or.inl ⟨hl, h0⟩))
      · exact Or.inr (Or.inr (Or.inr (by rwa [Sym2.eq_swap])))⟩⟩
    loopless := ⟨fun x h => (ctx.G \ R).loopless.irrefl x h.1⟩
  }
  let cB'' : (starForestL w.b').Copy G_sub := {
    toHom := {
      toFun := fun p => cB' p
      map_rel' := fun {p q} hpq => by
        have hadj := cB'.toHom.map_rel hpq
        refine ⟨hadj, ?_⟩
        cases p with | mk i r => cases q with | mk j s =>
        rcases hpq with ⟨hne, h12⟩
        have hij : i = j := by rcases h12 with ⟨h, _⟩ | ⟨h, _⟩; exact h; exact h.symm
        subst hij
        have h0 : r.val = 0 ∨ s.val = 0 := by rcases h12 with ⟨_, h⟩ | ⟨_, h⟩; exact h; exact h.symm
        rcases h0 with hr0 | hs0
        · have hr : r = 0 := Fin.ext hr0
          have hs_ne : s ≠ 0 := fun hs => hne (by subst hr hs; rfl)
          obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero hs_ne
          subst hr; exact hcB'_cov i l
        · have hs : s = 0 := Fin.ext hs0
          have hr_ne : r ≠ 0 := fun hr => hne (by subst hr hs; rfl)
          obtain ⟨l, rfl⟩ := Fin.eq_succ_of_ne_zero hr_ne
          subst hs
          rcases hcB'_cov i l with hu | hv | ⟨h0, hl⟩ | hE
          · exact Or.inr (Or.inl hu)
          · exact Or.inl hv
          · exact Or.inr (Or.inr (Or.inl ⟨hl, h0⟩))
          · exact Or.inr (Or.inr (Or.inr (by rwa [Sym2.eq_swap])))
    }
    injective' := cB'.injective
  }
  have hbound := (copy_ks_h0_bounds hH₀_deg w.hb' cB'' (Z \ S_R) {w.K_star}
    (by simp) (H₀.edgeFinset \ E_R) (fun _ he => (Finset.mem_sdiff.mp he).1) (fun _ _ h => by
      rcases h.2 with hu | hv | ⟨h0, hl⟩ | hE
      · exact Or.inl hu
      · exact Or.inr (Or.inl hv)
      · exact Or.inr (Or.inr (Or.inl ⟨w.K_star, Finset.mem_singleton_self _, h0, hl⟩))
      · exact Or.inr (Or.inr (Or.inr hE)))).2.2
  rw [Finset.sum_singleton, w.hK_card] at hbound
  have hZs_card : (Z \ S_R).card = Z.card - S_R.card := Finset.card_sdiff_of_subset hSR_sub
  have hEs_card : (H₀.edgeFinset \ E_R).card = H₀.edgeFinset.card - E_R.card := Finset.card_sdiff_of_subset hER_sub
  have hy2_drop := countGe2_drop_le_excessSum_drop w.hb' (Z \ S_R).card
  by_cases hZs : Z.card + 2 ≤ w.a'.length
  · left; refine ⟨hZs, ?_⟩
    have hmin : min (w.a'.length - 1) Z.card = Z.card := min_eq_right (by omega)
    omega
  · right; refine ⟨by omega, ?_⟩
    have hmin : min (w.a'.length - 1) Z.card = w.a'.length - 1 := min_eq_left (by omega)
    omega
end Erdos561
end Mod164
section Mod165
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma nat_zt2_split {t w_star x2 y2 z2 b_star : ℕ}
    (ht : w_star + 1 ≤ t) (hx : 1 ≤ x2) (hb : 2 * x2 ≤ b_star + 2)
    (h : 2 * (t - w_star + x2 - 1) + (y2 - z2) ≤ 2 * z2 + 1 + (b_star - 2 * (x2 - 1))) :
    2 * t + 4 * x2 + y2 ≤ 2 * w_star + 5 + b_star + 3 * z2 ∧
    2 * t + 4 * x2 ≤ 2 * w_star + 5 + b_star + 2 * z2 := by omega
private lemma nat_s11_bstar_ge {w_star b_star x2 y2 tau11 : ℕ}
    (hx : x2 ≤ 2 * w_star + 1) (hb : x2 ≤ b_star + 1)
    (hS11 : x2 ≤ tau11 ∨ 3 * y2 ≤ (2 * w_star + 1 - (x2 - 1 - tau11)) + (b_star - (x2 - 1 - tau11))) :
    x2 ≤ tau11 + 1 ∨ 3 * y2 + 2 * x2 ≤ 2 * w_star + b_star + 3 + 2 * tau11 := by
  by_cases h1 : x2 ≤ tau11 + 1
  · exact Or.inl h1
  · rcases hS11 with hle | hy
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
private lemma tauAB_le_of_le {N : ℕ} (H : SimpleGraph (Fin N)) {α₁ α₂ β₁ β₂ : ℕ}
    (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) : tauAB H α₂ β₂ ≤ tauAB H α₁ β₁ := by
  obtain ⟨S, ⟨R, hR, hRdeg, hBdeg⟩, hcard⟩ := exists_min_tauAB H α₁ β₁
  rw [← hcard]
  exact Nat.sInf_le ⟨S, rfl, ⟨R, hR, fun v => le_trans (hRdeg v) hα, fun v => le_trans (hBdeg v) hβ⟩⟩
private lemma sub1_bstar_ge_2s_arith
    (w_star b_star s t x2 x3 y2 B e0 z2 z3 tau11 f3 fM : ℕ)
    (h3b : 3 * b_star + 1 ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s) (hx3_le_x2 : x3 ≤ x2) (hsEa : s + x2 + x3 ≤ w_star)
    (ht_gt : w_star + 1 ≤ t) (hb_ge : 2 * s ≤ b_star + 2)
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (_hx2_le_z2 : x2 ≤ z2) (_hs_ZH0 : s ≤ z2 + e0 + 1)
    (hS11 : x2 ≤ tau11 ∨ 3 * y2 ≤ (2 * w_star + 1 - (x2 - 1 - tau11)) + (b_star - (x2 - 1 - tau11)))
    (h2tau : 2 * tau11 ≤ z2 + z3 + e0)
    (hZt2 : 2 * (t - w_star + x2 - 1) + (y2 - z2) ≤ 2 * z2 + 1 + (b_star - 2 * (x2 - 1)))
    (hcopy : (z2 + 2 ≤ s ∧ 2 * s + 2 * t + y2 ≤ 2 * w_star + 3 + b_star + 2 * e0 + 2 * z2) ∨
      (s ≤ z2 + 1 ∧ 3 * s + 2 * t + y2 ≤ 2 * w_star + 4 + b_star + 2 * e0 + 3 * z2))
    (hf3_or : f3 + w_star + 1 ≤ x2 + y2 ∨ (f3 ≤ z3 ∧ f3 + w_star + 1 ≤ x3 + t))
    (hfM_cases : (fM + w_star + 1 ≤ x3 + y2) ∨
      (∃ x4 x5 : ℕ, x5 ≤ x4 ∧ x4 ≤ x3 ∧ s + x2 + x3 + x4 + x5 ≤ w_star ∧
        w_star + 2 ≤ x5 + y2 ∧ fM + 2 * w_star + 2 ≤ x3 + x5 + 2 * y2) ∨
      (∃ x4 x5 : ℕ, x5 ≤ x4 ∧ x4 ≤ x3 ∧ s + x2 + x3 + x4 + x5 ≤ w_star ∧
        w_star + 2 ≤ x5 + y2 ∧ fM + 2 * w_star + 3 + s + x2 ≤ 3 * y2 ∧ fM + 3 * w_star + 3 ≤ 3 * x3 + 3 * y2) ∨
      (∃ x4 x5 : ℕ, x5 ≤ x4 ∧ x4 ≤ x3 ∧ s + x2 + x3 + x4 + x5 ≤ w_star ∧
        w_star + 2 ≤ x5 + y2 ∧ fM + 3 * w_star + 4 + s + x2 ≤ 4 * y2))
    (hB0_gap : t + 2 * y2 + B + 2 * w_star + 2 < 2 * s + t + y2 + f3 + fM + 2 * w_star + 1)
    (hfe' : z2 + z3 + B + w_star + 1 < s + y2 + f3 + fM)
    (hfs' : e0 + 2 * z2 + z3 + B + 2 * w_star + 2 < 2 * s + t + y2 + f3 + fM) :
    False := by
  obtain ⟨hZt2a, hZt2b⟩ := nat_zt2_split ht_gt hx2_pos (by linarith only [hx2_le_s, hb_ge]) hZt2
  have hS11' := nat_s11_bstar_ge (by linarith only [hsEa]) (by linarith only [hx2_le_s, hb_ge]) hS11
  rcases hf3_or with hf3_22 | ⟨hf3_z3, hf3_31⟩
  · rcases hfM_cases with hM1 | ⟨x4, x5, hx54, hx43, hsx5, hw5, hM2⟩ | ⟨_, _, _, _, _, _, hM3, _⟩ | ⟨_, _, _, _, _, _, hM4⟩
    · rcases hS11' with hle_tau | hy2_1
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_ge, hy2_q2,
          hle_tau, h2tau, hZt2a, hZt2b, hf3_22, hM1, hB0_gap, hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_ge, hy2_q2,
          hy2_1, h2tau, hZt2a, hZt2b, hf3_22, hM1, hB0_gap, hfs']
    · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hx54, hx43, hsx5, hb_ge, hy2_q2, hw5, hf3_22, hM2, hB0_gap]
    · linarith only [h3b, hB2, hx2_le_s, hsEa, hb_ge, hy2_q2, hf3_22, hM3, hB0_gap]
    · linarith only [h3b, hB2, hx2_le_s, hsEa, hb_ge, hy2_q2, hf3_22, hM4, hB0_gap]
  · rcases hcopy with ⟨_, hc1⟩ | ⟨_, hc2⟩
    · rcases hfM_cases with hM1 | ⟨x4, x5, hx54, hx43, hsx5, hw5, hM2⟩ | ⟨x4, x5, hx54, hx43, hsx5, hw5, hM3a, hM3b⟩ | ⟨x4, x5, hx54, hx43, hsx5, hw5, hM4⟩
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_ge, hy2_q2,
          hZt2a, hZt2b, hc1, hf3_z3, hf3_31, hM1, hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hx54, hx43, hsx5, ht_gt, hb_ge, hy2_q2, hw5,
          hZt2a, hZt2b, hc1, hf3_z3, hf3_31, hM2, hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hx54, hx43, hsx5, ht_gt, hb_ge, hy2_q2, hw5,
          hZt2a, hZt2b, hc1, hf3_z3, hf3_31, hM3a, hM3b, hB0_gap, hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hx54, hx43, hsx5, ht_gt, hb_ge, hy2_q2, hw5,
          hZt2a, hZt2b, hc1, hf3_z3, hf3_31, hM4, hB0_gap, hfe', hfs']
    · rcases hfM_cases with hM1 | ⟨x4, x5, hx54, hx43, hsx5, hw5, hM2⟩ | ⟨x4, x5, hx54, hx43, hsx5, hw5, hM3a, hM3b⟩ | ⟨x4, x5, hx54, hx43, hsx5, hw5, hM4⟩
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hb_ge, hy2_q2,
          hZt2a, hZt2b, hc2, hf3_z3, hf3_31, hM1, hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hx54, hx43, hsx5, ht_gt, hb_ge, hy2_q2, hw5,
          hZt2a, hZt2b, hc2, hf3_z3, hf3_31, hM2, hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hx54, hx43, hsx5, ht_gt, hb_ge, hy2_q2, hw5,
          hZt2a, hZt2b, hc2, hf3_z3, hf3_31, hM3a, hM3b, hB0_gap, hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hx54, hx43, hsx5, ht_gt, hb_ge, hy2_q2, hw5,
          hZt2a, hZt2b, hc2, hf3_z3, hf3_31, hM4, hB0_gap, hfe', hfs']
private lemma Sub1Ctx.hsx5_of_ge6 (S : Sub1Ctx) {h : ℕ} (hh6 : 6 ≤ h) (hhD : h ≤ S.ctx.D)
    (hgt : S.ctx.Δ < layerW S.ctx.F h)
    (hle : layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' (h - 1) + countGe S.w.b' 2 - 1)) :
    S.w.a'.length + countGe S.w.a' 2 + countGe S.w.a' 3 + countGe S.w.a' 4 + countGe S.w.a' 5 ≤ S.w.w_star ∧
    S.w.w_star + 2 ≤ countGe S.w.a' 5 + countGe S.w.b' 2 := by
  have hsub5 : ({1, 2, 3, 4, 5} : Finset ℕ) ⊆ Finset.Icc 1 S.ctx.D := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hle5 := Finset.sum_le_sum_of_subset hsub5 (f := fun k => countGe S.w.a' k)
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, countGe_one_eq_length S.w.ha'] at hle5
  have hSa := S.sum_a'_Icc
  have hsEa := S.hsEa
  have hant : countGe S.w.a' (h - 1) ≤ countGe S.w.a' 5 := countGe_antitone_nat S.w.a' (by omega)
  exact ⟨by omega, by omega⟩
private lemma Sub1Ctx.m24_cases (S : Sub1Ctx) (M : Finset ℕ) (hM_sub : M ⊆ Finset.Icc 4 S.ctx.D)
    (hM_ne : M.Nonempty) (hM_ne45 : M ≠ {4, 5})
    (hM_gt : ∀ h ∈ M, S.ctx.Δ < layerW S.ctx.F h)
    (hM_le : ∀ h ∈ M, layerW S.ctx.F h + S.w.w_star ≤
      S.ctx.Δ + (countGe S.w.a' (h - 1) + countGe S.w.b' 2 - 1)) :
    ((∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + S.w.w_star + 1 ≤ countGe S.w.a' 3 + countGe S.w.b' 2) ∨
    (∃ x4 x5 : ℕ, x5 ≤ x4 ∧ x4 ≤ countGe S.w.a' 3 ∧
      S.w.a'.length + countGe S.w.a' 2 + countGe S.w.a' 3 + x4 + x5 ≤ S.w.w_star ∧
      S.w.w_star + 2 ≤ x5 + countGe S.w.b' 2 ∧
      (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + 2 * S.w.w_star + 2 ≤
        countGe S.w.a' 3 + x5 + 2 * countGe S.w.b' 2) ∨
    (∃ x4 x5 : ℕ, x5 ≤ x4 ∧ x4 ≤ countGe S.w.a' 3 ∧
      S.w.a'.length + countGe S.w.a' 2 + countGe S.w.a' 3 + x4 + x5 ≤ S.w.w_star ∧
      S.w.w_star + 2 ≤ x5 + countGe S.w.b' 2 ∧
      (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + 2 * S.w.w_star + 3 + S.w.a'.length + countGe S.w.a' 2 ≤
        3 * countGe S.w.b' 2 ∧
      (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + 3 * S.w.w_star + 3 ≤
        3 * countGe S.w.a' 3 + 3 * countGe S.w.b' 2) ∨
    (∃ x4 x5 : ℕ, x5 ≤ x4 ∧ x4 ≤ countGe S.w.a' 3 ∧
      S.w.a'.length + countGe S.w.a' 2 + countGe S.w.a' 3 + x4 + x5 ≤ S.w.w_star ∧
      S.w.w_star + 2 ≤ x5 + countGe S.w.b' 2 ∧
      (∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ)) + 3 * S.w.w_star + 4 + S.w.a'.length + countGe S.w.a' 2 ≤
        4 * countGe S.w.b' 2) := by
  have hD5 := S.ctx.hD5
  have h3b := S.h3b
  have hb4 := S.hb4
  have hy2 := S.hy_q (by decide : 2 ≤ 2) (by omega)
  have hy2_le : countGe S.w.b' 2 ≤ S.w.w_star + 1 := by omega
  obtain ⟨hM_ea, hM_c3⟩ := S.sum_M24_card_le M hM_sub hM_gt hM_le
  by_cases hc1 : M.card = 1
  · rw [hc1, one_mul, one_mul] at hM_c3; exact Or.inl hM_c3
  · have hge2 : 2 ≤ M.card := by have := Finset.card_pos.mpr hM_ne; omega
    have hex6 : ∃ h ∈ M, 6 ≤ h := by
      by_contra hno; push Not at hno
      have hsub45 : M ⊆ {4, 5} := fun x hx => by
        have h4 := (Finset.mem_Icc.mp (hM_sub hx)).1
        have hlt := hno x hx
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hcard45 : ({4, 5} : Finset ℕ).card = 2 := by decide
      exact hM_ne45 (Finset.eq_of_subset_of_card_le hsub45 (by omega))
    obtain ⟨h6, hh6M, hh6⟩ := hex6
    obtain ⟨hsum5, hw5⟩ := S.hsx5_of_ge6 hh6 (Finset.mem_Icc.mp (hM_sub hh6M)).2 (hM_gt h6 hh6M) (hM_le h6 hh6M)
    by_cases hc2 : M.card = 2
    · obtain ⟨a, b, hab, hMab⟩ := Finset.card_eq_two.mp hc2
      have haM : a ∈ M := by rw [hMab]; exact Finset.mem_insert_self a {b}
      have hbM : b ∈ M := by rw [hMab]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      have ha4 := (Finset.mem_Icc.mp (hM_sub haM)).1
      have hb4' := (Finset.mem_Icc.mp (hM_sub hbM)).1
      have hfa := hM_le a haM
      have hfb := hM_le b hbM
      have hgta := hM_gt a haM
      have hgtb := hM_gt b hbM
      have hsum_ab : ∑ h ∈ M, (layerW S.ctx.F h - S.ctx.Δ) =
          (layerW S.ctx.F a - S.ctx.Δ) + (layerW S.ctx.F b - S.ctx.Δ) := by rw [hMab, Finset.sum_pair hab]
      refine Or.inr (Or.inl ⟨countGe S.w.a' 4, countGe S.w.a' 5,
        countGe_antitone_nat S.w.a' (by decide), countGe_antitone_nat S.w.a' (by decide), hsum5, hw5, ?_⟩)
      rw [hsum_ab]
      have h6ab : 6 ≤ a ∨ 6 ≤ b := by
        rw [hMab] at hh6M; rcases Finset.mem_insert.mp hh6M with rfl | hb'
        · exact Or.inl hh6
        · rw [Finset.mem_singleton.mp hb'] at hh6; exact Or.inr hh6
      rcases h6ab with ha6 | hb6
      · have := countGe_antitone_nat S.w.a' (by omega : 5 ≤ a - 1)
        have := countGe_antitone_nat S.w.a' (by omega : 3 ≤ b - 1); omega
      · have := countGe_antitone_nat S.w.a' (by omega : 3 ≤ a - 1)
        have := countGe_antitone_nat S.w.a' (by omega : 5 ≤ b - 1); omega
    · by_cases hc3 : M.card = 3
      · rw [hc3] at hM_ea hM_c3
        refine Or.inr (Or.inr (Or.inl ⟨countGe S.w.a' 4, countGe S.w.a' 5,
          countGe_antitone_nat S.w.a' (by decide), countGe_antitone_nat S.w.a' (by decide), hsum5, hw5,
          by omega, by omega⟩))
      · have hc4 : 4 ≤ M.card := by omega
        have h4d : 4 * (S.w.w_star + 1 - countGe S.w.b' 2) ≤
            M.card * (S.w.w_star + 1 - countGe S.w.b' 2) := Nat.mul_le_mul_right _ hc4
        exact Or.inr (Or.inr (Or.inr ⟨countGe S.w.a' 4, countGe S.w.a' 5,
          countGe_antitone_nat S.w.a' (by decide), countGe_antitone_nat S.w.a' (by decide), hsum5, hw5, by omega⟩))
lemma Sub1Ctx.bstar_ge_2s_close (S : Sub1Ctx)
    {h₁ : ℕ} (hh₁ : h₁ ∈ Finset.Icc 2 S.ctx.D) (hnotZO₁ : ¬ IsZOCovered S.ctx h₁)
    (hgt₁ : S.ctx.Δ + (countGe S.w.b' h₁ - (S.w.w_star + 1 - S.w.a'.length)) < layerW S.ctx.F h₁)
    (hb_ge : 2 * (S.w.a'.length - 1) ≤ S.w.b_star) :
    S.ctx.Goal := by
  have hD5 := S.ctx.hD5
  have h3b := S.h3b
  have hb4 := S.hb4
  have h3b' : 3 * S.w.b_star + 1 ≤ 2 * S.w.w_star := by omega
  have hb_ge' : 2 * S.w.a'.length ≤ S.w.b_star + 2 := by omega
  have hB2 := S.hB2
  have hy2 := S.hy_q (by decide : 2 ≤ 2) (by omega)
  have hy3 := S.hy_q (by decide : 2 ≤ 3) (by omega)
  have hs_pos : 1 ≤ S.w.a'.length := isValidSeq_length_pos S.w.ha'
  have hsy3_le : S.w.a'.length + countGe S.w.b' 3 ≤ S.w.w_star + 1 := by omega
  have hf2_ss : layerW S.ctx.F 2 + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' 2 - 1) := by
    by_contra hnot
    have h2_ZO : IsZOCovered S.ctx 2 := by
      by_contra hnot2
      obtain ⟨U2, V2, hU2, hV2, hUV2, hle2⟩ :=
        fitBdry_nonZO_uv_of_noRedFB S.htop.hk0 S.w S.hnoRedFB (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hnot2
      have hU1 : U2 = 1 := by omega
      have hV2' : V2 = 2 := by omega
      rw [hU1, hV2', countGe_one_eq_length S.w.ha'] at hle2; exact hnot hle2
    have hh₀3 : 3 ≤ S.h₀ := by
      have := S.w.hh_bounds.1; by_contra hlt; exact S.hnotZO₀ ((by omega : S.h₀ = 2) ▸ h2_ZO)
    have hWh₀ := S.w.hWh_sub_Δ.1
    have hWh₀_gt : S.ctx.Δ < layerW S.ctx.F S.h₀ := by
      by_contra hle; exact S.hnotZO₀ ⟨0, S.h₀ - 1, by omega, Or.inl rfl, by omega⟩
    have hv_eq : S.w.v = S.h₀ := by have := S.w.huv; have := S.hu1; omega
    have hx_len : S.w.x_u = S.w.a'.length := by
      dsimp only [TrappedWitness.x_u]; rw [S.hu1, countGe_one_eq_length S.w.ha']
    have hy_ant : S.w.y_v ≤ countGe S.w.b' 3 := by
      dsimp only [TrappedWitness.y_v]; rw [hv_eq]; exact countGe_antitone_nat S.w.b' hh₀3
    omega
  let M₂₄ := (Finset.Icc 4 S.ctx.D).filter (fun h => ¬ IsZOCovered S.ctx h)
  have hM_sub : M₂₄ ⊆ Finset.Icc 4 S.ctx.D := Finset.filter_subset ..
  by_cases hM_empty : M₂₄ = ∅
  · have h4_ss : ∀ h ∈ Finset.Icc 4 S.ctx.D, ¬ IsZOCovered S.ctx h →
        layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1) := fun h hh hnot => by
      have hmem : h ∈ M₂₄ := Finset.mem_filter.mpr ⟨hh, hnot⟩
      rw [hM_empty] at hmem; exact absurd hmem (Finset.notMem_empty h)
    have hh₁3 : h₁ = 3 := by
      have := (Finset.mem_Icc.mp hh₁).1
      by_contra hne
      by_cases h2 : h₁ = 2
      · subst h2; omega
      · have := h4_ss h₁ (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hh₁).2⟩) hnotZO₁; omega
    subst hh₁3
    have hf3_le : layerW S.ctx.F 3 + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' 2 + countGe S.w.b' 2 - 1) := by
      obtain ⟨U3, V3, hU3, hV3, hUV3, hle3⟩ :=
        fitBdry_nonZO_uv_of_noRedFB S.htop.hk0 S.w S.hnoRedFB (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) hnotZO₁
      by_cases hU1 : U3 = 1
      · have hV3' : V3 = 3 := by omega
        rw [hU1, hV3', countGe_one_eq_length S.w.ha'] at hle3; omega
      · have hU2 : U3 = 2 := by omega
        have hV2 : V3 = 2 := by omega
        rw [hU2, hV2] at hle3; exact hle3
    exact fitBdry_sub1_Mbad3_close S.ctx S.htop S.w S.hfitA S.hb_notfit S.ht_gt S.hb4
      S.hnoRedFB S.hy_le_q hf2_ss hf3_le hgt₁ h4_ss
  · have hM_ne : M₂₄.Nonempty := Finset.nonempty_iff_ne_empty.mpr hM_empty
    have hM_gt : ∀ h ∈ M₂₄, S.ctx.Δ < layerW S.ctx.F h := fun h hh => by
      have hnot := (Finset.mem_filter.mp hh).2
      have h4 := (Finset.mem_Icc.mp (hM_sub hh)).1
      by_contra hle; exact hnot ⟨0, h - 1, by omega, Or.inl rfl, by omega⟩
    have hM_spec : ∀ h ∈ M₂₄,
        layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' (h - 1) + countGe S.w.b' 2 - 1) ∧
        S.w.w_star + 2 ≤ countGe S.w.a' 3 + countGe S.w.b' 2 := fun h hh => by
      rcases Finset.mem_filter.mp hh with ⟨hhI, hnot⟩
      have h4 := (Finset.mem_Icc.mp hhI).1
      have hy_ant : countGe S.w.b' h ≤ countGe S.w.b' 3 := countGe_antitone_nat S.w.b' (by omega)
      have hviol : ¬ (layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1)) := by
        intro hle; exact hnot ⟨0, h - 1, by omega, Or.inl rfl, by omega⟩
      rcases S.viol_classify hhI hnot hviol with ⟨rfl, hle4, _⟩ | ⟨rfl, hle5, _⟩ | hres
      · have := S.hx2_le_s; exfalso; exact hnot ⟨0, 3, rfl, Or.inl rfl, by omega⟩
      · have := S.hx2_le_s
        have : countGe S.w.b' 4 ≤ countGe S.w.b' 3 := countGe_antitone_nat S.w.b' (by decide)
        exfalso; exact hnot ⟨0, 4, rfl, Or.inl rfl, by omega⟩
      · exact hres
    obtain ⟨h0M, hh0M⟩ := hM_ne
    have hw_x3y2 : S.w.w_star + 2 ≤ countGe S.w.a' 3 + countGe S.w.b' 2 := (hM_spec h0M hh0M).2
    have hx32 : countGe S.w.a' 3 ≤ countGe S.w.a' 2 := countGe_antitone_nat S.w.a' (by decide)
    have hx2_pos : 1 ≤ countGe S.w.a' 2 := by omega
    by_contra hnotGoal
    change ¬ ((∑ h ∈ Finset.Icc 1 S.ctx.D, layerW S.ctx.F h) + S.ctx.need ≤ S.ctx.G.edgeSet.ncard) at hnotGoal
    push Not at hnotGoal
    obtain ⟨Z, Z₃, z, E_tri, _, _, hH₀_deg, hZ_ge2, hz2_eq, he_peel, h2tau,
      hEtri_sub, _, htau_le_z, hhit_le_z⟩ :=
      peel_deg_gt_1_layers_z2_tri (by omega : 3 ≤ S.ctx.D) S.ctx.H S.ctx.hdegH
    have hx2_le_z2 : countGe S.w.a' 2 ≤ Z.card := fitBdry_x2_le_Z_card S.w S.hb_notfit Z hH₀_deg
    have hS11 := fitBdry_tau11_S11_red S.w hx2_pos (by have := S.w.hK_card; have := S.hfitA; have := S.hx2_le_s; omega)
    have hZt2 := fitBdry_Z_card_tight_unified S.w S.ht_gt hx2_pos Z z hH₀_deg hZ_ge2 hhit_le_z
      {2} (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [Finset.sum_singleton, hz2_eq] at hZt2
    have hcopy := fitBdry_copy_bstar_ge_2s S.w S.hb_notfit Z hH₀_deg
    obtain ⟨zB, htau_zB, hB0_raw⟩ := fitBdry_t_2y2_sum_y4_le S.w hx2_pos ∅ (Finset.empty_subset _)
    simp only [Finset.sum_empty, Finset.sdiff_empty, add_zero] at hB0_raw
    have hEtri_le_e0 : E_tri.card ≤ (deleteVertsEdges S.ctx.H Z).edgeSet.ncard := by
      have h1 := Finset.card_le_card hEtri_sub
      have h2 : (deleteVertsEdges S.ctx.H Z).edgeFinset.card = (deleteVertsEdges S.ctx.H Z).edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
      omega
    have hf1_H0 := fitBdry_f1_le_Z_H0 S.ctx Z
    have hW1 := fitBdry_k0_W1_le S.w S.htop.hk0
    have hs_ZH0 : S.w.a'.length ≤ Z.card + (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + 1 := by
      have := fitBdry_notfit_implies_s_le_ZH₀ S.w S.hb_notfit Z; omega
    have hf3_or : (layerW S.ctx.F 3 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 2 + countGe S.w.b' 2 ∨
        ((layerW S.ctx.F 3 - S.ctx.Δ) ≤ z 3 ∧
          (layerW S.ctx.F 3 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 3 + S.w.b'.length) := by
      by_cases hZO3 : IsZOCovered S.ctx 3
      · rcases hZO3 with ⟨α, β, hsum, hzo, hle⟩
        have hf3z : layerW S.ctx.F 3 - S.ctx.Δ ≤ z 3 := by
          have := htau_le_z 3 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) α β hsum hzo; omega
        by_cases hpos3 : S.ctx.Δ < layerW S.ctx.F 3
        · obtain ⟨U3, V3, hU3, hV3, hUV3, hle3⟩ :=
            fitBdry_k0_UV_le S.w S.htop.hk0 (by decide : 1 ≤ 3) (by omega)
          have hcases : (U3 = 1 ∧ V3 = 3) ∨ (U3 = 2 ∧ V3 = 2) ∨ (U3 = 3 ∧ V3 = 1) := by omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [countGe_one_eq_length S.w.ha'] at hle3; omega
          · exact Or.inl (by omega)
          · rw [countGe_one_eq_length S.w.hb'] at hle3; exact Or.inr ⟨hf3z, by omega⟩
        · exact Or.inl (by omega)
      · obtain ⟨U3, V3, hU3, hV3, hUV3, hle3⟩ :=
          fitBdry_nonZO_uv_of_noRedFB S.htop.hk0 S.w S.hnoRedFB (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) hZO3
        by_cases hU1 : U3 = 1
        · have hV3' : V3 = 3 := by omega
          rw [hU1, hV3', countGe_one_eq_length S.w.ha'] at hle3
          exfalso; exact hZO3 ⟨0, 2, rfl, Or.inl rfl, by omega⟩
        · have hU2 : U3 = 2 := by omega
          have hV2 : V3 = 2 := by omega
          rw [hU2, hV2] at hle3; exact Or.inl (by omega)
    have hsum_U4_z : ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, layerW S.ctx.F h ≤
        (Finset.Icc 4 S.ctx.D \ M₂₄).card * S.ctx.Δ + ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, z h := by
      have hper : ∀ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, layerW S.ctx.F h ≤ S.ctx.Δ + z h := fun h hh => by
        rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotM⟩
        have hZO : IsZOCovered S.ctx h := by by_contra hnot; exact hnotM (Finset.mem_filter.mpr ⟨hhI, hnot⟩)
        rcases hZO with ⟨α, β, hsum, hzo, hle⟩
        have hh2 : h ∈ Finset.Icc 2 S.ctx.D := Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhI).1; omega, (Finset.mem_Icc.mp hhI).2⟩
        exact le_trans hle (Nat.add_le_add_left (htau_le_z h hh2 α β hsum hzo) _)
      calc ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, layerW S.ctx.F h
          ≤ ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, (S.ctx.Δ + z h) := Finset.sum_le_sum hper
        _ = (Finset.Icc 4 S.ctx.D \ M₂₄).card * S.ctx.Δ + ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, z h := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsum_U4_zB : ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, layerW S.ctx.F h ≤
        (Finset.Icc 4 S.ctx.D \ M₂₄).card * S.ctx.Δ + ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, zB h := by
      have hper : ∀ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, layerW S.ctx.F h ≤ S.ctx.Δ + zB h := fun h hh => by
        rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotM⟩
        have hZO : IsZOCovered S.ctx h := by by_contra hnot; exact hnotM (Finset.mem_filter.mpr ⟨hhI, hnot⟩)
        rcases hZO with ⟨α, β, hsum, hzo, hle⟩
        exact le_trans hle (Nat.add_le_add_left (htau_zB h hhI α β hsum hzo) _)
      calc ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, layerW S.ctx.F h
          ≤ ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, (S.ctx.Δ + zB h) := Finset.sum_le_sum hper
        _ = (Finset.Icc 4 S.ctx.D \ M₂₄).card * S.ctx.Δ + ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, zB h := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hsplit_1 : ∑ h ∈ Finset.Icc 1 S.ctx.D, layerW S.ctx.F h =
        layerW S.ctx.F 1 + layerW S.ctx.F 2 + layerW S.ctx.F 3 +
        (∑ h ∈ M₂₄, layerW S.ctx.F h) + ∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, layerW S.ctx.F h := by
      have h1 : Finset.Icc 1 S.ctx.D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 S.ctx.D))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 := Finset.sum_sdiff (f := fun h => layerW S.ctx.F h) hM_sub
      rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
    have hcard_4 : M₂₄.card + (Finset.Icc 4 S.ctx.D \ M₂₄).card = S.ctx.D - 3 := by
      have := Finset.card_sdiff_add_card_eq_card hM_sub; rw [Nat.card_Icc] at this; omega
    have hD_mul : S.ctx.Δ + S.ctx.Δ + S.ctx.Δ + M₂₄.card * S.ctx.Δ + (Finset.Icc 4 S.ctx.D \ M₂₄).card * S.ctx.Δ =
        S.ctx.D * S.ctx.Δ := by
      have h3 : 3 + M₂₄.card + (Finset.Icc 4 S.ctx.D \ M₂₄).card = S.ctx.D := by omega
      calc S.ctx.Δ + S.ctx.Δ + S.ctx.Δ + M₂₄.card * S.ctx.Δ + (Finset.Icc 4 S.ctx.D \ M₂₄).card * S.ctx.Δ
          = (3 + M₂₄.card + (Finset.Icc 4 S.ctx.D \ M₂₄).card) * S.ctx.Δ := by ring
        _ = S.ctx.D * S.ctx.Δ := by rw [h3]
    have hpeel_split : (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + 2 * Z.card + z 3 +
        (∑ h ∈ M₂₄, z h) + (∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, z h) = S.ctx.H.edgeSet.ncard := by
      have h1 : Finset.Icc 2 S.ctx.D = insert 2 (insert 3 (Finset.Icc 4 S.ctx.D)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : ∑ h ∈ Finset.Icc 2 S.ctx.D, z h = z 2 + z 3 + ∑ h ∈ Finset.Icc 4 S.ctx.D, z h := by
        rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
      have h3 := Finset.sum_sdiff (f := z) hM_sub; omega
    have hzB_split : (∑ h ∈ M₂₄, zB h) + (∑ h ∈ Finset.Icc 4 S.ctx.D \ M₂₄, zB h) =
        ∑ h ∈ Finset.Icc 4 S.ctx.D, zB h := by
      have := Finset.sum_sdiff (f := zB) hM_sub; omega
    have hBonus : S.ctx.need + S.ctx.Bonus = S.ctx.E_const := by
      have := S.ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
    have he : S.ctx.D * S.ctx.Δ + S.ctx.E_const + S.ctx.H.edgeSet.ncard ≤ S.ctx.G.edgeSet.ncard := S.ctx.he_tot
    have hsum_M_W : ∑ h ∈ M₂₄, layerW S.ctx.F h ≤
        M₂₄.card * S.ctx.Δ + ∑ h ∈ M₂₄, (layerW S.ctx.F h - S.ctx.Δ) := by
      calc ∑ h ∈ M₂₄, layerW S.ctx.F h
          ≤ ∑ h ∈ M₂₄, (S.ctx.Δ + (layerW S.ctx.F h - S.ctx.Δ)) := Finset.sum_le_sum (fun _ _ => by omega)
        _ = M₂₄.card * S.ctx.Δ + ∑ h ∈ M₂₄, (layerW S.ctx.F h - S.ctx.Δ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hf3_w : layerW S.ctx.F 3 ≤ S.ctx.Δ + (layerW S.ctx.F 3 - S.ctx.Δ) := le_add_tsub
    have hW1' : layerW S.ctx.F 1 + S.w.w_star + 1 ≤ S.ctx.Δ + S.w.a'.length + S.w.b'.length := by
      have h1 : 1 ≤ S.ctx.Δ + S.w.a'.length + S.w.b'.length := by linarith only [hs_pos]
      linarith only [hW1, Nat.sub_add_cancel h1]
    have hf2_ss' : layerW S.ctx.F 2 + S.w.w_star + 1 ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' 2) := by
      have h1 : 1 ≤ S.w.a'.length + countGe S.w.b' 2 := by linarith only [hs_pos]
      linarith only [hf2_ss, Nat.sub_add_cancel h1]
    have h2tau' : 2 * tauAB S.ctx.H 1 1 ≤ Z.card + z 3 + (deleteVertsEdges S.ctx.H Z).edgeSet.ncard := by
      linarith only [h2tau, hEtri_le_e0]
    by_cases hM45 : M₂₄ = {4, 5}
    · have h5M : 5 ∈ M₂₄ := by rw [hM45]; simp
      have h4M : 4 ∈ M₂₄ := by rw [hM45]; simp
      have h4_le := (hM_spec 4 h4M).1
      have h5_le := (hM_spec 5 h5M).1
      have h5gt := hM_gt 5 h5M
      have hyl : countGe S.w.b' 2 ≤ S.w.w_star := by linarith only [hy2, h3b', hb4]
      have hx4_pos : 1 ≤ countGe S.w.a' 4 := by
        by_contra h0; push Not at h0
        have h0' : countGe S.w.a' 4 = 0 := Nat.lt_one_iff.mp h0
        change layerW S.ctx.F 5 + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' 4 + countGe S.w.b' 2 - 1) at h5_le
        rw [h0', zero_add] at h5_le
        have hsub : countGe S.w.b' 2 - 1 ≤ countGe S.w.b' 2 := Nat.sub_le ..
        linarith only [h5_le, h5gt, hyl, hsub]
      have h5_tau : layerW S.ctx.F 5 - S.ctx.Δ ≤ tauAB S.ctx.H 3 1 := by
        have ht := fitBdry_tau_uv_dominates_ge5 S.htop S.w S.hsEa (by decide : 2 ≤ 4) (by decide : 2 ≤ 2)
          (by decide : 5 ≤ 4 + 2) hx4_pos
        change countGe S.w.a' 4 + countGe S.w.b' 2 - 1 - S.w.w_star ≤ tauAB S.ctx.H 3 1 at ht
        change layerW S.ctx.F 5 + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' 4 + countGe S.w.b' 2 - 1) at h5_le
        have hle_sub : layerW S.ctx.F 5 - S.ctx.Δ ≤ countGe S.w.a' 4 + countGe S.w.b' 2 - 1 - S.w.w_star :=
          Nat.sub_le_of_le_add (by linarith only [h5_le, Nat.le_add_of_sub_le (le_rfl : countGe S.w.a' 4 + countGe S.w.b' 2 - 1 - S.w.w_star ≤ _)])
        exact le_trans hle_sub ht
      have h5_tau0 : tauAB S.ctx.H 3 1 ≤ tauAB S.ctx.H 3 0 := tauAB_le_of_le S.ctx.H le_rfl (Nat.zero_le 1)
      have h5_z4 : layerW S.ctx.F 5 - S.ctx.Δ ≤ z 4 :=
        le_trans h5_tau (le_trans h5_tau0 (htau_le_z 4 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) 3 0 rfl (Or.inr (Or.inl rfl))))
      have h5_zB4 : layerW S.ctx.F 5 - S.ctx.Δ ≤ zB 4 :=
        le_trans h5_tau (le_trans h5_tau0 (htau_zB 4 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) 3 0 rfl (Or.inr (Or.inl rfl))))
      have hsum_M45 : ∑ h ∈ M₂₄, (layerW S.ctx.F h - S.ctx.Δ) =
          (layerW S.ctx.F 4 - S.ctx.Δ) + (layerW S.ctx.F 5 - S.ctx.Δ) := by rw [hM45, Finset.sum_pair (by decide)]
      have hz_M45 : z 4 ≤ ∑ h ∈ M₂₄, z h := by rw [hM45, Finset.sum_pair (by decide)]; exact Nat.le_add_right ..
      have hzB_M45 : zB 4 ≤ ∑ h ∈ M₂₄, zB h := by rw [hM45, Finset.sum_pair (by decide)]; exact Nat.le_add_right ..
      have h4_f : (layerW S.ctx.F 4 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 3 + countGe S.w.b' 2 := by
        have h4gt := hM_gt 4 h4M
        have h1 : 1 ≤ countGe S.w.a' 3 + countGe S.w.b' 2 := by linarith only [hw_x3y2]
        change layerW S.ctx.F 4 + S.w.w_star ≤ S.ctx.Δ + (countGe S.w.a' 3 + countGe S.w.b' 2 - 1) at h4_le
        linarith only [h4_le, h4gt, Nat.sub_add_cancel (le_of_lt h4gt), Nat.sub_add_cancel h1]
      exact sub1_bstar_ge_2s_arith S.w.w_star S.w.b_star S.w.a'.length S.w.b'.length
        (countGe S.w.a' 2) (countGe S.w.a' 3) (countGe S.w.b' 2) S.ctx.Bonus
        (deleteVertsEdges S.ctx.H Z).edgeSet.ncard Z.card (z 3) (tauAB S.ctx.H 1 1)
        (layerW S.ctx.F 3 - S.ctx.Δ) (layerW S.ctx.F 4 - S.ctx.Δ)
        h3b' hB2 hx2_pos S.hx2_le_s hx32 S.hsx2x3 S.ht_gt hb_ge' hy2 hx2_le_z2 hs_ZH0
        hS11 h2tau' hZt2 hcopy hf3_or (Or.inl h4_f)
        (by linarith only [hnotGoal, he, hBonus, hsplit_1, hD_mul, hsum_M_W, hsum_U4_zB,
            hW1', hf2_ss', hf3_w, hB0_raw, hzB_split, hsum_M45, h5_zB4, hzB_M45])
        (by linarith only [hnotGoal, he, hBonus, hsplit_1, hD_mul, hsum_M_W, hsum_U4_z,
            hf1_H0, hf2_ss', hf3_w, hpeel_split, hsum_M45, h5_z4, hz_M45])
        (by linarith only [hnotGoal, he, hBonus, hsplit_1, hD_mul, hsum_M_W, hsum_U4_z,
            hW1', hf2_ss', hf3_w, hpeel_split, hsum_M45, h5_z4, hz_M45])
    · have hfM_cases := S.m24_cases M₂₄ hM_sub ⟨h0M, hh0M⟩ hM45 hM_gt (fun h hh => (hM_spec h hh).1)
      exact sub1_bstar_ge_2s_arith S.w.w_star S.w.b_star S.w.a'.length S.w.b'.length
        (countGe S.w.a' 2) (countGe S.w.a' 3) (countGe S.w.b' 2) S.ctx.Bonus
        (deleteVertsEdges S.ctx.H Z).edgeSet.ncard Z.card (z 3) (tauAB S.ctx.H 1 1)
        (layerW S.ctx.F 3 - S.ctx.Δ) (∑ h ∈ M₂₄, (layerW S.ctx.F h - S.ctx.Δ))
        h3b' hB2 hx2_pos S.hx2_le_s hx32 S.hsx2x3 S.ht_gt hb_ge' hy2 hx2_le_z2 hs_ZH0
        hS11 h2tau' hZt2 hcopy hf3_or hfM_cases
        (by linarith only [hnotGoal, he, hBonus, hsplit_1, hD_mul, hsum_M_W, hsum_U4_zB,
            hW1', hf2_ss', hf3_w, hB0_raw, hzB_split, Nat.zero_le (∑ h ∈ M₂₄, zB h)])
        (by linarith only [hnotGoal, he, hBonus, hsplit_1, hD_mul, hsum_M_W, hsum_U4_z,
            hf1_H0, hf2_ss', hf3_w, hpeel_split, Nat.zero_le (∑ h ∈ M₂₄, z h)])
        (by linarith only [hnotGoal, he, hBonus, hsplit_1, hD_mul, hsum_M_W, hsum_U4_z,
            hW1', hf2_ss', hf3_w, hpeel_split, Nat.zero_le (∑ h ∈ M₂₄, z h)])
end Erdos561
end Mod165
section Mod166
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma tauAB_le_of_le_d {N : ℕ} (H : SimpleGraph (Fin N)) {α₁ α₂ β₁ β₂ : ℕ}
    (hα : α₁ ≤ α₂) (hβ : β₁ ≤ β₂) : tauAB H α₂ β₂ ≤ tauAB H α₁ β₁ := by
  obtain ⟨S, ⟨R, hR, hRdeg, hBdeg⟩, hcard⟩ := exists_min_tauAB H α₁ β₁
  rw [← hcard]
  exact Nat.sInf_le ⟨S, rfl, ⟨R, hR, fun v => le_trans (hRdeg v) hα, fun v => le_trans (hBdeg v) hβ⟩⟩
lemma nat_T4_cases {D Y4 S4 Z4 T4c w_star b_star s : ℕ} {y : ℕ → ℕ}
    (T4 : Finset ℕ) (_hT4_sub : T4 ⊆ Finset.Icc 4 D)
    (hY4_eq : Y4 = ∑ h ∈ T4, y h)
    (hy4_q4 : 5 * y 4 ≤ 2 * w_star + 1 + b_star)
    (hy_ant : ∀ h ∈ T4, y h ≤ y 4)
    (hT4c_eq : T4c = T4.card * (w_star + 1 - s))
    (hs_le : s ≤ w_star)
    (hS4_0 : T4 = ∅ → S4 = 0 ∧ Z4 = 0) :
    (Y4 = 0 ∧ S4 = 0 ∧ Z4 = 0) ∨
    (5 * Y4 ≤ 2 * w_star + 1 + b_star ∧ T4c + s = w_star + 1) ∨
    2 * w_star + 2 ≤ T4c + 2 * s := by
  by_cases h0 : T4 = ∅
  · obtain ⟨hS0, hZ0⟩ := hS4_0 h0
    rw [h0, Finset.sum_empty] at hY4_eq
    exact Or.inl ⟨hY4_eq, hS0, hZ0⟩
  · by_cases h1 : T4.card = 1
    · obtain ⟨h, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.sum_singleton] at hY4_eq
      rw [Finset.card_singleton, one_mul] at hT4c_eq
      have hyh := hy_ant h (Finset.mem_singleton_self h)
      exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · have hge2 : 2 ≤ T4.card := by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0); omega
      have h2mul : 2 * (w_star + 1 - s) ≤ T4.card * (w_star + 1 - s) := Nat.mul_le_mul_right _ hge2
      exact Or.inr (Or.inr (by omega))
private lemma nat_sub_add_le_d {a b c d : ℕ} (h : a + (b - c) ≤ d) : a + b ≤ d + c := by omega
private lemma nat_acc1_base_d {s t y2 z2 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : 2 * (s + t - 1) + (y2 - (z2 - (s - 1))) + S4 + 2 * ktri ≤ 2 * w_star + 1 + 2 * (e0 + z2)) :
    2 * (s + t) + y2 + s + S4 + 2 * ktri ≤ 2 * w_star + 4 + 2 * e0 + 3 * z2 ∧
    2 * (s + t) + S4 + 2 * ktri ≤ 2 * w_star + 3 + 2 * e0 + 2 * z2 := by omega
private lemma nat_acc3_base_d {s t y2 z2 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : s + t - 1 + 2 * (y2 - (z2 - (s - 1))) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2) :
    s + t + 2 * y2 + 2 * s + S4 + ktri ≤ 2 * w_star + 4 + e0 + 3 * z2 ∧
    s + t + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 := by omega
private lemma nat_acc3_lt_base_d {s t y2 z2 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (h : s + t - 1 + 2 * y2 + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2) :
    s + t + 2 * y2 + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 := by omega
private lemma nat_acc1_y3_d {s t y2 y3 z2 z3 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : 2 * (s + t - 1) + (y2 - (z2 - (s - 1))) + (y3 - z3) + S4 + 2 * ktri ≤ 2 * w_star + 1 + 2 * (e0 + z2)) :
    2 * (s + t) + y2 + s + y3 + S4 + 2 * ktri ≤ 2 * w_star + 4 + 2 * e0 + 3 * z2 + z3 ∧
    2 * (s + t) + y3 + S4 + 2 * ktri ≤ 2 * w_star + 3 + 2 * e0 + 2 * z2 + z3 ∧
    2 * (s + t) + y2 + s + S4 + 2 * ktri ≤ 2 * w_star + 4 + 2 * e0 + 3 * z2 ∧
    2 * (s + t) + S4 + 2 * ktri ≤ 2 * w_star + 3 + 2 * e0 + 2 * z2 := by
  have h' : 2 * (s + t - 1) + (y2 - (z2 - (s - 1))) + ((y3 - z3) + S4) + 2 * ktri ≤
      2 * w_star + 1 + 2 * (e0 + z2) := by linarith only [h]
  obtain ⟨ha, hb⟩ := nat_acc1_base_d hs hsZ h'
  have ha1 : (2 * (s + t) + y2 + s + S4 + 2 * ktri) + (y3 - z3) ≤ 2 * w_star + 4 + 2 * e0 + 3 * z2 := by linarith only [ha]
  have hb1 : (2 * (s + t) + S4 + 2 * ktri) + (y3 - z3) ≤ 2 * w_star + 3 + 2 * e0 + 2 * z2 := by linarith only [hb]
  have ha' := nat_sub_add_le_d ha1
  have hb' := nat_sub_add_le_d hb1
  exact ⟨by linarith only [ha'], by linarith only [hb'], by linarith only [ha], by linarith only [hb]⟩
private lemma nat_acc3_y3_d {s t y2 y3 z2 z3 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s) (hsZ : s - 1 ≤ z2)
    (h : s + t - 1 + 2 * (y2 - (z2 - (s - 1))) + (y3 - z3) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2) :
    s + t + 2 * y2 + 2 * s + y3 + S4 + ktri ≤ 2 * w_star + 4 + e0 + 3 * z2 + z3 ∧
    s + t + y3 + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 + z3 ∧
    s + t + 2 * y2 + 2 * s + S4 + ktri ≤ 2 * w_star + 4 + e0 + 3 * z2 ∧
    s + t + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 := by
  have h' : s + t - 1 + 2 * (y2 - (z2 - (s - 1))) + ((y3 - z3) + S4) + ktri ≤
      2 * w_star + 1 + e0 + z2 := by linarith only [h]
  obtain ⟨ha, hb⟩ := nat_acc3_base_d hs hsZ h'
  have ha1 : (s + t + 2 * y2 + 2 * s + S4 + ktri) + (y3 - z3) ≤ 2 * w_star + 4 + e0 + 3 * z2 := by linarith only [ha]
  have hb1 : (s + t + S4 + ktri) + (y3 - z3) ≤ 2 * w_star + 2 + e0 + z2 := by linarith only [hb]
  have ha' := nat_sub_add_le_d ha1
  have hb' := nat_sub_add_le_d hb1
  exact ⟨by linarith only [ha'], by linarith only [hb'], by linarith only [ha], by linarith only [hb]⟩
private lemma nat_acc3_y3_lt_d {s t y2 y3 z2 z3 S4 ktri w_star e0 : ℕ}
    (hs : 1 ≤ s)
    (h : s + t - 1 + 2 * y2 + (y3 - z3) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2) :
    s + t + 2 * y2 + y3 + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 + z3 ∧
    s + t + 2 * y2 + S4 + ktri ≤ 2 * w_star + 2 + e0 + z2 := by
  have h' : s + t - 1 + 2 * y2 + ((y3 - z3) + S4) + ktri ≤ 2 * w_star + 1 + e0 + z2 := by linarith only [h]
  have h1 := nat_acc3_lt_base_d hs h'
  have h1' : (s + t + 2 * y2 + S4 + ktri) + (y3 - z3) ≤ 2 * w_star + 2 + e0 + z2 := by linarith only [h1]
  have h2 := nat_sub_add_le_d h1'
  exact ⟨by linarith only [h2], by linarith only [h1]⟩
lemma nat_zt3_no_sub {t w_star x2 y3 z3 S4 z2 : ℕ}
    (ht : w_star + 1 ≤ t) (hx : 1 ≤ x2)
    (h : 2 * (t - w_star + x2 - 1) + (y3 - z3) + S4 ≤ 2 * z2 + 1) :
    2 * t + 2 * x2 + y3 + S4 ≤ 2 * w_star + 3 + 2 * z2 + z3 ∧
    2 * t + 2 * x2 + S4 ≤ 2 * w_star + 3 + 2 * z2 := by omega
private lemma sub1_Mge3_gen_hsZ
    (w_star b_star s t x2 x3 y2 y3 y4 B e0 z2 z3 ktri S4 Z4 Y4 T4c f2 f3 f4 f5 fM : ℕ)
    (h3b : 3 * b_star + 1 ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s) (hsEa : s + x2 + x3 ≤ w_star)
    (ht_gt : w_star + 1 ≤ t)
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hy3_q3 : 4 * y3 ≤ 2 * w_star + 1 + b_star)
    (hy4_q4 : 5 * y4 ≤ 2 * w_star + 1 + b_star)
    (hy3_le_y2 : y3 ≤ y2)
    (hw_x2y3 : w_star + 2 ≤ x2 + y3)
    (hY4_le : Y4 ≤ S4 + Z4) (hz3_le_z2 : z3 ≤ z2)
    (hY4_T4c : 5 * Y4 ≤ 8 * T4c)
    (hT4c_or : Y4 = 0 ∨ w_star + 1 ≤ s + T4c)
    (hf2_le : f2 + w_star + 1 ≤ s + y2 ∨ (f2 ≤ z2 ∧ f2 + w_star + 1 ≤ t + x2))
    (hf3_le : f3 + w_star + 1 ≤ x2 + y2 ∨ f3 + w_star + 1 ≤ s + y3 ∨ (f3 ≤ z3 ∧ f3 + w_star + 1 ≤ x3 + t ∧ (f2 + w_star + 1 ≤ s + y2 ∨ (w_star + 2 ≤ s + y4 ∧ w_star + 1 ≤ s + T4c))))
    (hf4_uv : f4 + w_star + 1 ≤ x2 + y3) (hf4_z3 : f4 ≤ z3)
    (hf5_le : f5 = 0 ∨ f5 + w_star + 1 ≤ x2 + y4)
    (hfM_le : fM = 0 ∨ (fM + s + x2 + 1 ≤ y2 ∧ s + x2 + x3 ≤ w_star ∧ x3 ≤ x2))
    (hZt3 : 2 * t + 2 * x2 + y3 + S4 ≤ 2 * w_star + 3 + 2 * z2 + z3)
    (hZt3b : 2 * t + 2 * x2 + S4 ≤ 2 * w_star + 3 + 2 * z2)
    (hsZ : s - 1 ≤ z2)
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - (s - 1))) + (y3 - z3) + S4 + 2 * ktri ≤
      2 * w_star + 1 + 2 * (e0 + z2))
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - (s - 1))) + (y3 - z3) + S4 + ktri ≤
      2 * w_star + 1 + e0 + z2)
    (hfe' : z2 + z3 + Z4 + B + T4c < f2 + f3 + f4 + f5 + fM + Y4)
    (hfs' : e0 + 2 * z2 + z3 + Z4 + B + w_star + 1 + T4c < s + t + f2 + f3 + f4 + f5 + fM + Y4) :
    False := by
  have hs_pos : 1 ≤ s := le_trans hx2_pos hx2_le_s
  obtain ⟨h1a, h1b, h1d, h1c⟩ := nat_acc1_y3_d hs_pos hsZ hacc1
  obtain ⟨h3a, h3b', h3d, h3c⟩ := nat_acc3_y3_d hs_pos hsZ hacc3
  have hz_ge : s ≤ z2 + 1 := by omega
  rcases hf2_le with hf2_ss | ⟨hf2_z, hf2_21⟩
  · rcases hf3_le with hf3_22 | hf3_13 | ⟨hf3_z3, hf3_31, _⟩
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · rcases hT4c_or with hY0 | hTc
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
              hY0, hf2_ss, hf3_22, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
              hY4_le, hTc, hf2_ss, hf3_22, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_ss, hf3_22, hf4_uv, hf4_z3, hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_ss, hf3_22, hf4_uv, hf4_z3, hf5'', hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_ss, hf3_22, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_ss, hf3_13, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_ss, hf3_13, hf4_uv, hf4_z3, hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_ss, hf3_13, hf4_uv, hf4_z3, hf5'', hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_ss, hf3_13, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hz3_le_z2,
            hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hz3_le_z2,
            hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hz3_le_z2,
            hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hf5'', hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hz3_le_z2,
            hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
  · rcases hf3_le with hf3_22 | hf3_13 | ⟨hf3_z3, hf3_31, hsy4_or⟩
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_22, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_22, hf4_uv, hf4_z3, hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_22, hf4_uv, hf4_z3, hf5'', hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_22, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_13, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_13, hf4_uv, hf4_z3, hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_13, hf4_uv, hf4_z3, hf5'', hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_13, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
    · rcases hsy4_or with hf2_ss | ⟨hw_sy4, hTc⟩
      · rcases hf5_le with rfl | hf5''
        · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hz3_le_z2,
              hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hz3_le_z2,
              hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hz3_le_z2,
              hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hf5'', hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hz3_le_z2,
              hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
      · rcases hf5_le with rfl | hf5''
        · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hy3_le_y2, hw_x2y3, hw_sy4, hTc, hz3_le_z2,
              hY4_le, hY4_T4c, hf2_z, hf2_21, hf3_z3, hf3_31, hf4_uv, hf4_z3, hZt3, hZt3b, h1a, h1b, h1c, h1d, h3a, h3b', h3c, h3d, hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hy3_le_y2, hw_x2y3, hw_sy4, hTc, hz3_le_z2,
              hY4_le, hY4_T4c, hf2_z, hf2_21, hf3_z3, hf3_31, hf4_uv, hf4_z3, hfM', hsx3, hZt3, hZt3b, h1a, h1b, h1c, h1d, h3a, h3b', h3c, h3d, hz_ge, hfe', hfs']
        · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hy3_le_y2, hw_x2y3, hw_sy4, hTc, hz3_le_z2,
              hY4_le, hY4_T4c, hf2_z, hf2_21, hf3_z3, hf3_31, hf4_uv, hf4_z3, hf5'', hZt3, hZt3b, h1a, h1b, h1c, h1d, h3a, h3b', h3c, h3d, hz_ge, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hy3_le_y2, hw_x2y3, hw_sy4, hTc, hz3_le_z2,
              hY4_le, hY4_T4c, hf2_z, hf2_21, hf3_z3, hf3_31, hf4_uv, hf4_z3, hf5'', hfM', hsx3, hZt3, hZt3b, h1a, h1b, h1c, h1d, h3a, h3b', h3c, h3d, hz_ge, hfe', hfs']
private lemma sub1_Mge3_gen_lt
    (w_star b_star s t x2 x3 y2 y3 y4 B e0 z2 z3 ktri S4 Z4 Y4 T4c f2 f3 f4 f5 fM : ℕ)
    (h3b : 3 * b_star + 1 ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s) (hsEa : s + x2 + x3 ≤ w_star)
    (ht_gt : w_star + 1 ≤ t)
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hy3_q3 : 4 * y3 ≤ 2 * w_star + 1 + b_star)
    (hy4_q4 : 5 * y4 ≤ 2 * w_star + 1 + b_star)
    (hy3_le_y2 : y3 ≤ y2) (hy4_le_y3 : y4 ≤ y3)
    (hw_x2y3 : w_star + 2 ≤ x2 + y3)
    (hY4_le : Y4 ≤ S4 + Z4) (hz3_le_z2 : z3 ≤ z2)
    (hf2_le : f2 + w_star + 1 ≤ s + y2 ∨ (f2 ≤ z2 ∧ f2 + w_star + 1 ≤ t + x2))
    (hf3_le : f3 + w_star + 1 ≤ x2 + y2 ∨ f3 + w_star + 1 ≤ s + y3 ∨ (f3 ≤ z3 ∧ f3 + w_star + 1 ≤ x3 + t ∧ (f2 + w_star + 1 ≤ s + y2 ∨ (w_star + 2 ≤ s + y4 ∧ w_star + 1 ≤ s + T4c))))
    (hf4_uv : f4 + w_star + 1 ≤ x2 + y3)
    (hf5_le : f5 = 0 ∨ f5 + w_star + 1 ≤ x2 + y4)
    (hfM_le : fM = 0 ∨ (fM + s + x2 + 1 ≤ y2 ∧ s + x2 + x3 ≤ w_star ∧ x3 ≤ x2))
    (hZt3 : 2 * t + 2 * x2 + y3 + S4 ≤ 2 * w_star + 3 + 2 * z2 + z3)
    (hZt3b : 2 * t + 2 * x2 + S4 ≤ 2 * w_star + 3 + 2 * z2)
    (hacc3 : s + t - 1 + 2 * y2 + (y3 - z3) + S4 + ktri ≤ 2 * w_star + 1 + e0 + z2)
    (hfe' : z2 + z3 + Z4 + B + T4c < f2 + f3 + f4 + f5 + fM + Y4)
    (hfs' : e0 + 2 * z2 + z3 + Z4 + B + w_star + 1 + T4c < s + t + f2 + f3 + f4 + f5 + fM + Y4) :
    False := by
  have hs_pos : 1 ≤ s := le_trans hx2_pos hx2_le_s
  obtain ⟨h3, h3c⟩ := nat_acc3_y3_lt_d hs_pos hacc3
  rcases hf2_le with hf2_ss | ⟨hf2_z, hf2_21⟩
  · rcases hf3_le with hf3_22 | hf3_13 | ⟨hf3_z3, hf3_31, _⟩
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_ss, hf3_22, hf4_uv, hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_ss, hf3_22, hf4_uv, hfM', hsx3, hZt3, h3, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_ss, hf3_22, hf4_uv, hf5'', hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_ss, hf3_22, hf4_uv, hf5'', hfM', hsx3, hZt3, h3, hfe', hfs']
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_ss, hf3_13, hf4_uv, hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_ss, hf3_13, hf4_uv, hfM', hsx3, hZt3, h3, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_ss, hf3_13, hf4_uv, hf5'', hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_ss, hf3_13, hf4_uv, hf5'', hfM', hsx3, hZt3, h3, hfe', hfs']
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hz3_le_z2,
            hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hz3_le_z2,
            hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hfM', hsx3, hZt3, h3, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hz3_le_z2,
            hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf5'', hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hz3_le_z2,
            hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf5'', hfM', hsx3, hZt3, h3, hfe', hfs']
  · rcases hf3_le with hf3_22 | hf3_13 | ⟨hf3_z3, hf3_31, hsy4_or⟩
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_22, hf4_uv, hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_22, hf4_uv, hfM', hsx3, hZt3, h3, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_22, hf4_uv, hf5'', hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_22, hf4_uv, hf5'', hfM', hsx3, hZt3, h3, hfe', hfs']
    · rcases hf5_le with rfl | hf5''
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_13, hf4_uv, hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_13, hf4_uv, hfM', hsx3, hZt3, h3, hfe', hfs']
      · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_13, hf4_uv, hf5'', hZt3, h3, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3,
            hY4_le, hf2_z, hf2_21, hf3_13, hf4_uv, hf5'', hfM', hsx3, hZt3, h3, hfe', hfs']
    · rcases hsy4_or with hf2_ss | ⟨hw_sy4, _⟩
      · rcases hf5_le with rfl | hf5''
        · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hz3_le_z2, hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hZt3, h3, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x2y3, hz3_le_z2, hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hfM', hsx3, hZt3, h3, hfe', hfs']
        · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hz3_le_z2, hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf5'', hZt3, h3, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x2y3, hz3_le_z2, hY4_le, hf2_ss, hf3_z3, hf3_31, hf4_uv, hf5'', hfM', hsx3, hZt3, h3, hfe', hfs']
      · rcases hf5_le with rfl | hf5''
        · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hy3_le_y2, hy4_le_y3, hw_x2y3, hw_sy4, hz3_le_z2, hY4_le, hf2_z, hf2_21, hf3_z3, hf3_31, hf4_uv, hZt3, hZt3b, h3, h3c, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hy3_le_y2, hy4_le_y3, hw_x2y3, hw_sy4, hz3_le_z2, hY4_le, hf2_z, hf2_21, hf3_z3, hf3_31, hf4_uv, hfM', hsx3, hZt3, hZt3b, h3, h3c, hfe', hfs']
        · rcases hfM_le with rfl | ⟨hfM', hsx3, _⟩
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hy3_le_y2, hy4_le_y3, hw_x2y3, hw_sy4, hz3_le_z2, hY4_le, hf2_z, hf2_21, hf3_z3, hf3_31, hf4_uv, hf5'', hZt3, hZt3b, h3, h3c, hfe', hfs']
          · linarith only [h3b, hB2, hx2_le_s, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hy3_le_y2, hy4_le_y3, hw_x2y3, hw_sy4, hz3_le_z2, hY4_le, hf2_z, hf2_21, hf3_z3, hf3_31, hf4_uv, hf5'', hfM', hsx3, hZt3, hZt3b, h3, h3c, hfe', hfs']
lemma sub1_Mge3_gen_arith
    (w_star b_star s t x2 x3 y2 y3 y4 B e0 z2 z3 ktri S4 Z4 Y4 T4c f2 f3 f4 f5 fM : ℕ)
    (h3b : 3 * b_star + 1 ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s) (hsEa : s + x2 + x3 ≤ w_star)
    (ht_gt : w_star + 1 ≤ t)
    (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hy3_q3 : 4 * y3 ≤ 2 * w_star + 1 + b_star)
    (hy4_q4 : 5 * y4 ≤ 2 * w_star + 1 + b_star)
    (hy3_le_y2 : y3 ≤ y2) (hy4_le_y3 : y4 ≤ y3)
    (hw_x2y3 : w_star + 2 ≤ x2 + y3)
    (hY4_le : Y4 ≤ S4 + Z4) (hz3_le_z2 : z3 ≤ z2)
    (hY4_T4c : 5 * Y4 ≤ 8 * T4c)
    (hT4c_or : Y4 = 0 ∨ w_star + 1 ≤ s + T4c)
    (hf2_le : f2 + w_star + 1 ≤ s + y2 ∨ (f2 ≤ z2 ∧ f2 + w_star + 1 ≤ t + x2))
    (hf3_le : f3 + w_star + 1 ≤ x2 + y2 ∨ f3 + w_star + 1 ≤ s + y3 ∨ (f3 ≤ z3 ∧ f3 + w_star + 1 ≤ x3 + t ∧ (f2 + w_star + 1 ≤ s + y2 ∨ (w_star + 2 ≤ s + y4 ∧ w_star + 1 ≤ s + T4c))))
    (hf4_le : f4 = 0 ∨ (f4 + w_star + 1 ≤ x2 + y3 ∧ f4 ≤ z3))
    (hf5_le : f5 = 0 ∨ f5 + w_star + 1 ≤ x2 + y4)
    (hfM_le : fM = 0 ∨ (fM + s + x2 + 1 ≤ y2 ∧ s + x2 + x3 ≤ w_star ∧ x3 ≤ x2)) :
    (hx3_le_x2 : x3 ≤ x2) →
    (hZt3 : 2 * t + 2 * x2 + y3 + S4 ≤ 2 * w_star + 3 + 2 * z2 + z3) →
    (hZt3b : 2 * t + 2 * x2 + S4 ≤ 2 * w_star + 3 + 2 * z2) →
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + 2 * ktri ≤
      2 * w_star + 1 + 2 * (e0 + z2)) →
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + ktri ≤
      2 * w_star + 1 + e0 + z2) →
    (hfe' : z2 + z3 + Z4 + B + T4c < f2 + f3 + f4 + f5 + fM + Y4) →
    (hfs' : e0 + 2 * z2 + z3 + Z4 + B + w_star + 1 + T4c < s + t + f2 + f3 + f4 + f5 + fM + Y4) →
    False := by
  intro _ hZt3 hZt3b hacc1 hacc3 hfe' hfs'
  have hf4_uv : f4 + w_star + 1 ≤ x2 + y3 := by rcases hf4_le with rfl | ⟨h, _⟩; linarith only [hw_x2y3]; exact h
  have hf4_z3 : f4 ≤ z3 := by rcases hf4_le with rfl | ⟨_, h⟩; exact Nat.zero_le _; exact h
  by_cases hsZ : s - 1 ≤ z2
  · rw [min_eq_left hsZ] at hacc1 hacc3
    exact sub1_Mge3_gen_hsZ w_star b_star s t x2 x3 y2 y3 y4 B e0 z2 z3 ktri S4 Z4 Y4 T4c f2 f3 f4 f5 fM
      h3b hB2 hx2_pos hx2_le_s hsEa ht_gt hy2_q2 hy3_q3 hy4_q4 hy3_le_y2 hw_x2y3 hY4_le hz3_le_z2 hY4_T4c hT4c_or
      hf2_le hf3_le hf4_uv hf4_z3 hf5_le hfM_le hZt3 hZt3b hsZ hacc1 hacc3 hfe' hfs'
  · rw [min_eq_right (le_of_not_ge hsZ), Nat.sub_self, Nat.sub_zero] at hacc3
    exact sub1_Mge3_gen_lt w_star b_star s t x2 x3 y2 y3 y4 B e0 z2 z3 ktri S4 Z4 Y4 T4c f2 f3 f4 f5 fM
      h3b hB2 hx2_pos hx2_le_s hsEa ht_gt hy2_q2 hy3_q3 hy4_q4 hy3_le_y2 hy4_le_y3 hw_x2y3 hY4_le hz3_le_z2
      hf2_le hf3_le hf4_uv hf5_le hfM_le hZt3 hZt3b hacc3 hfe' hfs'
private lemma nat_Z_unif_d {t w_star x2 y3 z3 S4 z2 b_star : ℕ}
    (ht : w_star + 1 ≤ t) (hx : 1 ≤ x2)
    (h : 2 * (t - w_star + x2 - 1) + (y3 - z3) + S4 ≤ 2 * z2 + 1 + (b_star - 2 * (x2 - 1))) :
    (2 * t + 2 * x2 + y3 + S4 ≤ 2 * w_star + 3 + 2 * z2 + z3 ∧
      2 * t + 2 * x2 + S4 ≤ 2 * w_star + 3 + 2 * z2) ∨
    (2 * x2 ≤ b_star + 2 ∧
      2 * t + 4 * x2 + y3 + S4 ≤ 2 * w_star + 5 + b_star + 2 * z2 + z3 ∧
      2 * t + 4 * x2 + S4 ≤ 2 * w_star + 5 + b_star + 2 * z2) := by
  by_cases hbx : 2 * (x2 - 1) ≤ b_star
  · right; exact ⟨by omega, by omega, by omega⟩
  · left; exact ⟨by omega, by omega⟩
lemma sub1_M24_f3other_arith {P : Prop}
    (w_star b_star s t x2 x3 y2 y3 y4 B e0 z2 z3 ktri S4 Z4 Y4 T4c f2 f3 fM : ℕ)
    (h3b : 3 * b_star + 1 ≤ 2 * w_star) (hB2 : 2 ≤ B)
    (hx2_pos : 1 ≤ x2) (hx2_le_s : x2 ≤ s) (hx3_le_x2 : x3 ≤ x2) (hsEa : s + x2 + x3 ≤ w_star)
    (ht_gt : w_star + 1 ≤ t) (hy2_q2 : 3 * y2 ≤ 2 * w_star + 1 + b_star)
    (hy3_q3 : 4 * y3 ≤ 2 * w_star + 1 + b_star) (hy4_q4 : 5 * y4 ≤ 2 * w_star + 1 + b_star) :
    (hy3_le_y2 : y3 ≤ y2) → (hy4_le_y3 : y4 ≤ y3) →
    (hw_x3y2 : w_star + 2 ≤ x3 + y2) →
    (hY4_le : Y4 ≤ S4 + Z4) → (hY4_T4c : 5 * Y4 ≤ 12 * T4c) → (hx2_le_z2 : x2 ≤ z2) → (hz3_le_z2 : z3 ≤ z2) →
    (hZ_unif : 2 * (t - w_star + x2 - 1) + (y3 - z3) + S4 ≤ 2 * z2 + 1 + (b_star - 2 * (x2 - 1))) →
    (hf2_le : f2 + w_star + 1 ≤ s + y2 ∨ (f2 ≤ z2 ∧ f2 + w_star + 1 ≤ t + x2)) →
    (hf3_le : f3 + w_star + 1 ≤ s + y3 ∨ (P ∧ f3 ≤ z3 ∧ f3 + w_star + 1 ≤ x3 + t ∧ (f2 + w_star + 1 ≤ s + y2 ∨ w_star + 2 ≤ s + y4))) →
    (hfM : fM + s + x2 + 1 ≤ y2) →
    (hacc1 : 2 * (s + t - 1) + (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + 2 * ktri ≤
      2 * w_star + 1 + 2 * (e0 + z2)) →
    (hacc3 : s + t - 1 + 2 * (y2 - (z2 - min (s - 1) z2)) + (y3 - z3) + S4 + ktri ≤
      2 * w_star + 1 + e0 + z2) →
    (hfe' : z2 + z3 + Z4 + B + T4c < f2 + f3 + fM + Y4) →
    (hfs' : e0 + 2 * z2 + z3 + Z4 + B + w_star + 1 + T4c < s + t + f2 + f3 + fM + Y4) →
    (hzo23_open : P → ¬ (f2 + w_star + 1 ≤ s + y2) → s - 1 ≤ z2 → False) →
    False := by
  intro _ _ hw_x3y2 hY4_le hY4_T4c hx2_le_z2 _ hZ_unif hf2_le hf3_le hfM hacc1 hacc3 hfe' hfs' hzo23_open
  have hs_pos : 1 ≤ s := le_trans hx2_pos hx2_le_s
  have hZu := nat_Z_unif_d ht_gt hx2_pos hZ_unif
  by_cases hsZ : s - 1 ≤ z2
  · rw [min_eq_left hsZ] at hacc1 hacc3
    obtain ⟨h1a, h1b, h1d, h1c⟩ := nat_acc1_y3_d hs_pos hsZ hacc1
    obtain ⟨h3a, h3b', h3d, h3c⟩ := nat_acc3_y3_d hs_pos hsZ hacc3
    have hz_ge : s ≤ z2 + 1 := by omega
    rcases hf2_le with hf2_ss | ⟨hf2_z, hf2_21⟩
    · rcases hf3_le with hf3_13 | ⟨_, hf3_z3, hf3_31, _⟩
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x3y2,
          hY4_le, hx2_le_z2, hf2_ss, hf3_13, hfM, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x3y2,
          hY4_le, hY4_T4c, hx2_le_z2, hf2_ss, hf3_z3, hf3_31, hfM, h1a, h1b, h1c, h1d, h3a, h3b', h3c, h3d, hz_ge, hfe', hfs']
    · rcases hf3_le with hf3_13 | ⟨hP, hf3_z3, hf3_31, hsy4_or⟩
      · rcases hZu with ⟨hZu1, _⟩ | ⟨_, hZu2, _⟩
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x3y2,
            hY4_le, hY4_T4c, hx2_le_z2, hZu1, hf2_z, hf2_21, hf3_13, hfM, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x3y2,
            hY4_le, hY4_T4c, hx2_le_z2, hZu2, hf2_z, hf2_21, hf3_13, hfM, h1a, h1b, h3a, h3b', hz_ge, hfe', hfs']
      · rcases hsy4_or with hf2_ss | _
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x3y2,
            hY4_le, hY4_T4c, hx2_le_z2, hf2_ss, hf3_z3, hf3_31, hfM, h1a, h1b, h1c, h1d, h3a, h3b', h3c, h3d, hz_ge, hfe', hfs']
        · by_cases hf2_ss : f2 + w_star + 1 ≤ s + y2
          · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x3y2,
              hY4_le, hY4_T4c, hx2_le_z2, hf2_ss, hf3_z3, hf3_31, hfM, h1a, h1b, h1c, h1d, h3a, h3b', h3c, h3d, hz_ge, hfe', hfs']
          · exact hzo23_open hP hf2_ss hsZ
  · have hmin : min (s - 1) z2 = z2 := min_eq_right (le_of_not_ge hsZ)
    rw [hmin, Nat.sub_self, Nat.sub_zero] at hacc3
    obtain ⟨h3, h3c⟩ := nat_acc3_y3_lt_d hs_pos hacc3
    rcases hf2_le with hf2_ss | ⟨hf2_z, hf2_21⟩
    · rcases hf3_le with hf3_13 | ⟨_, hf3_z3, hf3_31, _⟩
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x3y2,
          hY4_le, hx2_le_z2, hf2_ss, hf3_13, hfM, h3, hfe', hfs']
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x3y2,
          hY4_le, hx2_le_z2, hf2_ss, hf3_z3, hf3_31, hfM, h3, h3c, hfe', hfs']
    · rcases hf3_le with hf3_13 | ⟨_, hf3_z3, hf3_31, hsy4_or⟩
      · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x3y2,
          hY4_le, hx2_le_z2, hf2_z, hf2_21, hf3_13, hfM, h3, hfe', hfs']
      · rcases hsy4_or with hf2_ss | hw_sy4
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hw_x3y2,
            hY4_le, hx2_le_z2, hf2_ss, hf3_z3, hf3_31, hfM, h3, h3c, hfe', hfs']
        · linarith only [h3b, hB2, hx2_le_s, hx3_le_x2, hsEa, ht_gt, hy2_q2, hy3_q3, hy4_q4, hw_x3y2, hw_sy4,
            hY4_le, hx2_le_z2, hf2_z, hf2_21, hf3_z3, hf3_31, hfM, h3, h3c, hfe', hfs']
end Erdos561
end Mod166
section Mod167
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma sub1_layer2_dichotomy (S : Sub1Ctx) (z : ℕ → ℕ)
    (htau_le_z : ∀ h ∈ Finset.Icc 2 S.ctx.D, ∀ α β, α + β = h - 1 →
      (α = 0 ∨ β = 0 ∨ Even α ∧ Even β) → tauAB S.ctx.H α β ≤ z h) :
    (layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.a'.length + countGe S.w.b' 2 ∨
    (IsZOCovered S.ctx 2 ∧ layerW S.ctx.F 2 - S.ctx.Δ ≤ z 2 ∧
      (layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.b'.length + countGe S.w.a' 2 ∧
      S.w.w_star + 2 ≤ S.w.a'.length + countGe S.w.b' 3) := by
  have hD5 := S.ctx.hD5
  by_cases hf2 : (layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.a'.length + countGe S.w.b' 2
  · exact Or.inl hf2
  · right
    have h2_ZO : IsZOCovered S.ctx 2 := by
      by_contra hnot2
      have hpos2 : S.ctx.Δ < layerW S.ctx.F 2 := by
        by_contra hle; exact hnot2 ⟨0, 1, rfl, Or.inl rfl, by omega⟩
      obtain ⟨U2, V2, hU2, hV2, hUV2, hle2⟩ :=
        fitBdry_nonZO_uv_of_noRedFB S.htop.hk0 S.w S.hnoRedFB (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) hnot2
      have hU1 : U2 = 1 := by omega
      have hV2' : V2 = 2 := by omega
      rw [hU1, hV2', countGe_one_eq_length S.w.ha'] at hle2
      have hs_pos : 1 ≤ S.w.a'.length := isValidSeq_length_pos S.w.ha'
      omega
    have hf2z : layerW S.ctx.F 2 - S.ctx.Δ ≤ z 2 := by
      rcases h2_ZO with ⟨α, β, hsum, hzo, hle⟩
      have := htau_le_z 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) α β hsum hzo; omega
    have hf2_21 : (layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.b'.length + countGe S.w.a' 2 := by
      by_cases hpos2 : S.ctx.Δ < layerW S.ctx.F 2
      · obtain ⟨U2, V2, hU2, hV2, hUV2, hle2⟩ :=
          fitBdry_k0_UV_le S.w S.htop.hk0 (by decide : 1 ≤ 2) (by omega)
        have hcases : (U2 = 1 ∧ V2 = 2) ∨ (U2 = 2 ∧ V2 = 1) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [countGe_one_eq_length S.w.ha'] at hle2
          have hs_pos : 1 ≤ S.w.a'.length := isValidSeq_length_pos S.w.ha'
          omega
        · rw [countGe_one_eq_length S.w.hb'] at hle2; omega
      · have := S.ht_gt; omega
    have hh₀3 : 3 ≤ S.h₀ := by
      have := S.w.hh_bounds.1; by_contra hlt; exact S.hnotZO₀ ((by omega : S.h₀ = 2) ▸ h2_ZO)
    have hWh₀ := S.w.hWh_sub_Δ.1
    have hWh₀_gt : S.ctx.Δ < layerW S.ctx.F S.h₀ := by
      by_contra hle; exact S.hnotZO₀ ⟨0, S.h₀ - 1, by omega, Or.inl rfl, by omega⟩
    have hv_eq : S.w.v = S.h₀ := by have := S.w.huv; have := S.hu1; omega
    have hx_len : S.w.x_u = S.w.a'.length := by
      dsimp only [TrappedWitness.x_u]; rw [S.hu1, countGe_one_eq_length S.w.ha']
    have hy_ant : S.w.y_v ≤ countGe S.w.b' 3 := by
      dsimp only [TrappedWitness.y_v]; rw [hv_eq]; exact countGe_antitone_nat S.w.b' hh₀3
    exact ⟨h2_ZO, hf2z, hf2_21, by omega⟩
lemma sub1_layer3_trichotomy (S : Sub1Ctx) (z : ℕ → ℕ)
    (htau_le_z : ∀ h ∈ Finset.Icc 2 S.ctx.D, ∀ α β, α + β = h - 1 →
      (α = 0 ∨ β = 0 ∨ Even α ∧ Even β) → tauAB S.ctx.H α β ≤ z h) :
    (layerW S.ctx.F 3 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 2 + countGe S.w.b' 2 ∨
    (layerW S.ctx.F 3 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.a'.length + countGe S.w.b' 3 ∨
    (IsZOCovered S.ctx 3 ∧ layerW S.ctx.F 3 - S.ctx.Δ ≤ z 3 ∧
      (layerW S.ctx.F 3 - S.ctx.Δ) + S.w.w_star + 1 ≤ countGe S.w.a' 3 + S.w.b'.length ∧
      ((layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.a'.length + countGe S.w.b' 2 ∨
        (S.w.w_star + 2 ≤ S.w.a'.length + countGe S.w.b' 4 ∧ S.h₀ ∈ Finset.Icc 4 S.ctx.D))) := by
  have hD5 := S.ctx.hD5
  by_cases hZO3 : IsZOCovered S.ctx 3
  · have hZO3' := hZO3
    rcases hZO3 with ⟨α, β, hsum, hzo, hle⟩
    have hf3z : layerW S.ctx.F 3 - S.ctx.Δ ≤ z 3 := by
      have := htau_le_z 3 (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) α β hsum hzo; omega
    have hsy4_or : (layerW S.ctx.F 2 - S.ctx.Δ) + S.w.w_star + 1 ≤ S.w.a'.length + countGe S.w.b' 2 ∨
        (S.w.w_star + 2 ≤ S.w.a'.length + countGe S.w.b' 4 ∧ S.h₀ ∈ Finset.Icc 4 S.ctx.D) := by
      rcases sub1_layer2_dichotomy S z htau_le_z with hf2 | ⟨h2_ZO, _, _, _⟩
      · exact Or.inl hf2
      · right
        have hh₀4 : 4 ≤ S.h₀ := by
          have := S.w.hh_bounds.1
          by_contra hlt
          have h23 : S.h₀ = 2 ∨ S.h₀ = 3 := by omega
          rcases h23 with heq | heq
          · exact S.hnotZO₀ (heq ▸ h2_ZO)
          · exact S.hnotZO₀ (heq ▸ ⟨α, β, hsum, hzo, hle⟩)
        have hWh₀ := S.w.hWh_sub_Δ.1
        have hWh₀_gt : S.ctx.Δ < layerW S.ctx.F S.h₀ := by
          by_contra hle0; exact S.hnotZO₀ ⟨0, S.h₀ - 1, by omega, Or.inl rfl, by omega⟩
        have hv_eq : S.w.v = S.h₀ := by have := S.w.huv; have := S.hu1; omega
        have hx_len : S.w.x_u = S.w.a'.length := by
          dsimp only [TrappedWitness.x_u]; rw [S.hu1, countGe_one_eq_length S.w.ha']
        have hy_ant : S.w.y_v ≤ countGe S.w.b' 4 := by
          dsimp only [TrappedWitness.y_v]; rw [hv_eq]; exact countGe_antitone_nat S.w.b' hh₀4
        exact ⟨by omega, Finset.mem_Icc.mpr ⟨hh₀4, S.w.hh_bounds.2⟩⟩
    by_cases hpos3 : S.ctx.Δ < layerW S.ctx.F 3
    · obtain ⟨U3, V3, hU3, hV3, hUV3, hle3⟩ :=
        fitBdry_k0_UV_le S.w S.htop.hk0 (by decide : 1 ≤ 3) (by omega)
      have hcases : (U3 = 1 ∧ V3 = 3) ∨ (U3 = 2 ∧ V3 = 2) ∨ (U3 = 3 ∧ V3 = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [countGe_one_eq_length S.w.ha'] at hle3
        have hs_pos : 1 ≤ S.w.a'.length := isValidSeq_length_pos S.w.ha'
        exact Or.inr (Or.inl (by omega))
      · exact Or.inl (by omega)
      · rw [countGe_one_eq_length S.w.hb'] at hle3
        exact Or.inr (Or.inr ⟨hZO3', hf3z, by omega, hsy4_or⟩)
    · have := S.ht_gt
      exact Or.inr (Or.inr ⟨hZO3', hf3z, by omega, hsy4_or⟩)
  · have hpos3 : S.ctx.Δ < layerW S.ctx.F 3 := by
      by_contra hle; exact hZO3 ⟨0, 2, rfl, Or.inl rfl, by omega⟩
    obtain ⟨U3, V3, hU3, hV3, hUV3, hle3⟩ :=
      fitBdry_nonZO_uv_of_noRedFB S.htop.hk0 S.w S.hnoRedFB (Finset.mem_Icc.mpr ⟨by decide, by omega⟩) hZO3
    by_cases hU1 : U3 = 1
    · have hV3' : V3 = 3 := by omega
      rw [hU1, hV3', countGe_one_eq_length S.w.ha'] at hle3
      have hs_pos : 1 ≤ S.w.a'.length := isValidSeq_length_pos S.w.ha'
      exact Or.inr (Or.inl (by omega))
    · have hU2 : U3 = 2 := by omega
      have hV2 : V3 = 2 := by omega
      rw [hU2, hV2] at hle3
      exact Or.inl (by omega)
lemma sub1_layer_sum_ineqs (S : Sub1Ctx) (Z : Finset (Fin S.ctx.N)) (z : ℕ → ℕ)
    (T₄ M₄ : Finset ℕ) (hT4_sub : T₄ ⊆ Finset.Icc 4 S.ctx.D) (hM4_sub : M₄ ⊆ Finset.Icc 4 S.ctx.D)
    (hdisj_TM : Disjoint T₄ M₄)
    (hT4_ss : ∀ h ∈ T₄, layerW S.ctx.F h + S.w.w_star ≤ S.ctx.Δ + (S.w.a'.length + countGe S.w.b' h - 1))
    (hZO_outside : ∀ h ∈ Finset.Icc 4 S.ctx.D, h ∉ T₄ → h ∉ M₄ → IsZOCovered S.ctx h)
    (hz2_eq : z 2 = Z.card)
    (he_peel : (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + Z.card +
      (∑ h ∈ Finset.Icc 2 S.ctx.D, z h) = S.ctx.H.edgeSet.ncard)
    (htau_le_z : ∀ h ∈ Finset.Icc 2 S.ctx.D, ∀ α β, α + β = h - 1 →
      (α = 0 ∨ β = 0 ∨ Even α ∧ Even β) → tauAB S.ctx.H α β ≤ z h)
    (hE_gt : S.ctx.D * S.ctx.Δ + S.ctx.Bonus + S.ctx.H.edgeSet.ncard <
      ∑ h ∈ Finset.Icc 1 S.ctx.D, layerW S.ctx.F h) :
    Z.card + z 3 + (∑ h ∈ T₄, z h) + S.ctx.Bonus + T₄.card * (S.w.w_star + 1 - S.w.a'.length) <
      (layerW S.ctx.F 2 - S.ctx.Δ) + (layerW S.ctx.F 3 - S.ctx.Δ) +
        (∑ h ∈ M₄, (layerW S.ctx.F h - S.ctx.Δ)) + (∑ h ∈ T₄, countGe S.w.b' h) ∧
    (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + 2 * Z.card + z 3 + (∑ h ∈ T₄, z h) + S.ctx.Bonus +
      S.w.w_star + 1 + T₄.card * (S.w.w_star + 1 - S.w.a'.length) <
      S.w.a'.length + S.w.b'.length + (layerW S.ctx.F 2 - S.ctx.Δ) +
        (layerW S.ctx.F 3 - S.ctx.Δ) + (∑ h ∈ M₄, (layerW S.ctx.F h - S.ctx.Δ)) +
        (∑ h ∈ T₄, countGe S.w.b' h) := by
  have hD5 := S.ctx.hD5
  have hsEa := S.hsEa
  have hs_pos : 1 ≤ S.w.a'.length := isValidSeq_length_pos S.w.ha'
  have hs_le : S.w.a'.length ≤ S.w.w_star := by omega
  set U₄ := Finset.Icc 4 S.ctx.D \ (T₄ ∪ M₄) with hU4_def
  have hTM_sub : T₄ ∪ M₄ ⊆ Finset.Icc 4 S.ctx.D := Finset.union_subset hT4_sub hM4_sub
  have hsum_T4 : (∑ h ∈ T₄, layerW S.ctx.F h) + T₄.card * (S.w.w_star + 1 - S.w.a'.length) ≤
      T₄.card * S.ctx.Δ + ∑ h ∈ T₄, countGe S.w.b' h := by
    have hper : ∀ h ∈ T₄, layerW S.ctx.F h + (S.w.w_star + 1 - S.w.a'.length) ≤
        S.ctx.Δ + countGe S.w.b' h := fun h hh => by
      have h1 := hT4_ss h hh
      omega
    calc (∑ h ∈ T₄, layerW S.ctx.F h) + T₄.card * (S.w.w_star + 1 - S.w.a'.length)
        = ∑ h ∈ T₄, (layerW S.ctx.F h + (S.w.w_star + 1 - S.w.a'.length)) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ h ∈ T₄, (S.ctx.Δ + countGe S.w.b' h) := Finset.sum_le_sum hper
      _ = T₄.card * S.ctx.Δ + ∑ h ∈ T₄, countGe S.w.b' h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hsum_U4 : ∑ h ∈ U₄, layerW S.ctx.F h ≤ U₄.card * S.ctx.Δ + ∑ h ∈ U₄, z h := by
    have hper : ∀ h ∈ U₄, layerW S.ctx.F h ≤ S.ctx.Δ + z h := fun h hh => by
      rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotTM⟩
      have hZO := hZO_outside h hhI (fun hT => hnotTM (Finset.mem_union_left _ hT))
        (fun hM => hnotTM (Finset.mem_union_right _ hM))
      rcases hZO with ⟨α, β, hsum, hzo, hle⟩
      have hh2 : h ∈ Finset.Icc 2 S.ctx.D :=
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hhI).1; omega, (Finset.mem_Icc.mp hhI).2⟩
      exact le_trans hle (Nat.add_le_add_left (htau_le_z h hh2 α β hsum hzo) _)
    calc ∑ h ∈ U₄, layerW S.ctx.F h
        ≤ ∑ h ∈ U₄, (S.ctx.Δ + z h) := Finset.sum_le_sum hper
      _ = U₄.card * S.ctx.Δ + ∑ h ∈ U₄, z h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hsum_M4 : ∑ h ∈ M₄, layerW S.ctx.F h ≤
      M₄.card * S.ctx.Δ + ∑ h ∈ M₄, (layerW S.ctx.F h - S.ctx.Δ) := by
    calc ∑ h ∈ M₄, layerW S.ctx.F h
        ≤ ∑ h ∈ M₄, (S.ctx.Δ + (layerW S.ctx.F h - S.ctx.Δ)) :=
            Finset.sum_le_sum (fun _ _ => by omega)
      _ = M₄.card * S.ctx.Δ + ∑ h ∈ M₄, (layerW S.ctx.F h - S.ctx.Δ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have hsplit_4 : ∑ h ∈ Finset.Icc 4 S.ctx.D, layerW S.ctx.F h =
      (∑ h ∈ T₄, layerW S.ctx.F h) + (∑ h ∈ M₄, layerW S.ctx.F h) + ∑ h ∈ U₄, layerW S.ctx.F h := by
    have h1 := Finset.sum_sdiff (f := fun h => layerW S.ctx.F h) hTM_sub
    rw [← hU4_def, Finset.sum_union hdisj_TM] at h1; omega
  have hcard_4 : T₄.card + M₄.card + U₄.card = S.ctx.D - 3 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hTM_sub
    rw [← hU4_def, Finset.card_union_of_disjoint hdisj_TM, Nat.card_Icc] at h1; omega
  have hsplit_1 : ∑ h ∈ Finset.Icc 1 S.ctx.D, layerW S.ctx.F h =
      layerW S.ctx.F 1 + layerW S.ctx.F 2 + layerW S.ctx.F 3 +
        ∑ h ∈ Finset.Icc 4 S.ctx.D, layerW S.ctx.F h := by
    have h1 : Finset.Icc 1 S.ctx.D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 S.ctx.D))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
  have hpeel_split : (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + 2 * Z.card + z 3 +
      (∑ h ∈ T₄, z h) + ∑ h ∈ U₄, z h ≤ S.ctx.H.edgeSet.ncard := by
    have h2 : ∑ h ∈ Finset.Icc 2 S.ctx.D, z h = z 2 + z 3 + ∑ h ∈ Finset.Icc 4 S.ctx.D, z h := by
      have hI : Finset.Icc 2 S.ctx.D = insert 2 (insert 3 (Finset.Icc 4 S.ctx.D)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
    have h4 := Finset.sum_sdiff (f := z) hTM_sub
    rw [← hU4_def, Finset.sum_union hdisj_TM] at h4
    have hM0 : 0 ≤ ∑ h ∈ M₄, z h := Nat.zero_le _
    linarith only [he_peel, hz2_eq, h2, h4, hM0]
  have hD_mul : S.ctx.D * S.ctx.Δ = 3 * S.ctx.Δ + (T₄.card * S.ctx.Δ + M₄.card * S.ctx.Δ + U₄.card * S.ctx.Δ) := by
    have : S.ctx.D = 3 + (T₄.card + M₄.card + U₄.card) := by omega
    rw [this]; ring
  have hf2_le : layerW S.ctx.F 2 ≤ S.ctx.Δ + (layerW S.ctx.F 2 - S.ctx.Δ) := by omega
  have hf3_le : layerW S.ctx.F 3 ≤ S.ctx.Δ + (layerW S.ctx.F 3 - S.ctx.Δ) := by omega
  have hW1 := fitBdry_k0_W1_le S.w S.htop.hk0
  have hf1_H0 : layerW S.ctx.F 1 ≤ S.ctx.Δ + (deleteVertsEdges S.ctx.H Z).edgeSet.ncard + Z.card := by
    have := fitBdry_f1_le_Z_H0 S.ctx Z; omega
  have hW1' : layerW S.ctx.F 1 + S.w.w_star + 1 ≤ S.ctx.Δ + S.w.a'.length + S.w.b'.length := by omega
  exact ⟨by linarith only [hE_gt, hD_mul, hsplit_1, hsplit_4, hf1_H0, hf2_le, hf3_le,
      hsum_T4, hsum_M4, hsum_U4, hpeel_split],
    by linarith only [hE_gt, hD_mul, hsplit_1, hsplit_4, hW1', hf2_le, hf3_le,
      hsum_T4, hsum_M4, hsum_U4, hpeel_split]⟩
end Erdos561
end Mod167
section Mod168
open SimpleGraph Finset
namespace Erdos561
theorem fitBdry_blue_lower_slice_surplus {c : CaseIICtx} (top : CaseIITopData c)
    {h₀ : ℕ} (w : TrappedWitness c h₀) (ht : w.w_star + 1 ≤ w.b'.length)
    {h U V j credit : ℕ} (hh : 1 ≤ h) (hu : 1 ≤ U) (hv : 1 ≤ V)
    (huv : U + V = h + 1) (hvj : V ≤ j) (hj : 2 ≤ j)
    (hx : 1 ≤ countGe w.a' U)
    (hy : gap2Q w.w_star w.b_star j < countGe w.b' j)
    (hdom : layerW c.F h + w.w_star ≤ c.Δ + (countGe w.a' U + countGe w.b' V - 1))
    (hpay : credit + countGe w.b' V + gap2Q w.w_star w.b_star j ≤ w.w_star + countGe w.b' j) :
    layerW c.F h + credit ≤ c.Δ + layerW (c.F_blue w.K_star) h := by
  have hb := fitBdry_bstar_lt_wstar top w
  have hmul := gap2Q_mul_le w.w_star w.b_star j
  have h3j : 3 ≤ j + 1 := Nat.succ_le_succ hj
  have h3 := Nat.mul_le_mul_right (gap2Q w.w_star w.b_star j) h3j
  have hqw : gap2Q w.w_star w.b_star j ≤ w.w_star := by linarith only [h3, hmul, hb]
  obtain ⟨x₀, hx₀, ha, hb'⟩ := fitBdry_k0_witness_shift w top.hk0
  obtain ⟨_, _, _, _, hactive, _⟩ := fitBdry_z_w_and_Fblue_active top.hk0 w ht
  rw [top.hk0] at hactive
  have hj1 : j ≠ 1 := Nat.ne_of_gt hj
  have hl := fitBdry_F_blue_ge_uv w top.hk0 hx₀ ha hb' hactive hh hu hv huv hvj hx
    (by simpa only [if_neg hj1, min_eq_right hqw] using (Nat.succ_le_of_lt hy))
  simp only [if_neg hj1, min_eq_right hqw] at hl
  have hqadd := Nat.sub_add_cancel (Nat.le_of_lt hy)
  have ha1 : 1 ≤ countGe w.a' U + (countGe w.b' j - gap2Q w.w_star w.b_star j) :=
    le_trans hx (Nat.le_add_right _ _)
  have ha2 : 1 ≤ countGe w.a' U + countGe w.b' V := le_trans hx (Nat.le_add_right _ _)
  linarith only [hl, hqadd, Nat.sub_add_cancel ha1, Nat.sub_add_cancel ha2, hdom, hpay]
end Erdos561
end Mod168
section Mod169
open Finset
namespace Erdos561
private lemma slice_compare {W w d x y B s z q : ℕ}
    (hdom : W + w ≤ d + (x + y - 1)) (hx : x = 0)
    (hy : y + q ≤ w + s + z) (hz : q < z)
    (hblue : s + (z - q) - 1 ≤ B) (hs : 1 ≤ s) : W ≤ d + B := by
  subst x
  simp only [Nat.zero_add] at hdom
  by_cases h1 : 1 ≤ y
  · have hs1 : 1 ≤ s + (z - q) := le_trans hs (Nat.le_add_right _ _)
    linarith only [hdom, hy, hblue, Nat.sub_add_cancel h1, Nat.sub_add_cancel hs1,
      Nat.sub_add_cancel (Nat.le_of_lt hz)]
  · have hy0 : y = 0 := Nat.eq_zero_of_not_pos h1
    rw [hy0, Nat.zero_sub] at hdom
    linarith only [hdom, Nat.zero_le B, Nat.zero_le w]
private lemma endpoint_compare {W w d x t B : ℕ} (hx : 1 ≤ x) (ht : w + 1 ≤ t)
    (hdom : W + w ≤ d + (x + t - 1)) (hblue : x + (t - w) - 1 ≤ B) : W ≤ d + B := by
  have h1 : 1 ≤ x + t := le_trans hx (Nat.le_add_right _ _)
  have h2 : 1 ≤ x + (t - w) := le_trans hx (Nat.le_add_right _ _)
  linarith only [hdom, hblue, Nat.sub_add_cancel h1, Nat.sub_add_cancel h2,
    Nat.sub_add_cancel (Nat.le_of_lt ht)]
theorem fitBdry_blue_prefix_le {ctx : CaseIICtx} (htop : CaseIITopData ctx) {h₀ : ℕ}
    (w : TrappedWitness ctx h₀) (ht : w.w_star + 1 ≤ w.b'.length) {M j : ℕ}
    (hMj : M ≤ j) (hj : 2 ≤ j) (hy : gap2Q w.w_star w.b_star j < countGe w.b' j)
    (hcounts : countGe w.b' 2 + gap2Q w.w_star w.b_star j ≤ w.w_star + countGe w.b' j)
    (hend : 1 ≤ countGe w.a' M ∨
      w.b'.length + gap2Q w.w_star w.b_star j ≤ w.w_star + w.a'.length + countGe w.b' j) :
    ∀ h ∈ Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW (ctx.F_blue w.K_star) h := by
  obtain ⟨x₀, hx₀, ha, hb⟩ := fitBdry_k0_witness_shift w htop.hk0
  obtain ⟨_, _, _, _, hmt, _⟩ := fitBdry_z_w_and_Fblue_active htop.hk0 w ht
  rw [htop.hk0] at hmt
  have hs := isValidSeq_length_pos w.ha'
  have hs1 : 1 ≤ countGe w.a' 1 := (countGe_one_eq_length w.ha') ▸ hs
  have hj1 : j ≠ 1 := Nat.ne_of_gt hj
  have hmin := min_le_right w.w_star (gap2Q w.w_star w.b_star j)
  intro h hh
  obtain ⟨h1, hM⟩ := mem_Icc.mp hh
  have hhj := le_trans hM hMj
  by_cases hp : 1 ≤ layerW ctx.F h
  · obtain ⟨U, V, hU, hV, hUV, hdom⟩ := fitBdry_k0_UV_le w htop.hk0 h1 hp
    have hVh : V ≤ h := by linarith only [hUV, hU]
    have base := fitBdry_F_blue_ge_uv w htop.hk0 hx₀ ha hb hmt (h := h) (U := 1) (V := h)
      (j := j) h1 le_rfl h1 (Nat.add_comm 1 h) hhj hs1
      (by simpa only [if_neg hj1] using Nat.succ_le_of_lt (lt_of_le_of_lt hmin hy))
    simp only [countGe_one_eq_length w.ha', if_neg hj1] at base
    have base' : w.a'.length + (countGe w.b' j - gap2Q w.w_star w.b_star j) - 1 ≤
        layerW (ctx.F_blue w.K_star) h :=
      le_trans (Nat.sub_le_sub_right (Nat.add_le_add_left (Nat.sub_le_sub_left hmin _) _) _) base
    by_cases hV1 : V = 1
    · subst V
      have hUh : U = h := Nat.add_right_cancel hUV
      subst U
      rw [countGe_one_eq_length w.hb'] at hdom
      by_cases hx : 1 ≤ countGe w.a' h
      · have hred := fitBdry_F_blue_ge_uv w htop.hk0 hx₀ ha hb hmt (h := h) (U := h) (V := 1)
          (j := 1) h1 h1 le_rfl rfl le_rfl hx (by simpa only [if_true, countGe_one_eq_length w.hb'] using ht)
        simp only [if_true, countGe_one_eq_length w.hb'] at hred
        exact endpoint_compare hx ht hdom hred
      · rcases hend with hMpos | hpay
        · exact False.elim (hx (le_trans hMpos (countGe_antitone_nat _ hM)))
        · exact slice_compare hdom (Nat.eq_zero_of_not_pos hx) hpay hy base' hs
    · have hv2 : 2 ≤ V := lt_of_le_of_ne hV (Ne.symm hV1)
      have hpay := le_trans (Nat.add_le_add_right (countGe_antitone_nat w.b' hv2) _) hcounts
      by_cases hx : 1 ≤ countGe w.a' U
      · exact fitBdry_blue_lower_slice_surplus htop w ht h1 hU hV hUV
          (le_trans hVh hhj) hj hx hy hdom (credit := 0) (by simpa only [Nat.zero_add] using hpay)
      · exact slice_compare hdom (Nat.eq_zero_of_not_pos hx)
          (by linarith only [hpay, Nat.zero_le w.a'.length]) hy base' hs
  · rw [Nat.eq_zero_of_not_pos hp]
    exact Nat.zero_le _
end Erdos561
end Mod169
section Mod170
open Finset
namespace Erdos561
open scoped Classical
private lemma pack_single {W Δ s y w : ℕ} (hW : Δ < W) (hs : 1 ≤ s)
    (hsw : s ≤ w) (hss : W+w ≤ Δ+(s+y-1)) :
    w+2 ≤ s+y ∧ W ≤ Δ+(y-(w+1-s)) := by
  have hsy : 1 ≤ s+y := le_trans hs (Nat.le_add_right ..)
  have hs' := Nat.sub_add_cancel hsy
  set c := w+1-s
  have hc : c+s=w+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hsw)
  have hsy' : y ≤ y-c+c := by omega
  constructor <;> linarith only [hW, hss, hs', hc, hsy']
private lemma pack_tau {W Δ w s y t p τ : ℕ} (hs : 1 ≤ s)
    (hc : t+y=w+1) (hp : p < y) (hss : W+w ≤ Δ+(s+y-1))
    (hτ : s+y ≤ p+t+1+τ) : W ≤ Δ+τ := by
  have hsy : 1 ≤ s+y := le_trans hs (Nat.le_add_right ..)
  linarith only [hc, hp, hss, hτ, Nat.sub_add_cancel hsy]
private lemma pack_weight {w b t y M : ℕ} (ht : t+y=w+1) (hb : 3*b+1 ≤ 2*w)
    (h4 : 3*y ≤ M) (hle : M ≤ w+(b-t)) : M ≤ w := by
  by_cases hbt : b ≤ t
  · simpa only [Nat.sub_eq_zero_of_le hbt, Nat.add_zero] using hle
  · have ht' : t ≤ b := Nat.le_of_lt (Nat.lt_of_not_ge hbt)
    linarith only [ht, hb, h4, hle, ht', Nat.sub_add_cancel ht']
theorem fitBdry_open_budget_reserve {ctx : CaseIICtx}
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star) {h : ℕ}
    (hh2 : 2 ≤ h) (hn : ¬ IsZOCovered ctx h)
    (hss : layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1)) :
    (w.b'.filter (fun x => decide (h ≤ x))).sum ≤
      w.w_star+(w.b_star-(w.w_star+1-countGe w.b' h)) := by
  let y := countGe w.b' h
  let t := w.w_star+1-y
  have hpos : ctx.Δ < layerW ctx.F h := by
    apply Nat.lt_of_not_ge
    intro hle
    exact hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le_trans hle (Nat.le_add_right ..)⟩
  obtain ⟨hsy, hdom⟩ := pack_single hpos (isValidSeq_length_pos w.ha') hs hss
  have hy : y ≤ w.w_star := fitBdry_countGe_le_wstar_of_not_ZO w hh2 hn hdom
  have hty : t+y=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hy)
  have hts : t<w.a'.length := by linarith only [hsy, hty]
  have htK : t ≤ w.K_star.card := by linarith only [hts, hs, w.hK_card]
  set n := w.K_star.card-t+(noTrigBCap w.b_star 1 h-t)
  have hpack : starPackCapGe w.b' h n = y := by
    apply le_antisymm (starPackCapGe_le_countGe ..)
    apply Nat.le_of_not_gt
    intro hp
    have hτ := lemma43_split_pack_obstruction_smart_symm w.ha w.hb w.hArr w.hK w.hKs₁
      (X := ctx.X) w.hbstar_deg (by decide : 1 ≤ 1) hh2 htK hp
      (by change t < countGe w.a' 1; rwa [countGe_one_eq_length w.ha'])
    change countGe w.a' 1 + y ≤ starPackCapGe w.b' h n + t + 1 + tauAB ctx.H 0 (h-1) at hτ
    rw [countGe_one_eq_length w.ha'] at hτ
    exact hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,pack_tau (isValidSeq_length_pos w.ha') hty hp hss hτ⟩
  let l := w.b'.filter (fun x => decide (h ≤ x))
  have hlen : l.length = y := rfl
  change starPackCap l n = y at hpack
  have hwgt := (starPackCap_mem_spec l n).2
  rw [hpack, hlen, Nat.sub_self, List.drop_zero] at hwgt
  have hne : (1 : ℕ) ≠ h := fun he =>
    (by decide : ¬ (2 ≤ 1)) (he ▸ hh2)
  have he := Nat.sub_add_cancel htK
  dsimp only [n, noTrigBCap] at hwgt
  rw [if_neg hne] at hwgt
  change l.sum ≤ w.w_star + (w.b_star-t)
  linarith only [hwgt, he, hty, w.hK_card]
theorem fitBdry_open_filtered_mul (l : List ℕ) (h : ℕ) :
    h * countGe l h ≤ (l.filter (fun x => decide (h ≤ x))).sum := by
  let fl := l.filter (fun x => decide (h ≤ x))
  have hsum : ∀ l' : List ℕ, (∀ x ∈ l', h ≤ x) → h*l'.length ≤ l'.sum := by
    intro l'
    induction l' with
    | nil => intros; exact Nat.zero_le _
    | cons v vs ih =>
      intro hl
      have hv := hl v (List.mem_cons_self ..)
      have hvs := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      simp only [List.length_cons, List.sum_cons, Nat.mul_add, Nat.mul_one]
      linarith only [hv, hvs]
  exact hsum fl (fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2)
theorem fitBdry_open_budget_pack_three {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star) {h : ℕ}
    (hh : 3 ≤ h) (hn : ¬ IsZOCovered ctx h)
    (hss : layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1)) :
    (w.b'.filter (fun x => decide (h ≤ x))).sum ≤ w.w_star := by
  have hres := fitBdry_open_budget_reserve w hs (le_trans (by decide : 2 ≤ 3) hh) hn hss
  have h3 := (Nat.mul_le_mul_right (countGe w.b' _) hh).trans (fitBdry_open_filtered_mul ..)
  have hd := (ctx.hcomp w.K_star w.hK).hge
  have hbd := htop.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ ctx.D-1 at hbd
  have hb : 3*w.b_star+1 ≤ 2*w.w_star := by
    linarith only [hbd, hd, w.hK_card, Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) ctx.hD5)]
  have hty : w.w_star+1-countGe w.b' h+countGe w.b' h=w.w_star+1 := by
    apply Nat.sub_add_cancel
    have hpos : ctx.Δ < layerW ctx.F h := Nat.lt_of_not_ge (fun hle =>
      hn ⟨0,_ ,Nat.zero_add _,Or.inl rfl,le_trans hle (Nat.le_add_right ..)⟩)
    have hh2 := le_trans (by decide : 2 ≤ 3) hh
    have hdom := (pack_single hpos (isValidSeq_length_pos w.ha') hs hss).2
    exact Nat.le_succ_of_le (fitBdry_countGe_le_wstar_of_not_ZO w hh2 hn hdom)
  exact pack_weight hty hb h3 hres
theorem fitBdry_open_budget_pack {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star) {h : ℕ}
    (hh : 4 ≤ h) (hn : ¬ IsZOCovered ctx h)
    (hss : layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1)) :
    (w.b'.filter (fun x => decide (h ≤ x))).sum ≤ w.w_star :=
  fitBdry_open_budget_pack_three htop w hs (le_trans (by decide) hh) hn hss
theorem fitBdry_open_budget_two {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs : w.a'.length ≤ w.w_star) (hn : ¬ IsZOCovered ctx 2)
    (hss : layerW ctx.F 2 + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' 2 - 1)) :
    2*countGe w.b' 2 ≤ w.w_star ∨ countGe w.b' 2+1 ≤ w.b_star := by
  set y := countGe w.b' 2
  have h := (fitBdry_open_filtered_mul w.b' 2).trans (fitBdry_open_budget_reserve w hs le_rfl hn hss)
  change 2*y ≤ w.w_star+(w.b_star-(w.w_star+1-y)) at h
  let t := w.w_star+1-y
  change 2*y ≤ w.w_star+(w.b_star-t) at h
  by_cases hb : w.b_star ≤ t
  · exact Or.inl (by simpa only [Nat.sub_eq_zero_of_le hb, Nat.add_zero] using h)
  · have hpos : ctx.Δ < layerW ctx.F 2 := Nat.lt_of_not_ge (fun hle =>
      hn ⟨0,1,rfl,Or.inl rfl,le_trans hle (Nat.le_add_right ..)⟩)
    have hy := fitBdry_countGe_le_wstar_of_not_ZO w le_rfl hn
      (pack_single hpos (isValidSeq_length_pos w.ha') hs hss).2
    have ht : t+y = w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hy)
    exact Or.inr (by linarith only [h, ht, Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_of_not_ge hb))])
end Erdos561
end Mod170
section Mod171
open Finset
namespace Erdos561
open scoped Classical
private lemma countGe_cons_budget (x : ℕ) (l : List ℕ) (h : ℕ) :
    countGe (x::l) h = (if h ≤ x then 1 else 0) + countGe l h := by
  by_cases hx : h ≤ x
  · simp only [countGe, List.filter_cons, decide_eq_true hx, reduceIte, List.length_cons, if_pos hx,
      Nat.add_comm 1]
  · simp only [countGe, List.filter_cons, decide_eq_false hx, Bool.false_eq_true, if_false,
      if_neg hx, Nat.zero_add]
lemma fitBdry_open_tail_degrees {k : ℕ} (hk : 1 ≤ k) (T : Finset ℕ) (hlow : ∀ j ∈ T, k ≤ j)
    (l : List ℕ) : (k-1)*countGe l k + (∑ j ∈ T, countGe l j) ≤
    (l.filter (fun x => decide (k ≤ x))).sum := by
  induction l with
  | nil => simp only [countGe, List.filter_nil, List.length_nil, Nat.mul_zero, Finset.sum_const_zero,
      Nat.add_zero, List.sum_nil, le_rfl]
  | cons x l ih =>
    rw [countGe_cons_budget]
    simp_rw [countGe_cons_budget x l]
    rw [Finset.sum_add_distrib, Nat.mul_add]
    have hones : (∑ j ∈ T, (if j ≤ x then 1 else 0 : ℕ)) = (T.filter (· ≤ x)).card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_one]
    rw [hones]
    by_cases hx : k ≤ x
    · have hsub : T.filter (· ≤ x) ⊆ Icc k x := by
        intro y hy
        obtain ⟨ht,hyx⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_Icc.mpr ⟨hlow y ht, hyx⟩
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hcard
      simp only [hx, if_true, Nat.mul_one, List.filter_cons_of_pos, decide_eq_true, List.sum_cons]
      have h : k-1+(T.filter (· ≤ x)).card ≤ x := by
        linarith only [hcard, Nat.sub_add_cancel hk,
          Nat.sub_add_cancel (le_trans hx (Nat.le_succ x))]
      linarith only [h, ih]
    · have hz : T.filter (· ≤ x) = ∅ := Finset.filter_eq_empty_iff.mpr
        (fun y ht hy => hx (le_trans (hlow y ht) hy))
      simp only [hx, if_false, Nat.mul_zero, Nat.zero_add, hz, Finset.card_empty,
        List.filter_cons_of_neg, decide_eq_false, Bool.false_eq_true, not_false_eq_true]
      exact ih
theorem fitBdry_open_budget_sum {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star)
    (T : Finset ℕ) (hsub : T ⊆ Icc 4 ctx.D) (hne : T.Nonempty)
    (hn : ∀ h ∈ T, ¬ IsZOCovered ctx h)
    (hss : ∀ h ∈ T, layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1)) :
    (T.min' hne-1)*countGe w.b' (T.min' hne) + (∑ h ∈ T, countGe w.b' h) ≤ w.w_star := by
  have hm := T.min'_mem hne
  have hm4 := (Finset.mem_Icc.mp (hsub hm)).1
  exact (fitBdry_open_tail_degrees (le_trans (by decide : 1 ≤ 4) hm4) T (Finset.min'_le T) w.b').trans
    (fitBdry_open_budget_pack htop w hs hm4 (hn _ hm) (hss _ hm))
theorem fitBdry_open_budget_smart {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs : w.a'.length ≤ w.w_star) {h : ℕ} (hh : 2 ≤ h) :
    countGe w.b' h ≤ (w.K_star.card-(w.a'.length-1)+(w.b_star-(w.a'.length-1)))/(h+1) +
      tauAB ctx.H 0 (h-1) := by
  set s := w.a'.length
  let n := w.K_star.card-(s-1)+(w.b_star-(s-1))
  let cap := starPackCapGe w.b' h n
  have hquot : cap ≤ n/(h+1) := starPackCapGe_le_div ..
  by_cases hcap : countGe w.b' h ≤ cap
  · exact le_trans hcap (le_trans hquot (Nat.le_add_right ..))
  · have hn : noTrigBCap w.b_star 1 h = w.b_star := by
      have hne : 1 ≠ h := Nat.ne_of_lt hh
      simp only [noTrigBCap, if_neg hne]
    have hs1 : 1 ≤ s := isValidSeq_length_pos w.ha'
    have htK : s-1 ≤ w.K_star.card := by linarith only [Nat.sub_le s 1, hs,w.hK_card]
    have hτ := lemma43_split_pack_obstruction_smart_symm w.ha w.hb w.hArr w.hK w.hKs₁
      (X := ctx.X) w.hbstar_deg le_rfl hh htK
      (by rw [hn]; exact Nat.lt_of_not_ge hcap)
      (by change s-1 < countGe w.a' 1; rw [countGe_one_eq_length w.ha'];
          exact Nat.sub_lt hs1 (by decide : 0 < 1))
    change countGe w.a' 1 + countGe w.b' h ≤
      starPackCapGe w.b' h (w.K_star.card-(s-1)+(noTrigBCap w.b_star 1 h-(s-1))) +
      (s-1)+1+tauAB ctx.H 0 (h-1) at hτ
    rw [hn, countGe_one_eq_length w.ha'] at hτ
    change s+countGe w.b' h ≤ cap+(s-1)+1+tauAB ctx.H 0 (h-1) at hτ
    change countGe w.b' h ≤ n/(h+1) + tauAB ctx.H 0 (h-1)
    linarith only [hτ, hquot, Nat.sub_add_cancel hs1]
theorem fitBdry_open_budget_smart_high {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star) {h : ℕ}
    (hh : 4 ≤ h) (hn : ¬ IsZOCovered ctx h)
    (hss : layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1)) :
    countGe w.b' h ≤ (w.w_star+1+(w.w_star+1-w.a'.length))/(h+1) + tauAB ctx.H 0 (h-1) := by
  have hpack := (fitBdry_open_filtered_mul w.b' h).trans (fitBdry_open_budget_pack htop w hs hh hn hss)
  have hy4 := (Nat.mul_le_mul_right (countGe w.b' h) hh).trans hpack
  have hpos : ctx.Δ < layerW ctx.F h := Nat.lt_of_not_ge (fun hle =>
    hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le_trans hle (Nat.le_add_right ..)⟩)
  have hs1 := isValidSeq_length_pos w.ha'
  have hsy := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))
  have hd := (ctx.hcomp w.K_star w.hK).hge
  have hbd := htop.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ ctx.D-1 at hbd
  have hb : 3*w.b_star+1 ≤ 2*w.w_star := by
    linarith only [hbd, hd, w.hK_card, Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) ctx.hD5)]
  have hbs : w.b_star ≤ w.a'.length-1 := by
    linarith only [hss,hpos,hsy,hy4,hb,Nat.sub_add_cancel hs1]
  have hK : w.a'.length-1 ≤ w.K_star.card := by linarith only [Nat.sub_le w.a'.length 1,hs,w.hK_card]
  have he : w.K_star.card-(w.a'.length-1) = w.w_star+1+(w.w_star+1-w.a'.length) := by
    linarith only [Nat.sub_add_cancel hK,Nat.sub_add_cancel hs1,
      Nat.sub_add_cancel (Nat.le_succ_of_le hs),w.hK_card]
  have hcap := fitBdry_open_budget_smart w hs (le_trans (by decide : 2 ≤ 4) hh)
  simpa only [Nat.sub_eq_zero_of_le hbs, Nat.add_zero, he] using hcap
end Erdos561
end Mod171
section Mod172
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma budget_single_slice {W Δ w s y c : ℕ}
    (hs : 1 ≤ s) (hc : c + s = w + 1)
    (hss : W + w ≤ Δ + (s + y - 1)) : W + c ≤ Δ + y := by
  have hp : 1 ≤ s + y := le_trans hs (Nat.le_add_right _ _)
  linarith only [hss, hc, Nat.sub_add_cancel hp]
noncomputable def fitBdry_open_budget_cost {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) (h : ℕ) : ℕ :=
  let c := w.w_star + 1 - w.a'.length
  min (c - excessSum w.a') (min ((w.w_star + 1 + c) / (h + 1) - c) (countGe w.b' h - c))
private lemma budget_per_layer {W Δ c y q τ E : ℕ}
    (hs : W + c ≤ Δ + y) (hA : y ≤ (2*c-E) + τ) (hB : y ≤ q + τ) :
    W ≤ Δ + τ + min (c-E) (min (q-c) (y-c)) := by
  rw [← Nat.add_min_add_left]
  apply le_min
  · by_cases he : E ≤ c
    · have he2 : E ≤ 2*c := le_trans he (by omega)
      linarith only [hs, hA, Nat.sub_add_cancel he, Nat.sub_add_cancel he2]
    · have hc : 2*c-E ≤ c := Nat.sub_le_iff_le_add.mpr (by omega)
      linarith only [hs, hA, hc, Nat.zero_le (c-E)]
  · rw [← Nat.add_min_add_left]
    apply le_min
    · have hd : q ≤ (q-c) + c := by omega
      linarith only [hs, hB, hd]
    · have hd : y ≤ (y-c) + c := by omega
      linarith only [hs, hd, Nat.zero_le τ]
theorem fitBdry_open_budget_peel (ctx : CaseIICtx)
    {n m : List ℕ} {d k : ℕ} {A : Finset ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    (hA : ∀ x ∈ A, x ≤ d) (harr : ArrowsFam ctx.H (shiftFam n m d A k))
    {S₁ : ℕ} (h1 : layerW ctx.F 1 + S₁ ≤ ctx.Δ + layerW (shiftFam n m d A k) 1)
    {S₃ : ℕ} (h3 : layerW ctx.F 3 + S₃ ≤ ctx.Δ + tauAB ctx.H 1 1)
    {S₂ : ℕ} (hf2 : layerW ctx.F 2 + S₂ ≤ ctx.Δ + tauAB ctx.H 0 1)
    (debit : ℕ → ℕ)
    (hd : ∀ h ∈ Icc 4 ctx.D, ¬ IsZOCovered ctx h →
      layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H 0 (h-1) + debit h)
    (hpay : (∑ h ∈ (Finset.Icc 4 ctx.D).filter (fun h => ¬ IsZOCovered ctx h),
        debit h) + 1 ≤
      S₂ + S₃ + ctx.Bonus + S₁ + ∑ h ∈ Icc 4 ctx.D, (ctx.Δ - layerW ctx.F h)) : ctx.Goal := by
  have hD5 := ctx.hD5
  let α := fun h => if hz : IsZOCovered ctx h then hz.choose else 0
  let β := fun h => if hz : IsZOCovered ctx h then hz.choose_spec.choose else h-1
  have hspec : ∀ h ∈ Finset.Icc 4 ctx.D, α h + β h = h-1 ∧
      (α h = 0 ∨ β h = 0 ∨ (Even (α h) ∧ Even (β h))) := by
    intro h _
    by_cases hz : IsZOCovered ctx h
    · simp only [α, β, dif_pos hz]
      exact ⟨hz.choose_spec.choose_spec.1, hz.choose_spec.choose_spec.2.1⟩
    · simp only [α, β, dif_neg hz, Nat.zero_add, true_or, true_and]
  have hdp := degree_peel_sum_M1_plus_tau11 (D := ctx.D) (α₂ := 0) (β₂ := 1)
    (le_trans (by decide : 3 ≤ 5) hD5) rfl hn hm hA harr α β hspec
  change layerW (shiftFam n m d A k) 1 + tauAB ctx.H 0 1 + tauAB ctx.H 1 1 +
    ∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (α h) (β h) ≤ ctx.H.edgeSet.ncard + 1 at hdp
  have hper (h : ℕ) (hh : h ∈ Finset.Icc 4 ctx.D) : layerW ctx.F h + (ctx.Δ - layerW ctx.F h) ≤
      ctx.Δ + tauAB ctx.H (α h) (β h) + (if ¬ IsZOCovered ctx h then debit h else 0) := by
    by_cases below : layerW ctx.F h ≤ ctx.Δ
    · rw [Nat.add_sub_of_le below]
      exact le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge below), Nat.add_zero]
    by_cases hz : IsZOCovered ctx h
    · simp only [α, β, dif_pos hz, hz, not_true_eq_false, if_false, Nat.add_zero]
      exact hz.choose_spec.choose_spec.2.2
    · simp only [α, β, dif_neg hz, hz, not_false_eq_true, if_true]
      exact hd h hh hz
  have hsum := Finset.sum_le_sum hper
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc,
    ← Finset.sum_filter] at hsum
  have hI : Finset.Icc 1 ctx.D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 ctx.D))) := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot3 : 3 ∉ Finset.Icc 4 ctx.D := fun h => (by decide : ¬ (4 ≤ 3)) (Finset.mem_Icc.mp h).1
  have hnot2 : 2 ∉ insert 3 (Finset.Icc 4 ctx.D) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    rintro (h | h)
    · exact (by decide : (2 : ℕ) ≠ 3) h
    · exact (by decide : ¬ (4 ≤ 2)) h.1
  have hnot1 : 1 ∉ insert 2 (insert 3 (Finset.Icc 4 ctx.D)) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]
    rintro (h | h | h)
    · exact (by decide : (1 : ℕ) ≠ 2) h
    · exact (by decide : (1 : ℕ) ≠ 3) h
    · exact (by decide : ¬ (4 ≤ 1)) h.1
  have hD : 3 + (ctx.D + 1 - 4) = ctx.D := by omega
  have hcnt := congrArg (fun n => n * ctx.Δ) hD
  simp only [Nat.add_mul] at hcnt
  have hbonus : ctx.need + ctx.Bonus = ctx.E_const := Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) ctx.hneed)
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  rw [hI, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_insert hnot3]
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  linarith only [hpay, hsum, hdp, h3, hf2, h1, hcnt, hbonus, he]
theorem fitBdry_open_budget_dp_cost {ctx : CaseIICtx} (_htop : CaseIITopData ctx)
    {h₀ : ℕ} (_w : TrappedWitness ctx h₀)
    {S₃ : ℕ} (h3 : layerW ctx.F 3 + S₃ ≤ ctx.Δ + tauAB ctx.H 1 1)
    {S₂ : ℕ} (hf2 : layerW ctx.F 2 + S₂ ≤ ctx.Δ + tauAB ctx.H 0 1)
    (debit : ℕ → ℕ) (hd : ∀ h ∈ Icc 4 ctx.D, ¬ IsZOCovered ctx h →
      layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H 0 (h-1) + debit h)
    (hpay : (∑ h ∈ (Icc 4 ctx.D).filter (fun h => ¬ IsZOCovered ctx h), debit h)+1 ≤
      S₂+S₃+ctx.Bonus) : ctx.Goal :=
  fitBdry_open_budget_peel ctx ctx.hn ctx.hm ctx.hS' ctx.hH_arr (S₁ := 0) ctx.h1_untrapped h3 hf2
    debit hd (hpay.trans (Nat.le_add_right ..))
theorem fitBdry_open_budget_layer_cost {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star)
    (hfit : excessSum w.a' + 2*w.a'.length ≤ w.K_star.card)
    {h : ℕ} (hh : h ∈ Icc 4 ctx.D) (hz : ¬ IsZOCovered ctx h)
    (hss : layerW ctx.F h+w.w_star ≤ ctx.Δ+(w.a'.length+countGe w.b' h-1)) :
    layerW ctx.F h ≤ ctx.Δ+tauAB ctx.H 0 (h-1)+fitBdry_open_budget_cost w h := by
  have hh2 := le_trans (by decide : 2 ≤ 4) (Finset.mem_Icc.mp hh).1
  exact budget_per_layer (budget_single_slice (isValidSeq_length_pos w.ha')
    (Nat.sub_add_cancel (Nat.le_succ_of_le hs)) hss) (fitBdry_U_bound w hfit hh2)
    (fitBdry_open_budget_smart_high htop w hs (Finset.mem_Icc.mp hh).1 hz hss)
end Erdos561
end Mod172
section Mod173
open Finset
namespace Erdos561
theorem fitBdry_open_budget_total_cost {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star)
    (hE : excessSum w.a' ≤ w.w_star+1-w.a'.length)
    (T : Finset ℕ) (hsub : T ⊆ Icc 4 ctx.D) (hne : T.Nonempty)
    (hn : ∀ h ∈ T, ¬ IsZOCovered ctx h)
    (hss : ∀ h ∈ T, layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1)) :
    (T.min' hne-1)*countGe w.b' (T.min' hne) + T.card*excessSum w.a' +
      2*(∑ h ∈ T, fitBdry_open_budget_cost w h) ≤ w.w_star := by
  let c := w.w_star+1-w.a'.length
  have hc : c+w.a'.length = w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hper (h : ℕ) (hh : h ∈ T) : excessSum w.a'+2*fitBdry_open_budget_cost w h ≤ countGe w.b' h := by
    have hpos : ctx.Δ < layerW ctx.F h := Nat.lt_of_not_ge (fun hle =>
      hn _ hh ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le_trans hle (Nat.le_add_right ..)⟩)
    have hs1 := isValidSeq_length_pos w.ha'
    have hsy := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))
    have hy : c ≤ countGe w.b' h := by linarith only [hss h hh,hpos,hsy,hc]
    set u := fitBdry_open_budget_cost w h
    have h1 : u ≤ c-excessSum w.a' := min_le_left ..
    have h2 : u ≤ countGe w.b' h-c := le_trans (min_le_right ..) (min_le_right ..)
    change excessSum w.a' ≤ c at hE
    linarith only [h1,h2,Nat.sub_add_cancel hE,Nat.sub_add_cancel hy]
  have hcost := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hcost
  have hsum := fitBdry_open_budget_sum htop w hs T hsub hne hn hss
  linarith only [hcost,hsum]
end Erdos561
end Mod173
section Mod174
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma fitBdry_budget_q_other {ctx : CaseIICtx} {K : Finset (Fin ctx.N)} (hK : K ∈ ctx.Ks) :
    (K.card+bdryDef ctx.G ctx.D K)/3 ≤ K.card/2 := by
  obtain ⟨hb,_,_,hd⟩ := ctx.hK_bounds hK
  have hm := Nat.mul_div_le (K.card+bdryDef ctx.G ctx.D K) 3
  have ho := ctx.hodd K hK
  by_contra hn
  have hp := Nat.succ_le_of_lt (Nat.lt_of_not_ge hn)
  linarith only [hp,hb,hd,hm,ho]
noncomputable def fitBdry_budget_other_credit {ctx : CaseIICtx} {h₀ : ℕ}
    (w : TrappedWitness ctx h₀) : ℕ :=
  ∑ K ∈ ctx.Ks.toFinset.erase w.K_star, (K.card/2 - (K.card + bdryDef ctx.G ctx.D K)/3)
noncomputable def fitBdry_budget_component_credit {ctx : CaseIICtx} {h₀ : ℕ}
    (w : TrappedWitness ctx h₀) : ℕ :=
  w.w_star - (w.K_star.card + w.b_star/2)/3 +
    ∑ K ∈ ctx.Ks.toFinset.erase w.K_star, (K.card/2 - (K.card + bdryDef ctx.G ctx.D K)/3)
theorem fitBdry_budget_component_surplus {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hy : gap2Q w.w_star w.b_star 2 < countGe w.b' 2) (hx : 1 ≤ countGe w.a' 2)
    (hf : layerW ctx.F 3+w.w_star ≤ ctx.Δ+(countGe w.a' 2+countGe w.b' 2-1)) :
    layerW ctx.F 3 + fitBdry_budget_component_credit w ≤ ctx.Δ+tauAB ctx.H 1 1 := by
  let q := fun K : Finset (Fin ctx.N) => (K.card+bdryDef ctx.G ctx.D K)/3
  let rest := ctx.Ks.toFinset.erase w.K_star
  let B := rest \ w.Ks₁
  let p := (w.K_star.card + w.b_star/2)/3
  let m := starPackCapGe (w.b.drop ctx.X.card) 2 (w.K_star.card + w.b_star/2)
  have hm : m ≤ p := starPackCapGe_le_div ..
  let R := ∑ K ∈ w.Ks₁, q K
  let Q := ∑ K ∈ B, q K
  have Rle : R ≤ w.W₁ := Finset.sum_le_sum (fun K hK =>
    fitBdry_budget_q_other (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK))))
  have Qle : Q ≤ w.W₂ := Finset.sum_le_sum (fun K hK =>
    fitBdry_budget_q_other (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)))
  have hsum : (∑ K ∈ rest, (K.card/2 - q K))+R+Q = w.W₁+w.W₂ := by
    have hparts := Finset.sum_sdiff (f := q) w.hKs₁
    have hparts' := Finset.sum_sdiff (f := fun K => K.card/2) w.hKs₁
    change Q+R = ∑ K ∈ rest, q K at hparts
    change w.W₂+w.W₁ = ∑ K ∈ rest, K.card/2 at hparts'
    rw [Nat.add_assoc, Nat.add_comm R Q, hparts, ← Finset.sum_add_distrib]
    calc ∑ K ∈ rest, (K.card/2-q K+q K) = ∑ K ∈ rest, K.card/2 :=
      Finset.sum_congr rfl (fun K hK => Nat.sub_add_cancel
        (fitBdry_budget_q_other (List.mem_toFinset.mp (Finset.mem_of_mem_erase hK))))
      _ = w.W₁+w.W₂ := by rw [← hparts', Nat.add_comm]
  have hqfull : p ≤ gap2Q w.w_star w.b_star 2 := by
    change (w.K_star.card+w.b_star/2)/3 ≤ (2*w.w_star+1+w.b_star)/3
    rw [w.hK_card]
    exact Nat.div_le_div_right (Nat.add_le_add_left (Nat.div_le_self ..) _)
  have hw : p ≤ w.w_star := by
    have hq := gap2Q_mul_le w.w_star w.b_star 2
    have hb := fitBdry_bstar_lt_wstar htop w
    linarith only [hqfull,hq,hb]
  have hca : countGe w.a 2 = w.W₁ + countGe w.a' 2 := by
    have hd := ns_countGe_drop_antitone w.ha.2.2 w.W₁ 2
    change countGe w.a' 2 = countGe w.a 2-w.W₁ at hd
    have hp : w.W₁ ≤ countGe w.a 2 := by
      by_contra hn
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hn))] at hd
      linarith only [hx,hd]
    linarith only [hd,Nat.sub_add_cancel hp]
  have hcb : countGe (w.b.drop ctx.X.card) 2 = w.W₂ + countGe w.b' 2 := by
    have hd := ns_countGe_drop_antitone w.hb.2.2 (w.W₂+ctx.X.card) 2
    change countGe w.b' 2 = countGe w.b 2-(w.W₂+ctx.X.card) at hd
    have hp : w.W₂+ctx.X.card ≤ countGe w.b 2 := by
      by_contra hn
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hn))] at hd
      linarith only [hy,hd,Nat.zero_le (gap2Q w.w_star w.b_star 2)]
    rw [ns_countGe_drop_antitone w.hb.2.2 ctx.X.card 2]
    have hpX : ctx.X.card ≤ countGe w.b 2 := le_trans (Nat.le_add_left ..) hp
    linarith only [hd,Nat.sub_add_cancel hp,Nat.sub_add_cancel hpX]
  have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
    fun K hK => sum_degree_delIntEdgesList_le_bdryDef hK (ctx.hcomp K hK)
  have hB : m+Q < countGe (w.b.drop ctx.X.card) 2 := by linarith only [hm,hqfull,hy,hcb,Qle]
  have hA : R < countGe w.a 2 := by linarith only [Rle,hca,hx]
  have hτ := lemma43_multi_smart_symm w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁
    (X := ctx.X) hbf (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) (Nat.zero_le w.K_star.card)
    (by simpa only [Nat.sub_zero, noTrigBCap, if_true, m, Q, q, B, rest, TrappedWitness.b_star, Nat.reduceAdd] using hB)
    (by simpa only [Nat.add_zero] using hA)
  change countGe w.a 2 + countGe (w.b.drop ctx.X.card) 2 ≤ m+R+Q+0+1+tauAB ctx.H 1 1 at hτ
  change layerW ctx.F 3 + (w.w_star - p + ∑ K ∈ rest, (K.card/2-q K)) ≤ ctx.Δ + tauAB ctx.H 1 1
  have hxy : 1 ≤ countGe w.a' 2 + countGe w.b' 2 := le_trans hx (Nat.le_add_right ..)
  linarith only [hτ,hf,hca,hcb,hsum,hm,Nat.sub_add_cancel hw,Nat.sub_add_cancel hxy]
private lemma budget_add_sub (n p : ℕ) : n ≤ n-p+p := by
  by_cases hp : p ≤ n
  · rw [Nat.sub_add_cancel hp]
  · exact le_trans (le_of_not_ge hp) (Nat.le_add_left ..)
theorem fitBdry_budget_other_gain {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) :
    w.b_star ≤ 6*fitBdry_budget_other_credit w+1 := by
  by_cases hb : 1 ≤ w.b_star
  swap
  · exact le_trans (le_of_not_ge hb) (Nat.le_add_left ..)
  have hm : w.b_star ∈ ctx.Ks.map (bdryDef ctx.G ctx.D) := List.mem_map.mpr ⟨_,w.hK,rfl⟩
  have hKs := htop.hb_pos_Ks2 (le_trans hb (List.le_sum_of_mem hm))
  let rest := ctx.Ks.toFinset.erase w.K_star
  have hcard : 1 ≤ rest.card := by
    have he := Finset.card_erase_add_one (List.mem_toFinset.mpr w.hK)
    rw [List.toFinset_card_of_nodup ctx.hnd] at he
    change (ctx.Ks.toFinset.erase w.K_star).card+1 = _ at he
    change 1 ≤ (ctx.Ks.toFinset.erase w.K_star).card
    linarith only [he,hKs]
  obtain ⟨K,hK⟩ := Finset.card_pos.mp hcard
  have hKm := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK)
  have hKb := ctx.hK_bounds hKm
  let g := fun A : Finset (Fin ctx.N) => A.card/2-(A.card+bdryDef ctx.G ctx.D A)/3
  have hgain : w.b_star ≤ 6*g K+1 := by
    change w.b_star ≤ 6*(K.card/2-(K.card+bdryDef ctx.G ctx.D K)/3)+1
    nth_rw 2 [ctx.hodd K hKm]
    exact (w_sub_q2_of_b ctx.hD5 (ctx.hK_bounds w.hK).1 hKb.2.2.2 hKb.1).2
  have hle := Finset.single_le_sum (f := g) (fun A _ => Nat.zero_le (g A)) hK
  change w.b_star ≤ 6*(∑ A ∈ rest, g A)+1
  linarith only [hgain,hle]
theorem fitBdry_budget_third {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) :
    w.w_star ≤ 3*fitBdry_budget_component_credit w+1 := by
  let p := (w.K_star.card+w.b_star/2)/3
  have hp : 3*p ≤ 2*w.w_star+1+w.b_star/2 := by
    have hb := Nat.mul_div_le (w.K_star.card+w.b_star/2) 3
    rwa [← w.hK_card]
  have hmain : 2*w.w_star ≤ 6*(w.w_star-p+fitBdry_budget_other_credit w)+3 := by
    linarith only [hp,fitBdry_budget_other_gain htop w,budget_add_sub w.w_star p,Nat.mul_div_le w.b_star 2]
  change w.w_star ≤ 3*(w.w_star-p+fitBdry_budget_other_credit w)+1
  by_contra hn
  linarith only [Nat.succ_le_of_lt (Nat.lt_of_not_ge hn),hmain]
end Erdos561
end Mod174
section Mod175
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma delete_red_first {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) :
    let R := ctx.Ks.filter (fun K => decide (K ∈ w.Ks₁))
    let B := ctx.Ks.filter (fun K => decide (K ∉ w.Ks₁))
    let G₁ := delIntEdgesList ctx.G R
    w.K_star ∈ B ∧ (B.toFinset.erase w.K_star = ctx.Ks.toFinset.erase w.K_star \ w.Ks₁) ∧
      delIntEdgesList G₁ B = delIntEdgesList ctx.G ctx.Ks ∧ Arrows G₁ (starForestL w.a') (starForestL w.b) := by
  intro R B G₁
  have hR (K : Finset (Fin ctx.N)) : K ∈ R ↔ K ∈ w.Ks₁ := by
    change K ∈ ctx.Ks.filter (fun A => decide (A ∈ w.Ks₁)) ↔ K ∈ w.Ks₁
    rw [List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ h)),h⟩⟩
  have hB (K : Finset (Fin ctx.N)) : K ∈ B ↔ K ∈ ctx.Ks ∧ K ∉ w.Ks₁ := by
    change K ∈ ctx.Ks.filter (fun A => decide (A ∉ w.Ks₁)) ↔ _
    rw [List.mem_filter,decide_eq_true_eq]
  have hRfin : R.toFinset=w.Ks₁ := Finset.ext (fun K => List.mem_toFinset.trans (hR K))
  have hKnot : w.K_star ∉ w.Ks₁ := fun h => (Finset.mem_erase.mp (w.hKs₁ h)).1 rfl
  refine ⟨(hB _).mpr ⟨w.hK,hKnot⟩,?_,?_,?_⟩
  · ext K
    simp only [Finset.mem_erase,List.mem_toFinset,hB,Finset.mem_sdiff]
    tauto
  · ext x y
    simp only [G₁,delIntEdgesList_adj_iff,hR,hB]
    constructor
    · rintro ⟨⟨hG,hhR⟩,hhB⟩
      refine ⟨hG,fun K hK => ?_⟩
      by_cases hr : K ∈ w.Ks₁
      · exact hhR _ hr
      · exact hhB _ ⟨hK,hr⟩
    · rintro ⟨hG,hAll⟩
      exact ⟨⟨hG,fun K hK => hAll K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK)))⟩,
        fun K hK => hAll K hK.1⟩
  · have hlen : w.W₁ < w.a.length := by
      have hpos := isValidSeq_length_pos w.ha'
      have hlen : w.a'.length = w.a.length-w.W₁ := List.length_drop
      by_contra hn
      rw [Nat.sub_eq_zero_of_le (le_of_not_gt hn)] at hlen
      linarith only [hpos,hlen]
    have hdisjR : R.Pairwise Disjoint := ctx.hdisj.filter _
    have hrb : 0 < w.b.length := isValidSeq_length_pos w.hb
    have arr := arrows_of_comp_bipartition w.ha w.hb w.hArr R hdisjR ∅ w.Ks₁
      (by rw [hRfin]) ∅ (Finset.empty_subset _)
      (by simpa only [Finset.card_empty,Nat.add_zero,TrappedWitness.W₁] using hlen)
      (by simpa only [hRfin,Finset.sdiff_self,Finset.sum_empty,Finset.card_empty,Nat.add_zero]
          using hrb)
    rw [hRfin,Finset.sdiff_self,Finset.sdiff_self,Finset.card_empty,Finset.sum_empty,Nat.add_zero,List.drop_zero] at arr
    simpa only [deleteVertsEdges_empty,hRfin,Finset.sdiff_self,Finset.sum_empty,Finset.card_empty,
      Nat.add_zero,List.drop_zero,G₁,TrappedWitness.a',TrappedWitness.W₁] using arr
theorem fitBdry_budget_blue_multi {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {h t : ℕ} (hh : 2 ≤ h) (ht : t < w.a'.length) (htK : t ≤ w.K_star.card)
    (hy : 1 ≤ countGe w.b' h)
    (hit : starPackCapGe (w.b.drop ctx.X.card) h (w.K_star.card-t+(w.b_star-t))+
        (∑ K ∈ ctx.Ks.toFinset.erase w.K_star \ w.Ks₁, (K.card+bdryDef ctx.G ctx.D K)/(h+1)) <
      w.W₂+countGe w.b' h) :
    w.a'.length+w.W₂+countGe w.b' h ≤ starPackCapGe (w.b.drop ctx.X.card) h (w.K_star.card-t+(w.b_star-t))+
      (∑ K ∈ ctx.Ks.toFinset.erase w.K_star \ w.Ks₁, (K.card+bdryDef ctx.G ctx.D K)/(h+1)) + t+1+
      tauAB ctx.H 0 (h-1) := by
  let R := ctx.Ks.filter (fun K => decide (K ∈ w.Ks₁))
  let B := ctx.Ks.filter (fun K => decide (K ∉ w.Ks₁))
  let G₁ := delIntEdgesList ctx.G R
  obtain ⟨hK,hBe,hdel,hArr⟩ := delete_red_first w
  change w.K_star ∈ B at hK
  change B.toFinset.erase w.K_star = ctx.Ks.toFinset.erase w.K_star \ w.Ks₁ at hBe
  change delIntEdgesList G₁ B = delIntEdgesList ctx.G ctx.Ks at hdel
  change Arrows G₁ (starForestL w.a') (starForestL w.b) at hArr
  have hbf (K : Finset (Fin ctx.N)) (hKm : K ∈ B) :
      ∑ x ∈ K, (delIntEdgesList G₁ B).degree x ≤ bdryDef ctx.G ctx.D K := by
    rw [hdel]
    have hm := (List.mem_filter.mp hKm).1
    exact sum_degree_delIntEdgesList_le_bdryDef hm (ctx.hcomp K hm)
  have hc : countGe (w.b.drop ctx.X.card) h = w.W₂+countGe w.b' h := by
    have hd := ns_countGe_drop_antitone w.hb.2.2 (w.W₂+ctx.X.card) h
    change countGe w.b' h = countGe w.b h-(w.W₂+ctx.X.card) at hd
    have hp : w.W₂+ctx.X.card ≤ countGe w.b h := by
      by_contra hn
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge hn)] at hd
      linarith only [hy,hd]
    rw [ns_countGe_drop_antitone w.hb.2.2 ctx.X.card h]
    have hpX : ctx.X.card ≤ countGe w.b h := le_trans (Nat.le_add_left ..) hp
    linarith only [hd,Nat.sub_add_cancel hp,Nat.sub_add_cancel hpX]
  have hne : 1 ≠ h := Nat.ne_of_lt hh
  have hdisjB : B.Pairwise Disjoint := ctx.hdisj.filter _
  have hτ := lemma43_multi_smart_symm w.ha' w.hb hArr hdisjB hK (Finset.empty_subset _)
    (X := ctx.X) hbf (by decide : 1 ≤ 1) hh htK
    (by simpa only [noTrigBCap,hne,if_false,hBe,Finset.sdiff_empty,hc,TrappedWitness.b_star] using hit)
    (by simpa only [Finset.sum_empty,Nat.zero_add,countGe_one_eq_length w.ha'] using ht)
  simp only [noTrigBCap,hne,if_false,Finset.sum_empty,Finset.sdiff_empty,Nat.add_zero,
    countGe_one_eq_length w.ha',hc,hBe,hdel] at hτ
  simpa only [Nat.add_assoc,Nat.sub_self,TrappedWitness.b_star,CaseIICtx.H] using hτ
private lemma blue_q_le_half {ctx : CaseIICtx} {K : Finset (Fin ctx.N)} (hK : K ∈ ctx.Ks)
    {h : ℕ} (hh : 4 ≤ h) : (K.card+bdryDef ctx.G ctx.D K)/(h+1) ≤ K.card/2 :=
  le_trans (Nat.div_le_div_left (show 3 ≤ h+1 by linarith only [hh]) (by decide : 0 < 3))
    (fitBdry_budget_q_other hK)
theorem fitBdry_budget_blue_cutoff {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star)
    {h : ℕ} (hh : 4 ≤ h) (hn : ¬ IsZOCovered ctx h)
    (hf : layerW ctx.F h+w.w_star ≤ ctx.Δ+(w.a'.length+countGe w.b' h-1)) :
    let c := w.w_star+1-w.a'.length
    let Q := ∑ K ∈ ctx.Ks.toFinset.erase w.K_star \ w.Ks₁, (K.card+bdryDef ctx.G ctx.D K)/(h+1)
    (h+1)*(w.W₂-Q+c+1) ≤ w.w_star+1+c := by
  intro c Q
  have hpack := (fitBdry_open_filtered_mul w.b' h).trans (fitBdry_open_budget_pack htop w hs hh hn hf)
  have hy4 := (Nat.mul_le_mul_right (countGe w.b' h) hh).trans hpack
  have hpos : ctx.Δ < layerW ctx.F h := Nat.lt_of_not_ge (fun hle =>
    hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le_trans hle (Nat.le_add_right ..)⟩)
  have hs1 := isValidSeq_length_pos w.ha'
  have hsy := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))
  have hb := (ctx.hK_bounds w.hK).1
  change 3*w.b_star < ctx.D at hb
  have hd := (ctx.hK_bounds w.hK).2.2.2
  change ctx.D ≤ 2*w.w_star at hd
  have ht : w.a'.length-1 < w.a'.length := Nat.sub_lt hs1 (by decide)
  have htK : w.a'.length-1 ≤ w.K_star.card := by linarith only [Nat.sub_le w.a'.length 1,hs,w.hK_card]
  have hbs : w.b_star ≤ w.a'.length-1 := by
    linarith only [hf,hpos,hsy,hy4,hb,hd,Nat.sub_add_cancel hs1]
  have hc : c+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have he : w.K_star.card-(w.a'.length-1)=w.w_star+1+c := by
    linarith only [Nat.sub_add_cancel htK,Nat.sub_add_cancel hs1,hc,w.hK_card]
  have hQ : Q ≤ w.W₂ := Finset.sum_le_sum (fun K hK => blue_q_le_half
    (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)) hh)
  let m := starPackCapGe (w.b.drop ctx.X.card) h (w.w_star+1+c)
  have hy : c < countGe w.b' h := by linarith only [hf,hpos,hsy,hc]
  have hmin : w.W₂-Q+c+1 ≤ m := by
    by_contra hn'
    have hl := Nat.le_of_lt_succ (Nat.lt_of_not_ge hn')
    have hit : m+Q < w.W₂+countGe w.b' h := by linarith only [hl,hy,Nat.sub_add_cancel hQ]
    have hτ := fitBdry_budget_blue_multi w (le_trans (by decide : 2 ≤ 4) hh) ht htK
      (lt_of_le_of_lt (Nat.zero_le c) hy) (by
        simpa only [Nat.sub_eq_zero_of_le hbs,Nat.add_zero,he,m,Q] using hit)
    simp only [Nat.sub_eq_zero_of_le hbs,Nat.add_zero,he] at hτ
    change w.a'.length+w.W₂+countGe w.b' h ≤ m+Q+(w.a'.length-1)+1+tauAB ctx.H 0 (h-1) at hτ
    exact hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,by
      linarith only [hτ,hf,hsy,hl,Nat.sub_add_cancel hQ,Nat.sub_add_cancel hs1,hc]⟩
  have hdiv : m ≤ (w.w_star+1+c)/(h+1) := starPackCapGe_le_div ..
  exact (Nat.mul_le_mul_left _ (le_trans hmin hdiv)).trans (Nat.mul_div_le ..)
theorem fitBdry_budget_blue_dimension {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star)
    {h : ℕ} (hh : 4 ≤ h) (hn : ¬ IsZOCovered ctx h)
    (hf : layerW ctx.F h+w.w_star ≤ ctx.Δ+(w.a'.length+countGe w.b' h-1))
    {K : Finset (Fin ctx.N)} (hK : K ∈ ctx.Ks.toFinset.erase w.K_star \ w.Ks₁) :
    7*ctx.D + 24*(w.w_star+1-w.a'.length)+20 ≤ 6*w.w_star := by
  let B := ctx.Ks.toFinset.erase w.K_star \ w.Ks₁
  let q := fun K : Finset (Fin ctx.N) => (K.card+bdryDef ctx.G ctx.D K)/(h+1)
  let Q := ∑ K ∈ B, q K
  let c := w.w_star+1-w.a'.length
  have hdom (L) (hL : L ∈ B) : q L ≤ L.card/2 := blue_q_le_half
    (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hL).1)) hh
  have hQ : Q ≤ w.W₂ := Finset.sum_le_sum hdom
  have hR := Finset.sum_le_sum (s := B.erase K) (fun L hL => hdom L (Finset.mem_of_mem_erase hL))
  have hsumq := Finset.add_sum_erase B q hK
  have hsumw := Finset.add_sum_erase B (fun L => L.card/2) hK
  change q K+_ = Q at hsumq
  change K.card/2+_ = w.W₂ at hsumw
  have hG : K.card/2 ≤ (w.W₂-Q)+q K := by linarith only [hsumq,hsumw,hR,Nat.sub_add_cancel hQ]
  have hcut := fitBdry_budget_blue_cutoff htop w hs hh hn hf
  change (h+1)*(w.W₂-Q+c+1) ≤ w.w_star+1+c at hcut
  have h5 := Nat.mul_le_mul_right (w.W₂-Q+c+1) (Nat.succ_le_succ hh)
  have h5q := Nat.mul_le_mul_right (q K) (Nat.succ_le_succ hh)
  have hq : (h+1)*q K ≤ K.card+bdryDef ctx.G ctx.D K := Nat.mul_div_le ..
  have hm := List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)
  have hb := (ctx.hK_bounds hm).1
  have hd := (ctx.hK_bounds hm).2.2.2
  change 7*ctx.D+24*c+20 ≤ 6*w.w_star
  linarith only [hcut,h5,h5q,hq,hG,ctx.hodd K hm,hb,hd]
end Erdos561
end Mod175
section Mod176
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma pos_head {l : List ℕ} (hl : IsValidSeq l) {u : ℕ} (hu : 1 ≤ countGe l u) : u ≤ l.headD 0 := by
  by_contra hn
  have hz : countGe l u = 0 := by
    rw [countGe_eq_card_fin,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro i _ hi
    have h := isValidSeq_antitone hl (show (⟨0,isValidSeq_length_pos hl⟩ : Fin l.length) ≤ i from
      Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hhd : l.headD 0 = l[0]'(isValidSeq_length_pos hl) := by
      cases l with
      | nil => exact absurd rfl hl.1
      | cons _ _ => rfl
    exact hn (le_trans hi (le_trans h (Nat.le_of_eq hhd.symm)))
  linarith only [hu,hz]
theorem fitBdry_budget_red_extraction {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {K : Finset (Fin ctx.N)} (hK : K ∈ w.Ks₁) (hx : 1 ≤ countGe w.a' 2) :
    ∃ (G : SimpleGraph (Fin ctx.N)) (A : List ℕ), IsValidSeq A ∧
      Arrows G (starForestL A) (starForestL w.b') ∧ delIntEdges G w.K_star=ctx.H ∧
      w.a'.length ≤ A.length ∧ countGe w.a' 2+(K.card/2-(K.card+bdryDef ctx.G ctx.D K)/3) ≤ countGe A 2 := by
  let P := ctx.Ks.filter (fun L => decide (L ≠ w.K_star))
  let R := w.Ks₁.erase K
  let g := ∑ L ∈ R, L.card/2
  let z := K.card/2
  let q := (K.card+bdryDef ctx.G ctx.D K)/3
  let a₀ := w.a.drop g
  let A := exactRemQ a₀ z (bdryDef ctx.G ctx.D K)
  let B := w.b.drop w.W₂
  let G₀ := delIntEdgesList ctx.G P
  have hP (L) : L ∈ P ↔ L ∈ ctx.Ks ∧ L ≠ w.K_star := by
    change L ∈ ctx.Ks.filter (fun L => decide (L ≠ w.K_star)) ↔ _
    rw [List.mem_filter,decide_eq_true_eq]
  have hPm : P.toFinset=ctx.Ks.toFinset.erase w.K_star := by
    ext L
    simp only [List.mem_toFinset,hP,Finset.mem_erase,and_comm]
  have hKm := List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK))
  have hKP : K ∈ P := (hP _).mpr ⟨hKm,(Finset.mem_erase.mp (w.hKs₁ hK)).1⟩
  have hR : R ⊆ P.toFinset.erase K := by
    intro L hL
    obtain ⟨hl,hr⟩ := Finset.mem_erase.mp hL
    rw [hPm]
    exact Finset.mem_erase.mpr ⟨hl,w.hKs₁ hr⟩
  have hB : P.toFinset.erase K \ R = ctx.Ks.toFinset.erase w.K_star \ w.Ks₁ := by
    rw [hPm]
    ext L
    simp only [Finset.mem_sdiff,Finset.mem_erase,R]
    by_cases hLK : L=K
    · subst L
      constructor
      · rintro ⟨⟨hne,_⟩,_⟩
        exact (hne rfl).elim
      · rintro ⟨_,hno⟩
        exact (hno hK).elim
    · tauto
  have hg : z+g=w.W₁ := Finset.add_sum_erase w.Ks₁ (fun L => L.card/2) hK
  have haeq : a₀.drop z=w.a' := by
    change (w.a.drop g).drop z=w.a.drop w.W₁
    rw [List.drop_drop,Nat.add_comm g z,hg]
  have hbeq : B.drop ctx.X.card = w.b' := by
    change (w.b.drop w.W₂).drop ctx.X.card = w.b.drop (w.W₂+ctx.X.card)
    rw [List.drop_drop]
  have hlen (l : List ℕ) (n : ℕ) (hp : 1 ≤ (l.drop n).length) : n < l.length := by
    rw [List.length_drop] at hp
    by_contra hn
    rw [Nat.sub_eq_zero_of_le (le_of_not_gt hn)] at hp
    exact (by decide : ¬ (1 ≤ (0 : ℕ))) hp
  have ha₀ : IsValidSeq a₀ := by
    have hp := isValidSeq_length_pos w.ha'
    rw [← haeq] at hp
    have hl := hlen _ _ hp
    have hp₀ : 1 ≤ a₀.length := le_trans (Nat.succ_le_succ (Nat.zero_le z)) hl
    exact isValidSeq_drop w.ha g (hlen _ _ hp₀)
  have hBpos := isValidSeq_length_pos w.hb'
  rw [← hbeq] at hBpos
  have hXB := hlen _ _ hBpos
  have hBlen : 1 ≤ B.length := le_trans (Nat.succ_le_succ (Nat.zero_le ctx.X.card)) hXB
  have hBv : IsValidSeq B := isValidSeq_drop w.hb w.W₂ (hlen _ _ hBlen)
  have hd := ns_countGe_drop_antitone ha₀.2.2 z 2
  rw [haeq] at hd
  have hz : z ≤ countGe a₀ 2 := by
    by_contra hn
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge hn)] at hd
    linarith only [hx,hd]
  have hca : countGe a₀ 2=z+countGe w.a' 2 := by linarith only [hd,Nat.sub_add_cancel hz]
  have hq : q ≤ z := fitBdry_budget_q_other hKm
  have hhead := pos_head ha₀ (show 1 ≤ countGe a₀ 2 by linarith only [hx,hca,Nat.zero_le z])
  have hrem := exactRemQCount_ge_sub a₀ z (bdryDef ctx.G ctx.D K) le_rfl hhead
  have hqe : gap2Q z (bdryDef ctx.G ctx.D K) 2=q := by
    change (2*(K.card/2)+1+bdryDef ctx.G ctx.D K)/3 = _
    rw [← ctx.hodd K hKm]
  rw [hqe,min_eq_right hq] at hrem
  have hgain : countGe w.a' 2+(z-q) ≤ exactRemQCount a₀ z (bdryDef ctx.G ctx.D K) 2 := by
    linarith only [hrem,hca,Nat.sub_add_cancel hq,Nat.sub_add_cancel (le_trans hq hz)]
  have hp1 := le_trans (le_trans hx (le_trans (Nat.le_add_right ..) hgain))
    (exactRemQCount_antitone a₀ z (bdryDef ctx.G ctx.D K) (by decide : 1 ≤ 2))
  have hA : IsValidSeq A := isValidSeq_exactRemQ a₀ z (bdryDef ctx.G ctx.D K) hp1
  have hdA := exactRemQCount_ge_drop a₀ ha₀ z (bdryDef ctx.G ctx.D K) (v := 1) le_rfl
  rw [haeq,countGe_one_eq_length w.ha'] at hdA
  have hsA : w.a'.length ≤ A.length := by
    rw [← countGe_one_eq_length hA]
    exact le_trans hdA (Nat.le_of_eq (countGe_exactRemQ a₀ z _ le_rfl).symm)
  have hβ : (∑ L ∈ P.toFinset.erase K \ R,L.card/2)=w.W₂ := by rw [hB]; rfl
  have hα : (∑ L ∈ R,L.card/2)+(∅ : Finset (Fin ctx.N)).card=g := Nat.add_zero _
  have hAr := arrows_exactRemQ_single_left w.ha w.hb w.hArr hKP hR (X := ∅) (ctx.hodd _ hKm)
    (sum_degree_delIntEdgesList_le_bdryDef hKP (ctx.hcomp _ hKm))
    (by rw [hα]; exact isValidSeq_length_pos ha₀)
    (by rw [hβ]; exact hBlen) (by rw [hα]; exact hp1)
  dsimp only at hAr
  rw [hα,hβ,deleteVertsEdges_empty] at hAr
  change Arrows G₀ (starForestL A) (starForestL B) at hAr
  have hAX := arrows_deleteVertsEdges_right hA hBv hAr ctx.X hXB
  rw [hbeq] at hAX
  refine ⟨_,A,hA,hAX,?_,hsA,le_trans hgain (Nat.le_of_eq (countGe_exactRemQ a₀ z _ (by decide : 1 ≤ 2)).symm)⟩
  ext x y
  simp only [delIntEdges_adj,deleteVertsEdges,CaseIICtx.H,G₀,delIntEdgesList_adj_iff,hP]
  constructor
  · rintro ⟨⟨⟨hG,hP'⟩,hx',hy'⟩,hK'⟩
    refine ⟨⟨hG,fun L hLm => ?_⟩,hx',hy'⟩
    by_cases heq : L=w.K_star
    · simpa only [heq] using hK'
    · exact hP' L ⟨hLm,heq⟩
  · rintro ⟨⟨hG,hh⟩,hx',hy'⟩
    exact ⟨⟨⟨hG,fun L hLm => hh L hLm.1⟩,hx',hy'⟩,hh _ w.hK⟩
end Erdos561
end Mod176
section Mod177
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem fitBdry_open_red_volume_blue {N : ℕ} {G : SimpleGraph (Fin N)}
    {A B : List ℕ} (hA : IsValidSeq A) (hB : IsValidSeq B) (arr : Arrows G (starForestL A) (starForestL B))
    (K : Finset (Fin N)) {h t : ℕ} (hh : 2 ≤ h) (ht : t ≤ K.card)
    (hvol : K.card-t < excessSum A+2*A.length) :
    countGe B h ≤ t+tauAB (delIntEdges G K) 0 (h-1) := by
  by_cases hy : countGe B h ≤ t
  · exact hy.trans (Nat.le_add_right ..)
  obtain ⟨U,hUK,htU⟩ := Finset.exists_subset_card_eq ht
  let C := K \ U
  have hcard : C.card=K.card-t := (Finset.card_sdiff_of_subset hUK).trans (congrArg (K.card-·) htU)
  have hnot : C.card < excessSum A+2*A.length := hcard ▸ hvol
  have hcap := starPackCap_lt_of_not_fit hA hnot
  have hm : C ∈ [C] := List.mem_singleton_self _
  have he : [C].toFinset.erase C=∅ := Finset.erase_singleton _
  have hdrop := ns_countGe_drop_antitone hB.2.2 t h
  have hpos : 1 ≤ countGe (B.drop t) h := by
    have hlt := Nat.succ_le_of_lt (lt_of_not_ge hy)
    linarith only [hlt,hdrop,Nat.sub_add_cancel (le_of_lt (lt_of_not_ge hy))]
  have hτ := caseII_u43_m_obstruction_symm hA hB arr hm (Finset.empty_subset _) (X := U) hh
    (by simpa only [he,Finset.sdiff_empty,Finset.sum_empty,Nat.zero_add,htU] using hpos)
    (by simpa only [Finset.sum_empty,List.drop_zero] using hnot)
  dsimp only at hτ
  rw [he,Finset.sdiff_empty,Finset.sum_empty,Nat.zero_add,htU,List.drop_zero] at hτ
  have hsub : deleteVertsEdges (delIntEdges G C) U ≤ delIntEdges G K := by
    intro x y hexy
    change (delIntEdges G C).Adj x y ∧ x ∉ U ∧ y ∉ U at hexy
    obtain ⟨⟨hg,hc⟩,hx,hy'⟩ := (and_congr_left' (delIntEdges_adj G C x y)).mp hexy
    exact (delIntEdges_adj G K x y).mpr ⟨hg,fun ⟨hxK,hyK⟩ =>
      hc ⟨Finset.mem_sdiff.mpr ⟨hxK,hx⟩,Finset.mem_sdiff.mpr ⟨hyK,hy'⟩⟩⟩
  change A.length+countGe (B.drop t) h ≤ starPackCap A C.card+1+tauAB (deleteVertsEdges (delIntEdges G C) U) 0 (h-1) at hτ
  linarith only [hτ,hcap,hdrop,Nat.sub_add_cancel (le_of_lt (lt_of_not_ge hy)),tauAB_mono hsub 0 (h-1)]
theorem fitBdry_budget_red_high {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs : w.a'.length ≤ w.w_star) {K : Finset (Fin ctx.N)} (hK : K ∈ w.Ks₁)
    (hx : 1 ≤ countGe w.a' 2) {h : ℕ} (hh : 2 ≤ h) :
    countGe w.b' h ≤ (2*(w.w_star+1-w.a'.length) -
      (countGe w.a' 2+(K.card/2-(K.card+bdryDef ctx.G ctx.D K)/3)))+tauAB ctx.H 0 (h-1) := by
  obtain ⟨G,A,hA,arr,hdel,hsA,hgain⟩ := fitBdry_budget_red_extraction w hK hx
  let e := countGe w.a' 2+(K.card/2-(K.card+bdryDef ctx.G ctx.D K)/3)
  let c := w.w_star+1-w.a'.length
  have hc : c+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hcsmall : c ≤ w.w_star := by linarith only [hc,isValidSeq_length_pos w.ha']
  have ht : 2*c-e ≤ w.K_star.card := by linarith only [Nat.sub_le (2*c) e,hcsmall,w.hK_card]
  have heA : countGe A 2 ≤ excessSum A := by
    simpa only [Nat.reduceSub,Nat.one_mul] using mul_countGe_le_excessSum hA (U := 2) le_rfl
  have hvol : w.K_star.card-(2*c-e) < excessSum A+2*A.length := by
    have hupper : 2*c ≤ (2*c-e)+e := by
      by_cases hle : e ≤ 2*c
      · rw [Nat.sub_add_cancel hle]
      · exact (le_of_not_ge hle).trans (Nat.le_add_left ..)
    change e ≤ countGe A 2 at hgain
    linarith only [hupper,hgain,heA,hsA,hc,w.hK_card,Nat.sub_add_cancel ht]
  have hτ := fitBdry_open_red_volume_blue hA w.hb' arr w.K_star hh ht hvol
  rw [hdel] at hτ
  exact hτ
end Erdos561
end Mod177
section Mod178
open Finset
namespace Erdos561
open scoped Classical
theorem fitBdry_budget_red_gain {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {K : Finset (Fin ctx.N)} (hK : K ∈ w.Ks₁) :
    w.b_star ≤ 6*(K.card/2-(K.card+bdryDef ctx.G ctx.D K)/3)+1 := by
  have hm := List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK))
  have hb := ctx.hK_bounds hm
  nth_rw 2 [ctx.hodd K hm]
  exact (w_sub_q2_of_b ctx.hD5 (ctx.hK_bounds w.hK).1 hb.2.2.2 hb.1).2
theorem fitBdry_budget_red_close {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hs : w.a'.length ≤ w.w_star)
    {K : Finset (Fin ctx.N)} (hK : K ∈ w.Ks₁) (hx : 1 ≤ countGe w.a' 2)
    (hsize : w.w_star ≤ 12*(K.card/2-(K.card+bdryDef ctx.G ctx.D K)/3)+20)
    (h₃ : layerW ctx.F 3+fitBdry_budget_component_credit w ≤ ctx.Δ+tauAB ctx.H 1 1)
    {S₂ : ℕ} (h₂ : layerW ctx.F 2+S₂ ≤ ctx.Δ+tauAB ctx.H 0 1)
    (hf : ∀ h ∈ Icc 4 ctx.D, ¬ IsZOCovered ctx h →
      layerW ctx.F h+w.w_star ≤ ctx.Δ+(w.a'.length+countGe w.b' h-1)) : ctx.Goal := by
  classical
  let g := K.card/2-(K.card+bdryDef ctx.G ctx.D K)/3
  let e := countGe w.a' 2+g
  let c := w.w_star+1-w.a'.length
  let B := fun h => ctx.Δ+tauAB ctx.H 0 (h-1)
  let d := fun h => layerW ctx.F h-B h
  let T := (Icc 4 ctx.D).filter (fun h => ¬ IsZOCovered ctx h)
  have hsub : T ⊆ Icc 4 ctx.D := Finset.filter_subset ..
  have hn : ∀ h ∈ T, ¬ IsZOCovered ctx h := fun _ hm => (Finset.mem_filter.mp hm).2
  have hss := fun h (hm : h ∈ T) => hf h (hsub hm) (hn h hm)
  have hd (h) (_ : h ∈ Icc 4 ctx.D) (hz : ¬ IsZOCovered ctx h) :
      layerW ctx.F h ≤ ctx.Δ+tauAB ctx.H 0 (h-1)+d h := by
    have hp : B h ≤ layerW ctx.F h := le_of_lt (Nat.lt_of_not_ge (fun hle =>
      hz ⟨0,h-1,Nat.zero_add _,Or.inl rfl,hle⟩))
    exact Nat.le_of_eq (Nat.add_sub_of_le hp).symm
  apply fitBdry_open_budget_dp_cost htop w h₃ h₂ d hd
  change (∑ h ∈ T,d h)+1 ≤ S₂+fitBdry_budget_component_credit w+ctx.Bonus
  by_cases hne : T.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty,Nat.zero_add]
    exact le_trans ctx.hBonus_pos (Nat.le_add_left ..)
  have hc : c+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hs1 := isValidSeq_length_pos w.ha'
  have hper (h : ℕ) (hm : h ∈ T) :
      1 ≤ d h ∧ e+d h ≤ c ∧ c+d h ≤ countGe w.b' h := by
    have hhi := (Finset.mem_Icc.mp (hsub hm)).1
    have hpos : B h < layerW ctx.F h := Nat.lt_of_not_ge (fun hle =>
      hn h hm ⟨0,h-1,Nat.zero_add _,Or.inl rfl,hle⟩)
    have heq : d h+B h=layerW ctx.F h := Nat.sub_add_cancel (le_of_lt hpos)
    have hdpos : 1 ≤ d h := by linarith only [hpos,heq]
    have hsy := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))
    have hτ := fitBdry_budget_red_high w hs hK hx (le_trans (by decide : 2 ≤ 4) hhi)
    change countGe w.b' h ≤ 2*c-e+tauAB ctx.H 0 (h-1) at hτ
    have heq' : d h+(ctx.Δ+tauAB ctx.H 0 (h-1))=layerW ctx.F h := heq
    have hy : c+d h+tauAB ctx.H 0 (h-1) ≤ countGe w.b' h := by
      linarith only [hss h hm,hc,hsy,heq']
    have hec : e ≤ 2*c := by
      by_contra hneg
      rw [Nat.sub_eq_zero_of_le (le_of_not_ge hneg),Nat.zero_add] at hτ
      linarith only [hτ,hy,hdpos,Nat.zero_le c]
    refine ⟨hdpos,?_,?_⟩
    · linarith only [hτ,hy,Nat.sub_add_cancel hec]
    · exact (Nat.le_add_right ..).trans hy
  have hsum := Finset.sum_le_sum (fun h hm => show e+2*d h ≤ countGe w.b' h by
    linarith only [(hper h hm).2.1,(hper h hm).2.2])
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.mul_sum] at hsum
  let r := T.min' hne
  have hrm := T.min'_mem hne
  have hr : 4 ≤ r := (Finset.mem_Icc.mp (hsub hrm)).1
  have hr3 : 3 ≤ r-1 := (Nat.le_sub_one_iff_lt (lt_of_lt_of_le (by decide : 0 < 4) hr)).mpr hr
  have hy : e+2 ≤ countGe w.b' r := by
    linarith only [(hper r hrm).1,(hper r hrm).2.1,(hper r hrm).2.2]
  have hreserved := Nat.mul_le_mul hr3 hy
  have hpop := Nat.mul_le_mul_right e (Finset.card_pos.mpr hne)
  rw [Nat.one_mul] at hpop
  have hdeg := fitBdry_open_budget_sum htop w hs T hsub hne hn hss
  change (r-1)*countGe w.b' r+_ ≤ w.w_star at hdeg
  have htotal : 4*e+6+2*(∑ h ∈ T,d h) ≤ w.w_star := by
    linarith only [hdeg,hreserved,hsum,hpop]
  change w.w_star ≤ 12*g+20 at hsize
  change 4*(countGe w.a' 2+g)+6+2*(∑ h ∈ T,d h) ≤ w.w_star at htotal
  linarith only [hsize,htotal,hx,fitBdry_budget_third htop w,ctx.hBonus_pos,Nat.zero_le S₂]
end Erdos561
end Mod178
section Mod179
open Finset
namespace Erdos561
private lemma budget_two_slices {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hsum : u + v = 2 + 1) :
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by omega
private lemma budget_pack_surplus {W Δ w x t p τ : ℕ} (hx : 1 ≤ x) (hp : p ≤ w)
    (hf : W+w ≤ Δ + (x+t-1)) (hτ : x+t ≤ p+1+τ) : W + (w-p) ≤ Δ+τ := by
  have hpos : 1 ≤ x+t := le_trans hx (Nat.le_add_right ..)
  linarith only [hf, hτ, Nat.sub_add_cancel hpos, Nat.sub_add_cancel hp]
theorem fitBdry_open_budget_right_surplus {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hx : 1 ≤ countGe w.a' 2)
    (hbad : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (hns : ¬ layerW ctx.F 2 + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' 2 - 1)) :
    layerW ctx.F 2 + (w.w_star - starPackCap w.b' w.K_star.card) ≤ ctx.Δ + tauAB ctx.H 0 1 := by
  have hsum := w.hsumΔ
  have hΔ : w.w_star ≤ ctx.Δ := by
    change w.W₁ + w.w_star + w.W₂ + ctx.X.card = ctx.Δ at hsum
    linarith only [hsum, Nat.zero_le w.W₁, Nat.zero_le w.W₂, Nat.zero_le ctx.X.card]
  have hwpos : 1 ≤ layerW ctx.F 2 := by
    by_contra! hz
    have hzero : layerW ctx.F 2 = 0 := Nat.lt_one_iff.mp hz
    apply hns
    rw [hzero, Nat.zero_add]
    exact le_trans hΔ (Nat.le_add_right ..)
  obtain ⟨u,v,hu,hv,hsumuv,hW⟩ := fitBdry_k0_UV_le w htop.hk0 (by decide : 1 ≤ 2) hwpos
  rcases budget_two_slices hu hv hsumuv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [countGe_one_eq_length w.ha'] at hW
    exact (hns hW).elim
  · rw [countGe_one_eq_length w.hb'] at hW
    have hbad' : w.K_star.card < excessSum w.b' + 2 * w.b'.length := by
      rwa [Nat.add_comm]
    have hτ := u43_m_obstruction_right w.ha w.hb w.hArr w.hK w.hKs₁ (by decide : 2 ≤ 2) hx hbad'
    change countGe w.a' 2 + w.b'.length ≤ starPackCap w.b' w.K_star.card + 1 + tauAB ctx.H 1 0 at hτ
    rw [tauAB_swap] at hτ
    have hp : starPackCap w.b' w.K_star.card ≤ w.w_star := by
      rw [w.hK_card]
      exact starPackCap_le_half w.hb' w.w_star
    exact budget_pack_surplus hx hp hW hτ
end Erdos561
end Mod179
section Mod180
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma fitBdry_open_slice_le {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0) {h U V : ℕ} (hh : 1 ≤ h) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V)
    (hUV : U + V = h + 1) (hx : 1 ≤ countGe w.a' U) (hy : 1 ≤ countGe w.b' V) :
    ctx.Δ + (countGe w.a' U + countGe w.b' V - 1) ≤ layerW ctx.F h + w.w_star := by
  obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha₀_eq, hb₀_eq⟩ := mem_shiftFam_iff.mp w.hmem
  dsimp only at ha₀_eq hb₀_eq
  have hc₀0 : c₀ = 0 := by omega
  subst hc₀0
  have ha_eq : w.a = ctx.n.drop x₀ := by
    rw [ha₀_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
  have hb_eq : w.b = ctx.m.drop (ctx.d - x₀) := by
    rw [hb₀_eq, hk0, Nat.sub_zero]
    exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))
  have ha'U : countGe w.a' U = countGe ctx.n U - x₀ - w.W₁ := by
    dsimp only [TrappedWitness.a']
    rw [ha_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2 (x₀ + w.W₁) U]; omega
  have hb'V : countGe w.b' V = countGe ctx.m V - (ctx.d - x₀) - (w.W₂ + ctx.X.card) := by
    dsimp only [TrappedWitness.b']
    rw [hb_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₀ + (w.W₂ + ctx.X.card)) V]
    omega
  have hx₀d := ctx.hS x₀ hx₀S
  have hge := layerW_shiftFam_ge_of_UV ctx.hn ctx.hm ctx.hS hx₀S (k := ctx.k) hh hU1 hV1
    (by rw [hk0]; omega) (by omega) (by omega)
  have hsumΔ := w.hsumΔ
  change countGe ctx.n U + countGe ctx.m V - ctx.d - 1 ≤ layerW ctx.F h at hge
  dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'V hx hy ⊢
  omega
lemma fitBdry_open_nonZO_x_lt {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b') {h : ℕ} (hh2 : 2 ≤ h)
    (hnotZO : ¬ IsZOCovered ctx h) (hx : 1 ≤ countGe w.a' h) :
    ctx.Δ + (countGe w.a' h + w.b'.length - 1) < layerW ctx.F h + w.w_star := by
  have hKcard := w.hK_card
  have hnotfitB : w.K_star.card < excessSum w.b' + 2 * w.b'.length := by omega
  have hu43 := u43_m_obstruction_right w.ha w.hb w.hArr w.hK w.hKs₁ hh2 hx hnotfitB
  change countGe w.a' h + w.b'.length ≤ starPackCap w.b' w.K_star.card + 1 + tauAB ctx.H (h - 1) 0 at hu43
  rw [hKcard] at hu43
  have hcap : starPackCap w.b' (2 * w.w_star + 1) ≤ w.w_star := starPackCap_le_half w.hb' w.w_star
  by_contra hle
  exact hnotZO ⟨h - 1, 0, by omega, Or.inr (Or.inl rfl), by omega⟩
lemma fitBdry_open_F'_ge {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hk0 : ctx.k = 0) {h : ℕ} (hh : 1 ≤ h) (hx : 1 ≤ countGe w.a' h)
    (ht : w.w_star + 1 ≤ w.b'.length) :
    countGe w.a' h + (w.b'.length - w.w_star) - 1 ≤ layerW ctx.F' h := by
  obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha₀_eq, hb₀_eq⟩ := mem_shiftFam_iff.mp w.hmem
  dsimp only at ha₀_eq hb₀_eq
  have hc₀0 : c₀ = 0 := by omega
  subst hc₀0
  have ha_eq : w.a = ctx.n.drop x₀ := by
    rw [ha₀_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
  have hb_eq : w.b = ctx.m.drop (ctx.d - x₀) := by
    rw [hb₀_eq, hk0, Nat.sub_zero]
    exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))
  have ha'U : countGe w.a' h = countGe ctx.n h - x₀ - w.W₁ := by
    dsimp only [TrappedWitness.a']
    rw [ha_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2 (x₀ + w.W₁) h]; omega
  have hb'1 : countGe w.b' 1 = countGe ctx.m 1 - (ctx.d - x₀) - (w.W₂ + ctx.X.card) := by
    dsimp only [TrappedWitness.b']
    rw [hb_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₀ + (w.W₂ + ctx.X.card)) 1]
    omega
  rw [ns_countGe_one_eq_length w.hb'] at hb'1
  have hx₀d := ctx.hS x₀ hx₀S
  have hz := fitBdry_shift_mem_S' w hx₀S
  have hsumΔ := w.hsumΔ
  dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at ha'U hb'1 hx ht ⊢
  have hge := layerW_shiftFam_ge_of_UV ctx.hn ctx.hm ctx.hS' hz (k := ctx.k) (U := h) (V := 1) hh
    hh le_rfl (by rw [hk0]) (by dsimp only [TrappedWitness.W₁]; omega)
    (by dsimp only [TrappedWitness.W₁, CaseIICtx.Δ] at *; omega)
  change countGe ctx.n h + countGe ctx.m 1 - (ctx.d + ctx.Δ) - 1 ≤ layerW ctx.F' h at hge
  dsimp only [CaseIICtx.Δ] at hge hsumΔ
  omega
end Erdos561
end Mod180
section Mod181
open Finset
namespace Erdos561
private lemma higher_single_bound {f d w s y : ℕ} (hs : s ≤ w) (hp : 1 ≤ s)
    (hle : f + w ≤ d + (s + y - 1)) : f ≤ d + (y - (w + 1 - s)) := by
  let c := w + 1 - s
  have hcs : c + s = w + 1 := Nat.sub_add_cancel (by linarith only [hs])
  have hy : 1 ≤ s + y := by linarith only [hp]
  have hlin : f + c ≤ d + y := by linarith only [hle, hcs, Nat.sub_add_cancel hy]
  change f ≤ d + (y - c)
  by_cases hc : c ≤ y
  · linarith only [hlin, Nat.sub_add_cancel hc]
  · linarith only [hlin, Nat.lt_of_not_ge hc, Nat.zero_le (y - c)]
private lemma higher_multi_pos {f d w x y : ℕ}
    (hpos : d < f) (hle : f + w ≤ d + (x + y - 1)) : w + 2 ≤ x + y := by omega
lemma fitBdry_open_higher_counts {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hu : w.u = 1) (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hzo : ¬ IsZOCovered ctx h₀) :
    w.a'.length + countGe w.a' 2 ≤ w.w_star ∧ 2 * countGe w.a' 2 ≤ w.w_star ∧
      3 * countGe w.a' 3 ≤ w.w_star := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [hfit, w.hK_card]
  have hEa := fitBdry_Ea_lt_c w hu hfit hzo
  have hsc := Nat.sub_add_cancel (show w.a'.length ≤ w.w_star + 1 by linarith only [hs])
  have hbudget : w.a'.length + excessSum w.a' ≤ w.w_star := by linarith only [hEa, hsc]
  have hc (i : ℕ) (hi : 1 ≤ i) : countGe w.a' i ≤ w.a'.length := by
    rw [← countGe_one_eq_length w.ha']
    exact countGe_antitone_nat _ hi
  have he2 := mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
  have he3 := mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 3)
  change 1 * countGe w.a' 2 ≤ excessSum w.a' at he2
  change 2 * countGe w.a' 3 ≤ excessSum w.a' at he3
  exact ⟨by linarith only [he2, hbudget], by linarith only [he2, hc 2 (by decide), hbudget],
    by linarith only [he3, hc 3 (by decide), hbudget]⟩
abbrev FitBdryHigherPred {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) : Prop :=
  ∃ V ∈ Icc 3 ctx.D, V + 1 ≤ ctx.D ∧ IsZOCovered ctx V ∧ ¬ IsZOCovered ctx (V + 1) ∧
    ctx.Δ + (countGe w.b' (V + 1) - (w.w_star + 1 - w.a'.length)) < layerW ctx.F (V + 1) ∧
    w.w_star + 2 ≤ countGe w.a' 2 + countGe w.b' V ∧
    w.a'.length + countGe w.b' (V + 1) < countGe w.a' 2 + countGe w.b' V ∧
    layerW ctx.F (V + 1) + w.w_star ≤ ctx.Δ + (countGe w.a' 2 + countGe w.b' V - 1) ∧
    (gap2Q w.w_star w.b_star V < countGe w.b' V ∨ V ≤ 4 ∧ 7 ≤ w.b_star)
private lemma higher_pred_trigger {w b V x y : ℕ} (hw : b + 1 ≤ w) (hV : 3 ≤ V)
    (hx : 2 * x ≤ w) (hxy : w + 2 ≤ x + y) :
    gap2Q w b V < y ∨ V ≤ 4 ∧ 7 ≤ b := by
  by_cases hq : gap2Q w b V < y
  · exact Or.inl hq
  have hmul := Nat.le_trans (Nat.mul_le_mul_left (V + 1) (Nat.le_of_not_gt hq)) (gap2Q_mul_le w b V)
  have h4 := Nat.mul_le_mul_right y (show 4 ≤ V + 1 by linarith only [hV])
  have hb : 7 ≤ b := by linarith only [hmul, h4, hx, hxy]
  refine Or.inr ⟨?_, hb⟩
  by_contra hn
  have h6 := Nat.mul_le_mul_right y (show 6 ≤ V + 1 by linarith only [Nat.lt_of_not_ge hn])
  linarith only [h6, hmul, hw, hx, hxy]
theorem fitBdry_open_higher_small_or {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (hu : w.u = 1)
    (hfit : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hzo : ¬ IsZOCovered ctx h₀) (hnf : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (ht : w.w_star + 1 ≤ w.b'.length)
    {h₁ : ℕ} (hh₁ : h₁ ∈ Icc 2 ctx.D) (hn₁ : ¬ IsZOCovered ctx h₁)
    (hgt₁ : ctx.Δ + (countGe w.b' h₁ - (w.w_star + 1 - w.a'.length)) < layerW ctx.F h₁)
    (hno : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    (hy : 3 * countGe w.b' 2 ≤ 2 * w.w_star + 4) : ctx.Goal ∨ FitBdryHigherPred w := by
  classical
  by_cases hp : FitBdryHigherPred w
  · exact Or.inr hp
  apply Or.inl
  apply fitBdry_t_gt_w_y2_small_close ctx htop w hu hfit hzo hnf ht hh₁ hn₁ hgt₁ hno hy
  intro V hV hzoV hV1 hnV1
  by_contra hle
  have hgt := Nat.lt_of_not_ge hle
  have hD := (Finset.mem_Icc.mp hV1).2
  have hV3 := (Finset.mem_Icc.mp hV).1
  have hh2 : V + 1 ∈ Icc 2 ctx.D := Finset.mem_Icc.mpr ⟨by linarith only [hV3], hD⟩
  obtain ⟨U, T, hU, hT, hUT, hW⟩ := fitBdry_nonZO_uv_of_noRedFB htop.hk0 w hno hh2 hnV1
  obtain ⟨hsx, hx2, hx3⟩ := fitBdry_open_higher_counts w hu hfit hzo
  have hs : w.a'.length ≤ w.w_star := by linarith only [hsx]
  have hpos : ctx.Δ < layerW ctx.F (V + 1) := by
    linarith only [hgt, Nat.zero_le (countGe w.b' (V + 1) - (w.w_star + 1 - w.a'.length))]
  by_cases h1 : U = 1
  · have he : T = V + 1 := by linarith only [h1, hUT]
    rw [h1, he, countGe_one_eq_length w.ha'] at hW
    exact hle (higher_single_bound hs (isValidSeq_length_pos w.ha') hW)
  have hxy := higher_multi_pos hpos hW
  by_cases h2 : U = 2
  · have he : T = V := by linarith only [h2, hUT]
    rw [h2, he] at hxy
    rw [h2, he] at hW
    have hdrop : w.a'.length + countGe w.b' (V + 1) < countGe w.a' 2 + countGe w.b' V := by
      by_contra hn
      have hscore := Nat.sub_le_sub_right (Nat.le_of_not_gt hn) 1
      exact hle (higher_single_bound hs (isValidSeq_length_pos w.ha')
        (le_trans hW (Nat.add_le_add_left hscore ctx.Δ)))
    exact hp ⟨V, hV, hD, hzoV, hnV1, hgt, hxy, hdrop, hW,
      higher_pred_trigger (fitBdry_bstar_lt_wstar htop w) hV3 hx2 hxy⟩
  · have h3 : 3 ≤ U := by omega
    have hxu := countGe_antitone_nat w.a' h3
    have hyt := countGe_antitone_nat w.b' hT
    linarith only [hxy, hxu, hyt, hx3, hy]
end Erdos561
end Mod181
