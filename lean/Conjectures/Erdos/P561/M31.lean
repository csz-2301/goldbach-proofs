import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M25
import Conjectures.Erdos.P561.M29
import Conjectures.Erdos.P561.M30
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod153
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma fitBdry_k0_oneFit_slice_sum_close (ctx : CaseIICtx) {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (hs2 : 2 ≤ w.a'.length) (ht2 : 2 ≤ w.b'.length)
    (hs_le : w.a'.length ≤ w.w_star) (ht_le : w.b'.length ≤ w.w_star)
    (hX2_eq : ∑ k ∈ Finset.Icc 2 ctx.D, countGe w.a' k = excessSum w.a')
    {r ℓ₀ : ℕ} (hr2 : 2 ≤ r)
    (paid : 3 ≤ r ∨ w.b'.length + 3 ≤ w.a'.length + ctx.D + ctx.Bonus) (hr_le_D1 : r ≤ ctx.D - 1)
    (A B : Finset ℕ) (hA_sub : A ⊆ Finset.Icc 1 ctx.D) (hA_card : A.card = r)
    (hunion_eq : A ∪ B = Finset.Icc 1 ctx.D) (hinter_eq : A ∩ B = Finset.Icc 1 ℓ₀)
    (u v fk : ℕ → ℕ)
    (hA_spec : ∀ h ∈ A, fk h + 1 ≤ w.a'.length + countGe w.b' h)
    (hB_spec : ∀ h ∈ B, v h ≤ ℓ₀)
    (huv_I : ∀ h ∈ Finset.Icc 1 ctx.D, 1 ≤ u h ∧ u h ≤ ctx.D ∧ 1 ≤ v h ∧ v h ≤ ctx.D ∧
      u h + v h = h + 1 ∧ fk h + 1 ≤ countGe w.a' (u h) + countGe w.b' (v h))
    (hfk_def : ∀ h, fk h = layerW ctx.F h - (w.W₁ + w.W₂ + ctx.X.card)) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hKcard := w.hK_card
  have hBonus1 : 1 ≤ ctx.Bonus := ctx.hBonus_pos
  have ha'_def : w.a.drop (∑ K ∈ w.Ks₁, K.card / 2) = w.a' := rfl
  have hb'_def : w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card) = w.b' := rfl
  refine goal_of_sum_fk_le w ?_
  have hsum_congr : ∑ h ∈ Finset.Icc 1 ctx.D, (layerW ctx.F h - (w.W₁ + w.W₂ + ctx.X.card)) =
      ∑ h ∈ Finset.Icc 1 ctx.D, fk h := Finset.sum_congr rfl (fun h _ => (hfk_def h).symm)
  rw [hsum_congr]
  let z := w.w_star - w.a'.length
  let Sb_r := ∑ h ∈ Finset.Icc 1 r, countGe w.b' h
  have hMdef_le : (∑ h ∈ Finset.Icc 2 r, (countGe w.b' h - tauAB ctx.H 0 (h - 1))) ≤
      (r - 1) * (2 * z + 2 - excessSum w.a') := by
    calc ∑ h ∈ Finset.Icc 2 r, (countGe w.b' h - tauAB ctx.H 0 (h - 1))
        ≤ ∑ _h ∈ Finset.Icc 2 r, (2 * z + 2 - excessSum w.a') := Finset.sum_le_sum (fun h hh => by
            have hU := fitBdry_U_bound w hfitA (Finset.mem_Icc.mp hh).1
            dsimp only [z] at hU ⊢; omega)
      _ = (r - 1) * (2 * z + 2 - excessSum w.a') := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, show r + 1 - 2 = r - 1 by omega]
  have hmega_raw := zero_bstar_mega_bound w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X) (r := r)
    (by omega) (by rw [ha'_def]; omega) (by rw [hb'_def]; omega) (by rw [hb'_def]; omega)
  change 2 * Sb_r + 2 * w.a'.length ≤ 2 * ctx.H.edgeSet.ncard + 2 * w.w_star +
    (∑ h ∈ Finset.Icc 2 r, (countGe w.b' h - tauAB ctx.H 0 (h - 1))) + 3 at hmega_raw
  have hmul_sub : (r - 1) * (2 * z + 2 - excessSum w.a') + (r - 1) * excessSum w.a' =
      (r - 1) * (2 * z + 2) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by dsimp only [z]; omega)]
  have hmul_rz : (r - 1) * (2 * z + 2) + 2 * z = 2 * r * z + 2 * (r - 1) := by
    have h1 : (r - 1) * (2 * z + 2) = (r - 1) * (2 * z) + (r - 1) * 2 := Nat.mul_add ..
    have h2 : (r - 1) * (2 * z) + 2 * z = r * (2 * z) := by
      rw [show (r - 1) * (2 * z) + 2 * z = ((r - 1) + 1) * (2 * z) by rw [Nat.add_mul, one_mul],
        Nat.sub_add_cancel (by omega)]
    rw [h1]; linarith
  have h2wz : 2 * w.w_star = 2 * w.a'.length + 2 * z := by dsimp only [z]; omega
  have hmega : 2 * Sb_r + (r - 1) * excessSum w.a' ≤
      2 * ctx.H.edgeSet.ncard + 2 * r * z + 2 * (r - 1) + 3 := by
    omega
  have hsumA : ∑ h ∈ A, (fk h + 1) ≤ r * w.a'.length + Sb_r := by
    have hsub_b : ∑ h ∈ A, countGe w.b' h ≤ Sb_r :=
      sum_antitone_subset_le_Icc_u2 (fun h hh => (Finset.mem_Icc.mp (hA_sub hh)).1)
        (le_of_eq hA_card) (fun _ _ _ hij => countGe_antitone_nat w.b' hij)
    calc ∑ h ∈ A, (fk h + 1) ≤ ∑ h ∈ A, (w.a'.length + countGe w.b' h) := Finset.sum_le_sum hA_spec
      _ = r * w.a'.length + ∑ h ∈ A, countGe w.b' h := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hA_card, smul_eq_mul]
      _ ≤ r * w.a'.length + Sb_r := Nat.add_le_add_left hsub_b _
  let I := Finset.Icc 1 ctx.D
  have hI_card : I.card = ctx.D := by dsimp only [I]; rw [Nat.card_Icc]; omega
  have hsumRest : ∑ h ∈ I \ A, (fk h + 1) ≤ excessSum w.a' + (ctx.D - r) * w.b'.length := by
    have hS_prop : ∀ h ∈ I \ A, 2 ≤ h + 1 - ℓ₀ ∧ h + 1 - ℓ₀ ≤ u h ∧ u h ≤ ctx.D ∧
        fk h + 1 ≤ countGe w.a' (u h) + w.b'.length := fun h hh => by
      rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotA⟩
      have hB : h ∈ B := (Finset.mem_union.mp (hunion_eq ▸ hhI)).resolve_left hnotA
      have hvle := hB_spec h hB
      have hgt_l0 : ℓ₀ < h := by
        by_contra hle; push Not at hle
        have hmem : h ∈ A ∩ B := by rw [hinter_eq]; exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hhI).1, hle⟩
        exact hnotA (Finset.mem_inter.mp hmem).1
      have hsp := huv_I h hhI
      have hxy := hsp.2.2.2.2.2
      have hyv_w : countGe w.b' (v h) ≤ w.b'.length :=
        by rw [← countGe_one_eq_length w.hb']; exact countGe_antitone_nat w.b' hsp.2.2.1
      exact ⟨by omega, by omega, hsp.2.1, by omega⟩
    have hX_le : ∑ h ∈ I \ A, countGe w.a' (u h) ≤ excessSum w.a' := by
      rw [← hX2_eq]
      calc ∑ h ∈ I \ A, countGe w.a' (u h)
          ≤ ∑ h ∈ I \ A, countGe w.a' (h + 1 - ℓ₀) :=
            Finset.sum_le_sum (fun h hh => countGe_antitone_nat w.a' (hS_prop h hh).2.1)
        _ = ∑ k ∈ (I \ A).image (fun h => h + 1 - ℓ₀), countGe w.a' k :=
            (Finset.sum_image (fun h1 hh1 h2 hh2 heq => by
              have := (hS_prop h1 hh1).1; have := (hS_prop h2 hh2).1; omega)).symm
        _ ≤ ∑ k ∈ Finset.Icc 2 ctx.D, countGe w.a' k := Finset.sum_le_sum_of_subset (fun k hk => by
            obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hk
            have h1 := hS_prop h hh; have h2 := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hh).1).2
            exact Finset.mem_Icc.mpr ⟨h1.1, by omega⟩)
    have hcard_rest : (I \ A).card = ctx.D - r := by
      rw [Finset.card_sdiff_of_subset hA_sub, hI_card, hA_card]
    calc ∑ h ∈ I \ A, (fk h + 1)
        ≤ ∑ h ∈ I \ A, (countGe w.a' (u h) + w.b'.length) := Finset.sum_le_sum (fun h hh => (hS_prop h hh).2.2.2)
      _ = (∑ h ∈ I \ A, countGe w.a' (u h)) + (ctx.D - r) * w.b'.length := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hcard_rest, smul_eq_mul]
      _ ≤ excessSum w.a' + (ctx.D - r) * w.b'.length := Nat.add_le_add_right hX_le _
  have hsum_all : (∑ h ∈ I, fk h) + ctx.D = (∑ h ∈ A, (fk h + 1)) + ∑ h ∈ I \ A, (fk h + 1) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub,
        Finset.sum_add_distrib, Finset.sum_const, hI_card, smul_eq_mul, mul_one]
  have hrz_eq : r * w.a'.length + r * z = r * w.w_star := by
    rw [← Nat.mul_add]; dsimp only [z]; rw [Nat.add_sub_of_le hs_le]
  have hDw : r * w.w_star + (ctx.D - r) * w.w_star = ctx.D * w.w_star := by
    rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
  have rest_pos : 0 < ctx.D - r := by omega
  have save : (ctx.D-r) * w.b'.length + (w.w_star-w.b'.length) ≤ (ctx.D-r)*w.w_star := by
    have expand := Nat.mul_add (ctx.D-r) w.b'.length (w.w_star-w.b'.length)
    rw [Nat.add_sub_of_le ht_le] at expand
    have := Nat.le_mul_of_pos_left (w.w_star-w.b'.length) rest_pos
    omega
  have hmiracle : (∑ h ∈ I, fk h) + r * z + ctx.D + (w.w_star-w.b'.length) ≤
      ctx.D * w.w_star + excessSum w.a' + Sb_r := by omega
  by_cases high : 3 ≤ r
  · have mir : (∑ h ∈ I, fk h) + r*z + ctx.D ≤ ctx.D*w.w_star + excessSum w.a'+Sb_r := by omega
    have hcl := gap2_mega_miracle_close high (by omega : r+1≤ctx.D) le_rfl mir hmega
    dsimp only [I] at hcl; omega
  · have len := paid.resolve_left high
    have rtwo : r = 2 := by omega
    rw [rtwo] at hmega hmiracle
    norm_num at hmega hmiracle
    dsimp only [I] at hmiracle
    omega
private lemma fitBdry_k0_oneFit_r2_l02_Ea_small_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (w : TrappedWitness ctx 2)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (hw_gt_D : ctx.D + 1 ≤ w.w_star)
    (hs2 : 2 ≤ w.a'.length) (ht2 : 2 ≤ w.b'.length)
    (hs_le : w.a'.length ≤ w.w_star) (ht_le : w.b'.length ≤ w.w_star)
    (hX2_eq : ∑ k ∈ Finset.Icc 2 ctx.D, countGe w.a' k = excessSum w.a')
    (hEa_small : excessSum w.a' + 2 ≤ 3 * w.b_star)
    (u v fk : ℕ → ℕ)
    (hfk_def : ∀ h, fk h = layerW ctx.F h - (w.W₁ + w.W₂ + ctx.X.card))
    (hfk1_bd : fk 1 + 1 ≤ w.a'.length + w.b'.length)
    (hfk2_bd : fk 2 + 1 ≤ w.a'.length + countGe w.b' 2)
    (hv_3D : ∀ h ∈ Finset.Icc 3 ctx.D, 2 ≤ u h ∧ (v h = 1 ∨ v h = 2) ∧
      u h + v h = h + 1 ∧ fk h + 1 ≤ countGe w.a' (u h) + countGe w.b' (v h)) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hb3_top : 3 * w.b_star + 1 ≤ ctx.D := by
    have := htop.hbdry3 w.K_star w.hK; dsimp only [TrappedWitness.b_star]; omega
  have ha'_def : w.a.drop (∑ K ∈ w.Ks₁, K.card / 2) = w.a' := rfl
  have hb'_def : w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card) = w.b' := rfl
  refine goal_of_sum_fk_le w ?_
  have hsum_congr : ∑ h ∈ Finset.Icc 1 ctx.D, (layerW ctx.F h - (w.W₁ + w.W₂ + ctx.X.card)) =
      ∑ h ∈ Finset.Icc 1 ctx.D, fk h := Finset.sum_congr rfl (fun h _ => (hfk_def h).symm)
  rw [hsum_congr]
  have hb_pos : 1 ≤ w.b_star := by omega
  have hB2 : 2 ≤ ctx.Bonus := bonus_ge2_of_bdry_pos ctx htop w.hK hb_pos
  have hxD1_0 : countGe w.a' (ctx.D - 1) = 0 := by
    by_contra hne
    have hmul := mul_countGe_le_excessSum w.ha' (by omega : 2 ≤ ctx.D - 1)
    have : ctx.D - 2 ≤ (ctx.D - 1 - 1) * countGe w.a' (ctx.D - 1) := by
      have : 1 ≤ countGe w.a' (ctx.D - 1) := by omega
      calc ctx.D - 2 = (ctx.D - 1 - 1) * 1 := by omega
        _ ≤ (ctx.D - 1 - 1) * countGe w.a' (ctx.D - 1) := Nat.mul_le_mul_left _ this
    omega
  have hfkD_bd : fk ctx.D + 1 ≤ w.b'.length := by
    have hvD := hv_3D ctx.D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have huD_ge : ctx.D - 1 ≤ u ctx.D := by rcases hvD.2.1 with h1 | h2 <;> omega
    have hxD_0 : countGe w.a' (u ctx.D) = 0 :=
      Nat.eq_zero_of_le_zero (hxD1_0 ▸ countGe_antitone_nat w.a' huD_ge)
    have hyv_t : countGe w.b' (v ctx.D) ≤ w.b'.length := by
      rw [← countGe_one_eq_length w.hb']; exact countGe_antitone_nat w.b' (by rcases hvD.2.1 with h1 | h2 <;> omega)
    have hxy := hvD.2.2.2; omega
  have hS_mid : (∑ h ∈ Finset.Icc 3 (ctx.D - 1), fk h) + (ctx.D - 3) ≤
      excessSum w.a' + (ctx.D - 3) * w.b'.length := by
    have hper : ∀ h ∈ Finset.Icc 3 (ctx.D - 1), fk h + 1 ≤ countGe w.a' (h - 1) + w.b'.length := fun h hh => by
      have hh1 := (Finset.mem_Icc.mp hh).1; have hh2 := (Finset.mem_Icc.mp hh).2
      have hv_h := hv_3D h (Finset.mem_Icc.mpr ⟨hh1, by omega⟩)
      have hu_ge : h - 1 ≤ u h := by rcases hv_h.2.1 with h1 | h2 <;> omega
      have hx_le := countGe_antitone_nat w.a' hu_ge
      have hyv_t : countGe w.b' (v h) ≤ w.b'.length := by
        rw [← countGe_one_eq_length w.hb']; exact countGe_antitone_nat w.b' (by rcases hv_h.2.1 with h1 | h2 <;> omega)
      have hxy := hv_h.2.2.2; omega
    have hsum_a : ∑ h ∈ Finset.Icc 3 (ctx.D - 1), countGe w.a' (h - 1) ≤ excessSum w.a' := by
      rw [← hX2_eq]
      calc ∑ h ∈ Finset.Icc 3 (ctx.D - 1), countGe w.a' (h - 1)
          = ∑ k ∈ (Finset.Icc 3 (ctx.D - 1)).image (fun h => h - 1), countGe w.a' k :=
            (Finset.sum_image (fun h1 hh1 h2 hh2 heq => by
              have := (Finset.mem_Icc.mp hh1).1; have := (Finset.mem_Icc.mp hh2).1; omega)).symm
        _ ≤ ∑ k ∈ Finset.Icc 2 ctx.D, countGe w.a' k := Finset.sum_le_sum_of_subset (fun k hk => by
            obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hk
            have := Finset.mem_Icc.mp hh; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hcard_mid : (Finset.Icc 3 (ctx.D - 1)).card = ctx.D - 3 := by rw [Nat.card_Icc]; omega
    calc (∑ h ∈ Finset.Icc 3 (ctx.D - 1), fk h) + (ctx.D - 3)
        = ∑ h ∈ Finset.Icc 3 (ctx.D - 1), (fk h + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hcard_mid, smul_eq_mul, mul_one]
      _ ≤ ∑ h ∈ Finset.Icc 3 (ctx.D - 1), (countGe w.a' (h - 1) + w.b'.length) := Finset.sum_le_sum hper
      _ = (∑ h ∈ Finset.Icc 3 (ctx.D - 1), countGe w.a' (h - 1)) + (ctx.D - 3) * w.b'.length := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hcard_mid, smul_eq_mul]
      _ ≤ excessSum w.a' + (ctx.D - 3) * w.b'.length := Nat.add_le_add_right hsum_a _
  have hU2 := fitBdry_U_bound w hfitA (by decide : 2 ≤ 2)
  have hmega2_raw := zero_bstar_mega_bound w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X) (r := 2)
    le_rfl (by rw [ha'_def]; omega) (by rw [hb'_def]; omega) (by rw [hb'_def]; omega)
  have h12 : Finset.Icc 1 2 = {1, 2} := by decide
  have h22 : Finset.Icc 2 2 = {2} := by decide
  change 2 * (∑ h ∈ Finset.Icc 1 2, countGe w.b' h) + 2 * w.a'.length ≤
    2 * ctx.H.edgeSet.ncard + 2 * w.w_star +
    (∑ h ∈ Finset.Icc 2 2, (countGe w.b' h - tauAB ctx.H 0 (h - 1))) + 3 at hmega2_raw
  rw [h12, Finset.sum_pair (by decide), h22, Finset.sum_singleton, countGe_one_eq_length w.hb'] at hmega2_raw
  have htau01 : tauAB ctx.H 0 (2 - 1) = tauAB ctx.H 0 1 := rfl
  rw [htau01] at hU2 hmega2_raw
  have hmega2 : 2 * (w.b'.length + countGe w.b' 2) + excessSum w.a' ≤
      2 * ctx.H.edgeSet.ncard + 4 * (w.w_star - w.a'.length) + 5 := by
    have hKcard := w.hK_card; omega
  have hsplit_I : ∑ h ∈ Finset.Icc 1 ctx.D, fk h =
      fk 1 + fk 2 + (∑ h ∈ Finset.Icc 3 (ctx.D - 1), fk h) + fk ctx.D := by
    have hI1 : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hI2 : Finset.Icc 2 ctx.D = insert 2 (Finset.Icc 3 ctx.D) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hI3 : Finset.Icc 3 ctx.D = insert ctx.D (Finset.Icc 3 (ctx.D - 1)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI1, Finset.sum_insert (by simp), hI2, Finset.sum_insert (by simp),
        hI3, Finset.sum_insert (by simp; omega)]
    omega
  rw [hsplit_I]
  exact fitBdry_r2_l02_Ea_small_arith hb3_top hw_gt_D hB2 hs2 hs_le ht_le hEa_small
    hfk1_bd hfk2_bd hS_mid hfkD_bd hmega2
private lemma fitBdry_tau11_cap_ge {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs_le : w.a'.length ≤ w.w_star)
    (hx2_pos : 1 ≤ countGe w.a' 2)
    (hcy : (2 * w.w_star + 1 - (countGe w.a' 2 - 1) + (w.b_star - (countGe w.a' 2 - 1))) / 3 + 1 ≤
      countGe w.b' 2) :
    countGe w.b' 2 ≤
      (2 * w.w_star + 1 - (countGe w.a' 2 - 1) + (w.b_star - (countGe w.a' 2 - 1))) / 3 +
      tauAB ctx.H 1 1 := by
  have hKcard := w.hK_card
  have hx2_s : countGe w.a' 2 ≤ w.a'.length := by
    rw [← countGe_one_eq_length w.ha']; exact countGe_antitone_nat w.a' (by decide)
  set t₀ := countGe w.a' 2 - 1
  have ht₀_le : t₀ ≤ w.K_star.card := by dsimp only [t₀]; omega
  have hbcap_le : noTrigBCap w.b_star 2 2 ≤ w.b_star := by
    unfold noTrigBCap; split_ifs <;> omega
  set Cap0 := starPackCapGe w.b' 2 (w.K_star.card - t₀ + (noTrigBCap w.b_star 2 2 - t₀))
  have hCap0_le : Cap0 ≤ (2 * w.w_star + 1 - t₀ + (w.b_star - t₀)) / 3 := by
    refine le_trans (starPackCapGe_le_div w.b' 2 _) ?_
    exact Nat.div_le_div_right (by omega)
  have hl43 := lemma43_split_pack_obstruction_smart_symm w.ha w.hb w.hArr w.hK w.hKs₁
    (X := ctx.X) w.hbstar_deg (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) ht₀_le
    (lt_of_le_of_lt hCap0_le hcy) (by change t₀ < countGe w.a' 2; omega)
  change countGe w.a' 2 + countGe w.b' 2 ≤ Cap0 + t₀ + 1 + tauAB ctx.H 1 1 at hl43
  dsimp only [t₀] at hCap0_le hl43 ⊢; omega
lemma fitBdry_peel_blue_tight_ctx {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs1 : 1 ≤ w.a'.length)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b') :
    2 * w.b'.length + excessSum w.b' + 2 * (w.a'.length - 1) +
      (∑ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1)) ≤
      w.K_star.card + 2 * ctx.H.edgeSet.ncard := by
  have hW₁_lt : ∑ K ∈ w.Ks₁, K.card / 2 < w.a.length := by
    dsimp only [TrappedWitness.a', TrappedWitness.W₁] at hs1
    rw [List.length_drop] at hs1; omega
  have hb'_def : w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card) = w.b' := rfl
  exact peelDrop_M1_blue_tight (D := ctx.D) w.ha w.hb w.hArr w.hK w.hKs₁
    (X := ctx.X) hW₁_lt (by rw [hb'_def]; exact hb_notfit)
private lemma fitBdry_S_bdry_bound_2 {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs1 : 1 ≤ w.a'.length) (hs_le : w.a'.length ≤ w.w_star)
    (hbs : w.b_star + 1 ≤ w.a'.length) :
    countGe w.b' 2 ≤ (w.a'.length - 1) / 3 + (2 * w.w_star + 2 - w.a'.length) / 3 +
      tauAB ctx.H 0 1 := by
  have hS := fitBdry_S_bdry_bound w hs_le (by omega) (by decide : 2 ≤ 2)
  change countGe w.b' 2 ≤ (w.w_star - (w.w_star + 1 - w.a'.length)) / 3 +
    (w.w_star + (w.w_star + 1 - w.a'.length) + 1) / 3 + tauAB ctx.H 0 1 at hS
  have hc1 : w.w_star - (w.w_star + 1 - w.a'.length) = w.a'.length - 1 := by omega
  have hc2 : w.w_star + (w.w_star + 1 - w.a'.length) + 1 = 2 * w.w_star + 2 - w.a'.length := by omega
  rw [hc1, hc2] at hS
  exact hS
private lemma close_by_dp_tau11_ctx (ctx : CaseIICtx)
    (hall4 : ∀ h ∈ Finset.Icc 4 ctx.D, IsZOCovered ctx h)
    (f : ℕ → ℕ) (hf_def : ∀ h, f h = layerW ctx.F h - ctx.Δ)
    (hpay23 : f 2 + f 3 + 1 ≤ tauAB ctx.H 0 1 + tauAB ctx.H 1 1 + ctx.Bonus) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 4 ctx.D then (hall4 h hh).choose else h - 1
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 4 ctx.D then (hall4 h hh).choose_spec.choose else 0
  have hspec4' : ∀ h ∈ Finset.Icc 4 ctx.D,
      αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h))) := by
    intro h hh; simp only [αf, βf, dif_pos hh]
    have hsp := (hall4 h hh).choose_spec.choose_spec
    exact ⟨hsp.1, hsp.2.1⟩
  have hle4 : ∀ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h ≤ ctx.Δ + tauAB ctx.H (αf h) (βf h) := by
    intro h hh; simp only [αf, βf, dif_pos hh]
    exact (hall4 h hh).choose_spec.choose_spec.2.2
  have hdp := degree_peel_sum_M1_plus_tau11 (D := ctx.D) (α₂ := 0) (β₂ := 1)
    (Nat.le_trans (by decide : 3 ≤ 5) hD5) rfl ctx.hn ctx.hm ctx.hS' ctx.hH_arr αf βf hspec4'
  change layerW ctx.F' 1 + tauAB ctx.H 0 1 + tauAB ctx.H 1 1 +
    ∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h) ≤ ctx.H.edgeSet.ncard + 1 at hdp
  have hW1_u : layerW ctx.F 1 ≤ ctx.Δ + layerW ctx.F' 1 := ctx.h1_untrapped
  have hW2_le : layerW ctx.F 2 ≤ ctx.Δ + f 2 := by have := hf_def 2; omega
  have hW3_le : layerW ctx.F 3 ≤ ctx.Δ + f 3 := by have := hf_def 3; omega
  have hsum4_le : ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h ≤
      (ctx.D - 3) * ctx.Δ + ∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 4 ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) := Finset.sum_le_sum hle4
      _ = (ctx.D - 3) * ctx.Δ + ∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc,
            show ctx.D + 1 - 4 = ctx.D - 3 by omega]
  have hW_split : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      layerW ctx.F 1 + layerW ctx.F 2 + layerW ctx.F 3 + ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h := by
    have h1 : Finset.Icc 1 ctx.D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 ctx.D))) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    ring
  have hΔ_mul : 3 * ctx.Δ + (ctx.D - 3) * ctx.Δ = ctx.D * ctx.Δ := by
    rw [← Nat.add_mul, show 3 + (ctx.D - 3) = ctx.D by omega]
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  show (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  omega
private lemma fitBdry_k0_oneFit_r2_l02_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (w : TrappedWitness ctx 2)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (resolveEndpoint : 3*w.b_star ≤ excessSum w.a'+1 →
      (¬ IsZOCovered ctx 2 ∨ countGe w.b' 2 ≤ gap2Q w.w_star w.b_star 2) ∧
      w.a'.length + excessSum w.a' ≤ w.w_star)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (hw_gt_D : ctx.D + 1 ≤ w.w_star)
    (hs2 : 2 ≤ w.a'.length) (ht2 : 2 ≤ w.b'.length)
    (hs_le : w.a'.length ≤ w.w_star) (ht_le : w.b'.length ≤ w.w_star)
    (hX2_eq : ∑ k ∈ Finset.Icc 2 ctx.D, countGe w.a' k = excessSum w.a')
    (hYb_eq : ∑ ℓ ∈ Finset.Icc 2 ctx.D, countGe w.b' ℓ = excessSum w.b')
    {h₁ : ℕ} (hh₁_3D : h₁ ∈ Finset.Icc 3 ctx.D) (hnotZO₁ : ¬ IsZOCovered ctx h₁)
    (u v fk : ℕ → ℕ)
    (hfk_def : ∀ h, fk h = layerW ctx.F h - (w.W₁ + w.W₂ + ctx.X.card))
    (hfk1_bd : fk 1 + 1 ≤ w.a'.length + w.b'.length)
    (hfk2_bd : fk 2 + 1 ≤ w.a'.length + countGe w.b' 2)
    (hv_3D : ∀ h ∈ Finset.Icc 3 ctx.D, 2 ≤ u h ∧ (v h = 1 ∨ v h = 2) ∧
      u h + v h = h + 1 ∧ fk h + 1 ≤ countGe w.a' (u h) + countGe w.b' (v h)) :
    ctx.Goal := by
  by_cases hD_Ea : 3 * w.b_star ≤ excessSum w.a' + 1
  swap
  · exact fitBdry_k0_oneFit_r2_l02_Ea_small_close ctx htop w hfitA hb_notfit hw_gt_D
      hs2 ht2 hs_le ht_le hX2_eq (by omega) u v fk hfk_def hfk1_bd hfk2_bd hv_3D
  obtain ⟨blue,hsEa_le⟩ := resolveEndpoint hD_Ea
  have hD5 := ctx.hD5
  have hk0 : ctx.k = 0 := htop.hk0
  have hKcard := w.hK_card
  have hBonus1 : 1 ≤ ctx.Bonus := ctx.hBonus_pos
  have ha'_def : w.a.drop (∑ K ∈ w.Ks₁, K.card / 2) = w.a' := rfl
  have hb'_def : w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card) = w.b' := rfl
  have hb_lt : w.b_star + 1 ≤ w.w_star := fitBdry_bstar_lt_wstar htop w
  have hb3_top : 3 * w.b_star + 1 ≤ ctx.D := by
    have := htop.hbdry3 w.K_star w.hK; dsimp only [TrappedWitness.b_star]; omega
  have hΔ_eq : (w.W₁ + w.W₂ + ctx.X.card) + w.w_star = ctx.Δ := by
    have h1 := w.hsumΔ
    dsimp only [TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star] at h1 ⊢
    omega
  have hy2_le_q2 : countGe w.b' 2 ≤ gap2Q w.w_star w.b_star 2 := by
    rcases blue with hnotZO2 | paid
    · by_contra hgt; push Not at hgt
      have ha1_pos : 1 ≤ countGe (w.a.drop (∑ K ∈ w.Ks₁, K.card / 2)) 1 := by
        rw [ha'_def, countGe_one_eq_length w.ha']; omega
      have hl43 := caseII_lemma43_q_obstruction_symm w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X)
        w.hbstar_deg le_rfl (by decide : 2 ≤ 2) ha1_pos (by rw [hb'_def]; exact hgt)
      dsimp only at hl43
      rw [ha'_def, hb'_def, countGe_one_eq_length w.ha'] at hl43
      change w.a'.length + countGe w.b' 2 ≤ gap2Q w.w_star w.b_star 2 + 1 + tauAB ctx.H 0 1 at hl43
      have hq_le_w : gap2Q w.w_star w.b_star 2 ≤ w.w_star := by unfold gap2Q; omega
      have hfk2_d := hfk_def 2
      exact hnotZO2 ⟨0, 1, rfl, Or.inl rfl, by omega⟩
    · exact paid
  have hy2_q_mul : 3 * countGe w.b' 2 ≤ 2 * w.w_star + 1 + w.b_star := by
    have h1 := gap2Q_mul_le w.w_star w.b_star 2
    have h2 : 3 * countGe w.b' 2 ≤ 3 * gap2Q w.w_star w.b_star 2 := Nat.mul_le_mul_left 3 hy2_le_q2
    omega
  have hy2_w : countGe w.b' 2 ≤ w.w_star := by omega
  obtain ⟨f, hf_def⟩ : ∃ f : ℕ → ℕ, ∀ h, f h = layerW ctx.F h - ctx.Δ := ⟨_, fun _ => rfl⟩
  have hf_fk : ∀ h, f h = fk h - w.w_star := fun h => by
    rw [hf_def h, ← hΔ_eq, hfk_def h]; omega
  have hW1_le := fitBdry_k0_W1_le w hk0
  have hf1_bd : f 1 = 0 ∨ f 1 + w.w_star + 1 ≤ w.a'.length + w.b'.length := by
    by_cases h0 : f 1 = 0
    · exact Or.inl h0
    · right; rw [hf_def 1] at h0 ⊢; omega
  have hf2_bd : f 2 = 0 ∨ f 2 + w.w_star + 1 ≤ w.a'.length + countGe w.b' 2 := by
    by_cases h0 : f 2 = 0
    · exact Or.inl h0
    · right; rw [hf_fk 2] at h0 ⊢; omega
  have hZO_v1 : ∀ h ∈ Finset.Icc 3 ctx.D, v h = 1 →
      f h ≤ tauAB ctx.H 0 (h - 1) ∧ f h ≤ countGe w.a' h ∧ IsZOCovered ctx h := by
    intro h hh hv1
    have hh1 := (Finset.mem_Icc.mp hh).1
    by_cases h0 : f h = 0
    · have hleΔ : layerW ctx.F h ≤ ctx.Δ := by have := hf_def h; omega
      exact ⟨by omega, by omega, ⟨0, h - 1, by omega, Or.inl rfl, by omega⟩⟩
    · have hsp := hv_3D h hh
      have hu_eq : u h = h := by omega
      have hxy := hsp.2.2.2
      rw [hu_eq, hv1, countGe_one_eq_length w.hb'] at hxy
      have hf_pos : 1 ≤ f h := by omega
      have hfx : f h + 1 ≤ countGe w.a' h := by rw [hf_fk h] at hf_pos ⊢; omega
      have hu43 := u43_m_obstruction_right w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X)
        (by omega : 2 ≤ h) (by rw [ha'_def]; omega) (by rw [hb'_def]; omega)
      change countGe w.a' h + w.b'.length ≤ starPackCap w.b' w.K_star.card + 1 + tauAB ctx.H (h - 1) 0 at hu43
      have hcap_b : starPackCap w.b' w.K_star.card ≤ w.w_star := by
        rw [hKcard]; exact starPackCap_le_half w.hb' w.w_star
      have htsw : tauAB ctx.H (h - 1) 0 = tauAB ctx.H 0 (h - 1) := tauAB_swap ctx.H (h - 1) 0
      have hftau : f h ≤ tauAB ctx.H 0 (h - 1) := by rw [hf_fk h] at hf_pos ⊢; omega
      refine ⟨hftau, by omega, ⟨0, h - 1, by omega, Or.inl rfl, ?_⟩⟩
      have := hf_def h; omega
  have hf_v2 : ∀ h ∈ Finset.Icc 3 ctx.D, v h = 2 →
      (f h = 0 ∨ (1 ≤ f h ∧ f h + w.w_star + 1 ≤ countGe w.a' (h - 1) + countGe w.b' 2)) ∧
      (f h = 0 → IsZOCovered ctx h) := by
    intro h hh hv2
    have hh1 := (Finset.mem_Icc.mp hh).1
    have hsp := hv_3D h hh
    have hu_eq : u h = h - 1 := by omega
    have hxy := hsp.2.2.2
    rw [hu_eq, hv2] at hxy
    refine ⟨?_, fun h0 => ⟨0, h - 1, by omega, Or.inl rfl, by have := hf_def h; omega⟩⟩
    by_cases h0 : f h = 0
    · exact Or.inl h0
    · right; refine ⟨by omega, ?_⟩; rw [hf_fk h] at h0 ⊢; omega
  obtain ⟨S_x4, hSx4_def⟩ : ∃ S_x4, S_x4 = ∑ k ∈ Finset.Icc 4 ctx.D, countGe w.a' k := ⟨_, rfl⟩
  obtain ⟨S_f4, hSf4_def⟩ : ∃ S_f4, S_f4 = ∑ h ∈ Finset.Icc 4 ctx.D, f h := ⟨_, rfl⟩
  obtain ⟨S_tau4, hStau4_def⟩ : ∃ S_tau4, S_tau4 = ∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H 0 (h - 1) := ⟨_, rfl⟩
  have hx_sum4 : countGe w.a' 2 + countGe w.a' 3 + S_x4 ≤ excessSum w.a' := by
    have h1 : Finset.Icc 2 ctx.D = insert 2 (insert 3 (Finset.Icc 4 ctx.D)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [← hX2_eq, h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ← hSx4_def]
    omega
  have hx2_s : countGe w.a' 2 ≤ w.a'.length := by
    rw [← countGe_one_eq_length w.ha']; exact countGe_antitone_nat w.a' (by decide)
  have hx3_2 : countGe w.a' 3 ≤ countGe w.a' 2 := countGe_antitone_nat w.a' (by decide)
  have hy2_t : countGe w.b' 2 ≤ w.b'.length := by
    rw [← countGe_one_eq_length w.hb']; exact countGe_antitone_nat w.b' (by decide)
  have hy2_Eb : countGe w.b' 2 ≤ excessSum w.b' := by
    rw [← hYb_eq]
    exact Finset.single_le_sum (f := fun ℓ => countGe w.b' ℓ) (fun _ _ => Nat.zero_le _)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hf3_bd : (f 3 ≤ tauAB ctx.H 0 2 ∧ f 3 ≤ countGe w.a' 2) ∨
      f 3 = 0 ∨ f 3 + w.w_star + 1 ≤ countGe w.a' 2 + countGe w.b' 2 := by
    have h3_in : 3 ∈ Finset.Icc 3 ctx.D := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rcases (hv_3D 3 h3_in).2.1 with hv1 | hv2
    · obtain ⟨htau, hfx3, _⟩ := hZO_v1 3 h3_in hv1
      exact Or.inl ⟨htau, le_trans hfx3 hx3_2⟩
    · rcases (hf_v2 3 h3_in hv2).1 with h0 | ⟨_, hgt⟩
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr hgt)
  have hall4_ZO_of_hi : countGe w.a' 3 + countGe w.b' 2 ≤ w.w_star + 1 →
      ∀ h ∈ Finset.Icc 4 ctx.D, IsZOCovered ctx h := by
    intro hhi h hh
    have hh3 : h ∈ Finset.Icc 3 ctx.D :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩
    rcases (hv_3D h hh3).2.1 with hv1 | hv2
    · exact (hZO_v1 h hh3 hv1).2.2
    · have ⟨hbd, hzo0⟩ := hf_v2 h hh3 hv2
      apply hzo0
      rcases hbd with h0 | ⟨hf_pos, hgt⟩
      · exact h0
      · exfalso
        have hx_le : countGe w.a' (h - 1) ≤ countGe w.a' 3 :=
          countGe_antitone_nat w.a' (by have := (Finset.mem_Icc.mp hh).1; omega)
        omega
  have hf3_pos_of_hi : countGe w.a' 3 + countGe w.b' 2 ≤ w.w_star + 1 →
      1 ≤ f 3 ∧ f 3 + w.w_star + 1 ≤ countGe w.a' 2 + countGe w.b' 2 := by
    intro hhi
    have h4ZO := hall4_ZO_of_hi hhi
    have hh₁_eq3 : h₁ = 3 := by
      by_contra hne
      have hh₁4 : h₁ ∈ Finset.Icc 4 ctx.D :=
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh₁_3D).1; omega, (Finset.mem_Icc.mp hh₁_3D).2⟩
      exact hnotZO₁ (h4ZO h₁ hh₁4)
    have hnotZO3 : ¬ IsZOCovered ctx 3 := hh₁_eq3 ▸ hnotZO₁
    have h3_in : 3 ∈ Finset.Icc 3 ctx.D := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rcases (hv_3D 3 h3_in).2.1 with hv1 | hv2
    · exact absurd (hZO_v1 3 h3_in hv1).2.2 hnotZO3
    · obtain ⟨hbd, hzo0⟩ := hf_v2 3 h3_in hv2
      rcases hbd with h0 | ⟨hf_pos, hgt⟩
      · exact absurd (hzo0 h0) hnotZO3
      · exact ⟨hf_pos, hgt⟩
  have hSf4_tau : countGe w.a' 3 + countGe w.b' 2 ≤ w.w_star + 1 → S_f4 ≤ S_tau4 ∧ S_f4 ≤ S_x4 := by
    intro hhi
    have hper : ∀ h ∈ Finset.Icc 4 ctx.D, f h ≤ tauAB ctx.H 0 (h - 1) ∧ f h ≤ countGe w.a' h := by
      intro h hh
      have hh3 : h ∈ Finset.Icc 3 ctx.D :=
        Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩
      rcases (hv_3D h hh3).2.1 with hv1 | hv2
      · have t0 := hZO_v1 h hh3 hv1; exact ⟨t0.1, t0.2.1⟩
      · rcases (hf_v2 h hh3 hv2).1 with h0 | ⟨hf_pos, hgt⟩
        · rw [h0]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
        · exfalso
          have hx_le : countGe w.a' (h - 1) ≤ countGe w.a' 3 :=
            countGe_antitone_nat w.a' (by have := (Finset.mem_Icc.mp hh).1; omega)
          omega
    rw [hSf4_def, hStau4_def, hSx4_def]
    exact ⟨Finset.sum_le_sum (fun h hh => (hper h hh).1),
      Finset.sum_le_sum (fun h hh => (hper h hh).2)⟩
  have hSf4_sum : w.w_star + 2 ≤ countGe w.a' 3 + countGe w.b' 2 →
      S_f4 + w.w_star + 1 ≤ countGe w.a' 3 + countGe w.b' 2 + S_x4 := by
    intro hbig
    rw [hSf4_def, hSx4_def]
    refine sum_f4_telescoping_le hD5 hy2_w f (fun k => countGe w.a' k) v
      (fun _ _ _ hij => countGe_antitone_nat w.a' hij) hbig
      (fun h hh => (hv_3D h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega,
        (Finset.mem_Icc.mp hh).2⟩)).2.1)
      (fun h hh hv1 => (hZO_v1 h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega,
        (Finset.mem_Icc.mp hh).2⟩) hv1).2.1)
      (fun h hh hv2 => ?_)
    rcases (hf_v2 h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega,
      (Finset.mem_Icc.mp hh).2⟩) hv2).1 with h0 | ⟨_, hgt⟩
    · exact Or.inl h0
    · exact Or.inr hgt
  obtain ⟨cap, hcap_def⟩ : ∃ cap,
      cap = (2 * w.w_star + 1 - (countGe w.a' 2 - 1) + (w.b_star - (countGe w.a' 2 - 1))) / 3 := ⟨_, rfl⟩
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = (w.a'.length - 1) / 3 := ⟨_, rfl⟩
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = (2 * w.w_star + 2 - w.a'.length) / 3 := ⟨_, rfl⟩
  have hcap_le : 1 ≤ countGe w.a' 2 → countGe w.a' 2 ≤ w.b_star →
      3 * cap + 2 * countGe w.a' 2 ≤ 2 * w.w_star + 3 + w.b_star := by
    intro _ _; rw [hcap_def]; omega
  have hcap_ge : 1 ≤ countGe w.a' 2 → countGe w.a' 2 ≤ w.b_star →
      2 * w.w_star + 3 + w.b_star ≤ 3 * cap + 2 * countGe w.a' 2 + 2 := by
    intro _ _; rw [hcap_def]; omega
  have hcap_le0 : 1 ≤ countGe w.a' 2 → w.b_star + 1 ≤ countGe w.a' 2 →
      3 * cap + countGe w.a' 2 ≤ 2 * w.w_star + 2 := by
    intro _ _; rw [hcap_def]; omega
  have hcap_ge0 : 1 ≤ countGe w.a' 2 → w.b_star + 1 ≤ countGe w.a' 2 →
      2 * w.w_star + 2 ≤ 3 * cap + countGe w.a' 2 + 2 := by
    intro _ _; rw [hcap_def]; omega
  have hs1_le : 3 * s1 + 1 ≤ w.a'.length := by rw [hs1_def]; omega
  have hs2_le : 3 * s2 + w.a'.length ≤ 2 * w.w_star + 2 := by rw [hs2_def]; omega
  have htau0 : countGe w.b' 2 + excessSum w.a' + 2 * w.a'.length ≤
      2 * w.w_star + 2 + tauAB ctx.H 0 1 := by
    have hU := fitBdry_U_bound w hfitA (by decide : 2 ≤ 2)
    have ht01 : tauAB ctx.H 0 (2 - 1) = tauAB ctx.H 0 1 := rfl
    rw [ht01] at hU; omega
  have htau0_S : w.b_star + 1 ≤ w.a'.length → countGe w.b' 2 ≤ s1 + s2 + tauAB ctx.H 0 1 := by
    intro hbs
    rw [hs1_def, hs2_def]
    exact fitBdry_S_bdry_bound_2 w (by omega) hs_le hbs
  have hpeel_raw := fitBdry_peel_blue_tight_ctx w (by omega) hb_notfit
  have htau_split : ∑ h ∈ Finset.Icc 2 ctx.D, tauAB ctx.H 0 (h - 1) =
      tauAB ctx.H 0 1 + tauAB ctx.H 0 2 + S_tau4 := by
    have h1 : Finset.Icc 2 ctx.D = insert 2 (insert 3 (Finset.Icc 4 ctx.D)) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ← hStau4_def]
    exact (Nat.add_assoc _ _ _).symm
  have hpeel : 2 * w.b'.length + excessSum w.b' + 2 * w.a'.length +
      tauAB ctx.H 0 1 + tauAB ctx.H 0 2 + S_tau4 ≤
      2 * w.w_star + 3 + 2 * ctx.H.edgeSet.ncard := by
    rw [htau_split] at hpeel_raw; omega
  have heb1 := fitBdry_oneFit_eb1 w hb_notfit
  have htau11 : 1 ≤ countGe w.a' 2 → cap + 1 ≤ countGe w.b' 2 →
      countGe w.b' 2 ≤ cap + tauAB ctx.H 1 1 := by
    intro hx2_pos hcy
    rw [hcap_def] at hcy ⊢
    exact fitBdry_tau11_cap_ge w hs_le hx2_pos hcy
  rcases fitBdry_r2_l02_yle_arith hD5 hw_gt_D hb3_top hBonus1 hs2 hs_le ht_le hy2_t hy2_q_mul
      hcap_le hcap_ge hcap_le0 hcap_ge0 hs1_le hs2_le (by omega) hy2_Eb hsEa_le hD_Ea hx_sum4
      hx2_s hx3_2 hf1_bd hf2_bd hf3_bd hf3_pos_of_hi hSf4_tau hSf4_sum htau0 htau0_S
      hpeel (by omega) htau11 with hdirect | ⟨hx3_hi, hpay23⟩
  · have hper : ∀ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤ ctx.Δ + f h := fun h _ => by
      have := hf_def h; omega
    have htot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤
        ctx.D * ctx.Δ + ∑ h ∈ Finset.Icc 1 ctx.D, f h := by
      calc ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h
          ≤ ∑ h ∈ Finset.Icc 1 ctx.D, (ctx.Δ + f h) := Finset.sum_le_sum hper
        _ = ctx.D * ctx.Δ + ∑ h ∈ Finset.Icc 1 ctx.D, f h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
    have hf_split : ∑ h ∈ Finset.Icc 1 ctx.D, f h = f 1 + f 2 + f 3 + S_f4 := by
      have h1 : Finset.Icc 1 ctx.D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 ctx.D))) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        ← hSf4_def]
      ring
    have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
      have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
    have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
    show (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
    omega
  · exact close_by_dp_tau11_ctx ctx (hall4_ZO_of_hi hx3_hi) f hf_def hpay23
theorem fitBdry_k0_oneFit_short (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hu1 : w.u = 1)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (counts : ctx.D < w.w_star → w.a'.length + w.b'.length + countGe w.a' 2 + 1 ≤ 2*w.w_star + ctx.D + ctx.Bonus)
    (endpoint : h₀ = 2 → ctx.D < w.w_star → w.a'.length+ctx.D+ctx.Bonus < w.b'.length+3 → 3*w.b_star ≤ excessSum w.a'+1 →
      (¬ IsZOCovered ctx h₀ ∨ countGe w.b' 2 ≤ gap2Q w.w_star w.b_star 2) ∧
      w.a'.length + excessSum w.a' ≤ w.w_star)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (ht_le : w.b'.length ≤ w.w_star)
    {h₁ U₁ V₁ : ℕ} (hh₁ : h₁ ∈ Finset.Icc 2 ctx.D) (hnotZO₁ : ¬ IsZOCovered ctx h₁)
    (hgt₁ : ctx.Δ + (countGe w.b' h₁ - (w.w_star + 1 - w.a'.length)) < layerW ctx.F h₁)
    (hU₁ : 2 ≤ U₁) (hV₁ : 1 ≤ V₁) (hUV₁ : U₁ + V₁ = h₁ + 1)
    (hle₁ : layerW ctx.F h₁ + w.w_star ≤ ctx.Δ + (countGe w.a' U₁ + countGe w.b' V₁ - 1))
    (hV₁_eq1 : V₁ = 1 → countGe w.a' h₁ = 0) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hk0 : ctx.k = 0 := htop.hk0
  have hKcard := w.hK_card
  have hBonus1 : 1 ≤ ctx.Bonus := ctx.hBonus_pos
  have hs_le : w.a'.length ≤ w.w_star := by omega
  have hv₀_eq : w.v = h₀ := by have := w.huv; omega
  have hxu_eq : w.x_u = w.a'.length := by
    dsimp only [TrappedWitness.x_u]; rw [hu1, countGe_one_eq_length w.ha']
  have hyv_eq : w.y_v = countGe w.b' h₀ := by
    dsimp only [TrappedWitness.y_v]; rw [hv₀_eq]
  have hWh₀ := w.hWh_sub_Δ
  have hyh₀_le_t : countGe w.b' h₀ ≤ w.b'.length := by
    rw [← countGe_one_eq_length w.hb']; exact countGe_antitone_nat w.b' (by have := w.hv1; omega)
  have hst_lo : w.w_star + 2 ≤ w.a'.length + w.b'.length := by omega
  have hs2 : 2 ≤ w.a'.length := by omega
  have ht2 : 2 ≤ w.b'.length := by omega
  have hh₀_bounds := w.hh_bounds
  have hh₁_bounds := Finset.mem_Icc.mp hh₁
  have hh₁_ne_h₀ : h₁ ≠ h₀ := by intro heq; subst heq; omega
  have hV₁_ge2 : 2 ≤ V₁ := by
    by_contra hlt; have hV1 : V₁ = 1 := by omega
    have hUeq : U₁ = h₁ := by omega
    have ha0 := hV₁_eq1 hV1
    rw [hUeq, ha0, hV1, countGe_one_eq_length w.hb'] at hle₁
    omega
  let Δ' := w.W₁ + w.W₂ + ctx.X.card
  have hΔ_eq : Δ' + w.w_star = ctx.Δ := by
    have h1 := w.hsumΔ
    dsimp only [Δ', TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star] at h1 ⊢
    omega
  let fk : ℕ → ℕ := fun h => layerW ctx.F h - Δ'
  have hseq_le := caseII_seq_le_D ctx w.hmem
  have ha'_le : ∀ z ∈ w.a', z ≤ ctx.D := fun z hz => hseq_le.1 z (List.mem_of_mem_drop hz)
  have hb'_le : ∀ z ∈ w.b', z ≤ ctx.D := fun z hz => hseq_le.2 z (List.mem_of_mem_drop hz)
  let x : ℕ → ℕ := fun k => if k = 0 then 0 else countGe w.a' k
  let y : ℕ → ℕ := fun ℓ => if ℓ = 0 then 0 else countGe w.b' ℓ
  have hx_ant : ∀ k, 1 ≤ k → k ≤ ctx.D → x (k + 1) ≤ x k := fun k hk1 _ => by
    simp only [x, if_neg (by omega : k + 1 ≠ 0), if_neg (by omega : k ≠ 0)]
    exact countGe_antitone_nat w.a' (by omega)
  have hy_ant : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ ctx.D → y (ℓ + 1) ≤ y ℓ := fun ℓ hℓ1 _ => by
    simp only [y, if_neg (by omega : ℓ + 1 ≠ 0), if_neg (by omega : ℓ ≠ 0)]
    exact countGe_antitone_nat w.b' (by omega)
  have hx_gt : ∀ j, ctx.D < j → x j = 0 := fun j hj => by
    simp only [x, if_neg (by omega : j ≠ 0)]
    exact countGe_eq_zero_of_head_lt w.ha' (lt_of_le_of_lt (ha'_le _ (List.getElem_mem _)) hj)
  have hy_gt : ∀ j, ctx.D < j → y j = 0 := fun j hj => by
    simp only [y, if_neg (by omega : j ≠ 0)]
    exact countGe_eq_zero_of_head_lt w.hb' (lt_of_le_of_lt (hb'_le _ (List.getElem_mem _)) hj)
  have hx1 : x 1 = w.a'.length := by simp [x, countGe_one_eq_length w.ha']
  have hy1 : y 1 = w.b'.length := by simp [y, countGe_one_eq_length w.hb']
  have hSa_sum : ∑ k ∈ Finset.Icc 1 ctx.D, countGe w.a' k = w.a'.length + excessSum w.a' := by
    rw [sum_Icc_countGe_eq_sum w.ha' (by omega) ha'_le, list_sum_eq_len_add_excessSum w.ha']
  have hSb_sum : ∑ ℓ ∈ Finset.Icc 1 ctx.D, countGe w.b' ℓ = w.b'.length + excessSum w.b' := by
    rw [sum_Icc_countGe_eq_sum w.hb' (by omega) hb'_le, list_sum_eq_len_add_excessSum w.hb']
  have hX2_eq : ∑ k ∈ Finset.Icc 2 ctx.D, countGe w.a' k = excessSum w.a' := by
    have hsp : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hs1 := hSa_sum
    rw [hsp, Finset.sum_insert (by simp), countGe_one_eq_length w.ha'] at hs1; omega
  have hYb_eq : ∑ ℓ ∈ Finset.Icc 2 ctx.D, countGe w.b' ℓ = excessSum w.b' := by
    have hsp : Finset.Icc 1 ctx.D = insert 1 (Finset.Icc 2 ctx.D) := by
      ext z; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hs1 := hSb_sum
    rw [hsp, Finset.sum_insert (by simp), countGe_one_eq_length w.hb'] at hs1; omega
  have hx_sum : ∑ k ∈ Finset.Icc 1 ctx.D, x k = excessSum w.a' + w.a'.length := by
    have hcongr : ∑ k ∈ Finset.Icc 1 ctx.D, x k = ∑ k ∈ Finset.Icc 1 ctx.D, countGe w.a' k :=
      Finset.sum_congr rfl (fun k hk => if_neg (by have := (Finset.mem_Icc.mp hk).1; omega))
    rw [hcongr, hSa_sum, add_comm]
  have hy_sum : ∑ ℓ ∈ Finset.Icc 1 ctx.D, y ℓ = excessSum w.b' + w.b'.length := by
    have hcongr : ∑ ℓ ∈ Finset.Icc 1 ctx.D, y ℓ = ∑ ℓ ∈ Finset.Icc 1 ctx.D, countGe w.b' ℓ :=
      Finset.sum_congr rfl (fun ℓ hℓ => if_neg (by have := (Finset.mem_Icc.mp hℓ).1; omega))
    rw [hcongr, hSb_sum, add_comm]
  have heb1 := fitBdry_oneFit_eb1 w hb_notfit
  by_cases hzero : ∃ hz ∈ Finset.Icc 1 ctx.D, fk hz = 0
  · refine goal_of_sum_fk_le w ?_
    change ∑ h ∈ Finset.Icc 1 ctx.D, fk h ≤ ctx.D * w.w_star + ctx.H.edgeSet.ncard + ctx.Bonus
    obtain ⟨hz, hhz, hfkz0⟩ := hzero
    let J := (Finset.Icc 1 ctx.D).filter (fun h => 1 ≤ fk h)
    have hJ_sub : J ⊆ Finset.Icc 1 ctx.D := Finset.filter_subset ..
    have hsum_eq : ∑ h ∈ Finset.Icc 1 ctx.D, fk h = ∑ h ∈ J, fk h := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ctx.D) (fun h => 1 ≤ fk h)]
      have h0 : ∑ h ∈ (Finset.Icc 1 ctx.D).filter (fun h => ¬ 1 ≤ fk h), fk h = 0 :=
        Finset.sum_eq_zero (fun h hh => by have := (Finset.mem_filter.mp hh).2; omega)
      rw [h0, add_zero]
    have hh₀_in_J : h₀ ∈ J := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hh₀_bounds.2⟩, ?_⟩
      dsimp only [fk]; omega
    have hJ_pos : 1 ≤ J.card := Finset.card_pos.mpr ⟨h₀, hh₀_in_J⟩
    have hJ_card_le : J.card ≤ ctx.D - 1 := by
      have hsub_er : J ⊆ (Finset.Icc 1 ctx.D).erase hz := fun h hh => by
        rcases Finset.mem_filter.mp hh with ⟨hhI, hpos⟩
        exact Finset.mem_erase.mpr ⟨by intro heq; subst heq; omega, hhI⟩
      have hcard_er : ((Finset.Icc 1 ctx.D).erase hz).card = ctx.D - 1 := by
        have := Finset.card_erase_add_one hhz; rw [Nat.card_Icc] at this; omega
      exact hcard_er ▸ Finset.card_le_card hsub_er
    have hex_uv : ∀ h ∈ J, ∃ u0 v0 : ℕ, 1 ≤ u0 ∧ u0 ≤ ctx.D ∧ 1 ≤ v0 ∧ v0 ≤ ctx.D ∧
        u0 + v0 = h + 1 ∧ fk h + 1 ≤ x u0 + y v0 := fun h hh => by
      rcases Finset.mem_filter.mp hh with ⟨hhI, hfk1⟩
      have hh1 := (Finset.mem_Icc.mp hhI).1; have hhD := (Finset.mem_Icc.mp hhI).2
      have hWpos : 1 ≤ layerW ctx.F h := by dsimp only [fk] at hfk1; omega
      obtain ⟨u0, v0, hu1', hv1', huv, hle⟩ := fitBdry_k0_UV_le w hk0 hh1 hWpos
      refine ⟨u0, v0, hu1', by omega, hv1', by omega, huv, ?_⟩
      simp only [x, y, if_neg (by omega : u0 ≠ 0), if_neg (by omega : v0 ≠ 0)]
      dsimp only [fk] at hfk1 ⊢; omega
    let uJ : ℕ → ℕ := fun h => if hh : h ∈ J then (hex_uv h hh).choose else 1
    let vJ : ℕ → ℕ := fun h => if hh : h ∈ J then (hex_uv h hh).choose_spec.choose else 1
    have huvJ : ∀ h ∈ J, 1 ≤ uJ h ∧ uJ h ≤ ctx.D ∧ 1 ≤ vJ h ∧ vJ h ≤ ctx.D ∧ uJ h + vJ h = h + 1 := by
      intro h hh; simp only [uJ, vJ, dif_pos hh]
      have hsp := (hex_uv h hh).choose_spec.choose_spec
      exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1⟩
    have hab := abel_on_subset_u2 (by omega : 1 ≤ ctx.D) J hJ_sub uJ vJ huvJ x y
      hx_ant rfl hx_gt hy_ant rfl hy_gt
    dsimp only at hab
    rw [hx1, hy1, hx_sum, hy_sum] at hab
    let Ma := (Finset.Icc 1 ctx.D).sup (fun k => (J.filter (fun h => 1 ≤ uJ h ∧ uJ h ≤ k)).card - k)
    let Mb := (Finset.Icc 1 ctx.D).sup (fun ℓ => (J.filter (fun h => 1 ≤ vJ h ∧ vJ h ≤ ℓ)).card - ℓ)
    have hfk_le_xy : (∑ h ∈ J, fk h) + J.card ≤ ∑ h ∈ J, (x (uJ h) + y (vJ h)) := by
      calc (∑ h ∈ J, fk h) + J.card = ∑ h ∈ J, (fk h + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ h ∈ J, (x (uJ h) + y (vJ h)) := Finset.sum_le_sum (fun h hh => by
            simp only [uJ, vJ, dif_pos hh]; exact (hex_uv h hh).choose_spec.choose_spec.2.2.2.2.2)
    have hMs_le : Ma * w.a'.length + Mb * w.b'.length ≤ (ctx.D - 2) * w.w_star := by
      calc Ma * w.a'.length + Mb * w.b'.length ≤ Ma * w.w_star + Mb * w.w_star :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hs_le) (Nat.mul_le_mul_left _ ht_le)
        _ = (Ma + Mb) * w.w_star := (Nat.add_mul ..).symm
        _ ≤ (ctx.D - 2) * w.w_star := Nat.mul_le_mul_right _ (by have := hab.1; omega)
    have hD_split : (ctx.D - 2) * w.w_star + 2 * w.w_star = ctx.D * w.w_star := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hab2 := hab.2
    change (∑ h ∈ J, (x (uJ h) + y (vJ h))) + _ ≤
      Ma * w.a'.length + Mb * w.b'.length + (excessSum w.a' + w.a'.length) + (excessSum w.b' + w.b'.length) at hab2
    rw [hsum_eq]; omega
  push Not at hzero
  have hall_fk : ∀ h ∈ Finset.Icc 1 ctx.D, 1 ≤ fk h := fun h hh => Nat.pos_of_ne_zero (hzero h hh)
  let I := Finset.Icc 1 ctx.D
  have hI_card : I.card = ctx.D := by dsimp only [I]; rw [Nat.card_Icc]; omega
  have hex_other : ∀ h ∈ I, h ≠ 1 → h ≠ h₁ → ¬ (fk h + 1 ≤ w.a'.length + countGe w.b' h) →
      ∃ u0 v0 : ℕ, 2 ≤ u0 ∧ u0 ≤ ctx.D ∧ 1 ≤ v0 ∧ v0 ≤ ctx.D ∧
        u0 + v0 = h + 1 ∧ fk h + 1 ≤ countGe w.a' u0 + countGe w.b' v0 := by
    intro h hh _ _ hnot1
    have hh1 := (Finset.mem_Icc.mp hh).1; have hhD := (Finset.mem_Icc.mp hh).2
    have hfk1 := hall_fk h hh
    have hWpos : 1 ≤ layerW ctx.F h := by dsimp only [fk] at hfk1; omega
    obtain ⟨u0, v0, hu1', hv1', huv, hle⟩ := fitBdry_k0_UV_le w hk0 hh1 hWpos
    have hfk_le : fk h + 1 ≤ countGe w.a' u0 + countGe w.b' v0 := by
      dsimp only [fk] at hfk1 ⊢; omega
    have hu2 : 2 ≤ u0 := by
      by_contra hlt; have hu_eq : u0 = 1 := by omega
      have hv_eq : v0 = h := by omega
      rw [hu_eq, hv_eq, countGe_one_eq_length w.ha'] at hfk_le
      exact hnot1 hfk_le
    exact ⟨u0, v0, hu2, by omega, hv1', by omega, huv, hfk_le⟩
  let u : ℕ → ℕ := fun h =>
    if heq1 : h = 1 then 1
    else if heqh1 : h = h₁ then U₁
    else if hnot1 : ¬ (fk h + 1 ≤ w.a'.length + countGe w.b' h) then
      if hh : h ∈ I then (hex_other h hh heq1 heqh1 hnot1).choose else 1
    else 1
  let v : ℕ → ℕ := fun h =>
    if heq1 : h = 1 then 1
    else if heqh1 : h = h₁ then V₁
    else if hnot1 : ¬ (fk h + 1 ≤ w.a'.length + countGe w.b' h) then
      if hh : h ∈ I then (hex_other h hh heq1 heqh1 hnot1).choose_spec.choose else 1
    else h
  have hW1_le := fitBdry_k0_W1_le w hk0
  have huv_spec : ∀ h ∈ I, 1 ≤ u h ∧ u h ≤ ctx.D ∧ 1 ≤ v h ∧ v h ≤ ctx.D ∧
      u h + v h = h + 1 ∧ fk h + 1 ≤ countGe w.a' (u h) + countGe w.b' (v h) := by
    intro h hh
    have hh1 := (Finset.mem_Icc.mp hh).1; have hhD := (Finset.mem_Icc.mp hh).2
    have hfk1 := hall_fk h hh
    by_cases heq1 : h = 1
    · subst heq1
      have hu1_eq : u 1 = 1 := rfl
      have hv1_eq : v 1 = 1 := rfl
      rw [hu1_eq, hv1_eq, countGe_one_eq_length w.ha', countGe_one_eq_length w.hb']
      refine ⟨le_rfl, by omega, le_rfl, by omega, rfl, ?_⟩
      dsimp only [fk] at hfk1 hW1_le ⊢; omega
    · by_cases heqh1 : h = h₁
      · subst heqh1
        simp only [u, v, dif_neg heq1, ↓reduceDIte]
        refine ⟨by omega, by omega, by omega, by omega, hUV₁, ?_⟩
        dsimp only [fk] at hfk1 ⊢; omega
      · by_cases hnot1 : ¬ (fk h + 1 ≤ w.a'.length + countGe w.b' h)
        · simp only [u, v, dif_neg heq1, dif_neg heqh1, dif_pos hnot1, dif_pos hh]
          have hsp := (hex_other h hh heq1 heqh1 hnot1).choose_spec.choose_spec
          exact ⟨by omega, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
        · push Not at hnot1
          simp only [u, v, dif_neg heq1, dif_neg heqh1, dif_neg (not_not.mpr hnot1),
            countGe_one_eq_length w.ha']
          exact ⟨le_rfl, by omega, by omega, hhD, by omega, hnot1⟩
  have huv_I : ∀ h ∈ I, 1 ≤ u h ∧ u h ≤ ctx.D ∧ 1 ≤ v h ∧ v h ≤ ctx.D ∧ u h + v h = h + 1 :=
    fun h hh => ⟨(huv_spec h hh).1, (huv_spec h hh).2.1, (huv_spec h hh).2.2.1,
      (huv_spec h hh).2.2.2.1, (huv_spec h hh).2.2.2.2.1⟩
  have hab := abel_on_subset_u2 (by omega : 1 ≤ ctx.D) I (Finset.Subset.refl _) u v huv_I x y
    hx_ant rfl hx_gt hy_ant rfl hy_gt
  dsimp only at hab
  rw [hI_card, hx1, hy1, hx_sum, hy_sum] at hab
  let Pa : ℕ → ℕ := fun k => (I.filter (fun h => 1 ≤ u h ∧ u h ≤ k)).card
  let Pb : ℕ → ℕ := fun ℓ => (I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ)).card
  let Ma := (Finset.Icc 1 ctx.D).sup (fun k => Pa k - k)
  let Mb := (Finset.Icc 1 ctx.D).sup (fun ℓ => Pb ℓ - ℓ)
  let Abad := ∑ k ∈ (Finset.Icc 1 ctx.D).filter (fun k => Pa k - k < Ma), (x k - x (k + 1))
  have hab1 : Ma + Mb ≤ ctx.D - 1 := hab.1
  have hab2 : (∑ h ∈ I, (x (u h) + y (v h))) + Abad ≤
      Ma * w.a'.length + Mb * w.b'.length + (excessSum w.a' + w.a'.length) + (excessSum w.b' + w.b'.length) := hab.2
  have hsum_fk_xy : (∑ h ∈ I, fk h) + ctx.D ≤ ∑ h ∈ I, (x (u h) + y (v h)) := by
    calc (∑ h ∈ I, fk h) + ctx.D = ∑ h ∈ I, (fk h + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, hI_card, smul_eq_mul, mul_one]
      _ ≤ ∑ h ∈ I, (x (u h) + y (v h)) := Finset.sum_le_sum (fun h hh => by
          have hsp := huv_spec h hh
          simp only [x, y, if_neg (by omega : u h ≠ 0), if_neg (by omega : v h ≠ 0)]
          exact hsp.2.2.2.2.2)
  let A := I.filter (fun h => 1 ≤ u h ∧ u h ≤ 1)
  let r := A.card
  have hA_card : A.card = r := rfl
  have h1_in_A : 1 ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ?_⟩
    have hu1_eq : u 1 = 1 := rfl
    rw [hu1_eq]; exact ⟨le_rfl, le_rfl⟩
  have hh₀_in_A : h₀ ∈ A := by
    have hh₀I : h₀ ∈ I := Finset.mem_Icc.mpr ⟨by omega, hh₀_bounds.2⟩
    have hh₀_ne1 : h₀ ≠ 1 := by omega
    have hh₀_neh1 : h₀ ≠ h₁ := Ne.symm hh₁_ne_h₀
    have hfk0_le : fk h₀ + 1 ≤ w.a'.length + countGe w.b' h₀ := by dsimp only [fk]; omega
    refine Finset.mem_filter.mpr ⟨hh₀I, ?_⟩
    have hnot : ¬ ¬ (fk h₀ + 1 ≤ w.a'.length + countGe w.b' h₀) := not_not.mpr hfk0_le
    simp only [u, dif_neg hh₀_ne1, dif_neg hh₀_neh1, dif_neg hnot]
    exact ⟨le_rfl, le_rfl⟩
  have hr_ge2 : 2 ≤ r := by
    have hsub : ({1, h₀} : Finset ℕ) ⊆ A := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz2
      · exact h1_in_A
      · rw [Finset.mem_singleton.mp hz2]; exact hh₀_in_A
    have hcard2 : ({1, h₀} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
    have := Finset.card_le_card hsub; rw [hcard2, hA_card] at this; exact this
  have hh₁_not_A : h₁ ∉ A := by
    intro hm
    have hu_le1 := (Finset.mem_filter.mp hm).2.2
    have heq1 : h₁ ≠ 1 := by omega
    simp only [u, dif_neg heq1, ↓reduceDIte] at hu_le1
    omega
  have hr_le_D1 : r ≤ ctx.D - 1 := by
    have hsub : A ⊆ I.erase h₁ := fun z hz =>
      Finset.mem_erase.mpr ⟨fun heq => hh₁_not_A (heq ▸ hz), (Finset.mem_filter.mp hz).1⟩
    have hcard_er : (I.erase h₁).card = ctx.D - 1 := by
      have hh₁I : h₁ ∈ I := Finset.mem_Icc.mpr ⟨by omega, hh₁_bounds.2⟩
      have := Finset.card_erase_add_one hh₁I; rw [hI_card] at this; omega
    have := Finset.card_le_card hsub; rw [hcard_er, hA_card] at this; exact this
  have hr1_le_Ma : r - 1 ≤ Ma := by
    have h1I : 1 ∈ Finset.Icc 1 ctx.D := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    exact Finset.le_sup (f := fun k => Pa k - k) h1I
  by_cases heasy : Ma + Mb ≤ ctx.D - 2 ∨ (Ma + Mb ≤ ctx.D - 1 ∧ w.w_star ≤ ctx.D)
  · refine goal_of_sum_fk_le w ?_
    have hcl := gap2_eb1_close (D := ctx.D) (w := w.w_star) (s := w.a'.length) (t := w.b'.length)
      (Sa := excessSum w.a' + w.a'.length) (Sb := excessSum w.b' + w.b'.length)
      (e := ctx.H.edgeSet.ncard) (bonus := ctx.Bonus)
      (Ma := Ma) (Mb := Mb) (by omega) hs_le ht_le hBonus1 heb1 heasy
    change ∑ h ∈ I, fk h ≤ ctx.D * w.w_star + ctx.H.edgeSet.ncard + ctx.Bonus
    omega
  have hw_gt_D : ctx.D + 1 ≤ w.w_star := by push Not at heasy; omega
  have hMsum_eq : Ma + Mb = ctx.D - 1 := by push Not at heasy; omega
  by_cases hr_lt_Ma : r - 1 < Ma
  · refine goal_of_sum_fk_le w ?_
    have hMa_ge2 : 2 ≤ Ma := by omega
    have h1_bad : 1 ∈ (Finset.Icc 1 ctx.D).filter (fun k => Pa k - k < Ma) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, hr_lt_Ma⟩
    have hx12_le_Abad : w.a'.length - countGe w.a' 2 ≤ Abad := by
      have h1 := Finset.single_le_sum (f := fun k => x k - x (k + 1)) (fun _ _ => Nat.zero_le _) h1_bad
      change x 1 - x 2 ≤ Abad at h1
      have hx2_eq : x 2 = countGe w.a' 2 := rfl
      rw [hx1, hx2_eq] at h1; exact h1
    have hx2_le_Ea : countGe w.a' 2 ≤ excessSum w.a' := by
      simpa using mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
    let L := max w.a'.length w.b'.length
    have hL : L ≤ w.w_star := max_le hs_le ht_le
    have h2s_le : 2*w.a'.length+1 ≤ w.w_star+Abad+ctx.D+ctx.Bonus+(w.w_star-L) := by
      have bound := counts hw_gt_D
      dsimp only [L]
      rcases le_total w.a'.length w.b'.length with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    have total : Ma-2+Mb = ctx.D-3 := by omega
    have cap : (Ma-2)*w.a'.length + Mb*w.b'.length ≤ (ctx.D-3)*L := by
      rw [← total, Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left ..)) (Nat.mul_le_mul_left _ (le_max_right ..))
    have savings := Nat.le_mul_of_pos_left (w.w_star-L) (show 0 < ctx.D-3 by omega)
    have restore := Nat.mul_add (ctx.D-3) L (w.w_star-L)
    rw [Nat.add_sub_of_le hL] at restore
    have hMa_split : Ma * w.a'.length = 2 * w.a'.length + (Ma - 2) * w.a'.length := by
      have : 2 + (Ma - 2) = Ma := by omega
      calc Ma * w.a'.length = (2 + (Ma - 2)) * w.a'.length := by rw [this]
        _ = 2 * w.a'.length + (Ma - 2) * w.a'.length := Nat.add_mul ..
    have hD_mul : (ctx.D - 3) * w.w_star + w.w_star + 2 * w.w_star = ctx.D * w.w_star := by
      have : (ctx.D - 3) + 1 + 2 = ctx.D := by omega
      calc (ctx.D - 3) * w.w_star + w.w_star + 2 * w.w_star
          = ((ctx.D - 3) + 1 + 2) * w.w_star := by ring
        _ = ctx.D * w.w_star := by rw [this]
    change ∑ h ∈ I, fk h ≤ ctx.D * w.w_star + ctx.H.edgeSet.ncard + ctx.Bonus
    omega
  have hMa_eq : Ma = r - 1 := by omega
  have hMb_eq_Dr : Mb = ctx.D - r := by omega
  obtain ⟨ℓ₀, hℓ₀, hMb_sup⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 ctx.D)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun ℓ => Pb ℓ - ℓ)
  change Mb = Pb ℓ₀ - ℓ₀ at hMb_sup
  let B := I.filter (fun h => 1 ≤ v h ∧ v h ≤ ℓ₀)
  have hB_def : B.card = Pb ℓ₀ := rfl
  have hℓ₀1 := (Finset.mem_Icc.mp hℓ₀).1
  have hPb_le_D : Pb ℓ₀ ≤ ctx.D := by
    calc B.card ≤ I.card := Finset.card_filter_le ..
      _ = ctx.D := hI_card
  have hB_card : B.card = (ctx.D - r) + ℓ₀ := by rw [hB_def]; omega
  have hinter_sub : A ∩ B ⊆ Finset.Icc 1 ℓ₀ := fun h hh => by
    have hA := Finset.mem_filter.mp (Finset.mem_inter.mp hh).1
    have hB := Finset.mem_filter.mp (Finset.mem_inter.mp hh).2
    have hsum := (huv_spec h hA.1).2.2.2.2.1
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hA.1).1, by omega⟩
  have hunion_sub : A ∪ B ⊆ I := Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..)
  have hAB_cards := (Finset.card_union_add_card_inter A B).symm
  have hunion_le : (A ∪ B).card ≤ ctx.D := hI_card ▸ Finset.card_le_card hunion_sub
  have hinter_le : (A ∩ B).card ≤ ℓ₀ := by
    calc (A ∩ B).card ≤ (Finset.Icc 1 ℓ₀).card := Finset.card_le_card hinter_sub
      _ = ℓ₀ := by rw [Nat.card_Icc]; omega
  have hunion_eq : A ∪ B = I := Finset.eq_of_subset_of_card_le hunion_sub (by rw [hI_card]; omega)
  have hinter_eq : A ∩ B = Finset.Icc 1 ℓ₀ := Finset.eq_of_subset_of_card_le hinter_sub
    (by rw [Nat.card_Icc]; omega)
  by_cases paid : 3 ≤ r ∨ w.b'.length+3 ≤ w.a'.length+ctx.D+ctx.Bonus
  · refine fitBdry_k0_oneFit_slice_sum_close ctx w hfitA hb_notfit hs2 ht2 hs_le ht_le hX2_eq
      (by omega) paid hr_le_D1 A B (Finset.filter_subset ..) hA_card hunion_eq hinter_eq u v fk
      (fun h hh => ?_) (fun h hh => (Finset.mem_filter.mp hh).2.2) huv_spec (fun _ => rfl)
    rcases Finset.mem_filter.mp hh with ⟨hhI, _, hu1'⟩
    have hsp := huv_spec h hhI
    have hueq : u h = 1 := by omega
    have hveq : v h = h := by omega
    have hxy := hsp.2.2.2.2.2
    rw [hueq, hveq, countGe_one_eq_length w.ha'] at hxy
    exact hxy
  · have low : ¬ 3 ≤ r := fun q => paid (Or.inl q)
    have long : w.a'.length+ctx.D+ctx.Bonus < w.b'.length+3 := by
      by_contra! q; exact paid (Or.inr q)
    have hr_eq2 : r = 2 := by omega
    have hℓ₀_le2 : ℓ₀ ≤ 2 := by
      have hsub : Finset.Icc 1 ℓ₀ ⊆ A := hinter_eq ▸ Finset.inter_subset_left
      have := Finset.card_le_card hsub; rw [Nat.card_Icc, hA_card] at this; omega
    have hh₁_in_B : h₁ ∈ B := by
      have hh₁I : h₁ ∈ I := Finset.mem_Icc.mpr ⟨by omega, hh₁_bounds.2⟩
      exact (Finset.mem_union.mp (hunion_eq ▸ hh₁I)).resolve_left hh₁_not_A
    have hv_h₁_eq : v h₁ = V₁ := by
      have hh₁_ne1 : h₁ ≠ 1 := by omega
      simp [v, dif_neg hh₁_ne1]
    have hℓ₀_eq2 : ℓ₀ = 2 := by
      have hvle := (Finset.mem_filter.mp hh₁_in_B).2.2
      rw [hv_h₁_eq] at hvle; omega
    have hA_eq_12 : A = Finset.Icc 1 2 := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · rw [← hℓ₀_eq2, ← hinter_eq]; exact Finset.inter_subset_left
      · rw [Nat.card_Icc, hA_card]; omega
    have hh₀_eq2 : h₀ = 2 := by
      have hm : h₀ ∈ Finset.Icc 1 2 := hA_eq_12 ▸ hh₀_in_A
      have := (Finset.mem_Icc.mp hm).2; omega
    subst hh₀_eq2
    have hfk1_bd : fk 1 + 1 ≤ w.a'.length + w.b'.length := by
      have hsp := huv_spec 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      have hu_eq : u 1 = 1 := by simp [u]
      have hv_eq : v 1 = 1 := by simp [v]
      have hxy := hsp.2.2.2.2.2
      rw [hu_eq, hv_eq, countGe_one_eq_length w.ha', countGe_one_eq_length w.hb'] at hxy
      exact hxy
    have hfk2_bd : fk 2 + 1 ≤ w.a'.length + countGe w.b' 2 := by dsimp only [fk]; omega
    have hv_3D : ∀ h ∈ Finset.Icc 3 ctx.D, 2 ≤ u h ∧ (v h = 1 ∨ v h = 2) ∧
        u h + v h = h + 1 ∧ fk h + 1 ≤ countGe w.a' (u h) + countGe w.b' (v h) := by
      intro h hh
      have hh1 := (Finset.mem_Icc.mp hh).1; have hhD := (Finset.mem_Icc.mp hh).2
      have hhI : h ∈ I := Finset.mem_Icc.mpr ⟨by omega, hhD⟩
      have hnotA : h ∉ A := by rw [hA_eq_12]; simp; omega
      have hB : h ∈ B := (Finset.mem_union.mp (hunion_eq ▸ hhI)).resolve_left hnotA
      have hv12 := (Finset.mem_filter.mp hB).2
      have hsp := huv_spec h hhI
      have hu_gt1 : ¬ u h ≤ 1 := fun hle => hnotA (Finset.mem_filter.mpr ⟨hhI, hsp.1, hle⟩)
      exact ⟨by omega, by omega, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
    exact fitBdry_k0_oneFit_r2_l02_close ctx htop w hfitA (endpoint rfl hw_gt_D long) hb_notfit hw_gt_D
      hs2 ht2 hs_le ht_le hX2_eq hYb_eq
      (Finset.mem_Icc.mpr ⟨by omega, hh₁_bounds.2⟩) hnotZO₁
      u v fk (fun _ => rfl) hfk1_bd hfk2_bd hv_3D
theorem fitBdry_k0_oneFit_t_le_w_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hu1 : w.u = 1)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hnotZO₀ : ¬ IsZOCovered ctx h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (ht_le : w.b'.length ≤ w.w_star)
    {h₁ U₁ V₁ : ℕ} (hh₁ : h₁ ∈ Finset.Icc 2 ctx.D) (hnotZO₁ : ¬ IsZOCovered ctx h₁)
    (hgt₁ : ctx.Δ + (countGe w.b' h₁ - (w.w_star + 1 - w.a'.length)) < layerW ctx.F h₁)
    (hU₁ : 2 ≤ U₁) (hV₁ : 1 ≤ V₁) (hUV₁ : U₁ + V₁ = h₁ + 1)
    (hle₁ : layerW ctx.F h₁ + w.w_star ≤ ctx.Δ + (countGe w.a' U₁ + countGe w.b' V₁ - 1))
    (hV₁_eq1 : V₁ = 1 → countGe w.a' h₁ = 0) :
    ctx.Goal :=
  by
    have small := fitBdry_Ea_lt_c w hu1 hfitA hnotZO₀
    have fit := w.hK_card
    have count : countGe w.a' 2 ≤ excessSum w.a' := by
      simpa using mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
    exact fitBdry_k0_oneFit_short ctx htop w hu1 hfitA (fun _ => by have := ctx.hD5; omega)
      (fun _ _ _ _ => ⟨Or.inl hnotZO₀,by omega⟩) hb_notfit ht_le hh₁ hnotZO₁ hgt₁ hU₁ hV₁ hUV₁ hle₁ hV₁_eq1
end Erdos561
end Mod153
section Mod154
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem fitBdry_oneFit_reduce_to_slice (c : CaseIICtx) (htop : CaseIITopData c)
    {h₀ : ℕ} (w : TrappedWitness c h₀)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (close : ∀ {h₁ : ℕ}, FitBdryViolatingSlice w h₁ → c.Goal) :
    c.Goal := by
  have hk0 : c.k = 0 := htop.hk0
  have hKcard := w.hK_card
  have hs_le : w.a'.length ≤ w.w_star := by omega
  have hW1 := fitBdry_k0_W1_le w hk0
  by_cases hall_fb : ∀ h ∈ Finset.Icc 2 c.D, ¬ IsZOCovered c h →
      layerW c.F h ≤ c.Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length))
  · let T_fb := (Finset.Icc 2 c.D).filter (fun h => ¬ IsZOCovered c h)
    have hT_sub : T_fb ⊆ Finset.Icc 2 c.D := Finset.filter_subset ..
    have hT_fb : ∀ h ∈ T_fb,
        layerW c.F h ≤ c.Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length)) ∧
        countGe w.b' h ≤ w.w_star := fun h hh => by
      rcases Finset.mem_filter.mp hh with ⟨hhI, hnotZO⟩
      have hWh := hall_fb h hhI hnotZO
      exact ⟨hWh, fitBdry_countGe_le_wstar_of_not_ZO w (Finset.mem_Icc.mp hhI).1 hnotZO hWh⟩
    have hU_fb : ∀ h ∈ Finset.Icc 2 c.D \ T_fb, IsZOCovered c h := fun h hh => by
      rcases Finset.mem_sdiff.mp hh with ⟨hhI, hnotT⟩
      by_contra hnotZO
      exact hnotT (Finset.mem_filter.mpr ⟨hhI, hnotZO⟩)
    exact fitBdry_master_oneFit_close w hfitA hb_notfit hW1 T_fb hT_sub hT_fb hU_fb
  · push Not at hall_fb
    obtain ⟨h₁, hh₁, hnotZO₁, hgt₁⟩ := hall_fb
    have hh₁2 : 2 ≤ h₁ := (Finset.mem_Icc.mp hh₁).1
    have hpos₁ : 1 ≤ layerW c.F h₁ := by omega
    obtain ⟨U₁, V₁, hU₁_ge1, hV₁_ge1, hUV₁, hle₁⟩ := fitBdry_k0_UV_le w hk0 (by omega) hpos₁
    have hU₁_ge2 : 2 ≤ U₁ := by
      by_contra hlt; have hU1 : U₁ = 1 := by omega
      have hV1 : V₁ = h₁ := by omega
      rw [hU1, hV1, ns_countGe_one_eq_length w.ha'] at hle₁; omega
    have hV₁_eq1 : V₁ = 1 → countGe w.a' h₁ = 0 := fun hV1 => by
      by_contra hne
      have ha_pos : 1 ≤ countGe w.a' h₁ := by omega
      have hU_eq : U₁ = h₁ := by omega
      have hnotfitB : w.K_star.card < excessSum w.b' + 2 * w.b'.length := by omega
      have hu43 := u43_m_obstruction_right w.ha w.hb w.hArr w.hK w.hKs₁ hh₁2 ha_pos hnotfitB
      change countGe w.a' h₁ + w.b'.length ≤ starPackCap w.b' w.K_star.card + 1 + tauAB c.H (h₁ - 1) 0 at hu43
      rw [hKcard] at hu43
      have hcap : starPackCap w.b' (2 * w.w_star + 1) ≤ w.w_star := starPackCap_le_half w.hb' w.w_star
      rw [hU_eq, hV1, ns_countGe_one_eq_length w.hb'] at hle₁
      exact hnotZO₁ ⟨h₁ - 1, 0, by omega, Or.inr (Or.inl rfl), by omega⟩
    exact close ⟨U₁, V₁, hh₁, hnotZO₁, hgt₁, hU₁_ge2, hV₁_ge1, hUV₁, hle₁, hV₁_eq1⟩
theorem fitBdry_oneFit_reduce_to_gt (c : CaseIICtx) (htop : CaseIITopData c)
    {h₀ : ℕ} (w : TrappedWitness c h₀)
    (hu1 : w.u = 1)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hnotZO₀ : ¬ IsZOCovered c h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (hgt_close : w.w_star + 1 ≤ w.b'.length →
      ∀ {h₁ : ℕ}, FitBdryViolatingSlice w h₁ → c.Goal) :
    c.Goal := by
  apply fitBdry_oneFit_reduce_to_slice c htop w hfitA hb_notfit
  intro h z
  by_cases ht : w.b'.length ≤ w.w_star
  · exact fitBdry_k0_oneFit_t_le_w_close c htop w hu1 hfitA hnotZO₀ hb_notfit ht
      z.hh z.hnotZO z.hgt z.hU z.hV z.hsum z.hbound z.hend
  · exact hgt_close (by omega) z
def CaseIICtx.HasFittingWitness (c : CaseIICtx) : Prop :=
  ∃ h, ∃ w : TrappedWitness c h, excessSum w.a' + 2*w.a'.length ≤ w.K_star.card ∧
    (excessSum w.b' + 2*w.b'.length ≤ w.K_star.card ∨
      (w.u=1 ∧ w.b'.length ≤ w.w_star ∧ (w.w_star ≤ c.D ∨
        w.b'.length+3 ≤ w.a'.length+c.D+c.Bonus ∨
        (3 ≤ h ∧ w.a'.length + w.b'.length + countGe w.a' 2 + 1 ≤ 2*w.w_star + c.D + c.Bonus) ∨
        excessSum w.a'+2 ≤ 3*w.b_star ∨
        (w.a'.length+excessSum w.a' ≤ w.w_star ∧ countGe w.b' 2 ≤ gap2Q w.w_star w.b_star 2))))
theorem caseII_close_of_fitting_witness {c : CaseIICtx} (top : CaseIITopData c)
    (fits : c.HasFittingWitness) : c.Goal := by
  obtain ⟨h,w,red,blue | ⟨one,short,regime⟩⟩ := fits
  · exact caseII_close_of_fitting_lists c top w red blue
  by_cases blue : excessSum w.b'+2*w.b'.length ≤ w.K_star.card
  · exact caseII_close_of_fitting_lists c top w red blue
  have large : w.K_star.card < 2*w.b'.length+excessSum w.b' := by omega
  apply fitBdry_oneFit_reduce_to_slice c top w red large
  intro j z
  have cap : countGe w.a' 2 ≤ excessSum w.a' := by
    simpa using mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
  have geom := w.hK_card
  have degree : 3*w.b_star < c.D := (c.hK_bounds w.hK).1
  exact fitBdry_k0_oneFit_short c top w one red (fun hw => by
      rcases regime.resolve_left hw.not_ge with order|q|small|q <;> omega)
    (fun eq hw long full => by
      rcases regime.resolve_left hw.not_ge with order|q|small|q
      · omega
      · omega
      · omega
      · exact ⟨Or.inr q.2,q.1⟩)
    large short z.hh z.hnotZO z.hgt z.hU z.hV z.hsum z.hbound z.hend
end Erdos561
end Mod154
section Mod155
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem fitBdry_transfer_to_Kmax {ctx : CaseIICtx} {h₀ : ℕ}
    (w : TrappedWitness ctx h₀) (hu1 : w.u = 1) (hnotZO₀ : ¬ IsZOCovered ctx h₀) :
    ∃ w_max : TrappedWitness ctx h₀,
      w_max.u = 1 ∧
      excessSum w_max.a' + 2 * w_max.a'.length ≤ w_max.K_star.card ∧
      (∀ K ∈ ctx.Ks, K.card ≤ w_max.K_star.card) := by
  have hKs_ne : ctx.Ks.toFinset.Nonempty := ⟨w.K_star, List.mem_toFinset.mpr w.hK⟩
  obtain ⟨K_max, hK_max_tf, hK_max_ge_tf⟩ :=
    Finset.exists_max_image ctx.Ks.toFinset (fun K => K.card) hKs_ne
  have hK_max : K_max ∈ ctx.Ks := List.mem_toFinset.mp hK_max_tf
  have hK_max_ge : ∀ K ∈ ctx.Ks, K.card ≤ K_max.card :=
    fun K hK => hK_max_ge_tf K (List.mem_toFinset.mpr hK)
  obtain ⟨w_max, hK_eq, _, _, hu_eq, _, _⟩ :=
    trappedWitness_transfer_to_larger_K w hK_max (hK_max_ge w.K_star w.hK)
  have hu1_max : w_max.u = 1 := hu_eq.trans hu1
  have hfit_max : excessSum w_max.a' + 2 * w_max.a'.length ≤ w_max.K_star.card := by
    by_contra hnotfit; push Not at hnotfit
    have ⟨hh2, _⟩ := w_max.hh_bounds
    have ⟨hsub, _⟩ := w_max.hWh_sub_Δ
    have hKcard := w_max.hK_card
    have hv_eq : w_max.v = h₀ := by have := w_max.huv; omega
    have hx_len : w_max.x_u = w_max.a'.length := by
      dsimp only [TrappedWitness.x_u]; rw [hu1_max]; exact countGe_one_eq_length w_max.ha'
    have hy_eq : countGe w_max.b' h₀ = w_max.y_v := by dsimp only [TrappedWitness.y_v]; rw [hv_eq]
    have hy_pos : 1 ≤ countGe w_max.b' h₀ := by
      rw [hy_eq]; have := w_max.hyv_lo
      dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] at this ⊢; omega
    have hu43 := caseII_u43_m_obstruction_symm w_max.ha w_max.hb w_max.hArr w_max.hK w_max.hKs₁ hh2 hy_pos hnotfit
    change w_max.a'.length + countGe w_max.b' h₀ ≤ starPackCap w_max.a' w_max.K_star.card + 1 + tauAB ctx.H 0 (h₀ - 1) at hu43
    rw [hKcard] at hu43
    have hcap : starPackCap w_max.a' (2 * w_max.w_star + 1) ≤ w_max.w_star :=
      starPackCap_le_half w_max.ha' w_max.w_star
    exact hnotZO₀ ⟨0, h₀ - 1, by omega, Or.inl rfl, by omega⟩
  exact ⟨w_max, hu1_max, hfit_max, fun K hK => hK_eq ▸ hK_max_ge K hK⟩
lemma copy_ks_h0_bounds {N : ℕ} {G_sub H₀ : SimpleGraph (Fin N)}
    (hH₀_deg : ∀ v : Fin N, H₀.degree v ≤ 1)
    {seq : List ℕ} (hseq : IsValidSeq seq)
    (c : (starForestL seq).Copy G_sub)
    (S_kill : Finset (Fin N))
    (Ks_sub : Finset (Finset (Fin N)))
    (hKs_disj : (Ks_sub : Set (Finset (Fin N))).Pairwise Disjoint)
    (S_e : Finset (Sym2 (Fin N)))
    (hSe_H₀ : ∀ e ∈ S_e, e ∈ H₀.edgeFinset)
    (hcover : ∀ u v : Fin N, G_sub.Adj u v →
      u ∈ S_kill ∨ v ∈ S_kill ∨ (∃ K ∈ Ks_sub, u ∈ K ∧ v ∈ K) ∨ s(u, v) ∈ S_e) :
    (Ks_sub = ∅ → countGe seq 2 ≤ S_kill.card) ∧
    (S_e = ∅ → seq.length ≤ S_kill.card + ∑ K ∈ Ks_sub, K.card / 2) ∧
    (2 * (seq.length - S_kill.card) + excessSum (seq.drop S_kill.card) ≤
      (∑ K ∈ Ks_sub, K.card) + 2 * S_e.card) := by
  let J_kill := Finset.univ.filter (fun i : Fin seq.length => ∃ l : Fin (seq[i] + 1), c ⟨i, l⟩ ∈ S_kill)
  let J_rem := Finset.univ \ J_kill
  have hJkill_le : J_kill.card ≤ S_kill.card := stars_touching_le_card c S_kill
  have hJrem_card : J_rem.card + J_kill.card = seq.length := by
    simpa [J_rem, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J_kill)
  have hrem_edge : ∀ i ∈ J_rem, ∀ l : Fin seq[i],
      (∃ K ∈ Ks_sub, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K) ∨ s(c ⟨i, 0⟩, c ⟨i, l.succ⟩) ∈ S_e := by
    intro i hi l
    have hnot : ¬ ∃ l' : Fin (seq[i] + 1), c ⟨i, l'⟩ ∈ S_kill :=
      fun h => (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hadj := c.toHom.map_rel (starForest_adj_center_leaf (s := seq.length) (n := fun r => seq[r]) i l)
    rcases hcover _ _ hadj with h0 | hl | hK | he
    · exact absurd ⟨0, h0⟩ hnot
    · exact absurd ⟨l.succ, hl⟩ hnot
    · exact Or.inl hK
    · exact Or.inr he
  have hdeg1_rem : ∀ i ∈ J_rem, (∀ K ∈ Ks_sub, c ⟨i, 0⟩ ∉ K) → seq[i] = 1 := by
    intro i hi hnoK
    have hpos : 1 ≤ seq[i] := hseq.2.1 _ (List.getElem_mem _)
    by_contra hne
    have hge2 : 2 ≤ seq[i] := by omega
    let l0 : Fin seq[i] := ⟨0, by omega⟩
    let l1 : Fin seq[i] := ⟨1, by omega⟩
    have he0 : s(c ⟨i, 0⟩, c ⟨i, l0.succ⟩) ∈ S_e :=
      (hrem_edge i hi l0).resolve_left (fun ⟨K, hK, hc, _⟩ => hnoK K hK hc)
    have he1 : s(c ⟨i, 0⟩, c ⟨i, l1.succ⟩) ∈ S_e :=
      (hrem_edge i hi l1).resolve_left (fun ⟨K, hK, hc, _⟩ => hnoK K hK hc)
    have hadj0 : H₀.Adj (c ⟨i, 0⟩) (c ⟨i, l0.succ⟩) := mem_edgeFinset.mp (hSe_H₀ _ he0)
    have hadj1 : H₀.Adj (c ⟨i, 0⟩) (c ⟨i, l1.succ⟩) := mem_edgeFinset.mp (hSe_H₀ _ he1)
    have hsub : ({c ⟨i, l0.succ⟩, c ⟨i, l1.succ⟩} : Finset (Fin N)) ⊆ H₀.neighborFinset (c ⟨i, 0⟩) := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (mem_neighborFinset ..).mpr hadj0
      · rw [Finset.mem_singleton.mp hx']; exact (mem_neighborFinset ..).mpr hadj1
    have hne01 : c ⟨i, l0.succ⟩ ≠ c ⟨i, l1.succ⟩ := fun heq => by
      have h1 := eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2
      exact absurd (Fin.ext_iff.mp h1) (by simp [l0, l1])
    have hc2 := Finset.card_le_card hsub
    rw [Finset.card_pair hne01, H₀.card_neighborFinset_eq_degree] at hc2
    have hdeg_le := hH₀_deg (c ⟨i, 0⟩)
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hKs0
    subst hKs0
    have hall1 : ∀ i ∈ J_rem, seq[i] = 1 := fun i hi => hdeg1_rem i hi (fun _ h => absurd h (Finset.notMem_empty _))
    rw [countGe_eq_card_fin]
    have hsub : Finset.univ.filter (fun i : Fin seq.length => 2 ≤ seq[i]) ⊆ J_kill := by
      intro i hi
      by_contra hnk
      have h1 := hall1 i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnk⟩)
      have h2 := (Finset.mem_filter.mp hi).2
      omega
    exact le_trans (Finset.card_le_card hsub) hJkill_le
  · intro hSe0
    subst hSe0
    let subK : SimpleGraph (Fin N) := {
      Adj := fun u v => u ≠ v ∧ ∃ K ∈ Ks_sub, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨hne, K, hK, hu, hv⟩ => ⟨hne.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩
    }
    have hle := star_absorb_le_half_sum (R_K := subK) c (fun _ _ h => h.2)
    have hsub : J_rem ⊆ Finset.univ.filter (fun i : Fin seq.length =>
        ∃ l : Fin seq[i], subK.Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩)) := by
      intro i hi
      have hpos : 1 ≤ seq[i] := hseq.2.1 _ (List.getElem_mem _)
      let l0 : Fin seq[i] := ⟨0, by omega⟩
      rcases hrem_edge i hi l0 with ⟨K, hK, h0, hl⟩ | he
      · have hne : c ⟨i, 0⟩ ≠ c ⟨i, l0.succ⟩ := fun heq =>
          Fin.succ_ne_zero l0 (by simpa using (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2).symm)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0, hne, K, hK, h0, hl⟩
      · exact absurd he (Finset.notMem_empty _)
    have hJrem_le : J_rem.card ≤ ∑ K ∈ Ks_sub, K.card / 2 :=
      le_trans (Finset.card_le_card hsub) (by simpa using hle)
    omega
  · by_cases hlen_le : seq.length ≤ S_kill.card
    · have h0 : seq.length - S_kill.card = 0 := by omega
      have hdrop0 : seq.drop S_kill.card = [] := List.drop_eq_nil_of_le hlen_le
      rw [h0, hdrop0]; simp [excessSum]
    push Not at hlen_le
    let K_all := Ks_sub.biUnion id
    have hKall_card : K_all.card = ∑ K ∈ Ks_sub, K.card := Finset.card_biUnion hKs_disj
    let V_K : Fin seq.length → Finset (Fin N) := fun i =>
      ((Finset.univ : Finset (Fin (seq[i] + 1))).image (fun l => c ⟨i, l⟩)) ∩ K_all
    let E_i : Fin seq.length → Finset (Sym2 (Fin N)) := fun i =>
      ((Finset.univ : Finset (Fin seq[i])).image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩))) ∩ S_e
    have hper : ∀ i ∈ J_rem, seq[i] + 1 ≤ (V_K i).card + 2 * (E_i i).card := by
      intro i hi
      have hleaf_inj : Function.Injective (fun l : Fin seq[i] => c ⟨i, l.succ⟩) :=
        fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)
      have hedge_inj : Function.Injective (fun l : Fin seq[i] => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩)) := by
        intro l₁ l₂ heq
        have hmem : c ⟨i, l₁.succ⟩ ∈ s(c ⟨i, 0⟩, c ⟨i, l₂.succ⟩) := by
          dsimp only at heq; rw [← heq]; exact Sym2.mem_mk_right ..
        rcases Sym2.mem_iff.mp hmem with h0 | h1
        · exact absurd (eq_of_heq (Sigma.ext_iff.mp (c.injective h0)).2) (Fin.succ_ne_zero _)
        · exact Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2)
      by_cases hcK : ∃ K ∈ Ks_sub, c ⟨i, 0⟩ ∈ K
      · obtain ⟨K₀, hK₀, hcK₀⟩ := hcK
        let L_K := Finset.univ.filter (fun l : Fin seq[i] => c ⟨i, l.succ⟩ ∈ K_all)
        let L_E := Finset.univ.filter (fun l : Fin seq[i] => c ⟨i, l.succ⟩ ∉ K_all)
        have hL_part : L_K.card + L_E.card = seq[i] := by
          simpa [L_K, L_E, Fintype.card_fin] using
            Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin seq[i])))
              (fun l : Fin seq[i] => c ⟨i, l.succ⟩ ∈ K_all)
        have hVK_ge : L_K.card + 1 ≤ (V_K i).card := by
          have hsub : insert (c ⟨i, 0⟩) (L_K.image (fun l => c ⟨i, l.succ⟩)) ⊆ V_K i := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩,
                Finset.mem_biUnion.mpr ⟨K₀, hK₀, hcK₀⟩⟩
            · rcases Finset.mem_image.mp hx' with ⟨l, hl, rfl⟩
              exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩,
                (Finset.mem_filter.mp hl).2⟩
          have hnotm : c ⟨i, 0⟩ ∉ L_K.image (fun l => c ⟨i, l.succ⟩) := by
            rintro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
            exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (c.injective heq)).2)
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnotm, Finset.card_image_of_injective _ hleaf_inj] at hc; omega
        have hEi_ge : L_E.card ≤ (E_i i).card := by
          have hsub : L_E.image (fun l => s(c ⟨i, 0⟩, c ⟨i, l.succ⟩)) ⊆ E_i i := by
            intro e he; rcases Finset.mem_image.mp he with ⟨l, hl, rfl⟩
            have hnotK := (Finset.mem_filter.mp hl).2
            rcases hrem_edge i hi l with ⟨K, hK, _, hlK⟩ | heS
            · exact absurd (Finset.mem_biUnion.mpr ⟨K, hK, hlK⟩) hnotK
            · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, heS⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ hedge_inj] at hc; exact hc
        omega
      · push Not at hcK
        have hseq1 : seq[i] = 1 := hdeg1_rem i hi hcK
        let l0 : Fin seq[i] := ⟨0, by omega⟩
        have he0 : s(c ⟨i, 0⟩, c ⟨i, l0.succ⟩) ∈ S_e :=
          (hrem_edge i hi l0).resolve_left (fun ⟨K, hK, hc, _⟩ => hcK K hK hc)
        have hEi_pos : 1 ≤ (E_i i).card := Finset.card_pos.mpr ⟨s(c ⟨i, 0⟩, c ⟨i, l0.succ⟩),
          Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0, Finset.mem_univ _, rfl⟩, he0⟩⟩
        omega
    have hVK_disj : (J_rem : Set (Fin seq.length)).PairwiseDisjoint V_K := by
      intro i₁ _ i₂ _ hne
      change Disjoint (V_K i₁) (V_K i₂)
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hx1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hx2).1 with ⟨l₂, _, heq⟩
      exact hne (congrArg Sigma.fst (c.injective heq)).symm
    have hEi_disj : (J_rem : Set (Fin seq.length)).PairwiseDisjoint E_i := by
      intro i₁ _ i₂ _ hne
      change Disjoint (E_i i₁) (E_i i₂)
      rw [Finset.disjoint_left]; intro e he1 he2
      rcases Finset.mem_image.mp (Finset.mem_inter.mp he1).1 with ⟨l₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_inter.mp he2).1 with ⟨l₂, _, heq⟩
      have hm : c ⟨i₁, 0⟩ ∈ s(c ⟨i₂, 0⟩, c ⟨i₂, l₂.succ⟩) := by rw [heq]; exact Sym2.mem_mk_left ..
      rcases Sym2.mem_iff.mp hm with h0 | h1 <;>
        exact hne (congrArg Sigma.fst (c.injective ‹_›))
    have hVK_sum : ∑ i ∈ J_rem, (V_K i).card ≤ ∑ K ∈ Ks_sub, K.card := by
      rw [← Finset.card_biUnion hVK_disj, ← hKall_card]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    have hEi_sum : ∑ i ∈ J_rem, (E_i i).card ≤ S_e.card := by
      rw [← Finset.card_biUnion hEi_disj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    obtain ⟨J_top, hJtop_sub, hJtop_card⟩ :=
      Finset.exists_subset_card_eq (by omega : seq.length - S_kill.card ≤ J_rem.card)
    have hdrop_eq : seq.drop (seq.length - J_top.card) = seq.drop S_kill.card := by
      rw [hJtop_card]; congr 1; omega
    have hdrop_val : IsValidSeq (seq.drop S_kill.card) := isValidSeq_drop hseq S_kill.card hlen_le
    have hsum_drop := list_sum_eq_len_add_excessSum hdrop_val
    rw [List.length_drop] at hsum_drop
    have htail := drop_tail_sum_le_sum_subset hseq.2.2 J_top
    rw [hdrop_eq] at htail
    have hJtop_le_rem : ∑ i ∈ J_top, (seq[i] + 1) ≤ ∑ i ∈ J_rem, (seq[i] + 1) :=
      Finset.sum_le_sum_of_subset hJtop_sub
    have hJtop_sum_eq : ∑ i ∈ J_top, (seq[i] + 1) = (∑ i ∈ J_top, seq[i]) + J_top.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hrem_sum_le : ∑ i ∈ J_rem, (seq[i] + 1) ≤ (∑ i ∈ J_rem, (V_K i).card) + 2 * ∑ i ∈ J_rem, (E_i i).card := by
      calc ∑ i ∈ J_rem, (seq[i] + 1)
          ≤ ∑ i ∈ J_rem, ((V_K i).card + 2 * (E_i i).card) := Finset.sum_le_sum hper
        _ = (∑ i ∈ J_rem, (V_K i).card) + 2 * ∑ i ∈ J_rem, (E_i i).card := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    omega
lemma fitBdry_z_w_and_Fblue_active {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h₀ : ℕ}
    (w : TrappedWitness ctx h₀) (ht_gt : w.w_star + 1 ≤ w.b'.length) :
    ∃ z_w ∈ ctx.S_rest w.K_star,
      (∀ U, countGe w.a' U = countGe ctx.n U - z_w) ∧
      (∀ V, countGe w.b' V = countGe ctx.m V - (ctx.d + ctx.Δ_rest w.K_star - z_w)) ∧
      1 ≤ exactRemQKCount ctx.m (w.K_star.card / 2) (bdryDef ctx.G ctx.D w.K_star) ctx.k 1 ∧
      layerW ctx.F 1 ≤ ctx.Δ + layerW (ctx.F_blue w.K_star) 1 := by
  obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha₀_eq, hb₀_eq⟩ := mem_shiftFam_iff.mp w.hmem
  dsimp only at ha₀_eq hb₀_eq
  have hc₀0 : c₀ = 0 := by omega
  subst hc₀0
  have ha_eq : w.a = ctx.n.drop x₀ := by
    rw [ha₀_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
  have hb_eq : w.b = ctx.m.drop (ctx.d - x₀) := by
    rw [hb₀_eq, hk0, Nat.sub_zero]
    exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))
  have hx₀d := ctx.hS x₀ hx₀S
  let z_w := x₀ + w.W₁
  have hz_mem : z_w ∈ ctx.S_rest w.K_star := by
    unfold CaseIICtx.S_rest
    rw [mem_finsetAdd_iff]
    refine ⟨x₀, hx₀S, w.W₁, ?_, rfl⟩
    rw [mem_achievableSet_iff]
    refine ⟨w.Ks₁, ?_, 0, Nat.zero_le _, by simp [TrappedWitness.W₁]⟩
    intro K hK1
    have hmem_er := w.hKs₁ hK1
    rw [Finset.mem_erase] at hmem_er
    exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff).mpr ⟨hmem_er.1, List.mem_toFinset.mp hmem_er.2⟩)
  have hΔ_rest_eq : ctx.Δ_rest w.K_star = w.W₁ + w.W₂ + ctx.X.card := by
    have h1 := ctx.Δ_eq_Δ_rest_add w.hK
    have h2 := w.hsumΔ
    dsimp only [TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star] at h2 ⊢
    omega
  have ha'_eq : ∀ U, countGe w.a' U = countGe ctx.n U - z_w := fun U => by
    dsimp only [TrappedWitness.a', z_w]
    rw [ha_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2 (x₀ + w.W₁) U]
  have hb'_eq : ∀ V, countGe w.b' V = countGe ctx.m V - (ctx.d + ctx.Δ_rest w.K_star - z_w) := fun V => by
    dsimp only [TrappedWitness.b', z_w]
    rw [hb_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2]
    congr 1; omega
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  have hred1 : z_w < countGe ctx.n 1 := by
    have h1 := ha'_eq 1
    rw [countGe_one_eq_length w.ha'] at h1; omega
  have hm1_gt : ctx.d + ctx.Δ_rest w.K_star - z_w + w.w_star < countGe ctx.m 1 := by
    have h1 := hb'_eq 1
    rw [countGe_one_eq_length w.hb'] at h1; omega
  have hrem1_ge : countGe ctx.m 1 - w.w_star ≤
      exactRemQKCount ctx.m (w.K_star.card / 2) (bdryDef ctx.G ctx.D w.K_star) ctx.k 1 := by
    have h1 := exactRemQKCount_ge_drop ctx.m ctx.hm (w.K_star.card / 2) (bdryDef ctx.G ctx.D w.K_star) ctx.k (v := 1)
    rw [ns_countGe_drop_antitone ctx.hm.2.2] at h1
    exact h1
  have hblue1 : ctx.d + ctx.Δ_rest w.K_star - z_w <
      exactRemQKCount ctx.m (w.K_star.card / 2) (bdryDef ctx.G ctx.D w.K_star) ctx.k 1 := by
    omega
  have hmt : 1 ≤ exactRemQKCount ctx.m (w.K_star.card / 2) (bdryDef ctx.G ctx.D w.K_star) ctx.k 1 := by
    omega
  have hW1_le := fitBdry_k0_W1_le w hk0
  have hFblue1 : w.a'.length + w.b'.length - w.w_star - 1 ≤ layerW (ctx.F_blue w.K_star) 1 := by
    have hge := layerW_shiftFam_ge_of_UV (k := ctx.k) (h := 1) (U := 1) (V := 1)
      ctx.hn (isValidSeq_exactRemQK _ _ _ _ hmt)
      (ctx.hS_rest w.K_star) hz_mem le_rfl le_rfl le_rfl (by omega) hred1
      (by rw [countGe_exactRemQK _ _ _ _ le_rfl]; exact hblue1)
    rw [countGe_exactRemQK _ _ _ _ le_rfl] at hge
    have h1 := ha'_eq 1; rw [countGe_one_eq_length w.ha'] at h1
    have h2 := hb'_eq 1; rw [countGe_one_eq_length w.hb'] at h2
    have hle := ctx.hS_rest w.K_star z_w hz_mem
    change _ ≤ layerW (ctx.F_blue w.K_star) 1 at hge
    omega
  exact ⟨z_w, hz_mem, ha'_eq, hb'_eq, hmt, by omega⟩
lemma fitBdry_Z_card_ge_of_x2_pos {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (ht_gt : w.w_star + 1 ≤ w.b'.length) (hx2 : 1 ≤ countGe w.a' 2)
    (Z : Finset (Fin ctx.N)) (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1) :
    w.b'.length - w.w_star + countGe w.a' 2 - 1 ≤ Z.card := by
  set H₀ := deleteVertsEdges ctx.H Z
  obtain ⟨S_R, hSR_sub, hSR_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_right (countGe w.a' 2 - 1) Z.card)
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧
      ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ H₀.Adj u v ∨ (ctx.H.Adj u v ∧ (u ∈ S_R ∨ v ∈ S_R)))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | hH0 | ⟨hH, hS⟩
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inl hH0.symm)
      · exact Or.inr (Or.inr ⟨hH.symm, hS.symm⟩)⟩⟩
    loopless := ⟨fun _ h => ctx.G.loopless.irrefl _ h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoRed : ¬ Nonempty ((starForestL w.a).Copy R) := by
    rintro ⟨cR⟩
    let J_kill := Finset.univ.filter (fun i : Fin w.a.length => ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ S_R)
    let subK : SimpleGraph (Fin ctx.N) := {
      Adj := fun u v => u ≠ v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨hne, K, hK, hu, hv⟩ => ⟨hne.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩
    }
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], subK.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩))
    have hJkill_le : J_kill.card ≤ S_R.card := stars_touching_le_card cR S_R
    have hJK_le : J_K.card ≤ w.W₁ := by
      simpa [J_K, TrappedWitness.W₁] using star_absorb_le_half_sum (R_K := subK) cR (fun _ _ h => h.2)
    have hsub : Finset.univ.filter (fun i : Fin w.a.length => 2 ≤ w.a[i]) ⊆ J_kill ∪ J_K := by
      intro i hi
      by_contra hnot
      have hnk : i ∉ J_kill := fun h => hnot (Finset.mem_union_left _ h)
      have hnK : i ∉ J_K := fun h => hnot (Finset.mem_union_right _ h)
      have hge2 : 2 ≤ w.a[i] := (Finset.mem_filter.mp hi).2
      let l0 : Fin w.a[i] := ⟨0, by omega⟩
      let l1 : Fin w.a[i] := ⟨1, by omega⟩
      have hH0_of : ∀ l : Fin w.a[i], H₀.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l => by
        have hadj := cR.toHom.map_rel
          (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | hH0 | ⟨_, hS⟩
        · exfalso; apply hnK; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, ?_, K, hK, h0, hl⟩
          intro heq; exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2).symm
        · exact hH0
        · exfalso; apply hnk; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hS with h0 | hl
          · exact ⟨0, h0⟩
          · exact ⟨l.succ, hl⟩
      have hadj0 := hH0_of l0
      have hadj1 := hH0_of l1
      have hsub_n : ({cR ⟨i, l0.succ⟩, cR ⟨i, l1.succ⟩} : Finset (Fin ctx.N)) ⊆
          H₀.neighborFinset (cR ⟨i, 0⟩) := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (mem_neighborFinset ..).mpr hadj0
        · rw [Finset.mem_singleton.mp hx']; exact (mem_neighborFinset ..).mpr hadj1
      have hne01 : cR ⟨i, l0.succ⟩ ≠ cR ⟨i, l1.succ⟩ := fun heq => by
        have h1 := eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2
        exact absurd (Fin.ext_iff.mp h1) (by simp [l0, l1])
      have hc2 := Finset.card_le_card hsub_n
      rw [Finset.card_pair hne01, H₀.card_neighborFinset_eq_degree] at hc2
      have hdeg_le := hH₀_deg (cR ⟨i, 0⟩)
      omega
    have hcg_le : countGe w.a 2 ≤ S_R.card + w.W₁ := by
      rw [countGe_eq_card_fin]
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le ..) (Nat.add_le_add hJkill_le hJK_le))
    have hdrop : countGe w.a' 2 = countGe w.a 2 - w.W₁ :=
      ns_countGe_drop_antitone w.ha.2.2 w.W₁ 2
    omega
  obtain ⟨cB⟩ := (w.hArr R hR_le).resolve_left hnoRed
  set Ks₂ := (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁
  set Ks_B := insert w.K_star Ks₂
  have hKsB_disj : (Ks_B : Set (Finset (Fin ctx.N))).Pairwise Disjoint := by
    intro K₁ hK₁ K₂ hK₂ hne
    have hmem : ∀ K ∈ Ks_B, K ∈ ctx.Ks := fun K hK => by
      rcases Finset.mem_insert.mp hK with rfl | hK2
      · exact w.hK
      · exact List.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hK2).1).2
    exact ctx.hdisj.forall (hmem K₁ hK₁) (hmem K₂ hK₂) hne
  have hcover : ∀ u v : Fin ctx.N, (ctx.G \ R).Adj u v →
      u ∈ ctx.X ∪ (Z \ S_R) ∨ v ∈ ctx.X ∪ (Z \ S_R) ∨
      (∃ K ∈ Ks_B, u ∈ K ∧ v ∈ K) ∨ s(u, v) ∈ (∅ : Finset (Sym2 (Fin ctx.N))) := by
    intro u v ⟨hG, hnotR⟩
    by_cases hint : ∃ K ∈ ctx.Ks, u ∈ K ∧ v ∈ K
    · obtain ⟨K, hK, hu, hv⟩ := hint
      by_cases hK1 : K ∈ w.Ks₁
      · exact absurd ⟨hG, Or.inl ⟨K, hK1, hu, hv⟩⟩ hnotR
      · refine Or.inr (Or.inr (Or.inl ⟨K, ?_, hu, hv⟩))
        by_cases hKs : K = w.K_star
        · exact hKs ▸ Finset.mem_insert_self ..
        · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨hKs, List.mem_toFinset.mpr hK⟩, hK1⟩)
    · push Not at hint
      by_cases hX : u ∈ ctx.X ∨ v ∈ ctx.X
      · rcases hX with hu | hv
        · exact Or.inl (Finset.mem_union_left _ hu)
        · exact Or.inr (Or.inl (Finset.mem_union_left _ hv))
      · push Not at hX
        have hH : ctx.H.Adj u v := by
          unfold CaseIICtx.H deleteVertsEdges
          refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks u v).mpr ⟨hG, ?_⟩, hX.1, hX.2⟩
          intro K hK hmem; exact hint K hK hmem.1 hmem.2
        by_cases hZ : u ∈ Z ∨ v ∈ Z
        · rcases hZ with hu | hv
          · by_cases hS : u ∈ S_R
            · exact absurd ⟨hG, Or.inr (Or.inr ⟨hH, Or.inl hS⟩)⟩ hnotR
            · exact Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, hS⟩))
          · by_cases hS : v ∈ S_R
            · exact absurd ⟨hG, Or.inr (Or.inr ⟨hH, Or.inr hS⟩)⟩ hnotR
            · exact Or.inr (Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hS⟩)))
        · push Not at hZ
          have hH0 : H₀.Adj u v := ⟨hH, hZ.1, hZ.2⟩
          exact absurd ⟨hG, Or.inr (Or.inl hH0)⟩ hnotR
  have hbd := (copy_ks_h0_bounds hH₀_deg w.hb cB (ctx.X ∪ (Z \ S_R)) Ks_B hKsB_disj ∅
    (fun _ h => absurd h (Finset.notMem_empty _)) hcover).2.1 rfl
  have hKsB_sum : ∑ K ∈ Ks_B, K.card / 2 = w.w_star + w.W₂ := by
    have hnot : w.K_star ∉ Ks₂ := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
    rw [Finset.sum_insert hnot]; rfl
  have hcard_u : (ctx.X ∪ (Z \ S_R)).card ≤ ctx.X.card + (Z \ S_R).card := Finset.card_union_le ..
  have hsdiff : (Z \ S_R).card + S_R.card = Z.card := Finset.card_sdiff_add_card_eq_card hSR_sub
  have hblen : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
  rw [hKsB_sum] at hbd
  omega
set_option maxHeartbeats 400000 in
lemma fitBdry_Z_card_tight_of_ZK_le {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (ht_gt : w.w_star + 1 ≤ w.b'.length) (hx2 : 1 ≤ countGe w.a' 2)
    (Z : Finset (Fin ctx.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hZK_le : (Z ∩ w.K_star).card ≤ countGe w.a' 2 - 1)
    (hhit_le_z : ∀ (b : List ℕ) (G : SimpleGraph (Fin ctx.N)) (cB : (starForestL b).Copy G)
      (J : Finset (Fin b.length)),
      (∀ i ∈ J, ∀ l : Fin b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
      (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ b[i])).card ≤ z h)
    (T_sub : Finset ℕ) (hT_sub : T_sub ⊆ Finset.Icc 2 ctx.D) :
    2 * (w.b'.length - w.w_star + countGe w.a' 2 - 1) +
      (∑ h ∈ T_sub, (countGe w.b' h - z h)) ≤
      2 * Z.card + 1 := by
  have hZ_ge := fitBdry_Z_card_ge_of_x2_pos w ht_gt hx2 Z hH₀_deg
  set H₀ := deleteVertsEdges ctx.H Z
  set Z_K := Z ∩ w.K_star
  have hZout_ge : countGe w.a' 2 - 1 - Z_K.card ≤ (Z \ Z_K).card := by
    have hsub_ZK : Z_K ⊆ Z := Finset.inter_subset_left
    have := Finset.card_sdiff_add_card_eq_card hsub_ZK
    omega
  obtain ⟨S_out, hSout_sub, hSout_card⟩ := Finset.exists_subset_card_eq hZout_ge
  set S_R := Z_K ∪ S_out
  have hSR_sub : S_R ⊆ Z :=
    Finset.union_subset Finset.inter_subset_left (Finset.Subset.trans hSout_sub Finset.sdiff_subset)
  have hSR_disj : Disjoint Z_K S_out := by
    rw [Finset.disjoint_left]; intro x hx1 hx2'
    exact (Finset.mem_sdiff.mp (hSout_sub hx2')).2 hx1
  have hSR_card : S_R.card = countGe w.a' 2 - 1 := by
    rw [Finset.card_union_of_disjoint hSR_disj, hSout_card]; omega
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧
      ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ H₀.Adj u v ∨ (ctx.H.Adj u v ∧ (u ∈ S_R ∨ v ∈ S_R)))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | hH0 | ⟨hH, hS⟩
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inl hH0.symm)
      · exact Or.inr (Or.inr ⟨hH.symm, hS.symm⟩)⟩⟩
    loopless := ⟨fun _ h => ctx.G.loopless.irrefl _ h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoRed : ¬ Nonempty ((starForestL w.a).Copy R) := by
    rintro ⟨cR⟩
    let J_kill := Finset.univ.filter (fun i : Fin w.a.length => ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ S_R)
    let subK : SimpleGraph (Fin ctx.N) := {
      Adj := fun u v => u ≠ v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨hne, K, hK, hu, hv⟩ => ⟨hne.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩
    }
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], subK.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩))
    have hJkill_le : J_kill.card ≤ S_R.card := stars_touching_le_card cR S_R
    have hJK_le : J_K.card ≤ w.W₁ := by
      simpa [J_K, TrappedWitness.W₁] using star_absorb_le_half_sum (R_K := subK) cR (fun _ _ h => h.2)
    have hsub : Finset.univ.filter (fun i : Fin w.a.length => 2 ≤ w.a[i]) ⊆ J_kill ∪ J_K := by
      intro i hi
      by_contra hnot
      have hnk : i ∉ J_kill := fun h => hnot (Finset.mem_union_left _ h)
      have hnK : i ∉ J_K := fun h => hnot (Finset.mem_union_right _ h)
      have hge2 : 2 ≤ w.a[i] := (Finset.mem_filter.mp hi).2
      let l0 : Fin w.a[i] := ⟨0, by omega⟩
      let l1 : Fin w.a[i] := ⟨1, by omega⟩
      have hH0_of : ∀ l : Fin w.a[i], H₀.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l => by
        have hadj := cR.toHom.map_rel
          (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | hH0 | ⟨_, hS⟩
        · exfalso; apply hnK; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, ?_, K, hK, h0, hl⟩
          intro heq; exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2).symm
        · exact hH0
        · exfalso; apply hnk; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hS with h0 | hl
          · exact ⟨0, h0⟩
          · exact ⟨l.succ, hl⟩
      have hadj0 := hH0_of l0
      have hadj1 := hH0_of l1
      have hsub_n : ({cR ⟨i, l0.succ⟩, cR ⟨i, l1.succ⟩} : Finset (Fin ctx.N)) ⊆
          H₀.neighborFinset (cR ⟨i, 0⟩) := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (mem_neighborFinset ..).mpr hadj0
        · rw [Finset.mem_singleton.mp hx']; exact (mem_neighborFinset ..).mpr hadj1
      have hne01 : cR ⟨i, l0.succ⟩ ≠ cR ⟨i, l1.succ⟩ := fun heq => by
        have h1 := eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2
        exact absurd (Fin.ext_iff.mp h1) (by simp [l0, l1])
      have hc2 := Finset.card_le_card hsub_n
      rw [Finset.card_pair hne01, H₀.card_neighborFinset_eq_degree] at hc2
      have hdeg_le := hH₀_deg (cR ⟨i, 0⟩)
      omega
    have hcg_le : countGe w.a 2 ≤ S_R.card + w.W₁ := by
      rw [countGe_eq_card_fin]
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le ..) (Nat.add_le_add hJkill_le hJK_le))
    have hdrop : countGe w.a' 2 = countGe w.a 2 - w.W₁ :=
      ns_countGe_drop_antitone w.ha.2.2 w.W₁ 2
    omega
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
    have hsub : J_K2 ⊆ Finset.univ.filter (fun i : Fin w.b.length =>
        ∃ l : Fin w.b[i], subB.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) := by
      intro i hi; rcases Finset.mem_filter.mp hi with ⟨_, K, hK, l, h0, hl⟩
      have hadj := (cB.toHom.map_rel
        (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hadj, K, hK, h0, hl⟩
    exact le_trans (Finset.card_le_card hsub) (by simpa [TrappedWitness.W₂, Ks₂] using hle)
  have hJrem_ge : w.b'.length ≤ J_rem.card := by
    have hblen : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..
    have hcard : J_rem.card + (J_X ∪ J_K2).card = w.b.length := by
      simpa [J_rem, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (J_X ∪ J_K2))
    have hu : (J_X ∪ J_K2).card ≤ J_X.card + J_K2.card := Finset.card_union_le ..
    omega
  set J_K := J_rem.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star)
  set J_ZB := J_rem \ J_K
  have hpart : J_K.card + J_ZB.card = J_rem.card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i => cB ⟨i, 0⟩ ∈ w.K_star) J_rem)
  have hJZB_H : ∀ i ∈ J_ZB, ∀ l : Fin w.b[i],
      ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) ∧
      (cB ⟨i, 0⟩ ∈ Z \ S_R ∨ cB ⟨i, l.succ⟩ ∈ Z \ S_R) := by
    intro i hi l
    have hi_rem := (Finset.mem_sdiff.mp hi).1
    have hc_notK : cB ⟨i, 0⟩ ∉ w.K_star := fun hK =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨hi_rem, hK⟩)
    have hnotX : ¬ ∃ l' : Fin (w.b[i] + 1), cB ⟨i, l'⟩ ∈ ctx.X := fun h =>
      (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have hnotK2 : ¬ ∃ K ∈ Ks₂, ∃ l' : Fin w.b[i], cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l'.succ⟩ ∈ K := fun h =>
      (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have ⟨hG, hnotR⟩ := cB.toHom.map_rel
      (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
    have hnotInt : ∀ K ∈ ctx.Ks, ¬ (cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K) := by
      intro K hK hboth
      rcases hboth with ⟨h0, hl'⟩
      by_cases hK1 : K ∈ w.Ks₁
      · exact hnotR ⟨hG, Or.inl ⟨K, hK1, h0, hl'⟩⟩
      · by_cases hKs : K = w.K_star
        · exact hc_notK (hKs ▸ h0)
        · exact hnotK2 ⟨K, Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨hKs, List.mem_toFinset.mpr hK⟩, hK1⟩, l, h0, hl'⟩
    have hH : ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
      unfold CaseIICtx.H deleteVertsEdges
      exact ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hG, hnotInt⟩,
        fun h => hnotX ⟨0, h⟩, fun h => hnotX ⟨l.succ, h⟩⟩
    refine ⟨hH, ?_⟩
    by_cases hZ : cB ⟨i, 0⟩ ∈ Z ∨ cB ⟨i, l.succ⟩ ∈ Z
    · rcases hZ with h0 | hl
      · by_cases hS : cB ⟨i, 0⟩ ∈ S_R
        · exact absurd ⟨hG, Or.inr (Or.inr ⟨hH, Or.inl hS⟩)⟩ hnotR
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨h0, hS⟩)
      · by_cases hS : cB ⟨i, l.succ⟩ ∈ S_R
        · exact absurd ⟨hG, Or.inr (Or.inr ⟨hH, Or.inr hS⟩)⟩ hnotR
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hl, hS⟩)
    · push Not at hZ
      exact absurd ⟨hG, Or.inr (Or.inl ⟨hH, hZ.1, hZ.2⟩)⟩ hnotR
  have hJZB_layer : ∀ h ∈ Finset.Icc 2 ctx.D, (J_ZB.filter (fun i => h ≤ w.b[i])).card ≤ z h := by
    intro h hh
    refine hhit_le_z w.b (ctx.G \ R) cB J_ZB (fun i hi l => (hJZB_H i hi l).1) (fun i hi => ?_) h hh
    have hpos : 0 < w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
    let l0 : Fin w.b[i] := ⟨0, hpos⟩
    rcases (hJZB_H i hi l0).2 with h0 | hl
    · exact ⟨0, (Finset.mem_sdiff.mp h0).1⟩
    · exact ⟨l0.succ, (Finset.mem_sdiff.mp hl).1⟩
  have hST_le_JK : ∑ h ∈ T_sub, (countGe w.b' h - z h) ≤ ∑ i ∈ J_K, (w.b[i] - 1) := by
    have hper : ∀ h ∈ T_sub, countGe w.b' h - z h ≤ (J_K.filter (fun i => h ≤ w.b[i])).card := fun h hh => by
      have hcg : countGe w.b' h ≤ (J_rem.filter (fun i => h ≤ w.b[i])).card := by
        dsimp only [TrappedWitness.b']
        exact countGe_drop_le_filter_card (w.W₂ + ctx.X.card) h J_rem
          (by have hblen : w.b'.length = w.b.length - (w.W₂ + ctx.X.card) := List.length_drop ..; omega)
          w.hb.2.2
      have hsub : J_rem.filter (fun i => h ≤ w.b[i]) ⊆
          J_K.filter (fun i => h ≤ w.b[i]) ∪ J_ZB.filter (fun i => h ≤ w.b[i]) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hi_rem, hbi⟩
        by_cases hK : i ∈ J_K
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hK, hbi⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi_rem, hK⟩, hbi⟩)
      have hle_u := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
      have hzb := hJZB_layer h (hT_sub hh)
      omega
    exact le_trans (Finset.sum_le_sum hper) (sum_filter_le_sum_sub_one w.hb ctx.D J_K T_sub hT_sub)
  let V_K : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ w.K_star
  let B_v : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin w.b[i])).filter (fun l => cB ⟨i, l.succ⟩ ∉ w.K_star)).image (fun l => cB ⟨i, l.succ⟩)
  let Z_i : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ (Z \ S_R)
  have hper_JK : ∀ i ∈ J_K, w.b[i] + 1 ≤ (V_K i).card + (B_v i).card := by
    intro i hi
    have hc0K : cB ⟨i, 0⟩ ∈ w.K_star := (Finset.mem_filter.mp hi).2
    have hleaf_inj : Function.Injective (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩) :=
      fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
    let L_in := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)
    let L_out := Finset.univ.filter (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∉ w.K_star)
    have hL_part : L_in.card + L_out.card = w.b[i] := by
      simpa [L_in, L_out, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin w.b[i])))
          (fun l : Fin w.b[i] => cB ⟨i, l.succ⟩ ∈ w.K_star)
    have hBv_card : (B_v i).card = L_out.card := Finset.card_image_of_injective _ hleaf_inj
    have hVK_ge : L_in.card + 1 ≤ (V_K i).card := by
      have hsub : insert (cB ⟨i, 0⟩) (L_in.image (fun l => cB ⟨i, l.succ⟩)) ⊆ V_K i := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0K⟩
        · rcases Finset.mem_image.mp hx' with ⟨l, hl, rfl⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩,
            (Finset.mem_filter.mp hl).2⟩
      have hnotm : cB ⟨i, 0⟩ ∉ L_in.image (fun l => cB ⟨i, l.succ⟩) := by
        rintro hm; rcases Finset.mem_image.mp hm with ⟨l, _, heq⟩
        exact Fin.succ_ne_zero _ (eq_of_heq (Sigma.ext_iff.mp (cB.injective heq)).2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotm, Finset.card_image_of_injective _ hleaf_inj] at hc; omega
    omega
  have hBv_sub_ZSR : ∀ i ∈ J_K, B_v i ⊆ Z \ S_R := by
    intro i hi x hx
    rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
    have hc0K : cB ⟨i, 0⟩ ∈ w.K_star := (Finset.mem_filter.mp hi).2
    have hnotK : cB ⟨i, l.succ⟩ ∉ w.K_star := (Finset.mem_filter.mp hl).2
    have hi_rem : i ∈ J_rem := (Finset.mem_filter.mp hi).1
    have hnotX : ¬ ∃ l' : Fin (w.b[i] + 1), cB ⟨i, l'⟩ ∈ ctx.X := fun h =>
      (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have ⟨hG, hnotR⟩ := cB.toHom.map_rel
      (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
    have hnotInt : ∀ K ∈ ctx.Ks, ¬ (cB ⟨i, 0⟩ ∈ K ∧ cB ⟨i, l.succ⟩ ∈ K) := by
      intro K hK hboth
      rcases hboth with ⟨h0, hlK⟩
      by_cases hEq : K = w.K_star
      · exact hnotK (hEq ▸ hlK)
      · exact Finset.disjoint_left.mp (ctx.hdisj.forall hK w.hK hEq) h0 hc0K
    have hH : ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
      unfold CaseIICtx.H deleteVertsEdges
      exact ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hG, hnotInt⟩,
        fun h => hnotX ⟨0, h⟩, fun h => hnotX ⟨l.succ, h⟩⟩
    by_cases hZ : cB ⟨i, 0⟩ ∈ Z ∨ cB ⟨i, l.succ⟩ ∈ Z
    · rcases hZ with h0 | hlZ
      · exfalso
        have hS : cB ⟨i, 0⟩ ∈ S_R := Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h0, hc0K⟩)
        exact hnotR ⟨hG, Or.inr (Or.inr ⟨hH, Or.inl hS⟩)⟩
      · by_cases hS : cB ⟨i, l.succ⟩ ∈ S_R
        · exact absurd ⟨hG, Or.inr (Or.inr ⟨hH, Or.inr hS⟩)⟩ hnotR
        · exact Finset.mem_sdiff.mpr ⟨hlZ, hS⟩
    · push Not at hZ
      exact absurd ⟨hG, Or.inr (Or.inl ⟨hH, hZ.1, hZ.2⟩)⟩ hnotR
  have hBv_le_Zi : ∀ i ∈ J_K, B_v i ⊆ Z_i i := fun i hi x hx => by
    have h1 := hBv_sub_ZSR i hi hx
    rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l.succ, Finset.mem_univ _, rfl⟩, h1⟩
  have hZi_pos : ∀ i ∈ J_ZB, 1 ≤ (Z_i i).card := fun i hi => by
    have hpos : 0 < w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
    let l0 : Fin w.b[i] := ⟨0, hpos⟩
    rcases (hJZB_H i hi l0).2 with h0 | hl
    · exact Finset.card_pos.mpr ⟨cB ⟨i, 0⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, h0⟩⟩
    · exact Finset.card_pos.mpr ⟨cB ⟨i, l0.succ⟩,
        Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l0.succ, Finset.mem_univ _, rfl⟩, hl⟩⟩
  have hZi_disj : (J_rem : Set (Fin w.b.length)).PairwiseDisjoint Z_i := by
    intro i₁ _ i₂ _ hne
    change Disjoint (Z_i i₁) (Z_i i₂)
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx1).1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx2).1 with ⟨l₂, _, heq⟩
    exact hne (congrArg Sigma.fst (cB.injective heq)).symm
  have hZi_tot : (∑ i ∈ J_K, (B_v i).card) + J_ZB.card ≤ (Z \ S_R).card := by
    have h1 : (∑ i ∈ J_K, (B_v i).card) ≤ ∑ i ∈ J_K, (Z_i i).card :=
      Finset.sum_le_sum (fun i hi => Finset.card_le_card (hBv_le_Zi i hi))
    have h2 : J_ZB.card ≤ ∑ i ∈ J_ZB, (Z_i i).card := by
      calc J_ZB.card = ∑ _i ∈ J_ZB, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ i ∈ J_ZB, (Z_i i).card := Finset.sum_le_sum hZi_pos
    have h3 : (∑ i ∈ J_K, (Z_i i).card) + (∑ i ∈ J_ZB, (Z_i i).card) = ∑ i ∈ J_rem, (Z_i i).card := by
      rw [add_comm]
      exact Finset.sum_sdiff (Finset.filter_subset (fun i => cB ⟨i, 0⟩ ∈ w.K_star) J_rem)
    have h4 : ∑ i ∈ J_rem, (Z_i i).card ≤ (Z \ S_R).card := by
      rw [← Finset.card_biUnion hZi_disj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
    omega
  have hVK_disj : (J_K : Set (Fin w.b.length)).PairwiseDisjoint V_K := by
    intro i₁ _ i₂ _ hne
    change Disjoint (V_K i₁) (V_K i₂)
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx1).1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx2).1 with ⟨l₂, _, heq⟩
    exact hne (congrArg Sigma.fst (cB.injective heq)).symm
  have hVK_sum : ∑ i ∈ J_K, (V_K i).card ≤ w.K_star.card := by
    rw [← Finset.card_biUnion hVK_disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hJK_sum_eq : ∑ i ∈ J_K, (w.b[i] + 1) = 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) := by
    have hper : ∀ i : Fin w.b.length, w.b[i] + 1 = 2 + (w.b[i] - 1) := fun i => by
      have hpos : 1 ≤ w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
      omega
    calc ∑ i ∈ J_K, (w.b[i] + 1) = ∑ i ∈ J_K, (2 + (w.b[i] - 1)) := Finset.sum_congr rfl (fun i _ => hper i)
      _ = (∑ _i ∈ J_K, 2) + ∑ i ∈ J_K, (w.b[i] - 1) := Finset.sum_add_distrib
      _ = 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hJK_tot : 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) ≤ w.K_star.card + ∑ i ∈ J_K, (B_v i).card := by
    have hsum_le : ∑ i ∈ J_K, (w.b[i] + 1) ≤ (∑ i ∈ J_K, (V_K i).card) + ∑ i ∈ J_K, (B_v i).card := by
      calc ∑ i ∈ J_K, (w.b[i] + 1)
          ≤ ∑ i ∈ J_K, ((V_K i).card + (B_v i).card) := Finset.sum_le_sum hper_JK
        _ = (∑ i ∈ J_K, (V_K i).card) + ∑ i ∈ J_K, (B_v i).card := Finset.sum_add_distrib
    omega
  have hKcard := w.hK_card
  have hsdiff : (Z \ S_R).card + S_R.card = Z.card := Finset.card_sdiff_add_card_eq_card hSR_sub
  clear hJZB_H hJZB_layer hBv_sub_ZSR hBv_le_Zi hZi_pos hZi_disj hVK_disj hper_JK hH₀_deg hhit_le_z hnoRed
  omega
lemma fitBdry_Z_card_tight_noBstar {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (ht_gt : w.w_star + 1 ≤ w.b'.length) (hx2 : 1 ≤ countGe w.a' 2)
    (hb_lt : w.b_star < 2 * countGe w.a' 2)
    (Z : Finset (Fin ctx.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hZ_ge2 : ∀ u ∈ Z, 2 ≤ ctx.H.degree u)
    (hhit_le_z : ∀ (b : List ℕ) (G : SimpleGraph (Fin ctx.N)) (cB : (starForestL b).Copy G)
      (J : Finset (Fin b.length)),
      (∀ i ∈ J, ∀ l : Fin b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
      (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ b[i])).card ≤ z h)
    (T_sub : Finset ℕ) (hT_sub : T_sub ⊆ Finset.Icc 2 ctx.D) :
    2 * (w.b'.length - w.w_star + countGe w.a' 2 - 1) +
      (∑ h ∈ T_sub, (countGe w.b' h - z h)) ≤
      2 * Z.card + 1 := by
  have hZK_le : (Z ∩ w.K_star).card ≤ countGe w.a' 2 - 1 := by
    have h1 : 2 * (Z ∩ w.K_star).card ≤ ∑ u ∈ Z ∩ w.K_star, ctx.H.degree u := by
      calc 2 * (Z ∩ w.K_star).card = ∑ _u ∈ Z ∩ w.K_star, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ Z ∩ w.K_star, ctx.H.degree u := Finset.sum_le_sum (fun u hu => hZ_ge2 u (Finset.mem_inter.mp hu).1)
    have h2 : ∑ u ∈ Z ∩ w.K_star, ctx.H.degree u ≤ ∑ u ∈ Z ∩ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree u :=
      Finset.sum_le_sum (fun u _ => SimpleGraph.degree_le_of_le (deleteVertsEdges_le _ _))
    have h3 : ∑ u ∈ Z ∩ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree u ≤
        ∑ u ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree u :=
      Finset.sum_le_sum_of_subset Finset.inter_subset_right
    have := w.hbstar_deg; omega
  exact fitBdry_Z_card_tight_of_ZK_le w ht_gt hx2 Z z hH₀_deg hZK_le hhit_le_z T_sub hT_sub
set_option maxHeartbeats 600000 in
lemma fitBdry_Z_card_tight_unified {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (ht_gt : w.w_star + 1 ≤ w.b'.length) (hx2 : 1 ≤ countGe w.a' 2)
    (Z : Finset (Fin ctx.N)) (z : ℕ → ℕ)
    (hH₀_deg : ∀ v : Fin ctx.N, (deleteVertsEdges ctx.H Z).degree v ≤ 1)
    (hZ_ge2 : ∀ u ∈ Z, 2 ≤ ctx.H.degree u)
    (hhit_le_z : ∀ (b : List ℕ) (G : SimpleGraph (Fin ctx.N)) (cB : (starForestL b).Copy G)
      (J : Finset (Fin b.length)),
      (∀ i ∈ J, ∀ l : Fin b[i], ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩)) →
      (∀ i ∈ J, ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ Z) →
      ∀ h ∈ Finset.Icc 2 ctx.D, (J.filter (fun i => h ≤ b[i])).card ≤ z h)
    (T_sub : Finset ℕ) (hT_sub : T_sub ⊆ Finset.Icc 2 ctx.D) :
    2 * (w.b'.length - w.w_star + countGe w.a' 2 - 1) +
      (∑ h ∈ T_sub, (countGe w.b' h - z h)) ≤
      2 * Z.card + 1 + (w.b_star - 2 * (countGe w.a' 2 - 1)) := by
  by_cases hZK_le : (Z ∩ w.K_star).card ≤ countGe w.a' 2 - 1
  · exact le_trans (fitBdry_Z_card_tight_of_ZK_le w ht_gt hx2 Z z hH₀_deg hZK_le hhit_le_z T_sub hT_sub)
      (Nat.le_add_right ..)
  set H₀ := deleteVertsEdges ctx.H Z
  obtain ⟨S_R, hSR_sub_ZK, hSR_card⟩ :=
    Finset.exists_subset_card_eq (by omega : countGe w.a' 2 - 1 ≤ (Z ∩ w.K_star).card)
  have hSR_sub_Z : S_R ⊆ Z := Finset.Subset.trans hSR_sub_ZK Finset.inter_subset_left
  have hSR_sub_K : S_R ⊆ w.K_star := Finset.Subset.trans hSR_sub_ZK Finset.inter_subset_right
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun u v => ctx.G.Adj u v ∧
      ((∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K) ∨ H₀.Adj u v ∨ (ctx.H.Adj u v ∧ (u ∈ S_R ∨ v ∈ S_R)))
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, by
      rcases h2 with ⟨K, hK, hu, hv⟩ | hH0 | ⟨hH, hS⟩
      · exact Or.inl ⟨K, hK, hv, hu⟩
      · exact Or.inr (Or.inl hH0.symm)
      · exact Or.inr (Or.inr ⟨hH.symm, hS.symm⟩)⟩⟩
    loopless := ⟨fun _ h => ctx.G.loopless.irrefl _ h.1⟩
  }
  have hR_le : R ≤ ctx.G := fun _ _ h => h.1
  have hnoRed : ¬ Nonempty ((starForestL w.a).Copy R) := by
    rintro ⟨cR⟩
    let J_kill := Finset.univ.filter (fun i : Fin w.a.length => ∃ l : Fin (w.a[i] + 1), cR ⟨i, l⟩ ∈ S_R)
    let subK : SimpleGraph (Fin ctx.N) := {
      Adj := fun u v => u ≠ v ∧ ∃ K ∈ w.Ks₁, u ∈ K ∧ v ∈ K
      symm := ⟨fun _ _ ⟨hne, K, hK, hu, hv⟩ => ⟨hne.symm, K, hK, hv, hu⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩
    }
    let J_K := Finset.univ.filter (fun i : Fin w.a.length =>
      ∃ l : Fin w.a[i], subK.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩))
    have hJkill_le : J_kill.card ≤ S_R.card := stars_touching_le_card cR S_R
    have hJK_le : J_K.card ≤ w.W₁ := by
      dsimp only [J_K, TrappedWitness.W₁]
      convert star_absorb_le_half_sum (R_K := subK) cR (fun _ _ h => h.2)
    have hsub : Finset.univ.filter (fun i : Fin w.a.length => 2 ≤ w.a[i]) ⊆ J_K ∪ J_kill := by
      intro i hi
      by_contra hn
      have hge2 : 2 ≤ w.a[i] := (Finset.mem_filter.mp hi).2
      have hnotK : i ∉ J_K := fun h => hn (Finset.mem_union_left _ h)
      have hnotS : i ∉ J_kill := fun h => hn (Finset.mem_union_right _ h)
      let l0 : Fin w.a[i] := ⟨0, by omega⟩
      let l1 : Fin w.a[i] := ⟨1, by omega⟩
      have hH0_of : ∀ l : Fin w.a[i], H₀.Adj (cR ⟨i, 0⟩) (cR ⟨i, l.succ⟩) := fun l => by
        have hadj := cR.toHom.map_rel
          (starForest_adj_center_leaf (s := w.a.length) (n := fun r => w.a[r]) i l)
        rcases hadj.2 with ⟨K, hK, h0, hl⟩ | hH0 | ⟨_, hS⟩
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, hadj.1.ne, K, hK, h0, hl⟩) hnotK
        · exact hH0
        · rcases hS with h0 | hl
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩) hnotS
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hl⟩) hnotS
      have hsub_n : ({cR ⟨i, l0.succ⟩, cR ⟨i, l1.succ⟩} : Finset (Fin ctx.N)) ⊆
          H₀.neighborFinset (cR ⟨i, 0⟩) := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (SimpleGraph.mem_neighborFinset ..).mpr (hH0_of l0)
        · rw [Finset.mem_singleton.mp hx']; exact (SimpleGraph.mem_neighborFinset ..).mpr (hH0_of l1)
      have hne01 : cR ⟨i, l0.succ⟩ ≠ cR ⟨i, l1.succ⟩ := fun heq => by
        have h1 := eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2
        exact absurd (Fin.ext_iff.mp h1) (by simp [l0, l1])
      have hc2 := Finset.card_le_card hsub_n
      rw [Finset.card_pair hne01, SimpleGraph.card_neighborFinset_eq_degree] at hc2
      have := hH₀_deg (cR ⟨i, 0⟩); omega
    have hcg_le : countGe w.a 2 ≤ w.W₁ + S_R.card := by
      rw [countGe_eq_card_fin]
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le ..) (by omega))
    have hdrop : countGe w.a' 2 = countGe w.a 2 - w.W₁ := ns_countGe_drop_antitone w.ha.2.2 w.W₁ 2
    omega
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
  have hJrem_ge : w.b'.length ≤ J_rem.card := by
    have hsub : Finset.univ ⊆ J_rem ∪ (J_X ∪ J_K2) := fun i _ => by
      by_cases h : i ∈ J_X ∪ J_K2
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
    have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
    have hcu := Finset.card_union_le J_X J_K2
    rw [Finset.card_univ, Fintype.card_fin] at hc
    dsimp only [TrappedWitness.b', TrappedWitness.W₂] at hJK2 ⊢
    rw [List.length_drop]; omega
  set J_K := J_rem.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star)
  set J_ZB := J_rem \ J_K
  have hJrem_split : J_K.card + J_ZB.card = J_rem.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i => cB ⟨i, 0⟩ ∈ w.K_star) J_rem)
    change J_ZB.card + J_K.card = J_rem.card at h1; omega
  have hJZB_H : ∀ i ∈ J_ZB, ∀ l : Fin w.b[i],
      ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) ∧ (cB ⟨i, 0⟩ ∈ Z \ S_R ∨ cB ⟨i, l.succ⟩ ∈ Z \ S_R) := by
    intro i hi l
    rcases Finset.mem_sdiff.mp hi with ⟨hi_rem, hnotK⟩
    have h0_notK : cB ⟨i, 0⟩ ∉ w.K_star := fun h => hnotK (Finset.mem_filter.mpr ⟨hi_rem, h⟩)
    have hnX : i ∉ J_X := fun h => (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_left _ h)
    have hnK2 : i ∉ J_K2 := fun h => (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_right _ h)
    have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
    have hG : ctx.G.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := hadj.1
    have hnotR : ¬ R.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := hadj.2
    have h0X : cB ⟨i, 0⟩ ∉ ctx.X := fun h => hnX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩)
    have hlX : cB ⟨i, l.succ⟩ ∉ ctx.X := fun h => hnX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)
    have hH : ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
      refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hG, ?_⟩, h0X, hlX⟩
      intro K hKm ⟨h0K, hlK⟩
      by_cases hKe : K = w.K_star
      · subst hKe; exact h0_notK h0K
      · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star :=
          Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
        by_cases h1 : K ∈ w.Ks₁
        · exact hnotR ⟨hG, Or.inl ⟨K, h1, h0K, hlK⟩⟩
        · exact hnK2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, l, h0K, hlK⟩)
    refine ⟨hH, ?_⟩
    by_cases hZ : cB ⟨i, 0⟩ ∈ Z ∨ cB ⟨i, l.succ⟩ ∈ Z
    · rcases hZ with h0Z | hlZ
      · left; exact Finset.mem_sdiff.mpr ⟨h0Z, fun hS => hnotR ⟨hG, Or.inr (Or.inr ⟨hH, Or.inl hS⟩)⟩⟩
      · right; exact Finset.mem_sdiff.mpr ⟨hlZ, fun hS => hnotR ⟨hG, Or.inr (Or.inr ⟨hH, Or.inr hS⟩)⟩⟩
    · push Not at hZ
      exact absurd ⟨hG, Or.inr (Or.inl ⟨hH, hZ.1, hZ.2⟩)⟩ hnotR
  have hJZB_card : J_ZB.card ≤ (Z \ S_R).card := by
    refine le_trans (Finset.card_le_card (fun i hi => ?_)) (stars_touching_le_card cB (Z \ S_R))
    have hpos : 0 < w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
    let l0 : Fin w.b[i] := ⟨0, hpos⟩
    rcases (hJZB_H i hi l0).2 with h0 | hl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hl⟩
  have hJZB_layer : ∀ h ∈ Finset.Icc 2 ctx.D, (J_ZB.filter (fun i => h ≤ w.b[i])).card ≤ z h := fun h hh => by
    refine hhit_le_z w.b (ctx.G \ R) cB J_ZB (fun i hi l => (hJZB_H i hi l).1) (fun i hi => ?_) h hh
    have hpos : 0 < w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
    let l0 : Fin w.b[i] := ⟨0, hpos⟩
    rcases (hJZB_H i hi l0).2 with h0 | hl
    · exact ⟨0, (Finset.mem_sdiff.mp h0).1⟩
    · exact ⟨l0.succ, (Finset.mem_sdiff.mp hl).1⟩
  have hlayer_sum : ∑ h ∈ T_sub, (countGe w.b' h - z h) ≤ ∑ i ∈ J_K, (w.b[i] - 1) := by
    have hper_h : ∀ h ∈ T_sub, countGe w.b' h - z h ≤ (J_K.filter (fun i => h ≤ w.b[i])).card := fun h hh => by
      have hdrop : countGe w.b' h = countGe w.b h - (w.W₂ + ctx.X.card) :=
        ns_countGe_drop_antitone w.hb.2.2 (w.W₂ + ctx.X.card) h
      have hsub : Finset.univ.filter (fun i : Fin w.b.length => h ≤ w.b[i]) ⊆
          (J_K.filter (fun i => h ≤ w.b[i])) ∪ (J_ZB.filter (fun i => h ≤ w.b[i])) ∪ (J_X ∪ J_K2) := by
        intro i hi; have hge : h ≤ w.b[i] := (Finset.mem_filter.mp hi).2
        by_cases h1 : i ∈ J_X ∪ J_K2
        · exact Finset.mem_union_right _ h1
        · have hi_rem : i ∈ J_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩
          by_cases h2 : i ∈ J_K
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h2, hge⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hi_rem, h2⟩, hge⟩))
      have hc := le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le ..)
        (Nat.add_le_add (Finset.card_union_le ..) (Finset.card_union_le ..)))
      have hzb := hJZB_layer h (hT_sub hh)
      rw [← countGe_eq_card_fin] at hc; omega
    calc ∑ h ∈ T_sub, (countGe w.b' h - z h)
        ≤ ∑ h ∈ T_sub, (J_K.filter (fun i => h ≤ w.b[i])).card := Finset.sum_le_sum hper_h
      _ ≤ ∑ h ∈ Finset.Icc 2 ctx.D, (J_K.filter (fun i => h ≤ w.b[i])).card :=
          Finset.sum_le_sum_of_subset hT_sub
      _ = ∑ i ∈ J_K, ((Finset.Icc 2 ctx.D).filter (fun h => h ≤ w.b[i])).card := by
          simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      _ ≤ ∑ i ∈ J_K, (w.b[i] - 1) := Finset.sum_le_sum (fun i _ => by
          have hsub : (Finset.Icc 2 ctx.D).filter (fun h => h ≤ w.b[i]) ⊆ Finset.Icc 2 w.b[i] :=
            fun h hh => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1).1,
              (Finset.mem_filter.mp hh).2⟩
          exact le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Icc]; omega))
  let V_K : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩)) ∩ w.K_star
  let B_v : Fin w.b.length → Finset (Fin ctx.N) := fun i =>
    ((Finset.univ : Finset (Fin w.b[i])).filter (fun l => cB ⟨i, l.succ⟩ ∉ w.K_star)).image (fun l => cB ⟨i, l.succ⟩)
  have hper_JK : ∀ i ∈ J_K, w.b[i] + 1 ≤ (V_K i).card + (B_v i).card := fun i hi => by
    have hinj : Function.Injective (fun l : Fin (w.b[i] + 1) => cB ⟨i, l⟩) := fun l1 l2 h => by
      have := eq_of_heq (Sigma.ext_iff.mp (cB.injective h)).2; exact this
    have h0K : cB ⟨i, 0⟩ ∈ w.K_star := (Finset.mem_filter.mp hi).2
    have hsub : (Finset.univ : Finset (Fin (w.b[i] + 1))).image (fun l => cB ⟨i, l⟩) ⊆ V_K i ∪ B_v i := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
      by_cases hxK : cB ⟨i, l⟩ ∈ w.K_star
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩, hxK⟩)
      · refine Finset.mem_union_right _ ?_
        cases l using Fin.cases with
        | zero => exact absurd h0K hxK
        | succ l' => exact Finset.mem_image.mpr ⟨l', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxK⟩, rfl⟩
    have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ..)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hc; exact hc
  have hBv_le_deg : ∀ i ∈ J_K, (B_v i).card ≤
      if cB ⟨i, 0⟩ ∈ w.K_star \ S_R then (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) else 0 := fun i hi => by
    have hi_rem : i ∈ J_rem := (Finset.mem_filter.mp hi).1
    have h0K : cB ⟨i, 0⟩ ∈ w.K_star := (Finset.mem_filter.mp hi).2
    have hnX : i ∉ J_X := fun h => (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_left _ h)
    have hnK2 : i ∉ J_K2 := fun h => (Finset.mem_sdiff.mp hi_rem).2 (Finset.mem_union_right _ h)
    have h0X : cB ⟨i, 0⟩ ∉ ctx.X := fun h => hnX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h⟩)
    by_cases h0S : cB ⟨i, 0⟩ ∈ S_R
    · have h0_not : cB ⟨i, 0⟩ ∉ w.K_star \ S_R := fun h => (Finset.mem_sdiff.mp h).2 h0S
      rw [if_neg h0_not]
      have hempty : B_v i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx; rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
        have hnotK : cB ⟨i, l.succ⟩ ∉ w.K_star := (Finset.mem_filter.mp hl).2
        have hlX : cB ⟨i, l.succ⟩ ∉ ctx.X := fun h => hnX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, h⟩)
        have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
        have hH : ctx.H.Adj (cB ⟨i, 0⟩) (cB ⟨i, l.succ⟩) := by
          refine ⟨(delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hadj.1, ?_⟩, h0X, hlX⟩
          intro K hKm ⟨h0K', hlK'⟩
          by_cases hKe : K = w.K_star
          · subst hKe; exact hnotK hlK'
          · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star :=
              Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
            by_cases h1 : K ∈ w.Ks₁
            · exact hadj.2 ⟨hadj.1, Or.inl ⟨K, h1, h0K', hlK'⟩⟩
            · exact hnK2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, l, h0K', hlK'⟩)
        exact hadj.2 ⟨hadj.1, Or.inr (Or.inr ⟨hH, Or.inl h0S⟩)⟩
      rw [hempty]; exact le_rfl
    · rw [if_pos (Finset.mem_sdiff.mpr ⟨h0K, h0S⟩)]
      have hsub : B_v i ⊆ (delIntEdgesList ctx.G ctx.Ks).neighborFinset (cB ⟨i, 0⟩) := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
        have hnotK : cB ⟨i, l.succ⟩ ∉ w.K_star := (Finset.mem_filter.mp hl).2
        have hadj := cB.toHom.map_rel (starForest_adj_center_leaf (s := w.b.length) (n := fun r => w.b[r]) i l)
        refine (SimpleGraph.mem_neighborFinset ..).mpr ((delIntEdgesList_adj_iff ctx.G ctx.Ks _ _).mpr ⟨hadj.1, ?_⟩)
        intro K hKm ⟨h0K', hlK'⟩
        by_cases hKe : K = w.K_star
        · subst hKe; exact hnotK hlK'
        · have hKer : K ∈ ctx.Ks.toFinset.erase w.K_star :=
            Finset.mem_erase.mpr ⟨hKe, List.mem_toFinset.mpr hKm⟩
          by_cases h1 : K ∈ w.Ks₁
          · exact hadj.2 ⟨hadj.1, Or.inl ⟨K, h1, h0K', hlK'⟩⟩
          · exact hnK2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, Finset.mem_sdiff.mpr ⟨hKer, h1⟩, l, h0K', hlK'⟩)
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_le_card hsub
  have hBv_sum : ∑ i ∈ J_K, (B_v i).card ≤ w.b_star - 2 * (countGe w.a' 2 - 1) := by
    let J_K' := J_K.filter (fun i => cB ⟨i, 0⟩ ∈ w.K_star \ S_R)
    have h1 : ∑ i ∈ J_K, (B_v i).card ≤ ∑ i ∈ J_K', (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) := by
      calc ∑ i ∈ J_K, (B_v i).card
          ≤ ∑ i ∈ J_K, (if cB ⟨i, 0⟩ ∈ w.K_star \ S_R then (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) else 0) :=
            Finset.sum_le_sum hBv_le_deg
        _ = ∑ i ∈ J_K', (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) :=
            (Finset.sum_filter (s := J_K) (p := fun i => cB ⟨i, 0⟩ ∈ w.K_star \ S_R)
              (f := fun i => (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩))).symm
    have hinj : Set.InjOn (fun i : Fin w.b.length => cB ⟨i, 0⟩) J_K' := fun i₁ _ i₂ _ h =>
      congrArg Sigma.fst (cB.injective h)
    have hsub_img : J_K'.image (fun i => cB ⟨i, 0⟩) ⊆ w.K_star \ S_R := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    have h2 : ∑ i ∈ J_K', (delIntEdgesList ctx.G ctx.Ks).degree (cB ⟨i, 0⟩) ≤
        ∑ u ∈ w.K_star \ S_R, (delIntEdgesList ctx.G ctx.Ks).degree u := by
      rw [← Finset.sum_image (f := fun u => (delIntEdgesList ctx.G ctx.Ks).degree u) hinj]
      exact Finset.sum_le_sum_of_subset hsub_img
    have hSR_deg : 2 * S_R.card ≤ ∑ u ∈ S_R, (delIntEdgesList ctx.G ctx.Ks).degree u := by
      calc 2 * S_R.card = ∑ _u ∈ S_R, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ S_R, ctx.H.degree u := Finset.sum_le_sum (fun u hu => hZ_ge2 u (hSR_sub_Z hu))
        _ ≤ ∑ u ∈ S_R, (delIntEdgesList ctx.G ctx.Ks).degree u :=
            Finset.sum_le_sum (fun u _ => SimpleGraph.degree_le_of_le (deleteVertsEdges_le _ _))
    have hsplit : (∑ u ∈ S_R, (delIntEdgesList ctx.G ctx.Ks).degree u) +
        (∑ u ∈ w.K_star \ S_R, (delIntEdgesList ctx.G ctx.Ks).degree u) =
        ∑ u ∈ w.K_star, (delIntEdgesList ctx.G ctx.Ks).degree u := by
      rw [add_comm]; exact Finset.sum_sdiff hSR_sub_K
    have htot := w.hbstar_deg
    omega
  have hVK_disj : (J_K : Set (Fin w.b.length)).PairwiseDisjoint V_K := by
    intro i₁ _ i₂ _ hne
    change Disjoint (V_K i₁) (V_K i₂)
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx1).1 with ⟨l₁, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hx2).1 with ⟨l₂, _, heq⟩
    exact hne (congrArg Sigma.fst (cB.injective heq)).symm
  have hVK_sum : ∑ i ∈ J_K, (V_K i).card ≤ w.K_star.card := by
    rw [← Finset.card_biUnion hVK_disj]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.inter_subset_right))
  have hJK_sum_eq : ∑ i ∈ J_K, (w.b[i] + 1) = 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) := by
    have hper : ∀ i : Fin w.b.length, w.b[i] + 1 = 2 + (w.b[i] - 1) := fun i => by
      have hpos : 1 ≤ w.b[i] := w.hb.2.1 w.b[i] (List.getElem_mem _)
      omega
    calc ∑ i ∈ J_K, (w.b[i] + 1) = ∑ i ∈ J_K, (2 + (w.b[i] - 1)) := Finset.sum_congr rfl (fun i _ => hper i)
      _ = (∑ _i ∈ J_K, 2) + ∑ i ∈ J_K, (w.b[i] - 1) := Finset.sum_add_distrib
      _ = 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hJK_tot : 2 * J_K.card + ∑ i ∈ J_K, (w.b[i] - 1) ≤ w.K_star.card + ∑ i ∈ J_K, (B_v i).card := by
    have hsum_le : ∑ i ∈ J_K, (w.b[i] + 1) ≤ (∑ i ∈ J_K, (V_K i).card) + ∑ i ∈ J_K, (B_v i).card := by
      calc ∑ i ∈ J_K, (w.b[i] + 1)
          ≤ ∑ i ∈ J_K, ((V_K i).card + (B_v i).card) := Finset.sum_le_sum hper_JK
        _ = (∑ i ∈ J_K, (V_K i).card) + ∑ i ∈ J_K, (B_v i).card := Finset.sum_add_distrib
    omega
  have hKcard := w.hK_card
  have hsdiff : (Z \ S_R).card + S_R.card = Z.card := Finset.card_sdiff_add_card_eq_card hSR_sub_Z
  clear hJZB_H hJZB_layer hBv_le_deg hVK_disj hper_JK hH₀_deg hZ_ge2 hhit_le_z hnoRed
  omega
end Erdos561
end Mod155
section Mod156
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma fitBdry_f1_le_Z_H0 (ctx : CaseIICtx) (Z : Finset (Fin ctx.N)) :
    layerW ctx.F 1 ≤ ctx.Δ + Z.card + (deleteVertsEdges ctx.H Z).edgeSet.ncard := by
  have hW1_le : layerW ctx.F 1 ≤ ctx.Δ + layerW ctx.F' 1 := ctx.h1_untrapped
  have h1 := layerW_shiftFam_drop_card_le (k := ctx.k) ctx.hn ctx.hm ctx.hS' le_rfl Z.card
  have hH₀_arr : ArrowsFam (deleteVertsEdges ctx.H Z)
      (shiftFam ctx.n ctx.m (ctx.d + ctx.Δ + Z.card)
        (finsetAdd ctx.S' (Finset.range (Z.card + 1))) ctx.k) :=
    arrowsFam_shiftFam_deleteVertsEdges ctx.hn ctx.hm ctx.hS' ctx.hH_arr Z
  have hS₀ : ∀ x ∈ finsetAdd ctx.S' (Finset.range (Z.card + 1)), x ≤ ctx.d + ctx.Δ + Z.card := by
    intro x hx; rcases mem_finsetAdd_iff.mp hx with ⟨u, hu, v, hv, rfl⟩
    have := ctx.hS' u hu; have := Finset.mem_range.mp hv; omega
  have hL₀ : targetLFam (shiftFam ctx.n ctx.m (ctx.d + ctx.Δ + Z.card)
      (finsetAdd ctx.S' (Finset.range (Z.card + 1))) ctx.k) < ctx.L_bound :=
    lt_of_le_of_lt (targetLFam_shiftFam_full_shift_le ctx.hn ctx.hm ctx.hS' Z.card) ctx.hF'_lt
  have hIH₀ := le_trans (sum_layerW_Icc_le_targetLFam
    (isValidFam_shiftFam ctx.hn ctx.hm _ _ ctx.k) 1) (ctx.hIH le_rfl ctx.hn ctx.hm hS₀ hH₀_arr hL₀)
  have h11 : Finset.Icc 1 1 = {1} := by decide
  rw [h11, Finset.sum_singleton] at hIH₀
  change layerW ctx.F' 1 ≤ _ at h1
  omega
lemma arrows_starForest_v1_le_tauAB {N : ℕ} {H : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows H (starForestL a) (starForestL b))
    {h : ℕ} (hh : 2 ≤ h) (ha_pos : 1 ≤ countGe a h) (hb_pos : 1 ≤ b.length) :
    countGe a h + b.length - 1 ≤ tauAB H (h - 1) 0 := by
  by_contra hlt; push Not at hlt
  obtain ⟨S, hS_col, hS_card⟩ := exists_min_tauAB H (h - 1) 0
  have hS_lt : S.card < countGe a h + b.length - 1 := by omega
  obtain ⟨S_B, hSB_sub, hSB_card⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_right (b.length - 1) S.card)
  let B : SimpleGraph (Fin N) := {
    Adj := fun u v => H.Adj u v ∧ (u ∈ S_B ∨ v ∈ S_B)
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
    loopless := ⟨fun _ h => H.loopless.irrefl _ h.1⟩
  }
  have hB_le : B ≤ H := fun _ _ h => h.1
  have hnoB : ¬ Nonempty ((starForestL b).Copy B) := by
    rintro ⟨cB⟩
    have hall : Finset.univ ⊆ Finset.univ.filter (fun i : Fin b.length =>
        ∃ l : Fin (b[i] + 1), cB ⟨i, l⟩ ∈ S_B) := by
      intro i _
      have hpos : 0 < b[i] := hb.2.1 b[i] (List.getElem_mem _)
      let l0 : Fin b[i] := ⟨0, hpos⟩
      have hadj := (cB.toHom.map_rel
        (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l0)).2
      rcases hadj with h0 | hl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, h0⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l0.succ, hl⟩
    have hle := le_trans (Finset.card_le_card hall) (stars_touching_le_card cB S_B)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨cR⟩ := (hArr (H \ B) (fun _ _ h => h.1)).resolve_right (by
    rintro ⟨cB⟩; exact hnoB ⟨{
      toHom := {
        toFun := cB.toHom
        map_rel' := fun hadj => by
          have ⟨hH, hnot⟩ := cB.toHom.map_rel hadj
          by_contra hnotB; exact hnot ⟨hH, hnotB⟩
      }
      injective' := cB.injective
    }⟩)
  have hdeg_del : ∀ v : Fin N, (deleteVertsEdges H S).degree v ≤ h - 1 := by
    rcases hS_col with ⟨R₀, hR₀_le, hR₀_deg, hB₀_deg⟩
    intro v
    have hle_eq : deleteVertsEdges H S ≤ R₀ := fun u w huw => by
      by_contra hnotR
      have hB0 : (deleteVertsEdges H S \ R₀).Adj u w := ⟨huw, hnotR⟩
      have hdeg0 := hB₀_deg u
      have hmem : w ∈ (deleteVertsEdges H S \ R₀).neighborFinset u := (mem_neighborFinset ..).mpr hB0
      have hpos : 1 ≤ (deleteVertsEdges H S \ R₀).degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, hmem⟩
      omega
    exact le_trans (SimpleGraph.degree_le_of_le hle_eq) (hR₀_deg v)
  have hsub : Finset.univ.filter (fun i : Fin a.length => h ≤ a[i]) ⊆
      Finset.univ.filter (fun i : Fin a.length => ∃ l : Fin (a[i] + 1), cR ⟨i, l⟩ ∈ S \ S_B) := by
    intro i hi
    have hge : h ≤ a[i] := (Finset.mem_filter.mp hi).2
    by_contra hnot
    have hnot_del : ∀ l : Fin (a[i] + 1), cR ⟨i, l⟩ ∉ S := by
      intro l hlS
      by_cases hSB : cR ⟨i, l⟩ ∈ S_B
      · have hpos : 0 < a[i] := ha.2.1 a[i] (List.getElem_mem _)
        cases l using Fin.cases with
        | zero =>
          let l0 : Fin a[i] := ⟨0, hpos⟩
          have ⟨hH, hnotB⟩ := cR.toHom.map_rel
            (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l0)
          exact hnotB ⟨hH, Or.inl hSB⟩
        | succ l' =>
          have ⟨hH, hnotB⟩ := cR.toHom.map_rel
            (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l')
          exact hnotB ⟨hH, Or.inr hSB⟩
      · exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, Finset.mem_sdiff.mpr ⟨hlS, hSB⟩⟩)
    have hsub_n : (Finset.univ : Finset (Fin a[i])).image (fun l => cR ⟨i, l.succ⟩) ⊆
        (deleteVertsEdges H S).neighborFinset (cR ⟨i, 0⟩) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨l, _, rfl⟩
      have hH := (cR.toHom.map_rel
        (starForest_adj_center_leaf (s := a.length) (n := fun r => a[r]) i l)).1
      exact (mem_neighborFinset ..).mpr ⟨hH, hnot_del 0, hnot_del l.succ⟩
    have hinj : Function.Injective (fun l : Fin a[i] => cR ⟨i, l.succ⟩) :=
      fun _ _ heq => Fin.succ_injective _ (eq_of_heq (Sigma.ext_iff.mp (cR.injective heq)).2)
    have hc := Finset.card_le_card hsub_n
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
    have := hdeg_del (cR ⟨i, 0⟩)
    omega
  have hle := le_trans (Finset.card_le_card hsub) (stars_touching_le_card cR (S \ S_B))
  rw [← countGe_eq_card_fin] at hle
  have hsdiff : (S \ S_B).card + S_B.card = S.card := Finset.card_sdiff_add_card_eq_card hSB_sub
  omega
lemma fitBdry_nonZO_uv_with_source {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h₀ : ℕ}
    (w : TrappedWitness ctx h₀)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    {h : ℕ} (hh : h ∈ Finset.Icc 2 ctx.D) (hnotZO : ¬ IsZOCovered ctx h) :
    ∃ U V : ℕ, 1 ≤ U ∧ 2 ≤ V ∧ U + V = h + 1 ∧
      layerW ctx.F h + w.w_star ≤ ctx.Δ + (countGe w.a' U + countGe w.b' V - 1) ∧
      layerW ctx.F h+ctx.d+1 ≤ countGe ctx.n U+countGe ctx.m V ∧
      ∃ t ∈ ctx.S, t < countGe ctx.n U ∧ ctx.d-t < countGe ctx.m V := by
  have hh2 := (Finset.mem_Icc.mp hh).1
  have hWh_gt : ctx.Δ < layerW ctx.F h := by
    by_contra hle; push Not at hle
    exact hnotZO ⟨0, h - 1, by omega, Or.inl rfl, by omega⟩
  obtain ⟨_, x₀, hx₀S, c₀, hc₀, ha₀_eq, hb₀_eq⟩ := mem_shiftFam_iff.mp w.hmem
  dsimp only at ha₀_eq hb₀_eq
  have hc₀0 : c₀ = 0 := by omega
  subst hc₀0
  have ha_eq : w.a = ctx.n.drop x₀ := by
    rw [ha₀_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
  have hb_eq : w.b = ctx.m.drop (ctx.d - x₀) := by
    rw [hb₀_eq, hk0, Nat.sub_zero]
    exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))
  have hx₀d := ctx.hS x₀ hx₀S
  have ha'U : ∀ U, countGe w.a' U = countGe ctx.n U - x₀ - w.W₁ := fun U => by
    dsimp only [TrappedWitness.a']
    rw [ha_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2 (x₀ + w.W₁) U]; omega
  have hb'V : ∀ V, countGe w.b' V = countGe ctx.m V - (ctx.d - x₀) - (w.W₂ + ctx.X.card) := fun V => by
    dsimp only [TrappedWitness.b']
    rw [hb_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₀ + (w.W₂ + ctx.X.card)) V]
    omega
  have hsumΔ := w.hsumΔ
  by_cases hhT : h ∈ ctx.T
  · let w_h := ctx.witness_of_mem_T hhT
    have hv_ne1 : w_h.v ≠ 1 := hnoRedFB h hhT hnotZO w_h
    have hv2 : 2 ≤ w_h.v := by have := w_h.hv1; omega
    have hu1 : 1 ≤ w_h.u := w_h.hu1
    have huv : w_h.u + w_h.v = h + 1 := by have := w_h.huv; omega
    obtain ⟨_, x₁, hx₁S, c₁, hc₁, ha₁_eq, hb₁_eq⟩ := mem_shiftFam_iff.mp w_h.hmem
    dsimp only at ha₁_eq hb₁_eq
    have hc₁0 : c₁ = 0 := by omega
    subst hc₁0
    have ha1_eq : w_h.a = ctx.n.drop x₁ := by
      rw [ha₁_eq]; exact dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))
    have hb1_eq : w_h.b = ctx.m.drop (ctx.d - x₁) := by
      rw [hb₁_eq, hk0, Nat.sub_zero]
      exact dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))
    have hx₁d := ctx.hS x₁ hx₁S
    have hWh_eq := w_h.hWh_sub_Δ.1
    have hxh : w_h.x_u = countGe ctx.n w_h.u - x₁ - w_h.W₁ := by
      dsimp only [TrappedWitness.x_u, TrappedWitness.a']
      rw [ha1_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2 (x₁ + w_h.W₁) w_h.u]; omega
    have hyh : w_h.y_v = countGe ctx.m w_h.v - (ctx.d - x₁) - (w_h.W₂ + ctx.X.card) := by
      dsimp only [TrappedWitness.y_v, TrappedWitness.b']
      rw [hb1_eq, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d - x₁ + (w_h.W₂ + ctx.X.card)) w_h.v]
      omega
    have hsumΔ_h := w_h.hsumΔ
    have hAn := ha'U w_h.u
    have hBm := hb'V w_h.v
    have hxu1 : 1 ≤ w_h.x_u := by
      have := w_h.hxu_lo
      dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁] at this ⊢; omega
    have hyv1 : 1 ≤ w_h.y_v := by
      have := w_h.hyv_lo
      dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] at this ⊢; omega
    dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ hsumΔ_h hAn hBm hxh hyh hWh_eq hxu1 hyv1 ⊢
    exact ⟨w_h.u, w_h.v, hu1, hv2, huv, by omega, by omega,x₁,hx₁S,by omega,by omega⟩
  · have huntrap : layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h := by
      by_contra hlt; push Not at hlt
      exact hhT (mem_trappedLayers_iff.mpr ⟨hh, hlt⟩)
    have hpos' : 1 ≤ layerW ctx.F' h := by omega
    obtain ⟨z', hz'S', U, V, hU1, hV1, hUV, hAn', hBm', hEq'⟩ :=
      layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS' (by omega) hpos'
    have hz'd := ctx.hS' z' hz'S'
    have hV2 : 2 ≤ V := by
      by_contra hlt; have hV1_eq : V = 1 := by omega
      have hU_eq : U = h := by omega
      rw [hU_eq] at hAn' hEq'
      rw [hV1_eq] at hBm' hEq'
      let a' := ctx.n.drop z'
      let b' := ctx.m.drop (ctx.d + ctx.Δ - z')
      have ha'_cg : countGe a' h = countGe ctx.n h - z' := ns_countGe_drop_antitone ctx.hn.2.2 z' h
      have hb'_cg : countGe b' 1 = countGe ctx.m 1 - (ctx.d + ctx.Δ - z') :=
        ns_countGe_drop_antitone ctx.hm.2.2 (ctx.d + ctx.Δ - z') 1
      have ha'_ne : a' ≠ [] := by
        intro hnil; have h0 : countGe a' h = 0 := by rw [hnil]; simp [countGe]
        omega
      have hb'_ne : b' ≠ [] := by
        intro hnil; have h0 : countGe b' 1 = 0 := by rw [hnil]; simp [countGe]
        omega
      have hmem' : (a', b') ∈ ctx.F' := by
        unfold CaseIICtx.F'
        rw [mem_shiftFam_iff]
        exact ⟨⟨ha'_ne, hb'_ne⟩, z', hz'S', 0, Nat.zero_le _,
          (dropSeqIter_zero (fun y hy => ctx.hn.2.1 y (List.mem_of_mem_drop hy))).symm,
          by rw [hk0, Nat.sub_zero]; exact (dropSeqIter_zero (fun y hy => ctx.hm.2.1 y (List.mem_of_mem_drop hy))).symm⟩
      have hval' := ctx.hF'_val _ hmem'
      have hArr' := ctx.hH_arr _ hmem'
      rw [countGe_one_eq_length hval'.2] at hb'_cg
      have htau := arrows_starForest_v1_le_tauAB hval'.1 hval'.2 hArr' hh2
        (by dsimp only; rw [ha'_cg]; omega) (by dsimp only; rw [hb'_cg]; omega)
      dsimp only at htau
      rw [ha'_cg, hb'_cg] at htau
      change layerW ctx.F' h = countGe ctx.n h + countGe ctx.m 1 - (ctx.d + ctx.Δ) - 1 at hEq'
      exact hnotZO ⟨h - 1, 0, by omega, Or.inr (Or.inl rfl), by omega⟩
    have hAn := ha'U U
    have hBm := hb'V V
    change layerW ctx.F' h = countGe ctx.n U + countGe ctx.m V - (ctx.d + ctx.Δ) - 1 at hEq'
    dsimp only [TrappedWitness.w_star, TrappedWitness.W₁, TrappedWitness.W₂] at hsumΔ hAn hBm ⊢
    obtain ⟨t,ht,u,hu,eq⟩ := mem_finsetAdd_iff.mp hz'S'
    have le : u ≤ ctx.Δ := achievableSet_le_delta ctx.hnd hu
    have td := ctx.hS t ht
    exact ⟨U, V, hU1, hV2, by omega, by omega, by omega, t,ht,by omega,by omega⟩
lemma fitBdry_nonZO_uv_with_original_width {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h₀ : ℕ}
    (w : TrappedWitness ctx h₀)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    {h : ℕ} (hh : h ∈ Finset.Icc 2 ctx.D) (hnotZO : ¬ IsZOCovered ctx h) :
    ∃ U V : ℕ, 1 ≤ U ∧ 2 ≤ V ∧ U + V = h + 1 ∧
      layerW ctx.F h + w.w_star ≤ ctx.Δ + (countGe w.a' U + countGe w.b' V - 1) ∧
      layerW ctx.F h+ctx.d+1 ≤ countGe ctx.n U+countGe ctx.m V := by
  obtain ⟨U,V,hu,hv,eq,bound,raw,_⟩ := fitBdry_nonZO_uv_with_source hk0 w hnoRedFB hh hnotZO
  exact ⟨U,V,hu,hv,eq,bound,raw⟩
lemma fitBdry_nonZO_uv_of_noRedFB {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h₀ : ℕ}
    (w : TrappedWitness ctx h₀)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    {h : ℕ} (hh : h ∈ Finset.Icc 2 ctx.D) (hnotZO : ¬ IsZOCovered ctx h) :
    ∃ U V : ℕ, 1 ≤ U ∧ 2 ≤ V ∧ U + V = h + 1 ∧
      layerW ctx.F h + w.w_star ≤ ctx.Δ + (countGe w.a' U + countGe w.b' V - 1) := by
  obtain ⟨U,V,hu,hv,eq,bound,_⟩ := fitBdry_nonZO_uv_with_original_width hk0 w hnoRedFB hh hnotZO
  exact ⟨U,V,hu,hv,eq,bound⟩
lemma fitBdry_t_gt_w_y2_small_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hu1 : w.u = 1)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hnotZO₀ : ¬ IsZOCovered ctx h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (ht_gt : w.w_star + 1 ≤ w.b'.length)
    {h₁ : ℕ} (hh₁ : h₁ ∈ Finset.Icc 2 ctx.D) (hnotZO₁ : ¬ IsZOCovered ctx h₁)
    (hgt₁ : ctx.Δ + (countGe w.b' h₁ - (w.w_star + 1 - w.a'.length)) < layerW ctx.F h₁)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    (hy2_small : 3 * countGe w.b' 2 ≤ 2 * w.w_star + 4)
    (hno_V3_ZO : ∀ V ∈ Finset.Icc 3 ctx.D, IsZOCovered ctx V → V + 1 ∈ Finset.Icc 3 ctx.D →
      ¬ IsZOCovered ctx (V + 1) →
      layerW ctx.F (V + 1) ≤ ctx.Δ + (countGe w.b' (V + 1) - (w.w_star + 1 - w.a'.length))) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hk0 : ctx.k = 0 := htop.hk0
  have hKcard := w.hK_card
  have hEa_lt_c := fitBdry_Ea_lt_c w hu1 hfitA hnotZO₀
  have hs_le : w.a'.length ≤ w.w_star := by omega
  have hsEa_le : w.a'.length + excessSum w.a' ≤ w.w_star := by omega
  have hx2_Ea : countGe w.a' 2 ≤ excessSum w.a' := by
    simpa using mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
  have hx2_s : countGe w.a' 2 ≤ w.a'.length := by
    rw [← countGe_one_eq_length w.ha']; exact countGe_antitone_nat w.a' (by decide)
  have h2x2_le : 2 * countGe w.a' 2 ≤ w.w_star := by omega
  have hx3_3 : 3 * countGe w.a' 3 ≤ w.w_star := by
    have h23 : countGe w.a' 2 + countGe w.a' 3 ≤ excessSum w.a' := by
      have hseq_le := caseII_seq_le_D ctx w.hmem
      have ha'_le : ∀ z ∈ w.a', z ≤ ctx.D := fun z hz => hseq_le.1 z (List.mem_of_mem_drop hz)
      have hSa : ∑ k ∈ Finset.Icc 1 ctx.D, countGe w.a' k = w.a'.length + excessSum w.a' := by
        rw [sum_Icc_countGe_eq_sum w.ha' (by omega) ha'_le, list_sum_eq_len_add_excessSum w.ha']
      have hsub : ({1, 2, 3} : Finset ℕ) ⊆ Finset.Icc 1 ctx.D := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hle := Finset.sum_le_sum_of_subset hsub (f := fun k => countGe w.a' k)
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        countGe_one_eq_length w.ha'] at hle
      omega
    have hx32 : countGe w.a' 3 ≤ countGe w.a' 2 := countGe_antitone_nat w.a' (by decide)
    omega
  obtain ⟨U₁, V₁, hU₁1, hV₁2, hUV₁, hle₁⟩ := fitBdry_nonZO_uv_of_noRedFB hk0 w hnoRedFB hh₁ hnotZO₁
  have hU₁_ge2 : 2 ≤ U₁ := by
    by_contra hlt; have hU1 : U₁ = 1 := by omega
    have hV1 : V₁ = h₁ := by omega
    rw [hU1, hV1, countGe_one_eq_length w.ha'] at hle₁; omega
  have hWh₁_gt : ctx.Δ < layerW ctx.F h₁ := by
    by_contra hle; push Not at hle
    exact hnotZO₁ ⟨0, h₁ - 1, by have := (Finset.mem_Icc.mp hh₁).1; omega, Or.inl rfl, by omega⟩
  have hx2_y2_ge : w.w_star + 2 ≤ countGe w.a' 2 + countGe w.b' 2 := by
    have h1 : countGe w.a' U₁ ≤ countGe w.a' 2 := countGe_antitone_nat w.a' hU₁_ge2
    have h2 : countGe w.b' V₁ ≤ countGe w.b' 2 := countGe_antitone_nat w.b' hV₁2
    omega
  have hx2_ge2 : 2 ≤ countGe w.a' 2 := by omega
  have hb_lt_2x2 : w.b_star < 2 * countGe w.a' 2 := by
    have hb3 := htop.hbdry3 w.K_star w.hK
    have hge := (ctx.hcomp w.K_star w.hK).hge
    change 3 * w.b_star ≤ ctx.D - 1 at hb3
    omega
  have hsy2_lt : w.a'.length + countGe w.b' 2 < countGe w.a' 2 + w.b'.length := by omega
  have hf2_le : layerW ctx.F 2 + w.w_star ≤ ctx.Δ + (countGe w.a' 2 + w.b'.length - 1) := by
    by_cases hpos2 : 1 ≤ layerW ctx.F 2
    · obtain ⟨U2, V2, hU2, hV2, hUV2, hle2⟩ := fitBdry_k0_UV_le w hk0 (by decide : 1 ≤ 2) hpos2
      have hcases : (U2 = 1 ∧ V2 = 2) ∨ (U2 = 2 ∧ V2 = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [countGe_one_eq_length w.ha'] at hle2; omega
      · rw [countGe_one_eq_length w.hb'] at hle2; exact hle2
    · omega
  have h2_ZO : IsZOCovered ctx 2 := by
    have hnotfitB : w.K_star.card < excessSum w.b' + 2 * w.b'.length := by omega
    have hu43 := u43_m_obstruction_right w.ha w.hb w.hArr w.hK w.hKs₁ (by decide : 2 ≤ 2)
      (by omega : 1 ≤ countGe w.a' 2) hnotfitB
    change countGe w.a' 2 + w.b'.length ≤ starPackCap w.b' w.K_star.card + 1 + tauAB ctx.H 1 0 at hu43
    rw [hKcard] at hu43
    have hcap := starPackCap_le_half w.hb' w.w_star
    exact ⟨1, 0, rfl, Or.inr (Or.inl rfl), by omega⟩
  have hh₀_ge3 : 3 ≤ h₀ := by
    have hh₀2 := w.hh_bounds.1
    by_contra hlt; have hEq : h₀ = 2 := by omega
    exact hnotZO₀ (hEq ▸ h2_ZO)
  have hsy3_ge : w.w_star + 2 ≤ w.a'.length + countGe w.b' 3 := by
    have hv_eq : w.v = h₀ := by have := w.huv; omega
    have hx_len : w.x_u = w.a'.length := by
      dsimp only [TrappedWitness.x_u]; rw [hu1, countGe_one_eq_length w.ha']
    have hy_eq : w.y_v = countGe w.b' h₀ := by dsimp only [TrappedWitness.y_v]; rw [hv_eq]
    have hWh₀ := w.hWh_sub_Δ.1
    have hWh₀_gt : ctx.Δ < layerW ctx.F h₀ := by
      by_contra hle; push Not at hle
      exact hnotZO₀ ⟨0, h₀ - 1, by omega, Or.inl rfl, by omega⟩
    have hy_ant : countGe w.b' h₀ ≤ countGe w.b' 3 := countGe_antitone_nat w.b' hh₀_ge3
    omega
  obtain ⟨Z, z, hH₀_deg, hZ_ge2, hz2_eq, _, he_peel, htau_le_z, hhit_le_z⟩ :=
    peel_deg_gt_1_layers_z2 (by omega : 2 ≤ ctx.D) ctx.H ctx.hdegH
  have hf1_le := fitBdry_f1_le_Z_H0 ctx Z
  have hZ_tight := fitBdry_Z_card_tight_noBstar w ht_gt (by omega) hb_lt_2x2 Z z
    hH₀_deg hZ_ge2 hhit_le_z (Finset.Icc 3 ctx.D)
    (fun h hh => Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
  let f : ℕ → ℕ := fun h => layerW ctx.F h - ctx.Δ
  have hnonZO_dich : ∀ h ∈ Finset.Icc 3 ctx.D, ¬ IsZOCovered ctx h →
      f h ≤ w.a'.length + countGe w.b' h - 1 - w.w_star ∨
      f h ≤ countGe w.a' 2 + countGe w.b' (h - 1) - 1 - w.w_star := by
    intro h hh hnotZO
    have hh2 : h ∈ Finset.Icc 2 ctx.D :=
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩
    obtain ⟨U, V, hU1, hV2, hUV, hle⟩ := fitBdry_nonZO_uv_of_noRedFB hk0 w hnoRedFB hh2 hnotZO
    have hf_pos : 1 ≤ f h := by
      by_contra h0; dsimp only [f] at h0
      exact hnotZO ⟨0, h - 1, by have := (Finset.mem_Icc.mp hh).1; omega, Or.inl rfl, by omega⟩
    by_cases hU_eq1 : U = 1
    · left; have hV_eq : V = h := by omega
      rw [hU_eq1, hV_eq, countGe_one_eq_length w.ha'] at hle
      dsimp only [f]; omega
    · by_cases hU_eq2 : U = 2
      · right; have hV_eq : V = h - 1 := by omega
        rw [hU_eq2, hV_eq] at hle
        dsimp only [f]; omega
      · exfalso
        have hU3 : 3 ≤ U := by omega
        have hxU_le : countGe w.a' U ≤ countGe w.a' 3 := countGe_antitone_nat w.a' hU3
        have hyV_le : countGe w.b' V ≤ countGe w.b' 2 := countGe_antitone_nat w.b' hV2
        dsimp only [f] at hf_pos; omega
  let isShift : ℕ → Prop := fun h =>
    h ∈ Finset.Icc 4 ctx.D ∧ ¬ IsZOCovered ctx h ∧
      ¬ (f h ≤ w.a'.length + countGe w.b' h - 1 - w.w_star)
  let own : ℕ → ℕ := fun V => if isShift V then 0 else 2 * f V
  let nxt : ℕ → ℕ := fun V => if isShift (V + 1) then 2 * f (V + 1) else 0
  have hsum_shift : ∑ h ∈ Finset.Icc 3 ctx.D, 2 * f h =
      ∑ V ∈ Finset.Icc 3 ctx.D, (own V + nxt V) := by
    have hsplit : ∑ V ∈ Finset.Icc 3 ctx.D, (own V + nxt V) =
        (∑ V ∈ Finset.Icc 3 ctx.D, own V) + ∑ V ∈ Finset.Icc 3 ctx.D, nxt V := Finset.sum_add_distrib
    rw [hsplit]
    have hnxt_eq : ∑ V ∈ Finset.Icc 3 ctx.D, nxt V =
        ∑ h ∈ Finset.Icc 3 ctx.D, (if isShift h then 2 * f h else 0) := by
      have hD_not : ¬ isShift (ctx.D + 1) := fun h => by have := (Finset.mem_Icc.mp h.1).2; omega
      have h3_not : ¬ isShift 3 := fun h => by have := (Finset.mem_Icc.mp h.1).1; omega
      have hI1 : Finset.Icc 3 ctx.D = insert ctx.D (Finset.Icc 3 (ctx.D - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hI2 : Finset.Icc 3 ctx.D = insert 3 (Finset.Icc 4 ctx.D) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      conv_lhs => rw [hI1, Finset.sum_insert (by simp; omega)]
      simp only [nxt, if_neg hD_not, zero_add]
      conv_rhs => rw [hI2, Finset.sum_insert (by simp)]
      simp only [if_neg h3_not, zero_add]
      refine Finset.sum_bij (fun V _ => V + 1) ?_ ?_ ?_ ?_
      · intro V hV; simp only [Finset.mem_Icc] at hV ⊢; omega
      · intro _ _ _ _ h; omega
      · intro h hh
        have hh' := Finset.mem_Icc.mp hh
        exact ⟨h - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro V _; rfl
    rw [hnxt_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    dsimp only [own]; split_ifs <;> omega
  have hper_V : ∀ V ∈ Finset.Icc 3 ctx.D,
      own V + nxt V ≤ 2 * z V + (countGe w.b' V - z V) := by
    intro V hV
    have hV3 := (Finset.mem_Icc.mp hV).1
    have hVD := (Finset.mem_Icc.mp hV).2
    have hyV_le2 : countGe w.b' V ≤ countGe w.b' 2 := countGe_antitone_nat w.b' (by omega)
    by_cases hsh1 : isShift (V + 1)
    · have hV1_I3 : V + 1 ∈ Finset.Icc 3 ctx.D :=
        Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hsh1.1).2⟩
      have hfV1 : f (V + 1) ≤ countGe w.a' 2 + countGe w.b' V - 1 - w.w_star := by
        have hd := (hnonZO_dich (V + 1) hV1_I3 hsh1.2.1).resolve_left hsh1.2.2
        simpa using hd
      have hV_notZO : ¬ IsZOCovered ctx V := by
        intro hZO
        have hle := hno_V3_ZO V hV hZO hV1_I3 hsh1.2.1
        apply hsh1.2.2; dsimp only [f]; omega
      have hnxt_eq : nxt V = 2 * f (V + 1) := if_pos hsh1
      by_cases hshV : isShift V
      · have hown_eq : own V = 0 := if_pos hshV
        rw [hown_eq, hnxt_eq]; omega
      · have hown_eq : own V = 2 * f V := if_neg hshV
        rw [hown_eq, hnxt_eq]
        by_cases hss : f V ≤ w.a'.length + countGe w.b' V - 1 - w.w_star
        · omega
        · have hmulti := (hnonZO_dich V hV hV_notZO).resolve_left hss
          have hV_eq3 : V = 3 := by
            by_contra hne
            exact hshV ⟨Finset.mem_Icc.mpr ⟨by omega, hVD⟩, hV_notZO, hss⟩
          subst hV_eq3
          change f 3 ≤ countGe w.a' 2 + countGe w.b' 2 - 1 - w.w_star at hmulti
          omega
    · have hnxt_eq : nxt V = 0 := if_neg hsh1
      rw [hnxt_eq, add_zero]
      by_cases hshV : isShift V
      · rw [show own V = 0 from if_pos hshV]; exact Nat.zero_le _
      · rw [show own V = 2 * f V from if_neg hshV]
        by_cases hZO : IsZOCovered ctx V
        · rcases hZO with ⟨α, β, hsum, hzo, hle⟩
          have htz := htau_le_z V (Finset.mem_Icc.mpr ⟨by omega, hVD⟩) α β hsum hzo
          dsimp only [f]; omega
        · by_cases hss : f V ≤ w.a'.length + countGe w.b' V - 1 - w.w_star
          · have hU := fitBdry_U_bound w hfitA (by omega : 2 ≤ V)
            have htz := htau_le_z V (Finset.mem_Icc.mpr ⟨by omega, hVD⟩) 0 (V - 1) (by omega) (Or.inl rfl)
            omega
          · have hmulti := (hnonZO_dich V hV hZO).resolve_left hss
            have hV3_eq : V = 3 := by
              by_contra hne
              exact hshV ⟨Finset.mem_Icc.mpr ⟨by omega, hVD⟩, hZO, hss⟩
            subst hV3_eq
            change f 3 ≤ countGe w.a' 2 + countGe w.b' 2 - 1 - w.w_star at hmulti
            omega
  have hsum3_le : ∑ h ∈ Finset.Icc 3 ctx.D, 2 * f h ≤
      2 * (∑ h ∈ Finset.Icc 3 ctx.D, z h) + ∑ h ∈ Finset.Icc 3 ctx.D, (countGe w.b' h - z h) := by
    rw [hsum_shift]
    calc ∑ V ∈ Finset.Icc 3 ctx.D, (own V + nxt V)
        ≤ ∑ V ∈ Finset.Icc 3 ctx.D, (2 * z V + (countGe w.b' V - z V)) := Finset.sum_le_sum hper_V
      _ = (∑ V ∈ Finset.Icc 3 ctx.D, 2 * z V) + ∑ V ∈ Finset.Icc 3 ctx.D, (countGe w.b' V - z V) :=
            Finset.sum_add_distrib
      _ = 2 * (∑ V ∈ Finset.Icc 3 ctx.D, z V) + ∑ V ∈ Finset.Icc 3 ctx.D, (countGe w.b' V - z V) := by
            rw [Finset.mul_sum]
  have hz_split : ∑ h ∈ Finset.Icc 2 ctx.D, z h = z 2 + ∑ h ∈ Finset.Icc 3 ctx.D, z h := by
    have h1 : Finset.Icc 2 ctx.D = insert 2 (Finset.Icc 3 ctx.D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
  have hf_split : ∑ h ∈ Finset.Icc 1 ctx.D, 2 * f h =
      2 * f 1 + 2 * f 2 + ∑ h ∈ Finset.Icc 3 ctx.D, 2 * f h := by
    have h1 : Finset.Icc 1 ctx.D = insert 1 (insert 2 (Finset.Icc 3 ctx.D)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; ring
  have hf1_f : f 1 ≤ Z.card + (deleteVertsEdges ctx.H Z).edgeSet.ncard := by dsimp only [f]; omega
  have hf2_f : f 2 ≤ w.b'.length - w.w_star + countGe w.a' 2 - 1 := by dsimp only [f]; omega
  have h2sum_f : 2 * ∑ h ∈ Finset.Icc 1 ctx.D, f h ≤ 2 * ctx.H.edgeSet.ncard + 1 := by
    rw [Finset.mul_sum, hf_split]
    omega
  have hW_le : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤
      ctx.D * ctx.Δ + ∑ h ∈ Finset.Icc 1 ctx.D, f h := by
    calc ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 1 ctx.D, (ctx.Δ + f h) :=
            Finset.sum_le_sum (fun h _ => by dsimp only [f]; omega)
      _ = ctx.D * ctx.Δ + ∑ h ∈ Finset.Icc 1 ctx.D, f h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hBonus : ctx.need + 1 ≤ ctx.E_const := by have := ctx.hneed; have := ctx.hKs_pos; omega
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  show (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  omega
end Erdos561
end Mod156
section Mod157
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma fitBdry_q_obstruction_blue_v {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {V : ℕ} (hV2 : 2 ≤ V) (hyV_gt : gap2Q w.w_star w.b_star V < countGe w.b' V) :
    w.a'.length + countGe w.b' V ≤ gap2Q w.w_star w.b_star V + 1 + tauAB ctx.H 0 (V - 1) := by
  have ha'_def : w.a.drop (∑ K ∈ w.Ks₁, K.card / 2) = w.a' := rfl
  have hb'_def : w.b.drop ((∑ K ∈ (ctx.Ks.toFinset.erase w.K_star) \ w.Ks₁, K.card / 2) + ctx.X.card) = w.b' := rfl
  have hs_pos : 1 ≤ w.a'.length := isValidSeq_length_pos w.ha'
  have ha1_pos : 1 ≤ countGe (w.a.drop (∑ K ∈ w.Ks₁, K.card / 2)) 1 := by
    rw [ha'_def, countGe_one_eq_length w.ha']; exact hs_pos
  have hl43 := caseII_lemma43_q_obstruction_symm w.ha w.hb w.hArr w.hK w.hKs₁ (X := ctx.X)
    w.hbstar_deg le_rfl hV2 ha1_pos (by rw [hb'_def]; exact hyV_gt)
  dsimp only at hl43
  rw [ha'_def, hb'_def, countGe_one_eq_length w.ha'] at hl43
  exact hl43
lemma fitBdry_blue_trig_single_slice_ZO {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {V : ℕ} (hV2 : 2 ≤ V) (hyV_gt : gap2Q w.w_star w.b_star V < countGe w.b' V)
    (hss : layerW ctx.F V + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' V - 1)) :
    layerW ctx.F V + (w.w_star - gap2Q w.w_star w.b_star V) ≤ ctx.Δ + tauAB ctx.H 0 (V - 1) ∧
    IsZOCovered ctx V := by
  have hq := fitBdry_q_obstruction_blue_v w hV2 hyV_gt
  have hq_le_w : gap2Q w.w_star w.b_star V ≤ w.w_star := by
    have hb_lt : w.b_star + 1 ≤ w.w_star := fitBdry_bstar_lt_wstar htop w
    have hmul := gap2Q_mul_le w.w_star w.b_star V
    have h3 : 3 * gap2Q w.w_star w.b_star V ≤ (V + 1) * gap2Q w.w_star w.b_star V :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  refine ⟨by omega, ⟨0, V - 1, by omega, Or.inl rfl, by omega⟩⟩
lemma fitBdry_y2_gt_q2_ZO2 {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    (hy2_gt : gap2Q w.w_star w.b_star 2 < countGe w.b' 2) :
    IsZOCovered ctx 2 := by
  by_contra hnotZO2
  have h2I : 2 ∈ Finset.Icc 2 ctx.D := Finset.mem_Icc.mpr ⟨le_rfl, by have := ctx.hD5; omega⟩
  obtain ⟨U, V, hU1, hV2, hUV, hle⟩ := fitBdry_nonZO_uv_of_noRedFB htop.hk0 w hnoRedFB h2I hnotZO2
  have hU_eq : U = 1 := by omega
  have hV_eq : V = 2 := by omega
  rw [hU_eq, hV_eq, countGe_one_eq_length w.ha'] at hle
  exact hnotZO2 (fitBdry_blue_trig_single_slice_ZO htop w le_rfl hy2_gt hle).2
lemma fitBdry_tau_uv_cap_ge {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hs_le : w.a'.length ≤ w.w_star)
    {U V : ℕ} (hU2 : 2 ≤ U) (hV2 : 2 ≤ V) (hxU_pos : 1 ≤ countGe w.a' U) :
    countGe w.b' V ≤
      (2 * w.w_star + 1 - (countGe w.a' U - 1) + (w.b_star - (countGe w.a' U - 1))) / (V + 1) +
      tauAB ctx.H (U - 1) (V - 1) := by
  have hKcard := w.hK_card
  have hxU_s : countGe w.a' U ≤ w.a'.length := by
    rw [← countGe_one_eq_length w.ha']; exact countGe_antitone_nat w.a' (by omega)
  set t₀ := countGe w.a' U - 1
  have ht₀_le : t₀ ≤ w.K_star.card := by dsimp only [t₀]; omega
  set Cap := (2 * w.w_star + 1 - t₀ + (w.b_star - t₀)) / (V + 1)
  by_cases hcy : Cap + 1 ≤ countGe w.b' V
  · have hbcap_le : noTrigBCap w.b_star U V ≤ w.b_star := by
      unfold noTrigBCap; split_ifs <;> omega
    set Cap0 := starPackCapGe w.b' V (w.K_star.card - t₀ + (noTrigBCap w.b_star U V - t₀))
    have hCap0_le : Cap0 ≤ Cap := by
      refine le_trans (starPackCapGe_le_div w.b' V _) ?_
      exact Nat.div_le_div_right (by omega)
    have hl43 := lemma43_split_pack_obstruction_smart_symm w.ha w.hb w.hArr w.hK w.hKs₁
      (X := ctx.X) w.hbstar_deg (by omega : 1 ≤ U) hV2 ht₀_le
      (lt_of_le_of_lt hCap0_le hcy) (by change t₀ < countGe w.a' U; omega)
    change countGe w.a' U + countGe w.b' V ≤ Cap0 + t₀ + 1 + tauAB ctx.H (U - 1) (V - 1) at hl43
    dsimp only [t₀, Cap] at hCap0_le hl43 ⊢; omega
  · dsimp only [t₀, Cap] at hcy ⊢; omega
lemma fitBdry_tau_uv_dominates_ge5 {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hsEa_le : w.a'.length + excessSum w.a' ≤ w.w_star)
    {U V : ℕ} (hU2 : 2 ≤ U) (hV2 : 2 ≤ V) (hUV5 : 5 ≤ U + V)
    (hxU_pos : 1 ≤ countGe w.a' U) :
    countGe w.a' U + countGe w.b' V - 1 - w.w_star ≤ tauAB ctx.H (U - 1) (V - 1) := by
  have hs_le : w.a'.length ≤ w.w_star := by omega
  have hcap := fitBdry_tau_uv_cap_ge w hs_le hU2 hV2 hxU_pos
  have hb3 : 3 * w.b_star ≤ 2 * w.w_star - 1 := by
    have h1 := htop.hbdry3 w.K_star w.hK
    have h2 := (ctx.hcomp w.K_star w.hK).hge
    have h3 := w.hK_card
    dsimp only [TrappedWitness.b_star, TrappedWitness.w_star] at h1 ⊢; omega
  have hUxU : U * countGe w.a' U ≤ w.w_star := by
    have hxU_s : countGe w.a' U ≤ w.a'.length := by
      rw [← countGe_one_eq_length w.ha']; exact countGe_antitone_nat w.a' (by omega)
    have hmul : (U - 1) * countGe w.a' U ≤ excessSum w.a' := mul_countGe_le_excessSum w.ha' hU2
    have h1 : U * countGe w.a' U = (U - 1) * countGe w.a' U + countGe w.a' U := by
      calc U * countGe w.a' U = ((U - 1) + 1) * countGe w.a' U := by rw [Nat.sub_add_cancel (by omega)]
        _ = (U - 1) * countGe w.a' U + countGe w.a' U := by rw [Nat.add_mul, one_mul]
    omega
  set t₀ := countGe w.a' U - 1
  set q := (2 * w.w_star + 1 - t₀ + (w.b_star - t₀)) / (V + 1)
  have hq_mul : (V + 1) * q ≤ 2 * w.w_star + 1 - t₀ + (w.b_star - t₀) := Nat.mul_div_le ..
  have h3x2 : 2 * countGe w.a' U ≤ w.w_star := by
    have : 2 * countGe w.a' U ≤ U * countGe w.a' U := Nat.mul_le_mul_right _ hU2
    omega
  have hq_le : q ≤ w.w_star - t₀ := by
    suffices h : (V + 1) * q ≤ (V + 1) * (w.w_star - t₀) by
      exact Nat.le_of_mul_le_mul_left h (by omega)
    by_cases hV3 : 3 ≤ V
    · have hmul_sub : (V + 1) * (w.w_star - t₀) = (V + 1) * w.w_star - (V + 1) * t₀ :=
        Nat.mul_sub_left_distrib ..
      have ht0_le_w : t₀ ≤ w.w_star := by dsimp only [t₀]; omega
      have h2t0 : 2 * t₀ + 2 ≤ w.w_star := by dsimp only [t₀]; omega
      have hVt0 : (V + 1) * t₀ ≤ (V + 1) * (w.w_star / 2) :=
        Nat.mul_le_mul_left _ (by omega)
      have hV_lin : (V + 1) * (w.w_star - t₀) ≥ 2 * (w.w_star - t₀) + 2 * (w.w_star - t₀) := by
        have h4 : 4 ≤ V + 1 := by omega
        calc 2 * (w.w_star - t₀) + 2 * (w.w_star - t₀) = 4 * (w.w_star - t₀) := by ring
          _ ≤ (V + 1) * (w.w_star - t₀) := Nat.mul_le_mul_right _ h4
      omega
    · have hV_eq : V = 2 := by omega
      have hU3 : 3 ≤ U := by omega
      have h3xU : 3 * countGe w.a' U ≤ w.w_star := by
        have : 3 * countGe w.a' U ≤ U * countGe w.a' U := Nat.mul_le_mul_right _ hU3
        omega
      subst hV_eq
      dsimp only [t₀] at hq_mul ⊢
      omega
  dsimp only [t₀, q] at hcap hq_le
  omega
lemma fitBdry_t_gt_w_bstar_le3_noTrig_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hu1 : w.u = 1)
    (hfitA : excessSum w.a' + 2 * w.a'.length ≤ w.K_star.card)
    (hnotZO₀ : ¬ IsZOCovered ctx h₀)
    (hb_notfit : w.K_star.card < 2 * w.b'.length + excessSum w.b')
    (ht_gt : w.w_star + 1 ≤ w.b'.length)
    {h₁ : ℕ} (hh₁ : h₁ ∈ Finset.Icc 2 ctx.D) (hnotZO₁ : ¬ IsZOCovered ctx h₁)
    (hgt₁ : ctx.Δ + (countGe w.b' h₁ - (w.w_star + 1 - w.a'.length)) < layerW ctx.F h₁)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1)
    (hb3 : w.b_star ≤ 3)
    (hnoBlueTrig : ∀ V ∈ Finset.Icc 2 ctx.D, countGe w.b' V ≤ gap2Q w.w_star w.b_star V) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  have hk0 : ctx.k = 0 := htop.hk0
  have hEa_lt_c := fitBdry_Ea_lt_c w hu1 hfitA hnotZO₀
  have hx2_Ea : countGe w.a' 2 ≤ excessSum w.a' := by
    simpa using mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
  have hx2_s : countGe w.a' 2 ≤ w.a'.length := by
    rw [← countGe_one_eq_length w.ha']; exact countGe_antitone_nat w.a' (by decide)
  have h2x2_le : 2 * countGe w.a' 2 ≤ w.w_star := by omega
  have hy2_small : 3 * countGe w.b' 2 ≤ 2 * w.w_star + 4 := by
    have hq := hnoBlueTrig 2 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hmul := gap2Q_mul_le w.w_star w.b_star 2
    have h3 : 3 * countGe w.b' 2 ≤ 3 * gap2Q w.w_star w.b_star 2 := Nat.mul_le_mul_left 3 hq
    omega
  have hno_V3_ZO : ∀ V ∈ Finset.Icc 3 ctx.D, IsZOCovered ctx V → V + 1 ∈ Finset.Icc 3 ctx.D →
      ¬ IsZOCovered ctx (V + 1) →
      layerW ctx.F (V + 1) ≤ ctx.Δ + (countGe w.b' (V + 1) - (w.w_star + 1 - w.a'.length)) := by
    intro V hV _ hV1 hnotZO_V1
    have hV3 := (Finset.mem_Icc.mp hV).1
    have hVD := (Finset.mem_Icc.mp hV).2
    have hV_I2 : V ∈ Finset.Icc 2 ctx.D := Finset.mem_Icc.mpr ⟨by omega, hVD⟩
    have hV1_I2 : V + 1 ∈ Finset.Icc 2 ctx.D := Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hV1).2⟩
    obtain ⟨U, V', hU1, hV'2, hUV, hle⟩ := fitBdry_nonZO_uv_of_noRedFB hk0 w hnoRedFB hV1_I2 hnotZO_V1
    by_cases hU_eq1 : U = 1
    · have hV'_eq : V' = V + 1 := by omega
      rw [hU_eq1, hV'_eq, countGe_one_eq_length w.ha'] at hle; omega
    · have hU2 : 2 ≤ U := by omega
      have hWh_gt : ctx.Δ < layerW ctx.F (V + 1) := by
        by_contra hleΔ; push Not at hleΔ
        exact hnotZO_V1 ⟨0, V, by omega, Or.inl rfl, by omega⟩
      have hxU_le2 : countGe w.a' U ≤ countGe w.a' 2 := countGe_antitone_nat w.a' hU2
      by_cases hU_eq2 : U = 2
      · have hV'_eq : V' = V := by omega
        have hq := hnoBlueTrig V hV_I2
        have hmul := gap2Q_mul_le w.w_star w.b_star V
        have h4 : 4 * countGe w.b' V ≤ (V + 1) * gap2Q w.w_star w.b_star V :=
          le_trans (Nat.mul_le_mul_right _ (by omega : 4 ≤ V + 1)) (Nat.mul_le_mul_left _ hq)
        rw [hU_eq2, hV'_eq] at hle; omega
      · have hU3 : 3 ≤ U := by omega
        have h3xU : 3 * countGe w.a' U ≤ w.w_star := by
          have hmul : (U - 1) * countGe w.a' U ≤ excessSum w.a' := mul_countGe_le_excessSum w.ha' hU2
          have h2x : 2 * countGe w.a' U ≤ (U - 1) * countGe w.a' U := Nat.mul_le_mul_right _ (by omega)
          have hx_s : countGe w.a' U ≤ w.a'.length := by
            rw [← countGe_one_eq_length w.ha']; exact countGe_antitone_nat w.a' (by omega)
          omega
        have hy_le2 : countGe w.b' V' ≤ countGe w.b' 2 := countGe_antitone_nat w.b' hV'2
        omega
  exact fitBdry_t_gt_w_y2_small_close ctx htop w hu1 hfitA hnotZO₀ hb_notfit ht_gt
    hh₁ hnotZO₁ hgt₁ hnoRedFB hy2_small hno_V3_ZO
end Erdos561
end Mod157
