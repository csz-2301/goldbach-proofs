import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M08
import Conjectures.Erdos.P561.M12
import Conjectures.Erdos.P561.M16
import Conjectures.Erdos.P561.M17
import Conjectures.Erdos.P561.M18
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod100
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma gap2_k0_both_arith_ge14 {D T w z bstar save_D Y : ℤ}
    (hT : 7 ≤ T) (hD1 : 2 * T ≤ D) (_hD2 : D ≤ 2 * T + 1)
    (hb : 3 * bstar ≤ D - 1) (_hb0 : 0 ≤ bstar) (hw : D + 1 ≤ w) (hz : 1 ≤ z)
    (hsz : 1208 * w ≤ 3000 * save_D + 3000 * z + 896 + 605 * bstar)
    (hI1 : Y ≤ 2 * z * (T - 1) + (z + 1) * (D - 2 - T) + bstar)
    (hI2 : (T + 1) * Y ≤ 2 * (z + 1) * (D - 2 - T) + 2 * bstar + (T - 1) * (w + z + 2 + bstar)) :
    Y ≤ D * z + D + save_D := by
  by_contra hgt; push Not at hgt
  have h1 := mul_le_mul_of_nonneg_left hI1 (show (0 : ℤ) ≤ 3000 * (2 * T) by linarith)
  have h2 := mul_le_mul_of_nonneg_left hI2 (show (0 : ℤ) ≤ 3000 by norm_num)
  have h3 := mul_le_mul_of_nonneg_left (show 3000 * D * z + 3000 * D + (1208 * w - 3000 * z - 896 - 605 * bstar) + 3000 ≤ 3000 * Y by linarith)
    (show (0 : ℤ) ≤ 3 * T + 1 by linarith)
  have hdz : (z - 1) * (3000 * (2 * T) * (T + D - 4) + 3000 * (2 * D - T - 5) - (3 * T + 1) * (3000 * D - 3000)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
  have hdw : (w - (D + 1)) * (3000 * (T - 1) - 1208 * (3 * T + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hbase : 3000 * (2 * T) * (2 * (T - 1) + 2 * (D - 2 - T) + bstar) +
      3000 * (4 * (D - 2 - T) + 2 * bstar + (T - 1) * (D + 4 + bstar)) <
      (3 * T + 1) * (3000 * D + 3000 * D + (1208 * (D + 1) - 3000 - 896 - 605 * bstar) + 3000) := by
    nlinarith
  have halg : 3000 * (2 * T) * (2 * z * (T - 1) + (z + 1) * (D - 2 - T) + bstar) +
      3000 * (2 * (z + 1) * (D - 2 - T) + 2 * bstar + (T - 1) * (w + z + 2 + bstar)) -
      (3 * T + 1) * (3000 * D * z + 3000 * D + (1208 * w - 3000 * z - 896 - 605 * bstar) + 3000) =
      (z - 1) * (3000 * (2 * T) * (T + D - 4) + 3000 * (2 * D - T - 5) - (3 * T + 1) * (3000 * D - 3000)) +
      (w - (D + 1)) * (3000 * (T - 1) - 1208 * (3 * T + 1)) +
      (3000 * (2 * T) * (2 * (T - 1) + 2 * (D - 2 - T) + bstar) +
       3000 * (4 * (D - 2 - T) + 2 * bstar + (T - 1) * (D + 4 + bstar)) -
       (3 * T + 1) * (3000 * D + 3000 * D + (1208 * (D + 1) - 3000 - 896 - 605 * bstar) + 3000)) := by ring
  linarith
theorem gap2_k0_both_fit_Ma_max_arith {D w bstar z dom_val save_D Y : ℕ}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w)
    (hb : 3 * bstar ≤ D - 1)
    (hz1 : 1 ≤ z) (hzw : z < w)
    (hdom10 : 10 ≤ D → 1000 * dom_val ≤ 572 * w + 286 + 170 * bstar)
    (hdom14 : 14 ≤ D → 1000 * dom_val ≤ 464 * w + 232 + 135 * bstar)
    (hsave : 10 ≤ D → w - z ≤ dom_val + gap2Q w bstar D + save_D)
    (hI1 : Y ≤ 2 * z * (D / 2 - 1) + (z + 1) * (D - 2 - D / 2) + bstar)
    (hI2 : (D / 2 + 1) * Y ≤ 2 * (z + 1) * (D - 2 - D / 2) + 2 * bstar +
      (D / 2 - 1) * (w + z + 2 + bstar)) :
    Y ≤ D * z + D + save_D := by
  set T := D / 2
  have hT_lo : 2 * T ≤ D := Nat.mul_div_le D 2
  have hT_hi : D ≤ 2 * T + 1 := by omega
  have hT2 : 2 ≤ T := by omega
  by_cases hD9 : D ≤ 9
  · have hcoeff : 2 * (T - 1) + (D - 2 - T) ≤ D := by omega
    have h1 : 2 * z * (T - 1) + (z + 1) * (D - 2 - T) =
        z * (2 * (T - 1) + (D - 2 - T)) + (D - 2 - T) := by ring
    have h2 : z * (2 * (T - 1) + (D - 2 - T)) ≤ z * D := Nat.mul_le_mul_left z hcoeff
    have hconst : (D - 2 - T) + bstar ≤ D := by omega
    nlinarith
  · push Not at hD9
    have hD10 : 10 ≤ D := by omega
    have hsave' := hsave hD10
    have hq_mul : (D + 1) * gap2Q w bstar D ≤ 2 * w + 1 + bstar := by
      unfold gap2Q; rw [mul_comm]; exact Nat.div_mul_le_self (2 * w + 1 + bstar) (D + 1)
    by_cases hD14 : 14 ≤ D
    · have hd14 := hdom14 hD14
      have hq15 : 15 * gap2Q w bstar D ≤ 2 * w + 1 + bstar := by
        have h1 := Nat.mul_le_mul_right (gap2Q w bstar D) (show 15 ≤ D + 1 by omega)
        omega
      have hsave_3000 : 1208 * w ≤ 3000 * save_D + 3000 * z + 896 + 605 * bstar := by
        have h1 : 3000 * (dom_val + gap2Q w bstar D) ≤ 1792 * w + 896 + 605 * bstar := by omega
        omega
      have h1_c : ((D - 2 - T : ℕ) : ℤ) = (D : ℤ) - 2 - T := by omega
      have h2_c : ((T - 1 : ℕ) : ℤ) = (T : ℤ) - 1 := by omega
      have hI1z : (Y : ℤ) ≤ 2 * z * (T - 1) + (z + 1) * (D - 2 - T) + bstar := by
        zify at hI1; rw [h1_c, h2_c] at hI1; exact hI1
      have hI2z : ((T : ℤ) + 1) * Y ≤ 2 * (z + 1) * (D - 2 - T) + 2 * bstar +
          (T - 1) * (w + z + 2 + bstar) := by
        zify at hI2; rw [h1_c, h2_c] at hI2; exact hI2
      have hres := gap2_k0_both_arith_ge14 (D := D) (T := T) (w := w) (z := z) (bstar := bstar)
        (save_D := save_D) (Y := Y) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by exact_mod_cast hsave_3000) hI1z hI2z
      exact_mod_cast hres
    · have hd10 := hdom10 hD10
      have hq11 : 11 * gap2Q w bstar D ≤ 2 * w + 1 + bstar := by
        have h1 := Nat.mul_le_mul_right (gap2Q w bstar D) (show 11 ≤ D + 1 by omega)
        omega
      have hsave_11k : 2708 * w ≤ 11000 * save_D + 11000 * z + 4146 + 2870 * bstar := by
        have h1 : 11000 * (dom_val + gap2Q w bstar D) ≤ 8292 * w + 4146 + 2870 * bstar := by omega
        omega
      interval_cases hDeq : D <;>
        (subst hDeq; dsimp only [T] at hI1 hI2; norm_num at hI1 hI2; omega)
theorem gap2_k0_both_fit_Ma_max_close {N D w a₁ b₁ bstar bonus save_D : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (ha₁ : 3 ≤ a₁) (_hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (ha3 : 3 ≤ a[0]'(isValidSeq_length_pos ha))
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hK_odd : K_star.card = 2 * w + 1)
    (hK_bstar : bdryDef G D K_star = bstar)
    (hK_bdry : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hb_le : ∀ y ∈ b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card), y ≤ b₁)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hnu : min (a.drop (∑ K ∈ Ks₁, K.card / 2)).length
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤
      matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X))
    (hb_fit : excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ K_star.card)
    (hbonus_cg : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (D - 1) ≤ bonus)
    (hsave : 10 ≤ D → (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤
      domNumOn G K_star + gap2Q w bstar D + save_D) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    D * a'.length + (excessSum b' + b'.length) - D - save_D ≤ D * w + H.edgeSet.ncard + bonus := by
  intro W₁ W₂ a' b' H
  change a'.length ≤ w at hs
  change b'.length ≤ w at ht
  change 1 ≤ a'.length at hs_pos
  change 1 ≤ b'.length at ht_pos
  change min a'.length b'.length ≤ matchingNum H at hnu
  change excessSum b' + 2 * b'.length ≤ K_star.card at hb_fit
  change countGe b' (D - 1) ≤ bonus at hbonus_cg
  set z := w - a'.length
  have hK_div : K_star.card / 2 = w := by omega
  have hK_odd_div : K_star.card = 2 * (K_star.card / 2) + 1 := by omega
  have hKs₁_odd : ∀ K ∈ Ks₁, K.card = 2 * (K.card / 2) + 1 := fun K hK1 => by
    have hKm : K ∈ Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁ hK1))
    have := oddDegDComp_card_eq (hcomp K hKm); omega
  have hs_eq : a'.length = w - z := by omega
  have hz_lt : z < w := by omega
  have hnu_e : matchingNum H ≤ H.edgeSet.ncard := by
    obtain ⟨M, hMle, _, hMcard⟩ := hasMatchingOfSize_matchingNum H
    rw [← hMcard, ← M.coe_edgeFinset, ← H.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact Finset.card_le_card (fun e he => by
      rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hMle he)
  by_cases hz0 : z = 0
  · have hsup := (super_isolation_k0_p2z ha hb_val ha3 hArr hdisj hK hK_odd_div hKs₁ hKs₁_odd (X := X)
      (z := 0) hs_pos (by change a'.length = K_star.card / 2 - 0; omega) (by omega)).1
    change excessSum (b'.drop (2 * 0)) + (b'.drop (2 * 0)).length ≤ H.edgeSet.ncard at hsup
    rw [Nat.mul_zero, List.drop_zero] at hsup
    have : D * a'.length = D * w := by rw [show a'.length = w by omega]
    omega
  by_cases hst : a'.length ≤ b'.length
  · have h1 : a'.length ≤ H.edgeSet.ncard := le_trans (by omega) hnu_e
    have hDz : D * a'.length + D * z = D * w := by rw [← Nat.mul_add]; congr 1; omega
    have h5z : 5 * z ≤ D * z := Nat.mul_le_mul_right z hD
    omega
  · have ht_le_nu : b'.length ≤ matchingNum H := by omega
    have hsup := super_isolation_k0_p2z ha hb_val ha3 hArr hdisj hK hK_odd_div hKs₁ hKs₁_odd (X := X)
      (z := z) hs_pos (by change a'.length = K_star.card / 2 - z; omega) (by omega)
    have hmc := maxCut_kstar_combined_bounds (b_max := D - 1) hD ha hb_val hArr hK hK_odd
      (fun v hv => le_of_eq ((hcomp K_star hK).hdeg_G v hv)) hK_bdry hKs₁ (X := X)
      hs_pos hs_eq hz_lt (fun y hy => le_trans (hb_le y hy) (by omega)) hsup.2.2
    have hI1_raw : b'.length + excessSum b' ≤ H.edgeSet.ncard + 2 * z * (D / 2 - 1) +
        (z + 1) * (D - 2 - D / 2) + bonus + bstar := by
      have h1 : matchingNum H + excessSum b' ≤ H.edgeSet.ncard + 2 * z * (D / 2 - 1) +
          (z + 1) * (D - 1 - 1 - D / 2) + countGe b' (D - 1) + bstar := hmc.1
      rw [show D - 1 - 1 = D - 2 by omega] at h1; omega
    have hI2_raw : (D / 2 + 1) * (b'.length + excessSum b') ≤ (D / 2 + 1) * H.edgeSet.ncard +
        2 * (z + 1) * (D - 2 - D / 2) + 2 * bonus + 2 * bstar + (D / 2 - 1) * (w + z + 2 + bstar) := by
      have h2 : (D / 2 + 1) * (matchingNum H + excessSum b') ≤ (D / 2 + 1) * H.edgeSet.ncard +
          2 * (z + 1) * (D - 1 - 1 - D / 2) + 2 * countGe b' (D - 1) + 2 * bstar +
          (D / 2 - 1) * (w + z + 2 + bstar) := hmc.2
      rw [show D - 1 - 1 = D - 2 by omega] at h2
      have hmul : (D / 2 + 1) * (b'.length + excessSum b') ≤ (D / 2 + 1) * (matchingNum H + excessSum b') :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    set Y := (b'.length + excessSum b') - (H.edgeSet.ncard + bonus)
    have hY_I1 : Y ≤ 2 * z * (D / 2 - 1) + (z + 1) * (D - 2 - D / 2) + bstar := by omega
    have hY_I2 : (D / 2 + 1) * Y ≤ 2 * (z + 1) * (D - 2 - D / 2) + 2 * bstar +
        (D / 2 - 1) * (w + z + 2 + bstar) := by
      by_cases hle : b'.length + excessSum b' ≤ H.edgeSet.ncard + bonus
      · have hY0 : Y = 0 := by omega
        rw [hY0, mul_zero]; exact Nat.zero_le _
      · have hadd : Y + (H.edgeSet.ncard + bonus) = b'.length + excessSum b' := by omega
        have hmul_eq : (D / 2 + 1) * Y + (D / 2 + 1) * H.edgeSet.ncard + (D / 2 + 1) * bonus =
            (D / 2 + 1) * (b'.length + excessSum b') := by
          rw [← hadd, Nat.mul_add, Nat.mul_add, add_assoc]
        have h2b : 2 * bonus ≤ (D / 2 + 1) * bonus := Nat.mul_le_mul_right bonus (by omega)
        omega
    have hd10 : 10 ≤ D → 1000 * domNumOn G K_star ≤ 572 * w + 286 + 170 * bstar := fun h10 => by
      have h := (domNumOn_oddDegDComp_bands (hcomp K_star hK) (by rw [hK_bstar]; exact hb)
        (fun h7 => by rw [hK_bstar]; exact hb7 h7)).2.2.2.2.1 h10
      rw [hK_div, hK_bstar] at h; exact h
    have hd14 : 14 ≤ D → 1000 * domNumOn G K_star ≤ 464 * w + 232 + 135 * bstar := fun h14 => by
      have h := (domNumOn_oddDegDComp_bands (hcomp K_star hK) (by rw [hK_bstar]; exact hb)
        (fun h7 => by rw [hK_bstar]; exact hb7 h7)).2.2.2.2.2.2.1 h14
      rw [hK_div, hK_bstar] at h; exact h
    have hY_le := gap2_k0_both_fit_Ma_max_arith (save_D := save_D) hD hw hb (by omega) hz_lt
      hd10 hd14 (fun h10 => by have := hsave h10; change a'.length ≤ _ at this; omega)
      hY_I1 hY_I2
    have hDz : D * a'.length + D * z = D * w := by rw [← Nat.mul_add]; congr 1; omega
    omega
end Erdos561
end Mod100
section Mod101
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma card_le_matchingNum_of_disj_edges {N : ℕ} {H : SimpleGraph (Fin N)}
    {ι : Type*} [DecidableEq ι] (J : Finset ι) (u v : ι → Fin N)
    (hH : ∀ j ∈ J, H.Adj (u j) (v j))
    (hu_inj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, u j₁ = u j₂ → j₁ = j₂)
    (hv_inj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, v j₁ = v j₂ → j₁ = j₂)
    (huv_disj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, u j₁ ≠ v j₂) :
    J.card ≤ matchingNum H := by
  let M : SimpleGraph (Fin N) :=
    { Adj := fun x y => ∃ j ∈ J, (x = u j ∧ y = v j) ∨ (x = v j ∧ y = u j)
      symm := ⟨fun _ _ ⟨j, hj, h⟩ => ⟨j, hj, h.elim (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩)⟩⟩
      loopless := ⟨fun _ ⟨j, hj, h⟩ => by
        rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
        · exact huv_disj j hj j hj h2
        · exact huv_disj j hj j hj h2.symm⟩ }
  have hMle : M ≤ H := fun _ _ ⟨j, hj, h⟩ => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hH j hj; exact (hH j hj).symm
  have hMdeg : ∀ x : Fin N, M.degree x ≤ 1 := fun x => by
    rw [← M.card_neighborFinset_eq_degree, Finset.card_le_one]
    intro a ha b hb
    obtain ⟨j₁, hj₁, h1⟩ := (mem_neighborFinset ..).mp ha
    obtain ⟨j₂, hj₂, h2⟩ := (mem_neighborFinset ..).mp hb
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨hEq, rfl⟩ | ⟨hEq, rfl⟩
    · rw [hu_inj j₁ hj₁ j₂ hj₂ hEq]
    · exact absurd hEq (huv_disj j₁ hj₁ j₂ hj₂)
    · exact absurd hEq.symm (huv_disj j₂ hj₂ j₁ hj₁)
    · rw [hv_inj j₁ hj₁ j₂ hj₂ hEq]
  have hMcard : M.edgeSet.ncard = J.card := by
    rw [← M.coe_edgeFinset, Set.ncard_coe_finset]
    have hEq_set : M.edgeFinset = J.attach.image (fun j => s(u j.1, v j.1)) := by
      ext e
      refine Sym2.ind (fun x y => ?_) e
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨j, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact ⟨j, hj, rfl⟩
        · exact ⟨j, hj, Sym2.eq_swap⟩
      · rintro ⟨j, hj, hEq⟩
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨j, hj, Or.inr ⟨rfl, rfl⟩⟩
    have hinj : Function.Injective (fun j : {j // j ∈ J} => s(u j.1, v j.1)) := fun j₁ j₂ hEq => by
      rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, _⟩
      · exact Subtype.ext (hu_inj j₁.1 j₁.2 j₂.1 j₂.2 h0)
      · exact absurd h0 (huv_disj j₁.1 j₁.2 j₂.1 j₂.2)
    rw [hEq_set, Finset.card_image_of_injective _ hinj, Finset.card_attach]
  exact le_matchingNum_of_hasMatchingOfSize ⟨M, hMle, fun x => by convert hMdeg x, hMcard⟩
private lemma no_copy_starForest_in_Ks1_Ax {N r : ℕ} {R : SimpleGraph (Fin N)}
    {ax : List ℕ} (hax : IsValidSeq ax)
    {Ks₁ : Finset (Finset (Fin N))} {Ax : Finset (Fin N)}
    (hAx_card : Ax.card = r - 1) (hr1 : 1 ≤ r)
    (hax_len : ax.length = (∑ K ∈ Ks₁, K.card / 2) + r)
    (hR_edge : ∀ u v, R.Adj u v → (∃ K ∈ Ks₁, u ∈ K ∧ v ∈ K) ∨ u ∈ Ax ∨ v ∈ Ax) :
    ¬ Nonempty ((starForestL ax).Copy R) := by
  rintro ⟨c⟩
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set I_A := Finset.univ.filter (fun i : Fin ax.length => ∃ l : Fin (ax[i] + 1), c ⟨i, l⟩ ∈ Ax)
  have hIA_le : I_A.card ≤ Ax.card := stars_touching_le_card c Ax
  set I_rem := Finset.univ \ I_A
  have hrem_in : ∀ i ∈ I_rem, ∃ K ∈ Ks₁, c ⟨i, 0⟩ ∈ K ∧ c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩ ∈ K := by
    intro i hi
    have hpos := isValidSeq_pos hax i
    have hRadj : R.Adj (c ⟨i, 0⟩) (c ⟨i, ⟨1, by omega⟩⟩) :=
      c.toHom.map_rel (starForest_adj_center_leaf (s := ax.length) (n := fun t => ax[t]) i ⟨0, by omega⟩)
    rcases hR_edge _ _ hRadj with ⟨K, hK1, hu, hv⟩ | huA | hvA
    · exact ⟨K, hK1, hu, hv⟩
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, huA⟩) (Finset.mem_sdiff.mp hi).2
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨1, by omega⟩, hvA⟩) (Finset.mem_sdiff.mp hi).2
  have hrem_le : I_rem.card ≤ W₁ := by
    have hsub_u : I_rem ⊆ Ks₁.biUnion (fun K =>
        I_rem.filter (fun i => c ⟨i, 0⟩ ∈ K ∧ c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩ ∈ K)) := fun i hi => by
      obtain ⟨K, hK1, hu, hv⟩ := hrem_in i hi
      exact Finset.mem_biUnion.mpr ⟨K, hK1, Finset.mem_filter.mpr ⟨hi, hu, hv⟩⟩
    refine le_trans (Finset.card_le_card hsub_u) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K _ => ?_)))
    set S_K := I_rem.filter (fun i => c ⟨i, 0⟩ ∈ K ∧ c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩ ∈ K)
    have hinj0 : Function.Injective (fun i : Fin ax.length => c ⟨i, 0⟩) := fun _ _ h => congrArg Sigma.fst (c.injective h)
    have hinj1 : Function.Injective (fun i : Fin ax.length => c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩) :=
      fun _ _ h => congrArg Sigma.fst (c.injective h)
    have hdisj01 : Disjoint (S_K.image (fun i => c ⟨i, 0⟩))
        (S_K.image (fun i => c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩)) :=
      Finset.disjoint_left.mpr (fun _ h0 h1 => by
        rcases Finset.mem_image.mp h0 with ⟨i0, _, rfl⟩
        rcases Finset.mem_image.mp h1 with ⟨i1, _, hEq⟩
        have hsig := c.injective hEq; have hi : i1 = i0 := congrArg Sigma.fst hsig
        subst hi; have h2 := eq_of_heq (Sigma.ext_iff.mp hsig).2; simp [Fin.ext_iff] at h2)
    have hsubK : S_K.image (fun i => c ⟨i, 0⟩) ∪ S_K.image (fun i => c ⟨i, ⟨1, by have := isValidSeq_pos hax i; omega⟩⟩) ⊆ K :=
      Finset.union_subset
        (fun _ hv => by rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2.1)
        (fun _ hv => by rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩; exact (Finset.mem_filter.mp hi).2.2)
    have hc := Finset.card_le_card hsubK
    rw [Finset.card_union_of_disjoint hdisj01, Finset.card_image_of_injective _ hinj0,
        Finset.card_image_of_injective _ hinj1] at hc; omega
  have hpart := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin ax.length)) I_A
  have hi : ((Finset.univ : Finset (Fin ax.length)) ∩ I_A).card ≤ I_A.card := Finset.card_le_card Finset.inter_subset_right
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  dsimp only [I_rem] at hrem_le; omega
theorem ax_bx_star_vertex_bound {N w r : ℕ} {G : SimpleGraph (Fin N)}
    {ax bx : List ℕ} (hax : IsValidSeq ax) (hbx : IsValidSeq bx)
    (hArr : Arrows G (starForestL ax) (starForestL bx))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hK_odd : K_star.card = 2 * w + 1)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hr1 : 1 ≤ r) (hrw : r ≤ w)
    (hax_len : ax.length = (∑ K ∈ Ks₁, K.card / 2) + r) :
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let bx' := bx.drop (W₂ + X.card)
    excessSum bx' + 2 * bx'.length ≤ (2 * w + 2 - r) + H.edgeSet.ncard + matchingNum H := by
  intro W₂ H bx'
  set Ks₂ := (Ks.toFinset.erase K_star) \ Ks₁
  obtain ⟨Ax, hAxK, hAx_card⟩ := Finset.exists_subset_card_eq (s := K_star) (n := r - 1) (by omega)
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => G.Adj u v ∧
        ((∃ K ∈ Ks₁, u ∈ K ∧ v ∈ K) ∨ (u ∈ K_star ∧ v ∈ K_star ∧ (u ∈ Ax ∨ v ∈ Ax)))
      symm := ⟨fun _ _ h => ⟨h.1.symm, by
        rcases h.2 with ⟨K, hK1, hu, hv⟩ | ⟨hu, hv, huA | hvA⟩
        · exact Or.inl ⟨K, hK1, hv, hu⟩
        · exact Or.inr ⟨hv, hu, Or.inr huA⟩
        · exact Or.inr ⟨hv, hu, Or.inl hvA⟩⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  let B : SimpleGraph (Fin N) := G \ R
  rcases hArr R (fun _ _ h => h.1) with hc | hc
  · exfalso
    exact no_copy_starForest_in_Ks1_Ax (R := R) hax hAx_card hr1 hax_len
      (fun _ _ h => h.2.imp id (fun ⟨_, _, hA⟩ => hA)) hc
  · obtain ⟨c⟩ := hc
    set I_X := Finset.univ.filter (fun i : Fin bx.length => ∃ l : Fin (bx[i] + 1), c ⟨i, l⟩ ∈ X)
    set I_K2 := Finset.univ.filter (fun i : Fin bx.length =>
      ∃ K ∈ Ks₂, ∃ l : Fin bx[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    have hIK2_le : I_K2.card ≤ W₂ := by
      have hsub_u : I_K2 ⊆ Ks₂.biUnion (fun K =>
          I_K2.filter (fun i => ∃ l : Fin bx[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)) := fun i hi => by
        obtain ⟨K, hK2, l, h0, h1⟩ := (Finset.mem_filter.mp hi).2
        exact Finset.mem_biUnion.mpr ⟨K, hK2, Finset.mem_filter.mpr ⟨hi, l, h0, h1⟩⟩
      refine le_trans (Finset.card_le_card hsub_u) (le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun K _ => ?_)))
      set S_K := I_K2.filter (fun i => ∃ l : Fin bx[i], c ⟨i, 0⟩ ∈ K ∧ c ⟨i, l.succ⟩ ∈ K)
      have hexL : ∀ i : {i // i ∈ S_K}, ∃ l : Fin bx[i.1], c ⟨i.1, 0⟩ ∈ K ∧ c ⟨i.1, l.succ⟩ ∈ K :=
        fun i => (Finset.mem_filter.mp i.2).2
      choose fL hfL0 hfL1 using hexL
      set img0 := S_K.attach.image (fun i => c ⟨i.1, 0⟩)
      set img1 := S_K.attach.image (fun i => c ⟨i.1, (fL i).succ⟩)
      have hinj0 : Function.Injective (fun i : {i // i ∈ S_K} => c ⟨i.1, 0⟩) :=
        fun _ _ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
      have hinj1 : Function.Injective (fun i : {i // i ∈ S_K} => c ⟨i.1, (fL i).succ⟩) :=
        fun _ _ h => Subtype.ext (congrArg Sigma.fst (c.injective h))
      have hdisj01 : Disjoint img0 img1 := Finset.disjoint_left.mpr (fun _ h0 h1 => by
        rcases Finset.mem_image.mp h0 with ⟨i0, _, rfl⟩
        rcases Finset.mem_image.mp h1 with ⟨i1, _, hEq⟩
        have hsig := c.injective hEq
        have hi : i1.1 = i0.1 := congrArg Sigma.fst hsig
        have heq_sub : i1 = i0 := Subtype.ext hi; subst heq_sub
        have h2 := eq_of_heq (Sigma.ext_iff.mp hsig).2; simp [Fin.ext_iff] at h2)
      have hsubK : img0 ∪ img1 ⊆ K := Finset.union_subset
        (fun _ hv => by rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hfL0 i)
        (fun _ hv => by rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩; exact hfL1 i)
      have hc := Finset.card_le_card hsubK
      rw [Finset.card_union_of_disjoint hdisj01, Finset.card_image_of_injective _ hinj0,
          Finset.card_image_of_injective _ hinj1, Finset.card_attach] at hc; omega
    set J_rem := (Finset.univ : Finset (Fin bx.length)) \ (I_X ∪ I_K2)
    have hbad_le : (I_X ∪ I_K2).card ≤ W₂ + X.card :=
      le_trans (Finset.card_union_le I_X I_K2) (by omega)
    have hJrem_ge : (bx.drop (W₂ + X.card)).length ≤ J_rem.card := by
      have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin bx.length)) (I_X ∪ I_K2)
      have h2 : ((Finset.univ : Finset (Fin bx.length)) ∩ (I_X ∪ I_K2)).card ≤ (I_X ∪ I_K2).card :=
        Finset.card_le_card Finset.inter_subset_right
      rw [Finset.card_univ, Fintype.card_fin] at h1
      rw [List.length_drop]; dsimp only [J_rem]; omega
    obtain ⟨f, hfinj, hfmem, hge⟩ := exists_inj_drop_ge hbx.2.2 (W₂ + X.card) J_rem hJrem_ge
    change ∀ j : Fin bx'.length, bx'[j] ≤ bx[f j] at hge
    have hedge : ∀ j : Fin bx'.length, ∀ l : Fin bx[f j],
        (c ⟨f j, 0⟩ ∈ K_star \ Ax ∧ c ⟨f j, l.succ⟩ ∈ K_star \ Ax) ∨
        H.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩) := by
      intro j l
      have hfj_not : f j ∉ I_X ∪ I_K2 := (Finset.mem_sdiff.mp (hfmem j)).2
      have hBadj : B.Adj (c ⟨f j, 0⟩) (c ⟨f j, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := bx.length) (n := fun t => bx[t]) (f j) l)
      have hnotX0 : c ⟨f j, 0⟩ ∉ X := fun hx =>
        hfj_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩))
      have hnotXl : c ⟨f j, l.succ⟩ ∉ X := fun hx =>
        hfj_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hx⟩))
      by_cases hKs_edge : ∃ K ∈ Ks, c ⟨f j, 0⟩ ∈ K ∧ c ⟨f j, l.succ⟩ ∈ K
      · obtain ⟨K, hKm, h0K, hlK⟩ := hKs_edge
        by_cases hEq : K = K_star
        · subst hEq
          have h0notA : c ⟨f j, 0⟩ ∉ Ax := fun hA => hBadj.2 ⟨hBadj.1, Or.inr ⟨h0K, hlK, Or.inl hA⟩⟩
          have hlnotA : c ⟨f j, l.succ⟩ ∉ Ax := fun hA => hBadj.2 ⟨hBadj.1, Or.inr ⟨h0K, hlK, Or.inr hA⟩⟩
          exact Or.inl ⟨Finset.mem_sdiff.mpr ⟨h0K, h0notA⟩, Finset.mem_sdiff.mpr ⟨hlK, hlnotA⟩⟩
        · by_cases h1 : K ∈ Ks₁
          · exact absurd ⟨hBadj.1, Or.inl ⟨K, h1, h0K, hlK⟩⟩ hBadj.2
          · have h2 : K ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hEq, List.mem_toFinset.mpr hKm⟩, h1⟩
            exact absurd (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, K, h2, l, h0K, hlK⟩)) hfj_not
      · push Not at hKs_edge
        exact Or.inr ⟨(delIntEdgesList_adj_iff G Ks _ _).mpr ⟨hBadj.1, fun K hKm ⟨h0, h1⟩ => hKs_edge K hKm h0 h1⟩, hnotX0, hnotXl⟩
    set J_K := (Finset.univ : Finset (Fin bx'.length)).filter (fun j => c ⟨f j, 0⟩ ∈ K_star \ Ax)
    set J_H := (Finset.univ : Finset (Fin bx'.length)).filter (fun j => c ⟨f j, 0⟩ ∉ K_star \ Ax)
    let V_K : Fin bx'.length → Finset (Fin N) := fun j =>
      ((Finset.univ : Finset (Fin (bx'[j] + 1))).image (fun l =>
        c ⟨f j, ⟨l.val, by have := hge j; omega⟩⟩)).filter (· ∈ K_star \ Ax)
    let E_H : Fin bx'.length → Finset (Sym2 (Fin N)) := fun j =>
      ((Finset.univ : Finset (Fin bx'[j])).filter (fun l =>
        H.Adj (c ⟨f j, 0⟩) (c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩))).image (fun l =>
        s(c ⟨f j, 0⟩, c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩))
    have hdisj_VK : Set.PairwiseDisjoint (↑J_K : Set (Fin bx'.length)) V_K := fun j₁ _ j₂ _ hne =>
      Finset.disjoint_left.mpr (fun _ h1 h2 => by
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h1).1 with ⟨l1, _, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp h2).1 with ⟨l2, _, hEq⟩
        exact hne (hfinj (congrArg Sigma.fst (c.injective hEq)).symm))
    have hdisj_EH : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin bx'.length)) : Set (Fin bx'.length)) E_H :=
      fun j₁ _ j₂ _ hne => Finset.disjoint_left.mpr (fun _ h1 h2 => by
        rcases Finset.mem_image.mp h1 with ⟨l1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨l2, _, hEq⟩
        rcases Sym2.eq_iff.mp hEq with ⟨h0, _⟩ | ⟨h0, _⟩
        · exact hne (hfinj (congrArg Sigma.fst (c.injective h0)).symm)
        · exact hne (hfinj (congrArg Sigma.fst (c.injective h0)).symm))
    have hV_sum : ∑ j ∈ J_K, (V_K j).card ≤ (K_star \ Ax).card := by
      rw [← Finset.card_biUnion hdisj_VK]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ _ hv => (Finset.mem_filter.mp hv).2))
    have hE_sum : ∑ j : Fin bx'.length, (E_H j).card ≤ H.edgeSet.ncard := by
      rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← Finset.card_biUnion hdisj_EH]
      refine Finset.card_le_card (Finset.biUnion_subset.mpr (fun j _ e he => ?_))
      rcases Finset.mem_image.mp he with ⟨l, hl, rfl⟩
      exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hl).2
    have hJK_per : ∀ j ∈ J_K, bx'[j] + 1 ≤ (V_K j).card + (E_H j).card := fun j hj => by
      have hc0 : c ⟨f j, 0⟩ ∈ K_star \ Ax := (Finset.mem_filter.mp hj).2
      have hL_in : (Finset.univ : Finset (Fin bx'[j])).filter (fun l =>
          c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩ ∈ K_star \ Ax) ∪
        (Finset.univ : Finset (Fin bx'[j])).filter (fun l =>
          H.Adj (c ⟨f j, 0⟩) (c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩)) = Finset.univ := by
        ext l; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases hedge j ⟨l.val, by have := hge j; omega⟩ with ⟨_, hlK⟩ | hH
        · exact Or.inl hlK
        · exact Or.inr hH
      have hVK_ge : 1 + ((Finset.univ : Finset (Fin bx'[j])).filter (fun l =>
          c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩ ∈ K_star \ Ax)).card ≤ (V_K j).card := by
        set S_l := (Finset.univ : Finset (Fin bx'[j])).filter (fun l =>
          c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩ ∈ K_star \ Ax)
        have hinj : Function.Injective (fun l : Fin bx'[j] => c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩) :=
          fun l₁ l₂ h => by
            have := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp (c.injective h)).2)
            exact Fin.ext (by simpa using this)
        have hnot0 : c ⟨f j, 0⟩ ∉ S_l.image (fun l => c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩) := fun hm => by
          rcases Finset.mem_image.mp hm with ⟨l, _, hEq⟩
          have := eq_of_heq (Sigma.ext_iff.mp (c.injective hEq)).2; simp [Fin.ext_iff] at this
        have hsub : insert (c ⟨f j, 0⟩) (S_l.image (fun l => c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩)) ⊆ V_K j := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | h2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, hc0⟩
          · rcases Finset.mem_image.mp h2 with ⟨l, hl, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨l.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩,
              (Finset.mem_filter.mp hl).2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective _ hinj] at hc; omega
      have hEH_eq : (E_H j).card = ((Finset.univ : Finset (Fin bx'[j])).filter (fun l =>
          H.Adj (c ⟨f j, 0⟩) (c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩))).card := by
        refine Finset.card_image_of_injective _ (fun l₁ l₂ hEq => ?_)
        rcases Sym2.eq_iff.mp hEq with ⟨_, h1⟩ | ⟨h0, _⟩
        · have := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2)
          exact Fin.ext (by simpa using this)
        · have := eq_of_heq (Sigma.ext_iff.mp (c.injective h0)).2; simp [Fin.ext_iff] at this
      have hun := Finset.card_union_le
        ((Finset.univ : Finset (Fin bx'[j])).filter (fun l => c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩ ∈ K_star \ Ax))
        ((Finset.univ : Finset (Fin bx'[j])).filter (fun l => H.Adj (c ⟨f j, 0⟩) (c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩)))
      rw [hL_in, Finset.card_univ, Fintype.card_fin] at hun; omega
    have hJH_per : ∀ j ∈ J_H, bx'[j] ≤ (E_H j).card := fun j hj => by
      have hc0 : c ⟨f j, 0⟩ ∉ K_star \ Ax := (Finset.mem_filter.mp hj).2
      have hall : ∀ l : Fin bx'[j], H.Adj (c ⟨f j, 0⟩) (c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩) := fun l =>
        (hedge j ⟨l.val, by have := hge j; omega⟩).resolve_left (fun h => hc0 h.1)
      have hflt : (Finset.univ : Finset (Fin bx'[j])).filter (fun l =>
          H.Adj (c ⟨f j, 0⟩) (c ⟨f j, ⟨l.val + 1, by have := hge j; omega⟩⟩)) = Finset.univ := by
        ext l; simp [hall l]
      have hEH_eq : (E_H j).card = bx'[j] := by
        dsimp only [E_H]; rw [hflt, Finset.card_image_of_injective _ (fun l₁ l₂ hEq => by
          rcases Sym2.eq_iff.mp hEq with ⟨_, h1⟩ | ⟨h0, _⟩
          · have := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp (c.injective h1)).2)
            exact Fin.ext (by simpa using this)
          · have := eq_of_heq (Sigma.ext_iff.mp (c.injective h0)).2; simp [Fin.ext_iff] at this),
          Finset.card_univ, Fintype.card_fin]
      omega
    have hJH_nu : J_H.card ≤ matchingNum H := by
      have hpos : ∀ j : Fin bx'.length, 1 ≤ bx'[j] := fun j =>
        hbx.2.1 _ (List.mem_of_mem_drop (List.getElem_mem _))
      exact card_le_matchingNum_of_disj_edges J_H
        (fun j => c ⟨f j, 0⟩) (fun j => c ⟨f j, ⟨1, by have := hge j; have := hpos j; omega⟩⟩)
        (fun j hj => (hedge j ⟨0, by have := hge j; have := hpos j; omega⟩).resolve_left
          (fun h' => (Finset.mem_filter.mp hj).2 h'.1))
        (fun _ _ _ _ h => hfinj (congrArg Sigma.fst (c.injective h)))
        (fun _ _ _ _ h => hfinj (congrArg Sigma.fst (c.injective h)))
        (fun _ _ _ _ h => by
          have hsig := c.injective h
          have hj := hfinj (congrArg Sigma.fst hsig); subst hj
          have := eq_of_heq (Sigma.ext_iff.mp hsig).2; simp [Fin.ext_iff] at this)
    have hsum_JK := Finset.sum_le_sum hJK_per
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum_JK
    have hsum_JH := Finset.sum_le_sum hJH_per
    have hsum_EH_split : (∑ j ∈ J_K, (E_H j).card) + (∑ j ∈ J_H, (E_H j).card) = ∑ j : Fin bx'.length, (E_H j).card :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => c ⟨f j, 0⟩ ∈ K_star \ Ax) (fun j => (E_H j).card)
    have hsum_bx_split : (∑ j ∈ J_K, bx'[j]) + (∑ j ∈ J_H, bx'[j]) = ∑ j : Fin bx'.length, bx'[j] :=
      Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => c ⟨f j, 0⟩ ∈ K_star \ Ax) (fun j => bx'[j])
    have hcard_split : J_K.card + J_H.card = bx'.length := by
      have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin bx'.length => c ⟨f j, 0⟩ ∈ K_star \ Ax) (fun _ => (1 : ℕ))
      simpa [J_K, J_H] using h
    have hex_eq : excessSum bx' + bx'.length = ∑ j : Fin bx'.length, bx'[j] := by
      calc excessSum bx' + bx'.length
          = (∑ j : Fin bx'.length, (bx'[j] - 1)) + ∑ _j : Fin bx'.length, 1 := by simp [excessSum]
        _ = ∑ j : Fin bx'.length, (bx'[j] - 1 + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ j : Fin bx'.length, bx'[j] := Finset.sum_congr rfl (fun j _ => by
              have hpos := hbx.2.1 bx'[j] (List.mem_of_mem_drop (List.getElem_mem j.isLt)); omega)
    have hKAsdiff : (K_star \ Ax).card = 2 * w + 2 - r := by
      rw [Finset.card_sdiff_of_subset hAxK]; omega
    omega
lemma bx_drop_excess_lower {D T M δ : ℕ} {bx b_top : List ℕ}
    (hbx : IsValidSeq bx) (hdrop : bx.drop δ = b_top)
    (hcD_le : countGe bx D ≤ δ)
    (hb'_pos : 0 < (b_top.drop M).length)
    (hb'_head : T + 1 ≤ (b_top.drop M)[0]'hb'_pos) :
    let b' := b_top.drop M
    let c_D := countGe bx D
    (excessSum b' + 2 * b'.length) + (c_D - M) * (D + 1) + (δ - (c_D - M)) * (T + 2) ≤
      excessSum (bx.drop M) + 2 * (bx.drop M).length := by
  intro b' c_D
  have hbx_len : M + δ < bx.length := by
    have h1 : b'.length = bx.length - (δ + M) := by
      dsimp only [b']; rw [← hdrop, List.drop_drop, List.length_drop]
    change 0 < b'.length at hb'_pos; omega
  have hb'_eq : bx.drop (M + δ) = b' := by
    dsimp only [b']; rw [← hdrop, List.drop_drop, Nat.add_comm]
  have hsplit : bx.drop M = (bx.drop M).take δ ++ b' := by
    rw [← hb'_eq, ← List.drop_drop, List.take_append_drop]
  set pref := (bx.drop M).take δ
  have hpref_len : pref.length = δ := by
    dsimp only [pref]; rw [List.length_take, List.length_drop]; omega
  have hex_app : ∀ L₁ L₂ : List ℕ, excessSum (L₁ ++ L₂) = excessSum L₁ + excessSum L₂ := fun L₁ L₂ => by
    unfold excessSum
    calc ∑ i : Fin (L₁ ++ L₂).length, ((L₁ ++ L₂)[i] - 1)
        = ∑ i : Fin (L₁.length + L₂.length), ((L₁ ++ L₂)[i.val]'(by rw [List.length_append]; exact i.isLt) - 1) := by
            refine Finset.sum_equiv (finCongr (List.length_append)) (fun _ => by simp) (fun i _ => by simp)
      _ = (∑ i : Fin L₁.length, ((L₁ ++ L₂)[i.val]'(by rw [List.length_append]; omega) - 1)) +
          (∑ i : Fin L₂.length, ((L₁ ++ L₂)[L₁.length + i.val]'(by rw [List.length_append]; omega) - 1)) :=
            Fin.sum_univ_add _
      _ = (∑ i : Fin L₁.length, (L₁[i] - 1)) + (∑ i : Fin L₂.length, (L₂[i] - 1)) := by
            congr 1
            · exact Finset.sum_congr rfl (fun i _ => by simp [List.getElem_append_left i.isLt])
            · exact Finset.sum_congr rfl (fun i _ => by simp [List.getElem_append_right (Nat.le_add_right ..)])
  have hpref_sum : excessSum pref + 2 * pref.length = ∑ i : Fin pref.length, (pref[i] + 1) := by
    calc excessSum pref + 2 * pref.length
        = (∑ i : Fin pref.length, (pref[i] - 1)) + ∑ _i : Fin pref.length, 2 := by simp [excessSum, Nat.mul_comm]
      _ = ∑ i : Fin pref.length, (pref[i] - 1 + 2) := (Finset.sum_add_distrib).symm
      _ = ∑ i : Fin pref.length, (pref[i] + 1) := Finset.sum_congr rfl (fun i _ => by
            have hmem : pref[i] ∈ bx := List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem _))
            have hpos := hbx.2.1 _ hmem; omega)
  have hbx_head_eq : bx[M + δ]'hbx_len = b'[0]'hb'_pos := by
    have h1 : (bx.drop (M + δ))[0]'(by rw [hb'_eq]; exact hb'_pos) = b'[0]'hb'_pos := by
      simp [hb'_eq]
    rw [List.getElem_drop] at h1; simpa using h1
  have hpref_ge_T1 : ∀ i : Fin pref.length, T + 1 ≤ pref[i] := fun i => by
    have h1 : pref[i] = bx[M + i.val]'(by omega) := by
      have ht : pref[i] = (bx.drop M)[i.val]'(by rw [List.length_drop]; omega) := List.getElem_take
      rw [ht, List.getElem_drop]
    rw [h1]
    have hanti := List.pairwise_iff_getElem.mp hbx.2.2 (M + i.val) (M + δ) (by omega) hbx_len (by omega)
    change T + 1 ≤ b'[0]'hb'_pos at hb'_head
    omega
  have hpref_ge_D : ∀ i : Fin pref.length, i.val < c_D - M → D ≤ pref[i] := fun i hi => by
    have h1 : pref[i] = bx[M + i.val]'(by omega) := by
      have ht : pref[i] = (bx.drop M)[i.val]'(by rw [List.length_drop]; omega) := List.getElem_take
      rw [ht, List.getElem_drop]
    rw [h1]
    exact (getElem_ge_iff_lt_countGe hbx.2.2 (by omega) D).mpr (by omega)
  have hpref_lb : (c_D - M) * (D + 1) + (δ - (c_D - M)) * (T + 2) ≤ ∑ i : Fin pref.length, (pref[i] + 1) := by
    set S_hi := (Finset.univ : Finset (Fin pref.length)).filter (fun i => i.val < c_D - M)
    set S_lo := (Finset.univ : Finset (Fin pref.length)).filter (fun i => ¬ i.val < c_D - M)
    have hShi_card : S_hi.card = c_D - M := by
      have hle : c_D - M ≤ pref.length := by omega
      have hbij : S_hi = (Finset.univ : Finset (Fin (c_D - M))).map (Fin.castLEEmb hle) := by
        ext i; simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castLEEmb_apply]
        exact ⟨fun h => ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hSlo_card : S_lo.card = δ - (c_D - M) := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin pref.length))
        (fun i => i.val < c_D - M) (fun _ => (1 : ℕ))
      have h1 : S_hi.card + S_lo.card = pref.length := by simpa [S_hi, S_lo] using h
      omega
    have hsplit_s := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin pref.length))
      (fun i => i.val < c_D - M) (fun i => pref[i] + 1)).symm
    have h1 : S_hi.card * (D + 1) ≤ ∑ i ∈ S_hi, (pref[i] + 1) := by
      calc S_hi.card * (D + 1) = ∑ _i ∈ S_hi, (D + 1) := by simp
        _ ≤ ∑ i ∈ S_hi, (pref[i] + 1) := Finset.sum_le_sum (fun i hi => by
            have := hpref_ge_D i (Finset.mem_filter.mp hi).2; omega)
    have h2 : S_lo.card * (T + 2) ≤ ∑ i ∈ S_lo, (pref[i] + 1) := by
      calc S_lo.card * (T + 2) = ∑ _i ∈ S_lo, (T + 2) := by simp
        _ ≤ ∑ i ∈ S_lo, (pref[i] + 1) := Finset.sum_le_sum (fun i _ => by have := hpref_ge_T1 i; omega)
    rw [hsplit_s]; change _ ≤ (∑ i ∈ S_hi, (pref[i] + 1)) + (∑ i ∈ S_lo, (pref[i] + 1))
    rw [hShi_card] at h1; rw [hSlo_card] at h2; omega
  rw [hsplit, hex_app, List.length_append]
  omega
private lemma gap2_k0_nonu_arith_ge14 {D T w z bstar save_D Y : ℤ}
    (hT : 7 ≤ T) (hD1 : 2 * T ≤ D) (_hD2 : D ≤ 2 * T + 1)
    (hb : 3 * bstar ≤ D - 1) (_hb0 : 0 ≤ bstar) (hw : D + 1 ≤ w) (hz : 1 ≤ z)
    (hsz : 1208 * w ≤ 3000 * save_D + 3000 * z + 896 + 605 * bstar)
    (h1 : Y ≤ 2 * z * T + (z + 1) * (D - 2 - T) + bstar)
    (h2 : 2 * (T + 1) * Y ≤ 2 * (z + 1) * (D - 2 - T) + 2 * bstar +
      (T - 1) * (w + z + 2 + bstar) + (T + 1) * (w + z + 2)) :
    Y ≤ D * z + D + save_D := by
  by_contra hgt; push Not at hgt
  have ha := mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ 3000 * (3 * T) by linarith)
  have hb' := mul_le_mul_of_nonneg_left h2 (show (0 : ℤ) ≤ 3000 by norm_num)
  have hc := mul_le_mul_of_nonneg_left
    (show 3000 * D * z + 3000 * D + (1208 * w - 3000 * z - 896 - 605 * bstar) + 3000 ≤ 3000 * Y by linarith)
    (show (0 : ℤ) ≤ 5 * T + 2 by linarith)
  have hdz : (z - 1) * (3000 * (3 * T) * (T + D - 2) + 3000 * (2 * D - 4) - (5 * T + 2) * (3000 * D - 3000)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
  have hdw : (w - (D + 1)) * (3000 * (2 * T) - 1208 * (5 * T + 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hbase : 3000 * (3 * T) * (2 * T + 2 * (D - 2 - T) + bstar) +
      3000 * (4 * (D - 2 - T) + 2 * bstar + (T - 1) * (D + 4 + bstar) + (T + 1) * (D + 4)) <
      (5 * T + 2) * (3000 * D + 3000 * D + (1208 * (D + 1) - 3000 - 896 - 605 * bstar) + 3000) := by
    nlinarith
  have halg : 3000 * (3 * T) * (2 * z * T + (z + 1) * (D - 2 - T) + bstar) +
      3000 * (2 * (z + 1) * (D - 2 - T) + 2 * bstar + (T - 1) * (w + z + 2 + bstar) + (T + 1) * (w + z + 2)) -
      (5 * T + 2) * (3000 * D * z + 3000 * D + (1208 * w - 3000 * z - 896 - 605 * bstar) + 3000) =
      (z - 1) * (3000 * (3 * T) * (T + D - 2) + 3000 * (2 * D - 4) - (5 * T + 2) * (3000 * D - 3000)) +
      (w - (D + 1)) * (3000 * (2 * T) - 1208 * (5 * T + 2)) +
      (3000 * (3 * T) * (2 * T + 2 * (D - 2 - T) + bstar) +
       3000 * (4 * (D - 2 - T) + 2 * bstar + (T - 1) * (D + 4 + bstar) + (T + 1) * (D + 4)) -
       (5 * T + 2) * (3000 * D + 3000 * D + (1208 * (D + 1) - 3000 - 896 - 605 * bstar) + 3000)) := by ring
  linarith
private lemma gap2_k0_nonu_arith_ge13 {D w bstar z d dom_val save_D Y : ℕ}
    (hD13 : 13 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1) (hz1 : 1 ≤ z) (hd : d ≤ 2 * z)
    (hI1 : Y ≤ 2 * z * (D / 2 - 1) + (z + 1) * (D - 2 - D / 2) + bstar + d)
    (hI2 : (D / 2 + 1) * Y ≤ 2 * (z + 1) * (D - 2 - D / 2) + 2 * bstar +
      (D / 2 - 1) * (w + z + 2 + bstar) + (D / 2 + 1) * d)
    (hI3_0 : Y + d ≤ w + z + 2)
    (hsave_dom : w - z ≤ dom_val + gap2Q w bstar D + save_D)
    (hd10 : 1000 * dom_val ≤ 572 * w + 286 + 170 * bstar)
    (hd14 : 14 ≤ D → 1000 * dom_val ≤ 464 * w + 232 + 135 * bstar) :
    Y ≤ D * z + D + save_D := by
  set T := D / 2
  have hq_mul : (D + 1) * gap2Q w bstar D ≤ 2 * w + 1 + bstar := by
    unfold gap2Q; rw [mul_comm]; exact Nat.div_mul_le_self (2 * w + 1 + bstar) (D + 1)
  by_cases hD14 : 14 ≤ D
  · have hdom14 := hd14 hD14
    have hq15 : 15 * gap2Q w bstar D ≤ 2 * w + 1 + bstar := by
      have h1 := Nat.mul_le_mul_right (gap2Q w bstar D) (show 15 ≤ D + 1 by omega); omega
    have hsave_3000 : 1208 * w ≤ 3000 * save_D + 3000 * z + 896 + 605 * bstar := by
      have h1 : 3000 * (dom_val + gap2Q w bstar D) ≤ 1792 * w + 896 + 605 * bstar := by omega
      omega
    have h1_nat : Y ≤ 2 * z * T + (z + 1) * (D - 2 - T) + bstar := by
      have h2zT : 2 * z * (T - 1) + 2 * z = 2 * z * T := by
        calc 2 * z * (T - 1) + 2 * z = 2 * z * ((T - 1) + 1) := by ring
          _ = 2 * z * T := by congr 1; omega
      omega
    have h2_nat : 2 * (T + 1) * Y ≤ 2 * (z + 1) * (D - 2 - T) + 2 * bstar +
        (T - 1) * (w + z + 2 + bstar) + (T + 1) * (w + z + 2) := by
      have hmul := Nat.mul_le_mul_left (T + 1) hI3_0; linarith
    have h1_c : ((D - 2 - T : ℕ) : ℤ) = (D : ℤ) - 2 - T := by omega
    have h2_c : ((T - 1 : ℕ) : ℤ) = (T : ℤ) - 1 := by omega
    have h1z : (Y : ℤ) ≤ 2 * z * T + (z + 1) * (D - 2 - T) + bstar := by
      zify at h1_nat; rw [h1_c] at h1_nat; exact h1_nat
    have h2z : 2 * ((T : ℤ) + 1) * Y ≤ 2 * (z + 1) * (D - 2 - T) + 2 * bstar +
        (T - 1) * (w + z + 2 + bstar) + (T + 1) * (w + z + 2) := by
      zify at h2_nat; rw [h1_c, h2_c] at h2_nat; exact h2_nat
    have hres := gap2_k0_nonu_arith_ge14 (D := D) (T := T) (w := w) (z := z) (bstar := bstar)
      (save_D := save_D) (Y := Y) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by exact_mod_cast hsave_3000) h1z h2z
    exact_mod_cast hres
  · have hDeq : D = 13 := by omega
    subst hDeq; norm_num at hI1 hI2 hq_mul hw hb; omega
private lemma gap2_k0_nonu_arith_6_12_small {D w bstar z d save_D Y : ℕ}
    (hD6 : 6 ≤ D) (hD12 : D ≤ 12) (hw : D + 1 ≤ w)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (_hz1 : 1 ≤ z) (hzw : z < w) (hd : d ≤ 2 * z)
    (hI1 : Y ≤ 2 * z * (D / 2 - 1) + (z + 1) * (D - 2 - D / 2) + bstar + d)
    (hI2 : (D / 2 + 1) * Y ≤ 2 * (z + 1) * (D - 2 - D / 2) + 2 * bstar +
      (D / 2 - 1) * (w + z + 2 + bstar) + (D / 2 + 1) * d)
    (hI3_0 : Y + d ≤ w + z + 2)
    (hsmall : w - z ≤ gap2Q w bstar D + save_D) :
    Y ≤ D * z + D + save_D := by
  have hq_mul : (D + 1) * gap2Q w bstar D ≤ 2 * w + 1 + bstar := by
    unfold gap2Q; rw [mul_comm]; exact Nat.div_mul_le_self (2 * w + 1 + bstar) (D + 1)
  interval_cases hDeq : D <;>
    (subst hDeq; (try have := hb7 (by omega)); norm_num at hI1 hI2 hq_mul hw hb; omega)
private lemma gap2_k0_nonu_arith_6_12_cm {D w bstar z d dom_val save_D Y M δ : ℕ}
    (hD6 : 6 ≤ D) (hD12 : D ≤ 12) (hw : D + 1 ≤ w)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (_hz1 : 1 ≤ z) (hzw : z < w) (hd : d ≤ 2 * z)
    (hI1 : Y ≤ 2 * z * (D / 2 - 1) + (z + 1) * (D - 2 - D / 2) + bstar + d)
    (hI2 : (D / 2 + 1) * Y ≤ 2 * (z + 1) * (D - 2 - D / 2) + 2 * bstar +
      (D / 2 - 1) * (w + z + 2 + bstar) + (D / 2 + 1) * d)
    (hI3 : Y + d + δ * (D / 2 + 1) ≤ w + z + 2)
    (hdom_sum : w - z ≤ M + δ + dom_val) (hsave_M : M ≤ save_D)
    (hdom : 1000 * dom_val ≤ (if D = 6 then 736 else if D = 7 then 702 else if D = 8 then 652 else
        if D = 9 then 614 else if D = 12 then 510 else 572) * w +
      (if D = 6 then 368 else if D = 7 then 351 else if D = 8 then 326 else
        if D = 9 then 307 else if D = 12 then 255 else 286) +
      (if D = 6 then 45 else if D = 7 then 134 else if D = 8 then 134 else
        if D = 9 then 140 else if D = 12 then 140 else 170) * bstar) :
    Y ≤ D * z + D + save_D := by
  interval_cases hDeq : D <;>
    (subst hDeq; (try have := hb7 (by omega)); norm_num at hI1 hI2 hI3 hdom hw hb; omega)
private lemma gap2_k0_nonu_arith_6_12_mc {D w bstar z d dom_val save_D Y M r u : ℕ}
    (hD6 : 6 ≤ D) (hD12 : D ≤ 12) (hw : D + 1 ≤ w)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (_hz1 : 1 ≤ z) (hzw : z < w) (hd : d ≤ 2 * z)
    (hI1 : Y ≤ 2 * z * (D / 2 - 1) + (z + 1) * (D - 2 - D / 2) + bstar + d)
    (hI2 : (D / 2 + 1) * Y ≤ 2 * (z + 1) * (D - 2 - D / 2) + 2 * bstar +
      (D / 2 - 1) * (w + z + 2 + bstar) + (D / 2 + 1) * d)
    (hI3 : Y + d + r * D + (M + u) * (D / 2 + 1) ≤ w + z + 2)
    (hdom_mu : w - z ≤ 2 * M + r + u + dom_val) (hsave_mu : M + u ≤ save_D)
    (hdom : 1000 * dom_val ≤ (if D = 6 then 736 else if D = 7 then 702 else if D = 8 then 652 else
        if D = 9 then 614 else if D = 12 then 510 else 572) * w +
      (if D = 6 then 368 else if D = 7 then 351 else if D = 8 then 326 else
        if D = 9 then 307 else if D = 12 then 255 else 286) +
      (if D = 6 then 45 else if D = 7 then 134 else if D = 8 then 134 else
        if D = 9 then 140 else if D = 12 then 140 else 170) * bstar) :
    Y ≤ D * z + D + save_D := by
  interval_cases hDeq : D <;>
    (subst hDeq; (try have := hb7 (by omega)); norm_num at hI1 hI2 hI3 hdom hw hb; omega)
private lemma domNumOn_band_6_12 {N D w bstar : ℕ} (hD6 : 6 ≤ D) (hD12 : D ≤ 12)
    {G : SimpleGraph (Fin N)} {K_star : Finset (Fin N)}
    (hK : OddDegDComp G D K_star) (hK_div : K_star.card / 2 = w)
    (hK_bstar : bdryDef G D K_star = bstar)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) :
    1000 * domNumOn G K_star ≤ (if D = 6 then 736 else if D = 7 then 702 else if D = 8 then 652 else
        if D = 9 then 614 else if D = 12 then 510 else 572) * w +
      (if D = 6 then 368 else if D = 7 then 351 else if D = 8 then 326 else
        if D = 9 then 307 else if D = 12 then 255 else 286) +
      (if D = 6 then 45 else if D = 7 then 134 else if D = 8 then 134 else
        if D = 9 then 140 else if D = 12 then 140 else 170) * bstar := by
  by_cases h6 : D = 6
  · subst h6
    have h := domNumOn_oddDegDComp_D6 hK (by rw [hK_bstar]; exact hb7 (by omega))
    rw [hK_div, hK_bstar] at h; simpa using h
  · have hbands := domNumOn_oddDegDComp_bands hK (by rw [hK_bstar]; exact hb)
      (fun h7' => by rw [hK_bstar]; exact hb7 h7')
    interval_cases hDeq : D
    · omega
    · have h := hbands.2.1 (by omega); rw [hK_div, hK_bstar] at h; simpa using h
    · have h := hbands.2.2.1 (by omega); rw [hK_div, hK_bstar] at h; simpa using h
    · have h := hbands.2.2.2.1 (by omega); rw [hK_div, hK_bstar] at h; simpa using h
    · have h := hbands.2.2.2.2.1 (by omega); rw [hK_div, hK_bstar] at h; simpa using h
    · have h := hbands.2.2.2.2.1 (by omega); rw [hK_div, hK_bstar] at h; simpa using h
    · have h := hbands.2.2.2.2.2.1 (by omega); rw [hK_div, hK_bstar] at h; simpa using h
private lemma domNumOn_band_ge13 {N D w bstar : ℕ} (hD13 : 13 ≤ D)
    {G : SimpleGraph (Fin N)} {K_star : Finset (Fin N)}
    (hK : OddDegDComp G D K_star) (hK_div : K_star.card / 2 = w)
    (hK_bstar : bdryDef G D K_star = bstar)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) :
    (1000 * domNumOn G K_star ≤ 572 * w + 286 + 170 * bstar) ∧
    (14 ≤ D → 1000 * domNumOn G K_star ≤ 464 * w + 232 + 135 * bstar) := by
  have hbands := domNumOn_oddDegDComp_bands hK (by rw [hK_bstar]; exact hb)
    (fun h7' => by rw [hK_bstar]; exact hb7 h7')
  refine ⟨?_, fun h14 => ?_⟩
  · have h := hbands.2.2.2.2.1 (by omega); rw [hK_div, hK_bstar] at h; exact h
  · have h := hbands.2.2.2.2.2.2.1 h14; rw [hK_div, hK_bstar] at h; exact h
private lemma excessSum_add_len_le_drop_add_mul {b' : List ℕ} {k T : ℕ}
    (hpos : ∀ x ∈ b', 1 ≤ x) (hanti : b'.Pairwise (· ≥ ·))
    (hhead : ∀ h : 0 < b'.length, b'[0]'h ≤ T) :
    excessSum b' + b'.length ≤ (excessSum (b'.drop k) + (b'.drop k).length) + k * T := by
  have hex_app : ∀ L₁ L₂ : List ℕ, excessSum (L₁ ++ L₂) = excessSum L₁ + excessSum L₂ := fun L₁ L₂ => by
    unfold excessSum
    calc ∑ i : Fin (L₁ ++ L₂).length, ((L₁ ++ L₂)[i] - 1)
        = ∑ i : Fin (L₁.length + L₂.length), ((L₁ ++ L₂)[i.val]'(by rw [List.length_append]; exact i.isLt) - 1) :=
            Finset.sum_equiv (finCongr (List.length_append)) (fun _ => by simp) (fun i _ => by simp)
      _ = (∑ i : Fin L₁.length, ((L₁ ++ L₂)[i.val]'(by rw [List.length_append]; omega) - 1)) +
          (∑ i : Fin L₂.length, ((L₁ ++ L₂)[L₁.length + i.val]'(by rw [List.length_append]; omega) - 1)) :=
            Fin.sum_univ_add _
      _ = (∑ i : Fin L₁.length, (L₁[i] - 1)) + (∑ i : Fin L₂.length, (L₂[i] - 1)) := by
            congr 1
            · exact Finset.sum_congr rfl (fun i _ => by simp [List.getElem_append_left i.isLt])
            · exact Finset.sum_congr rfl (fun i _ => by simp [List.getElem_append_right (Nat.le_add_right ..)])
  set L := b'.take k
  have hsplit : b' = L ++ b'.drop k := (List.take_append_drop k b').symm
  have hL_len : L.length ≤ k := List.length_take_le k b'
  have hL_le : ∀ i : Fin L.length, L[i] ≤ T := fun i => by
    have hi_lt : i.val < b'.length := by
      have h1 : L.length = min k b'.length := List.length_take
      omega
    have h1 : L[i] = b'[i.val]'hi_lt := List.getElem_take
    rw [h1]
    have hbpos : 0 < b'.length := by omega
    by_cases hi0 : i.val = 0
    · simp [hi0]; exact hhead hbpos
    · have := List.pairwise_iff_getElem.mp hanti 0 i.val hbpos hi_lt (by omega)
      have := hhead hbpos; omega
  have htake : excessSum L + L.length ≤ L.length * T := by
    calc excessSum L + L.length
        = (∑ i : Fin L.length, (L[i] - 1)) + ∑ _i : Fin L.length, 1 := by simp [excessSum]
      _ = ∑ i : Fin L.length, (L[i] - 1 + 1) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ _i : Fin L.length, T := Finset.sum_le_sum (fun i _ => by
            have := hpos L[i] (List.mem_of_mem_take (List.getElem_mem i.isLt))
            have := hL_le i; omega)
      _ = L.length * T := by simp
  have hmul : L.length * T ≤ k * T := Nat.mul_le_mul_right T hL_len
  conv_lhs => rw [hsplit, hex_app, List.length_append]
  omega
private lemma gap2_k0_nonu_regime3 {N D w bstar save_D Y d z : ℕ}
    {G : SimpleGraph (Fin N)}
    (hD6 : 6 ≤ D) (hD12 : D ≤ 12) (hw : D + 1 ≤ w)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1) (hz1 : 1 ≤ z) (hz_lt : z < w) (hd : d ≤ 2 * z)
    {a b ax bx : List ℕ} (hax : IsValidSeq ax) (hbx : IsValidSeq bx)
    (hArr_x : Arrows G (starForestL ax) (starForestL bx))
    {δ : ℕ} (hax_drop : a.drop δ = ax) (hbx_drop : bx.drop δ = b)
    (hbxD : 1 ≤ countGe bx D) (hcD_le : countGe bx D ≤ δ)
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hK_odd : K_star.card = 2 * w + 1)
    (hK_bstar : bdryDef G D K_star = bstar)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (ha_len_eq : a.length = (∑ K ∈ Ks₁, K.card / 2) + (w - z))
    (hb'_pos : 0 < (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hb'_head : D / 2 + 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card))[0]'hb'_pos)
    (hYd_le : (Y + d) + ((deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard +
      matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X)) ≤
      excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hsave_def : (∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card +
      (w - z) - (ax.length + countGe bx D) ≤ save_D)
    (hY_I1 : Y ≤ 2 * z * (D / 2 - 1) + (z + 1) * (D - 2 - D / 2) + bstar + d)
    (hY_I2 : (D / 2 + 1) * Y ≤ 2 * (z + 1) * (D - 2 - D / 2) + 2 * bstar +
      (D / 2 - 1) * (w + z + 2 + bstar) + (D / 2 + 1) * d)
    (hI3_0 : Y + d ≤ w + z + 2) :
    Y ≤ D * z + D + save_D := by
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
  set M := W₂ + X.card
  set b' := b.drop M
  set H := deleteVertsEdges (delIntEdgesList G Ks) X
  have hK_div : K_star.card / 2 = w := by omega
  have hax_len_eq : ax.length = a.length - δ := by rw [← hax_drop, List.length_drop]
  by_cases hsmall_ax : ax.length ≤ W₁
  · have hsmall : w - z ≤ gap2Q w bstar D + save_D := by
      by_cases hD6eq : D = 6
      · subst hD6eq
        have h6 := shiftFam_k0_D_Cb_D6_small_ax hax hbx hArr_x hdisj hcomp (fun K hKm => hbdry7 K hKm (by omega))
          hbdry_deg hK hK_div hKs₁ hH_deg hsmall_ax
        change ax.length + countGe bx 6 - 1 ≤ W₁ + W₂ + X.card + gap2Q w (bdryDef G 6 K_star) 6 - 1 at h6
        rw [hK_bstar] at h6
        have hpos : 2 ≤ ax.length + countGe bx 6 := by have := isValidSeq_length_pos hax; omega
        omega
      · have h7 := shiftFam_k0_D_Cb_small_ax_ge7 (by omega) hax hbx hArr_x hdisj hcomp hbdry_le hbdry7
          hbdry_deg hK hK_div hKs₁ hH_deg hsmall_ax
        change ax.length + countGe bx D - 1 ≤ W₁ + W₂ + X.card + gap2Q w (bdryDef G D K_star) D - 1 at h7
        rw [hK_bstar] at h7
        have hpos : 2 ≤ ax.length + countGe bx D := by have := isValidSeq_length_pos hax; omega
        omega
    exact gap2_k0_nonu_arith_6_12_small hD6 hD12 hw hb hb7 hz1 hz_lt hd hY_I1 hY_I2 hI3_0 hsmall
  · push Not at hsmall_ax
    set r := ax.length - W₁
    have hr1 : 1 ≤ r := by omega
    have hrw : r ≤ w := by omega
    have hax_len : ax.length = W₁ + r := by omega
    have hdom_ax := arrows_dom_ax_upper (by omega) hax hbx hArr_x hbxD hdisj hcomp hbdry_le hK hKs₁ hH_deg
    have hvb := ax_bx_star_vertex_bound hax hbx hArr_x hK hK_odd hKs₁ (X := X) hr1 hrw hax_len
    have hlow := bx_drop_excess_lower (D := D) (T := D / 2) (M := M) (δ := δ) hbx hbx_drop hcD_le hb'_pos hb'_head
    have hdom_band := domNumOn_band_6_12 hD6 hD12 (hcomp K_star hK) hK_div hK_bstar hb hb7
    have hdom_sum : w - z ≤ M + δ + domNumOn G K_star := by
      change ax.length ≤ W₁ + W₂ + X.card + domNumOn G K_star at hdom_ax; omega
    have hI3_all : Y + d + (countGe bx D - M) * D + (δ - (countGe bx D - M)) * (D / 2 + 1) ≤ w + z + 2 := by
      change excessSum (bx.drop M) + 2 * (bx.drop M).length ≤ (2 * w + 2 - r) + H.edgeSet.ncard + matchingNum H at hvb
      change (excessSum b' + 2 * b'.length) + (countGe bx D - M) * (D + 1) +
        (δ - (countGe bx D - M)) * (D / 2 + 2) ≤ excessSum (bx.drop M) + 2 * (bx.drop M).length at hlow
      change (Y + d) + (H.edgeSet.ncard + matchingNum H) ≤ excessSum b' + 2 * b'.length at hYd_le
      have hmul_c : (countGe bx D - M) * (D + 1) = (countGe bx D - M) * D + (countGe bx D - M) := by ring
      have hmul_d : (δ - (countGe bx D - M)) * (D / 2 + 2) = (δ - (countGe bx D - M)) * (D / 2 + 1) + (δ - (countGe bx D - M)) := by ring
      have h2w : 2 * w + 2 - r = w + z + 2 + δ := by omega
      rw [h2w] at hvb; omega
    by_cases hcm : countGe bx D ≤ M
    · have h0 : countGe bx D - M = 0 := by omega
      rw [h0, Nat.zero_mul, add_zero, Nat.sub_zero] at hI3_all
      exact gap2_k0_nonu_arith_6_12_cm hD6 hD12 hw hb hb7 hz1 hz_lt hd hY_I1 hY_I2 hI3_all
        hdom_sum (by omega) hdom_band
    · set rc := countGe bx D - M
      set u := δ - countGe bx D
      have hsub : δ - rc = M + u := by omega
      rw [hsub] at hI3_all
      exact gap2_k0_nonu_arith_6_12_mc hD6 hD12 hw hb hb7 hz1 hz_lt hd hY_I1 hY_I2 hI3_all
        (by omega) (by omega) hdom_band
theorem gap2_k0_both_fit_Ma_max_nonu_close {N D w a₁ b₁ bstar bonus save_D : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (ha₁ : 3 ≤ a₁) (_hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hb : 3 * bstar ≤ D - 1) (hb7 : D ≤ 7 → bstar ≤ 1)
    {a b ax bx : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hax : IsValidSeq ax) (hbx : IsValidSeq bx)
    (ha3 : 3 ≤ a[0]'(isValidSeq_length_pos ha))
    (hArr : Arrows G (starForestL a) (starForestL b))
    (hArr_x : Arrows G (starForestL ax) (starForestL bx))
    {δ : ℕ} (hax_drop : a.drop δ = ax) (hbx_drop : bx.drop δ = b)
    (hbxD : 1 ≤ countGe bx D) (hcD_le : countGe bx D ≤ δ)
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hK_odd : K_star.card = 2 * w + 1)
    (hK_bstar : bdryDef G D K_star = bstar)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (hb_le : ∀ y ∈ b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card), y ≤ b₁)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (hs_pos : 1 ≤ (a.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (ht_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hnonu : matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X) ≤
      (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hbonus_cg : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (D - 1) ≤ bonus)
    (hsave_def : (∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card +
      (a.drop (∑ K ∈ Ks₁, K.card / 2)).length - (ax.length + countGe bx D) ≤ save_D) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    D * a'.length + (excessSum b' + b'.length) - D - save_D ≤ D * w + H.edgeSet.ncard + bonus := by
  intro W₁ W₂ a' b' H
  change a'.length ≤ w at hs
  change 1 ≤ a'.length at hs_pos
  change 1 ≤ b'.length at ht_pos
  change matchingNum H ≤ b'.length at hnonu
  change countGe b' (D - 1) ≤ bonus at hbonus_cg
  change W₁ + W₂ + X.card + a'.length - (ax.length + countGe bx D) ≤ save_D at hsave_def
  set M := W₂ + X.card
  set z := w - a'.length
  set T := D / 2
  have hK_div : K_star.card / 2 = w := by omega
  have hK_odd_div : K_star.card = 2 * (K_star.card / 2) + 1 := by omega
  have hKs₁_odd : ∀ K ∈ Ks₁, K.card = 2 * (K.card / 2) + 1 := fun K hK1 => by
    have hKm : K ∈ Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase (hKs₁ hK1))
    have := oddDegDComp_card_eq (hcomp K hKm); omega
  have hs_eq : a'.length = w - z := by omega
  have hz_lt : z < w := by omega
  have hK_bdry : ∑ v ∈ K_star, (delIntEdgesList G Ks).degree v ≤ bstar := by
    rw [← hK_bstar]; exact hbdry_deg K_star hK
  by_cases hz0 : z = 0
  · have hsup := (super_isolation_k0_p2z ha hb_val ha3 hArr hdisj hK hK_odd_div hKs₁ hKs₁_odd (X := X)
      (z := 0) hs_pos (by change a'.length = K_star.card / 2 - 0; omega) (by omega)).1
    change excessSum (b'.drop (2 * 0)) + (b'.drop (2 * 0)).length ≤ H.edgeSet.ncard at hsup
    rw [Nat.mul_zero, List.drop_zero] at hsup
    have : D * a'.length = D * w := by rw [show a'.length = w by omega]
    omega
  have hz1 : 1 ≤ z := by omega
  have hsup := super_isolation_k0_p2z ha hb_val ha3 hArr hdisj hK hK_odd_div hKs₁ hKs₁_odd (X := X)
    (z := z) hs_pos (by change a'.length = K_star.card / 2 - z; omega) (by omega)
  have hb'_pos : 0 < b'.length := by omega
  by_cases hhead : b'[0]'hb'_pos ≤ T
  · have hsup1 : excessSum (b'.drop (2 * z)) + (b'.drop (2 * z)).length ≤ H.edgeSet.ncard := hsup.1
    have htake := excessSum_add_len_le_drop_add_mul (b' := b') (k := 2 * z) (T := T)
      (fun x hx => hb_val.2.1 x (List.mem_of_mem_drop hx)) hb_val.2.2.drop (fun _ => hhead)
    have hDz : D * a'.length + D * z = D * w := by rw [← Nat.mul_add]; congr 1; omega
    have h2zT : 2 * z * T ≤ D * z := by
      have h2T : 2 * T ≤ D := Nat.mul_div_le D 2
      have := Nat.mul_le_mul_right z h2T; linarith
    omega
  push Not at hhead
  have hd_le_2z : b'.length - matchingNum H ≤ 2 * z := by
    by_cases hbd_pos : 0 < (b'.drop (2 * z)).length
    · obtain ⟨c₁⟩ := hsup.2.2 hbd_pos
      have hbd_val : IsValidSeq (b'.drop (2 * z)) :=
        ⟨List.ne_nil_of_length_pos hbd_pos,
         fun x hx => hb_val.2.1 x (List.mem_of_mem_drop (List.mem_of_mem_drop hx)),
         hb_val.2.2.drop.drop⟩
      have hnu_ge : (b'.drop (2 * z)).length ≤ matchingNum H := length_le_matchingNum_of_copy hbd_val c₁
      rw [List.length_drop] at hnu_ge; omega
    · rw [List.length_drop] at hbd_pos; omega
  set d := b'.length - matchingNum H
  have hmc := maxCut_kstar_combined_bounds (b_max := D - 1) hD ha hb_val hArr hK hK_odd
    (fun v hv => le_of_eq ((hcomp K_star hK).hdeg_G v hv)) hK_bdry hKs₁ (X := X)
    hs_pos hs_eq hz_lt (fun y hy => le_trans (hb_le y hy) (by omega)) hsup.2.2
  have hmc1 : matchingNum H + excessSum b' ≤ H.edgeSet.ncard + 2 * z * (T - 1) +
      (z + 1) * (D - 2 - T) + countGe b' (D - 1) + bstar := by
    have h := hmc.1; omega
  have hmc2 : (T + 1) * (matchingNum H + excessSum b') ≤ (T + 1) * H.edgeSet.ncard +
      2 * (z + 1) * (D - 2 - T) + 2 * countGe b' (D - 1) + 2 * bstar + (T - 1) * (w + z + 2 + bstar) := by
    have h := hmc.2; omega
  set Y := (excessSum b' + b'.length) - (H.edgeSet.ncard + bonus)
  have hY_I1 : Y ≤ 2 * z * (T - 1) + (z + 1) * (D - 2 - T) + bstar + d := by omega
  have hY_I2 : (T + 1) * Y ≤ 2 * (z + 1) * (D - 2 - T) + 2 * bstar +
      (T - 1) * (w + z + 2 + bstar) + (T + 1) * d := by
    by_cases hle : excessSum b' + b'.length ≤ H.edgeSet.ncard + bonus
    · have hY0 : Y = 0 := by omega
      rw [hY0, mul_zero]; exact Nat.zero_le _
    · have hmul1 : (T + 1) * (b'.length + excessSum b') ≤
          (T + 1) * (matchingNum H + excessSum b') + (T + 1) * d := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (T + 1) (by omega)
      have hadd : Y + (H.edgeSet.ncard + bonus) = excessSum b' + b'.length := by omega
      have hm : (T + 1) * Y + (T + 1) * H.edgeSet.ncard + (T + 1) * bonus = (T + 1) * (b'.length + excessSum b') := by
        calc (T + 1) * Y + (T + 1) * H.edgeSet.ncard + (T + 1) * bonus
            = (T + 1) * (Y + (H.edgeSet.ncard + bonus)) := by ring
          _ = (T + 1) * (b'.length + excessSum b') := by rw [hadd, add_comm (excessSum b')]
      have h2b : 2 * bonus ≤ (T + 1) * bonus := Nat.mul_le_mul_right bonus (by omega)
      omega
  have hI3_0 : Y + d ≤ w + z + 2 := by
    have ha_len : a.length = W₁ + a'.length := by
      have : a'.length = a.length - W₁ := List.length_drop; omega
    have hvb := ax_bx_star_vertex_bound ha hb_val hArr hK hK_odd hKs₁ (X := X) hs_pos hs ha_len
    change excessSum b' + 2 * b'.length ≤ (2 * w + 2 - a'.length) + H.edgeSet.ncard + matchingNum H at hvb
    have h2w : 2 * w + 2 - a'.length = w + z + 2 := by omega
    dsimp only [Y, d]; omega
  have hDz : D * a'.length + D * z = D * w := by rw [← Nat.mul_add]; congr 1; omega
  have hY_goal : Y ≤ D * z + D + save_D →
      D * a'.length + (excessSum b' + b'.length) - D - save_D ≤ D * w + H.edgeSet.ncard + bonus := fun hY => by omega
  apply hY_goal
  clear hsup hmc hmc1 hmc2 hK_bdry hK_odd_div hKs₁_odd hDz hY_goal
  by_cases hY0 : Y = 0
  · omega
  by_cases hD5 : D = 5
  · subst hD5; have := hb7 (by omega); norm_num [T] at hY_I1; omega
  by_cases hD13 : 13 ≤ D
  · have hdom_D := shiftFam_k0_D_Cb_dom_bound (by omega) hax hbx hArr_x hbxD hdisj hcomp hbdry_le hbdry7 hbdry_deg
      hK hK_div hKs₁ hH_deg
    have hsave_dom : w - z ≤ domNumOn G K_star + gap2Q w bstar D + save_D := by
      change ax.length + countGe bx D - 1 ≤ W₁ + W₂ + X.card + domNumOn G K_star + gap2Q w (bdryDef G D K_star) D - 1 at hdom_D
      rw [hK_bstar] at hdom_D
      have hpos : 2 ≤ ax.length + countGe bx D := by have := isValidSeq_length_pos hax; omega
      omega
    obtain ⟨hd10, hd14⟩ := domNumOn_band_ge13 hD13 (hcomp K_star hK) hK_div hK_bstar hb hb7
    exact gap2_k0_nonu_arith_ge13 hD13 hw hb hz1 hd_le_2z hY_I1 hY_I2 hI3_0 hsave_dom hd10 hd14
  have ha_len_eq : a.length = W₁ + (w - z) := by
    have : a'.length = a.length - W₁ := List.length_drop; omega
  have hYd_le : (Y + d) + (H.edgeSet.ncard + matchingNum H) ≤ excessSum b' + 2 * b'.length := by
    dsimp only [Y, d] at hY0 ⊢; omega
  have hb'_head' : D / 2 + 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card))[0]'hb'_pos := hhead
  exact gap2_k0_nonu_regime3 (by omega) (by omega) hw hb hb7 hz1 hz_lt hd_le_2z
    hax hbx hArr_x hax_drop hbx_drop hbxD hcD_le hdisj hcomp hbdry_le hbdry7 hbdry_deg
    hK hK_odd hK_bstar hKs₁ hH_deg ha_len_eq hb'_pos hb'_head' hYd_le (by omega)
    hY_I1 hY_I2 hI3_0
end Erdos561
end Mod101
section Mod102
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma arrows_swap {N : ℕ} {G : SimpleGraph (Fin N)} {V V' : Type*} [Fintype V] [Fintype V']
    {A : SimpleGraph V} {B : SimpleGraph V'}
    (h : Arrows G A B) : Arrows G B A :=
  arrows_symm h
lemma hasABColoring_swap {N : ℕ} {H : SimpleGraph (Fin N)} {α β : ℕ}
    (h : HasABColoring H α β) : HasABColoring H β α :=
  hasABColoring_symm h
lemma tauAB_swap {N : ℕ} (H : SimpleGraph (Fin N)) (α β : ℕ) :
    tauAB H α β = tauAB H β α :=
  tauAB_comm H α β
lemma arrows_deleteVerts_drop {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    (X : Finset (Fin N)) :
    Arrows (deleteVertsEdges G X) (starForestL a) (starForestL (b.drop X.card)) := by
  intro R hRle
  have hRleG : R ≤ G := le_trans hRle (deleteVertsEdges_le G X)
  rcases hArr R hRleG with hred | hblue
  · exact Or.inl hred
  · right
    obtain ⟨c⟩ := hblue
    let I_X := Finset.univ.filter (fun i : Fin b.length => ∃ l : Fin (b[i] + 1), c ⟨i, l⟩ ∈ X)
    have hIX_le : I_X.card ≤ X.card := stars_touching_le_card c X
    let J := Finset.univ \ I_X
    have hJ_card : (b.drop X.card).length ≤ J.card := by
      have hpart : J.card + I_X.card = b.length := by
        simpa [J] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I_X)
      rw [List.length_drop]; omega
    exact isContained_drop_of_good_stars hb c X.card J hJ_card (fun i hi l => by
      have hnotX : i ∉ I_X := (Finset.mem_sdiff.mp hi).2
      have hBadj : (G \ R).Adj (c ⟨i, 0⟩) (c ⟨i, l.succ⟩) :=
        c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun r => b[r]) i l)
      have hxNotX : c ⟨i, 0⟩ ∉ X := fun hx => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hx⟩)
      have hyNotX : c ⟨i, l.succ⟩ ∉ X := fun hy => hnotX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.succ, hy⟩)
      exact ⟨⟨hBadj.1, hxNotX, hyNotX⟩, hBadj.2⟩)
lemma delIntEdgesList_deleteVerts_eq {N : ℕ} (G : SimpleGraph (Fin N))
    (Ks : List (Finset (Fin N))) (X : Finset (Fin N)) :
    deleteVertsEdges (delIntEdgesList (deleteVertsEdges G X) Ks) ∅ =
      deleteVertsEdges (delIntEdgesList G Ks) X := by
  ext x y
  simp only [deleteVertsEdges, Finset.notMem_empty, not_false_eq_true, and_true,
    delIntEdgesList_adj_iff]
  tauto
lemma delIntEdgesList_deleteVerts_deg_le {N : ℕ} (G : SimpleGraph (Fin N))
    (Ks : List (Finset (Fin N))) (X K_star : Finset (Fin N)) :
    ∑ x ∈ K_star, (delIntEdgesList (deleteVertsEdges G X) Ks).degree x ≤
      ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x := by
  refine Finset.sum_le_sum (fun x _ => ?_)
  rw [← (delIntEdgesList (deleteVertsEdges G X) Ks).card_neighborFinset_eq_degree,
      ← (delIntEdgesList G Ks).card_neighborFinset_eq_degree]
  refine Finset.card_le_card (fun y hy => ?_)
  rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hy ⊢
  exact ⟨hy.1.1, hy.2⟩
private lemma sdiff_sdiff_eq_of_subset {α : Type*} [DecidableEq α] {A B : Finset α} (h : B ⊆ A) :
    A \ (A \ B) = B := by
  ext x; simp only [Finset.mem_sdiff]; constructor
  · rintro ⟨hxA, hnot⟩; by_contra hxB; exact hnot ⟨hxA, hxB⟩
  · intro hxB; exact ⟨h hxB, fun h' => h'.2 hxB⟩
theorem nu_vertex_isolation_symm {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hb'_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hnu_lt : matchingNum (deleteVertsEdges (delIntEdgesList G Ks) X) <
      (a.drop (∑ K ∈ Ks₁, K.card / 2)).length) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    excessSum b' + 2 * b'.length + a'.length ≤ K_star.card + 1 + matchingNum H ∧
      excessSum b' + 2 * b'.length ≤ K_star.card := by
  intro W₁ W₂ a' b' H
  have hXlt : X.card < b.length := by rw [List.length_drop] at hb'_pos; omega
  have hbX_val : IsValidSeq (b.drop X.card) := isValidSeq_drop hb X.card hXlt
  have hArr' : Arrows (deleteVertsEdges G X) (starForestL (b.drop X.card)) (starForestL a) :=
    arrows_swap (arrows_deleteVerts_drop hb hArr X)
  have hdrop_b : (b.drop X.card).drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) = b' := by
    dsimp only [b', W₂]; rw [List.drop_drop, add_comm]
  have hdrop_a : a.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ ((Ks.toFinset.erase K_star) \ Ks₁), K.card / 2) +
      (∅ : Finset (Fin N)).card) = a' := by
    rw [sdiff_sdiff_eq_of_subset hKs₁]; simp [a', W₁]
  have hH_eq := delIntEdgesList_deleteVerts_eq G Ks X
  have h := nu_vertex_isolation hbX_val ha hArr' hK (Ks₁ := (Ks.toFinset.erase K_star) \ Ks₁)
    Finset.sdiff_subset (X := ∅) (by rw [hdrop_b]; exact hb'_pos) (by rw [hH_eq, hdrop_a]; exact hnu_lt)
  dsimp only at h
  rw [hdrop_b, hdrop_a, hH_eq] at h
  exact h
theorem u43_m_obstruction_symm {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {h : ℕ} (hh : 2 ≤ h)
    (hb'_h : 1 ≤ countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) h)
    (hnot : K_star.card < excessSum (a.drop (∑ K ∈ Ks₁, K.card / 2)) +
      2 * (a.drop (∑ K ∈ Ks₁, K.card / 2)).length) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe b' h + a'.length ≤ starPackCap a' K_star.card + 1 + tauAB H 0 (h - 1) := by
  intro W₁ W₂ a' b' H
  have hb'_pos : 1 ≤ b'.length := by
    have hcg : countGe b' h ≤ b'.length := by
      rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b'.length => h ≤ b'[i]))
    have hb'_h' : 1 ≤ countGe b' h := hb'_h
    omega
  have hXlt : X.card < b.length := by dsimp only [b'] at hb'_pos; rw [List.length_drop] at hb'_pos; omega
  have hbX_val : IsValidSeq (b.drop X.card) := isValidSeq_drop hb X.card hXlt
  have hArr' : Arrows (deleteVertsEdges G X) (starForestL (b.drop X.card)) (starForestL a) :=
    arrows_swap (arrows_deleteVerts_drop hb hArr X)
  have hdrop_b : (b.drop X.card).drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) = b' := by
    dsimp only [b', W₂]; rw [List.drop_drop, add_comm]
  have hdrop_a : a.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ ((Ks.toFinset.erase K_star) \ Ks₁), K.card / 2) +
      (∅ : Finset (Fin N)).card) = a' := by
    rw [sdiff_sdiff_eq_of_subset hKs₁]; simp [a', W₁]
  have hH_eq := delIntEdgesList_deleteVerts_eq G Ks X
  have hres := u43_m_obstruction hbX_val ha hArr' hK (Ks₁ := (Ks.toFinset.erase K_star) \ Ks₁)
    Finset.sdiff_subset (X := ∅) hh (by rw [hdrop_b]; exact hb'_h) (by rw [hdrop_a]; exact hnot)
  dsimp only at hres
  rw [hdrop_b, hdrop_a, hH_eq] at hres
  rwa [tauAB_swap H (h - 1) 0] at hres
theorem lemma43_q_obstruction_symm {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)} {bstar u v : ℕ}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 1 ≤ u) (hv : 2 ≤ v)
    (hgt : gap2Q (K_star.card / 2) bstar v <
      countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) v)
    (ha'_u : 1 ≤ countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) u) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    countGe b' v + countGe a' u ≤ gap2Q (K_star.card / 2) bstar v + 1 + tauAB H (u - 1) (v - 1) := by
  intro W₁ W₂ a' b' H
  have hb'_pos : 1 ≤ b'.length := by
    have hcg : countGe b' v ≤ b'.length := by
      rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b'.length => v ≤ b'[i]))
    have hgt' : gap2Q (K_star.card / 2) bstar v < countGe b' v := hgt
    omega
  have hXlt : X.card < b.length := by dsimp only [b'] at hb'_pos; rw [List.length_drop] at hb'_pos; omega
  have hbX_val : IsValidSeq (b.drop X.card) := isValidSeq_drop hb X.card hXlt
  have hArr' : Arrows (deleteVertsEdges G X) (starForestL (b.drop X.card)) (starForestL a) :=
    arrows_swap (arrows_deleteVerts_drop hb hArr X)
  have hdrop_b : (b.drop X.card).drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) = b' := by
    dsimp only [b', W₂]; rw [List.drop_drop, add_comm]
  have hdrop_a : a.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ ((Ks.toFinset.erase K_star) \ Ks₁), K.card / 2) +
      (∅ : Finset (Fin N)).card) = a' := by
    rw [sdiff_sdiff_eq_of_subset hKs₁]; simp [a', W₁]
  have hH_eq := delIntEdgesList_deleteVerts_eq G Ks X
  have hbstar' := le_trans (delIntEdgesList_deleteVerts_deg_le G Ks X K_star) hbstar
  have hres := lemma43_q_obstruction hbX_val ha hArr' hK (Ks₁ := (Ks.toFinset.erase K_star) \ Ks₁)
    Finset.sdiff_subset (X := ∅) hbstar' hv hu (by rw [hdrop_b]; exact hgt) (by rw [hdrop_a]; exact ha'_u)
  dsimp only at hres
  rw [hdrop_b, hdrop_a, hH_eq] at hres
  rwa [tauAB_swap H (v - 1) (u - 1)] at hres
theorem super_isolation_sib_symm {N : ℕ} {G : SimpleGraph (Fin N)}
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hb'_pos : 1 ≤ (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (hfit : excessSum (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) +
      2 * (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ K_star.card) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    let p_b := K_star.card + 1 - (excessSum b' + 2 * b'.length)
    excessSum (a'.drop p_b) + (a'.drop p_b).length ≤ H.edgeSet.ncard := by
  intro W₁ W₂ a' b' H p_b
  have hXlt : X.card < b.length := by rw [List.length_drop] at hb'_pos; omega
  have hbX_val : IsValidSeq (b.drop X.card) := isValidSeq_drop hb X.card hXlt
  have hArr' : Arrows (deleteVertsEdges G X) (starForestL (b.drop X.card)) (starForestL a) :=
    arrows_swap (arrows_deleteVerts_drop hb hArr X)
  have hdrop_b : (b.drop X.card).drop (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) = b' := by
    dsimp only [b', W₂]; rw [List.drop_drop, add_comm]
  have hdrop_a : a.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ ((Ks.toFinset.erase K_star) \ Ks₁), K.card / 2) +
      (∅ : Finset (Fin N)).card) = a' := by
    rw [sdiff_sdiff_eq_of_subset hKs₁]; simp [a', W₁]
  have hH_eq := delIntEdgesList_deleteVerts_eq G Ks X
  have hres := super_isolation_sib hbX_val ha hArr' hK (Ks₁ := (Ks.toFinset.erase K_star) \ Ks₁)
    Finset.sdiff_subset (X := ∅) (by rw [hdrop_b]; exact hb'_pos) (by rw [hdrop_b]; exact hfit)
  dsimp only at hres
  rw [hdrop_b, hdrop_a, hH_eq] at hres
  exact hres
lemma countGe_antitone_nat (a : List ℕ) {i j : ℕ} (hij : i ≤ j) :
    countGe a j ≤ countGe a i := by
  rw [countGe_eq_card_fin, countGe_eq_card_fin]
  exact Finset.card_le_card (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hij (Finset.mem_filter.mp hk).2⟩)
lemma countGe_eq_zero_of_head_lt {a : List ℕ} (ha : IsValidSeq a) {k : ℕ}
    (hk : a[0]'(isValidSeq_length_pos ha) < k) : countGe a k = 0 := by
  rw [countGe_eq_card_fin, Finset.card_eq_zero]
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  have hle : a[i] ≤ a[0]'(isValidSeq_length_pos ha) := by
    by_cases hi0 : i.val = 0
    · have : i = ⟨0, isValidSeq_length_pos ha⟩ := Fin.ext hi0; rw [this]; exact le_rfl
    · exact List.pairwise_iff_getElem.mp ha.2.2 0 i.val (isValidSeq_length_pos ha) i.isLt (by omega)
  omega
lemma sum_countGe_drop_eq {a : List ℕ} (ha : IsValidSeq a) {W a₁ : ℕ}
    (hhead : a[0]'(isValidSeq_length_pos ha) ≤ a₁) :
    ∑ k ∈ Finset.Icc 1 a₁, countGe (a.drop W) k = excessSum (a.drop W) + (a.drop W).length := by
  by_cases h0 : (a.drop W).length = 0
  · have hnil : a.drop W = [] := List.eq_nil_of_length_eq_zero h0
    rw [hnil]; simp [excessSum, countGe]
  · have ha'_val : IsValidSeq (a.drop W) := isValidSeq_drop ha W (by rw [List.length_drop] at h0; omega)
    refine sum_countGe_eq_excessSum_add_len ha'_val (fun i => ?_)
    have hmem : (a.drop W)[i] ∈ a := List.mem_of_mem_drop (List.getElem_mem _)
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
    have hle : a[j]'hj ≤ a[0]'(isValidSeq_length_pos ha) := by
      by_cases hj0 : j = 0
      · subst hj0; exact le_rfl
      · exact List.pairwise_iff_getElem.mp ha.2.2 0 j (isValidSeq_length_pos ha) hj (by omega)
    omega
end Erdos561
end Mod102
section Mod103
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
structure Branch1Extraction {N : ℕ} (G : SimpleGraph (Fin N)) (D a₁ b₁ : ℕ) where
  α : ℕ
  β : ℕ
  Ks : List (Finset (Fin N))
  X : Finset (Fin N)
  hα : 3 ≤ α
  hβ : 2 ≤ β
  hsum : α + β = D
  hnd : Ks.Nodup
  hdisj : Ks.Pairwise Disjoint
  hne : Ks ≠ []
  hcomp : ∀ K ∈ Ks, LovaszComp G D α β K
  hmultiple : 1 ≤ (Ks.map (bdryDef G D)).sum → 2 ≤ Ks.length
  hbdry3 : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1
  hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1
  hbdry_min : ∀ K ∈ Ks, min a₁ b₁ = 3 → bdryDef G D K ≤ 1
  hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K
  hweight : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum
  htau : tauAB G (a₁ - 1) (b₁ - 1) ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum
  htau_reserve : tauAB G (a₁ - 1) (b₁ - 1) + (D - 1) / 3 ≤
    (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  htau_five_strict : D=5 → tauAB G (a₁-1) (b₁-1) < Ks.length
  htau_count : ∀ B, (∀ K ∈ Ks, max 1 (bdryDef G D K) ≤ B) →
    tauAB G (a₁-1) (b₁-1) ≤ Ks.length ∨
      tauAB G (a₁-1) (b₁-1) ≤ (Ks.length-1)*B ∧ (Even D → D ≤ (β-α)*Ks.length)
  htau_omit : ∀ J ∈ Ks, 2 ≤ Ks.length → tauAB G (a₁ - 1) (b₁ - 1) ≤
    ((Ks.erase J).map (fun K => (D - bdryDef G D K) / 2)).sum
  hbudget : (Ks.map (fun K => max 1 (bdryDef G D K))).sum + Ks.length ≤
    (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  hbudget_min : min a₁ b₁ = 3 → 2 * (Ks.map (fun K => max 1 (bdryDef G D K))).sum ≤
    (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum
  hedges : G.edgeSet.ncard = D * (Ks.map (fun K => (K.card - 1) / 2)).sum +
    (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum + (delIntEdgesList G Ks).edgeSet.ncard
  hdeg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1
  hcover : D * X.card + (deleteVertsEdges (delIntEdgesList G Ks) X).edgeSet.ncard ≤
    (delIntEdgesList G Ks).edgeSet.ncard
lemma Branch1Extraction.oddComponents {N D a₁ b₁ : ℕ} {G : SimpleGraph (Fin N)}
    (e : Branch1Extraction G D a₁ b₁) (K) (hK : K ∈ e.Ks) : OddDegDComp G D K :=
  let hc := e.hcomp K hK
  ⟨hc.hconn, hc.hodd, hc.hge, hc.hge_odd, hc.hdeg_G, hc.hb_le, hc.hb_par⟩
theorem exists_branch1Extraction {N D a₁ b₁ : ℕ} (hD : 5 ≤ D)
    {G : SimpleGraph (Fin N)} (hdeg : ∀ v : Fin N, G.degree v ≤ D)
    (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    (hnoCol0 : ¬ HasABColoring G (a₁ - 1) (b₁ - 1)) :
    Nonempty (Branch1Extraction G D a₁ b₁) := by
  have hnotEE := not_even_even_of_not_hasABColoring (show (a₁ - 1) + (b₁ - 1) = D by omega) hdeg hnoCol0
  have horient : ∃ α β : ℕ, 3 ≤ α ∧ 2 ≤ β ∧ α + β = D ∧
      tauAB G α β = tauAB G (a₁ - 1) (b₁ - 1) ∧
      ¬ HasABColoring G α β ∧
      ((Odd D → Odd α ∧ Even β) ∧ (Even D → Odd α ∧ Odd β ∧ α ≤ β)) ∧
      (min a₁ b₁ = 3 → α = D - 2) := by
    by_cases hD_odd : Odd D
    · by_cases ha_odd : Odd (a₁ - 1)
      · refine ⟨a₁ - 1, b₁ - 1, ?_, by omega, by omega, rfl, hnoCol0,
          ⟨fun _ => ⟨ha_odd, by rcases hD_odd with ⟨p, hp⟩; rcases ha_odd with ⟨q, hq⟩; exact ⟨p - q, by omega⟩⟩,
           fun hEv => absurd hEv (Nat.not_even_iff_odd.mpr hD_odd)⟩, ?_⟩
        · rcases ha_odd with ⟨q, hq⟩; omega
        · intro hm3
          have hb3 : b₁ = 3 := by
            by_contra hne
            have ha3 : a₁ = 3 := by omega
            rcases ha_odd with ⟨q, hq⟩; omega
          omega
      · have ha_ev : Even (a₁ - 1) := Nat.not_odd_iff_even.mp ha_odd
        have hb_odd : Odd (b₁ - 1) := by
          rcases hD_odd with ⟨p, hp⟩; rcases ha_ev with ⟨q, hq⟩; exact ⟨p - q, by omega⟩
        refine ⟨b₁ - 1, a₁ - 1, ?_, by omega, by omega, tauAB_comm G _ _,
          fun h => hnoCol0 ((hasABColoring_comm G _ _).mpr h),
          ⟨fun _ => ⟨hb_odd, ha_ev⟩, fun hEv => absurd hEv (Nat.not_even_iff_odd.mpr hD_odd)⟩, ?_⟩
        · rcases hb_odd with ⟨q, hq⟩; omega
        · intro hm3
          have ha3 : a₁ = 3 := by
            by_contra hne
            have hb3 : b₁ = 3 := by omega
            rcases hb_odd with ⟨q, hq⟩; omega
          omega
    · have hD_ev : Even D := Nat.not_odd_iff_even.mp hD_odd
      have ha_odd : Odd (a₁ - 1) := by
        by_contra hno; have ha_ev := Nat.not_odd_iff_even.mp hno
        have hb_ev : Even (b₁ - 1) := by rcases hD_ev with ⟨p, hp⟩; rcases ha_ev with ⟨q, hq⟩; exact ⟨p - q, by omega⟩
        exact hnotEE ⟨ha_ev, hb_ev⟩
      have hb_odd : Odd (b₁ - 1) := by
        rcases hD_ev with ⟨p, hp⟩; rcases ha_odd with ⟨q, hq⟩; exact ⟨p - q - 1, by omega⟩
      have hm3_imp : min a₁ b₁ = 3 → False := fun hm3 => by
        rcases ha_odd with ⟨q1, hq1⟩; rcases hb_odd with ⟨q2, hq2⟩; omega
      by_cases hle : a₁ ≤ b₁
      · refine ⟨a₁ - 1, b₁ - 1, by rcases ha_odd with ⟨q, hq⟩; omega, by omega, by omega, rfl, hnoCol0,
          ⟨fun hO => absurd hO hD_odd, fun _ => ⟨ha_odd, hb_odd, by omega⟩⟩, fun h => False.elim (hm3_imp h)⟩
      · refine ⟨b₁ - 1, a₁ - 1, by rcases hb_odd with ⟨q, hq⟩; omega, by omega, by omega, tauAB_comm G _ _,
          fun h => hnoCol0 ((hasABColoring_comm G _ _).mpr h),
          ⟨fun hO => absurd hO hD_odd, fun _ => ⟨hb_odd, ha_odd, by omega⟩⟩, fun h => False.elim (hm3_imp h)⟩
  obtain ⟨α, β, hα3, hβ2, hαβ, htau_eq, hnoCol, hpar, hm3_α⟩ := horient
  obtain ⟨Ks, hreserve, hnd, hdisj, hKne, hcomp, hrem_col, he_del, _, _, _, _, _, hmultiple⟩ :=
    iterated_lovasz_extraction_with_omit_reserve G D α β (by omega) (by omega) (by omega) hαβ hdeg hnoCol hpar
  obtain ⟨X, hH_deg, _, he_X⟩ := greedy_deg_extract (delIntEdgesList G Ks) D (by omega)
  have hbdry3 : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1 := fun K hK => by
    have := (branch1_lovaszComp_bounds hD hα3 (hcomp K hK)).1; omega
  have hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1 := fun K hK h7 => by
    have h1 := hbdry3 K hK; have h2 := (hcomp K hK).hb_par; omega
  have hbdry_m3 : ∀ K ∈ Ks, min a₁ b₁ = 3 → bdryDef G D K ≤ 1 := fun K hK hm3 => by
    have h1 := (hcomp K hK).hab_lt; rw [hm3_α hm3] at h1
    by_contra hgt; push Not at hgt
    have : 2 * (D - 2) ≤ (D - 2) * bdryDef G D K := by
      rw [mul_comm]; exact Nat.mul_le_mul_left (D - 2) (by omega)
    omega
  have hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K := fun K hK => by
    unfold bdryDef
    refine Finset.sum_le_sum (fun v hv => ?_)
    have hle : (delIntEdgesList G Ks).degree v ≤ (delIntEdges G K).degree v := by
      rw [← (delIntEdgesList G Ks).card_neighborFinset_eq_degree,
          ← (delIntEdges G K).card_neighborFinset_eq_degree]
      refine Finset.card_le_card (fun w hw => ?_)
      rw [mem_neighborFinset, delIntEdgesList_adj_iff] at hw
      rw [mem_neighborFinset, delIntEdges_adj]
      exact ⟨hw.1, fun ⟨h1, h2⟩ => hw.2 K hK ⟨h1, h2⟩⟩
    have hsp := delIntEdges_degree_inside G K v hv
    rw [(hcomp K hK).hdeg_G v hv] at hsp
    omega
  have hw_eq : (Ks.map (fun K => K.card / 2)).sum = (Ks.map (fun K => (K.card - 1) / 2)).sum := by
    congr 1; refine List.map_congr_left (fun K hK => by have := lovaszComp_card_eq (hcomp K hK); omega)
  have htau_ub : tauAB G (a₁ - 1) (b₁ - 1) ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum := by
    rw [← htau_eq]; exact tauAB_le_sum_max_one_bdry Ks hdisj hcomp hrem_col
  obtain ⟨L, hsub, hcol, hreserve, reserveOmit, spare⟩ := hreserve hα3 hD
  have htau_reserve := (Nat.add_le_add_right
    (tauAB_le_sum_max_one_bdry L (hdisj.sublist hsub)
      (fun K hK => hcomp K (hsub.subset hK)) hcol) ((D - 1) / 3)).trans hreserve
  rw [htau_eq] at htau_reserve
  have htau_omit (J) (mem : J∈Ks) (two : 2≤Ks.length) : tauAB G (a₁-1) (b₁-1) ≤
      ((Ks.erase J).map (fun K=>(D-bdryDef G D K)/2)).sum := by
    have bound := reserveOmit J mem two
    have pay := tauAB_le_sum_max_one_bdry L (hdisj.sublist hsub)
      (fun K hK => hcomp K (hsub.subset hK)) hcol
    rw [htau_eq] at pay
    have credit : (Ks.map (fun K=>(D-bdryDef G D K)/2)).sum = (D-bdryDef G D J)/2+
        ((Ks.erase J).map (fun K=>(D-bdryDef G D K)/2)).sum :=
      ((List.perm_cons_erase mem).map (fun K=>(D-bdryDef G D K)/2)).sum_eq
    omega
  have htau_five_strict (degree : D=5) : tauAB G (a₁-1) (b₁-1) < Ks.length := by
    have one (K) (mem : K∈Ks) : bdryDef G D K=1 := by
      have l := hbdry7 K mem (by omega)
      have p := (hcomp K mem).hb_par
      omega
    have short : L.length<Ks.length := by
      rcases spare with yes|no
      · exact yes
      · obtain ⟨K,mem⟩ := List.exists_mem_of_ne_nil _ hKne
        have := one K mem
        have := no K mem
        omega
    have charge : L.map (fun K=>max 1 (bdryDef G D K))=L.map (fun _=>1) :=
      List.map_congr_left fun K mem=>by simp [one K (hsub.subset mem)]
    have bound := tauAB_le_sum_max_one_bdry L (hdisj.sublist hsub)
      (fun K hK => hcomp K (hsub.subset hK)) hcol
    rw [htau_eq,charge] at bound
    have le : tauAB G (a₁-1) (b₁-1) ≤ L.length := by simpa using bound
    omega
  have htau_count (B) (cap : ∀ K∈Ks,max 1 (bdryDef G D K)≤B) :
      tauAB G (a₁-1) (b₁-1) ≤ Ks.length ∨
        tauAB G (a₁-1) (b₁-1) ≤ (Ks.length-1)*B ∧ (Even D → D ≤ (β-α)*Ks.length) := by
    by_cases positive : 1 ≤ (Ks.map (bdryDef G D)).sum
    · obtain short | zero := spare
      · right
        have charge (P : List (Finset (Fin N))) (sub : P.Sublist Ks) :
            (P.map (fun Q=>max 1 (bdryDef G D Q))).sum ≤ P.length*B := by
          induction P with
          | nil => simp
          | cons Q P ih =>
            have tail := ih ((List.sublist_cons_self ..).trans sub)
            have head := cap Q (sub.subset (List.mem_cons_self ..))
            simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
            omega
        have pay := tauAB_le_sum_max_one_bdry L (hdisj.sublist hsub)
          (fun K hK => hcomp K (hsub.subset hK)) hcol
        rw [htau_eq] at pay
        exact ⟨pay.trans ((charge L hsub).trans (Nat.mul_le_mul_right _ (by omega))),
          fun even => ((hmultiple positive).2.2 even).2⟩
      · have null : (Ks.map (bdryDef G D)).sum=0 :=
          List.sum_eq_zero (fun _ hx => by obtain ⟨K,mem,rfl⟩:=List.mem_map.mp hx;exact zero K mem)
        omega
    · have zero (Q) (mem : Q∈Ks) : bdryDef G D Q=0 := by
        have := List.le_sum_of_mem (List.mem_map_of_mem (f:=bdryDef G D) mem)
        omega
      have ones : Ks.map (fun K=>max 1 (bdryDef G D K))=Ks.map (fun _=>1) :=
        List.map_congr_left fun Q mem=>by simp [zero Q mem]
      left
      rw [ones] at htau_ub
      simpa using htau_ub
  have hsum_bd := (branch1_Ks_sum_bounds hD hα3 Ks hcomp).1
  have hm3_2e : min a₁ b₁ = 3 → 2 * (Ks.map (fun K => max 1 (bdryDef G D K))).sum ≤
      (Ks.map (fun K => (D - bdryDef G D K) / 2)).sum := fun hm3 => by
    have haux : ∀ L : List (Finset (Fin N)), (∀ K ∈ L, bdryDef G D K ≤ 1 ∧ (D - bdryDef G D K) % 2 = 0) →
        2 * (L.map (fun K => max 1 (bdryDef G D K))).sum ≤ (L.map (fun K => (D - bdryDef G D K) / 2)).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons K L' ih =>
        intro hL
        have hK1 := hL K (List.mem_cons_self ..)
        have hih := ih (fun C hC => hL C (List.mem_cons_of_mem _ hC))
        simp only [List.map_cons, List.sum_cons]; omega
    exact haux Ks (fun K hK => ⟨hbdry_m3 K hK hm3, (hcomp K hK).hb_par⟩)
  exact ⟨{ α, β, Ks, X, hα := hα3, hβ := hβ2, hsum := hαβ, hnd, hdisj, hne := hKne,
           hcomp, hmultiple := fun h => (hmultiple h).1, hbdry3, hbdry7, hbdry_min := hbdry_m3,
           hbdry_deg, hweight := hw_eq, htau := htau_ub, htau_reserve, htau_omit, htau_count, htau_five_strict, hbudget := hsum_bd, hbudget_min := hm3_2e,
           hedges := he_del, hdeg := hH_deg, hcover := he_X }⟩
theorem gap2_k0_gap_split_of_one_in_T {N : ℕ}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d)
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (X : Finset (Fin N))
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (hW1 : layerW (shiftFam n m d S 0) 1 = a_top.length + b_top.length - 1)
    (h1T : ((Ks.map (fun K => K.card / 2)).sum + X.card) +
      layerW (shiftFam n m (d + ((Ks.map (fun K => K.card / 2)).sum + X.card))
        (finsetAdd S (achievableSet Ks X)) 0) 1 < layerW (shiftFam n m d S 0) 1) :
    ∃ K_star ∈ Ks, ∃ Ks₁ ⊆ Ks.toFinset.erase K_star,
      let w := K_star.card / 2
      let W₁ := ∑ K ∈ Ks₁, K.card / 2
      let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
      W₁ + W₂ + w + X.card = (Ks.map (fun K => K.card / 2)).sum + X.card ∧
      X.card + 2 ≤ w ∧
      W₁ + X.card + 2 ≤ a_top.length ∧ a_top.length ≤ W₁ + w ∧
      W₂ + X.card + 2 ≤ b_top.length ∧ b_top.length ≤ W₂ + w ∧
      w + 2 ≤ (a_top.drop W₁).length + (b_top.drop (W₂ + X.card)).length := by
  set w_tot := (Ks.map (fun K => K.card / 2)).sum
  set Δ := w_tot + X.card
  set F' := shiftFam n m (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  have ha_pos := isValidSeq_length_pos ha_val; have hb_pos := isValidSeq_length_pos hb_val
  obtain ⟨_, x0, hx0S, c0, hc0, hx0_a, hx0_b⟩ := mem_shiftFam_iff.mp hmem
  have hc0z : c0 = 0 := by omega
  subst hc0z; dsimp only at hx0_a hx0_b
  rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at hx0_a
  rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hx0_b
  have hx0_le := hS x0 hx0S
  have ha_len : a_top.length = n.length - x0 := by rw [hx0_a, List.length_drop]
  have hb_len : b_top.length = m.length - (d - x0) := by rw [hx0_b, List.length_drop]
  have hmiss : ∀ t_val, t_val ∈ achievableSet Ks X → t_val < a_top.length → Δ - t_val < b_top.length → False := by
    intro t_val ht_ach ht_a ht_b
    have ht_le : t_val ≤ Δ := achievableSet_le_delta hnd ht_ach
    set a1 := n.drop (x0 + t_val)
    set b1 := m.drop (d + Δ - (x0 + t_val))
    have ha1_eq : a1 = a_top.drop t_val := by
      dsimp only [a1]; rw [hx0_a, List.drop_drop, add_comm]
    have hb1_eq : b1 = b_top.drop (Δ - t_val) := by
      have hidx : d + Δ - (x0 + t_val) = (d - x0) + (Δ - t_val) := by omega
      dsimp only [b1]; rw [hx0_b, List.drop_drop, hidx]
    have ha1_len : a1.length = a_top.length - t_val := by rw [ha1_eq, List.length_drop]
    have hb1_len : b1.length = b_top.length - (Δ - t_val) := by rw [hb1_eq, List.length_drop]
    have ha1_ne : a1 ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hb1_ne : b1 ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hmem' : (a1, b1) ∈ F' := mem_shiftFam_iff.mpr
      ⟨⟨ha1_ne, hb1_ne⟩, x0 + t_val, mem_finsetAdd_iff.mpr ⟨x0, hx0S, t_val, ht_ach, rfl⟩, 0, le_rfl,
       by rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))],
       by rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))]⟩
    have hlen' : a1.length + b1.length - 1 ≤ lenFam F' :=
      Finset.le_sup (f := fun p : List ℕ × List ℕ => p.1.length + p.2.length - 1) hmem'
    have hW1' : lenFam F' ≤ layerW F' 1 := by
      unfold layerW
      have hall : Finset.Icc 2 (lenFam F' + 1) ⊆
          (Finset.Icc 2 (lenFam F' + 1)).filter (fun j => 1 ≤ ellFam F' j) := by
        intro j hj; refine Finset.mem_filter.mpr ⟨hj, ?_⟩
        have hF'v := isValidFam_shiftFam hn hm (d + Δ) (finsetAdd S (achievableSet Ks X)) 0
        have hF'ne : F'.Nonempty := ⟨(a1, b1), hmem'⟩
        obtain ⟨q, hq, hqmax⟩ := Finset.exists_mem_eq_sup F' hF'ne (fun p => p.1.length + p.2.length - 1)
        have hq1 := isValidSeq_length_pos (hF'v q hq).1; have hq2 := isValidSeq_length_pos (hF'v q hq).2
        have hj2 := (Finset.mem_Icc.mp hj).1; have hjhi := (Finset.mem_Icc.mp hj).2
        have hlen_eq : lenFam F' = q.1.length + q.2.length - 1 := hqmax
        set i0 := min (q.1.length - 1) (j - 2); set k0 := j - 2 - i0
        have hi0 : i0 < q.1.length := by omega
        have hk0 : k0 < q.2.length := by omega
        have hpos1 : 1 ≤ q.1[i0]'hi0 := isValidSeq_pos (hF'v q hq).1 ⟨i0, hi0⟩
        have hpos2 : 1 ≤ q.2[k0]'hk0 := isValidSeq_pos (hF'v q hq).2 ⟨k0, hk0⟩
        have hle1 := le_ell_of_add (n := fun r => q.1[r]) (m := fun r => q.2[r]) (k := j) ⟨i0, hi0⟩ ⟨k0, hk0⟩ (by simp; omega)
        have hle2 : ellPair q.1 q.2 j ≤ ellFam F' j := Finset.le_sup (f := fun p => ellPair p.1 p.2 j) hq
        change q.1[i0]'hi0 + q.2[k0]'hk0 - 1 ≤ ellPair q.1 q.2 j at hle1
        omega
      calc lenFam F' = (Finset.Icc 2 (lenFam F' + 1)).card := by rw [Nat.card_Icc]; omega
        _ ≤ _ := Finset.card_le_card hall
    omega
  have hsum_all : ∑ K ∈ Ks.toFinset, K.card / 2 = w_tot := List.sum_toFinset _ hnd
  have hΔ_mem : Δ ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨Ks.toFinset, Finset.Subset.refl _, X.card, le_rfl, by rw [hsum_all]⟩
  have h0_mem : 0 ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨∅, Finset.empty_subset _, 0, Nat.zero_le _, by simp⟩
  have ha_le_Δ : a_top.length ≤ Δ := by
    by_contra hgt; push Not at hgt; exact hmiss Δ hΔ_mem hgt (by omega)
  have hb_le_Δ : b_top.length ≤ Δ := by
    by_contra hgt; push Not at hgt; exact hmiss 0 h0_mem ha_pos (by omega)
  have hnot_ach : a_top.length - 1 ∉ achievableSet Ks X := fun h => hmiss (a_top.length - 1) h (by omega) (by omega)
  obtain ⟨K_star, hK, Ks₁, hKs₁, hw_ge, hW1_lt, hW1_gt⟩ :=
    exists_gap_partition_of_not_achievable Ks hnd X (show a_top.length - 1 ≤ w_tot + X.card by omega) hnot_ach
  set w := K_star.card / 2
  set W₁ := ∑ K ∈ Ks₁, K.card / 2
  set W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
  have hW_sum : W₁ + W₂ + w + X.card = Δ := by
    have hK_fin : K_star ∈ Ks.toFinset := List.mem_toFinset.mpr hK
    have h1 : W₂ + W₁ = ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 := Finset.sum_sdiff hKs₁
    have h2 : w + ∑ K ∈ Ks.toFinset.erase K_star, K.card / 2 = w_tot := by
      rw [← hsum_all]; exact Finset.add_sum_erase Ks.toFinset (fun K : Finset (Fin N) => K.card / 2) hK_fin
    omega
  have hW1X_ach : W₁ + X.card ∈ achievableSet Ks X := mem_achievableSet_iff.mpr
    ⟨Ks₁, Finset.Subset.trans hKs₁ (Finset.erase_subset _ _), X.card, le_rfl, rfl⟩
  have hb_le : b_top.length ≤ W₂ + w := by
    by_contra hgt; push Not at hgt
    exact hmiss (W₁ + X.card) hW1X_ach (by omega) (by omega)
  refine ⟨K_star, hK, Ks₁, hKs₁, hW_sum, hw_ge, by omega, by omega, by omega, hb_le, ?_⟩
  rw [List.length_drop, List.length_drop]; omega
lemma gap2_k0_countGe_Dm1_le_bonus {D a₁ b₁ W₂ Xcard e_const sumMax : ℕ}
    (hD : 5 ≤ D) (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (ha_head : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = a₁)
    (hb_head : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = b₁)
    (hWD1_le : layerW (shiftFam n m d S 0) (D + 1) ≤ sumMax)
    (hm3_2e : min a₁ b₁ = 3 → 2 * sumMax ≤ e_const) :
    countGe (b_top.drop (W₂ + Xcard)) (D - 1) ≤ e_const - layerW (shiftFam n m d S 0) (D + 1) := by
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  by_cases hb1_eq : b₁ = D - 1
  · have hm3 : min a₁ b₁ = 3 := by omega
    have h2e := hm3_2e hm3
    have hcg_drop : countGe (b_top.drop (W₂ + Xcard)) (D - 1) ≤ countGe b_top (D - 1) := by
      rw [ns_countGe_drop_antitone hb_val.2.2]; exact Nat.sub_le _ _
    have hcg_a : 1 ≤ countGe a_top a₁ := by
      rw [countGe_eq_card_fin]
      exact Finset.card_pos.mpr ⟨⟨0, isValidSeq_length_pos ha_val⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq ha_head.symm⟩⟩
    have hcg_b : 1 ≤ countGe b_top b₁ := by
      rw [countGe_eq_card_fin]
      exact Finset.card_pos.mpr ⟨⟨0, isValidSeq_length_pos hb_val⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_eq hb_head.symm⟩⟩
    have hWD1_ge : countGe a_top a₁ + countGe b_top b₁ - 1 ≤ layerW (shiftFam n m d S 0) (D + 1) := by
      rw [layerW_eq_sup_singleton hF_val (D + 1) (by omega)]
      refine le_trans ?_ (Finset.le_sup (f := fun q => layerW ({q} : Finset (List ℕ × List ℕ)) (D + 1)) hmem)
      unfold layerW
      have hsub : Finset.Icc 2 (countGe a_top a₁ + countGe b_top b₁) ⊆
          (Finset.Icc 2 (lenFam ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) + 1)).filter
            (fun j => D + 1 ≤ ellFam ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) j) := by
        intro j hj
        have hj2 := (Finset.mem_Icc.mp hj).1; have hjhi := (Finset.mem_Icc.mp hj).2
        have hca_le : countGe a_top a₁ ≤ a_top.length := by
          rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin a_top.length => a₁ ≤ a_top[i]))
        have hcb_le : countGe b_top b₁ ≤ b_top.length := by
          rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b_top.length => b₁ ≤ b_top[i]))
        have hlen_eq : lenFam ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) = a_top.length + b_top.length - 1 := by
          unfold lenFam; simp
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj2, by omega⟩, ?_⟩
        unfold ellFam; simp only [Finset.sup_singleton]
        set i0 := min (countGe a_top a₁ - 1) (j - 2); set k0 := j - 2 - i0
        have hi0 : i0 < a_top.length := by omega
        have hk0 : k0 < b_top.length := by omega
        have hai := (getElem_ge_iff_lt_countGe ha_val.2.2 hi0 a₁).mpr (by omega)
        have hbk := (getElem_ge_iff_lt_countGe hb_val.2.2 hk0 b₁).mpr (by omega)
        have hle_ell := le_ell_of_add (n := fun r => a_top[r]) (m := fun r => b_top[r]) (k := j) ⟨i0, hi0⟩ ⟨k0, hk0⟩ (by simp; omega)
        change a_top[i0]'hi0 + b_top[k0]'hk0 - 1 ≤ ellPair a_top b_top j at hle_ell; omega
      calc countGe a_top a₁ + countGe b_top b₁ - 1 = (Finset.Icc 2 (countGe a_top a₁ + countGe b_top b₁)).card := by
            rw [Nat.card_Icc]; omega
        _ ≤ _ := Finset.card_le_card hsub
    rw [hb1_eq] at hWD1_ge; omega
  · have hzero : countGe (b_top.drop (W₂ + Xcard)) (D - 1) = 0 := by
      rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hge := (Finset.mem_filter.mp hi).2
      have hle : (b_top.drop (W₂ + Xcard))[i] ≤ b₁ := by
        have hmem_l : (b_top.drop (W₂ + Xcard))[i] ∈ b_top := List.mem_of_mem_drop (List.getElem_mem ..)
        obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hmem_l
        rw [← hEq, ← hb_head]
        exact isValidSeq_antitone hb_val (show (⟨0, isValidSeq_length_pos hb_val⟩ : Fin b_top.length) ≤ ⟨j, hj⟩ from Fin.mk_le_mk.mpr (Nat.zero_le _))
      omega
    rw [hzero]; exact Nat.zero_le _
lemma shiftFam_k0_layerW_ge_uv {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m)
    {d : ℕ} {S : Finset ℕ} {a_top b_top : List ℕ}
    (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hAu : 1 ≤ countGe a_top u) (hBv : 1 ≤ countGe b_top v) :
    countGe a_top u + countGe b_top v - 1 ≤ layerW (shiftFam n m d S 0) (u + v - 1) := by
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  rw [layerW_eq_sup_singleton hF_val (u + v - 1) (by omega)]
  refine le_trans ?_ (Finset.le_sup (f := fun q => layerW ({q} : Finset (List ℕ × List ℕ)) (u + v - 1)) hmem)
  unfold layerW
  have hsub : Finset.Icc 2 (countGe a_top u + countGe b_top v) ⊆
      (Finset.Icc 2 (lenFam ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) + 1)).filter
        (fun j => u + v - 1 ≤ ellFam ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) j) := by
    intro j hj
    have hj2 := (Finset.mem_Icc.mp hj).1; have hjhi := (Finset.mem_Icc.mp hj).2
    have hca_le : countGe a_top u ≤ a_top.length := by
      rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin a_top.length => u ≤ a_top[i]))
    have hcb_le : countGe b_top v ≤ b_top.length := by
      rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b_top.length => v ≤ b_top[i]))
    have hlen_eq : lenFam ({(a_top, b_top)} : Finset (List ℕ × List ℕ)) = a_top.length + b_top.length - 1 := by
      unfold lenFam; simp
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj2, by omega⟩, ?_⟩
    unfold ellFam; simp only [Finset.sup_singleton]
    set i0 := min (countGe a_top u - 1) (j - 2); set k0 := j - 2 - i0
    have hi0 : i0 < a_top.length := by omega
    have hk0 : k0 < b_top.length := by omega
    have hai := (getElem_ge_iff_lt_countGe ha_val.2.2 hi0 u).mpr (by omega)
    have hbk := (getElem_ge_iff_lt_countGe hb_val.2.2 hk0 v).mpr (by omega)
    have hle_ell := le_ell_of_add (n := fun r => a_top[r]) (m := fun r => b_top[r]) (k := j) ⟨i0, hi0⟩ ⟨k0, hk0⟩ (by simp; omega)
    change a_top[i0]'hi0 + b_top[k0]'hk0 - 1 ≤ ellPair a_top b_top j at hle_ell; omega
  calc countGe a_top u + countGe b_top v - 1 = (Finset.Icc 2 (countGe a_top u + countGe b_top v)).card := by
        rw [Nat.card_Icc]; omega
    _ ≤ _ := Finset.card_le_card hsub
theorem gap2_k0_build_layer_grid {N D w a₁ b₁ : ℕ} (hD : 5 ≤ D) (hw : D + 1 ≤ w)
    (ha₁ : 3 ≤ a₁) (hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hnd : Ks.Nodup) (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    (hWD1 : layerW (shiftFam n m d S 0) (D + 1) ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (ha_head : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = a₁)
    (hb_head : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = b₁)
    (ha'_pos : 1 ≤ (a_top.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hb'_pos : 1 ≤ (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let Δ' := W₁ + W₂ + X.card
    let a' := a_top.drop W₁
    let b' := b_top.drop (W₂ + X.card)
    let f : ℕ → ℕ := fun h => layerW (shiftFam n m d S 0) h - Δ'
    ∃ u v : ℕ → ℕ,
      (1 ≤ countGe a' 2 → countGe a' 2 + b'.length - 1 ≤ f 2) ∧
      (1 ≤ countGe b' 2 → a'.length + countGe b' 2 - 1 ≤ f 2) ∧
      (1 ≤ countGe a' 2 → 1 ≤ countGe b' 2 → countGe a' 2 + countGe b' 2 - 1 ≤ f 3) ∧
      (∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        f h ≤ countGe a' (u h) + countGe b' (v h) - 1) ∧
      (∀ h ∈ Finset.Icc 4 D,
        (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
          f h ≤ countGe a' (u h) + countGe b' (v h) - 1) ∨
        (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧ f h ≤ countGe a' (u h) - 1) ∨
        (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧ f h ≤ countGe b' (v h) - 1)) ∧
      (u D = 1 → v D = 0 → 1 ≤ countGe a' 2 → f D ≤ (a'.length - countGe a' 2) + (w - 2) / 3) ∧
      (u D = 0 → v D = 1 → 1 ≤ countGe b' 2 → f D ≤ (b'.length - countGe b' 2) + (w - 2) / 3) ∧
      (u D = 1 → v D = 0 → ∃ x ∈ S,
        (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
        1 ≤ countGe (m.drop (d - x)) D ∧
        layerW (shiftFam n m d S 0) D = (n.drop x).length + countGe (m.drop (d - x)) D - 1) := by
  intro W₁ W₂ Δ' a' b' f
  set F := shiftFam n m d S 0
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  change 1 ≤ a'.length at ha'_pos
  change 1 ≤ b'.length at hb'_pos
  have hcg_a' : ∀ k, countGe a' k = countGe a_top k - W₁ := fun k => ns_countGe_drop_antitone ha_val.2.2 W₁ k
  have hcg_b' : ∀ ℓ, countGe b' ℓ = countGe b_top ℓ - (W₂ + X.card) := fun ℓ =>
    ns_countGe_drop_antitone hb_val.2.2 (W₂ + X.card) ℓ
  have ha'_len : a'.length = a_top.length - W₁ := List.length_drop ..
  have hb'_len : b'.length = b_top.length - (W₂ + X.card) := List.length_drop ..
  have hcg_a1 : countGe a_top 1 = a_top.length := countGe_one_eq_length ha_val
  have hcg_b1 : countGe b_top 1 = b_top.length := countGe_one_eq_length hb_val
  have hcases := (shiftFam_k0_layer_cases ha₁ hb₁ hab hn hm hS hmem ha_head hb_head).2
  have hex_uv : ∀ h : ℕ, ∃ p : ℕ × ℕ,
      (h ∈ Finset.Icc 1 3 → 1 ≤ p.1 ∧ p.1 ≤ a₁ ∧ 1 ≤ p.2 ∧ p.2 ≤ b₁ ∧ p.1 + p.2 = h + 1 ∧
        f h ≤ countGe a' p.1 + countGe b' p.2 - 1) ∧
      (h ∈ Finset.Icc 4 D →
        (1 ≤ p.1 ∧ p.1 ≤ a₁ ∧ 1 ≤ p.2 ∧ p.2 ≤ b₁ ∧ p.1 + p.2 = h + 1 ∧
          f h ≤ countGe a' p.1 + countGe b' p.2 - 1) ∨
        (1 ≤ p.1 ∧ p.1 ≤ a₁ ∧ p.2 = 0 ∧ b₁ < h ∧ f h ≤ countGe a' p.1 - 1 ∧
          (h = D → p.1 = 1 → (1 ≤ countGe a' 2 → f D ≤ (a'.length - countGe a' 2) + (w - 2) / 3) ∧
            ∃ x ∈ S, (n.drop x, m.drop (d - x)) ∈ F ∧ 1 ≤ countGe (m.drop (d - x)) D ∧
              layerW F D = (n.drop x).length + countGe (m.drop (d - x)) D - 1)) ∨
        (p.1 = 0 ∧ 1 ≤ p.2 ∧ p.2 ≤ b₁ ∧ a₁ < h ∧ f h ≤ countGe b' p.2 - 1 ∧
          (h = D → p.2 = 1 → 1 ≤ countGe b' 2 → f D ≤ (b'.length - countGe b' 2) + (w - 2) / 3))) := by
    intro h
    by_cases hh : h ∈ Finset.Icc 1 D
    · have hhD : h ≤ D := (Finset.mem_Icc.mp hh).2
      rcases hcases h hh with ⟨u0, v0, hu1, hua, hv1, hvb, hsum, hWeq⟩ |
        ⟨x, hxS, u0, v0, hmem_x, hbh, hu1, hv1, hvb, hsum, _, hbxv, hWeq, hWle, _⟩ |
        ⟨x, hxS, u0, v0, hmem_x, hah, hu1, hv1, hua, hsum, haxu, _, hWeq, hWle, _⟩
      · refine ⟨(u0, v0), ?_, ?_⟩
        · intro _; refine ⟨hu1, hua, hv1, hvb, hsum, ?_⟩
          have := hcg_a' u0; have := hcg_b' v0; dsimp only [f]; omega
        · intro _; left; refine ⟨hu1, hua, hv1, hvb, hsum, ?_⟩
          have := hcg_a' u0; have := hcg_b' v0; dsimp only [f]; omega
      · have hh4 : 4 ≤ h := by omega
        have hua : u0 ≤ a₁ := by omega
        refine ⟨(u0, 0), fun h13 => absurd (Finset.mem_Icc.mp h13).2 (by omega), fun _ => Or.inr (Or.inl ?_)⟩
        refine ⟨hu1, hua, rfl, hbh, by have := hcg_a' u0; dsimp only [f]; omega, fun hD_eq hu_eq1 => ?_⟩
        dsimp only at hu_eq1
        rw [hD_eq] at hsum hWeq; rw [hu_eq1] at hsum hWeq
        have hvD : v0 = D := by omega
        rw [hvD] at hWeq hbxv
        have hax_len : countGe (n.drop x) 1 = (n.drop x).length := countGe_one_eq_length (hF_val _ hmem_x).1
        rw [hax_len] at hWeq
        refine ⟨fun hx2 => ?_, x, hxS, hmem_x, hbxv, hWeq⟩
        have hbd := shiftFam_k0_D_Cb_1D_bound hD hw hn hm hS hG hnd hdisj hcomp hbdry_le hbdry_deg
          hK hw_eq hKs₁ hH_deg hWD1 hmem hx2 hxS hmem_x hbxv hWeq
        change layerW (shiftFam n m d S 0) D ≤ Δ' + (a'.length - countGe a' 2) + (w - 2) / 3 at hbd
        dsimp only [f]; omega
      · have hh4 : 4 ≤ h := by omega
        have hvb : v0 ≤ b₁ := by omega
        refine ⟨(0, v0), fun h13 => absurd (Finset.mem_Icc.mp h13).2 (by omega), fun _ => Or.inr (Or.inr ?_)⟩
        refine ⟨rfl, hv1, hvb, hah, by have := hcg_b' v0; dsimp only [f]; omega, fun hD_eq hv_eq1 hy2 => ?_⟩
        dsimp only at hv_eq1
        rw [hD_eq] at hsum hWeq; rw [hv_eq1] at hsum hWeq
        have huD : u0 = D := by omega
        rw [huD] at hWeq haxu
        have hbx_len : countGe (m.drop (d - x)) 1 = (m.drop (d - x)).length := countGe_one_eq_length (hF_val _ hmem_x).2
        rw [hbx_len] at hWeq
        set S_sw := S.image (fun y => d - y)
        have hS_sw : ∀ y ∈ S_sw, y ≤ d := fun y hy => by rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩; omega
        have hF_sw : shiftFam m n d S_sw 0 = F.image Prod.swap := shiftFam_swap hS
        have hG_sw : ArrowsFam G (shiftFam m n d S_sw 0) := by rw [hF_sw]; exact arrowsFam_image_swap hG
        have hWD1_sw : layerW (shiftFam m n d S_sw 0) (D + 1) ≤ (Ks.map (fun K => max 1 (bdryDef G D K))).sum := by
          rw [hF_sw, layerW_image_swap]; exact hWD1
        have hmem_sw : (b_top, a_top) ∈ shiftFam m n d S_sw 0 := by
          rw [hF_sw]; exact Finset.mem_image.mpr ⟨(a_top, b_top), hmem, rfl⟩
        have hKs₂_sub : (Ks.toFinset.erase K_star) \ Ks₁ ⊆ Ks.toFinset.erase K_star := Finset.sdiff_subset
        have hdxS : d - x ∈ S_sw := Finset.mem_image.mpr ⟨x, hxS, rfl⟩
        have hddx : d - (d - x) = x := Nat.sub_sub_self (hS x hxS)
        have hmem_x_sw : (m.drop (d - x), n.drop (d - (d - x))) ∈ shiftFam m n d S_sw 0 := by
          rw [hddx, hF_sw]; exact Finset.mem_image.mpr ⟨(n.drop x, m.drop (d - x)), hmem_x, rfl⟩
        have hy2_sw : 1 ≤ countGe (b_top.drop W₂) 2 := by
          have h1 := ns_countGe_drop_antitone hb_val.2.2 W₂ 2
          have h2 := hcg_b' 2; omega
        have hWeq_sw : layerW (shiftFam m n d S_sw 0) D =
            (m.drop (d - x)).length + countGe (n.drop (d - (d - x))) D - 1 := by
          rw [hddx, hF_sw, layerW_image_swap, hWeq, add_comm]
        have hbd_sw := shiftFam_k0_D_Cb_1D_bound hD hw hm hn hS_sw hG_sw hnd hdisj hcomp hbdry_le hbdry_deg
          hK hw_eq hKs₂_sub hH_deg hWD1_sw hmem_sw hy2_sw hdxS hmem_x_sw (by rw [hddx]; exact haxu) hWeq_sw
        dsimp only at hbd_sw
        rw [hF_sw, layerW_image_swap] at hbd_sw
        have hsdiff_eq : (Ks.toFinset.erase K_star) \ ((Ks.toFinset.erase K_star) \ Ks₁) = Ks₁ := by
          ext K; simp only [Finset.mem_sdiff]; constructor
          · rintro ⟨h1, h2⟩; by_contra hnot; exact h2 ⟨h1, hnot⟩
          · intro h1; exact ⟨hKs₁ h1, fun h => h.2 h1⟩
        rw [hsdiff_eq] at hbd_sw
        have hdiff_eq : (b_top.drop W₂).length - countGe (b_top.drop W₂) 2 = b'.length - countGe b' 2 := by
          have h1 : 1 ≤ countGe b' 2 := hy2
          rw [List.length_drop, ns_countGe_drop_antitone hb_val.2.2 W₂ 2, hb'_len, hcg_b' 2]
          have hcb2_le : countGe b_top 2 ≤ b_top.length := by
            rw [← hcg_b1]; exact countGe_antitone_nat b_top (by decide)
          have h2 : countGe b' 2 = countGe b_top 2 - (W₂ + X.card) := hcg_b' 2
          omega
        change layerW (shiftFam n m d S 0) D ≤ W₂ + W₁ + X.card + ((b_top.drop W₂).length - countGe (b_top.drop W₂) 2) + (w - 2) / 3 at hbd_sw
        rw [hdiff_eq] at hbd_sw
        dsimp only [f, Δ']; omega
    · exact ⟨(0, 0), fun h13 => absurd (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h13).1, by have := (Finset.mem_Icc.mp h13).2; omega⟩) hh,
        fun h4D => absurd (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp h4D).1; omega, (Finset.mem_Icc.mp h4D).2⟩) hh⟩
  choose uv huv using hex_uv
  refine ⟨fun h => (uv h).1, fun h => (uv h).2, ?_, ?_, ?_,
    fun h hh => (huv h).1 hh,
    fun h hh => (huv h).2 hh |>.imp id (fun h2 => h2.imp (fun hcb => ⟨hcb.1, hcb.2.1, hcb.2.2.1, hcb.2.2.2.1, hcb.2.2.2.2.1⟩)
      (fun hca => ⟨hca.1, hca.2.1, hca.2.2.1, hca.2.2.2.1, hca.2.2.2.2.1⟩)),
    ?_, ?_, ?_⟩
  · intro hx2
    have hge : countGe a_top 2 + countGe b_top 1 - 1 ≤ layerW (shiftFam n m d S 0) 2 :=
      shiftFam_k0_layerW_ge_uv hn hm hmem (u := 2) (v := 1) (by decide) le_rfl
        (by have := hcg_a' 2; omega) (by rw [hcg_b1]; omega)
    rw [hcg_b1] at hge; have := hcg_a' 2; dsimp only [f, Δ'] at *; omega
  · intro hy2
    have hge : countGe a_top 1 + countGe b_top 2 - 1 ≤ layerW (shiftFam n m d S 0) 2 :=
      shiftFam_k0_layerW_ge_uv hn hm hmem (u := 1) (v := 2) le_rfl (by decide)
        (by rw [hcg_a1]; omega) (by have := hcg_b' 2; omega)
    rw [hcg_a1] at hge; have := hcg_b' 2; dsimp only [f, Δ'] at *; omega
  · intro hx2 hy2
    have hge : countGe a_top 2 + countGe b_top 2 - 1 ≤ layerW (shiftFam n m d S 0) 3 :=
      shiftFam_k0_layerW_ge_uv hn hm hmem (u := 2) (v := 2) (by decide) (by decide)
        (by have := hcg_a' 2; omega) (by have := hcg_b' 2; omega)
    have := hcg_a' 2; have := hcg_b' 2; dsimp only [f, Δ'] at *; omega
  · intro hu1 hv0 hx2
    dsimp only at hu1 hv0
    rcases (huv D).2 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) with h1 | h2 | h3
    · have := h1.2.2.1; omega
    · exact (h2.2.2.2.2.2 rfl hu1).1 hx2
    · have := h3.1; omega
  · intro hu0 hv1 hy2
    dsimp only at hu0 hv1
    rcases (huv D).2 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) with h1 | h2 | h3
    · have := h1.1; omega
    · have := h2.1; omega
    · exact h3.2.2.2.2.2 rfl hv1 hy2
  · intro hu1 hv0
    dsimp only at hu1 hv0
    rcases (huv D).2 (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) with h1 | h2 | h3
    · have := h1.2.2.1; omega
    · exact (h2.2.2.2.2.2 rfl hu1).2
    · have := h3.1; omega
theorem gap2_k0_cb_D_achiever_of_u_all_one {N D w a₁ b₁ : ℕ} (hD : 5 ≤ D)
    (ha₁ : 3 ≤ a₁) (_hb₁ : 3 ≤ b₁) (hab : a₁ + b₁ = D + 2)
    {G : SimpleGraph (Fin N)}
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x ≤ d) (hG : ArrowsFam G (shiftFam n m d S 0))
    {Ks : List (Finset (Fin N))} (hdisj : Ks.Pairwise Disjoint)
    (hcomp : ∀ K ∈ Ks, OddDegDComp G D K)
    (hbdry_le : ∀ K ∈ Ks, 3 * bdryDef G D K ≤ D - 1)
    (hbdry7 : ∀ K ∈ Ks, D ≤ 7 → bdryDef G D K ≤ 1)
    (hbdry_deg : ∀ K ∈ Ks, ∑ v ∈ K, (delIntEdgesList G Ks).degree v ≤ bdryDef G D K)
    {K_star : Finset (Fin N)} (hK : K_star ∈ Ks) (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hH_deg : ∀ v : Fin N, (deleteVertsEdges (delIntEdgesList G Ks) X).degree v ≤ D - 1)
    {a_top b_top : List ℕ} (hmem : (a_top, b_top) ∈ shiftFam n m d S 0)
    (_ha_head : a_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).1) = a₁)
    (hb_head : b_top[0]'(isValidSeq_length_pos (isValidFam_shiftFam hn hm d S 0 _ hmem).2) = b₁)
    (ha'_pos : 1 ≤ (a_top.drop (∑ K ∈ Ks₁, K.card / 2)).length)
    (hb'_pos : 1 ≤ (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length)
    (u v : ℕ → ℕ)
    (h123 : ∀ h ∈ Finset.Icc 1 3, 1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
      layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
        countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
        countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1)
    (h4D : ∀ h ∈ Finset.Icc 4 D,
      (1 ≤ u h ∧ u h ≤ a₁ ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ u h + v h = h + 1 ∧
        layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
          countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) +
          countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1) ∨
      (1 ≤ u h ∧ u h ≤ a₁ ∧ v h = 0 ∧ b₁ < h ∧
        layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
          countGe (a_top.drop (∑ K ∈ Ks₁, K.card / 2)) (u h) - 1) ∨
      (u h = 0 ∧ 1 ≤ v h ∧ v h ≤ b₁ ∧ a₁ < h ∧
        layerW (shiftFam n m d S 0) h - ((∑ K ∈ Ks₁, K.card / 2) + (∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card) ≤
          countGe (b_top.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) (v h) - 1))
    (hCb_D : u D = 1 → v D = 0 → ∃ x ∈ S,
      (n.drop x, m.drop (d - x)) ∈ shiftFam n m d S 0 ∧
      1 ≤ countGe (m.drop (d - x)) D ∧
      layerW (shiftFam n m d S 0) D = (n.drop x).length + countGe (m.drop (d - x)) D - 1)
    (hu_all : ∀ h ∈ Finset.Icc 1 D, u h = 1) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let Δ' := W₁ + W₂ + X.card
    let a' := a_top.drop W₁
    let b' := b_top.drop (W₂ + X.card)
    let f : ℕ → ℕ := fun h => layerW (shiftFam n m d S 0) h - Δ'
    let save_D := a'.length - 1 - f D
    (∑ h ∈ Finset.Icc 1 D, f h ≤ D * a'.length + (excessSum b' + b'.length) - D - save_D) ∧
    (7 ≤ D → a'.length ≤ domNumOn G K_star + gap2Q w (bdryDef G D K_star) D + save_D) ∧
    (f D = 0 ∨ ∃ ax bx : List ℕ, ∃ δ : ℕ,
      IsValidSeq ax ∧ IsValidSeq bx ∧ Arrows G (starForestL ax) (starForestL bx) ∧
      a_top.drop δ = ax ∧ bx.drop δ = b_top ∧ 1 ≤ countGe bx D ∧ countGe bx D ≤ δ ∧
      Δ' + a'.length - (ax.length + countGe bx D) ≤ save_D) := by
  intro W₁ W₂ Δ' a' b' f save_D
  set F := shiftFam n m d S 0
  have hF_val := isValidFam_shiftFam hn hm d S 0
  have ha_val : IsValidSeq a_top := (hF_val _ hmem).1
  have hb_val : IsValidSeq b_top := (hF_val _ hmem).2
  change 1 ≤ a'.length at ha'_pos
  change 1 ≤ b'.length at hb'_pos
  have ha'_val := isValidSeq_drop ha_val W₁ (by rw [List.length_drop] at ha'_pos; omega)
  have hb'_val := isValidSeq_drop hb_val (W₂ + X.card) (by rw [List.length_drop] at hb'_pos; omega)
  have hx1 : countGe a' 1 = a'.length := countGe_one_eq_length ha'_val
  have hdom_pos : 1 ≤ domNumOn G K_star := by
    obtain ⟨Q, hQ, hQc⟩ := exists_min_domSet G K_star
    have hKne : K_star.Nonempty := Finset.card_pos.mp (by have := (hcomp K_star hK).hge; omega)
    obtain ⟨v0, hv0⟩ := hKne
    rcases hQ.2 v0 hv0 with h | ⟨u0, hu0, _⟩
    · rw [← hQc]; exact Finset.card_pos.mpr ⟨v0, h⟩
    · rw [← hQc]; exact Finset.card_pos.mpr ⟨u0, hu0⟩
  have huD : u D = 1 := hu_all D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have ⟨hvD0, hfD_le⟩ : v D = 0 ∧ f D ≤ a'.length - 1 := by
    rcases h4D D (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) with h1 | h2 | h3
    · omega
    · rw [huD, hx1] at h2; exact ⟨h2.2.2.1, h2.2.2.2.2⟩
    · omega
  have hfh_le : ∀ h ∈ Finset.Icc 1 (D - 1), f h ≤ a'.length + countGe b' h - 1 := fun h hh => by
    have hh1 := (Finset.mem_Icc.mp hh).1; have hhDm := (Finset.mem_Icc.mp hh).2
    have huh := hu_all h (Finset.mem_Icc.mpr ⟨hh1, by omega⟩)
    by_cases h3 : h ≤ 3
    · have h1 := h123 h (Finset.mem_Icc.mpr ⟨hh1, h3⟩)
      rw [huh, show v h = h by omega, hx1] at h1; exact h1.2.2.2.2.2
    · rcases h4D h (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) with h1 | h2 | h3'
      · rw [huh, show v h = h by omega, hx1] at h1; exact h1.2.2.2.2.2
      · rw [huh, hx1] at h2
        have hfle : f h ≤ a'.length - 1 := h2.2.2.2.2
        omega
      · omega
  have hb'_sum : ∑ h ∈ Finset.Icc 1 (D - 1), countGe b' h = excessSum b' + b'.length := by
    have hb_le : ∀ y ∈ b', y ≤ D - 1 := fun y hy => by
      obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_drop hy)
      have h1 : b_top[j]'hj ≤ b_top[0]'(isValidSeq_length_pos hb_val) :=
        isValidSeq_antitone hb_val (show (⟨0, isValidSeq_length_pos hb_val⟩ : Fin b_top.length) ≤ ⟨j, hj⟩ from Fin.mk_le_mk.mpr (Nat.zero_le _))
      rw [← hEq]; omega
    have haux : ∀ L : List ℕ, (∀ y ∈ L, 1 ≤ y ∧ y ≤ D - 1) →
        ∑ h ∈ Finset.Icc 1 (D - 1), countGe L h = excessSum L + L.length := by
      intro L; induction L with
      | nil => intro _; simp [countGe, excessSum]
      | cons y ys ih =>
        intro hL
        have ⟨hy1, hyD⟩ := hL y (List.mem_cons_self ..)
        have hih := ih (fun z hz => hL z (List.mem_cons_of_mem _ hz))
        have hstep : ∀ h, countGe (y :: ys) h = (if h ≤ y then 1 else 0) + countGe ys h := fun h => by
          unfold countGe; simp only [List.filter_cons]; by_cases hhy : h ≤ y <;> simp [hhy, add_comm]
        simp_rw [hstep, Finset.sum_add_distrib, hih, Finset.sum_boole, Nat.cast_id]
        have hflt : (Finset.Icc 1 (D - 1)).filter (fun h => h ≤ y) = Finset.Icc 1 y := by
          ext h; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        have hex_cons : excessSum (y :: ys) = (y - 1) + excessSum ys := by
          unfold excessSum; exact Fin.sum_univ_succ (fun i : Fin (ys.length + 1) => (y :: ys)[i] - 1)
        rw [hflt, Nat.card_Icc, hex_cons, List.length_cons]; omega
    exact haux b' (fun y hy => ⟨hb_val.2.1 y (List.mem_of_mem_drop hy), hb_le y hy⟩)
  have hsum_le : ∑ h ∈ Finset.Icc 1 D, f h ≤ D * a'.length + (excessSum b' + b'.length) - D - save_D := by
    have hsplit : ∑ h ∈ Finset.Icc 1 D, f h = (∑ h ∈ Finset.Icc 1 (D - 1), f h) + f D := by
      have hEq : Finset.Icc 1 D = insert D (Finset.Icc 1 (D - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hEq, Finset.sum_insert (by simp; omega), add_comm]
    have hpre : ∑ h ∈ Finset.Icc 1 (D - 1), f h ≤ (D - 1) * a'.length + (excessSum b' + b'.length) - (D - 1) := by
      have h1 : ∑ h ∈ Finset.Icc 1 (D - 1), (f h + 1) ≤ ∑ h ∈ Finset.Icc 1 (D - 1), (a'.length + countGe b' h) :=
        Finset.sum_le_sum (fun h hh => by have := hfh_le h hh; omega)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
          Nat.card_Icc, smul_eq_mul, smul_eq_mul, mul_one, hb'_sum] at h1
      have hEq1 : D - 1 + 1 - 1 = D - 1 := by omega
      rw [hEq1] at h1
      have hge1 : D - 1 ≤ (D - 1) * a'.length := by
        calc D - 1 = (D - 1) * 1 := (mul_one _).symm
          _ ≤ (D - 1) * a'.length := Nat.mul_le_mul_left _ ha'_pos
      omega
    have hDa : (D - 1) * a'.length + a'.length = D * a'.length := by
      conv_rhs => rw [← Nat.sub_add_cancel (show 1 ≤ D by omega), Nat.add_mul, one_mul]
    have hge : D - 1 ≤ (D - 1) * a'.length := by
      calc D - 1 = (D - 1) * 1 := (mul_one _).symm
        _ ≤ (D - 1) * a'.length := Nat.mul_le_mul_left _ ha'_pos
    have hsave_add : f D + save_D = a'.length - 1 := by dsimp only [save_D]; omega
    omega
  by_cases hfD0 : f D = 0
  · refine ⟨hsum_le, fun _ => by dsimp only [save_D]; rw [hfD0, Nat.sub_zero]; omega, Or.inl hfD0⟩
  · obtain ⟨x, hxS, hmem_x, hbxD, hWD_eq⟩ := hCb_D huD hvD0
    set ax := n.drop x; set bx := m.drop (d - x)
    have hax_val : IsValidSeq ax := (hF_val _ hmem_x).1
    have hbx_val : IsValidSeq bx := (hF_val _ hmem_x).2
    obtain ⟨_, x0, hx0S, c0, hc0, hx0_a, hx0_b⟩ := mem_shiftFam_iff.mp hmem
    have hc0z : c0 = 0 := by omega
    subst hc0z; dsimp only at hx0_a hx0_b
    rw [dropSeqIter_zero (fun y hy => hn.2.1 y (List.mem_of_mem_drop hy))] at hx0_a
    rw [Nat.sub_zero, dropSeqIter_zero (fun y hy => hm.2.1 y (List.mem_of_mem_drop hy))] at hx0_b
    have hx0_le := hS x0 hx0S; have hx_le := hS x hxS
    have hcb0 : countGe b_top D = 0 := by
      by_contra hne
      have hge := (getElem_ge_iff_lt_countGe hb_val.2.2 (isValidSeq_length_pos hb_val) D).mpr (by omega)
      rw [hb_head] at hge; omega
    have hcg_m_le : countGe m D ≤ d - x0 := by
      have := ns_countGe_drop_antitone hm.2.2 (d - x0) D; rw [← hx0_b] at this; omega
    have hcg_bx : countGe bx D = countGe m D - (d - x) := ns_countGe_drop_antitone hm.2.2 (d - x) D
    have hx0_lt : x0 < x := by omega
    set δ := x - x0
    have hax_drop : a_top.drop δ = ax := by
      rw [hx0_a, List.drop_drop]; congr 1; omega
    have hbx_drop : bx.drop δ = b_top := by
      rw [hx0_b, List.drop_drop]; congr 1; omega
    have hcD_le : countGe bx D ≤ δ := by omega
    have hsave_eq : Δ' + a'.length - (ax.length + countGe bx D) ≤ save_D := by
      dsimp only [save_D, f] at hfD0 ⊢; rw [hWD_eq] at hfD0 ⊢; omega
    refine ⟨hsum_le, fun hD7 => ?_, Or.inr ⟨ax, bx, δ, hax_val, hbx_val, hG _ hmem_x, hax_drop, hbx_drop, hbxD, hcD_le, hsave_eq⟩⟩
    have hdom := shiftFam_k0_D_Cb_dom_bound hD7 hax_val hbx_val (hG _ hmem_x) hbxD hdisj hcomp hbdry_le hbdry7 hbdry_deg
      hK hw_eq hKs₁ hH_deg
    change ax.length + countGe bx D - 1 ≤ Δ' + domNumOn G K_star + gap2Q w (bdryDef G D K_star) D - 1 at hdom
    have hax_pos := isValidSeq_length_pos hax_val
    omega
end Erdos561
end Mod103
section Mod104
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
noncomputable def bestTau3 {N : ℕ} (H : SimpleGraph (Fin N)) : ℕ × ℕ :=
  if tauAB H 2 0 ≤ tauAB H 0 2 then (0, 2) else (2, 0)
lemma bestTau3_sum {N : ℕ} (H : SimpleGraph (Fin N)) :
    (bestTau3 H).1 + (bestTau3 H).2 = 2 := by
  unfold bestTau3; split_ifs <;> rfl
lemma le_bestTau3_02 {N : ℕ} (H : SimpleGraph (Fin N)) :
    tauAB H 0 2 ≤ tauAB H (bestTau3 H).1 (bestTau3 H).2 := by
  unfold bestTau3; split_ifs with h
  · exact le_rfl
  · exact le_of_not_ge h
lemma le_bestTau3_20 {N : ℕ} (H : SimpleGraph (Fin N)) :
    tauAB H 2 0 ≤ tauAB H (bestTau3 H).1 (bestTau3 H).2 := by
  unfold bestTau3; split_ifs with h
  · exact h
  · exact le_rfl
theorem gap2_peel_to_sum_le {N D w : ℕ} (hD : 2 ≤ D) (H : SimpleGraph (Fin N))
    (f : ℕ → ℕ) (α β : ℕ → ℕ)
    (hαβ : ∀ h ∈ Finset.Icc 2 D, α h + β h = h - 1)
    (hsum : ∑ h ∈ Finset.Icc 1 D,
      ((if h = 1 then (f 1 : ℤ) - (matchingNum H : ℤ)
        else (f h : ℤ) - (tauAB H (α h) (β h) : ℤ)) - (w : ℤ)) ≤ 0) :
    ∑ h ∈ Finset.Icc 1 D, f h ≤ D * w + H.edgeSet.ncard := by
  have hpeel := simultaneous_nu_tauAB_peel H D α β hαβ
  have hI : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
    ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hcard : (Finset.Icc 1 D).card = D := by rw [Nat.card_Icc]; omega
  rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  rw [hI, Finset.sum_insert (by simp)] at hsum
  simp only [↓reduceIte] at hsum
  have hrest : ∑ h ∈ Finset.Icc 2 D,
      (if h = 1 then (f 1 : ℤ) - (matchingNum H : ℤ) else (f h : ℤ) - (tauAB H (α h) (β h) : ℤ)) =
      (∑ h ∈ Finset.Icc 2 D, (f h : ℤ)) - ∑ h ∈ Finset.Icc 2 D, (tauAB H (α h) (β h) : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun h hh => ?_)
    have hne : h ≠ 1 := by have := (Finset.mem_Icc.mp hh).1; omega
    simp [hne]
  rw [hrest] at hsum
  have hf_sum : ∑ h ∈ Finset.Icc 1 D, (f h : ℤ) = (f 1 : ℤ) + ∑ h ∈ Finset.Icc 2 D, (f h : ℤ) := by
    rw [hI, Finset.sum_insert (by simp)]
  have hpeelZ : (matchingNum H : ℤ) + ∑ h ∈ Finset.Icc 2 D, (tauAB H (α h) (β h) : ℤ) ≤
      (H.edgeSet.ncard : ℤ) := by exact_mod_cast hpeel
  have hgoalZ : (∑ h ∈ Finset.Icc 1 D, (f h : ℤ)) ≤ (D : ℤ) * w + H.edgeSet.ncard := by linarith
  exact_mod_cast hgoalZ
lemma gap2_layer_uv_q_bound {N w bstar u v : ℕ} {G : SimpleGraph (Fin N)}
    (hw1 : 1 ≤ w)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    ((countGe a' u + countGe b' v - 1 : ℕ) : ℤ) - (tauAB H (u - 1) (v - 1) : ℤ) - (w : ℤ) ≤
      max (-1 : ℤ)
        (max (((min (countGe a' u) (gap2Q w bstar u) + min (countGe b' v) (gap2Q w bstar v) - 1 : ℕ) : ℤ) - w)
          (max ((gap2Q w bstar u : ℤ) - w) ((gap2Q w bstar v : ℤ) - w))) := by
  intro W₁ W₂ a' b' H
  have ha'_len : countGe a' u ≤ w := calc
    countGe a' u ≤ a'.length := by
      rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin a'.length => u ≤ a'[i]))
    _ ≤ w := hs
  have hb'_len : countGe b' v ≤ w := calc
    countGe b' v ≤ b'.length := by
      rw [countGe_eq_card_fin]; simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin b'.length => v ≤ b'[i]))
    _ ≤ w := ht
  by_cases hxu0 : countGe a' u = 0
  · refine le_trans ?_ (le_max_left _ _); rw [hxu0, zero_add]; omega
  · by_cases hyv0 : countGe b' v = 0
    · refine le_trans ?_ (le_max_left _ _); rw [hyv0, add_zero]; omega
    · by_cases hxgt : gap2Q w bstar u < countGe a' u
      · have hq := lemma43_q_obstruction ha hb hArr hK hKs₁ (X := X) (bstar := bstar) (u := u) (v := v)
          hbstar hu (by omega) (by rw [hw_eq]; exact hxgt) (by change 1 ≤ countGe b' v; omega)
        dsimp only at hq; rw [hw_eq] at hq
        change countGe a' u + countGe b' v ≤ gap2Q w bstar u + 1 + tauAB H (u - 1) (v - 1) at hq
        exact le_trans (by omega : _ ≤ (gap2Q w bstar u : ℤ) - w)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · by_cases hygt : gap2Q w bstar v < countGe b' v
        · have hq := lemma43_q_obstruction_symm ha hb hArr hK hKs₁ (X := X) (bstar := bstar) (u := u) (v := v)
            hbstar (by omega) hv (by rw [hw_eq]; exact hygt) (by change 1 ≤ countGe a' u; omega)
          dsimp only at hq; rw [hw_eq] at hq
          change countGe b' v + countGe a' u ≤ gap2Q w bstar v + 1 + tauAB H (u - 1) (v - 1) at hq
          exact le_trans (by omega : _ ≤ (gap2Q w bstar v : ℤ) - w)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
        · have hxle : min (countGe a' u) (gap2Q w bstar u) = countGe a' u := min_eq_left (by omega)
          have hyle : min (countGe b' v) (gap2Q w bstar v) = countGe b' v := min_eq_left (by omega)
          rw [hxle, hyle]
          exact le_trans (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))
lemma gap2_layer_mid_uv2_bound {N D w bstar h u_h v_h : ℕ} {G : SimpleGraph (Fin N)}
    (hD : 5 ≤ D) (hw : D + 1 ≤ w) (hb : 3 * bstar ≤ D - 1)
    (hh4 : 4 ≤ h) (huv_ge2 : 2 ≤ u_h ∧ 2 ≤ v_h) (hsum : u_h + v_h = h + 1)
    {a b : List ℕ} (ha : IsValidSeq a) (hb_val : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hs : (a.drop (∑ K ∈ Ks₁, K.card / 2)).length ≤ w)
    (ht : (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)).length ≤ w) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    ((countGe a' u_h + countGe b' v_h - 1 : ℕ) : ℤ) - (tauAB H (u_h - 1) (v_h - 1) : ℤ) - (w : ℤ) ≤
      max (-1 : ℤ)
        (max (((min (countGe a' 2) (gap2Q w bstar 2) + min (gap2Q w bstar (h - 1)) (min (countGe b' 3) (gap2Q w bstar 3)) - 1 : ℕ) : ℤ) - w)
          (max (((min (countGe b' 2) (gap2Q w bstar 2) + min (gap2Q w bstar (h - 1)) (min (countGe a' 3) (gap2Q w bstar 3)) - 1 : ℕ) : ℤ) - w)
            (if h = 5 then (((min (countGe a' 3) (gap2Q w bstar 3) + min (countGe b' 3) (gap2Q w bstar 3) - 1 : ℕ) : ℤ) - w)
             else if h = 6 then max (((min (min (countGe a' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) + min (countGe b' 3) (gap2Q w bstar 3) - 1 : ℕ) : ℤ) - w)
               (((min (countGe a' 3) (gap2Q w bstar 3) + min (min (countGe b' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w)
             else -1))) := by
  intro W₁ W₂ a' b' H
  have hq := gap2_layer_uv_q_bound (by omega : 1 ≤ w) ha hb_val hArr hK hw_eq hKs₁ hbstar huv_ge2.1 huv_ge2.2 hs ht
  dsimp only at hq
  have hq2 := gap2Q_mul_le w bstar 2
  have hq3 := gap2Q_mul_le w bstar 3
  have hq4 := gap2Q_mul_le w bstar 4
  have hq5 := gap2Q_mul_le w bstar 5
  have hqu_lt : gap2Q w bstar u_h ≤ gap2Q w bstar 2 := gap2Q_anti w bstar huv_ge2.1
  have hqv_lt : gap2Q w bstar v_h ≤ gap2Q w bstar 2 := gap2Q_anti w bstar huv_ge2.2
  have hq2_lt_w : gap2Q w bstar 2 < w := by omega
  clear ha hb_val hArr hK hw_eq hKs₁ hbstar hs ht
  refine le_trans hq (max_le (le_max_left _ _) (max_le ?_ (max_le (le_trans (by omega) (le_max_left _ _)) (le_trans (by omega) (le_max_left _ _)))))
  clear hq
  by_cases hu2 : u_h = 2
  · have hv_eq : v_h = h - 1 := by omega
    have hyv3 : countGe b' v_h ≤ countGe b' 3 := countGe_antitone_nat b' (by omega)
    have hqv3 : gap2Q w bstar v_h ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
    rw [hu2, hv_eq]
    have hle : min (countGe b' (h - 1)) (gap2Q w bstar (h - 1)) ≤ min (gap2Q w bstar (h - 1)) (min (countGe b' 3) (gap2Q w bstar 3)) := by
      rw [hv_eq] at hyv3 hqv3; exact le_min (min_le_right _ _) (le_min (le_trans (min_le_left _ _) hyv3) (le_trans (min_le_right _ _) hqv3))
    have hstep : (((min (countGe a' 2) (gap2Q w bstar 2) + min (countGe b' (h - 1)) (gap2Q w bstar (h - 1)) - 1 : ℕ) : ℤ) - w) ≤
        (((min (countGe a' 2) (gap2Q w bstar 2) + min (gap2Q w bstar (h - 1)) (min (countGe b' 3) (gap2Q w bstar 3)) - 1 : ℕ) : ℤ) - w) :=
      Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right (Nat.add_le_add_left hle _) 1)) w
    exact le_trans hstep (le_trans (le_max_left _ _) (le_max_right _ _))
  · by_cases hv2 : v_h = 2
    · have hu_eq : u_h = h - 1 := by omega
      have hxu3 : countGe a' u_h ≤ countGe a' 3 := countGe_antitone_nat a' (by omega)
      have hqu3 : gap2Q w bstar u_h ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
      rw [hv2, hu_eq]
      have hle : min (countGe a' (h - 1)) (gap2Q w bstar (h - 1)) ≤ min (gap2Q w bstar (h - 1)) (min (countGe a' 3) (gap2Q w bstar 3)) := by
        rw [hu_eq] at hxu3 hqu3; exact le_min (min_le_right _ _) (le_min (le_trans (min_le_left _ _) hxu3) (le_trans (min_le_right _ _) hqu3))
      have hstep : (((min (countGe a' (h - 1)) (gap2Q w bstar (h - 1)) + min (countGe b' 2) (gap2Q w bstar 2) - 1 : ℕ) : ℤ) - w) ≤
          (((min (countGe b' 2) (gap2Q w bstar 2) + min (gap2Q w bstar (h - 1)) (min (countGe a' 3) (gap2Q w bstar 3)) - 1 : ℕ) : ℤ) - w) := by
        rw [Nat.add_comm (min (countGe a' (h - 1)) _)]
        exact Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right (Nat.add_le_add_left hle _) 1)) w
      exact le_trans hstep (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · have hxu3 : countGe a' u_h ≤ countGe a' 3 := countGe_antitone_nat a' (by omega)
      have hyv3 : countGe b' v_h ≤ countGe b' 3 := countGe_antitone_nat b' (by omega)
      have hqu3 : gap2Q w bstar u_h ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
      have hqv3 : gap2Q w bstar v_h ≤ gap2Q w bstar 3 := gap2Q_anti w bstar (by omega)
      by_cases h5 : h = 5
      · subst h5; simp only [↓reduceIte]
        have h1 : min (countGe a' u_h) (gap2Q w bstar u_h) ≤ min (countGe a' 3) (gap2Q w bstar 3) := min_le_min hxu3 hqu3
        have h2 : min (countGe b' v_h) (gap2Q w bstar v_h) ≤ min (countGe b' 3) (gap2Q w bstar 3) := min_le_min hyv3 hqv3
        have hstep : (((min (countGe a' u_h) (gap2Q w bstar u_h) + min (countGe b' v_h) (gap2Q w bstar v_h) - 1 : ℕ) : ℤ) - w) ≤
            (((min (countGe a' 3) (gap2Q w bstar 3) + min (countGe b' 3) (gap2Q w bstar 3) - 1 : ℕ) : ℤ) - w) :=
          Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right (Nat.add_le_add h1 h2) 1)) w
        exact le_trans hstep (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      · by_cases h6 : h = 6
        · subst h6; simp only [show ¬(6 = 5) by decide, ↓reduceIte]
          have hch : (u_h = 3 ∧ v_h = 4) ∨ (u_h = 4 ∧ v_h = 3) := by omega
          rcases hch with ⟨hu3, hv4⟩ | ⟨hu4, hv3⟩
          · rw [hu3, hv4]
            have h1 : min (countGe b' 4) (gap2Q w bstar 4) ≤ min (min (countGe b' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) := by
              rw [hv4] at hyv3 hqv3; exact le_min (le_min (le_trans (min_le_left _ _) hyv3) (le_trans (min_le_right _ _) hqv3)) (min_le_right _ _)
            have hstep : (((min (countGe a' 3) (gap2Q w bstar 3) + min (countGe b' 4) (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w) ≤
                (((min (countGe a' 3) (gap2Q w bstar 3) + min (min (countGe b' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) - 1 : ℕ) : ℤ) - w) :=
              Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right (Nat.add_le_add_left h1 _) 1)) w
            exact le_trans hstep (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
          · rw [hu4, hv3]
            have h1 : min (countGe a' 4) (gap2Q w bstar 4) ≤ min (min (countGe a' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) := by
              rw [hu4] at hxu3 hqu3; exact le_min (le_min (le_trans (min_le_left _ _) hxu3) (le_trans (min_le_right _ _) hqu3)) (min_le_right _ _)
            have hstep : (((min (countGe a' 4) (gap2Q w bstar 4) + min (countGe b' 3) (gap2Q w bstar 3) - 1 : ℕ) : ℤ) - w) ≤
                (((min (min (countGe a' 3) (gap2Q w bstar 3)) (gap2Q w bstar 4) + min (countGe b' 3) (gap2Q w bstar 3) - 1 : ℕ) : ℤ) - w) :=
              Int.sub_le_sub_right (Int.ofNat_le.mpr (Nat.sub_le_sub_right (Nat.add_le_add_right h1 _) 1)) w
            exact le_trans hstep (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
        · have hq_sum : gap2Q w bstar u_h + gap2Q w bstar v_h ≤ w := by
            have h45 : (4 ≤ u_h ∧ 4 ≤ v_h) ∨ (u_h = 3 ∧ 5 ≤ v_h) ∨ (5 ≤ u_h ∧ v_h = 3) := by omega
            rcases h45 with ⟨h1, h2⟩ | ⟨rfl, h2⟩ | ⟨h1, rfl⟩
            · have := gap2Q_anti w bstar h1; have := gap2Q_anti w bstar h2; omega
            · have := gap2Q_anti w bstar h2; omega
            · have := gap2Q_anti w bstar h1; omega
          have hsum_le : min (countGe a' u_h) (gap2Q w bstar u_h) + min (countGe b' v_h) (gap2Q w bstar v_h) ≤ w :=
            le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _)) hq_sum
          exact le_trans (by omega) (le_max_left _ _)
lemma gap2_layer_uv_le_q2_bound {N w bstar u v : ℕ} {G : SimpleGraph (Fin N)}
    (hw6 : 6 ≤ w) (hb_lt : bstar < w)
    {a b : List ℕ} (ha : IsValidSeq a) (hb : IsValidSeq b)
    (hArr : Arrows G (starForestL a) (starForestL b))
    {Ks : List (Finset (Fin N))} {K_star : Finset (Fin N)} (hK : K_star ∈ Ks)
    (hw_eq : K_star.card / 2 = w)
    {Ks₁ : Finset (Finset (Fin N))} (hKs₁ : Ks₁ ⊆ Ks.toFinset.erase K_star)
    {X : Finset (Fin N)}
    (hbstar : ∑ x ∈ K_star, (delIntEdgesList G Ks).degree x ≤ bstar)
    (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hx2q : countGe (a.drop (∑ K ∈ Ks₁, K.card / 2)) 2 ≤ gap2Q w bstar 2)
    (hy2q : countGe (b.drop ((∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2) + X.card)) 2 ≤ gap2Q w bstar 2) :
    let W₁ := ∑ K ∈ Ks₁, K.card / 2
    let W₂ := ∑ K ∈ (Ks.toFinset.erase K_star) \ Ks₁, K.card / 2
    let a' := a.drop W₁
    let b' := b.drop (W₂ + X.card)
    let H := deleteVertsEdges (delIntEdgesList G Ks) X
    ((countGe a' u + countGe b' v - 1 : ℕ) : ℤ) - (tauAB H (u - 1) (v - 1) : ℤ) - (w : ℤ) ≤
      max ((gap2Q w bstar 2 : ℤ) - 1 - w)
        (((min (countGe a' u) (gap2Q w bstar u) + min (countGe b' v) (gap2Q w bstar v) - 1 : ℕ) : ℤ) - w) := by
  intro W₁ W₂ a' b' H
  have hxu2 : countGe a' u ≤ countGe a' 2 := countGe_antitone_nat a' hu
  have hyv2 : countGe b' v ≤ countGe b' 2 := countGe_antitone_nat b' hv
  have hq2 := gap2Q_mul_le w bstar 2
  have hq3 := gap2Q_mul_le w bstar 3
  have hq3_lt : gap2Q w bstar 3 + 1 ≤ gap2Q w bstar 2 := by unfold gap2Q; omega
  have hq2_pos : 1 ≤ gap2Q w bstar 2 := by unfold gap2Q; omega
  by_cases hxu0 : countGe a' u = 0
  · refine le_trans ?_ (le_max_left _ _); rw [hxu0, zero_add]
    have : countGe b' v ≤ gap2Q w bstar 2 := le_trans hyv2 hy2q
    omega
  · by_cases hyv0 : countGe b' v = 0
    · refine le_trans ?_ (le_max_left _ _); rw [hyv0, add_zero]
      have : countGe a' u ≤ gap2Q w bstar 2 := le_trans hxu2 hx2q
      omega
    · by_cases hxgt : gap2Q w bstar u < countGe a' u
      · have hu3 : 3 ≤ u := by
          by_contra hlt; have hu2 : u = 2 := by omega
          subst hu2; change countGe a' 2 ≤ gap2Q w bstar 2 at hx2q; omega
        have hqu : gap2Q w bstar u ≤ gap2Q w bstar 3 := gap2Q_anti w bstar hu3
        have hq := lemma43_q_obstruction ha hb hArr hK hKs₁ (X := X) (bstar := bstar) (u := u) (v := v)
          hbstar hu (by omega) (by rw [hw_eq]; exact hxgt) (by change 1 ≤ countGe b' v; omega)
        dsimp only at hq; rw [hw_eq] at hq
        change countGe a' u + countGe b' v ≤ gap2Q w bstar u + 1 + tauAB H (u - 1) (v - 1) at hq
        exact le_trans (by omega) (le_max_left _ _)
      · by_cases hygt : gap2Q w bstar v < countGe b' v
        · have hv3 : 3 ≤ v := by
            by_contra hlt; have hv2 : v = 2 := by omega
            subst hv2; change countGe b' 2 ≤ gap2Q w bstar 2 at hy2q; omega
          have hqv : gap2Q w bstar v ≤ gap2Q w bstar 3 := gap2Q_anti w bstar hv3
          have hq := lemma43_q_obstruction_symm ha hb hArr hK hKs₁ (X := X) (bstar := bstar) (u := u) (v := v)
            hbstar (by omega) hv (by rw [hw_eq]; exact hygt) (by change 1 ≤ countGe a' u; omega)
          dsimp only at hq; rw [hw_eq] at hq
          change countGe b' v + countGe a' u ≤ gap2Q w bstar v + 1 + tauAB H (u - 1) (v - 1) at hq
          exact le_trans (by omega) (le_max_left _ _)
        · have hxle : min (countGe a' u) (gap2Q w bstar u) = countGe a' u := min_eq_left (by omega)
          have hyle : min (countGe b' v) (gap2Q w bstar v) = countGe b' v := min_eq_left (by omega)
          rw [hxle, hyle]; exact le_trans (by omega) (le_max_right _ _)
end Erdos561
end Mod104
