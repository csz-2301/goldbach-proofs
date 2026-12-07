import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M25
import Conjectures.Erdos.P561.M27
import Conjectures.Erdos.P561.M31
import Conjectures.Erdos.P561.M33
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod182
open Finset
namespace Erdos561
private lemma anchor_slice {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h)
    (hu : w.u = 1) : layerW c.F h + w.w_star = c.Δ + (w.a'.length + countGe w.b' h - 1) := by
  have hv : w.v = h := by linarith only [w.huv, hu]
  have hW := w.hWh
  change layerW c.F h = (w.W₁ + w.W₂ + c.X.card) + (countGe w.a' w.u + countGe w.b' w.v - 1) at hW
  rw [hu, hv, countGe_one_eq_length w.ha'] at hW
  have hD := w.hsumΔ
  change w.W₁ + w.w_star + w.W₂ + c.X.card = c.Δ at hD
  linarith only [hW, hD]
private lemma anchor_pos {c : CaseIICtx} {h : ℕ} (w : TrappedWitness c h) (hu : w.u = 1) :
    w.w_star + 2 ≤ w.a'.length + countGe w.b' h := by
  have hW := (mem_trappedLayers_iff.mp w.hhT).2
  have hsum := anchor_slice w hu
  have hs := isValidSeq_length_pos w.ha'
  have hp : 1 ≤ w.a'.length + countGe w.b' h := le_trans hs (Nat.le_add_right ..)
  linarith only [hW, hsum, Nat.sub_add_cancel hp, Nat.zero_le (layerW c.F' h)]
private lemma two_counts_in_pack (l : List ℕ) {j : ℕ} (hj : 3 ≤ j) :
    countGe l 2 + 2 * countGe l j ≤ (l.filter (fun x => decide (2 ≤ x))).sum := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    by_cases hx : j ≤ x
    · have hx2 : 2 ≤ x := le_trans (by decide : 2 ≤ 3) (le_trans hj hx)
      simp only [countGe, List.filter_cons, hx, hx2, decide_true, if_true, List.length_cons,
        List.sum_cons, Nat.mul_add, Nat.mul_one] at ih ⊢
      linarith only [ih, hx, hj]
    · by_cases hx2 : 2 ≤ x
      · simp only [countGe, List.filter_cons, hx, hx2, decide_true, decide_false, if_true,
          if_false, Bool.false_eq_true, List.length_cons, List.sum_cons] at ih ⊢
        linarith only [ih, hx2]
      · simpa only [countGe, List.filter_cons, hx, hx2, decide_false, Bool.false_eq_true, if_false] using ih
private lemma two_thirds {c : CaseIICtx} (top : CaseIITopData c) {h : ℕ} (w : TrappedWitness c h) :
    3*w.b_star+1 ≤ 2*w.w_star := by
  have h := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at h
  linarith only [h, Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),
    (c.hcomp w.K_star w.hK).hge, w.hK_card]
private lemma anchor_two_no_predecessor {c : CaseIICtx} (top : CaseIITopData c)
    (w : TrappedWitness c 2) (o : FitBdryOneFitOverflow w) {j : ℕ} (hj : 3 ≤ j) :
    2 * countGe w.b' j ≤ w.w_star := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA, w.hK_card]
  have hpack := fitBdry_open_budget_reserve w hs le_rfl o.hnotZO (anchor_slice w o.hu1).le
  have h := (two_counts_in_pack w.b' hj).trans hpack
  have hy2 : countGe w.b' 2 ≤ w.w_star := by
    have hv : w.v = 2 := by linarith only [o.hu1, w.huv]
    exact le_trans (le_of_eq (congrArg (countGe w.b') hv.symm)) (le_trans w.hyv_hi (Nat.sub_le ..))
  let t := w.w_star + 1 - countGe w.b' 2
  change countGe w.b' 2 + 2 * countGe w.b' j ≤ w.w_star + (w.b_star - t) at h
  have ht : t + countGe w.b' 2 = w.w_star + 1 := Nat.sub_add_cancel (Nat.le_succ_of_le hy2)
  by_cases hb : w.b_star ≤ t
  · rw [Nat.sub_eq_zero_of_le hb, Nat.add_zero] at h
    linarith only [h, Nat.zero_le (countGe w.b' 2)]
  · have htb := Nat.le_of_lt (Nat.lt_of_not_ge hb)
    linarith only [h, ht, Nat.sub_add_cancel htb, fitBdry_bstar_lt_wstar top w]
theorem fitBdry_open_small_close {c : CaseIICtx} (top : CaseIITopData c)
    {h₀ h₁ : ℕ} (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (v : FitBdryViolatingSlice w h₁)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ u : TrappedWitness c h, u.v ≠ 1)
    (hsmall : 3*countGe w.b' 2 ≤ 2*w.w_star+4) : c.Goal := by
  obtain done | ⟨j, hj, _, _, _, _, hbig, _⟩ := fitBdry_open_higher_small_or top w o.hu1 o.hfitA
    o.hnotZO o.hb_notfit o.ht_gt v.hh v.hnotZO v.hgt hno hsmall
  · exact done
  obtain ⟨hsx, hx, _⟩ := fitBdry_open_higher_counts w o.hu1 o.hfitA o.hnotZO
  have hj3 := (mem_Icc.mp hj).1
  by_cases he : h₀ = 2
  · subst h₀
    exfalso
    linarith only [anchor_two_no_predecessor top w o hj3, hx, hbig]
  · have hh : 3 ≤ h₀ := lt_of_le_of_ne w.hh_bounds.1 (Ne.symm he)
    have hp := fitBdry_open_budget_pack_three top w (by linarith only [hsx]) hh o.hnotZO (anchor_slice w o.hu1).le
    have h3 := (Nat.mul_le_mul_right (countGe w.b' h₀) hh).trans ((fitBdry_open_filtered_mul ..).trans hp)
    have hmono := countGe_antitone_nat w.b' (le_trans (by decide : 2 ≤ 3) hj3)
    exfalso
    linarith only [h3, anchor_pos w o.hu1, hsx, hbig, hmono, hsmall]
private lemma tail_sum_mono (l : List ℕ) {h j : ℕ} (hhj : h ≤ j) :
    (l.filter (fun x => decide (j ≤ x))).sum ≤ (l.filter (fun x => decide (h ≤ x))).sum := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    by_cases hj : j ≤ x
    · simpa only [List.filter_cons, hj, le_trans hhj hj, decide_true, if_true, List.sum_cons,
        Nat.add_le_add_iff_left] using ih
    · by_cases hh : h ≤ x
      · simpa only [List.filter_cons, hj, hh, decide_false, decide_true, Bool.false_eq_true,
          if_false, if_true, List.sum_cons] using le_trans ih (Nat.le_add_left _ x)
      · simpa only [List.filter_cons, hj, hh, decide_false, Bool.false_eq_true, if_false] using ih
theorem fitBdry_open_anchor_large {c : CaseIICtx} (top : CaseIITopData c) {h : ℕ}
    (w : TrappedWitness c h) (o : FitBdryOneFitOverflow w)
    (hlarge : 2*w.w_star+4 < 3*countGe w.b' 2) :
    3 ≤ h ∧ h*countGe w.b' h ≤ w.w_star ∧
    countGe w.a' 2 + 2 ≤ countGe w.b' h ∧
    ∀ j, h ≤ j → countGe w.b' j ≤ gap2Q w.w_star w.b_star j := by
  obtain ⟨hsx, _, _⟩ := fitBdry_open_higher_counts w o.hu1 o.hfitA o.hnotZO
  have hs : w.a'.length ≤ w.w_star := by linarith only [hsx]
  have hh : 3 ≤ h := by
    by_contra! hle
    have he : h = 2 := le_antisymm (Nat.le_of_lt_succ hle) w.hh_bounds.1
    subst h
    rcases fitBdry_open_budget_two w hs o.hnotZO (anchor_slice w o.hu1).le with h | h
    · linarith only [h, hlarge, Nat.zero_le w.w_star]
    · linarith only [h, hlarge, two_thirds top w]
  have hpack := fitBdry_open_budget_pack_three top w hs hh o.hnotZO (anchor_slice w o.hu1).le
  refine ⟨hh, (fitBdry_open_filtered_mul ..).trans hpack, by linarith only [hsx, anchor_pos w o.hu1], ?_⟩
  intro j hj
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos j)).mpr
  have hJ := (fitBdry_open_filtered_mul w.b' j).trans ((tail_sum_mono w.b' hj).trans hpack)
  have h1 : 1 ≤ j := le_trans (by decide : 1 ≤ 3) (le_trans hh hj)
  have hY := (Nat.mul_le_mul_right (countGe w.b' j) h1).trans hJ
  rw [Nat.one_mul] at hY
  rw [Nat.mul_comm, Nat.succ_mul]
  linarith only [hY, hJ, Nat.zero_le w.b_star]
end Erdos561
end Mod182
section Mod183
open Finset
namespace Erdos561
private lemma anchor_single_le {W d w s y : ℕ} (hs : s ≤ w) (hs1 : 1 ≤ s)
    (hle : W + w ≤ d + (s + y - 1)) : W ≤ d + (y - (w + 1 - s)) := by
  let c := w + 1 - s
  have hc : c + s = w + 1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have he := Nat.sub_add_cancel (show 1 ≤ s + y from le_trans hs1 (Nat.le_add_right ..))
  have hlin : W + c ≤ d + y := by linarith only [hle, he, hc]
  change W ≤ d + (y - c)
  by_cases hy : c ≤ y
  · linarith only [hlin, Nat.sub_add_cancel hy]
  · linarith only [hlin, Nat.lt_of_not_ge hy, Nat.zero_le (y - c)]
private lemma anchor_mixed_size {W d w x y : ℕ}
    (hp : d < W) (hle : W + w ≤ d + (x + y - 1)) : w + 2 ≤ x + y := by omega
theorem fitBdry_open_higher_anchor_slice_of_cap {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (S : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (hy2 : 9 * countGe w.b' 2 ≤ 8*w.w_star+2)
    (h3 : 3 ≤ h₀) (ha : h₀ * countGe w.b' h₀ ≤ w.w_star)
    {h : ℕ} (hh : h ∈ Icc 2 c.D) (hn : ¬ IsZOCovered c h)
    (hgt : c.Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length)) < layerW c.F h) :
    h₀ ≤ 8 ∧ h ≤ 8 ∧ ∃ U V, 2 ≤ U ∧ 2 ≤ V ∧ U + V = h + 1 ∧
      (U = 2 ∨ U = 3 ∧ V = 2 ∧ h₀ ≤ 4) ∧ V < h₀ ∧
      (V = 2 ∨ gap2Q w.w_star w.b_star V < countGe w.b' V) ∧
      w.w_star + 2 ≤ countGe w.a' U + countGe w.b' V ∧
      layerW c.F h + w.w_star ≤ c.Δ + (countGe w.a' U + countGe w.b' V - 1) := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [S.hfitA, w.hK_card]
  have hsE : w.a'.length + excessSum w.a' ≤ w.w_star := by
    have ht := fitBdry_Ea_lt_c w S.hu1 S.hfitA S.hnotZO
    linarith only [ht, Nat.sub_add_cancel (Nat.le_succ_of_le hs)]
  have hv : w.v = h₀ := by linarith only [w.huv, S.hu1]
  have hanc : layerW c.F' h₀ + w.w_star < countGe w.a' w.u + countGe w.b' w.v - 1 := w.hW'_lt
  rw [S.hu1, hv, countGe_one_eq_length w.ha'] at hanc
  have hs1 := isValidSeq_length_pos w.ha'
  have hsl := Nat.sub_add_cancel (show 1 ≤ w.a'.length + countGe w.b' h₀ from le_trans hs1 (Nat.le_add_right ..))
  have hEY : excessSum w.a' + 2 ≤ countGe w.b' h₀ := by linarith only [hanc, hsl, hsE]
  have hbd := top.hbdry3 w.K_star w.hK
  change 3 * w.b_star ≤ c.D - 1 at hbd
  have hbc : 3 * w.b_star + 1 ≤ 2 * w.w_star := by
    linarith only [hbd, (c.hcomp w.K_star w.hK).hge, w.hK_card,
      Nat.sub_add_cancel (show 1 ≤ c.D from le_trans (by decide) c.hD5)]
  have h9y := hy2
  obtain ⟨U,V,hU,hV,hUV,hW⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 w hno hh hn
  have hU2 : 2 ≤ U := by
    by_contra hlt
    have hu : U = 1 := by omega
    have hv : V = h := by linarith only [hUV, hu]
    rw [hu, hv, countGe_one_eq_length w.ha'] at hW
    exact (Nat.not_lt.mpr (anchor_single_le hs hs1 hW)) hgt
  have hp : c.Δ < layerW c.F h :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hgt
  have hxy := anchor_mixed_size hp hW
  have hyv := countGe_antitone_nat w.b' hV
  have hx9 : w.w_star + 16 ≤ 9 * countGe w.a' U := by linarith only [hxy, hyv, h9y]
  have hxe := mul_countGe_le_excessSum w.ha' hU2
  have hx (k : ℕ) (hk : k+1 ≤ U) : k * countGe w.a' U ≤ excessSum w.a' :=
    (Nat.mul_le_mul_right _ (show k ≤ U-1 by omega)).trans hxe
  have hy (k : ℕ) (hk : k ≤ h₀) : k * countGe w.b' h₀ ≤ w.w_star :=
    (Nat.mul_le_mul_right _ hk).trans ha
  have hx1 : countGe w.a' U ≤ excessSum w.a' := by simpa only [one_mul] using hx 1 hU2
  have h3y := hy 3 h3
  have hsmall : h₀ ≤ 8 := by
    by_contra hbig
    have hh9 := hy 9 (Nat.lt_of_not_ge hbig)
    linarith only [hh9, hx1, hx9, hEY]
  have hlow : V < h₀ := by
    by_contra hlarge
    have hmono := countGe_antitone_nat w.b' (Nat.le_of_not_gt hlarge)
    linarith only [hmono, h3y, hEY, hx1, hxy]
  have htrig : V = 2 ∨ gap2Q w.w_star w.b_star V < countGe w.b' V := by
    by_cases he : V = 2
    · exact Or.inl he
    right
    by_contra hq
    have hm := (Nat.mul_le_mul_left (V+1) (Nat.le_of_not_gt hq)).trans (gap2Q_mul_le ..)
    have h4 := Nat.mul_le_mul_right (countGe w.b' V) (show 4 ≤ V+1 by omega)
    linarith only [h4, hm, hbc, h3y, hx1, hEY, hxy]
  have hur : U = 2 ∨ U = 3 ∧ V = 2 ∧ h₀ ≤ 4 := by
    by_cases he : U = 2
    · exact Or.inl he
    right
    have hu3 : 3 ≤ U := by omega
    have hule : U ≤ 3 := by
      by_contra hlarge
      have hxu := hx 3 (Nat.lt_of_not_ge hlarge)
      linarith only [h3y, hx9, hxu, hEY]
    have hue := Nat.le_antisymm hule hu3
    have h04 : h₀ ≤ 4 := by
      by_contra hlarge
      have h5 := hy 5 (Nat.lt_of_not_ge hlarge)
      linarith only [h5, hx 2 hu3, hx9, hEY]
    refine ⟨hue, ?_, h04⟩
    by_contra hvn
    have hve : V = 3 := by omega
    have hxpos : 1 ≤ countGe w.a' U := by linarith only [hx9]
    have ht := fitBdry_tau_uv_dominates_ge5 top w hsE hU2 hV
      (show 5 ≤ U+V by linarith only [hu3, hV]) hxpos
    have htlin := Nat.sub_le_iff_le_add.mp ht
    rw [hue, hve] at hUV hW htlin
    refine hn ⟨2, 2, by omega, Or.inr (Or.inr ⟨by decide, by decide⟩), ?_⟩
    change countGe w.a' 3 + countGe w.b' 3 - 1 ≤ tauAB c.H 2 2 + w.w_star at htlin
    linarith only [htlin, hW]
  have hh8 : h ≤ 8 := by rcases hur with he | ⟨hu, hv, _⟩ <;> omega
  exact ⟨hsmall, hh8, U, V, hU2, hV, hUV, hur, hlow, htrig, hxy, hW⟩
private lemma anchor_dom_of_le {W d w s y : ℕ} (hp : d < W) (hs : s ≤ w) (hs1 : 1 ≤ s)
    (h : W ≤ d + (y - (w + 1 - s))) : W + w ≤ d + (s + y - 1) := by
  let c := w+1-s
  have hcs : c+s = w+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  change W ≤ d + (y-c) at h
  have hy : c ≤ y := by
    by_contra hn
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hn)),Nat.add_zero] at h
    exact (Nat.not_lt_of_ge h) hp
  have hsy : 1 ≤ s+y := le_trans hs1 (Nat.le_add_right ..)
  linarith only [h, hcs, Nat.sub_add_cancel hy, Nat.sub_add_cancel hsy]
abbrev FitBdryMixedSuccessors {c : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness c h₀) : Prop :=
  ∀ h ∈ Icc 2 c.D, ¬ IsZOCovered c h →
    c.Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length)) < layerW c.F h →
    ∃ V, 2 ≤ V ∧ h = V+1 ∧ h < h₀ ∧
      (V = 2 ∨ gap2Q w.w_star w.b_star V < countGe w.b' V) ∧
      w.w_star + 2 ≤ countGe w.a' 2 + countGe w.b' V ∧
      layerW c.F h + w.w_star ≤ c.Δ + (countGe w.a' 2 + countGe w.b' V - 1)
abbrev FitBdryHigherLargeWindow {c : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness c h₀) : Prop :=
  4 ≤ h₀ ∧ h₀ ≤ 8 ∧ (∀ h ∈ Icc 9 c.D, IsZOCovered c h) ∧
  FitBdryMixedSuccessors w
theorem fitBdry_open_higher_large_window_of_cap {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (S : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (hy2 : 9 * countGe w.b' 2 ≤ 8*w.w_star+2)
    (hlarge : 2*w.w_star+4 < 3*countGe w.b' 2)
    (htrig : ∃ j ∈ Icc 3 c.D, gap2Q w.w_star w.b_star j < countGe w.b' j)
    {h₁ : ℕ} (hh₁ : h₁ ∈ Icc 2 c.D) (hn₁ : ¬ IsZOCovered c h₁)
    (hgt₁ : c.Δ + (countGe w.b' h₁ - (w.w_star + 1 - w.a'.length)) < layerW c.F h₁) :
    FitBdryHigherLargeWindow w := by
  obtain ⟨h3, hanchor, _, htrAbove⟩ := fitBdry_open_anchor_large top w S hlarge
  obtain ⟨j, hj, htr⟩ := htrig
  have hj3 := (mem_Icc.mp hj).1
  have hjlo : j < h₀ := Nat.lt_of_not_ge (fun htoo => (Nat.not_lt.mpr (htrAbove j htoo)) htr)
  have h4 : 4 ≤ h₀ := by linarith only [hjlo,hj3]
  have hc := fitBdry_open_higher_anchor_slice_of_cap top w S hno hy2 h3 hanchor hh₁ hn₁ hgt₁
  have hsx := (fitBdry_open_higher_counts w S.hu1 S.hfitA S.hnotZO).1
  have hs : w.a'.length ≤ w.w_star := by linarith only [hsx]
  have hs1 := isValidSeq_length_pos w.ha'
  have hv : w.v = h₀ := by linarith only [w.huv,S.hu1]
  have hanchW : layerW c.F h₀ = w.W₁ + w.W₂ + c.X.card +
      (countGe w.a' w.u + countGe w.b' w.v - 1) := w.hWh
  rw [hv,S.hu1,countGe_one_eq_length w.ha'] at hanchW
  have hde : w.W₁ + w.w_star + w.W₂ + c.X.card = c.Δ := w.hsumΔ
  have hsafe : layerW c.F h₀ ≤ c.Δ + (countGe w.b' h₀ - (w.w_star+1-w.a'.length)) :=
    anchor_single_le hs hs1 (by linarith only [hanchW,hde])
  obtain ⟨_, _, ⟨U,V,hU,hV,_,_,_,_,hxy,_⟩⟩ := hc
  have hxy2 : w.w_star+2 ≤ countGe w.a' 2 + countGe w.b' 2 :=
    le_trans hxy (Nat.add_le_add (countGe_antitone_nat _ hU) (countGe_antitone_nat _ hV))
  have hbd := top.hbdry3 w.K_star w.hK
  change 3 * w.b_star ≤ c.D - 1 at hbd
  have hbc : 3 * w.b_star + 1 ≤ 2 * w.w_star := by
    linarith only [hbd, (c.hcomp w.K_star w.hK).hge, w.hK_card,
      Nat.sub_add_cancel (show 1 ≤ c.D from le_trans (by decide) c.hD5)]
  have h9y := hy2
  have h8 := (fitBdry_open_higher_anchor_slice_of_cap top w S hno hy2 h3 hanchor hh₁ hn₁ hgt₁).1
  refine ⟨h4,h8,?_,?_⟩
  · intro h hh
    obtain ⟨hh9,hd⟩ := mem_Icc.mp hh
    have hh2 : h ∈ Icc 2 c.D := mem_Icc.mpr ⟨le_trans (by decide) hh9, hd⟩
    by_contra hn
    have hss : layerW c.F h ≤ c.Δ + (countGe w.b' h - (w.w_star+1-w.a'.length)) := by
      by_contra hbad
      have h8h := (fitBdry_open_higher_anchor_slice_of_cap top w S hno hy2 h3 hanchor hh2 hn
        (Nat.lt_of_not_ge hbad)).2.1
      linarith only [h8h,hh9]
    have hpos : c.Δ < layerW c.F h := by
      by_contra hle
      exact hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le_trans (Nat.le_of_not_gt hle) (Nat.le_add_right ..)⟩
    have hdom := anchor_dom_of_le hpos hs hs1 hss
    have hwt := (fitBdry_open_filtered_mul w.b' h).trans
      (fitBdry_open_budget_pack top w hs (le_trans (by decide) hh9) hn hdom)
    have h9m := (Nat.mul_le_mul_right (countGe w.b' h) hh9).trans hwt
    linarith only [h9y,h9m,hsx,hxy2,anchor_mixed_size hpos hdom]
  · intro h hh hn hgt
    obtain ⟨_,_,U,V,hU,hV,hUV,hcases,hVlt,ht,hxy,hW⟩ :=
      fitBdry_open_higher_anchor_slice_of_cap top w S hno hy2 h3 hanchor hh hn hgt
    have hne : h ≠ h₀ := fun he => (Nat.not_lt.mpr hsafe) (he ▸ hgt)
    rcases hcases with rfl | ⟨rfl,rfl,h04⟩
    · have he : h = V+1 := by linarith only [hUV]
      have hhlo : h < h₀ := lt_of_le_of_ne (by linarith only [he,hVlt]) hne
      exact ⟨V,hV,he,hhlo,ht,hxy,hW⟩
    · exact False.elim (hne (by linarith only [hUV,h4,h04]))
abbrev FitBdryHigherUnique {c : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness c h₀) (J : ℕ) : Prop :=
  J ∈ Icc 3 c.D ∧ J + 1 < h₀ ∧ gap2Q w.w_star w.b_star J < countGe w.b' J ∧
  (∀ j ∈ Icc 2 c.D, gap2Q w.w_star w.b_star j < countGe w.b' j → j ≤ J) ∧
  ¬ IsZOCovered c (J+1) ∧
  c.Δ + (countGe w.b' (J+1) - (w.w_star + 1 - w.a'.length)) < layerW c.F (J+1) ∧
  w.w_star + 2 ≤ countGe w.a' 2 + countGe w.b' J ∧
  layerW c.F (J+1) + w.w_star ≤ c.Δ + (countGe w.a' 2 + countGe w.b' J - 1) ∧
  (∀ h ∈ Icc 2 c.D, ¬ IsZOCovered c h → h ≠ J+1 →
    layerW c.F h + w.w_star ≤ c.Δ + (w.a'.length + countGe w.b' h - 1))
theorem fitBdry_open_higher_unique_of_successors {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (S : FitBdryOneFitOverflow w)
    (hyw : countGe w.b' 2 ≤ w.w_star+1)
    (hlarge : 2*w.w_star+4 < 3*countGe w.b' 2)
    (htrig : ∃ j ∈ Icc 3 c.D, gap2Q w.w_star w.b_star j < countGe w.b' j)
    (hclass : FitBdryMixedSuccessors w)
    {h₁ : ℕ} (hh₁ : h₁ ∈ Icc 2 c.D) (hn₁ : ¬ IsZOCovered c h₁)
    (hgt₁ : c.Δ + (countGe w.b' h₁ - (w.w_star + 1 - w.a'.length)) < layerW c.F h₁) :
    ∃ J, FitBdryHigherUnique w J ∧ h₁ = J+1 := by
  classical
  have ⟨_, hanchor, hx2, hstop⟩ := fitBdry_open_anchor_large top w S hlarge
  have hs : w.a'.length ≤ w.w_star := by linarith only [S.hfitA,w.hK_card]
  have hv : w.v = h₀ := by linarith only [w.huv,S.hu1]
  have hanc : layerW c.F' h₀ + w.w_star < countGe w.a' w.u + countGe w.b' w.v - 1 := w.hW'_lt
  rw [S.hu1, hv, countGe_one_eq_length w.ha'] at hanc
  have hs1 := isValidSeq_length_pos w.ha'
  have hsl := Nat.sub_add_cancel (show 1 ≤ w.a'.length + countGe w.b' h₀ from le_trans hs1 (Nat.le_add_right ..))
  have hsy : w.w_star + 2 ≤ w.a'.length + countGe w.b' h₀ := by linarith only [hanc,hsl]
  have key {j : ℕ} (ht : gap2Q w.w_star w.b_star j < countGe w.b' j) :
      2*countGe w.b' h₀ < countGe w.b' j := by
    have hj : j < h₀ := Nat.lt_of_not_ge (fun hle => (Nat.not_lt.mpr (hstop j hle)) ht)
    have hbig : 2*w.w_star+1+w.b_star < countGe w.b' j * (j+1) :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos j)).mp ht
    by_contra hle
    have hmul := Nat.mul_le_mul (Nat.le_of_not_gt hle) (Nat.succ_le_of_lt hj)
    rw [Nat.mul_assoc, Nat.mul_comm (countGe w.b' h₀) h₀] at hmul
    linarith only [hmul,hbig,hanchor]
  have above {h : ℕ} (hh : h ∈ Icc 2 c.D) (hn : ¬ IsZOCovered c h)
      (hgt : c.Δ + (countGe w.b' h - (w.w_star + 1 - w.a'.length)) < layerW c.F h)
      {j : ℕ} (ht : gap2Q w.w_star w.b_star j < countGe w.b' j) : j < h := by
    obtain ⟨V,hV,_,_,_,_,hdom⟩ := hclass h hh hn hgt
    by_contra hle
    have hjh := countGe_antitone_nat w.b' (Nat.le_of_not_gt hle)
    have hyv := countGe_antitone_nat w.b' hV
    have he : countGe w.a' 2 + countGe w.b' V ≤ w.a'.length + countGe w.b' h := by
      linarith only [key ht,hsy,hx2,hyw,hyv,hjh]
    have hss := le_trans hdom (Nat.add_le_add_left (Nat.sub_le_sub_right he 1) c.Δ)
    exact (Nat.not_lt.mpr (anchor_single_le hs hs1 hss)) hgt
  obtain ⟨J,hJ,e,hJ₀,hJtr,hsize,hdom⟩ := hclass h₁ hh₁ hn₁ hgt₁
  obtain ⟨j,hj,htr⟩ := htrig
  have hj3 := (mem_Icc.mp hj).1
  have hpre := above hh₁ hn₁ hgt₁ htr
  have hJ3 : 3 ≤ J := by linarith only [e,hj3,hpre]
  have htJ := hJtr.resolve_left (show J ≠ 2 by linarith only [hJ3])
  have hJD : J ≤ c.D := by linarith only [(mem_Icc.mp hh₁).2,e]
  have hmax (k : ℕ) (_ : k ∈ Icc 2 c.D) (htr : gap2Q w.w_star w.b_star k < countGe w.b' k) : k ≤ J := by
    linarith only [above hh₁ hn₁ hgt₁ htr,e]
  refine ⟨J, ⟨mem_Icc.mpr ⟨hJ3,hJD⟩, e ▸ hJ₀, htJ, hmax, e ▸ hn₁, e ▸ hgt₁, hsize, e ▸ hdom, ?_⟩, e⟩
  intro h hh hn hne
  have hp : c.Δ < layerW c.F h := by
    by_contra hle
    exact hn ⟨0,_ ,Nat.zero_add _,Or.inl rfl,le_trans (Nat.le_of_not_gt hle) (Nat.le_add_right ..)⟩
  apply anchor_dom_of_le hp hs hs1
  by_contra hbad
  have hgt := Nat.lt_of_not_ge hbad
  obtain ⟨V,hV,hve,_,hor,_,_⟩ := hclass _ hh hn hgt
  have habove := above hh hn hgt htJ
  have hV3 : 3 ≤ V := by linarith only [hve,habove,hJ3]
  have hVtr := hor.resolve_left (show V ≠ 2 by linarith only [hV3])
  have hVD : V ≤ c.D := by linarith only [(mem_Icc.mp hh).2,hve]
  have hVJ := hmax V (mem_Icc.mpr ⟨hV,hVD⟩) hVtr
  exact hne (by linarith only [hVJ,hve,habove])
theorem fitBdry_open_higher_unique_of_cap {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (S : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (hy2 : 9 * countGe w.b' 2 ≤ 8*w.w_star+2)
    (hlarge : 2*w.w_star+4 < 3*countGe w.b' 2)
    (htrig : ∃ j ∈ Icc 3 c.D, gap2Q w.w_star w.b_star j < countGe w.b' j)
    {h₁ : ℕ} (hh₁ : h₁ ∈ Icc 2 c.D) (hn₁ : ¬ IsZOCovered c h₁)
    (hgt₁ : c.Δ + (countGe w.b' h₁ - (w.w_star + 1 - w.a'.length)) < layerW c.F h₁) :
    ∃ J, FitBdryHigherUnique w J ∧ h₁ = J+1 := by
  have cl := (fitBdry_open_higher_large_window_of_cap top w S hno hy2 hlarge htrig hh₁ hn₁ hgt₁).2.2.2
  exact fitBdry_open_higher_unique_of_successors top w S (by linarith only [hy2]) hlarge htrig cl hh₁ hn₁ hgt₁
theorem fitBdry_open_higher_before {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (S : FitBdryOneFitOverflow w)
    (hlarge : 2*w.w_star+4 < 3*countGe w.b' 2)
    {J : ℕ} (H : FitBdryHigherUnique w J) :
    (∀ h ∈ Icc 3 J, gap2Q w.w_star w.b_star h < countGe w.b' h) ∧
    (∀ h ∈ Icc 2 J, IsZOCovered c h) := by
  obtain ⟨hJ,hJ0,_,_,_,_,hbig,_,hother⟩ := H
  obtain ⟨_,hp,hx,_⟩ := fitBdry_open_anchor_large top w S hlarge
  have hJ3 := (mem_Icc.mp hJ).1
  have h3 := (Nat.mul_le_mul_right (countGe w.b' h₀) (show 3 ≤ h₀ by linarith only [hJ3,hJ0])).trans hp
  have hb := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at hb
  have hbc : 3*w.b_star+1 ≤ 2*w.w_star := by
    linarith only [hb,(c.hcomp w.K_star w.hK).hge, w.hK_card,
      Nat.sub_add_cancel (show 1 ≤ c.D from le_trans (by decide) c.hD5)]
  have htr (h : ℕ) (hh : h ∈ Icc 3 J) : gap2Q w.w_star w.b_star h < countGe w.b' h := by
    obtain ⟨h3h, hJup⟩ := mem_Icc.mp hh
    by_contra hn
    have h4 := Nat.mul_le_mul_right (countGe w.b' h) (show 4 ≤ h+1 by linarith only [h3h])
    have hm := (Nat.mul_le_mul_left (h+1) (Nat.le_of_not_gt hn)).trans (gap2Q_mul_le ..)
    have hmono := countGe_antitone_nat w.b' hJup
    linarith only [h3,hx,hbig,h4,hm,hmono,hbc]
  refine ⟨htr,?_⟩
  intro h hh
  obtain ⟨h2h,hJup⟩ := mem_Icc.mp hh
  by_contra hn
  have hss := hother h (mem_Icc.mpr ⟨h2h,le_trans hJup (mem_Icc.mp hJ).2⟩) hn (by linarith only [hJup])
  by_cases he : h = 2
  · subst h
    have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,S.hfitA]
    rcases fitBdry_open_budget_two w hs hn hss with h | h <;> linarith only [hlarge,h,hbc]
  · have hh3 := lt_of_le_of_ne h2h (Ne.symm he)
    exact hn (fitBdry_blue_trig_single_slice_ZO top w h2h (htr h (mem_Icc.mpr ⟨hh3,hJup⟩)) hss).2
theorem fitBdry_open_nine_le {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (hy2 : countGe w.b' 2 ≤ gap2Q w.w_star w.b_star 2) :
    9*countGe w.b' 2 ≤ 8*w.w_star+2 := by
  have hb := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at hb
  linarith only [hb, Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),
    (c.hcomp w.K_star w.hK).hge, w.hK_card,hy2,gap2Q_mul_le w.w_star w.b_star 2]
end Erdos561
end Mod183
section Mod184
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem fitBdry_joint_extract_subgraph {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) :
    ∃ G : SimpleGraph (Fin ctx.N), G ≤ ctx.G ∧ Arrows G (starForestL w.a') (starForestL w.b') ∧
      delIntEdges G w.K_star = ctx.H := by
  let P := ctx.Ks.filter (fun K => decide (K ≠ w.K_star))
  have hP (K) : K ∈ P ↔ K ∈ ctx.Ks ∧ K ≠ w.K_star := by
    change K ∈ ctx.Ks.filter (fun K => decide (K ≠ w.K_star)) ↔ _
    rw [List.mem_filter,decide_eq_true_eq]
  have he : P.toFinset=ctx.Ks.toFinset.erase w.K_star := by
    ext K
    simp only [List.mem_toFinset,Finset.mem_erase,hP,and_comm]
  have hlen (l : List ℕ) (n : ℕ) (hp : 1 ≤ (l.drop n).length) : n < l.length := by
    by_contra hn
    rw [List.length_drop,Nat.sub_eq_zero_of_le (le_of_not_gt hn)] at hp
    exact (by decide : ¬ (1 ≤ (0 : ℕ))) hp
  have h₁ := hlen w.a w.W₁ (isValidSeq_length_pos w.ha')
  have h₂ := hlen w.b (w.W₂+ctx.X.card) (isValidSeq_length_pos w.hb')
  have hdisj : P.Pairwise Disjoint := ctx.hdisj.filter _
  have hrest : (∑ K ∈ P.toFinset \ w.Ks₁,K.card/2)=w.W₂ := by rw [he]; rfl
  have ha : (∑ K ∈ w.Ks₁,K.card/2)+(∅ : Finset (Fin ctx.N)).card=w.W₁ := Nat.add_zero _
  have hb : (∑ K ∈ P.toFinset \ w.Ks₁,K.card/2)+(ctx.X \ ∅).card = w.W₂+ctx.X.card := by
    rw [Finset.sdiff_empty,hrest]
  have arr := arrows_of_comp_bipartition w.ha w.hb w.hArr P hdisj ctx.X w.Ks₁
    (he ▸ w.hKs₁) ∅ (Finset.empty_subset _) (ha ▸ h₁) (hb ▸ h₂)
  rw [ha,hb] at arr
  refine ⟨_,(deleteVertsEdges_le _ _).trans (delIntEdgesList_le _ _),arr,?_⟩
  ext x y
  simp only [delIntEdges_adj,deleteVertsEdges,CaseIICtx.H,delIntEdgesList_adj_iff,hP]
  constructor
  · rintro ⟨⟨⟨hg,hp⟩,hx,hy⟩,hk⟩
    refine ⟨⟨hg,fun K hm => ?_⟩,hx,hy⟩
    by_cases heq : K=w.K_star
    · simpa only [heq] using hk
    · exact hp _ ⟨hm,heq⟩
  · rintro ⟨⟨hg,hh⟩,hx,hy⟩
    exact ⟨⟨⟨hg,fun K hK => hh K hK.1⟩,hx,hy⟩,hh _ w.hK⟩
theorem fitBdry_joint_extract {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀) :
    ∃ G : SimpleGraph (Fin ctx.N), Arrows G (starForestL w.a') (starForestL w.b') ∧
      delIntEdges G w.K_star = ctx.H := by
  obtain ⟨G,_,rest⟩ := fitBdry_joint_extract_subgraph w
  exact ⟨G,rest⟩
theorem fitBdry_joint_center_volume {N : ℕ} {G JG : SimpleGraph (Fin N)} (hle : JG ≤ G)
    {b : List ℕ} (c : (starForestL b).Copy JG) (K : Finset (Fin N))
    (J : Finset (Fin b.length)) (hJ : ∀ i ∈ J, c ⟨i,0⟩ ∈ K) :
    ∑ i ∈ J, (b[i]+1) ≤ K.card+∑ x ∈ K,(delIntEdges G K).degree x := by
  let I (i : Fin b.length) := (Finset.univ : Finset (Fin (b[i]+1))).filter (fun j => c ⟨i,j⟩ ∈ K)
  let V (i : Fin b.length) := (I i).image (fun j => c ⟨i,j⟩)
  have hin (i : Fin b.length) : Function.Injective (fun j : Fin (b[i]+1) => c ⟨i,j⟩) := by
    intro j k he
    exact eq_of_heq (Sigma.ext_iff.mp (c.injective he)).2
  have hcover : J.biUnion V ⊆ K := by
    intro x hx
    obtain ⟨i,_,hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hxi
    exact (Finset.mem_filter.mp hj).2
  have hdisj : (J : Set (Fin b.length)).PairwiseDisjoint V := by
    intro i _ k _ hne
    rw [Function.onFun,Finset.disjoint_left]
    intro x hx hy
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,_,he⟩ := Finset.mem_image.mp hy
    exact hne (congrArg Sigma.fst (c.injective he.symm))
  have hinside : (∑ i ∈ J,(I i).card) ≤ K.card := by
    have him (i : Fin b.length) : (V i).card=(I i).card := Finset.card_image_of_injective _ (hin i)
    have hle' := Finset.card_le_card hcover
    rw [Finset.card_biUnion hdisj] at hle'
    simpa only [him] using hle'
  let H := delIntEdges G K
  have hper (i : Fin b.length) (hi : i ∈ J) : b[i]+1 ≤ (I i).card+H.degree (c ⟨i,0⟩) := by
    let O := (Finset.univ : Finset (Fin (b[i]+1))).filter (fun j => c ⟨i,j⟩ ∉ K)
    have hsub : O.image (fun j => c ⟨i,j⟩) ⊆ H.neighborFinset (c ⟨i,0⟩) := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      have hout := (Finset.mem_filter.mp hj).2
      obtain rfl | ⟨p,rfl⟩ := Fin.eq_zero_or_eq_succ j
      · exact (hout (hJ i hi)).elim
      · rw [mem_neighborFinset,delIntEdges_adj]
        exact ⟨hle (c.toHom.map_rel (starForest_adj_center_leaf (s := b.length) (n := fun k => b[k]) i p)),
          fun h => hout h.2⟩
    have hcnt := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (hin i),H.card_neighborFinset_eq_degree] at hcnt
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (b[i]+1))))
      (p := fun j => c ⟨i,j⟩ ∈ K)
    change (I i).card+O.card=_ at hpart
    rw [Finset.card_univ,Fintype.card_fin] at hpart
    linarith only [hpart,hcnt]
  have hdeg : (∑ i ∈ J,H.degree (c ⟨i,0⟩)) ≤ ∑ x ∈ K,H.degree x := by
    calc
      (∑ i ∈ J,H.degree (c ⟨i,0⟩)) = ∑ x ∈ J.image (fun i => c ⟨i,0⟩),H.degree x := by
        rw [Finset.sum_image]
        exact fun _ _ _ _ he => congrArg Sigma.fst (c.injective he)
      _ ≤ _ := Finset.sum_le_sum_of_subset (fun x hx => by
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
        exact hJ i hi)
  have hsum := Finset.sum_le_sum hper
  simp only [Finset.sum_add_distrib] at hsum ⊢
  exact hsum.trans (Nat.add_le_add hinside hdeg)
end Erdos561
end Mod184
section Mod185
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
noncomputable def fitBdryJointLayer (a : List ℕ) (S : Finset (Fin a.length)) (h : ℕ) :=
  (Finset.univ.filter (fun i : Fin a.length => h ≤ a[i])).filter (fun i => i ∈ S)
private lemma leaves_le_degree {N : ℕ} {G H : SimpleGraph (Fin N)} {a : List ℕ} [DecidableRel H.Adj]
    (c : (starForestL a).Copy G) (i : Fin a.length)
    (hedge : ∀ j : Fin a[i], H.Adj (c ⟨i,0⟩) (c ⟨i,j.succ⟩)) :
    a[i] ≤ H.degree (c ⟨i,0⟩) := by
  have hsub : (Finset.univ : Finset (Fin a[i])).image (fun j => c ⟨i,j.succ⟩) ⊆
      H.neighborFinset (c ⟨i,0⟩) := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact (mem_neighborFinset ..).mpr (hedge j)
  have hinj : Function.Injective (fun j : Fin a[i] => c ⟨i,j.succ⟩) := fun _ _ he =>
    Fin.succ_injective _ (eq_of_heq (Sigma.mk.inj (c.injective he)).2)
  have hc := Finset.card_le_card hsub
  simpa only [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin,
    H.card_neighborFinset_eq_degree] using hc
theorem fitBdry_open_joint_color {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {U₀ : ℕ} (hU₀ : 1 ≤ U₀) (hx : 1 ≤ countGe w.a' U₀) :
    ∃ (S : Finset (Fin w.b'.length)) (r u : ℕ),
      r = min (tauAB ctx.H (U₀-1) 1) (countGe w.a' U₀-1) ∧ r+u=tauAB ctx.H (U₀-1) 1 ∧
      (fitBdryJointLayer w.b' Sᶜ 2).card ≤ u ∧
      (∀ h, 2 ≤ h → (fitBdryJointLayer w.b' Sᶜ h).card ≤ tauAB ctx.H 0 (h-1)) ∧
      ∑ i ∈ fitBdryJointLayer w.b' S 2,(w.b'[i]+1) ≤ w.K_star.card+w.b_star := by
  obtain ⟨G,hArr,hdel⟩ := fitBdry_joint_extract w
  have hHG : ctx.H ≤ G := hdel ▸ delIntEdges_le G w.K_star
  have hN : 0 < ctx.N := by
    have hcard : w.K_star.card ≤ ctx.N := by
      simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_le_univ w.K_star
    linarith only [w.hK_card,hcard]
  obtain ⟨U,⟨R₀,_,hRdeg,hBdeg⟩,hU⟩ := exists_min_tauAB ctx.H (U₀-1) 1
  obtain ⟨A,hA,hAsz⟩ := Finset.exists_subset_card_eq
    (s := U) (n := min U.card (countGe w.a' U₀-1)) (min_le_left ..)
  let B := U \ A
  have hAB : A.card+B.card=U.card := by
    rw [show B.card=U.card-A.card from Finset.card_sdiff_of_subset hA]
    exact Nat.add_sub_of_le (Finset.card_le_card hA)
  let R : SimpleGraph (Fin ctx.N) := {
    Adj := fun x y => ctx.H.Adj x y ∧ (x ∈ A ∨ y ∈ A ∨ R₀.Adj x y)
    symm := ⟨fun _ _ ⟨h,h'⟩ => ⟨h.symm,by
      rcases h' with h' | h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inl h'
      · exact Or.inr (Or.inr h'.symm)⟩⟩
    loopless := ⟨fun x h => ctx.H.loopless.irrefl x h.1⟩ }
  have hRG : R ≤ G := fun _ _ h => hHG h.1
  have hnR : ¬ (starForestL w.a').IsContained R := by
    rintro ⟨c⟩
    let J := Finset.univ.filter (fun i : Fin w.a'.length => U₀ ≤ w.a'[i])
    have hhit (i) (hi : i ∈ J) : ∃ j : Fin (w.a'[i]+1),c ⟨i,j⟩ ∈ A := by
      by_contra ho
      push Not at ho
      have hd := leaves_le_degree (H := R₀) c i (fun j => by
        have he := c.toHom.map_rel (starForest_adj_center_leaf (s := w.a'.length)
          (n := fun k => w.a'[k]) i j)
        exact (he.2.resolve_left (ho 0)).resolve_left (ho j.succ))
      have hh : U₀ ≤ w.a'[i] := (Finset.mem_filter.mp hi).2
      linarith only [hd,hh,hRdeg (c ⟨i,0⟩),Nat.sub_add_cancel hU₀]
    have hc := card_stars_hitting_set_le_fb hN c J A hhit
    have hj : J.card=countGe w.a' U₀ := (countGe_eq_card_fin ..).symm
    have hless : countGe w.a' U₀ - 1 < countGe w.a' U₀ := Nat.sub_lt hx (by decide)
    exact (not_lt_of_ge (hj ▸ hc)) (hAsz ▸ (min_le_right ..).trans_lt hless)
  obtain ⟨c⟩ := (hArr R hRG).resolve_left hnR
  let S := Finset.univ.filter (fun i : Fin w.b'.length => c ⟨i,0⟩ ∈ w.K_star)
  have hout {h i} (hi : i ∈ fitBdryJointLayer w.b' Sᶜ h) : c ⟨i,0⟩ ∉ w.K_star := by
    have hh := Finset.mem_compl.mp (Finset.mem_filter.mp hi).2
    exact fun hk => hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)
  have hge {h i} {S' : Finset (Fin w.b'.length)} (hi : i ∈ fitBdryJointLayer w.b' S' h) :
      h ≤ w.b'[i] := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hedge (i : Fin w.b'.length) (ho : c ⟨i,0⟩ ∉ w.K_star) (j : Fin w.b'[i]) :
      ctx.H.Adj (c ⟨i,0⟩) (c ⟨i,j.succ⟩) := by
    rw [← hdel,delIntEdges_adj]
    exact ⟨(c.toHom.map_rel (starForest_adj_center_leaf (s := w.b'.length)
      (n := fun k => w.b'[k]) i j)).1,fun hh => ho hh.1⟩
  refine ⟨S,A.card,B.card,hU ▸ hAsz,hAB.trans hU,?_,?_,?_⟩
  · apply card_stars_hitting_set_le_fb hN c
    intro i hi
    by_contra ho
    push Not at ho
    have hd := leaves_le_degree (H := deleteVertsEdges ctx.H U \ R₀) c i (fun j => by
      have he := hedge i (hout hi) j
      have hblue := (c.toHom.map_rel (starForest_adj_center_leaf (s := w.b'.length)
        (n := fun k => w.b'[k]) i j)).2
      have hcA : c ⟨i,0⟩ ∉ A := fun hc => hblue ⟨he,Or.inl hc⟩
      have hlA : c ⟨i,j.succ⟩ ∉ A := fun hl => hblue ⟨he,Or.inr (Or.inl hl)⟩
      exact ⟨⟨he,fun hc => ho 0 (Finset.mem_sdiff.mpr ⟨hc,hcA⟩),
        fun hl => ho j.succ (Finset.mem_sdiff.mpr ⟨hl,hlA⟩)⟩,
        fun hr => hblue ⟨he,Or.inr (Or.inr hr)⟩⟩)
    exact (by decide : ¬ (2 ≤ (1 : ℕ))) ((hge hi).trans (hd.trans (hBdeg (c ⟨i,0⟩))))
  · intro h hh
    rw [tauAB_comm ctx.H 0 (h-1)]
    exact disjoint_h_stars_in_H_le_tau_red hN hh c _ (fun _ hi => hge hi)
      (fun i hi => hedge i (hout hi))
  · have hvol := fitBdry_joint_center_volume (G := G) sdiff_le c w.K_star
        (fitBdryJointLayer w.b' S 2) (fun _ hi =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2)
    rw [hdel] at hvol
    exact hvol.trans (Nat.add_le_add_left (le_trans
      (Finset.sum_le_sum (fun x (_ : x ∈ w.K_star) => SimpleGraph.degree_le_of_le
        (deleteVertsEdges_le (delIntEdgesList ctx.G ctx.Ks) ctx.X))) w.hbstar_deg) _)
end Erdos561
end Mod185
section Mod186
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma joint_split (b : List ℕ) (S : Finset (Fin b.length)) (h : ℕ) :
    (fitBdryJointLayer b S h).card+(fitBdryJointLayer b Sᶜ h).card = countGe b h := by
  rw [countGe_eq_card_fin]
  simpa only [fitBdryJointLayer,Finset.mem_compl] using
    Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun i : Fin b.length => h ≤ b[i]))
      (p := fun i => i ∈ S)
private lemma indicator_card {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ s, if p i then 1 else 0 : ℕ) = (s.filter p).card := by
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_one]
private lemma joint_weights (b : List ℕ) (S : Finset (Fin b.length)) (D : ℕ)
    (T : Finset ℕ) (hsub : T ⊆ Icc 4 D) :
    3*(fitBdryJointLayer b S 2).card + (∑ h ∈ T,(fitBdryJointLayer b S h).card) ≤
      ∑ i ∈ fitBdryJointLayer b S 2,(b[i]+1) := by
  let L := fitBdryJointLayer b S 2
  have hl (h) (hh : h ∈ T) : fitBdryJointLayer b S h=L.filter (fun i => h ≤ b[i]) := by
    ext i
    have hh2 := (show 2 ≤ 4 by decide).trans (Finset.mem_Icc.mp (hsub hh)).1
    simp only [fitBdryJointLayer,L,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun ⟨he,hi⟩ => ⟨⟨hh2.trans he,hi⟩,he⟩,fun ⟨⟨_,hi⟩,he⟩ => ⟨he,hi⟩⟩
  have hsum : (∑ h ∈ T,(fitBdryJointLayer b S h).card) =
      ∑ i ∈ L,(T.filter (fun h => h ≤ b[i])).card := by
    calc
      _ = ∑ h ∈ T,∑ i ∈ L,if h ≤ b[i] then 1 else 0 := Finset.sum_congr rfl (fun h hh => by
        rw [hl h hh,indicator_card])
      _ = ∑ i ∈ L,∑ h ∈ T,if h ≤ b[i] then 1 else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun _ _ => indicator_card ..)
  have hconst : 3*L.card = ∑ _i ∈ L,3 := by
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm]
  change 3*L.card+_ ≤ ∑ i ∈ L,(b[i]+1)
  rw [hsum,hconst,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have hi2 : 2 ≤ b[i] := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have hset : T.filter (fun h => h ≤ b[i]) ⊆ Icc 4 b[i] := by
    intro h hh
    obtain ⟨ht,hu⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hsub ht)).1,hu⟩
  have hc := Finset.card_le_card hset
  rw [Nat.card_Icc] at hc
  omega
theorem fitBdry_open_joint_bound_at {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    {U : ℕ} (hU : 1 ≤ U) (hx : 1 ≤ countGe w.a' U) (hy : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (T : Finset ℕ) (hsub : T ⊆ Icc 4 ctx.D) :
    3*(countGe w.a' U+countGe w.b' 2)+(∑ h ∈ T,countGe w.b' h) ≤
      w.K_star.card+w.b_star+3*(tauAB ctx.H (U-1) 1+1)+(∑ h ∈ T,tauAB ctx.H 0 (h-1)) := by
  obtain ⟨S,r,u,hr,hru,hout,hh,hvolume⟩ := fitBdry_open_joint_color w hU hx
  have hw := (joint_weights w.b' S ctx.D T hsub).trans hvolume
  have hs2 := joint_split w.b' S 2
  have hmin : countGe w.a' U-1 ≤ tauAB ctx.H (U-1) 1 := by
    by_contra hn
    have hru' : r=tauAB ctx.H (U-1) 1 := hr.trans (Nat.min_eq_left (le_of_not_ge hn))
    have hu : u=0 := by linarith only [hru,hru']
    have hquota : w.K_star.card+w.b_star < 3*countGe w.b' 2 := by
      rw [w.hK_card,Nat.mul_comm 3]
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mp hy
    have hlow := (Nat.le_add_right (3*(fitBdryJointLayer w.b' S 2).card) _).trans hw
    linarith only [hu,hout,hlow,hs2,hquota]
  rw [min_eq_right hmin] at hr
  have hxeq : countGe w.a' U+u=tauAB ctx.H (U-1) 1+1 := by
    linarith only [Nat.sub_add_cancel hx,hr,hru]
  have houts := Finset.sum_le_sum (s := T) (fun h ht =>
    hh h ((show 2 ≤ 4 by decide).trans (Finset.mem_Icc.mp (hsub ht)).1))
  have hsum := Finset.sum_congr (s₁ := T) rfl (fun h _ => joint_split w.b' S h)
  rw [Finset.sum_add_distrib] at hsum
  linarith only [hw,hout,hs2,hxeq,houts,hsum]
theorem fitBdry_open_joint_bound {ctx : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (hx : 1 ≤ countGe w.a' 2) (hy : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (T : Finset ℕ) (hsub : T ⊆ Icc 4 ctx.D) :
    3*(countGe w.a' 2+countGe w.b' 2)+(∑ h ∈ T,countGe w.b' h) ≤
      w.K_star.card+w.b_star+3*(tauAB ctx.H 1 1+1)+(∑ h ∈ T,tauAB ctx.H 0 (h-1)) :=
  fitBdry_open_joint_bound_at w (by decide : 1 ≤ 2) hx hy T hsub
end Erdos561
end Mod186
section Mod187
open Finset
namespace Erdos561
open scoped Classical
theorem fitBdry_open_joint_close_of_bound {ctx : CaseIICtx} (top : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀) (o : FitBdryOneFitOverflow w)
    (hs : w.a'.length ≤ w.w_star)
    (hy : gap2Q w.w_star w.b_star 2 < countGe w.b' 2) (hx : 1 ≤ countGe w.a' 2)
    (hsmall : 2*w.b_star < w.w_star)
    (hf3 : layerW ctx.F 3+w.w_star ≤ ctx.Δ+(countGe w.a' 2+countGe w.b' 2-1))
    (hf4 : ∀ h ∈ Icc 4 ctx.D, ¬ IsZOCovered ctx h →
      layerW ctx.F h+w.w_star ≤ ctx.Δ+(w.a'.length+countGe w.b' h-1))
    {S₂ : ℕ} (hf2 : layerW ctx.F 2+S₂ ≤ ctx.Δ+tauAB ctx.H 0 1)
    (joint : ∀ T : Finset ℕ, T ⊆ Icc 4 ctx.D →
      3*(countGe w.a' 2+countGe w.b' 2)+(∑ h ∈ T, countGe w.b' h) ≤
      w.K_star.card+w.b_star+3*(tauAB ctx.H 1 1+1)+(∑ h ∈ T, tauAB ctx.H 0 (h-1))) :
    ctx.Goal := by
  classical
  let A := (Icc 4 ctx.D).filter (fun h => ¬ IsZOCovered ctx h)
  let base := fun h => ctx.Δ+tauAB ctx.H 0 (h-1)
  let debit := fun h => layerW ctx.F h-base h
  let T := A.filter (fun h => base h < layerW ctx.F h)
  let c := w.w_star+1-w.a'.length
  let S₃ := ctx.Δ+tauAB ctx.H 1 1-layerW ctx.F 3
  have hTA : T ⊆ A := Finset.filter_subset ..
  have hsub : T ⊆ Icc 4 ctx.D := hTA.trans (Finset.filter_subset ..)
  have hn (h : ℕ) (ht : h ∈ T) : ¬ IsZOCovered ctx h := (Finset.mem_filter.mp (hTA ht)).2
  have hss (h : ℕ) (ht : h ∈ T) := hf4 h (hsub ht) (hn h ht)
  have hc : c+w.a'.length = w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hper (h : ℕ) (ht : h ∈ T) : c+debit h+tauAB ctx.H 0 (h-1) ≤ countGe w.b' h := by
    have hpos := (Finset.mem_filter.mp ht).2
    have hdiff : debit h+(ctx.Δ+tauAB ctx.H 0 (h-1)) = layerW ctx.F h :=
      Nat.sub_add_cancel (Nat.le_of_lt hpos)
    have hs1 := isValidSeq_length_pos w.ha'
    have hsy := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))
    linarith only [hc,hdiff,hsy,hss h ht]
  have hsum := Finset.sum_le_sum hper
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hsum
  have hcost (h : ℕ) (ht : h ∈ T) : debit h ≤ fitBdry_open_budget_cost w h :=
    Nat.sub_le_of_le_add ((fitBdry_open_budget_layer_cost top w hs o.hfitA (hsub ht)
      (hn h ht) (hss h ht)).trans_eq (Nat.add_comm ..))
  have hcap := Finset.sum_le_sum (s := T) (g := fun _ => c) (fun h ht =>
    (hcost h ht).trans ((min_le_left ..).trans (Nat.sub_le c (excessSum w.a'))))
  simp only [Finset.sum_const,nsmul_eq_mul] at hcap
  have hhalf : 2*(∑ h ∈ T, debit h) ≤ w.w_star := by
    by_cases he : T.Nonempty
    · have total := fitBdry_open_budget_total_cost top w hs
        (Nat.le_of_lt (fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO)) T hsub he hn hss
      linarith only [Finset.sum_le_sum hcost,total,
        Nat.zero_le ((T.min' he-1)*countGe w.b' (T.min' he)),Nat.zero_le (T.card*excessSum w.a')]
    · rw [Finset.not_nonempty_iff_eq_empty.mp he]
      simp only [Finset.sum_empty,Nat.mul_zero,Nat.zero_le]
  have h3base := (Nat.le_add_right ..).trans (fitBdry_budget_component_surplus top w hy hx hf3)
  have h3 : layerW ctx.F 3+S₃ = ctx.Δ+tauAB ctx.H 1 1 := Nat.add_sub_of_le h3base
  have hf3' := Nat.sub_add_cancel (le_trans hx (Nat.le_add_right (countGe w.a' 2) (countGe w.b' 2)))
  have hpay : (∑ h ∈ T, debit h) ≤ S₃ := by
    by_contra! less
    linarith only [Nat.succ_le_of_lt less,hsum,hcap,hhalf,hsmall,hf3,hf3',h3,
      joint T hsub,w.hK_card]
  have hsums : (∑ h ∈ T, debit h) = ∑ h ∈ A, debit h := by
    apply Finset.sum_subset hTA
    intro h ha hnot
    exact Nat.sub_eq_zero_of_le (le_of_not_gt (fun lt => hnot (Finset.mem_filter.mpr ⟨ha,lt⟩)))
  apply fitBdry_open_budget_dp_cost top w h3.le hf2 debit
  · intro h _ _
    change layerW ctx.F h ≤ base h+(layerW ctx.F h-base h)
    by_cases le : base h ≤ layerW ctx.F h
    · exact (Nat.add_sub_of_le le).ge
    · exact (le_of_not_ge le).trans (Nat.le_add_right ..)
  · change (∑ h ∈ A, debit h)+1 ≤ S₂+S₃+ctx.Bonus
    rw [← hsums]
    linarith only [hpay,ctx.hBonus_pos,Nat.zero_le S₂]
theorem fitBdry_open_joint_close {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hy : gap2Q w.w_star w.b_star 2 < countGe w.b' 2) (hx : 1 ≤ countGe w.a' 2)
    (h2 : layerW c.F 2 ≤ c.Δ + tauAB c.H 0 1)
    (h3 : layerW c.F 3 + w.w_star ≤ c.Δ + (countGe w.a' 2 + countGe w.b' 2 - 1))
    (pure : ∀ h ∈ Icc 4 c.D, ¬ IsZOCovered c h →
      layerW c.F h + w.w_star ≤ c.Δ + (w.a'.length + countGe w.b' h - 1)) : c.Goal := by
  have hs : w.a'.length ≤ w.w_star := by
    linarith only [o.hfitA, w.hK_card, Nat.zero_le (excessSum w.a')]
  by_cases small : 2 * w.b_star < w.w_star
  · exact fitBdry_open_joint_close_of_bound top w o hs hy hx small h3 pure (S₂ := 0) h2
      (fitBdry_open_joint_bound w hx hy)
  have credit := fitBdry_budget_component_surplus top w hy hx h3
  by_cases allCovered : ∀ h ∈ Icc 4 c.D, IsZOCovered c h
  · apply fitBdry_open_budget_dp_cost top w credit (S₂ := 0) h2 (fun _ => 0)
      (fun h hh hn => (hn (allCovered h hh)).elim)
    simpa only [sum_const_zero, Nat.zero_add] using
      c.hBonus_pos.trans (Nat.le_add_left c.Bonus (fitBdry_budget_component_credit w))
  push Not at allCovered
  obtain ⟨h, hh, hn⟩ := allCovered
  have wb : 1 ≤ w.b_star := by
    have size : 3 ≤ w.w_star := (c.hK_bounds w.hK).2.2.1
    omega
  have mem : w.b_star ∈ c.Ks.map (bdryDef c.G c.D) := List.mem_map.mpr ⟨_, w.hK, rfl⟩
  have two := top.hb_pos_Ks2 (wb.trans (List.le_sum_of_mem mem))
  have card := card_erase_add_one (List.mem_toFinset.mpr w.hK)
  rw [List.toFinset_card_of_nodup c.hnd] at card
  obtain ⟨K, hK⟩ := card_pos.mp (show 0 < (c.Ks.toFinset.erase w.K_star).card by omega)
  by_cases red : K ∈ w.Ks₁
  · exact fitBdry_budget_red_close top w hs red hx
      (by linarith only [Nat.le_of_not_gt small, fitBdry_budget_red_gain w red]) credit (S₂ := 0) h2 pure
  have dim := fitBdry_budget_blue_dimension top w hs (mem_Icc.mp hh).1 hn (pure h hh hn)
    (mem_sdiff.mpr ⟨hK, red⟩)
  have boundary : 3 * w.b_star < c.D := (c.hK_bounds w.hK).1
  exfalso
  linarith only [dim, boundary, Nat.le_of_not_gt small, Nat.zero_le (w.w_star+1-w.a'.length)]
end Erdos561
end Mod187
section Mod188
open Finset
namespace Erdos561
theorem fitBdry_open_mixed_strict {c : CaseIICtx} {h₀ h : ℕ} (w : TrappedWitness c h₀)
    (o : FitBdryOneFitOverflow w) (hn : ¬ IsZOCovered c h)
    (bad : ¬ layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) :
    c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length)) < layerW c.F h := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hc := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hy := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' h)))
  have hW : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun he =>
    hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,he.trans (Nat.le_add_right ..)⟩)
  by_cases hp : w.w_star+1-w.a'.length ≤ countGe w.b' h
  · linarith only [Nat.lt_of_not_ge bad,hc,hy,Nat.sub_add_cancel hp]
  · simpa only [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hp)),Nat.add_zero] using hW
theorem fitBdry_open_mixed_anchor_eq {c : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness c h₀)
    (hu : w.u=1) : layerW c.F h₀+w.w_star=c.Δ+(w.a'.length+countGe w.b' h₀-1) := by
  have hv : w.v=h₀ := by linarith only [w.huv,hu]
  have hW := w.hWh
  change layerW c.F h₀=w.W₁+w.W₂+c.X.card+(countGe w.a' w.u+countGe w.b' w.v-1) at hW
  rw [hu,hv,countGe_one_eq_length w.ha'] at hW
  have hΔ : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
  linarith only [hW,hΔ]
end Erdos561
end Mod188
section Mod189
open Finset
namespace Erdos561
theorem fitBdry_open_mixed_size {W d w x y : ℕ} (hp : d < W) (hdom : W+w ≤ d+(x+y-1)) : w+2 ≤ x+y := by omega
theorem fitBdry_open_mixed_index {c : CaseIICtx} (top : CaseIITopData c) {h₀ U V : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w) (big : 2*w.w_star+4 < 3*countGe w.b' 2)
    (hU : 2 ≤ U) (hV : 2 ≤ V) (hsize : w.w_star+2 ≤ countGe w.a' U+countGe w.b' V) :
    V<h₀ ∧ (V=2 ∨ (gap2Q w.w_star w.b_star V < countGe w.b' V ∧
      gap2Q w.w_star w.b_star 3 < countGe w.b' 3)) := by
  obtain ⟨h3,hpack,hx,_⟩ := fitBdry_open_anchor_large top w o big
  have hy3 := (Nat.mul_le_mul_right (countGe w.b' h₀) h3).trans hpack
  have hxu := countGe_antitone_nat w.a' hU
  have hb := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at hb
  have hbc : 3*w.b_star+1 ≤ 2*w.w_star := by
    linarith only [hb,Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),(c.hcomp w.K_star w.hK).hge,w.hK_card]
  constructor
  · by_contra hlarge
    have hm := countGe_antitone_nat w.b' (Nat.le_of_not_gt hlarge)
    linarith only [hm,hy3,hx,hsize,hxu]
  by_cases he : V=2
  · exact Or.inl he
  right
  have hV3 := lt_of_le_of_ne hV (Ne.symm he)
  have key : gap2Q w.w_star w.b_star 3 < countGe w.b' V := by
    linarith only [gap2Q_mul_le w.w_star w.b_star 3,hbc,hx,hsize,hy3,hxu]
  exact ⟨lt_of_le_of_lt (gap2Q_anti w.w_star w.b_star hV3) key,lt_of_lt_of_le key (countGe_antitone_nat _ hV3)⟩
theorem fitBdry_open_mixed_pure_le {c : CaseIICtx} {h₀ h : ℕ} (w : TrappedWitness c h₀)
    (o : FitBdryOneFitOverflow w) (v : layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) :
    layerW c.F h ≤ c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length)) := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hc := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hsum := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' h)))
  have hy : countGe w.b' h ≤ countGe w.b' h-(w.w_star+1-w.a'.length)+(w.w_star+1-w.a'.length) := by omega
  linarith only [v,hc,hsum,hy]
abbrev FitBdryMixedWidthTwo {c : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness c h₀) : Prop :=
  ∀ h ∈ Icc 2 c.D, ¬IsZOCovered c h →
    c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length)) < layerW c.F h →
    layerW c.F h+w.w_star ≤ c.Δ+(countGe w.a' 2+countGe w.b' (h-1)-1)
theorem fitBdry_open_mixed_successors_of_width {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (width : FitBdryMixedWidthTwo w) : FitBdryMixedSuccessors w := by
  intro h hh hn hgt
  obtain ⟨U,V,hU,hV,hsum,hdom⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 w hno hh hn
  have hU2 : 2 ≤ U := by
    by_contra hsmall
    have hu : U=1 := by omega
    have hv : V=h := by linarith only [hsum,hu]
    rw [hu,hv,countGe_one_eq_length w.ha'] at hdom
    exact (Nat.not_lt.mpr (fitBdry_open_mixed_pure_le w o hdom)) hgt
  have h2 : 2 ≤ h-1 := by omega
  have hle := width h hh hn hgt
  have size := fitBdry_open_mixed_size (lt_of_le_of_lt (Nat.le_add_right ..) hgt) hle
  have ⟨hlt,htr⟩ := fitBdry_open_mixed_index top w o big (U := 2) le_rfl h2 size
  have hne : h ≠ h₀ := fun he => (Nat.not_lt.mpr (fitBdry_open_mixed_pure_le w o (fitBdry_open_mixed_anchor_eq w o.hu1).le)) (he ▸ hgt)
  exact ⟨h-1,h2,by omega,by omega,htr.imp id And.left,size,hle⟩
theorem fitBdry_open_mixed_successors {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2)
    (limit : countGe w.a' 3+countGe w.b' 2 ≤ w.w_star+1) : FitBdryMixedSuccessors w := by
  apply fitBdry_open_mixed_successors_of_width top w o hno big
  intro h hh hn hgt
  obtain ⟨U,V,hU,hV,hsum,hdom⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 w hno hh hn
  have size := fitBdry_open_mixed_size (lt_of_le_of_lt (Nat.le_add_right ..) hgt) hdom
  by_cases h1 : U=1
  · have hVh : V=h := by linarith only [h1,hsum]
    rw [h1,hVh,countGe_one_eq_length w.ha'] at hdom
    exact False.elim ((Nat.not_lt.mpr (fitBdry_open_mixed_pure_le w o hdom)) hgt)
  have hU2 : U=2 := by
    by_contra hn2
    have h3u : 3 ≤ U := by omega
    linarith only [limit,size,countGe_antitone_nat w.a' h3u,countGe_antitone_nat w.b' hV]
  simpa only [hU2,show V=h-1 by omega] using hdom
end Erdos561
end Mod189
section Mod190
open Finset
namespace Erdos561
abbrev FitBdryMixedReserve {c : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness c h₀) (J : ℕ) : Prop :=
  let I := Icc (J+2) c.D
  let p := w.w_star-gap2Q w.w_star w.b_star 3
  ∃ a b : ℕ → ℕ, (∀ h ∈ I, a h+b h=h-1 ∧ (a h=0 ∨ b h=0 ∨ (Even (a h) ∧ Even (b h)))) ∧
    layerW c.F (J+1)+p ≤ c.Δ+tauAB c.H 1 (J-1) ∧
    (∑ h ∈ I, layerW c.F h)+(if J=3 then 1 else J/2+1) ≤ I.card*c.Δ+(∑ h ∈ I, tauAB c.H (a h) (b h))+p ∧
    (∑ h ∈ I, layerW c.F h)+layerW c.F (J+1) ≤ I.card*c.Δ+(∑ h ∈ I, tauAB c.H (a h) (b h))+p+c.Δ
theorem fitBdry_open_mixed_reserve {c : CaseIICtx} (top : CaseIITopData c) {h₀ J : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hyw : countGe w.b' 2 ≤ w.w_star+1)
    (u : FitBdryHigherUnique w J) : FitBdryMixedReserve w J := by
  classical
  obtain ⟨hJ,hJ0,hit,_,_,_,size,hdom,hrest⟩ := u
  have hJ3 := (mem_Icc.mp hJ).1
  have hJ2 : 2 ≤ J := le_trans (by decide) hJ3
  let p := w.w_star-gap2Q w.w_star w.b_star 3
  let e := excessSum w.a'
  let k := w.w_star+1-w.a'.length
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hk : k+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have he : e < k := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have hs1 := isValidSeq_length_pos w.ha'
  have hE : countGe w.a' 2 ≤ e := by
    simpa only [Nat.reduceSub,Nat.one_mul] using mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
  have hyJ := (countGe_antitone_nat w.b' hJ2).trans hyw
  have hx : 1 ≤ countGe w.a' 2 := by linarith only [size,hyJ]
  have he1 := hx.trans hE
  have hpos := Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ (countGe w.b' J)))
  have hraw : layerW c.F (J+1) ≤ c.Δ+e := by linarith only [hpos,hyJ,hdom,hE]
  have hb := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at hb
  have hbc : 3*w.b_star+1 ≤ 2*w.w_star := by
    linarith only [hb,Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),(c.hcomp w.K_star w.hK).hge,w.hK_card]
  have hq3 : 3*gap2Q w.w_star w.b_star 3 ≤ 2*w.w_star := by
    have hq : 12*gap2Q w.w_star w.b_star 3 ≤ 8*w.w_star+2 := by linarith only [hbc,gap2Q_mul_le w.w_star w.b_star 3]
    omega
  have hqw : gap2Q w.w_star w.b_star 3 ≤ w.w_star := by linarith only [hq3,Nat.zero_le w.w_star]
  have hthird : w.w_star ≤ 3*p := by dsimp only [p]; linarith only [hq3,Nat.sub_add_cancel hqw]
  have hτ := caseII_lemma43_q_obstruction_symm w.ha w.hb w.hArr w.hK w.hKs₁ (X := c.X)
    w.hbstar_deg (by decide : 1 ≤ 2) hJ2 hx hit
  change countGe w.a' 2+countGe w.b' J ≤ gap2Q w.w_star w.b_star J+1+tauAB c.H 1 (J-1) at hτ
  have hcredit : layerW c.F (J+1)+p ≤ c.Δ+tauAB c.H 1 (J-1) := by
    dsimp only [p]
    linarith only [hdom,hpos,hτ,gap2Q_anti w.w_star w.b_star hJ3,Nat.sub_add_cancel hqw]
  let I := Icc (J+2) c.D
  let T := I.filter (fun h => ¬IsZOCovered c h)
  let a := fun h => if hz : IsZOCovered c h then hz.choose else 0
  let b := fun h => if hz : IsZOCovered c h then hz.choose_spec.choose else h-1
  let loss := fun h => min (k-e) (layerW c.F h-c.Δ)
  have ip (h : ℕ) (hh : h ∈ I) : h ∈ Icc 4 c.D :=
    mem_Icc.mpr ⟨by linarith only [(mem_Icc.mp hh).1,hJ3],(mem_Icc.mp hh).2⟩
  have pure (h : ℕ) (hh : h ∈ I) (hn : ¬IsZOCovered c h) := hrest h
    (mem_Icc.mpr ⟨le_trans (by decide) (mem_Icc.mp (ip h hh)).1,(mem_Icc.mp hh).2⟩) hn (by linarith only [(mem_Icc.mp hh).1])
  have hbase (h : ℕ) (hz : ¬IsZOCovered c h) : c.Δ < layerW c.F h :=
    Nat.lt_of_not_ge (fun hle => hz ⟨0,h-1,Nat.zero_add _,Or.inl rfl,hle.trans (Nat.le_add_right ..)⟩)
  have total (h : ℕ) (hh : h ∈ I) : layerW c.F h ≤ c.Δ+tauAB c.H (a h) (b h)+(if ¬IsZOCovered c h then loss h else 0) := by
    by_cases hz : IsZOCovered c h
    · simp only [a,b,dif_pos hz,hz,not_true_eq_false,if_false,Nat.add_zero]
      exact hz.choose_spec.choose_spec.2.2
    simp only [a,b,dif_neg hz,hz,not_false_eq_true,if_true,loss]
    rw [← Nat.add_min_add_left]
    apply le_min
    · have hU := fitBdry_U_bound w o.hfitA (le_trans (by decide) (mem_Icc.mp (ip h hh)).1)
      change countGe w.b' h ≤ 2*k-e+_ at hU
      have he2 : e ≤ 2*k := by linarith only [he,Nat.zero_le k]
      linarith only [pure h hh hz,hk,hU,Nat.sub_add_cancel he.le,Nat.sub_add_cancel he2,
        Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))]
    · linarith only [Nat.sub_add_cancel (hbase h hz).le,Nat.zero_le (tauAB c.H 0 (h-1))]
  have hsum := sum_le_sum total
  simp only [sum_add_distrib,← Finset.sum_filter,sum_const,smul_eq_mul] at hsum
  change (∑ h ∈ I, layerW c.F h) ≤ I.card*c.Δ+(∑ h ∈ I, tauAB c.H (a h) (b h))+(∑ h ∈ T, loss h) at hsum
  have hfee : (if J=3 then 1 else J/2+1) ≤ J+1 := by split <;> omega
  have pay : (∑ h ∈ T,loss h)+e ≤ p ∧ (∑ h ∈ T,loss h)+(J+1) ≤ p := by
    by_cases hne : T.Nonempty
    · have costly (h : ℕ) (hh : h ∈ T) := pure h (mem_filter.mp hh).1 (mem_filter.mp hh).2
      have lower (h : ℕ) (hh : h ∈ T) : e+2*loss h ≤ countGe w.b' h := by
        have hl : loss h ≤ k-e := min_le_left ..
        have hr : loss h ≤ layerW c.F h-c.Δ := min_le_right ..
        linarith only [hl,hr,hk,Nat.sub_add_cancel he.le,Nat.sub_add_cancel (hbase h (mem_filter.mp hh).2).le,
          costly h hh,Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))]
      have upper (h : ℕ) (hh : h ∈ T) : loss h ≤ e := by
        have hh' := (mem_Icc.mp (mem_filter.mp hh).1).1
        have hm : layerW c.F h ≤ layerW c.F (J+1) := layerW_shiftFam_antitone c.hn c.hm c.hS (Nat.succ_pos _) (by omega)
        have hr : loss h ≤ layerW c.F h-c.Δ := min_le_right ..
        linarith only [hr,hraw,hm,Nat.sub_add_cancel (hbase h (mem_filter.mp hh).2).le]
      have sumL := sum_le_sum lower
      simp only [sum_add_distrib,sum_const,smul_eq_mul,←Finset.mul_sum] at sumL
      have sumE := sum_le_sum upper
      simp only [sum_const,smul_eq_mul] at sumE
      let r := T.min' hne
      have hr : r ∈ T := T.min'_mem hne
      have hrJ := (mem_Icc.mp (mem_filter.mp hr).1).1
      have hy : e+2 ≤ countGe w.b' r := by
        linarith only [costly r hr,hk,he,hbase r (mem_filter.mp hr).2,
          Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' r)))]
      have wa := Nat.mul_le_mul (show 3 ≤ r-1 by omega) hy
      have wb := Nat.mul_le_mul (show J+1 ≤ r-1 by omega) (show 3 ≤ countGe w.b' r by linarith only [hy,he1])
      have htot := fitBdry_open_budget_sum top w hs T (fun h hh => ip h (mem_filter.mp hh).1) hne
        (fun _ hh => (mem_filter.mp hh).2) costly
      change (r-1)*countGe w.b' r+_ ≤ _ at htot
      constructor <;> linarith only [htot,wa,wb,sumE,sumL,hthird]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty,Nat.zero_add,Nat.zero_add]
      obtain ⟨h3,hpack,_,_⟩ := fitBdry_open_anchor_large top w o big
      have hv : w.v=h₀ := by linarith only [w.huv,o.hu1]
      have hA : layerW c.F' h₀+w.w_star < countGe w.a' w.u+countGe w.b' w.v-1 := w.hW'_lt
      rw [o.hu1,hv,countGe_one_eq_length w.ha'] at hA
      have hy : e+2 ≤ countGe w.b' h₀ := by
        linarith only [hA,hk,he,Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h₀))),Nat.zero_le (layerW c.F' h₀)]
      have wa := (Nat.mul_le_mul h3 hy).trans hpack
      have wb := (Nat.mul_le_mul hJ0.le (show 3 ≤ countGe w.b' h₀ by linarith only [hy,he1])).trans hpack
      constructor <;> linarith only [wa,wb,hthird]
  refine ⟨a,b,?_,hcredit,?_,?_⟩
  · intro h _
    by_cases hz : IsZOCovered c h
    · simp only [a,b,dif_pos hz]; exact ⟨hz.choose_spec.choose_spec.1,hz.choose_spec.choose_spec.2.1⟩
    · simp only [a,b,dif_neg hz,Nat.zero_add,true_or,true_and]
  · change (∑ h ∈ I,layerW c.F h)+_ ≤ I.card*c.Δ+(∑h ∈ I,tauAB c.H (a h) (b h))+p
    linarith only [hsum,pay.2,hfee]
  · change (∑ h ∈ I,layerW c.F h)+_ ≤ I.card*c.Δ+(∑h ∈ I,tauAB c.H (a h) (b h))+p+c.Δ
    linarith only [hsum,pay.1,hraw]
end Erdos561
end Mod190
section Mod191
open SimpleGraph Finset
namespace Erdos561
private lemma eq_add_of_sub_pos {n z a : ℕ} (he : a = n - z) (ha : 1 ≤ a) : n = z + a := by
  have hz : z ≤ n := by
    by_contra! hlt
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)] at he
    linarith only [ha, he]
  linarith only [he, Nat.sub_add_cancel hz]
private lemma sub_sum_bound (a b : ℕ) : a ≤ a - b + b := by omega
private lemma rest_counts {ctx : CaseIICtx} {h : ℕ} (w : TrappedWitness ctx h) (hk : ctx.k = 0) :
    ∃ z ∈ ctx.S_rest w.K_star,
      (∀ U, countGe w.a' U = countGe ctx.n U - z) ∧
      (∀ V, countGe w.b' V = countGe ctx.m V - (ctx.d + ctx.Δ_rest w.K_star - z)) := by
  obtain ⟨x, hx, ha, hb⟩ := fitBdry_k0_witness_shift w hk
  refine ⟨x + w.W₁, fitBdry_shift_mem_S_rest w hx, ?_, ?_⟩
  · intro U
    change countGe (w.a.drop w.W₁) U = _
    rw [ha, List.drop_drop, ns_countGe_drop_antitone ctx.hn.2.2]
  · intro V
    change countGe (w.b.drop (w.W₂ + ctx.X.card)) V = _
    rw [hb, List.drop_drop, ns_countGe_drop_antitone ctx.hm.2.2]
    have hd := ctx.hS x hx
    have hs : w.W₁ + w.w_star + w.W₂ + ctx.X.card = ctx.Δ := w.hsumΔ
    have he : ctx.Δ = ctx.Δ_rest w.K_star + w.w_star := ctx.Δ_eq_Δ_rest_add w.hK
    have hh : x + w.W₁ ≤ ctx.d + ctx.Δ_rest w.K_star := by
      linarith only [hs, he, hd, Nat.zero_le w.W₂, Nat.zero_le ctx.X.card]
    congr 1
    linarith only [hs, he, Nat.sub_add_cancel hd, Nat.sub_add_cancel hh]
theorem fitBdry_open_multi_compare_witness {ctx : CaseIICtx} {h j : ℕ}
    (w : TrappedWitness ctx j) (other : TrappedWitness ctx h) (hk : ctx.k = 0) :
    layerW ctx.F h + w.w_star ≤ ctx.Δ +
      (countGe w.a' other.u + countGe w.b' other.v - 1) := by
  obtain ⟨z, hz, az, bz⟩ := rest_counts w hk
  obtain ⟨p, hp, ap, bp⟩ := rest_counts other hk
  have hzle := ctx.hS_rest w.K_star z hz
  have hple := ctx.hS_rest other.K_star p hp
  have hn := eq_add_of_sub_pos (ap other.u)
    (le_trans (by omega : 1 ≤ ctx.X.card + 2) other.hxu_lo)
  have hm := eq_add_of_sub_pos (bp other.v) (le_trans (by decide) other.hyv_lo)
  have hn' := sub_sum_bound (countGe ctx.n other.u) z
  have hm' := sub_sum_bound (countGe ctx.m other.v) (ctx.d + ctx.Δ_rest w.K_star - z)
  rw [← az other.u] at hn'
  rw [← bz other.v] at hm'
  have ha : ctx.Δ = ctx.Δ_rest w.K_star + w.w_star := ctx.Δ_eq_Δ_rest_add w.hK
  have hb : ctx.Δ = ctx.Δ_rest other.K_star + other.w_star := ctx.Δ_eq_Δ_rest_add other.hK
  have hs : other.W₁ + other.w_star + other.W₂ + ctx.X.card = ctx.Δ := other.hsumΔ
  have wh := other.hWh
  change layerW ctx.F h = (other.W₁ + other.W₂ + ctx.X.card) +
    (countGe other.a' other.u + countGe other.b' other.v - 1) at wh
  have hpos : 1 ≤ countGe other.a' other.u + countGe other.b' other.v :=
    le_trans (le_trans (by omega : 1 ≤ ctx.X.card + 2) other.hxu_lo) (Nat.le_add_right ..)
  have hle : countGe other.a' other.u + countGe other.b' other.v +
      ctx.Δ_rest other.K_star ≤ countGe w.a' other.u + countGe w.b' other.v + ctx.Δ_rest w.K_star := by
    linarith only [hn, hm, hn', hm', Nat.sub_add_cancel hzle, Nat.sub_add_cancel hple]
  linarith only [hle, wh, ha, hb, hs, Nat.sub_add_cancel hpos,
    sub_sum_bound (countGe w.a' other.u + countGe w.b' other.v) 1]
end Erdos561
end Mod191
section Mod192
open Finset
namespace Erdos561
private lemma sub_price (a b : ℕ) : a ≤ a-b+b := by omega
private lemma width_exact {a b z d W : ℕ} (he : W = a+b-(d+z)-1) (hp : 1 ≤ W) :
    W+d+z+1=a+b := by
  rw [Nat.sub_sub] at he
  have hg : d+z+1 ≤ a+b := by
    by_contra hn
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hn))] at he
    linarith only [hp,he]
  linarith only [he,Nat.sub_add_cancel hg]
private lemma relative_counts {c : CaseIICtx} {h₀ : ℕ} (top : CaseIITopData c) (w : TrappedWitness c h₀)
    (o : FitBdryOneFitOverflow w) (U V : ℕ) :
    countGe c.n U + countGe c.m V + w.w_star ≤
      c.d + c.Δ + (countGe w.a' U + countGe w.b' V) := by
  obtain ⟨z,hz,ha,hb,_,_⟩ := fitBdry_z_w_and_Fblue_active top.hk0 w o.ht_gt
  have hr := c.hS_rest w.K_star z hz
  have hx := sub_price (countGe c.n U) z
  have hy := sub_price (countGe c.m V) (c.d+c.Δ_rest w.K_star-z)
  rw [← ha] at hx
  rw [← hb] at hy
  have hD : c.Δ = c.Δ_rest w.K_star+w.w_star := c.Δ_eq_Δ_rest_add w.hK
  linarith only [hx,hy, Nat.sub_add_cancel hr,hD]
private lemma list_hd (l : List ℕ) (hl : 0 < l.length) : l.headD 0 = l[0] := by
  cases l with
  | nil => exact False.elim (Nat.not_lt_zero 0 hl)
  | cons _ _ => rfl
private lemma endpoint_trigger_size {w b : ℕ} {J : ℕ} (hJ : 3 ≤ J) (hb : 3*b+1 ≤ 2*w) :
    12*gap2Q w b J ≤ 8*w+2 := by
  have hm := gap2Q_mul_le w b J
  have h4 := Nat.mul_le_mul_right (gap2Q w b J) (Nat.succ_le_succ hJ)
  linarith only [hm,h4,hb]
private lemma component_b {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c) (r : TrappedWitness c h) :
    3*r.b_star+1 ≤ 2*r.w_star := by
  have hb := top.hbdry3 r.K_star r.hK
  change 3*r.b_star ≤ c.D-1 at hb
  linarith only [hb, Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),
    (c.hcomp r.K_star r.hK).hge, r.hK_card]
private lemma endpoint_red_prefix {c : CaseIICtx} (top : CaseIITopData c) {J : ℕ}
    (r : TrappedWitness c J) (hJ : 3 ≤ J) (hu : r.u = J) (hv : r.v = 1)
    (hit : gap2Q r.w_star r.b_star J < r.x_u)
    (actual : ∀ h ∈ Icc 1 J, 1 ≤ layerW c.F h →
      layerW c.F h+c.d+1 = countGe c.n h+countGe c.m 1) :
    1 ≤ exactRemQKCount c.n r.w_star r.b_star c.k 1 ∧
    ∀ h ∈ Icc 1 J, layerW c.F h ≤ c.Δ+layerW (c.F_red r.K_star) h := by
  obtain ⟨x,hx,k,hk,_,_,_,_,hn,hm⟩ := trappedWitness_to_UV r
  have he : k = 0 := Nat.eq_zero_of_le_zero (top.hk0 ▸ hk)
  subst k
  simp only [top.hk0, Nat.sub_zero, Nat.add_zero, hu, hv] at hn hm
  have hm1 : 2 ≤ r.y_v := r.hyv_lo
  have hnJ : 1 ≤ countGe c.n J := by linarith only [hn,hit,Nat.zero_le x,Nat.zero_le r.W₁,Nat.zero_le (gap2Q r.w_star r.b_star J)]
  have hhd : J ≤ c.n.headD 0 := by
    by_contra hbad
    have hnil : countGe c.n J = 0 := by
      rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      have hd := list_hd c.n (isValidSeq_length_pos c.hn)
      have hanti := isValidSeq_antitone c.hn
        (show (⟨0, isValidSeq_length_pos c.hn⟩ : Fin c.n.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
      intro hJx
      exact hbad ((hJx.trans hanti).trans_eq hd.symm)
    linarith only [hnJ,hnil]
  have hrem := exactRemQKCount_ge_sub c.n r.w_star r.b_star c.k (v := J) le_rfl hhd
  rw [top.hk0,if_neg (by linarith only [hJ] : ¬ J ≤ 0),Nat.sub_zero] at hrem
  have hmin := min_le_right r.w_star (gap2Q r.w_star r.b_star J)
  have hrpos : x+r.W₁ < exactRemQKCount c.n r.w_star r.b_star c.k J := by
    rw [top.hk0]
    linarith only [hrem,hn,hit,hmin,sub_price (countGe c.n J) (min r.w_star (gap2Q r.w_star r.b_star J))]
  have hxD := c.hS x hx
  have hrest := fitBdry_shift_mem_S_rest r hx
  have hsplit : r.W₁+r.w_star+r.W₂+c.X.card=c.Δ := r.hsumΔ
  have hD : c.Δ=c.Δ_rest r.K_star+r.w_star := c.Δ_eq_Δ_rest_add r.hK
  have hblue : c.d+c.Δ_rest r.K_star-(x+r.W₁) < countGe c.m 1 := by
    linarith only [Nat.sub_add_cancel (c.hS_rest r.K_star _ hrest), Nat.sub_add_cancel hxD,hm,hm1,hD,hsplit]
  refine ⟨le_trans (Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hrpos))
    (exactRemQKCount_antitone _ _ _ _ (le_trans (by decide) hJ)), ?_⟩
  intro h hh
  by_cases hp : 1 ≤ layerW c.F h
  · have hu1 := (mem_Icc.mp hh).1
    have hraw := F_red_dominates_UV c r.hK hrest hrpos hblue (h := h) hu1 hu1 le_rfl
      (by rw [top.hk0,Nat.add_zero]) (mem_Icc.mp hh).2 le_rfl
    linarith only [actual h hh hp, hraw, Nat.zero_le
      (r.K_star.card/2 - if h ≤ c.k then r.K_star.card/2 else
        min (r.K_star.card/2) (gap2Q (r.K_star.card/2) (bdryDef c.G c.D r.K_star) (h-c.k)))]
  · rw [Nat.eq_zero_of_not_pos hp]
    exact Nat.zero_le _
theorem fitBdry_open_higher_endpoint_or_of_moderate {c : CaseIICtx} (top : CaseIITopData c) {h₀ J : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (hlarge : 2*w.w_star+4 < 3*countGe w.b' 2) (hyw : countGe w.b' 2 ≤ w.w_star+1)
    (u : FitBdryHigherUnique w J)
    (fail : ¬ ∀ h ∈ Icc 1 J, layerW c.F h ≤ c.Δ + layerW (c.F_blue w.K_star) h)
    (none : ∀ h ∈ Icc 3 J, ¬ layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) :
    (∀ h ∈ Icc 1 J, layerW c.F h ≤ c.Δ+layerW c.F' h) ∨
    ∃ K ∈ c.Ks, 1 ≤ exactRemQKCount c.n (K.card/2) (bdryDef c.G c.D K) c.k 1 ∧
      ∀ h ∈ Icc 1 J, layerW c.F h ≤ c.Δ+layerW (c.F_red K) h := by
  classical
  obtain ⟨hj,hJ0,hit,_,_,_,hxy,_,_⟩ := u
  have hj3 := (mem_Icc.mp hj).1
  have hj2 : 2 ≤ J := le_trans (by decide) hj3
  have hb := component_b top w
  have hxpos : 1 ≤ countGe w.a' 2 := by linarith only [hxy, countGe_antitone_nat w.b' hj2, hyw]
  have hpre := fitBdry_blue_prefix_le top w o.ht_gt (M := J) le_rfl hj2 hit (by linarith only [hyw,hit])
  have hlong := Nat.lt_of_not_ge (fun h => fail (hpre (Or.inr h)))
  have hs1 := isValidSeq_length_pos w.ha'
  obtain ⟨_,hpack,hx0,_⟩ := fitBdry_open_anchor_large top w o hlarge
  have hpos0 : w.w_star+2 ≤ w.a'.length + countGe w.b' h₀ := by
    have hv0 : w.v = h₀ := by linarith only [w.huv,o.hu1]
    have htr := w.hW'_lt
    change layerW c.F' h₀+w.w_star < countGe w.a' w.u+countGe w.b' w.v-1 at htr
    rw [o.hu1,hv0,countGe_one_eq_length w.ha'] at htr
    linarith only [htr,Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h₀))),Nat.zero_le (layerW c.F' h₀)]
  have h5 := (Nat.mul_le_mul_right (countGe w.b' h₀) (show 5 ≤ h₀ by linarith only [hj3,hJ0])).trans hpack
  have hsxy : countGe w.a' 2 + countGe w.b' 2 ≤ w.a'.length+countGe w.b' J := by
    linarith only [hx0,h5,hpos0,hyw,hxy,Nat.zero_le (countGe w.b' h₀)]
  have interior {h U V : ℕ} (hh : h ≤ J) (hU : 1 ≤ U) (hV : 2 ≤ V) (hsum : U+V=h+1) :
      countGe w.a' U + countGe w.b' V ≤ w.a'.length + countGe w.b' h := by
    by_cases hu : U = 1
    · have he : V = h := by linarith only [hsum,hu]
      rw [hu,he,countGe_one_eq_length w.ha']
    · have hu2 : 2 ≤ U := lt_of_le_of_ne hU (Ne.symm hu)
      exact (Nat.add_le_add (countGe_antitone_nat _ hu2) (countGe_antitone_nat _ hV)).trans
        (hsxy.trans (Nat.add_le_add_left (countGe_antitone_nat _ hh) _))
  have bad (h : ℕ) (hh : h ∈ Icc 2 J) :
      ¬ layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1) := by
    by_cases he : h = 2
    · subst h
      have hw := fitBdry_open_slice_le w top.hk0 (h := 2) (U := 2) (V := 1)
        (by decide) (by decide) le_rfl rfl hxpos (by rw [countGe_one_eq_length w.hb']; exact isValidSeq_length_pos w.hb')
      rw [countGe_one_eq_length w.hb'] at hw
      have hs := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' 2)))
      have ht := Nat.sub_add_cancel (le_trans hxpos (Nat.le_add_right (countGe w.a' 2) w.b'.length))
      intro he
      linarith only [hw,hxy,hit,hlong,hyw,he,hs,ht,Nat.zero_le (countGe w.a' 2)]
    · exact none h (mem_Icc.mpr ⟨lt_of_le_of_ne (mem_Icc.mp hh).1 (Ne.symm he),(mem_Icc.mp hh).2⟩)
  have actual (h : ℕ) (hh : h ∈ Icc 1 J) (hp : 1 ≤ layerW c.F h) :
      layerW c.F h+c.d+1 = countGe c.n h+countGe c.m 1 := by
    obtain ⟨_,_,U,V,hu,hv,hs,_,_,hw⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS (mem_Icc.mp hh).1 hp
    rw [top.hk0,Nat.add_zero] at hs
    change layerW c.F h = countGe c.n U + countGe c.m V - c.d - 1 at hw
    have he := width_exact (z := 0) (by simpa only [Nat.add_zero] using hw) hp
    simp only [Nat.add_zero] at he
    by_cases hV : V = 1
    · have hU : U = h := by linarith only [hs,hV]
      simpa only [hV,hU] using he
    · have hv2 := lt_of_le_of_ne hv (Ne.symm hV)
      have hcomp := interior (mem_Icc.mp hh).2 hu hv2 hs
      have hrel := relative_counts top w o U V
      have hsy := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))
      exact False.elim (bad h (mem_Icc.mpr ⟨by linarith only [hu,hv2,hs],(mem_Icc.mp hh).2⟩)
        (by linarith only [he,hcomp,hrel,hsy]))
  have hbad := Nat.lt_of_not_ge (none J (mem_Icc.mpr ⟨hj3, le_rfl⟩))
  have hsyj := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' J)))
  have hf : c.Δ < layerW c.F J := by linarith only [hsxy,hpos0,h5,hxy,hx0,hbad,hsyj,Nat.zero_le (countGe w.b' h₀)]
  by_cases tt : J ∈ c.T
  · right
    let r := c.witness_of_mem_T tt
    have comp := fitBdry_open_multi_compare_witness w r top.hk0
    have hv : r.v = 1 := by
      by_contra he
      have hv2 := lt_of_le_of_ne r.hv1 (Ne.symm he)
      have comp' := interior le_rfl r.hu1 hv2 r.huv
      linarith only [comp,comp',hbad,hsyj,sub_price (countGe w.a' r.u+countGe w.b' r.v) 1,
        Nat.sub_le (countGe w.a' r.u+countGe w.b' r.v) 1,
        Nat.sub_le_sub_right comp' 1]
    have hu : r.u = J := by linarith only [hv,r.huv]
    have hbound : layerW c.F J ≤ c.Δ+r.x_u := by
      have h := r.hWh
      change layerW c.F J = (r.W₁+r.W₂+c.X.card)+(r.x_u+r.y_v-1) at h
      have hrD : r.W₁+r.w_star+r.W₂+c.X.card=c.Δ := r.hsumΔ
      have hyv : r.y_v ≤ r.w_star := r.hyv_hi.trans (Nat.sub_le ..)
      linarith only [h,hrD,hyv,Nat.sub_le (r.x_u+r.y_v) 1]
    have hmax : r.w_star ≤ w.w_star :=
      Nat.div_le_div_right (o.hK_max r.K_star r.hK)
    have br := component_b top r
    have hqJ := gap2Q_mul_le r.w_star r.b_star J
    have hrhit : gap2Q r.w_star r.b_star J < r.x_u := by
      by_cases e : J = 3
      · have first := fitBdry_blue_prefix_le top w o.ht_gt (M := 2) hj2 hj2 hit
          (by linarith only [hyw,hit]) (Or.inl hxpos)
        have nope : c.Δ + layerW (c.F_blue w.K_star) J < layerW c.F J := by
          apply Nat.lt_of_not_ge
          intro cov
          apply fail
          intro h hh
          by_cases eq : h=J
          · exact eq ▸ cov
          · exact first h (mem_Icc.mpr ⟨(mem_Icc.mp hh).1,by have := (mem_Icc.mp hh).2; omega⟩)
        obtain ⟨x,hx,ha,hb'⟩ := fitBdry_k0_witness_shift w top.hk0
        obtain ⟨_,_,_,_,act,_⟩ := fitBdry_z_w_and_Fblue_active top.hk0 w o.ht_gt
        rw [top.hk0] at act
        have hq' := endpoint_trigger_size hj3 hb
        have qle : gap2Q w.w_star w.b_star J ≤ w.w_star := by linarith only [hq',h5,hx0]
        have hjne : J ≠ 1 := by omega
        have hblue := fitBdry_F_blue_ge_uv w top.hk0 hx ha hb' act (h := J) (U := 1) (V := J)
          (j := J) (le_trans (by decide) hj3) le_rfl (le_trans (by decide) hj3)
          (Nat.add_comm 1 J) le_rfl ((countGe_one_eq_length w.ha') ▸ hs1)
          (by simpa only [if_neg hjne,min_eq_right qle] using Nat.succ_le_of_lt hit)
        simp only [countGe_one_eq_length w.ha',if_neg hjne,min_eq_right qle] at hblue
        have hyq := Nat.sub_add_cancel (Nat.le_of_lt hit)
        have hsub := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length
          (countGe w.b' J-gap2Q w.w_star w.b_star J)))
        linarith only [endpoint_trigger_size hj3 br,hmax,h5,hx0,hpos0,hxy, hblue,nope,hbound,hq',hyq,hsub]
      · have h5j := Nat.mul_le_mul_right (gap2Q r.w_star r.b_star J) (show 5 ≤ J+1 by omega)
        linarith only [br,hmax,hqJ,h5j,h5,hx0,hpos0,hxy,hbad,hsyj,hbound]
    exact ⟨r.K_star,r.hK,endpoint_red_prefix top r hj3 hu hv hrhit actual⟩
  · left
    have hcover : layerW c.F J ≤ c.Δ+layerW c.F' J :=
      Nat.le_of_not_gt (fun h => tt (mem_trappedLayers_iff.mpr ⟨mem_Icc.mpr ⟨hj2,(mem_Icc.mp hj).2⟩,h⟩))
    have hp : 1 ≤ layerW c.F' J := by linarith only [hcover,hf]
    obtain ⟨z,hz,U,V,hu,hv,hs,ha,hb',hw⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS' (le_trans (by decide) hj3) hp
    rw [top.hk0,Nat.add_zero] at hs
    change layerW c.F' J = countGe c.n U+countGe c.m V-(c.d+c.Δ)-1 at hw
    have he := width_exact hw hp
    have hV : V = 1 := by
      by_contra hv1
      have hrel := relative_counts top w o U V
      have hic := interior le_rfl hu (lt_of_le_of_ne hv (Ne.symm hv1)) hs
      linarith only [hrel,hic,hbad,hsyj,he,hcover]
    have hU : U = J := by linarith only [hs,hV]
    rw [hU] at ha
    rw [hV] at hb'
    intro h hh
    by_cases hpos : 1 ≤ layerW c.F h
    · have hlo := (mem_Icc.mp hh).1
      have real := layerW_shiftFam_ge_of_UV (k := c.k) c.hn c.hm c.hS' hz hlo hlo le_rfl (by rw [top.hk0, Nat.add_zero])
        (lt_of_lt_of_le ha (countGe_antitone_nat _ (mem_Icc.mp hh).2)) hb'
      change countGe c.n h+countGe c.m 1-(c.d+c.Δ)-1 ≤ layerW c.F' h at real
      linarith only [actual h hh hpos,real,sub_price (countGe c.n h+countGe c.m 1) (c.d+c.Δ),
        sub_price (countGe c.n h+countGe c.m 1-(c.d+c.Δ)) 1]
    · rw [Nat.eq_zero_of_not_pos hpos]
      exact Nat.zero_le _
end Erdos561
end Mod192
section Mod193
open Finset
namespace Erdos561
private lemma reserve_top {c : CaseIICtx} {h₀ J : ℕ} (w : TrappedWitness c h₀)
    (hJ : 3 ≤ J) (hD : J+1 ≤ c.D) (r : FitBdryMixedReserve w J)
    {n m : List ℕ} (hn : IsValidSeq n) (hm : IsValidSeq m) {d : ℕ} {A : Finset ℕ}
    (hA : ∀ x ∈ A, x ≤ d) (hH : ArrowsFam c.H (shiftFam n m d A c.k))
    (hL : targetLFam (shiftFam n m d A c.k) < c.L_bound)
    (low : ∀ h ∈ Icc 1 J, layerW c.F h ≤ c.Δ+layerW (shiftFam n m d A c.k) h) : c.Goal := by
  obtain ⟨a,b,hab,hcredit,hcost,_⟩ := r
  let I := Icc (J+2) c.D
  let Q := shiftFam n m d A c.k
  let fee := if J=3 then 1 else J/2+1
  let p := w.w_star-gap2Q w.w_star w.b_star 3
  change layerW c.F (J+1)+p ≤ c.Δ+tauAB c.H 1 (J-1) at hcredit
  change (∑ h ∈ I,layerW c.F h)+fee ≤ I.card*c.Δ+(∑ h ∈ I,tauAB c.H (a h) (b h))+p at hcost
  have hpeel := degree_peel_sum_topTau_zero_alpha1 (D := c.D) hJ (show 1+(J-1)=J by omega) (Or.inl rfl)
    hn hm hA hH c.hIH hL a b hab
  change (∑ h ∈ Icc 1 J,layerW Q h)+tauAB c.H 1 (J-1)+(∑ h ∈ I,tauAB c.H (a h) (b h)) ≤ c.H.edgeSet.ncard+fee at hpeel
  have hlo := sum_le_sum low
  simp only [sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hlo
  change (∑ h ∈ Icc 1 J,layerW c.F h) ≤ J*c.Δ+(∑ h ∈ Icc 1 J,layerW Q h) at hlo
  have hc : J+1+I.card=c.D := by change J+1+(Icc (J+2) c.D).card=c.D; rw [Nat.card_Icc]; omega
  have hmul := congrArg (fun n => n*c.Δ) hc
  simp only [Nat.add_mul,Nat.one_mul] at hmul
  have he : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  have hneed := (Nat.le_add_right ..).trans c.hneed
  unfold CaseIICtx.Goal
  rw [sum_Icc_split_M_M1 _ (le_trans (by decide : 1 ≤ 3) hJ) hD]
  change (∑ h ∈ Icc 1 J,layerW c.F h)+layerW c.F (J+1)+(∑ h ∈ I,layerW c.F h)+_ ≤ _
  linarith only [hlo,hcredit,hcost,hpeel,hmul,hneed,he]
private lemma reserve_donor {c : CaseIICtx} {h₀ J g : ℕ} (w : TrappedWitness c h₀)
    (hJ : 3 ≤ J) (hD : J+1 ≤ c.D) (r : FitBdryMixedReserve w J)
    (hz : ∀ h ∈ Icc 2 J, IsZOCovered c h) (hg : g ∈ Icc 2 J)
    (hb : layerW c.F g+(w.w_star-gap2Q w.w_star w.b_star 3) ≤ c.Δ+tauAB c.H 0 (g-1)) : c.Goal := by
  classical
  obtain ⟨a,b,hab,_,_,hc⟩ := r
  let I := Icc (J+2) c.D
  let L := Icc 2 J
  let p := w.w_star-gap2Q w.w_star w.b_star 3
  change (∑ h ∈ I,layerW c.F h)+layerW c.F (J+1) ≤ I.card*c.Δ+(∑ h ∈ I,tauAB c.H (a h) (b h))+p+c.Δ at hc
  have lo (h : ℕ) (hh : h ∈ L) : ∃ x y, x+y=h-1 ∧ (x=0 ∨ y=0 ∨ (Even x ∧ Even y)) ∧
      layerW c.F h+(if h=g then p else 0) ≤ c.Δ+tauAB c.H x y := by
    by_cases he : h=g
    · subst h; exact ⟨0,_,Nat.zero_add _,Or.inl rfl,by rw [if_pos rfl]; exact hb⟩
    obtain ⟨x,y,hs,hz,hle⟩ := hz h hh
    exact ⟨x,y,hs,hz,by simpa only [if_neg he,Nat.add_zero] using hle⟩
  let A := fun h => if hh : h ∈ L then (lo h hh).choose else a h
  let B := fun h => if hh : h ∈ L then (lo h hh).choose_spec.choose else b h
  have spec (h : ℕ) (hh : h ∈ L) := (lo h hh).choose_spec.choose_spec
  have disj (h : ℕ) (hh : h ∈ I) : h ∉ L := fun hl => by
    have hlow := (mem_Icc.mp hl).2
    have hhi := (mem_Icc.mp hh).1
    omega
  have hpeel := degree_peel_sum_skip_one (M := 1) (s := J+1) le_rfl (by omega) hD c.hn c.hm c.hS'
    c.hH_arr c.hIH c.hF'_lt A B (fun h hh => by
      have hh' : h ∈ L := by simpa only [Nat.add_sub_cancel] using hh
      simp only [A,B,dif_pos hh']; exact ⟨(spec h hh').1,(spec h hh').2.1⟩) (fun h hh => by
        simp only [A,B,dif_neg (disj h hh)]; exact (hab h hh).1)
  simp only [Icc_self,Finset.sum_singleton,Nat.add_sub_cancel] at hpeel
  change layerW c.F' 1+(∑ h ∈ L,tauAB c.H (A h) (B h))+(∑ h ∈ I,tauAB c.H (A h) (B h)) ≤ c.H.edgeSet.ncard at hpeel
  have htail : (∑ h ∈ I,tauAB c.H (A h) (B h)) = ∑ h ∈ I,tauAB c.H (a h) (b h) :=
    sum_congr rfl (fun h hh => by simp only [A,B,dif_neg (disj h hh)])
  rw [htail] at hpeel
  have hlo := sum_le_sum (fun h (hh : h ∈ L) => show layerW c.F h+(if h=g then p else 0) ≤ c.Δ+tauAB c.H (A h) (B h) from by
    simp only [A,B,dif_pos hh]; exact (spec h hh).2.2)
  have hp : (∑ h ∈ L,if h=g then p else 0) = p := by rw [Finset.sum_ite_eq',if_pos hg]
  simp only [sum_add_distrib,sum_const,smul_eq_mul,hp] at hlo
  have hs : (∑ h ∈ Icc 1 J,layerW c.F h) = layerW c.F 1+(∑ h ∈ L,layerW c.F h) := by
    rw [sum_Icc_split_at (M := 1) (le_trans (by decide : 1 ≤ 3) hJ),Icc_self,Finset.sum_singleton]
  have hc' : 1+L.card+1+I.card=c.D := by
    change 1+(Icc 2 J).card+1+(Icc (J+2) c.D).card=c.D
    rw [Nat.card_Icc,Nat.card_Icc]; omega
  have hmul := congrArg (fun n => n*c.Δ) hc'
  simp only [Nat.add_mul,Nat.one_mul] at hmul
  have h1 : layerW c.F 1 ≤ c.Δ+layerW c.F' 1 := c.h1_untrapped
  have he : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  have hneed := (Nat.le_add_right ..).trans c.hneed
  unfold CaseIICtx.Goal
  rw [sum_Icc_split_M_M1 _ (le_trans (by decide : 1 ≤ 3) hJ) hD,hs]
  change layerW c.F 1+(∑ h ∈ L,layerW c.F h)+layerW c.F (J+1)+(∑ h ∈ I,layerW c.F h)+_ ≤ _
  linarith only [hlo,hc,hpeel,hmul,h1,hneed,he]
theorem fitBdry_open_mixed_unique_close {c : CaseIICtx} (top : CaseIITopData c) {h₀ J : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w) (big : 2*w.w_star+4 < 3*countGe w.b' 2)
    (hyw : countGe w.b' 2 ≤ w.w_star+1) (u : FitBdryHigherUnique w J) : c.Goal := by
  have r := fitBdry_open_mixed_reserve top w o big hyw u
  have hJ := (mem_Icc.mp u.1).1
  have hD := u.2.1.le.trans w.hh_bounds.2
  by_cases blue : ∀ h ∈ Icc 1 J, layerW c.F h ≤ c.Δ+layerW (c.F_blue w.K_star) h
  · obtain ⟨_,_,_,_,act,_⟩ := fitBdry_z_w_and_Fblue_active top.hk0 w o.ht_gt
    exact reserve_top w hJ hD r c.hn (isValidSeq_exactRemQK _ _ _ _ act) (c.hS_rest w.K_star)
      (c.arrows_F_blue w.hK) (c.targetLFam_F_blue_lt w.hK act) blue
  by_cases donor : ∃ g ∈ Icc 3 J, layerW c.F g+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' g-1)
  · obtain ⟨g,hg,hdom⟩ := donor
    have gg := (mem_Icc.mp hg).1
    have g2 : 2 ≤ g := le_trans (by decide) gg
    have pre := fitBdry_open_higher_before top w o big u
    have gain := (fitBdry_blue_trig_single_slice_ZO top w g2 (pre.1 g hg) hdom).1
    exact reserve_donor w hJ hD r pre.2 (mem_Icc.mpr ⟨g2,(mem_Icc.mp hg).2⟩)
      ((Nat.add_le_add_left (Nat.sub_le_sub_left (gap2Q_anti w.w_star w.b_star gg) _) _).trans gain)
  obtain shift | ⟨K,hK,act,red⟩ := fitBdry_open_higher_endpoint_or_of_moderate top w o big hyw u blue
    (fun h hh hs => donor ⟨h,hh,hs⟩)
  · exact reserve_top w hJ hD r c.hn c.hm c.hS' c.hH_arr c.hF'_lt shift
  · exact reserve_top w hJ hD r (isValidSeq_exactRemQK _ _ _ _ act) c.hm (c.hS_rest K)
      (c.arrows_F_red hK) (c.targetLFam_F_red_lt hK act) red
private lemma successor_close {c : CaseIICtx} (top : CaseIITopData c) {h₀ h : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hw : countGe w.b' 2 ≤ w.w_star+1)
    (cl : FitBdryMixedSuccessors w) (hh : h ∈ Icc 4 c.D) (hn : ¬IsZOCovered c h)
    (bad : ¬ layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) : c.Goal := by
  have hh4 := (mem_Icc.mp hh).1
  have hh2 := mem_Icc.mpr ⟨le_trans (by decide : 2 ≤ 4) hh4,(mem_Icc.mp hh).2⟩
  have hgt := fitBdry_open_mixed_strict w o hn bad
  obtain ⟨V,_,he,_,hor,_,_⟩ := cl h hh2 hn hgt
  have hV3 : 3 ≤ V := by linarith only [hh4,he]
  have htr : ∃ j ∈ Icc 3 c.D, gap2Q w.w_star w.b_star j < countGe w.b' j :=
    ⟨V,mem_Icc.mpr ⟨hV3,by linarith only [he,(mem_Icc.mp hh).2]⟩,hor.resolve_left (by linarith only [hV3])⟩
  obtain ⟨J,u,_⟩ := fitBdry_open_higher_unique_of_successors top w o hw big htr cl hh2 hn hgt
  exact fitBdry_open_mixed_unique_close top w o big hw u
theorem fitBdry_open_mixed_red_three_close {c : CaseIICtx} (top : CaseIITopData c) {h₀ h : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2)
    (limit : countGe w.a' 3+countGe w.b' 2 ≤ w.w_star+1) (hh : h ∈ Icc 4 c.D)
    (hn : ¬IsZOCovered c h)
    (bad : ¬ layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) : c.Goal :=
  successor_close top w o big ((Nat.le_add_left ..).trans limit) (fitBdry_open_mixed_successors top w o hno big limit) hh hn bad
abbrev FitBdryMixedWide {c : CaseIICtx} {h₀ : ℕ} (w : TrappedWitness c h₀) : Prop :=
  ∃ h ∈ Icc 4 c.D, ¬IsZOCovered c h ∧
    c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length)) < layerW c.F h ∧
    c.Δ+(countGe w.a' 2+countGe w.b' (h-1)-1) < layerW c.F h+w.w_star ∧
    ∃ U V, 3 ≤ U ∧ 2 ≤ V ∧ U+V=h+1 ∧ V<h₀ ∧
      w.w_star+2 ≤ countGe w.a' U+countGe w.b' V ∧
      layerW c.F h+w.w_star ≤ c.Δ+(countGe w.a' U+countGe w.b' V-1) ∧
      gap2Q w.w_star w.b_star V < countGe w.b' V ∧
      (countGe w.b' 3 ≤ gap2Q w.w_star w.b_star 3 → V=2)
theorem fitBdry_open_mixed_wide_or {c : CaseIICtx} (top : CaseIITopData c) {h₀ h : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hw : countGe w.b' 2 ≤ w.w_star+1)
    (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2) (hh : h ∈ Icc 4 c.D)
    (hn : ¬IsZOCovered c h) (bad : ¬layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) :
    c.Goal ∨ FitBdryMixedWide w := by
  by_cases width : FitBdryMixedWidthTwo w
  · exact Or.inl (successor_close top w o big hw (fitBdry_open_mixed_successors_of_width top w o hno big width) hh hn bad)
  right
  unfold FitBdryMixedWidthTwo at width
  push Not at width
  obtain ⟨k,hk,hnk,hpure,hwidth⟩ := width
  obtain ⟨U,V,hU,hV,hsum,hdom⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 w hno hk hnk
  have hU3 : 3 ≤ U := by
    by_cases h1 : U=1
    · have hVk : V=k := by linarith only [h1,hsum]
      rw [h1,hVk,countGe_one_eq_length w.ha'] at hdom
      exact False.elim ((Nat.not_lt.mpr (fitBdry_open_mixed_pure_le w o hdom)) hpure)
    by_cases h2 : U=2
    · have hVk : V=k-1 := by omega
      rw [h2,hVk] at hdom
      exact False.elim ((Nat.not_lt.mpr hdom) hwidth)
    omega
  have size := fitBdry_open_mixed_size (lt_of_le_of_lt (Nat.le_add_right ..) hpure) hdom
  obtain ⟨hV0,htr⟩ := fitBdry_open_mixed_index top w o big (le_trans (by decide) hU3) hV size
  refine ⟨k,mem_Icc.mpr ⟨by linarith only [hU3,hV,hsum],(mem_Icc.mp hk).2⟩,hnk,hpure,hwidth,U,V,hU3,hV,hsum,hV0,size,hdom,?_,?_⟩
  · exact htr.elim (fun he => he ▸ hit) And.left
  · intro h3
    exact htr.elim id (fun hv => False.elim ((Nat.not_lt.mpr h3) hv.2))
end Erdos561
end Mod193
section Mod194
open Finset
namespace Erdos561
theorem fitBdry_open_mixed_higher_close_of_cap {c : CaseIICtx} (top : CaseIITopData c) {h₀ h₁ : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w) (v : FitBdryViolatingSlice w h₁)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (cap : 9*countGe w.b' 2 ≤ 8*w.w_star+2)
    (trigger : ∃ j ∈ Icc 3 c.D, gap2Q w.w_star w.b_star j < countGe w.b' j) : c.Goal := by
  by_cases small : 3*countGe w.b' 2 ≤ 2*w.w_star+4
  · exact fitBdry_open_small_close top w o v hno small
  have big := Nat.lt_of_not_ge small
  obtain ⟨J,u,_⟩ := fitBdry_open_higher_unique_of_cap top w o hno cap big trigger v.hh v.hnotZO v.hgt
  exact fitBdry_open_mixed_unique_close top w o big (by linarith only [cap]) u
end Erdos561
end Mod194
section Mod195
open Finset
namespace Erdos561
theorem fitBdry_open_higher_close {c : CaseIICtx} (top : CaseIITopData c) {h₀ h₁ : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w) (v : FitBdryViolatingSlice w h₁)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (hy2 : countGe w.b' 2 ≤ gap2Q w.w_star w.b_star 2)
    (trigger : ∃ j ∈ Icc 2 c.D, gap2Q w.w_star w.b_star j < countGe w.b' j) : c.Goal := by
  obtain ⟨j,hj,hit⟩ := trigger
  have hne : 2 ≠ j := fun eq => (Nat.not_lt.mpr hy2) (eq.symm ▸ hit)
  exact fitBdry_open_mixed_higher_close_of_cap top w o v hno (fitBdry_open_nine_le top w hy2)
    ⟨j,mem_Icc.mpr ⟨lt_of_le_of_ne (mem_Icc.mp hj).1 hne,(mem_Icc.mp hj).2⟩,hit⟩
end Erdos561
end Mod195
section Mod196
open SimpleGraph Finset
open scoped Classical
namespace Erdos561
theorem fitBdry_open_multi_mixed_tau {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (hk : c.k = 0)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1)
    (hh : h ∈ Icc 2 c.D) (hn : ¬ IsZOCovered c h)
    (hbad : ¬ layerW c.F h + w.w_star ≤ c.Δ + (w.a'.length + countGe w.b' h - 1)) :
    HasTauBound c h := by
  by_cases ht : h ∈ c.T
  · let v := c.witness_of_mem_T ht
    have hv : 2 ≤ v.v := by
      have hv' := hno h ht hn v
      have hp := v.hv1
      omega
    have hu : 2 ≤ v.u := by
      by_contra! hlt
      have hueq : v.u = 1 := le_antisymm (Nat.le_of_lt_succ hlt) v.hu1
      have hveq : v.v = h := by linarith only [v.huv, hueq]
      have width := fitBdry_open_multi_compare_witness w v hk
      rw [hueq, hveq, countGe_one_eq_length w.ha'] at width
      exact hbad width
    exact ⟨v.u - 1, v.v - 1, by have := v.huv; omega, noTrig_layerW_le_add_tauAB c ht v hu hv⟩
  · exact untrapped_hasTauBound c hh ht
noncomputable def fitBdryMultiTailCost {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j) (h : ℕ) : ℕ :=
  if h ∈ c.T ∧ ¬ IsZOCovered c h ∧
      layerW c.F h + w.w_star ≤ c.Δ + (w.a'.length + countGe w.b' h - 1) then
    min (w.w_star + 1 - w.a'.length - excessSum w.a') (layerW c.F h - c.Δ)
  else 0
private lemma pure_cost {W d s y w E τ : ℕ} (hs : s ≤ w) (hs1 : 1 ≤ s) (hE : s + E ≤ w)
    (hss : W + w ≤ d + (s + y - 1)) (hτ : y ≤ 2 * (w + 1 - s) - E + τ) (hd : d ≤ W) :
    W ≤ d + τ + min (w + 1 - s - E) (W - d) := by
  let a := w + 1 - s
  have ha : a + s = w + 1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hEa : E ≤ a := by linarith only [hE, ha]
  have hE2 : E ≤ 2 * a := by linarith only [hEa, Nat.zero_le a]
  change y ≤ 2 * a - E + τ at hτ
  change W ≤ d + τ + min (a - E) (W - d)
  rw [← Nat.add_min_add_left]
  apply le_min
  · linarith only [hss, hτ, ha, Nat.sub_add_cancel hEa, Nat.sub_add_cancel hE2,
      Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right s y))]
  · linarith only [Nat.sub_add_cancel hd, Nat.zero_le τ]
theorem fitBdry_open_multi_tail_at {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hk : c.k = 0)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1)
    (hh : h ∈ Icc 2 c.D) :
    ∃ α β, α + β = h - 1 ∧ layerW c.F h + (c.Δ - layerW c.F h) ≤
      c.Δ + tauAB c.H α β + fitBdryMultiTailCost w h := by
  by_cases hd : layerW c.F h ≤ c.Δ
  · refine ⟨0, h - 1, Nat.zero_add _, ?_⟩
    linarith only [Nat.sub_add_cancel hd, Nat.zero_le (tauAB c.H 0 (h - 1)), Nat.zero_le (fitBdryMultiTailCost w h)]
  rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hd), Nat.add_zero]
  by_cases hpaid : h ∈ c.T ∧ ¬ IsZOCovered c h ∧
      layerW c.F h + w.w_star ≤ c.Δ + (w.a'.length + countGe w.b' h - 1)
  · have hss := hpaid.2.2
    have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA, w.hK_card, Nat.zero_le (excessSum w.a')]
    have hE : w.a'.length + excessSum w.a' ≤ w.w_star := by
      linarith only [fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO, Nat.sub_add_cancel (Nat.le_succ_of_le hs)]
    refine ⟨0, h - 1, Nat.zero_add _, ?_⟩
    rw [fitBdryMultiTailCost, if_pos hpaid]
    exact pure_cost hs (isValidSeq_length_pos w.ha') hE hss (fitBdry_U_bound w o.hfitA (mem_Icc.mp hh).1)
      (Nat.le_of_not_ge hd)
  have htau : HasTauBound c h := by
    by_cases ht : h ∈ c.T
    · by_cases hn : IsZOCovered c h
      · exact hn.toHasTauBound
      exact fitBdry_open_multi_mixed_tau w hk hno hh hn (fun hss => hpaid ⟨ht, hn, hss⟩)
    · exact untrapped_hasTauBound c hh ht
  obtain ⟨α, β, hab, hle⟩ := htau
  exact ⟨α, β, hab, le_trans hle (Nat.le_add_right ..)⟩
end Erdos561
end Mod196
section Mod197
open Finset
open scoped Classical
namespace Erdos561
theorem fitBdry_open_mixed_tail_third {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2)
    (h4 : layerW c.F 4 ≤ c.Δ+excessSum w.a') :
    layerW c.F 4 + (∑ h ∈ Icc 5 c.D, fitBdryMultiTailCost w h) ≤ c.Δ + fitBdry_budget_component_credit w := by
  classical
  let e := excessSum w.a'
  let k := w.w_star+1-w.a'.length
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hk : k+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have he : e < k := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have hs1 := isValidSeq_length_pos w.ha'
  have cred := fitBdry_budget_third top w
  let I := Icc 5 c.D
  let T := I.filter (fun h => 0 < fitBdryMultiTailCost w h)
  have hsub : T ⊆ I := filter_subset ..
  have hsub4 : T ⊆ Icc 4 c.D := fun h hh =>
    mem_Icc.mpr ⟨le_trans (by decide) (mem_Icc.mp (hsub hh)).1,(mem_Icc.mp (hsub hh)).2⟩
  have sumEq : (∑ h ∈ I, fitBdryMultiTailCost w h) = ∑ h ∈ T, fitBdryMultiTailCost w h :=
    (sum_subset hsub (fun h hi hn => Nat.eq_zero_of_not_pos (fun hp => hn (mem_filter.mpr ⟨hi,hp⟩)))).symm
  change layerW c.F 4 + (∑ h ∈ I, fitBdryMultiTailCost w h) ≤ _
  rw [sumEq]
  by_cases hne : T.Nonempty
  · have should (h : ℕ) (hh : h ∈ T) : h ∈ c.T ∧ ¬IsZOCovered c h ∧
        layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1) := by
      have hp := (mem_filter.mp hh).2
      by_contra hbad
      simp only [fitBdryMultiTailCost, if_neg hbad,Nat.lt_irrefl] at hp
    have hW (h : ℕ) (hh : h ∈ T) : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun hbase =>
      (should h hh).2.1 ⟨0,h-1,Nat.zero_add _,Or.inl rfl,hbase.trans (Nat.le_add_right ..)⟩)
    have low (h : ℕ) (hh : h ∈ T) : e+2*fitBdryMultiTailCost w h ≤ countGe w.b' h := by
      have hp := should h hh
      have hsum := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' h)))
      have h₁ : fitBdryMultiTailCost w h ≤ k-e := by rw [fitBdryMultiTailCost,if_pos hp]; exact min_le_left ..
      have h₂ : fitBdryMultiTailCost w h ≤ layerW c.F h-c.Δ := by rw [fitBdryMultiTailCost,if_pos hp]; exact min_le_right ..
      linarith only [h₁,h₂,hk,Nat.sub_add_cancel he.le,Nat.sub_add_cancel (hW h hh).le,hsum,hp.2.2]
    have up (h : ℕ) (hh : h ∈ T) : fitBdryMultiTailCost w h ≤ e := by
      have hm : layerW c.F h ≤ layerW c.F 4 := layerW_shiftFam_antitone c.hn c.hm c.hS (by decide : 1 ≤ 4) (mem_Icc.mp (hsub4 hh)).1
      have h₂ : fitBdryMultiTailCost w h ≤ layerW c.F h-c.Δ := by
        rw [fitBdryMultiTailCost,if_pos (should h hh)]; exact min_le_right ..
      change layerW c.F 4 ≤ c.Δ+e at h4
      linarith only [h₂,Nat.sub_add_cancel (hW h hh).le,hm,h4]
    have sumL := sum_le_sum low
    simp only [sum_add_distrib,sum_const,smul_eq_mul,← Finset.mul_sum] at sumL
    have sumE := sum_le_sum up
    simp only [sum_const,smul_eq_mul] at sumE
    let r := T.min' hne
    have hr : r ∈ T := T.min'_mem hne
    have hr4 := (mem_Icc.mp (hsub4 hr)).1
    have hy : e+1 ≤ countGe w.b' r := by linarith only [low r hr,(mem_filter.mp hr).2]
    have hr3 : 3 ≤ r-1 := by omega
    have hreserve := Nat.mul_le_mul hr3 hy
    have hsum := fitBdry_open_budget_sum top w hs T hsub4 hne (fun h hh => (should h hh).2.1)
      (fun h hh => (should h hh).2.2)
    change (r-1)*countGe w.b' r + _ ≤ _ at hsum
    change layerW c.F 4 ≤ c.Δ+e at h4
    linarith only [h4,hreserve,hsum,sumL,sumE,cred]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty,Nat.add_zero]
    obtain ⟨h3,hpack,_,_⟩ := fitBdry_open_anchor_large top w o big
    have hv : w.v=h₀ := by linarith only [w.huv,o.hu1]
    have hA : layerW c.F' h₀+w.w_star < countGe w.a' w.u+countGe w.b' w.v-1 := w.hW'_lt
    rw [o.hu1,hv,countGe_one_eq_length w.ha'] at hA
    have hE : e+1 ≤ countGe w.b' h₀ := by
      linarith only [hA,Nat.sub_le (w.a'.length+countGe w.b' h₀) 1,hk,he,Nat.zero_le (layerW c.F' h₀)]
    have hthree := (Nat.mul_le_mul_right (countGe w.b' h₀) h3).trans hpack
    change layerW c.F 4 ≤ c.Δ+e at h4
    linarith only [hE,hthree,h4,cred]
end Erdos561
end Mod197
section Mod198
open SimpleGraph Finset
open scoped Classical
namespace Erdos561
private lemma tau02_le_11 {N : ℕ} (G : SimpleGraph (Fin N)) : tauAB G 0 2 ≤ tauAB G 1 1 := by
  classical
  obtain ⟨U, ⟨R, hr, hred, hblue⟩, hU⟩ := exists_min_tauAB G 1 1
  rw [← hU]
  apply tauAB_le_of_coloring
  apply hasABColoring_zero_left
  let H := deleteVertsEdges G U
  intro v
  have hsub : H.neighborFinset v ⊆ R.neighborFinset v ∪ (H \ R).neighborFinset v := by
    intro u hu
    have ha := (H.mem_neighborFinset _ _).mp hu
    by_cases hx : R.Adj v u
    · exact mem_union_left _ ((R.mem_neighborFinset _ _).mpr hx)
    · exact mem_union_right _ (((H \ R).mem_neighborFinset _ _).mpr ⟨ha, hx⟩)
  have hcard := (card_le_card hsub).trans (card_union_le ..)
  simp only [card_neighborFinset_eq_degree] at hcard
  exact hcard.trans (Nat.add_le_add (hred v) (hblue v))
private lemma tau3_le {N : ℕ} (G : SimpleGraph (Fin N)) {a b : ℕ} (hab : a + b = 2) :
    tauAB G a b ≤ tauAB G 1 1 := by
  rcases (show (a=0 ∧ b=2) ∨ (a=1 ∧ b=1) ∨ (a=2 ∧ b=0) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact tau02_le_11 G
  · exact le_rfl
  · rw [tauAB_comm G 2 0]; exact tau02_le_11 G
theorem fitBdry_open_multi_two_bound {c : CaseIICtx} (hz : IsZOCovered c 2) : layerW c.F 2 ≤ c.Δ + tauAB c.H 0 1 := by
  obtain ⟨a,b,hab,_,hW⟩ := hz
  rcases (show (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hW
  · rwa [tauAB_comm c.H 1 0] at hW
theorem fitBdry_open_multi_skip_account {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1)
    {s : ℕ} (hs4 : 4 ≤ s) (hsD : s ≤ c.D) (hmid : ∀ h ∈ Icc 4 (s-1), IsZOCovered c h)
    {S₂ S₃ C₃ : ℕ} (h2 : layerW c.F 2 + S₂ ≤ c.Δ + tauAB c.H 0 1)
    (h3 : layerW c.F 3 + S₃ ≤ c.Δ + tauAB c.H 1 1 + C₃)
    (hpay : layerW c.F s + C₃ + (∑ h ∈ Icc (s+1) c.D, fitBdryMultiTailCost w h) + 1 ≤
      c.Δ + c.Bonus + S₂ + S₃ + (∑ h ∈ Icc (s+1) c.D, (c.Δ - layerW c.F h))) : c.Goal := by
  classical
  have hp (h : ℕ) (hh : h ∈ Icc (s+1) c.D) := fitBdry_open_multi_tail_at w o top.hk0 hno
    (mem_Icc.mpr ⟨le_trans (by omega : 2 ≤ s+1) (mem_Icc.mp hh).1, (mem_Icc.mp hh).2⟩)
  let α := fun h => if hh : h ∈ Icc (s+1) c.D then (hp h hh).choose
    else if hh : h ∈ Icc 4 (s-1) then (hmid h hh).choose else 0
  let β := fun h => if hh : h ∈ Icc (s+1) c.D then (hp h hh).choose_spec.choose
    else if hh : h ∈ Icc 4 (s-1) then (hmid h hh).choose_spec.choose else h - 1
  have hi (h : ℕ) (hh : h ∈ Icc (s+1) c.D) : α h + β h = h-1 ∧
      layerW c.F h + (c.Δ - layerW c.F h) ≤ c.Δ + tauAB c.H (α h) (β h) + fitBdryMultiTailCost w h := by
    simpa only [α,β,dif_pos hh] using (hp h hh).choose_spec.choose_spec
  have mid (h : ℕ) (hh : h ∈ Icc 4 (s-1)) : α h + β h = h-1 ∧
      (α h=0 ∨ β h=0 ∨ (Even (α h) ∧ Even (β h))) ∧ layerW c.F h ≤ c.Δ + tauAB c.H (α h) (β h) := by
    have hn : h ∉ Icc (s+1) c.D := fun hm => by
      have h1 := (mem_Icc.mp hh).2
      have h2 := (mem_Icc.mp hm).1
      omega
    simpa only [α,β,dif_neg hn,dif_pos hh] using (hmid h hh).choose_spec.choose_spec
  have hdp := degree_peel_sum_M1_plus_tau11_skip (D := c.D) (α₂ := 0) (β₂ := 1) hs4 hsD rfl
    c.hn c.hm c.hS' c.hH_arr α β (fun h hh => ⟨(mid h hh).1,(mid h hh).2.1⟩) (fun h hh => (hi h hh).1)
  change layerW c.F' 1 + tauAB c.H 0 1 + tauAB c.H 1 1 + (∑ h ∈ Icc 4 (s-1), tauAB c.H (α h) (β h)) +
    (∑ h ∈ Icc (s+1) c.D, tauAB c.H (α h) (β h)) ≤ c.H.edgeSet.ncard + 1 at hdp
  have hsum := sum_le_sum (fun h hh => (hi h hh).2)
  have hsum_mid := sum_le_sum (fun h hh => (mid h hh).2.2)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Icc] at hsum hsum_mid
  have hcard : (c.D+1-(s+1))+(s-1+1-4)+4 = c.D := by omega
  have hmul := congrArg (fun n => n*c.Δ) hcard
  simp only [Nat.add_mul] at hmul
  have hsplit := sum_Icc_split_skip (layerW c.F) (M := 3) (by decide) hs4 hsD
  have hI : Icc 1 3 = ({1,2,3} : Finset ℕ) := by decide
  rw [hI, sum_insert (by decide), sum_insert (by decide), sum_singleton] at hsplit
  have he : c.need + c.Bonus = c.E_const := Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) c.hneed)
  have h1 : layerW c.F 1 ≤ c.Δ + layerW c.F' 1 := c.h1_untrapped
  have htotal : c.D*c.Δ + c.E_const + c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  change (∑ h ∈ Icc 1 c.D, layerW c.F h) + c.need ≤ c.G.edgeSet.ncard
  rw [hsplit]
  linarith only [h2,h3,hpay,hdp,hsum,hsum_mid,hmul,he,htotal,h1]
private lemma empty_four {c : CaseIICtx} : ∀ h ∈ Icc 4 (4-1), IsZOCovered c h := by
  intro h hh
  obtain ⟨h1,h2⟩ := mem_Icc.mp hh
  omega
theorem fitBdry_open_multi_four_paid {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1)
    {S₂ S₃ : ℕ} (h2 : layerW c.F 2 + S₂ ≤ c.Δ + tauAB c.H 0 1)
    (h3 : layerW c.F 3 + S₃ ≤ c.Δ + tauAB c.H 1 1)
    (hpay : layerW c.F 4 + (∑ h ∈ Icc 5 c.D, fitBdryMultiTailCost w h) + 1 ≤
      c.Δ + c.Bonus + S₂ + S₃ + (∑ h ∈ Icc 5 c.D, (c.Δ - layerW c.F h))) : c.Goal :=
  fitBdry_open_multi_skip_account w top o hno (s := 4) le_rfl (le_trans (by decide) c.hD5) empty_four (C₃ := 0) h2 h3 hpay
theorem fitBdry_open_multi_three_cost {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1) :
    layerW c.F 3 ≤ c.Δ + tauAB c.H 1 1 + fitBdryMultiTailCost w 3 := by
  obtain ⟨a,b,hab,hle⟩ := fitBdry_open_multi_tail_at w o top.hk0 hno
    (mem_Icc.mpr ⟨(by decide : 2 ≤ 3), le_trans (by decide) c.hD5⟩)
  have h3 := tau3_le c.H (by simpa only [Nat.reduceSub] using hab)
  linarith only [hle,h3,Nat.zero_le (c.Δ-layerW c.F 3)]
theorem fitBdry_open_multi_twice_cost {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (hs : w.a'.length ≤ w.w_star) :
    2 * fitBdryMultiTailCost w h ≤ countGe w.b' h := by
  unfold fitBdryMultiTailCost
  split_ifs with hp
  · let a := w.w_star+1-w.a'.length
    have ha : a+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
    have h1 : 1 ≤ w.a'.length+countGe w.b' h := le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right ..)
    have hW : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun hle =>
      hp.2.1 ⟨0,h-1,Nat.zero_add _,Or.inl rfl,hle.trans (Nat.le_add_right ..)⟩)
    let cost := min (a-excessSum w.a') (layerW c.F h-c.Δ)
    have hc1 : cost ≤ a := (min_le_left ..).trans (Nat.sub_le ..)
    have hc2 : cost ≤ layerW c.F h-c.Δ := min_le_right ..
    change 2*cost ≤ countGe w.b' h
    linarith only [hc1,hc2,ha,Nat.sub_add_cancel (Nat.le_of_lt hW),hp.2.2,Nat.sub_add_cancel h1]
  · exact Nat.zero_le _
theorem fitBdry_open_multi_anchor_bound {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (hs : w.a'.length ≤ w.w_star) (hn : ¬ IsZOCovered c h)
    (hss : layerW c.F h+w.w_star ≤ c.Δ + (w.a'.length + countGe w.b' h - 1)) :
    layerW c.F h + (w.w_star+1-w.a'.length) ≤ c.Δ + countGe w.b' h ∧ 2 ≤ countGe w.b' h := by
  have hc := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have hpos : 1 ≤ w.a'.length + countGe w.b' h := le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right ..)
  have hW : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun hle =>
    hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,hle.trans (Nat.le_add_right ..)⟩)
  constructor <;> linarith only [hss,hc,Nat.sub_add_cancel hpos,hW,hs]
end Erdos561
end Mod198
section Mod199
open Finset
open scoped Classical
namespace Erdos561
theorem fitBdry_open_pure_cutoff {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (hs : w.a'.length ≤ w.w_star) (hh : 2 ≤ h) (hn : ¬ IsZOCovered c h)
    (pure : layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) :
    2*h ≤ c.D+w.b_star := by
  by_contra! high
  have cap := fitBdry_maxcut_bound w hs hh high
  have width := (fitBdry_open_multi_anchor_bound w hs hn pure).1
  exact hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,by linarith only [width,cap]⟩
theorem fitBdry_open_anchor_cutoff {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w) : 2*j ≤ c.D+w.b_star := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have hf := fitBdry_open_multi_compare_witness w w top.hk0
  have hv : w.v=j := by linarith only [w.huv,o.hu1]
  rw [o.hu1,hv,countGe_one_eq_length w.ha'] at hf
  exact fitBdry_open_pure_cutoff w hs w.hh_bounds.1 o.hnotZO hf
end Erdos561
end Mod199
section Mod200
open Finset
namespace Erdos561
theorem fitBdry_open_mixed_three_donor {c : CaseIICtx} (top : CaseIITopData c) {h₀ : ℕ}
    (w : TrappedWitness c h₀) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hx : 1 ≤ countGe w.a' 2) (hy : countGe w.b' 2 ≤ w.w_star+1)
    (h3 : layerW c.F 3+w.w_star ≤ c.Δ+(countGe w.a' 2+countGe w.b' 2-1)) : c.Goal := by
  have hE : countGe w.a' 2 ≤ excessSum w.a' := by
    simpa only [Nat.reduceSub,Nat.one_mul] using mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
  have h43 : layerW c.F 4 ≤ layerW c.F 3 := layerW_shiftFam_antitone c.hn c.hm c.hS (by decide) (by decide)
  have h4 : layerW c.F 4 ≤ c.Δ+excessSum w.a' := by
    linarith only [h43,h3,hE,hy,Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ (countGe w.b' 2)))]
  have pay := fitBdry_open_mixed_tail_third top w o big h4
  have hz := fitBdry_y2_gt_q2_ZO2 top w hno hit
  obtain ⟨a,b,hab,_,hcov⟩ := hz
  have h2 : layerW c.F 2 ≤ c.Δ+tauAB c.H 0 1 := by
    rcases (show a=0 ∧ b=1 ∨ a=1 ∧ b=0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hcov
    · rwa [tauAB_comm c.H 1 0] at hcov
  apply fitBdry_open_multi_four_paid w top o hno (S₂ := 0) h2 (fitBdry_budget_component_surplus top w hit hx h3)
  linarith only [pay,c.hBonus_pos,Nat.zero_le (∑ h ∈ Icc 5 c.D, (c.Δ-layerW c.F h))]
end Erdos561
end Mod200
section Mod201
open Finset
namespace Erdos561
private lemma count_two_three (l : List ℕ) :
    countGe l 2+countGe l 3 ≤ excessSum l := by
  have weigh (h : ℕ) : countGe l h = ∑ i : Fin l.length, if h ≤ l[i] then 1 else 0 := by
    rw [countGe_eq_card_fin,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Nat.mul_one]
  rw [weigh,weigh,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases tall : 3 ≤ l[i]
  · rw [if_pos tall,if_pos ((by decide : 2 ≤ 3).trans tall)]
    omega
  · rw [if_neg tall,Nat.add_zero]
    split <;> omega
private lemma low_untriggered {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2)
    (dom : w.w_star+2 ≤ countGe w.a' 3+countGe w.b' 2)
    {V : ℕ} (hV : 3 ≤ V) (low : countGe w.b' V ≤ gap2Q w.w_star w.b_star V) :
    countGe w.a' 2+countGe w.b' V ≤ countGe w.b' 2 := by
  obtain ⟨hj,pack,_,_⟩ := fitBdry_open_anchor_large top w o big
  have th := (Nat.mul_le_mul_right (countGe w.b' j) hj).trans pack
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have cnt := (count_two_three w.a').trans_lt (fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO)
  have pure := fitBdry_open_mixed_anchor_eq w o.hu1
  have trap := (mem_trappedLayers_iff.mp w.hhT).2
  have pos : 1 ≤ w.a'.length+countGe w.b' j := (isValidSeq_length_pos w.ha').trans (Nat.le_add_right ..)
  have counts : countGe w.a' 2+countGe w.a' 3 ≤ countGe w.b' j := by
    linarith only [cnt,Nat.sub_add_cancel (Nat.le_succ_of_le hs),pure,trap,Nat.sub_add_cancel pos,
      Nat.zero_le (layerW c.F' j)]
  have four := (Nat.mul_le_mul (Nat.succ_le_succ hV) low).trans (gap2Q_mul_le ..)
  have bbound := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at bbound
  have K := (c.hcomp w.K_star w.hK).hge
  linarith only [counts,th,dom,four,bbound,K,w.hK_card,Nat.sub_le c.D 1]
theorem fitBdry_open_prefix_or_blue_two {c : CaseIICtx} (top : CaseIITopData c) {j M : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (dom : w.w_star+2 ≤ countGe w.a' 3+countGe w.b' 2)
    (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2) (hxM : 1 ≤ countGe w.a' M) :
    (∀ h ∈ Icc 1 M, layerW c.F h ≤ c.Δ+layerW (c.F_blue w.K_star) h) ∨
      layerW c.F 2+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 2-1) := by
  by_cases two : layerW c.F 2+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 2-1)
  · exact Or.inr two
  left
  have hΔ : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
  have hpos2 : 1 ≤ layerW c.F 2 := by
    by_contra hn
    have hz := Nat.eq_zero_of_not_pos hn
    apply two
    linarith only [hz,hΔ,Nat.zero_le w.W₁,Nat.zero_le w.W₂,Nat.zero_le c.X.card,Nat.zero_le (w.a'.length+countGe w.b' 2-1)]
  have hs := isValidSeq_length_pos w.ha'
  have ht := o.ht_gt
  have lenB := isValidSeq_length_pos w.hb'
  have lengths : w.a'.length+countGe w.b' 2 < countGe w.a' 2+w.b'.length := by
    obtain ⟨a,b,ha,hb,hab,le⟩ := fitBdry_k0_UV_le w top.hk0 (by decide : 1 ≤ 2) hpos2
    rcases (show a=1 ∧ b=2 ∨ a=2 ∧ b=1 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (two ((countGe_one_eq_length w.ha') ▸ le)).elim
    · rw [countGe_one_eq_length w.hb'] at le
      exact Nat.lt_of_not_ge (fun small => two (le.trans (Nat.add_le_add_left (Nat.sub_le_sub_right small 1) _)))
  obtain ⟨z,hz,ha,hb⟩ := fitBdry_k0_witness_shift w top.hk0
  obtain ⟨_,_,_,_,active,_⟩ := fitBdry_z_w_and_Fblue_active top.hk0 w ht
  rw [top.hk0] at active
  intro h hh
  obtain ⟨hlow,hM⟩ := mem_Icc.mp hh
  have xh := hxM.trans (countGe_antitone_nat w.a' hM)
  have right := fitBdry_F_blue_ge_uv w top.hk0 hz ha hb active (h := h) (U := h) (V := 1)
    (j := 1) hlow hlow le_rfl rfl le_rfl xh (by simpa only [if_true,countGe_one_eq_length w.hb'] using ht)
  simp only [if_true,countGe_one_eq_length w.hb'] at right
  have compare (le : layerW c.F h+w.w_star ≤ c.Δ+(countGe w.a' h+w.b'.length-1)) :
      layerW c.F h ≤ c.Δ+layerW (c.F_blue w.K_star) h := by
    linarith only [le,right,Nat.sub_add_cancel (Nat.le_of_lt ht),Nat.sub_add_cancel (xh.trans (Nat.le_add_right (countGe w.a' h) w.b'.length)),
      Nat.sub_add_cancel (xh.trans (Nat.le_add_right (countGe w.a' h) (w.b'.length-w.w_star)))]
  by_cases hp : 1 ≤ layerW c.F h
  swap
  · rw [Nat.eq_zero_of_not_pos hp]
    exact Nat.zero_le _
  obtain ⟨U,V,hU,hV,huv,le⟩ := fitBdry_k0_UV_le w top.hk0 hlow hp
  by_cases one : V=1
  · subst V
    have u := Nat.add_right_cancel huv
    subst U
    exact compare ((countGe_one_eq_length w.hb') ▸ le)
  have v2 : 2 ≤ V := lt_of_le_of_ne hV (Ne.symm one)
  by_cases trigger : gap2Q w.w_star w.b_star V < countGe w.b' V
  · have xU := xh.trans (countGe_antitone_nat w.a' (show U ≤ h by omega))
    have qw : gap2Q w.w_star w.b_star V ≤ w.w_star := by
      have q := gap2Q_mul_le w.w_star w.b_star V
      have three := Nat.mul_le_mul_right (gap2Q w.w_star w.b_star V) (Nat.succ_le_succ v2)
      linarith only [q,three,fitBdry_bstar_lt_wstar top w]
    exact fitBdry_blue_lower_slice_surplus top w ht hlow hU hV huv le_rfl v2 xU trigger le
      (show 0+countGe w.b' V+gap2Q w.w_star w.b_star V ≤ _ by linarith only [qw])
  · have v3 : 3 ≤ V := lt_of_le_of_ne v2 (fun eq => trigger (eq ▸ hit))
    have small := low_untriggered top w o big dom v3 (le_of_not_gt trigger)
    have xu : countGe w.a' U ≤ w.a'.length := List.length_filter_le ..
    have bound : countGe w.a' U+countGe w.b' V ≤ countGe w.a' h+w.b'.length := by
      linarith only [small,lengths,xu,xh]
    exact compare (le.trans (Nat.add_le_add_left (Nat.sub_le_sub_right bound 1) _))
end Erdos561
end Mod201
section Mod202
open Finset SimpleGraph
namespace Erdos561
theorem fitBdry_open_retained_volume {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) {G : SimpleGraph (Fin c.N)} {A : List ℕ}
    (ha : IsValidSeq A) (arr : Arrows G (starForestL A) (starForestL w.b'))
    (del : delIntEdges G w.K_star=c.H) :
    excessSum A+2*A.length ≤ w.K_star.card-(w.w_star+1-w.a'.length) := by
  let C := w.w_star+1-w.a'.length
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have ht : C ≤ w.K_star.card := by
    linarith only [Nat.sub_add_cancel (Nat.le_succ_of_le hs),w.hK_card,isValidSeq_length_pos w.ha',Nat.zero_le w.w_star]
  by_contra! large
  have bound := fitBdry_open_red_volume_blue ha w.hb' arr w.K_star w.hh_bounds.1 ht large
  rw [del] at bound
  have width := (fitBdry_open_multi_anchor_bound w hs o.hnotZO (fitBdry_open_mixed_anchor_eq w o.hu1).le).1
  exact o.hnotZO ⟨0,j-1,Nat.zero_add _,Or.inl rfl,by change countGe w.b' j ≤ C+_ at bound; linarith only [bound,width]⟩
theorem fitBdry_open_retained_excess {c : CaseIICtx} {j : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    {G : SimpleGraph (Fin c.N)} {A : List ℕ} (ha : IsValidSeq A)
    (arr : Arrows G (starForestL A) (starForestL w.b')) (del : delIntEdges G w.K_star=c.H)
    (len : w.a'.length ≤ A.length) : excessSum A < w.w_star+1-w.a'.length := by
  let C := w.w_star+1-w.a'.length
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have ce : C+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  have cut : C ≤ w.K_star.card := by linarith only [ce,w.hK_card,isValidSeq_length_pos w.ha',Nat.zero_le w.w_star]
  have volume := fitBdry_open_retained_volume w o ha arr del
  change excessSum A+2*A.length ≤ w.K_star.card-C at volume
  change excessSum A < C
  linarith only [volume,Nat.sub_add_cancel cut,w.hK_card,ce,len]
theorem fitBdry_open_mass_shortfall {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (big : 2*w.w_star+4<3*countGe w.b' 2)
    (bound : w.W₁ < 2*(w.w_star+1-w.a'.length)) : w.W₁ < w.a'.length := by
  let C := w.w_star+1-w.a'.length
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have ce : C+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hs)
  obtain ⟨hj,pack,_,_⟩ := fitBdry_open_anchor_large top w o big
  have size := (fitBdry_open_multi_anchor_bound w hs o.hnotZO (fitBdry_open_mixed_anchor_eq w o.hu1).le).1
  have width : c.Δ < layerW c.F j := Nat.lt_of_not_ge (fun le =>
    o.hnotZO ⟨0,j-1,Nat.zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩)
  have tall : C+1 ≤ countGe w.b' j := by linarith only [width,size]
  change w.W₁ < 2*C at bound
  linarith only [(Nat.mul_le_mul hj tall).trans pack,ce,bound]
end Erdos561
end Mod202
section Mod203
open Finset
open scoped Classical
namespace Erdos561
theorem fitBdry_open_wide_gain_at {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ U V L : ℕ} (w : TrappedWitness ctx h₀) (hL : 2 ≤ L) (hU : L ≤ U) (hV : 2 ≤ V)
    (hB : L ≤ V ∨ ctx.Ks.toFinset.erase w.K_star \ w.Ks₁=∅)
    (hy : gap2Q w.w_star w.b_star V < countGe w.b' V) (hx : 1 ≤ countGe w.a' U) :
    countGe w.a' U+countGe w.b' V+(w.w_star-(w.K_star.card+noTrigBCap w.b_star U V)/(V+1)+
      ∑ K ∈ ctx.Ks.toFinset.erase w.K_star, (K.card/2-(K.card+bdryDef ctx.G ctx.D K)/(L+1))) ≤
      w.w_star+1+tauAB ctx.H (U-1) (V-1) := by
  let q := fun K : Finset (Fin ctx.N) => (K.card+bdryDef ctx.G ctx.D K)/(L+1)
  let rest := ctx.Ks.toFinset.erase w.K_star
  let B := rest \ w.Ks₁
  let p := (w.K_star.card + noTrigBCap w.b_star U V)/(V+1)
  let m := starPackCapGe (w.b.drop ctx.X.card) V (w.K_star.card + noTrigBCap w.b_star U V)
  have hm : m ≤ p := starPackCapGe_le_div ..
  let R := ∑ K ∈ w.Ks₁, q K
  let Q := ∑ K ∈ B, q K
  have qle (K : Finset (Fin ctx.N)) (hm : K ∈ ctx.Ks) : q K ≤ K.card/2 :=
    (Nat.div_le_div_left (by omega : 3 ≤ L+1) (by decide)).trans (fitBdry_budget_q_other hm)
  have Rle : R ≤ w.W₁ := Finset.sum_le_sum (fun K hK =>
    qle _ (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w.hKs₁ hK))))
  have Qle : Q ≤ w.W₂ := Finset.sum_le_sum (fun K hK =>
    qle _ (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)))
  have hsum : (∑ K ∈ rest, (K.card/2 - q K))+R+Q = w.W₁+w.W₂ := by
    have hparts := Finset.sum_sdiff (f := q) w.hKs₁
    have hparts' := Finset.sum_sdiff (f := fun K => K.card/2) w.hKs₁
    change Q+R = ∑ K ∈ rest, q K at hparts
    change w.W₂+w.W₁ = ∑ K ∈ rest, K.card/2 at hparts'
    rw [Nat.add_assoc, Nat.add_comm R Q, hparts, ← Finset.sum_add_distrib]
    calc ∑ K ∈ rest, (K.card/2-q K+q K) = ∑ K ∈ rest, K.card/2 :=
      Finset.sum_congr rfl (fun K hK => Nat.sub_add_cancel
        (qle _ (List.mem_toFinset.mp (Finset.mem_of_mem_erase hK))))
      _ = w.W₁+w.W₂ := by rw [← hparts', Nat.add_comm]
  have hqfull : p ≤ gap2Q w.w_star w.b_star V := by
    change (w.K_star.card+noTrigBCap w.b_star U V)/(V+1) ≤ (2*w.w_star+1+w.b_star)/(V+1)
    rw [w.hK_card]
    apply Nat.div_le_div_right
    apply Nat.add_le_add_left
    unfold noTrigBCap
    split_ifs <;> omega
  have hw : p ≤ w.w_star := by
    have hq := gap2Q_mul_le w.w_star w.b_star 2
    have hb := fitBdry_bstar_lt_wstar htop w
    linarith only [hqfull,gap2Q_anti w.w_star w.b_star hV,hq,hb]
  have hca : countGe w.a U = w.W₁ + countGe w.a' U := by
    have hd := ns_countGe_drop_antitone w.ha.2.2 w.W₁ U
    change countGe w.a' U = countGe w.a U-w.W₁ at hd
    have hp : w.W₁ ≤ countGe w.a U := by
      by_contra hn
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hn))] at hd
      linarith only [hx,hd]
    linarith only [hd,Nat.sub_add_cancel hp]
  have hcb : countGe (w.b.drop ctx.X.card) V = w.W₂ + countGe w.b' V := by
    have hd := ns_countGe_drop_antitone w.hb.2.2 (w.W₂+ctx.X.card) V
    change countGe w.b' V = countGe w.b V-(w.W₂+ctx.X.card) at hd
    have hp : w.W₂+ctx.X.card ≤ countGe w.b V := by
      by_contra hn
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hn))] at hd
      linarith only [hy,hd,Nat.zero_le (gap2Q w.w_star w.b_star V)]
    rw [ns_countGe_drop_antitone w.hb.2.2 ctx.X.card V]
    have hpX : ctx.X.card ≤ countGe w.b V := le_trans (Nat.le_add_left ..) hp
    linarith only [hd,Nat.sub_add_cancel hp,Nat.sub_add_cancel hpX]
  have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
    fun K hK => sum_degree_delIntEdgesList_le_bdryDef hK (ctx.hcomp K hK)
  let C := ∑ K ∈ B, (K.card+bdryDef ctx.G ctx.D K)/(V+1)
  have hCQ : C ≤ Q := by
    rcases hB with hv | he
    · exact Finset.sum_le_sum (fun K _ => Nat.div_le_div_left (Nat.succ_le_succ hv) (Nat.succ_pos L))
    · change B=∅ at he
      simp only [C,Q,he,sum_empty,le_refl]
  have hB : m+C < countGe (w.b.drop ctx.X.card) V := by linarith only [hm,hqfull,hy,hcb,hCQ,Qle]
  let A := ∑ K ∈ w.Ks₁, (K.card+bdryDef ctx.G ctx.D K)/(U+1)
  have hAR : A ≤ R := Finset.sum_le_sum (fun K _ => Nat.div_le_div_left (Nat.succ_le_succ hU) (Nat.succ_pos L))
  have hA : A < countGe w.a U := by linarith only [hAR,Rle,hca,hx]
  have hτ := lemma43_multi_smart_symm w.ha w.hb w.hArr ctx.hdisj w.hK w.hKs₁
    (X := ctx.X) hbf (le_trans (by omega : 1 ≤ L) hU) hV (Nat.zero_le w.K_star.card)
    (by simpa only [Nat.sub_zero, m, C, B, rest, TrappedWitness.b_star, Nat.reduceAdd] using hB)
    (by simpa only [Nat.add_zero] using hA)
  change countGe w.a U + countGe (w.b.drop ctx.X.card) V ≤ m+A+C+0+1+tauAB ctx.H (U-1) (V-1) at hτ
  change countGe w.a' U+countGe w.b' V+(w.w_star-p+∑ K ∈ rest, (K.card/2-q K)) ≤ _
  linarith only [hτ,hca,hcb,hsum,hAR,hCQ,hm,Nat.sub_add_cancel hw]
theorem fitBdry_open_wide_gain {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    {h₀ U V : ℕ} (w : TrappedWitness ctx h₀) (hU : 2 ≤ U) (hV : 2 ≤ V)
    (hy : gap2Q w.w_star w.b_star V < countGe w.b' V) (hx : 1 ≤ countGe w.a' U) :
    countGe w.a' U+countGe w.b' V+(w.w_star-(w.K_star.card+noTrigBCap w.b_star U V)/(V+1)+fitBdry_budget_other_credit w) ≤
      w.w_star+1+tauAB ctx.H (U-1) (V-1)  :=
  fitBdry_open_wide_gain_at htop w (L := 2) le_rfl hU hV (Or.inl hV) hy hx
theorem fitBdry_open_wide_pair_gain {ctx : CaseIICtx} (top : CaseIITopData ctx)
    {j : ℕ} (w : TrappedWitness ctx j) (hy : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hx : 1 ≤ countGe w.a' 2) : countGe w.a' 2+countGe w.b' 2+fitBdry_budget_component_credit w ≤
      w.w_star+1+tauAB ctx.H 1 1 :=
  fitBdry_open_wide_gain top w (U := 2) le_rfl le_rfl hy hx
end Erdos561
end Mod203
section Mod204
open Finset
namespace Erdos561
private lemma wide_at {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    {g a b earn : ℕ} (hab : a+b=g-1) (gain : layerW c.F g+earn ≤ c.Δ+tauAB c.H a b)
    (h : ℕ) (hh : h ∈ Icc 2 c.D) : ∃ x y, x+y=h-1 ∧
    layerW c.F h+(if h=g then earn else 0) ≤ c.Δ+tauAB c.H x y+fitBdryMultiTailCost w h := by
  by_cases he : h=g
  · subst h
    exact ⟨a,b,hab,by rw [if_pos rfl]; exact gain.trans (Nat.le_add_right ..)⟩
  · obtain ⟨x,y,hs,ht⟩ := fitBdry_open_multi_tail_at w o top.hk0 hno hh
    exact ⟨x,y,hs,by rw [if_neg he,Nat.add_zero]; exact (Nat.le_add_right ..).trans ht⟩
theorem fitBdry_open_wide_skip_paid {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1)
    {s : ℕ} (hs4 : 4 ≤ s) (hsD : s ≤ c.D) (hmid : ∀ h ∈ Icc 4 (s-1), IsZOCovered c h)
    {g a b earn : ℕ} (hg : g ∈ Icc (s+1) c.D) (hab : a+b=g-1)
    (gain : layerW c.F g+earn ≤ c.Δ+tauAB c.H a b)
    {S₂ S₃ C₃ : ℕ} (h2 : layerW c.F 2 + S₂ ≤ c.Δ + tauAB c.H 0 1)
    (h3 : layerW c.F 3 + S₃ ≤ c.Δ + tauAB c.H 1 1 + C₃)
    (hpay : layerW c.F s + C₃ + (∑ h ∈ Icc (s+1) c.D, fitBdryMultiTailCost w h) + 1 ≤
      c.Δ + c.Bonus + S₂ + S₃ + earn) : c.Goal := by
  classical
  let hp := fun h (hh : h ∈ Icc (s+1) c.D) => wide_at w top o hno hab gain h
    (mem_Icc.mpr ⟨le_trans (by omega : 2 ≤ s+1) (mem_Icc.mp hh).1,(mem_Icc.mp hh).2⟩)
  let α := fun h => if hh : h ∈ Icc (s+1) c.D then (hp h hh).choose
    else if hh : h ∈ Icc 4 (s-1) then (hmid h hh).choose else 0
  let β := fun h => if hh : h ∈ Icc (s+1) c.D then (hp h hh).choose_spec.choose
    else if hh : h ∈ Icc 4 (s-1) then (hmid h hh).choose_spec.choose else h - 1
  have hi (h : ℕ) (hh : h ∈ Icc (s+1) c.D) : α h + β h = h-1 ∧
      layerW c.F h + (if h=g then earn else 0) ≤ c.Δ + tauAB c.H (α h) (β h) + fitBdryMultiTailCost w h := by
    simpa only [α,β,dif_pos hh] using (hp h hh).choose_spec.choose_spec
  have mid (h : ℕ) (hh : h ∈ Icc 4 (s-1)) : α h + β h = h-1 ∧
      (α h=0 ∨ β h=0 ∨ (Even (α h) ∧ Even (β h))) ∧ layerW c.F h ≤ c.Δ + tauAB c.H (α h) (β h) := by
    have hn : h ∉ Icc (s+1) c.D := fun hm => by
      have h1 := (mem_Icc.mp hh).2
      have h2 := (mem_Icc.mp hm).1
      omega
    simpa only [α,β,dif_neg hn,dif_pos hh] using (hmid h hh).choose_spec.choose_spec
  have hdp := degree_peel_sum_M1_plus_tau11_skip (D := c.D) (α₂ := 0) (β₂ := 1) hs4 hsD rfl
    c.hn c.hm c.hS' c.hH_arr α β (fun h hh => ⟨(mid h hh).1,(mid h hh).2.1⟩) (fun h hh => (hi h hh).1)
  change layerW c.F' 1 + tauAB c.H 0 1 + tauAB c.H 1 1 + (∑ h ∈ Icc 4 (s-1), tauAB c.H (α h) (β h)) +
    (∑ h ∈ Icc (s+1) c.D, tauAB c.H (α h) (β h)) ≤ c.H.edgeSet.ncard + 1 at hdp
  have hsum := sum_le_sum (fun h hh => (hi h hh).2)
  have hsum_mid := sum_le_sum (fun h hh => (mid h hh).2.2)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Icc] at hsum hsum_mid
  rw [sum_ite_eq',if_pos hg] at hsum
  have hcard : (c.D+1-(s+1))+(s-1+1-4)+4 = c.D := by omega
  have hmul := congrArg (fun n => n*c.Δ) hcard
  simp only [Nat.add_mul] at hmul
  have hsplit := sum_Icc_split_skip (layerW c.F) (M := 3) (by decide) hs4 hsD
  have hI : Icc 1 3 = ({1,2,3} : Finset ℕ) := by decide
  rw [hI, sum_insert (by decide), sum_insert (by decide), sum_singleton] at hsplit
  have he : c.need + c.Bonus = c.E_const := Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) c.hneed)
  have h1 : layerW c.F 1 ≤ c.Δ + layerW c.F' 1 := c.h1_untrapped
  have htotal : c.D*c.Δ + c.E_const + c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  change (∑ h ∈ Icc 1 c.D, layerW c.F h) + c.need ≤ c.G.edgeSet.ncard
  rw [hsplit]
  linarith only [h2,h3,hpay,hdp,hsum,hsum_mid,hmul,he,htotal,h1]
theorem fitBdry_open_wide_blue_paid {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j)
    (top : CaseIITopData c) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    {g a b earn p : ℕ} (hg : g ∈ Icc 4 c.D) (hab : a+b=g-1)
    (gain : layerW c.F g+earn ≤ c.Δ+tauAB c.H a b)
    (h2 : layerW c.F 2+p ≤ c.Δ+layerW (c.F_blue w.K_star) 2)
    (hpay : layerW c.F 3+(∑ h ∈ Icc 4 c.D, fitBdryMultiTailCost w h) ≤ c.Δ+c.Bonus+p+earn) : c.Goal := by
  classical
  have hp (h : ℕ) (hh : h ∈ Icc 4 c.D) := wide_at w top o hno hab gain h
    (mem_Icc.mpr ⟨le_trans (by decide : 2 ≤ 4) (mem_Icc.mp hh).1,(mem_Icc.mp hh).2⟩)
  let A := fun h => if hh : h ∈ Icc 4 c.D then (hp h hh).choose else 0
  let B := fun h => if hh : h ∈ Icc 4 c.D then (hp h hh).choose_spec.choose else 0
  have high (h : ℕ) (hh : h ∈ Icc 4 c.D) : A h+B h=h-1 ∧
      layerW c.F h+(if h=g then earn else 0) ≤ c.Δ+tauAB c.H (A h) (B h)+fitBdryMultiTailCost w h := by
    simpa only [A,B,dif_pos hh] using (hp h hh).choose_spec.choose_spec
  obtain ⟨_,_,_,_,active,h1⟩ := fitBdry_z_w_and_Fblue_active top.hk0 w o.ht_gt
  apply c.close_by_dpAB_remBlue_ctx w.hK active (M := 2) (by decide) (le_trans (by decide) c.hD5) A B (fun h hh => (high h hh).1)
  have hsum := sum_le_sum (fun h hh => (high h hh).2)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',if_pos hg,Nat.card_Icc] at hsum
  have hc : (c.D+1-4)+3=c.D := by have := c.hD5; omega
  have hm := congrArg (fun n => n*c.Δ) hc
  simp only [Nat.add_mul] at hm
  rw [sum_Icc_split_M_M1 _ (by decide : 1 ≤ 2) (le_trans (by decide) c.hD5)]
  have ilo : Icc 1 2=({1,2}:Finset ℕ) := by decide
  simp only [ilo,sum_insert (by decide : 1 ∉ ({2}:Finset ℕ)),sum_singleton,Nat.reduceAdd]
  have he : c.need+c.Bonus=c.E_const := Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) c.hneed)
  linarith only [h1,h2,hpay,hsum,he,hm]
end Erdos561
end Mod204
section Mod205
open Finset
namespace Erdos561
private lemma blue_two {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (big : 2*w.w_star+4 < 3*countGe w.b' 2)
    (hn3 : ¬IsZOCovered c 3) (h3 : layerW c.F 3+w.w_star=c.Δ+(w.a'.length+countGe w.b' 3-1))
    (hx : 1 ≤ countGe w.a' 3) : layerW c.F 2+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 2-1) := by
  have ⟨hj,_,hx0,_⟩ := fitBdry_open_anchor_large top w o big
  have hx2 := hx0.trans (countGe_antitone_nat w.b' hj)
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hpack := (fitBdry_open_filtered_mul w.b' 3).trans (fitBdry_open_budget_pack_three top w hs le_rfl hn3 h3.le)
  have hred := fitBdry_open_slice_le w top.hk0 (h := 3) (U := 3) (V := 1)
    (by decide) (by decide) le_rfl rfl hx ((countGe_one_eq_length w.hb') ▸ isValidSeq_length_pos w.hb')
  rw [countGe_one_eq_length w.hb'] at hred
  have h1 := Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ w.b'.length))
  have hs1 := isValidSeq_length_pos w.ha'
  have h2 := Nat.sub_add_cancel (le_trans hs1 (Nat.le_add_right w.a'.length (countGe w.b' 3)))
  have comp : countGe w.a' 2+w.b'.length ≤ w.a'.length+countGe w.b' 2 := by
    linarith only [hred,h3,h1,h2,big,hx2,hpack,Nat.zero_le (countGe w.a' 3)]
  by_cases hp : 1 ≤ layerW c.F 2
  · obtain ⟨U,V,hu,hv,hsum,hdom⟩ := fitBdry_k0_UV_le w top.hk0 (by decide : 1 ≤ 2) hp
    rcases (show (U=1 ∧ V=2) ∨ (U=2 ∧ V=1) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rwa [countGe_one_eq_length w.ha'] at hdom
    · rw [countGe_one_eq_length w.hb'] at hdom
      exact hdom.trans (Nat.add_le_add_left (Nat.sub_le_sub_right comp 1) _)
  · have hΔ : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
    rw [Nat.eq_zero_of_not_pos hp,Nat.zero_add]
    linarith only [hΔ,Nat.zero_le w.W₁,Nat.zero_le w.W₂,Nat.zero_le c.X.card,
      Nat.zero_le (w.a'.length+countGe w.b' 2-1)]
private lemma half_cost {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (hn3 : ¬IsZOCovered c 3) (h3 : layerW c.F 3+w.w_star=c.Δ+(w.a'.length+countGe w.b' 3-1))
    (hw : countGe w.b' 2 ≤ w.w_star+1) {s : ℕ} (hs4 : 4 ≤ s) (hsD : s ≤ c.D) (hn : ¬IsZOCovered c s) :
    2*(layerW c.F s+(layerW c.F 3-c.Δ)+(∑ h ∈ Icc (s+1) c.D, fitBdryMultiTailCost w h))+2 ≤ 2*c.Δ+w.w_star := by
  let I := Icc (s+1) c.D
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  let k := w.w_star+1-w.a'.length
  have hk : k+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hsl)
  have he : excessSum w.a' < k := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have hE : countGe w.a' 2 ≤ excessSum w.a' := by
    simpa only [Nat.reduceSub,Nat.one_mul] using mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
  have hpack := fitBdry_open_budget_pack_three top w hsl le_rfl hn3 h3.le
  have h3pos : c.Δ < layerW c.F 3 := Nat.lt_of_not_ge (fun hle => hn3 ⟨0,2,rfl,Or.inl rfl,hle.trans (Nat.le_add_right ..)⟩)
  have h3sub := Nat.sub_add_cancel h3pos.le
  have h3sum := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' 3)))
  have hanc : layerW c.F 3-c.Δ+k = countGe w.b' 3 := by linarith only [h3,h3sub,h3sum,hk]
  have hypos : k+1 ≤ countGe w.b' 3 := by linarith only [hanc,h3sub,h3pos]
  have hns : s ∉ I := fun hm => Nat.not_succ_le_self s (mem_Icc.mp hm).1
  have hnot3 : 3 ∉ insert s I := by
    intro h; rcases mem_insert.mp h with e | hh
    · omega
    · have := (mem_Icc.mp hh).1; omega
  have htail := fitBdry_open_tail_degrees (by decide : 1 ≤ 3) (insert 3 (insert s I))
    (fun h hh => by
      rcases mem_insert.mp hh with rfl | hh
      · exact le_rfl
      rcases mem_insert.mp hh with rfl | hh
      · exact le_trans (by decide) hs4
      · exact le_trans (by omega : 3 ≤ s+1) (mem_Icc.mp hh).1) w.b'
  rw [sum_insert hnot3,sum_insert hns] at htail
  have ht := htail.trans hpack
  have cc := sum_le_sum (fun h (_ : h ∈ I) => fitBdry_open_multi_twice_cost (h := h) w hsl)
  rw [← Finset.mul_sum] at cc
  have hh2 : s ∈ Icc 2 c.D := mem_Icc.mpr ⟨le_trans (by decide) hs4,hsD⟩
  obtain ⟨U,V,hU,hV,hsum,hdom⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 w hno hh2 hn
  change 2*(layerW c.F s+(layerW c.F 3-c.Δ)+(∑ h ∈ I,fitBdryMultiTailCost w h))+2 ≤ _
  by_cases h1 : U=1
  · have hv : V=s := by linarith only [hsum,h1]
    rw [h1,hv,countGe_one_eq_length w.ha'] at hdom
    have hy := countGe_antitone_nat w.b' (le_trans (by decide : 3 ≤ 4) hs4)
    have hsy := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' s)))
    linarith only [ht,cc,hdom,hk,hsy,hy,hanc,he,Nat.zero_le (excessSum w.a')]
  · have hu := lt_of_le_of_ne hU (Ne.symm h1)
    have x := (countGe_antitone_nat w.a' hu).trans hE
    have y := (countGe_antitone_nat w.b' hV).trans hw
    have hpos : 1 ≤ countGe w.a' U+countGe w.b' V := by
      by_contra hz
      rw [Nat.eq_zero_of_not_pos hz,Nat.zero_sub] at hdom
      exact hn ⟨0,s-1,Nat.zero_add _,Or.inl rfl,by linarith only [hdom,Nat.zero_le w.w_star,Nat.zero_le (tauAB c.H 0 (s-1))]⟩
    linarith only [ht,cc,hanc,he,hypos,hdom,Nat.sub_add_cancel hpos,x,y,Nat.zero_le (countGe w.b' s),Nat.zero_le k]
private lemma mixed_cost_m205 {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hn3 : ¬IsZOCovered c 3)
    (h3 : layerW c.F 3+w.w_star=c.Δ+(w.a'.length+countGe w.b' 3-1)) {s U : ℕ} (hs4 : 4 ≤ s) (hU : 3 ≤ U)
    (hmid : ∀ h ∈ Icc 4 (s-1), IsZOCovered c h)
    (hW : layerW c.F s ≤ c.Δ+countGe w.a' U) :
    3*((layerW c.F 3-c.Δ)+∑ h ∈ Icc 4 c.D, fitBdryMultiTailCost w h)+3 ≤ w.w_star := by
  classical
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  let k := w.w_star+1-w.a'.length
  have hk : k+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hsl)
  have he : excessSum w.a' < k := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have hE : 2*countGe w.a' U ≤ excessSum w.a' :=
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ U-1)).trans (mul_countGe_le_excessSum w.ha' (le_trans (by decide) hU))
  have pack := fitBdry_open_budget_pack_three top w hsl le_rfl hn3 h3.le
  have h3pos : c.Δ < layerW c.F 3 := Nat.lt_of_not_ge (fun hle => hn3 ⟨0,2,rfl,Or.inl rfl,hle.trans (Nat.le_add_right ..)⟩)
  have h3sub := Nat.sub_add_cancel h3pos.le
  have h3sum := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' 3)))
  have hanc : layerW c.F 3-c.Δ+k = countGe w.b' 3 := by linarith only [h3,h3sub,h3sum,hk]
  let I := Icc 4 c.D
  have hnot3 : 3 ∉ I := fun h => Nat.not_succ_le_self 3 (mem_Icc.mp h).1
  have t := fitBdry_open_tail_degrees (by decide : 1 ≤ 3) (insert 3 I) (fun h hh => by
    rcases mem_insert.mp hh with rfl|hm
    · exact le_rfl
    · exact le_trans (by decide) (mem_Icc.mp hm).1) w.b'
  rw [sum_insert hnot3] at t
  have ht := t.trans pack
  have high (h : ℕ) (hh : h ∈ I) : 4*fitBdryMultiTailCost w h ≤ countGe w.b' h := by
    unfold fitBdryMultiTailCost
    split_ifs with hp
    · have hsh : s ≤ h := by
        by_contra! small
        exact hp.2.1 (hmid h (mem_Icc.mpr ⟨(mem_Icc.mp hh).1,by omega⟩))
      have hWs : layerW c.F h ≤ c.Δ+countGe w.a' U := (layerW_shiftFam_antitone c.hn c.hm c.hS (le_trans (by decide) hs4) hsh).trans hW
      let d := min (k-excessSum w.a') (layerW c.F h-c.Δ)
      have d1 : d ≤ k-excessSum w.a' := min_le_left ..
      have d2 : d ≤ layerW c.F h-c.Δ := min_le_right ..
      have hpos : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun hz => hp.2.1 ⟨0,h-1,Nat.zero_add _,Or.inl rfl,hz.trans (Nat.le_add_right ..)⟩)
      have hsum := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' h)))
      change 4*d ≤ countGe w.b' h
      linarith only [d1,d2,hWs,hE,hp.2.2,hk,hsum,Nat.sub_add_cancel hpos.le,Nat.sub_add_cancel he.le]
    · exact Nat.zero_le _
  have hc := sum_le_sum high
  rw [←Finset.mul_sum] at hc
  have h0 := Nat.zero_le (∑ h ∈ I, countGe w.b' h)
  change 3*((layerW c.F 3-c.Δ)+∑ h ∈ I, fitBdryMultiTailCost w h)+3 ≤ _
  linarith only [ht,hc,hanc,he,h0,Nat.zero_le (excessSum w.a')]
theorem fitBdry_open_wide_pure_three_close {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (wide : FitBdryMixedWide w) (hn3 : ¬IsZOCovered c 3)
    (pure : layerW c.F 3+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 3-1)) : c.Goal := by
  classical
  obtain ⟨g,hg,hgn,_,_,U,V,hU,_,huv,_,size,dom,_,onlyTwo⟩ := wide
  have ve : V=2 := onlyTwo (Nat.le_of_not_gt (fun htr => hn3 (fitBdry_blue_trig_single_slice_ZO top w (by decide) htr pure).2))
  subst V
  have hx : 1 ≤ countGe w.a' U := by linarith only [size,hw]
  have ⟨hj,_,hxy,_⟩ := fitBdry_open_anchor_large top w o big
  have hy3 : 1 ≤ countGe w.b' 3 := (le_trans (by omega : 1 ≤ countGe w.a' 2+2) hxy).trans (countGe_antitone_nat w.b' hj)
  have hxl : countGe w.a' 1=w.a'.length := countGe_one_eq_length w.ha'
  have lower := fitBdry_open_slice_le w top.hk0 (h := 3) (U := 1) (V := 3) (by decide) le_rfl (by decide) rfl
    (hxl ▸ isValidSeq_length_pos w.ha') hy3
  rw [hxl] at lower
  have h3 := le_antisymm pure lower
  have hx3 := hx.trans (countGe_antitone_nat w.a' hU)
  have hx2 := hx3.trans (countGe_antitone_nat w.a' (by decide : 2 ≤ 3))
  have size2 := size.trans (Nat.add_le_add_right (countGe_antitone_nat w.a' (le_trans (by decide : 2 ≤ 3) hU)) _)
  let q := gap2Q w.w_star w.b_star 2
  let p := w.w_star-q
  let P := fitBdry_budget_component_credit w
  let O := fitBdry_budget_other_credit w
  have hc3 : w.w_star ≤ 3*P+1 := fitBdry_budget_third top w
  have hq : 3*q ≤ 2*w.w_star+1+w.b_star := gap2Q_mul_le ..
  have hqw : q ≤ w.w_star := by linarith only [hq,fitBdry_bstar_lt_wstar top w]
  have hqadd : p+q=w.w_star := Nat.sub_add_cancel hqw
  have hb := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at hb
  have hbc : 3*w.b_star+1 ≤ 2*w.w_star := by
    linarith only [hb,Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),(c.hcomp w.K_star w.hK).hge,w.hK_card]
  have hO : w.b_star ≤ 6*O+1 := fitBdry_budget_other_gain top w
  have gain := fitBdry_open_wide_gain top w (le_trans (by decide) hU) le_rfl hit hx
  have hcap : (w.K_star.card+noTrigBCap w.b_star U 2)/3 ≤ q := by
    change _ ≤ (2*w.w_star+1+w.b_star)/3
    rw [w.hK_card]
    apply Nat.div_le_div_right
    apply Nat.add_le_add_left
    unfold noTrigBCap
    split_ifs <;> omega
  have credit : p+O ≤ w.w_star-(w.K_star.card+noTrigBCap w.b_star U 2)/3+O :=
    Nat.add_le_add_right (Nat.sub_le_sub_left hcap _) _
  have hsum := Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ (countGe w.b' 2)))
  have donor : layerW c.F g+(p+O) ≤ c.Δ+tauAB c.H (U-1) 1 := by linarith only [gain,credit,hsum,dom]
  have hab : (U-1)+1=g-1 := by omega
  let T := (Icc 4 c.D).filter (fun j => ¬IsZOCovered c j)
  have hgm : g ∈ T := mem_filter.mpr ⟨hg,hgn⟩
  have hne : T.Nonempty := ⟨g,hgm⟩
  let s := T.min' hne
  have hs := mem_filter.mp (T.min'_mem hne)
  have hs4 := (mem_Icc.mp hs.1).1
  have hsD := (mem_Icc.mp hs.1).2
  have hsg : s ≤ g := T.min'_le g hgm
  have hmid (i : ℕ) (hi : i ∈ Icc 4 (s-1)) : IsZOCovered c i := by
    by_contra hz
    have hsi : s ≤ i := T.min'_le i (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,by have := (mem_Icc.mp hi).2; omega⟩,hz⟩)
    have := (mem_Icc.mp hi).2
    omega
  have two := blue_two top w o big hn3 h3 hx3
  by_cases first : s=g
  · have hbound : layerW c.F s ≤ c.Δ+countGe w.a' U := by rw [first]; linarith only [dom,hsum,hw]
    have cost := mixed_cost_m205 top w o hn3 h3 hs4 hU hmid hbound
    have comp : countGe w.a' 1=w.a'.length := countGe_one_eq_length w.ha'
    have blue2 := fitBdry_blue_lower_slice_surplus top w o.ht_gt (h := 2) (U := 1) (V := 2) (j := 2) (credit := p)
      (by decide) le_rfl (by decide) rfl le_rfl le_rfl (comp ▸ isValidSeq_length_pos w.ha') hit (comp ▸ two)
      (by linarith only [hqadd])
    apply fitBdry_open_wide_blue_paid w top o hno hg hab donor blue2
    have hpos : c.Δ ≤ layerW c.F 3 := Nat.le_of_lt (Nat.lt_of_not_ge (fun hz =>
      hn3 ⟨0,2,rfl,Or.inl rfl,hz.trans (Nat.le_add_right ..)⟩))
    linarith only [cost,hq,hbc,hO,hqadd,Nat.sub_add_cancel hpos,c.hBonus_pos]
  · have pair := fitBdry_open_wide_pair_gain top w hit hx2
    change countGe w.a' 2+countGe w.b' 2+P ≤ w.w_star+1+tauAB c.H 1 1 at pair
    have ht3 : layerW c.F 3+P ≤ c.Δ+tauAB c.H 1 1+(layerW c.F 3-c.Δ) := by
      have hpos : c.Δ ≤ layerW c.F 3 := Nat.le_of_lt (Nat.lt_of_not_ge (fun hle =>
        hn3 ⟨0,2,rfl,Or.inl rfl,hle.trans (Nat.le_add_right ..)⟩))
      linarith only [pair,size2,Nat.sub_add_cancel hpos]
    have ht2 := (fitBdry_blue_trig_single_slice_ZO top w le_rfl hit two).1
    apply fitBdry_open_wide_skip_paid w top o hno hs4 hsD hmid
      (mem_Icc.mpr ⟨lt_of_le_of_ne hsg first,(mem_Icc.mp hg).2⟩) hab donor ht2 ht3
    have cost := half_cost top w o hno hn3 h3 hw hs4 hsD hs.2
    change layerW c.F s+(layerW c.F 3-c.Δ)+(∑ h ∈ Icc (s+1) c.D, fitBdryMultiTailCost w h)+1 ≤
      c.Δ+c.Bonus+p+P+(p+O)
    linarith only [cost,hc3,hq,hqadd,hbc,c.hBonus_pos,Nat.zero_le O,Nat.zero_le p]
theorem fitBdry_open_wide_nonZO_three_close {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (wide : FitBdryMixedWide w) (hn3 : ¬IsZOCovered c 3) : c.Goal := by
  obtain ⟨U,V,hU,hV,hsum,dom⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 w hno
    (mem_Icc.mpr ⟨by decide,le_trans (by decide : 3 ≤ 5) c.hD5⟩) hn3
  rcases (show (U=1 ∧ V=3) ∨ (U=2 ∧ V=2) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [countGe_one_eq_length w.ha'] at dom
    exact fitBdry_open_wide_pure_three_close top w o hno big hit hw wide hn3 dom
  · obtain ⟨_,_,_,_,_,u,v,hu,hv,_,_,size,_⟩ := wide
    have x := countGe_antitone_nat w.a' (le_trans (by decide : 2 ≤ 3) hu)
    have y := (countGe_antitone_nat w.b' hv).trans hw
    exact fitBdry_open_mixed_three_donor top w o hno big hit (by linarith only [size,x,y]) hw dom
end Erdos561
end Mod205
section Mod206
open Finset
open scoped Classical
namespace Erdos561
private noncomputable abbrev strong {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j) :=
  ∑ K ∈ c.Ks.toFinset.erase w.K_star, (K.card/2-(K.card+bdryDef c.G c.D K)/4)
private lemma strong_gain {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j) :
    w.b_star ≤ 2*strong w+1 := by
  by_cases hb : 1 ≤ w.b_star
  swap
  · exact le_trans (le_of_not_ge hb) (Nat.le_add_left ..)
  have hm : w.b_star ∈ c.Ks.map (bdryDef c.G c.D) := List.mem_map.mpr ⟨_,w.hK,rfl⟩
  have hKs := top.hb_pos_Ks2 (le_trans hb (List.le_sum_of_mem hm))
  let rest := c.Ks.toFinset.erase w.K_star
  have hcard : 1 ≤ rest.card := by
    have h := Finset.card_erase_add_one (List.mem_toFinset.mpr w.hK)
    rw [List.toFinset_card_of_nodup c.hnd] at h
    change (c.Ks.toFinset.erase w.K_star).card+1 = _ at h
    change 1 ≤ (c.Ks.toFinset.erase w.K_star).card
    linarith only [h,hKs]
  obtain ⟨K,hK⟩ := Finset.card_pos.mp hcard
  have hKm := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK)
  let a := (K.card+bdryDef c.G c.D K)/4
  have ha : a ≤ K.card/2 :=
    (Nat.div_le_div_left (by decide : 3 ≤ 4) (by decide)).trans (fitBdry_budget_q_other hKm)
  have hpos := Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5)
  have hbk := top.hbdry3 K hKm
  have hb0 := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at hb0
  have hmk : c.D+1 ≤ K.card := (c.hcomp K hKm).hge
  have hk := c.hodd K hKm
  have had : 4*a ≤ K.card+bdryDef c.G c.D K := Nat.mul_div_le ..
  have hd : w.b_star ≤ 2*(K.card/2-a)+1 := by
    linarith only [hpos,hbk,hb0,hmk,hk,had,Nat.sub_add_cancel ha]
  have hle := Finset.single_le_sum (f := fun A : Finset (Fin c.N) => A.card/2-(A.card+bdryDef c.G c.D A)/4)
    (fun A _ => Nat.zero_le _) hK
  exact hd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _)
private lemma pure_half {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) {s : ℕ} (hs : 4 ≤ s) (hn : ¬IsZOCovered c s)
    (pure : layerW c.F s+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' s-1)) :
    2*(layerW c.F s+∑ h ∈ Icc (s+1) c.D, fitBdryMultiTailCost w h)+4 ≤ 2*c.Δ+w.w_star := by
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have ⟨hW,hy⟩ := fitBdry_open_multi_anchor_bound w hsl hn pure
  have hpack := fitBdry_open_budget_pack_three top w hsl (le_trans (by decide) hs) hn pure
  let I := Icc (s+1) c.D
  have hns : s ∉ I := fun h => Nat.not_succ_le_self s (mem_Icc.mp h).1
  have t := fitBdry_open_tail_degrees (le_trans (by decide : 1 ≤ 4) hs) (insert s I)
    (fun h hh => by
      rcases mem_insert.mp hh with rfl|hm
      · exact le_rfl
      · exact (Nat.le_succ s).trans (mem_Icc.mp hm).1) w.b'
  rw [sum_insert hns] at t
  have ht := t.trans hpack
  have low := Nat.mul_le_mul_right (countGe w.b' s) (by omega : 3 ≤ s-1)
  have cc := sum_le_sum (fun h (_ : h ∈ I) => fitBdry_open_multi_twice_cost (h := h) w hsl)
  rw [←Finset.mul_sum] at cc
  change 2*(layerW c.F s+∑ h ∈ I, fitBdryMultiTailCost w h)+4 ≤ _
  linarith only [hW,hy,ht,low,cc,Nat.zero_le (w.w_star+1-w.a'.length)]
private lemma left_two {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (big : 2*w.w_star+4 < 3*countGe w.b' 2)
    {s : ℕ} (hs : 4 ≤ s) (hn : ¬IsZOCovered c s)
    (pure : layerW c.F s+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' s-1)) (hx : 1 ≤ countGe w.a' s) :
    layerW c.F 2+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 2-1) := by
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have ⟨hj,hyj,hxy,_⟩ := fitBdry_open_anchor_large top w o big
  have hy3 := (Nat.mul_le_mul_right (countGe w.b' j) hj).trans hyj
  have pack := (fitBdry_open_filtered_mul w.b' s).trans
    (fitBdry_open_budget_pack_three top w hsl (le_trans (by decide) hs) hn pure)
  have hy4 := (Nat.mul_le_mul_right (countGe w.b' s) hs).trans pack
  have hred := fitBdry_open_slice_le w top.hk0 (h := s) (U := s) (V := 1) (le_trans (by decide) hs)
    (le_trans (by decide) hs) le_rfl rfl hx ((countGe_one_eq_length w.hb') ▸ isValidSeq_length_pos w.hb')
  rw [countGe_one_eq_length w.hb'] at hred
  have h1 := Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ w.b'.length))
  have h2 := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' s)))
  have comp : countGe w.a' 2+w.b'.length ≤ w.a'.length+countGe w.b' 2 := by
    linarith only [hred,h1,h2,pure,hy3,hy4,hxy,big,Nat.zero_le (countGe w.a' s)]
  by_cases hp : 1 ≤ layerW c.F 2
  · obtain ⟨U,V,hu,hv,hsum,hdom⟩ := fitBdry_k0_UV_le w top.hk0 (by decide : 1 ≤ 2) hp
    rcases (show (U=1 ∧ V=2) ∨ (U=2 ∧ V=1) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rwa [countGe_one_eq_length w.ha'] at hdom
    · rw [countGe_one_eq_length w.hb'] at hdom
      exact hdom.trans (Nat.add_le_add_left (Nat.sub_le_sub_right comp 1) _)
  · have hΔ : w.W₁+w.w_star+w.W₂+c.X.card=c.Δ := w.hsumΔ
    rw [Nat.eq_zero_of_not_pos hp,Nat.zero_add]
    linarith only [hΔ,Nat.zero_le w.W₁,Nat.zero_le w.W₂,Nat.zero_le c.X.card,
      Nat.zero_le (w.a'.length+countGe w.b' 2-1)]
private lemma mixed_width {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    {s : ℕ} (hs : s ∈ Icc 2 c.D) (hn : ¬IsZOCovered c s) (hw : countGe w.b' 2 ≤ w.w_star+1)
    (mix : ¬layerW c.F s+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' s-1)) :
    layerW c.F s ≤ c.Δ+excessSum w.a' := by
  obtain ⟨U,V,hu,hv,hsum,hdom⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 w hno hs hn
  have hU2 : 2 ≤ U := by
    by_contra! small
    have he : U=1 := by omega
    have hv' : V=s := by omega
    rw [he,hv',countGe_one_eq_length w.ha'] at hdom
    exact mix hdom
  have hE : countGe w.a' 2 ≤ excessSum w.a' := by
    simpa only [Nat.reduceSub,Nat.one_mul] using mul_countGe_le_excessSum w.ha' (by decide : 2 ≤ 2)
  have xpos : 1 ≤ countGe w.a' U+countGe w.b' V := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h,Nat.zero_sub] at hdom
    exact hn ⟨0,s-1,Nat.zero_add _,Or.inl rfl,by linarith only [hdom,Nat.zero_le w.w_star,Nat.zero_le (tauAB c.H 0 (s-1))]⟩
  linarith only [hdom,Nat.sub_add_cancel xpos,(countGe_antitone_nat w.a' hU2).trans hE,(countGe_antitone_nat w.b' hv).trans hw]
private lemma mixed_third {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (big : 2*w.w_star+4 < 3*countGe w.b' 2)
    {s : ℕ} (hs4 : 4 ≤ s) (hW : layerW c.F s ≤ c.Δ+excessSum w.a') :
    3*(layerW c.F s+∑ h ∈ Icc (s+1) c.D, fitBdryMultiTailCost w h)+3 ≤ 3*c.Δ+w.w_star ∧
    3*(excessSum w.a'+1) ≤ w.w_star := by
  classical
  let E := excessSum w.a'
  let k := w.w_star+1-w.a'.length
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hk : k+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hsl)
  have he : E<k := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  obtain ⟨hj,hpack,_,_⟩ := fitBdry_open_anchor_large top w o big
  have hv : w.v=j := by linarith only [w.huv,o.hu1]
  have hz : layerW c.F' j+w.w_star < countGe w.a' w.u+countGe w.b' w.v-1 := w.hW'_lt
  rw [o.hu1,hv,countGe_one_eq_length w.ha'] at hz
  have hp3 := (Nat.mul_le_mul_right (countGe w.b' j) hj).trans hpack
  have hcap : 3*(E+1) ≤ w.w_star := by
    linarith only [hz,Nat.sub_le (w.a'.length+countGe w.b' j) 1,hp3,he,hk,Nat.zero_le (layerW c.F' j)]
  refine ⟨?_,hcap⟩
  let I := Icc (s+1) c.D
  let T := I.filter (fun h => 0<fitBdryMultiTailCost w h)
  have sub : T ⊆ I := filter_subset ..
  have sub4 : T ⊆ Icc 4 c.D := fun h hh => mem_Icc.mpr ⟨le_trans (by omega : 4 ≤ s+1) (mem_Icc.mp (sub hh)).1,(mem_Icc.mp (sub hh)).2⟩
  have sumEq : (∑ h ∈ I,fitBdryMultiTailCost w h) = ∑ h ∈ T,fitBdryMultiTailCost w h :=
    (sum_subset sub (fun h hi hn => Nat.eq_zero_of_not_pos (fun hp => hn (mem_filter.mpr ⟨hi,hp⟩)))).symm
  change 3*(layerW c.F s+∑ h ∈ I,fitBdryMultiTailCost w h)+3 ≤ _
  rw [sumEq]
  change layerW c.F s ≤ c.Δ+E at hW
  by_cases ne : T.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne,sum_empty,Nat.add_zero]
    linarith only [hcap,hW]
  have should (h : ℕ) (hh : h ∈ T) : h ∈ c.T ∧ ¬IsZOCovered c h ∧
      layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1) := by
    have pos := (mem_filter.mp hh).2
    by_contra no
    simp only [fitBdryMultiTailCost,if_neg no,Nat.lt_irrefl] at pos
  have per (h : ℕ) (hh : h ∈ T) : E+2*fitBdryMultiTailCost w h ≤ countGe w.b' h ∧
      fitBdryMultiTailCost w h ≤ E := by
    have hp := should h hh
    have hdom : layerW c.F h ≤ layerW c.F s := layerW_shiftFam_antitone c.hn c.hm c.hS
      (le_trans (by decide) hs4) (le_trans (Nat.le_succ _) (mem_Icc.mp (sub hh)).1)
    have hpos : c.Δ ≤ layerW c.F h := Nat.le_of_lt (Nat.lt_of_not_ge (fun hle =>
      hp.2.1 ⟨0,h-1,Nat.zero_add _,Or.inl rfl,hle.trans (Nat.le_add_right ..)⟩))
    have d1 : fitBdryMultiTailCost w h ≤ k-E := by rw [fitBdryMultiTailCost,if_pos hp]; exact min_le_left ..
    have d2 : fitBdryMultiTailCost w h ≤ layerW c.F h-c.Δ := by rw [fitBdryMultiTailCost,if_pos hp]; exact min_le_right ..
    have hsum := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' h)))
    constructor <;> linarith only [d1,d2,hpos,hdom,hW,hk,hsum,hp.2.2,Nat.sub_add_cancel hpos,Nat.sub_add_cancel he.le]
  have total := fitBdry_open_budget_sum top w hsl T sub4 ne (fun h hh => (should h hh).2.1) (fun h hh => (should h hh).2.2)
  let r := T.min' ne
  have hr := T.min'_mem ne
  have hRy : E+1 ≤ countGe w.b' r := by linarith only [(per r hr).1,(mem_filter.mp hr).2]
  have hR := Nat.mul_le_mul (by have := (mem_Icc.mp (sub hr)).1; omega : 3 ≤ r-1) hRy
  have hsumCost := sum_le_sum (fun h hh => show 3*fitBdryMultiTailCost w h ≤ countGe w.b' h by linarith only [(per h hh).1,(per h hh).2])
  rw [←Finset.mul_sum] at hsumCost
  change (r-1)*countGe w.b' r+_ ≤ _ at total
  linarith only [hsumCost,hR,total,hW]
theorem fitBdry_open_wide_quarter {c : CaseIICtx} (top : CaseIITopData c) {j s U V : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hj : 4 ≤ j) (hU : 3 ≤ U) (hV : 2 ≤ V)
    (hx : 1 ≤ countGe w.a' U) (hit : gap2Q w.w_star w.b_star V < countGe w.b' V)
    (dom : layerW c.F s+w.w_star ≤ c.Δ+(countGe w.a' U+countGe w.b' V-1)) :
    ∃ P, w.w_star ≤ 4*P+3 ∧ layerW c.F s+P ≤ c.Δ+tauAB c.H (U-1) (V-1) := by
  let q := gap2Q w.w_star w.b_star V
  let p := w.w_star-q
  have hc := gap2Q_mul_le w.w_star w.b_star 2
  have q2 : q ≤ gap2Q w.w_star w.b_star 2 := gap2Q_anti w.w_star w.b_star hV
  have qw : q ≤ w.w_star := by linarith only [hc,q2,fitBdry_bstar_lt_wstar top w]
  have hq : p+q=w.w_star := Nat.sub_add_cancel qw
  have cap : (w.K_star.card+noTrigBCap w.b_star U V)/(V+1) ≤ q := by
    change _ ≤ (2*w.w_star+1+w.b_star)/(V+1)
    rw [w.hK_card]
    apply Nat.div_le_div_right
    apply Nat.add_le_add_left
    unfold noTrigBCap
    split_ifs <;> omega
  have donor {A : ℕ} (gain : countGe w.a' U+countGe w.b' V+
      (w.w_star-(w.K_star.card+noTrigBCap w.b_star U V)/(V+1)+A) ≤ w.w_star+1+tauAB c.H (U-1) (V-1)) :
      layerW c.F s+(p+A) ≤ c.Δ+tauAB c.H (U-1) (V-1) := by
    have hdiff : p ≤ w.w_star-(w.K_star.card+noTrigBCap w.b_star U V)/(V+1) := Nat.sub_le_sub_left cap _
    linarith only [gain,Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ (countGe w.b' V))),dom,hdiff]
  by_cases hb : 3*w.b_star ≤ w.w_star
  · refine ⟨_,?_,donor (fitBdry_open_wide_gain top w (le_trans (by decide) hU) hV hit hx)⟩
    linarith only [hb,hq,hc,q2,fitBdry_budget_other_gain top w,Nat.zero_le w.w_star]
  · have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
    have hbc := top.hbdry3 w.K_star w.hK
    change 3*w.b_star ≤ c.D-1 at hbc
    have empty : c.Ks.toFinset.erase w.K_star \ w.Ks₁=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro K hK
      have dim := fitBdry_budget_blue_dimension top w hsl hj o.hnotZO (fitBdry_open_mixed_anchor_eq w o.hu1).le hK
      linarith only [dim,hbc,Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),Nat.lt_of_not_ge hb,
        Nat.zero_le (w.w_star+1-w.a'.length),Nat.zero_le w.w_star]
    refine ⟨_,?_,donor (A := strong w) (fitBdry_open_wide_gain_at top w (L := 3) (by decide) hU hV (.inr empty) hit hx)⟩
    linarith only [hq,hc,q2,strong_gain top w,Nat.zero_le w.b_star,Nat.zero_le w.w_star]
theorem fitBdry_open_wide_later_close {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (h3 : IsZOCovered c 3) {s g U V : ℕ}
    (hs4 : 4 ≤ s) (hsD : s ≤ c.D) (hsn : ¬IsZOCovered c s) (hmid : ∀ h ∈ Icc 4 (s-1), IsZOCovered c h)
    (hsg : s<g) (hgD : g ≤ c.D) (hU : 3 ≤ U) (hV : 2 ≤ V) (huv : U+V=g+1)
    (size : w.w_star+2 ≤ countGe w.a' U+countGe w.b' V)
    (dom : layerW c.F g+w.w_star ≤ c.Δ+(countGe w.a' U+countGe w.b' V-1))
    (htr : gap2Q w.w_star w.b_star V < countGe w.b' V) : c.Goal := by
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hx : 1 ≤ countGe w.a' U := by linarith only [size,(countGe_antitone_nat w.b' hV).trans hw]
  have hgt : g ∈ Icc (s+1) c.D := mem_Icc.mpr ⟨hsg,hgD⟩
  have hab : (U-1)+(V-1)=g-1 := by omega
  let pure := layerW c.F s+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' s-1)
  have mix (hm : ¬pure) := mixed_width top w hno (mem_Icc.mpr ⟨le_trans (by decide) hs4,hsD⟩) hsn hw hm
  have third (hm : ¬pure) := mixed_third top w o big hs4 (mix hm)
  have hcost : 2*(layerW c.F s+∑ h ∈ Icc (s+1) c.D, fitBdryMultiTailCost w h)+4 ≤ 2*c.Δ+w.w_star := by
    by_cases hp : pure
    · exact pure_half top w o hs4 hsn hp
    · have hn : c.Δ < layerW c.F s := Nat.lt_of_not_ge (fun he => hsn ⟨0,s-1,Nat.zero_add _,Or.inl rfl,he.trans (Nat.le_add_right ..)⟩)
      linarith only [(third hp).1,hn,Nat.zero_le (∑ h ∈ Icc (s+1) c.D, fitBdryMultiTailCost w h)]
  have ht3 := fitBdry_open_multi_three_cost w top o hno
  have cz : fitBdryMultiTailCost w 3=0 := by
    unfold fitBdryMultiTailCost
    exact if_neg (fun h => h.2.1 h3)
  rw [cz,Nat.add_zero] at ht3
  have ht2 := fitBdry_open_multi_two_bound (fitBdry_y2_gt_q2_ZO2 top w hno hit)
  let q := gap2Q w.w_star w.b_star V
  let p := w.w_star-q
  have q2 := gap2Q_mul_le w.w_star w.b_star 2
  have qw : q ≤ w.w_star := by
    dsimp only [q]; linarith only [gap2Q_anti w.w_star w.b_star hV,q2,fitBdry_bstar_lt_wstar top w]
  have qp : p+q=w.w_star := Nat.sub_add_cancel qw
  have cap : (w.K_star.card+noTrigBCap w.b_star U V)/(V+1) ≤ q := by
    change _ ≤ (2*w.w_star+1+w.b_star)/(V+1)
    rw [w.hK_card]
    apply Nat.div_le_div_right
    apply Nat.add_le_add_left
    unfold noTrigBCap
    split_ifs <;> omega
  have inside := Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ (countGe w.b' V)))
  have donor {O : ℕ} (gain : countGe w.a' U+countGe w.b' V+
      (w.w_star-(w.K_star.card+noTrigBCap w.b_star U V)/(V+1)+O) ≤ w.w_star+1+tauAB c.H (U-1) (V-1)) :
      layerW c.F g+(p+O) ≤ c.Δ+tauAB c.H (U-1) (V-1) := by
    have hdiff : p ≤ w.w_star-(w.K_star.card+noTrigBCap w.b_star U V)/(V+1) := Nat.sub_le_sub_left cap _
    linarith only [gain,inside,dom,hdiff]
  have close {A O : ℕ} (ha : layerW c.F 2+A ≤ c.Δ+tauAB c.H 0 1)
      (gain : layerW c.F g+(p+O) ≤ c.Δ+tauAB c.H (U-1) (V-1))
      (pay : w.w_star ≤ 2*(A+p+O)+3) : c.Goal := by
    apply fitBdry_open_wide_skip_paid w top o hno hs4 hsD hmid hgt hab gain ha (S₃ := 0) (C₃ := 0) ht3
    linarith only [hcost,pay,c.hBonus_pos]
  have cheap := fitBdry_budget_other_gain top w
  have rich := strong_gain top w
  have hbc := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at hbc
  have hbw : 3*w.b_star+1 ≤ 2*w.w_star := by
    linarith only [hbc,Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),(c.hcomp w.K_star w.hK).hge,w.hK_card]
  by_cases hv : 3 ≤ V
  · have gain := donor (O := strong w) (fitBdry_open_wide_gain_at top w (L := 3) (by decide) hU hV (Or.inl hv) htr hx)
    have q3 : 4*q ≤ 2*w.w_star+1+w.b_star :=
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ hv)).trans (gap2Q_mul_le ..)
    exact close (A := 0) ht2 gain (by linarith only [q3,qp,rich,Nat.zero_le (strong w)])
  · have ve : V=2 := by omega
    have hsU : s ≤ U := by omega
    have hxs := hx.trans (countGe_antitone_nat w.a' hsU)
    by_cases hpure : pure
    swap
    · have gain := donor (fitBdry_open_wide_gain top w (le_trans (by decide) hU) hV htr hx)
      have hq : q=gap2Q w.w_star w.b_star 2 := congrArg (gap2Q w.w_star w.b_star) ve
      have pay {A : ℕ} (low : layerW c.F 2+A ≤ c.Δ+tauAB c.H 0 1)
          (budget : w.w_star ≤ 3*(A+p+fitBdry_budget_other_credit w)+3) : c.Goal := by
        apply fitBdry_open_wide_skip_paid w top o hno hs4 hsD hmid hgt hab gain low (S₃ := 0) (C₃ := 0) ht3
        linarith only [(third hpure).1,budget,c.hBonus_pos]
      by_cases left : layerW c.F 2+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 2-1)
      · have lo := (fitBdry_blue_trig_single_slice_ZO top w le_rfl hit left).1
        apply pay (A := p) (by simpa only [p,hq] using lo)
        linarith only [cheap,q2,qp,hq,hbw]
      · have hr := fitBdry_open_slice_le w top.hk0 (h := s) (U := s) (V := 1) (le_trans (by decide) hs4)
          (le_trans (by decide) hs4) le_rfl rfl hxs ((countGe_one_eq_length w.hb') ▸ isValidSeq_length_pos w.hb')
        rw [countGe_one_eq_length w.hb'] at hr
        have ton := Nat.sub_add_cancel (le_trans hxs (Nat.le_add_right _ w.b'.length))
        have es := (third hpure).2
        have x2 := hx.trans (countGe_antitone_nat w.a' (le_trans (by decide : 2 ≤ 3) hU))
        have lo := fitBdry_open_budget_right_surplus top w x2 o.hb_notfit left
        apply pay lo
        have ones := starPackCap_3_bound w.hb' w.K_star.card
        have yt : countGe w.b' 2 ≤ w.b'.length := List.length_filter_le ..
        have sub := Nat.sub_add_cancel yt
        have cap : w.w_star ≤ (w.w_star-starPackCap w.b' w.K_star.card)+starPackCap w.b' w.K_star.card := by omega
        have width := mix hpure
        linarith only [hr,ton,hxs,es,width,ones,sub,cap,w.hK_card,cheap,big,q2,hq,qp,hbw]
    have blue := left_two top w o big hs4 hsn hpure hxs
    have low := (fitBdry_blue_trig_single_slice_ZO top w le_rfl hit blue).1
    have hq : q=gap2Q w.w_star w.b_star 2 := congrArg (gap2Q w.w_star w.b_star) ve
    have low' : layerW c.F 2+p ≤ c.Δ+tauAB c.H 0 1 := by simpa only [p,hq] using low
    by_cases hb : 3*w.b_star ≤ w.w_star
    · have gain := donor (fitBdry_open_wide_gain top w (le_trans (by decide) hU) hV htr hx)
      exact close low' gain (by linarith only [cheap,hb,qp,hq,q2])
    · have empty : c.Ks.toFinset.erase w.K_star \ w.Ks₁=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro K hK
        have dim := fitBdry_budget_blue_dimension top w hsl hs4 hsn hpure hK
        linarith only [dim,hbc,Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),Nat.lt_of_not_ge hb,
          Nat.zero_le (w.w_star+1-w.a'.length),Nat.zero_le w.w_star]
      have gain := donor (O := strong w) (fitBdry_open_wide_gain_at top w (L := 3) (by decide) hU hV (Or.inr empty) htr hx)
      exact close low' gain (by linarith only [rich,hbw,qp,hq,q2,Nat.zero_le w.w_star])
end Erdos561
end Mod206
