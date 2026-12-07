import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M25
import Conjectures.Erdos.P561.M30
import Conjectures.Erdos.P561.M33
import Conjectures.Erdos.P561.M34
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod207
open Finset
open scoped Classical
namespace Erdos561
theorem fitBdry_open_wide_only_tail {c : CaseIICtx} (top : CaseIITopData c) {j M U V : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (h3 : IsZOCovered c 3) (hM : 3 ≤ M) (hD : M+1 ≤ c.D)
    (hn : ¬IsZOCovered c (M+1)) (hmid : ∀ h ∈ Icc 4 M, IsZOCovered c h)
    (hU : 3 ≤ U) (hV : 2 ≤ V) (hx : 1 ≤ countGe w.a' U)
    (dom : layerW c.F (M+1)+w.w_star ≤ c.Δ+(countGe w.a' U+countGe w.b' V-1))
    (bad : c.Δ+(countGe w.b' (M+1)-(w.w_star+1-w.a'.length)) < layerW c.F (M+1)) :
    c.Goal ∨ (M+1<j ∧ ∀ h ∈ Icc (M+2) c.D, ¬IsZOCovered c h →
      layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) := by
  by_cases done : c.Goal
  · exact .inl done
  right
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have ⟨hj,pack,x2,_⟩ := fitBdry_open_anchor_large top w o big
  have hj4 : 4 ≤ j := by
    by_contra! lt
    have eq : j=3 := by omega
    exact o.hnotZO (eq ▸ h3)
  have hsj : M+1<j := by
    rcases lt_trichotomy (M+1) j with lt | eq | gt
    · exact lt
    · subst j
      have hjw := fitBdry_open_mixed_anchor_eq w o.hu1
      have bound := (fitBdry_open_multi_anchor_bound w hsl hn hjw.le).1
      have hpos : c.Δ < layerW c.F (M+1) := Nat.lt_of_not_ge (fun he => hn ⟨0,_,Nat.zero_add _,Or.inl rfl,he.trans (Nat.le_add_right ..)⟩)
      have hk : w.w_star+1-w.a'.length ≤ countGe w.b' (M+1) := by linarith only [bound,hpos]
      exact False.elim (by linarith only [bound,bad,Nat.sub_add_cancel hk])
    · exact False.elim (o.hnotZO (hmid j (mem_Icc.mpr ⟨hj4,by omega⟩)))
  refine ⟨hsj,?_⟩
  intro h hh hz
  by_contra impure
  have hh2 : h ∈ Icc 2 c.D := mem_Icc.mpr ⟨le_trans (by omega : 2 ≤ M+2) (mem_Icc.mp hh).1,(mem_Icc.mp hh).2⟩
  obtain ⟨u,v,hu,hv,uv,d⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 w hno hh2 hz
  have size : w.w_star+2 ≤ countGe w.a' u+countGe w.b' v := by
    have hp : c.Δ < layerW c.F h := Nat.lt_of_not_ge (fun he => hz ⟨0,_,Nat.zero_add _,Or.inl rfl,he.trans (Nat.le_add_right ..)⟩)
    have one : 1 ≤ countGe w.a' u+countGe w.b' v := by
      by_contra z
      rw [Nat.eq_zero_of_not_pos z,Nat.zero_sub] at d
      linarith only [hp,d,Nat.zero_le w.w_star]
    linarith only [d,hp,Nat.sub_add_cancel one]
  have hulo : 2 ≤ u := by
    by_contra! small
    have eq : u=1 := by omega
    have ev : v=h := by omega
    rw [eq,ev,countGe_one_eq_length w.ha'] at d
    exact impure d
  have hhigh : 3 ≤ u := by
    by_contra! small
    have eq : u=2 := by omega
    have hvb : M+1 ≤ v := by have := (mem_Icc.mp hh).1; omega
    rw [eq] at size
    have raw : layerW c.F (M+1) ≤ c.Δ+countGe w.a' U := by
      linarith only [dom,(countGe_antitone_nat w.b' hV).trans hw,Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ (countGe w.b' V)))]
    have hsub : countGe w.b' (M+1) ≤ (countGe w.b' (M+1)-(w.w_star+1-w.a'.length))+(w.w_star+1-w.a'.length) := by omega
    have hyj := (Nat.mul_le_mul_right (countGe w.b' j) hj).trans pack
    have hanc := fitBdry_open_mixed_anchor_eq w o.hu1
    have hpos : c.Δ < layerW c.F j := Nat.lt_of_not_ge (fun he => o.hnotZO ⟨0,_,Nat.zero_add _,Or.inl rfl,he.trans (Nat.le_add_right ..)⟩)
    have hk := (fitBdry_open_multi_anchor_bound w hsl o.hnotZO hanc.le).1
    linarith only [raw,hsub,bad,size,countGe_antitone_nat w.b' hvb,hyj,x2,hk,hpos,countGe_antitone_nat w.a' (le_trans (by decide : 2 ≤ 3) hU)]
  have tr := (fitBdry_open_mixed_index top w o big hulo hv size).2
  have hitv : gap2Q w.w_star w.b_star v < countGe w.b' v := by
    rcases tr with rfl | hyp
    · exact hit
    · exact hyp.1
  exact done (fitBdry_open_wide_later_close top w o hno big hit hw h3 (by omega : 4 ≤ M+1) hD hn
    (by simpa only [Nat.add_sub_cancel] using hmid) (mem_Icc.mp hh).1 (mem_Icc.mp hh).2 hhigh hv uv size d hitv)
private lemma prefix_pay {c : CaseIICtx} {j M U V : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (top : CaseIITopData c) (hM : 3 ≤ M) (hD : M+1 ≤ c.D) (hj : M+1<j)
    (hU : 3 ≤ U) (hV : 2 ≤ V) (uv : U+V=M+2) (hx : 1 ≤ countGe w.a' U)
    (width : layerW c.F (M+1) ≤ c.Δ+countGe w.a' U)
    {P : ℕ} (credit : w.w_star ≤ 4*P+3) (win : layerW c.F (M+1)+P ≤ c.Δ+tauAB c.H (U-1) (V-1))
    (pure : ∀ h ∈ Icc (M+2) c.D, ¬IsZOCovered c h → layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1))
    (low : ∀ h ∈ Icc 1 M, layerW c.F h ≤ c.Δ+layerW (c.F_blue w.K_star) h) : c.Goal := by
  let I := Icc (M+2) c.D
  let T := I.filter (fun h => ¬IsZOCovered c h)
  let L := fun h => layerW c.F h-(c.Δ+tauAB c.H 0 (h-1))
  let E := excessSum w.a'
  let k := w.w_star+1-w.a'.length
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hk : k+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hsl)
  have he : E<k := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have hE : 2*countGe w.a' U ≤ E :=
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ U-1)).trans (mul_countGe_le_excessSum w.ha' (le_trans (by decide) hU))
  have ht (h : ℕ) (hh : h ∈ T) := (mem_filter.mp hh).2
  have sub : T ⊆ I := filter_subset ..
  have sub4 : T ⊆ Icc 4 c.D := fun h hh => mem_Icc.mpr ⟨le_trans (by omega : 4 ≤ M+2) (mem_Icc.mp (sub hh)).1,(mem_Icc.mp (sub hh)).2⟩
  have spec (h : ℕ) (hh : h ∈ T) : 1 ≤ L h ∧ E+2*L h ≤ countGe w.b' h ∧ L h ≤ countGe w.a' U := by
    have hz := ht h hh
    have hp : c.Δ+tauAB c.H 0 (h-1) < layerW c.F h := Nat.lt_of_not_ge (fun le => hz ⟨0,_,Nat.zero_add _,Or.inl rfl,le⟩)
    have eq : L h+(c.Δ+tauAB c.H 0 (h-1))=layerW c.F h := Nat.sub_add_cancel hp.le
    have hbound := fitBdry_U_bound w o.hfitA (le_trans (by decide) (mem_Icc.mp (sub4 hh)).1)
    change countGe w.b' h ≤ 2*k-E+tauAB c.H 0 (h-1) at hbound
    have h2 : E ≤ 2*k := by linarith only [he,Nat.zero_le k]
    have p := pure h (sub hh) hz
    have hsy := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' h)))
    have hm : layerW c.F h ≤ layerW c.F (M+1) := layerW_shiftFam_antitone c.hn c.hm c.hS (by omega) (le_trans (Nat.le_succ _) (mem_Icc.mp (sub hh)).1)
    refine ⟨by linarith only [eq,hp],?_,?_⟩
    · linarith only [eq,p,hsy,hbound,hk,Nat.sub_add_cancel h2,Nat.zero_le (tauAB c.H 0 (h-1))]
    · linarith only [eq,hm,width,Nat.zero_le (tauAB c.H 0 (h-1))]
  have ne : T.Nonempty := ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,w.hh_bounds.2⟩,o.hnotZO⟩⟩
  let r := T.min' ne
  have hr := T.min'_mem ne
  have yr : 4 ≤ countGe w.b' r := by linarith only [(spec r hr).1,(spec r hr).2.1,hE,hx]
  have res := Nat.mul_le_mul (by have := (mem_Icc.mp (sub hr)).1; omega : M+1 ≤ r-1) yr
  have sum4 := sum_le_sum (fun h hh => show 4*L h ≤ countGe w.b' h by linarith only [(spec h hh).2.1,(spec h hh).2.2,hE])
  rw [←Finset.mul_sum] at sum4
  have tot := fitBdry_open_budget_sum top w hsl T sub4 ne ht (fun h hh => pure h (sub hh) (ht h hh))
  change (r-1)*countGe w.b' r+_ ≤ _ at tot
  have pay : (∑ h ∈ T,L h)+M+1 ≤ P := by omega
  let a := fun h => if hz : IsZOCovered c h then hz.choose else 0
  let b := fun h => if hz : IsZOCovered c h then hz.choose_spec.choose else h-1
  have offset (h : ℕ) : a h+b h=h-1 ∧ (a h=0 ∨ b h=0 ∨ (Even (a h) ∧ Even (b h))) := by
    by_cases hz : IsZOCovered c h
    · simp only [a,b,dif_pos hz]; exact ⟨hz.choose_spec.choose_spec.1,hz.choose_spec.choose_spec.2.1⟩
    · simp only [a,b,dif_neg hz,Nat.zero_add,true_or,true_and]
  have high (h : ℕ) (hh : h ∈ I) : layerW c.F h ≤ c.Δ+tauAB c.H (a h) (b h)+(if ¬IsZOCovered c h then L h else 0) := by
    by_cases hz : IsZOCovered c h
    · simpa only [a,b,dif_pos hz,hz,not_true_eq_false,if_false,Nat.add_zero] using hz.choose_spec.choose_spec.2.2
    · simp only [a,b,dif_neg hz,hz,not_false_eq_true,if_true]
      dsimp only [L]
      omega
  have hsum := sum_le_sum high
  simp only [sum_add_distrib,sum_const,smul_eq_mul,←Finset.sum_filter] at hsum
  change (∑ h ∈ I,layerW c.F h) ≤ I.card*c.Δ+(∑ h ∈ I,tauAB c.H (a h) (b h))+(∑ h ∈ T,L h) at hsum
  obtain ⟨_,_,_,_,active,_⟩ := fitBdry_z_w_and_Fblue_active top.hk0 w o.ht_gt
  let fee := Nat.log 2 M+1+(if 3 ≤ M ∧ (U-1=1 ∨ V-1=1) then 0 else 1)
  have hfee : fee ≤ M+1 := by
    have hlog := Nat.log_lt_self 2 (by omega : M≠0)
    dsimp only [fee]; split_ifs <;> omega
  have peel := degree_peel_sum_topTau_skip_allM_exp (D := c.D) (s := c.D+1) (α₀ := U-1) (β₀ := V-1)
    (by omega : 2 ≤ M) (by omega) (by omega) (by omega) (by omega) c.hn (isValidSeq_exactRemQK _ _ _ _ active)
    (c.hS_rest w.K_star) (c.arrows_F_blue w.hK) c.hIH (c.targetLFam_F_blue_lt w.hK active) a b
    (fun h _ => offset h) (fun h hh => (offset h).1)
  have emp : Icc (c.D+1+1) c.D=∅ := Icc_eq_empty (by omega)
  rw [Nat.add_sub_cancel,emp,sum_empty,Nat.add_zero] at peel
  change (∑ h ∈ Icc 1 M,layerW (c.F_blue w.K_star) h)+tauAB c.H (U-1) (V-1)+(∑ h ∈ I,tauAB c.H (a h) (b h)) ≤ c.H.edgeSet.ncard+fee at peel
  have hlo := sum_le_sum low
  simp only [sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hlo
  have hc : M+1+I.card=c.D := by change M+1+(Icc (M+2) c.D).card=c.D; rw [Nat.card_Icc]; omega
  have hmul := congrArg (fun n => n*c.Δ) hc
  simp only [Nat.add_mul,Nat.one_mul] at hmul
  have he : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  have hneed := (Nat.le_add_right ..).trans c.hneed
  unfold CaseIICtx.Goal
  rw [sum_Icc_split_M_M1 _ (le_trans (by decide : 1 ≤ 3) hM) hD]
  change (∑ h ∈ Icc 1 M,layerW c.F h)+layerW c.F (M+1)+(∑ h ∈ I,layerW c.F h)+_ ≤ _
  linarith only [hlo,peel,hsum,pay,hfee,win,hneed,hmul,he]
theorem fitBdry_open_wide_prefix_close {c : CaseIICtx} (top : CaseIITopData c) {j M U V : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (h3 : IsZOCovered c 3) (hM : 3 ≤ M) (hD : M+1 ≤ c.D)
    (hn : ¬IsZOCovered c (M+1)) (hmid : ∀ h ∈ Icc 4 M, IsZOCovered c h)
    (hU : 3 ≤ U) (hV : 2 ≤ V) (uv : U+V=M+2) (size : w.w_star+2 ≤ countGe w.a' U+countGe w.b' V)
    (dom : layerW c.F (M+1)+w.w_star ≤ c.Δ+(countGe w.a' U+countGe w.b' V-1))
    (trig : gap2Q w.w_star w.b_star V < countGe w.b' V)
    (bad : c.Δ+(countGe w.b' (M+1)-(w.w_star+1-w.a'.length)) < layerW c.F (M+1))
    (low : ∀ h ∈ Icc 1 M, layerW c.F h ≤ c.Δ+layerW (c.F_blue w.K_star) h) : c.Goal := by
  have hx : 1 ≤ countGe w.a' U := by linarith only [size,(countGe_antitone_nat w.b' hV).trans hw]
  obtain closed | ⟨hj,tail⟩ := fitBdry_open_wide_only_tail top w o hno big hit hw h3 hM hD hn hmid hU hV hx dom bad
  · exact closed
  have raw : layerW c.F (M+1) ≤ c.Δ+countGe w.a' U := by
    linarith only [dom,(countGe_antitone_nat w.b' hV).trans hw,Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ (countGe w.b' V)))]
  obtain ⟨P,small,gain⟩ := fitBdry_open_wide_quarter top w o (by omega) hU hV hx trig dom
  exact prefix_pay w o top hM hD hj hU hV uv hx raw small gain tail low
end Erdos561
end Mod207
section Mod208
open Finset
open scoped Classical
namespace Erdos561
private lemma blue_other {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hj : 5 ≤ j) {K : Finset (Fin c.N)}
    (hK : K ∈ c.Ks.toFinset.erase w.K_star \ w.Ks₁) : 5*w.b_star ≤ w.w_star := by
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  let B := c.Ks.toFinset.erase w.K_star \ w.Ks₁
  let q := fun L : Finset (Fin c.N) => (L.card+bdryDef c.G c.D L)/(j+1)
  let Q := ∑ L ∈ B,q L
  let k := w.w_star+1-w.a'.length
  have hdom (L : Finset (Fin c.N)) (hL : L ∈ B) : q L ≤ L.card/2 :=
    (Nat.div_le_div_left (by omega : 3 ≤ j+1) (by decide)).trans
      (fitBdry_budget_q_other (List.mem_toFinset.mp (mem_of_mem_erase (mem_sdiff.mp hL).1)))
  have hQ : Q ≤ w.W₂ := Finset.sum_le_sum hdom
  have hR := Finset.sum_le_sum (s := B.erase K) (fun L hL => hdom L (mem_of_mem_erase hL))
  have hqsum := Finset.add_sum_erase B q hK
  have hwsum := Finset.add_sum_erase B (fun L => L.card/2) hK
  change q K+_=Q at hqsum
  change K.card/2+_=w.W₂ at hwsum
  have hG : K.card/2 ≤ w.W₂-Q+q K := by linarith only [hqsum,hwsum,hR,Nat.sub_add_cancel hQ]
  have cut := fitBdry_budget_blue_cutoff top w hsl (le_trans (by decide) hj) o.hnotZO (fitBdry_open_mixed_anchor_eq w o.hu1).le
  change (j+1)*(w.W₂-Q+k+1) ≤ w.w_star+1+k at cut
  have cut6 := (Nat.mul_le_mul_right _ (Nat.succ_le_succ hj)).trans cut
  have q6 := (Nat.mul_le_mul_right (q K) (Nat.succ_le_succ hj)).trans (Nat.mul_div_le (K.card+bdryDef c.G c.D K) (j+1))
  have km := List.mem_toFinset.mp (mem_of_mem_erase (mem_sdiff.mp hK).1)
  have hbc := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at hbc
  linarith only [cut6,q6,hG,c.hodd K km,(c.hcomp K km).hge,top.hbdry3 K km,hbc,
    Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),Nat.zero_le k]
private lemma charged_levels {w b q p n k f g A Y : ℕ} (hpositive : 1 ≤ n) (hb : w < 4*b)
    (hq : 3*q ≤ 2*w+1+b) (hp : p+q=w) (bound : 3*b+1 ≤ 2*w)
    (hg : b ≤ 6*g+1) (hkg : g+1 ≤ k)
    (pack : 4*Y+n*k+A ≤ w) (maximal : n*k+A ≤ n*Y)
    (red : n*(f+g)+A ≤ n*k) (excess : n*(2*f)+A ≤ n*k) : f+A ≤ p+1 := by
  have hk : 1 ≤ k := by linarith only [hkg,Nat.zero_le g]
  have hn : n ≤ 23 := by
    by_contra! large
    have ht := Nat.mul_le_mul_right k large
    linarith only [pack,ht,hg,hkg,hb,Nat.zero_le Y,Nat.zero_le A]
  interval_cases n <;> linarith only [pack,maximal,red,excess,hq,hp,bound,hg,hb,Nat.zero_le w,Nat.zero_le f,Nat.zero_le A]
private lemma skip_paid {c : CaseIICtx} {M p : ℕ} (hM : 3 ≤ M) (hD : M+1 ≤ c.D)
    (h3 : IsZOCovered c 3) (hmid : ∀ h ∈ Icc 4 M, IsZOCovered c h)
    (h2 : layerW c.F 2+p ≤ c.Δ+tauAB c.H 0 1)
    (pay : layerW c.F (M+1)+(∑ h ∈ (Icc (M+2) c.D).filter (fun h => ¬IsZOCovered c h),
      (layerW c.F h-(c.Δ+tauAB c.H 0 (h-1)))) ≤ c.Δ+p+1) : c.Goal := by
  classical
  let I := Icc (M+2) c.D
  let L := Icc 2 M
  let T := I.filter (fun h => ¬IsZOCovered c h)
  let cost := fun h => layerW c.F h-(c.Δ+tauAB c.H 0 (h-1))
  let a := fun h => if h=2 then 0 else if hz : IsZOCovered c h then hz.choose else 0
  let b := fun h => if h=2 then 1 else if hz : IsZOCovered c h then hz.choose_spec.choose else h-1
  have offset (h : ℕ) : a h+b h=h-1 ∧ (a h=0 ∨ b h=0 ∨ (Even (a h) ∧ Even (b h))) := by
    by_cases he : h=2
    · subst h; simp only [a,b,if_pos rfl,Nat.zero_add,Nat.reduceSub,true_or,true_and]
    by_cases hz : IsZOCovered c h
    · simp only [a,b,if_neg he,dif_pos hz]; exact ⟨hz.choose_spec.choose_spec.1,hz.choose_spec.choose_spec.2.1⟩
    · simp only [a,b,if_neg he,dif_neg hz,Nat.zero_add,true_or,true_and]
  have low (h : ℕ) (hh : h ∈ L) : layerW c.F h+(if h=2 then p else 0) ≤ c.Δ+tauAB c.H (a h) (b h) := by
    by_cases he : h=2
    · subst h; simp only [a,b,if_pos rfl,if_true]; exact h2
    have hz : IsZOCovered c h := by
      by_cases e : h=3
      · exact e ▸ h3
      exact hmid h (mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1; omega,(mem_Icc.mp hh).2⟩)
    simpa only [a,b,if_neg he,dif_pos hz,Nat.add_zero] using hz.choose_spec.choose_spec.2.2
  have high (h : ℕ) (hh : h ∈ I) : layerW c.F h ≤ c.Δ+tauAB c.H (a h) (b h)+(if ¬IsZOCovered c h then cost h else 0) := by
    have he : h≠2 := by have := (mem_Icc.mp hh).1; omega
    by_cases hz : IsZOCovered c h
    · rw [if_neg (not_not_intro hz),Nat.add_zero]
      simp only [a,b,if_neg he,dif_pos hz]
      exact hz.choose_spec.choose_spec.2.2
    · rw [if_pos hz]
      simp only [a,b,if_neg he,dif_neg hz,cost]
      omega
  have peel := degree_peel_sum_skip_one (M := 1) (s := M+1) le_rfl (by omega) hD c.hn c.hm c.hS'
    c.hH_arr c.hIH c.hF'_lt a b (fun h _ => offset h) (fun h _ => (offset h).1)
  simp only [Icc_self,sum_singleton,Nat.add_sub_cancel] at peel
  change layerW c.F' 1+(∑ h ∈ L,tauAB c.H (a h) (b h))+(∑ h ∈ I,tauAB c.H (a h) (b h)) ≤ c.H.edgeSet.ncard at peel
  have lo := sum_le_sum low
  have hi := sum_le_sum high
  have mem2 : 2 ∈ L := mem_Icc.mpr ⟨le_rfl,le_trans (by decide) hM⟩
  simp only [sum_add_distrib,sum_ite_eq',if_pos mem2,sum_const,smul_eq_mul] at lo
  simp only [sum_add_distrib,sum_const,smul_eq_mul,←Finset.sum_filter] at hi
  change (∑ h ∈ I,layerW c.F h) ≤ I.card*c.Δ+(∑ h ∈ I,tauAB c.H (a h) (b h))+(∑ h ∈ T,cost h) at hi
  have hc : 1+L.card+1+I.card=c.D := by
    change 1+(Icc 2 M).card+1+(Icc (M+2) c.D).card=c.D
    rw [Nat.card_Icc,Nat.card_Icc]; omega
  have hm := congrArg (fun n => n*c.Δ) hc
  simp only [Nat.add_mul,Nat.one_mul] at hm
  have h1 : layerW c.F 1 ≤ c.Δ+layerW c.F' 1 := c.h1_untrapped
  have ee : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  have ne : c.need+c.Bonus=c.E_const := Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) c.hneed)
  have split := sum_Icc_split_skip (layerW c.F) (M := 1) le_rfl (by omega : 2 ≤ M+1) hD
  simp only [Icc_self,sum_singleton,Nat.add_sub_cancel] at split
  change (∑ h ∈ Icc 1 c.D,layerW c.F h)=layerW c.F 1+(∑ h ∈ L,layerW c.F h)+layerW c.F (M+1)+(∑ h ∈ I,layerW c.F h) at split
  change layerW c.F (M+1)+(∑ h ∈ T,cost h) ≤ _ at pay
  unfold CaseIICtx.Goal
  linarith only [split,peel,lo,hi,pay,hm,h1,ee,ne,c.hBonus_pos]
theorem fitBdry_open_wide_left_two_close {c : CaseIICtx} (top : CaseIITopData c) {j M U V : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (h3 : IsZOCovered c 3) (hM : 3 ≤ M) (hD : M+1 ≤ c.D)
    (hn : ¬IsZOCovered c (M+1)) (hmid : ∀ h ∈ Icc 4 M, IsZOCovered c h)
    (hU : 3 ≤ U) (hV : 2 ≤ V) (size : w.w_star+2 ≤ countGe w.a' U+countGe w.b' V)
    (dom : layerW c.F (M+1)+w.w_star ≤ c.Δ+(countGe w.a' U+countGe w.b' V-1))
    (bad : c.Δ+(countGe w.b' (M+1)-(w.w_star+1-w.a'.length)) < layerW c.F (M+1))
    (left : layerW c.F 2+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' 2-1)) : c.Goal := by
  classical
  have hx : 1 ≤ countGe w.a' U := by linarith only [size,(countGe_antitone_nat w.b' hV).trans hw]
  obtain closed | ⟨hj,pure⟩ := fitBdry_open_wide_only_tail top w o hno big hit hw h3 hM hD hn hmid hU hV hx dom bad
  · exact closed
  let I := Icc (M+2) c.D
  let T := I.filter (fun h => ¬IsZOCovered c h)
  let d := fun h => layerW c.F h-(c.Δ+tauAB c.H 0 (h-1))
  let k := w.w_star+1-w.a'.length
  let E := excessSum w.a'
  let f := countGe w.a' U
  let A := ∑ h ∈ T,d h
  let n := T.card
  let q := gap2Q w.w_star w.b_star 2
  let p := w.w_star-q
  have hq : 3*q ≤ 2*w.w_star+1+w.b_star := gap2Q_mul_le ..
  have hp : p+q=w.w_star := Nat.sub_add_cancel (by linarith only [hq,fitBdry_bstar_lt_wstar top w])
  have bc := top.hbdry3 w.K_star w.hK
  change 3*w.b_star ≤ c.D-1 at bc
  have bw : 3*w.b_star+1 ≤ 2*w.w_star := by
    linarith only [bc,Nat.sub_add_cancel (le_trans (by decide : 1 ≤ 5) c.hD5),(c.hcomp w.K_star w.hK).hge,w.hK_card]
  have raw : layerW c.F (M+1) ≤ c.Δ+f := by
    dsimp only [f]
    linarith only [dom,(countGe_antitone_nat w.b' hV).trans hw,Nat.sub_add_cancel (le_trans hx (Nat.le_add_right _ (countGe w.b' V)))]
  have hsl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card]
  have hk : k+w.a'.length=w.w_star+1 := Nat.sub_add_cancel (Nat.le_succ_of_le hsl)
  have he : E<k := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have hE : 2*f ≤ E :=
    (Nat.mul_le_mul_right _ (by omega : 2 ≤ U-1)).trans (mul_countGe_le_excessSum w.ha' (le_trans (by decide) hU))
  have sub : T ⊆ I := filter_subset ..
  have sub4 : T ⊆ Icc 4 c.D := fun h hh => mem_Icc.mpr ⟨le_trans (by omega : 4 ≤ M+2) (mem_Icc.mp (sub hh)).1,(mem_Icc.mp (sub hh)).2⟩
  have hnt (h : ℕ) (hh : h ∈ T) := (mem_filter.mp hh).2
  have eq (h : ℕ) (hh : h ∈ T) : d h+(c.Δ+tauAB c.H 0 (h-1))=layerW c.F h :=
    Nat.sub_add_cancel (le_of_lt (Nat.lt_of_not_ge (fun le => hnt h hh ⟨0,_,Nat.zero_add _,Or.inl rfl,le⟩)))
  have positive (h : ℕ) (hh : h ∈ T) : 1 ≤ d h := by
    have hp : c.Δ+tauAB c.H 0 (h-1) < layerW c.F h := Nat.lt_of_not_ge (fun le => hnt h hh ⟨0,_,Nat.zero_add _,Or.inl rfl,le⟩)
    linarith only [eq h hh,hp]
  have drain (h : ℕ) (hh : h ∈ T) : k+d h+tauAB c.H 0 (h-1) ≤ countGe w.b' h := by
    have hsy := Nat.sub_add_cancel (le_trans (isValidSeq_length_pos w.ha') (Nat.le_add_right w.a'.length (countGe w.b' h)))
    linarith only [eq h hh,pure h (sub hh) (hnt h hh),hsy,hk]
  have bounded (h : ℕ) (hh : h ∈ T) : 2*f+d h ≤ k ∧ d h ≤ f := by
    have ht := fitBdry_U_bound w o.hfitA (le_trans (by decide) (mem_Icc.mp (sub4 hh)).1)
    change countGe w.b' h ≤ 2*k-E+_ at ht
    have he2 : E ≤ 2*k := by linarith only [he,Nat.zero_le k]
    have hm : layerW c.F h ≤ layerW c.F (M+1) := layerW_shiftFam_antitone c.hn c.hm c.hS (by omega) (le_trans (Nat.le_succ _) (mem_Icc.mp (sub hh)).1)
    constructor
    · linarith only [hE,ht,drain h hh,Nat.sub_add_cancel he2]
    · linarith only [eq h hh,hm,raw,Nat.zero_le (tauAB c.H 0 (h-1))]
  have ne : T.Nonempty := ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,w.hh_bounds.2⟩,o.hnotZO⟩⟩
  let r := T.min' ne
  let Y := countGe w.b' r
  have hr := T.min'_mem ne
  have leY (h : ℕ) (hh : h ∈ T) : countGe w.b' h ≤ Y := countGe_antitone_nat _ (T.min'_le h hh)
  have htot := fitBdry_open_budget_sum top w hsl T sub4 ne hnt (fun h hh => pure h (sub hh) (hnt h hh))
  change (r-1)*Y+_ ≤ w.w_star at htot
  have hres := Nat.mul_le_mul_right Y (by have := (mem_Icc.mp (sub hr)).1; omega : 4 ≤ r-1)
  have hsum := sum_le_sum (fun h hh => show k+d h ≤ countGe w.b' h by linarith only [drain h hh,Nat.zero_le (tauAB c.H 0 (h-1))])
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at hsum
  change n*k+A ≤ _ at hsum
  have pack : 4*Y+n*k+A ≤ w.w_star := by linarith only [hres,hsum,htot]
  apply skip_paid hM hD h3 hmid (fitBdry_blue_trig_single_slice_ZO top w le_rfl hit left).1
  change layerW c.F (M+1)+A ≤ c.Δ+p+1
  by_cases small : 4*w.b_star ≤ w.w_star
  · have h4 := sum_le_sum (fun h hh => show 4*d h ≤ countGe w.b' h by
      linarith only [(bounded h hh).1,(bounded h hh).2,drain h hh,Nat.zero_le (tauAB c.H 0 (h-1))])
    rw [←Finset.mul_sum] at h4
    change 4*A ≤ _ at h4
    have hY : f ≤ Y := by linarith only [(bounded r hr).1,drain r hr,positive r hr,Nat.zero_le f,Nat.zero_le (tauAB c.H 0 (r-1))]
    linarith only [hY,h4,htot,hres,raw,hq,hp,small]
  · have hb : 1 ≤ w.b_star := by omega
    have hm : w.b_star ∈ c.Ks.map (bdryDef c.G c.D) := List.mem_map.mpr ⟨_,w.hK,rfl⟩
    have hKs := top.hb_pos_Ks2 (le_trans hb (List.le_sum_of_mem hm))
    have hcard := Finset.card_erase_add_one (List.mem_toFinset.mpr w.hK)
    rw [List.toFinset_card_of_nodup c.hnd] at hcard
    have rest : (c.Ks.toFinset.erase w.K_star).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨K,hK⟩ := rest
    have red : K ∈ w.Ks₁ := by
      by_contra h
      have blue := blue_other top w o (by omega) (mem_sdiff.mpr ⟨hK,h⟩)
      linarith only [blue,Nat.lt_of_not_ge small,Nat.zero_le w.b_star]
    let g := K.card/2-(K.card+bdryDef c.G c.D K)/3
    have hg : w.b_star ≤ 6*g+1 := fitBdry_budget_red_gain w red
    have fx : f ≤ countGe w.a' 2 := countGe_antitone_nat _ (le_trans (by decide) hU)
    have good (h : ℕ) (hh : h ∈ T) : (f+g)+d h ≤ k := by
      have ht := fitBdry_budget_red_high w hsl red (hx.trans fx) (le_trans (by decide) (mem_Icc.mp (sub4 hh)).1)
      change countGe w.b' h ≤ 2*k-(countGe w.a' 2+g)+_ at ht
      have hcut : countGe w.a' 2+g ≤ 2*k := by
        by_contra! wrong
        rw [Nat.sub_eq_zero_of_le wrong.le,Nat.zero_add] at ht
        linarith only [ht,drain h hh,positive h hh,Nat.zero_le k]
      linarith only [ht,drain h hh,fx,Nat.sub_add_cancel hcut]
    have sr := sum_le_sum good
    have se := sum_le_sum (fun h hh => (bounded h hh).1)
    have max := sum_le_sum leY
    simp only [sum_add_distrib,sum_const,smul_eq_mul] at sr se max
    have gk : g+1 ≤ k := by linarith only [good r hr,positive r hr,Nat.zero_le f]
    have result := charged_levels (n := n) (A := A) (Y := Y) (Finset.card_pos.mpr ne) (Nat.lt_of_not_ge small)
      hq hp bw hg gk pack (hsum.trans max) (by simpa only [Nat.mul_add] using sr) se
    linarith only [result,raw]
end Erdos561
end Mod208
section Mod209
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma noTrig_s1_4_untrapped_bpos_rem_arith {w b bR bB E₁ E₂ G₁ : ℕ}
    (_hb1 : 1 ≤ b) (hb_lt : 3 * b < 2 * w) (hbRB : bR + bB ≤ b)
    (hG₁ : b ≤ 6 * G₁ + 1)
    (hE₁_hi : 12 * (w + 1 + E₁) ≤ 7 * (2 * w + 1 + b))
    (hE₂_hi : E₂ + (w - (2 * w + 1 + b) / 3) ≤ E₁)
    (hf : PairFail23 w b bR bB E₁ G₁ (E₂ - 1)) : False := by
  have hdiv := Nat.mul_div_le (2 * w + 1 + b) 3
  have hq3_le : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := hdiv
  have hq3_ge : 2 * w + 1 + b ≤ 3 * ((2 * w + 1 + b) / 3) + 2 := by omega
  rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
theorem noTrig_close_s1_4_untrapped_s2_eq5 (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hlow : ∀ h ∈ Finset.Icc 1 3, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (w₁ : TrappedWitness ctx 4) (hNT₁ : IsNoTrigBounded w₁) (hb_pos : 1 ≤ w₁.b_star)
    (hs5_D : 5 ≤ ctx.D) (hs5_notT : 5 ∉ ctx.T) (hs5_notZO : ¬ IsZOCovered ctx 5)
    (hzo_hi : ∀ h ∈ Finset.Icc 6 ctx.D, IsZOCovered ctx h) : ctx.Goal := by
  have hKb₁ := ctx.hK_bounds w₁.hK
  have ⟨hW1_sub, hW1_pos⟩ := w₁.hWh_sub_Δ
  have hu1_2 := hNT₁.1; have hv1_2 := hNT₁.2.1; have huv1 := w₁.huv
  have hone1 : w₁.u - 1 = 1 ∨ w₁.v - 1 = 1 := by omega
  have hbon2 : 2 ≤ ctx.Bonus := bonus_ge2_of_bdry_pos ctx htop w₁.hK hb_pos
  have hKs2 : 2 ≤ ctx.Ks.length :=
    htop.hb_pos_Ks2 (le_trans hb_pos (List.le_sum_of_mem (List.mem_map_of_mem w₁.hK)))
  obtain ⟨u₂, v₂, G₂, hu₂, hv₂, huv₂, hnotEE₂, hG₂, hobs₂⟩ :=
    untrapped_bad_multi_obstruction ctx (Finset.mem_Icc.mpr ⟨by omega, hs5_D⟩) hs5_notT hs5_notZO w₁.hK hKs2
  have hone2 : u₂ - 1 = 1 ∨ v₂ - 1 = 1 := by
    by_cases h3 : u₂ = 3
    · exfalso; have : v₂ = 3 := by omega
      exact hnotEE₂ ⟨by rw [h3]; decide, by rw [this]; decide⟩
    · omega
  have hS₂_surp : layerW ctx.F 5 + (w₁.w_star + G₂ - (2 * w₁.w_star + 1 + w₁.b_star) / 3) ≤
      ctx.Δ + tauAB ctx.H (u₂ - 1) (v₂ - 1) := by
    have hw_eq : w₁.K_star.card / 2 = w₁.w_star := rfl
    have hb_eq : bdryDef ctx.G ctx.D w₁.K_star = w₁.b_star := rfl
    rw [hw_eq, hb_eq] at hobs₂
    have hq_u : gap2Q w₁.w_star w₁.b_star u₂ ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by
      unfold gap2Q; exact Nat.div_le_div_left (by omega) (by omega)
    have hq_v : gap2Q w₁.w_star w₁.b_star v₂ ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by
      unfold gap2Q; exact Nat.div_le_div_left (by omega) (by omega)
    have hWs5_le : layerW ctx.F 5 ≤ ctx.Δ + layerW ctx.F' 5 := by
      by_contra hgt; push Not at hgt
      exact hs5_notT (mem_trappedLayers_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hs5_D⟩, hgt⟩)
    by_cases h5pos : ctx.Δ < layerW ctx.F 5
    · rcases hobs₂ with h | h <;> omega
    · rcases hobs₂ with h | h <;> omega
  set E₁ := layerW ctx.F 4 - ctx.Δ
  set E₂ := layerW ctx.F 5 - ctx.Δ
  set S₂ := w₁.w_star + G₂ - (2 * w₁.w_star + 1 + w₁.b_star) / 3
  have hWs5_le : layerW ctx.F 5 ≤ ctx.Δ + layerW ctx.F' 5 := by
    by_contra hgt; push Not at hgt
    exact hs5_notT (mem_trappedLayers_iff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hs5_D⟩, hgt⟩)
  have hF'4_ge : E₂ ≤ layerW ctx.F' 4 := by
    have hanti := layerW_shiftFam_antitone (k := ctx.k) ctx.hn ctx.hm ctx.hS' (by omega : 1 ≤ 4) (by omega : 4 ≤ 5)
    change layerW ctx.F' 5 ≤ layerW ctx.F' 4 at hanti
    dsimp only [E₂]; omega
  by_cases hM4 : E₁ - E₂ + 1 ≤ S₂
  ·
    let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 6 ctx.D then (hzo_hi h hh).choose else 0
    let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 6 ctx.D then (hzo_hi h hh).choose_spec.choose else 0
    have hpeel := degree_peel_sum_topTau_zero_alpha1 (D := ctx.D) (M := 4)
      (α₀ := u₂ - 1) (β₀ := v₂ - 1) (by omega) (by omega) hone2
      ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
      (fun h hh => by
        simp only [αf, βf, dif_pos hh]
        exact ⟨(hzo_hi h hh).choose_spec.choose_spec.1, (hzo_hi h hh).choose_spec.choose_spec.2.1⟩)
    change (∑ h ∈ Finset.Icc 1 4, layerW ctx.F' h) + tauAB ctx.H (u₂ - 1) (v₂ - 1) +
      (∑ h ∈ Finset.Icc 6 ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + (if 4 = 3 then 1 else 4 / 2 + 1) at hpeel
    have hsplit : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
        (∑ h ∈ Finset.Icc 1 4, layerW ctx.F h) + layerW ctx.F 5 + ∑ h ∈ Finset.Icc 6 ctx.D, layerW ctx.F h :=
      sum_Icc_split_M_M1 (fun h => layerW ctx.F h) (M := 4) (D := ctx.D) (by omega) hs5_D
    have hIcc4 : Finset.Icc 1 4 = insert 4 (Finset.Icc 1 3) := by ext x; simp; omega
    have hsum13 : ∑ h ∈ Finset.Icc 1 3, layerW ctx.F h ≤ 3 * ctx.Δ + ∑ h ∈ Finset.Icc 1 3, layerW ctx.F' h := by
      calc ∑ h ∈ Finset.Icc 1 3, layerW ctx.F h
          ≤ ∑ h ∈ Finset.Icc 1 3, (ctx.Δ + layerW ctx.F' h) := Finset.sum_le_sum hlow
        _ = 3 * ctx.Δ + ∑ h ∈ Finset.Icc 1 3, layerW ctx.F' h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]; simp
    have hsum14 : ∑ h ∈ Finset.Icc 1 4, layerW ctx.F h ≤
        4 * ctx.Δ + (E₁ - E₂) + ∑ h ∈ Finset.Icc 1 4, layerW ctx.F' h := by
      rw [hIcc4, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      dsimp only [E₁, E₂] at *; omega
    have hsum6 : ∑ h ∈ Finset.Icc 6 ctx.D, layerW ctx.F h ≤
        (ctx.D - 5) * ctx.Δ + ∑ h ∈ Finset.Icc 6 ctx.D, tauAB ctx.H (αf h) (βf h) := by
      calc ∑ h ∈ Finset.Icc 6 ctx.D, layerW ctx.F h
          ≤ ∑ h ∈ Finset.Icc 6 ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
            Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo_hi h hh).choose_spec.choose_spec.2.2)
        _ = (ctx.D - 5) * ctx.Δ + ∑ h ∈ Finset.Icc 6 ctx.D, tauAB ctx.H (αf h) (βf h) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
            congr 1
    have hD_mul : 4 * ctx.Δ + ctx.Δ + (ctx.D - 5) * ctx.Δ = ctx.D * ctx.Δ := by
      have : 4 + 1 + (ctx.D - 5) = ctx.D := by omega
      calc 4 * ctx.Δ + ctx.Δ + (ctx.D - 5) * ctx.Δ = (4 + 1 + (ctx.D - 5)) * ctx.Δ := by ring
        _ = ctx.D * ctx.Δ := by rw [this]
    have hbon : ctx.need + ctx.Bonus = ctx.E_const := by have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
    have htot : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
    change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
    norm_num at hpeel; omega
  ·
    have hhi_zero : ∀ h ∈ Finset.Icc 6 ctx.D,
        ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + 0 ≤ ctx.Δ + tauAB ctx.H α β := fun h hh => by
      obtain ⟨α, β, hs, _, hle⟩ := hzo_hi h hh; exact ⟨α, β, hs, by simpa using hle⟩
    have hclose_skip5 : ∀ S₁ : ℕ, layerW ctx.F 4 + S₁ ≤ ctx.Δ + tauAB ctx.H (w₁.u - 1) (w₁.v - 1) →
        E₂ ≤ S₁ + 1 → ctx.Goal := fun S₁ hS₁ hle => by
      refine trig_close_topTau_skip_alpha1 ctx (M := 3) (s := 5) (α₀ := w₁.u - 1) (β₀ := w₁.v - 1)
        le_rfl (by omega) hs5_D (by omega) hone1 hlow (fun h hh => by simp at hh)
        (fun _ => 0) hhi_zero ?_
      simp only [Finset.sum_const_zero, add_zero]
      change layerW ctx.F 4 + layerW ctx.F 5 + (if 3 = 3 then 1 else 3 / 2 + 1) ≤ _
      simp only [↓reduceIte]; dsimp only [E₂] at hle; omega
    obtain ⟨bR, bB, hbRB, hRed, hBlue, _, _⟩ := witness_smart_bRB w₁ hu1_2 hv1_2
    have hb_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
    have hsum_xy : w₁.w_star + 2 ≤ w₁.x_u + w₁.y_v := by omega
    have hE2_S2 : E₂ + S₂ ≤ E₁ := by omega
    by_cases hu2eq : w₁.u = 2
    · have hv3eq : w₁.v = 3 := by omega
      have hx : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hu2eq] using hNT₁.2.2.1
      have hy : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4 := by simpa [hv3eq] using hNT₁.2.2.2
      rcases noTrig_h4_untrapped_s2_arith (w := w₁.w_star) (b := w₁.b_star) (G := G₂)
          hKb₁.2.2.1 hb_lt hG₂ hx hy hsum_xy hbRB with
        h0 | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · exact hclose_skip5 0 (by simpa using noTrig_layerW_le_add_tauAB ctx w₁.hhT w₁ hu1_2 hv1_2)
          (by change w₁.x_u + w₁.y_v - 1 - w₁.w_star ≤ S₂ + 1 at h0; omega)
      · have hd : (2 * w₁.w_star + 1 - t + (bR - t)) / (w₁.u + 1) = (2 * w₁.w_star + 1 - t + (bR - t)) / 3 := by rw [hu2eq]
        have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
        rw [hd] at hs
        exact hclose_skip5 _ hs (by change w₁.x_u + w₁.y_v - 1 - w₁.w_star ≤ _ + S₂ + 1 at ht4; omega)
      · have hd : (2 * w₁.w_star + 1 - t + (bB - t)) / (w₁.v + 1) = (2 * w₁.w_star + 1 - t + (bB - t)) / 4 := by rw [hv3eq]
        have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
        rw [hd] at hs
        exact hclose_skip5 _ hs (by change w₁.x_u + w₁.y_v - 1 - w₁.w_star ≤ _ + S₂ + 1 at ht4; omega)
    · have hu3eq : w₁.u = 3 := by omega
      have hv2eq : w₁.v = 2 := by omega
      have hy : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hv2eq] using hNT₁.2.2.2
      have hx : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4 := by simpa [hu3eq] using hNT₁.2.2.1
      rcases noTrig_h4_untrapped_s2_arith (w := w₁.w_star) (b := w₁.b_star) (G := G₂)
          hKb₁.2.2.1 hb_lt hG₂ hy hx (by omega) (by omega : bB + bR ≤ w₁.b_star) with
        h0 | ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩
      · exact hclose_skip5 0 (by simpa using noTrig_layerW_le_add_tauAB ctx w₁.hhT w₁ hu1_2 hv1_2)
          (by change w₁.y_v + w₁.x_u - 1 - w₁.w_star ≤ S₂ + 1 at h0; omega)
      · have hd : (2 * w₁.w_star + 1 - t + (bB - t)) / (w₁.v + 1) = (2 * w₁.w_star + 1 - t + (bB - t)) / 3 := by rw [hv2eq]
        have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
        rw [hd] at hs
        exact hclose_skip5 _ hs (by change w₁.y_v + w₁.x_u - 1 - w₁.w_star ≤ _ + S₂ + 1 at ht4; omega)
      · have hd : (2 * w₁.w_star + 1 - t + (bR - t)) / (w₁.u + 1) = (2 * w₁.w_star + 1 - t + (bR - t)) / 4 := by rw [hu3eq]
        have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
        rw [hd] at hs
        exact hclose_skip5 _ hs (by change w₁.y_v + w₁.x_u - 1 - w₁.w_star ≤ _ + S₂ + 1 at ht4; omega)
lemma tauAB_le_tauAB_of_add_lt {N α₁ β₁ α₂ β₂ : ℕ} {H : SimpleGraph (Fin N)}
    (hlt : α₂ + β₂ < α₁ + β₁) :
    tauAB H α₁ β₁ ≤ tauAB H α₂ β₂ := by
  obtain ⟨U, hcol, hcard⟩ := exists_min_tauAB H α₂ β₂
  rw [← hcard]
  refine tauAB_le_of_coloring (hasABColoring_of_deg_lt_add (fun v => ?_))
  obtain ⟨R, hRle, hRdeg, hBdeg⟩ := hcol
  set G' := deleteVertsEdges H U
  have hsub : G'.neighborFinset v ⊆ R.neighborFinset v ∪ (G' \ R).neighborFinset v := by
    intro w hw
    rw [Finset.mem_union, mem_neighborFinset, mem_neighborFinset]
    rw [mem_neighborFinset] at hw
    by_cases hR : R.Adj v w
    · exact Or.inl hR
    · exact Or.inr ⟨hw, hR⟩
  have hdeg : G'.degree v ≤ R.degree v + (G' \ R).degree v := by
    calc G'.degree v = (G'.neighborFinset v).card := (G'.card_neighborFinset_eq_degree v).symm
      _ ≤ (R.neighborFinset v ∪ (G' \ R).neighborFinset v).card := Finset.card_le_card hsub
      _ ≤ (R.neighborFinset v).card + ((G' \ R).neighborFinset v).card := Finset.card_union_le _ _
      _ = R.degree v + (G' \ R).degree v := by
          rw [R.card_neighborFinset_eq_degree v, (G' \ R).card_neighborFinset_eq_degree v]
  have := hRdeg v; have := hBdeg v; omega
theorem noTrig_close_s1_4_untrapped_s2_bpos_two_bad_rem (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    (hlow : ∀ h ∈ Finset.Icc 1 3, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (w₁ : TrappedWitness ctx 4) (hNT₁ : IsNoTrigBounded w₁) (hb_pos : 1 ≤ w₁.b_star)
    {s₂ : ℕ} (hs₂_lo : 5 ≤ s₂) (hs₂_D : s₂ ≤ ctx.D)
    (hzo_mid : ∀ h ∈ Finset.Icc 5 (s₂ - 1), IsZOCovered ctx h)
    (hs₂_notT : s₂ ∉ ctx.T) (hs₂_notZO : ¬ IsZOCovered ctx s₂)
    (hzo_hi : ∀ h ∈ Finset.Icc (s₂ + 1) ctx.D, IsZOCovered ctx h) : ctx.Goal := by
  by_cases hs5 : s₂ = 5
  · subst hs5
    exact noTrig_close_s1_4_untrapped_s2_eq5 ctx htop hlow w₁ hNT₁ hb_pos hs₂_D hs₂_notT hs₂_notZO hzo_hi
  have hs6 : 6 ≤ s₂ := by omega
  have hKb₁ := ctx.hK_bounds w₁.hK
  have ⟨_, hW1_pos⟩ := w₁.hWh_sub_Δ
  have hu1_2 := hNT₁.1; have hv1_2 := hNT₁.2.1; have huv1 := w₁.huv
  have hone1 : w₁.u - 1 = 1 ∨ w₁.v - 1 = 1 := by omega
  have hbon2 : 2 ≤ ctx.Bonus := bonus_ge2_of_bdry_pos ctx htop w₁.hK hb_pos
  have hKs2 : 2 ≤ ctx.Ks.length :=
    htop.hb_pos_Ks2 (le_trans hb_pos (List.le_sum_of_mem (List.mem_map_of_mem w₁.hK)))
  obtain ⟨u₂, v₂, G₂, hu₂, hv₂, huv₂, _, hG₂, hobs₂⟩ :=
    untrapped_bad_multi_obstruction ctx (Finset.mem_Icc.mpr ⟨by omega, hs₂_D⟩) hs₂_notT hs₂_notZO w₁.hK hKs2
  set E₁ := layerW ctx.F 4 - ctx.Δ
  set E₂ := layerW ctx.F s₂ - ctx.Δ
  set S₂ := w₁.w_star + G₂ - (2 * w₁.w_star + 1 + w₁.b_star) / 3
  have hS₂_surp : layerW ctx.F s₂ + S₂ ≤ ctx.Δ + tauAB ctx.H (u₂ - 1) (v₂ - 1) := by
    have hw_eq : w₁.K_star.card / 2 = w₁.w_star := rfl
    have hb_eq : bdryDef ctx.G ctx.D w₁.K_star = w₁.b_star := rfl
    rw [hw_eq, hb_eq] at hobs₂
    have hq_u : gap2Q w₁.w_star w₁.b_star u₂ ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by
      unfold gap2Q; exact Nat.div_le_div_left (by omega) (by omega)
    have hq_v : gap2Q w₁.w_star w₁.b_star v₂ ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by
      unfold gap2Q; exact Nat.div_le_div_left (by omega) (by omega)
    by_cases hs2pos : ctx.Δ < layerW ctx.F s₂
    · rcases hobs₂ with h | h <;> dsimp only [S₂] <;> omega
    · rcases hobs₂ with h | h <;> dsimp only [S₂] <;> omega
  by_cases hskip4 : E₁ ≤ S₂ + 2
  · exact trig_close_skip_M1_single_surp ctx hallNT (M := 3) (s₂ := s₂) (α₂ := u₂ - 1) (β₂ := v₂ - 1)
      (S := S₂) (by omega) (by omega) hs₂_D hlow (by omega) hS₂_surp (by change layerW ctx.F 4 ≤ _; omega)
  have hS₂_ge_wq : w₁.w_star - (2 * w₁.w_star + 1 + w₁.b_star) / 3 ≤ S₂ := by dsimp only [S₂]; omega
  have hmid_mem : s₂ - 1 ∈ Finset.Icc 5 (s₂ - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hW_mid_le : layerW ctx.F (s₂ - 1) ≤ layerW ctx.F 4 :=
    layerW_shiftFam_antitone ctx.hn ctx.hm ctx.hS (by omega) (by omega)
  by_cases hE2_small : E₂ + S₂ < E₁
  · have hE₂_hi : E₂ + (w₁.w_star - (2 * w₁.w_star + 1 + w₁.b_star) / 3) + 1 ≤ E₁ := by omega
    have hhi_zero : ∀ h ∈ Finset.Icc (s₂ + 1) ctx.D,
        ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + 0 ≤ ctx.Δ + tauAB ctx.H α β := fun h hh => by
      obtain ⟨α, β, hs, _, hle⟩ := hzo_hi h hh; exact ⟨α, β, hs, by simpa using hle⟩
    obtain ⟨G₁, bR, bB, hbRB, hG₁, _, hE₁_hi, hres₁⟩ := w4_smart_bRB_or_fail htop w₁ hNT₁ (E₂ - 1)
    rcases hres₁ with hok₁ | hf₁
    · refine trig_close_topTau_skip_alpha1 ctx (M := 3) (s := s₂) (α₀ := w₁.u - 1) (β₀ := w₁.v - 1)
        le_rfl hs₂_lo hs₂_D (by omega) hone1 hlow hzo_mid (fun _ => 0) hhi_zero ?_
      simp only [Finset.sum_const_zero, add_zero]
      change layerW ctx.F 4 + layerW ctx.F s₂ + (if 3 = 3 then 1 else 3 / 2 + 1) ≤ _
      simp only [↓reduceIte]; dsimp only [E₂] at hok₁; omega
    · have hb_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
      have hG₁_le : w₁.b_star ≤ 6 * G₁ + 1 := by
        rcases hG₁ with h0 | hle
        · omega
        · exact hle
      exact False.elim (noTrig_s1_4_untrapped_bpos_rem_arith hb_pos hb_lt hbRB hG₁_le hE₁_hi (by omega) hf₁)
  ·
    set T := E₁ - S₂
    have hT_hi : T + (w₁.w_star - (2 * w₁.w_star + 1 + w₁.b_star) / 3) ≤ E₁ := by
      dsimp only [T]; omega
    obtain ⟨G₁, bR, bB, hbRB, hG₁, _, hE₁_hi, hres₁⟩ := w4_smart_bRB_or_fail htop w₁ hNT₁ (T - 1)
    rcases hres₁ with hok₁ | hf₁
    · let αf : ℕ → ℕ := fun h =>
        if h1 : h ∈ Finset.Icc 5 (s₂ - 1) then (hzo_mid h h1).choose
        else if h2 : h ∈ Finset.Icc (s₂ + 1) ctx.D then (hzo_hi h h2).choose else 0
      let βf : ℕ → ℕ := fun h =>
        if h1 : h ∈ Finset.Icc 5 (s₂ - 1) then (hzo_mid h h1).choose_spec.choose
        else if h2 : h ∈ Finset.Icc (s₂ + 1) ctx.D then (hzo_hi h h2).choose_spec.choose else 0
      have hpeel := degree_peel_sum_topTau_skip_alpha1 (D := ctx.D) (M := 3) (s := s₂)
        (α₀ := w₁.u - 1) (β₀ := w₁.v - 1) le_rfl hs₂_lo (by omega) hone1
        ctx.hn ctx.hm ctx.hS' ctx.hH_arr ctx.hIH ctx.hF'_lt αf βf
        (fun h hh => by
          simp only [αf, βf, dif_pos hh]
          exact ⟨(hzo_mid h hh).choose_spec.choose_spec.1, (hzo_mid h hh).choose_spec.choose_spec.2.1⟩)
        (fun h hh => by
          have hnot : h ∉ Finset.Icc 5 (s₂ - 1) := by
            simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
          simp only [αf, βf, dif_neg hnot, dif_pos hh]
          exact (hzo_hi h hh).choose_spec.choose_spec.1)
      change (∑ h ∈ Finset.Icc 1 3, layerW ctx.F' h) + tauAB ctx.H (w₁.u - 1) (w₁.v - 1) +
        (∑ h ∈ Finset.Icc 5 (s₂ - 1), tauAB ctx.H (αf h) (βf h)) +
        (∑ h ∈ Finset.Icc (s₂ + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤
        ctx.H.edgeSet.ncard + 1 at hpeel
      have hmid_tau_ge : tauAB ctx.H (u₂ - 1) (v₂ - 1) ≤ tauAB ctx.H (αf (s₂ - 1)) (βf (s₂ - 1)) := by
        apply tauAB_le_tauAB_of_add_lt
        simp only [αf, βf, dif_pos hmid_mem]
        have hs := (hzo_mid (s₂ - 1) hmid_mem).choose_spec.choose_spec.1
        omega
      have hlow_sum : ∑ h ∈ Finset.Icc 1 3, layerW ctx.F h ≤
          3 * ctx.Δ + ∑ h ∈ Finset.Icc 1 3, layerW ctx.F' h := by
        calc ∑ h ∈ Finset.Icc 1 3, layerW ctx.F h
            ≤ ∑ h ∈ Finset.Icc 1 3, (ctx.Δ + layerW ctx.F' h) := Finset.sum_le_sum hlow
          _ = 3 * ctx.Δ + ∑ h ∈ Finset.Icc 1 3, layerW ctx.F' h := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      have hmid_sum : (∑ h ∈ Finset.Icc 5 (s₂ - 1), layerW ctx.F h) + (E₂ + S₂ - E₁) ≤
          (s₂ - 5) * ctx.Δ + ∑ h ∈ Finset.Icc 5 (s₂ - 1), tauAB ctx.H (αf h) (βf h) := by
        have h1 := Finset.add_sum_erase (Finset.Icc 5 (s₂ - 1)) (fun h => layerW ctx.F h) hmid_mem
        have h2 := Finset.add_sum_erase (Finset.Icc 5 (s₂ - 1)) (fun h => tauAB ctx.H (αf h) (βf h)) hmid_mem
        have hrest : ∑ h ∈ (Finset.Icc 5 (s₂ - 1)).erase (s₂ - 1), layerW ctx.F h ≤
            (s₂ - 6) * ctx.Δ + ∑ h ∈ (Finset.Icc 5 (s₂ - 1)).erase (s₂ - 1), tauAB ctx.H (αf h) (βf h) := by
          calc ∑ h ∈ (Finset.Icc 5 (s₂ - 1)).erase (s₂ - 1), layerW ctx.F h
              ≤ ∑ h ∈ (Finset.Icc 5 (s₂ - 1)).erase (s₂ - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
                Finset.sum_le_sum (fun h hh => by
                  have hm := Finset.mem_of_mem_erase hh
                  simp only [αf, βf, dif_pos hm]
                  exact (hzo_mid h hm).choose_spec.choose_spec.2.2)
            _ = (s₂ - 6) * ctx.Δ + ∑ h ∈ (Finset.Icc 5 (s₂ - 1)).erase (s₂ - 1), tauAB ctx.H (αf h) (βf h) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
                    Finset.card_erase_of_mem hmid_mem, Nat.card_Icc]
                have : s₂ - 1 + 1 - 5 - 1 = s₂ - 6 := by omega
                rw [this]
        have hΔ_s : ctx.Δ + (s₂ - 6) * ctx.Δ = (s₂ - 5) * ctx.Δ := by
          have : 1 + (s₂ - 6) = s₂ - 5 := by omega
          calc ctx.Δ + (s₂ - 6) * ctx.Δ = (1 + (s₂ - 6)) * ctx.Δ := by ring
            _ = (s₂ - 5) * ctx.Δ := by rw [this]
        omega
      have hhi_sum : ∑ h ∈ Finset.Icc (s₂ + 1) ctx.D, layerW ctx.F h ≤
          (ctx.D - s₂) * ctx.Δ + ∑ h ∈ Finset.Icc (s₂ + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
        calc ∑ h ∈ Finset.Icc (s₂ + 1) ctx.D, layerW ctx.F h
            ≤ ∑ h ∈ Finset.Icc (s₂ + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
              Finset.sum_le_sum (fun h hh => by
                have hnot : h ∉ Finset.Icc 5 (s₂ - 1) := by
                  simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
                simp only [αf, βf, dif_neg hnot, dif_pos hh]
                exact (hzo_hi h hh).choose_spec.choose_spec.2.2)
          _ = (ctx.D - s₂) * ctx.Δ + ∑ h ∈ Finset.Icc (s₂ + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
              have : ctx.D + 1 - (s₂ + 1) = ctx.D - s₂ := by omega
              rw [this]
      have hsplit := sum_Icc_split_skip (fun h => layerW ctx.F h) (M := 4) (s := s₂) (by omega) (by omega) hs₂_D
      change ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
        (∑ h ∈ Finset.Icc 1 4, layerW ctx.F h) + (∑ h ∈ Finset.Icc 5 (s₂ - 1), layerW ctx.F h) +
        layerW ctx.F s₂ + ∑ h ∈ Finset.Icc (s₂ + 1) ctx.D, layerW ctx.F h at hsplit
      have hIcc4 : ∑ h ∈ Finset.Icc 1 4, layerW ctx.F h =
          (∑ h ∈ Finset.Icc 1 3, layerW ctx.F h) + layerW ctx.F 4 := by
        have h1 : Finset.Icc 1 4 = insert 4 (Finset.Icc 1 3) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, Finset.sum_insert (by simp), add_comm]
      have hD_mul : 3 * ctx.Δ + ctx.Δ + (s₂ - 5) * ctx.Δ + ctx.Δ + (ctx.D - s₂) * ctx.Δ = ctx.D * ctx.Δ := by
        have : 3 + 1 + (s₂ - 5) + 1 + (ctx.D - s₂) = ctx.D := by omega
        calc 3 * ctx.Δ + ctx.Δ + (s₂ - 5) * ctx.Δ + ctx.Δ + (ctx.D - s₂) * ctx.Δ
            = (3 + 1 + (s₂ - 5) + 1 + (ctx.D - s₂)) * ctx.Δ := by ring
          _ = ctx.D * ctx.Δ := by rw [this]
      have he_tot : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
      have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
        have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
      change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
      have hs2_le : layerW ctx.F s₂ ≤ ctx.Δ + E₂ := by dsimp only [E₂]; omega
      have hT_add : E₂ + 1 ≤ (T - 1) + (E₂ + S₂ - E₁) + ctx.Bonus := by
        dsimp only [T]; omega
      linarith
    · have hb_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
      have hG₁_le : w₁.b_star ≤ 6 * G₁ + 1 := by
        rcases hG₁ with h0 | hle
        · omega
        · exact hle
      exact False.elim (noTrig_s1_4_untrapped_bpos_rem_arith hb_pos hb_lt hbRB hG₁_le hE₁_hi hT_hi hf₁)
end Erdos561
end Mod209
section Mod210
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
set_option maxHeartbeats 600000 in
private lemma noTrig_s1_3_s2_5_yle_q4 {w₁ b₁ x₂ y₂ y₄ G_R G_B : ℕ}
    (hw₁ : 3 ≤ w₁) (hb₁ : 3 * b₁ < 2 * w₁)
    (hx₂ : x₂ ≤ (2 * w₁ + 1 + b₁) / 3) (hy₂ : y₂ ≤ (2 * w₁ + 1 + b₁) / 3)
    (hy₄_le_q : y₄ ≤ (2 * w₁ + 1 + b₁) / 5) (hy₄_le : y₄ ≤ y₂)
    (hs₃ : w₁ + 2 ≤ x₂ + y₂) (hs₅ : w₁ + 2 ≤ x₂ + y₄)
    (hG : b₁ = 0 ∨ b₁ ≤ 6 * (G_R + G_B) + 1) :
    (∃ t, t ≤ 2 * w₁ + 1 ∧ t < y₂ + G_B ∧
      (2 * w₁ + 1 - t + (b₁ / 2 - t)) / 3 < x₂ + G_R ∧
      x₂ + y₄ - 1 - w₁ ≤ w₁ + G_R + G_B - (2 * w₁ + 1 - t + (b₁ / 2 - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w₁ + 1 ∧ t < x₂ + G_R ∧
      2 * w₁ + 1 - t + (b₁ / 2 - t) + 2 * (y₂ - y₄) < 5 * (y₂ + G_B) ∧
      x₂ + y₄ - 1 - w₁ ≤ w₁ + G_R + G_B - (2 * w₁ + 1 - t + (b₁ / 2 - t) + 2 * (y₂ - y₄)) / 5 - t) := by
  have hx23 : 3 * x₂ ≤ 2 * w₁ + 1 + b₁ := le_trans (Nat.mul_le_mul_left 3 hx₂) (Nat.mul_div_le _ 3)
  have hy23 : 3 * y₂ ≤ 2 * w₁ + 1 + b₁ := le_trans (Nat.mul_le_mul_left 3 hy₂) (Nat.mul_div_le _ 3)
  have hy45 : 5 * y₄ ≤ 2 * w₁ + 1 + b₁ := le_trans (Nat.mul_le_mul_left 5 hy₄_le_q) (Nat.mul_div_le _ 5)
  have hE₅_eq : (x₂ + y₄ - 1 - w₁) + w₁ + 1 = x₂ + y₄ := by omega
  have hdy : (y₂ - y₄) + y₄ = y₂ := by omega
  have hbh1 : 2 * (b₁ / 2) ≤ b₁ := by omega
  have hbh2 : b₁ ≤ 2 * (b₁ / 2) + 1 := by omega
  generalize x₂ + y₄ - 1 - w₁ = E₅ at hE₅_eq ⊢
  generalize y₂ - y₄ = d_y at hdy ⊢
  generalize b₁ / 2 = bh at hbh1 hbh2 ⊢
  clear hx₂ hy₂ hy₄_le_q
  by_cases hB :
      (2 * w₁ + 1 < bh + (3 * y₂ + 2 * y₄ + 5 * G_B) → 3 * y₂ + 2 * y₄ + 5 * G_B ≤ 2 * w₁ + 1 + bh →
        2 * E₅ + bh + 1 + 2 * y₂ ≤ 3 * y₂ + 2 * y₄ + 5 * G_B + 2 * G_R) ∧
      (bh + (3 * y₂ + 2 * y₄ + 5 * G_B) ≤ 2 * w₁ + 1 →
        E₅ + w₁ + 1 + y₂ ≤ 3 * y₂ + 2 * y₄ + 5 * G_B + G_R)
  · right
    have h0B : E₅ + (2 * w₁ + 1 + bh + 2 * d_y) / 5 ≤ w₁ + G_B + G_R := by
      have h5 := Nat.mul_div_le (2 * w₁ + 1 + bh + 2 * d_y) 5
      rcases hG with rfl | hG1 <;> linarith
    have hres := smart_two_tier_target (w := w₁) (B := bh) (d := 5) (z := y₂) (opp := x₂)
      (G_s := G_B) (G_o := G_R) (c_diff := 2 * d_y) (S := 3 * y₂ + 2 * y₄ + 5 * G_B) (tgt := E₅)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun _ => h0B)
      (fun h1 h2 => ⟨hB.1 h1 h2, by have := hB.1 h1 h2; linarith⟩)
      (fun h2 => ⟨hB.2 h2, by have := hB.2 h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    exact ⟨t, h1, h2, h3, by rw [add_right_comm w₁ G_R G_B]; exact h4⟩
  · left
    have hfB : (2 * w₁ + 1 < bh + (3 * y₂ + 2 * y₄ + 5 * G_B) ∧
          3 * y₂ + 2 * y₄ + 5 * G_B ≤ 2 * w₁ + 1 + bh ∧
          3 * y₂ + 2 * y₄ + 5 * G_B + 2 * G_R < 2 * E₅ + bh + 1 + 2 * y₂) ∨
        (bh + (3 * y₂ + 2 * y₄ + 5 * G_B) ≤ 2 * w₁ + 1 ∧
          3 * y₂ + 2 * y₄ + 5 * G_B + G_R < E₅ + w₁ + 1 + y₂) := by
      by_contra hn; push Not at hn; exact hB ⟨fun h1 h2 => hn.1 h1 h2, fun h2 => hn.2 h2⟩
    clear hB
    have h3R := Nat.mul_div_le (2 * w₁ + 1 + bh) 3
    have h0R : E₅ + (2 * w₁ + 1 + bh) / 3 ≤ w₁ + G_R + G_B := by
      rcases hfB with ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> rcases hG with rfl | hG1 <;> linarith
    have h1R : 2 * w₁ + 1 < bh + 3 * (x₂ + G_R) → 3 * (x₂ + G_R) ≤ 2 * w₁ + 1 + bh →
        2 * E₅ + bh + 1 + 2 * x₂ ≤ 3 * (x₂ + G_R) + 2 * G_B := by
      intro _ _
      rcases hfB with ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> rcases hG with rfl | hG1 <;> linarith
    have h2R : bh + 3 * (x₂ + G_R) ≤ 2 * w₁ + 1 → E₅ + w₁ + 1 + x₂ ≤ 3 * (x₂ + G_R) + G_B := by
      intro _
      rcases hfB with ⟨_, _, hf⟩ | ⟨_, hf⟩ <;> rcases hG with rfl | hG1 <;> linarith
    exact smart_div_target (w := w₁) (B := bh) (d := 3) (z := x₂) (opp := y₂)
      (G_s := G_R) (G_o := G_B) (tgt := E₅) le_rfl (by omega) (by omega) (by omega)
      (fun _ => h0R)
      (fun h1 h2 => ⟨h1R h1 h2, by have := h1R h1 h2; linarith⟩)
      (fun h2 => ⟨h2R h2, by have := h2R h2; linarith⟩)
set_option maxHeartbeats 600000 in
private lemma noTrig_s1_3_s2_5_trig_q4_sepG {w₁ b₁ x₂ y₂ y₄ w₂ b₂ G_R G_B G_t bon : ℕ}
    (hw₁ : 3 ≤ w₁) (hw₂ : 3 ≤ w₂)
    (hb₁ : 3 * b₁ < 2 * w₁) (hb₁₂ : 3 * b₁ < 2 * w₂) (hb₂₁ : 3 * b₂ < 2 * w₁) (hb₂ : 3 * b₂ < 2 * w₂)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b₁ → 2 ≤ bon)
    (hx₂ : x₂ ≤ (2 * w₁ + 1 + b₁) / 3) (hy₂ : y₂ ≤ (2 * w₁ + 1 + b₁) / 3)
    (hy₄_gt : (2 * w₁ + 1 + b₁) / 5 < y₄) (hy₄_le : y₄ ≤ y₂)
    (hs₃ : w₁ + 2 ≤ x₂ + y₂) (hs₅ : w₁ + 2 ≤ x₂ + y₄)
    (hE₅_le : x₂ + y₄ - 1 - w₁ ≤ (2 * w₂ + 1 + b₂) / 3 + (2 * w₂ + 1 + b₂) / 5 - 1 - w₂)
    (hG : (b₁ = 0 ∧ w₁ = w₂ ∧ b₂ = 0) ∨
      (b₁ ≤ 6 * (G_R + G_B) + 1 ∧ (w₁ = w₂ ∧ b₁ = b₂ ∨ w₂ - (2 * w₂ + 1 + b₂) / 3 ≤ G_R + G_B)))
    (hGt : (b₁ = 0 ∧ w₁ = w₂ ∧ b₂ = 0) ∨
      (b₁ ≤ 6 * G_t + 1 ∧ (w₁ = w₂ ∧ b₁ = b₂ ∨ w₂ - (2 * w₂ + 1 + b₂) / 3 ≤ G_t))) :
    (x₂ + y₂ - 1 - w₁ ≤ (w₁ + G_t - (2 * w₁ + 1 + b₁) / 5) + bon) ∨
    (∃ t, t ≤ 2 * w₁ + 1 ∧ t < y₂ + G_B ∧
      (2 * w₁ + 1 - t + (b₁ / 2 - t)) / 3 < x₂ + G_R ∧
      x₂ + y₄ - 1 - w₁ ≤ w₁ + G_R + G_B - (2 * w₁ + 1 - t + (b₁ / 2 - t)) / 3 - t) ∨
    (∃ t, t ≤ 2 * w₁ + 1 ∧ t < x₂ + G_R ∧
      2 * w₁ + 1 - t + (b₁ / 2 - t) + 2 * (y₂ - y₄) < 5 * (y₂ + G_B) ∧
      x₂ + y₄ - 1 - w₁ ≤ w₁ + G_R + G_B - (2 * w₁ + 1 - t + (b₁ / 2 - t) + 2 * (y₂ - y₄)) / 5 - t) := by
  have hx23 : 3 * x₂ ≤ 2 * w₁ + 1 + b₁ := le_trans (Nat.mul_le_mul_left 3 hx₂) (Nat.mul_div_le _ 3)
  have hy23 : 3 * y₂ ≤ 2 * w₁ + 1 + b₁ := le_trans (Nat.mul_le_mul_left 3 hy₂) (Nat.mul_div_le _ 3)
  have hq5_1 := Nat.mul_div_le (2 * w₁ + 1 + b₁) 5
  have hq5_1u : 2 * w₁ + 1 + b₁ < 5 * y₄ := by omega
  have hq3_2 := Nat.mul_div_le (2 * w₂ + 1 + b₂) 3
  have hq5_2 := Nat.mul_div_le (2 * w₂ + 1 + b₂) 5
  have hE₃_eq : (x₂ + y₂ - 1 - w₁) + w₁ + 1 = x₂ + y₂ := by omega
  have hE₅_eq : (x₂ + y₄ - 1 - w₁) + w₁ + 1 = x₂ + y₄ := by omega
  have hdy : (y₂ - y₄) + y₄ = y₂ := by omega
  have hbh1 : 2 * (b₁ / 2) ≤ b₁ := by omega
  have hbh2 : b₁ ≤ 2 * (b₁ / 2) + 1 := by omega
  generalize x₂ + y₂ - 1 - w₁ = E₃ at hE₃_eq ⊢
  generalize x₂ + y₄ - 1 - w₁ = E₅ at hE₅_eq hE₅_le ⊢
  generalize y₂ - y₄ = d_y at hdy ⊢
  generalize b₁ / 2 = bh at hbh1 hbh2 ⊢
  clear hx₂ hy₂
  by_cases htriv : E₃ ≤ (w₁ + G_t - (2 * w₁ + 1 + b₁) / 5) + bon
  · exact Or.inl htriv
  right
  have htriv' : w₁ + G_t + bon < E₃ + (2 * w₁ + 1 + b₁) / 5 := by omega
  have hE₅_lin : 15 * E₅ + 7 ≤ w₂ + 8 * b₂ := by omega
  have hG' : (b₁ = 0 ∧ w₁ = w₂ ∧ b₂ = 0) ∨
      (b₁ ≤ 6 * (G_R + G_B) + 1 ∧ b₁ ≤ 6 * G_t + 1 ∧
        (w₁ = w₂ ∧ b₁ = b₂ ∨
          (w₂ ≤ (2 * w₂ + 1 + b₂) / 3 + G_R + G_B ∧ w₂ ≤ (2 * w₂ + 1 + b₂) / 3 + G_t))) := by
    rcases hG with h | ⟨h1, h2 | h2⟩
    · exact Or.inl h
    · rcases hGt with ht | ⟨ht1, ht2 | ht2⟩
      · exact Or.inl ht
      · exact Or.inr ⟨h1, ht1, Or.inl h2⟩
      · exact Or.inr ⟨h1, ht1, Or.inl h2⟩
    · rcases hGt with ht | ⟨ht1, ht2 | ht2⟩
      · exact Or.inl ht
      · exact Or.inr ⟨h1, ht1, Or.inl ht2⟩
      · exact Or.inr ⟨h1, ht1, Or.inr ⟨by omega, by omega⟩⟩
  clear hG hGt htriv
  by_cases hB :
      (2 * w₁ + 1 < bh + (3 * y₂ + 2 * y₄ + 5 * G_B) → 3 * y₂ + 2 * y₄ + 5 * G_B ≤ 2 * w₁ + 1 + bh →
        2 * E₅ + bh + 1 + 2 * y₂ ≤ 3 * y₂ + 2 * y₄ + 5 * G_B + 2 * G_R) ∧
      (bh + (3 * y₂ + 2 * y₄ + 5 * G_B) ≤ 2 * w₁ + 1 →
        E₅ + w₁ + 1 + y₂ ≤ 3 * y₂ + 2 * y₄ + 5 * G_B + G_R)
  · right
    have h0B : E₅ + (2 * w₁ + 1 + bh + 2 * d_y) / 5 ≤ w₁ + G_B + G_R := by
      have h5 := Nat.mul_div_le (2 * w₁ + 1 + bh + 2 * d_y) 5
      rcases hG' with ⟨rfl, rfl, rfl⟩ | ⟨hG1, hGt1, ⟨rfl, rfl⟩ | ⟨hG2, hGt2⟩⟩ <;> linarith
    have hres := smart_two_tier_target (w := w₁) (B := bh) (d := 5) (z := y₂) (opp := x₂)
      (G_s := G_B) (G_o := G_R) (c_diff := 2 * d_y) (S := 3 * y₂ + 2 * y₄ + 5 * G_B) (tgt := E₅)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun _ => h0B)
      (fun h1 h2 => ⟨hB.1 h1 h2, by have := hB.1 h1 h2; linarith⟩)
      (fun h2 => ⟨hB.2 h2, by have := hB.2 h2; linarith⟩)
    rcases hres with ⟨t, h1, h2, h3, h4⟩
    exact ⟨t, h1, h2, h3, by rw [add_right_comm w₁ G_R G_B]; exact h4⟩
  · left
    have hfB : (2 * w₁ + 1 < bh + (3 * y₂ + 2 * y₄ + 5 * G_B) ∧
          3 * y₂ + 2 * y₄ + 5 * G_B ≤ 2 * w₁ + 1 + bh ∧
          3 * y₂ + 2 * y₄ + 5 * G_B + 2 * G_R < 2 * E₅ + bh + 1 + 2 * y₂) ∨
        (bh + (3 * y₂ + 2 * y₄ + 5 * G_B) ≤ 2 * w₁ + 1 ∧
          3 * y₂ + 2 * y₄ + 5 * G_B + G_R < E₅ + w₁ + 1 + y₂) := by
      by_contra hn; push Not at hn; exact hB ⟨fun h1 h2 => hn.1 h1 h2, fun h2 => hn.2 h2⟩
    clear hB
    have h3R := Nat.mul_div_le (2 * w₁ + 1 + bh) 3
    have h0R : E₅ + (2 * w₁ + 1 + bh) / 3 ≤ w₁ + G_R + G_B := by
      rcases hfB with ⟨_, _, hf⟩ | ⟨_, hf⟩ <;>
        rcases hG' with ⟨rfl, rfl, rfl⟩ | ⟨hG1, hGt1, ⟨rfl, rfl⟩ | ⟨hG2, hGt2⟩⟩ <;> linarith
    have h1R : 2 * w₁ + 1 < bh + 3 * (x₂ + G_R) → 3 * (x₂ + G_R) ≤ 2 * w₁ + 1 + bh →
        2 * E₅ + bh + 1 + 2 * x₂ ≤ 3 * (x₂ + G_R) + 2 * G_B := by
      intro _ _
      rcases hfB with ⟨_, _, hf⟩ | ⟨_, hf⟩ <;>
        rcases hG' with ⟨rfl, rfl, rfl⟩ | ⟨hG1, hGt1, ⟨rfl, rfl⟩ | ⟨hG2, hGt2⟩⟩ <;> linarith
    have h2R : bh + 3 * (x₂ + G_R) ≤ 2 * w₁ + 1 → E₅ + w₁ + 1 + x₂ ≤ 3 * (x₂ + G_R) + G_B := by
      intro _
      rcases hfB with ⟨_, _, hf⟩ | ⟨_, hf⟩ <;>
        rcases hG' with ⟨rfl, rfl, rfl⟩ | ⟨hG1, hGt1, ⟨rfl, rfl⟩ | ⟨hG2, hGt2⟩⟩ <;> linarith
    exact smart_div_target (w := w₁) (B := bh) (d := 3) (z := x₂) (opp := y₂)
      (G_s := G_R) (G_o := G_B) (tgt := E₅) le_rfl (by omega) (by omega) (by omega)
      (fun _ => h0R)
      (fun h1 h2 => ⟨h1R h1 h2, by have := h1R h1 h2; linarith⟩)
      (fun h2 => ⟨h2R h2, by have := h2R h2; linarith⟩)
set_option maxHeartbeats 600000 in
theorem noTrig_close_s1_3_s2_ge5_u2_rem (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    (hlow : ∀ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (w₁ : TrappedWitness ctx 3) (hNT₁ : IsNoTrigBounded w₁)
    {s₂ : ℕ} (hs₂_lo : 5 ≤ s₂) (hs₂_D : s₂ ≤ ctx.D)
    (hzo_mid : ∀ h ∈ Finset.Icc 4 (s₂ - 1), IsZOCovered ctx h)
    (w₂ : TrappedWitness ctx s₂) (hNT₂ : IsNoTrigBounded w₂)
    (hu2_or_v2 : w₂.u = 2 ∨ w₂.v = 2) : ctx.Goal := by
  have hKb₁ := ctx.hK_bounds w₁.hK; have hKb₂ := ctx.hK_bounds w₂.hK
  have ⟨hW1_sub, _⟩ := w₁.hWh_sub_Δ; have ⟨hW2_sub, hW2_pos⟩ := w₂.hWh_sub_Δ
  have hu1_2 : w₁.u = 2 := by have := hNT₁.1; have := hNT₁.2.1; have := w₁.huv; omega
  have hv1_2 : w₁.v = 2 := by have := hNT₁.1; have := hNT₁.2.1; have := w₁.huv; omega
  have hbon1 := ctx.hBonus_pos
  have hbon2 : 1 ≤ w₁.b_star → 2 ≤ ctx.Bonus := fun h => bonus_ge2_of_bdry_pos ctx htop w₁.hK h
  have htau2 : ∃ α₂ β₂, α₂ + β₂ = 1 ∧ layerW ctx.F 2 ≤ ctx.Δ + tauAB ctx.H α₂ β₂ := by
    by_cases hp : 1 ≤ layerW ctx.F' 2
    · obtain ⟨α₂, β₂, hs, hle⟩ := layerW_le_tauAB_of_arrowsFam ctx.hF'_val ctx.hH_arr le_rfl hp
      exact ⟨α₂, β₂, hs, le_trans (hlow 2 (by simp)) (by omega)⟩
    · exact ⟨0, 1, rfl, le_trans (hlow 2 (by simp)) (by omega)⟩
  obtain ⟨α₂, β₂, hsum2, hW2_le⟩ := htau2
  have hhi_zero : ∀ h ∈ Finset.Icc (s₂ + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + 0 ≤ ctx.Δ + tauAB ctx.H α β := fun h hh => by
    obtain ⟨α, β, hs, hle⟩ := noTrig_any_layer_covered ctx hallNT
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
    exact ⟨α, β, hs, by simpa using hle⟩
  have hcap1 : noTrigBCap w₁.b_star w₁.u w₁.v = w₁.b_star / 2 := by
    unfold noTrigBCap; rw [if_pos (by omega)]
  have hb₁_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hb₁₂_lt : 3 * w₁.b_star < 2 * w₂.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hb₂₁_lt : 3 * w₂.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hb₂_lt : 3 * w₂.b_star < 2 * w₂.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hx1_q : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hu1_2] using hNT₁.2.2.1
  have hy1_q : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hv1_2] using hNT₁.2.2.2
  have hcross_sum := witness_cross_countGe_sum_ge htop.hk0 w₁ w₂
  obtain ⟨G_R, G_B, hG, hgap, hRed, hBlue, hRed2T, hBlue2T⟩ := witness_multi_smart_full htop w₁ hNT₁.1 hNT₁.2.1
  have hG_pair : (w₁.b_star = 0 ∧ w₁.w_star = w₂.w_star ∧ w₂.b_star = 0) ∨
      (w₁.b_star ≤ 6 * (G_R + G_B) + 1 ∧
        (w₁.w_star = w₂.w_star ∧ w₁.b_star = w₂.b_star ∨
          w₂.w_star - (2 * w₂.w_star + 1 + w₂.b_star) / 3 ≤ G_R + G_B)) := by
    by_cases hKeq : w₁.K_star = w₂.K_star
    · have hw_eq : w₁.w_star = w₂.w_star := by dsimp only [TrappedWitness.w_star]; rw [hKeq]
      have hb_eq : w₁.b_star = w₂.b_star := by dsimp only [TrappedWitness.b_star]; rw [hKeq]
      rcases hG with h0 | hle
      · exact Or.inl ⟨h0, hw_eq, by omega⟩
      · exact Or.inr ⟨hle, Or.inl ⟨hw_eq, hb_eq⟩⟩
    · have hgap2 : w₂.w_star - (2 * w₂.w_star + 1 + w₂.b_star) / 3 ≤ G_R + G_B :=
        hgap w₂.K_star w₂.hK (Ne.symm hKeq)
      have hG1 : w₁.b_star ≤ 6 * (G_R + G_B) + 1 := by
        rcases hG with h0 | hle
        · omega
        · exact hle
      exact Or.inr ⟨hG1, Or.inr hgap2⟩
  set E₂ := layerW ctx.F s₂ - ctx.Δ
  have hE₂_pos : 1 ≤ E₂ := by dsimp only [E₂]; omega
  rcases hu2_or_v2 with hu2eq | hv2eq
  ·
    have hv2_4 : 4 ≤ w₂.v := by have := w₂.huv; omega
    have hE₂_hi : E₂ ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 3 + (2 * w₂.w_star + 1 + w₂.b_star) / 5 - 1 - w₂.w_star := by
      have hx2 : w₂.x_u ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 3 := by simpa [hu2eq] using hNT₂.2.2.1
      have hy2 : w₂.y_v ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 5 :=
        le_trans hNT₂.2.2.2 (Nat.div_le_div_left (by omega) (by omega))
      dsimp only [E₂]; omega
    have hca2 : countGe w₁.a' w₂.u = w₁.x_u := by dsimp only [TrappedWitness.x_u]; rw [hu2eq, hu1_2]
    set y₄_real := countGe w₁.b' w₂.v
    have hy₄_le_y2 : y₄_real ≤ w₁.y_v := by
      dsimp only [y₄_real, TrappedWitness.y_v]; rw [hv1_2]; exact countGe_antitone_val w₁.b' (by omega)
    have hy₄_le_4 : y₄_real ≤ countGe w₁.b' 4 := countGe_antitone_val w₁.b' hv2_4
    have hE₂_le_cross : E₂ ≤ w₁.x_u + y₄_real - 1 - w₁.w_star := by
      dsimp only [E₂, y₄_real]; rw [hca2] at hcross_sum; omega
    have hx1_lt : w₁.x_u ≤ w₁.w_star := by
      have h3 := Nat.mul_div_le (2 * w₁.w_star + 1 + w₁.b_star) 3; omega
    set y₄' := E₂ + w₁.w_star + 1 - w₁.x_u
    have hy₄'_eq : w₁.x_u + y₄' - 1 - w₁.w_star = E₂ := by dsimp only [y₄']; omega
    have hy₄'_le_real : y₄' ≤ y₄_real := by dsimp only [y₄']; omega
    have hy₄'_le_y2 : y₄' ≤ w₁.y_v := le_trans hy₄'_le_real hy₄_le_y2
    have htau_eq : tauAB ctx.H (w₁.u - 1) (w₁.v - 1) = tauAB ctx.H 1 1 := by rw [hu1_2, hv1_2]
    have hclose_red : (∃ t, t ≤ 2 * w₁.w_star + 1 ∧ t < w₁.y_v + G_B ∧
        (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t)) / 3 < w₁.x_u + G_R ∧
        E₂ ≤ w₁.w_star + G_R + G_B - (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t)) / 3 - t) → ctx.Goal := by
      rintro ⟨t, ht1, ht2, ht3, ht4⟩
      have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.u + 1) =
          (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t)) / 3 := by rw [hcap1, hu1_2]
      have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd, htau_eq] at hs
      refine trig_close_M1_plus_tau11_skip ctx (s := s₂) (α₂ := α₂) (β₂ := β₂)
        (by omega) hs₂_D hsum2 (hlow 1 (by simp)) hzo_mid (fun _ => 0) hhi_zero ?_
      simp only [Finset.sum_const_zero, add_zero]; dsimp only [E₂] at ht4; omega
    have hclose_blue2T : (∃ t, t ≤ 2 * w₁.w_star + 1 ∧ t < w₁.x_u + G_R ∧
        2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t) + 2 * (w₁.y_v - y₄') < 5 * (w₁.y_v + G_B) ∧
        E₂ ≤ w₁.w_star + G_R + G_B - (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t) + 2 * (w₁.y_v - y₄')) / 5 - t) → ctx.Goal := by
      rintro ⟨t, ht1, ht2, ht3, ht4⟩
      have hcb4 : 1 ≤ countGe w₁.b' 4 := by omega
      have hdiff_le : w₁.y_v - countGe w₁.b' 4 ≤ w₁.y_v - y₄' := by omega
      have hlt : 2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t) +
          (4 - w₁.v) * (w₁.y_v - countGe w₁.b' 4) < (4 + 1) * (w₁.y_v + G_B) := by
        rw [hcap1, hv1_2]; omega
      have hs := hBlue2T t 4 (by omega) hcb4 ht1 ht2 hlt
      rw [htau_eq, hcap1, hv1_2] at hs
      have hdiv_le : (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t) + (4 - 2) * (w₁.y_v - countGe w₁.b' 4)) / (4 + 1) ≤
          (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t) + 2 * (w₁.y_v - y₄')) / 5 :=
        Nat.div_le_div_right (by omega)
      refine trig_close_M1_plus_tau11_skip ctx (s := s₂) (α₂ := α₂) (β₂ := β₂)
        (by omega) hs₂_D hsum2 (hlow 1 (by simp)) hzo_mid (fun _ => 0) hhi_zero ?_
      simp only [Finset.sum_const_zero, add_zero]; dsimp only [E₂] at ht4; omega
    by_cases hy4_gt : (2 * w₁.w_star + 1 + w₁.b_star) / 5 < y₄'
    · have hxa : 1 ≤ countGe w₁.a' w₂.u := by rw [hca2]; omega
      have hyb : (2 * w₁.w_star + 1 + w₁.b_star) / (w₂.v + 1) < countGe w₁.b' w₂.v := by
        have hdiv : (2 * w₁.w_star + 1 + w₁.b_star) / (w₂.v + 1) ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 5 :=
          Nat.div_le_div_left (by omega) (by omega)
        dsimp only [y₄_real] at hy₄'_le_real; omega
      obtain ⟨G_t, hG_t, hgap_t, hsurp_t⟩ :=
        witness_cross_trig_blue htop htop.hk0 w₁ w₂ (by omega) (by omega) ⟨rfl, rfl⟩ hxa hyb
      have hGt_pair : (w₁.b_star = 0 ∧ w₁.w_star = w₂.w_star ∧ w₂.b_star = 0) ∨
          (w₁.b_star ≤ 6 * G_t + 1 ∧
            (w₁.w_star = w₂.w_star ∧ w₁.b_star = w₂.b_star ∨
              w₂.w_star - (2 * w₂.w_star + 1 + w₂.b_star) / 3 ≤ G_t)) := by
        by_cases hKeq : w₁.K_star = w₂.K_star
        · have hw_eq : w₁.w_star = w₂.w_star := by dsimp only [TrappedWitness.w_star]; rw [hKeq]
          have hb_eq : w₁.b_star = w₂.b_star := by dsimp only [TrappedWitness.b_star]; rw [hKeq]
          rcases hG_t with h0 | hle
          · exact Or.inl ⟨h0, hw_eq, by omega⟩
          · exact Or.inr ⟨hle, Or.inl ⟨hw_eq, hb_eq⟩⟩
        · have hgap2 := hgap_t w₂.K_star w₂.hK (Ne.symm hKeq)
          rcases hG_t with h0 | hle
          · exact Or.inr ⟨by omega, Or.inr hgap2⟩
          · exact Or.inr ⟨hle, Or.inr hgap2⟩
      have hE5_le_y4' : w₁.x_u + y₄' - 1 - w₁.w_star ≤
          (2 * w₂.w_star + 1 + w₂.b_star) / 3 + (2 * w₂.w_star + 1 + w₂.b_star) / 5 - 1 - w₂.w_star := by
        rw [hy₄'_eq]; exact hE₂_hi
      rcases noTrig_s1_3_s2_5_trig_q4_sepG (w₁ := w₁.w_star) (w₂ := w₂.w_star) hKb₁.2.2.1 hKb₂.2.2.1 hb₁_lt hb₁₂_lt hb₂₁_lt hb₂_lt
        hbon1 hbon2 hx1_q hy1_q hy4_gt hy₄'_le_y2 (by omega) (by omega)
        hE5_le_y4' hG_pair hGt_pair with hskip3 | hR | hB2T
      · have hdiv : (2 * w₁.w_star + 1 + w₁.b_star) / (w₂.v + 1) ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 5 :=
          Nat.div_le_div_left (by omega) (by omega)
        have hS_le : w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / 5 ≤
            w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / (w₂.v + 1) := Nat.sub_le_sub_left hdiv _
        have hsurp_le : layerW ctx.F s₂ + (w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / 5) ≤
            ctx.Δ + tauAB ctx.H (w₂.u - 1) (w₂.v - 1) :=
          le_trans (Nat.add_le_add_left hS_le _) hsurp_t
        have hpay : layerW ctx.F 3 ≤
            ctx.Δ + (w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / 5) + ctx.Bonus := by
          rw [← hW1_sub] at hskip3
          have := Nat.sub_le_iff_le_add'.mp hskip3
          rwa [← Nat.add_assoc] at this
        exact trig_close_skip_M1_single_surp ctx hallNT (M := 2) (s₂ := s₂)
          (α₂ := w₂.u - 1) (β₂ := w₂.v - 1) (S := w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / 5)
          (by omega) (by omega) hs₂_D hlow (by have := w₂.huv; omega) hsurp_le hpay
      · rw [hy₄'_eq] at hR; exact hclose_red hR
      · rw [hy₄'_eq] at hB2T; exact hclose_blue2T hB2T
    · rcases noTrig_s1_3_s2_5_yle_q4 (w₁ := w₁.w_star) hKb₁.2.2.1 hb₁_lt hx1_q hy1_q (by omega) hy₄'_le_y2
        (by omega) (by omega) hG with hR | hB2T
      · rw [hy₄'_eq] at hR; exact hclose_red hR
      · rw [hy₄'_eq] at hB2T; exact hclose_blue2T hB2T
  ·
    have hu2_4 : 4 ≤ w₂.u := by have := w₂.huv; omega
    have hE₂_hi : E₂ ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 3 + (2 * w₂.w_star + 1 + w₂.b_star) / 5 - 1 - w₂.w_star := by
      have hy2 : w₂.y_v ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 3 := by simpa [hv2eq] using hNT₂.2.2.2
      have hx2 : w₂.x_u ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 5 :=
        le_trans hNT₂.2.2.1 (Nat.div_le_div_left (by omega) (by omega))
      dsimp only [E₂]; omega
    have hcb2 : countGe w₁.b' w₂.v = w₁.y_v := by dsimp only [TrappedWitness.y_v]; rw [hv2eq, hv1_2]
    set x₄_real := countGe w₁.a' w₂.u
    have hx₄_le_x2 : x₄_real ≤ w₁.x_u := by
      dsimp only [x₄_real, TrappedWitness.x_u]; rw [hu1_2]; exact countGe_antitone_val w₁.a' (by omega)
    have hx₄_le_4 : x₄_real ≤ countGe w₁.a' 4 := countGe_antitone_val w₁.a' hu2_4
    have hE₂_le_cross : E₂ ≤ w₁.y_v + x₄_real - 1 - w₁.w_star := by
      dsimp only [E₂, x₄_real]; rw [hcb2] at hcross_sum; omega
    have hy1_lt : w₁.y_v ≤ w₁.w_star := by
      have h3 := Nat.mul_div_le (2 * w₁.w_star + 1 + w₁.b_star) 3; omega
    set x₄' := E₂ + w₁.w_star + 1 - w₁.y_v
    have hx₄'_eq : w₁.y_v + x₄' - 1 - w₁.w_star = E₂ := by dsimp only [x₄']; omega
    have hx₄'_le_real : x₄' ≤ x₄_real := by dsimp only [x₄']; omega
    have hx₄'_le_x2 : x₄' ≤ w₁.x_u := le_trans hx₄'_le_real hx₄_le_x2
    have htau_eq : tauAB ctx.H (w₁.u - 1) (w₁.v - 1) = tauAB ctx.H 1 1 := by rw [hu1_2, hv1_2]
    have hclose_blue : (∃ t, t ≤ 2 * w₁.w_star + 1 ∧ t < w₁.x_u + G_R ∧
        (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t)) / 3 < w₁.y_v + G_B ∧
        E₂ ≤ w₁.w_star + G_B + G_R - (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t)) / 3 - t) → ctx.Goal := by
      rintro ⟨t, ht1, ht2, ht3, ht4⟩
      have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.v + 1) =
          (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t)) / 3 := by rw [hcap1, hv1_2]
      have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd, htau_eq] at hs
      refine trig_close_M1_plus_tau11_skip ctx (s := s₂) (α₂ := α₂) (β₂ := β₂)
        (by omega) hs₂_D hsum2 (hlow 1 (by simp)) hzo_mid (fun _ => 0) hhi_zero ?_
      simp only [Finset.sum_const_zero, add_zero]; dsimp only [E₂] at ht4; omega
    have hclose_red2T : (∃ t, t ≤ 2 * w₁.w_star + 1 ∧ t < w₁.y_v + G_B ∧
        2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t) + 2 * (w₁.x_u - x₄') < 5 * (w₁.x_u + G_R) ∧
        E₂ ≤ w₁.w_star + G_B + G_R - (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t) + 2 * (w₁.x_u - x₄')) / 5 - t) → ctx.Goal := by
      rintro ⟨t, ht1, ht2, ht3, ht4⟩
      have hca4 : 1 ≤ countGe w₁.a' 4 := by omega
      have hlt : 2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t) +
          (4 - w₁.u) * (w₁.x_u - countGe w₁.a' 4) < (4 + 1) * (w₁.x_u + G_R) := by
        rw [hcap1, hu1_2]; omega
      have hs := hRed2T t 4 (by omega) hca4 ht1 ht2 hlt
      rw [htau_eq, hcap1, hu1_2] at hs
      have hdiv_le : (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t) + (4 - 2) * (w₁.x_u - countGe w₁.a' 4)) / (4 + 1) ≤
          (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t) + 2 * (w₁.x_u - x₄')) / 5 :=
        Nat.div_le_div_right (by omega)
      refine trig_close_M1_plus_tau11_skip ctx (s := s₂) (α₂ := α₂) (β₂ := β₂)
        (by omega) hs₂_D hsum2 (hlow 1 (by simp)) hzo_mid (fun _ => 0) hhi_zero ?_
      simp only [Finset.sum_const_zero, add_zero]; dsimp only [E₂] at ht4; omega
    have hG_pair_sw : (w₁.b_star = 0 ∧ w₁.w_star = w₂.w_star ∧ w₂.b_star = 0) ∨
        (w₁.b_star ≤ 6 * (G_B + G_R) + 1 ∧
          (w₁.w_star = w₂.w_star ∧ w₁.b_star = w₂.b_star ∨
            w₂.w_star - (2 * w₂.w_star + 1 + w₂.b_star) / 3 ≤ G_B + G_R)) := by
      rwa [add_comm G_B G_R]
    by_cases hx4_gt : (2 * w₁.w_star + 1 + w₁.b_star) / 5 < x₄'
    · have hyb : 1 ≤ countGe w₁.b' w₂.v := by rw [hcb2]; omega
      have hxa : (2 * w₁.w_star + 1 + w₁.b_star) / (w₂.u + 1) < countGe w₁.a' w₂.u := by
        have hdiv : (2 * w₁.w_star + 1 + w₁.b_star) / (w₂.u + 1) ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 5 :=
          Nat.div_le_div_left (by omega) (by omega)
        dsimp only [x₄_real] at hx₄'_le_real; omega
      obtain ⟨G_t, hG_t, hgap_t, hsurp_t⟩ :=
        witness_cross_trig_red htop htop.hk0 w₁ w₂ (by omega) (by omega) ⟨rfl, rfl⟩ hyb hxa
      have hGt_pair : (w₁.b_star = 0 ∧ w₁.w_star = w₂.w_star ∧ w₂.b_star = 0) ∨
          (w₁.b_star ≤ 6 * G_t + 1 ∧
            (w₁.w_star = w₂.w_star ∧ w₁.b_star = w₂.b_star ∨
              w₂.w_star - (2 * w₂.w_star + 1 + w₂.b_star) / 3 ≤ G_t)) := by
        by_cases hKeq : w₁.K_star = w₂.K_star
        · have hw_eq : w₁.w_star = w₂.w_star := by dsimp only [TrappedWitness.w_star]; rw [hKeq]
          have hb_eq : w₁.b_star = w₂.b_star := by dsimp only [TrappedWitness.b_star]; rw [hKeq]
          rcases hG_t with h0 | hle
          · exact Or.inl ⟨h0, hw_eq, by omega⟩
          · exact Or.inr ⟨hle, Or.inl ⟨hw_eq, hb_eq⟩⟩
        · have hgap2 := hgap_t w₂.K_star w₂.hK (Ne.symm hKeq)
          rcases hG_t with h0 | hle
          · exact Or.inr ⟨by omega, Or.inr hgap2⟩
          · exact Or.inr ⟨hle, Or.inr hgap2⟩
      have hE5_le_x4' : w₁.y_v + x₄' - 1 - w₁.w_star ≤
          (2 * w₂.w_star + 1 + w₂.b_star) / 3 + (2 * w₂.w_star + 1 + w₂.b_star) / 5 - 1 - w₂.w_star := by
        rw [hx₄'_eq]; exact hE₂_hi
      rcases noTrig_s1_3_s2_5_trig_q4_sepG (w₁ := w₁.w_star) (w₂ := w₂.w_star) hKb₁.2.2.1 hKb₂.2.2.1 hb₁_lt hb₁₂_lt hb₂₁_lt hb₂_lt
        hbon1 hbon2 hy1_q hx1_q hx4_gt hx₄'_le_x2 (by omega) (by omega)
        hE5_le_x4' hG_pair_sw hGt_pair with hskip3 | hB | hR2T
      · have hdiv : (2 * w₁.w_star + 1 + w₁.b_star) / (w₂.u + 1) ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 5 :=
          Nat.div_le_div_left (by omega) (by omega)
        have hS_le : w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / 5 ≤
            w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / (w₂.u + 1) := Nat.sub_le_sub_left hdiv _
        have hsurp_le : layerW ctx.F s₂ + (w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / 5) ≤
            ctx.Δ + tauAB ctx.H (w₂.u - 1) (w₂.v - 1) :=
          le_trans (Nat.add_le_add_left hS_le _) hsurp_t
        have hpay : layerW ctx.F 3 ≤
            ctx.Δ + (w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / 5) + ctx.Bonus := by
          have hW1_comm : w₁.y_v + w₁.x_u - 1 - w₁.w_star = layerW ctx.F 3 - ctx.Δ := by
            rw [add_comm, ← hW1_sub]
          rw [hW1_comm] at hskip3
          have := Nat.sub_le_iff_le_add'.mp hskip3
          rwa [← Nat.add_assoc] at this
        exact trig_close_skip_M1_single_surp ctx hallNT (M := 2) (s₂ := s₂)
          (α₂ := w₂.u - 1) (β₂ := w₂.v - 1) (S := w₁.w_star + G_t - (2 * w₁.w_star + 1 + w₁.b_star) / 5)
          (by omega) (by omega) hs₂_D hlow (by have := w₂.huv; omega) hsurp_le hpay
      · rw [hx₄'_eq] at hB; exact hclose_blue hB
      · rw [hx₄'_eq] at hR2T; exact hclose_red2T hR2T
    · rcases noTrig_s1_3_s2_5_yle_q4 (w₁ := w₁.w_star) hKb₁.2.2.1 hb₁_lt hy1_q hx1_q (by omega) hx₄'_le_x2
        (by omega) (by omega) (by rwa [add_comm G_B G_R]) with hB | hR2T
      · rw [hx₄'_eq] at hB; exact hclose_blue hB
      · rw [hx₄'_eq] at hR2T; exact hclose_red2T hR2T
private lemma w4_smart_bRB_or_fail_s3 {ctx : CaseIICtx} (htop : CaseIITopData ctx)
    (w₂ : TrappedWitness ctx 4) (hNT₂ : IsNoTrigBounded w₂) (tgt : ℕ) :
    ∃ G₂ bR bB : ℕ, bR + bB ≤ w₂.b_star ∧
      (w₂.b_star = 0 ∨ w₂.b_star ≤ 6 * G₂ + 1) ∧
      (∀ K₂ ∈ ctx.Ks, K₂ ≠ w₂.K_star →
        K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G₂) ∧
      12 * (w₂.w_star + 1 + (layerW ctx.F 4 - ctx.Δ)) ≤ 7 * (2 * w₂.w_star + 1 + w₂.b_star) ∧
      (layerW ctx.F 4 + tgt ≤ ctx.Δ + tauAB ctx.H (w₂.u - 1) (w₂.v - 1) ∨
        PairFail23 w₂.w_star w₂.b_star bR bB (layerW ctx.F 4 - ctx.Δ) G₂ tgt) := by
  have hKb := ctx.hK_bounds w₂.hK
  have ⟨hW_sub, hW_pos⟩ := w₂.hWh_sub_Δ
  have hu2 := hNT₂.1; have hv2 := hNT₂.2.1; have huv := w₂.huv
  have hsum_xy : w₂.w_star + 2 ≤ w₂.x_u + w₂.y_v := by omega
  have hb_lt : 3 * w₂.b_star < 2 * w₂.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  obtain ⟨G_R, G_B, bR, bB, hbRB, hG, hgap, hRed, hBlue⟩ := witness_multi_smart_bRB_full htop w₂ hu2 hv2
  by_cases hu2eq : w₂.u = 2
  · have hv3eq : w₂.v = 3 := by omega
    have hx3 : 3 * w₂.x_u ≤ 2 * w₂.w_star + 1 + w₂.b_star := by
      have h1 : w₂.x_u ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 3 := by simpa [hu2eq] using hNT₂.2.2.1
      exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
    have hy4 : 4 * w₂.y_v ≤ 2 * w₂.w_star + 1 + w₂.b_star := by
      have h1 : w₂.y_v ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 4 := by simpa [hv3eq] using hNT₂.2.2.2
      exact le_trans (Nat.mul_le_mul_left 4 h1) (Nat.mul_div_le _ 4)
    refine ⟨G_R + G_B, bR, bB, hbRB, hG, hgap, by omega, ?_⟩
    rcases smart_pair23_or_fail (w := w₂.w_star) (b := w₂.b_star) (bR := bR) (bB := bB)
      (x := w₂.x_u) (y := w₂.y_v) (G_R := G_R) (G_B := G_B) (tgt := tgt)
      (by omega) (by omega) (by omega) (by omega) hx3 hy4 hsum_xy with
      ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hf
    · left
      have hd : (2 * w₂.w_star + 1 - t + (bR - t)) / (w₂.u + 1) = (2 * w₂.w_star + 1 - t + (bR - t)) / 3 := by rw [hu2eq]
      have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left ht4 _) hs
    · left
      have hd : (2 * w₂.w_star + 1 - t + (bB - t)) / (w₂.v + 1) = (2 * w₂.w_star + 1 - t + (bB - t)) / 4 := by rw [hv3eq]
      have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left ht4 _) hs
    · right; rwa [hW_sub]
  · have hu3eq : w₂.u = 3 := by omega
    have hv2eq : w₂.v = 2 := by omega
    have hy3 : 3 * w₂.y_v ≤ 2 * w₂.w_star + 1 + w₂.b_star := by
      have h1 : w₂.y_v ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 3 := by simpa [hv2eq] using hNT₂.2.2.2
      exact le_trans (Nat.mul_le_mul_left 3 h1) (Nat.mul_div_le _ 3)
    have hx4 : 4 * w₂.x_u ≤ 2 * w₂.w_star + 1 + w₂.b_star := by
      have h1 : w₂.x_u ≤ (2 * w₂.w_star + 1 + w₂.b_star) / 4 := by simpa [hu3eq] using hNT₂.2.2.1
      exact le_trans (Nat.mul_le_mul_left 4 h1) (Nat.mul_div_le _ 4)
    refine ⟨G_R + G_B, bB, bR, by omega, hG, hgap, by omega, ?_⟩
    rcases smart_pair23_or_fail (w := w₂.w_star) (b := w₂.b_star) (bR := bB) (bB := bR)
      (x := w₂.y_v) (y := w₂.x_u) (G_R := G_B) (G_B := G_R) (tgt := tgt)
      (by omega) (by omega) (by omega) (by omega) hy3 hx4 (by omega) with
      ⟨t, ht1, ht2, ht3, ht4⟩ | ⟨t, ht1, ht2, ht3, ht4⟩ | hf
    · left
      have hd : (2 * w₂.w_star + 1 - t + (bB - t)) / (w₂.v + 1) = (2 * w₂.w_star + 1 - t + (bB - t)) / 3 := by rw [hv2eq]
      have hs := hBlue t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by omega) _) hs
    · left
      have hd : (2 * w₂.w_star + 1 - t + (bR - t)) / (w₂.u + 1) = (2 * w₂.w_star + 1 - t + (bR - t)) / 4 := by rw [hu3eq]
      have hs := hRed t ht1 ht2 (by rw [hd]; exact ht3)
      rw [hd] at hs; exact le_trans (Nat.add_le_add_left (by omega) _) hs
    · right
      have hE : w₂.y_v + w₂.x_u - 1 - w₂.w_star = layerW ctx.F 4 - ctx.Δ := by omega
      have hGcomm : G_B + G_R = G_R + G_B := add_comm _ _
      rwa [hE, hGcomm] at hf
set_option maxHeartbeats 1200000 in
private lemma noTrig_s1_3_s2_4_sameK_arith
    {w b bR₂ bB₂ E₃ E₄ G₁ G₂ bon : ℕ}
    (hw : 3 ≤ w) (hb : 3 * b < 2 * w)
    (hE₃_pos : 1 ≤ E₃) (hE₄_pos : 1 ≤ E₄) (hE43 : E₄ ≤ E₃)
    (hE₃_hi : 3 * (w + 1 + E₃) ≤ 2 * (2 * w + 1 + b))
    (hE₄_hi : 12 * (w + 1 + E₄) ≤ 7 * (2 * w + 1 + b))
    (hbRB₂ : bR₂ + bB₂ ≤ b)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b → 2 ≤ bon)
    (hG : b = 0 ∨ (b ≤ 6 * G₁ + 1 ∧ b ≤ 6 * G₂ + 1))
    (ht1 : bon ≤ E₄) (ht2 : bon + 1 ≤ E₃)
    (hf₁ : PairFail22 w b (b / 2) E₃ G₁ (E₄ + 1 - bon))
    (h2T : 4 * (w + G₁ + 1) ≤ 4 * (E₄ + 1 - bon) + (2 * w + 1 + b / 2 + (E₃ - E₄)) ∨
      4 * (E₃ + w + 1) ≤ 2 * w + 1 + b / 2 + (E₃ - E₄) + 4 * ((2 * w + 1 + b) / 3))
    (hf₂ : PairFail23 w b bR₂ bB₂ E₄ G₂ ((E₃ - bon + 1) / 2)) : False := by
  have hbh1 : 2 * (b / 2) ≤ b := by omega
  have hbh2 : b ≤ 2 * (b / 2) + 1 := by omega
  have hq3_le : 3 * ((2 * w + 1 + b) / 3) ≤ 2 * w + 1 + b := Nat.mul_div_le _ 3
  have ht1_eq : (E₄ + 1 - bon) + bon = E₄ + 1 := by omega
  have ht2_lo : E₃ - bon ≤ 2 * ((E₃ - bon + 1) / 2) := by omega
  have ht2_hi : 2 * ((E₃ - bon + 1) / 2) ≤ E₃ - bon + 1 := by omega
  have ht2_eq : (E₃ - bon) + bon = E₃ := by omega
  have hE34_eq : (E₃ - E₄) + E₄ = E₃ := by omega
  generalize b / 2 = bh at hbh1 hbh2 hf₁ h2T
  generalize (2 * w + 1 + b) / 3 = q3 at hq3_le h2T
  generalize E₄ + 1 - bon = tgt1 at ht1_eq hf₁ h2T
  generalize (E₃ - bon + 1) / 2 = tgt2 at ht2_lo ht2_hi hf₂
  generalize E₃ - E₄ = d34 at hE34_eq h2T
  rcases hG with rfl | ⟨hG1, hG2⟩
  · rcases hf₁ with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases hf₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ |
        ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> linarith
  · by_cases hb0 : b = 0
    · subst hb0
      rcases hf₁ with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases hf₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ |
          ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> linarith
    · have hbon2' : 2 ≤ bon := hbon2 (by omega)
      rcases h2T with h2Ta | h2Tb <;>
        rcases hf₁ with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
        rcases hf₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ |
          ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> linarith
set_option maxHeartbeats 800000 in
private lemma noTrig_s1_3_s2_4_diffK_arith
    {w₁ b₁ w₂ b₂ bR₂ bB₂ E₃ E₄ G₁ G₂ bon : ℕ}
    (hw₁ : 3 ≤ w₁) (_hw₂ : 3 ≤ w₂)
    (hb₁ : 3 * b₁ < 2 * w₁) (hb₁₂ : 3 * b₁ < 2 * w₂) (hb₂₁ : 3 * b₂ < 2 * w₁) (hb₂ : 3 * b₂ < 2 * w₂)
    (_hE₃_pos : 1 ≤ E₃) (hE₄_pos : 1 ≤ E₄) (hE43 : E₄ ≤ E₃)
    (hE₃_hi : 3 * (w₁ + 1 + E₃) ≤ 2 * (2 * w₁ + 1 + b₁))
    (hE₄_hi1 : 12 * (w₁ + 1 + E₄) ≤ 7 * (2 * w₁ + 1 + b₁))
    (hE₄_hi2 : 12 * (w₂ + 1 + E₄) ≤ 7 * (2 * w₂ + 1 + b₂))
    (hbRB₂ : bR₂ + bB₂ ≤ b₂)
    (hbon1 : 1 ≤ bon) (hbon2 : 1 ≤ b₁ ∨ 1 ≤ b₂ → 2 ≤ bon)
    (hG1w : 3 * G₁ + b₂ + 1 ≥ w₂) (hG2w : 3 * G₂ + b₁ + 1 ≥ w₁)
    (hG1 : b₁ ≤ 6 * G₁ + 1) (hG2 : b₂ ≤ 6 * G₂ + 1)
    (ht1 : bon ≤ E₄) (ht2 : bon + 1 ≤ E₃)
    (hf₁ : PairFail22 w₁ b₁ (b₁ / 2) E₃ G₁ (E₄ + 1 - bon))
    (h2T : 4 * (w₁ + G₁ + 1) ≤ 4 * (E₄ + 1 - bon) + (2 * w₁ + 1 + b₁ / 2 + (E₃ - E₄)) ∨
      4 * (E₃ + w₁ + 1) ≤ 2 * w₁ + 1 + b₁ / 2 + (E₃ - E₄) + 4 * ((2 * w₁ + 1 + b₁) / 3))
    (hf₂ : PairFail23 w₂ b₂ bR₂ bB₂ E₄ G₂ ((E₃ - bon + 1) / 2)) : False := by
  have hbh1 : 2 * (b₁ / 2) ≤ b₁ := by omega
  have hbh2 : b₁ ≤ 2 * (b₁ / 2) + 1 := by omega
  have hq3_le : 3 * ((2 * w₁ + 1 + b₁) / 3) ≤ 2 * w₁ + 1 + b₁ := Nat.mul_div_le _ 3
  have ht1_eq : (E₄ + 1 - bon) + bon = E₄ + 1 := by omega
  have ht2_lo : E₃ - bon ≤ 2 * ((E₃ - bon + 1) / 2) := by omega
  have ht2_hi : 2 * ((E₃ - bon + 1) / 2) ≤ E₃ - bon + 1 := by omega
  have ht2_eq : (E₃ - bon) + bon = E₃ := by omega
  have hE34_eq : (E₃ - E₄) + E₄ = E₃ := by omega
  generalize b₁ / 2 = bh at hbh1 hbh2 hf₁ h2T
  generalize (2 * w₁ + 1 + b₁) / 3 = q3 at hq3_le h2T
  generalize E₄ + 1 - bon = tgt1 at ht1_eq hf₁ h2T
  generalize (E₃ - bon + 1) / 2 = tgt2 at ht2_lo ht2_hi hf₂
  generalize E₃ - E₄ = d34 at hE34_eq h2T
  by_cases hb0 : b₁ = 0 ∧ b₂ = 0
  · rcases hb0 with ⟨rfl, rfl⟩
    rcases hf₁ with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases hf₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ |
        ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> linarith
  · have hbon2' : 2 ≤ bon := hbon2 (by omega)
    rcases h2T with h2Ta | h2Tb <;>
      rcases hf₁ with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases hf₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ |
        ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> linarith
set_option maxHeartbeats 600000 in
theorem noTrig_close_s1_3_s2_4_no_cross_rem (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    (hlow : ∀ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (w₁ : TrappedWitness ctx 3) (hNT₁ : IsNoTrigBounded w₁)
    (w₂ : TrappedWitness ctx 4) (hNT₂ : IsNoTrigBounded w₂)
    (hnocross : (w₂.u = 2 ∧ w₂.v = 3 ∧ countGe w₁.b' 3 ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4) ∨
      (w₂.u = 3 ∧ w₂.v = 2 ∧ countGe w₁.a' 3 ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 4)) :
    ctx.Goal := by
  have hKb₁ := ctx.hK_bounds w₁.hK; have hKb₂ := ctx.hK_bounds w₂.hK
  have ⟨hW1_sub, hW1_pos⟩ := w₁.hWh_sub_Δ; have ⟨hW2_sub, hW2_pos⟩ := w₂.hWh_sub_Δ
  have hu1_2 : w₁.u = 2 := by have := hNT₁.1; have := hNT₁.2.1; have := w₁.huv; omega
  have hv1_2 : w₁.v = 2 := by have := hNT₁.1; have := hNT₁.2.1; have := w₁.huv; omega
  have hsum4 : (w₂.u - 1) + (w₂.v - 1) = 3 := by
    rcases hnocross with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
  have hE43 : layerW ctx.F 4 - ctx.Δ ≤ layerW ctx.F 3 - ctx.Δ := by
    have hW_anti : layerW ctx.F 4 ≤ layerW ctx.F 3 :=
      layerW_shiftFam_antitone ctx.hn ctx.hm ctx.hS (by omega) (by omega)
    omega
  have hbon1 := ctx.hBonus_pos
  have hbon2 : 1 ≤ w₁.b_star ∨ 1 ≤ w₂.b_star → 2 ≤ ctx.Bonus := fun h => by
    rcases h with h1 | h2
    · exact bonus_ge2_of_bdry_pos ctx htop w₁.hK h1
    · exact bonus_ge2_of_bdry_pos ctx htop w₂.hK h2
  have htau2 : ∃ α₂ β₂, α₂ + β₂ = 1 ∧ layerW ctx.F 2 ≤ ctx.Δ + tauAB ctx.H α₂ β₂ := by
    by_cases hp : 1 ≤ layerW ctx.F' 2
    · obtain ⟨α₂, β₂, hs, hle⟩ := layerW_le_tauAB_of_arrowsFam ctx.hF'_val ctx.hH_arr le_rfl hp
      exact ⟨α₂, β₂, hs, le_trans (hlow 2 (by simp)) (by omega)⟩
    · exact ⟨0, 1, rfl, le_trans (hlow 2 (by simp)) (by omega)⟩
  obtain ⟨α₂, β₂, hsum2, hW2_le⟩ := htau2
  have hhi_zero4 : ∀ h ∈ Finset.Icc 5 ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + 0 ≤ ctx.Δ + tauAB ctx.H α β := fun h hh => by
    obtain ⟨α, β, hs, hle⟩ := noTrig_any_layer_covered ctx hallNT
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
    exact ⟨α, β, hs, by simpa using hle⟩
  have hzo_mid4 : ∀ h ∈ Finset.Icc 4 (4 - 1), IsZOCovered ctx h := by
    intro h hh; simp only [Finset.mem_Icc] at hh; omega
  by_cases hE3_bon : layerW ctx.F 3 ≤ ctx.Δ + ctx.Bonus
  · refine trig_close_skip_M1_surp ctx (M := 2) (by omega) (by have := ctx.hD5; omega) hlow
      (fun _ => 0)
      (fun h hh => by
        obtain ⟨α, β, hs, hle⟩ := noTrig_any_layer_covered ctx hallNT
          (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
        exact ⟨α, β, hs, by simpa using hle⟩) ?_
    simp only [Finset.sum_const_zero, add_zero]; exact hE3_bon
  by_cases hE4_lt_bon : layerW ctx.F 4 < ctx.Δ + ctx.Bonus
  · have htau3 : layerW ctx.F 3 ≤ ctx.Δ + tauAB ctx.H 1 1 := by
      have h1 := noTrig_layerW_le_add_tauAB ctx w₁.hhT w₁ hNT₁.1 hNT₁.2.1
      rwa [hu1_2, hv1_2] at h1
    refine trig_close_M1_plus_tau11_skip ctx (s := 4) (α₂ := α₂) (β₂ := β₂)
      le_rfl (by have := ctx.hD5; omega) hsum2 (hlow 1 (by simp)) hzo_mid4 (fun _ => 0) hhi_zero4 ?_
    simp only [Finset.sum_const_zero, add_zero]; omega
  set E₃ := layerW ctx.F 3 - ctx.Δ
  set E₄ := layerW ctx.F 4 - ctx.Δ
  have ht1 : ctx.Bonus ≤ E₄ := by dsimp only [E₄]; omega
  have ht2 : ctx.Bonus + 1 ≤ E₃ := by dsimp only [E₃]; omega
  have hb₁_lt : 3 * w₁.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hb₁₂_lt : 3 * w₁.b_star < 2 * w₂.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hb₂₁_lt : 3 * w₂.b_star < 2 * w₁.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hb₂_lt : 3 * w₂.b_star < 2 * w₂.w_star := by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega
  have hcap1 : noTrigBCap w₁.b_star w₁.u w₁.v = w₁.b_star / 2 := by
    unfold noTrigBCap; rw [if_pos (by omega)]
  have hE₃_hi : 3 * (w₁.w_star + 1 + E₃) ≤ 2 * (2 * w₁.w_star + 1 + w₁.b_star) := by
    have hx : 3 * w₁.x_u ≤ 2 * w₁.w_star + 1 + w₁.b_star :=
      le_trans (Nat.mul_le_mul_left 3 (by simpa [hu1_2] using hNT₁.2.2.1)) (Nat.mul_div_le _ 3)
    have hy : 3 * w₁.y_v ≤ 2 * w₁.w_star + 1 + w₁.b_star :=
      le_trans (Nat.mul_le_mul_left 3 (by simpa [hv1_2] using hNT₁.2.2.2)) (Nat.mul_div_le _ 3)
    dsimp only [E₃]; omega
  have hE₄_hi1 : 12 * (w₁.w_star + 1 + E₄) ≤ 7 * (2 * w₁.w_star + 1 + w₁.b_star) := by
    have hcross := witness_cross_countGe_sum_ge htop.hk0 w₁ w₂
    rcases hnocross with ⟨hu2, hv3, hq3⟩ | ⟨hu3, hv2, hq3⟩
    · have hca2 : countGe w₁.a' w₂.u = w₁.x_u := by dsimp only [TrappedWitness.x_u]; rw [hu2, hu1_2]
      have hx3 : 3 * w₁.x_u ≤ 2 * w₁.w_star + 1 + w₁.b_star :=
        le_trans (Nat.mul_le_mul_left 3 (by simpa [hu1_2] using hNT₁.2.2.1)) (Nat.mul_div_le _ 3)
      have hy4 : 4 * countGe w₁.b' 3 ≤ 2 * w₁.w_star + 1 + w₁.b_star :=
        le_trans (Nat.mul_le_mul_left 4 hq3) (Nat.mul_div_le _ 4)
      rw [hca2, hv3] at hcross; dsimp only [E₄]; omega
    · have hcb2 : countGe w₁.b' w₂.v = w₁.y_v := by dsimp only [TrappedWitness.y_v]; rw [hv2, hv1_2]
      have hy3 : 3 * w₁.y_v ≤ 2 * w₁.w_star + 1 + w₁.b_star :=
        le_trans (Nat.mul_le_mul_left 3 (by simpa [hv1_2] using hNT₁.2.2.2)) (Nat.mul_div_le _ 3)
      have hx4 : 4 * countGe w₁.a' 3 ≤ 2 * w₁.w_star + 1 + w₁.b_star :=
        le_trans (Nat.mul_le_mul_left 4 hq3) (Nat.mul_div_le _ 4)
      rw [hcb2, hu3] at hcross; dsimp only [E₄]; omega
  obtain ⟨G_R₁, G_B₁, hG₁, hgap₁, hRed₁, hBlue₁, hRed2T₁, hBlue2T₁⟩ := witness_multi_smart_full htop w₁ hNT₁.1 hNT₁.2.1
  have hxu1_pos : 1 ≤ w₁.x_u := by
    have := w₁.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hyv1_pos : 1 ≤ w₁.y_v := by
    have := w₁.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
  have h2T_or_close :
      (4 * (w₁.w_star + (G_R₁ + G_B₁) + 1) ≤ 4 * (E₄ + 1 - ctx.Bonus) + (2 * w₁.w_star + 1 + w₁.b_star / 2 + (E₃ - E₄)) ∨
       4 * (E₃ + w₁.w_star + 1) ≤ 2 * w₁.w_star + 1 + w₁.b_star / 2 + (E₃ - E₄) + 4 * ((2 * w₁.w_star + 1 + w₁.b_star) / 3)) ∨
      ctx.Goal := by
    by_cases hcond :
        4 * (w₁.w_star + (G_R₁ + G_B₁) + 1) ≤ 4 * (E₄ + 1 - ctx.Bonus) + (2 * w₁.w_star + 1 + w₁.b_star / 2 + (E₃ - E₄)) ∨
        4 * (E₃ + w₁.w_star + 1) ≤ 2 * w₁.w_star + 1 + w₁.b_star / 2 + (E₃ - E₄) + 4 * ((2 * w₁.w_star + 1 + w₁.b_star) / 3)
    · exact Or.inl hcond
    · right
      push Not at hcond
      have htau_eq : tauAB ctx.H (w₁.u - 1) (w₁.v - 1) = tauAB ctx.H 1 1 := by rw [hu1_2, hv1_2]
      have hcross := witness_cross_countGe_sum_ge htop.hk0 w₁ w₂
      rcases hnocross with ⟨hu2, hv3, _⟩ | ⟨hu3, hv2, _⟩
      · have hca2 : countGe w₁.a' w₂.u = w₁.x_u := by dsimp only [TrappedWitness.x_u]; rw [hu2, hu1_2]
        rw [hca2, hv3] at hcross
        have hx1_q : w₁.x_u ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hu1_2] using hNT₁.2.2.1
        have hx1_le_w : w₁.x_u ≤ w₁.w_star := by have := Nat.mul_div_le (2 * w₁.w_star + 1 + w₁.b_star) 3; omega
        have hcb3 : 1 ≤ countGe w₁.b' 3 := by omega
        have hdiff : w₁.y_v - countGe w₁.b' 3 ≤ E₃ - E₄ := by omega
        have hlt : 2 * w₁.w_star + 1 - 0 + (noTrigBCap w₁.b_star w₁.u w₁.v - 0) +
            (3 - w₁.v) * (w₁.y_v - countGe w₁.b' 3) < (3 + 1) * (w₁.y_v + G_B₁) := by
          rw [hcap1, hv1_2]; omega
        have hs := hBlue2T₁ 0 3 (by omega) hcb3 (by omega) (by omega) hlt
        rw [htau_eq, hcap1, hv1_2] at hs
        have hdiv : (2 * w₁.w_star + 1 - 0 + (w₁.b_star / 2 - 0) + (3 - 2) * (w₁.y_v - countGe w₁.b' 3)) / (3 + 1) ≤
            (2 * w₁.w_star + 1 + w₁.b_star / 2 + (E₃ - E₄)) / 4 := Nat.div_le_div_right (by omega)
        have h4div := Nat.mul_div_le (2 * w₁.w_star + 1 + w₁.b_star / 2 + (E₃ - E₄)) 4
        refine trig_close_M1_plus_tau11_skip ctx (s := 4) (α₂ := α₂) (β₂ := β₂)
          le_rfl (by have := ctx.hD5; omega) hsum2 (hlow 1 (by simp)) hzo_mid4 (fun _ => 0) hhi_zero4 ?_
        simp only [Finset.sum_const_zero, add_zero]; dsimp only [E₄] at hcond ht1 ⊢; omega
      · have hcb2 : countGe w₁.b' w₂.v = w₁.y_v := by dsimp only [TrappedWitness.y_v]; rw [hv2, hv1_2]
        rw [hcb2, hu3] at hcross
        have hy1_q : w₁.y_v ≤ (2 * w₁.w_star + 1 + w₁.b_star) / 3 := by simpa [hv1_2] using hNT₁.2.2.2
        have hy1_le_w : w₁.y_v ≤ w₁.w_star := by have := Nat.mul_div_le (2 * w₁.w_star + 1 + w₁.b_star) 3; omega
        have hca3 : 1 ≤ countGe w₁.a' 3 := by omega
        have hdiff : w₁.x_u - countGe w₁.a' 3 ≤ E₃ - E₄ := by omega
        have hlt : 2 * w₁.w_star + 1 - 0 + (noTrigBCap w₁.b_star w₁.u w₁.v - 0) +
            (3 - w₁.u) * (w₁.x_u - countGe w₁.a' 3) < (3 + 1) * (w₁.x_u + G_R₁) := by
          rw [hcap1, hu1_2]; omega
        have hs := hRed2T₁ 0 3 (by omega) hca3 (by omega) (by omega) hlt
        rw [htau_eq, hcap1, hu1_2] at hs
        have hdiv : (2 * w₁.w_star + 1 - 0 + (w₁.b_star / 2 - 0) + (3 - 2) * (w₁.x_u - countGe w₁.a' 3)) / (3 + 1) ≤
            (2 * w₁.w_star + 1 + w₁.b_star / 2 + (E₃ - E₄)) / 4 := Nat.div_le_div_right (by omega)
        have h4div := Nat.mul_div_le (2 * w₁.w_star + 1 + w₁.b_star / 2 + (E₃ - E₄)) 4
        refine trig_close_M1_plus_tau11_skip ctx (s := 4) (α₂ := α₂) (β₂ := β₂)
          le_rfl (by have := ctx.hD5; omega) hsum2 (hlow 1 (by simp)) hzo_mid4 (fun _ => 0) hhi_zero4 ?_
        simp only [Finset.sum_const_zero, add_zero]; dsimp only [E₄] at hcond ht1 ⊢; omega
  rcases h2T_or_close with h2T_fail | hGoal
  swap
  · exact hGoal
  rcases smart_pair22_or_fail (w := w₁.w_star) (b := w₁.b_star) (bh := w₁.b_star / 2)
    (x := w₁.x_u) (y := w₁.y_v) (G_R := G_R₁) (G_B := G_B₁) (tgt := E₄ + 1 - ctx.Bonus)
    (by omega) hxu1_pos hyv1_pos (by omega) with ⟨t, ht_1, ht_2, ht_3, ht_4⟩ | ⟨t, ht_1, ht_2, ht_3, ht_4⟩ | hf₁
  · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.u + 1) =
        (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t)) / 3 := by rw [hcap1, hu1_2]
    have htau_eq : tauAB ctx.H (w₁.u - 1) (w₁.v - 1) = tauAB ctx.H 1 1 := by rw [hu1_2, hv1_2]
    have hs := hRed₁ t ht_1 ht_2 (by rw [hd]; exact ht_3)
    rw [hd, htau_eq] at hs
    refine trig_close_M1_plus_tau11_skip ctx (s := 4) (α₂ := α₂) (β₂ := β₂)
      le_rfl (by have := ctx.hD5; omega) hsum2 (hlow 1 (by simp)) hzo_mid4 (fun _ => 0) hhi_zero4 ?_
    simp only [Finset.sum_const_zero, add_zero]; dsimp only [E₄] at ht_4 ht1; omega
  · have hd : (2 * w₁.w_star + 1 - t + (noTrigBCap w₁.b_star w₁.u w₁.v - t)) / (w₁.v + 1) =
        (2 * w₁.w_star + 1 - t + (w₁.b_star / 2 - t)) / 3 := by rw [hcap1, hv1_2]
    have htau_eq : tauAB ctx.H (w₁.u - 1) (w₁.v - 1) = tauAB ctx.H 1 1 := by rw [hu1_2, hv1_2]
    have hs := hBlue₁ t ht_1 ht_2 (by rw [hd]; exact ht_3)
    rw [hd, htau_eq] at hs
    refine trig_close_M1_plus_tau11_skip ctx (s := 4) (α₂ := α₂) (β₂ := β₂)
      le_rfl (by have := ctx.hD5; omega) hsum2 (hlow 1 (by simp)) hzo_mid4 (fun _ => 0) hhi_zero4 ?_
    simp only [Finset.sum_const_zero, add_zero]; dsimp only [E₄] at ht_4 ht1; omega
  · obtain ⟨G₂, bR₂, bB₂, hbRB₂, hG₂, hgap₂, hE₄_hi2, hres₂⟩ :=
      w4_smart_bRB_or_fail_s3 htop w₂ hNT₂ ((E₃ - ctx.Bonus + 1) / 2)
    rcases hres₂ with hok₂ | hf₂
    · by_cases hall5 : ∀ h ∈ Finset.Icc 5 ctx.D, IsZOCovered ctx h
      · refine trig_close_double_tau_M2_zero_clean ctx hsum4 hlow hall5 ?_
        dsimp only [E₃] at hok₂ ht2; omega
      · push Not at hall5
        set BadHi5 := (Finset.Icc 5 ctx.D).filter (fun h => ¬ IsZOCovered ctx h)
        have hBadHi5_ne : BadHi5.Nonempty := by
          obtain ⟨h, hh, hnot⟩ := hall5; exact ⟨h, Finset.mem_filter.mpr ⟨hh, hnot⟩⟩
        set s₃ := BadHi5.min' hBadHi5_ne
        have hs₃_Icc : s₃ ∈ Finset.Icc 5 ctx.D := (Finset.mem_filter.mp (Finset.min'_mem BadHi5 hBadHi5_ne)).1
        have hs₃_lo : 5 ≤ s₃ := (Finset.mem_Icc.mp hs₃_Icc).1
        have hs₃_D : s₃ ≤ ctx.D := (Finset.mem_Icc.mp hs₃_Icc).2
        have hzo5_mid : ∀ h ∈ Finset.Icc 5 (s₃ - 1), IsZOCovered ctx h := by
          intro h hh; by_contra hnot
          have hm : h ∈ BadHi5 := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩, hnot⟩
          have hle := Finset.min'_le BadHi5 h hm
          have := (Finset.mem_Icc.mp hh).2; omega
        have hW_s3 : layerW ctx.F s₃ ≤ layerW ctx.F 4 :=
          layerW_shiftFam_antitone ctx.hn ctx.hm ctx.hS (by omega) (by omega)
        refine trig_close_double_tau_M2_skip_clean ctx hs₃_lo hs₃_D hsum4 hlow hzo5_mid (fun _ => 0)
          (fun h hh => by
            obtain ⟨α, β, hs, hle⟩ := noTrig_any_layer_covered ctx hallNT
              (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
            exact ⟨α, β, hs, by simpa using hle⟩) ?_
        simp only [Finset.sum_const_zero, add_zero]; dsimp only [E₃] at hok₂ ht2; omega
    · have hK := witness_pair_hK w₁ w₂ hG₁ hgap₁ hG₂ hgap₂
      have hf₁' : PairFail22 w₁.w_star w₁.b_star (w₁.b_star / 2) E₃ (G_R₁ + G_B₁) (E₄ + 1 - ctx.Bonus) := by
        dsimp only [E₃]; rwa [← hW1_sub] at hf₁
      rcases hK with ⟨hw_eq, hb_eq, hG_eq⟩ | ⟨hG1w, hG2w, hG1, hG2⟩
      · rw [← hb_eq] at hbRB₂
        rw [← hw_eq, ← hb_eq] at hf₂
        exact False.elim (noTrig_s1_3_s2_4_sameK_arith hKb₁.2.2.1 hb₁_lt
          (by dsimp only [E₃]; omega) (by dsimp only [E₄]; omega) hE43
          hE₃_hi hE₄_hi1 hbRB₂ hbon1 (fun h => hbon2 (Or.inl h)) hG_eq ht1 ht2 hf₁' h2T_fail hf₂)
      · exact False.elim (noTrig_s1_3_s2_4_diffK_arith hKb₁.2.2.1 hKb₂.2.2.1
          hb₁_lt hb₁₂_lt hb₂₁_lt hb₂_lt (by dsimp only [E₃]; omega) (by dsimp only [E₄]; omega) hE43
          hE₃_hi hE₄_hi1 hE₄_hi2 hbRB₂ hbon1 hbon2 hG1w hG2w hG1 hG2 ht1 ht2 hf₁' h2T_fail hf₂)
end Erdos561
end Mod210
section Mod211
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
lemma bdry_a'_len_le_wstar {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h : ℕ}
    (w : TrappedWitness ctx h) (hu1 : w.u = 1) : w.a'.length ≤ w.w_star := by
  by_contra hgt; push Not at hgt
  obtain ⟨x, hxS, c, hc, ha_eq, hb_eq, hx_u_eq, hy_v_eq, _, _⟩ := trappedWitness_to_UV w
  have hc0 : c = 0 := by omega
  have hkc0 : ctx.k - c = 0 := by omega
  have ha'_len : w.a'.length = countGe ctx.n 1 - (x + w.W₁) := by
    have h1 : countGe w.a' 1 = w.a'.length := by
      rw [countGe_eq_card_fin]
      have hall : Finset.univ.filter (fun i : Fin w.a'.length => 1 ≤ w.a'[i]) = Finset.univ :=
        Finset.filter_eq_self.mpr (fun i _ => w.ha'.2.1 _ (List.getElem_mem _))
      rw [hall, Finset.card_univ, Fintype.card_fin]
    have h2 : w.x_u = countGe w.a' 1 := by dsimp only [TrappedWitness.x_u]; rw [hu1]
    rw [← h1, ← h2, hx_u_eq, hu1, hc0, add_zero]
  have hy_pos : 1 ≤ w.y_v := by
    have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
  have hsum_W : w.W₁ + w.W₂ + w.w_star = (ctx.Ks.map (fun K => K.card / 2)).sum := by
    have hsum : ∑ K ∈ ctx.Ks.toFinset, K.card / 2 = (ctx.Ks.map (fun K => K.card / 2)).sum :=
      List.sum_toFinset _ ctx.hnd
    have her := Finset.add_sum_erase ctx.Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr w.hK)
    have hsdiff := Finset.sum_sdiff w.hKs₁ (f := fun K => K.card / 2)
    dsimp only [TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star]; omega
  have hz_rest : x + w.W₁ ∈ ctx.S_rest w.K_star := by
    dsimp only [CaseIICtx.S_rest]
    refine (mem_finsetAdd_iff ..).mpr ⟨x, hxS, w.W₁, ?_, rfl⟩
    have hsub : w.Ks₁ ⊆ (ctx.Ks.erase w.K_star).toFinset := by
      intro K hK
      have ⟨hne, hmem⟩ := Finset.mem_erase.mp (w.hKs₁ hK)
      exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff).mpr ⟨hne, List.mem_toFinset.mp hmem⟩)
    exact mem_achievableSet_iff.mpr
      ⟨w.Ks₁, hsub, 0, Nat.zero_le _, by simp [TrappedWitness.W₁]⟩
  have hz' : x + w.W₁ + w.w_star ∈ ctx.S' :=
    (ctx.mem_S'_iff_S_rest w.hK _).mpr (Or.inr ⟨x + w.W₁, hz_rest, rfl⟩)
  have hΔ_eq : w.W₁ + w.W₂ + w.w_star + ctx.X.card = ctx.Δ := by
    dsimp only [CaseIICtx.Δ]; omega
  have hAn : x + w.W₁ + w.w_star < countGe ctx.n 1 := by omega
  have hBm : ctx.d + ctx.Δ - (x + w.W₁ + w.w_star) < countGe ctx.m w.v := by
    have : ctx.d + ctx.Δ - (x + w.W₁ + w.w_star) = ctx.d - x + w.W₂ + ctx.X.card := by
      have := ctx.hS x hxS; omega
    rw [this]; rw [hkc0, add_zero] at hy_v_eq; omega
  have hle := layerW_shiftFam_ge_of_UV (k := ctx.k) (h := h) ctx.hn ctx.hm ctx.hS' hz'
    (by have := w.hh_bounds; omega) le_rfl w.hv1 (by rw [hk0]; have := w.huv; omega) hAn hBm
  change _ ≤ layerW ctx.F' h at hle
  have ⟨hW_sub, hW_pos⟩ := w.hWh_sub_Δ
  have hx_eq : w.x_u = countGe ctx.n 1 - (x + w.W₁) := by rw [hx_u_eq, hu1, hc0, add_zero]
  have hy_eq : w.y_v = countGe ctx.m w.v - (ctx.d - x + w.W₂ + ctx.X.card) := by rw [hy_v_eq, hkc0, add_zero]
  have hW_eq : layerW ctx.F h - ctx.Δ = countGe ctx.n 1 + countGe ctx.m w.v - (ctx.d + ctx.Δ) - 1 := by
    have := ctx.hS x hxS; omega
  omega
lemma bdry_y_gt_q_zo_surp {ctx : CaseIICtx} {h : ℕ}
    (w : TrappedWitness ctx h) (hu1 : w.u = 1)
    (hy_gt : (2 * w.w_star + 1 + w.b_star) / (h + 1) < w.y_v) :
    layerW ctx.F h + (w.w_star - (2 * w.w_star + 1 + w.b_star) / (h + 1)) ≤
      ctx.Δ + tauAB ctx.H 0 (h - 1) := by
  have ⟨hh2, _⟩ := w.hh_bounds
  have ⟨hsub, _⟩ := w.hWh_sub_Δ
  have hKcard := w.hK_card
  have hv_eq : w.v = h := by have := w.huv; omega
  have hcap_eq : noTrigBCap w.b_star w.u w.v = w.b_star := by
    unfold noTrigBCap; rw [if_neg (by omega)]
  have hx_pos : 0 < countGe (w.a.drop (∑ K ∈ w.Ks₁, K.card / 2)) w.u := by
    have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁] at *; omega
  have hcap_le : starPackCapGe w.b' w.v (w.K_star.card - 0 + (noTrigBCap w.b_star w.u w.v - 0)) ≤
      (2 * w.w_star + 1 + w.b_star) / (h + 1) := by
    rw [Nat.sub_zero, Nat.sub_zero, hKcard, hcap_eq, hv_eq]
    exact starPackCapGe_le_div w.b' h (2 * w.w_star + 1 + w.b_star)
  have hobs := lemma43_split_pack_obstruction_smart_symm w.ha w.hb w.hArr w.hK w.hKs₁
    w.hbstar_deg (by omega : 1 ≤ w.u) (by omega : 2 ≤ w.v) (Nat.zero_le _)
    (lt_of_le_of_lt hcap_le (by simpa [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂] using hy_gt))
    hx_pos
  change w.x_u + w.y_v ≤ starPackCapGe w.b' w.v (w.K_star.card - 0 + (noTrigBCap w.b_star w.u w.v - 0)) +
    0 + 1 + tauAB ctx.H (w.u - 1) (w.v - 1) at hobs
  have hKb := ctx.hK_bounds w.hK
  have hq_le : (2 * w.w_star + 1 + w.b_star) / (h + 1) ≤ w.w_star := by
    have hlt := gap2Q_lt_w (w := w.w_star) (bstar := w.b_star) hKb.2.2.1
      (by dsimp only [TrappedWitness.w_star, TrappedWitness.b_star]; omega) hh2
    unfold gap2Q at hlt; omega
  have htau_eq : tauAB ctx.H (w.u - 1) (w.v - 1) = tauAB ctx.H 0 (h - 1) := by rw [hu1, hv_eq]
  rw [htau_eq] at hobs
  omega
lemma trappedWitness_xy_le_wstar {ctx : CaseIICtx} (hk0 : ctx.k = 0) {h : ℕ}
    (w : TrappedWitness ctx h) : w.x_u ≤ w.w_star ∧ w.y_v ≤ w.w_star := by
  obtain ⟨x, hxS, c, hc, _, _, hx_u_eq, hy_v_eq, _, _⟩ := trappedWitness_to_UV w
  have hc0 : c = 0 := by omega
  have hkc0 : ctx.k - c = 0 := by omega
  have hx_eq : w.x_u = countGe ctx.n w.u - (x + w.W₁) := by rw [hx_u_eq, hc0, add_zero]
  have hy_eq : w.y_v = countGe ctx.m w.v - (ctx.d - x + w.W₂ + ctx.X.card) := by rw [hy_v_eq, hkc0, add_zero]
  have hx_pos : 1 ≤ w.x_u := by
    have := w.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hy_pos : 1 ≤ w.y_v := by
    have := w.hyv_lo; dsimp only [TrappedWitness.y_v, TrappedWitness.b', TrappedWitness.W₂]; omega
  have hsum_W : w.W₁ + w.W₂ + w.w_star = (ctx.Ks.map (fun K => K.card / 2)).sum := by
    have hsum : ∑ K ∈ ctx.Ks.toFinset, K.card / 2 = (ctx.Ks.map (fun K => K.card / 2)).sum :=
      List.sum_toFinset _ ctx.hnd
    have her := Finset.add_sum_erase ctx.Ks.toFinset (fun K => K.card / 2) (List.mem_toFinset.mpr w.hK)
    have hsdiff := Finset.sum_sdiff w.hKs₁ (f := fun K => K.card / 2)
    dsimp only [TrappedWitness.W₁, TrappedWitness.W₂, TrappedWitness.w_star]; omega
  have hΔ_eq : w.W₁ + w.W₂ + w.w_star + ctx.X.card = ctx.Δ := by
    dsimp only [CaseIICtx.Δ]; omega
  have hz_rest : x + w.W₁ ∈ ctx.S_rest w.K_star := by
    dsimp only [CaseIICtx.S_rest]
    refine (mem_finsetAdd_iff ..).mpr ⟨x, hxS, w.W₁, ?_, rfl⟩
    have hsub : w.Ks₁ ⊆ (ctx.Ks.erase w.K_star).toFinset := by
      intro K hK
      have ⟨hne, hmem⟩ := Finset.mem_erase.mp (w.hKs₁ hK)
      exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff).mpr ⟨hne, List.mem_toFinset.mp hmem⟩)
    exact mem_achievableSet_iff.mpr ⟨w.Ks₁, hsub, 0, Nat.zero_le _, by simp [TrappedWitness.W₁]⟩
  have ⟨hW_sub, hW_pos⟩ := w.hWh_sub_Δ
  have hxS_le := ctx.hS x hxS
  have hW_eq : layerW ctx.F h - ctx.Δ = countGe ctx.n w.u + countGe ctx.m w.v - (ctx.d + ctx.Δ) - 1 := by omega
  constructor
  · by_contra hgt; push Not at hgt
    have hz' : x + w.W₁ + w.w_star ∈ ctx.S' :=
      (ctx.mem_S'_iff_S_rest w.hK _).mpr (Or.inr ⟨x + w.W₁, hz_rest, rfl⟩)
    have hAn : x + w.W₁ + w.w_star < countGe ctx.n w.u := by omega
    have hBm : ctx.d + ctx.Δ - (x + w.W₁ + w.w_star) < countGe ctx.m w.v := by omega
    have hle := layerW_shiftFam_ge_of_UV (k := ctx.k) (h := h) ctx.hn ctx.hm ctx.hS' hz'
      (by have := w.hh_bounds; omega) w.hu1 w.hv1 (by rw [hk0]; have := w.huv; omega) hAn hBm
    change _ ≤ layerW ctx.F' h at hle
    omega
  · by_contra hgt; push Not at hgt
    have hz' : x + w.W₁ ∈ ctx.S' :=
      (ctx.mem_S'_iff_S_rest w.hK _).mpr (Or.inl hz_rest)
    have hAn : x + w.W₁ < countGe ctx.n w.u := by omega
    have hBm : ctx.d + ctx.Δ - (x + w.W₁) < countGe ctx.m w.v := by omega
    have hle := layerW_shiftFam_ge_of_UV (k := ctx.k) (h := h) ctx.hn ctx.hm ctx.hS' hz'
      (by have := w.hh_bounds; omega) w.hu1 w.hv1 (by rw [hk0]; have := w.huv; omega) hAn hBm
    change _ ≤ layerW ctx.F' h at hle
    omega
theorem noTrig_close_zo_prefix_interior_NT (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hnoFB : ¬ HasFitBdry ctx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    {h_min s₁ start : ℕ} (hs₁_gt : h_min < s₁) (hs₁_D : s₁ ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 (h_min - 1), layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo_pref : ∀ h ∈ Finset.Icc start (s₁ - 1), IsZOCovered ctx h)
    (hs₁_notZO : ¬ IsZOCovered ctx s₁)
    (w₀ : TrappedWitness ctx h_min) (hNT₀ : IsNoTrigBounded w₀)
    (hnotEE : ¬ (Even (w₀.u - 1) ∧ Even (w₀.v - 1)))
    (hs1_3_4_cross : h_min = 3 → s₁ = 4 →
      (∀ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h) →
      ∀ (w₁' : TrappedWitness ctx 3), IsNoTrigBounded w₁' →
      ∀ (w₂' : TrappedWitness ctx 4), IsNoTrigBounded w₂' →
      ((w₂'.u = 2 ∧ w₂'.v = 3 ∧ (2 * w₁'.w_star + 1 + w₁'.b_star) / 4 < countGe w₁'.b' 3) ∨
        (w₂'.u = 3 ∧ w₂'.v = 2 ∧ (2 * w₁'.w_star + 1 + w₁'.b_star) / 4 < countGe w₁'.a' 3)) →
      ctx.Goal)
    (hs1_3_ge5_ge3 : h_min = 3 → 5 ≤ s₁ →
      (∀ h ∈ Finset.Icc 1 2, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h) →
      (∀ h ∈ Finset.Icc 4 (s₁ - 1), IsZOCovered ctx h) →
      ∀ (w₁' : TrappedWitness ctx 3), IsNoTrigBounded w₁' →
      ∀ (w₂' : TrappedWitness ctx s₁), IsNoTrigBounded w₂' →
      (3 ≤ w₂'.u ∧ 3 ≤ w₂'.v) → ctx.Goal)
    (hs1_4_untrap : h_min = 4 → 5 ≤ s₁ → s₁ ∉ ctx.T →
      (∀ h ∈ Finset.Icc 1 3, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h) →
      (∀ h ∈ Finset.Icc 5 (s₁ - 1), IsZOCovered ctx h) →
      ∀ (w₁' : TrappedWitness ctx 4), IsNoTrigBounded w₁' →
      1 ≤ w₁'.b_star → (∀ h ∈ Finset.Icc (s₁ + 1) ctx.D, IsZOCovered ctx h) → ctx.Goal)
    (hstart : start ≤ h_min + 1 := by omega) : ctx.Goal := by
  have hu2 := hNT₀.1; have hv2 := hNT₀.2.1; have huv := w₀.huv
  have hh3 : 3 ≤ h_min := by omega
  have hzo_mid : ∀ h ∈ Finset.Icc (h_min + 1) (s₁ - 1), IsZOCovered ctx h := fun h hh =>
    hzo_pref h (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
  by_cases hge6 : 6 ≤ h_min
  · obtain ⟨M, rfl⟩ : ∃ M, h_min = M + 1 := ⟨h_min - 1, by omega⟩
    exact noTrig_close_ge6_at_M1_noEE ctx htop hnoFB (M := M) (s₂ := s₁)
      (by omega) (by omega) hs₁_D (by simpa using hlow) hzo_mid w₀ hNT₀ hnotEE
  · by_cases h5 : h_min = 5
    · subst h5
      exact noTrig_close_s1_5_noEE ctx htop hallNT hlow w₀ hNT₀ hnotEE (by omega) hs₁_D hzo_mid
    · by_cases h4 : h_min = 4
      · subst h4
        by_cases hs₁_T : s₁ ∈ ctx.T
        · obtain ⟨w₁, hNT₁⟩ := hallNT s₁ hs₁_T hs₁_notZO
          exact noTrig_close_s1_4_trapped_s2 ctx htop hallNT hlow w₀ hNT₀ (by omega) hs₁_D hzo_mid w₁ hNT₁
        · exact noTrig_close_s1_4_untrapped_s2 ctx htop hallNT hlow w₀ hNT₀ (by omega) hs₁_D hzo_mid
            hs₁_T hs₁_notZO (fun hb1 hhi => hs1_4_untrap rfl (by omega) hs₁_T hlow hzo_mid w₀ hNT₀ hb1 hhi)
      · have h3 : h_min = 3 := by omega
        subst h3
        have hs₁_T : s₁ ∈ ctx.T := u_le2_v_le2_all_bad_trapped htop.hk0 w₀ (by omega) (by omega)
          (Finset.mem_Icc.mpr ⟨by omega, hs₁_D⟩) hs₁_notZO
        obtain ⟨w₁, hNT₁⟩ := hallNT s₁ hs₁_T hs₁_notZO
        by_cases hs1_4 : s₁ = 4
        · subst hs1_4
          have huv1 := w₁.huv; have hu1_2 := hNT₁.1; have hv1_2 := hNT₁.2.1
          by_cases hu2eq : w₁.u = 2
          · have hv3eq : w₁.v = 3 := by omega
            by_cases htrig : (2 * w₀.w_star + 1 + w₀.b_star) / 4 < countGe w₀.b' 3
            · exact hs1_3_4_cross rfl rfl hlow w₀ hNT₀ w₁ hNT₁ (Or.inl ⟨hu2eq, hv3eq, htrig⟩)
            · exact noTrig_close_s1_3_s2_4_no_cross_rem ctx htop hallNT hlow w₀ hNT₀ w₁ hNT₁
                (Or.inl ⟨hu2eq, hv3eq, by omega⟩)
          · have hu3eq : w₁.u = 3 := by omega
            have hv2eq : w₁.v = 2 := by omega
            by_cases htrig : (2 * w₀.w_star + 1 + w₀.b_star) / 4 < countGe w₀.a' 3
            · exact hs1_3_4_cross rfl rfl hlow w₀ hNT₀ w₁ hNT₁ (Or.inr ⟨hu3eq, hv2eq, htrig⟩)
            · exact noTrig_close_s1_3_s2_4_no_cross_rem ctx htop hallNT hlow w₀ hNT₀ w₁ hNT₁
                (Or.inr ⟨hu3eq, hv2eq, by omega⟩)
        · have hs1_5 : 5 ≤ s₁ := by omega
          by_cases h33 : 3 ≤ w₁.u ∧ 3 ≤ w₁.v
          · exact hs1_3_ge5_ge3 rfl hs1_5 hlow hzo_mid w₀ hNT₀ w₁ hNT₁ h33
          · have hu2_or_v2 : w₁.u = 2 ∨ w₁.v = 2 := by have := hNT₁.1; have := hNT₁.2.1; omega
            exact noTrig_close_s1_3_s2_ge5_u2_rem ctx htop hallNT hlow w₀ hNT₀ hs1_5 hs₁_D hzo_mid
              w₁ hNT₁ hu2_or_v2
lemma witness_cross_multi_smart_at {ctx : CaseIICtx} (htop : CaseIITopData ctx) {h₀ s₁ u₁ v₁ : ℕ}
    (w₀ : TrappedWitness ctx h₀) (hu₁ : 2 ≤ u₁) (hv₁ : 2 ≤ v₁)
    (hE_le : layerW ctx.F s₁ - ctx.Δ + w₀.w_star + 1 ≤ countGe w₀.a' u₁ + countGe w₀.b' v₁)
    (hbase : layerW ctx.F s₁ ≤ ctx.Δ + tauAB ctx.H (u₁ - 1) (v₁ - 1))
    (hxa : 1 ≤ countGe w₀.a' u₁) (hyb : 1 ≤ countGe w₀.b' v₁) :
    ∃ G_R G_B : ℕ,
      (w₀.b_star = 0 ∨ w₀.b_star ≤ 6 * (G_R + G_B) + 1) ∧
      (∀ t, t ≤ 2 * w₀.w_star + 1 → t < countGe w₀.b' v₁ + G_B →
        (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (u₁ + 1) < countGe w₀.a' u₁ + G_R →
        layerW ctx.F s₁ + (w₀.w_star + G_R + G_B -
          (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (u₁ + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (u₁ - 1) (v₁ - 1)) ∧
      (∀ t, t ≤ 2 * w₀.w_star + 1 → t < countGe w₀.a' u₁ + G_R →
        (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (v₁ + 1) < countGe w₀.b' v₁ + G_B →
        layerW ctx.F s₁ + (w₀.w_star + G_R + G_B -
          (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (v₁ + 1) - t) ≤
          ctx.Δ + tauAB ctx.H (u₁ - 1) (v₁ - 1)) := by
  have hKcard := w₀.hK_card
  have hcap_le : noTrigBCap w₀.b_star u₁ v₁ ≤ w₀.b_star := by unfold noTrigBCap; split_ifs <;> omega
  have hbf : ∀ K ∈ ctx.Ks, ∑ x ∈ K, (delIntEdgesList ctx.G ctx.Ks).degree x ≤ bdryDef ctx.G ctx.D K :=
    fun K hKm => sum_degree_delIntEdgesList_le_bdryDef hKm (ctx.hcomp K hKm)
  by_cases hKs2 : 2 ≤ ctx.Ks.length
  · let Ks₂ := (ctx.Ks.toFinset.erase w₀.K_star) \ w₀.Ks₁
    let Q₁ := ∑ K ∈ w₀.Ks₁, (K.card + bdryDef ctx.G ctx.D K) / (u₁ + 1)
    let Q₂ := ∑ K ∈ Ks₂, (K.card + bdryDef ctx.G ctx.D K) / (v₁ + 1)
    have hQ_le_w : ∀ K ∈ ctx.Ks, ∀ d, 2 ≤ d → (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ K.card / 2 := by
      intro K hKm d hd
      have hKb := ctx.hK_bounds hKm; have hodd := ctx.hodd K hKm
      have h1 : (K.card + bdryDef ctx.G ctx.D K) / (d + 1) ≤ (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) / 3 := by
        rw [← hodd]; exact Nat.div_le_div_left (by omega) (by omega)
      have h3 := Nat.mul_div_le (2 * (K.card / 2) + 1 + bdryDef ctx.G ctx.D K) 3
      omega
    have hQ₁_le : Q₁ ≤ w₀.W₁ := Finset.sum_le_sum (fun K hK =>
      hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w₀.hKs₁ hK))) u₁ hu₁)
    have hQ₂_le : Q₂ ≤ w₀.W₂ := Finset.sum_le_sum (fun K hK =>
      hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hK).1)) v₁ hv₁)
    let G_R := w₀.W₁ - Q₁
    let G_B := w₀.W₂ - Q₂
    have hb_G : w₀.b_star ≤ 6 * (G_R + G_B) + 1 := by
      have hcard_er : 1 ≤ (ctx.Ks.toFinset.erase w₀.K_star).card := by
        rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr w₀.hK), List.toFinset_card_of_nodup ctx.hnd]; omega
      obtain ⟨K₂, hK₂e⟩ := Finset.card_pos.mp (by omega : 0 < (ctx.Ks.toFinset.erase w₀.K_star).card)
      have hK₂m : K₂ ∈ ctx.Ks := List.mem_toFinset.mp (Finset.mem_of_mem_erase hK₂e)
      have hKb1 := ctx.hK_bounds w₀.hK; have hKb2 := ctx.hK_bounds hK₂m
      have hodd2 := ctx.hodd K₂ hK₂m
      have hwb := (w_sub_q2_of_b ctx.hD5 hKb1.1 hKb2.2.2.2 hKb2.1).2
      have hgap : K₂.card / 2 - (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 ≤ G_R + G_B := by
        by_cases hK₂1 : K₂ ∈ w₀.Ks₁
        · have he1 := Finset.add_sum_erase w₀.Ks₁ (fun K => K.card / 2) hK₂1
          have he2 := Finset.add_sum_erase w₀.Ks₁ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (u₁ + 1)) hK₂1
          have hrest := Finset.sum_le_sum (s := w₀.Ks₁.erase K₂)
            (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (u₁ + 1)) (g := fun K => K.card / 2)
            (fun K hK => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (w₀.hKs₁ (Finset.mem_of_mem_erase hK)))) u₁ hu₁)
          have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (u₁ + 1) ≤
              (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 := by
            rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
          dsimp only [G_R, TrappedWitness.W₁, Q₁]; omega
        · have hK₂2 : K₂ ∈ Ks₂ := Finset.mem_sdiff.mpr ⟨hK₂e, hK₂1⟩
          have he1 := Finset.add_sum_erase Ks₂ (fun K => K.card / 2) hK₂2
          have he2 := Finset.add_sum_erase Ks₂ (fun K => (K.card + bdryDef ctx.G ctx.D K) / (v₁ + 1)) hK₂2
          have hrest := Finset.sum_le_sum (s := Ks₂.erase K₂)
            (f := fun K => (K.card + bdryDef ctx.G ctx.D K) / (v₁ + 1)) (g := fun K => K.card / 2)
            (fun K hK => hQ_le_w K (List.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hK)).1)) v₁ hv₁)
          have hdiv : (K₂.card + bdryDef ctx.G ctx.D K₂) / (v₁ + 1) ≤
              (2 * (K₂.card / 2) + 1 + bdryDef ctx.G ctx.D K₂) / 3 := by
            rw [← hodd2]; exact Nat.div_le_div_left (by omega) (by omega)
          dsimp only [G_B, TrappedWitness.W₂, Q₂, Ks₂] at he1 he2 hrest ⊢; omega
      dsimp only [TrappedWitness.b_star] at *; omega
    have hca : countGe w₀.a u₁ = w₀.W₁ + countGe w₀.a' u₁ := by
      have h1 := ns_countGe_drop_antitone w₀.ha.2.2 w₀.W₁ u₁
      change countGe w₀.a' u₁ = countGe w₀.a u₁ - w₀.W₁ at h1; omega
    have hcb : countGe w₀.b v₁ = w₀.W₂ + ctx.X.card + countGe w₀.b' v₁ := by
      have h1 := ns_countGe_drop_antitone w₀.hb.2.2 (w₀.W₂ + ctx.X.card) v₁
      change countGe w₀.b' v₁ = countGe w₀.b v₁ - (w₀.W₂ + ctx.X.card) at h1; omega
    have hcbX : countGe (w₀.b.drop ctx.X.card) v₁ = w₀.W₂ + countGe w₀.b' v₁ := by
      have h1 := ns_countGe_drop_antitone w₀.hb.2.2 ctx.X.card v₁; omega
    refine ⟨G_R, G_B, Or.inr hb_G, ?_, ?_⟩
    · intro t ht1 ht2 ht3
      have hcap_div : starPackCapGe w₀.a u₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) ≤
          (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (u₁ + 1) := by
        calc starPackCapGe w₀.a u₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t))
            ≤ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) / (u₁ + 1) :=
              starPackCapGe_le_div _ _ _
          _ ≤ (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (u₁ + 1) := by
              rw [hKcard]; exact Nat.div_le_div_right (by omega)
      have hobs := lemma43_multi_smart (X := ctx.X) (u := u₁) (v := v₁) (t := t) w₀.ha w₀.hb w₀.hArr ctx.hdisj
        w₀.hK w₀.hKs₁ hbf hu₁ (by omega) (by omega)
        (by
          change starPackCapGe w₀.a u₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) + Q₁ < countGe w₀.a u₁
          have hG1 : Q₁ + G_R = w₀.W₁ := by dsimp only [G_R]; omega
          omega)
        (by
          change Q₂ + ctx.X.card + t < countGe w₀.b v₁
          have hG2 : Q₂ + G_B = w₀.W₂ := by dsimp only [G_B]; omega
          omega)
      change countGe w₀.a u₁ + countGe w₀.b v₁ ≤
        starPackCapGe w₀.a u₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) +
        Q₁ + Q₂ + ctx.X.card + t + 1 + tauAB ctx.H (u₁ - 1) (v₁ - 1) at hobs
      omega
    · intro t ht1 ht2 ht3
      have hcap_div : starPackCapGe (w₀.b.drop ctx.X.card) v₁
          (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) ≤
          (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (v₁ + 1) := by
        calc starPackCapGe (w₀.b.drop ctx.X.card) v₁
              (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t))
            ≤ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) / (v₁ + 1) :=
              starPackCapGe_le_div _ _ _
          _ ≤ (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (v₁ + 1) := by
              rw [hKcard]; exact Nat.div_le_div_right (by omega)
      have hobs := lemma43_multi_smart_symm (X := ctx.X) (u := u₁) (v := v₁) (t := t) w₀.ha w₀.hb w₀.hArr ctx.hdisj
        w₀.hK w₀.hKs₁ hbf (by omega) hv₁ (by omega)
        (by
          change starPackCapGe (w₀.b.drop ctx.X.card) v₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) + Q₂ <
            countGe (w₀.b.drop ctx.X.card) v₁
          have hG2 : Q₂ + G_B = w₀.W₂ := by dsimp only [G_B]; omega
          omega)
        (by
          change Q₁ + t < countGe w₀.a u₁
          have hG1 : Q₁ + G_R = w₀.W₁ := by dsimp only [G_R]; omega
          omega)
      change countGe w₀.a u₁ + countGe (w₀.b.drop ctx.X.card) v₁ ≤
        starPackCapGe (w₀.b.drop ctx.X.card) v₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) +
        Q₁ + Q₂ + t + 1 + tauAB ctx.H (u₁ - 1) (v₁ - 1) at hobs
      omega
  · have hb0 : w₀.b_star = 0 := by
      by_contra hne
      have hpos : 1 ≤ (ctx.Ks.map (bdryDef ctx.G ctx.D)).sum :=
        le_trans (by dsimp only [TrappedWitness.b_star] at hne; omega)
          (List.le_sum_of_mem (List.mem_map_of_mem w₀.hK))
      exact hKs2 (htop.hb_pos_Ks2 hpos)
    refine ⟨0, 0, Or.inl hb0, ?_, ?_⟩
    · intro t ht1 ht2 ht3
      have hcap_div : starPackCapGe w₀.a' u₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) ≤
          (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (u₁ + 1) := by
        calc starPackCapGe w₀.a' u₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t))
            ≤ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) / (u₁ + 1) :=
              starPackCapGe_le_div _ _ _
          _ ≤ (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (u₁ + 1) := by
              rw [hKcard]; exact Nat.div_le_div_right (by omega)
      have hobs := lemma43_split_pack_obstruction_smart (X := ctx.X) (u := u₁) (v := v₁) (t := t) w₀.ha w₀.hb
        w₀.hArr w₀.hK w₀.hKs₁ w₀.hbstar_deg hu₁ (by omega) (by omega)
        (by
          have h1 : starPackCapGe w₀.a' u₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) < countGe w₀.a' u₁ :=
            lt_of_le_of_lt hcap_div (by omega)
          simpa only [TrappedWitness.a', TrappedWitness.W₁] using h1)
        (by simpa only [TrappedWitness.b', TrappedWitness.W₂] using (by omega : t < countGe w₀.b' v₁))
      change countGe w₀.a' u₁ + countGe w₀.b' v₁ ≤
        starPackCapGe w₀.a' u₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) +
        t + 1 + tauAB ctx.H (u₁ - 1) (v₁ - 1) at hobs
      omega
    · intro t ht1 ht2 ht3
      have hcap_div : starPackCapGe w₀.b' v₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) ≤
          (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (v₁ + 1) := by
        calc starPackCapGe w₀.b' v₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t))
            ≤ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) / (v₁ + 1) :=
              starPackCapGe_le_div _ _ _
          _ ≤ (2 * w₀.w_star + 1 - t + (w₀.b_star - t)) / (v₁ + 1) := by
              rw [hKcard]; exact Nat.div_le_div_right (by omega)
      have hobs := lemma43_split_pack_obstruction_smart_symm (X := ctx.X) (u := u₁) (v := v₁) (t := t) w₀.ha w₀.hb
        w₀.hArr w₀.hK w₀.hKs₁ w₀.hbstar_deg (by omega) hv₁ (by omega)
        (by
          have h1 : starPackCapGe w₀.b' v₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) < countGe w₀.b' v₁ :=
            lt_of_le_of_lt hcap_div (by omega)
          simpa only [TrappedWitness.b', TrappedWitness.W₂] using h1)
        (by simpa only [TrappedWitness.a', TrappedWitness.W₁] using (by omega : t < countGe w₀.a' u₁))
      change countGe w₀.a' u₁ + countGe w₀.b' v₁ ≤
        starPackCapGe w₀.b' v₁ (w₀.K_star.card - t + (noTrigBCap w₀.b_star u₁ v₁ - t)) +
        t + 1 + tauAB ctx.H (u₁ - 1) (v₁ - 1) at hobs
      omega
lemma trig_close_skip_one_prefix_surplus (ctx : CaseIICtx) {M s : ℕ}
    (hM1 : 1 ≤ M) (hMs : M + 1 ≤ s) (hsD : s ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (mid tail : ℕ → ℕ)
    (hmid : ∀ h ∈ Finset.Icc (M + 1) (s - 1), ∃ α β, α + β = h - 1 ∧
      (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧ layerW ctx.F h + mid h ≤ ctx.Δ + tauAB ctx.H α β)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + tail h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F s ≤ ctx.Δ + (∑ h ∈ Finset.Icc (M + 1) (s - 1), mid h) +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, tail h) + ctx.Bonus) : ctx.Goal := by
  let rates (h : ℕ) : ℕ × ℕ :=
    if hm : h ∈ Finset.Icc (M + 1) (s - 1) then
      ⟨(hmid h hm).choose, (hmid h hm).choose_spec.choose⟩
    else if hh : h ∈ Finset.Icc (s + 1) ctx.D then
      ⟨(hhi h hh).choose, (hhi h hh).choose_spec.choose⟩
    else (0, 0)
  let surplus h := if h ∈ Finset.Icc (M + 1) (s - 1) then mid h else tail h
  have outside {h} (hh : h ∈ Finset.Icc (s + 1) ctx.D) : h ∉ Finset.Icc (M + 1) (s - 1) := by
    intro hm
    have := (Finset.mem_Icc.mp hh).1
    have := (Finset.mem_Icc.mp hm).2
    omega
  refine trig_close_skip_one ctx hM1 hMs hsD hlow (fun h => (rates h).1) (fun h => (rates h).2)
    surplus (fun h hh => ?_) (fun h hh => ?_) ?_
  · simpa only [rates, surplus, dif_pos hh, if_pos hh] using (hmid h hh).choose_spec.choose_spec
  · simpa only [rates, surplus, dif_neg (outside hh), dif_pos hh, if_neg (outside hh)] using
      (hhi h hh).choose_spec.choose_spec
  · rwa [Finset.sum_congr rfl (fun h hh => if_pos hh : ∀ h ∈ Finset.Icc (M + 1) (s - 1), surplus h = mid h),
      Finset.sum_congr rfl (fun h hh => if_neg (outside hh) : ∀ h ∈ Finset.Icc (s + 1) ctx.D, surplus h = tail h)]
lemma trig_close_skip_one_single_lo (ctx : CaseIICtx)
    (hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w)
    {M s h_s α_s β_s S : ℕ} (hM1 : 1 ≤ M) (hMs : M + 1 ≤ s) (hsD : s ≤ ctx.D)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h)
    (hzo_mid : ∀ h ∈ Finset.Icc (M + 1) (s - 1), IsZOCovered ctx h)
    (hhs_lo : M + 1 ≤ h_s) (hhs_hi : h_s ≤ s - 1)
    (hsum_s : α_s + β_s = h_s - 1) (hzo_s : α_s = 0 ∨ β_s = 0 ∨ (Even α_s ∧ Even β_s))
    (hsurp_s : layerW ctx.F h_s + S ≤ ctx.Δ + tauAB ctx.H α_s β_s)
    (hpay : layerW ctx.F s ≤ ctx.Δ + S + ctx.Bonus) : ctx.Goal := by
  refine trig_close_skip_one_prefix_surplus ctx hM1 hMs hsD hlow
    (fun h => if h = h_s then S else 0) (fun _ => 0) (fun h hh => ?_) (fun h hh => ?_) ?_
  · by_cases he : h = h_s
    · subst h
      exact ⟨_, _, hsum_s, hzo_s, by simpa only [↓reduceIte] using hsurp_s⟩
    · simpa only [IsZOCovered, if_neg he, add_zero] using hzo_mid h hh
  · simpa only [add_zero] using noTrig_any_layer_covered ctx hallNT
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hh).1; omega, (Finset.mem_Icc.mp hh).2⟩)
  · have hmem := Finset.mem_Icc.mpr ⟨hhs_lo, hhs_hi⟩
    simpa only [Finset.sum_ite_eq', if_pos hmem, Finset.sum_const_zero, add_zero] using hpay
end Erdos561
end Mod211
section Mod212
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma le_headD_of_countGe_pos' {l : List ℕ} (hl : IsValidSeq l) {u : ℕ}
    (hpos : 1 ≤ countGe l u) : u ≤ l.headD 0 := by
  by_contra hgt; push Not at hgt
  have h0 : countGe l u = 0 := by
    rw [countGe_eq_card_fin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have hi0 : l[i] ≤ l[0]'(isValidSeq_length_pos hl) :=
      isValidSeq_antitone hl
        (show (⟨0, isValidSeq_length_pos hl⟩ : Fin l.length) ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hhd : l.headD 0 = l[0]'(isValidSeq_length_pos hl) := by
      cases l with
      | nil => exact absurd rfl hl.1
      | cons _ _ => rfl
    omega
  omega
theorem remRed_close_topTau_zero_alpha1 (ctx : CaseIICtx)
    {K_max : Finset (Fin ctx.N)} (hK : K_max ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1)
    {M α₀ β₀ h_t S_rem : ℕ} (hM3 : 3 ≤ M) (hMD : M + 1 ≤ ctx.D)
    (hsum0 : α₀ + β₀ = M) (hone : α₀ = 1 ∨ β₀ = 1)
    (hht_lo : 1 ≤ h_t) (hht_hi : h_t ≤ M)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW (ctx.F_red K_max) h)
    (hrem_surp : layerW ctx.F h_t + S_rem ≤ ctx.Δ + layerW (ctx.F_red K_max) h_t)
    (hzo : ∀ h ∈ Finset.Icc (M + 2) ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F (M + 1) + (if M = 3 then 1 else M / 2 + 1) ≤
      ctx.Δ + S_rem + tauAB ctx.H α₀ β₀ + ctx.Bonus) : ctx.Goal := by
  have hn_val := isValidSeq_exactRemQK ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k hnt
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc (M + 2) ctx.D then (hzo h hh).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_zero_alpha1 (D := ctx.D) hM3 hsum0 hone
    hn_val ctx.hm (ctx.hS_rest K_max) (ctx.arrows_F_red hK) ctx.hIH (ctx.targetLFam_F_red_lt hK hnt)
    αf βf (fun h hh => by
      simp only [αf, βf, dif_pos hh]
      exact ⟨(hzo h hh).choose_spec.choose_spec.1, (hzo h hh).choose_spec.choose_spec.2.1⟩)
  change (∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_max) h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤
    ctx.H.edgeSet.ncard + (if M = 3 then 1 else M / 2 + 1) at hpeel
  have hht_mem : h_t ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hht_lo, hht_hi⟩
  have hlow_sum : (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + S_rem ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_max) h := by
    have h1 := Finset.add_sum_erase (Finset.Icc 1 M) (fun h => layerW ctx.F h) hht_mem
    have h2 := Finset.add_sum_erase (Finset.Icc 1 M) (fun h => layerW (ctx.F_red K_max) h) hht_mem
    have hrest : ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW ctx.F h ≤
        (M - 1) * ctx.Δ + ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW (ctx.F_red K_max) h := by
      calc ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW ctx.F h
          ≤ ∑ h ∈ (Finset.Icc 1 M).erase h_t, (ctx.Δ + layerW (ctx.F_red K_max) h) :=
            Finset.sum_le_sum (fun h hh => hlow h (Finset.mem_of_mem_erase hh))
        _ = (M - 1) * ctx.Δ + ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW (ctx.F_red K_max) h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
                Finset.card_erase_of_mem hht_mem, Nat.card_Icc]
            have : M + 1 - 1 - 1 = M - 1 := by omega
            rw [this]
    have hΔM : ctx.Δ + (M - 1) * ctx.Δ = M * ctx.Δ := by
      have : 1 + (M - 1) = M := by omega
      calc ctx.Δ + (M - 1) * ctx.Δ = (1 + (M - 1)) * ctx.Δ := by ring
        _ = M * ctx.Δ := by rw [this]
    omega
  have hhi_sum : ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h ≤
      (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 2) ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc (M + 2) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo h hh).choose_spec.choose_spec.2.2)
      _ = (ctx.D - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (M + 2) = ctx.D - (M + 1) := by omega
          rw [this]
  have hsplit := sum_Icc_split_skip (fun h => layerW ctx.F h) (M := M) (s := M + 1) (by omega) le_rfl hMD
  have hemp : Finset.Icc (M + 1) (M + 1 - 1) = ∅ := by
    ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [hemp, Finset.sum_empty, add_zero] at hsplit
  have hD_mul : M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ = ctx.D * ctx.Δ := by
    have : M + 1 + (ctx.D - (M + 1)) = ctx.D := by omega
    calc M * ctx.Δ + ctx.Δ + (ctx.D - (M + 1)) * ctx.Δ
        = (M + 1 + (ctx.D - (M + 1))) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he_tot : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith
theorem remRed_close_topTau_skip_alpha1 (ctx : CaseIICtx)
    {K_max : Finset (Fin ctx.N)} (hK : K_max ∈ ctx.Ks)
    (hnt : 1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1)
    {M s α₀ β₀ h_t S_rem : ℕ} (hM3 : 3 ≤ M) (hs : M + 2 ≤ s) (hsD : s ≤ ctx.D)
    (hsum0 : α₀ + β₀ = M) (hone : α₀ = 1 ∨ β₀ = 1)
    (hht_lo : 1 ≤ h_t) (hht_hi : h_t ≤ M)
    (hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW (ctx.F_red K_max) h)
    (hrem_surp : layerW ctx.F h_t + S_rem ≤ ctx.Δ + layerW (ctx.F_red K_max) h_t)
    (hzo_mid : ∀ h ∈ Finset.Icc (M + 2) (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F (M + 1) + layerW ctx.F s + (if M = 3 then 1 else M / 2 + 1) ≤
      2 * ctx.Δ + S_rem + tauAB ctx.H α₀ β₀ + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  have hn_val := isValidSeq_exactRemQK ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k hnt
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo_mid h h1).choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc (M + 2) (s - 1) then (hzo_mid h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_topTau_skip_alpha1 (D := ctx.D) hM3 hs hsum0 hone
    hn_val ctx.hm (ctx.hS_rest K_max) (ctx.arrows_F_red hK) ctx.hIH (ctx.targetLFam_F_red_lt hK hnt)
    αf βf
    (fun h hh => by
      simp only [αf, βf, dif_pos hh]
      exact ⟨(hzo_mid h hh).choose_spec.choose_spec.1, (hzo_mid h hh).choose_spec.choose_spec.2.1⟩)
    (fun h hh => by
      have hnot : h ∉ Finset.Icc (M + 2) (s - 1) := by
        simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hnot, dif_pos hh]
      exact (hhi h hh).choose_spec.choose_spec.1)
  change (∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_max) h) + tauAB ctx.H α₀ β₀ +
    (∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤
    ctx.H.edgeSet.ncard + (if M = 3 then 1 else M / 2 + 1) at hpeel
  have hht_mem : h_t ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hht_lo, hht_hi⟩
  have hlow_sum : (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + S_rem ≤
      M * ctx.Δ + ∑ h ∈ Finset.Icc 1 M, layerW (ctx.F_red K_max) h := by
    have h1 := Finset.add_sum_erase (Finset.Icc 1 M) (fun h => layerW ctx.F h) hht_mem
    have h2 := Finset.add_sum_erase (Finset.Icc 1 M) (fun h => layerW (ctx.F_red K_max) h) hht_mem
    have hrest : ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW ctx.F h ≤
        (M - 1) * ctx.Δ + ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW (ctx.F_red K_max) h := by
      calc ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW ctx.F h
          ≤ ∑ h ∈ (Finset.Icc 1 M).erase h_t, (ctx.Δ + layerW (ctx.F_red K_max) h) :=
            Finset.sum_le_sum (fun h hh => hlow h (Finset.mem_of_mem_erase hh))
        _ = (M - 1) * ctx.Δ + ∑ h ∈ (Finset.Icc 1 M).erase h_t, layerW (ctx.F_red K_max) h := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
                Finset.card_erase_of_mem hht_mem, Nat.card_Icc]
            have : M + 1 - 1 - 1 = M - 1 := by omega
            rw [this]
    have hΔM : ctx.Δ + (M - 1) * ctx.Δ = M * ctx.Δ := by
      have : 1 + (M - 1) = M := by omega
      calc ctx.Δ + (M - 1) * ctx.Δ = (1 + (M - 1)) * ctx.Δ := by ring
        _ = M * ctx.Δ := by rw [this]
    omega
  have hmid_sum : ∑ h ∈ Finset.Icc (M + 2) (s - 1), layerW ctx.F h ≤
      (s - 1 - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc (M + 2) (s - 1), layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc (M + 2) (s - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo_mid h hh).choose_spec.choose_spec.2.2)
      _ = (s - 1 - (M + 1)) * ctx.Δ + ∑ h ∈ Finset.Icc (M + 2) (s - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s - 1 + 1 - (M + 2) = s - 1 - (M + 1) := by omega
          rw [this]
  have hhi_sum : (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) ≤
      (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (s + 1) ctx.D, (layerW ctx.F h + surpHi h)
        ≤ ∑ h ∈ Finset.Icc (s + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by
            have hnot : h ∉ Finset.Icc (M + 2) (s - 1) := by
              simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
            simp only [αf, βf, dif_neg hnot, dif_pos hh]
            exact (hhi h hh).choose_spec.choose_spec.2)
      _ = (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (s + 1) = ctx.D - s := by omega
          rw [this]
  have hsplit := sum_Icc_split_skip (fun h => layerW ctx.F h) (M := M + 1) (s := s) (by omega) hs hsD
  have hIccM1 : ∑ h ∈ Finset.Icc 1 (M + 1), layerW ctx.F h =
      (∑ h ∈ Finset.Icc 1 M, layerW ctx.F h) + layerW ctx.F (M + 1) := by
    have h1 : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  have hD_mul : M * ctx.Δ + 2 * ctx.Δ + (s - 1 - (M + 1)) * ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have : M + 2 + (s - 1 - (M + 1)) + (ctx.D - s) = ctx.D := by omega
    calc M * ctx.Δ + 2 * ctx.Δ + (s - 1 - (M + 1)) * ctx.Δ + (ctx.D - s) * ctx.Δ
        = (M + 2 + (s - 1 - (M + 1)) + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [this]
  have he_tot : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith
lemma triggered_k0_Fred_bounds (ctx : CaseIICtx) (hk0 : ctx.k = 0)
    {K_max : Finset (Fin ctx.N)} (hK_max : K_max ∈ ctx.Ks) {h_trig : ℕ}
    (w_trig : TrappedWitness ctx h_trig) (hK_eq : w_trig.K_star = K_max)
    (hu2 : 2 ≤ w_trig.u) (hv2 : 2 ≤ w_trig.v)
    (htrig_red : gap2Q w_trig.w_star w_trig.b_star w_trig.u < w_trig.x_u) :
    1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1 ∧
    (∀ h ∈ Finset.Icc 1 (min w_trig.u w_trig.v),
      layerW ctx.F h ≤ ctx.Δ + layerW (ctx.F_red K_max) h) ∧
    layerW ctx.F h_trig + (w_trig.w_star - gap2Q w_trig.w_star w_trig.b_star w_trig.u) ≤
      ctx.Δ + layerW (ctx.F_red K_max) h_trig := by
  obtain ⟨x₀, hx₀S, c₀, hc₀, _, _, _, _, hn_eq, hm_eq⟩ := trappedWitness_to_UV w_trig
  have hc₀_0 : c₀ = 0 := by omega
  subst hc₀_0
  simp only [hk0, add_zero, Nat.sub_zero] at hn_eq hm_eq
  set y₀ := x₀ + w_trig.W₁
  have hy₀ : y₀ ∈ ctx.S_rest K_max := by
    unfold CaseIICtx.S_rest
    rw [mem_finsetAdd_iff]
    refine ⟨x₀, hx₀S, w_trig.W₁, ?_, rfl⟩
    rw [mem_achievableSet_iff]
    refine ⟨w_trig.Ks₁, ?_, 0, Nat.zero_le _, by simp [TrappedWitness.W₁]⟩
    intro K hKm
    have hKe := w_trig.hKs₁ hKm
    rw [hK_eq, Finset.mem_erase, List.mem_toFinset] at hKe
    exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff).mpr hKe)
  have hx₀_le : x₀ ≤ ctx.d := ctx.hS x₀ hx₀S
  have hsumΔ : w_trig.W₁ + K_max.card / 2 + w_trig.W₂ + ctx.X.card = ctx.Δ := by
    have h := w_trig.hsumΔ
    change w_trig.W₁ + w_trig.K_star.card / 2 + w_trig.W₂ + ctx.X.card = ctx.Δ at h
    rwa [hK_eq] at h
  have hΔ_add := ctx.Δ_eq_Δ_rest_add hK_max
  have hw_eq : w_trig.w_star = K_max.card / 2 := by simp [TrappedWitness.w_star, hK_eq]
  have hb_eq : w_trig.b_star = bdryDef ctx.G ctx.D K_max := by simp [TrappedWitness.b_star, hK_eq]
  have hΔ_rest_eq : ctx.Δ_rest K_max = w_trig.W₁ + w_trig.W₂ + ctx.X.card := by omega
  have hxu_lo : 2 ≤ w_trig.x_u := by
    have := w_trig.hxu_lo; dsimp only [TrappedWitness.x_u, TrappedWitness.a', TrappedWitness.W₁]; omega
  have hyv_lo : 2 ≤ w_trig.y_v := w_trig.hyv_lo
  have hxu_hi : w_trig.x_u ≤ K_max.card / 2 := by
    have := w_trig.hxu_hi; rw [← hK_eq]; exact this
  have hu_hd : w_trig.u ≤ ctx.n.headD 0 :=
    le_headD_of_countGe_pos' ctx.hn (by omega : 1 ≤ countGe ctx.n w_trig.u)
  have hrem_ge := exactRemQKCount_ge_sub ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k le_rfl hu_hd
  have hred_pos : y₀ < exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k w_trig.u := by
    rw [← hw_eq, ← hb_eq] at hrem_ge ⊢
    simp only [hk0, Nat.sub_zero] at hrem_ge ⊢
    split_ifs at hrem_ge <;> omega
  have hblue_pos : ctx.d + ctx.Δ_rest K_max - y₀ < countGe ctx.m w_trig.v := by omega
  have hnt : 1 ≤ exactRemQKCount ctx.n (K_max.card / 2) (bdryDef ctx.G ctx.D K_max) ctx.k 1 :=
    lt_of_le_of_lt (Nat.zero_le y₀)
      (lt_of_lt_of_le hred_pos (exactRemQKCount_antitone ctx.n _ _ _ (by omega : 1 ≤ w_trig.u)))
  refine ⟨hnt, ?_, ?_⟩
  · intro h hh
    rcases Finset.mem_Icc.mp hh with ⟨hh1, hh_le⟩
    by_cases hW_pos : 1 ≤ layerW ctx.F h
    · obtain ⟨x, hxS, U, V, hU1, hV1, hUV, _, _, hWeq⟩ :=
        layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS hh1 hW_pos
      change layerW ctx.F h = countGe ctx.n U + countGe ctx.m V - ctx.d - 1 at hWeq
      have hU_le : U ≤ w_trig.u := by have := le_min_iff.mp hh_le; omega
      have hV_le : V ≤ w_trig.v := by have := le_min_iff.mp hh_le; omega
      have hdom := F_red_dominates_UV ctx hK_max hy₀ hred_pos hblue_pos hh1 hU1 hV1 hUV hU_le hV_le
      omega
    · omega
  · have ⟨hh2, _⟩ := w_trig.hh_bounds
    have huv := w_trig.huv
    have ⟨hWh_sub, _⟩ := w_trig.hWh_sub_Δ
    have hWh_ge : ctx.Δ < layerW ctx.F h_trig := (mem_trappedLayers_iff.mp w_trig.hhT).2 |> lt_of_le_of_lt (Nat.le_add_right _ _)
    have hdom := F_red_dominates_UV ctx hK_max hy₀ hred_pos hblue_pos
      (by omega : 1 ≤ h_trig) (by omega : 1 ≤ w_trig.u) (by omega : 1 ≤ w_trig.v)
      (by omega : w_trig.u + w_trig.v = h_trig + ctx.k + 1) le_rfl le_rfl
    rw [← hw_eq, ← hb_eq] at hdom
    split_ifs at hdom
    · omega
    · have hsub_z : w_trig.u - ctx.k = w_trig.u := by omega
      rw [hsub_z, Nat.min_eq_right (by omega)] at hdom
      omega
lemma close_or_isolate_F_rem (ctx : CaseIICtx) (hnoFB : ¬ HasFitBdry ctx)
    (hnotC1 : ¬ ∀ h ∈ Finset.Icc (ctx.T.min' ctx.hT_ne) ctx.D, IsZOCovered ctx h)
    {h_trig S_trig : ℕ} (w_trig : TrappedWitness ctx h_trig)
    (hu2 : 2 ≤ w_trig.u) (hv2 : 2 ≤ w_trig.v)
    (htrig_tau : (layerW ctx.F h_trig - ctx.Δ) + S_trig ≤ tauAB ctx.H (w_trig.u - 1) (w_trig.v - 1))
    {F_rem : Finset (List ℕ × List ℕ)}
    (hlow_uv : ∀ h ∈ Finset.Icc 1 (min w_trig.u w_trig.v), layerW ctx.F h ≤ ctx.Δ + layerW F_rem h)
    (htrig_untrap : layerW ctx.F h_trig ≤ ctx.Δ + layerW F_rem h_trig)
    (hclose_rem :
      ((∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤
        ctx.D * ctx.Δ + ctx.E_const + ∑ h ∈ Finset.Icc 1 ctx.D, layerW F_rem h) → ctx.Goal)
    (hclose_dpZ : ∀ {M : ℕ}, 1 ≤ M → M ≤ ctx.D → ∀ (αf βf : ℕ → ℕ),
      (∀ h ∈ Finset.Icc (M + 1) ctx.D,
        αf h + βf h = h - 1 ∧ (αf h = 0 ∨ βf h = 0 ∨ (Even (αf h) ∧ Even (βf h)))) →
      ((∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤
        ctx.D * ctx.Δ + ctx.E_const + (∑ h ∈ Finset.Icc 1 M, layerW F_rem h) +
          ∑ h ∈ Finset.Icc (M + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) → ctx.Goal)
    (hclose_dpAB : ∀ {M : ℕ}, 1 ≤ M → M + 1 ≤ ctx.D → ∀ (αf βf : ℕ → ℕ),
      (∀ h ∈ Finset.Icc (M + 2) ctx.D, αf h + βf h = h - 1) →
      ((∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤
        ctx.D * ctx.Δ + ctx.E_const + (∑ h ∈ Finset.Icc 1 M, layerW F_rem h) +
          ∑ h ∈ Finset.Icc (M + 2) ctx.D, tauAB ctx.H (αf h) (βf h)) → ctx.Goal)
    (hres : ∀ (h_rem : ℕ), min w_trig.u w_trig.v + 1 ≤ h_rem → h_rem ≤ ctx.D → h_rem ≠ h_trig →
      ctx.Δ + layerW F_rem h_rem < layerW ctx.F h_rem →
      (∀ h ∈ Finset.Icc 1 (h_rem - 1), layerW ctx.F h ≤ ctx.Δ + layerW F_rem h) →
      (∃ h_bad ∈ Finset.Icc h_rem ctx.D, ¬ IsZOCovered ctx h_bad) →
      (h_rem < h_trig → ctx.Δ + S_trig + ctx.Bonus < layerW ctx.F h_rem) →
      ctx.Goal) :
    ctx.Goal := by
  set h_min0 := ctx.T.min' ctx.hT_ne
  have hh_min0_T : h_min0 ∈ ctx.T := Finset.min'_mem ctx.T ctx.hT_ne
  have ⟨hmin0_ge2, hmin0_leD⟩ := (ctx.witness_of_mem_T hh_min0_T).hh_bounds
  set M₀ := h_min0 - 1
  have hlow0 : ∀ h ∈ Finset.Icc 1 M₀, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h :=
    untrapped_low_le ctx (fun h hh ht => by
      have := Finset.min'_le ctx.T h ht
      have := (Finset.mem_Icc.mp hh).2; omega)
  set Bad₀ := (Finset.Icc (M₀ + 1) ctx.D).filter (fun h => ¬ IsZOCovered ctx h)
  have hBad0_ne : Bad₀.Nonempty := by
    push Not at hnotC1
    rcases hnotC1 with ⟨h, hhI, hnotZ⟩
    exact ⟨h, Finset.mem_filter.mpr ⟨by simpa [M₀, Nat.sub_add_cancel (by omega : 1 ≤ h_min0)] using hhI, hnotZ⟩⟩
  set s₁ := Bad₀.min' hBad0_ne
  have hs₁_mem : s₁ ∈ Bad₀ := Finset.min'_mem Bad₀ hBad0_ne
  have ⟨hs₁_I, hs₁_notZ⟩ := Finset.mem_filter.mp hs₁_mem
  have ⟨hs₁_lo, hs₁_hi⟩ := Finset.mem_Icc.mp hs₁_I
  by_cases hskip_F' : s₁ < h_trig ∧ layerW ctx.F s₁ ≤ ctx.Δ + S_trig + ctx.Bonus
  · rcases hskip_F' with ⟨hs₁_lt, hs₁_pay⟩
    have hzo_mid : ∀ h ∈ Finset.Icc (M₀ + 1) (s₁ - 1), IsZOCovered ctx h := fun h hh => by
      by_contra hnz
      have ⟨hh1, hh2⟩ := Finset.mem_Icc.mp hh
      have hm : h ∈ Bad₀ := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hh1, by omega⟩, hnz⟩
      have := Finset.min'_le Bad₀ h hm; omega
    have htau_hi : ∀ h ∈ Finset.Icc (s₁ + 1) ctx.D, HasTauBound ctx h := fun h hh => by
      have ⟨hh1, hh2⟩ := Finset.mem_Icc.mp hh
      exact trig_all_hasTauBound ctx hnoFB (Finset.mem_Icc.mpr ⟨by omega, hh2⟩)
    let αf : ℕ → ℕ := fun h =>
      if h = h_trig then w_trig.u - 1
      else if h1 : h ∈ Finset.Icc (M₀ + 1) (s₁ - 1) then (hzo_mid h h1).choose
      else if h2 : h ∈ Finset.Icc (s₁ + 1) ctx.D then (htau_hi h h2).choose else 0
    let βf : ℕ → ℕ := fun h =>
      if h = h_trig then w_trig.v - 1
      else if h1 : h ∈ Finset.Icc (M₀ + 1) (s₁ - 1) then (hzo_mid h h1).choose_spec.choose
      else if h2 : h ∈ Finset.Icc (s₁ + 1) ctx.D then (htau_hi h h2).choose_spec.choose else 0
    let surp : ℕ → ℕ := fun h => if h = h_trig then S_trig else 0
    have ⟨_, htrig_leD⟩ := w_trig.hh_bounds
    have hWh_trig_gt : ctx.Δ < layerW ctx.F h_trig :=
      lt_of_le_of_lt (Nat.le_add_right _ _) (mem_trappedLayers_iff.mp w_trig.hhT).2
    refine trig_close_skip_one ctx (M := M₀) (s := s₁) (by omega) hs₁_lo hs₁_hi hlow0 αf βf surp ?_ ?_ ?_
    · intro h hh
      have hne : h ≠ h_trig := by have := (Finset.mem_Icc.mp hh).2; omega
      simp only [αf, βf, surp, if_neg hne, dif_pos hh, add_zero]
      exact (hzo_mid h hh).choose_spec.choose_spec
    · intro h hh
      by_cases heq : h = h_trig
      · subst heq
        simp only [αf, βf, surp, ↓reduceIte]
        exact ⟨by have := w_trig.huv; omega, by omega⟩
      · have hni : h ∉ Finset.Icc (M₀ + 1) (s₁ - 1) := by
          simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
        simp only [αf, βf, surp, if_neg heq, dif_neg hni, dif_pos hh, add_zero]
        exact (htau_hi h hh).choose_spec.choose_spec
    · have hmem_hi : h_trig ∈ Finset.Icc (s₁ + 1) ctx.D := Finset.mem_Icc.mpr ⟨by omega, htrig_leD⟩
      have hge : S_trig ≤ ∑ h ∈ Finset.Icc (s₁ + 1) ctx.D, surp h := by
        have := Finset.single_le_sum (f := surp) (fun _ _ => Nat.zero_le _) hmem_hi
        simpa [surp] using this
      omega
  · set T_rem := (Finset.Icc 1 ctx.D).filter (fun h => ctx.Δ + layerW F_rem h < layerW ctx.F h)
    by_cases hTrem_ne : T_rem.Nonempty
    · set h_rem := T_rem.min' hTrem_ne
      have hhrem_mem : h_rem ∈ T_rem := Finset.min'_mem T_rem hTrem_ne
      have ⟨hhrem_I, hhrem_lt⟩ := Finset.mem_filter.mp hhrem_mem
      have ⟨hhrem_1, hhrem_D⟩ := Finset.mem_Icc.mp hhrem_I
      have hhrem_gt_uv : min w_trig.u w_trig.v + 1 ≤ h_rem := by
        by_contra hle; push Not at hle
        have := hlow_uv h_rem (Finset.mem_Icc.mpr ⟨hhrem_1, by omega⟩); omega
      have hhrem_ne_trig : h_rem ≠ h_trig := by
        intro heq; rw [heq] at hhrem_lt; omega
      set M_rem := h_rem - 1
      have hMrem_ge2 : 2 ≤ M_rem := by have := le_min hu2 hv2; omega
      have hlow_rem : ∀ h ∈ Finset.Icc 1 M_rem, layerW ctx.F h ≤ ctx.Δ + layerW F_rem h := fun h hh => by
        by_contra hgt; push Not at hgt
        have hm : h ∈ T_rem := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hh).1, by have := (Finset.mem_Icc.mp hh).2; omega⟩, hgt⟩
        have := Finset.min'_le T_rem h hm; have := (Finset.mem_Icc.mp hh).2; omega
      by_cases hall_ZO_rem : ∀ h ∈ Finset.Icc h_rem ctx.D, IsZOCovered ctx h
      · have hEq_Icc : Finset.Icc (M_rem + 1) ctx.D = Finset.Icc h_rem ctx.D := by
          have : M_rem + 1 = h_rem := by omega
          rw [this]
        let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc h_rem ctx.D then (hall_ZO_rem h hh).choose else 0
        let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc h_rem ctx.D then (hall_ZO_rem h hh).choose_spec.choose else 0
        refine hclose_dpZ (M := M_rem) (by omega) (by omega) αf βf ?_ ?_
        · intro h hh; rw [hEq_Icc] at hh; simp only [αf, βf, dif_pos hh]
          have hs := (hall_ZO_rem h hh).choose_spec.choose_spec
          exact ⟨hs.1, hs.2.1⟩
        · have hlow_sum : ∑ h ∈ Finset.Icc 1 M_rem, layerW ctx.F h ≤
              M_rem * ctx.Δ + ∑ h ∈ Finset.Icc 1 M_rem, layerW F_rem h := by
            calc ∑ h ∈ Finset.Icc 1 M_rem, layerW ctx.F h
                ≤ ∑ h ∈ Finset.Icc 1 M_rem, (ctx.Δ + layerW F_rem h) := Finset.sum_le_sum hlow_rem
              _ = M_rem * ctx.Δ + ∑ h ∈ Finset.Icc 1 M_rem, layerW F_rem h := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
          have hhi_sum : ∑ h ∈ Finset.Icc (M_rem + 1) ctx.D, layerW ctx.F h ≤
              (ctx.D - M_rem) * ctx.Δ + ∑ h ∈ Finset.Icc (M_rem + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
            calc ∑ h ∈ Finset.Icc (M_rem + 1) ctx.D, layerW ctx.F h
                ≤ ∑ h ∈ Finset.Icc (M_rem + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
                  Finset.sum_le_sum (fun h hh => by
                    rw [hEq_Icc] at hh; simp only [αf, βf, dif_pos hh]
                    exact (hall_ZO_rem h hh).choose_spec.choose_spec.2.2)
              _ = (ctx.D - M_rem) * ctx.Δ + ∑ h ∈ Finset.Icc (M_rem + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
                  have : ctx.D + 1 - (M_rem + 1) = ctx.D - M_rem := by omega
                  rw [this]
          have hpart : Finset.Icc 1 ctx.D = Finset.Icc 1 M_rem ∪ Finset.Icc (M_rem + 1) ctx.D := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hd : Disjoint (Finset.Icc 1 M_rem) (Finset.Icc (M_rem + 1) ctx.D) := by
            rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
          have hW_tot : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
              (∑ h ∈ Finset.Icc 1 M_rem, layerW ctx.F h) + ∑ h ∈ Finset.Icc (M_rem + 1) ctx.D, layerW ctx.F h := by
            rw [hpart, Finset.sum_union hd]
          have hΔ_tot : M_rem * ctx.Δ + (ctx.D - M_rem) * ctx.Δ = ctx.D * ctx.Δ := by
            have : M_rem + (ctx.D - M_rem) = ctx.D := by omega
            calc M_rem * ctx.Δ + (ctx.D - M_rem) * ctx.Δ = (M_rem + (ctx.D - M_rem)) * ctx.Δ := by ring
              _ = ctx.D * ctx.Δ := by rw [this]
          have hneed := ctx.hneed
          omega
      · by_cases hskip_rem : h_rem < h_trig ∧ layerW ctx.F h_rem ≤ ctx.Δ + S_trig + ctx.Bonus
        · rcases hskip_rem with ⟨hhrem_lt_trig, hhrem_pay⟩
          have ⟨_, htrig_leD⟩ := w_trig.hh_bounds
          have hWh_trig_gt : ctx.Δ < layerW ctx.F h_trig :=
            lt_of_le_of_lt (Nat.le_add_right _ _) (mem_trappedLayers_iff.mp w_trig.hhT).2
          have hEq_hi : Finset.Icc (M_rem + 2) ctx.D = Finset.Icc (h_rem + 1) ctx.D := by
            have : M_rem + 2 = h_rem + 1 := by omega
            rw [this]
          have htau_hi : ∀ h ∈ Finset.Icc (h_rem + 1) ctx.D, HasTauBound ctx h := fun h hh => by
            have ⟨hh1, hh2⟩ := Finset.mem_Icc.mp hh
            exact trig_all_hasTauBound ctx hnoFB (Finset.mem_Icc.mpr ⟨by omega, hh2⟩)
          let αf : ℕ → ℕ := fun h =>
            if h = h_trig then w_trig.u - 1
            else if hh : h ∈ Finset.Icc (h_rem + 1) ctx.D then (htau_hi h hh).choose else 0
          let βf : ℕ → ℕ := fun h =>
            if h = h_trig then w_trig.v - 1
            else if hh : h ∈ Finset.Icc (h_rem + 1) ctx.D then (htau_hi h hh).choose_spec.choose else 0
          let surp : ℕ → ℕ := fun h => if h = h_trig then S_trig else 0
          refine hclose_dpAB (M := M_rem) (by omega) (by omega) αf βf ?_ ?_
          · intro h hh; rw [hEq_hi] at hh
            by_cases heq : h = h_trig
            · subst heq; simp only [αf, βf, ↓reduceIte]; have := w_trig.huv; omega
            · simp only [αf, βf, if_neg heq, dif_pos hh]; exact (htau_hi h hh).choose_spec.choose_spec.1
          · have hlow_sum : ∑ h ∈ Finset.Icc 1 M_rem, layerW ctx.F h ≤
                M_rem * ctx.Δ + ∑ h ∈ Finset.Icc 1 M_rem, layerW F_rem h := by
              calc ∑ h ∈ Finset.Icc 1 M_rem, layerW ctx.F h
                  ≤ ∑ h ∈ Finset.Icc 1 M_rem, (ctx.Δ + layerW F_rem h) := Finset.sum_le_sum hlow_rem
                _ = M_rem * ctx.Δ + ∑ h ∈ Finset.Icc 1 M_rem, layerW F_rem h := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
            have hhi_sum : (∑ h ∈ Finset.Icc (M_rem + 2) ctx.D, layerW ctx.F h) +
                (∑ h ∈ Finset.Icc (M_rem + 2) ctx.D, surp h) ≤
                (ctx.D - h_rem) * ctx.Δ + ∑ h ∈ Finset.Icc (M_rem + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
              rw [← Finset.sum_add_distrib]
              calc ∑ h ∈ Finset.Icc (M_rem + 2) ctx.D, (layerW ctx.F h + surp h)
                  ≤ ∑ h ∈ Finset.Icc (M_rem + 2) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
                    Finset.sum_le_sum (fun h hh => by
                      rw [hEq_hi] at hh
                      by_cases heq : h = h_trig
                      · subst heq; simp only [αf, βf, surp, ↓reduceIte]; omega
                      · simp only [αf, βf, surp, if_neg heq, dif_pos hh, add_zero]
                        exact (htau_hi h hh).choose_spec.choose_spec.2)
                _ = (ctx.D - h_rem) * ctx.Δ + ∑ h ∈ Finset.Icc (M_rem + 2) ctx.D, tauAB ctx.H (αf h) (βf h) := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
                    have : ctx.D + 1 - (M_rem + 2) = ctx.D - h_rem := by omega
                    rw [this]
            have hmem_hi : h_trig ∈ Finset.Icc (M_rem + 2) ctx.D := Finset.mem_Icc.mpr ⟨by omega, htrig_leD⟩
            have hS_le : S_trig ≤ ∑ h ∈ Finset.Icc (M_rem + 2) ctx.D, surp h := by
              have := Finset.single_le_sum (f := surp) (fun _ _ => Nat.zero_le _) hmem_hi
              simpa [surp] using this
            have hsplit := sum_Icc_split_skip (fun h => layerW ctx.F h) (M := M_rem) (s := h_rem)
              (by omega) (by omega) hhrem_D
            have hemp : Finset.Icc (M_rem + 1) (h_rem - 1) = ∅ := by
              ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
            rw [hemp, Finset.sum_empty, add_zero, ← hEq_hi] at hsplit
            have hΔ_tot : M_rem * ctx.Δ + ctx.Δ + (ctx.D - h_rem) * ctx.Δ = ctx.D * ctx.Δ := by
              have : M_rem + 1 + (ctx.D - h_rem) = ctx.D := by omega
              calc M_rem * ctx.Δ + ctx.Δ + (ctx.D - h_rem) * ctx.Δ
                  = (M_rem + 1 + (ctx.D - h_rem)) * ctx.Δ := by ring
                _ = ctx.D * ctx.Δ := by rw [this]
            have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
              have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
            omega
        · push Not at hall_ZO_rem
          exact hres h_rem hhrem_gt_uv hhrem_D hhrem_ne_trig hhrem_lt hlow_rem hall_ZO_rem
            (fun hlt => by push Not at hskip_rem; exact hskip_rem hlt)
    · refine hclose_rem ?_
      have hall_le : ∀ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤ ctx.Δ + layerW F_rem h := fun h hh => by
        by_contra hgt; push Not at hgt
        exact hTrem_ne ⟨h, Finset.mem_filter.mpr ⟨hh, hgt⟩⟩
      have hsum_le : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h ≤
          ctx.D * ctx.Δ + ∑ h ∈ Finset.Icc 1 ctx.D, layerW F_rem h := by
        calc ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h
            ≤ ∑ h ∈ Finset.Icc 1 ctx.D, (ctx.Δ + layerW F_rem h) := Finset.sum_le_sum hall_le
          _ = ctx.D * ctx.Δ + ∑ h ∈ Finset.Icc 1 ctx.D, layerW F_rem h := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      have hneed := ctx.hneed
      omega
end Erdos561
end Mod212
