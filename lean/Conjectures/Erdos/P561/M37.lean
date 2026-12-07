import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M25
import Conjectures.Erdos.P561.M27
import Conjectures.Erdos.P561.M34
import Conjectures.Erdos.P561.M35
import Conjectures.Erdos.P561.M36
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod231
open SimpleGraph Finset
open scoped Classical
namespace Erdos561
theorem fitBdry_blue_high_interior {c : CaseIICtx} {j h U V : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hu : 2≤U) (hv : 5≤V) (width : layerW c.F h=countGe c.n U+countGe c.m V-c.d-1) :
    4*layerW c.F h ≤ 4*c.X.card+3*w.w_star := by
  obtain ⟨za,zb⟩ := fitBdry_single_rest_zero w single
  have aa : w.a'=w.a := by change w.a.drop w.W₁=_; rw [za,List.drop_zero]
  have short : w.a'.length ≤ w.w_star := by
    linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have redTwo := mul_countGe_le_excessSum w.ha' (by decide : 2≤2)
  change 1*countGe w.a' 2 ≤ excessSum w.a' at redTwo
  rw [Nat.one_mul] at redTwo
  have fit := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have few : 2*countGe w.a 2 ≤ w.w_star := by
    have len := List.length_filter_le (fun x : ℕ => decide (2≤x)) w.a'
    change countGe w.a' 2 ≤ w.a'.length at len
    rw [← aa]
    omega
  have tall := fitBdry_source_parity_count top w.hmem 5
  change 2+4*countGe w.b 5 ≤ w.a.length at tall
  rw [aa] at short
  obtain ⟨i,hi,aw,bw⟩ := fitBdry_k0_witness_shift w top.hk0
  have red := countGe_antitone_nat c.n hu
  have blue := countGe_antitone_nat c.m hv
  rw [aw,ns_countGe_drop_antitone c.hn.2.2] at few
  rw [bw,ns_countGe_drop_antitone c.hm.2.2] at tall
  have valid := c.hS i hi
  omega
theorem fitBdry_double_high_interior {c : CaseIICtx} {j k h U V : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (hh : 8≤h) (u : 2≤U) (b : 2≤V) (eq : U+V=h+1)
    (width : layerW c.F h=countGe c.n U+countGe c.m V-c.d-1) :
    4*layerW c.F h ≤ 4*c.X.card+3*w.w_star := by
  by_cases tall : 5≤V
  · exact fitBdry_blue_high_interior top w o single u tall width
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2)
    (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have rev : layerW c.swap.F h=countGe c.swap.n V+countGe c.swap.m U-c.swap.d-1 := by
    rw [swap_layerW_F]
    change layerW c.F h=countGe c.m V+countGe c.n U-c.d-1
    rwa [Nat.add_comm (countGe c.m V)]
  have a := fitBdry_blue_high_interior top.swap v p single b (by omega : 5≤U) rev
  rw [swap_layerW_F,same] at a
  exact a
theorem fitBdry_width_endpoint_or_interior {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c)
    (h2 : 2≤h) :
    layerW c.F h ≤ tauAB c.G (h-1) 0 ∨ ∃ A B U V, (A,B) ∈ c.F ∧
      2≤U ∧ 2≤V ∧ U+V=h+1 ∧ 1≤countGe A U ∧ 1≤countGe B V ∧
      layerW c.F h=countGe c.n U+countGe c.m V-c.d-1 ∧
      layerW c.F h=countGe A U+countGe B V-1 := by
  by_cases empty : layerW c.F h = 0
  · exact Or.inl (empty.le.trans (Nat.zero_le _))
  obtain ⟨t,ht,U,V,hu,hv,eq,ar,bl,width⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS
    ((by decide : 1≤2).trans h2) (Nat.pos_of_ne_zero empty)
  rw [top.hk0,Nat.add_zero] at eq
  let A := c.n.drop t
  let B := c.m.drop (c.d-t)
  have mem : (A,B)∈c.F := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 ht ar bl
  obtain ⟨va,vb⟩ := c.hF_val _ mem
  have red : 1≤countGe A U := by dsimp only [A]; rw [ns_countGe_drop_antitone c.hn.2.2]; omega
  have blue : 1≤countGe B V := by dsimp only [B]; rw [ns_countGe_drop_antitone c.hm.2.2]; omega
  have W : layerW c.F h = countGe A U+countGe B V-1 := by
    change layerW c.F h = countGe c.n U+countGe c.m V-c.d-1 at width
    dsimp only [A,B]
    rw [ns_countGe_drop_antitone c.hn.2.2,ns_countGe_drop_antitone c.hm.2.2]
    have td := c.hS t ht
    omega
  by_cases u : U=1
  · have v : V=h := by omega
    rw [u,v,countGe_one_eq_length va,Nat.add_comm] at W
    exact Or.inl (W.le.trans (arrows_starForest_v1_le_tauAB vb va (arrows_symm (c.hG _ mem)) h2
      (v ▸ blue) (isValidSeq_length_pos va)))
  by_cases v : V=1
  · have up : U=h := by omega
    rw [up,v,countGe_one_eq_length vb] at W
    exact Or.inl (W.le.trans (arrows_starForest_v1_le_tauAB va vb (c.hG _ mem) h2
      (up ▸ red) (isValidSeq_length_pos vb)))
  exact Or.inr ⟨A,B,U,V,mem,by omega,by omega,eq,red,blue,width,W⟩
end Erdos561
end Mod231
section Mod232
open Finset SimpleGraph
open scoped Classical
namespace Erdos561.FitBdryDegreeBounds.Multiple
set_option maxHeartbeats 2000000 in
private theorem endpoint_caps {c : CaseIICtx} {j h : ℕ} (_top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (hh : 2≤h)
    (non : ¬IsZOCovered c h) (dom : fitBdryEndpointPays w h) (small : 2*w.b_star-2≤w.w_star) :
    2*h≤c.D+w.b_star ∧ h*(2*fitBdryEndpointDebit c h)≤w.w_star ∧
    h*(fitBdryEndpointDebit c h+(w.w_star+1-w.a'.length))≤w.w_star := by
  have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
  obtain ⟨raw,twice⟩ := fitBdry_endpoint_spec w o hh non dom
  have eq := fitBdry_open_pure_cutoff w hs hh non raw
  have pool := fitBdry_open_budget_reserve w hs hh non raw
  have count := fitBdry_countGe_le_wstar_of_not_ZO w hh non dom
  have countmass := (fitBdry_open_filtered_mul w.b' h).trans pool
  have twicesize := Nat.mul_le_mul_right (countGe w.b' h) hh
  have cap : h*countGe w.b' h≤w.w_star := by
    by_cases easy : w.b_star ≤ w.w_star+1-countGe w.b' h
    · rw [Nat.sub_eq_zero_of_le easy,Nat.add_zero] at countmass; exact countmass
    · omega
  have gt : c.Δ+tauAB c.H 0 (h-1)<layerW c.F h := lt_of_not_ge
    (fun le => non ⟨0,h-1,Nat.zero_add _,Or.inl rfl,le⟩)
  change layerW c.F h≤c.Δ+(countGe w.b' h-(w.w_star+1-w.a'.length)) at dom
  have small : fitBdryEndpointDebit c h+(w.w_star+1-w.a'.length)≤countGe w.b' h := by
    unfold fitBdryEndpointDebit; omega
  exact ⟨eq,(Nat.mul_le_mul_left h twice).trans cap,(Nat.mul_le_mul_left h small).trans cap⟩
set_option maxHeartbeats 2000000 in
private theorem self_pays {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c) (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) : fitBdryEndpointPays w j := by
  have hf := fitBdry_open_multi_compare_witness w w top.hk0
  have hv : w.v=j := by have := w.huv; have := o.hu1; omega
  rw [o.hu1,hv,countGe_one_eq_length w.ha'] at hf
  have hs : w.a'.length ≤ w.w_star := by linarith only [w.hK_card,o.hfitA,Nat.zero_le (excessSum w.a')]
  unfold fitBdryEndpointPays
  omega
set_option maxHeartbeats 2000000 in
theorem latest_charge_budget {R q B first : ℕ} {fees : ℕ→ℕ} {I : Finset ℕ}
    (lo : ∀ n∈I, 2≤n) (firstCap : 2*first≤R) (emptyPay : R/2≤B)
    (caps : ∀ h∈I, 0<fees h → h≤q ∧ h*(2*fees h)≤R ∧ h*(fees h+first)≤R)
    (budget : ∀ r∈Icc 2 q, R/r + ∑ h∈Icc 2 (r-1), R/(2*h) ≤ B) :
    first+∑ h∈I,fees h ≤ B := by
  let Z := I.filter (fun h => 0< fees h)
  have total : (∑ h∈Z,fees h)=∑ h∈I,fees h := sum_subset (filter_subset ..) (fun h hi outside => by
    by_contra! pos
    exact outside (mem_filter.mpr ⟨hi,Nat.pos_of_ne_zero pos⟩))
  rw [←total]
  by_cases ne : Z.Nonempty
  · let r:=Z.max' ne
    have hr : r∈Z := Z.max'_mem ne
    obtain ⟨ri,rp⟩ := mem_filter.mp hr
    obtain ⟨rq,_,fc⟩ := caps r ri rp
    have r2 := lo r ri
    have last := (Nat.le_div_iff_mul_le (by omega : 0<r)).mpr ((Nat.mul_comm ..) ▸ fc)
    have sub : Z.erase r ⊆ Icc 2 (r-1) := by
      intro h hh
      obtain ⟨diff,hz⟩ := mem_erase.mp hh
      have lower := lo h (mem_filter.mp hz).1
      have upper := Z.le_max' h hz
      change h≤r at upper
      exact mem_Icc.mpr ⟨lower,by omega⟩
    have left := sum_le_sum (s:=Z.erase r) (f:=fees) (g:=fun h => R/(2*h)) (fun h hh => by
      obtain ⟨hi,pos⟩ := mem_filter.mp (mem_of_mem_erase hh)
      have lower:=lo h hi
      have cap := (caps h hi pos).2.1
      apply (Nat.le_div_iff_mul_le (by omega : 0<2*h)).mpr
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using cap)
    have full := sum_le_sum_of_subset_of_nonneg (f:=fun h => R/(2*h)) sub (fun _ _ _ => Nat.zero_le _)
    have paid:=budget r (mem_Icc.mpr ⟨r2,rq⟩)
    have back := sum_erase_add Z fees hr
    omega
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty,Nat.add_zero]
    omega
noncomputable def latestCharge (W r : ℕ) : ℕ := W/r+∑h∈Icc 2 (r-1),W/(2*h)
set_option maxHeartbeats 2000000 in
theorem double_latest_matching {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (_small : c.D≤18)
    (affordable : ∀ r∈Icc 2 ((c.D+max w.b_star v.b_star)/2), latestCharge w.w_star r≤
      c.Bonus+∑ h∈Icc 2 c.D, fitBdrySplitSlack c h) : c.Goal := by
  let I:=Icc 2 c.D
  let fee := fun h => if ¬HasTauBound c h then fitBdryEndpointDebit c h else 0
  let first := layerW c.F 1-(c.Δ+matchingNum c.H)
  have eq : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2)
    (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have wb : 2*w.b_star-2≤w.w_star := by
    have side := (c.hK_bounds w.hK).1
    have deg := (c.hK_bounds w.hK).2.2.2
    change 3*w.b_star<c.D at side
    change c.D≤2*w.w_star at deg
    omega
  have vb : 2*v.b_star-2≤v.w_star := by
    have side := (c.hK_bounds v.hK).1
    have deg := (c.hK_bounds v.hK).2.2.2
    change 3*v.b_star<c.D at side
    change c.D≤2*v.w_star at deg
    omega
  have fw := fitBdry_first_matching_excess top w o
  have fv := fitBdry_first_matching_excess top.swap v p
  rw [swap_layerW_F] at fv
  change layerW c.F 1+excessSum v.a' ≤ c.Δ+matchingNum c.H+(v.w_star+1-v.a'.length) at fv
  have few : first≤w.w_star+1-w.a'.length := by dsimp only [first]; omega
  have fev : first≤v.w_star+1-v.a'.length := by dsimp only [first]; omega
  have half : 2*first≤w.w_star := by
    have A := (endpoint_caps top w o w.hh_bounds.1 o.hnotZO (self_pays top w o) wb).2.2
    have R := Nat.mul_le_mul w.hh_bounds.1 (show first≤fitBdryEndpointDebit c j+(w.w_star+1-w.a'.length) by omega)
    exact R.trans A
  have hit (h : ℕ) (hi : h∈I) (bad : ¬HasTauBound c h) :
      h≤(c.D+max w.b_star v.b_star)/2 ∧ h*(2*fee h)≤w.w_star ∧ h*(fee h+first)≤w.w_star := by
    have nh : ¬IsZOCovered c h := fun z => bad z.toHasTauBound
    have lo := (mem_Icc.mp hi).1
    have ff : fee h=fitBdryEndpointDebit c h := if_pos bad
    rw [ff]
    rcases fitBdry_uncovered_endpoint top w v o p hi bad with left|right
    · obtain ⟨cut,cap,paired⟩ := endpoint_caps top w o lo nh left wb
      exact ⟨by omega,cap,(Nat.mul_le_mul_left h (Nat.add_le_add_left few _)).trans paired⟩
    · have nz : ¬IsZOCovered c.swap h := fun zz => nh ((isZOCovered_swap_iff c h).mp zz)
      obtain ⟨cut,cap,paired⟩ := endpoint_caps top.swap v p lo nz right vb
      change 2*h≤c.D+v.b_star at cut
      have sd : fitBdryEndpointDebit c.swap h=fitBdryEndpointDebit c h := by simp only [fitBdryEndpointDebit,swap_layerW_F]; rfl
      rw [sd,eq] at cap
      rw [sd] at paired
      exact ⟨by omega,cap,(Nat.mul_le_mul_left h (Nat.add_le_add_left fev _)).trans (paired.trans_eq eq)⟩
  have in2 : 2∈Icc 2 ((c.D+max w.b_star v.b_star)/2) := mem_Icc.mpr ⟨le_rfl,by have := c.hD5; omega⟩
  have emptyPay := affordable 2 in2
  simp only [latestCharge,Nat.reduceSub,show Icc 2 1 = (∅ : Finset ℕ) by decide,sum_empty,Nat.add_zero] at emptyPay
  have pay := latest_charge_budget (fees:=fee) (I:=I) (fun _ hi => (mem_Icc.mp hi).1) half emptyPay
    (fun h hi hp => hit h hi (by by_contra! tau; simp [fee,tau] at hp)) affordable
  apply fitBdry_matching_peel_with_debits c (fitBdrySplitSlack c) fee
  · intro h hi
    by_cases zero : fitBdrySplitSlack c h=0
    · rw [zero,Nat.add_zero]
      by_cases tau : HasTauBound c h
      · obtain ⟨a,b,pair,paid⟩ := tau
        exact ⟨a,b,pair,paid.trans (Nat.le_add_right ..)⟩
      · exact ⟨0,h-1,Nat.zero_add _,by simp only [fee,if_pos tau,fitBdryEndpointDebit]; omega⟩
    · obtain ⟨a,b,pair,paid⟩ := fitBdry_positive_split_slack zero
      exact ⟨a,b,pair,paid.trans (Nat.le_add_right ..)⟩
  · change layerW c.F 1+(∑h∈I,fee h) ≤ _
    dsimp only [first] at pay
    omega
end Erdos561.FitBdryDegreeBounds.Multiple
end Mod232
section Mod233
open Finset
namespace Erdos561
private theorem source_overflow {c : CaseIICtx} {j : ℕ}
    {w z : TrappedWitness c j} (o : FitBdryOneFitOverflow w)
    (k : z.K_star = w.K_star) (hu : z.u = 1) (long : z.w_star < z.b'.length) :
    FitBdryOneFitOverflow z := by
  have vj : z.v = j := by linarith only [hu, z.huv]
  have anchor := fitBdry_open_mixed_anchor_eq z hu
  have fit : excessSum z.a' + 2 * z.a'.length ≤ z.K_star.card := by
    by_contra! nf
    have yp := z.hyv_lo
    change 2 ≤ countGe z.b' z.v at yp
    rw [vj] at yp
    have ob := caseII_u43_m_obstruction_symm z.ha z.hb z.hArr z.hK z.hKs₁ z.hh_bounds.1
      (by omega : 1 ≤ countGe z.b' j) nf
    change z.a'.length + countGe z.b' j ≤ starPackCap z.a' z.K_star.card + 1 + tauAB c.H 0 (j - 1) at ob
    rw [z.hK_card] at ob
    have pack := starPackCap_le_half z.ha' z.w_star
    exact o.hnotZO ⟨0, j - 1, Nat.zero_add _, Or.inl rfl, by omega⟩
  have large : z.K_star.card < 2 * z.b'.length + excessSum z.b' := by
    linarith only [z.hK_card, long, Nat.zero_le (excessSum z.b')]
  exact ⟨hu, fit, o.hnotZO, fun t ht => k ▸ o.hK_max t ht, large, long⟩
theorem fitBdry_extreme_supported_anchor {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length = 1)
    (hj : 3 ≤ j) (big : w.w_star + 2 ≤ countGe w.b' 2) :
    ∀ {U : ℕ}, (∃ A B : List ℕ, (A, B) ∈ c.F ∧ 1 ≤ countGe A U ∧ A.length ≤ w.w_star) →
    ∃ z : TrappedWitness c j, z.K_star = w.K_star ∧ FitBdryOneFitOverflow z ∧ 1 ≤ countGe z.a' U ∧
      gap2Q z.w_star z.b_star 2 < countGe z.b' 2 ∧
      (∀ h, w.a'.length + countGe w.b' h ≤ z.a'.length + countGe z.b' h) ∧
      (∀ h, h ≤ j → w.a'.length + countGe w.b' h = z.a'.length + countGe z.b' h) := by
  intro U src
  have bz := fitBdry_single_boundary_zero top w single
  have trig : gap2Q w.w_star w.b_star 2 < countGe w.b' 2 := by
    rw [bz, gap2Q]; omega
  by_cases pos : 1 ≤ countGe w.a' U
  · exact ⟨w, rfl, o, pos, trig, fun _ => le_rfl, fun _ _ => rfl⟩
  obtain ⟨A, B, mem, ap, alen⟩ := src
  obtain ⟨z1, z2⟩ := fitBdry_single_rest_zero w single
  obtain ⟨i, hi, wa, wb⟩ := fitBdry_k0_witness_shift w top.hk0
  obtain ⟨t, ht, at', bt⟩ := fitBdry_source_drops top.hk0 mem
  have adef : w.a' = c.n.drop i := by
    change w.a.drop w.W₁=_; rw [z1, List.drop_zero, wa]
  have bdef : w.b' = c.m.drop ((c.d - i) + c.X.card) := by
    change w.b.drop (w.W₂ + c.X.card)=_; rw [z2, Nat.zero_add, wb, List.drop_drop]
  have order : t ≤ i := by
    rw [at', ns_countGe_drop_antitone c.hn.2.2] at ap
    rw [adef, ns_countGe_drop_antitone c.hn.2.2] at pos
    omega
  let e := i - t
  have dif : i = t + e := by dsimp only [e]; omega
  have lens : A.length = w.a'.length + e := by
    have p := isValidSeq_length_pos w.ha'
    rw [at', adef, List.length_drop, List.length_drop]
    rw [adef, List.length_drop] at p
    omega
  have bd : B.drop c.X.card = w.b'.drop e := by
    rw [bt, bdef, List.drop_drop, List.drop_drop]
    congr 1
    have h := c.hS i hi
    omega
  have counts (h) : countGe (B.drop c.X.card) h = countGe w.b' h - e := by
    rw [bd, ns_countGe_drop_antitone w.hb'.2.2]
  have vj : w.v = j := by linarith only [w.huv, o.hu1]
  have xp : c.X.card + 2 ≤ w.a'.length := by
    have p := w.hxu_lo
    change c.X.card + 2 ≤ countGe w.a' w.u at p
    rwa [o.hu1, countGe_one_eq_length w.ha'] at p
  have yp : countGe w.b' j ≤ w.w_star - c.X.card := by
    have p := w.hyv_hi
    change countGe w.b' w.v ≤ w.w_star - c.X.card at p
    rwa [vj] at p
  have loc := fitBdry_open_mixed_anchor_eq w o.hu1
  have trapped := (mem_trappedLayers_iff.mp w.hhT).2
  have needed : w.w_star + 2 ≤ w.a'.length + countGe w.b' j := by
    have p := isValidSeq_length_pos w.ha'
    omega
  have eql : A.length + countGe (B.drop c.X.card) j = w.a'.length + countGe w.b' j := by
    rw [counts, lens]
    omega
  have ad := (c.hF_val _ mem).1
  have xa : countGe (A.drop w.W₁) w.u = A.length := by rw [z1, List.drop_zero, o.hu1, countGe_one_eq_length ad]
  have yb (h) : countGe (B.drop (w.W₂ + c.X.card)) h = countGe (B.drop c.X.card) h := by rw [z2, Nat.zero_add]
  have olda : countGe w.a' w.u = w.a'.length := by rw [o.hu1, countGe_one_eq_length w.ha']
  let z : TrappedWitness c j := {
    w with a := A, b := B, hmem := mem,
           hxu_lo := by change _ ≤ countGe (A.drop w.W₁) w.u; rw [xa]; omega
           hxu_hi := by change countGe (A.drop w.W₁) w.u ≤ w.w_star; rwa [xa]
           hyv_lo := by change _ ≤ countGe (B.drop (w.W₂ + c.X.card)) w.v; rw [yb, vj]; omega
           hyv_hi := by change countGe (B.drop (w.W₂ + c.X.card)) w.v ≤ w.w_star - c.X.card; rw [yb, vj, counts]; omega
           hWh := by
             change _ = _ + (countGe (A.drop w.W₁) w.u + countGe (B.drop (w.W₂ + c.X.card)) w.v - 1)
             rw [xa, yb, vj, eql]
             have h := w.hWh
             change _ = _ + (countGe w.a' w.u + countGe w.b' w.v - 1) at h
             rwa [olda, vj] at h
           hW'_lt := by
             change _ < countGe (A.drop w.W₁) w.u + countGe (B.drop (w.W₂ + c.X.card)) w.v - 1
             rw [xa, yb, vj, eql]
             have h := w.hW'_lt
             change _ < countGe w.a' w.u + countGe w.b' w.v - 1 at h
             rwa [olda, vj] at h }
  have az : z.a' = A := by change A.drop w.W₁ = A; rw [z1, List.drop_zero]
  have byz : z.b' = B.drop c.X.card := by change B.drop (w.W₂ + c.X.card)=_; rw [z2, Nat.zero_add]
  have bpack := (fitBdry_open_anchor_large top w o (by omega)).2.1
  have pack := (Nat.mul_le_mul_right (countGe w.b' j) hj).trans bpack
  have huge : gap2Q z.w_star z.b_star 2 < countGe z.b' 2 := by
    change gap2Q w.w_star w.b_star 2 < _
    rw [bz, gap2Q, byz, counts]
    omega
  have long := fitBdry_match_counts_single top w o hj (big.trans (Nat.le_add_left ..))
    (fitBdry_open_anchor_large top w o (by omega)).2.2.1 single
  have remaining : z.w_star < z.b'.length := by
    change w.w_star < z.b'.length
    rw [byz, bd, List.length_drop]
    omega
  refine ⟨z, rfl, source_overflow o rfl o.hu1 remaining, az ▸ ap, huge, ?_, ?_⟩
  · intro h
    rw [az, byz, counts, lens]
    omega
  · intro h hh
    rw [az, byz, counts, lens]
    have le := countGe_antitone_nat w.b' hh
    omega
theorem fitBdry_extreme_single_pure_tail {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length = 1)
    (hj : 3 ≤ j) (big : w.w_star + 2 ≤ countGe w.b' 2)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (bad : FitBdryViolatingSlice w 3)
    (tail : ∀ h ∈ Icc 4 c.D, ¬IsZOCovered c h →
      layerW c.F h + w.w_star ≤ c.Δ+(w.a'.length + countGe w.b' h - 1)) : c.Goal := by
  obtain ⟨A, B, mem, ap, _, _, alen, _⟩ := fitBdry_extreme_top_shape top w o single hj big
  obtain ⟨z, k, oz, hx, hit, pure, eqlo⟩ := fitBdry_extreme_supported_anchor top w o single hj big
    ⟨A, B, mem, ap, alen⟩
  have same : z.w_star = w.w_star := congrArg (fun K : Finset (Fin c.N) => K.card/2) k
  have purez (h : ℕ) (hh : h ∈ Icc 4 c.D) (hn : ¬IsZOCovered c h) :
      layerW c.F h + z.w_star ≤ c.Δ+(z.a'.length + countGe z.b' h - 1) := by
    rw [same]
    exact (tail h hh hn).trans (Nat.add_le_add_left (Nat.sub_le_sub_right (pure h) 1) _)
  obtain ⟨U, V, up, vp, eq, bound⟩ := fitBdry_nonZO_uv_of_noRedFB top.hk0 z hno bad.hh bad.hnotZO
  rcases (show U = 1 ∧ V = 3 ∨ U = 2 ∧ V = 2 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [countGe_one_eq_length z.ha'] at bound
    rw [same, ←eqlo 3 hj] at bound
    have hs' : w.a'.length ≤ w.w_star := by linarith only [o.hfitA, w.hK_card, Nat.zero_le (excessSum w.a')]
    have small := (fitBdry_open_multi_anchor_bound w hs' bad.hnotZO bound).1
    have gt := bad.hgt
    omega
  · exact fitBdry_open_joint_close top z oz hit hx
      (fitBdry_open_multi_two_bound (fitBdry_y2_gt_q2_ZO2 top z hno hit)) bound purez
lemma fitBdry_tau_after_isolate {N : ℕ} (G : SimpleGraph (Fin N)) (X : Finset (Fin N)) (a b : ℕ) :
    tauAB G a b ≤ tauAB (deleteVertsEdges G X) a b + X.card := by
  obtain ⟨Y, col, eq⟩ := exists_min_tauAB (deleteVertsEdges G X) a b
  have union : deleteVertsEdges (deleteVertsEdges G X) Y = deleteVertsEdges G (X∪Y) := by
    ext u v
    simp only [deleteVertsEdges, mem_union, not_or]
    tauto
  rw [union] at col
  have bound := tauAB_le_of_coloring col
  linarith only [bound, card_union_le X Y, eq]
theorem fitBdry_extreme_red_gain {c : CaseIICtx} {j M r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (single : c.Ks.length = 1) (high : 3 ≤ M)
    {A B : List ℕ} (source : (A, B) ∈ c.F) (blue : 1 ≤ countGe B 2)
    (red : gap2Q w.w_star 0 M < countGe A M)
    (raw : layerW c.F r + c.d + 1 ≤ countGe c.n M + countGe c.m 2) :
    2 * layerW c.F r + w.w_star ≤ 2 * (c.Δ+tauAB c.H (M - 1) 1) := by
  obtain ⟨s, hs, aa, bb⟩ := fitBdry_source_drops top.hk0 source
  obtain ⟨zeroA, zeroB⟩ := fitBdry_single_rest_zero w single
  have bz := fitBdry_single_boundary_zero top w single
  have rawA : countGe A M = countGe c.n M - s := by rw [aa, ns_countGe_drop_antitone c.hn.2.2]
  have rawB : countGe B 2 = countGe c.m 2 - (c.d - s) := by rw [bb, ns_countGe_drop_antitone c.hm.2.2]
  have sd := c.hS s hs
  have hits : layerW c.F r + 1 ≤ countGe A M + countGe B 2 := by omega
  have ga : countGe (A.drop w.W₁) M = countGe A M := by rw [zeroA, List.drop_zero]
  have gb : countGe (B.drop (w.W₂ + (∅ : Finset (Fin c.N)).card)) 2 = countGe B 2 := by
    rw [zeroB, card_empty, Nat.zero_add, List.drop_zero]
  have est := lemma43_q_obstruction (c.hF_val _ source).1 (c.hF_val _ source).2
    (c.hG _ source) w.hK w.hKs₁ (X:=∅) w.hbstar_deg ((by decide : 2 ≤ 3).trans high)
    (by decide : 1 ≤ 2) (ga ▸ bz ▸ red) (gb ▸ blue)
  change countGe (A.drop w.W₁) M + countGe (B.drop (w.W₂ + (∅ : Finset (Fin c.N)).card)) 2 ≤ gap2Q w.w_star w.b_star M + 1 + tauAB (deleteVertsEdges (delIntEdgesList c.G c.Ks) ∅) (M - 1) 1 at est
  rw [ga, gb, bz, deleteVertsEdges_empty] at est
  have delta := w.hsumΔ
  change w.W₁ + w.w_star + w.W₂ + c.X.card = c.Δ at delta
  rw [zeroA, zeroB, Nat.zero_add, Nat.add_zero] at delta
  have step := fitBdry_tau_after_isolate (delIntEdgesList c.G c.Ks) c.X (M - 1) 1
  change _ ≤ tauAB c.H (M - 1) 1 + c.X.card at step
  have q := gap2Q_mul_le w.w_star 0 M
  have p := (Nat.mul_le_mul_right (gap2Q w.w_star 0 M) (show 4 ≤ M + 1 by omega)).trans q
  omega
theorem fitBdry_extreme_pivot_gain {c : CaseIICtx} {j M r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (single : c.Ks.length = 1) (high : 3 ≤ M)
    {A B : List ℕ} (source : (A, B) ∈ c.F) (red : 1 ≤ countGe A M) (blue : 1 ≤ countGe B 2)
    (raw : layerW c.F r + c.d + 1 ≤ countGe c.n M + countGe c.m 2)
    (hn : ¬IsZOCovered c r) :
    3 * layerW c.F r + w.w_star ≤ 3 * (c.Δ+tauAB c.H (M - 1) 1) + 1 ∨
    (M ≤ 4 ∧ countGe A M ≤ gap2Q w.w_star 0 M ∧ countGe B 2 ≤ gap2Q w.w_star 0 2 ∧
      6 * layerW c.F r ≤ 6 * c.Δ+w.w_star) := by
  obtain ⟨i, hi, aa, bb⟩ := fitBdry_source_drops top.hk0 source
  have a : countGe A M = countGe c.n M - i := by rw [aa, ns_countGe_drop_antitone c.hn.2.2]
  have b : countGe B 2 = countGe c.m 2 - (c.d - i) := by rw [bb, ns_countGe_drop_antitone c.hm.2.2]
  have il := c.hS i hi
  have used : layerW c.F r + 1 ≤ countGe A M + countGe B 2 := by omega
  obtain ⟨za, zb⟩ := fitBdry_single_rest_zero w single
  have bound := w.hsumΔ
  change w.W₁ + w.w_star + w.W₂ + c.X.card = c.Δ at bound
  rw [za, zb, Nat.zero_add, Nat.add_zero] at bound
  have bz := fitBdry_single_boundary_zero top w single
  have qm := gap2Q_mul_le w.w_star 0 M
  have qtwo := gap2Q_mul_le w.w_star 0 2
  by_cases rlarge : gap2Q w.w_star 0 M < countGe A M
  · have gain := fitBdry_extreme_red_gain top w single high source blue rlarge raw
    left
    omega
  by_cases blarge : gap2Q w.w_star 0 2 < countGe B 2
  · left
    have ga : countGe (A.drop w.W₁) M = countGe A M := by rw [za, List.drop_zero]
    have gb : countGe (B.drop (w.W₂ + (∅ : Finset (Fin c.N)).card)) 2 = countGe B 2 := by
      rw [zb, card_empty, Nat.zero_add, List.drop_zero]
    have estimate := caseII_lemma43_q_obstruction_symm (c.hF_val _ source).1 (c.hF_val _ source).2
      (c.hG _ source) w.hK w.hKs₁ (X:=∅) w.hbstar_deg ((by decide : 1 ≤ 3).trans high)
      (by decide : 2 ≤ 2) (ga ▸ red) (gb ▸ bz ▸ blarge)
    change countGe (A.drop w.W₁) M + countGe (B.drop (w.W₂ + (∅ : Finset (Fin c.N)).card)) 2 ≤ gap2Q w.w_star w.b_star 2 + 1 + tauAB (deleteVertsEdges (delIntEdgesList c.G c.Ks) ∅) (M - 1) 1 at estimate
    rw [ga, gb, bz, deleteVertsEdges_empty] at estimate
    have step := fitBdry_tau_after_isolate (delIntEdgesList c.G c.Ks) c.X (M - 1) 1
    change _ ≤ tauAB c.H (M - 1) 1 + c.X.card at step
    omega
  right
  have strict : c.Δ < layerW c.F r := Nat.lt_of_not_ge (fun le =>
    hn ⟨0, r - 1, Nat.zero_add _, Or.inl rfl, le.trans (Nat.le_add_right ..)⟩)
  refine ⟨?_, Nat.le_of_not_gt rlarge, Nat.le_of_not_gt blarge, ?_⟩
  · by_contra! large
    have p := (Nat.mul_le_mul_right (gap2Q w.w_star 0 M) (show 6 ≤ M + 1 by omega)).trans qm
    omega
  · have p := (Nat.mul_le_mul_right (gap2Q w.w_star 0 M) (show 4 ≤ M + 1 by omega)).trans qm
    omega
end Erdos561
end Mod233
section Mod234
open Finset SimpleGraph
namespace Erdos561
theorem fitBdry_extreme_no_blue_top {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length = 1)
    (hj : 5 ≤ j) (big : w.w_star + 2 ≤ countGe w.b' 2)
    {A B : List ℕ} (mem : (A,B) ∈ c.F) (blue : 1 ≤ countGe B c.D) : False := by
  have bz := fitBdry_single_boundary_zero top w single
  have cut := fitBdry_open_anchor_cutoff w top o
  rw [bz, Nat.add_zero] at cut
  have bd : bdryDef c.G c.D w.K_star = 0 := bz
  obtain ⟨Y, dom, card⟩ := exists_min_domSet c.G w.K_star
  have band := (domNumOn_oddDegDComp_bands (c.hcomp _ w.hK).toOddDegDComp
    (by rw [bd]; omega) (by rw [bd]; omega)).2.2.2.2.1 (by omega : 10 ≤ c.D)
  change 1000 * domNumOn c.G w.K_star ≤ 572 * w.w_star + 286 + 170 * (bdryDef c.G c.D w.K_star) at band
  rw [bd, ← card] at band
  obtain ⟨za,zb⟩ := fitBdry_single_rest_zero w single
  obtain ⟨va,vb⟩ := c.hF_val _ mem
  have limit := dominating_kills_top_star_symm (by omega : 2 ≤ c.D) c.hdegG vb va
    (arrows_symm (c.hG _ mem)) w.hK w.hKs₁ c.hdegH dom.1 dom.2
  change Y.card < (A.drop (w.W₂+c.X.card)).length → countGe (B.drop w.W₁) c.D = 0 at limit
  rw [za, zb, Nat.zero_add, List.drop_zero, List.length_drop] at limit
  have small : A.length ≤ Y.card + c.X.card := by
    by_contra! large
    have := limit (by omega)
    omega
  have size := fitBdry_extreme_single_size top w o single (by omega) big
  have coeff : 4 ≤ 2*((j-1)/2) := by omega
  have xcost := Nat.mul_le_mul_right c.X.card coeff
  have bcost := Nat.mul_le_mul_right (countGe B j) coeff
  have parity := fitBdry_source_parity_count top mem j
  have loc := fitBdry_open_mixed_anchor_eq w o.hu1
  have trap := (mem_trappedLayers_iff.mp w.hhT).2
  have wide : w.w_star+2 ≤ w.a'.length + countGe w.b' j := by omega
  have bpos := blue.trans (countGe_antitone_nat B (show j≤c.D by omega))
  have apos := isValidSeq_length_pos va
  have ap := isValidSeq_length_pos w.ha'
  have bp := w.hyv_lo
  have vj : w.v=j := by linarith only [w.huv,o.hu1]
  change 2≤countGe w.b' w.v at bp
  rw [vj] at bp
  obtain ⟨i, hi, aa, bb⟩ := fitBdry_k0_witness_shift w top.hk0
  obtain ⟨t, ht, at', bt⟩ := fitBdry_source_drops top.hk0 mem
  have adef : w.a' = c.n.drop i := by change w.a.drop w.W₁=_; rw [za,List.drop_zero,aa]
  have bdef : w.b' = c.m.drop ((c.d-i)+c.X.card) := by
    change w.b.drop (w.W₂+c.X.card)=_; rw [zb,Nat.zero_add,bb,List.drop_drop]
  have aeq : w.a'.length+countGe w.b' j+c.X.card=A.length+countGe B j := by
    rw [at',List.length_drop] at apos ⊢
    rw [adef,List.length_drop] at ap ⊢
    rw [bdef,ns_countGe_drop_antitone c.hm.2.2] at bp ⊢
    rw [bt,ns_countGe_drop_antitone c.hm.2.2] at bpos ⊢
    have := c.hS t ht
    have := c.hS i hi
    omega
  omega
end Erdos561
end Mod234
section Mod235
namespace Erdos561
open Finset SimpleGraph
open scoped Classical
theorem fitBdry_partition_obstruction {c : CaseIICtx} {A B : List ℕ}
    {P : List (Finset (Fin c.N))} (pick : P.Sublist c.Ks)
    (source : (A,B)∈c.F) {u v : ℕ} (hu : 2≤u) (hv : 2≤v)
    (R : Finset (Finset (Fin c.N))) (sub : R ⊆ P.toFinset)
    (red : ∑ K ∈ R, (K.card+bdryDef c.G c.D K)/(u+1) < countGe A u)
    (blue : ∑ K ∈ P.toFinset \ R, (K.card+bdryDef c.G c.D K)/(v+1) < countGe B v) :
    countGe A u+countGe B v ≤
      (∑ K ∈ R, (K.card+bdryDef c.G c.D K)/(u+1))+
      (∑ K ∈ P.toFinset \ R, (K.card+bdryDef c.G c.D K)/(v+1))+
        1+tauAB (delIntEdgesList c.G P) (u-1) (v-1) := by
  let empty : Finset (Fin c.N) := ∅
  let Ks := empty :: P
  have no : empty∉P := by
    intro he
    have h := (c.hcomp empty (pick.subset he)).hge
    simp [empty] at h
  have erase : Ks.toFinset.erase empty=P.toFinset := by
    simp [Ks,erase_insert_eq_erase,erase_eq_of_notMem (by simpa using no : empty∉P.toFinset)]
  have eq : delIntEdgesList c.G Ks=delIntEdgesList c.G P := by
    have idem : delIntEdges c.G empty=c.G := by ext a b; simp [delIntEdges,inducedOn,empty]
    change delIntEdgesList (delIntEdges c.G empty) P=_
    rw [idem]
  have defect (K) (hk : K ∈ Ks) : ∑ x ∈ K, (delIntEdgesList c.G Ks).degree x ≤ bdryDef c.G c.D K := by
    rw [eq]
    rcases List.mem_cons.mp hk with rfl|real
    · simp [empty]
    exact sum_degree_delIntEdgesList_le_bdryDef real (c.hcomp _ (pick.subset real))
  have zero : bdryDef c.G c.D empty=0 := by simp [bdryDef,empty]
  have cap : starPackCapGe A u (empty.card-0+(noTrigBCap (bdryDef c.G c.D empty) u v-0))=0 := by
    have s := starPackCapGe_le_div A u 0
    simp at s
    simpa [empty,zero,noTrigBCap] using s
  have red' := red
  rw [← Nat.zero_add (∑ K ∈ R, (K.card+bdryDef c.G c.D K)/(u+1)), ← cap] at red'
  have est := lemma43_multi_smart (c.hF_val _ source).1 (c.hF_val _ source).2 (c.hG _ source)
    (Ks:=Ks) (K_star:=empty) (List.pairwise_cons.mpr ⟨fun K _ => Finset.disjoint_empty_left _, c.hdisj.sublist pick⟩)
    (List.mem_cons_self ..) (Ks₁:=R) (erase ▸ sub) (X:=∅) defect hu (by omega : 1≤v)
    (Nat.zero_le _) red' (by simpa only [erase,card_empty,Nat.add_zero] using blue)
  dsimp only at est
  simpa only [eq, erase, cap, card_empty,Nat.zero_add,Nat.add_zero,deleteVertsEdges_empty] using est
theorem fitBdry_split_capacities {α : Type*} [DecidableEq α] (S : Finset α)
    (q p : α → ℕ) {x y : ℕ} (red : 1 ≤ x) (blue : 1 ≤ y) :
    (∃ R ⊆ S, (∑ i ∈ R, q i) < x ∧ (∑ i ∈ S \ R, p i) < y) ∨
    ∃ i ∈ S, x+y ≤ (∑ k ∈ S, max (q k) (p k)) + min (q i) (p i) := by
  classical
  let F := S.powerset.filter (fun R => (∑ i ∈ R,q i)<x)
  have nonempty : F.Nonempty := ⟨∅,by simpa [F] using (show 0<x by omega)⟩
  obtain ⟨R,mem,maximal⟩ := exists_max_image F Finset.card nonempty
  have ⟨rs,small⟩ := mem_filter.mp mem
  have sub := mem_powerset.mp rs
  by_cases ok : (∑ i ∈ S \ R,p i)<y
  · exact Or.inl ⟨R,sub,small,ok⟩
  have rest : (S\R).Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no,sum_empty] at ok
    omega
  obtain ⟨i,hi⟩ := rest
  have ⟨si,ri⟩ := mem_sdiff.mp hi
  have cross : x ≤ (∑ z ∈ R,q z)+q i := by
    by_contra! sm
    have better : insert i R ∈ F := by
      apply mem_filter.mpr
      exact ⟨mem_powerset.mpr (insert_subset si sub),by rw [sum_insert ri,Nat.add_comm]; exact sm⟩
    have capped := maximal (insert i R) better
    rw [card_insert_of_notMem ri] at capped
    omega
  let c (k : α) := max (q k) (p k)
  have lo : (∑ k ∈ R,q k) ≤ ∑ k ∈ R,c k := sum_le_sum (fun k _ => le_max_left ..)
  have hi' : (∑ k ∈ (S\R).erase i,p k) ≤ ∑ k ∈ (S\R).erase i,c k :=
    sum_le_sum (fun k _ => le_max_right ..)
  have et := sum_erase_add (S\R) p hi
  have ec := sum_erase_add (S\R) c hi
  have split := sum_sdiff sub (f:=c)
  have add : q i+p i=c i+min (q i) (p i) := by dsimp [c]; omega
  exact Or.inr ⟨i,si,by change _ ≤ (∑ k ∈ S,c k)+_; omega⟩
theorem fitBdry_component_allocation {c : CaseIICtx} {h u v e : ℕ} (hu : 2≤u) (hv : 2≤v)
    {A B : List ℕ} (mem : (A,B)∈c.F) (red : 1≤countGe A u) (blue : 1≤countGe B v)
    (width : layerW c.F h=countGe A u+countGe B v-1)
    (overlap : ∀ K∈c.Ks, min ((K.card+bdryDef c.G c.D K)/(u+1)) ((K.card+bdryDef c.G c.D K)/(v+1)) ≤ e+1) :
    layerW c.F h+(∑ K∈c.Ks.toFinset, (K.card/2-max ((K.card+bdryDef c.G c.D K)/(u+1)) ((K.card+bdryDef c.G c.D K)/(v+1)))) ≤
      c.Δ+tauAB c.H (u-1) (v-1)+e := by
  classical
  let S := c.Ks.toFinset
  let b (K : Finset (Fin c.N)) := bdryDef c.G c.D K
  let wt (K : Finset (Fin c.N)) := K.card/2
  let q (K : Finset (Fin c.N)) := (K.card+b K)/(u+1)
  let p (K : Finset (Fin c.N)) := (K.card+b K)/(v+1)
  let cap (K : Finset (Fin c.N)) := max (q K) (p K)
  have highCap (K) (hk : K∈S) : min (q K) (p K)≤e+1 := overlap K (List.mem_toFinset.mp hk)
  have fits (K) (hk : K∈S) : cap K≤wt K := by
    have geom := c.hK_bounds (List.mem_toFinset.mp hk)
    have odd : K.card=2*wt K+1 := c.hodd _ (List.mem_toFinset.mp hk)
    have uq := Nat.mul_le_mul_right (q K) (show 3≤u+1 by omega)
    have vp := Nat.mul_le_mul_right (p K) (show 3≤v+1 by omega)
    have qle : (u+1)*q K ≤ K.card+b K := Nat.mul_div_le ..
    have ple : (v+1)*p K ≤ K.card+b K := Nat.mul_div_le ..
    change 3*b K<_ ∧ _ ∧ _ ∧ _≤2*wt K at geom
    dsimp only [cap]
    omega
  have raw : layerW c.F h ≤ (∑ K ∈ S,cap K)+e+tauAB (delIntEdgesList c.G c.Ks) (u-1) (v-1) := by
    rcases fitBdry_split_capacities S q p red blue with ⟨R,rs,rp,bp⟩|⟨i,si,comparison⟩
    · have bound := fitBdry_partition_obstruction (List.Sublist.refl _) mem hu hv R rs rp bp
      change countGe A u+countGe B v ≤ (∑ K ∈ R,q K)+(∑ K ∈ S\R,p K)+1+_ at bound
      have r : (∑ K ∈ R,q K)≤∑ K ∈ R,cap K := sum_le_sum (fun K _ => le_max_left ..)
      have l : (∑ K ∈ S\R,p K)≤∑ K ∈ S\R,cap K := sum_le_sum (fun K _ => le_max_right ..)
      have whole := sum_sdiff rs (f:=cap)
      have nonneg := Nat.zero_le e
      omega
    · change countGe A u+countGe B v ≤ (∑ K ∈ S,cap K)+min (q i) (p i) at comparison
      have := highCap i si
      omega
  have step := fitBdry_tau_after_isolate (delIntEdgesList c.G c.Ks) c.X (u-1) (v-1)
  change _ ≤ tauAB c.H (u-1) (v-1)+c.X.card at step
  let gain (K : Finset (Fin c.N)) := wt K-cap K
  have balance : (∑ K ∈ S,gain K)+(∑ K ∈ S,cap K)=∑ K ∈ S,wt K := by
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun K hk => Nat.sub_add_cancel (fits K hk))
  have mass : (∑ K ∈ S,wt K)+c.X.card=c.Δ := by
    unfold S
    rw [List.sum_toFinset _ c.hnd]
    rfl
  have cost : layerW c.F h+(∑ K ∈ S,gain K) ≤ c.Δ+tauAB c.H (u-1) (v-1)+e := by omega
  exact cost
end Erdos561
end Mod235
section Mod236
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
theorem fitBdry_eleven_mixed_pen {c : CaseIICtx} {j u v : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (A B : Finset (Fin c.N)) (a : A∈c.Ks.toFinset.erase w.K_star)
    (b : B∈(c.Ks.toFinset.erase w.K_star).erase A)
    (degree : c.D=11) (hu : 2≤u) (hv : 2≤v) (split : u+v=11)
    {L R : List ℕ} (src : (L,R)∈c.F) (red : 1≤countGe L u) (blue : 1≤countGe R v)
    (width : layerW c.F 10=countGe L u+countGe R v-1) :
    let d := if min u v=2 then 2 else 3
    let gain (K : Finset (Fin c.N)) := K.card/2-gap2Q (K.card/2) (bdryDef c.G c.D K) d
    gain w.K_star+gain A+gain B ≤ fitBdrySplitSlack c 10 +
      (2*w.w_star+4)/(if min u v=2 then 10 else 6) := by
  classical
  intro d gain
  let f := if min u v=2 then 10 else 6
  let e := (2*w.w_star+4)/f
  let num (K : Finset (Fin c.N)) := K.card+bdryDef c.G c.D K
  let cap (K : Finset (Fin c.N)) := max (num K/(u+1)) (num K/(v+1))
  have cols : d≤u ∧ d≤v := by dsimp only [d];split_ifs <;> omega
  have large : f≤u+1 ∨ f≤v+1 := by dsimp only [f];split_ifs <;> omega
  have ov K (mem : K∈c.Ks) : min (num K/(u+1)) (num K/(v+1)) ≤ e+1 := by
    have maxK := o.hK_max K mem
    have bd := top.hbdry3 K mem
    rw [w.hK_card] at maxK
    have size : num K≤2*w.w_star+4 := by dsimp only [num];omega
    have bound : num K/f≤e := Nat.div_le_div_right size
    have pos : 0<f := by dsimp only [f];split_ifs <;> decide
    rcases large with h|h
    · exact (min_le_left ..).trans ((Nat.div_le_div_left h pos).trans (Nat.le_succ_of_le bound))
    exact (min_le_right ..).trans ((Nat.div_le_div_left h pos).trans (Nat.le_succ_of_le bound))
  have raw := fitBdry_component_allocation hu hv src red blue width ov
  change layerW c.F 10+(∑ K∈c.Ks.toFinset,(K.card/2-cap K))≤c.Δ+tauAB c.H (u-1) (v-1)+e at raw
  have discount K (mem : K∈c.Ks.toFinset) : gain K≤K.card/2-cap K := by
    apply Nat.sub_le_sub_left
    have odd := c.hodd K (List.mem_toFinset.mp mem)
    change max (num K/(u+1)) (num K/(v+1)) ≤ (2*(K.card/2)+1+bdryDef c.G c.D K)/(d+1)
    rw [←odd]
    exact max_le (Nat.div_le_div_left (by omega) (by omega)) (Nat.div_le_div_left (by omega) (by omega))
  let S := c.Ks.toFinset
  have aa := mem_erase.mp a
  have bb := mem_erase.mp b
  have bx := mem_erase.mp bb.2
  have sub : {B,A,w.K_star}⊆S := insert_subset bx.2 (insert_subset aa.2 (singleton_subset_iff.mpr (List.mem_toFinset.mpr w.hK)))
  have lower := sum_le_sum_of_subset_of_nonneg (f:=gain) sub (fun _ _ _=>Nat.zero_le _)
  simp only [sum_insert (show B∉{A,w.K_star} by simp [bb.1,bx.1]),
    sum_insert (show A∉{w.K_star} by simpa using aa.1),sum_singleton] at lower
  have total := sum_le_sum (s:=S) discount
  have slack := fitBdry_split_slack (c:=c) (h:=10) (a:=u-1) (b:=v-1) (by omega)
  change _≤fitBdrySplitSlack c 10+e
  change _≤∑ K∈S,(K.card/2-cap K) at total
  change layerW c.F 10+(∑ K∈S,(K.card/2-cap K))≤_ at raw
  omega
end Erdos561
end Mod236
section Mod237
open Finset
open scoped Classical
namespace Erdos561
private lemma no_large_red {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 4≤j) (r4 : 4≤r) (upper : r<j) (big : w.w_star+2≤countGe w.b' 2)
    (packing : countGe w.a' 2+2≤countGe w.b' j) (area : j*countGe w.b' j≤w.w_star)
    (raw : layerW c.F r+c.d+1≤countGe c.n (r-1)+countGe c.m 2)
    (high : c.Δ<layerW c.F r) {A B : List ℕ} (mem : (A,B)∈c.F) :
    countGe A j=0 := by
  by_contra nz
  have red : 1≤countGe A j := Nat.pos_of_ne_zero nz
  obtain ⟨za,zb⟩ := fitBdry_single_rest_zero w single
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  rw [za,zb,Nat.zero_add,Nat.add_zero] at mass
  have units := fitBdry_match_counts_single top w o (by omega)
    (big.trans (Nat.le_add_left ..)) packing single
  rw [zb,Nat.zero_add] at units
  obtain ⟨i,hi,_,bw⟩ := fitBdry_k0_witness_shift w top.hk0
  have b' : w.b'=c.m.drop ((c.d-i)+c.X.card) := by
    change w.b.drop (w.W₂+c.X.card)=_
    rw [zb,Nat.zero_add,bw,List.drop_drop]
  rw [b',List.length_drop,ns_countGe_drop_antitone c.hm.2.2] at units
  rw [b',ns_countGe_drop_antitone c.hm.2.2] at big
  have nlow : w.w_star+8+3*c.X.card ≤ c.m.length-countGe c.m 2 := by omega
  obtain ⟨t,ht,aw,bw⟩ := fitBdry_source_drops top.hk0 mem
  obtain ⟨va,vb⟩ := c.hF_val _ mem
  have p : 1≤countGe A (r-1) := red.trans (countGe_antitone_nat A (by omega))
  have eqA : countGe A (r-1)+t=countGe c.n (r-1) := by
    rw [aw,ns_countGe_drop_antitone c.hn.2.2] at p ⊢; omega
  have eqB : B.length+(c.d-t)=c.m.length := by
    have bp := isValidSeq_length_pos vb
    rw [bw,List.length_drop] at bp ⊢; omega
  have tbound := c.hS t ht
  have count : 2*w.w_star+4*c.X.card+10 ≤ countGe A (r-1)+B.length := by
    omega
  have ms : (B,A)∈c.swap.F := by
    rw [show c.swap.F=c.F.image Prod.swap from shiftFam_swap c.hS]
    exact mem_image.mpr ⟨_,mem,rfl⟩
  have charge := fitBdry_source_parity_count top.swap ms (r-1)
  have two := Nat.mul_le_mul_right (countGe A (r-1)) (show 2≤2*((r-1-1)/2) by omega)
  have one : 1≤countGe B 1 := (countGe_one_eq_length vb).symm ▸ isValidSeq_length_pos vb
  have lower := layerW_singleton_ge_of_countGe va vb red one
  change countGe A j+countGe B 1-1 ≤ layerW {(A,B)} (j+1-1) at lower
  rw [Nat.add_sub_cancel,countGe_one_eq_length vb] at lower
  change countGe A j+B.length-1≤layerW {(A,B)} j at lower
  have le : layerW {(A,B)} j ≤ layerW c.F j := by
    rw [layerW_eq_sup_singleton c.hF_val j (by omega)]
    exact le_sup (f:=fun p => layerW {p} j) mem
  have loc := fitBdry_open_mixed_anchor_eq w o.hu1
  have short : w.a'.length≤w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have four := Nat.mul_le_mul_right (countGe w.b' j) hj
  have blen : B.length ≤ layerW c.F j := by omega
  have cap : 2+2*countGe A (r-1)≤B.length := by linarith only [two,charge]
  have bcap : layerW c.F j≤c.X.card+w.a'.length+countGe w.b' j := by omega
  linarith only [count,cap,blen,bcap,short,four,area,Nat.zero_le c.X.card]
theorem fitBdry_extreme_last_third {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (r4 : 4≤r) (big : w.w_star+2≤countGe w.b' 2)
    (packing : countGe w.a' 2+2≤countGe w.b' j) (area : j*countGe w.b' j≤w.w_star)
    (hno : ∀ k∈c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v≠1)
    (z : FitBdryViolatingSlice w r) :
    3*layerW c.F c.D ≤ 3*c.X.card+w.w_star := by
  have bounds := fitBdry_extreme_slice_before top w o single hj big hno z
  have j5 : 5≤j := by omega
  have cut := fitBdry_open_anchor_cutoff w top o
  rw [fitBdry_single_boundary_zero top w single,Nat.add_zero] at cut
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have mixed : ¬layerW c.F r+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' r-1) := by
    have hp := isValidSeq_length_pos w.ha'
    have hz := z.hgt
    omega
  have raw := (fitBdry_extreme_mixed_source top w o single hno z.hh z.hnotZO mixed).1
  have front := (fitBdry_extreme_mixed_frontier top w o single hj big packing hno z.hh z.hnotZO mixed).2
  have high : c.Δ<layerW c.F r := by have gt := z.hgt; omega
  by_cases empty : layerW c.F c.D=0
  · rw [empty,Nat.mul_zero]; exact Nat.zero_le _
  obtain ⟨t,ht,U,V,hu,hv,eq,ar,bl,width⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS
    (show 1≤c.D by omega) (show 1≤layerW c.F c.D by omega)
  rw [top.hk0,Nat.add_zero] at eq
  let A := c.n.drop t
  let B := c.m.drop (c.d-t)
  have mem : (A,B)∈c.F := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 ht ar bl
  have red : 1≤countGe A U := by dsimp only [A]; rw [ns_countGe_drop_antitone c.hn.2.2]; omega
  have blue : 1≤countGe B V := by dsimp only [B]; rw [ns_countGe_drop_antitone c.hm.2.2]; omega
  have u2 : 2≤U := by
    by_contra! low
    rw [show V=c.D by omega] at blue
    exact fitBdry_extreme_no_blue_top top w o single j5 big mem blue
  have v2 : 2≤V := by
    by_contra! low
    have tall := no_large_red top w o single (by omega) r4 bounds.2 big packing area raw high mem
    have pos := red.trans (countGe_antitone_nat A (show j≤U by omega))
    omega
  have ur : U<r := by
    by_contra! large
    exact front ⟨t,ht,ar.trans_le (countGe_antitone_nat c.n large),bl.trans_le (countGe_antitone_nat c.m v2)⟩
  have v8 : 8≤V := by omega
  obtain ⟨za,zb⟩ := fitBdry_single_rest_zero w single
  have aa : w.a'=w.a := by change w.a.drop w.W₁=_; rw [za,List.drop_zero]
  have cap := fitBdry_source_parity_count top w.hmem 8
  change 2+6*countGe w.b 8≤w.a.length at cap
  have ra := countGe_antitone_nat c.n u2
  have rb := countGe_antitone_nat c.m v8
  have ea := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have x2 := mul_countGe_le_excessSum w.ha' (by decide : 2≤2)
  change 1*countGe w.a' 2 ≤ excessSum w.a' at x2
  rw [Nat.one_mul] at x2
  have s2 : countGe w.a' 2+w.a'.length≤w.w_star := by omega
  have five := Nat.mul_le_mul_right (countGe w.b' j) j5
  obtain ⟨i,hi,aw,bw⟩ := fitBdry_k0_witness_shift w top.hk0
  have rc : countGe c.n 2≤countGe w.a' 2+i := by rw [aa,aw,ns_countGe_drop_antitone c.hn.2.2]; omega
  have bc : countGe c.m 8≤countGe w.b 8+(c.d-i) := by rw [bw,ns_countGe_drop_antitone c.hm.2.2]; omega
  rw [← aa] at cap
  have bound := c.hS i hi
  change layerW c.F c.D=countGe c.n U+countGe c.m V-c.d-1 at width
  omega
end Erdos561
end Mod237
section Mod238
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
private theorem pure_deficit {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hh : 2 ≤ h) (hn : ¬IsZOCovered c h)
    (pure : layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)) :
    2*(layerW c.F h-(c.Δ+tauAB c.H 0 (h-1)))+tauAB c.H 0 (h-1) ≤ countGe w.b' h := by
  have gt : c.Δ+tauAB c.H 0 (h-1) < layerW c.F h :=
    lt_of_not_ge (fun small => hn ⟨0,h-1,Nat.zero_add _,Or.inl rfl,small⟩)
  have sl : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have cap := fitBdry_U_bound w o.hfitA hh
  have pos := isValidSeq_length_pos w.ha'
  have H : 1 ≤ w.a'.length+countGe w.b' h := pos.trans (Nat.le_add_right ..)
  linarith only [cap,pure,Nat.sub_add_cancel H,Nat.sub_add_cancel gt.le,
    Nat.sub_add_cancel (Nat.le_succ_of_le sl),Nat.sub_le (2*(w.w_star+1-w.a'.length)) (excessSum w.a')]
private theorem close_pivot {c : CaseIICtx} {j M : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hM : 3 ≤ M) (hMD : M+1 < c.D)
    (pre : ∀ h ∈ Icc 1 M, layerW c.F h ≤ c.Δ + layerW c.F' h)
    (tail : ∀ h ∈ Icc (M+2) c.D, ¬IsZOCovered c h →
      layerW c.F h+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1))
    (income : layerW c.F (M+1)+w.w_star/2 ≤ c.Δ+tauAB c.H (M-1) 1+(c.Δ-layerW c.F c.D))
    (bonus : (if M=3 then 1 else M/2+1) ≤ c.Bonus) : c.Goal := by
  classical
  let I := Icc (M+2) c.D
  let T := I.filter (fun h => ¬IsZOCovered c h)
  let debit (h : ℕ) := layerW c.F h - (c.Δ+tauAB c.H 0 (h-1))
  have sub : T ⊆ I := filter_subset ..
  have notZO (h) (hh : h∈T) := (mem_filter.mp hh).2
  have hs : w.a'.length ≤ w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have blue : (∑ h ∈ T, countGe w.b' h) ≤ w.w_star := by
    by_cases ne : T.Nonempty
    · have sub4 : T ⊆ Icc 4 c.D := fun h hh => mem_Icc.mpr
        ⟨(by omega : 4 ≤ M+2).trans (mem_Icc.mp (sub hh)).1,(mem_Icc.mp (sub hh)).2⟩
      exact (Nat.le_add_left ..).trans (fitBdry_open_budget_sum top w hs T sub4 ne notZO
        (fun h hh => tail h (sub hh) (notZO h hh)))
    · simp only [not_nonempty_iff_eq_empty.mp ne,sum_empty,Nat.zero_le]
  have each (h) (hh : h∈T) : 2*debit h+tauAB c.H 0 (h-1) ≤ countGe w.b' h :=
    pure_deficit w o ((by omega : 2≤M+2).trans (mem_Icc.mp (sub hh)).1) (notZO h hh)
      (tail h (sub hh) (notZO h hh))
  have total := sum_le_sum each
  rw [sum_add_distrib,←Finset.mul_sum] at total
  let α := fun h => if hz : IsZOCovered c h then hz.choose else 0
  let β := fun h => if hz : IsZOCovered c h then hz.choose_spec.choose else h-1
  have spec (h) : α h+β h=h-1 ∧ (α h=0 ∨ β h=0 ∨ (Even (α h) ∧ Even (β h))) := by
    by_cases hz : IsZOCovered c h
    · simpa only [α,β,dif_pos hz] using ⟨hz.choose_spec.choose_spec.1,hz.choose_spec.choose_spec.2.1⟩
    · simp only [α,β,dif_neg hz,Nat.zero_add,true_or,and_self]
  have peel := degree_peel_sum_topTau_zero_alpha1 (D:=c.D) hM (show (M-1)+1=M by omega)
    (Or.inr rfl) c.hn c.hm c.hS' c.hH_arr c.hIH c.hF'_lt α β (fun h _ => spec h)
  change (∑ h ∈ Icc 1 M, layerW c.F' h) + tauAB c.H (M-1) 1 +
    (∑ h ∈ I, tauAB c.H (α h) (β h)) ≤ c.H.edgeSet.ncard+(if M=3 then 1 else M/2+1) at peel
  let saving (h : ℕ) := if h=c.D then c.Δ-layerW c.F h else 0
  have hi (h) (_ : h∈I) : layerW c.F h+saving h ≤ c.Δ+tauAB c.H (α h) (β h)+
      (if ¬IsZOCovered c h then debit h else 0) := by
    by_cases small : layerW c.F h ≤ c.Δ
    · unfold saving
      split_ifs <;> omega
    have noSaving : saving h=0 := by simp [saving,Nat.sub_eq_zero_of_le (le_of_not_ge small)]
    rw [noSaving,Nat.add_zero]
    by_cases hz : IsZOCovered c h
    · simpa only [α,β,dif_pos hz,if_neg (not_not_intro hz),Nat.add_zero] using hz.choose_spec.choose_spec.2.2
    · simp only [α,β,dif_neg hz,if_pos hz,debit]
      omega
  have tailSum := sum_le_sum hi
  have last : c.D ∈ I := mem_Icc.mpr ⟨hMD,le_rfl⟩
  have saved : (∑ h ∈ I, saving h) = c.Δ - layerW c.F c.D := by simp [saving,last]
  rw [sum_add_distrib,saved,sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul] at tailSum
  have size : I.card = c.D-(M+1) := by simp only [I,Nat.card_Icc];omega
  rw [size] at tailSum
  have low := sum_le_sum pre
  simp only [sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at low
  have small : 2*(∑ h ∈ T, debit h) ≤ w.w_star := (Nat.le_add_right ..).trans (total.trans blue)
  have pay : layerW c.F (M+1)+(∑ h ∈ T, debit h) ≤ c.Δ+tauAB c.H (M-1) 1+(c.Δ-layerW c.F c.D) := by
    omega
  have prod : M*c.Δ+c.Δ+(c.D-(M+1))*c.Δ=c.D*c.Δ := by
    rw [← Nat.succ_mul,← Nat.add_mul, Nat.add_sub_of_le hMD.le]
  have eq := sum_Icc_split_M_M1 (layerW c.F) (by omega : 1≤M) hMD.le
  have edges : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  have eb : c.need+c.Bonus=c.E_const := Nat.add_sub_of_le ((Nat.le_add_right ..).trans c.hneed)
  change (∑ h ∈ Icc 1 c.D, layerW c.F h)+c.need ≤ c.G.edgeSet.ncard
  change (∑ h ∈ I, layerW c.F h) + (c.Δ-layerW c.F c.D) ≤ _ + ∑ h ∈ T, debit h at tailSum
  change _ = _ + _ + ∑ h ∈ I, layerW c.F h at eq
  linarith only [eq,low,tailSum,pay,peel,edges,bonus,eb,prod]
theorem fitBdry_extreme_single_close {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hj : 3≤j) (big : w.w_star+2≤countGe w.b' 2)
    (packing : countGe w.a' 2+2≤countGe w.b' j) (area : j*countGe w.b' j≤w.w_star)
    (hno : ∀ k ∈ c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v ≠ 1)
    (z : FitBdryViolatingSlice w r) : c.Goal := by
  have bounds := fitBdry_extreme_slice_before top w o single hj big hno z
  have tail {h : ℕ} := fitBdry_extreme_unique_mixed top w o single hj big packing hno z (h := h)
  by_cases three : r=3
  · subst r
    apply fitBdry_extreme_single_pure_tail top w o single hj big hno z
    intro h hh hn
    have lo := (mem_Icc.mp hh).1
    exact tail (mem_Icc.mpr ⟨(by decide : 2≤4).trans lo,(mem_Icc.mp hh).2⟩) hn (by omega)
  let M := r-1
  have m3 : 3≤M := by dsimp [M]; omega
  have mr : M+1=r := by dsimp [M]; omega
  have short : w.a'.length≤w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have mixed : ¬ layerW c.F r+w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' r-1) := by
    intro pure
    have cap := (fitBdry_open_multi_anchor_bound w short z.hnotZO pure).1
    have gt := z.hgt
    omega
  obtain ⟨raw,t,ht,red,blue⟩ := fitBdry_extreme_mixed_source top w o single hno z.hh z.hnotZO mixed
  let A := c.n.drop t
  let B := c.m.drop (c.d-t)
  have mem : (A,B)∈c.F := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 ht red blue
  have ar : 1≤countGe A M := by
    change 1≤countGe (c.n.drop t) (r-1)
    rw [ns_countGe_drop_antitone c.hn.2.2]
    omega
  have bl : 1≤countGe B 2 := by
    change 1≤countGe (c.m.drop (c.d-t)) 2
    rw [ns_countGe_drop_antitone c.hm.2.2]
    omega
  have gain := fitBdry_extreme_pivot_gain top w single m3 mem ar bl raw z.hnotZO
  have last := fitBdry_extreme_last_third top w o single hj (by omega) big packing area hno z
  obtain ⟨za,zb⟩ := fitBdry_single_rest_zero w single
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  rw [za,zb,Nat.zero_add,Nat.add_zero] at mass
  have zero := fitBdry_single_boundary_zero top w single
  have cut := fitBdry_open_anchor_cutoff w top o
  rw [zero,Nat.add_zero] at cut
  apply close_pivot top w o m3 (by omega)
  · intro h hh
    obtain ⟨lo,hi⟩ := mem_Icc.mp hh
    exact (fitBdry_extreme_prefix_before top w o single hj big packing hno z lo (by omega)).1
  · intro h hh hn
    obtain ⟨lo,hi⟩ := mem_Icc.mp hh
    exact tail (mem_Icc.mpr ⟨by omega,hi⟩) hn (by omega)
  · rw [mr]
    rcases gain with good | ⟨_,_,_,light⟩ <;> omega
  · obtain ⟨K,hK⟩ := List.length_eq_one_iff.mp single
    have eq : w.K_star=K := by simpa only [hK,List.mem_singleton] using w.hK
    have bd : bdryDef c.G c.D K=0 := eq ▸ zero
    have credit : c.E_const=c.D/2 := by simp [CaseIICtx.E_const,hK,bd]
    have need := c.hneed_bdry
    simp only [hK,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bd,Nat.add_zero,Nat.max_zero] at need
    rw [CaseIICtx.Bonus,credit]
    split_ifs <;> omega
end Erdos561
end Mod238
section Mod239
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
private theorem support_and_cuts {N : ℕ} (H : SimpleGraph (Fin N)) (D : ℕ) :
    (univ.filter fun v : Fin N => 1 ≤ H.degree v).card + (∑ h ∈ Icc 2 D, tauAB H 0 (h-1)) ≤ 2*H.edgeSet.ncard := by
  classical
  let S h := univ.filter fun v : Fin N => h ≤ H.degree v
  have cut h (pos : 1≤h) : tauAB H 0 (h-1) ≤ (S h).card := by
    apply tauAB_le_of_coloring (U:=S h)
    apply hasABColoring_zero_left
    intro v
    by_cases mem : v∈S h
    · have zero : (deleteVertsEdges H (S h)).degree v=0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,card_eq_zero,eq_empty_iff_forall_notMem]
        intro u hu
        exact ((mem_neighborFinset ..).mp hu).2.1 mem
      omega
    have low : H.degree v < h := lt_of_not_ge (fun yes => mem (mem_filter.mpr ⟨mem_univ _,yes⟩))
    exact (degree_le_of_le (deleteVertsEdges_le ..)).trans (by omega)
  let J := insert 1 (Icc 2 D)
  have cardS h : (S h).card=∑ v : Fin N, if h≤H.degree v then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
  have each v : (∑ h ∈ J, if h≤H.degree v then 1 else 0) ≤ H.degree v := by
    rw [sum_boole,Nat.cast_id]
    have sub : J.filter (fun h => h≤H.degree v) ⊆ Icc 1 (H.degree v) := by
      intro h hh
      obtain ⟨inJ,up⟩ := mem_filter.mp hh
      exact mem_Icc.mpr ⟨(mem_insert.mp inJ).elim (fun eq => eq ▸ le_rfl) (fun hi => (by decide : 1≤2).trans (mem_Icc.mp hi).1),up⟩
    simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card sub
  have sum : (∑ h ∈ J, (S h).card) ≤ ∑ v : Fin N, H.degree v := by
    simp_rw [cardS]
    rw [sum_comm]
    exact sum_le_sum (fun v _ => each v)
  change (S 1).card+_ ≤ _
  rw [H.sum_degrees_eq_twice_card_edges,← Set.ncard_coe_finset,H.coe_edgeFinset] at sum
  rw [show J=insert 1 (Icc 2 D) from rfl,sum_insert (by simp)] at sum
  exact (Nat.add_le_add_left (sum_le_sum (fun h hi => cut h ((by decide : 1≤2).trans (mem_Icc.mp hi).1))) _).trans sum
private theorem copy_volume {N : ℕ} {B : List ℕ} (vb : IsValidSeq B)
    {R H : SimpleGraph (Fin N)} (K : Finset (Fin N))
    (D : ℕ) (copy : (starForestL B).Copy R) (inside : ∀ {x y}, R.Adj x y → (x∈K ∧ y∈K) ∨ H.Adj x y) :
    excessSum B+2*B.length+(∑ h ∈ Icc 2 D, tauAB H 0 (h-1)) ≤ K.card+2*H.edgeSet.ncard := by
  classical
  let S (T : SimpleGraph (Fin N)) := univ.filter fun v : Fin N => 1 ≤ T.degree v
  have sub : S R ⊆ K ∪ S H := by
    intro x hx
    have pos := (mem_filter.mp hx).2
    change 1 ≤ R.degree x at pos
    rw [← R.card_neighborFinset_eq_degree] at pos
    obtain ⟨y,hy⟩ := card_pos.mp pos
    have e : R.Adj x y := (mem_neighborFinset ..).mp hy
    rcases inside e with k|hh
    · exact mem_union_left _ k.1
    · apply mem_union_right _
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [← H.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨y,(mem_neighborFinset ..).mpr hh⟩
  have bound := starForest_noniso_card_le (s:=B.length) (n:=fun i => B[i]) (isValidSeq_pos vb) ⟨copy⟩
  have se := (card_le_card sub).trans (card_union_le ..)
  have each (i : Fin B.length) : B[i]+1=(B[i]-1)+2 := by have := isValidSeq_pos vb i; omega
  simp_rw [each] at bound
  rw [sum_add_distrib] at bound
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at bound
  change excessSum B + _ ≤ (S R).card at bound
  have other := support_and_cuts H D
  change (S H).card+_ ≤ _ at other
  change excessSum B+2*B.length+(∑ h ∈ Icc 2 D, tauAB H 0 (h-1)) ≤ K.card+2*H.edgeSet.ncard
  omega
private theorem greedy_volume_credit {N : ℕ} (H : SimpleGraph (Fin N)) (q D : ℕ) (qN : q ≤ N) :
    ∃ Q : Finset (Fin N), Q.card=q ∧
      ((deleteVertsEdges H Q).edgeSet.ncard ≠ 0 →
      2*q + (∑ h ∈ Icc 2 D, min q (tauAB H 0 (h-1)))+(∑ h ∈ Icc 2 D, tauAB H 0 (h-1))+2*(deleteVertsEdges H Q).edgeSet.ncard ≤ 2*H.edgeSet.ncard+(∑ h ∈ Icc 2 D, tauAB (deleteVertsEdges H Q) 0 (h-1))) := by
  obtain ⟨Q,ds,size,n,edges,deg,cut⟩ := greedy_maxDeg_peel H q qN
  refine ⟨Q,size,fun present => ?_⟩
  let R := deleteVertsEdges H Q
  have ex : ∃ x, 1 ≤ R.degree x := by
    by_contra! hn
    have zero : R=⊥ := by
      apply le_antisymm _ bot_le
      intro x y e
      have pos := (R.degree_pos_iff_exists_adj x).mpr ⟨y,e⟩
      exact (not_lt_of_ge pos (hn x)).elim
    change R.edgeSet.ncard ≠ 0 at present
    simp [zero] at present
  obtain ⟨x,hx⟩ := ex
  have positive (d) (hd : d ∈ ds) : 1 ≤ d := hx.trans (deg d hd x)
  have credit h (hh : h ∈ Icc 2 D) : min q (tauAB H 0 (h-1)) ≤ countGe ds h := by
    by_cases all : ∀ d ∈ ds, h ≤ d
    · have eq : countGe ds h=q := by
        change (ds.filter _).length=_
        rw [List.filter_eq_self.mpr (fun d hd => decide_eq_true (all d hd)),n]
      rw [eq]; exact min_le_left ..
    · push Not at all
      obtain ⟨d,hd,lt⟩ := all
      have small : tauAB R 0 (h-1)=0 := tauAB_eq_zero_of_hasABColoring
        (hasABColoring_zero_left (fun v => (deg d hd v).trans (by omega)))
      have bound := cut h (mem_Icc.mp hh).1
      change _ ≤ _+tauAB R 0 (h-1) at bound
      rw [small,Nat.add_zero,List.countP_eq_length_filter] at bound
      exact (min_le_right ..).trans bound
  let J := Icc 2 D
  have tail := fitBdry_open_tail_degrees le_rfl (insert 1 J)
    (fun h hh => (mem_insert.mp hh).elim (fun eq => eq ▸ le_rfl)
      (fun hj => (by decide : 1≤2).trans (mem_Icc.mp hj).1)) ds
  have filt : ds.filter (fun d => decide (1≤d))=ds := List.filter_eq_self.mpr (fun d hd => decide_eq_true (positive d hd))
  have one : countGe ds 1=q := by change (ds.filter _).length=_; rw [filt,n]
  rw [sum_insert (by simp [J]),filt,one] at tail
  have total := sum_le_sum credit
  change (∑ h ∈ J, min q (tauAB H 0 (h-1))) ≤ ∑ h ∈ J, countGe ds h at total
  have full := sum_le_sum (s:=Icc 2 D) (fun h hh => cut h (mem_Icc.mp hh).1)
  simp_rw [List.countP_eq_length_filter] at full
  rw [sum_add_distrib] at full
  change (∑ h ∈ J, tauAB H 0 (h-1)) ≤ (∑ h ∈ J, countGe ds h)+(∑ h ∈ J, tauAB R 0 (h-1)) at full
  change 2*q+(∑ h ∈ J, min q (tauAB H 0 (h-1)))+(∑ h ∈ J,tauAB H 0 (h-1))+2*R.edgeSet.ncard ≤ 2*H.edgeSet.ncard+(∑ h ∈ J,tauAB R 0 (h-1))
  change H.edgeSet.ncard=ds.sum+R.edgeSet.ncard at edges
  simp only [Nat.sub_self,zero_mul,zero_add] at tail
  linarith only [tail,total,edges,one,full]
theorem fitBdry_source_volume {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) :
    2*layerW c.F 1+excessSum w.b+(∑ h ∈ Icc 2 c.D,tauAB c.H 0 (h-1))+
      (∑ h ∈ Icc 2 c.D,min (w.a'.length-c.X.card-1) (tauAB c.H 0 (h-1))) ≤
      2*(c.Δ+c.H.edgeSet.ncard)+(c.Ks.toFinset \ w.Ks₁).card := by
  classical
  let B := c.Ks.toFinset \ w.Ks₁
  let q := w.a'.length-c.X.card-1
  have short : w.a'.length≤w.w_star := by have fit := o.hfitA; rw [w.hK_card] at fit; omega
  have redLen := w.hxu_lo
  change c.X.card+2≤countGe w.a' w.u at redLen
  rw [o.hu1,countGe_one_eq_length w.ha'] at redLen
  have redDrop : w.a.length=w.W₁+w.a'.length := by
    change w.a.length=w.W₁+(w.a.drop w.W₁).length
    have low := isValidSeq_length_pos w.ha'
    change 1≤(w.a.drop w.W₁).length at low
    rw [List.length_drop] at low ⊢
    omega
  have blueDrop : w.b.length=w.W₂+c.X.card+w.b'.length := by
    change w.b.length=w.W₂+c.X.card+(w.b.drop (w.W₂+c.X.card)).length
    have low := isValidSeq_length_pos w.hb'
    change 1≤(w.b.drop (w.W₂+c.X.card)).length at low
    rw [List.length_drop] at low ⊢
    omega
  have bmass : (∑ K ∈ B,K.card/2)=w.w_star+w.W₂ := by
    have split : B=insert w.K_star ((c.Ks.toFinset.erase w.K_star) \ w.Ks₁) := by
      ext K
      simp only [B,mem_sdiff,List.mem_toFinset,mem_insert,mem_erase]
      have no : w.K_star∉w.Ks₁ := fun h => (mem_erase.mp (w.hKs₁ h)).1 rfl
      by_cases eq : K=w.K_star
      · subst K; simp [no,w.hK]
      · simp [eq]
    rw [split,sum_insert (by simp)]
    rfl
  have bsize : (B.biUnion id).card≤2*(w.w_star+w.W₂)+B.card := by
    have tr : (∑ K ∈ B, K.card)=(∑ K ∈ B,(2*(K.card/2)+1)) := by
      apply sum_congr rfl
      intro K m
      exact c.hodd K (List.mem_toFinset.mp (mem_sdiff.mp m).1)
    have sub := Finset.card_biUnion_le (s:=B) (t:=id)
    change (B.biUnion id).card≤∑ K ∈ B,K.card at sub
    rw [tr,sum_add_distrib,←mul_sum,bmass] at sub
    simpa using sub
  have size := card_le_univ w.K_star
  rw [Fintype.card_fin,w.hK_card] at size
  obtain ⟨Q,Qsize,credit⟩ := greedy_volume_credit c.H q c.D (by dsimp [q]; omega)
  let H := deleteVertsEdges c.H Q
  let R : SimpleGraph (Fin c.N) := {
    Adj x y := c.G.Adj x y ∧ ((∃ K∈B,x∈K ∧ y∈K) ∨ H.Adj x y)
    symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.imp (fun ⟨K,m,a,b⟩ => ⟨K,m,b,a⟩) SimpleGraph.Adj.symm⟩⟩
    loopless := ⟨fun _ e => c.G.loopless.irrefl _ e.1⟩ }
  have little : ¬Nonempty ((starForestL w.a).Copy (c.G \ R)) := by
    rintro ⟨C⟩
    have cover x y (e : (c.G \ R).Adj x y) :
        (∃ K∈w.Ks₁,x∈K ∧ y∈K) ∨ x∈c.X ∨ y∈c.X ∨ x∈Q ∨ y∈Q ∨
          (⊥ : SimpleGraph (Fin c.N)).Adj x y := by
      by_contra! hn
      apply e.2
      refine ⟨e.1,.inr ⟨⟨(delIntEdgesList_adj_iff ..).mpr ⟨e.1,?_⟩,hn.2.1,hn.2.2.1⟩,
        hn.2.2.2.1,hn.2.2.2.2.1⟩⟩
      intro K mem both
      by_cases red : K∈w.Ks₁
      · exact hn.1 K red both.1 both.2
      · exact e.2 ⟨e.1,.inl ⟨K,mem_sdiff.mpr ⟨List.mem_toFinset.mpr mem,red⟩,both⟩⟩
    have tooMany := blue_starForest_le_starCover w.ha cover C
    simp only [SimpleGraph.edgeSet_bot,Set.ncard_empty,add_zero] at tooMany
    change w.a.length≤w.W₁+c.X.card+Q.card at tooMany
    dsimp [q] at Qsize
    omega
  obtain ⟨copy⟩ := ((arrows_symm w.hArr) R (fun _ _ e => e.1)).resolve_right little
  have vol := copy_volume w.hb (B.biUnion id) c.D copy (fun e => e.2.imp
    (fun ⟨K,m,x,y⟩ => ⟨mem_biUnion.mpr ⟨K,m,x⟩,mem_biUnion.mpr ⟨K,m,y⟩⟩) id)
  have present := blue_starForest_le_starCover (B:=R) (Ks₂:=B) (X:=∅) (U₂:=∅) (H₂:=H) w.hb
    (fun _ _ e => e.2.imp id (fun adj => .inr (.inr (.inr (.inr adj))))) copy
  simp only [card_empty,add_zero,bmass] at present
  have long := o.ht_gt
  have ne : H.edgeSet.ncard ≠0 := by omega
  have more := credit ne
  change 2*q+_+_+2*H.edgeSet.ncard≤2*c.H.edgeSet.ncard+(∑ h ∈ Icc 2 c.D,tauAB H 0 (h-1)) at more
  have f := fitBdry_k0_W1_le w top.hk0
  have count : q+c.X.card+1=w.a'.length := by dsimp [q]; omega
  change 2*layerW c.F 1+_+_+(∑ h ∈ Icc 2 c.D,min q _)≤2*_+B.card
  omega
theorem fitBdry_single_source_volume {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1) :
    2*layerW c.F 1+excessSum w.b + (∑ h ∈ Icc 2 c.D, tauAB c.H 0 (h-1))+(∑ h ∈ Icc 2 c.D, min (w.a.length-c.X.card-1) (tauAB c.H 0 (h-1))) ≤
      2*(c.Δ+c.H.edgeSet.ncard)+1 := by
  obtain ⟨K,eq⟩ := List.length_eq_one_iff.mp single
  have ident : K=w.K_star := (List.mem_singleton.mp (eq ▸ w.hK)).symm
  subst K
  have ks : w.Ks₁=∅ := eq_empty_iff_forall_notMem.mpr (fun K mem => by
    have h := w.hKs₁ mem
    simp [eq] at h)
  have v := fitBdry_source_volume top w o
  have a : w.a'=w.a := by change w.a.drop w.W₁=_; rw [(fitBdry_single_rest_zero w single).1,List.drop_zero]
  simpa only [eq,List.toFinset_cons,List.toFinset_nil,insert_empty_eq,ks,sdiff_empty,card_singleton,a] using v
end Erdos561
end Mod239
section Mod240
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
def fitBdry_source_end (c : CaseIICtx) (h : ℕ) := layerW c.F h+c.d+1 ≤ c.n.length+countGe c.m h
lemma fitBdry_signed_endpoints {c : CaseIICtx} (top : CaseIITopData c) {h : ℕ} (lo : 1≤h)
    (pos : 0 < layerW c.F h) : fitBdry_source_end c h ∨ fitBdry_source_end c.swap h ∨
    ∃ U V, 2≤U ∧ 2≤V ∧ U+V=h+1 ∧ layerW c.F h=countGe c.n U+countGe c.m V-c.d-1 := by
  obtain ⟨t,ht,U,V,u,v,eq,red,blue,width⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS lo pos
  rw [top.hk0,Nat.add_zero] at eq
  change layerW c.F h=_ at width
  by_cases a : U=1
  · left
    have b : V=h := by omega
    rw [a,b,countGe_one_eq_length c.hn] at width
    unfold fitBdry_source_end; omega
  by_cases b : V=1
  · right; left
    have a : U=h := by omega
    rw [a,b,countGe_one_eq_length c.hm] at width
    unfold fitBdry_source_end; rw [swap_layerW_F]
    change layerW c.F h+c.d+1 ≤ c.m.length+countGe c.n h
    omega
  exact .inr (.inr ⟨U,V,by omega,by omega,eq,width⟩)
lemma fitBdry_raw_end_upper {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c) (w : TrappedWitness c j)
    (raw : fitBdry_source_end c h) : layerW c.F h+1 ≤ w.a.length+countGe w.b h := by
  obtain ⟨i,hi,aa,bb⟩ := fitBdry_k0_witness_shift w top.hk0
  rw [aa,bb,List.length_drop,ns_countGe_drop_antitone c.hm.2.2]
  have bound := c.hS i hi
  unfold fitBdry_source_end at raw
  omega
lemma fitBdry_single_anchor_facts {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c) (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1) :
    w.a'=w.a ∧ w.b'=w.b.drop c.X.card ∧ c.Δ=w.w_star+c.X.card ∧
      w.a.length≤w.w_star ∧ w.w_star+2≤2*w.a.length := by
  obtain ⟨z1,z2⟩ := fitBdry_single_rest_zero w single
  have A : w.a'=w.a := by change w.a.drop w.W₁=w.a; rw [z1,List.drop_zero]
  have B : w.b'=w.b.drop c.X.card := by change w.b.drop (w.W₂+c.X.card)=_; rw [z2,zero_add]
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  simp only [z1,z2,zero_add,add_zero] at mass
  have len : w.a'.length ≤ w.w_star := by have f := o.hfitA; rw [w.hK_card] at f; omega
  have bound := fitBdry_open_multi_compare_witness w w top.hk0
  have v : w.v=j := by have := w.huv; have := o.hu1; omega
  rw [o.hu1,v,countGe_one_eq_length w.ha'] at bound
  have pack := fitBdry_open_budget_reserve w len w.hh_bounds.1 o.hnotZO bound
  rw [fitBdry_single_boundary_zero top w single,Nat.zero_sub,Nat.add_zero] at pack
  have mult := (Nat.mul_le_mul_right (countGe w.b' j) w.hh_bounds.1).trans (fitBdry_open_filtered_mul ..)
  have gt : c.Δ < layerW c.F j := lt_of_not_ge (fun le => o.hnotZO ⟨0,j-1,by omega,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩)
  refine ⟨A,B,mass.symm,A ▸ len,?_⟩
  rw [A] at bound
  change layerW c.F j+w.w_star ≤ c.Δ+(w.a.length+countGe w.b' j-1) at bound
  omega
lemma fitBdry_hits_not_zo {c : CaseIICtx} {h : ℕ} (gt : c.Δ+tauAB c.H 0 (h-1)<layerW c.F h) : ¬IsZOCovered c h := by
  rintro ⟨a,b,eq,hp,le⟩
  rcases hp with zero|zero|⟨⟨u,au⟩,⟨v,bv⟩⟩
  · subst a; simp only [zero_add] at eq; subst b; omega
  · subst b; simp only [add_zero] at eq; subst a; rw [tauAB_comm] at le; omega
  · have up := tauAB_even_even_le_tauK c.H u v
    change tauAB c.H (2*u) (2*v) ≤ tauAB c.H (2*u+2*v) 0 at up
    rw [tauAB_comm c.H (2*u+2*v) 0,show 2*u+2*v=h-1 by omega,←show a=2*u by omega,←show b=2*v by omega] at up
    omega
lemma fitBdry_source_end_pay {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c) (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1) (raw : fitBdry_source_end c h)
    (gt : c.Δ < layerW c.F h) :
    layerW c.F h ≤ c.Δ + (countGe w.b' h-(w.w_star+1-w.a'.length)) ∧
    layerW c.F h+(w.w_star+1-w.a'.length) ≤ c.Δ+countGe w.b' h := by
  have ⟨A,B,mass,len,_⟩ := fitBdry_single_anchor_facts top w o single
  have endpt := fitBdry_raw_end_upper top w raw
  rw [B,ns_countGe_drop_antitone w.hb.2.2,A]
  omega
lemma fitBdry_source_end_cost {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c) (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1) (low : 2≤h) (raw : fitBdry_source_end c h) :
    2*layerW c.F h ≤ 2*c.Δ+tauAB c.H 0 (h-1)+countGe w.b h := by
  by_cases gt : c.Δ<layerW c.F h
  · have pays := (fitBdry_source_end_pay top w o single raw gt).2
    have cap := fitBdry_U_bound w o.hfitA low
    have ⟨_,B,_,_,_⟩ := fitBdry_single_anchor_facts top w o single
    have below : countGe w.b' h≤countGe w.b h := by rw [B,ns_countGe_drop_antitone w.hb.2.2]; omega
    change countGe w.b' h ≤ 2*(w.w_star+1-w.a'.length)-excessSum w.a' +tauAB c.H 0 (h-1) at cap
    omega
  · omega
lemma fitBdry_endpoint_three {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c) (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1) (raw : fitBdry_source_end c h) (hh : 3≤h) :
    2*layerW c.F h+4 ≤ 3*w.w_star := by
  have ⟨_,_,_,len,_⟩ := fitBdry_single_anchor_facts top w o single
  have raw := fitBdry_raw_end_upper top w raw
  have count := fitBdry_source_parity_count top w.hmem 3
  change 2+2*countGe w.b 3 ≤ w.a.length at count
  have smaller := countGe_antitone_nat w.b hh
  omega
lemma fitBdry_endpoint_five {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c) (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1) (raw : fitBdry_source_end c h) (hh : 5≤h) :
    4*layerW c.F h+4 ≤ 5*w.w_star := by
  have ⟨_,_,_,len,_⟩ := fitBdry_single_anchor_facts top w o single
  have raw := fitBdry_raw_end_upper top w raw
  have count := fitBdry_source_parity_count top w.hmem 5
  change 2+4*countGe w.b 5 ≤ w.a.length at count
  have smaller := countGe_antitone_nat w.b hh
  omega
theorem fitBdry_signed_cap {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1) (hh : 3≤h) :
    layerW c.F h ≤ c.Δ+(w.a.length-c.X.card-1) := by
  obtain ⟨_,_,mass,_,half⟩ := fitBdry_single_anchor_facts top w o single
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2) (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  by_cases zero : layerW c.F h=0
  · omega
  rcases fitBdry_signed_endpoints top (by omega : 1≤h) (Nat.pos_of_ne_zero zero) with left|right|⟨u,b,lu,lb,_,raw⟩
  · have a := fitBdry_endpoint_three top w o single left hh
    omega
  · have a := fitBdry_endpoint_three top.swap v p single right hh
    rw [swap_layerW_F,same] at a; omega
  · have orig := fitBdry_match_opposite_original top w v o p single
    have un := countGe_antitone_nat c.n lu
    have bm := countGe_antitone_nat c.m lb
    omega
theorem fitBdry_signed_cap_high {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1) (hh : 8≤h) :
    4*layerW c.F h+w.w_star ≤ 4*(c.Δ+(w.a.length-c.X.card-1)) := by
  obtain ⟨_,_,mass,_,half⟩ := fitBdry_single_anchor_facts top w o single
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2) (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  by_cases zero : layerW c.F h=0
  · omega
  rcases fitBdry_signed_endpoints top (by omega : 1≤h) (Nat.pos_of_ne_zero zero) with left|right|⟨u,b,lu,lb,uv,raw⟩
  · have a := fitBdry_endpoint_five top w o single left (by omega)
    omega
  · have a := fitBdry_endpoint_five top.swap v p single right (by omega)
    rw [swap_layerW_F,same] at a; omega
  · have a := fitBdry_double_high_interior top w v o p single hh lu lb uv raw
    omega
theorem fitBdry_source_charge_area (B : List ℕ) (D : ℕ) : (∑ h ∈ Icc 2 D, countGe B h) ≤ excessSum B := by
  let M := max D B.sum
  have bound : ∀ d ∈ B, d ≤ M := by
    intro d hd
    exact (List.le_sum_of_mem hd).trans (le_max_right ..)
  have all := excessAbove_eq_sum_countGe B 1 M bound
  have sub : Icc 2 D ⊆ Icc 2 M := Icc_subset_Icc_right (le_max_left ..)
  have le := sum_le_sum_of_subset_of_nonneg (f:=countGe B) sub (fun _ _ _ => Nat.zero_le _)
  rw [← all] at le
  apply le.trans (le_of_eq ?_)
  unfold excessAbove excessSum
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp
end Erdos561
end Mod240
section Mod241
open SimpleGraph Finset
open scoped Classical
namespace Erdos561
private lemma interior_three {c : CaseIICtx} {j h U V : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1)
    (hu : 2≤U) (hv : 3≤V) (width : layerW c.F h=countGe c.n U+countGe c.m V-c.d-1) :
    4*layerW c.F h ≤ 3*w.w_star := by
  obtain ⟨aa,_,_,_,half⟩ := fitBdry_single_anchor_facts top w o single
  have fit := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
  have red := mul_countGe_le_excessSum w.ha' (by decide : 2≤2)
  change 1*countGe w.a' 2≤excessSum w.a' at red
  rw [Nat.one_mul] at red
  rw [aa] at fit red
  have charge := fitBdry_source_parity_count top w.hmem 3
  change 2+2*countGe w.b 3≤w.a.length at charge
  obtain ⟨i,hi,aw,bw⟩ := fitBdry_k0_witness_shift w top.hk0
  have nc := countGe_antitone_nat c.n hu
  have mc := countGe_antitone_nat c.m hv
  have ax : countGe c.n 2≤countGe w.a 2+i := by rw [aw,ns_countGe_drop_antitone c.hn.2.2]; omega
  have bys : countGe c.m 3≤countGe w.b 3+(c.d-i) := by rw [bw,ns_countGe_drop_antitone c.hm.2.2]; omega
  have ti := c.hS i hi
  have size := isValidSeq_length_pos w.ha
  omega
theorem fitBdry_double_single_last_eighth {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1) :
    8*layerW c.F c.D+w.w_star ≤ 8*c.Δ := by
  have mass := (fitBdry_single_anchor_facts top w o single).2.2.1
  have hd := c.hD5
  rcases fitBdry_width_endpoint_or_interior top (h:=c.D) (by omega) with endpoint | ⟨A,B,U,V,_,hu,hv,eq,_,_,width,_⟩
  · obtain ⟨_,four,defect,_⟩ := fitBdry_K_deg_props c w.hK
    obtain ⟨Q,_,dom,price⟩ := exists_dom_set_deg5 c.G w.K_star _ four defect
    have zero := fitBdry_single_boundary_zero top w single
    change bdryDef c.G c.D w.K_star=0 at zero
    rw [zero,w.hK_card] at price
    have hit (x) (mem : x ∈ w.K_star) (out : x∉Q) : 1≤degIn c.G Q x := by
      obtain ⟨y,hy,adj⟩ := (dom x mem).resolve_left out
      rw [degIn_eq_card_nbrIn]
      exact Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,adj.symm⟩⟩
    have bound := fitBdry_single_pure_tau w single Q hit (show c.D≤(c.D-1)+1 by omega)
    have empty : tauAB c.H (c.D-1) 0=0 :=
      tauAB_eq_zero_of_hasABColoring (hasABColoring_zero_right c.hdegH)
    rw [empty,Nat.add_zero] at bound
    have sz := (c.hK_bounds w.hK).2.2.1
    change 3≤w.w_star at sz
    by_cases large : 11≤w.w_star
    · omega
    · interval_cases h : w.w_star <;> omega
  · have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2)
      (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
    by_cases tall : 3≤V
    · have h := interior_three top w o single hu tall width
      omega
    · have swapped : layerW c.swap.F c.D=countGe c.swap.n V+countGe c.swap.m U-c.swap.d-1 := by
        rw [swap_layerW_F]
        change _=countGe c.m V+countGe c.n U-c.d-1
        rwa [Nat.add_comm (countGe c.m V)]
      have h := interior_three top.swap v p single hv (by omega : 3≤U) swapped
      rw [swap_layerW_F,same] at h
      omega
end Erdos561
end Mod241
section Mod242
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
lemma fitBdry_raw_end_residual {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (raw : fitBdry_source_end c h) :
    layerW c.F h+w.w_star≤c.Δ+(w.a'.length+countGe w.b' h-1) := by
  have endp := fitBdry_raw_end_upper top w raw
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  have a : w.a.length≤w.W₁+w.a'.length := by change _≤w.W₁+(w.a.drop w.W₁).length; rw [List.length_drop]; omega
  have b : countGe w.b h≤w.W₂+c.X.card+countGe w.b' h := by
    change _≤w.W₂+c.X.card+countGe (w.b.drop (w.W₂+c.X.card)) h
    rw [ns_countGe_drop_antitone w.hb.2.2]; omega
  omega
end Erdos561
end Mod242
section Mod243
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
private def pure_row {c : CaseIICtx} {j} (w : TrappedWitness c j) (h : ℕ) :=
  layerW c.F h + w.w_star ≤ c.Δ+(w.a'.length+countGe w.b' h-1)
private theorem anchor_row {c : CaseIICtx} {j} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) : pure_row w j := by
  have f := fitBdry_open_multi_compare_witness w w top.hk0
  rw [o.hu1,show w.v=j by have := w.huv; have := o.hu1; omega,countGe_one_eq_length w.ha'] at f
  exact f
private lemma tails {c : CaseIICtx} {j} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (low : c.D≤6) :
    j≤3 ∧ w.w_star+2≤2*w.a'.length ∧ (∀ h,j≤h → h*countGe w.b' h≤w.w_star) := by
  have sh : w.a'.length≤w.w_star := by have f := o.hfitA; rw [w.hK_card] at f; omega
  have bd : w.b_star≤1 := top.hbdry7 _ w.hK (by omega)
  have hj := w.hh_bounds.1
  have cut := fitBdry_open_anchor_cutoff w top o
  have src := anchor_row top w o
  have cap := fitBdry_open_budget_reserve w sh hj o.hnotZO src
  have hv := w.hyv_hi
  change countGe w.b' w.v≤w.w_star-c.X.card at hv
  rw [show w.v=j by have := w.huv; have := o.hu1; omega] at hv
  have pack : (w.b'.filter (fun x => decide (j≤x))).sum≤w.w_star := by omega
  have tail (l : List ℕ) {h t : ℕ} (ht : h≤t) :
      (l.filter (fun x => decide (t≤x))).sum≤(l.filter (fun x => decide (h≤x))).sum := by
    induction l with
    | nil => exact le_rfl
    | cons x l ih =>
      by_cases high : t≤x
      · simpa only [List.filter_cons,high,ht.trans high,decide_true,if_true,List.sum_cons,Nat.add_le_add_iff_left] using ih
      · by_cases ok : h≤x
        · simpa only [List.filter_cons,high,ok,decide_false,decide_true,Bool.false_eq_true,if_false,if_true,List.sum_cons] using ih.trans (Nat.le_add_left _ x)
        · simpa only [List.filter_cons,high,ok,decide_false,Bool.false_eq_true,if_false] using ih
  have all (h) (up : j≤h) := (fitBdry_open_filtered_mul w.b' h).trans ((tail w.b' up).trans pack)
  have two := (Nat.mul_le_mul_right (countGe w.b' j) hj).trans (all j le_rfl)
  have gt : c.Δ<layerW c.F j := by
    by_contra! le
    exact o.hnotZO ⟨0,j-1,zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩
  change layerW c.F j+w.w_star≤c.Δ+(w.a'.length+countGe w.b' j-1) at src
  exact ⟨by omega,by omega,all⟩
private theorem interior_row {c : CaseIICtx} {j h U V : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (low : c.D≤6)
    (hu : 2≤U) (hv : j≤V) (raw : layerW c.F h=countGe c.n U+countGe c.m V-c.d-1) :
    layerW c.F h≤c.Δ ∧ (3≤V → 6*layerW c.F h+w.w_star≤6*c.Δ) := by
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  by_cases empty : layerW c.F h=0
  · omega
  have bound := fitBdry_realized_width top.hk0 w (show layerW c.F h+c.d+1=countGe c.n U+countGe c.m V by omega)
  have f : w.a'.length+countGe w.a' 2≤w.w_star := by
    have sh := o.hfitA
    rw [w.hK_card] at sh
    have fit := fitBdry_Ea_lt_c w o.hu1 o.hfitA o.hnotZO
    have cnt := mul_countGe_le_excessSum w.ha' (by decide : 2≤2)
    change 1*countGe w.a' 2≤excessSum w.a' at cnt
    omega
  have u := countGe_antitone_nat w.a' hu
  obtain ⟨_,half,tail⟩ := tails top w o low
  have y := tail V hv
  have two := Nat.mul_le_mul_right (countGe w.b' V) (w.hh_bounds.1.trans hv)
  refine ⟨by omega,fun three => ?_⟩
  have := Nat.mul_le_mul_right (countGe w.b' V) three
  omega
private lemma reverse_raw {c : CaseIICtx} {h u v : ℕ}
    (raw : layerW c.F h=countGe c.n u+countGe c.m v-c.d-1) :
    layerW c.swap.F h=countGe c.swap.n v+countGe c.swap.m u-c.swap.d-1 := by
  rw [swap_layerW_F]
  change layerW c.F h=countGe c.m v+countGe c.n u-c.d-1
  rwa [Nat.add_comm (countGe c.m v)]
private lemma pure_or {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k) (o : FitBdryOneFitOverflow w)
    (p : FitBdryOneFitOverflow v) (low : c.D≤6) (hi : 2≤h) (gt : c.Δ<layerW c.F h) :
    pure_row w h ∨ pure_row v h := by
  by_cases we : h=j
  · subst h; exact .inl (anchor_row top w o)
  by_cases ve : h=k
  · subst h; exact .inr (anchor_row top.swap v p)
  rcases fitBdry_signed_endpoints top (by omega : 1≤h) (by omega : 0<layerW c.F h) with l|r|⟨u,b,lu,lb,eq,raw⟩
  · exact .inl (fitBdry_raw_end_residual top w l)
  · exact .inr (fitBdry_raw_end_residual top.swap v r)
  have uj := (tails top w o low).1
  have vk := (tails top.swap v p low).1
  by_cases tall : j≤b
  · exact ((Nat.not_lt_of_ge (interior_row top w o low lu tall raw).1) gt).elim
  have other := (interior_row top.swap v p low lb (by omega : k≤u) (reverse_raw raw)).1
  rw [swap_layerW_F] at other
  exact ((Nat.not_lt_of_ge other) gt).elim
private lemma no_violation {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w h) : ¬ pure_row w h := by
  intro eq
  have fit := o.hfitA
  rw [w.hK_card] at fit
  change layerW c.F h+w.w_star≤c.Δ+(w.a'.length+countGe w.b' h-1) at eq
  have gt := z.hgt
  omega
private lemma nonzo_cut {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k) (o : FitBdryOneFitOverflow w)
    (p : FitBdryOneFitOverflow v) (low : c.D≤6) (hi : 2≤h) (hn : ¬IsZOCovered c h) :
    h≤3 := by
  have gt : c.Δ<layerW c.F h := by
    by_contra! le
    exact hn ⟨0,h-1,zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩
  have lim {s : CaseIICtx} {i : ℕ} (t : CaseIITopData s) (a : TrappedWitness s i)
      (f : FitBdryOneFitOverflow a) (deg : s.D≤6) (nz : ¬IsZOCovered s h) (ep : pure_row a h) : h≤3 := by
    have sh : a.a'.length≤a.w_star := by have fit := f.hfitA; rw [a.hK_card] at fit; omega
    have bd : a.b_star≤1 := t.hbdry7 _ a.hK (by omega)
    have bound := fitBdry_open_pure_cutoff a sh hi nz ep
    omega
  rcases pure_or top w v o p low hi gt with l|r
  · exact lim top w o low hn l
  · exact lim top.swap v p low (fun z => hn ((isZOCovered_swap_iff c h).mp z)) r
private theorem top_pure {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c) (w : TrappedWitness c j)
    (low : c.D≤6) : 8*tauAB c.G (c.D-1) 0+w.w_star≤8*c.Δ := by
  classical
  let I := c.Ks.toFinset
  have cover (K : Finset (Fin c.N)) (hk : K∈I) :
      ∃ Q ⊆ K, 8*Q.card≤7*(K.card/2) ∧ ∀ z∈K,z∉Q → 1≤degIn c.G Q z := by
    have mem := List.mem_toFinset.mp hk
    have bd := top.hbdry7 K mem (by omega)
    obtain ⟨_,four,defect,_⟩ := fitBdry_K_deg_props c mem
    obtain ⟨Q,sub,dom,price⟩ := exists_dom_set_deg5 c.G K _ four defect
    have odd := c.hodd K mem
    have sz := (c.hK_bounds mem).2.2.1
    refine ⟨Q,sub,?_,?_⟩
    · by_cases large : 12≤K.card/2
      · omega
      · interval_cases h : K.card/2 <;> omega
    · intro z hz nz
      obtain ⟨v,hv,adj⟩ := (dom z hz).resolve_left nz
      rw [degIn_eq_card_nbrIn]
      exact Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,adj.symm⟩⟩
  let part (K : Finset (Fin c.N)) := if hk : K∈I then (cover K hk).choose else ∅
  let Q := I.biUnion part
  have bound (K : Finset (Fin c.N)) (hk : K∈I) : 8*(part K).card≤7*(K.card/2) := by
    simpa only [part,dif_pos hk] using (cover K hk).choose_spec.2.1
  have kept K (m : K∈c.Ks) z (hz : z∈K) (nz : z∉Q) : 1≤degIn c.G Q z := by
    have hk : K∈I := List.mem_toFinset.mpr m
    have sub : part K ⊆ Q := fun x hx => mem_biUnion.mpr ⟨K,hk,hx⟩
    have within : z∉part K := fun yes => nz (sub yes)
    simp only [part,dif_pos hk] at within
    have get := (cover K hk).choose_spec.2.2 z hz within
    apply get.trans (card_le_card (filter_subset_filter _ ?_))
    simpa only [part,dif_pos hk] using sub
  have d := c.hD5
  have tau := fitBdry_component_pure_tau Q kept (h:=c.D-1) (by omega)
  have zero : tauAB c.H (c.D-1) 0=0 := tauAB_eq_zero_of_hasABColoring (hasABColoring_zero_right c.hdegH)
  rw [zero,Nat.add_zero] at tau
  have size := sum_le_sum bound
  rw [←Finset.mul_sum,←Finset.mul_sum] at size
  have sz := card_biUnion_le (s:=I) (t:=part)
  have included : w.w_star≤∑ K∈I,K.card/2 :=
    single_le_sum (f:=fun K : Finset (Fin c.N) => K.card/2) (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr w.hK)
  have mass : (∑ K∈I,K.card/2)+c.X.card=c.Δ := by rw [List.sum_toFinset _ c.hnd]; rfl
  change Q.card≤_ at sz
  omega
private theorem top_saving {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k) (o : FitBdryOneFitOverflow w)
    (p : FitBdryOneFitOverflow v) (low : c.D≤6) :
    8*layerW c.F c.D+w.w_star≤8*c.Δ := by
  have d5 := c.hD5
  have ju := (tails top w o low).1
  have ku := (tails top.swap v p low).1
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2)
    (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  rcases fitBdry_width_endpoint_or_interior top (h:=c.D) (by omega) with ep|⟨a,b,u,t,mem,lu,lt,eq,_,_,raw,_⟩
  · have bound := top_pure top w low
    omega
  · by_cases tall : 3≤t
    · have x := (interior_row top w o low lu (by omega : j≤t) raw).2 tall
      omega
    · have x := (interior_row top.swap v p low lt (by omega : k≤u) (reverse_raw raw)).2 (by omega)
      rw [swap_layerW_F,same,show c.swap.Δ=c.Δ from rfl] at x
      omega
private theorem charged {c : CaseIICtx} {j h} (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (hh : 2≤h) (hn : ¬IsZOCovered c h) (pure : pure_row w h)
    (bd : w.b_star≤1) :
    let g := layerW c.F h-c.Δ
    let d := layerW c.F h-(c.Δ+tauAB c.H 0 (h-1))
    h*(g+d)≤w.w_star ∧ (h-1)*(g+d+c.X.card)≤excessSum w.b := by
  dsimp only
  have gt : c.Δ+tauAB c.H 0 (h-1)<layerW c.F h := Nat.lt_of_not_ge
    (fun le => hn ⟨0,h-1,zero_add _,Or.inl rfl,le⟩)
  have sh : w.a'.length≤w.w_star := by have f := o.hfitA; rw [w.hK_card] at f; omega
  have cap := fitBdry_U_bound w o.hfitA hh
  change countGe w.b' h≤2*(w.w_star+1-w.a'.length)-excessSum w.a'+tauAB c.H 0 (h-1) at cap
  have pack := fitBdry_open_budget_reserve w sh hh hn pure
  have yl := fitBdry_countGe_le_wstar_of_not_ZO w hh hn (show _ by
    change layerW c.F h+w.w_star≤c.Δ+(w.a'.length+countGe w.b' h-1) at pure
    omega)
  have m := fitBdry_open_filtered_mul w.b' h
  have bound : h*countGe w.b' h≤w.w_star := by omega
  change layerW c.F h+w.w_star≤c.Δ+(w.a'.length+countGe w.b' h-1) at pure
  have pay : (layerW c.F h-c.Δ)+(layerW c.F h-(c.Δ+tauAB c.H 0 (h-1)))≤countGe w.b' h := by omega
  have full : (layerW c.F h-c.Δ)+(layerW c.F h-(c.Δ+tauAB c.H 0 (h-1)))+c.X.card≤countGe w.b h := by
    change _≤countGe (w.b.drop (w.W₂+c.X.card)) h at pay
    rw [ns_countGe_drop_antitone w.hb.2.2] at pay
    omega
  exact ⟨(Nat.mul_le_mul_left _ pay).trans bound,(Nat.mul_le_mul_left _ full).trans (mul_countGe_le_excessSum w.hb hh)⟩
set_option maxHeartbeats 800000 in
private theorem arithmetic (w X q E g₂ g₃ d₂ d₃ t₂ t₃ g₄ g₅ : ℕ)
    (h₂ : t₂+d₂=g₂) (h₃ : t₃+d₃=g₃)
    (fit : w≤2*(q+X)) (p₂ : 2*(g₂+d₂)≤w) (p₃ : 3*(g₃+d₃)≤w)
    (e₂ : g₂+d₂+X≤E) (e₃ : 2*(g₃+d₃+X)≤E) (p₄ : 4*g₄≤w) (p₅ : 5*g₅≤w) :
    4*(2*d₂+2*d₃+(t₂-q)+(t₃-q)+(g₄-q)+(g₅-q))≤4*E+w := by omega
theorem fitBdry_double_low_degree {c : CaseIICtx} {j k h r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k) (o : FitBdryOneFitOverflow w)
    (p : FitBdryOneFitOverflow v) (z : FitBdryViolatingSlice w h) (y : FitBdryViolatingSlice v r)
    (low : c.D≤6) : c.Goal := by
  let W := layerW c.F
  let T h := tauAB c.H 0 (h-1)
  let g h := W h-c.Δ
  let d h := W h-(c.Δ+T h)
  let E := max (excessSum w.b) (excessSum v.b)
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2)
    (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have nz : ¬IsZOCovered c r := fun t => y.hnotZO ((isZOCovered_swap_iff c r).mpr t)
  have hl := (mem_Icc.mp z.hh).1
  have rl := (mem_Icc.mp y.hh).1
  have first := nonzo_cut top w v o p low hl z.hnotZO
  have second := nonzo_cut top w v o p low rl nz
  have diff : h≠r := by
    rintro rfl
    have gt : c.Δ<W h := by change c.Δ<layerW c.F h; have := z.hgt; omega
    exact (pure_or top w v o p low hl gt).elim (no_violation w o z) (no_violation v p y)
  have bad (i : ℕ) (lo : 2≤ i) (up : i≤3) : ¬IsZOCovered c i := by
    rcases (show i=h ∨ i=r by omega) with e|e
    · exact e ▸ z.hnotZO
    · exact e ▸ nz
  have badrows (i : ℕ) (lo : 2≤ i) (up : i≤3) :
      c.Δ+T i<W i ∧ i*(g i+d i)≤w.w_star ∧ (i-1)*(g i+d i+c.X.card)≤E := by
    have hn := bad i lo up
    have gt : c.Δ+T i<W i := Nat.lt_of_not_ge (fun le => hn ⟨0,i-1,zero_add _,Or.inl rfl,le⟩)
    refine ⟨gt,?_⟩
    rcases pure_or top w v o p low lo (show c.Δ<W i by omega) with l|r
    · obtain ⟨a,b⟩ := charged w o lo hn l (top.hbdry7 _ w.hK (by omega))
      exact ⟨a,b.trans (le_max_left ..)⟩
    · have ns : ¬IsZOCovered c.swap i := fun z => hn ((isZOCovered_swap_iff c i).mp z)
      obtain ⟨a,b⟩ := charged v p lo ns r (top.swap.hbdry7 _ v.hK (by change c.D≤7; omega))
      simp only [swap_layerW_F,same] at a b
      exact ⟨a,b.trans (le_max_right ..)⟩
  obtain ⟨g2,p2,b2⟩ := badrows 2 (by decide) (by decide)
  obtain ⟨g3,p3,b3⟩ := badrows 3 (by decide) (by decide)
  have higher (i : ℕ) (hi : 4≤ i) : W i≤c.Δ+T i ∧ i*g i≤w.w_star := by
    have good : W i≤c.Δ+T i := by
      by_contra! gt
      have cut := nonzo_cut top w v o p low (by omega) (fitBdry_hits_not_zo gt)
      omega
    refine ⟨good,?_⟩
    by_cases gt : c.Δ<W i
    · have pay {t : CaseIICtx} {a : ℕ} (t0 : CaseIITopData t) (s : TrappedWitness t a)
          (oa : FitBdryOneFitOverflow s) (e : t.D≤6) (pr : pure_row s i) :
          i*(layerW t.F i-t.Δ)≤s.w_star := by
        have ⟨u,_,u2⟩ := tails t0 s oa e
        have sm : s.a'.length≤s.w_star := by have f := oa.hfitA; rw [s.hK_card] at f; omega
        change layerW t.F i+s.w_star≤t.Δ+(s.a'.length+countGe s.b' i-1) at pr
        exact (Nat.mul_le_mul_left i (by omega : layerW t.F i-t.Δ≤countGe s.b' i)).trans (u2 i (by omega))
      rcases pure_or top w v o p low (by omega) gt with l|r
      · exact pay top w o low l
      · simpa only [W,g,swap_layerW_F,same,show c.swap.Δ=c.Δ from rfl] using pay top.swap v p low r
    · change i*(W i-c.Δ)≤_
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt gt),mul_zero]
      exact Nat.zero_le _
  obtain ⟨good4,p4⟩ := higher 4 (by decide)
  obtain ⟨good5,p5⟩ := higher 5 (by decide)
  have finalRow := top_saving top w v o p low
  change 8*W c.D+w.w_star≤8*c.Δ at finalRow
  have d5 := c.hD5
  have ex (q : ℕ) (half : w.w_star≤2*(q+c.X.card))
      (vol : 2*W 1+E+(∑ i∈Icc 2 c.D,T i)+(∑ i∈Icc 2 c.D,min q (T i))
        ≤2*(c.Δ+c.H.edgeSet.ncard)+c.Ks.length) : c.Goal := by
    have e2 : T 2+d 2=g 2 := by dsimp [g,d]; omega
    have e3 : T 3+d 3=g 3 := by dsimp [g,d]; omega
    have deb := arithmetic _ _ _ _ _ _ _ _ _ _ _ _ e2 e3 half p2 p3
      (by omega : g 2+d 2+c.X.card≤E) (by omega : 2*(g 3+d 3+c.X.card)≤E) p4 p5
    have low2 : W 2=c.Δ+T 2+d 2 := by dsimp [d]; omega
    have low3 : W 3=c.Δ+T 3+d 3 := by dsimp [d]; omega
    have row4 : 2*W 4≤2*c.Δ+T 4+min q (T 4)+(g 4-q) := by dsimp [g]; omega
    have row5 : 2*W 5≤2*c.Δ+T 5+min q (T 5)+(g 5-q) := by dsimp [g]; omega
    have q2 : T 2≤min q (T 2)+(T 2-q) := by omega
    have q3 : T 3≤min q (T 3)+(T 3-q) := by omega
    have he : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard≤c.G.edgeSet.ncard := c.he_tot
    have nb := c.hneed
    change (∑i∈Icc 1 c.D,W i)+c.need≤c.G.edgeSet.ncard
    rw [show Icc 1 c.D=insert 1 (Icc 2 c.D) by ext i; simp only [mem_Icc,mem_insert]; omega,sum_insert (by simp)]
    rcases (show c.D=5 ∨ c.D=6 by omega) with eq|eq
    · have sum5 (f : ℕ → ℕ) : (∑ i∈Icc 2 5,f i)=f 2+f 3+f 4+f 5 := by
        rw [show Icc 2 5=({2,3,4,5} : Finset ℕ) by decide]; simp; omega
      rw [eq,sum5,sum5] at vol
      rw [eq] at finalRow he
      rw [eq,sum5]
      linarith only [vol,low2,low3,row4,q2,q3,deb,finalRow,he,nb,Nat.zero_le (g 5-q),
        Nat.zero_le (T 5),Nat.zero_le (min q (T 5))]
    · have sum6 (f : ℕ → ℕ) : (∑ i∈Icc 2 6,f i)=f 2+f 3+f 4+f 5+f 6 := by
        rw [show Icc 2 6=({2,3,4,5,6} : Finset ℕ) by decide]; simp; omega
      rw [eq,sum6,sum6] at vol
      rw [eq] at finalRow he
      rw [eq,sum6]
      linarith only [vol,low2,low3,row4,row5,q2,q3,deb,finalRow,he,nb,
        Nat.zero_le (T 6),Nat.zero_le (min q (T 6))]
  have volume {t : CaseIICtx} {a : ℕ} (t0 : CaseIITopData t) (s : TrappedWitness t a)
      (os : FitBdryOneFitOverflow s) :
      2*layerW t.F 1+excessSum s.b+(∑ i∈Icc 2 t.D,tauAB t.H 0 (i-1))+
        (∑ i∈Icc 2 t.D,min (s.a'.length-t.X.card-1) (tauAB t.H 0 (i-1)))≤
        2*(t.Δ+t.H.edgeSet.ncard)+t.Ks.length := by
    have v1 := fitBdry_source_volume t0 s os
    have n := card_le_card (sdiff_subset : t.Ks.toFinset \ s.Ks₁ ⊆ t.Ks.toFinset)
    rw [List.toFinset_card_of_nodup t.hnd] at n
    omega
  by_cases big : excessSum v.b≤excessSum w.b
  · refine ex (w.a'.length-c.X.card-1) ?_ ?_
    · have := (tails top w o low).2.1; omega
    · simpa only [E,max_eq_left big] using volume top w o
  · refine ex (v.a'.length-c.X.card-1) ?_ ?_
    · have := (tails top.swap v p low).2.1; omega
    · have z' := volume top.swap v p
      have sx : c.swap.X.card=c.X.card := rfl
      simp only [swap_layerW_F,sx] at z'
      change 2*W 1+excessSum v.b+(∑ i∈Icc 2 c.D,T i)+(∑ i∈Icc 2 c.D,min _ (T i))≤
        2*(c.Δ+c.H.edgeSet.ncard)+c.Ks.length at z'
      simpa only [E,max_eq_right (by omega : excessSum w.b≤excessSum v.b)] using z'
end Erdos561
end Mod243
section Mod244
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
private theorem three_le_sum {α : Type*} [DecidableEq α] {S : Finset α} {x y z : α}
    (hx : x∈S) (hy : y∈S.erase x) (hz : z∈(S.erase x).erase y) (f : α → ℕ) :
    f x+f y+f z≤∑ k∈S, f k := by
  have hy' := mem_erase.mp hy
  have hz' := mem_erase.mp hz
  have sub : {z,y,x}⊆S := insert_subset (mem_of_mem_erase (mem_of_mem_erase hz))
    (insert_subset hy'.2 (singleton_subset_iff.mpr hx))
  have le := sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _ => Nat.zero_le _)
  have zx := (mem_erase.mp hz'.2).1
  simp only [sum_insert (show z∉{y,x} by simp [hz'.1,zx]),
    sum_insert (show y∉{x} by simpa using hy'.1),sum_singleton] at le
  omega
private theorem pure_gain_three_of {c : CaseIICtx} {j h t a₁ b₁ mult : ℕ} (w : TrappedWitness c j)
    {A B : Finset (Fin c.N)} (a : A∈c.Ks.toFinset.erase w.K_star)
    (b : B∈(c.Ks.toFinset.erase w.K_star).erase A)
    (bigA : w.w_star/2+c.Bonus+1 < A.card/2) (bigB : w.w_star/2+c.Bonus+1 < B.card/2)
    (enough : c.D≤h-1+t)
    (cover : ∀ K∈c.Ks.toFinset, ∃ Q⊆K, a₁*Q.card≤b₁*K.card ∧ ∀ z∈K,z∉Q→t≤degIn c.G Q z)
    (rates : (a₁=8 ∧ b₁=3 ∧ mult=6) ∨ (a₁=15 ∧ b₁=7 ∧ mult=1)) :
    12*tauAB c.G (h-1) 0+mult*w.w_star ≤ 12*(c.Δ+tauAB c.H (h-1) 0)+6*(c.Bonus+1) := by
  classical
  let S := c.Ks.toFinset
  let wt (K : Finset (Fin c.N)) := K.card/2
  let part (K : Finset (Fin c.N)) := if h : K∈S then (cover K h).choose else ∅
  let Q := S.biUnion part
  have coverCard K (hk : K∈S) : a₁*(part K).card≤b₁*(2*wt K+1) := by
    have odd : K.card=2*wt K+1 := c.hodd K (List.mem_toFinset.mp hk)
    have size := (cover K hk).choose_spec.2.1
    simp only [part,dif_pos hk]
    exact size.trans_eq (congrArg (b₁*·) odd)
  have hit K (mem : K∈c.Ks) z (hz : z∈K) (away : z∉Q) : t≤degIn c.G Q z := by
    have hk : K∈S := List.mem_toFinset.mpr mem
    have sub : part K ⊆ Q := fun x hx => mem_biUnion.mpr ⟨K,hk,hx⟩
    have out : z∉part K := fun h => away (sub h)
    simp only [part,dif_pos hk] at out
    apply ((cover K hk).choose_spec.2.2 z hz out).trans (card_le_card (filter_subset_filter _ ?_))
    simpa only [part,dif_pos hk] using sub
  have tau := fitBdry_component_pure_tau Q hit enough
  let gain (K : Finset (Fin c.N)) := wt K-(part K).card
  have id K (hk : K∈S) : gain K+(part K).card=wt K := by
    have h := coverCard K hk
    exact Nat.sub_add_cancel (by rcases rates with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩ <;> omega)
  have total := sum_congr rfl id
  rw [sum_add_distrib] at total
  change (∑ K∈S, gain K)+(∑ K∈S, (part K).card)=(∑ K∈S, wt K) at total
  have count : Q.card≤∑ K∈S, (part K).card := card_biUnion_le
  have weight : (∑ K∈S, wt K)+c.X.card=c.Δ := by rw [List.sum_toFinset _ c.hnd]; rfl
  have star : w.K_star∈S := List.mem_toFinset.mpr w.hK
  have aS : A∈S := mem_of_mem_erase a
  have bS : B∈S := mem_of_mem_erase (mem_of_mem_erase b)
  have whole := three_le_sum star a b gain
  have gw := id _ star
  have ga := id A aS
  have gb := id B bS
  have qw := coverCard _ star
  have qa := coverCard A aS
  have qb := coverCard B bS
  change w.w_star/2+c.Bonus+1<wt A at bigA
  change w.w_star/2+c.Bonus+1<wt B at bigB
  change _=w.w_star at gw
  change _≤b₁*(2*w.w_star+1) at qw
  have bp := c.hBonus_pos
  rcases rates with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega
private theorem pure_gain_three {c : CaseIICtx} {j h : ℕ} (w : TrappedWitness c j)
    {A B : Finset (Fin c.N)} (a : A∈c.Ks.toFinset.erase w.K_star)
    (b : B∈(c.Ks.toFinset.erase w.K_star).erase A)
    (bigA : w.w_star/2+c.Bonus+1 < A.card/2) (bigB : w.w_star/2+c.Bonus+1 < B.card/2)
    (regime : (9≤c.D ∧ h=c.D) ∨ (17≤c.D ∧ c.D≤h+1)) :
    12*tauAB c.G (h-1) 0+6*w.w_star ≤ 12*(c.Δ+tauAB c.H (h-1) 0)+6*(c.Bonus+1) := by
  have degrees K (hk : K∈c.Ks.toFinset) z (hz : z∈K) : c.D-bdryDef c.G c.D K≤degIn c.G K z := by
    have d : c.D-degIn c.G K z≤bdryDef c.G c.D K :=
      single_le_sum (f:=fun x=>c.D-degIn c.G K x) (fun _ _ => Nat.zero_le _) hz
    omega
  rcases regime with ⟨hd,rfl⟩|⟨hd,hi⟩
  · apply pure_gain_three_of w a b bigA bigB (show c.D≤c.D-1+1 by omega) _ (.inl ⟨rfl,rfl,rfl⟩)
    intro K hk
    apply fitBdry_one_neighbor_set_seven (D:=7) c.G K le_rfl
    intro z hz
    have := (c.hK_bounds (List.mem_toFinset.mp hk)).1
    have := degrees K hk z hz
    omega
  · apply pure_gain_three_of w a b bigA bigB (show c.D≤h-1+2 by omega) _ (.inl ⟨rfl,rfl,rfl⟩)
    intro K hk
    apply fitBdry_two_neighbor_set (D:=12) c.G K le_rfl
    intro z hz
    have := (c.hK_bounds (List.mem_toFinset.mp hk)).1
    have := degrees K hk z hz
    omega
private lemma triple_arithmetic {w a b B e g x y z p q r W base win lo hi : ℕ}
    (sum : x+y+z≤g) (wa : w/2+B+1<a) (wb : w/2+B+1<b)
    (rs : w≤x+p) (as_ : a≤y+q) (bs : b≤z+r) (paid : W+g≤base+e)
    (rate : (win=6 ∧ lo=12 ∧ hi=7) ∨ (win=5 ∧ lo=9 ∧ hi=5) ∨ (win=1 ∧ lo=8 ∧ hi=5))
    (caps : (3*p≤2*w+1+B ∧ 3*q≤2*a+1+B ∧ 3*r≤2*b+1+B ∧ lo*e≤2*w+B+1) ∨
      (4*p≤2*w+1+B ∧ 4*q≤2*a+1+B ∧ 4*r≤2*b+1+B ∧ hi*e≤2*w+B+1)) :
    12*W+win*w≤12*base+6*(B+1) := by
  rcases rate with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> rcases caps with h|h <;> omega
private theorem mixed_gain_three {c : CaseIICtx} {j h u v win : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (maximal : ∀ K∈c.Ks, K.card≤w.K_star.card)
    {A B : Finset (Fin c.N)} (a : A∈c.Ks.toFinset.erase w.K_star)
    (b : B∈(c.Ks.toFinset.erase w.K_star).erase A)
    (bigA : w.w_star/2+c.Bonus+1 < A.card/2) (bigB : w.w_star/2+c.Bonus+1 < B.card/2)
    (regime : (12≤h ∧ win=6) ∨ (9≤h ∧ win=5) ∨ (8≤h ∧ win=1)) (hu : 2≤u) (hv : 2≤v) (eq : u+v=h+1)
    {L R : List ℕ} (mem : (L,R)∈c.F) (red : 1≤countGe L u) (blue : 1≤countGe R v)
    (width : layerW c.F h=countGe L u+countGe R v-1) :
    12*layerW c.F h+win*w.w_star ≤ 12*(c.Δ+tauAB c.H (u-1) (v-1))+6*(c.Bonus+1) := by
  classical
  let S := c.Ks.toFinset
  let wt (K : Finset (Fin c.N)) := K.card/2
  let num (K : Finset (Fin c.N)) := K.card+bdryDef c.G c.D K
  let cap (K : Finset (Fin c.N)) := max (num K/(u+1)) (num K/(v+1))
  let gain (K : Finset (Fin c.N)) := wt K-cap K
  let lo := if win=6 then 12 else if win=5 then 9 else 8
  let hi := if win=6 then 7 else 5
  have nums : ((win=6 ∧ lo=12 ∧ hi=7) ∨ (win=5 ∧ lo=9 ∧ hi=5) ∨ (win=1 ∧ lo=8 ∧ hi=5)) ∧
      lo≤h ∧ 2*hi≤h+3 := by
    rcases regime with ⟨g,rfl⟩|⟨g,rfl⟩|⟨g,rfl⟩ <;> simp [lo,hi] <;> omega
  let e := (2*w.w_star+c.Bonus+1)/(if min u v=2 then lo else hi)
  have numerator (K : Finset (Fin c.N)) (mem : K∈c.Ks) :
      num K ≤ 2*wt K+1+c.Bonus ∧ num K≤2*w.w_star+1+c.Bonus := by
    have odd : K.card=2*wt K+1 := c.hodd _ mem
    have bh := top.hbdry_bonus _ mem
    have le := maximal _ mem
    rw [w.hK_card] at le
    dsimp [num]
    omega
  have overlap (K : Finset (Fin c.N)) (mem : K∈c.Ks) :
      min (num K/(u+1)) (num K/(v+1)) ≤ e+1 := by
    have size := (numerator _ mem).2
    have up {d : ℕ} (pos : 0<d) (enough : d≤max (u+1) (v+1)) :
        min (num K/(u+1)) (num K/(v+1)) ≤ (2*w.w_star+c.Bonus+1)/d := by
      have z : num K≤2*w.w_star+c.Bonus+1 := by omega
      rcases le_max_iff.mp enough with l|l
      · exact (min_le_left ..).trans ((Nat.div_le_div_left (by omega) (by omega)).trans (Nat.div_le_div_right z (c:=d)))
      · exact (min_le_right ..).trans ((Nat.div_le_div_left (by omega) (by omega)).trans (Nat.div_le_div_right z (c:=d)))
    apply Nat.le_succ_of_le
    dsimp only [e]
    split_ifs with low <;> apply up <;> omega
  have pay := fitBdry_component_allocation hu hv mem red blue width overlap
  change layerW c.F h+(∑ K∈S,gain K) ≤ c.Δ+tauAB c.H (u-1) (v-1)+e at pay
  have discount (K : Finset (Fin c.N)) (mem : K∈c.Ks) {m : ℕ} (mu : m≤u+1) (mv : m≤v+1) :
      m*cap K≤2*wt K+1+c.Bonus := by
    have z := (numerator K mem).1
    have l := Nat.mul_le_mul_right (num K/(u+1)) mu
    have r := Nat.mul_le_mul_right (num K/(v+1)) mv
    have lu := (Nat.mul_div_le (num K) (u+1))
    have rv := (Nat.mul_div_le (num K) (v+1))
    dsimp only [cap]
    rcases le_total (num K/(u+1)) (num K/(v+1)) with c|c
    · rw [max_eq_right c]; omega
    · rw [max_eq_left c]; omega
  have star : w.K_star∈S := List.mem_toFinset.mpr w.hK
  have aS : A∈c.Ks := List.mem_toFinset.mp (mem_of_mem_erase a)
  have bS : B∈c.Ks := List.mem_toFinset.mp (mem_of_mem_erase (mem_of_mem_erase b))
  have sum := three_le_sum star a b gain
  have ov := Nat.mul_div_le (2*w.w_star+c.Bonus+1) (if min u v=2 then lo else hi)
  change _*e≤_ at ov
  change w.w_star/2+c.Bonus+1<wt A at bigA
  change w.w_star/2+c.Bonus+1<wt B at bigB
  have gs : wt w.K_star≤gain w.K_star+cap w.K_star := by dsimp only [gain]; omega
  have ga : wt A≤gain A+cap A := by dsimp only [gain]; omega
  have gb : wt B≤gain B+cap B := by dsimp only [gain]; omega
  change w.w_star≤_ at gs
  apply triple_arithmetic sum bigA bigB gs ga gb pay nums.1
  by_cases low : min u v=2
  · rw [if_pos low] at ov
    have disc K (hk : K∈c.Ks) := discount K hk (show 3≤u+1 by omega) (show 3≤v+1 by omega)
    have ca := disc A aS
    have cb := disc B bS
    have cs := disc w.K_star w.hK
    change _≤2*w.w_star+1+c.Bonus at cs
    exact .inl ⟨cs,ca,cb,ov⟩
  · rw [if_neg low] at ov
    have disc K (hk : K∈c.Ks) := discount K hk (show 4≤u+1 by omega) (show 4≤v+1 by omega)
    have ca := disc A aS
    have cb := disc B bS
    have cs := disc w.K_star w.hK
    change _≤2*w.w_star+1+c.Bonus at cs
    exact .inr ⟨cs,ca,cb,ov⟩
private theorem three_row {c : CaseIICtx} {j h win : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (maximal : ∀ K∈c.Ks, K.card≤w.K_star.card)
    {A B : Finset (Fin c.N)} (a : A∈c.Ks.toFinset.erase w.K_star)
    (b : B∈(c.Ks.toFinset.erase w.K_star).erase A)
    (bigA : w.w_star/2+c.Bonus+1 < A.card/2) (bigB : w.w_star/2+c.Bonus+1 < B.card/2)
    (regime : (17≤c.D ∧ c.D≤h+1 ∧ win=6) ∨ (9≤c.D ∧ h=c.D ∧ win=5) ∨ (9≤c.D ∧ h=c.D-1 ∧ win=1)) :
    win*w.w_star≤12*fitBdrySplitSlack c h+6*(c.Bonus+1) := by
  have high : 8≤h := by rcases regime with t|t|t <;> omega
  obtain endpoint|⟨L,R,u,v,mem,hu,hv,eq,red,blue,_,width⟩ :=
    fitBdry_width_endpoint_or_interior top (h:=h) (by omega)
  · have slack := fitBdry_split_slack (c:=c) (h:=h) (a:=h-1) (b:=0) (Nat.add_zero _)
    rcases regime with ⟨large,hi,rfl⟩|⟨large,rfl,rfl⟩|⟨large,rfl,rfl⟩
    · have paid := pure_gain_three w a b bigA bigB (.inr ⟨large,hi⟩)
      omega
    · have paid := pure_gain_three w a b bigA bigB (.inl ⟨large,rfl⟩)
      omega
    · have cover K (hk : K∈c.Ks.toFinset) : ∃ Q⊆K, 15*Q.card≤7*K.card ∧ ∀ z∈K,z∉Q→2≤degIn c.G Q z := by
        apply fitBdry_two_neighbor_set_eight (D:=8) c.G K le_rfl
        intro z hz
        have d : c.D-degIn c.G K z≤bdryDef c.G c.D K :=
          single_le_sum (f:=fun x=>c.D-degIn c.G K x) (fun _ _ => Nat.zero_le _) hz
        have bounds := c.hK_bounds (List.mem_toFinset.mp hk)
        omega
      have paid := pure_gain_three_of (h:=c.D-1) w a b bigA bigB (show c.D≤c.D-1-1+2 by omega)
        cover (.inr ⟨rfl,rfl,rfl⟩)
      omega
  · have sel : (12≤h ∧ win=6) ∨ (9≤h ∧ win=5) ∨ (8≤h ∧ win=1) := by
      rcases regime with t|t|t <;> omega
    have paid := mixed_gain_three top w maximal a b bigA bigB sel hu hv eq mem red blue width
    have gain := fitBdry_split_slack (c:=c) (h:=h) (a:=u-1) (b:=v-1) (by omega)
    omega
private theorem sum_two_slacks (c : CaseIICtx) {i : ℕ} (low : i≤c.D-1) :
    fitBdrySplitSlack c c.D+fitBdrySplitSlack c (c.D-1) ≤ ∑ h∈Icc i c.D, fitBdrySplitSlack c h := by
  have dg := c.hD5
  have sub : {c.D,c.D-1}⊆Icc i c.D := by simp only [insert_subset_iff,singleton_subset_iff,mem_Icc]; omega
  have le := sum_le_sum_of_subset_of_nonneg (f:=fitBdrySplitSlack c) sub (fun _ _ _ => Nat.zero_le _)
  rwa [sum_insert (by simp;omega),sum_singleton] at le
theorem fitBdry_blue_three_large {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ k∈c.T, ¬IsZOCovered c k → ∀ v : TrappedWitness c k, v.v≠1)
    (trigger : gap2Q w.w_star w.b_star 2<countGe w.b' 2)
    {A B : Finset (Fin c.N)} (a : A∈c.Ks.toFinset.erase w.K_star)
    (b : B∈(c.Ks.toFinset.erase w.K_star).erase A)
    (bigA : w.w_star/2+c.Bonus+1 < A.card/2) (bigB : w.w_star/2+c.Bonus+1 < B.card/2)
    (large : 9≤c.D) : c.Goal := by
  have one := three_row top w o.hK_max a b bigA bigB (.inr (.inl ⟨large,rfl,rfl⟩))
  have two := three_row top w o.hK_max a b bigA bigB (.inr (.inr ⟨large,rfl,rfl⟩))
  have total := sum_two_slacks c (i:=3) (by omega)
  apply fitBdry_blue_split_budget top w o hno trigger
  omega
end Erdos561
end Mod244
section Mod245
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
theorem fitBdry_signed_volume_close {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (two : layerW c.F 2 ≤ c.Δ ∨ fitBdry_source_end c 2)
    (gain : ℕ → ℕ) (saved : ∀ h ∈ Icc 2 c.D, 0<gain h →
      layerW c.F h+gain h ≤ c.Δ+min (w.a.length-c.X.card-1) (tauAB c.H 0 (h-1)))
    (budget : w.w_star ≤ 2*c.Bonus + 2*(∑ h ∈ Icc 2 c.D, gain h) + (v.w_star+1-v.a'.length)) : c.Goal := by
  classical
  let I := Icc 2 c.D
  let τ h := tauAB c.H 0 (h-1)
  let q := w.a.length-c.X.card-1
  let P := I.filter fun h => ¬fitBdry_source_end c h ∧ c.Δ+τ h<layerW c.F h
  let debit h := layerW c.F h-(c.Δ+τ h)
  let cost h := if h∈P then debit h else 0
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2) (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have orig := fitBdry_match_opposite_original top w v o p single
  have fees := fitBdry_orientation_debit_bound v p P (fun h hP => by
    obtain ⟨hi,notLeft,gt⟩ := mem_filter.mp hP
    have low := (mem_Icc.mp hi).1
    have gt' : c.swap.Δ+tauAB c.swap.H 0 (h-1)<layerW c.swap.F h := by rwa [swap_layerW_F]
    refine ⟨low,fitBdry_hits_not_zo gt',?_⟩
    rcases fitBdry_signed_endpoints top ((by decide : 1≤2).trans low) (by omega : 0<layerW c.F h) with left|right|⟨u,b,lu,lb,_,raw⟩
    · exact (notLeft left).elim
    · apply (fitBdry_source_end_pay top.swap v p single right ?_).1
      omega
    · have un := countGe_antitone_nat c.n lu
      have bm := countGe_antitone_nat c.m lb
      omega)
  simp only [swap_layerW_F,same,fitBdry_single_boundary_zero top.swap v single,Nat.mul_zero,Nat.zero_sub,Nat.max_zero] at fees
  change 2*(∑ h ∈ P, debit h) + (w.w_star+1-v.a'.length)+1 ≤ w.w_star at fees
  have sumfee : (∑ h ∈ I, cost h)=∑ h ∈ P, debit h := by
    change (∑ h ∈ I, if h∈P then debit h else 0)=_
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (filter_subset ..)]
  have point (h) (hi : h∈I) : 2*layerW c.F h+2*gain h ≤
      2*c.Δ+τ h+min q (τ h)+ countGe w.b h+2*cost h := by
    have low := (mem_Icc.mp hi).1
    by_cases g : gain h =0
    swap
    · have lower := saved h hi (Nat.pos_of_ne_zero g)
      change layerW c.F h+gain h ≤ c.Δ+min q (τ h) at lower
      have a := min_le_right q (τ h)
      omega
    rw [g,mul_zero,add_zero]
    by_cases base : layerW c.F h≤c.Δ
    · omega
    by_cases own : fitBdry_source_end c h
    · have paid := fitBdry_source_end_cost top w o single low own
      change 2*layerW c.F h≤2*c.Δ+τ h+countGe w.b h at paid
      omega
    have three : 3≤h := by
      by_contra! small
      have eq : h=2 := by omega
      subst h
      exact two.elim base own
    have cap := fitBdry_signed_cap top w v o p single three
    change layerW c.F h≤c.Δ+q at cap
    by_cases gt : c.Δ+τ h<layerW c.F h
    · have mem : h∈P := mem_filter.mpr ⟨hi,own,gt⟩
      simp only [cost,if_pos mem,debit]
      omega
    · omega
  have charges := sum_le_sum point
  simp only [sum_add_distrib,sum_const,←mul_sum,nsmul_eq_mul] at charges
  have one : Icc 1 c.D=insert 1 I := by ext h; simp only [I,mem_Icc,mem_insert]; have := c.hD5; omega
  change (∑ h ∈ Icc 1 c.D, layerW c.F h)+c.need ≤ c.G.edgeSet.ncard
  rw [one,sum_insert (by simp [I])]
  have card : I.card=c.D-1 := by dsimp [I]; rw [Nat.card_Icc]; omega
  have mul : I.card*(2*c.Δ)+2*c.Δ=2*(c.D*c.Δ) := by
    rw [←Nat.succ_mul,show I.card.succ=c.D by have := c.hD5; omega]; ring
  have vol := fitBdry_single_source_volume top w o single
  change 2*layerW c.F 1+excessSum w.b+(∑ h ∈ I, τ h)+(∑ h ∈ I,min q (τ h))≤2*(c.Δ+c.H.edgeSet.ncard)+1 at vol
  have src := fitBdry_source_charge_area w.b c.D
  change (∑ h ∈ I,countGe w.b h) ≤ excessSum w.b at src
  have he : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  have bon : c.Bonus+c.need=c.E_const := Nat.sub_add_cancel ((Nat.le_add_right ..).trans c.hneed)
  rw [same] at budget
  change w.w_star ≤ 2*c.Bonus+2*(∑ h ∈ I,gain h)+(w.w_star+1-v.a'.length) at budget
  rw [sumfee] at charges
  linarith only [charges,fees,mul,vol,src,he,bon,budget]
private theorem last_two {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (large : 12≤c.D) (hh : h∈Icc (c.D-1) c.D) :
    layerW c.F h+(w.w_star/4-1) ≤ c.Δ+min (w.a.length-c.X.card-1) (tauAB c.H 0 (h-1)) := by
  obtain ⟨lo,up⟩ := mem_Icc.mp hh
  have h8 : 8≤h := by omega
  have cap := fitBdry_signed_cap_high top w v o p single h8
  obtain ⟨_,_,mass,_,_⟩ := fitBdry_single_anchor_facts top w o single
  rcases fitBdry_width_endpoint_or_interior top (by omega : 2≤h) with endpoint|⟨A,B,U,V,_,u,v2,eq,_,_,width,_⟩
  · have zero := fitBdry_single_boundary_zero top w single
    change (∑ x ∈ w.K_star, (c.D-degIn c.G w.K_star x))=0 at zero
    have full (x) (hx : x∈w.K_star) : c.D ≤degIn c.G w.K_star x := by
      have l := sum_eq_zero_iff.mp zero x hx
      omega
    obtain ⟨Q,_,size,cover⟩ := fitBdry_two_neighbor_set c.G w.K_star large full
    have pay := fitBdry_single_pure_tau w single Q cover (show c.D≤h-1+2 by omega)
    rw [tauAB_comm c.H (h-1) 0] at pay
    rw [w.hK_card] at size
    have wge := (c.hK_bounds w.hK).2.2.1
    change 3≤w.w_star at wge
    omega
  · have bound := fitBdry_double_high_interior top w v o p single h8 u v2 eq width
    omega
private theorem oriented {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (large : 12≤c.D) (two : layerW c.F 2 ≤ c.Δ ∨ fitBdry_source_end c 2) : c.Goal := by
  let J := Icc (c.D-1) c.D
  let g h := if h∈J then w.w_star/4-1 else 0
  apply fitBdry_signed_volume_close top w v o p single two g
  · intro h _ pos
    by_cases inJ : h∈J
    · simpa only [g,if_pos inJ] using last_two top w v o p single large inJ
    · simp [g,inJ] at pos
  · have sub : J⊆Icc 2 c.D := Icc_subset_Icc_left (by omega)
    have total : (∑ h ∈ Icc 2 c.D, g h) =2*(w.w_star/4-1) := by
      change (∑ h ∈ Icc 2 c.D, if h∈J then w.w_star/4-1 else 0)=_
      rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,nsmul_eq_mul]
      congr 1
      dsimp [J]; rw [Nat.card_Icc]; omega
    rw [total]
    obtain ⟨K,eq⟩ := List.length_eq_one_iff.mp single
    have bk : bdryDef c.G c.D K=0 := by
      have ident : w.K_star=K := List.mem_singleton.mp (eq ▸ w.hK)
      rw [←ident]; exact fitBdry_single_boundary_zero top w single
    have e : c.E_const=c.D/2 := by simp [CaseIICtx.E_const,eq,bk]
    have need := c.hneed_bdry
    simp only [eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bk,Nat.max_zero,Nat.add_zero] at need
    change w.w_star ≤ 2*(c.E_const-c.need)+_+_
    omega
theorem fitBdry_double_single_twelve {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (large : 12≤c.D) : c.Goal := by
  by_cases low : layerW c.F 2≤c.Δ
  · exact oriented top w v o p single large (.inl low)
  rcases fitBdry_signed_endpoints top (by decide : 1≤2) (by omega : 0<layerW c.F 2) with left|right|⟨_,_,_,_,eq,_⟩
  · exact oriented top w v o p single large (.inr left)
  · obtain ⟨sw,ww⟩ : ∃ z : TrappedWitness c.swap.swap j, FitBdryOneFitOverflow z := by
      rw [swap_swap_eq]; exact ⟨w,o⟩
    exact c.swap_goal_iff.mp (oriented top.swap v sw p ww single large (.inr right))
  · omega
end Erdos561
end Mod245
section Mod246
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
private noncomputable def lowDeficit (c : CaseIICtx) (h : ℕ) := layerW c.F h-(c.Δ+tauAB c.H 0 (h-1))
private theorem deficit_bounds {c : CaseIICtx} {j h : ℕ} (top : CaseIITopData c) (w : TrappedWitness c j)
    (o : FitBdryOneFitOverflow w) (single : c.Ks.length=1) (low : 2≤h)
    (bad : c.Δ+tauAB c.H 0 (h-1)<layerW c.F h) (raw : fitBdry_source_end c h) :
    2*h*lowDeficit c h ≤ w.w_star ∧ (h-1)*(2*lowDeficit c h+c.X.card) ≤ excessSum w.b ∧
    h*(layerW c.F h-c.Δ) ≤w.w_star := by
  obtain ⟨A,B,_,len,_⟩ := fitBdry_single_anchor_facts top w o single
  have gt : c.Δ<layerW c.F h := by omega
  have ⟨_,paid⟩ := fitBdry_source_end_pay top w o single raw gt
  have C : (w.w_star+1-w.a'.length)+w.a'.length=w.w_star+1 := by rw [A]; omega
  have bright : 1≤countGe w.b' h := by omega
  have sh : w.a'.length≤w.w_star := A ▸ len
  have raw' : layerW c.F h+w.w_star≤c.Δ+(w.a'.length+countGe w.b' h-1) := by omega
  have packed := fitBdry_open_budget_reserve w sh low (fitBdry_hits_not_zo bad) raw'
  rw [fitBdry_single_boundary_zero top w single,Nat.zero_sub,Nat.add_zero] at packed
  have mult := (fitBdry_open_filtered_mul (l:=w.b') (h:=h)).trans packed
  have cost := fitBdry_U_bound w o.hfitA low
  change countGe w.b' h ≤ 2*(w.w_star+1-w.a'.length)-excessSum w.a' +tauAB c.H 0 (h-1) at cost
  have dc : 2*lowDeficit c h ≤ countGe w.b' h := by unfold lowDeficit; omega
  have original : 2*lowDeficit c h+c.X.card ≤ countGe w.b h := by
    rw [B,ns_countGe_drop_antitone w.hb.2.2] at bright dc
    omega
  refine ⟨?_, (Nat.mul_le_mul_left (h-1) original).trans (mul_countGe_le_excessSum w.hb low),?_⟩
  · simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using (Nat.mul_le_mul_left h dc).trans mult
  · apply le_trans (Nat.mul_le_mul_left h ?_) mult
    omega
private theorem either_bounds {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1) (low : 2≤h)
    (big : excessSum v.b≤excessSum w.b) (xE : c.X.card≤excessSum w.b) :
    2*h*lowDeficit c h ≤ w.w_star ∧ 2*(h-1)*lowDeficit c h+c.X.card ≤ excessSum w.b ∧
      (0<lowDeficit c h → h*(layerW c.F h-c.Δ) ≤w.w_star) := by
  by_cases bad : c.Δ+tauAB c.H 0 (h-1)<layerW c.F h
  swap
  · rw [show lowDeficit c h=0 from Nat.sub_eq_zero_of_le (le_of_not_gt bad)]
    simp only [mul_zero,zero_add,Nat.zero_le,true_and,lt_self_iff_false,false_implies,and_true]
    exact xE
  have either : (2*h*lowDeficit c h≤w.w_star) ∧ (h-1)*(2*lowDeficit c h+c.X.card)≤excessSum w.b ∧ h*(layerW c.F h-c.Δ)≤w.w_star := by
    have hex := fitBdry_signed_endpoints top ((by decide : 1≤2).trans low) (by omega : 0<layerW c.F h)
    rcases hex with left|right|⟨u,b,lu,lb,_,raw⟩
    · exact deficit_bounds top w o single low bad left
    · have ss : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2) (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
      have bd : c.swap.Δ+tauAB c.swap.H 0 (h-1)<layerW c.swap.F h := by rwa [swap_layerW_F]
      have ⟨a,b,d⟩ := deficit_bounds top.swap v p single low bd right
      have de : lowDeficit c.swap h = lowDeficit c h := by unfold lowDeficit; rw [swap_layerW_F];rfl
      rw [de,ss] at a
      rw [de] at b; rw [swap_layerW_F,ss] at d
      exact ⟨a,b.trans big,d⟩
    · have orig := fitBdry_match_opposite_original top w v o p single
      have a := countGe_antitone_nat c.n lu
      have b := countGe_antitone_nat c.m lb
      omega
  have mono := Nat.mul_le_mul_right c.X.card (show 1≤h-1 by omega)
  have bounded := either.2.1
  rw [Nat.mul_add] at bounded
  rw [Nat.mul_left_comm (h-1) 2] at bounded
  exact ⟨either.1,by linarith only [bounded,mono],fun _ => either.2.2⟩
private theorem single_high_rows {c : CaseIICtx} {j k h : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (large : 8≤c.D) (pos : h=c.D ∨ 10≤c.D ∧ h=c.D-1) :
    let gain := if h=c.D then w.w_star/4-1 else w.w_star/8-1
    layerW c.F h+gain ≤ c.Δ+min (w.a.length-c.X.card-1) (tauAB c.H 0 (h-1)) := by
  intro g
  have hi : 8≤h := by omega
  have cap := fitBdry_signed_cap_high top w v o p single hi
  obtain ⟨_,_,mass,_,_⟩ := fitBdry_single_anchor_facts top w o single
  have wge := (c.hK_bounds w.hK).2.2.1
  change 3≤w.w_star at wge
  rcases fitBdry_width_endpoint_or_interior top (by omega : 2≤h) with endpoint|⟨A,B,U,V,_,u,v2,eq,_,_,width,_⟩
  · have zero := fitBdry_single_boundary_zero top w single
    change (∑ x ∈ w.K_star, (c.D-degIn c.G w.K_star x))=0 at zero
    have full (x) (hx : x∈w.K_star) : c.D ≤degIn c.G w.K_star x := by
      have l := sum_eq_zero_iff.mp zero x hx; omega
    rcases pos with eq | ⟨ten,eq⟩
    · obtain ⟨Q,_,size,cover⟩ := fitBdry_one_neighbor_set_eight c.G w.K_star large full
      have pay := fitBdry_single_pure_tau w single Q cover (show c.D≤h-1+1 by omega)
      rw [tauAB_comm c.H (h-1) 0] at pay
      rw [w.hK_card] at size
      simp only [g,if_pos eq]
      omega
    · obtain ⟨Q,_,size,cover⟩ := fitBdry_two_neighbor_set_ten c.G w.K_star ten full
      have pay := fitBdry_single_pure_tau w single Q cover (show c.D≤h-1+2 by omega)
      rw [tauAB_comm c.H (h-1) 0] at pay
      rw [w.hK_card] at size
      simp only [g,if_neg (show h≠c.D by omega)]
      omega
  · have bound := fitBdry_double_high_interior top w v o p single hi u v2 eq width
    simp only [g]; split <;> omega
private theorem small_arith (w e x lost a b c d B s G : ℕ) (mode : s=6 ∨ s=8 ∨ s=10)
    (G6 : s=6 → G=w/8 ∧ c=0 ∧ d=0)
    (G8 : s=8 → G=w/4-1 ∧ d=0) (G10 : s=10 → G=(w/4-1)+(w/8-1))
    (bonus : s/2≤B+1) (cap2 : 4*a≤w) (cap3 : 6*b≤w) (cap4 : 8*c≤w) (cap5 : 10*d≤w)
    (vol2 : 2*a+x≤e) (vol3 : 4*b+x≤e) (vol4 : 6*c+x≤e) (vol5 : 8*d+x≤e)
    (hole : lost≤x ∨ a=0 ∧ 2*lost+w≤2*e) :
    2*(a+b+c+d)+lost ≤ 2*G+2*B+e := by
  rcases mode with rfl | rfl | rfl
  · obtain ⟨rfl,rfl,rfl⟩ := G6 rfl
    rcases hole with h|⟨rfl,h⟩ <;> omega
  · obtain ⟨rfl,rfl⟩ := G8 rfl
    rcases hole with h|⟨rfl,h⟩ <;> omega
  · obtain rfl := G10 rfl
    rcases hole with h|⟨rfl,h⟩ <;> omega
private theorem low_oriented {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (small : c.D=6 ∨ c.D=8 ∨ c.D=10) (big : excessSum v.b≤excessSum w.b) : c.Goal := by
  classical
  let I := Icc 2 c.D
  let q := w.a.length-c.X.card-1
  let lost := layerW c.F 2-(c.Δ+q)
  let τ h := tauAB c.H 0 (h-1)
  let g h := if h=c.D then (if c.D=6 then w.w_star/8 else w.w_star/4-1) else if 10≤c.D ∧ h=c.D-1 then w.w_star/8-1 else 0
  obtain ⟨_,_,mass,sh,half⟩ := fitBdry_single_anchor_facts top w o single
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2) (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have six : 6≤c.D := by omega
  have xE : c.X.card ≤ excessSum w.b := by
    have gt := o.hnotZO
    have exc : c.Δ<layerW c.F j := lt_of_not_ge (fun le => gt ⟨0,j-1,by omega,.inl rfl,le.trans (Nat.le_add_right ..)⟩)
    have anchor := fitBdry_open_multi_compare_witness w w top.hk0
    have vj : w.v=j := by have := w.huv; have := o.hu1; omega
    rw [o.hu1,vj,countGe_one_eq_length w.ha'] at anchor
    obtain ⟨A,B,_,_,_⟩ := fitBdry_single_anchor_facts top w o single
    have n := ns_countGe_drop_antitone w.hb.2.2 c.X.card j
    have cap := mul_countGe_le_excessSum w.hb w.hh_bounds.1
    have le : countGe w.b j≤(j-1)*countGe w.b j := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (countGe w.b j) (show 1≤j-1 by have := w.hh_bounds.1; omega)
    rw [A,B,n] at anchor
    omega
  have bounds (h) (lo : 2≤h) := either_bounds top w v o p single lo big xE
  have hole : lost≤c.X.card ∨ lowDeficit c 2=0 ∧ 2*lost+w.w_star ≤ 2*excessSum w.b := by
    by_cases le : lost≤c.X.card
    · exact .inl le
    have pos : 0<layerW c.F 2 := by dsimp [lost] at le; omega
    have del : lowDeficit c 2=0 := by
      by_contra! no
      have limited := (bounds 2 le_rfl).2.2 (Nat.pos_of_ne_zero no)
      dsimp only [q,lost] at le
      omega
    refine .inr ⟨del,?_⟩
    have bound : layerW c.F 2+1≤w.w_star+excessSum w.b := by
      rcases fitBdry_signed_endpoints top (by decide : 1≤2) pos with left|right|⟨_,_,_,_,eq,_⟩
      · have cap := fitBdry_raw_end_upper top w left
        have e := mul_countGe_le_excessSum w.hb (by decide : 2≤2)
        omega
      · have cap := fitBdry_raw_end_upper top.swap v right
        rw [swap_layerW_F] at cap
        have e := mul_countGe_le_excessSum v.hb (by decide : 2≤2)
        have ⟨_,_,_,vs,_⟩ := fitBdry_single_anchor_facts top.swap v p single
        omega
      · omega
    dsimp only [q,lost] at le ⊢
    omega
  have point (h) (hi : h∈I) : 2*layerW c.F h+2*g h ≤ 2*c.Δ+τ h+min q (τ h)+2*lowDeficit c h+(if h=2 then lost else 0) := by
    by_cases fin : h=c.D ∨ 10≤c.D ∧ h=c.D-1
    · by_cases small6 : c.D=6
      · have hD : h=c.D := by omega
        have raw := fitBdry_double_single_last_eighth top w v o p single
        have gain : g h=w.w_star/8 := by simp [g,hD,small6]
        rw [gain,hD]
        omega
      have large : 8≤c.D := by omega
      have saved := single_high_rows top w v o p single large fin
      have e : g h=(if h=c.D then w.w_star/4-1 else w.w_star/8-1) := by dsimp [g]; rcases fin with f|f <;> simp [f,small6]
      rw [e]
      change layerW c.F h+(if h=c.D then w.w_star/4-1 else w.w_star/8-1) ≤ c.Δ+min q (τ h) at saved
      have le := min_le_right q (τ h)
      omega
    · push Not at fin
      have no : ¬(10≤c.D ∧ h=c.D-1) := fun pair => fin.2 pair.1 pair.2
      rw [show g h=0 by simp [g,fin.1,no]]
      have dc : lowDeficit c h=layerW c.F h-(c.Δ+τ h) := rfl
      by_cases is2 : h=2
      · subst h; simp only [ite_true,eq_self,lost]; omega
      · have cap := fitBdry_signed_cap top w v o p single (by have := (mem_Icc.mp hi).1; omega : 3≤h)
        change _ ≤ c.Δ+q at cap
        rw [if_neg is2]; omega
  have sum := sum_le_sum point
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at sum
  have lostSum : (∑ h ∈ I, if h=2 then lost else 0)=lost := by
    rw [sum_eq_single 2]
    · simp
    · intro h _ ne; simp [ne]
    · intro no; exact (no (show 2∈I from mem_Icc.mpr ⟨le_rfl,by omega⟩)).elim
  rw [lostSum] at sum
  have fee : (∑ h ∈ I, lowDeficit c h)=∑ h ∈ Icc 2 5, lowDeficit c h := by
    symm
    apply sum_subset (Icc_subset_Icc_right (show 5≤c.D by omega))
    intro h hi out
    by_contra! nz
    have bad : c.Δ+tauAB c.H 0 (h-1)<layerW c.F h := by change _-_ ≠ 0 at nz; omega
    have bound := fitBdry_open_opposite_nonZO_cutoff top w v o p single hi (fitBdry_hits_not_zo bad)
    have := mem_Icc.mp hi; simp only [mem_Icc] at out; omega
  have set5 : Icc 2 5 = {2,3,4,5} := by decide
  rw [fee,set5] at sum
  simp only [sum_insert (by decide : 2∉({3,4,5} : Finset ℕ)),sum_insert (by decide : 3∉({4,5} : Finset ℕ)),sum_insert (by decide : 4∉({5} : Finset ℕ)),sum_singleton] at sum
  let G := ∑ h ∈ I, g h
  have eval (hD : c.D=6 ∨ c.D=8 ∨ c.D=10) : G=if c.D=6 then w.w_star/8 else if c.D=8 then w.w_star/4-1 else w.w_star/4-1+(w.w_star/8-1) := by
    rcases hD with e|e|e
    · change (∑ h ∈ Icc 2 c.D, g h)=_
      rw [show Icc 2 c.D=({2,3,4,5,6}:Finset ℕ) by rw [e]; decide]
      simp [g,e]
    · change (∑ h ∈ Icc 2 c.D, g h)=_
      rw [show Icc 2 c.D=({2,3,4,5,6,7,8}:Finset ℕ) by rw [e]; decide]
      simp [g,e]
    · change (∑ h ∈ Icc 2 c.D, g h)=_
      rw [show Icc 2 c.D=({2,3,4,5,6,7,8,9,10}:Finset ℕ) by rw [e]; decide]
      simp [g,e,Nat.add_comm]
  have zero (h) (lo : 2≤h) (hi : h≤c.D) (above : c.D<2*h) : lowDeficit c h=0 := by
    by_contra! no
    have bad : c.Δ+tauAB c.H 0 (h-1)<layerW c.F h := by unfold lowDeficit at no; omega
    have cb := fitBdry_open_opposite_nonZO_cutoff top w v o p single (mem_Icc.mpr ⟨lo,hi⟩) (fitBdry_hits_not_zo bad)
    omega
  obtain ⟨K,eq⟩ := List.length_eq_one_iff.mp single
  have bk : bdryDef c.G c.D K=0 := by
    have ident : w.K_star=K := List.mem_singleton.mp (eq ▸ w.hK)
    rw [←ident]; exact fitBdry_single_boundary_zero top w single
  have e : c.E_const=c.D/2 := by simp [CaseIICtx.E_const,eq,bk]
  have need := c.hneed_bdry
  simp only [eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bk,Nat.max_zero,Nat.add_zero] at need
  have bon : c.Bonus+c.need=c.E_const := Nat.sub_add_cancel ((Nat.le_add_right ..).trans c.hneed)
  have b2 := bounds 2 le_rfl
  have b3 := bounds 3 (by decide)
  have b4 := bounds 4 (by decide)
  have b5 := bounds 5 (by decide)
  have ar := small_arith w.w_star (excessSum w.b) c.X.card lost (lowDeficit c 2) (lowDeficit c 3) (lowDeficit c 4) (lowDeficit c 5) c.Bonus c.D G small
    (fun h => ⟨by simp [eval small,h],zero 4 (by decide) (by omega) (by omega),zero 5 (by decide) (by omega) (by omega)⟩)
    (fun h => ⟨by simp [eval small,h],zero 5 (by decide) (by omega) (by omega)⟩) (fun h => by simp [eval small,h]) (by omega) b2.1 b3.1 b4.1 b5.1 b2.2.1 b3.2.1 b4.2.1 b5.2.1 hole
  have one : Icc 1 c.D=insert 1 I := by ext h; simp only [I,mem_Icc,mem_insert]; omega
  change (∑ h ∈ Icc 1 c.D, layerW c.F h)+c.need ≤ c.G.edgeSet.ncard
  rw [one,sum_insert (by simp [I])]
  have card : I.card=c.D-1 := by dsimp [I]; rw [Nat.card_Icc]; omega
  have mul : I.card*(2*c.Δ)+2*c.Δ=2*(c.D*c.Δ) := by
    rw [←Nat.succ_mul,show I.card.succ=c.D by omega]; ring
  have vol := fitBdry_single_source_volume top w o single
  change 2*layerW c.F 1+excessSum w.b+(∑ h ∈ I,τ h)+(∑ h ∈ I,min q (τ h))≤2*(c.Δ+c.H.edgeSet.ncard)+1 at vol
  have he : c.D*c.Δ+c.E_const+c.H.edgeSet.ncard ≤ c.G.edgeSet.ncard := c.he_tot
  dsimp only [G] at ar
  linarith only [sum,ar,mul,vol,he,bon]
private theorem low_degree {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1)
    (small : c.D=6 ∨ c.D=8 ∨ c.D=10) : c.Goal := by
  by_cases big : excessSum v.b≤excessSum w.b
  · exact low_oriented top w v o p single small big
  · obtain ⟨sw,ww,eq⟩ : ∃ z : TrappedWitness c.swap.swap j, FitBdryOneFitOverflow z ∧ excessSum z.b=excessSum w.b := by
      rw [swap_swap_eq]; exact ⟨w,o,rfl⟩
    apply c.swap_goal_iff.mp (low_oriented top.swap v sw p ww single small ?_)
    omega
theorem fitBdry_double_single_close {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (single : c.Ks.length=1) : c.Goal := by
  by_cases large : 12≤c.D
  · exact fitBdry_double_single_twelve top w v o p single large
  have par := (c.hK_bounds w.hK).2.1
  change (c.D-w.b_star)%2=0 at par
  rw [fitBdry_single_boundary_zero top w single,Nat.sub_zero] at par
  exact low_degree top w v o p single (by have := c.hD5; omega)
end Erdos561
end Mod246
section Mod247
open Finset
namespace Erdos561
structure FitBdryWideEndpoint {c : CaseIICtx} {j : ℕ} (w : TrappedWitness c j) where
  only : FitBdryOnlyWide w
  blueHigh : 3 ≤ only.donor.V
  rightTwo : c.Δ+(w.a'.length+countGe w.b' 2-1) < layerW c.F 2+w.w_star
  redVanish : countGe w.a' only.M=0
  failure : ∃ h ∈ Icc (only.donor.U+1) only.M, countGe w.a' h=0 ∧
    c.Δ+layerW (c.F_blue w.K_star) h < layerW c.F h
  several : 2 ≤ c.Ks.length
theorem fitBdry_open_wide_endpoint_or {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h ∈ c.T, ¬IsZOCovered c h → ∀ r : TrappedWitness c h, r.v ≠ 1)
    (big : 2*w.w_star+4 < 3*countGe w.b' 2) (hit : gap2Q w.w_star w.b_star 2 < countGe w.b' 2)
    (hw : countGe w.b' 2 ≤ w.w_star+1) (dom3 : w.w_star+2 ≤ countGe w.a' 3+countGe w.b' 2)
    (wide : FitBdryMixedWide w) : c.Goal ∨ Nonempty (FitBdryWideEndpoint w) := by
  classical
  obtain done | rr := fitBdry_open_only_wide_or top w o hno big hit hw dom3 wide
  · exact Or.inl done
  let r := Classical.choice rr
  by_cases done : c.Goal
  · exact Or.inl done
  have hz3 : IsZOCovered c 3 := Classical.byContradiction
    (fun no => done (fitBdry_open_wide_nonZO_three_close top w o hno big hit hw wide no))
  have pos : c.Δ < layerW c.F (r.M+1) := Nat.lt_of_not_ge (fun le =>
    r.donor.hnotZO ⟨0,_,Nat.zero_add _,Or.inl rfl,le.trans (Nat.le_add_right ..)⟩)
  have size : w.w_star+2 ≤ countGe w.a' r.donor.U+countGe w.b' r.donor.V := by
    have sum1 : 1 ≤ countGe w.a' r.donor.U+countGe w.b' r.donor.V := by
      by_contra hn
      have width := r.donor.hbound
      rw [Nat.eq_zero_of_not_pos hn,Nat.zero_sub] at width
      linarith only [width,pos,Nat.zero_le w.w_star]
    linarith only [r.donor.hbound,pos,Nat.sub_add_cancel sum1]
  have nonleft := fun left => done (fitBdry_open_wide_left_two_close top w o hno big hit hw hz3 r.hM
    (mem_Icc.mp r.donor.hh).2 r.donor.hnotZO r.lower r.red r.blue size r.donor.hbound r.donor.hgt left)
  have high : 3 ≤ r.donor.V := by
    by_contra! small
    exact nonleft (r.second (le_antisymm (Nat.le_of_lt_succ small) r.blue))
  have vanish : countGe w.a' r.M=0 := Nat.eq_zero_of_not_pos (fun hx =>
    (fitBdry_open_prefix_or_blue_two top w o big dom3 hit hx).elim r.prefixFails nonleft)
  have fail := r.prefixFails
  push Not at fail
  obtain ⟨h,hh,bad⟩ := fail
  have xh : countGe w.a' h=0 := Nat.eq_zero_of_not_pos (fun hx =>
    (fitBdry_open_prefix_or_blue_two top w o big dom3 hit hx).elim
      (fun le => (Nat.not_le_of_gt bad) (le h (mem_Icc.mpr ⟨(mem_Icc.mp hh).1,le_rfl⟩))) nonleft)
  have xu : 1 ≤ countGe w.a' r.donor.U := by
    linarith only [size,(countGe_antitone_nat w.b' r.blue).trans hw]
  have uh : r.donor.U<h := Nat.lt_of_not_ge (fun le => by
    linarith only [xh,xu,countGe_antitone_nat w.a' le])
  have several : 2 ≤ c.Ks.length := by
    by_contra! small
    have one : c.Ks.length=1 := le_antisymm (Nat.le_of_lt_succ small) (List.length_pos_of_mem w.hK)
    have vl := fitBdry_single_violating_blue_le_two top w o r.donor one
    omega
  exact Or.inr ⟨⟨r,high,Nat.lt_of_not_ge nonleft,vanish,⟨h,mem_Icc.mpr ⟨uh,(mem_Icc.mp hh).2⟩,xh,bad⟩,several⟩⟩
end Erdos561
end Mod247
section Mod248
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
noncomputable section
private lemma le_headD_of_countGe_pos_mc {l : List ℕ} (hl : IsValidSeq l) {u : ℕ}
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
private lemma exactRemQKCount_ge_sub_k0 {l : List ℕ} (hl : IsValidSeq l) {w b u : ℕ}
    (hw3 : 3 ≤ w) (h3b : 3 * b < 2 * w) (hu1 : 1 ≤ u) (hu_hd : u ≤ l.headD 0) :
    countGe l u - (if u = 1 then w else gap2Q w b u) ≤ exactRemQKCount l w b 0 u := by
  by_cases hu : u = 1
  · rw [if_pos hu, hu]
    have h2 := exactRemQKCount_ge_drop l hl w b 0 (v := 1)
    rwa [ns_countGe_drop_antitone hl.2.2] at h2
  · rw [if_neg hu]
    have h1 := exactRemQKCount_ge_sub l w b 0 (v := u) le_rfl hu_hd
    have hq : gap2Q w b u ≤ w := le_of_lt (gap2Q_lt_w (w := w) (bstar := b) hw3 h3b (by omega))
    simp only [Nat.sub_zero] at h1
    rwa [if_neg (by omega), Nat.min_eq_right hq] at h1
lemma fred_trapped_notT_blue_dom (ctx : CaseIICtx) (hk0 : ctx.k = 0)
    {K_max : Finset (Fin ctx.N)} (hK_max : K_max ∈ ctx.Ks)
    {h : ℕ} (hh : h ∈ Finset.Icc 2 ctx.D) (hnotT : h ∉ ctx.T)
    (hh_lt : ctx.Δ + layerW (ctx.F_red K_max) h < layerW ctx.F h) :
    let w := K_max.card / 2
    let b := bdryDef ctx.G ctx.D K_max
    ∃ z₀ U V : ℕ, z₀ ∈ ctx.S_rest K_max ∧ 1 ≤ U ∧ 1 ≤ V ∧ U + V = h + 1 ∧
      z₀ < countGe ctx.n U ∧ ctx.d + ctx.Δ - z₀ < countGe ctx.m V ∧
      layerW ctx.F h - ctx.Δ ≤ countGe ctx.n U + countGe ctx.m V - (ctx.d + ctx.Δ) - 1 ∧
      countGe ctx.n U - z₀ ≤ (if U = 1 then w else gap2Q w b U) ∧
      1 ≤ exactRemQKCount ctx.m w b ctx.k 1 ∧
      layerW ctx.F h + (if V = 1 then 0 else w - gap2Q w b V) ≤ ctx.Δ + layerW (ctx.F_blue K_max) h := by
  intro w b
  have hh2 : 2 ≤ h := (Finset.mem_Icc.mp hh).1
  have hWh_le : layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h := by
    by_contra hgt; push Not at hgt; exact hnotT (mem_trappedLayers_iff.mpr ⟨hh, hgt⟩)
  have hpos : 1 ≤ layerW ctx.F' h := by omega
  obtain ⟨z, hzS', U, V, hU1, hV1, hUV, hAn, hBm, hEq⟩ :=
    layerW_shiftFam_achieved_UV ctx.hn ctx.hm ctx.hS' (by omega) hpos
  change layerW ctx.F' h = countGe ctx.n U + countGe ctx.m V - (ctx.d + ctx.Δ) - 1 at hEq
  have hΔ_add := ctx.Δ_eq_Δ_rest_add hK_max
  have hz_split : z ∈ ctx.S_rest K_max ∨ ∃ z₀ ∈ ctx.S_rest K_max, z = z₀ + w := by
    unfold CaseIICtx.S' at hzS'
    rcases mem_finsetAdd_iff.mp hzS' with ⟨a, haS, t, ht_ach, rfl⟩
    rcases mem_achievableSet_iff.mp ht_ach with ⟨Ks_R, hKs_sub, r₁, hr₁, rfl⟩
    by_cases hKm : K_max ∈ Ks_R
    · right
      refine ⟨a + ((Ks_R.erase K_max).sum (fun K => K.card / 2) + r₁), ?_, ?_⟩
      · unfold CaseIICtx.S_rest; rw [mem_finsetAdd_iff]
        refine ⟨a, haS, _, ?_, rfl⟩
        rw [mem_achievableSet_iff]
        refine ⟨Ks_R.erase K_max, ?_, r₁, hr₁, rfl⟩
        intro K hK
        have hKe := Finset.mem_erase.mp hK
        exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff).mpr ⟨hKe.1, List.mem_toFinset.mp (hKs_sub hKe.2)⟩)
      · have hsum := Finset.add_sum_erase Ks_R (fun K => K.card / 2) hKm
        dsimp only [w]; omega
    · left
      unfold CaseIICtx.S_rest; rw [mem_finsetAdd_iff]
      refine ⟨a, haS, _, ?_, rfl⟩
      rw [mem_achievableSet_iff]
      refine ⟨Ks_R, ?_, r₁, hr₁, rfl⟩
      intro K hK
      have hne : K ≠ K_max := fun heq => hKm (heq ▸ hK)
      exact List.mem_toFinset.mpr ((ctx.hnd.mem_erase_iff).mpr ⟨hne, List.mem_toFinset.mp (hKs_sub hK)⟩)
  have hU_hd : U ≤ ctx.n.headD 0 := le_headD_of_countGe_pos_mc ctx.hn (by omega)
  have hV_hd : V ≤ ctx.m.headD 0 := le_headD_of_countGe_pos_mc ctx.hm (by omega)
  have hKb := ctx.hK_bounds hK_max
  have hrem_n : countGe ctx.n U - (if U = 1 then w else gap2Q w b U) ≤
      exactRemQKCount ctx.n w b ctx.k U := by
    rw [hk0]; exact exactRemQKCount_ge_sub_k0 ctx.hn hKb.2.2.1 (by dsimp only [w, b]; omega) hU1 hU_hd
  have hrem_m : countGe ctx.m V - (if V = 1 then w else gap2Q w b V) ≤
      exactRemQKCount ctx.m w b ctx.k V := by
    rw [hk0]; exact exactRemQKCount_ge_sub_k0 ctx.hm hKb.2.2.1 (by dsimp only [w, b]; omega) hV1 hV_hd
  have hq_le_w : ∀ d, 2 ≤ d → gap2Q w b d ≤ w := fun d hd =>
    le_of_lt (gap2Q_lt_w (w := w) (bstar := b) hKb.2.2.1 (by dsimp only [w, b]; omega) hd)
  rcases hz_split with hz0 | ⟨z₀, hz0, rfl⟩
  · have hA_le : countGe ctx.n U - z ≤ if U = 1 then w else gap2Q w b U := by
      by_contra hgt; push Not at hgt
      have hred_pos : z < exactRemQKCount ctx.n w b ctx.k U := by
        split_ifs at hrem_n hgt <;> omega
      have hblue_pos : ctx.d + ctx.Δ_rest K_max - z < countGe ctx.m V := by
        have := ctx.hS_rest K_max z hz0; omega
      have hdom := F_red_dominates_UV ctx hK_max hz0 hred_pos hblue_pos
        (by omega : 1 ≤ h) hU1 hV1 (by omega : U + V = h + ctx.k + 1) le_rfl le_rfl
      split_ifs at hdom
      · omega
      · have hq := hq_le_w U (by omega); rw [show U - ctx.k = U by omega, Nat.min_eq_right (by omega)] at hdom; omega
    have hz_le := ctx.hS_rest K_max z hz0
    have hblue_pos : ctx.d + ctx.Δ_rest K_max - z < exactRemQKCount ctx.m w b ctx.k V := by
      split_ifs at hrem_m <;> first | omega | (have hq := hq_le_w V (by omega); omega)
    have hmt : 1 ≤ exactRemQKCount ctx.m w b ctx.k 1 :=
      le_trans (by omega : 1 ≤ exactRemQKCount ctx.m w b ctx.k V)
        (exactRemQKCount_antitone ctx.m w b ctx.k hV1)
    have hblue_dom : layerW ctx.F h + (if V = 1 then 0 else w - gap2Q w b V) ≤
        ctx.Δ + layerW (ctx.F_blue K_max) h := by
      have hm_val := isValidSeq_exactRemQK ctx.m w b ctx.k hmt
      have hBm_rem : ctx.d + ctx.Δ_rest K_max - z < countGe (exactRemQK ctx.m w b ctx.k) V := by
        rwa [countGe_exactRemQK ctx.m w b ctx.k hV1]
      have hge := layerW_shiftFam_ge_of_UV ctx.hn hm_val (ctx.hS_rest K_max) hz0
        (by omega : 1 ≤ h) hU1 hV1 (by omega : U + V = h + ctx.k + 1) hAn hBm_rem
      change _ ≤ layerW (ctx.F_blue K_max) h at hge
      rw [countGe_exactRemQK ctx.m w b ctx.k hV1] at hge
      rw [hk0] at hrem_m hge
      split_ifs at hrem_m ⊢ <;> first | omega | (have hq := hq_le_w V (by omega); omega)
    exact ⟨z, U, V, hz0, hU1, hV1, by omega, hAn, hBm, by omega, hA_le, hmt, hblue_dom⟩
  · exfalso
    have hz0_le := ctx.hS_rest K_max z₀ hz0
    have hred_pos : z₀ < exactRemQKCount ctx.n w b ctx.k U := by
      split_ifs at hrem_n <;> first | omega | (have hq := hq_le_w U (by omega); omega)
    have hblue_pos : ctx.d + ctx.Δ_rest K_max - z₀ < countGe ctx.m V := by omega
    have hdom := F_red_dominates_UV ctx hK_max hz0 hred_pos hblue_pos
      (by omega : 1 ≤ h) hU1 hV1 (by omega : U + V = h + ctx.k + 1) le_rfl le_rfl
    split_ifs at hdom
    · omega
    · have hq := hq_le_w U (by omega); rw [show U - ctx.k = U by omega, Nat.min_eq_right (by omega)] at hdom; omega
theorem trig_close_M1_tau11_zero (ctx : CaseIICtx)
    (hzo2 : IsZOCovered ctx 2)
    (hzo4 : ∀ h ∈ Finset.Icc 4 ctx.D, IsZOCovered ctx h)
    (hpay : layerW ctx.F 3 + 1 ≤ ctx.Δ + tauAB ctx.H 1 1 + ctx.Bonus) :
    ctx.Goal := by
  have hD5 := ctx.hD5
  rcases hzo2 with ⟨α₂, β₂, hsum2, _, hW2⟩
  let αf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 4 ctx.D then (hzo4 h hh).choose else 0
  let βf : ℕ → ℕ := fun h => if hh : h ∈ Finset.Icc 4 ctx.D then (hzo4 h hh).choose_spec.choose else 0
  have hpeel := degree_peel_sum_M1_plus_tau11 (D := ctx.D) (by omega) hsum2
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr αf βf
    (fun h hh => by simp only [αf, βf, dif_pos hh]; have r := (hzo4 h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
  change layerW ctx.F' 1 + tauAB ctx.H α₂ β₂ + tauAB ctx.H 1 1 +
    (∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + 1 at hpeel
  have hW1 : layerW ctx.F 1 ≤ ctx.Δ + layerW ctx.F' 1 := ctx.h1_untrapped
  have hhi_sum : ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h ≤
      (ctx.D - 3) * ctx.Δ + ∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 4 ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo4 h hh).choose_spec.choose_spec.2.2)
      _ = (ctx.D - 3) * ctx.Δ + ∑ h ∈ Finset.Icc 4 ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - 4 = ctx.D - 3 := by omega
          rw [this]
  have hsplit : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      layerW ctx.F 1 + layerW ctx.F 2 + layerW ctx.F 3 + ∑ h ∈ Finset.Icc 4 ctx.D, layerW ctx.F h := by
    have h1 : Finset.Icc 1 ctx.D = insert 1 (insert 2 (insert 3 (Finset.Icc 4 ctx.D))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp)]; omega
  have hΔ_sum : 3 * ctx.Δ + (ctx.D - 3) * ctx.Δ = ctx.D * ctx.Δ := by
    have h1 : 3 + (ctx.D - 3) = ctx.D := by omega
    calc 3 * ctx.Δ + (ctx.D - 3) * ctx.Δ = (3 + (ctx.D - 3)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [h1]
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith only [hW1, hW2, hhi_sum, hsplit, hΔ_sum, hpeel, hpay, he, hbon]
theorem trig_close_M1_tau11_skip (ctx : CaseIICtx) {s : ℕ}
    (hs4 : 4 ≤ s) (hsD : s ≤ ctx.D)
    (hzo2 : IsZOCovered ctx 2)
    (hzo_mid : ∀ h ∈ Finset.Icc 4 (s - 1), IsZOCovered ctx h)
    (surpHi : ℕ → ℕ)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F 3 + layerW ctx.F s + 1 ≤
      2 * ctx.Δ + tauAB ctx.H 1 1 + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  rcases hzo2 with ⟨α₂, β₂, hsum2, _, hW2⟩
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc 4 (s - 1) then (hzo_mid h h1).choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc 4 (s - 1) then (hzo_mid h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_M1_plus_tau11_skip (D := ctx.D) hs4 hsD hsum2
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr αf βf
    (fun h hh => by simp only [αf, βf, dif_pos hh]; have r := (hzo_mid h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by
      have hni : h ∉ Finset.Icc 4 (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.1)
  change layerW ctx.F' 1 + tauAB ctx.H α₂ β₂ + tauAB ctx.H 1 1 +
    (∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + 1 at hpeel
  have hW1 : layerW ctx.F 1 ≤ ctx.Δ + layerW ctx.F' 1 := ctx.h1_untrapped
  have hmid_sum : ∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h ≤
      (s - 4) * ctx.Δ + ∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h) := by
    calc ∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h
        ≤ ∑ h ∈ Finset.Icc 4 (s - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hzo_mid h hh).choose_spec.choose_spec.2.2)
      _ = (s - 4) * ctx.Δ + ∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s - 1 + 1 - 4 = s - 4 := by omega
          rw [this]
  have hhi_sum : (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) ≤
      (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (s + 1) ctx.D, (layerW ctx.F h + surpHi h)
        ≤ ∑ h ∈ Finset.Icc (s + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by
            have hni : h ∉ Finset.Icc 4 (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
            simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.2)
      _ = (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (s + 1) = ctx.D - s := by omega
          rw [this]
  have hsplit : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      layerW ctx.F 1 + layerW ctx.F 2 + layerW ctx.F 3 +
      (∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h) + layerW ctx.F s +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) := by
    have h1 := sum_Icc_split_skip (fun h => layerW ctx.F h) (M := 3) (s := s) (by omega) hs4 hsD
    have h2 : Finset.Icc 1 3 = insert 1 (insert 2 {3}) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton] at h1
    change _ = layerW ctx.F 1 + (layerW ctx.F 2 + layerW ctx.F 3) +
      (∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h) + layerW ctx.F s + _ at h1
    omega
  have hΔ_sum : 4 * ctx.Δ + (s - 4) * ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have h1 : 4 + (s - 4) + (ctx.D - s) = ctx.D := by omega
    calc 4 * ctx.Δ + (s - 4) * ctx.Δ + (ctx.D - s) * ctx.Δ = (4 + (s - 4) + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [h1]
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith only [hW1, hW2, hmid_sum, hhi_sum, hsplit, hΔ_sum, hpeel, hpay, he, hbon]
end
end Erdos561
end Mod248
section Mod249
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
private lemma three_no_fail {W b E B G : ℕ}
    (bound : 3*E+1 ≤ W+2*b) (bB : b≤B)
    (Bpos : 1≤B) (cash : B≤E) :
    ¬ PairFail22 W b (b/2) E G (E+1-B) := by
  intro fail
  rcases fail with first | ⟨_,second⟩ | ⟨_,third⟩ | ⟨_,fourth⟩ <;> omega
theorem noTrig_three_close {c : CaseIICtx} (top : CaseIITopData c)
    (w : TrappedWitness c 3) (nt : IsNoTrigBounded w)
    (allTau : ∀ h ∈ Icc 2 c.D, HasTauBound c h) : c.Goal := by
  have hu : w.u=2 := by have := w.huv; have := nt.1; have := nt.2.1; omega
  have hv : w.v=2 := by have := w.huv; have := nt.1; have := nt.2.1; omega
  let E := layerW c.F 3-c.Δ
  have ⟨ew,pw⟩ := w.hWh_sub_Δ
  change E=w.x_u+w.y_v-1-w.w_star at ew
  have pos : 0 < E := by dsimp only [E]; omega
  have base := noTrig_layerW_le_add_tauAB c w.hhT w nt.1 nt.2.1
  rw [hu,hv] at base
  change layerW c.F 3 ≤ c.Δ+tauAB c.H 1 1 at base
  have full : layerW c.F 3+(E+1-c.Bonus) ≤ c.Δ+tauAB c.H 1 1 := by
    by_cases cheap : E<c.Bonus
    · simpa only [Nat.sub_eq_zero_of_le cheap,add_zero] using base
    obtain ⟨r,b,_,_,red,blue,_,_⟩ := witness_multi_smart_full top w nt.1 nt.2.1
    rw [hu,hv] at red blue
    simp only [noTrigBCap,ite_true] at red blue
    have cap : w.b_star/2 ≤ 2*w.w_star+1 := by
      have le := c.hK_bounds w.hK
      change _ ≤ 2*(w.K_star.card/2)+1
      change bdryDef c.G c.D w.K_star/2 ≤ _
      omega
    have posX : 1≤w.x_u := by have lo : c.X.card+2≤w.x_u := w.hxu_lo; omega
    have posY : 1≤w.y_v := by have lo : 2≤w.y_v := w.hyv_lo; omega
    rcases smart_pair22_or_fail (b:=w.b_star) (bh:=w.b_star/2) (G_R:=r) (G_B:=b)
        (tgt:=E+1-c.Bonus) cap posX posY (by omega) with ⟨t,h1,h2,h3,h4⟩ | ⟨t,h1,h2,h3,h4⟩ | fail
    · exact (Nat.add_le_add_left h4 _).trans (red t h1 h2 h3)
    · exact (Nat.add_le_add_left h4 _).trans (blue t h1 h2 h3)
    · rw [← ew] at fail
      have hx : w.x_u ≤ (2*w.w_star+1+w.b_star)/3 := by simpa only [hu] using nt.2.2.1
      have hy : w.y_v ≤ (2*w.w_star+1+w.b_star)/3 := by simpa only [hv] using nt.2.2.2
      have vol : 3*E+1 ≤ w.w_star+2*w.b_star := by omega
      exact False.elim (three_no_fail vol (top.hbdry_bonus _ w.hK) c.hBonus_pos
        (Nat.le_of_not_gt cheap) fail)
  have cov2 := isZOCovered_at_two_of_hasTauBound c (allTau 2 (mem_Icc.mpr ⟨le_rfl,by have := c.hD5; omega⟩))
  by_cases above : ∀ h ∈ Icc 4 c.D, IsZOCovered c h
  · exact trig_close_M1_tau11_zero c cov2 above (by have := c.hBonus_pos; omega)
  obtain ⟨s,range,_,before⟩ := first_not_isZOCovered (by decide) above
  obtain ⟨hs,hd⟩ := mem_Icc.mp range
  refine trig_close_M1_tau11_skip c hs hd cov2 before (fun _ => 0)
    ?_ ?_
  · intro h hh
    have ran : h ∈ Icc 2 c.D := mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1; omega,(mem_Icc.mp hh).2⟩
    simpa only [add_zero,HasTauBound] using allTau h ran
  have anti : layerW c.F s ≤ layerW c.F 3 := layerW_shiftFam_antitone c.hn c.hm c.hS (by decide) (by omega)
  simp only [sum_const_zero,add_zero]
  dsimp only [E] at full
  omega
private lemma low_bounded_excess {Z b B E x y u v s : ℕ}
    (hu : 2 ≤ u) (hv : 2 ≤ v) (hs : 4 ≤ s)
    (sum : u+v=s+1) (econ : E+Z+1=x+y)
    (hx : x ≤ (2*Z+1+b)/(u+1)) (hy : y ≤ (2*Z+1+b)/(v+1))
    (hb : b ≤ B) : 12*E+5 ≤ 2*Z+7*B := by
  have aux {i t : ℕ} (h₁ : 2 ≤ i) (h₂ : 3 ≤ t) {p q : ℕ}
      (hp : p ≤ (2*Z+1+b)/(i+1)) (hq : q ≤ (2*Z+1+b)/(t+1))
      (add : E+Z+1=p+q) : 12*E+5 ≤ 2*Z+7*B := by
    have hp' := hp.trans (Nat.div_le_div_left (by omega : 3 ≤ i+1) (by decide))
    have hq' := hq.trans (Nat.div_le_div_left (by omega : 4 ≤ t+1) (by decide))
    omega
  rcases le_total u v with h | h
  · exact aux hu (by omega) hx hy econ
  · exact aux hv (by omega) hy hx (by omega)
theorem noTrig_low_trapped_after_trigger {c : CaseIICtx} (top : CaseIITopData c)
    (hall : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∃ z : TrappedWitness c h, IsNoTrigBounded z)
    {m s : ℕ} (w : TrappedWitness c m) (z : TrappedWitness c s) (nt : IsNoTrigBounded z)
    (size : z.w_star ≤ w.w_star) (ms : m < s) (s5 : s ≤ 5)
    (low : ∀ h ∈ Icc 1 (m-1), layerW c.F h ≤ c.Δ + layerW c.F' h)
    (mid : ∀ h ∈ Icc m (s-1), IsZOCovered c h)
    (cost : c.Δ + c.Bonus < layerW c.F s) (hu : 2 ≤ w.u) (hv : 2 ≤ w.v)
    (hit : gap2Q w.w_star w.b_star w.u < w.x_u ∨ gap2Q w.w_star w.b_star w.v < w.y_v) :
    c.Goal := by
  have hm : 3 ≤ m := by have := w.huv; omega
  have bonus := c.hBonus_pos
  have bw : w.b_star ≤ c.Bonus := top.hbdry_bonus _ w.hK
  have bz : z.b_star ≤ c.Bonus := top.hbdry_bonus _ z.hK
  let E := layerW c.F s - c.Δ
  have eb : c.Bonus < E := by dsimp [E]; omega
  have identity : E+z.w_star+1 = z.x_u+z.y_v := by
    have h := z.hWh_sub_Δ; dsimp [E]; omega
  have vol := low_bounded_excess nt.1 nt.2.1 (by omega) z.huv identity nt.2.2.1 nt.2.2.2 bz
  have vol' : 12*E+5 ≤ 2*z.w_star+7*z.b_star :=
    low_bounded_excess nt.1 nt.2.1 (by omega) z.huv identity nt.2.2.1 nt.2.2.2 le_rfl
  have smallB (one : c.Bonus = 1) : w.b_star=0 ∧ z.b_star=0 := by
    constructor <;> by_contra! pos
    · have h := bonus_ge2_of_bdry_pos c top w.hK (by change 1 ≤ w.b_star; omega); omega
    · have h := bonus_ge2_of_bdry_pos c top z.hK (by change 1 ≤ z.b_star; omega); omega
  have budget : E+3 ≤ w.w_star - (2*w.w_star+1+w.b_star)/3 + c.Bonus := by
    by_cases one : c.Bonus=1
    · obtain ⟨wb,zb⟩ := smallB one
      omega
    · omega
  obtain ⟨gR,gB,_,_,red,blue,_,_⟩ := witness_multi_smart_full top w hu hv
  let q (i : ℕ) := (2*w.w_star+1+noTrigBCap w.b_star w.u w.v)/(i+1)
  have cap (i : ℕ) : q i ≤ gap2Q w.w_star w.b_star i := by
    apply Nat.div_le_div_right
    apply Nat.add_le_add_left
    unfold noTrigBCap; split <;> omega
  have credit (i : ℕ) (h : 2 ≤ i) : E+3 ≤ w.w_star+gR+gB - q i + c.Bonus := by
    have hd := (cap i).trans (Nat.div_le_div_left (by omega : 3 ≤ i+1) (by decide))
    omega
  have hs : layerW c.F m + (w.w_star+gR+gB - q w.u) ≤ c.Δ + tauAB c.H (w.u-1) (w.v-1) ∨
      layerW c.F m + (w.w_star+gR+gB - q w.v) ≤ c.Δ + tauAB c.H (w.u-1) (w.v-1) := by
    rcases hit with h | h
    · left
      have yp : 2 ≤ w.y_v := w.hyv_lo
      simpa only [q,Nat.sub_zero] using red 0 (Nat.zero_le _) (by omega)
        (by simp only [Nat.sub_zero]; have := (cap w.u).trans_lt h; dsimp [q] at this; omega)
    · right
      have xp : c.X.card+2 ≤ w.x_u := w.hxu_lo
      simpa only [q,Nat.sub_zero] using blue 0 (Nat.zero_le _) (by omega)
        (by simp only [Nat.sub_zero]; have := (cap w.v).trans_lt h; dsimp [q] at this; omega)
  have log : Nat.log 2 (m-1) ≤ 1 := (Nat.log_mono_right (by omega : m-1 ≤ 3)).trans (by decide)
  refine trig_close_topTau_skip_allM_exp c (M := m-1) (s := s)
    (α₀ := w.u-1) (β₀ := w.v-1) (by omega) (by omega) z.hh_bounds.2 (by omega) (by omega)
    (by have := w.huv; omega) low (fun h hh => mid h
      (mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1; omega,(mem_Icc.mp hh).2⟩)) (fun _ => 0)
    (fun h hh => by
      simpa only [add_zero] using noTrig_any_layer_covered c hall
        (h := h) (mem_Icc.mpr ⟨by have := (mem_Icc.mp hh).1; omega,(mem_Icc.mp hh).2⟩)) ?_
  simp only [Nat.sub_add_cancel (by omega : 1 ≤ m),Finset.sum_const_zero,add_zero]
  have cu := credit w.u hu
  have cv := credit w.v hv
  dsimp only [E] at cu cv
  split <;> omega
end Erdos561
end Mod249
section Mod250
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
noncomputable section
lemma hK_bounds_3b_add2_le (ctx : CaseIICtx) {K : Finset (Fin ctx.N)} (hK : K ∈ ctx.Ks) :
    3 * bdryDef ctx.G ctx.D K + 2 ≤ 2 * (K.card / 2) ∧
    (bdryDef ctx.G ctx.D K % 2 = 1 → 3 * bdryDef ctx.G ctx.D K + 3 ≤ 2 * (K.card / 2)) := by
  have ⟨h3b, hpar, _, hD2w⟩ := ctx.hK_bounds hK
  exact ⟨by omega, fun hodd => by omega⟩
lemma isZOCovered_two_of_noFB (ctx : CaseIICtx) (hnoFB : ¬ HasFitBdry ctx) :
    IsZOCovered ctx 2 :=
  isZOCovered_at_two_of_hasTauBound ctx
    (trig_all_hasTauBound ctx hnoFB (Finset.mem_Icc.mpr ⟨le_rfl, by have := ctx.hD5; omega⟩))
theorem trig_close_M1_tau11_skip_all (ctx : CaseIICtx) {s α₂ β₂ S₂ : ℕ}
    (hs4 : 4 ≤ s) (hsD : s ≤ ctx.D)
    (hsum2 : α₂ + β₂ = 1) (hW2 : layerW ctx.F 2 + S₂ ≤ ctx.Δ + tauAB ctx.H α₂ β₂)
    (surpMid surpHi : ℕ → ℕ)
    (hmid : ∀ h ∈ Finset.Icc 4 (s - 1),
      ∃ α β, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
        layerW ctx.F h + surpMid h ≤ ctx.Δ + tauAB ctx.H α β)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F 3 + layerW ctx.F s + 1 ≤
      2 * ctx.Δ + S₂ + tauAB ctx.H 1 1 +
        (∑ h ∈ Finset.Icc 4 (s - 1), surpMid h) +
        (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  let αf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc 4 (s - 1) then (hmid h h1).choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose else 0
  let βf : ℕ → ℕ := fun h =>
    if h1 : h ∈ Finset.Icc 4 (s - 1) then (hmid h h1).choose_spec.choose
    else if h2 : h ∈ Finset.Icc (s + 1) ctx.D then (hhi h h2).choose_spec.choose else 0
  have hpeel := degree_peel_sum_M1_plus_tau11_skip (D := ctx.D) hs4 hsD hsum2
    ctx.hn ctx.hm ctx.hS' ctx.hH_arr αf βf
    (fun h hh => by simp only [αf, βf, dif_pos hh]; have r := (hmid h hh).choose_spec.choose_spec; exact ⟨r.1, r.2.1⟩)
    (fun h hh => by
      have hni : h ∉ Finset.Icc 4 (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
      simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.1)
  change layerW ctx.F' 1 + tauAB ctx.H α₂ β₂ + tauAB ctx.H 1 1 +
    (∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h)) +
    (∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h)) ≤ ctx.H.edgeSet.ncard + 1 at hpeel
  have hW1 : layerW ctx.F 1 ≤ ctx.Δ + layerW ctx.F' 1 := ctx.h1_untrapped
  have hmid_sum : (∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h) + (∑ h ∈ Finset.Icc 4 (s - 1), surpMid h) ≤
      (s - 4) * ctx.Δ + ∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc 4 (s - 1), (layerW ctx.F h + surpMid h)
        ≤ ∑ h ∈ Finset.Icc 4 (s - 1), (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by simp only [αf, βf, dif_pos hh]; exact (hmid h hh).choose_spec.choose_spec.2.2)
      _ = (s - 4) * ctx.Δ + ∑ h ∈ Finset.Icc 4 (s - 1), tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : s - 1 + 1 - 4 = s - 4 := by omega
          rw [this]
  have hhi_sum : (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) + (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) ≤
      (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ h ∈ Finset.Icc (s + 1) ctx.D, (layerW ctx.F h + surpHi h)
        ≤ ∑ h ∈ Finset.Icc (s + 1) ctx.D, (ctx.Δ + tauAB ctx.H (αf h) (βf h)) :=
          Finset.sum_le_sum (fun h hh => by
            have hni : h ∉ Finset.Icc 4 (s - 1) := by simp only [Finset.mem_Icc]; have := (Finset.mem_Icc.mp hh).1; omega
            simp only [αf, βf, dif_neg hni, dif_pos hh]; exact (hhi h hh).choose_spec.choose_spec.2)
      _ = (ctx.D - s) * ctx.Δ + ∑ h ∈ Finset.Icc (s + 1) ctx.D, tauAB ctx.H (αf h) (βf h) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.card_Icc]
          have : ctx.D + 1 - (s + 1) = ctx.D - s := by omega
          rw [this]
  have hsplit : ∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h =
      layerW ctx.F 1 + layerW ctx.F 2 + layerW ctx.F 3 +
      (∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h) + layerW ctx.F s +
      (∑ h ∈ Finset.Icc (s + 1) ctx.D, layerW ctx.F h) := by
    have h1 := sum_Icc_split_skip (fun h => layerW ctx.F h) (M := 3) (s := s) (by omega) hs4 hsD
    have h2 : Finset.Icc 1 3 = insert 1 (insert 2 {3}) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton] at h1
    change _ = layerW ctx.F 1 + (layerW ctx.F 2 + layerW ctx.F 3) +
      (∑ h ∈ Finset.Icc 4 (s - 1), layerW ctx.F h) + layerW ctx.F s + _ at h1
    omega
  have hΔ_sum : 4 * ctx.Δ + (s - 4) * ctx.Δ + (ctx.D - s) * ctx.Δ = ctx.D * ctx.Δ := by
    have h1 : 4 + (s - 4) + (ctx.D - s) = ctx.D := by omega
    calc 4 * ctx.Δ + (s - 4) * ctx.Δ + (ctx.D - s) * ctx.Δ = (4 + (s - 4) + (ctx.D - s)) * ctx.Δ := by ring
      _ = ctx.D * ctx.Δ := by rw [h1]
  have he : ctx.D * ctx.Δ + ctx.E_const + ctx.H.edgeSet.ncard ≤ ctx.G.edgeSet.ncard := ctx.he_tot
  have hbon : ctx.need + ctx.Bonus = ctx.E_const := by
    have := ctx.hneed; dsimp only [CaseIICtx.Bonus]; omega
  change (∑ h ∈ Finset.Icc 1 ctx.D, layerW ctx.F h) + ctx.need ≤ ctx.G.edgeSet.ncard
  linarith only [hW1, hW2, hmid_sum, hhi_sum, hsplit, hΔ_sum, hpeel, hpay, he, hbon]
theorem trig_close_M1_tau11_skip_mid (ctx : CaseIICtx) {s : ℕ}
    (hs4 : 4 ≤ s) (hsD : s ≤ ctx.D)
    (hzo2 : IsZOCovered ctx 2)
    (surpMid surpHi : ℕ → ℕ)
    (hmid : ∀ h ∈ Finset.Icc 4 (s - 1),
      ∃ α β, α + β = h - 1 ∧ (α = 0 ∨ β = 0 ∨ (Even α ∧ Even β)) ∧
        layerW ctx.F h + surpMid h ≤ ctx.Δ + tauAB ctx.H α β)
    (hhi : ∀ h ∈ Finset.Icc (s + 1) ctx.D,
      ∃ α β, α + β = h - 1 ∧ layerW ctx.F h + surpHi h ≤ ctx.Δ + tauAB ctx.H α β)
    (hpay : layerW ctx.F 3 + layerW ctx.F s + 1 ≤
      2 * ctx.Δ + tauAB ctx.H 1 1 +
        (∑ h ∈ Finset.Icc 4 (s - 1), surpMid h) +
        (∑ h ∈ Finset.Icc (s + 1) ctx.D, surpHi h) + ctx.Bonus) :
    ctx.Goal := by
  rcases hzo2 with ⟨α₂, β₂, hsum2, _, hW2⟩
  exact trig_close_M1_tau11_skip_all ctx (S₂ := 0) hs4 hsD hsum2
    (by simpa using hW2) surpMid surpHi hmid hhi (by simpa using hpay)
end
end Erdos561
end Mod250
