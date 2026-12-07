import Mathlib.Order.Lattice.Nat
import Conjectures.Erdos.P561.M10
import Conjectures.Erdos.P561.M31
import Conjectures.Erdos.P561.M34
import Conjectures.Erdos.P561.M36
import Conjectures.Erdos.P561.M37
import Conjectures.Erdos.P561.M38
import Conjectures.Erdos.P561.M39
import Conjectures.Erdos.P561.M41
import Conjectures.Erdos.P561.M52
/- Adapted from github.com/rleshner/erdos-561 (1abd4cd12c3782d22916dbf41f4dfaf26c8f4cbc), MIT License, Copyright (c) 2026 Robert Leshner. -/
section Mod327
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
private theorem last_width_after_sublist {c : CaseIICtx} (top : CaseIITopData c)
    (fail : ¬c.Goal) {P : List (Finset (Fin c.N))} (sub : P.Sublist c.Ks)
    {m : ℕ} (bound : ∀ K∈P, K.card/2 ≤ m) (pay : c.need ≤ prefixCredit c.G c.D P) :
    layerW c.F c.D < prefixMass P+m := by
  have eqF : c.F = shiftFam c.n c.m c.d c.S 0 := by change shiftFam _ _ _ _ c.k=_; rw [top.hk0]
  have hi : IH_shift_le c.k c.L_bound := c.hIH
  rw [top.hL_eq,eqF,top.hk0] at hi
  have head := top.hell
  rw [eqF] at head
  have ar : ArrowsFam c.G c.F := c.hG
  rw [eqF] at ar
  have bad : ¬targetLFam c.F≤c.G.edgeSet.ncard := fun le => fail (top.goal_iff.mpr le)
  have positive : 1≤layerW c.F (c.D+1) := by
    obtain ⟨a,b,mem,_⟩ := top.hex_top
    have va := isValidSeq_length_pos (c.hF_val _ mem).1
    have vb := isValidSeq_length_pos (c.hF_val _ mem).2
    change 1≤a.length at va
    change 1≤b.length at vb
    have sup := Finset.le_sup (f:=fun p : List ℕ × List ℕ => p.1.length+p.2.length-1) mem
    change a.length+b.length-1≤lenFam c.F at sup
    exact Finset.card_pos.mpr ⟨2,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,top.hell.ge⟩⟩
  have cost := top.hneed_eq
  rw [eqF] at cost bad positive
  rw [cost] at pay
  have hx : c.D*(∅ : Finset (Fin c.N)).card+(deleteVertsEdges (delIntEdgesList c.G c.Ks) ∅).edgeSet.ncard
      ≤ (delIntEdgesList c.G c.Ks).edgeSet.ncard := by simp only [card_empty,mul_zero,zero_add,deleteVertsEdges_empty,le_refl]
  have real : P≠[] := by
    intro eq
    change layerW _ _ ≤ prefixCredit _ _ P at pay
    simp only [eq,prefixCredit,List.map_nil,List.sum_nil] at pay
    omega
  obtain ⟨h,hh,_,small⟩ := exists_layer_in_prefix_band (show 3≤c.D by have := c.hD5; omega)
    c.hn c.hm c.hS ar head hi (c.hnd.sublist sub) (c.hdisj.sublist sub)
    sub.subset (fun K hK => (c.hcomp K hK).toOddDegDComp) hx real bound pay bad
  rw [← eqF,card_empty,Nat.add_zero] at small
  exact (layerW_antitone_h c.F (mem_Icc.mp hh).2).trans_lt small
theorem fitBdry_reserve_complement {c : CaseIICtx} (top : CaseIITopData c)
    {A : Finset (Fin c.N)} (hA : A∈c.Ks) {m : ℕ}
    (bound : ∀ K∈c.Ks.erase A, K.card/2 ≤ m)
    (pay : c.need ≤ prefixCredit c.G c.D (c.Ks.erase A)) :
    c.Goal ∨ layerW c.F c.D+A.card/2+c.X.card < c.Δ+m := by
  by_cases goal : c.Goal
  · exact .inl goal
  right
  have weight : prefixMass c.Ks = A.card/2+prefixMass (c.Ks.erase A) :=
    ((List.perm_cons_erase hA).map (fun K => K.card/2)).sum_eq
  have tail := last_width_after_sublist top goal (List.erase_sublist ..) bound pay
  change _ < prefixMass c.Ks+c.X.card+m
  omega
end Erdos561
end Mod327
section Mod328
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
theorem fitBdry_selective_mixed_data {c : CaseIICtx} (top : CaseIITopData c)
    {L : Finset (Fin c.N)} (mem : L ∈ c.Ks) {P : List (Finset (Fin c.N))}
    (sub : P.Sublist c.Ks) {p : ℕ} (positive : 1≤p) :
    let A := cappedRemQ c.n (L.card/2) (bdryDef c.G c.D L) p
    let B := cappedRemQ c.m (L.card/2) (bdryDef c.G c.D L) p
    let J := finsetAdd (finsetAdd c.S {0,p}) (achievableSet P ∅)
    let F := shiftFam A B (c.d+p+prefixMass P) J 0
    (∀ z∈J, z≤c.d+p+prefixMass P) ∧
      ArrowsFam (delIntEdgesList (delIntEdges c.G L) P) F ∧ targetLFam F<c.L_bound := by
  let w := L.card/2
  let b := bdryDef c.G c.D L
  let A := cappedRemQ c.n w b p
  let B := cappedRemQ c.m w b p
  let S := finsetAdd c.S {0,p}
  let J := finsetAdd S (achievableSet P ∅)
  let F := shiftFam A B (c.d+p+prefixMass P) J 0
  obtain ⟨va,ca⟩ := cappedRemQ_spec c.hn w b p positive
  obtain ⟨vb,cb⟩ := cappedRemQ_spec c.hm w b p positive
  have ar : ArrowsFam c.G (shiftFam c.n c.m c.d c.S 0) := top.hk0 ▸ c.hG
  have shift : finsetAdd c.S (achievableSet ([] : List (Finset (Fin c.N))) ∅) = c.S := by
    ext z
    simp [mem_finsetAdd_iff,mem_achievableSet_iff]
  have member : L ∈ [L] := List.mem_singleton_self _
  have defect := sum_degree_delIntEdgesList_le_bdryDef member (c.hcomp _ mem)
  have first : ArrowsFam (delIntEdges c.G L) (shiftFam A B (c.d+p) S 0) := by
    apply arrows_mixed_endpoints c.hn c.hm c.hS positive
    · have h := arrowsFam_exactRemQK_shiftFam_red c.hn c.hm c.hS ar [L] (by simp) member ∅ (c.hodd _ mem) defect
      simpa [List.erase_cons_head,delIntEdgesList,deleteVertsEdges_empty,shift,w,b] using h
    · have h := arrowsFam_exactRemQK_shiftFam_blue c.hn c.hm c.hS ar [L] (by simp) member ∅ (c.hodd _ mem) defect
      simpa [List.erase_cons_head,delIntEdgesList,deleteVertsEdges_empty,shift,w,b] using h
  have bounded (z : ℕ) (hz : z∈S) : z≤c.d+p := by
    obtain ⟨t,ht,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hz
    exact Nat.add_le_add (c.hS t ht) (by simp only [mem_insert,mem_singleton] at hi; omega)
  have disj := c.hdisj.sublist sub
  have nodup := c.hnd.sublist sub
  have arr : ArrowsFam (delIntEdgesList (delIntEdges c.G L) P) F := by
    simpa only [card_empty,Nat.add_zero,deleteVertsEdges_empty,S,J,F,prefixMass] using
      arrowsFam_shiftFam_of_oddDegD_extract va vb bounded first P nodup disj ∅
  have offset (j) (hj : j ∈ achievableSet P (∅ : Finset (Fin c.N))) : j≤prefixMass P := by
    simpa only [card_empty,Nat.add_zero,prefixMass] using achievableSet_le_delta nodup hj
  have finalBound (z) (hz : z ∈ J) : z ≤ c.d+p+prefixMass P := by
    obtain ⟨a,ha,j,hj,rfl⟩ := mem_finsetAdd_iff.mp hz
    exact Nat.add_le_add (bounded a ha) (offset j hj)
  have vf : IsValidFam F := isValidFam_shiftFam va vb _ _ _
  have strict (h : ℕ) (hh : 1≤h) (pos : 0<layerW F h) : layerW F h<layerW c.F h := by
    obtain ⟨z,hz,u,v,hu,hv,sum,red,blue,width⟩ := layerW_shiftFam_achieved_UV va vb finalBound hh pos
    obtain ⟨s,hs,x,hx,rfl⟩ := mem_finsetAdd_iff.mp hz
    obtain ⟨t,ht,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hs
    have rx := offset x hx
    have td := c.hS t ht
    have lim : i≤p := by simp only [mem_insert,mem_singleton] at hi; omega
    have a := (ca u hu).le.trans (min_le_left ..)
    have b := (cb v hv).le.trans (min_le_left ..)
    have pre := layerW_shiftFam_ge_of_UV (k:=c.k) c.hn c.hm c.hS ht hh hu hv
      (by rw [top.hk0]; exact sum) (by omega) (by omega)
    change _ ≤ layerW c.F h at pre
    change layerW F h = _ at width
    omega
  have lt : targetLFam F<c.L_bound := by
    rw [top.hL_eq]
    by_cases zero : targetLFam F=0
    · rw [zero,←top.hL_eq]
      exact (Nat.zero_le _).trans_lt c.hF'_lt
    let I := Icc 1 (ellFam F 2)
    have eq := targetLFam_eq_sum_layerW vf
    change targetLFam F=∑ h∈I,layerW F h at eq
    have ne : ∃ h∈I,0<layerW F h := by
      by_contra! none
      exact zero (eq.trans (sum_eq_zero (fun h hh => Nat.eq_zero_of_le_zero (none h hh))))
    obtain ⟨h,hh,pos⟩ := ne
    have per (i : ℕ) (hi : i∈I) : layerW F i≤layerW c.F i := by
      by_cases z : layerW F i=0
      · rw [z]; exact Nat.zero_le _
      exact (strict i (mem_Icc.mp hi).1 (Nat.pos_of_ne_zero z)).le
    have smaller : (∑ i∈I,layerW F i)<∑ i∈I,layerW c.F i :=
      sum_lt_sum per ⟨h,hh,strict h (mem_Icc.mp hh).1 pos⟩
    exact eq ▸ smaller.trans_le (sum_layerW_Icc_le_targetLFam c.hF_val _)
  exact ⟨finalBound,arr,lt⟩
theorem fitBdry_selective_mixed_sublist_close {c : CaseIICtx} (top : CaseIITopData c)
    {L : Finset (Fin c.N)} (mem : L ∈ c.Ks) {P : List (Finset (Fin c.N))}
    (sub : P.Sublist c.Ks) (outside : L∉P) {p : ℕ} (positive : 1≤p)
    (topfund : c.need≤(c.D-bdryDef c.G c.D L)/2+prefixCredit c.G c.D P)
    (rows : (∑ h∈Icc 1 c.D,layerW c.F h) ≤ c.D*(L.card/2+prefixMass P)+
      ∑ h∈Icc 1 c.D,layerW (shiftFam (cappedRemQ c.n (L.card/2) (bdryDef c.G c.D L) p)
        (cappedRemQ c.m (L.card/2) (bdryDef c.G c.D L) p) (c.d+p+prefixMass P)
        (finsetAdd (finsetAdd c.S {0,p}) (achievableSet P ∅)) 0) h) : c.Goal := by
  let w := L.card/2
  let b := bdryDef c.G c.D L
  let A := cappedRemQ c.n w b p
  let B := cappedRemQ c.m w b p
  let S := finsetAdd c.S {0,p}
  let J := finsetAdd S (achievableSet P ∅)
  let F := shiftFam A B (c.d+p+prefixMass P) J 0
  have va := (cappedRemQ_spec c.hn w b p positive).1
  have vb := (cappedRemQ_spec c.hm w b p positive).1
  have vf : IsValidFam F := isValidFam_shiftFam va vb _ _ _
  have disj := c.hdisj.sublist sub
  have nodup := c.hnd.sublist sub
  obtain ⟨finalBound,arr,lt⟩ := fitBdry_selective_mixed_data top mem sub positive
  change ArrowsFam (delIntEdgesList (delIntEdges c.G L) P) F at arr
  change targetLFam F<c.L_bound at lt
  have low := c.hIH (Nat.zero_le c.k) va vb finalBound arr lt
  have sum := (sum_layerW_Icc_le_targetLFam vf c.D).trans low
  have pair (J) (hJ : J∈P) : Disjoint L J :=
    c.hdisj.forall mem (sub.subset hJ) (fun eq => outside (eq ▸ hJ))
  have edges := delIntEdgesList_edges_sum c.G (L::P) (List.pairwise_cons.mpr ⟨pair,disj⟩)
  simp only [List.map_cons,List.sum_cons,delIntEdgesList] at edges
  have localEdge (J) (hJ : J∈c.Ks) :
      (inducedOn c.G J).edgeSet.ncard = c.D*(J.card/2)+(c.D-bdryDef c.G c.D J)/2 := by
    have card : (J.card-1)/2=J.card/2 := by have := c.hodd _ hJ; omega
    simpa only [card] using oddDegDComp_edges (c.hcomp _ hJ).toOddDegDComp
  have rest : (P.map (fun J => (inducedOn c.G J).edgeSet.ncard)).sum =
      c.D*prefixMass P+prefixCredit c.G c.D P := by
    rw [←List.sum_toFinset _ nodup]
    rw [sum_congr rfl (fun K hK => localEdge K (sub.subset (List.mem_toFinset.mp hK)))]
    rw [sum_add_distrib,←mul_sum,List.sum_toFinset _ nodup,List.sum_toFinset _ nodup]
  rw [localEdge L mem,rest] at edges
  change (∑ h∈Icc 1 c.D,layerW c.F h)≤c.D*(L.card/2+prefixMass P)+∑ h∈Icc 1 c.D,layerW F h at rows
  rw [Nat.mul_add] at rows
  unfold CaseIICtx.Goal
  omega
theorem fitBdry_selective_mixed_close {c : CaseIICtx} (top : CaseIITopData c)
    {L : Finset (Fin c.N)} (mem : L ∈ c.Ks) {p : ℕ} (positive : 1 ≤ p)
    (topfund : c.need ≤ (c.D-bdryDef c.G c.D L)/2)
    (rows : (∑ h∈Icc 1 c.D, layerW c.F h) ≤ c.D*(L.card/2)+
      ∑ h∈Icc 1 c.D, layerW (shiftFam (cappedRemQ c.n (L.card/2) (bdryDef c.G c.D L) p)
        (cappedRemQ c.m (L.card/2) (bdryDef c.G c.D L) p) (c.d+p) (finsetAdd c.S {0,p}) 0) h) :
    c.Goal := by
  have shift : finsetAdd (finsetAdd c.S {0,p}) (achievableSet ([] : List (Finset (Fin c.N))) ∅) =
      finsetAdd c.S {0,p} := by
    ext z; simp [mem_finsetAdd_iff,mem_achievableSet_iff]
  apply fitBdry_selective_mixed_sublist_close top mem (P:=[]) (List.nil_sublist _) (by simp) positive
  · simpa only [prefixCredit,List.map_nil,List.sum_nil,Nat.add_zero] using topfund
  · simpa only [prefixMass,List.map_nil,List.sum_nil,Nat.add_zero,shift] using rows
end Erdos561
end Mod328
section Mod329
namespace Erdos561
open Finset
open scoped Classical
noncomputable def fitBdrySelected (c : CaseIICtx) (K : Finset (Fin c.N)) (p : ℕ) :=
  shiftFam (cappedRemQ c.n (K.card/2) (bdryDef c.G c.D K) p)
    (cappedRemQ c.m (K.card/2) (bdryDef c.G c.D K) p) (c.d+p) (finsetAdd c.S {0,p}) 0
private lemma capped_loss {n : List ℕ} (hn : IsValidSeq n) {k b p h : ℕ}
    (hp : 1≤p) (pdef : p=gap2Q k b 2) (hh : 1≤h) :
    countGe n h ≤ countGe (cappedRemQ n k b p) h+(if h=1 then k-p else 0) := by
  have spec := (cappedRemQ_spec hn k b p hp).2 h hh
  by_cases pos : 0<countGe n h
  · have raw := exactRemQKCount_ge_sub n k b 0 (v:=h) le_rfl (le_headD_of_countGe_pos hn pos)
    simp only [if_neg (by omega : ¬h≤0),Nat.sub_zero] at raw
    by_cases one : h=1
    · have := min_le_left k (gap2Q k b h)
      rw [spec,if_pos one]
      omega
    · have q := gap2Q_anti k b (by omega : 2≤h)
      rw [spec,if_neg one]
      omega
  · omega
lemma fitBdry_selected_cell {c : CaseIICtx} {K : Finset (Fin c.N)} {p h u v z : ℕ}
    (hp : 1≤p) (pdef : p=gap2Q (K.card/2) (bdryDef c.G c.D K) 2)
    (hz : z∈c.S) (hu : 1≤u) (hv : 1≤v) (eq : u+v=h+1)
    (use : ∃ d0, (d0=0 ∨ d0=p) ∧
      z+d0+(if u=1 then K.card/2-p else 0)<countGe c.n u ∧
      (c.d-z)+(p-d0)+(if v=1 then K.card/2-p else 0)<countGe c.m v) :
    countGe c.n u+countGe c.m v-c.d-1 ≤ layerW (fitBdrySelected c K p) h+p+
      (if u=1 then K.card/2-p else 0)+(if v=1 then K.card/2-p else 0) := by
  obtain ⟨d0,dich,r,b⟩ := use
  let a := cappedRemQ c.n (K.card/2) (bdryDef c.G c.D K) p
  let m := cappedRemQ c.m (K.card/2) (bdryDef c.G c.D K) p
  have va : IsValidSeq a := (cappedRemQ_spec c.hn _ _ _ hp).1
  have vb : IsValidSeq m := (cappedRemQ_spec c.hm _ _ _ hp).1
  have size : d0≤p := by omega
  have zd := c.hS z hz
  have capA := capped_loss c.hn hp pdef hu
  have capB := capped_loss c.hm hp pdef hv
  change countGe c.n u ≤ countGe a u+_ at capA
  change countGe c.m v ≤ countGe m v+_ at capB
  have mz : z+d0 ∈ finsetAdd c.S {0,p} := mem_finsetAdd_iff.mpr
    ⟨z,hz,d0,by simpa only [mem_insert,mem_singleton] using dich,rfl⟩
  have bd (i) (hi : i∈finsetAdd c.S {0,p}) : i≤c.d+p := by
    obtain ⟨x,xs,f,fs,rfl⟩ := mem_finsetAdd_iff.mp hi
    have fs' : f=0 ∨ f=p := by simpa only [mem_insert,mem_singleton] using fs
    have := c.hS x xs
    omega
  have row := layerW_shiftFam_ge_of_UV (k:=0) va vb bd mz (by omega : 1≤h)
    hu hv (by omega) (by omega : _ < countGe a u) (by omega : _ < countGe m v)
  change countGe a u+countGe m v-(c.d+p)-1≤layerW (fitBdrySelected c K p) h at row
  omega
private theorem attained {c : CaseIICtx} {h : ℕ} (top : CaseIITopData c)
    (hh : 1≤h) (positive : 1≤layerW c.F h) :
    ∃ z ∈ c.S, ∃ u v, 1≤u ∧ 1≤v ∧ u+v=h+1 ∧
      z<countGe c.n u ∧ c.d-z<countGe c.m v ∧
      layerW c.F h=countGe c.n u+countGe c.m v-c.d-1 := by
  obtain ⟨z,hm,u,v,hu,hv,eq,ar,bl,width⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS hh positive
  rw [top.hk0,Nat.add_zero] at eq
  exact ⟨z,hm,u,v,hu,hv,eq,ar,bl,width⟩
lemma fitBdry_selected_source {c : CaseIICtx} (top : CaseIITopData c)
    {K : Finset (Fin c.N)} {p h u v : ℕ} (hp : 1≤p)
    (pdef : p=gap2Q (K.card/2) (bdryDef c.G c.D K) 2)
    (hu : 1≤u) (hv : 1≤v) (eq : u+v=h+1)
    {A B : List ℕ} (mem : (A,B)∈c.F)
    (dom : layerW c.F h≤countGe c.n u+countGe c.m v-c.d-1)
    (use : ∃ d0, (d0=0 ∨ d0=p) ∧ (d0+(if u=1 then K.card/2-p else 0))<countGe A u ∧
      p-d0+(if v=1 then K.card/2-p else 0)<countGe B v) :
    layerW c.F h ≤ layerW (fitBdrySelected c K p) h+p+
      (if u=1 then K.card/2-p else 0)+(if v=1 then K.card/2-p else 0) := by
  obtain ⟨z,hz,aw,bw⟩ := fitBdry_source_drops top.hk0 mem
  obtain ⟨d0,d,r,b⟩ := use
  rw [aw,ns_countGe_drop_antitone c.hn.2.2] at r
  rw [bw,ns_countGe_drop_antitone c.hm.2.2] at b
  exact dom.trans (fitBdry_selected_cell hp pdef hz hu hv eq ⟨d0,d,by omega,by omega⟩)
lemma fitBdry_selected_high {c : CaseIICtx} (top : CaseIITopData c)
    {K : Finset (Fin c.N)} {p h : ℕ} (hp : 1≤p) (pk : p≤K.card/2)
    (pdef : p=gap2Q (K.card/2) (bdryDef c.G c.D K) 2) (hh : 3≤h)
    (tall : 3*(K.card/2) ≤ 2*layerW c.F h) (mid : 2*p≤layerW c.F h) :
    layerW c.F h≤layerW (fitBdrySelected c K p) h+K.card/2 := by
  obtain ⟨z,hz,u,v,hu,hv,eq,r,b,width⟩ := attained (h:=h) top (by omega) (by omega)
  by_cases u1 : u=1
  · subst u
    have vh : v=h := by omega
    subst v
    let A := c.n.drop z
    let B := c.m.drop (c.d-z)
    have mem : (A,B)∈c.F := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 hz r b
    have a : countGe A 1=c.n.length-z := by
      change countGe (c.n.drop z) 1=_
      rw [ns_countGe_drop_antitone c.hn.2.2,countGe_one_eq_length c.hn]
    have al : countGe A 1=A.length := countGe_one_eq_length (c.hF_val _ mem).1
    have bl : countGe B h=countGe c.m h-(c.d-z) := ns_countGe_drop_antitone c.hm.2.2 _ _
    have bp : 1≤countGe B h := by omega
    have parity := fitBdry_source_parity_count top mem h
    have bound := Nat.mul_le_mul_right (countGe B h) (show 2≤2*((h-1)/2) by omega)
    rw [countGe_one_eq_length c.hn] at r width
    have zd := c.hS z hz
    apply (fitBdry_selected_source (h:=h) top hp pdef (Nat.le_refl 1) (by omega : 1≤h) (by omega) mem
      (by rw [countGe_one_eq_length c.hn]; exact width.le) ⟨p,Or.inr rfl,by simp only [ite_true]; omega,
      by simp only [if_neg (show h≠1 by omega),Nat.add_zero,Nat.sub_self]; omega⟩).trans
    simp only [ite_true, if_neg (show h≠1 by omega),Nat.add_zero]; omega
  by_cases v1 : v=1
  · subst v
    have uh : u=h := by omega
    subst u
    let A := c.n.drop z
    let B := c.m.drop (c.d-z)
    have mem : (A,B)∈c.F := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 hz r b
    have ms : (B,A)∈c.swap.F := by
      rw [show c.swap.F=c.F.image Prod.swap from shiftFam_swap c.hS]; exact mem_image.mpr ⟨_,mem,rfl⟩
    have ar : countGe A h=countGe c.n h-z := ns_countGe_drop_antitone c.hn.2.2 _ _
    have ap : 1≤countGe A h := by omega
    have bl : countGe B 1=c.m.length-(c.d-z) := by
      change countGe (c.m.drop _) 1=_
      rw [ns_countGe_drop_antitone c.hm.2.2,countGe_one_eq_length c.hm]
    have bc : countGe B 1=B.length := countGe_one_eq_length (c.hF_val _ mem).2
    have parity := fitBdry_source_parity_count top.swap ms h
    have bound := Nat.mul_le_mul_right (countGe A h) (show 2≤2*((h-1)/2) by omega)
    rw [countGe_one_eq_length c.hm] at b width
    have zd := c.hS z hz
    apply (fitBdry_selected_source (h:=h) top hp pdef (by omega : 1≤h) (Nat.le_refl 1) (by omega) mem
      (by rw [countGe_one_eq_length c.hm]; exact width.le) ⟨0,Or.inl rfl,by simp only [if_neg (show h≠1 by omega),Nat.add_zero]; omega,
      by simp only [Nat.sub_zero, ite_true]; omega⟩).trans
    simp only [ite_true, if_neg (show h≠1 by omega),Nat.add_zero]; omega
  · have hit : ∃ d0, (d0=0 ∨ d0=p) ∧ z+d0<countGe c.n u ∧ c.d-z+(p-d0)<countGe c.m v := by
      have zd := c.hS z hz
      by_cases ax : z+p<countGe c.n u
      · exact ⟨p,Or.inr rfl,ax,by omega⟩
      exact ⟨0,Or.inl rfl,by omega,by omega⟩
    have low := fitBdry_selected_cell (h:=h) hp pdef hz hu hv eq (by simpa only [if_neg u1,if_neg v1,Nat.add_zero] using hit)
    simp only [if_neg u1,if_neg v1,Nat.add_zero] at low
    omega
private lemma selected_one {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) {K : Finset (Fin c.N)} {p : ℕ}
    (big : w.w_star+2≤countGe w.b' 2) (low : K.card/2-p<w.a'.length)
    (small : K.card/2≤w.w_star) (hp : 1≤p) (pk : p≤K.card/2)
    (pdef : p=gap2Q (K.card/2) (bdryDef c.G c.D K) 2) :
    layerW c.F 1 ≤ layerW (fitBdrySelected c K p) 1+K.card/2+(K.card/2-p) := by
  by_cases positive : 1≤layerW c.F 1
  swap
  · omega
  obtain ⟨_,_,u,v,hu,hv,eq,_,_,width⟩ := attained top le_rfl positive
  have u1 : u=1 := by omega
  have v1 : v=1 := by omega
  rw [u1,v1] at width
  have al : w.a'.length≤w.a.length := by change (w.a.drop _).length≤_; simp
  have bt : countGe w.b' 2≤w.b'.length := List.length_filter_le ..
  have bl : w.b'.length≤w.b.length := by change (w.b.drop _).length≤_; simp
  have b := fitBdry_selected_source (h:=1) top hp pdef le_rfl le_rfl rfl w.hmem width.le
    ⟨0,Or.inl rfl,by rw [countGe_one_eq_length w.ha]; simp; omega,
      by rw [countGe_one_eq_length w.hb]; simp; omega⟩
  simpa only [ite_true, Nat.add_assoc,Nat.add_sub_of_le pk] using b
private lemma selected_donor {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w r)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1)
    {K : Finset (Fin c.N)} {p : ℕ} (hp : 1≤p) (pk : p≤K.card/2)
    (pdef : p=gap2Q (K.card/2) (bdryDef c.G c.D K) 2)
    (mass : 2*(K.card/2)≤c.Δ) :
    layerW c.F r≤layerW (fitBdrySelected c K p) r+p := by
  obtain ⟨u,v,hu,hv,eq,bound,raw,t,ht,ar,bl⟩ := fitBdry_nonZO_uv_with_source top.hk0 w hno z.hh z.hnotZO
  have gt := z.hgt
  have short : w.a'.length≤w.w_star := by linarith only [o.hfitA,w.hK_card,Nat.zero_le (excessSum w.a')]
  have u2 : u≠1 := by
    rintro rfl
    have vr : v=r := by omega
    rw [vr,countGe_one_eq_length w.ha'] at bound
    omega
  have v2 : v≠1 := by omega
  have td := c.hS t ht
  have use : ∃ d0, (d0=0 ∨ d0=p) ∧ t+d0<countGe c.n u ∧ c.d-t+(p-d0)<countGe c.m v := by
    by_cases a : t+p<countGe c.n u
    · exact ⟨p,Or.inr rfl,a,by omega⟩
    exact ⟨0,Or.inl rfl,by omega,by omega⟩
  have pay := fitBdry_selected_cell (h:=r) hp pdef ht hu (by omega : 1≤v) eq
    (by simpa only [if_neg u2,if_neg v2,Nat.add_zero] using use)
  simp only [if_neg u2,if_neg v2,Nat.add_zero] at pay
  omega
private lemma selected_two {c : CaseIICtx} {K : Finset (Fin c.N)} {p j : ℕ}
    (top : CaseIITopData c) (w : TrappedWitness c j)
    (big : w.w_star+2≤countGe w.b' 2)
    (low : K.card/2-p < w.a'.length-countGe w.a' 2) (small : K.card/2≤w.w_star)
    (hp : 1≤p) (pk : p≤K.card/2) (pdef : p=gap2Q (K.card/2) (bdryDef c.G c.D K) 2)
    (wide : 2*(K.card/2)<layerW c.F 2) :
    layerW c.F 2 ≤ layerW (fitBdrySelected c K p) 2+K.card/2 := by
  obtain ⟨z,hz,u,v,hu,hv,sum,red,blue,width⟩ := attained top (h:=2) (by decide) (by omega)
  obtain ⟨i,hi,aw,bw⟩ := fitBdry_k0_witness_shift w top.hk0
  have nle : countGe c.n 2 ≤ c.n.length := List.length_filter_le ..
  have mle : countGe c.m 2 ≤ c.m.length := List.length_filter_le ..
  have redtail : w.a'=c.n.drop (i+w.W₁) := by change w.a.drop w.W₁=_; rw [aw,List.drop_drop]
  have short := low
  rw [redtail,List.length_drop,ns_countGe_drop_antitone c.hn.2.2] at short
  have enough : K.card/2-p < w.a.length := by rw [aw,List.length_drop]; omega
  have bluecnt : p<countGe w.b 2 := by
    change _ ≤ countGe (w.b.drop (w.W₂+c.X.card)) 2 at big
    rw [ns_countGe_drop_antitone w.hb.2.2] at big
    omega
  have ai : i<countGe c.n 1 := by
    have a := isValidSeq_length_pos w.ha
    rw [countGe_one_eq_length c.hn,aw,List.length_drop] at *; omega
  have bi : c.d-i<countGe c.m 2 := by rw [bw,ns_countGe_drop_antitone c.hm.2.2] at bluecnt; omega
  have base := layerW_shiftFam_ge_of_UV (h:=2) (k:=c.k) c.hn c.hm c.hS hi (by decide)
    (U:=1) (V:=2) (by decide) (by decide) (by rw [top.hk0]) ai bi
  change _≤layerW c.F 2 at base
  by_cases one : u=1
  · rw [one,show v=2 by omega] at width
    have a := fitBdry_selected_source top hp pdef (by decide : 1≤1) (by decide : 1≤2)
      (by decide : 1+2=2+1) w.hmem width.le
      (by refine ⟨0,.inl rfl,?_,?_⟩ <;> simp only [if_neg (by decide : ¬(2:ℕ)=1),if_true,Nat.zero_add,Nat.sub_zero,Nat.add_zero,
        countGe_one_eq_length w.ha] <;> omega)
    simp only [if_neg (by decide : ¬(2:ℕ)=1),if_true,Nat.add_zero] at a
    omega
  rw [show u=2 by omega,show v=1 by omega,countGe_one_eq_length c.hm] at width
  rw [countGe_one_eq_length c.hn] at base
  have original : K.card/2-p < c.m.length-countGe c.m 2 := by omega
  obtain ⟨A,B,mem,ra,bl,_,_⟩ := top.hex_top
  obtain ⟨va,vb⟩ := c.hF_val _ mem
  have a2 : 1≤countGe A 2 := (getElem_ge_iff_lt_countGe va.2.2 (isValidSeq_length_pos va) 2).mp ra
  have b2 : 1≤countGe B 2 := (getElem_ge_iff_lt_countGe vb.2.2 (isValidSeq_length_pos vb) 2).mp bl
  obtain ⟨t,ht,ta,tb⟩ := fitBdry_source_drops top.hk0 mem
  have td := c.hS t ht
  have aeq : countGe A 2+t=countGe c.n 2 := by rw [ta,ns_countGe_drop_antitone c.hn.2.2] at a2 ⊢; omega
  have beq : B.length+(c.d-t)=c.m.length := by
    have pos := isValidSeq_length_pos vb
    rw [tb,List.length_drop] at pos ⊢; omega
  have blen : K.card/2-p < B.length := by rw [tb,ns_countGe_drop_antitone c.hm.2.2] at b2; omega
  have side : ∃ d0, (d0=0 ∨ d0=p) ∧ d0 < countGe A 2 ∧ p-d0+(K.card/2-p)<B.length := by
    by_cases many : K.card/2<B.length
    · exact ⟨0,.inl rfl,by omega,by omega⟩
    · exact ⟨p,.inr rfl,by omega,by omega⟩
  rw [←countGe_one_eq_length c.hm] at width
  have b := fitBdry_selected_source top hp pdef (by decide : 1≤2) (by decide : 1≤1)
    (by decide : 2+1=2+1) mem width.le
    (by simpa only [if_pos (show (1:ℕ)=1 from rfl),if_neg (by decide : ¬(2:ℕ)=1),if_true,Nat.add_zero,countGe_one_eq_length vb] using side)
  simp only [if_neg (by decide : ¬(2:ℕ)=1),if_true,Nat.add_zero] at b
  omega
private lemma selective_sum {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w r)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks) (mass : K.card/2+w.w_star≤c.Δ)
    (small : K.card/2≤w.w_star) (j3 : 3≤j) (big : w.w_star+2≤countGe w.b' 2)
    (pack : j*countGe w.b' j≤w.w_star) (x2 : countGe w.a' 2+2≤countGe w.b' j)
    (unpaid : ¬w.w_star≤2*(c.Bonus+(c.Δ+tauAB c.H 0 1-layerW c.F 2)+
      (∑ h ∈ Icc 3 c.D, fitBdrySplitSlack c h)+1))
    (rowTwo : ∀ p, 1≤p → p≤K.card/2 → p=gap2Q (K.card/2) (bdryDef c.G c.D K) 2 →
      K.card/2-p<w.a'.length-countGe w.a' 2 → 2*(K.card/2)<layerW c.F 2 →
      layerW c.F 2≤layerW (fitBdrySelected c K p) 2+K.card/2) :
    let p := gap2Q (K.card/2) (bdryDef c.G c.D K) 2
    (∑ h∈Icc 1 c.D,layerW c.F h) ≤ c.D*(K.card/2)+(∑ h∈Icc 1 c.D,layerW (fitBdrySelected c K p) h) := by
  intro p
  let k := K.card/2
  let b := bdryDef c.G c.D K
  have ko := (c.hcomp _ mem).hge
  have odd := c.hodd K mem
  have bound := c.hK_bounds mem
  have geom : 3*b < 2*k := by
    have bd : 3*b<c.D := bound.1
    have kd : c.D≤2*k := bound.2.2.2
    omega
  have k3 : 3≤k := bound.2.2.1
  have eq : p=(2*k+1+b)/3 := rfl
  have pk : p≤k := by omega
  have hp : 1≤p := by omega
  have db : b≤c.Bonus := top.hbdry_bonus _ mem
  have d5 := c.hD5
  have tail := single_le_sum (f:=fitBdrySplitSlack c) (fun _ _ => Nat.zero_le _)
    (mem_Icc.mpr (show 3≤c.D ∧ c.D≤c.D by omega))
  have slack := fitBdry_split_slack (c:=c) (h:=c.D) (a:=0) (b:=c.D-1) (Nat.zero_add _)
  have hD : 3*k≤2*layerW c.F c.D := by
    change k+w.w_star≤c.Δ at mass
    omega
  have mid : 2*p≤layerW c.F c.D := by
    change k+w.w_star≤c.Δ at mass
    omega
  have loc := fitBdry_open_mixed_anchor_eq w o.hu1
  have trap := (mem_trappedLayers_iff.mp w.hhT).2
  have y3 := Nat.mul_le_mul_right (countGe w.b' j) j3
  have sz : w.w_star+2≤w.a'.length+countGe w.b' j := by omega
  have low : k-p<w.a'.length-countGe w.a' 2 := by
    change k≤w.w_star at small
    omega
  have lo2 := layerW_antitone_h c.F (show 2≤j by omega)
  have wide : 2*k<layerW c.F 2 := by
    change k+w.w_star≤c.Δ at mass
    change k≤w.w_star at small
    omega
  have one := selected_one top w big (K:=K) (by change k-p<_;omega) small hp pk rfl
  have two := rowTwo p hp pk rfl low wide
  have donor := selected_donor top w o z hno (K:=K) hp pk rfl (by change 2*k≤_; change k+w.w_star≤c.Δ at mass;change k≤w.w_star at small;omega)
  have zr := mem_Icc.mp z.hh
  have all (h) (hh : h∈Icc 2 c.D) : layerW c.F h ≤ layerW (fitBdrySelected c K p) h+k := by
    have hh' := mem_Icc.mp hh
    by_cases h2 : h=2
    · simpa [h2,k] using two
    have mon := layerW_antitone_h c.F hh'.2
    exact fitBdry_selected_high top hp pk rfl (by omega) (by change 3*k≤_;omega) (by omega)
  let T := (Icc 2 c.D).erase r
  have sum := sum_le_sum (s:=T) (fun h hh => all h (mem_of_mem_erase hh))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at sum
  have table (f : ℕ → ℕ) : (∑ h ∈ Icc 1 c.D,f h) = f 1+((∑ h ∈ T,f h)+f r) := by
    rw [sum_erase_add (Icc 2 c.D) f z.hh]
    have ids : Icc 1 c.D=insert 1 (Icc 2 c.D) := by ext h; simp; omega
    rw [ids,sum_insert (by simp)]
  rw [table (layerW c.F),table (layerW (fitBdrySelected c K p))]
  have card : T.card+2=c.D := by
    have q := card_erase_add_one z.hh
    rw [Nat.card_Icc] at q
    change T.card+1=_ at q
    omega
  have arith : T.card*k+2*k=c.D*k := by rw [← Nat.add_mul,card]
  change layerW c.F 1 ≤ _+k+(k-p) at one
  change _≤_+T.card*k at sum
  change _ ≤ c.D*k+_
  omega
noncomputable def fitBdrySelectedAfter {c : CaseIICtx} (K : Finset (Fin c.N)) (p : ℕ)
    (P : List (Finset (Fin c.N))) :=
  shiftFam (cappedRemQ c.n (K.card/2) (bdryDef c.G c.D K) p)
    (cappedRemQ c.m (K.card/2) (bdryDef c.G c.D K) p) (c.d+p+prefixMass P)
    (finsetAdd (finsetAdd c.S {0,p}) (achievableSet P ∅)) 0
theorem fitBdry_selected_after_retains {c : CaseIICtx} {K : Finset (Fin c.N)} {p g : ℕ}
    (hp : 1≤p) (P : List (Finset (Fin c.N))) (nd : P.Nodup)
    (small : ∀ L∈P,L.card/2≤g+1) (high : prefixMass P+g<layerW (fitBdrySelected c K p) c.D)
    {h : ℕ} (hh : h∈Icc 1 c.D) :
    layerW (fitBdrySelected c K p) h ≤ prefixMass P+layerW (fitBdrySelectedAfter K p P) h := by
  let a := cappedRemQ c.n (K.card/2) (bdryDef c.G c.D K) p
  let b := cappedRemQ c.m (K.card/2) (bdryDef c.G c.D K) p
  have va : IsValidSeq a := (cappedRemQ_spec c.hn _ _ _ hp).1
  have vb : IsValidSeq b := (cappedRemQ_spec c.hm _ _ _ hp).1
  have bd (i) (hi : i∈finsetAdd c.S {0,p}) : i≤c.d+p := by
    obtain ⟨x,xs,f,fs,rfl⟩ := mem_finsetAdd_iff.mp hi
    have fs' : f=0 ∨ f=p := by simpa only [mem_insert,mem_singleton] using fs
    have := c.hS x xs
    omega
  have ⟨hlo,hD⟩ := mem_Icc.mp hh
  have wide := high.trans_le (layerW_antitone_h _ hD)
  by_contra! bad
  obtain ⟨L,mem,large⟩ := component_weight_of_trapped_layer (g:=g) va vb (k:=0) bd P nd ∅ hlo
    (by simpa only [fitBdrySelected,a,b,prefixMass,card_empty,Nat.add_zero] using wide)
    (by simpa only [fitBdrySelectedAfter,fitBdrySelected,a,b,prefixMass,card_empty,Nat.add_zero] using bad)
  have := small L mem
  omega
private theorem selected_after_sum {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w r)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1)
    (j3 : 3≤j) (big : w.w_star+2≤countGe w.b' 2)
    (pack : j*countGe w.b' j≤w.w_star) (x2 : countGe w.a' 2+2≤countGe w.b' j)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks) (P : List (Finset (Fin c.N))) (nd : P.Nodup)
    (light : ∀ L∈P,L.card/2≤w.w_star/2+c.Bonus+1)
    (mass : K.card/2+w.w_star+prefixMass P ≤ c.Δ)
    (unpaid : ¬w.w_star≤2*(c.Bonus+(c.Δ+tauAB c.H 0 1-layerW c.F 2)+
      (∑ h ∈ Icc 3 c.D, fitBdrySplitSlack c h)+1)) :
    let p := gap2Q (K.card/2) (bdryDef c.G c.D K) 2
    (∑ h∈Icc 1 c.D,layerW c.F h) ≤ c.D*(K.card/2+prefixMass P)+
      (∑ h∈Icc 1 c.D,layerW (fitBdrySelectedAfter K p P) h) := by
  intro p
  let k := K.card/2
  let b := bdryDef c.G c.D K
  have geom : 3*b<2*k := (c.hK_bounds mem).1.trans_le (c.hK_bounds mem).2.2.2
  have k3 : 3≤k := (c.hK_bounds mem).2.2.1
  have eq : p=(2*k+1+b)/3 := rfl
  have pk : p≤k := by omega
  have hp : 1≤p := by omega
  have db : b≤c.Bonus := top.hbdry_bonus _ mem
  have small : k≤w.w_star := Nat.div_le_div_right (o.hK_max _ mem)
  have d5 := c.hD5
  have tail := single_le_sum (f:=fitBdrySplitSlack c) (fun _ _ => Nat.zero_le _)
    (mem_Icc.mpr (show 3≤c.D ∧ c.D≤c.D by omega))
  have slack := fitBdry_split_slack (c:=c) (h:=c.D) (a:=0) (b:=c.D-1) (Nat.zero_add _)
  change k+w.w_star+prefixMass P≤c.Δ at mass
  have last := fitBdry_selected_high (h:=c.D) top hp pk rfl (by omega) (by change 3*k≤_;omega) (by omega)
  change _ ≤ layerW (fitBdrySelected c K p) c.D+k at last
  have total := sum_le_sum (s:=Icc 1 c.D) (fun h hh =>
    fitBdry_selected_after_retains (K:=K) hp P nd light (by omega) hh)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc] at total
  have paid := selective_sum top w o z hno mem (by change k+w.w_star≤_;omega) small j3 big pack x2 unpaid
    (fun _ ep le eq lo hi => selected_two top w big lo small ep le eq hi)
  change _ ≤ c.D*k+∑h∈Icc 1 c.D,layerW (fitBdrySelected c K p) h at paid
  simp only [Nat.add_sub_cancel] at total
  change _ ≤ c.D*(k+prefixMass P)+_
  rw [Nat.mul_add, Nat.add_assoc]
  exact paid.trans (Nat.add_le_add_left total _)
theorem fitBdry_blue_selective_rest_close {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w r)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1)
    (j3 : 3≤j) (big : w.w_star+2≤countGe w.b' 2)
    (pack : j*countGe w.b' j≤w.w_star) (x2 : countGe w.a' 2+2≤countGe w.b' j)
    (trigger : gap2Q w.w_star w.b_star 2<countGe w.b' 2)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks.erase w.K_star)
    (light : ∀ L∈(c.Ks.erase w.K_star).erase K,L.card/2≤w.w_star/2+c.Bonus+1)
    (topfund : c.need≤prefixCredit c.G c.D (c.Ks.erase w.K_star)) : c.Goal := by
  by_cases paid : w.w_star ≤ 2*(c.Bonus+(c.Δ+tauAB c.H 0 1-layerW c.F 2)+
      (∑ h ∈ Icc 3 c.D, fitBdrySplitSlack c h)+1)
  · exact fitBdry_blue_split_budget top w o hno trigger paid
  let R := c.Ks.erase w.K_star
  let P := R.erase K
  have perm := List.perm_cons_erase mem
  have frontierMass : prefixMass c.Ks=w.w_star+prefixMass R :=
    ((List.perm_cons_erase w.hK).map (fun L=>L.card/2)).sum_eq
  have secondMass : prefixMass R=K.card/2+prefixMass P :=
    (perm.map (fun L=>L.card/2)).sum_eq
  have credit : prefixCredit c.G c.D R=(c.D-bdryDef c.G c.D K)/2+prefixCredit c.G c.D P :=
    (perm.map (fun L=>(c.D-bdryDef c.G c.D L)/2)).sum_eq
  have allMass : prefixMass c.Ks≤c.Δ := Nat.le_add_right ..
  have sub : P.Sublist c.Ks := (List.erase_sublist ..).trans (List.erase_sublist ..)
  have nd : R.Nodup := c.hnd.erase _
  have kMem := List.mem_of_mem_erase mem
  have kp := (c.hK_bounds kMem).2.2.1
  let p := gap2Q (K.card/2) (bdryDef c.G c.D K) 2
  have hp : 1≤p := by unfold p gap2Q; omega
  apply fitBdry_selective_mixed_sublist_close top kMem sub nd.not_mem_erase hp (credit ▸ topfund)
  exact selected_after_sum top w o z hno j3 big pack x2 kMem P (nd.erase _) light (by omega) paid
theorem fitBdry_funded_sublist_close {c : CaseIICtx} (top : CaseIITopData c)
    {P : List (Finset (Fin c.N))} (sub : P.Sublist c.Ks) (ne : P≠[])
    {M : ℕ} (largest : ∀ L∈P,L.card/2≤M) (topfund : c.need≤prefixCredit c.G c.D P)
    (wide : prefixMass P+M≤layerW c.F c.D) : c.Goal := by
  have eq : shiftFam c.n c.m c.d c.S 0 = c.F := by unfold CaseIICtx.F; rw [top.hk0]
  have ih : IH_shift_k0 (targetLFam (shiftFam c.n c.m c.d c.S 0)) := by
    rw [eq,← top.hL_eq]
    exact top.hk0 ▸ c.hIH
  have arr : ArrowsFam c.G (shiftFam c.n c.m c.d c.S 0) := eq ▸ c.hG
  have len : ellFam (shiftFam c.n c.m c.d c.S 0) 2 = c.D+1 := eq ▸ top.hell
  have fund : layerW (shiftFam c.n c.m c.d c.S 0) (c.D+1)≤prefixCredit c.G c.D P := by
    rw [eq,← top.hneed_eq];exact topfund
  apply top.goal_iff.mpr
  rw [←eq]
  by_contra fail
  have d5 := c.hD5
  obtain ⟨h,hh,_,band⟩ := exists_layer_in_prefix_band (by omega : 3≤c.D)
    c.hn c.hm c.hS arr len ih (c.hnd.sublist sub) (c.hdisj.sublist sub)
    sub.subset (fun J hj => (c.hcomp J hj).toOddDegDComp) (X:=∅) (by simp [deleteVertsEdges_empty]) ne
    largest fund fail
  rw [eq,card_empty,Nat.add_zero] at band
  exact (Nat.not_lt_of_ge (wide.trans (layerW_antitone_h c.F (mem_Icc.mp hh).2))) band
theorem fitBdry_blue_leave_two_close {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1)
    (trigger : gap2Q w.w_star w.b_star 2<countGe w.b' 2)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks.erase w.K_star)
    (heavy : w.w_star/2≤K.card/2+c.Bonus+1)
    (ne : (c.Ks.erase w.K_star).erase K≠[])
    (topfund : c.need≤prefixCredit c.G c.D ((c.Ks.erase w.K_star).erase K)) : c.Goal := by
  by_cases paid : w.w_star ≤ 2*(c.Bonus+(c.Δ+tauAB c.H 0 1-layerW c.F 2)+
      (∑ h ∈ Icc 3 c.D, fitBdrySplitSlack c h)+1)
  · exact fitBdry_blue_split_budget top w o hno trigger paid
  let R := c.Ks.erase w.K_star
  let P := R.erase K
  have frontierMass : prefixMass c.Ks=w.w_star+prefixMass R :=
    ((List.perm_cons_erase w.hK).map (fun L=>L.card/2)).sum_eq
  have secondMass : prefixMass R=K.card/2+prefixMass P :=
    ((List.perm_cons_erase mem).map (fun L=>L.card/2)).sum_eq
  have sub : P.Sublist c.Ks := (List.erase_sublist ..).trans (List.erase_sublist ..)
  apply fitBdry_funded_sublist_close top sub ne
    (fun J jmem => Nat.div_le_div_right (o.hK_max J (sub.subset jmem))) topfund
  have d5 := c.hD5
  have tail := single_le_sum (f:=fitBdrySplitSlack c) (fun _ _ => Nat.zero_le _)
    (mem_Icc.mpr (show 3≤c.D ∧ c.D≤c.D by omega))
  have slack := fitBdry_split_slack (c:=c) (h:=c.D) (a:=0) (b:=c.D-1) (Nat.zero_add _)
  have mass : prefixMass c.Ks≤c.Δ := Nat.le_add_right ..
  change prefixMass P+w.w_star≤layerW c.F c.D
  omega
theorem fitBdry_omit_two_funding {c : CaseIICtx} {K J : Finset (Fin c.N)}
    (k : K∈c.Ks) (j : J∈c.Ks.erase K) {B C : ℕ}
    (bounds : ∀ Q∈c.Ks,max 1 (bdryDef c.G c.D Q)≤B ∧ C≤(c.D-bdryDef c.G c.D Q)/2)
    (pay : c.Ks.length*B≤(c.Ks.length-2)*C) :
    c.need ≤ prefixCredit c.G c.D ((c.Ks.erase K).erase J) := by
  let P := (c.Ks.erase K).erase J
  have length : P.length=c.Ks.length-2 := by
    simp only [P,List.length_erase_of_mem j,List.length_erase_of_mem k];omega
  have charges (L : List (Finset (Fin c.N))) (sub : L.Sublist c.Ks) :
      (L.map (fun Q=>max 1 (bdryDef c.G c.D Q))).sum≤L.length*B := by
    induction L with
    | nil => simp
    | cons Q L ih =>
      have head := (bounds Q (sub.subset (List.mem_cons_self ..))).1
      have tail := ih ((List.sublist_cons_self ..).trans sub)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have credits (L : List (Finset (Fin c.N))) (sub : L.Sublist c.Ks) :
      L.length*C≤prefixCredit c.G c.D L := by
    induction L with
    | nil => simp [prefixCredit]
    | cons Q L ih =>
      have head := (bounds Q (sub.subset (List.mem_cons_self ..))).2
      have tail := ih ((List.sublist_cons_self ..).trans sub)
      simp only [prefixCredit,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
      omega
  have cp := credits P ((List.erase_sublist ..).trans (List.erase_sublist ..))
  rw [length] at cp
  exact c.hneed_bdry.trans ((charges c.Ks (List.Sublist.refl _)).trans (pay.trans cp))
theorem fitBdry_omit_two_eight {c : CaseIICtx} {K J : Finset (Fin c.N)}
    (top : CaseIITopData c) (k : K∈c.Ks) (j : J∈c.Ks.erase K)
    (degree : c.D=8) (three : 3≤c.Ks.length) :
    c.need ≤ prefixCredit c.G c.D ((c.Ks.erase K).erase J) := by
  let P := (c.Ks.erase K).erase J
  have sub : P.Sublist c.Ks := (List.erase_sublist ..).trans (List.erase_sublist ..)
  have size : P.length=c.Ks.length-2 := by
    simp only [P,List.length_erase_of_mem j,List.length_erase_of_mem k];omega
  have bound (L : List (Finset (Fin c.N))) (sub : L.Sublist c.Ks) :
      L.length*3 ≤ prefixCredit c.G c.D L := by
    induction L with
    | nil => simp
    | cons Q L ih =>
      have head := top.hbdry3 Q (sub.subset (List.mem_cons_self ..))
      have tail := ih ((List.sublist_cons_self ..).trans sub)
      simp only [prefixCredit,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
      omega
  have total := bound P sub
  rw [size] at total
  apply le_trans _ total
  obtain few | ⟨cap,positive⟩ := top.hneed_count 2
    (fun Q mem => by have := top.hbdry3 Q mem; omega)
  · omega
  have limit : c.β-c.α≤2 := by have := c.hα3; have := c.hsum; omega
  have count := positive (by rw [degree]; decide)
  have := Nat.mul_le_mul_right c.Ks.length limit
  omega
theorem fitBdry_omit_two_small_degree {c : CaseIICtx} {K J : Finset (Fin c.N)}
    (top : CaseIITopData c) (k : K∈c.Ks) (j : J∈c.Ks.erase K)
    (small : c.D≤9) (three : 3≤c.Ks.length) (five : c.D=5 → 4≤c.Ks.length)
    :
    c.need ≤ prefixCredit c.G c.D ((c.Ks.erase K).erase J) := by
  have d5 := c.hD5
  by_cases d8 : c.D=8
  · exact fitBdry_omit_two_eight top k j d8 three
  by_cases eq5 : c.D=5
  · apply fitBdry_omit_two_funding k j (B:=1) (C:=2)
    · intro Q mem
      have := top.hbdry7 Q mem (by omega)
      omega
    · have := five eq5
      omega
  apply fitBdry_omit_two_funding k j (B:=1) (C:=3)
  · intro Q mem
    have bound := top.hbdry3 Q mem
    have parity := (c.hcomp Q mem).hb_par
    by_cases d7 : c.D≤7
    · have := top.hbdry7 Q mem d7
      omega
    · omega
  · omega
end Erdos561
end Mod329
section Mod330
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
theorem fitBdry_blue_many_close {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w r)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1)
    (j3 : 3≤j) (big : w.w_star+2≤countGe w.b' 2)
    (pack : j*countGe w.b' j≤w.w_star) (x2 : countGe w.a' 2+2≤countGe w.b' j)
    (trigger : gap2Q w.w_star w.b_star 2<countGe w.b' 2) (many : 2≤c.Ks.length)
    (regime : c.D≠5 ∨ c.Ks.length≠3 ∨ c.need≤2) : c.Goal := by
  let P := c.Ks.erase w.K_star
  have len := (List.perm_cons_erase w.hK).length_eq
  change c.Ks.length=P.length+1 at len
  have ne : P.toFinset.Nonempty := by
    have l : P ≠ [] := fun h => by simp only [h,List.length_nil] at len; omega
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil P l
    exact ⟨x,List.mem_toFinset.mpr hx⟩
  obtain ⟨A,a,maximum⟩ := exists_max_image P.toFinset (fun K => K.card/2) ne
  have memA := List.mem_toFinset.mp a
  by_cases light : ∀ B∈P.erase A,B.card/2≤w.w_star/2+c.Bonus+1
  · exact fitBdry_blue_selective_rest_close top w o z hno j3 big pack x2 trigger memA light
      (top.hneed_omit _ w.hK many)
  push Not at light
  obtain ⟨B,bb,bigB⟩ := light
  have b := List.mem_of_mem_erase bb
  have bp := List.mem_toFinset.mpr b
  have bigA := bigB.trans_le (maximum B bp)
  have nd : P.Nodup := c.hnd.erase _
  have sub (K : Finset (Fin c.N)) (hk : K∈P) : K∈c.Ks.toFinset.erase w.K_star :=
    mem_erase.mpr ⟨fun eq => c.hnd.not_mem_erase (eq ▸ hk),List.mem_toFinset.mpr (List.mem_of_mem_erase hk)⟩
  have ba : B≠A := fun eq => nd.not_mem_erase (eq ▸ bb)
  by_cases large : 9≤c.D
  · exact fitBdry_blue_three_large top w o hno trigger (sub _ memA) (mem_erase.mpr ⟨ba,sub _ b⟩) bigA bigB large
  let R := P.erase A
  have lR : P.length=R.length+1 := (List.perm_cons_erase memA).length_eq
  have bR : B∈R := bb
  have notNil : R≠[] := fun eq => by simp only [eq,List.not_mem_nil] at bR
  have three : 3≤c.Ks.length := by have p := List.length_pos_iff.mpr notNil; omega
  apply fitBdry_blue_leave_two_close top w o hno trigger memA (by omega) notNil
  by_cases five : c.D=5 ∧ c.Ks.length=3
  · have small := regime.resolve_left (not_not_intro five.1) |>.resolve_left (not_not_intro five.2)
    have one : R.length=1 := by omega
    obtain ⟨L,eq⟩ := List.length_eq_one_iff.mp one
    have lb : L=B := by have be : B=L := List.mem_singleton.mp (eq ▸ bR); exact be.symm
    have bm : B∈c.Ks := List.mem_of_mem_erase b
    have bd := top.hbdry7 B bm (by omega)
    change c.need≤prefixCredit c.G c.D R
    simp only [eq,prefixCredit,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,lb]
    omega
  · exact fitBdry_omit_two_small_degree top w.hK memA (by omega) three (by intro eq; omega)
end Erdos561
end Mod330
section Mod331
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
theorem fitBdry_sublist_pure_tau {c : CaseIICtx} (P : List (Finset (Fin c.N)))
    (sub : P.Sublist c.Ks) :
    tauAB c.G (c.D-1) 0+P.length*((c.D-2)/2) ≤
      prefixMass P + tauAB (delIntEdgesList c.G P) (c.D-1) 0 := by
  let H := delIntEdgesList c.G P
  obtain ⟨Z,col,sz⟩ := exists_min_tauAB H (c.D-1) 0
  have bound := gap3_tauK_top_dom c.hdegG (c.hnd.sublist sub) ((hasABColoring_zero_iff _ _).mp col)
  change tauAB c.G (c.D-1) 0≤Z.card+(P.map (domNumOn c.G)).sum at bound
  have row (K) (mem : K∈c.Ks) : domNumOn c.G K+(c.D-2)/2≤K.card/2 := by
    have d5 := c.hD5
    have co := (c.hcomp _ mem).toOddDegDComp
    have cap := c.hK_bounds mem
    have lim := small_comp_domination (D:=c.D) (by omega) c.G K (c.hodd K mem)
      co.hge (fun z _ => (show degIn c.G K z ≤ c.G.degree z by
        unfold degIn
        rw [← c.G.card_neighborFinset_eq_degree]
        exact card_le_card fun y hy => (mem_neighborFinset _ _ _).mpr (mem_filter.mp hy).2).trans (c.hdegG z))
      (show bdryDef c.G c.D K ≤ c.D-1 by have h := cap.1; omega)
    have h := cap.2.2.2
    omega
  have all := sum_le_sum (s:=P.toFinset) (fun K h => row K (sub.subset (List.mem_toFinset.mp h)))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup (c.hnd.sublist sub),
    List.sum_toFinset _ (c.hnd.sublist sub),List.sum_toFinset _ (c.hnd.sublist sub)] at all
  change (P.map (domNumOn c.G)).sum+P.length*((c.D-2)/2)≤prefixMass P at all
  change _=tauAB (delIntEdgesList c.G P) (c.D-1) 0 at sz
  omega
theorem fitBdry_sublist_pure_close {c : CaseIICtx} (top : CaseIITopData c)
    {P : List (Finset (Fin c.N))} (sub : P.Sublist c.Ks) (ne : P ≠ [])
    {m : ℕ} (size : ∀ K∈P, K.card/2≤m)
    (wide : prefixMass P+m≤layerW c.F (c.D-1))
    (pay : c.need≤prefixCredit c.G c.D P+P.length*((c.D-2)/2))
    (last : layerW c.F c.D ≤ tauAB c.G (c.D-1) 0) : c.Goal := by
  let H := delIntEdgesList c.G P
  let S := finsetAdd c.S (achievableSet P ∅)
  let F := shiftFam c.n c.m (c.d+prefixMass P) S c.k
  have nd := c.hnd.sublist sub
  have dis := c.hdisj.sublist sub
  have caps (z) (mem : z∈S) : z≤c.d+prefixMass P := by
    obtain ⟨x,hx,t,ht,rfl⟩ := mem_finsetAdd_iff.mp mem
    have bound := achievableSet_le_delta nd ht
    simp only [card_empty,Nat.add_zero] at bound
    exact Nat.add_le_add (c.hS x hx) bound
  have arr : ArrowsFam H F := by
    simpa only [card_empty,Nat.add_zero,deleteVertsEdges_empty,H,S,F,prefixMass] using
      arrowsFam_shiftFam_of_oddDegD_extract c.hn c.hm c.hS c.hG P nd dis ∅
  have d5 := c.hD5
  have indices : 1≤c.D-1 ∧ c.D-1≤c.D := by omega
  have equal : P.map (fun K => (K.card-1)/2)=P.map (fun K=>K.card/2) :=
    List.map_congr_left fun K hK => by have := c.hodd _ (sub.subset hK); omega
  obtain ⟨K,hK⟩ := List.exists_mem_of_ne_nil P ne
  have wk := (c.hK_bounds (sub.subset hK)).2.2.1
  have wt := List.le_sum_of_mem (List.mem_map_of_mem (f:=fun J : Finset (Fin c.N) => J.card/2) hK)
  have pos : 1≤(P.map (fun J=>(J.card-1)/2)).sum+(∅ : Finset (Fin c.N)).card := by
    rw [equal,card_empty];omega
  have lt := targetLFam_shiftFam_extract_lt (by omega : 3≤c.D) c.hn c.hm c.hS top.hell nd
    (fun J hJ => (c.hcomp J (sub.subset hJ)).toOddDegDComp) pos
  rw [equal,card_empty,Nat.add_zero] at lt
  have smaller : targetLFam F<c.L_bound := top.hL_eq ▸ lt
  let I := Icc 1 (c.D-1)
  have maxpos := size K hK
  have row (h) (hh : h∈I) : layerW c.F h ≤ prefixMass P+layerW F h := by
    have range := mem_Icc.mp hh
    have mon := layerW_antitone_h c.F range.2
    by_contra! fail
    obtain ⟨L,hL,big⟩ := component_weight_of_trapped_layer (g:=m-1) c.hn c.hm c.hS P nd ∅ range.1
      (by simp only [card_empty,Nat.add_zero];change prefixMass P+(m-1)<layerW c.F h;omega)
      (by simpa only [card_empty,Nat.add_zero,F,S,prefixMass,CaseIICtx.F] using fail)
    have hl := size L hL
    simp only [card_empty,Nat.zero_add] at big
    omega
  have all := sum_le_sum (s:=I) row
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at all
  have peel := degree_peel_sum_zeroOffset (D:=c.D) indices.1 indices.2 c.hn c.hm caps arr c.hIH smaller
    (fun h => h-1) (fun _ => 0) (fun h _ => ⟨Nat.add_zero _,Or.inr (.inl rfl)⟩)
  have upper : c.D-1+1=c.D := by omega
  simp only [upper,Icc_self,sum_singleton] at peel
  change (∑ h∈I,layerW F h)+tauAB H (c.D-1) 0≤H.edgeSet.ncard at peel
  change (∑ h∈I, layerW c.F h) ≤ I.card*prefixMass P+(∑ h∈I,layerW F h) at all
  have termina := fitBdry_sublist_pure_tau P sub
  have edges := delIntEdgesList_edges_sum c.G P dis
  have localEdge (J) (hJ : J∈P) :
      (inducedOn c.G J).edgeSet.ncard = c.D*(J.card/2)+(c.D-bdryDef c.G c.D J)/2 := by
    have mem := sub.subset hJ
    have card : (J.card-1)/2=J.card/2 := by have := c.hodd _ mem; omega
    simpa only [card] using oddDegDComp_edges (c.hcomp _ mem).toOddDegDComp
  have ed : (P.map (fun J => (inducedOn c.G J).edgeSet.ncard)).sum =
      c.D*prefixMass P+prefixCredit c.G c.D P := by
    rw [←List.sum_toFinset _ nd]
    rw [sum_congr rfl (fun J hJ => localEdge J (List.mem_toFinset.mp hJ))]
    rw [sum_add_distrib,←mul_sum,List.sum_toFinset _ nd,List.sum_toFinset _ nd]
  rw [ed] at edges
  have id : Icc 1 c.D=insert c.D I := by ext h; simp only [I,mem_Icc,mem_insert]; omega
  have g : c.D ∉ I := by simp only [I,mem_Icc]; omega
  have card : I.card = c.D-1 := by dsimp [I]; rw [Nat.card_Icc]; omega
  have mul : I.card*prefixMass P + prefixMass P = c.D*prefixMass P := by
    rw [←Nat.succ_mul,card,show (c.D-1).succ=c.D by omega]
  change (∑ h∈Icc 1 c.D,layerW c.F h)+c.need≤c.G.edgeSet.ncard
  rw [id,sum_insert g]
  change c.G.edgeSet.ncard = c.D*prefixMass P+prefixCredit c.G c.D P+H.edgeSet.ncard at edges
  change _ ≤ prefixMass P+tauAB H (c.D-1) 0 at termina
  omega
private theorem three_credit {D a b c n : ℕ} (d5 : 5≤D)
    (ha : 3*a<D) (hb : 3*b<D) (hc : 3*c<D) (lo : D≤7 → a≤1 ∧ b≤1 ∧ c≤1)
    (need : n≤max 1 a+max 1 b+max 1 c) (pay : n≤(D-b)/2+(D-c)/2) :
    n≤(D-c)/2+(D-2)/2 := by
  by_cases d : D≤7
  · obtain ⟨_,_,_⟩ := lo d
    omega
  omega
theorem fitBdry_double_last_slacks {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (fail : ¬c.Goal) :
    c.Δ-layerW c.F (c.D-1)+(c.Δ-layerW c.F c.D)<w.w_star := by
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ => n/2) (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have wb := top.hbdry_bonus _ w.hK
  have vb := top.hbdry_bonus _ v.hK
  change w.b_star≤c.Bonus at wb
  change v.b_star≤c.Bonus at vb
  have sw := fitBdry_bstar_lt_wstar top w
  have sv := fitBdry_bstar_lt_wstar top.swap v
  have hd := c.hD5
  let g h := c.Δ-layerW c.F h
  let I := Icc 2 c.D
  have mem : c.D∈I := mem_Icc.mpr ⟨by omega,le_rfl⟩
  have pen : c.D-1∈I.erase c.D := mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have le := single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) pen
  have sum := sum_erase_add I g mem
  change g (c.D-1)+g c.D<w.w_star
  by_contra! bad
  apply fail (fitBdry_double_matching_budget top w v o p ?_)
  change _≤2*(c.Bonus+(∑h∈I,g h)+1)
  omega
theorem fitBdry_double_selective_pure {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (multiple : 2≤c.Ks.length)
    (size : 3≤c.Ks.length ∨ ∀ L∈c.Ks.erase w.K_star,2*(L.card/2)≤w.w_star)
    (last : layerW c.F c.D ≤ tauAB c.G (c.D-1) 0) : c.Goal := by
  classical
  by_contra fail
  let R := c.Ks.erase w.K_star
  have first := List.perm_cons_erase w.hK
  have nf : c.Ks.length=R.length+1 := first.length_eq
  have wgt : prefixMass c.Ks=w.w_star+prefixMass R :=
    (first.map (fun K => K.card/2)).sum_eq
  have mass : prefixMass c.Ks+c.X.card=c.Δ := rfl
  have slab := fitBdry_double_last_slacks top w v o p fail
  have fund := top.hneed_omit _ w.hK multiple
  change c.need≤prefixCredit c.G c.D R at fund
  have subR : R.Sublist c.Ks := List.erase_sublist ..
  have nR : R≠[] := by intro e; simp [e] at nf; omega
  obtain ⟨B,hB,maxB⟩ := exists_max_mem R nR (fun K=>K.card/2)
  have hd := c.hD5
  have mono := layerW_antitone_h c.F (show c.D-1≤c.D by omega)
  rcases size with many | small
  · let P := R.erase B
    have subP : P.Sublist c.Ks := (List.erase_sublist ..).trans subR
    have next := List.perm_cons_erase hB
    have np : R.length=P.length+1 := next.length_eq
    have nt : P≠[] := by intro e; simp [e] at np; omega
    have wt : prefixMass R=B.card/2+prefixMass P := (next.map (fun K=>K.card/2)).sum_eq
    have price : prefixCredit c.G c.D R=(c.D-bdryDef c.G c.D B)/2+prefixCredit c.G c.D P :=
      (next.map (fun K=>(c.D-bdryDef c.G c.D K)/2)).sum_eq
    have credit : c.need≤prefixCredit c.G c.D P+P.length*((c.D-2)/2) := by
      by_cases manyP : 2≤P.length
      · have dp := Nat.mul_le_mul_right ((c.D-2)/2) manyP
        omega
      have one : P.length=1 := by omega
      obtain ⟨C,ec⟩ := List.length_eq_one_iff.mp one
      have eps : prefixCredit c.G c.D P=(c.D-bdryDef c.G c.D C)/2 := by simp [ec,prefixCredit]
      have need := c.hneed_bdry
      have bd1 := (first.map (fun K=>max 1 (bdryDef c.G c.D K))).sum_eq
      have bd2 := (next.map (fun K=>max 1 (bdryDef c.G c.D K))).sum_eq
      change _=max 1 (bdryDef c.G c.D w.K_star)+(R.map _).sum at bd1
      change _=max 1 (bdryDef c.G c.D B)+(P.map _).sum at bd2
      rw [bd1,bd2,ec] at need
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at need
      have cm : C∈c.Ks := subP.subset (ec ▸ List.mem_singleton_self _)
      have bm := subR.subset hB
      rw [eps,one,one_mul]
      apply three_credit hd (c.hK_bounds w.hK).1 (c.hK_bounds bm).1 (c.hK_bounds cm).1
        (fun h => ⟨top.hbdry7 _ w.hK h,top.hbdry7 _ bm h,top.hbdry7 _ cm h⟩)
        (by omega) (by omega)
    apply fail (fitBdry_sublist_pure_close top subP nt (m:=B.card/2)
      (fun A hA => maxB A (List.mem_of_mem_erase hA)) (by omega) credit last)
  · have big := small B hB
    apply fail (fitBdry_sublist_pure_close top subR nR maxB (by omega) (by omega) last)
theorem fitBdry_double_selective_funded {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (many : 3≤c.Ks.length)
    (fund : 2*(c.Ks.length-2)≥c.need ∨ c.D=6 ∨ c.D=7 ∨
      ∀ B∈c.Ks.erase w.K_star,c.need≤prefixCredit c.G c.D ((c.Ks.erase w.K_star).erase B)) : c.Goal := by
  classical
  by_contra fail
  let R := c.Ks.erase w.K_star
  have first := List.perm_cons_erase w.hK
  have nf : c.Ks.length=R.length+1 := first.length_eq
  have wgt : prefixMass c.Ks=w.w_star+prefixMass R :=
    (first.map (fun K=>K.card/2)).sum_eq
  have mass : prefixMass c.Ks+c.X.card=c.Δ := rfl
  have slab := fitBdry_double_last_slacks top w v o p fail
  have subR : R.Sublist c.Ks := List.erase_sublist ..
  have nR : R≠[] := by intro e; simp [e] at nf; omega
  obtain ⟨B,hB,maxB⟩ := exists_max_mem R nR (fun K=>K.card/2)
  let P := R.erase B
  have subP : P.Sublist c.Ks := (List.erase_sublist ..).trans subR
  have next := List.perm_cons_erase hB
  have np : R.length=P.length+1 := next.length_eq
  have nt : P≠[] := by intro e; simp [e] at np; omega
  have wt : prefixMass R=B.card/2+prefixMass P := (next.map (fun K=>K.card/2)).sum_eq
  have combined (deg : c.D=6 ∨ c.D=7) : c.need ≤ prefixCredit c.G c.D P := by
    have bd (K) (hK : K∈c.Ks) : bdryDef c.G c.D K≤1 :=
      top.hbdry7 K hK (by rcases deg with h|h <;> omega)
    have price : P.map (fun K=>(c.D-bdryDef c.G c.D K)/2)=P.map (fun _=>3) := by
      apply List.map_congr_left; intro K hK
      have cap := bd K (subP.subset hK)
      have par := (c.hK_bounds (subP.subset hK)).2.1
      rcases deg with h|h <;> omega
    have charges : c.Ks.map (fun K=>max 1 (bdryDef c.G c.D K))=c.Ks.map (fun _=>1) :=
      List.map_congr_left (fun K hK => max_eq_left (bd K hK))
    have need := c.hneed_bdry
    rw [charges] at need
    simp only [List.map_const',List.sum_replicate,nsmul_eq_mul,Nat.mul_one] at need
    change c.need ≤ c.Ks.length at need
    unfold prefixCredit; rw [price]
    simp only [List.map_const',List.sum_replicate,nsmul_eq_mul]
    change c.need ≤ P.length*3
    omega
  apply fail (fitBdry_funded_sublist_close top subP nt (M:=B.card/2) _ _ _)
  · exact fun K hK => maxB K (List.mem_of_mem_erase hK)
  · rcases fund with enough | d6 | d7 | given
    · have le := (smallBdryComp_Ks_sum_bounds c.hD5 c.hα3 P
        (fun K hK => c.hcomp K (subP.subset hK))).2.1
      change 2*P.length≤prefixCredit c.G c.D P at le
      omega
    · exact combined (.inl d6)
    · exact combined (.inr d7)
    · exact given B hB
  · omega
end Erdos561
end Mod331
section Mod332
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
private lemma four_per_component {c : CaseIICtx} {L : List (Finset (Fin c.N))}
    (sub : L.Sublist c.Ks) (deg : c.D=10 ∨ c.D=11) : 4*L.length≤prefixCredit c.G c.D L := by
  let S := L.toFinset
  have per : ∀ K∈S,4≤(c.D-bdryDef c.G c.D K)/2 := by
    intro K h
    have bh := c.hK_bounds (sub.subset (List.mem_toFinset.mp h))
    rcases deg with e|e <;> omega
  have sum := sum_le_sum (s:=S) per
  change (∑ _∈L.toFinset,4) ≤ ∑ K∈L.toFinset,(c.D-bdryDef c.G c.D K)/2 at sum
  rw [sum_const,nsmul_eq_mul,List.toFinset_card_of_nodup (c.hnd.sublist sub),
    List.sum_toFinset _ (c.hnd.sublist sub)] at sum
  simpa only [Nat.cast_id,Nat.mul_comm] using sum
theorem fitBdry_double_ten_many {c : CaseIICtx} {j l : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (many : 3≤c.Ks.length) (degree : c.D=10) : c.Goal := by
  apply fitBdry_double_selective_funded top w v o p many (.inr (.inr (.inr ?_)))
  intro K mem
  let R := c.Ks.erase w.K_star
  let P := R.erase K
  have sizes : c.Ks.length=R.length+1 := (List.perm_cons_erase w.hK).length_eq
  have sizes' : R.length=P.length+1 := (List.perm_cons_erase mem).length_eq
  have sub : P.Sublist c.Ks := (List.erase_sublist ..).trans (List.erase_sublist ..)
  have credit := four_per_component sub (.inl degree)
  have bound := top.hneed_count 2 (fun J h => by have := c.hK_bounds h;omega)
  change c.need≤prefixCredit c.G c.D P
  rcases bound with b|⟨b,_⟩ <;> omega
theorem fitBdry_eleven_accounts {c : CaseIICtx} {j l : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks.erase w.K_star)
    (many : 3≤c.Ks.length) (degree : c.D=11) (fail : ¬c.Goal) :
    let P := (c.Ks.erase w.K_star).erase K
    c.need≤prefixCredit c.G c.D P+2 ∧ 6≤c.Bonus ∧
      prefixMass P+K.card/2+fitBdrySplitSlack c 10+8≤layerW c.F 11 := by
  classical
  intro P
  let R := c.Ks.erase w.K_star
  have sizes : c.Ks.length=R.length+1 := (List.perm_cons_erase w.hK).length_eq
  have sizes' : R.length=P.length+1 := (List.perm_cons_erase mem).length_eq
  have first : prefixMass c.Ks=w.w_star+prefixMass R := ((List.perm_cons_erase w.hK).map (fun J=>J.card/2)).sum_eq
  have second : prefixMass R=K.card/2+prefixMass P := ((List.perm_cons_erase mem).map (fun J=>J.card/2)).sum_eq
  have mass : prefixMass c.Ks≤c.Δ := Nat.le_add_right ..
  have sub : P.Sublist c.Ks := (List.erase_sublist ..).trans (List.erase_sublist ..)
  have credit := four_per_component sub (.inr degree)
  have credits := four_per_component (List.Sublist.refl c.Ks) (.inr degree)
  change 4*c.Ks.length≤c.E_const at credits
  have bound := top.hneed_count 3 (fun J h => by have := (c.hK_bounds h).1;omega)
  have ends : c.need+c.Bonus=c.E_const := Nat.add_sub_of_le ((Nat.le_add_right ..).trans c.hneed)
  have nbound : c.need≤3*(c.Ks.length-1) := by rcases bound with b|⟨b,_⟩ <;> omega
  have fund : c.need≤prefixCredit c.G c.D P+2 := by omega
  have bon : 6≤c.Bonus := by omega
  refine ⟨fund,bon,?_⟩
  have same : v.w_star=w.w_star := congrArg (fun n : ℕ=>n/2) (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  have wb : 3*w.b_star<c.D := (c.hK_bounds w.hK).1
  have vb : 3*v.b_star<c.D := (c.hK_bounds v.hK).1
  have wg : c.D≤2*w.w_star := (c.hK_bounds w.hK).2.2.2
  let I := Icc 2 c.D
  let g := fitBdrySplitSlack c
  have last : 11∈I := mem_Icc.mpr ⟨by decide,by omega⟩
  have pen : 10∈I.erase 11 := mem_erase.mpr ⟨by decide,mem_Icc.mpr ⟨by decide,by omega⟩⟩
  have early := single_le_sum (f:=g) (fun _ _=>Nat.zero_le _) pen
  have whole := sum_erase_add I g last
  have slack := fitBdry_split_slack (c:=c) (h:=11) (a:=0) (b:=10) rfl
  change _≤g 11 at slack
  have unpaid : c.Bonus+g 10+g 11+1<w.w_star := by
    by_contra! bad
    apply fail (fitBdry_double_split_budget top w v o p ?_)
    change _≤2*(c.Bonus+(∑ h∈I,g h)+1)
    omega
  change prefixMass P+K.card/2+g 10+8≤layerW c.F 11
  omega
end Erdos561
end Mod332
section Mod333
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
theorem fitBdry_blue_small_last_close {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1)
    (trigger : gap2Q w.w_star w.b_star 2<countGe w.b' 2) (low : c.D+w.b_star≤7)
    (cap : min (countGe w.b' j) (2*(w.w_star+1-w.a'.length)-excessSum w.a') ≤ c.Bonus+(c.Δ-layerW c.F c.D)) : c.Goal := by
  apply fitBdry_blue_split_budget_or top w o hno trigger
  right
  refine ⟨low,?_⟩
  have tail := single_le_sum (s:=Icc 3 c.D) (f:=fitBdrySplitSlack c) (fun _ _ => Nat.zero_le _)
    (mem_Icc.mpr (show 3≤c.D ∧ c.D≤c.D by have := c.hD5;omega))
  have term := fitBdry_split_slack (c:=c) (h:=c.D) (a:=0) (b:=c.D-1) (Nat.zero_add _)
  omega
private theorem supported_width {c : CaseIICtx} {A B : List ℕ} (mem : (A,B)∈c.F) {u v : ℕ}
    (height : 1≤u+v-1) (a : 1≤countGe A u) (b : 1≤countGe B v) :
    countGe A u+countGe B v-1≤layerW c.F (u+v-1) := by
  obtain ⟨va,vb⟩ := c.hF_val _ mem
  have init := layerW_singleton_ge_of_countGe va vb a b
  rw [layerW_eq_sup_singleton c.hF_val _ height]
  exact init.trans (le_sup (f:=fun q=>layerW {q} (u+v-1)) mem)
theorem fitBdry_five_red_top {c : CaseIICtx} (top : CaseIITopData c) {j : ℕ}
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (hj : j=3) (degree : c.D=5)
    (small : c.need≤3) (pack : j*countGe w.b' j≤w.w_star)
    (raw : layerW c.F c.D=countGe c.n 4+countGe c.m 2-c.d-1)
    {A B : List ℕ} (mem : (A,B)∈c.F) (a : 1≤countGe A 5) (b : 1≤countGe B 2) :
    countGe w.b' j≤c.Bonus+(c.Δ-layerW c.F c.D) := by
  subst j
  have a4 := a.trans (countGe_antitone_nat A (by decide : 4≤5))
  have mag := countGe_antitone_nat A (by decide : 3≤4)
  have a3 := a4.trans mag
  have one : 1≤countGe B 1 := b.trans (countGe_antitone_nat B (by decide : 1≤2))
  have high := supported_width mem (by decide : 1≤5+2-1) a b
  change countGe A 5+countGe B 2-1≤layerW c.F 6 at high
  have need : c.need=layerW c.F 6 := by rw [top.hneed_eq,degree]
  have middle := supported_width mem (by decide : 1≤3+1-1) a3 one
  change countGe A 3+countGe B 1-1≤layerW c.F 3 at middle
  rw [countGe_one_eq_length (c.hF_val _ mem).2] at middle
  have rev : (B,A)∈c.swap.F := by rw [show c.swap.F=c.F.image Prod.swap from shiftFam_swap c.hS];exact mem_image.mpr ⟨_,mem,rfl⟩
  have parity := fitBdry_source_parity_count top.swap rev 4
  change 2+2*countGe A 4≤B.length at parity
  obtain ⟨t,ht,aa,bb⟩ := fitBdry_source_drops top.hk0 mem
  have x : countGe A 4+t=countGe c.n 4 := by rw [aa,ns_countGe_drop_antitone c.hn.2.2] at a4 ⊢;omega
  have y : countGe B 2+(c.d-t)=countGe c.m 2 := by rw [bb,ns_countGe_drop_antitone c.hm.2.2] at b ⊢;omega
  have td := c.hS t ht
  have anchor := fitBdry_open_mixed_anchor_eq w o.hu1
  have fit := o.hfitA
  have hs : w.a'.length≤w.w_star := by linarith only [fit,w.hK_card,Nat.zero_le (excessSum w.a')]
  have mass := w.hsumΔ
  change w.W₁+w.w_star+w.W₂+c.X.card=c.Δ at mass
  have bonus := c.hBonus_pos
  change countGe A 3+B.length-1≤layerW c.F 3 at middle
  have topCap : countGe B 2≤3 := by omega
  have last : layerW c.F c.D≤countGe A 4+2 := by omega
  have prior : 3*countGe A 4+1≤layerW c.F 3 := by omega
  omega
private theorem five_pure {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (degree : c.D=5) (three : c.Ks.length=3)
    (need : c.need=3) (wide : c.Δ-w.w_star≤layerW c.F c.D)
    (last : layerW c.F c.D≤tauAB c.G (c.D-1) 0) : c.Goal := by
  let R := c.Ks.erase w.K_star
  have first := List.perm_cons_erase w.hK
  have len : c.Ks.length=R.length+1 := first.length_eq
  have m1 : prefixMass c.Ks=w.w_star+prefixMass R := (first.map (fun K=>K.card/2)).sum_eq
  have mt : prefixMass c.Ks+c.X.card=c.Δ := rfl
  have ne : R≠[] := by intro eq; simp [eq] at len; omega
  obtain ⟨B,b,largest⟩ := exists_max_mem R ne (fun K=>K.card/2)
  let P := R.erase B
  have second := List.perm_cons_erase b
  have len2 : R.length=P.length+1 := second.length_eq
  have m2 : prefixMass R=B.card/2+prefixMass P := (second.map (fun K=>K.card/2)).sum_eq
  obtain ⟨K,eq⟩ := List.length_eq_one_iff.mp (show P.length=1 by omega)
  have sub : P.Sublist c.Ks := (List.erase_sublist ..).trans (List.erase_sublist ..)
  have kP : K∈P := eq ▸ List.mem_singleton_self _
  have bd := top.hbdry7 K (sub.subset kP) (by omega)
  have mono := layerW_antitone_h c.F (show c.D-1≤c.D by omega)
  apply fitBdry_sublist_pure_close top sub (by simp [eq]) (m:=B.card/2)
    (fun L hL => largest _ (List.mem_of_mem_erase hL)) (by omega) _ last
  rw [degree] at bd
  simp [eq,prefixCredit,degree,need]
  omega
theorem fitBdry_blue_five_finish {c : CaseIICtx} {j r : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (z : FitBdryViolatingSlice w r)
    (hno : ∀ h∈c.T, ¬IsZOCovered c h → ∀ v : TrappedWitness c h, v.v≠1)
    (j3 : 3≤j) (big : w.w_star+2≤countGe w.b' 2)
    (pack : j*countGe w.b' j≤w.w_star)
    (trigger : gap2Q w.w_star w.b_star 2<countGe w.b' 2)
    (degree : c.D=5) (three : c.Ks.length=3) (need : c.need=3) : c.Goal := by
  have bon := c.hBonus_ge
  have bound := top.hbdry7 _ w.hK (by omega)
  change w.b_star≤1 at bound
  have cut := fitBdry_open_anchor_cutoff w top o
  obtain rfl : j=3 := by omega
  have pay := fitBdry_blue_small_last_close top w o hno trigger (by omega)
  rcases fitBdry_width_endpoint_or_interior top (h:=c.D) (by omega) with pure|⟨A,B,U,V,_,hu,hv,sum,_,_,raw,_⟩
  · by_cases wide : c.Δ-w.w_star≤layerW c.F c.D
    · exact five_pure top w degree three need wide pure
    · apply pay; omega
  by_cases large : 3≤V
  · have cut := fitBdry_anchor_mixed_third top w o (by decide) hu large raw
    apply pay; omega
  obtain rfl : V=2 := by omega
  obtain rfl : U=4 := by omega
  obtain red | blue := top.hfive_source degree three need
  · obtain ⟨t,mem,a,b⟩ := red
    have src := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 mem a b
    have ra : 1≤countGe (c.n.drop t) 5 := by rw [ns_countGe_drop_antitone c.hn.2.2]; omega
    have bl : 1≤countGe (c.m.drop (c.d-t)) 2 := by rw [ns_countGe_drop_antitone c.hm.2.2]; omega
    exact pay ((min_le_left ..).trans (fitBdry_five_red_top top w o rfl degree need.le pack raw src ra bl))
  · exact pay (fitBdry_five_cross_credit top w o z hno big pack degree need (by omega) (degree ▸ raw) blue)
end Erdos561
end Mod333
section Mod334
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
private lemma short_anchor {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) : w.w_star+3≤3*w.a.length := by
  have short : w.a'.length≤w.w_star := by have h := o.hfitA; rw [w.hK_card] at h; omega
  have bound := fitBdry_open_multi_compare_witness w w top.hk0
  have v : w.v=j := by have := w.huv; rw [o.hu1] at this; omega
  rw [o.hu1,v,countGe_one_eq_length w.ha'] at bound
  have cost := fitBdry_open_budget_reserve w short w.hh_bounds.1 o.hnotZO bound
  have mult := (Nat.mul_le_mul_right (countGe w.b' j) w.hh_bounds.1).trans (fitBdry_open_filtered_mul ..)
  have gt : c.Δ < layerW c.F j := lt_of_not_ge (fun le => o.hnotZO ⟨0,j-1,by omega,.inl rfl,le.trans (Nat.le_add_right ..)⟩)
  have size := c.hK_bounds w.hK
  change 3*w.b_star<c.D ∧ _ at size
  have geom : c.D≤2*w.w_star := size.2.2.2
  have len : w.a'.length≤w.a.length := by change (w.a.drop _).length≤_; simp
  omega
private lemma pair_first {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) {K : Finset (Fin c.N)} (mem : K∈c.Ks) :
    let k := K.card/2
    let p := gap2Q k (bdryDef c.G c.D K) 2
    layerW c.F 1 ≤ layerW (fitBdrySelected c K p) 1+k+(k-p) := by
  intro k p
  have cap := c.hK_bounds mem
  have k3 : 3≤k := cap.2.2.1
  have bnd := cap.1.trans_le cap.2.2.2
  have pdef : p=(2*k+1+bdryDef c.G c.D K)/3 := rfl
  have hp : 1≤p := by omega
  have pk : p≤k := by omega
  have short := short_anchor top w o
  have small : k≤w.w_star := Nat.div_le_div_right (o.hK_max K mem)
  have big := o.ht_gt
  have bl : w.b'.length≤w.b.length := by change (w.b.drop _).length≤_; simp
  have pos := w.hWh_sub_Δ.2
  have mon := layerW_antitone_h c.F (by have h := w.hh_bounds.1; omega : 1≤j)
  obtain ⟨_,_,U,V,hu,hv,eq,_,_,width⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS le_rfl
    (by change 1≤layerW c.F 1; omega)
  rw [top.hk0,Nat.add_zero] at eq
  rw [show U=1 by omega,show V=1 by omega] at width
  have pay := fitBdry_selected_source (h:=1) (K:=K) top hp rfl le_rfl le_rfl rfl w.hmem width.le
    ⟨0,Or.inl rfl,by simp only [ite_true,countGe_one_eq_length w.ha,Nat.zero_add];omega,
     by simp only [ite_true,countGe_one_eq_length w.hb,Nat.sub_zero];omega⟩
  simp only [ite_true] at pay
  change _≤_+p+(k-p)+(k-p) at pay
  omega
private lemma pair_second_side {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) {K : Finset (Fin c.N)} (mem : K∈c.Ks)
    (wide : 2*(K.card/2)<layerW c.F 2) (raw : fitBdry_source_end c 2) :
    let k := K.card/2
    let p := gap2Q k (bdryDef c.G c.D K) 2
    layerW c.F 2 ≤ layerW (fitBdrySelected c K p) 2+k := by
  intro k p
  have cap := c.hK_bounds mem
  have k3 : 3≤k := cap.2.2.1
  have bnd := cap.1.trans_le cap.2.2.2
  have pdef : p=(2*k+1+bdryDef c.G c.D K)/3 := rfl
  have hp : 1≤p := by omega
  have pk : p≤k := by omega
  have short := short_anchor top w o
  have small : k≤w.w_star := Nat.div_le_div_right (o.hK_max K mem)
  have wt := fitBdry_raw_end_upper top w raw
  have v : w.v=j := by have := w.huv;rw [o.hu1] at this;omega
  have bv := w.hyv_lo
  change 2≤countGe w.b' w.v at bv
  rw [v] at bv
  have hb := countGe_antitone_val w.b' w.hh_bounds.1
  change _≤countGe (w.b.drop _) 2 at hb
  rw [ns_countGe_drop_antitone w.hb.2.2] at hb
  change 2*k<layerW c.F 2 at wide
  have use : ∃ i, (i=0 ∨ i=p) ∧ i+(k-p)<w.a.length ∧ p-i<countGe w.b 2 := by
    by_cases many : k<w.a.length
    · exact ⟨p,.inr rfl,by omega,by omega⟩
    exact ⟨0,.inl rfl,by omega,by omega⟩
  have val : layerW c.F 2≤countGe c.n 1+countGe c.m 2-c.d-1 := by
    rw [countGe_one_eq_length c.hn]
    unfold fitBdry_source_end at raw
    omega
  have h := fitBdry_selected_source (K:=K) top hp rfl le_rfl (by decide : 1≤2)
    (by decide : 1+2=2+1) w.hmem val
    (by simpa only [ite_true, if_neg (by decide : ¬(2:ℕ)=1),countGe_one_eq_length w.ha,Nat.add_zero] using use)
  simp only [ite_true, if_neg (by decide : ¬(2:ℕ)=1),Nat.add_zero] at h
  change _≤_+p+(k-p) at h
  omega
private lemma selected_dup_swap {c : CaseIICtx} (K : Finset (Fin c.N)) (p h : ℕ) :
    layerW (fitBdrySelected c.swap K p) h=layerW (fitBdrySelected c K p) h := by
  let k := K.card/2
  let b := bdryDef c.G c.D K
  let S := finsetAdd c.S {0,p}
  have bd (z) (hz : z∈S) : z≤c.d+p := by
    obtain ⟨s,hs,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hz
    have idx : i=0 ∨ i=p := by simpa only [mem_insert,mem_singleton] using hi
    have := c.hS s hs
    omega
  have offsets : finsetAdd c.swap.S {0,p}=S.image (fun z=>c.d+p-z) := by
    ext x
    constructor
    · intro hx
      obtain ⟨s,hs,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp (show s∈c.S.image (fun y=>c.d-y) from hs)
      have idx : i=0 ∨ i=p := by simpa only [mem_insert,mem_singleton] using hi
      have mem : p-i∈({0,p}:Finset ℕ) := by simp only [mem_insert,mem_singleton];omega
      exact mem_image.mpr ⟨_,mem_finsetAdd_iff.mpr ⟨y,hy,p-i,mem,rfl⟩,by have := c.hS y hy;omega⟩
    · rintro hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hz
      have idx : i=0 ∨ i=p := by simpa only [mem_insert,mem_singleton] using hi
      have mem : p-i∈({0,p}:Finset ℕ) := by simp only [mem_insert,mem_singleton];omega
      have hs : c.d-y ∈ c.swap.S := mem_image.mpr ⟨y,hy,rfl⟩
      exact mem_finsetAdd_iff.mpr ⟨_,hs,p-i,mem,by have := c.hS y hy;omega⟩
  change layerW (shiftFam (cappedRemQ c.m k b p) (cappedRemQ c.n k b p) (c.d+p) (finsetAdd c.swap.S {0,p}) 0) h=_
  rw [offsets,shiftFam_swap bd,layerW_image_swap]
  rfl
private lemma full_cap {n : List ℕ} (v : IsValidSeq n) (k b : ℕ) (pos : 1≤k) {U : ℕ} (hu : 1≤U) :
    countGe (cappedRemQ n k b k) U=countGe n U := by
  have val := (cappedRemQ_spec v k b k pos).2 U hu
  rw [val,min_eq_left]
  by_cases ex : 0<countGe n U
  · have raw := exactRemQKCount_ge_sub n k b 0 (v:=U) le_rfl (le_headD_of_countGe_pos v ex)
    simp only [if_neg (by omega : ¬U≤0),Nat.sub_zero] at raw
    have := min_le_left k (gap2Q k b U)
    omega
  omega
private lemma full_cell {c : CaseIICtx} (K : Finset (Fin c.N))
    (pos : 1≤K.card/2) {t h U V : ℕ} (ht : t∈c.S) (hh : 1≤h) (hu : 1≤U) (hv : 1≤V)
    (eq : U+V=h+1) (a : t<countGe c.n U) (b : c.d-t<countGe c.m V)
    (wide : t+K.card/2<countGe c.n U ∨ c.d-t+K.card/2<countGe c.m V)
    (width : layerW c.F h=countGe c.n U+countGe c.m V-c.d-1) :
    layerW c.F h≤layerW (fitBdrySelected c K (K.card/2)) h+K.card/2 := by
  let k := K.card/2
  let B := bdryDef c.G c.D K
  let S := finsetAdd c.S {0,k}
  have bound (z) (hz : z∈S) : z≤c.d+k := by
    obtain ⟨s,hs,i,hi,rfl⟩ := mem_finsetAdd_iff.mp hz
    have dis : i=0 ∨ i=k := by simpa only [mem_insert,mem_singleton] using hi
    have := c.hS s hs
    omega
  obtain ⟨i,mem,one,two⟩ : ∃ i∈({0,k}:Finset ℕ), t+i<countGe c.n U ∧ c.d+k-(t+i)<countGe c.m V := by
    have td := c.hS t ht
    change t+k<_ ∨ c.d-t+k<_ at wide
    rcases wide with x|y
    · exact ⟨k,by simp,x,by omega⟩
    exact ⟨0,by simp,by omega,by omega⟩
  have ca := full_cap c.hn k B pos hu
  have cb := full_cap c.hm k B pos hv
  have get := layerW_shiftFam_ge_of_UV (k:=0) (cappedRemQ_spec c.hn k B k pos).1
    (cappedRemQ_spec c.hm k B k pos).1 bound (mem_finsetAdd_iff.mpr ⟨t,ht,i,mem,rfl⟩)
    hh hu hv (by omega) (by rw [ca];exact one) (by rw [cb];exact two)
  change _≤layerW (fitBdrySelected c K k) h at get
  rw [ca,cb] at get
  change layerW c.F h≤layerW (fitBdrySelected c K k) h+k
  omega
private lemma pure_bigger {c : CaseIICtx} (top : CaseIITopData c) {t h U V k : ℕ}
    (ht : t∈c.S) (lo : 3≤h) (hu : 1≤U) (hv : 1≤V) (eq : U+V=h+1)
    (rd : t<countGe c.n U) (bl : c.d-t<countGe c.m V) (pure : U=1 ∨ V=1)
    (width : layerW c.F h=countGe c.n U+countGe c.m V-c.d-1)
    (wide : 3*k≤2*layerW c.F h) :
    t+k<countGe c.n U ∨ c.d-t+k<countGe c.m V := by
  let A := c.n.drop t
  let B := c.m.drop (c.d-t)
  have mem : (A,B)∈c.F := shiftFam_mem_of_positive_counts c.hn c.hm top.hk0 ht rd bl
  have td := c.hS t ht
  rcases pure with a|b
  · subst U
    simp only [show V=h by omega,countGe_one_eq_length c.hn] at width rd bl ⊢
    have cap := fitBdry_source_parity_count top mem h
    change _+2*((h-1)/2)*countGe (c.m.drop (c.d-t)) h≤(c.n.drop t).length at cap
    have tw := Nat.mul_le_mul_right (countGe (c.m.drop (c.d-t)) h) (show 2≤2*((h-1)/2) by omega)
    rw [ns_countGe_drop_antitone c.hm.2.2] at cap tw
    rw [List.length_drop] at cap
    omega
  · subst V
    simp only [show U=h by omega,countGe_one_eq_length c.hm] at width rd bl ⊢
    have sw : (B,A)∈c.swap.F := by
      rw [show c.swap.F=c.F.image Prod.swap from shiftFam_swap c.hS]
      exact mem_image.mpr ⟨_,mem,rfl⟩
    have cap := fitBdry_source_parity_count top.swap sw h
    change _+2*((h-1)/2)*countGe (c.n.drop t) h≤(c.m.drop (c.d-t)).length at cap
    have tw := Nat.mul_le_mul_right (countGe (c.n.drop t) h) (show 2≤2*((h-1)/2) by omega)
    rw [ns_countGe_drop_antitone c.hn.2.2] at cap tw
    rw [List.length_drop] at cap
    omega
private lemma caps_last_close {c : CaseIICtx} (top : CaseIITopData c)
    (K : Finset (Fin c.N)) (mem : K∈c.Ks) {p : ℕ} (ep : 1≤p)
    (pay : c.need≤(c.D-bdryDef c.G c.D K)/2)
    (lower : (∑ h∈Icc 1 (c.D-1),layerW c.F h) ≤
      (c.D-1)*(K.card/2)+(∑ h∈Icc 1 (c.D-1),layerW (fitBdrySelected c K p) h))
    (last : layerW c.F c.D≤tauAB c.G (c.D-1) 0) : c.Goal := by
  let k := K.card/2
  let b := bdryDef c.G c.D K
  let a := cappedRemQ c.n k b p
  let m := cappedRemQ c.m k b p
  let S := finsetAdd c.S {0,p}
  let F := fitBdrySelected c K p
  let H := delIntEdges c.G K
  have should := fitBdry_selective_mixed_data top mem (P:=[]) (List.nil_sublist _) ep
  have shift : finsetAdd S (achievableSet ([] : List (Finset (Fin c.N))) ∅)=S := by
    ext z; simp [mem_finsetAdd_iff,mem_achievableSet_iff]
  have se : finsetAdd (finsetAdd c.S {0,p}) (achievableSet ([] : List (Finset (Fin c.N))) ∅)=finsetAdd c.S {0,p} := shift
  simp only [prefixMass,List.map_nil,List.sum_nil,Nat.add_zero,delIntEdgesList,se] at should
  obtain ⟨bd,ar,lt⟩ := should
  change targetLFam (shiftFam a m (c.d+p) S 0) < c.L_bound at lt
  change ArrowsFam H (shiftFam a m (c.d+p) S 0) at ar
  change ∀ z∈S,z≤c.d+p at bd
  have va := (cappedRemQ_spec c.hn k b p ep).1
  have vm := (cappedRemQ_spec c.hm k b p ep).1
  have d5 := c.hD5
  have ih : IH_shift_le 0 c.L_bound := top.hk0 ▸ c.hIH
  have peel := degree_peel_sum_zeroOffset (D:=c.D) (M:=c.D-1) (by omega) (by omega) va vm bd ar ih lt
    (fun h=>h-1) (fun _=>0) (fun h _=>⟨Nat.add_zero _,.inr (.inl rfl)⟩)
  simp only [show c.D-1+1=c.D by omega,Icc_self,sum_singleton] at peel
  change (∑ h∈Icc 1 (c.D-1),layerW F h)+tauAB H (c.D-1) 0≤H.edgeSet.ncard at peel
  have sub := List.singleton_sublist.mpr mem
  have tau := fitBdry_sublist_pure_tau [K] sub
  simp only [List.length_cons,List.length_nil,Nat.zero_add,one_mul,prefixMass,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero,delIntEdgesList] at tau
  have edge := delIntEdgesList_edges_sum c.G [K] (by simp)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,delIntEdgesList] at edge
  have r : (K.card-1)/2=k := by have := c.hodd _ mem; dsimp [k];omega
  have ce := oddDegDComp_edges (c.hcomp K mem).toOddDegDComp
  rw [r] at ce
  rw [ce] at edge
  change c.G.edgeSet.ncard=c.D*k+(c.D-bdryDef c.G c.D K)/2+H.edgeSet.ncard at edge
  have mul : (c.D-1)*k+k=c.D*k := by rw [←Nat.succ_mul,show (c.D-1).succ=c.D by omega]
  have id : Icc 1 c.D=insert c.D (Icc 1 (c.D-1)) := by ext h;simp only [mem_Icc,mem_insert];omega
  change (∑ h∈Icc 1 c.D,layerW c.F h)+c.need≤c.G.edgeSet.ncard
  rw [id,sum_insert (by simp only [mem_Icc];omega)]
  change (∑ h∈Icc 1 (c.D-1),layerW c.F h) ≤ (c.D-1)*k+(∑ h∈Icc 1 (c.D-1),layerW F h) at lower
  change _≤ k+tauAB H (c.D-1) 0 at tau
  omega
private def MixedAt (c : CaseIICtx) (h : ℕ) :=
  ∃ t∈c.S, ∃ U V, 2≤U ∧ 2≤V ∧ U+V=h+1 ∧ t<countGe c.n U ∧ c.d-t<countGe c.m V ∧
    layerW c.F h=countGe c.n U+countGe c.m V-c.d-1
private lemma mixed_cost_m334 {c : CaseIICtx} (K : Finset (Fin c.N)) {q h : ℕ} (hp : 1≤q)
    (eq : q=gap2Q (K.card/2) (bdryDef c.G c.D K) 2) (mixed : MixedAt c h)
    (wide : 2*q≤layerW c.F h) :
    layerW c.F h≤layerW (fitBdrySelected c K q) h+q := by
  obtain ⟨t,ht,U,V,u,v,uv,rd,bl,width⟩ := mixed
  have td := c.hS t ht
  have hit : ∃ i, (i=0 ∨ i=q) ∧ t+i<countGe c.n U ∧ c.d-t+(q-i)<countGe c.m V := by
    by_cases high : t+q<countGe c.n U
    · exact ⟨q,.inr rfl,high,by omega⟩
    exact ⟨0,.inl rfl,by omega,by omega⟩
  have out := fitBdry_selected_cell hp eq ht (by omega : 1≤U) (by omega : 1≤V) uv
    (by simpa only [if_neg (show U≠1 by omega),if_neg (show V≠1 by omega),Nat.add_zero] using hit)
  simpa only [if_neg (show U≠1 by omega),if_neg (show V≠1 by omega),Nat.add_zero,←width] using out
private lemma donor_sum_cost {c : CaseIICtx} {j l r M : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (K : Finset (Fin c.N)) (mem : K∈c.Ks) (mass : 2*(K.card/2)≤c.Δ)
    (rr : r∈Icc 3 M)
    (pay : let q:=gap2Q (K.card/2) (bdryDef c.G c.D K) 2
      layerW c.F r≤layerW (fitBdrySelected c K q) r+q)
    (high : ∀ h∈Icc 3 M,h≠r →
      3*(K.card/2)≤2*layerW c.F h ∧ 2*gap2Q (K.card/2) (bdryDef c.G c.D K) 2≤layerW c.F h) :
    let k := K.card/2
    let q := gap2Q k (bdryDef c.G c.D K) 2
    (∑ h∈Icc 1 M,layerW c.F h)≤M*k+∑ h∈Icc 1 M,layerW (fitBdrySelected c K q) h := by
  intro k q
  have cap := c.hK_bounds mem
  have k3 : 3≤k := cap.2.2.1
  have geom : 3*bdryDef c.G c.D K<2*k := cap.1.trans_le cap.2.2.2
  have qdef : q=(2*k+1+bdryDef c.G c.D K)/3 := rfl
  have positive : 1≤q := by omega
  have small : q≤k := by omega
  have hd := w.hh_bounds.1
  have gt := w.hWh_sub_Δ.2
  have mono := layerW_antitone_h c.F hd
  have wide : 2*k<layerW c.F 2 := by omega
  have first := pair_first top w o mem
  have two : layerW c.F 2 ≤ layerW (fitBdrySelected c K q) 2 +k := by
    rcases fitBdry_signed_endpoints top (h:=2) (by decide) (by omega) with a|b|⟨U,V,u,v',e,_⟩
    · exact pair_second_side top w o mem wide a
    · have sw := pair_second_side top.swap v p (K:=K) mem (by rwa [swap_layerW_F]) b
      change layerW c.swap.F 2 ≤ layerW (fitBdrySelected c.swap K q) 2+k at sw
      rwa [swap_layerW_F,selected_dup_swap] at sw
    omega
  have rr' := mem_Icc.mp rr
  let I := (Icc 2 M).erase r
  have rmem : r∈Icc 2 M := mem_Icc.mpr ⟨by omega,rr'.2⟩
  have each h (hh : h ∈ I) : layerW c.F h≤layerW (fitBdrySelected c K q) h+k := by
    have hy := mem_Icc.mp (mem_of_mem_erase hh)
    by_cases two' : h=2
    · simpa only [two'] using two
    have ⟨tall,mid⟩ := high h (mem_Icc.mpr ⟨by omega,hy.2⟩) (mem_erase.mp hh).1
    exact fitBdry_selected_high top positive small rfl (by omega) tall mid
  have total := sum_le_sum (s:=I) each
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at total
  have split (f : ℕ → ℕ) : (∑ h∈Icc 1 M,f h)=f 1+((∑ h∈I,f h)+f r) := by
    rw [sum_erase_add (Icc 2 M) f rmem]
    have id : Icc 1 M=insert 1 (Icc 2 M) := by ext h;simp only [mem_insert,mem_Icc];omega
    rw [id,sum_insert (by simp)]
  have count : I.card+2=M := by
    have z := card_erase_add_one rmem
    rw [Nat.card_Icc] at z
    change I.card+1=_ at z
    omega
  have mul : I.card*k+2*k=M*k := by rw [←Nat.add_mul,count]
  rw [split,split]
  change layerW c.F 1≤layerW (fitBdrySelected c K q) 1+k+(k-q) at first
  change layerW c.F r≤layerW (fitBdrySelected c K q) r+q at pay
  change (∑ h∈I,layerW c.F h)≤(∑ h∈I,layerW (fitBdrySelected c K q) h)+I.card*k at total
  exact (by omega)
private lemma donor_sum {c : CaseIICtx} {j l r M : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (K : Finset (Fin c.N)) (mem : K∈c.Ks) (mass : 2*(K.card/2)≤c.Δ)
    (rr : r∈Icc 3 M) (mixed : MixedAt c r)
    (tall : 3*(K.card/2)≤2*layerW c.F M)
    (mid : 2*gap2Q (K.card/2) (bdryDef c.G c.D K) 2≤layerW c.F M) :
    let k := K.card/2
    let q := gap2Q k (bdryDef c.G c.D K) 2
    (∑ h∈Icc 1 M,layerW c.F h)≤M*k+∑ h∈Icc 1 M,layerW (fitBdrySelected c K q) h := by
  have pos : 1≤gap2Q (K.card/2) (bdryDef c.G c.D K) 2 := by
    have h := (c.hK_bounds mem).2.2.1
    unfold gap2Q;omega
  apply donor_sum_cost top w v o p K mem mass rr
  · exact mixed_cost_m334 K pos rfl mixed (mid.trans (layerW_antitone_h c.F (mem_Icc.mp rr).2))
  · intro h hh _
    have mon := layerW_antitone_h c.F (mem_Icc.mp hh).2
    exact ⟨tall.trans (Nat.mul_le_mul_left 2 mon),mid.trans mon⟩
private lemma ordinary_sum {c : CaseIICtx} {j M : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (K : Finset (Fin c.N)) (mem : K∈c.Ks)
    (mass : 2*(K.card/2)≤c.Δ) (none : ∀ r∈Icc 3 M,¬MixedAt c r)
    (tall : 3*(K.card/2)≤2*layerW c.F M) :
    let k := K.card/2
    (∑ h∈Icc 1 M,layerW c.F h)≤M*k+∑ h∈Icc 1 M,layerW (fitBdrySelected c K k) h := by
  intro k
  have pos : 1≤k := le_trans (by decide : 1≤3) (c.hK_bounds mem).2.2.1
  have all h (hh : h∈Icc 1 M) : layerW c.F h≤k+layerW (fitBdrySelected c K k) h := by
    have range := mem_Icc.mp hh
    have bigger := layerW_antitone_h c.F range.2
    change 3*k≤2*layerW c.F M at tall
    obtain ⟨t,ht,U,V,hu,hv,eq,a,b,width⟩ := layerW_shiftFam_achieved_UV c.hn c.hm c.hS range.1
      (by change 1≤layerW c.F h;omega)
    rw [top.hk0,Nat.add_zero] at eq
    change layerW c.F h=_ at width
    have high : t+k<countGe c.n U ∨ c.d-t+k<countGe c.m V := by
      by_cases low : h≤2
      · have m := layerW_antitone_h c.F (low.trans w.hh_bounds.1)
        have g := w.hWh_sub_Δ.2
        have td := c.hS t ht
        change 2*k≤c.Δ at mass
        omega
      have pure : U=1 ∨ V=1 := by
        by_contra! no
        exact none h (mem_Icc.mpr ⟨by omega,range.2⟩) ⟨t,ht,U,V,by omega,by omega,eq,a,b,width⟩
      exact pure_bigger top ht (by omega) hu hv eq a b pure width (by omega)
    rw [Nat.add_comm]
    exact full_cell K pos ht range.1 hu hv eq a b high width
  have sum := sum_le_sum (s:=Icc 1 M) all
  simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_id] using sum
theorem fitBdry_pair_prefix {c : CaseIICtx} {j l M : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (K : Finset (Fin c.N)) (mem : K∈c.Ks) (mass : 2*(K.card/2)≤c.Δ)
    (tall : 3*(K.card/2)≤2*layerW c.F M)
    (mid : 2*gap2Q (K.card/2) (bdryDef c.G c.D K) 2≤layerW c.F M) :
    ∃ e, 1≤e ∧ (∑ h∈Icc 1 M,layerW c.F h) ≤
      M*(K.card/2)+∑ h∈Icc 1 M,layerW (fitBdrySelected c K e) h := by
  classical
  by_cases donor : ∃ r∈Icc 3 M,MixedAt c r
  · obtain ⟨r,rr,hit⟩ := donor
    have hk := (c.hK_bounds mem).2.2.1
    exact ⟨_,(by unfold gap2Q;omega),donor_sum top w v o p K mem mass rr hit tall mid⟩
  push Not at donor
  exact ⟨_,(by have := (c.hK_bounds mem).2.2.1;omega),ordinary_sum top w K mem mass donor tall⟩
theorem fitBdry_pair_terminal_hit_close {c : CaseIICtx} {j l U V : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (K : Finset (Fin c.N)) (mem : K∈c.Ks) (mass : 2*(K.card/2)≤c.Δ)
    (price : c.need≤(c.D-bdryDef c.G c.D K)/2)
    (tall : 3*(K.card/2)≤2*layerW c.F (c.D-1))
    (mid : 2*gap2Q (K.card/2) (bdryDef c.G c.D K) 2≤layerW c.F (c.D-1))
    {A B : List ℕ} (src : (A,B)∈c.F) (hu : 2≤U) (hv : 2≤V) (eq : U+V=c.D+1)
    (red : 1≤countGe A U) (blue : 1≤countGe B V)
    (width : layerW c.F c.D=countGe A U+countGe B V-1)
    (hit : gap2Q (K.card/2) (bdryDef c.G c.D K) 2 < max (countGe A U) (countGe B V)) : c.Goal := by
  let q := gap2Q (K.card/2) (bdryDef c.G c.D K) 2
  have pos : 1≤q := by have := (c.hK_bounds mem).2.2.1;unfold q gap2Q;omega
  have d5 := c.hD5
  apply fitBdry_selective_mixed_close top mem pos price
  apply donor_sum_cost top w v o p K mem mass (r:=c.D) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  · have raw : layerW c.F c.D≤countGe c.n U+countGe c.m V-c.d-1 := by
      obtain ⟨t,ht,ae,be⟩ := fitBdry_source_drops top.hk0 src
      have td := c.hS t ht
      rw [ae,ns_countGe_drop_antitone c.hn.2.2] at red width
      rw [be,ns_countGe_drop_antitone c.hm.2.2] at blue width
      omega
    have ih : ∃ i, (i=0 ∨ i=q) ∧ i<countGe A U ∧ q-i<countGe B V := by
      change q<max _ _ at hit
      by_cases yes : q<countGe A U
      · exact ⟨q,.inr rfl,yes,by omega⟩
      exact ⟨0,.inl rfl,by omega,by omega⟩
    have out := fitBdry_selected_source top pos rfl (by omega : 1≤U) (by omega : 1≤V) eq src raw
      (by simpa only [if_neg (show U≠1 by omega),if_neg (show V≠1 by omega),Nat.add_zero] using ih)
    simpa only [if_neg (show U≠1 by omega),if_neg (show V≠1 by omega),Nat.add_zero] using out
  · intro h hh away
    have range := mem_Icc.mp hh
    have mon := layerW_antitone_h c.F (show h≤c.D-1 by omega)
    exact ⟨tall.trans (Nat.mul_le_mul_left 2 mon),mid.trans mon⟩
theorem fitBdry_double_pair_close {c : CaseIICtx} {j l : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (two : c.Ks.length=2)
    (last : layerW c.F c.D≤tauAB c.G (c.D-1) 0 ∨ ∀ K∈c.Ks.erase w.K_star,
      3*(K.card/2)≤2*layerW c.F c.D ∧ 2*gap2Q (K.card/2) (bdryDef c.G c.D K) 2≤layerW c.F c.D) : c.Goal := by
  classical
  by_contra fail
  let R := c.Ks.erase w.K_star
  have first := List.perm_cons_erase w.hK
  have nR : R.length=1 := by have len : c.Ks.length=R.length+1 := first.length_eq; omega
  obtain ⟨K,hK⟩ := List.length_eq_one_iff.mp nR
  have km : K∈R := hK ▸ List.mem_singleton_self _
  have mem : K∈c.Ks := List.mem_of_mem_erase km
  let k := K.card/2
  let b := bdryDef c.G c.D K
  let q := gap2Q k b 2
  have weight : prefixMass c.Ks=w.w_star+prefixMass R := (first.map (fun K=>K.card/2)).sum_eq
  have mass : c.Δ=w.w_star+k+c.X.card := by
    change prefixMass c.Ks+c.X.card=_
    rw [weight,hK]
    simp [prefixMass,k]
  have small : k≤w.w_star := Nat.div_le_div_right (o.hK_max K mem)
  have mass2 : 2*(K.card/2)≤c.Δ := by change 2*k≤_;omega
  have price := top.hneed_omit _ w.hK (by omega)
  change c.need≤prefixCredit c.G c.D R at price
  rw [hK] at price
  simp only [prefixCredit,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at price
  have cap := c.hK_bounds mem
  have k3 : 3≤k := cap.2.2.1
  have qval : q=(2*k+1+b)/3 := rfl
  have positive : 1≤q := by omega
  have d5 := c.hD5
  have pure_upper (endpoint : layerW c.F c.D≤tauAB c.G (c.D-1) 0) : c.Goal := by
    let M := c.D-1
    have sum := fitBdry_double_last_slacks top w v o p fail
    have mon := layerW_antitone_h c.F (show c.D-1≤c.D by omega)
    have all := fitBdry_sublist_pure_tau c.Ks (List.Sublist.refl _)
    have cost : tauAB (delIntEdgesList c.G c.Ks) (c.D-1) 0 ≤ c.X.card :=
      tauAB_le_of_coloring (hasABColoring_zero_right c.hdegH)
    rw [two] at all
    have delta : prefixMass c.Ks+c.X.card=c.Δ := rfl
    have bh : 3*b<c.D := cap.1
    have tall : 3*k≤2*layerW c.F M := by dsimp only [M];omega
    have mid : 2*q≤layerW c.F M := by dsimp only [M];omega
    obtain ⟨e,he,lower⟩ := fitBdry_pair_prefix top w v o p K mem mass2 tall mid
    exact caps_last_close top K mem he price lower endpoint
  rcases last with endpoint|wide
  · exact fail (pure_upper endpoint)
  obtain endpt|⟨A,B,U,V,src,hu,hv,eq,red,blue,raw,_⟩ := fitBdry_width_endpoint_or_interior top (h:=c.D) (by omega)
  · exact fail (pure_upper endpt)
  obtain ⟨t,ht,ae,be⟩ := fitBdry_source_drops top.hk0 src
  rw [ae,ns_countGe_drop_antitone c.hn.2.2] at red
  rw [be,ns_countGe_drop_antitone c.hm.2.2] at blue
  have donor : MixedAt c c.D := ⟨t,ht,U,V,hu,hv,eq,by omega,by omega,raw⟩
  have ⟨tall,mid⟩ := wide K km
  have paid := donor_sum top w v o p K mem mass2 (mem_Icc.mpr ⟨by omega,le_rfl⟩) donor tall mid
  exact fail (fitBdry_selective_mixed_close top mem positive price paid)
theorem fitBdry_double_selective_tail {c : CaseIICtx} {j l : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks.erase w.K_star) {m : ℕ}
    (small : ∀ L∈(c.Ks.erase w.K_star).erase K,L.card/2≤m)
    (mid : 2*gap2Q (K.card/2) (bdryDef c.G c.D K) 2≤layerW c.F c.D)
    (retained : gap2Q (K.card/2) (bdryDef c.G c.D K) 2+
      prefixMass ((c.Ks.erase w.K_star).erase K)+m≤layerW c.F c.D) : c.Goal := by
  classical
  let R := c.Ks.erase w.K_star
  let P := R.erase K
  let k := K.card/2
  let b := bdryDef c.G c.D K
  let q := gap2Q k b 2
  have first := List.perm_cons_erase w.hK
  have second := List.perm_cons_erase mem
  have subR : R.Sublist c.Ks := List.erase_sublist ..
  have subP : P.Sublist c.Ks := (List.erase_sublist ..).trans subR
  have kMem : K∈c.Ks := subR.subset mem
  have nf : c.Ks.length=R.length+1 := first.length_eq
  have ns : R.length=P.length+1 := second.length_eq
  have multiple : 2≤c.Ks.length := by omega
  have weight : prefixMass c.Ks=w.w_star+prefixMass R := (first.map (fun L=>L.card/2)).sum_eq
  have wt : prefixMass R=k+prefixMass P := (second.map (fun L=>L.card/2)).sum_eq
  have mass : prefixMass c.Ks≤c.Δ := Nat.le_add_right ..
  have maximal : k≤w.w_star := Nat.div_le_div_right (o.hK_max _ kMem)
  have mass2 : 2*(K.card/2)≤c.Δ := by change 2*k≤_;omega
  have credit : prefixCredit c.G c.D R=(c.D-b)/2+prefixCredit c.G c.D P :=
    (second.map (fun L=>(c.D-bdryDef c.G c.D L)/2)).sum_eq
  have fund := top.hneed_omit _ w.hK multiple
  change c.need≤prefixCredit c.G c.D R at fund
  have nd : R.Nodup := c.hnd.erase _
  have k3 : 3≤k := (c.hK_bounds kMem).2.2.1
  have hp : 1≤q := by dsimp [q,gap2Q];omega
  have hd := c.hD5
  rcases fitBdry_width_endpoint_or_interior top (h:=c.D) (by omega) with endpoint|⟨A,B,U,V,src,hu,hv,eq,red,blue,raw,_⟩
  · by_cases two : c.Ks.length=2
    · exact fitBdry_double_pair_close top w v o p two (.inl endpoint)
    exact fitBdry_double_selective_pure top w v o p multiple (.inl (by omega)) endpoint
  obtain ⟨t,ht,ae,be⟩ := fitBdry_source_drops top.hk0 src
  rw [ae,ns_countGe_drop_antitone c.hn.2.2] at red
  rw [be,ns_countGe_drop_antitone c.hm.2.2] at blue
  have donor : MixedAt c c.D := ⟨t,ht,U,V,hu,hv,eq,by omega,by omega,raw⟩
  have only := mixed_cost_m334 K hp rfl donor mid
  by_contra fail
  have slacks := fitBdry_double_last_slacks top w v o p fail
  have mono := layerW_antitone_h c.F (show c.D-1≤c.D by omega)
  have tall : 3*k≤2*layerW c.F (c.D-1) := by omega
  have base := donor_sum_cost top w v o p K kMem mass2 (r:=c.D) (mem_Icc.mpr ⟨by omega,le_rfl⟩) only
    (fun h hh away => by
      have span := mem_Icc.mp hh
      have mon := layerW_antitone_h c.F (show h≤c.D-1 by omega)
      exact ⟨tall.trans (Nat.mul_le_mul_left 2 mon),mid.trans (layerW_antitone_h c.F span.2)⟩)
  have high : prefixMass P+(m-1)<layerW (fitBdrySelected c K q) c.D := by
    change q+prefixMass P+m≤layerW c.F c.D at retained
    change 2*q≤layerW c.F c.D at mid
    by_cases nonzero : 0<m
    · omega
    have nil : P=[] := by
      by_contra h
      obtain ⟨J,hJ⟩ := List.exists_mem_of_ne_nil P h
      have large := (c.hK_bounds (subP.subset hJ)).2.2.1
      have low := small J hJ
      omega
    rw [nil];simp only [prefixMass,List.map_nil,List.sum_nil,Nat.zero_add];omega
  have rows := sum_le_sum (s:=Icc 1 c.D) (fun h hh =>
    fitBdry_selected_after_retains (K:=K) hp P (nd.erase _) (g:=m-1)
      (fun L hL => (small L hL).trans (by omega)) high hh)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_id] at rows
  apply fail
  apply fitBdry_selective_mixed_sublist_close top kMem subP nd.not_mem_erase hp (credit ▸ fund)
  change _≤c.D*(k+prefixMass P)+∑ h∈Icc 1 c.D,layerW (fitBdrySelectedAfter K q P) h
  rw [Nat.mul_add,Nat.add_assoc]
  exact base.trans (Nat.add_le_add_left rows _)
end Erdos561
end Mod334
section Mod335
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
def fitBdryTerminalFee (D U V : ℕ) := Nat.log 2 (D-1)+1+(if U=2 ∨ V=2 then 0 else 1)
theorem fitBdry_sublist_last_mixed_close {c : CaseIICtx} (top : CaseIITopData c)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks) {P : List (Finset (Fin c.N))}
    (sub : P.Sublist c.Ks) (away : K∉P) {p U V : ℕ} (ep : 1≤p)
    (lower : (∑ h∈Icc 1 (c.D-1),layerW c.F h)≤(c.D-1)*(K.card/2+prefixMass P)+
      ∑ h∈Icc 1 (c.D-1),layerW (fitBdrySelectedAfter K p P) h)
    (hu : 2≤U) (hv : 2≤V) (eq : U+V=c.D+1)
    (dues : layerW c.F c.D+fitBdryTerminalFee c.D U V+c.need ≤ K.card/2+prefixMass P+
      tauAB (delIntEdgesList (delIntEdges c.G K) P) (U-1) (V-1)+
      ((c.D-bdryDef c.G c.D K)/2+prefixCredit c.G c.D P)) : c.Goal := by
  let k := K.card/2
  let b := bdryDef c.G c.D K
  let a := cappedRemQ c.n k b p
  let m := cappedRemQ c.m k b p
  let J := finsetAdd (finsetAdd c.S {0,p}) (achievableSet P ∅)
  let F := fitBdrySelectedAfter K p P
  let H := delIntEdgesList (delIntEdges c.G K) P
  obtain ⟨bounded,arr,lt⟩ := fitBdry_selective_mixed_data top mem sub ep
  change ∀ z∈J,z≤c.d+p+prefixMass P at bounded
  change ArrowsFam H (shiftFam a m (c.d+p+prefixMass P) J 0) at arr
  change targetLFam (shiftFam a m (c.d+p+prefixMass P) J 0)<c.L_bound at lt
  have va := (cappedRemQ_spec c.hn k b p ep).1
  have vm := (cappedRemQ_spec c.hm k b p ep).1
  have ih : IH_shift_le 0 c.L_bound := top.hk0 ▸ c.hIH
  have hd := c.hD5
  have peel := degree_peel_sum_topTau_skip_allM_exp (D:=c.D) (s:=c.D+1) (M:=c.D-1) (α₀:=U-1) (β₀:=V-1)
    (by omega) (by omega) (by omega) (by omega) (by omega) va vm bounded arr ih lt
    (fun h=>h-1) (fun _=>0) (fun _ _=>⟨Nat.add_zero _,.inr (.inl rfl)⟩) (fun _ _=>Nat.add_zero _)
  have emp : Icc (c.D-1+2) (c.D+1-1)=∅ := Icc_eq_empty (by omega)
  have emp' : Icc (c.D+1+1) c.D=∅ := Icc_eq_empty (by omega)
  simp only [emp,emp',sum_empty,Nat.add_zero] at peel
  have ie : (3≤c.D-1 ∧ (U-1=1 ∨ V-1=1)) ↔ (U=2 ∨ V=2) := by omega
  rw [if_congr ie rfl rfl] at peel
  change (∑ h∈Icc 1 (c.D-1),layerW F h)+tauAB H (U-1) (V-1)≤H.edgeSet.ncard+fitBdryTerminalFee c.D U V at peel
  have nd := c.hnd.sublist sub
  have disj := c.hdisj.sublist sub
  have pair L (hL : L∈P) : Disjoint K L := c.hdisj.forall mem (sub.subset hL) (fun h => away (h ▸ hL))
  have edges := delIntEdgesList_edges_sum c.G (K::P) (List.pairwise_cons.mpr ⟨pair,disj⟩)
  simp only [List.map_cons,List.sum_cons,delIntEdgesList] at edges
  have localEdge (L) (hL : L∈c.Ks) : (inducedOn c.G L).edgeSet.ncard=
      c.D*(L.card/2)+(c.D-bdryDef c.G c.D L)/2 := by
    have n : (L.card-1)/2=L.card/2 := by have := c.hodd _ hL;omega
    simpa only [n] using oddDegDComp_edges (c.hcomp _ hL).toOddDegDComp
  have rest : (P.map (fun L=>(inducedOn c.G L).edgeSet.ncard)).sum =
      c.D*prefixMass P+prefixCredit c.G c.D P := by
    rw [←List.sum_toFinset _ nd]
    rw [sum_congr rfl (fun L hL =>localEdge L (sub.subset (List.mem_toFinset.mp hL)))]
    rw [sum_add_distrib,←mul_sum,List.sum_toFinset _ nd,List.sum_toFinset _ nd]
  rw [localEdge K mem,rest] at edges
  change c.G.edgeSet.ncard=c.D*k+(c.D-b)/2+(c.D*prefixMass P+prefixCredit c.G c.D P)+H.edgeSet.ncard at edges
  have mul : (c.D-1)*(k+prefixMass P)+(k+prefixMass P)=c.D*k+c.D*prefixMass P := by
    rw [←Nat.succ_mul,show (c.D-1).succ=c.D by omega,Nat.mul_add]
  have id : Icc 1 c.D=insert c.D (Icc 1 (c.D-1)) := by ext h;simp only [mem_insert,mem_Icc];omega
  change (∑ h∈Icc 1 c.D,layerW c.F h)+c.need≤c.G.edgeSet.ncard
  rw [id,sum_insert (by simp only [mem_Icc];omega)]
  change _≤(c.D-1)*(k+prefixMass P)+(∑ h∈Icc 1 (c.D-1),layerW F h) at lower
  change _≤k+prefixMass P+tauAB H (U-1) (V-1)+((c.D-b)/2+prefixCredit c.G c.D P) at dues
  omega
theorem fitBdry_pair_last_mixed_close {c : CaseIICtx} (top : CaseIITopData c)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks) {p U V : ℕ} (ep : 1≤p)
    (lower : (∑ h∈Icc 1 (c.D-1),layerW c.F h)≤(c.D-1)*(K.card/2)+
      ∑ h∈Icc 1 (c.D-1),layerW (fitBdrySelected c K p) h)
    (hu : 2≤U) (hv : 2≤V) (eq : U+V=c.D+1)
    (dues : layerW c.F c.D+(Nat.log 2 (c.D-1)+2)+c.need ≤ K.card/2+
      tauAB (delIntEdges c.G K) (U-1) (V-1)+(c.D-bdryDef c.G c.D K)/2) : c.Goal := by
  have sh : finsetAdd (finsetAdd c.S {0,p}) (achievableSet ([] : List (Finset (Fin c.N))) ∅) =
      finsetAdd c.S {0,p} := by ext z; simp [mem_finsetAdd_iff,mem_achievableSet_iff]
  refine fitBdry_sublist_last_mixed_close top mem (P:=[]) (List.nil_sublist _) (by simp) ep ?_ hu hv eq ?_
  · simpa only [fitBdrySelectedAfter,fitBdrySelected,prefixMass,List.map_nil,List.sum_nil,Nat.add_zero,sh] using lower
  · simp only [prefixMass,prefixCredit,List.map_nil,List.sum_nil,Nat.add_zero,delIntEdgesList]
    unfold fitBdryTerminalFee
    split_ifs <;> omega
end Erdos561
end Mod335
section Mod336
namespace Erdos561
open Finset
open scoped Classical
private theorem pair_row_budget {B e k P T : ℕ} (lo : 7≤2*e+B) (hi : 2*e+B≤52)
    (bdry : B<e) (size : 2*e+B≤2*k) :
    let n := max 2 B
    let bonus := 2*e-n
    let excess := 2*B-2-k
    let q := (2*k+1+B)/3
    3*k+bonus+1 < 2*P+excess → k+bonus+1<T+excess →
    3*k≤2*P ∧ 2*q≤P ∧ 2*k+B+1<2*T ∧
      (T<2*q → 7+n+(2*k+1+B)/4 ≤ k+e) := by
  dsimp only
  intro pen last
  refine ⟨?_,?_,?_,?_⟩
  · clear last; omega
  · clear last; omega
  · clear pen; omega
  · clear pen; omega
private lemma narrow_local {c : CaseIICtx} {K : Finset (Fin c.N)} (mem : K∈c.Ks)
    {A B : List ℕ} (src : (A,B)∈c.F) {U V : ℕ} (hu : 2≤U) (hv : 2≤V)
    (tall : 8≤U+V)
    (rpos : 1≤countGe A U) (bpos : 1≤countGe B V)
    (smallA : countGe A U≤gap2Q (K.card/2) (bdryDef c.G c.D K) 2)
    (smallB : countGe B V≤gap2Q (K.card/2) (bdryDef c.G c.D K) 2)
    (large : 2*(K.card/2)+bdryDef c.G c.D K+1 < 2*(countGe A U+countGe B V-1)) :
    countGe A U+countGe B V ≤ gap2Q (K.card/2) (bdryDef c.G c.D K) 3+1+
      tauAB (delIntEdges c.G K) (U-1) (V-1) := by
  let k := K.card/2
  let b := bdryDef c.G c.D K
  have member : K∈[K] := List.mem_singleton_self _
  have defect := sum_degree_delIntEdgesList_le_bdryDef member (c.hcomp _ mem)
  obtain ⟨va,vb⟩ := c.hF_val _ src
  have payR (g : 3≤U) (hit : gap2Q k b U<countGe A U) := by
    have est := lemma43_q_obstruction va vb (c.hG _ src) member (Ks₁:=∅) (by simp)
      (X:=∅) defect hu (by omega : 1≤V) (by simpa using hit) (by simpa using bpos)
    simpa [delIntEdgesList,deleteVertsEdges_empty] using
      est.trans (Nat.add_le_add_right (Nat.add_le_add_right (gap2Q_anti k b g) 1) _)
  have payB (g : 3≤V) (hit : gap2Q k b V<countGe B V) := by
    have est := lemma43_q_obstruction_symm va vb (c.hG _ src) member (Ks₁:=∅) (by simp)
      (X:=∅) defect (by omega : 1≤U) hv (by simpa using hit) (by simpa using rpos)
    simpa [delIntEdgesList,deleteVertsEdges_empty,Nat.add_comm (countGe B V)] using
      est.trans (Nat.add_le_add_right (Nat.add_le_add_right (gap2Q_anti k b g) 1) _)
  change 2*k+b+1<_ at large
  change countGe A U≤gap2Q k b 2 at smallA
  change countGe B V≤gap2Q k b 2 at smallB
  by_cases u2 : U=2
  · apply payB (by omega)
    have high := gap2Q_anti k b (by omega : 6≤V)
    change countGe A U≤(2*k+1+b)/3 at smallA
    change gap2Q k b V≤(2*k+1+b)/7 at high
    omega
  by_cases v2 : V=2
  · apply payR (by omega)
    have high := gap2Q_anti k b (by omega : 6≤U)
    change countGe B V≤(2*k+1+b)/3 at smallB
    change gap2Q k b U≤(2*k+1+b)/7 at high
    omega
  by_cases enough : gap2Q k b U<countGe A U
  · exact payR (by omega) enough
  apply payB (by omega)
  have left := gap2Q_anti k b (by omega : 3≤U)
  have right := gap2Q_anti k b (by omega : 3≤V)
  change gap2Q k b U≤(2*k+1+b)/4 at left
  change gap2Q k b V≤(2*k+1+b)/4 at right
  omega
private theorem pair_inputs {c : CaseIICtx} {j l : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (lo : 7≤c.D) (hi : c.D≤52) (two : c.Ks.length=2)
    {K : Finset (Fin c.N)} (one : c.Ks.erase w.K_star=[K]) (fail : ¬c.Goal) :
    let k := K.card/2
    let b := bdryDef c.G c.D K
    2*k≤c.Δ ∧ 3*k≤2*layerW c.F (c.D-1) ∧ 2*gap2Q k b 2≤layerW c.F (c.D-1) ∧
    (2*k+b+1<2*layerW c.F c.D) ∧
    (layerW c.F c.D<2*gap2Q k b 2 →
      Nat.log 2 (c.D-1)+2+c.need+gap2Q k b 3≤k+(c.D-b)/2) := by
  intro k b
  have pair : c.Ks.Perm [w.K_star,K] := one ▸ List.perm_cons_erase w.hK
  have mem : K ∈ c.Ks := pair.mem_iff.mpr (by simp)
  let B := max w.b_star b
  let e := (c.D-B)/2
  have cap (Q) (h : Q ∈ c.Ks) : bdryDef c.G c.D Q ≤ B := by
    have member := pair.mem_iff.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl|rfl
    · exact le_max_left ..
    · exact le_max_right ..
  have bp : (c.D-B)%2=0 ∧ 3*B<c.D := by
    have Dpos := c.hD5
    have h₁ := (c.hcomp _ w.hK).hb_par
    have h₂ := (c.hcomp _ mem).hb_par
    have b₁ := top.hbdry3 _ w.hK
    have b₂ := top.hbdry3 _ mem
    dsimp [B, TrappedWitness.b_star, b]
    omega
  have de : c.D=2*e+B := by dsimp [e]; omega
  have need : c.need≤max 2 B := by
    rcases top.hneed_count (max 1 B) (fun Q h => max_le_max_left _ (cap Q h)) with few|⟨few,_⟩
    · omega
    · simp only [two, Nat.reduceSub, one_mul] at few
      omega
  have weight : c.Δ=w.w_star+k+c.X.card := by
    simpa [CaseIICtx.Δ, TrappedWitness.w_star, k] using
      congrArg (fun z : ℕ => z+c.X.card) (pair.map (fun Q=>Q.card/2)).sum_eq
  have credits : c.E_const=(c.D-w.b_star)/2+(c.D-b)/2 := by
    simpa [CaseIICtx.E_const, TrappedWitness.b_star, b] using
      (pair.map (fun Q=>(c.D-bdryDef c.G c.D Q)/2)).sum_eq
  have wb : w.b_star≤B := le_max_left ..
  have vb : v.b_star≤B := cap _ v.hK
  have bk : b≤B := le_max_right ..
  have funded : 2*e-max 2 B ≤ c.Bonus := by
    rw [CaseIICtx.Bonus,credits]
    dsimp [e]
    clear * - wb bk need
    omega
  have ks : k≤w.w_star := Nat.div_le_div_right (o.hK_max K mem)
  have same : v.w_star=w.w_star :=
    congrArg (fun z : ℕ=>z/2) (le_antisymm (o.hK_max _ v.hK) (p.hK_max _ w.hK))
  let I := Icc 2 c.D
  let g h := c.Δ-layerW c.F h
  have dm : c.D∈I := mem_Icc.mpr ⟨by omega,le_rfl⟩
  have pm : c.D-1∈I.erase c.D := mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have sums := single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) pm
  have total := sum_erase_add I g dm
  have gap : c.Bonus+g (c.D-1)+g c.D+1<max w.w_star (2*B-2) := by
    by_contra! good
    apply fail (fitBdry_double_matching_budget top w v o p ?_)
    change _≤2*(c.Bonus+(∑h∈I,g h)+1)
    omega
  dsimp only [g] at gap
  have mon := layerW_antitone_h c.F (show c.D-1≤c.D by omega)
  have dk : c.D ≤ 2*k := (c.hK_bounds mem).2.2.2
  have rows := pair_row_budget (k:=k) (P:=layerW c.F (c.D-1)) (T:=layerW c.F c.D)
    (de ▸ lo) (de ▸ hi) (by omega : B<e) (de ▸ dk)
    (by clear * - gap ks funded weight mon; omega) (by clear * - gap ks funded weight; omega)
  have log := (Nat.log_mono_right (b:=2) (show c.D-1≤51 by omega)).trans (show Nat.log 2 51≤5 by decide)
  dsimp only [gap2Q, e] at rows ⊢
  clear * - rows log need bk ks weight
  omega
theorem fitBdry_double_pair_middle {c : CaseIICtx} {j l : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (two : c.Ks.length=2) (lo : 7≤c.D) (hi : c.D≤52) :
    c.Goal := by
  by_contra fail
  rcases fitBdry_width_endpoint_or_interior top (by omega : 2≤c.D) with pure |
      ⟨A,B,U,V,src,hu,hv,eq,rx,by_,_,width⟩
  · exact fail (fitBdry_double_pair_close top w v o p two (Or.inl pure))
  have len : (c.Ks.erase w.K_star).length=1 := by rw [List.length_erase_of_mem w.hK,two]
  obtain ⟨K,one⟩ := List.length_eq_one_iff.mp len
  have mem : K∈c.Ks := List.mem_of_mem_erase (one ▸ List.mem_singleton_self _)
  let k := K.card/2
  let b := bdryDef c.G c.D K
  let q := gap2Q k b 2
  have price := top.hneed_omit _ w.hK (by omega)
  rw [one] at price
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at price
  obtain ⟨mass,tall,mid,large,narrow⟩ := pair_inputs top w v o p lo hi two one fail
  by_cases hit : q<max (countGe A U) (countGe B V)
  · exact fail (fitBdry_pair_terminal_hit_close top w v o p K mem mass price tall mid src hu hv eq rx by_ width hit)
  have a : countGe A U≤q := by omega
  have y : countGe B V≤q := by omega
  have fund := narrow (by change _<2*q;omega)
  have localBound := narrow_local mem src hu hv (by omega) rx by_ a y (width ▸ large)
  obtain ⟨e,ep,lower⟩ := fitBdry_pair_prefix top w v o p K mem mass tall mid
  apply fail (fitBdry_pair_last_mixed_close top mem ep lower hu hv eq ?_)
  omega
end Erdos561
end Mod336
section Mod337
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
theorem fitBdry_sublist_mixed_peel {c : CaseIICtx} (top : CaseIITopData c)
    {P : List (Finset (Fin c.N))} (sub : P.Sublist c.Ks) (ne : P ≠ [])
    {m : ℕ} (size : ∀ K∈P, K.card/2≤m)
    (wide : prefixMass P+m≤layerW c.F (c.D-1))
    {u v cost : ℕ} (hu : 2≤u) (hv : 2≤v) (eq : u+v=c.D+1)
    (pay : c.need+cost+Nat.log 2 (c.D-1)+2≤prefixCredit c.G c.D P+prefixMass P)
    (last : layerW c.F c.D≤cost+tauAB (delIntEdgesList c.G P) (u-1) (v-1)) : c.Goal := by
  let H := delIntEdgesList c.G P
  let S := finsetAdd c.S (achievableSet P ∅)
  let F := shiftFam c.n c.m (c.d+prefixMass P) S c.k
  have nd := c.hnd.sublist sub
  have dis := c.hdisj.sublist sub
  have caps (z) (mem : z∈S) : z≤c.d+prefixMass P := by
    obtain ⟨x,hx,t,ht,rfl⟩ := mem_finsetAdd_iff.mp mem
    have bound := achievableSet_le_delta nd ht
    simp only [card_empty,Nat.add_zero] at bound
    exact Nat.add_le_add (c.hS x hx) bound
  have arr : ArrowsFam H F := by
    simpa only [card_empty,Nat.add_zero,deleteVertsEdges_empty,H,S,F,prefixMass] using
      arrowsFam_shiftFam_of_oddDegD_extract c.hn c.hm c.hS c.hG P nd dis ∅
  have d5 := c.hD5
  have indices : 1≤c.D-1 ∧ c.D-1≤c.D := by omega
  have equal : P.map (fun K => (K.card-1)/2)=P.map (fun K=>K.card/2) :=
    List.map_congr_left fun K hK => by have := c.hodd _ (sub.subset hK); omega
  obtain ⟨K,hK⟩ := List.exists_mem_of_ne_nil P ne
  have wk := (c.hK_bounds (sub.subset hK)).2.2.1
  have wt := List.le_sum_of_mem (List.mem_map_of_mem (f:=fun J : Finset (Fin c.N) => J.card/2) hK)
  have pos : 1≤(P.map (fun J=>(J.card-1)/2)).sum+(∅ : Finset (Fin c.N)).card := by
    rw [equal,card_empty];omega
  have lt := targetLFam_shiftFam_extract_lt (by omega : 3≤c.D) c.hn c.hm c.hS top.hell nd
    (fun J hJ => (c.hcomp J (sub.subset hJ)).toOddDegDComp) pos
  rw [equal,card_empty,Nat.add_zero] at lt
  have smaller : targetLFam F<c.L_bound := top.hL_eq ▸ lt
  let I := Icc 1 (c.D-1)
  have maxpos := size K hK
  have row (h) (hh : h∈I) : layerW c.F h ≤ prefixMass P+layerW F h := by
    have range := mem_Icc.mp hh
    have mon := layerW_antitone_h c.F range.2
    by_contra! fail
    obtain ⟨L,hL,big⟩ := component_weight_of_trapped_layer (g:=m-1) c.hn c.hm c.hS P nd ∅ range.1
      (by simp only [card_empty,Nat.add_zero];change prefixMass P+(m-1)<layerW c.F h;omega)
      (by simpa only [card_empty,Nat.add_zero,F,S,prefixMass,CaseIICtx.F] using fail)
    have hl := size L hL
    simp only [card_empty,Nat.zero_add] at big
    omega
  have all := sum_le_sum (s:=I) row
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at all
  have peel := degree_peel_sum_topTau_skip_allM_exp (D:=c.D) (M:=c.D-1) (s:=c.D+1)
    (by omega) (by omega) (by omega : 1≤u-1) (by omega : 1≤v-1) (by omega)
    c.hn c.hm caps arr c.hIH smaller (fun h=>h-1) (fun _=>0)
    (fun h _ => ⟨Nat.add_zero _,Or.inr (.inl rfl)⟩) (fun h _ => Nat.add_zero _)
  rw [Icc_eq_empty_of_lt (by omega : c.D+1-1<c.D-1+2),Icc_eq_empty_of_lt (by omega : c.D<c.D+1+1)] at peel
  simp only [sum_empty,Nat.add_zero] at peel
  change (∑ h∈I,layerW F h)+tauAB H (u-1) (v-1)≤_ at peel
  change (∑ h∈I, layerW c.F h) ≤ I.card*prefixMass P+(∑ h∈I,layerW F h) at all
  have edges := delIntEdgesList_edges_sum c.G P dis
  have localEdge (J) (hJ : J∈P) :
      (inducedOn c.G J).edgeSet.ncard = c.D*(J.card/2)+(c.D-bdryDef c.G c.D J)/2 := by
    have mem := sub.subset hJ
    have card : (J.card-1)/2=J.card/2 := by have := c.hodd _ mem; omega
    simpa only [card] using oddDegDComp_edges (c.hcomp _ mem).toOddDegDComp
  have ed : (P.map (fun J => (inducedOn c.G J).edgeSet.ncard)).sum =
      c.D*prefixMass P+prefixCredit c.G c.D P := by
    rw [←List.sum_toFinset _ nd]
    rw [sum_congr rfl (fun J hJ => localEdge J (List.mem_toFinset.mp hJ))]
    rw [sum_add_distrib,←mul_sum,List.sum_toFinset _ nd,List.sum_toFinset _ nd]
  rw [ed] at edges
  have id : Icc 1 c.D=insert c.D I := by ext h; simp only [I,mem_Icc,mem_insert]; omega
  have g : c.D ∉ I := by simp only [I,mem_Icc]; omega
  have card : I.card = c.D-1 := by dsimp [I]; rw [Nat.card_Icc]; omega
  have mul : I.card*prefixMass P + prefixMass P = c.D*prefixMass P := by
    rw [←Nat.succ_mul,card,show (c.D-1).succ=c.D by omega]
  change (∑ h∈Icc 1 c.D,layerW c.F h)+c.need≤c.G.edgeSet.ncard
  rw [id,sum_insert g]
  change c.G.edgeSet.ncard = c.D*prefixMass P+prefixCredit c.G c.D P+H.edgeSet.ncard at edges
  change layerW c.F c.D≤cost+tauAB H (u-1) (v-1) at last
  split_ifs at peel <;> omega
theorem fitBdry_sublist_mixed_last {c : CaseIICtx} {A B : List ℕ}
    {P : List (Finset (Fin c.N))} (sub : P.Sublist c.Ks) {m : ℕ}
    (size : ∀ K∈P,K.card/2≤m) {u v : ℕ} (hu : 2≤u) (hv : 2≤v)
    (mem : (A,B)∈c.F) (r : 1≤countGe A u) (b : 1≤countGe B v)
    (width : layerW c.F c.D=countGe A u+countGe B v-1)
    (wide : prefixMass P+m≤layerW c.F c.D) :
    layerW c.F c.D ≤ (P.map (fun K=>gap2Q (K.card/2) (bdryDef c.G c.D K) 2)).sum+
      tauAB (delIntEdgesList c.G P) (u-1) (v-1) := by
  let S := P.toFinset
  let q (K : Finset (Fin c.N)) h := (K.card+bdryDef c.G c.D K)/(h+1)
  have bound K (hk : K∈S) (h : ℕ) (lo : 2≤h) :
      q K h ≤ gap2Q (K.card/2) (bdryDef c.G c.D K) 2 := by
    have odd := c.hodd _ (sub.subset (List.mem_toFinset.mp hk))
    change K.card=2*(K.card/2)+1 at odd
    have cmp := gap2Q_anti (K.card/2) (bdryDef c.G c.D K) lo
    change (2*(K.card/2)+1+_)/_≤_ at cmp
    simpa only [q,←odd] using cmp
  let cap (K : Finset (Fin c.N)) := gap2Q (K.card/2) (bdryDef c.G c.D K) 2
  have fits K (hk : K∈S) : cap K≤K.card/2 := by
    have g := c.hK_bounds (sub.subset (List.mem_toFinset.mp hk))
    change (2*(K.card/2)+1+bdryDef c.G c.D K)/3≤K.card/2
    omega
  have sums := List.sum_toFinset cap (c.hnd.sublist sub)
  change (∑K∈S,cap K)=_ at sums
  rcases fitBdry_split_capacities S (fun K=>q K u) (fun K=>q K v) r b with ⟨R,rs,red,blue⟩|⟨K,hk,cmp⟩
  · have step := fitBdry_partition_obstruction sub mem hu hv R rs red blue
    have l := sum_le_sum (s:=R) (fun K hK => bound K (rs hK) u hu)
    have rr := sum_le_sum (s:=S \ R) (fun K hK => bound K (mem_sdiff.mp hK).1 v hv)
    have total := sum_sdiff rs (f:=cap)
    change (∑K∈R,q K u)≤∑K∈R,cap K at l
    change (∑K∈S \ R,q K v)≤∑K∈S \ R,cap K at rr
    change countGe A u+countGe B v≤(∑K∈R,q K u)+(∑K∈S \ R,q K v)+1+_ at step
    change _≤(P.map cap).sum+_
    omega
  · have le := sum_le_sum (s:=S) (fun J hJ => (max_le (bound J hJ u hu) (bound J hJ v hv)).trans (fits J hJ))
    have sm := ((min_le_left (q K u) (q K v)).trans (bound K hk u hu)).trans ((fits K hk).trans (size _ (List.mem_toFinset.mp hk)))
    have mass : (∑K∈S,K.card/2)=prefixMass P := List.sum_toFinset _ (c.hnd.sublist sub)
    omega
theorem fitBdry_double_sublist_mixed_close {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    {P : List (Finset (Fin c.N))} (sub : P.Sublist c.Ks) (ne : P≠[]) {m : ℕ}
    (size : ∀ K∈P,K.card/2≤m) (small : prefixMass P+m+w.w_star≤c.Δ) (many : 3≤c.Ks.length)
    (pay : c.need+(P.map (fun K=>gap2Q (K.card/2) (bdryDef c.G c.D K) 2)).sum+
      Nat.log 2 (c.D-1)+2≤prefixCredit c.G c.D P+prefixMass P) : c.Goal := by
  by_contra fail
  have slab := fitBdry_double_last_slacks top w v o p fail
  have hd := c.hD5
  have mono := layerW_antitone_h c.F (show c.D-1≤c.D by omega)
  obtain pure|⟨A,B,U,V,mem,hu,hv,eq,red,blue,_,width⟩ :=
    fitBdry_width_endpoint_or_interior top (h:=c.D) (by omega)
  · exact fail (fitBdry_double_selective_pure top w v o p (by omega) (.inl many) pure)
  have last := fitBdry_sublist_mixed_last sub size hu hv mem red blue width (by omega)
  exact fail (fitBdry_sublist_mixed_peel top sub ne size (by omega) hu hv eq pay last)
end Erdos561
end Mod337
section Mod338
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
private theorem eleven_cap_sum {c : CaseIICtx} {P : List (Finset (Fin c.N))}
    (sub : P.Sublist c.Ks) :
    (P.map (fun K => gap2Q (K.card/2) (bdryDef c.G c.D K) 2)).sum≤prefixMass P := by
  induction P with
  | nil => simp [prefixMass]
  | cons K P ih =>
    have bound := c.hK_bounds (sub.subset (List.mem_cons_self ..))
    have cost : gap2Q (K.card/2) (bdryDef c.G c.D K) 2≤K.card/2 := by
      change (2*(K.card/2)+1+bdryDef c.G c.D K)/3≤K.card/2
      omega
    exact Nat.add_le_add cost (ih ((List.sublist_cons_self ..).trans sub))
private theorem eleven_gain {c : CaseIICtx} (top : CaseIITopData c)
    {K : Finset (Fin c.N)} (mem : K∈c.Ks) (degree : c.D=11) (d : ℕ) :
    K.card/2-(2*(K.card/2)+4)/(d+1) ≤ K.card/2-gap2Q (K.card/2) (bdryDef c.G c.D K) d := by
  have bd := top.hbdry3 K mem
  unfold gap2Q
  exact Nat.sub_le_sub_left (Nat.div_le_div_right (by omega)) _
theorem fitBdry_double_eleven_many {c : CaseIICtx} {j l : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap l)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (many : 3≤c.Ks.length) (degree : c.D=11) : c.Goal := by
  classical
  by_contra fail
  let R := c.Ks.erase w.K_star
  have first := List.perm_cons_erase w.hK
  have len : c.Ks.length=R.length+1 := first.length_eq
  have ne : R≠[] := by intro e; simp [e] at len; omega
  obtain ⟨A,a,maxA⟩ := exists_max_mem R ne (fun K=>K.card/2)
  let P := R.erase A
  have second := List.perm_cons_erase a
  have lenP : R.length=P.length+1 := second.length_eq
  have dne : P≠[] := by intro e; simp [e] at lenP; omega
  obtain ⟨B,b,maxB⟩ := exists_max_mem P dne (fun K=>K.card/2)
  have subR : R.Sublist c.Ks := List.erase_sublist ..
  have subP : P.Sublist c.Ks := (List.erase_sublist ..).trans subR
  have a' := subR.subset a
  have b' := subP.subset b
  have maxw : A.card/2≤w.w_star := Nat.div_le_div_right (o.hK_max _ a')
  have mk := maxA B (List.mem_of_mem_erase b)
  have mass1 : prefixMass c.Ks=w.w_star+prefixMass R := (first.map (fun K => K.card/2)).sum_eq
  have mass2 : prefixMass R=A.card/2+prefixMass P := (second.map (fun K => K.card/2)).sum_eq
  have all : prefixMass c.Ks+c.X.card=c.Δ := rfl
  have third := List.perm_cons_erase b
  have mass3 : prefixMass P=B.card/2+prefixMass (P.erase B) := (third.map (fun K=>K.card/2)).sum_eq
  let cap (K : Finset (Fin c.N)) := gap2Q (K.card/2) (bdryDef c.G c.D K) 2
  have csum : (P.map cap).sum=cap B+((P.erase B).map cap).sum := (third.map cap).sum_eq
  have tail := eleven_cap_sum (P:=P.erase B) ((List.erase_sublist ..).trans subP)
  change ((P.erase B).map cap).sum≤_ at tail
  obtain ⟨credit,_,budget⟩ := fitBdry_eleven_accounts top w v o p a many degree fail
  change c.need≤prefixCredit c.G c.D P+2 at credit
  change prefixMass P+A.card/2+fitBdrySplitSlack c 10+8≤layerW c.F 11 at budget
  by_cases pays : c.need+(P.map cap).sum+5≤prefixCredit c.G c.D P+prefixMass P
  · apply fail (fitBdry_double_sublist_mixed_close top w v o p subP dne maxB (by omega) many ?_)
    simpa only [cap,degree,show Nat.log 2 (11-1)=3 by decide,Nat.add_assoc] using pays
  have bcap : cap B≤(2*(B.card/2)+4)/3 := by
    have := top.hbdry3 B b'
    change (2*(B.card/2)+1+bdryDef c.G c.D B)/3≤_
    omega
  have narrow : B.card/2≤(2*(B.card/2)+4)/3+6 := by omega
  have rf {K} (h : K∈R) : K∈c.Ks.toFinset.erase w.K_star :=
    mem_erase.mpr ⟨fun eq => c.hnd.not_mem_erase (eq ▸ h),List.mem_toFinset.mpr (subR.subset h)⟩
  have fa := rf a
  have fb : B∈(c.Ks.toFinset.erase w.K_star).erase A :=
    mem_erase.mpr ⟨fun eq => (c.hnd.erase w.K_star).not_mem_erase (eq ▸ b),rf (List.mem_of_mem_erase b)⟩
  have arithmetic := fitBdry_eleven_arithmetic mk maxw (show B.card/2≤prefixMass P by omega) narrow budget
  have acap : cap A≤(2*(A.card/2)+4)/3 := by
    have := top.hbdry3 A a'
    change (2*(A.card/2)+1+bdryDef c.G c.D A)/3≤_
    omega
  have both : 2*((2*(A.card/2)+4)/3)≤layerW c.F 11 ∧
      (2*(A.card/2)+4)/3+prefixMass P+B.card/2≤layerW c.F 11 := by
    apply arithmetic
    obtain pure|⟨L,H,u,v,mem,hu,hv,eq,red,blue,_,width⟩ :=
      fitBdry_width_endpoint_or_interior top (h:=10) (by decide)
    · exact Or.inl (fitBdry_eleven_pure top w fa fb degree pure)
    have mixed := fitBdry_eleven_mixed_pen top w o A B fa fb degree hu hv eq mem red blue width
    have gain (d : ℕ) := Nat.add_le_add (Nat.add_le_add (eleven_gain top w.hK degree d)
      (eleven_gain top a' degree d)) (eleven_gain top b' degree d)
    by_cases low : min u v=2
    · apply Or.inr ∘ Or.inl
      exact (gain 2).trans (by simpa only [if_pos low] using mixed)
    · apply Or.inr ∘ Or.inr
      exact (gain 3).trans (by simpa only [if_neg low] using mixed)
  apply fail (fitBdry_double_selective_tail top w v o p a maxB ?_ ?_)
  · change 2*cap A≤layerW c.F c.D
    rw [degree]
    omega
  · change cap A+prefixMass P+B.card/2≤layerW c.F c.D
    rw [degree]
    omega
end Erdos561
end Mod338
section Mod339
open Finset SimpleGraph
open scoped Classical
namespace Erdos561.FitBdryDegreeBounds
set_option maxHeartbeats 2000000 in
private theorem capped_deficit {c : CaseIICtx} {K : Finset (Fin c.N)} (mem : K∈c.Ks)
    {cap : ℕ} (large : cap≤c.D) :
    (∑ z∈K, (cap-degIn c.G K z)) ≤ min ((cap-1)/3) (bdryDef c.G c.D K) := by
  have base : (∑ z∈K, (cap-degIn c.G K z)) ≤ bdryDef c.G c.D K :=
    sum_le_sum (fun _ _ => Nat.sub_le_sub_right large _)
  apply le_min _ base
  by_cases thin : ∃ z∈K, degIn c.G K z<cap
  · obtain ⟨z,hz,low⟩ := thin
    have rest := sum_le_sum (s:=K.erase z) (fun i _ => Nat.sub_le_sub_right large (degIn c.G K i))
    have one := sum_erase_add K (fun i => cap-degIn c.G K i) hz
    have all := sum_erase_add K (fun i => c.D-degIn c.G K i) hz
    change _ = bdryDef c.G c.D K at all
    have boundary := (c.hK_bounds mem).1
    omega
  · rw [sum_eq_zero (fun z hz => Nat.sub_eq_zero_of_le (by
        by_contra! low
        exact thin ⟨z,hz,low⟩))]
    exact Nat.zero_le _
set_option maxHeartbeats 2000000 in
theorem component_cover_savings {c : CaseIICtx} {h row p rho fine low cap : ℕ}
    (large : cap≤c.D) (positive : 1≤low) (room : low≤cap) (degree : 3*low≤2*cap+3) (hp : p≤40)
    (table : ∀ {k}, k∈Icc low cap →
      1000*(p*40^k+(40-p)*∑ i∈range (row+1), k.choose i*(p^i*(40-p)^(k-i)))
      ≤ (rho+fine*(cap-k))*40^(k+1))
    (partBound : ∀ {q a z : ℕ}, z≤(cap-1)/3 → 1000*q≤rho*(2*a+1)+fine*z → q≤a)
    (enough : c.D≤h+(row+1)) :
    ∃ cost : Finset (Fin c.N) → ℕ,
      (∀ K∈c.Ks, cost K≤K.card/2 ∧
        1000*cost K ≤ rho*K.card+fine*(min ((cap-1)/3) (bdryDef c.G c.D K))) ∧
      tauAB c.G h 0+(∑ K∈c.Ks.toFinset, (K.card/2-cost K)) ≤ c.Δ+tauAB c.H h 0 := by
  classical
  let S := c.Ks.toFinset
  let wt (K : Finset (Fin c.N)) := K.card/2
  let b (K : Finset (Fin c.N)) := bdryDef c.G c.D K
  let charge (K : Finset (Fin c.N)) := min ((cap-1)/3) (b K)
  have cover (K) (mem : K∈S) :
      ∃ Q⊆K, 1000*Q.card ≤ rho*K.card+fine*charge K ∧ ∀ z∈K, z∉Q → row+1≤degIn c.G Q z := by
    have k := List.mem_toFinset.mp mem
    have debt := capped_deficit k large
    let d (z : Fin c.N) := min cap (degIn c.G K z)
    have deg (z) (hz : z∈K) : low≤d z := by
      have loss : c.D-degIn c.G K z ≤ b K :=
        single_le_sum (f:=fun i => c.D-degIn c.G K i) (fun _ _ => Nat.zero_le _) hz
      have bd : 3*b K<c.D := (c.hK_bounds k).1
      dsimp [d]
      omega
    obtain ⟨marks, _, cardL⟩ := Finset.exists_subset_card_eq
      (s:=(univ : Finset (Fin 40))) (n:=p) (by simpa using hp)
    let cost (z : Fin c.N) := rho + fine*(cap-d z)
    obtain ⟨Q,sub,rate,hits⟩:=vertex_neighbor_cover_rational (t:=39) (den:=1000) (r:=row+1) marks c.G K
      d cost (fun z hz => by have:=deg z hz;omega) (fun z _ => min_le_right ..) (fun z hz => by
        rw [cardL]
        exact table (mem_Icc.mpr ⟨deg z hz,min_le_left ..⟩))
    have deq (z) : cap-d z=cap-degIn c.G K z := by dsimp [d];omega
    simp only [cost,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,deq,←Finset.mul_sum] at rate
    rw [Nat.mul_comm K.card] at rate
    exact ⟨Q,sub,rate.trans (Nat.add_le_add_left (Nat.mul_le_mul_left (fine) debt) _),hits⟩
  let part (K : Finset (Fin c.N)) := if hk : K∈S then (cover K hk).choose else ∅
  let Q := S.biUnion part
  have rate (K) (mem : K∈S) : 1000*(part K).card ≤ rho*K.card+fine*charge K := by
    simpa only [part,dif_pos mem] using (cover K mem).choose_spec.2.1
  have bounded (K) (mem : K∈S) : (part K).card ≤ wt K := by
    have k := List.mem_toFinset.mp mem
    have odd := c.hodd K k
    change K.card=2*wt K+1 at odd
    have upper := rate K mem
    rw [odd] at upper
    exact partBound (min_le_left ..) upper
  have kept (K) (mem : K∈c.Ks) (z) (hz : z∈K) (out : z∉Q) : row+1≤degIn c.G Q z := by
    have k : K∈S := List.mem_toFinset.mpr mem
    have sub : part K ⊆ Q := fun x hx => mem_biUnion.mpr ⟨K,k,hx⟩
    have out' : z∉part K := fun hz => out (sub hz)
    simp only [part,dif_pos k] at out'
    have hit := (cover K k).choose_spec.2.2 z hz out'
    simp only [part,dif_pos k] at sub
    exact hit.trans (card_le_card (filter_subset_filter _ sub))
  have tau := fitBdry_component_pure_tau Q kept enough
  refine ⟨fun K => (part K).card, fun K hk =>
    ⟨bounded K (List.mem_toFinset.mpr hk), rate K (List.mem_toFinset.mpr hk)⟩, ?_⟩
  have balance : (∑ K∈S, (wt K-(part K).card))+(∑ K∈S,(part K).card)=∑ K∈S,wt K := by
    rw [←sum_add_distrib]
    exact sum_congr rfl (fun K hk => Nat.sub_add_cancel (bounded K hk))
  have cost : Q.card ≤ ∑ K∈S,(part K).card := card_biUnion_le
  have all : (∑ K∈S, wt K)+c.X.card=c.Δ := by dsimp [S,wt]; rw [List.sum_toFinset _ c.hnd]; rfl
  change tauAB c.G h 0+(∑ K∈S,(wt K-(part K).card)) ≤ _
  omega
set_option maxHeartbeats 2000000 in
theorem pure_row_pair {c : CaseIICtx} {j h row p rho fine low cap : ℕ}
    (w : TrappedWitness c j) (L : Finset (Fin c.N)) (lm : L∈c.Ks) (ne : L≠w.K_star)
    (large : cap≤c.D) (small : c.D≤18) (positive : 1≤low) (room : low≤cap)
    (degree : 3*low≤2*cap+3) (hp : p≤40)
    (table : ∀ {k}, k∈Icc low cap →
      1000*(p*40^k+(40-p)*∑ i∈range (row+1), k.choose i*(p^i*(40-p)^(k-i)))
      ≤ (rho+fine*(cap-k))*40^(k+1))
    (partBound : ∀ {q a z : ℕ}, z≤5 → 1000*q≤rho*(2*a+1)+fine*z → q≤a)
    (enough : c.D≤(h-1)+(row+1)) (endpoint : layerW c.F h≤tauAB c.G (h-1) 0) :
    1000*(w.w_star+L.card/2) ≤ 1000*fitBdrySplitSlack c h
      +rho*(2*w.w_star+2*(L.card/2)+2)+fine*(w.b_star+bdryDef c.G c.D L) := by
  obtain ⟨cost,component,total⟩ := component_cover_savings large positive room degree hp table
    (fun {q a z} bz rate => partBound (by omega) rate) enough
  let gain (K : Finset (Fin c.N)) := K.card/2-cost K
  have sub : ({L,w.K_star} : Finset _) ⊆ c.Ks.toFinset :=
    insert_subset (List.mem_toFinset.mpr lm) (singleton_subset_iff.mpr (List.mem_toFinset.mpr w.hK))
  have two := sum_le_sum_of_subset_of_nonneg (f:=gain) sub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using ne),sum_singleton] at two
  have bound (K : Finset (Fin c.N)) (mem : K∈c.Ks) :
      1000*cost K ≤ rho*K.card+fine*bdryDef c.G c.D K :=
    (component K mem).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_right ..)) _)
  have sw := Nat.sub_add_cancel (component _ w.hK).1
  have lw := Nat.sub_add_cancel (component _ lm).1
  change gain w.K_star+cost w.K_star=w.w_star at sw
  change gain L+cost L=L.card/2 at lw
  have sr := bound _ w.hK
  have lr := bound _ lm
  change 1000*cost w.K_star ≤ rho*w.K_star.card+fine*w.b_star at sr
  rw [w.hK_card] at sr
  rw [c.hodd L lm] at lr
  have merged := Nat.add_le_add sr lr
  have eq : rho*(2*w.w_star+1)+fine*w.b_star+
      (rho*(2*(L.card/2)+1)+fine*bdryDef c.G c.D L)=
      rho*(2*w.w_star+2*(L.card/2)+2)+fine*(w.b_star+bdryDef c.G c.D L) := by ring
  rw [eq] at merged
  change tauAB c.G (h-1) 0+(∑ K∈c.Ks.toFinset,gain K) ≤ _ at total
  have split := fitBdry_split_slack (c:=c) (h:=h) (a:=h-1) (b:=0) (Nat.add_zero _)
  omega
set_option maxHeartbeats 2000000 in
theorem component_mixed_savings {c : CaseIICtx} {j h u v : ℕ}
    (w : TrappedWitness c j) (maximal : ∀ K ∈ c.Ks, K.card≤w.K_star.card)
    (hu : 2≤u) (hv : 2≤v) {A B : List ℕ} (mem : (A,B)∈c.F)
    (red : 1≤countGe A u) (blue : 1≤countGe B v)
    (width : layerW c.F h=countGe A u+countGe B v-1) :
    ∃ (cap : Finset (Fin c.N) → ℕ) (P debt : ℕ),
      (∀ K∈c.Ks.toFinset, cap K≤K.card/2) ∧
      (∀ K∈c.Ks.toFinset, ∀ n, n≤min (u+1) (v+1) →
        n*cap K≤2*(K.card/2)+1+bdryDef c.G c.D K) ∧
      3*debt<c.D ∧ max (u+1) (v+1)*P≤2*w.w_star+1+debt ∧
      layerW c.F h+(∑ K∈c.Ks.toFinset, (K.card/2-cap K)) ≤ c.Δ+tauAB c.H (u-1) (v-1)+(P-1) := by
  classical
  let S := c.Ks.toFinset
  let b (K : Finset (Fin c.N)) := bdryDef c.G c.D K
  let q (K : Finset (Fin c.N)) := (K.card+b K)/(u+1)
  let p (K : Finset (Fin c.N)) := (K.card+b K)/(v+1)
  let cap (K : Finset (Fin c.N)) := max (q K) (p K)
  let both (K : Finset (Fin c.N)) := min (q K) (p K)
  let P := S.sup both
  have qu (K) : (u+1)*q K ≤ K.card+b K := Nat.mul_div_le ..
  have pv (K) : (v+1)*p K ≤ K.card+b K := Nat.mul_div_le ..
  have size (K) (hk : K∈S) (n) (hn : n≤min (u+1) (v+1)) :
      n*cap K≤2*(K.card/2)+1+b K := by
    have left := (Nat.mul_le_mul_right (q K) (hn.trans (min_le_left ..))).trans (qu K)
    have right := (Nat.mul_le_mul_right (p K) (hn.trans (min_le_right ..))).trans (pv K)
    rw [←c.hodd K (List.mem_toFinset.mp hk)]
    rcases le_total (q K) (p K) with order|order
    · simpa only [cap,max_eq_right order] using right
    · simpa only [cap,max_eq_left order] using left
  obtain ⟨E,he,peak⟩ := exists_mem_eq_sup S ⟨_,List.mem_toFinset.mpr w.hK⟩ both
  change P=min (q E) (p E) at peak
  have cardE := maximal E (List.mem_toFinset.mp he)
  rw [w.hK_card] at cardE
  refine ⟨cap,P,b E,?_,size,(c.hK_bounds (List.mem_toFinset.mp he)).1,?_,?_⟩
  · intro K hk
    have bound := size K hk 3 (by omega)
    have degree := (c.hK_bounds (List.mem_toFinset.mp hk)).2.2.2
    have bd : 3*b K<c.D := (c.hK_bounds (List.mem_toFinset.mp hk)).1
    omega
  · have left := (Nat.mul_le_mul_left (u+1) (peak.le.trans (min_le_left ..))).trans (qu E)
    have right := (Nat.mul_le_mul_left (v+1) (peak.le.trans (min_le_right ..))).trans (pv E)
    by_cases uv : u≤v
    · rw [max_eq_right (by omega : u+1≤v+1)]; omega
    · rw [max_eq_left (by omega : v+1≤u+1)]; omega
  · apply fitBdry_component_allocation hu hv mem red blue width
    intro K hk
    have : both K≤P := le_sup (f:=both) (List.mem_toFinset.mpr hk)
    change both K≤P-1+1
    omega
set_option maxHeartbeats 2000000 in
theorem mixed_row_pair {c : CaseIICtx} {j h u v m : ℕ}
    (w : TrappedWitness c j) (maximal : ∀ K ∈ c.Ks, K.card ≤ w.K_star.card)
    (L : Finset (Fin c.N)) (lm : L∈c.Ks) (ne : L≠w.K_star)
    (large : 12≤c.D) (small : c.D≤18) (lo : 9≤m) (hi : m≤14) (high : m≤h) (eq : u+v=h+1) (hu : 2≤u) (hv : 2≤v)
    {A B : List ℕ} (mem : (A,B) ∈ c.F) (red : 1≤countGe A u) (blue : 1≤countGe B v)
    (width : layerW c.F h=countGe A u+countGe B v-1) :
    m*(w.w_star+L.card/2)+3*m ≤ 3*m*fitBdrySplitSlack c h+6*w.w_star+
      m*(w.b_star+bdryDef c.G c.D L+2)+18 := by
  classical
  let S := c.Ks.toFinset
  let wt (K : Finset (Fin c.N)) := K.card/2
  obtain ⟨cap,P,debt,fits,size,bE,du,cost⟩ := component_mixed_savings w maximal hu hv mem red blue width
  let gain (K : Finset (Fin c.N)) := wt K-cap K
  let den := max (u+1) (v+1)
  change den*P ≤ _ at du
  change layerW c.F h+(∑ K∈S,gain K) ≤ _ at cost
  have star : w.K_star∈S := List.mem_toFinset.mpr w.hK
  have three (K) (hk : K∈S) := size K hk 3 (by omega)
  have sc : 3*cap w.K_star≤2*w.w_star+1+w.b_star := three _ star
  have sg : gain w.K_star+cap w.K_star=w.w_star := Nat.sub_add_cancel (fits _ star)
  have ls : L∈S := List.mem_toFinset.mpr lm
  have pair : ({L,w.K_star} : Finset _) ⊆ S := insert_subset ls (singleton_subset_iff.mpr star)
  have two := sum_le_sum_of_subset_of_nonneg (f:=gain) pair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using ne),sum_singleton] at two
  have lg := Nat.sub_add_cancel (fits L ls)
  change gain L+cap L=L.card/2 at lg
  have lc : 3*cap L≤2*(L.card/2)+1+bdryDef c.G c.D L := three _ ls
  have ydeg : c.D≤2*(L.card/2) := (c.hK_bounds lm).2.2.2
  have lsiz := maximal L lm
  rw [w.hK_card,c.hodd L lm] at lsiz
  have cy : 3*bdryDef c.G c.D L<c.D := (c.hK_bounds lm).1
  have slack := fitBdry_split_slack (c:=c) (h:=h) (a:=u-1) (b:=v-1) (by omega)
  by_cases narrow : u=2 ∨ v=2
  · have dfix : m≤den := by dsimp [den];omega
    have peakBound := (Nat.mul_le_mul_right P dfix).trans du
    interval_cases m <;> norm_num at peakBound ⊢ <;> omega
  · have left : 4*cap w.K_star≤2*w.w_star+1+w.b_star := size _ star 4 (by omega)
    have right : 4*cap L≤2*(L.card/2)+1+bdryDef c.G c.D L := size L ls 4 (by omega)
    have dfix : (m+4)/2≤den := by dsimp [den]; omega
    have peakBound := (Nat.mul_le_mul_right P dfix).trans du
    interval_cases m <;> norm_num at peakBound ⊢ <;> omega
set_option maxHeartbeats 2000000 in
theorem component_omission_credit {c : CaseIICtx} (top : CaseIITopData c) {L : Finset (Fin c.N)}
    (lm : L∈c.Ks) (many : 2≤c.Ks.length) : (c.D-bdryDef c.G c.D L)/2≤c.Bonus := by
  have pay := top.hneed_omit L lm many
  have full := ((List.perm_cons_erase lm).map (fun K => (c.D-bdryDef c.G c.D K)/2)).sum_eq
  change c.E_const=(c.D-bdryDef c.G c.D L)/2+((c.Ks.erase L).map (fun J => (c.D-bdryDef c.G c.D J)/2)).sum at full
  unfold CaseIICtx.Bonus
  omega
set_option maxHeartbeats 2000000 in
theorem four_terminal_rows {c : CaseIICtx} {j a b : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (many : 2≤c.Ks.length)
    (fail : ¬c.Goal) (row : Finset (Fin c.N) → ℕ → Prop)
    (bound : ∀ L∈c.Ks, L≠w.K_star → ∀ r, r≤3 → row L r)
    (sum : ∀ L∈c.Ks,
      3*w.b_star<c.D → 3*bdryDef c.G c.D L<c.D → c.D≤2*w.w_star → c.D≤2*(L.card/2) →
      L.card/2≤w.w_star → (c.D-w.b_star)%2=0 → (c.D-bdryDef c.G c.D L)%2=0 →
      w.b_star≤c.Bonus → bdryDef c.G c.D L≤c.Bonus →
      (c.D-w.b_star)/2≤c.Bonus → (c.D-bdryDef c.G c.D L)/2≤c.Bonus →
      w.w_star<L.card/2+fitBdrySplitSlack c c.D → (∀ r, r≤3 → row L r) →
      a*w.w_star ≤ b*(c.Bonus+fitBdrySplitSlack c c.D+fitBdrySplitSlack c (c.D-1)+
        fitBdrySplitSlack c (c.D-2)+fitBdrySplitSlack c (c.D-3))+a) :
    a*w.w_star ≤ b*(c.Bonus+∑ h∈Icc 2 c.D, fitBdrySplitSlack c h)+a := by
  classical
  let S := c.Ks.erase w.K_star
  have length := (List.perm_cons_erase w.hK).length_eq
  change c.Ks.length=S.length+1 at length
  obtain ⟨L,lm,best⟩ := exists_max_mem S (by intro e;simp [e] at length;omega) (fun K => K.card/2)
  have ne : L≠w.K_star := by
    intro e;subst L;exact (List.Nodup.not_mem_erase c.hnd) lm
  have ls := List.mem_of_mem_erase lm
  have yB := top.hbdry_bonus L ls
  have wB := top.hbdry_bonus w.K_star w.hK
  change w.b_star≤c.Bonus at wB
  have bs := (c.hK_bounds w.hK).1
  change 3*w.b_star<c.D at bs
  have bl := (c.hK_bounds ls).1
  have wy := o.hK_max L ls
  rw [w.hK_card,c.hodd _ ls] at wy
  have ysize := (c.hcomp L ls).hge
  rw [c.hodd _ ls] at ysize
  have wsize := (c.hcomp _ w.hK).hge
  rw [w.hK_card] at wsize
  obtain closed|budget := fitBdry_reserve_complement top w.hK best (top.hneed_omit _ w.hK many)
  · exact (fail closed).elim
  have topcap := fitBdry_split_slack (c:=c) (h:=c.D) (a:=c.D-1) (b:=0) (Nat.add_zero _)
  change layerW c.F c.D+w.w_star+c.X.card<c.Δ+L.card/2 at budget
  have cost := sum L ls bs bl (by omega) (by omega) (by omega) (c.hcomp _ w.hK).hb_par
    (c.hcomp _ ls).hb_par wB yB (component_omission_credit top w.hK many) (component_omission_credit top ls many)
    (by omega) (bound L ls ne)
  have deg := c.hD5
  let T : Finset ℕ := {c.D-3,c.D-2,c.D-1,c.D}
  have sub : T⊆Icc 2 c.D := by
    intro x hx
    simp [T] at hx
    rcases hx with e|e|e|e <;> apply mem_Icc.mpr <;> omega
  have total := sum_le_sum_of_subset_of_nonneg (f:=fitBdrySplitSlack c) sub (fun _ _ _ => Nat.zero_le _)
  have n3 : (c.D-3)∉({c.D-2,c.D-1,c.D} : Finset ℕ) := by simp;omega
  have n2 : (c.D-2)∉({c.D-1,c.D} : Finset ℕ) := by simp;omega
  have n1 : (c.D-1)∉({c.D} : Finset ℕ) := by simp;omega
  simp only [T,sum_insert n3,sum_insert n2,sum_insert n1,sum_singleton] at total
  apply cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left b ?_) a)
  omega
end Erdos561.FitBdryDegreeBounds
end Mod339
section Mod340
open Finset SimpleGraph
open scoped Classical
namespace Erdos561.FitBdryDegreeBounds
def weight19 : ℕ → ℕ
  | 0 => 225
  | 1 => 220
  | 2 => 214
  | 3 => 206
  | 4 => 119
  | _ => 16
def rho19 : ℕ → ℕ
  | 0 => 189
  | 1 => 265
  | 2 => 328
  | 3 => 386
  | 4 => 440
  | _ => 491
def fine19 : ℕ → ℕ
  | 0 => 11
  | 1 => 16
  | 2 => 23
  | 3 => 29
  | 4 => 34
  | _ => 37
def p19 : ℕ → ℕ
  | 0 => 6
  | 1 => 9
  | 2 => 11
  | 3 => 13
  | 4 => 15
  | _ => 17
def denWide19 : ℕ → ℕ
  | 0 => 11
  | 1 => 11
  | 2 => 10
  | 3 => 10
  | 4 => 9
  | _ => 9
set_option maxHeartbeats 2000000 in
theorem binomial_rate19 {row k : ℕ} (hr : row≤5) (hk : k∈Icc 13 19) :
    1000*(p19 row*40^k+(40-p19 row)*∑ i∈range (row+1), k.choose i*((p19 row)^i*(40-p19 row)^(k-i)))
    ≤ (rho19 row+fine19 row*(19-k))*40^(k+1) := by
  obtain ⟨_,_⟩ := mem_Icc.mp hk
  interval_cases row <;> interval_cases k <;> decide
set_option maxHeartbeats 2000000 in
theorem row_part_bounded19 {row Q W t : ℕ} (hr : row≤5) (t6 : t≤6) (cover : 1000*Q≤rho19 row*(2*W+1)+fine19 row*t) : Q≤W := by
  interval_cases row <;> norm_num [rho19,fine19] at cover <;> omega
set_option maxHeartbeats 2000000 in
theorem row_pure_gain19 {row Q W b D B t : ℕ} (hr : row≤5) (lo : 19≤D) (room : D≤2*W)
    (defect : 3*b<D) (bb : b≤B) (localB : (D-b)/2≤ B+max 1 b) (t6 : t≤6) (tb : t≤b)
    (cover : 1000*Q≤rho19 row*(2*W+1)+fine19 row*t) :
    weight19 row*max W (2*b-2)+1000*Q ≤1000*W+166*(B+1) := by
  interval_cases row <;> norm_num [weight19,rho19,fine19] at * <;> omega
set_option maxHeartbeats 2000000 in
theorem row_mixed_gain19 {row W b D B P c g Y z cy gy : ℕ} (hr : row≤5) (lo : 19≤D)
    (room : D≤2*W) (defect : 3*b<D) (bb : b≤B)
    (gc : c+g=W) (other : b≠0 → D≤2*Y ∧ 3*z<D ∧ 3*cy≤2*Y+1+z ∧ cy+gy=Y)
    (parts : (3*c≤2*W+1+b ∧ (19-row)*P ≤2*W+7 ∧ (W<2*b-2→P≤1)) ∨ (4*c≤2*W+1+b ∧ denWide19 row*P ≤2*W+7 ∧ (W<2*b-2→P≤3))) :
    weight19 row*max W (2*b-2)+1000*(P-1) ≤1000*g+1000*(if b=0 then 0 else gy)+166*(B+1) := by
  rcases parts with ⟨c3,dp,cut⟩ | ⟨c4,dp,cut⟩ <;> by_cases zero : b=0
  all_goals first | (rw [if_pos zero]; clear other) | (rw [if_neg zero]; obtain ⟨y,yz,yc,yg⟩ := other zero)
  all_goals by_cases doubled : W<2*b-2
  all_goals first | (have hp:=cut doubled;clear cut) | clear cut
  all_goals interval_cases row <;> norm_num [weight19, denWide19] at * <;> omega
set_option maxHeartbeats 2000000 in
theorem pure_six_row {c : CaseIICtx} {j h row : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (many : 2≤c.Ks.length) (large : 19≤c.D) (hr : row≤5) (enough : c.D≤h+(row+1)) :
    1000*tauAB c.G h 0+weight19 row*max w.w_star (2*w.b_star-2) ≤ 1000*(c.Δ+tauAB c.H h 0)+166*(c.Bonus+1) := by
  obtain ⟨cost,component,total⟩ := component_cover_savings (p:=p19 row) large (low:=13)
    (by decide) (by decide) (by decide) (by interval_cases row <;> decide) (binomial_rate19 hr)
    (fun bz bound => row_part_bounded19 hr bz bound) enough
  have star : w.K_star ∈ c.Ks.toFinset := List.mem_toFinset.mpr w.hK
  have one := single_le_sum (f:=fun K : Finset (Fin c.N) => K.card/2-cost K) (fun _ _ => Nat.zero_le _) star
  have bal := Nat.sub_add_cancel (component _ w.hK).1
  have size := (component _ w.hK).2
  change 1000*cost w.K_star≤rho19 row*w.K_star.card+fine19 row*(min 6 w.b_star) at size
  rw [w.hK_card] at size
  change w.w_star - cost w.K_star ≤ _ at one
  change w.w_star - cost w.K_star + cost w.K_star = w.w_star at bal
  have bd : w.b_star≤c.Bonus := top.hbdry_bonus _ w.hK
  have boundary : 3*w.b_star<c.D := (c.hK_bounds w.hK).1
  have room : c.D≤2*w.w_star := (c.hK_bounds w.hK).2.2.2
  have pay := row_pure_gain19 hr large room boundary bd
    ((component_omission_credit top w.hK many).trans (Nat.le_add_right ..))
    (min_le_left ..) (min_le_right ..) size
  omega
set_option maxHeartbeats 2000000 in
theorem mixed_six_row {c : CaseIICtx} {j h u v row : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (maximal : ∀ K ∈ c.Ks, K.card ≤ w.K_star.card)
    (large : 19 ≤ c.D) (hr : row≤5) (high : c.D ≤ h+row) (eq : u+v=h+1) (hu : 2≤u) (hv : 2≤v)
    {A B : List ℕ} (mem : (A,B) ∈ c.F) (red : 1≤countGe A u) (blue : 1≤countGe B v)
    (width : layerW c.F h=countGe A u+countGe B v-1) :
    1000*layerW c.F h+weight19 row*max w.w_star (2*w.b_star-2) ≤
      1000*(c.Δ+tauAB c.H (u-1) (v-1))+166*(c.Bonus+1) := by
  classical
  let S := c.Ks.toFinset
  let wt (K : Finset (Fin c.N)) := K.card/2
  obtain ⟨cap,P,debt,fits,size,bE,du,cost⟩ := component_mixed_savings w maximal hu hv mem red blue width
  let gain (K : Finset (Fin c.N)) := wt K-cap K
  let den := max (u+1) (v+1)
  change den*P ≤ _ at du
  change layerW c.F h+(∑ K∈S,gain K) ≤ _ at cost
  have star : w.K_star∈S := List.mem_toFinset.mpr w.hK
  have three (K) (hk : K∈S) := size K hk 3 (by omega)
  have sc : 3*cap w.K_star≤2*w.w_star+1+w.b_star := three _ star
  have sg : gain w.K_star+cap w.K_star=w.w_star := Nat.sub_add_cancel (fits _ star)
  have ds : c.D≤2*w.w_star := (c.hK_bounds w.hK).2.2.2
  have hbs : 3*w.b_star<c.D := (c.hK_bounds w.hK).1
  have bonus : w.b_star≤c.Bonus := top.hbdry_bonus _ w.hK
  have reduce (n) (l : n≤den) (over : debt≤6+(den-n)) : n*P≤2*w.w_star+7 := by
    by_cases zero : P=0
    · simp [zero]
    have extra : den-n≤(den-n)*P := Nat.le_mul_of_pos_right _ (by omega)
    have eq : den*P=n*P+(den-n)*P := by rw [←Nat.add_mul];congr 1;omega
    omega
  have how :
      (3*cap w.K_star≤2*w.w_star+1+w.b_star ∧ (19-row)*P≤2*w.w_star+7 ∧ (w.w_star<2*w.b_star-2→P≤1)) ∨
      (4*cap w.K_star≤2*w.w_star+1+w.b_star ∧ denWide19 row*P≤2*w.w_star+7 ∧ (w.w_star<2*w.b_star-2→P≤3)) := by
    by_cases two : u=2 ∨ v=2
    · have dfix : 19-row≤den := by dsimp [den];omega
      have deep : c.D≤den+row := by dsimp [den];omega
      refine Or.inl ⟨sc,reduce _ dfix (by omega),?_⟩
      intro heavy
      by_contra! many
      have prod := Nat.mul_le_mul_left den (show 2≤P by omega)
      omega
    · right
      have c4 : 4*cap w.K_star≤2*w.w_star+1+w.b_star := size _ star 4 (by omega)
      have dfix : denWide19 row≤den := by
        interval_cases row <;> norm_num [denWide19,den] at * <;> omega
      have deep : c.D+3≤2*den+row := by dsimp [den];omega
      refine ⟨c4,reduce _ dfix ?_,?_⟩
      · interval_cases row <;> norm_num [denWide19] at * <;> omega
      · intro heavy
        by_contra! many
        have prod := Nat.mul_le_mul_left den (show 4≤P by omega)
        omega
  by_cases pos : 0<w.b_star
  · have rest : (S.erase w.K_star).Nonempty := by
      by_contra missing
      have card := card_erase_add_one star
      rw [not_nonempty_iff_eq_empty.mp missing,card_empty] at card
      have one : c.Ks.length=1 := by simpa [S,List.toFinset_card_of_nodup c.hnd] using card.symm
      have z := fitBdry_single_boundary_zero top w one
      omega
    obtain ⟨L,hl⟩ := rest
    obtain ⟨ne,ls⟩ := mem_erase.mp hl
    have pair : ({L,w.K_star} : Finset _) ⊆ S := insert_subset ls (singleton_subset_iff.mpr star)
    have two := sum_le_sum_of_subset_of_nonneg (f:=gain) pair (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using ne),sum_singleton] at two
    have lg := Nat.sub_add_cancel (fits L ls)
    change gain L+cap L=wt L at lg
    have arith := row_mixed_gain19 hr large ds hbs bonus (by omega : cap w.K_star+gain w.K_star=w.w_star)
      (fun _ => ⟨(c.hK_bounds (List.mem_toFinset.mp ls)).2.2.2,(c.hK_bounds (List.mem_toFinset.mp ls)).1,three L ls,(by omega : cap L+gain L=wt L)⟩) how
    simp only [if_neg (by omega : ¬w.b_star=0)] at arith
    omega
  · have alone := single_le_sum (s:=S) (f:=gain) (fun _ _ => Nat.zero_le _) star
    have z : w.b_star=0 := by omega
    have arith := row_mixed_gain19 (gy:=0) (z:=0) (Y:=0) (cy:=0) hr large ds hbs bonus
      (by omega : cap w.K_star+gain w.K_star=w.w_star) (fun ne => False.elim (ne z)) how
    simp only [if_pos z,mul_zero,add_zero] at arith
    omega
set_option maxHeartbeats 2000000 in
theorem six_rows_paid {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (maximal : ∀ K∈c.Ks, K.card≤w.K_star.card)
    (many : 2≤c.Ks.length) (large : 19≤c.D) :
    max w.w_star (2*w.b_star-2) ≤ c.Bonus+(∑ h∈Icc 2 c.D, fitBdrySplitSlack c h)+1 := by
  have per (row : ℕ) (hr : row≤5) : weight19 row*max w.w_star (2*w.b_star-2) ≤
      1000*fitBdrySplitSlack c (c.D-row)+166*(c.Bonus+1) := by
    let h:=c.D-row
    obtain endpoint|⟨A,B,U,V,mem,u,v,eq,red,blue,_,width⟩ :=
      fitBdry_width_endpoint_or_interior top (h:=h) (by dsimp [h];omega)
    · have pay := pure_six_row top w many large hr (h:=h-1) (by dsimp [h];omega)
      have slack := fitBdry_split_slack (c:=c) (h:=h) (a:=h-1) (b:=0) (Nat.add_zero _)
      change _ ≤1000*fitBdrySplitSlack c h+_
      omega
    · have pay := mixed_six_row top w maximal large hr (by dsimp [h];omega : c.D≤h+row)
        eq u v mem red blue width
      have slack := fitBdry_split_slack (c:=c) (h:=h) (a:=U-1) (b:=V-1) (by omega)
      change _ ≤1000*fitBdrySplitSlack c h+_
      omega
  have r0:=per 0 (by decide)
  have r1:=per 1 (by decide)
  have r2:=per 2 (by decide)
  have r3:=per 3 (by decide)
  have r4:=per 4 (by decide)
  have r5:=per 5 (by decide)
  simp [weight19] at r0 r1 r2 r3 r4 r5
  let T : Finset ℕ := {c.D-5,c.D-4,c.D-3,c.D-2,c.D-1,c.D}
  have sub : T⊆Icc 2 c.D := by
    intro x hx
    simp [T] at hx
    rcases hx with h|h|h|h|h|h <;> apply mem_Icc.mpr <;> omega
  have total := sum_le_sum_of_subset_of_nonneg (f:=fitBdrySplitSlack c) sub (fun _ _ _ => Nat.zero_le _)
  have n5 : (c.D-5)∉({c.D-4,c.D-3,c.D-2,c.D-1,c.D} : Finset ℕ) := by simp;omega
  have n4 : (c.D-4)∉({c.D-3,c.D-2,c.D-1,c.D} : Finset ℕ) := by simp;omega
  have n3 : (c.D-3)∉({c.D-2,c.D-1,c.D} : Finset ℕ) := by simp;omega
  have n2 : (c.D-2)∉({c.D-1,c.D} : Finset ℕ) := by simp;omega
  have n1 : (c.D-1)∉({c.D} : Finset ℕ) := by simp;omega
  simp only [T,sum_insert n5,sum_insert n4,sum_insert n3,sum_insert n2,sum_insert n1,sum_singleton] at total
  omega
set_option maxHeartbeats 2000000 in
theorem double_nineteen {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) (many : 2≤c.Ks.length) (large : 19≤c.D) : c.Goal := by
  have left:=six_rows_paid top w o.hK_max many large
  have right:=six_rows_paid top.swap v p.hK_max many large
  simp only [fitBdry_split_slack_swap] at right
  change max v.w_star (2*v.b_star-2) ≤ c.Bonus+(∑ h∈Icc 2 c.D, fitBdrySplitSlack c h)+1 at right
  apply fitBdry_double_split_budget top w v o p
  omega
end Erdos561.FitBdryDegreeBounds
end Mod340
section Mod341
open Finset SimpleGraph
open scoped Classical
namespace Erdos561.FitBdryDegreeBounds
def rho14 : ℕ → ℕ
  | 0 => 231
  | 1 => 326
  | 2 => 405
  | _ => 475
def fine14 : ℕ → ℕ
  | 0 => 17
  | 1 => 23
  | 2 => 34
  | _ => 39
def p14 : ℕ → ℕ
  | 0 => 7
  | 1 => 11
  | 2 => 13
  | _ => 16
def pure14 (r W Y b z s : ℕ) : Prop :=
    1000*(W+Y) ≤ 1000*s+rho14 r*(2*W+2*Y+2)+fine14 r*(b+z)
def mixed14 (r W Y b z s : ℕ) : Prop :=
    (14-r)*(W+Y)+3*(14-r) ≤ 3*(14-r)*s+6*W+(14-r)*(b+z+2)+18
set_option maxHeartbeats 2000000 in
theorem rate14 {r k : ℕ} (hr : r≤3) (hk : k∈Icc 10 14) :
    1000*(p14 r*40^k+(40-p14 r)*∑ i∈range (r+1), k.choose i*((p14 r)^i*(40-p14 r)^(k-i)))
    ≤ (rho14 r+fine14 r*(14-k))*40^(k+1) := by
  obtain ⟨_,_⟩ := mem_Icc.mp hk
  interval_cases r <;> interval_cases k <;> decide
set_option maxHeartbeats 2000000 in
private theorem partBound14 {r q w z : ℕ} (hr : r≤3) (bz : z≤5)
    (bound : 1000*q≤rho14 r*(2*w+1)+fine14 r*z) : q≤w := by
  interval_cases r <;> norm_num [rho14,fine14] at bound <;> omega
set_option maxHeartbeats 2000000 in
theorem pure_row_pair14 {c : CaseIICtx} {j h row : ℕ} (_top : CaseIITopData c)
    (w : TrappedWitness c j) (L : Finset (Fin c.N)) (lm : L∈c.Ks) (ne : L≠w.K_star)
    (large : 14≤c.D) (small : c.D≤18) (hr : row≤3) (enough : c.D≤(h-1)+(row+1))
    (endpoint : layerW c.F h≤tauAB c.G (h-1) 0) :
    pure14 row w.w_star (L.card/2) w.b_star (bdryDef c.G c.D L) (fitBdrySplitSlack c h) := by
  exact pure_row_pair (p:=p14 row) (cap:=14) (low:=10)
    w L lm ne large (by omega) (by decide) (by decide) (by decide)
    (by interval_cases row <;> decide) (rate14 hr) (fun bz => partBound14 hr bz)
    enough endpoint
set_option maxHeartbeats 2000000 in
theorem mixed_row_pair14 {c : CaseIICtx} {j h u v row : ℕ} (_top : CaseIITopData c)
    (w : TrappedWitness c j) (maximal : ∀ K ∈ c.Ks, K.card ≤ w.K_star.card)
    (L : Finset (Fin c.N)) (lm : L∈c.Ks) (ne : L≠w.K_star)
    (large : 14 ≤ c.D) (small : c.D≤18) (hr : row≤3) (high : c.D ≤ h+row) (eq : u+v=h+1) (hu : 2≤u) (hv : 2≤v)
    {A B : List ℕ} (mem : (A,B) ∈ c.F) (red : 1≤countGe A u) (blue : 1≤countGe B v)
    (width : layerW c.F h=countGe A u+countGe B v-1) :
    mixed14 row w.w_star (L.card/2) w.b_star (bdryDef c.G c.D L) (fitBdrySplitSlack c h) :=
  mixed_row_pair (m:=14-row) w maximal L lm ne (by omega) (by omega)
    (by omega) (by omega) (by omega) eq hu hv mem red blue width
set_option maxHeartbeats 2000000 in
theorem four_paid14 {W Y b z D B U V X T : ℕ} (lo : 14≤D) (hi : D≤18)
    (wb : 3*b<D) (yb : 3*z<D) (_ws : D≤2*W) (ys : D≤2*Y) (_ord : Y≤W)
    (_bB : b≤B) (zB : z≤B) (bR : (D-b)/2≤B) (zR : (D-z)/2≤B)
    (top : W<Y+U)
    (row0 : pure14 0 W Y b z U ∨ mixed14 0 W Y b z U)
    (row1 : pure14 1 W Y b z V ∨ mixed14 1 W Y b z V)
    (row2 : pure14 2 W Y b z X ∨ mixed14 2 W Y b z X)
    (row3 : pure14 3 W Y b z T ∨ mixed14 3 W Y b z T)
    : W ≤ B+U+V+X+T+1 := by
  have b5 : b≤5 := by omega
  have z5 : z≤5 := by omega
  have y7 : 7≤Y := by omega
  have br : D≤2*B+b+1 := by omega
  have zr : D≤2*B+z+1 := by omega
  have tt : W+1≤Y+U := top
  norm_num [pure14,mixed14,rho14,fine14] at row0 row1 row2 row3
  rcases row0 with a|a <;> rcases row1 with e|e <;>
    rcases row2 with f|f <;> rcases row3 with i|i <;>
    linarith only [a,e,f,i,b5,z5,y7,br,zr,lo,hi,wb,yb,_ws,ys,_ord,_bB,zB,tt,
      Nat.zero_le U,Nat.zero_le V,Nat.zero_le X,Nat.zero_le T,Nat.zero_le W,Nat.zero_le Y,
      Nat.zero_le b,Nat.zero_le z,Nat.zero_le B]
set_option maxHeartbeats 2000000 in
theorem four_rows_with_complement {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w) (many : 2≤c.Ks.length)
    (large : 14≤c.D) (small : c.D≤18) (fail : ¬c.Goal) :
    max w.w_star (2*w.b_star-2) ≤ c.Bonus+(∑ h∈Icc 2 c.D, fitBdrySplitSlack c h)+1 := by
  have paid := four_terminal_rows top w o many fail (fun L r => pure14 r w.w_star (L.card/2) w.b_star (bdryDef c.G c.D L) (fitBdrySplitSlack c (c.D-r)) ∨
      mixed14 r w.w_star (L.card/2) w.b_star (bdryDef c.G c.D L) (fitBdrySplitSlack c (c.D-r)))
    (a:=1) (b:=1) (fun L ls ne r hr => by
    let h:=c.D-r
    obtain endpoint|⟨A,B,U,V,mem,u,v,eq,red,blue,_,width⟩ :=
      fitBdry_width_endpoint_or_interior top (h:=h) (by try dsimp [h]; omega)
    · exact .inl (pure_row_pair14 top w L ls ne large small hr (by omega) endpoint)
    · exact .inr (mixed_row_pair14 top w o.hK_max L ls ne large small hr (by omega) eq u v mem red blue width)) (fun L ls bs bl ws ys ord parityStar parityL wB yB reserveStar reserveL enough row => by
    have cost := four_paid14 large small bs bl (by omega) (by omega) (by omega) wB yB reserveStar
      reserveL enough
      (row 0 (by decide)) (row 1 (by decide)) (row 2 (by decide)) (row 3 (by decide))
    omega)
  have bd := (c.hK_bounds w.hK).1
  change 3*w.b_star<c.D at bd
  have card := (c.hK_bounds w.hK).2.2.2
  change c.D≤2*w.w_star at card
  omega
set_option maxHeartbeats 2000000 in
theorem multi_fourteen {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (many : 2≤c.Ks.length) (large : 14≤c.D) (small : c.D≤18) : c.Goal := by
  by_contra fail
  have left:=four_rows_with_complement top w o many large small fail
  have right:=four_rows_with_complement top.swap v p many large small (fun win => fail ((c.swap_goal_iff).mp win))
  simp only [fitBdry_split_slack_swap] at right
  change max v.w_star (2*v.b_star-2) ≤ c.Bonus+(∑ h∈Icc 2 c.D, fitBdrySplitSlack c h)+1 at right
  apply fail (fitBdry_double_split_budget top w v o p ?_)
  omega
end Erdos561.FitBdryDegreeBounds
end Mod341
section Mod342
open Finset SimpleGraph
open scoped Classical
namespace Erdos561.FitBdryDegreeBounds
def rho12 : ℕ → ℕ
  | 0 => 255
  | 1 => 360
  | 2 => 446
  | _ => 500
def fine12 : ℕ → ℕ
  | 0 => 18
  | 1 => 26
  | 2 => 36
  | _ => 42
def p12 : ℕ → ℕ
  | 0 => 8
  | 1 => 12
  | 2 => 15
  | _ => 18
def pure12 (r W Y b z s : ℕ) : Prop :=
    1000*(W+Y) ≤ 1000*s+rho12 r*(2*W+2*Y+2)+fine12 r*(b+z)
set_option maxHeartbeats 2000000 in
theorem rate12 {r k : ℕ} (hr : r≤2) (hk : k∈Icc 9 12) :
    1000*(p12 r*40^k+(40-p12 r)*∑ i∈range (r+1), k.choose i*((p12 r)^i*(40-p12 r)^(k-i)))
    ≤ (rho12 r+fine12 r*(12-k))*40^(k+1) := by
  obtain ⟨_,_⟩ := mem_Icc.mp hk
  interval_cases r <;> interval_cases k <;> decide
set_option maxHeartbeats 2000000 in
private theorem partBound12 {r q w z : ℕ} (hr : r≤3) (bz : z≤5)
    (bound : 1000*q≤rho12 r*(2*w+1)+fine12 r*z) : q≤w := by
  interval_cases r <;> norm_num [rho12,fine12] at bound <;> omega
private def mixedRow (D row W Y b z slack : ℕ) : Prop :=
  let h := D-row
  h*(W+Y)+3*h ≤ 3*h*slack+6*W+h*(b+z+2)+18
set_option maxHeartbeats 2000000 in
private theorem terminal_row {c : CaseIICtx} {j row : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (o : FitBdryOneFitOverflow w)
    (L : Finset (Fin c.N)) (lm : L∈c.Ks) (ne : L≠w.K_star)
    (lo : 12≤c.D) (hi : c.D≤13) (hr : row≤3) :
    pure12 row w.w_star (L.card/2) w.b_star (bdryDef c.G c.D L) (fitBdrySplitSlack c (c.D-row)) ∨
    mixedRow c.D row w.w_star (L.card/2) w.b_star (bdryDef c.G c.D L) (fitBdrySplitSlack c (c.D-row)) := by
  let h := c.D-row
  obtain endpoint | ⟨A,B,u,v,mem,hu,hv,eq,red,blue,_,width⟩ :=
    fitBdry_width_endpoint_or_interior top (h:=h) (by dsimp [h]; omega)
  · left
    by_cases full : row≤2
    · exact pure_row_pair (p:=p12 row) (cap:=12) (low:=9) w L lm ne lo (by omega)
        (by decide) (by decide) (by decide) (by interval_cases row <;> decide) (rate12 full)
        (fun bz => partBound12 hr bz) (by omega) endpoint
    · rw [show row=3 by omega]
      simp only [pure12,rho12,fine12]
      omega
  · right
    exact mixed_row_pair (m:=h) w o.hK_max L lm ne lo (by omega)
      (by dsimp [h]; omega) (by dsimp [h]; omega) le_rfl eq hu hv mem red blue width
private def feeWeight (D : ℕ) : ℕ := if D=12 then 729 else 774
set_option maxHeartbeats 2000000 in
private theorem four_rows_pay {W Y b z D B U V X T : ℕ} (lo : 12≤D) (hi : D≤13)
    (wb : 3*b<D) (yb : 3*z<D) (ys : D≤2*Y)
    (pb : (D-b)%2=0) (pz : (D-z)%2=0) (bR : (D-b)/2≤B) (zR : (D-z)/2≤B)
    (top : W<Y+U)
    (row0 : pure12 0 W Y b z U ∨ mixedRow D 0 W Y b z U)
    (row1 : pure12 1 W Y b z V ∨ mixedRow D 1 W Y b z V)
    (row2 : pure12 2 W Y b z X ∨ mixedRow D 2 W Y b z X)
    (row3 : pure12 3 W Y b z T ∨ mixedRow D 3 W Y b z T)
    : feeWeight D*W ≤ 840*(B+U+V+X+T)+feeWeight D := by
  have br : D≤2*B+b := by omega
  have zr : D≤2*B+z := by omega
  have tt : W+1≤Y+U := top
  interval_cases D
  all_goals
    have bnd : b≤3 := by omega
    have znd : z≤3 := by omega
    have y6 : 6≤Y := by omega
    norm_num [feeWeight,pure12,mixedRow,rho12,fine12] at row0 row1 row2 row3 ⊢
    rcases row0 with a|a <;> rcases row1 with e|e <;>
      rcases row2 with f|f <;> rcases row3 with i|i <;>
      linarith only [a,e,f,i,bnd,znd,y6,br,zr,wb,yb,ys,tt,
        Nat.zero_le U,Nat.zero_le V,Nat.zero_le X,Nat.zero_le T,Nat.zero_le W,Nat.zero_le Y,
        Nat.zero_le b,Nat.zero_le z,Nat.zero_le B]
set_option maxHeartbeats 2000000 in
private theorem latest_charge_scaled (W r : ℕ) (lo : 2≤r) (hi : r≤8) :
    840 * Multiple.latestCharge W r ≤ (840/r + ∑ h ∈ Icc 2 (r-1), 840/(2*h))*W := by
  have term (d : ℕ) (divides : d ∣ 840) : 840 * (W/d) ≤ (840/d)*W := by
    calc 840 * (W/d) = (840/d)*(d*(W/d)) := by rw [←Nat.mul_assoc, Nat.div_mul_cancel divides]
         _ ≤ (840/d)*W := Nat.mul_le_mul_left _ (Nat.mul_div_le W d)
  unfold Multiple.latestCharge
  rw [Nat.mul_add,Nat.add_mul,Finset.mul_sum,Finset.sum_mul]
  apply Nat.add_le_add (term r (by interval_cases r <;> decide))
  apply sum_le_sum
  intro h hh
  obtain ⟨lower,upper⟩ := mem_Icc.mp hh
  have bound : h≤7 := by omega
  exact term _ (by interval_cases h <;> decide)
set_option maxHeartbeats 2000000 in
private theorem fee_paid {W B D r : ℕ} (lo : 12≤D) (hi : D≤13) (lower : 2≤r) (upper : r≤D-5)
    (paid : feeWeight D*W ≤ 840*B+feeWeight D) : Multiple.latestCharge W r ≤ B := by
  have coeff : 840/r + ∑ h ∈ Icc 2 (r-1), 840/(2*h) ≤ feeWeight D := by
    interval_cases D <;> interval_cases r <;> decide
  have fee := (latest_charge_scaled W r lower (by omega)).trans (Nat.mul_le_mul_right W coeff)
  have : feeWeight D < 840 := by simp only [feeWeight]; split <;> decide
  omega
set_option maxHeartbeats 2000000 in
theorem multi_twelve_thirteen {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (many : 2≤c.Ks.length) (lo : 12≤c.D) (hi : c.D≤13) : c.Goal := by
  by_contra fail
  have paid := four_terminal_rows top w o many fail _ (a:=feeWeight c.D) (b:=840)
    (fun L lm ne r hr => terminal_row top w o L lm ne lo hi hr)
    (fun L _ wb yb _ ys _ pb pz _ _ bR zR topRow rows =>
      four_rows_pay lo hi wb yb ys pb pz bR zR topRow
        (rows 0 (by decide)) (rows 1 (by decide)) (rows 2 (by decide)) (rows 3 (by decide)))
  apply fail (Multiple.double_latest_matching top w v o p (by omega) ?_)
  intro r hr
  have wb : 3*w.b_star<c.D := (c.hK_bounds w.hK).1
  have vb : 3*v.b_star<c.D := (c.hK_bounds v.hK).1
  obtain ⟨lower,upper⟩ := mem_Icc.mp hr
  exact fee_paid lo hi lower (by omega) paid
end Erdos561.FitBdryDegreeBounds
end Mod342
section Mod343
open Finset SimpleGraph
open scoped Classical
namespace Erdos561
set_option maxHeartbeats 2000000 in
theorem fitBdry_double_twelve {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v)
    (two : 2 ≤ c.Ks.length) (large : 12 ≤ c.D) : c.Goal := by
  by_cases high : 19 ≤ c.D
  · exact FitBdryDegreeBounds.double_nineteen top w v o p two high
  by_cases mid : 14 ≤ c.D
  · exact FitBdryDegreeBounds.multi_fourteen top w v o p two mid (by omega)
  exact FitBdryDegreeBounds.multi_twelve_thirteen top w v o p two large (by omega)
end Erdos561
end Mod343
section Mod344
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem fitBdry_double_overflow_close {c : CaseIICtx} {j k : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (v : TrappedWitness c.swap k)
    (o : FitBdryOneFitOverflow w) (p : FitBdryOneFitOverflow v) : c.Goal := by
  by_cases single : c.Ks.length=1
  · exact fitBdry_double_single_close top w v o p single
  have two : 2≤c.Ks.length := by have := c.hKs_pos; omega
  by_cases high : 12≤c.D
  · exact fitBdry_double_twelve top w v o p two high
  by_cases low : c.D≤6
  · apply fitBdry_oneFit_reduce_to_slice c top w o.hfitA o.hb_notfit
    intro h z
    refine c.swap_goal_iff.mp (fitBdry_oneFit_reduce_to_slice c.swap top.swap v p.hfitA p.hb_notfit ?_)
    intro r y
    exact c.swap_goal_iff.mpr (fitBdry_double_low_degree top w v o p z y low)
  by_cases pair : c.Ks.length=2
  · exact fitBdry_double_pair_middle top w v o p pair (by omega) (by omega)
  have many : 3≤c.Ks.length := by omega
  by_cases short : c.D≤9
  · exact fitBdry_double_selective_funded top w v o p many (.inr (.inr (.inr
      (fun _ h => fitBdry_omit_two_small_degree top w.hK h short many (by omega)))))
  by_cases ten : c.D=10
  · exact fitBdry_double_ten_many top w v o p many ten
  exact fitBdry_double_eleven_many top w v o p many (by omega)
theorem fitBdry_k0_oneFit_t_gt_w_hnoRedFB (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    {h₀ : ℕ} (w : TrappedWitness ctx h₀)
    (overflow : FitBdryOneFitOverflow w) {h₁ : ℕ} (slice : FitBdryViolatingSlice w h₁)
    (hnoRedFB : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∀ w_R : TrappedWitness ctx h, w_R.v ≠ 1) : ctx.Goal := by
  have ⟨hu1, hfitA, hnotZO₀, _, hb_notfit, ht_gt⟩ := overflow
  have hh₁ := slice.hh
  have hnotZO₁ := slice.hnotZO
  have hgt₁ := slice.hgt
  have hKcard := w.hK_card
  have hs_le : w.a'.length ≤ w.w_star := by omega
  by_cases hy_le_q : ∀ V ∈ Finset.Icc 2 ctx.D, countGe w.b' V ≤ gap2Q w.w_star w.b_star V
  · by_cases hb3 : w.b_star ≤ 3
    · exact fitBdry_t_gt_w_bstar_le3_noTrig_close ctx htop w hu1 hfitA hnotZO₀ hb_notfit ht_gt
        hh₁ hnotZO₁ hgt₁ hnoRedFB hb3 hy_le_q
    · have hb4 : 4 ≤ w.b_star := by omega
      have hh₁_3 : h₁ ∈ Finset.Icc 3 ctx.D := by
        rcases Finset.mem_Icc.mp hh₁ with ⟨hh2, hhD⟩
        by_contra hnot3
        have hh1_eq2 : h₁ = 2 := by simp only [Finset.mem_Icc] at hnot3; omega
        subst hh1_eq2
        obtain ⟨U2, V2, hU2, hV2, hUV2, hle2⟩ :=
          fitBdry_nonZO_uv_of_noRedFB htop.hk0 w hnoRedFB hh₁ hnotZO₁
        have hU1 : U2 = 1 := by omega
        have hV2' : V2 = 2 := by omega
        rw [hU1, hV2', countGe_one_eq_length w.ha'] at hle2; omega
      let S : Sub1Ctx :=
        { ctx := ctx, htop := htop, h₀ := h₀, w := w, hu1 := hu1, hnotZO₀ := hnotZO₀,
          hfitA := hfitA, hb_notfit := hb_notfit, ht_gt := ht_gt, hb4 := hb4,
          hnoRedFB := hnoRedFB, hy_le_q := hy_le_q }
      exact fitBdry_sub1_close_open S hh₁_3 hnotZO₁ hgt₁
  · push Not at hy_le_q
    obtain ⟨j, hj, htrig⟩ := hy_le_q
    by_cases hy2_gt : gap2Q w.w_star w.b_star 2 < countGe w.b' 2
    swap
    · exact fitBdry_open_higher_close htop w overflow slice hnoRedFB (Nat.le_of_not_gt hy2_gt) ⟨j,hj,htrig⟩
    by_cases hsmall : 3 * countGe w.b' 2 ≤ 2 * w.w_star + 4
    · exact fitBdry_open_small_close htop w overflow slice hnoRedFB hsmall
    have hlarge := Nat.lt_of_not_ge hsmall
    obtain ⟨h₀ge, hpack, hx₂, htail⟩ := fitBdry_open_anchor_large htop w overflow hlarge
    have hZO2 := fitBdry_y2_gt_q2_ZO2 htop w hnoRedFB hy2_gt
    have h₂ := fitBdry_open_multi_two_bound hZO2
    by_cases hy2_ss : 1 ≤ countGe w.a' 2 ∧
        (∀ h ∈ Finset.Icc 4 ctx.D, ¬ IsZOCovered ctx h →
          layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1))
    · rcases hy2_ss with ⟨hx2_pos, h4_ss⟩
      have hh₁_eq3 : h₁ = 3 := by
        rcases Finset.mem_Icc.mp hh₁ with ⟨_, hhD⟩
        by_contra hne3
        by_cases h2 : h₁ = 2
        · exact hnotZO₁ (h2 ▸ hZO2)
        · have hh4 : h₁ ∈ Finset.Icc 4 ctx.D := Finset.mem_Icc.mpr ⟨by omega, hhD⟩
          have := h4_ss h₁ hh4 hnotZO₁; omega
      subst hh₁_eq3
      have hf3_le : layerW ctx.F 3 + w.w_star ≤ ctx.Δ + (countGe w.a' 2 + countGe w.b' 2 - 1) := by
        obtain ⟨U3, V3, hU3, hV3, hUV3, hle3⟩ :=
          fitBdry_nonZO_uv_of_noRedFB htop.hk0 w hnoRedFB hh₁ hnotZO₁
        by_cases hU1 : U3 = 1
        · have hV3' : V3 = 3 := by omega
          rw [hU1, hV3', countGe_one_eq_length w.ha'] at hle3; omega
        · have hU2 : U3 = 2 := by omega
          have hV2 : V3 = 2 := by omega
          rw [hU2, hV2] at hle3; exact hle3
      exact fitBdry_open_joint_close htop w overflow hy2_gt hx2_pos h₂ hf3_le h4_ss
    · by_cases moderate : countGe w.b' 2 ≤ w.w_star + 1
      · have red : 1 ≤ countGe w.a' 2 := by
          obtain ⟨U,V,hu,hv,eq,width⟩ :=
            fitBdry_nonZO_uv_of_noRedFB htop.hk0 w hnoRedFB hh₁ hnotZO₁
          by_cases first : U=1
          · rw [first,show V=h₁ by omega,countGe_one_eq_length w.ha'] at width
            omega
          have := countGe_antitone_nat w.a' (show 2≤U by omega)
          have := countGe_antitone_nat w.b' hv
          omega
        have missing : ¬ ∀ h ∈ Icc 4 ctx.D, ¬ IsZOCovered ctx h →
            layerW ctx.F h + w.w_star ≤ ctx.Δ + (w.a'.length + countGe w.b' h - 1) :=
          fun good => hy2_ss ⟨red,good⟩
        push Not at missing
        obtain ⟨h,hh,hn,bad⟩ := missing
        by_cases short : countGe w.a' 3 + countGe w.b' 2 ≤ w.w_star + 1
        · exact fitBdry_open_mixed_red_three_close htop w overflow hnoRedFB hlarge short hh hn
            (Nat.not_le_of_lt bad)
        obtain done | wide := fitBdry_open_mixed_wide_or htop w overflow hnoRedFB hlarge
          moderate hy2_gt hh hn (Nat.not_le_of_lt bad)
        · exact done
        exact fitBdry_open_moderate_close htop w overflow hnoRedFB hlarge hy2_gt moderate
          (Nat.lt_of_not_ge short) wide
      have extreme : w.w_star + 2 ≤ countGe w.b' 2 := Nat.lt_of_not_ge moderate
      by_cases single : ctx.Ks.length=1
      · exact fitBdry_extreme_single_close htop w overflow single h₀ge extreme hx₂ hpack hnoRedFB slice
      by_cases regime : ctx.D≠5 ∨ ctx.Ks.length≠3 ∨ ctx.need≤2
      · have pos := ctx.hKs_pos
        exact fitBdry_blue_many_close htop w overflow slice hnoRedFB h₀ge extreme hpack hx₂ hy2_gt (by omega) regime
      push Not at regime
      have limit := ctx.hneed_bdry
      have charges : ctx.Ks.map (fun K => max 1 (bdryDef ctx.G ctx.D K))=ctx.Ks.map (fun _ => 1) :=
        List.map_congr_left fun K mem => by have := htop.hbdry7 K mem (by omega);omega
      simp only [charges,List.map_const',List.sum_replicate,smul_eq_mul,mul_one] at limit
      exact fitBdry_blue_five_finish htop w overflow slice hnoRedFB h₀ge extreme hpack hy2_gt
        regime.1 regime.2.1 (by omega)
private theorem fitBdry_goal_or_overflow {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (one : w.u=1) (uncovered : ¬IsZOCovered c j) :
    c.Goal ∨ ∃ v : TrappedWitness c j, FitBdryOneFitOverflow v := by
  obtain ⟨v,unit,red,maximal⟩ := fitBdry_transfer_to_Kmax w one uncovered
  by_cases blue : excessSum v.b' + 2*v.b'.length ≤ v.K_star.card
  · exact .inl (caseII_close_of_fitting_lists c top v red blue)
  have large : v.K_star.card < 2*v.b'.length + excessSum v.b' := by omega
  by_cases long : v.w_star+1 ≤ v.b'.length
  · exact .inr ⟨v,unit,red,uncovered,maximal,large,long⟩
  left
  exact fitBdry_oneFit_reduce_to_gt c top v unit red uncovered large (fun h => (long h).elim)
private theorem fitBdry_blue_close {c : CaseIICtx} {j : ℕ} (top : CaseIITopData c)
    (w : TrappedWitness c j) (one : w.u=1) (uncovered : ¬IsZOCovered c j) : c.Goal := by
  obtain done | ⟨w,o⟩ := fitBdry_goal_or_overflow top w one uncovered
  · exact done
  by_cases noRed : ∀ h ∈ c.T, ¬ IsZOCovered c h → ∀ v : TrappedWitness c h, v.v ≠ 1
  · exact fitBdry_oneFit_reduce_to_slice c top w o.hfitA o.hb_notfit
      (fun z => fitBdry_k0_oneFit_t_gt_w_hnoRedFB c top w o z noRed)
  push Not at noRed
  obtain ⟨k,_,unc,v,red⟩ := noRed
  obtain ⟨v,unit,_,unc⟩ := trappedWitness_swap_blue v red unc
  obtain done | ⟨v,p⟩ := fitBdry_goal_or_overflow top.swap v unit unc
  · exact c.swap_goal_iff.mp done
  exact fitBdry_double_overflow_close top w v o p
theorem caseII_fitBdry_close (ctx : CaseIICtx) (htop : CaseIITopData ctx)
    (hFB : HasFitBdry ctx) : ctx.Goal := by
  rcases hFB with ⟨h,_,unc,w,⟨blue,_⟩ | ⟨red,_⟩⟩
  · exact fitBdry_blue_close htop w blue unc
  · obtain ⟨v,unit,_,unc⟩ := trappedWitness_swap_blue w red unc
    exact ctx.swap_goal_iff.mp (fitBdry_blue_close htop.swap v unit unc)
end Erdos561
end Mod344
section Mod345
open SimpleGraph Finset
namespace Erdos561
open scoped Classical
theorem gap2_caseII_close (ctx : CaseIICtx) (htop : CaseIITopData ctx) : ctx.Goal := by
  by_cases reserve : HasComponentReserve ctx.G ctx.D ctx.need ctx.Ks
  · exact htop.goal_iff.mpr (shiftFam_close_of_reserved_components (by have := ctx.hD5; omega)
      ctx.hdegG ctx.hn ctx.hm ctx.hS ctx.hG htop.hell (htop.hL_eq ▸ ctx.hIH) ctx.hnd ctx.hdisj
      (fun K hK => (ctx.hcomp K hK).toOddDegDComp) (htop.hneed_eq ▸ reserve))
  by_cases paid : targetLFam ctx.F ≤ ctx.D * ctx.Δ + ctx.E_const + targetLFam ctx.F'
  · exact caseII_close_of_extraction_cost ctx htop paid
  by_cases sub : ctx.HasComponentCut
  · exact caseII_close_of_component_cut ctx htop sub
  by_cases cut : ctx.HasDegreeCut
  · exact caseII_close_of_degree_cut ctx htop cut
  by_cases fit : ctx.HasFittingWitness ∨ ctx.swap.HasFittingWitness
  · exact fit.elim (caseII_close_of_fitting_witness htop)
      (fun other => ctx.swap_goal_iff.mp (caseII_close_of_fitting_witness htop.swap other))
  by_cases hFB : HasFitBdry ctx
  · exact caseII_fitBdry_close ctx htop hFB
  · set h_min := ctx.T.min' ctx.hT_ne
    have hh_min_mem : h_min ∈ ctx.T := Finset.min'_mem ctx.T ctx.hT_ne
    have hh_min_Icc : h_min ∈ Finset.Icc 2 ctx.D := (mem_trappedLayers_iff.mp hh_min_mem).1
    have hh_min2 : 2 ≤ h_min := (Finset.mem_Icc.mp hh_min_Icc).1
    have hh_minD : h_min ≤ ctx.D := (Finset.mem_Icc.mp hh_min_Icc).2
    set M := h_min - 1
    have hM1 : 1 ≤ M := by omega
    have hMD : M ≤ ctx.D := by omega
    have hM_add1 : M + 1 = h_min := by omega
    have hlow : ∀ h ∈ Finset.Icc 1 M, layerW ctx.F h ≤ ctx.Δ + layerW ctx.F' h := fun h hh =>
      untrapped_below_min_T ctx (Finset.mem_Icc.mp hh).1
        (by have := (Finset.mem_Icc.mp hh).2; omega)
    by_cases hC1 : ∀ h ∈ Finset.Icc h_min ctx.D, IsZOCovered ctx h
    · exact trig_close_C1 ctx hM1 hMD hlow (by rwa [hM_add1])
    · by_cases hallNT : ∀ h ∈ ctx.T, ¬ IsZOCovered ctx h → ∃ w : TrappedWitness ctx h, IsNoTrigBounded w
      · exact caseII_noTrig_close ctx htop hFB hC1 hallNT
      · push Not at hallNT
        exact caseII_triggered_close ctx htop hFB hC1 hallNT
end Erdos561
end Mod345
